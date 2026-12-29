# Checks for PROOF.md.  Needs numpy and python-flint.  Single thread, about a minute.
# Part A: interval certificates (arb ball arithmetic).  Part B: floating point checks (not proofs).
import os, time
for v in ("OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[v]="1"
import numpy as np
from flint import arb, acb, arb_mat, acb_mat, fmpq, ctx
ctx.prec=400
T0=time.time(); FAIL=[]
def check(name,ok):
    print(("PASS  " if ok else "FAIL  ")+name)
    if not ok: FAIL.append(name)
def Q(a,b=1): return acb(arb(fmpq(a,b)))

# ---------- limit system for two factors: V = span{1, e^{-u t}, e^{-v t}} ----------
# F_k(u,v) = (P_V f_k)(0) = sum of the coefficients of the alpha-weighted projection of f_k on 1, e^{-ut}, e^{-vt}.
def solve3(G,b): return acb_mat(G).solve(acb_mat([[x] for x in b]))
def limit_data(u,v,gram,dgram,mom,dmom):
    """coefficients C[k] of P f_k and the Jacobian dF_k/d(u,v)"""
    l=[acb(0),u,v]
    G=[[gram(l[i]+l[j]) for j in range(3)] for i in range(3)]
    C=[]; Jac=[]
    for k in range(2):
        c=solve3(G,[mom(k,x) for x in l]); c=[c[i,0] for i in range(3)]; row=[]
        for p in (1,2):
            dG=[[dgram(l[i]+l[j])*((i==p)+(j==p)) for j in range(3)] for i in range(3)]
            rhs=[(dmom(k,l[i]) if i==p else acb(0))-sum((dG[i][j]*c[j] for j in range(3)),acb(0)) for i in range(3)]
            dc=solve3(G,rhs); row.append(dc[0,0]+dc[1,0]+dc[2,0])
        C.append(c); Jac.append(row)
    return C,Jac
def krawczyk2(x0,gram,dgram,mom,dmom,rad):
    def F(x):
        C,J=limit_data(x[0],x[1],gram,dgram,mom,dmom)
        return [sum(C[0],acb(0)),sum(C[1],acb(0))],J
    x=list(x0)
    for it in range(40):
        f,J=F(x)
        s=acb_mat(J).solve(acb_mat([[f[0]],[f[1]]]),algorithm="approx")
        x=[(x[i]-s[i,0]).mid() for i in range(2)]
    f,J=F(x)
    Y=acb_mat(J).solve(acb_mat([[1,0],[0,1]]),algorithm="approx")
    Y=acb_mat([[Y[i,j].mid() for j in range(2)] for i in range(2)])
    X=[acb(arb(x[i].real.mid(),rad),arb(x[i].imag.mid(),rad)) for i in range(2)]
    _,JX=F(X)
    Z=acb_mat([[1,0],[0,1]])-Y*acb_mat(JX)
    Kv=acb_mat([[x[0]],[x[1]]])-Y*acb_mat([[f[0]],[f[1]]])+Z*acb_mat([[X[0]-x[0]],[X[1]-x[1]]])
    inside=all(X[i].contains_interior(Kv[i,0]) for i in range(2))
    global SYM_SWAP, SYM_REAL          # where the conjugate of the enclosed root lies
    SYM_SWAP=all(X[i].contains_interior(Kv[1-i,0].conjugate()) for i in range(2))
    SYM_REAL=all(X[i].contains_interior(Kv[i,0].conjugate()) for i in range(2))
    return inside,[Kv[0,0],Kv[1,0]]
def Bval(C,u,v,t):
    return (C[0]+C[1]*(-u*t).exp()+C[2]*(-v*t).exp())

print("=== A1. Ray-Droste-Gorodnichenko shapes, limit system: (29) fails maturity by maturity ===")
d=Q(1,10); qs=[Q(1,2),Q(1,5)]
def make_T(T):
    if T is None:
        gram=lambda x: 1/(d+x); dgram=lambda x: -1/(d+x)**2
        mom=lambda k,x: qs[k]**2/(qs[k]+x)**2
        dmom=lambda k,x: -2*qs[k]**2/(qs[k]+x)**3
    else:
        T=Q(T)
        gram=lambda x: (1-(-(d+x)*T).exp())/(d+x)
        dgram=lambda x: ((-(d+x)*T).exp()*(1+(d+x)*T)-1)/(d+x)**2
        def mom(k,x):
            y=qs[k]+x; return qs[k]**2*(1-(-y*T).exp()*(1+y*T))/y**2
        def dmom(k,x):
            y=qs[k]+x; e=(-y*T).exp(); return qs[k]**2*(T*T*e/y-2*(1-e*(1+y*T))/y**3)
    return gram,dgram,mom,dmom
def cfloat(z): return acb(arb(str(z.real)),arb(str(z.imag)))
def newton_start(fns,guess):
    u,v=acb(guess[0],guess[1]),acb(guess[0],-guess[1]); return [u,v]
for T,guess,t1,t2 in ((None,(0.2882,-0.3557),10,20),(30,None,12,22)):
    fns=make_T(T)
    if guess is None:                       # find a start for T=30 by damped Newton from the T=infinity root
        x=[complex(0.2882,-0.3557),complex(0.2882,0.3557)]
        for it in range(60):
            C,J=limit_data(acb(x[0].real,x[0].imag),acb(x[1].real,x[1].imag),*fns)
            f=np.array([complex(sum(C[k],acb(0)).mid()) for k in range(2)])
            Jm=np.array([[complex(J[i][j].mid()) for j in range(2)] for i in range(2)])
            s=np.linalg.solve(Jm,f); s*=min(1,0.05/max(abs(s)))
            x=[x[0]-s[0],x[1]-s[1]]
        start=[acb(x[0].real,x[0].imag),acb(x[1].real,x[1].imag)]
    else: start=newton_start(fns,guess)
    ok,(u,v)=krawczyk2(start,*fns,arb("1e-40"))
    name="T=inf" if T is None else "T=30"
    print(f" {name}: exponents u={u.real.str(12,radius=False)} {u.imag.str(12,radius=False)}i, v = conj")
    check(f"{name}: unique root in the box, Jacobian nonsingular (Krawczyk)",ok)
    check(f"{name}: root pair is complex conjugate (swapped conjugate lies in the uniqueness box) and distinct", SYM_SWAP and not u.imag.contains(0))
    C,_=limit_data(u,v,*fns)
    check(f"{name}: 1, B_short, B_long independent", not (C[0][1]*C[1][2]-C[0][2]*C[1][1]).contains(0))
    vals={t:[Bval(C[k],u,v,Q(t)).real for k in range(2)] for t in (1,5,t1,t2,30)}
    for t,(s,lg) in sorted(vals.items()):
        print(f"   tau={t:2d}  B_short={s.str(8,radius=False)}  B_long={lg.str(8,radius=False)}  ratio={(lg/s).str(8,radius=False)}")
    r1=vals[t1][1]/vals[t1][0]; r2=vals[t2][1]/vals[t2][0]
    check(f"{name}: B_short>0, B_long>0 and ratio long/short at {t2} is below ratio at {t1} (so (29) fails)", all(vals[t][k]>0 for t in (t1,t2) for k in (0,1)) and r2<r1)

print("=== A2. Appendix E ordering reversed in the limit: explicit two-hat shapes, rational data ===")
d2=Q(1,20); u=acb(arb(fmpq(1,4)),-1); v=u.conjugate(); w=Q(1,2)
def hat(x,c):                       # int e^{-x t} hat_c(t) dt, hat of height 1 on [c-w,c+w]
    y=x*w/2; return (-x*c).exp()*w*(y.sinh()/y)**2
cents=[[Q(2),Q(5)],[Q(7),Q(17,2)]]
l=[acb(0),u,v]
gram=lambda x: 1/(d2+x); dgram=lambda x: -1/(d2+x)**2
G=[[gram(l[i]+l[j]) for j in range(3)] for i in range(3)]
e0=solve3(G,[acb(1)]*3)            # kernel of V at maturity 0
K=[[sum((e0[i,0]*hat(d2+l[i],c) for i in range(3)),acb(0)).real for c in pair] for pair in cents]
print(" kernel pairings:",[[k.str(6,radius=False) for k in row] for row in K])
check("the two pairings of each factor have opposite signs",all(row[0]*row[1]<0 for row in K))
heights=[[abs(row[1]),abs(row[0])] for row in K]
for k in range(2):
    m=sum((heights[k][i]*hat(d2,cents[k][i]).real for i in range(2)),arb(0))
    heights[k]=[h/m for h in heights[k]]        # int theta_k = 1
    print(f" factor {k}: heights of f at {[float(c.real.mid()) for c in cents[k]]}: {[h.str(8,radius=False) for h in heights[k]]}")
def dhat(x,c):
    y=x*w/2; s=y.sinh()/y; ds=(y.cosh()-s)/y
    return (-x*c).exp()*w*(-c*s*s+2*s*ds*w/2)
mom=lambda k,x: sum((heights[k][i]*hat(d2+x,cents[k][i]) for i in range(2)),acb(0))
dmom=lambda k,x: sum((heights[k][i]*dhat(d2+x,cents[k][i]) for i in range(2)),acb(0))
C,Jac=limit_data(u,v,gram,dgram,mom,dmom)
check("(P f_k)(0)=0 for both factors (exact solution by construction; ball contains 0)",
      all(sum(C[k],acb(0)).contains(0) and abs(sum(C[k],acb(0)))<arb("1e-80") for k in range(2)))
det=Jac[0][0]*Jac[1][1]-Jac[0][1]*Jac[1][0]
check("solution nondegenerate: det dF/d(u,v) != 0", not det.contains(0))
# Laplace transform of B_k: (n1 s + n0)/(s (s+u)(s+v))
n1=[]; n0=[]
for k in range(2):
    a,b=-u*C[k][1],-v*C[k][2]            # B' = a e^{-ut} + b e^{-vt}
    n1.append((a+b).real); n0.append((a*v+b*u).real)
D=n1[0]*n0[1]-n0[0]*n1[1]
print(" n1 =",[x.str(8,radius=False) for x in n1]," n0 =",[x.str(8,radius=False) for x in n0]," det =",D.str(8,radius=False))
check("n1,n0 > 0 for both factors (Laplace transforms positive for all s>0)",all(x>0 for x in n1+n0))
check("n1_s n0_l - n0_s n1_l < 0: B_s(s,t) < B_l(s,t) for ALL s>t>0, the reverse of 'local'",D<0)

# the same shapes have further limit solutions; the branch from a = 0 goes (part B) to this one
start=[acb(arb("0.0056"),arb("-0.5037")),acb(arb("0.0056"),arb("0.5037"))]
ok,(u2,v2)=krawczyk2(start,gram,dgram,mom,dmom,arb("1e-40"))
C2,_=limit_data(u2,v2,gram,dgram,mom,dmom)
m1=[]; m0=[]
for k in range(2):
    a,b=-u2*C2[k][1],-v2*C2[k][2]; m1.append((a+b).real); m0.append((a*v2+b*u2).real)
D2=m1[0]*m0[1]-m0[0]*m1[1]
print(f" second solution: exponents {u2.real.str(8,radius=False)} +- {abs(u2.imag).str(8,radius=False)} i; n1 = {[x.str(6,radius=False) for x in m1]} n0 = {[x.str(6,radius=False) for x in m0]} det = {D2.str(6,radius=False)}")
check("second solution: enclosed, nondegenerate, conjugate pair", ok and SYM_SWAP and not u2.imag.contains(0))
check("second solution: long loading's Laplace transform changes sign, short stays positive, det > 0, so B_s(s,t) < B_l(s,t) for all s>t>n0_l/|n1_l|",
      m1[1]<0 and m0[1]>0 and m1[0]>0 and m0[0]>0 and D2>0)

print("=== A2b. Their own family, short theta_1 = 1, long 0.2: the short loading's Laplace average changes sign ===")
qs_old=qs; qs=[Q(1),Q(1,5)]
fns=make_T(None)
start=[acb(arb("0.5348")),acb(arb("1.4583"))]
ok,(u3,v3)=krawczyk2(start,*fns,arb("1e-40"))
C3,_=limit_data(u3,v3,*fns)
k1=[]; k0=[]
for k in range(2):
    a,b=-u3*C3[k][1],-v3*C3[k][2]; k1.append((a+b).real); k0.append((a*v3+b*u3).real)
D3=k1[0]*k0[1]-k0[0]*k1[1]
print(f" exponents {u3.real.str(8,radius=False)}, {v3.real.str(8,radius=False)}; n1 = {[x.str(6,radius=False) for x in k1]} n0 = {[x.str(6,radius=False) for x in k0]} det = {D3.str(6,radius=False)}")
check("real exponents (conjugate lies in the uniqueness box), enclosed and nondegenerate", ok and SYM_REAL and not u3.real.overlaps(v3.real))
check("short: n0<0<n1 (Laplace average negative for small s, positive for large s); long: positive; det>0",
      k0[0]<0 and k1[0]>0 and k0[1]>0 and k1[1]>0 and D3>0)
qs=qs_old

print("=== A3. One factor, three nondegenerate limit solutions (so three equilibria for every large a) ===")
d3=Q(1,10); lams=[Q(1,36),Q(1,9),Q(2,3)]; cs=[Q(5,2),Q(22),Q(26),Q(32)]
def K0row(lm):
    G=acb_mat([[1/d3,1/(d3+lm)],[1/(d3+lm),1/(d3+2*lm)]]); e=G.solve(acb_mat([[1],[1]]))
    return [(e[0,0]*hat(d3,c)+e[1,0]*hat(d3+lm,c)).real for c in cs]
M=[K0row(x) for x in lams]
def det3(a): return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
                     +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
wts=[(-1)**j*det3([[r[i] for i in range(4) if i!=j] for r in M]) for j in range(4)]
if wts[0]<0: wts=[-x for x in wts]
mx=max(wts,key=lambda x: float(x.mid())); wts=[x/mx for x in wts]
print(" hat heights of f at 2.5, 22, 26, 32:",[x.str(8,radius=False) for x in wts])
check("all four heights positive",all(x>0 for x in wts))
for lm in lams:
    G=acb_mat([[1/d3,1/(d3+lm)],[1/(d3+lm),1/(d3+2*lm)]])
    b=[sum((wts[i]*hat(d3+x,cs[i]).real for i in range(4)),acb(0)) for x in (acb(0),lm)]
    db=sum((wts[i]*dhat(d3+lm,cs[i]).real for i in range(4)),acb(0))
    c=G.solve(acb_mat([[b[0]],[b[1]]]))
    off=-1/(d3+lm)**2
    dc=G.solve(acb_mat([[-off*c[1,0]],[db-off*c[0,0]+2/(d3+2*lm)**2*c[1,0]]]))
    check(f"lambda={float(lm.real.mid()):.4f}: g=0, g' != 0 (g'={(dc[0,0]+dc[1,0]).real.str(5,radius=False)}), B=beta(1-e^(-lambda t)) with beta={(-c[1,0]).real.str(5,radius=False)} != 0",
          (c[0,0]+c[1,0]).contains(0) and abs(c[0,0]+c[1,0])<arb("1e-60") and not (dc[0,0]+dc[1,0]).real.contains(0) and not c[1,0].real.contains(0))

print("=== A4. Finite risk aversion a = 147.5: three distinct equilibria (Krawczyk, 9 unknowns) ===")
d4=Q(1,10); kap=[Q(1082,1000),Q(1367,1000),Q(1367,1000)]; a4=Q(295,2)
I3=acb_mat([[1,0,0],[0,1,0],[0,0,1]]); E=acb_mat([[1],[0],[0]])
def kron(A,B): return acb_mat([[A[i//3,j//3]*B[i%3,j%3] for j in range(9)] for i in range(9)])
def G4(M,jac=True):
    N=M+I3*d4; R=N.solve(I3); Id=R*E*(1/d4)
    L=kron(N,I3)+kron(I3,M)
    rhs=E*Id.transpose()+Id*E.transpose()
    vec=lambda A: acb_mat([[A[i,j]] for i in range(3) for j in range(3)])
    unvec=lambda x: acb_mat([[x[3*i+j,0] for j in range(3)] for i in range(3)])
    J=unvec(L.solve(vec(rhs)))
    S=[(M+I3*q).solve(I3) for q in qs]
    th=[[acb(0)]*3]
    for q,s in zip(qs,S):
        x=(s*(s*E))*(1/q)+(s*E)*(1/q**2); th.append([q*q*x[i,0] for i in range(3)])
    F=[(kap[i] if i==j else 0)+a4*(J[i,j]-th[i][j])-M[i,j] for i in range(3) for j in range(3)]
    if not jac: return F,None
    cols=[]
    for p in range(9):
        Em=acb_mat([[1 if 3*i+j==p else 0 for j in range(3)] for i in range(3)])
        dId=(R*Em*Id)*(-1)
        r=E*dId.transpose()+dId*E.transpose()-Em*J-J*Em.transpose()
        dJ=unvec(L.solve(vec(r)))
        dth=[[acb(0)]*3]
        for q,s in zip(qs,S):
            ds=(s*Em*s)*(-1)
            x=(ds*(s*E)+s*(ds*E))*(1/q)+(ds*E)*(1/q**2); dth.append([q*q*x[i,0] for i in range(3)])
        cols.append([a4*(dJ[i,j]-dth[i][j])-(1 if 3*i+j==p else 0) for i in range(3) for j in range(3)])
    return F,acb_mat([[cols[p][i] for p in range(9)] for i in range(9)])
starts=[[[6.21799,3.2716,4.41416],[-0.62895,-0.53877,0.72604],[-0.3237,-0.36197,0.41184]],
        [[4.99648,4.45293,4.0487],[-0.66837,-0.21149,0.37783],[-0.24782,-0.49547,0.49243]],
        [[5.73656,3.89515,4.13488],[-0.52627,-0.53506,0.66103],[-0.28727,-0.45361,0.47874]]]
roots=[]
for n,s0 in enumerate(starts):
    x=[acb(y) for r in s0 for y in r]
    mat=lambda x: acb_mat([x[0:3],x[3:6],x[6:9]])
    for it in range(9):
        F,J=G4(mat(x))
        dx=J.solve(acb_mat([[f] for f in F]),algorithm="approx"); x=[(x[i]-dx[i,0]).mid() for i in range(9)]
    F,J=G4(mat(x))
    I9=acb_mat([[int(i==j) for j in range(9)] for i in range(9)])
    Y=J.solve(I9,algorithm="approx"); Y=acb_mat([[Y[i,j].mid() for j in range(9)] for i in range(9)])
    X=[acb(arb(x[i].real.mid(),arb("1e-30"))) for i in range(9)]
    _,JX=G4(mat(X))
    Kv=acb_mat([[y] for y in x])-Y*acb_mat([[f] for f in F])+(I9-Y*JX)*acb_mat([[X[i]-x[i]] for i in range(9)])
    ok=all(X[i].real.contains_interior(Kv[i,0].real) for i in range(9))
    H=mat(X)+I3*(d4/2)            # Routh-Hurwitz: all eigenvalues of M have real part > -delta/2
    p1=(H[0,0]+H[1,1]+H[2,2]).real
    p2=sum((H[i,i]*H[j,j]-H[i,j]*H[j,i] for i,j in ((0,1),(0,2),(1,2))),acb(0)).real
    p3=H.det().real
    ok2 = p1>0 and p3>0 and p1*p2>p3
    roots.append(X)
    check(f"equilibrium {n+1}: root enclosed (real, radius 1e-30), integrals converge; M_00={X[0].real.str(8,radius=False)} M_11={X[4].real.str(8,radius=False)}",ok and ok2)
check("the three boxes are pairwise disjoint",all(any(not roots[i][k].overlaps(roots[j][k]) for k in range(9)) for i,j in ((0,1),(0,2),(1,2))))
print(f"(part A done, {time.time()-T0:.0f}s)")

print("\n=== B. floating point checks (not proofs) ===")
def rel(a,b): return abs(a-b)/max(1e-300,abs(b))
# B1/B2: finite-a equilibria in eigencoordinates, any shapes given by L_k(x)=int alpha f_k e^{-x t}
def parts(M,d,L):
    n=len(M); w,V=np.linalg.eig(M); c=np.linalg.solve(V,np.eye(n)[:,0])
    W=V*c                                   # A(t) = W @ phi_w(t)
    Z=lambda x: 1/(d+x)
    P=(Z(0)-Z(w)[:,None]-Z(w)[None,:]+Z(w[:,None]+w[None,:]))/(w[:,None]*w[None,:])
    J=(W@P@W.T).real
    N=np.zeros((n,n))
    for k in range(1,n): N[k]=(W@((L(k-1,0*w)-L(k-1,w))/w)).real
    return J,N,w,W
def newton(M,a,d,L,kap,tol=1e-10):
    n=len(M); sc=np.ones((n,n)); sc[:,0]=a**(1/3); sc=sc.ravel(); y=M.ravel()/sc
    def G(y):
        J,N,_,_=parts((y*sc).reshape(n,n),d,L)
        return (np.diag(kap)+a*(J-N)).ravel()/sc-y
    for it in range(60):
        F=G(y); Jx=np.zeros((n*n,n*n))
        for p in range(n*n):
            h=1e-6*(1e-2+abs(y[p])); z=y.copy(); z[p]+=h; Jx[:,p]=(G(z)-F)/h
        dx=np.linalg.solve(Jx,-F); y+=dx
        if np.max(np.abs(dx)/(1+np.abs(y)))<tol: return (y*sc).reshape(n,n),True
    return (y*sc).reshape(n,n),False
def from_limit(a,d,u,beta):
    """M predicted by the limit theorem (sigma=1). u: exponents, beta[k,j]: B_k = sum beta_kj (1-e^{-u_j t})"""
    K=len(u); Z=lambda x:1/(d+x)
    g=np.array([[Z(0)-Z(p)-Z(q)+Z(p+q) for q in u] for p in u]); r=np.array([Z(0)-Z(p) for p in u])
    Gm=beta@g@beta.T; rr=beta@r; mu=np.linalg.solve(Gm,rr).real
    m=((1/d-rr@mu).real)**(1/3)
    Qm=(beta@np.diag(-u)@np.linalg.inv(beta)).real; c=(beta@u).real
    dd=-c*m; D=-Qm-np.outer(c,mu)
    M=np.zeros((K+1,K+1)); M[0,0]=m*a**(1/3); M[0,1:]=mu; M[1:,0]=dd*a**(1/3); M[1:,1:]=D
    return M,m
def beta_from(C,u):  # C from P f = C0 + sum C_j e^{-u_j t}, C0=0
    return np.array([[-C[k][j] for j in range(1,len(u)+1)] for k in range(len(C))])
# B1: RDG shapes, convergence to the limit, and the energy bounds
qf=[0.5,0.2]; Lr=lambda k,x: qf[k]**2/(qf[k]+x)**2
x=[0.2882-0.3557j,0.2882+0.3557j]
for it in range(20):
    lam=np.array([0]+x); Gm=1/(0.1+lam[:,None]+lam[None,:])
    def F(z):
        lam=np.array([0,z[0],z[1]]); Gm=1/(0.1+lam[:,None]+lam[None,:])
        return np.array([np.linalg.solve(Gm,Lr(k,lam)).sum() for k in (0,1)])
    f=F(x); Jx=np.array([(F([x[0]+1e-7*(p==0),x[1]+1e-7*(p==1)])-f)/1e-7 for p in (0,1)]).T
    x=list(np.array(x)-np.linalg.solve(Jx,f))
uf=np.array(x); lam=np.array([0]+x); Gm=1/(0.1+lam[:,None]+lam[None,:])
Cf=[np.linalg.solve(Gm,Lr(k,lam)) for k in (0,1)]; beta=beta_from(Cf,uf); betaf=beta.copy()
kf=np.array([1.082,1.367,1.367])
B=lambda t: np.array([sum(betaf[k,j]*(1-np.exp(-uf[j]*t)) for j in range(2)).real for k in (0,1)])
errs=[]
for a in (1e4,1e6,1e8,1e10):
    M0,m=from_limit(a,0.1,uf,beta); M,ok=newton(M0,a,0.1,Lr,kf,1e-9)
    J,N,w,W=parts(M,0.1,Lr)
    t=10.0; A=(W@((1-np.exp(-w*t))/w)).real
    err=np.max(np.abs(A[1:]-B(t))); errs.append(err)
    bound_r=(10/a)**(1/3); bound_cross=a*np.sum(J[0,1:]**2)/(10**.5*np.sqrt(J[0,0]))
    print(f" a={a:.0e} conv={ok} max|A_k(10)-B_k(10)|={err:.2e} a^(1/3)M00-ratio={M[0,0]/(m*a**(1/3)):.5f} ||A_r||/bound={np.sqrt(J[0,0])/bound_r:.3f} cross/bound={bound_cross:.3f}")
check("finite-a error falls like a^(-1/3) (ratio per factor 100 in a between 3 and 7)",all(3<errs[i]/errs[i+1]<7 for i in range(3)))
# B2: three equilibria near the three limit solutions of A3, and the Appendix E reversal of A2 at finite a
def Lhat(cs,hs,d,wd=0.5):             # sum of exponentials form, no overflow for large Re x
    def f(c,x):
        m=np.asarray(d+x); return (np.exp(-m*(c-wd))-2*np.exp(-m*c)+np.exp(-m*(c+wd)))/(m*m*wd)
    return lambda k,x: sum(h*f(c,x) for c,h in zip(cs[k],hs[k]))
L3=Lhat([[2.5,22,26,32]],[[float(z.mid()) for z in wts]],0.1)
got=[]
for lm in (1/36,1/9,2/3):
    lam=np.array([0,lm]); c=np.linalg.solve(1/(0.1+lam[:,None]+lam[None,:]),L3(0,lam))
    beta=-c[1]; row=[]
    for a in (1e7,1e9,1e11):
        M0,m=from_limit(a,0.1,np.array([lm]),np.array([[beta]])); M,ok=newton(M0,a,0.1,L3,np.array([1.0,1.0]),1e-8)
        J,N,w,W=parts(M,0.1,L3); A=(W@((1-np.exp(-w*10))/w)).real
        err=abs(A[1]-beta*(1-np.exp(-lm*10))); row.append(err)
        print(f" lambda={lm:.4f} a={a:.0e} converged={ok} A_1(10)={A[1]:.6f} limit={beta*(1-np.exp(-lm*10)):.6f}")
    got.append(A[1]); check(f"lambda={lm:.4f}: finite-a equilibria approach this limit solution",row[2]<row[1]<row[0])
check("three separate equilibria at a=1e11",min(abs(got[i]-got[j]) for i,j in ((0,1),(0,2),(1,2)))>1e-4)
hs=[[float(z.mid()) for z in row] for row in heights]; L2=Lhat([[2,5],[7,8.5]],hs,0.05)
uh=np.array([0.25-1j,0.25+1j]); Ch=[[complex(C[k][j].real.mid(),C[k][j].imag.mid()) for j in range(3)] for k in range(2)]
bh=beta_from(Ch,uh)
for a in (1e6,1e8,1e10):
    M0,m=from_limit(a,0.05,uh,bh); M,ok=newton(M0,a,0.05,L2,np.array([1.,1,1]),1e-9)
    J,N,w,W=parts(M,0.05,L2)
    s=np.logspace(-2,2,41)
    lap=np.array([(W@(1/(x*(x+w)))).real for x in s])
    r=lap[:,2]/lap[:,1]
    print(f" two-hat example a={a:.0e} converged={ok} A_long(s)/A_short(s) at s=.01,1,100: {r[0]:.4f} {r[20]:.4f} {r[-1]:.4f}; increasing on {int((np.diff(r)>0).sum())}/40 steps")
check("two-hat example at finite large a: ordering reversed on the whole grid",bool((np.diff(r)>0).all() and (lap[:,1:]>0).all()))
# B4: is the limit solution of A1 reached by following equilibria from a = 0 ?  Pseudo-arclength in (M, ln a).
def arclength(d,L,kap,amax=1e8,ds_max=0.5,nmax=4000):
    a=1e-3; M,ok=newton(np.diag(kap).astype(float),a,d,L,kap,1e-10); n=len(M)
    sc=np.ones((n,n)); sc[1:,0]=1; sc=sc.ravel()
    def G(z):
        M=z[:-1].reshape(n,n); a=np.exp(z[-1]); J,N,_,_=parts(M,d,L)
        S=np.ones((n,n)); S[:,0]=1+a**(1/3)              # row residuals scaled by the size of the column
        return ((np.diag(kap)+a*(J-N)-M)/S).ravel()
    def jac(z):
        F=G(z); Jx=np.zeros((n*n,n*n+1))
        for p in range(n*n+1):
            h=1e-7*(1+abs(z[p])); y=z.copy(); y[p]+=h; Jx[:,p]=(G(y)-F)/h
        return F,Jx
    z=np.append(M.ravel(),np.log(a)); tan=np.zeros(n*n+1); tan[-1]=1; ds=0.1; folds=0; last=1
    for step in range(nmax):
        F,Jx=jac(z); tn=np.linalg.svd(Jx)[2][-1]; tn*=np.sign(tn@tan) or 1
        q=z+ds*tn; good=False
        for it in range(8):
            F,Jx=jac(q); h=np.append(F,tn@(q-z-ds*tn))
            if not np.isfinite(h).all(): break
            dq=np.linalg.solve(np.vstack([Jx,tn]),h); q=q-dq
            if np.max(np.abs(dq)/(1+np.abs(q)))<1e-8: good=True; break
        if not good or np.linalg.norm(q-z-ds*tn)>0.3*ds:
            ds/=2
            if ds<1e-7: break
            continue
        if np.sign(q[-1]-z[-1])!=last: folds+=1; last=-last
        z,tan=q,tn; ds=min(ds*1.4,ds_max*(1+0.02*np.linalg.norm(z[:-1])))
        if z[-1]>np.log(amax): break
    return z[:-1].reshape(n,n),float(np.exp(z[-1])),folds
M,a,folds=arclength(0.1,Lr,kf)
J,N,w,W=parts(M,0.1,Lr); A=(W@((1-np.exp(-w*10))/w)).real
print(f" RDG shapes: branch from a=0 followed to a={a:.3g}, folds {folds}; A_long/A_short at 10y {A[2]/A[1]:.3f}, limit {B(10.)[1]/B(10.)[0]:.3f}")
check("RDG shapes: the branch from a=0 arrives at the certified limit solution",a>1e6 and abs(A[2]/A[1]-B(10.)[1]/B(10.)[0])<0.1)
Lr1=lambda k,x: [1.0,0.2][k]**2/([1.0,0.2][k]+x)**2
M,a,folds=arclength(0.1,Lr1,kf)
J,N,w,W=parts(M,0.1,Lr1)
print(f" q=(1,0.2): branch from a=0 followed to a={a:.3g}, folds {folds}; eigenvalues of M {np.round(np.sort_complex(w),4)}; Laplace average of short loading at s=0.001: {(W@(1/(.001*(.001+w)))).real[1]:.4f}")
M,a,folds=arclength(0.05,L2,np.array([1.,1,1]),amax=1e7,nmax=3000)
J,N,w,W=parts(M,0.05,L2)
print(f" two-hat shapes: branch from a=0 followed to a={a:.3g}, folds {folds}; eigenvalues of M {np.round(np.sort_complex(w),4)}  (reversed limit solution has a pair near 0.25 +- i)")

# B6: Theorem 7(b) with a repeated exponent u=v: basis phi=(1-e^(-ut))/u, chi=int_0^t x e^(-ux)dx.
tt=np.linspace(0,400,400001); w=np.full(tt.size,tt[1]-tt[0]); w[0]/=2; w[-1]/=2
Ds=[]
for u in (0.05,0.2,0.7,2.0):
    phi=-np.expm1(-u*tt)/u; chi=(phi-tt*np.exp(-u*tt))/u
    V=np.array([np.ones_like(tt),phi,chi]); Wt=w*np.exp(-0.1*tt)
    fs=tt*np.exp(-tt/2); fl=tt*np.exp(-tt/5)
    cs=np.linalg.solve((V*Wt)@V.T,(V*Wt)@fs); cl=np.linalg.solve((V*Wt)@V.T,(V*Wt)@fl)
    Ds.append(cs[1]*cl[2]-cs[2]*cl[1])
    print(f" 7(b) repeated exponent u={u}: D={Ds[-1]:+.4e}")
check("7(b) repeated exponent: D>0 for increasing f_long/f_short", all(d>0 for d in Ds))

# B3: many factors, exponential rates: the limit response to a general demand change
print(" many factors, f_k spanning exp rates j*c, alpha=exp(-delta t): x=e^{-ct}, weight x^b, b=delta/c-1")
def gauss_x(b,n=400):              # Gauss-Jacobi on (0,1) for weight x^b (Golub-Welsch)
    al,be=0.0,b; k=np.arange(n)
    ab=np.array([(be-al)/(al+be+2)]+[(be*be-al*al)/((2*j+al+be)*(2*j+al+be+2)) for j in range(1,n)])
    k=np.arange(1,n); bb=4*k*(k+al)*(k+be)*(k+al+be)/((2*k+al+be)**2*(2*k+al+be+1)*(2*k+al+be-1))
    if al+be==0: bb[0]=4*(1+al)*(1+be)/((2+al+be)**2*(3+al+be))
    ev,V=np.linalg.eigh(np.diag(ab)+np.diag(np.sqrt(bb),1)+np.diag(np.sqrt(bb),-1))
    return (ev+1)/2, V[0]**2/(b+1)
def pols(K,b,x):                   # p_n(x)=P_n^{(0,b)}(2x-1), p_n(1)=1
    y=2*x-1; P=[np.ones_like(y)]
    if K: P.append(1+(b+2)*(y-1)/2)
    for n in range(2,K+1):
        s=2*n+b
        P.append(((s-1)*(s*(s-2)*y-b*b)*P[-1]-2*(n-1)*(n+b-1)*s*P[-2])/(2*n*(n+b)*(s-2)))
    return np.array(P)
def g_(n,b):                       # n!/(b+1)_{n+1}
    r=1/(b+1)
    for j in range(1,n+1): r*=j/(b+1+j)
    return r
for c,delta in ((0.3,0.3),(0.1,0.2)):
    b=delta/c-1; x,wx=gauss_x(b); ok_id=True
    for K in (1,3,6,12):
        P=pols(K,b,x); hn=1/(2*np.arange(K+1)+b+1); gK=g_(K,b)
        ln=np.array([-1/(b+1)**2]+[(-1)**(n-1)*g_(n-1,b)/(b+1+n) for n in range(1,K+1)])   # int x^b ln(x) p_n
        Pln=(ln/hn)@P
        for name,h in (("smooth, h(tau=0)=0", x**1.5*(1-x)), ("h(tau=0)=1", x)):
            coef=(P*wx)@h/hn; proj=coef@P; Ph0=np.sum(coef)          # (Ph)(tau=0) is the value at x=1
            p0=(-1)**K*c*Ph0/gK                                      # slope of u at long maturities
            res=(P*wx)@proj+p0/c*((P*wx)@Pln-ln)-(P*wx)@h            # Galerkin <u-h,p_n>=0
            corr2=(p0/c)**2*(2/(b+1)**3-np.sum(ln**2/hn))            # ||(p0/c)(ln - P ln)||^2 exactly
            z=abs(Ph0)/np.sqrt(b+1)
            ok_id&=bool(np.abs(res).max()<1e-8 and abs(np.sqrt(abs(corr2))-z)<1e-5*(z+1e-3))
            print(f"   b={b:.2f} K={K:2d} {name:18s} |residual|={np.abs(res).max():.1e} (Ph)(0)={Ph0:+.5f} ||correction||={np.sqrt(abs(corr2)):.5f} |(Ph)(0)|/sqrt(b+1)={z:.5f} long slope={p0:+.4g}")
    check(f"b={b:.2f}: closed form solves the Galerkin equations and ||correction|| = |(Ph)(0)|/sqrt(b+1)",ok_id)
c,delta=0.3,0.3; b=delta/c-1
for K in (8,32,128):
    t1=2.0; x1=np.exp(-c*t1); P=pols(K,b,np.array([x1,1.0])); n=np.arange(K+1)
    k11=np.sum((2*n+b+1)*P[:,0]); gK=g_(K,b)
    p0=(-1)**K*c*c*k11/((b+1)*0+gK)
    loc=c*np.sum((2*n+b+1)*P[:,0]**2)
    print(f" point shock at tau=2: K={K:3d} long slope={p0:+.4e} ~ K^{b+1.5} ratio={p0/K**(b+1.5):+.3f}; c*k(x1,x1)={loc:.3f} ~ K")
# B5: checks for later additions (floating point / high precision)
print(" 8(c) without density, delta=1, rates 4^j, h=tau^2 e^(-tau): ||u_K-h|| does not go to 0; section 9 identities")
errs=[]; ok9=True
for K in (1,2,4,6,8,10):
    lam=[arb(0)]+[arb(4)**j for j in range(1,K+1)]; n=K+1
    G=arb_mat([[1/(1+lam[i]+lam[j]) for j in range(n)] for i in range(n)])
    col=lambda v: arb_mat([[x] for x in v])
    bh=[2/(2+l)**3 for l in lam]; bt=[1/(1+l)**2 for l in lam]
    ch=G.solve(col(bh)); ct=G.solve(col(bt))
    g0=sum((ch[i,0] for i in range(n)),arb(0)); t0=sum((ct[i,0] for i in range(n)),arb(0))
    r2=2-sum((bt[i]*ct[i,0] for i in range(n)),arb(0)); P=arb(1)
    for l in lam[1:]: P*=l/(1+l)
    ok9&=bool(abs(t0-(-1)**K*P)<arb("1e-40") and abs(r2-P*P)<arb("1e-40"))
    gg=sum((bh[i]*ch[i,0] for i in range(n)),arb(0)); p=g0/t0
    cross=arb(6)/16-sum((bh[i]*ct[i,0] for i in range(n)),arb(0))          # <h, r>
    e2=arb(24)/3**5-gg+p*p*r2-2*p*cross
    errs.append(float(e2.sqrt().mid())); print(f"   K={K:2d} ||u-h||={errs[-1]:.5f} |(Ph)(0)|={float(abs(g0).mid()):.5f}")
check("section 9: (P tau)(0)=(-1)^K P/delta and ||r||^2=P^2/delta^3", ok9)
check("without density the error stays away from 0", min(errs)>0.01)
print(" 8(f): point shock at tau=2, weak convergence <u_K,phi> -> phi(2), phi a smooth bump in x")
c,delta=0.3,0.3; b=delta/c-1; x,wx=gauss_x(b,600); x1=np.exp(-2*c)
def bump(z,m=x1+0.05,h=0.3):
    q=(np.asarray(z)-m)/h
    return np.where(np.abs(q)<1, np.exp(-1/np.maximum(1-q*q,1e-300)), 0.0)
weak=[]
for K in (8,16,32,64,128):
    P=pols(K,b,np.append(x,x1)); hn=1/(2*np.arange(K+1)+b+1)
    coef=c*P[:,-1]/hn                                     # P_K h in the basis p_n, h the point shock in L^2(alpha)
    proj=coef@P[:,:-1]
    ln=np.array([-1/(b+1)**2]+[(-1)**(n-1)*g_(n-1,b)/(b+1+n) for n in range(1,K+1)])
    p0=(-1)**K*c*np.sum(coef)/g_(K,b)
    u=proj+p0/c*((ln/hn)@P[:,:-1]-np.log(x))
    val=np.sum(wx*u*bump(x))/c; weak.append(abs(val-bump(x1)))
    print(f"   K={K:3d} <u,phi>={val:.6f}  phi(x1)={float(bump(x1)):.6f}  long slope={p0:+.3e}")
check("weak limit of the point-shock response is the test function at the shock", weak[-1]<0.01 and weak[-1]<weak[0])
print(f"\n{'ALL CHECKS PASSED' if not FAIL else 'FAILED: '+str(FAIL)}   total {time.time()-T0:.0f}s")
