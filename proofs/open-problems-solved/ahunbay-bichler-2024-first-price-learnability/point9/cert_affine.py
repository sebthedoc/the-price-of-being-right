# Rigorous (ball arithmetic) check of a pool mixture, from the definition. N=2.
# usage: cert_affine.py mixture eta_num eta_den eta0
# Variant for affine transfer: the stored price z (made at eta0) is read as a type g = beta_eta0^{-1}(z);
# the price used at eta is beta_eta(g). Same g and same order for every eta.
import sys, time
from fractions import Fraction
from flint import arb, fmpq, ctx
ctx.prec=200
T0=time.time()
eta=fmpq(int(sys.argv[2]),int(sys.argv[3]))
h0=fmpq(1,2)+eta/2
N0=fmpq(1,24)-h0/8+eta/24; c2=h0/2; c3=-eta/3
half=fmpq(1,2)
e0=float(sys.argv[4])
def beta0(t): return t*t/3 if t<=.5 else (1/24-(.5+e0/2)/8+e0/24+(.5+e0/2)/2*t*t-e0/3*t**3)/t
def beta_q(t):   # exact rational beta at rational t
    return t*t/3 if t<=half else (N0+c2*t*t+c3*t*t*t)/t
def beta_a(t,upper):
    return t*t/3 if not upper else (N0+c2*t*t+c3*t*t*t)/t
G=600
rounds=[]
for line in open(sys.argv[1]):
    f=line.split()
    fr=Fraction(float(f[0])); p=fmpq(fr.numerator,fr.denominator)
    i,j=int(f[1]),int(f[2])
    zf=float(f[3]); lo,hi=0.0,1.0
    for _ in range(60):
        m=(lo+hi)/2
        if beta0(m)<zf: lo=m
        else: hi=m
    gg=Fraction(lo); z=fmpq(gg.numerator,gg.denominator)   # z now holds the type g
    order=[int(q) for q in f[4:]]
    ncell=len(order)
    per=ncell//(j-i)          # cells per 1/300
    assert sorted(order)==list(range(per*i,per*j)) and p>0
    rounds.append((p,i,j,z,order,per))
tot=sum((r[0] for r in rounds),fmpq(0))
per=rounds[0][5]; G=300*per; assert all(r[5]==per for r in rounds)
info=[]; snapped=0; atga=0
for p,i,j,z,order,_ in rounds:
    al,ga=fmpq(i,300),fmpq(j,300)
    g=z
    for k in range(per*i,per*j+1):
        if abs(g-fmpq(k,G))<fmpq(1,10**9): g=fmpq(k,G); snapped+=1; break
    assert al<g<=ga and ga<1
    z=beta_q(g); tz=arb(g)
    if ga>half and g==ga: atga+=1
    start={}
    pos=al
    for q in order: start[q]=pos; pos+=fmpq(1,G)
    info.append((p/tot,i*per,j*per,al,ga,z,tz,start))
x0=min(r[1] for r in info); x1=max(r[2] for r in info)
# breakpoints: grid plus price crossings
pts=[arb(fmpq(k,G)) for k in range(x0,x1+1)]
for r in info:
    tz=r[6]
    if not any((tz-q).overlaps(arb(0)) and (tz-q).rad()<1e-20 for q in pts): pts.append(tz)
pts.sort(key=lambda a: float(a.mid()))
for a,b in zip(pts,pts[1:]): assert (b-a)>=0 or (b-a).overlaps(arb(0))
def coeffs(mid):
    k=int(float(mid)*G); S=SQ=SzQ=Sz=SA=arb(0)
    for p,I,J,al,ga,z,tz,start in info:
        if I<=k<J:
            s=fmpq(k,G); Q=start[k]-s
            side=float(mid)-float(tz.mid()); A=al if side<0 else ga
            S+=p; SQ+=p*Q; SzQ+=p*z*Q; Sz+=p*z; SA+=p*A
    return S,SQ,SzQ,Sz,SA
def dens(t,up,c):          # Delta(t)/t
    S,SQ,SzQ,Sz,SA=c
    if not up: V=t; Rt=2*t/3
    else: V=h0-eta*t; Rt=V-(N0+c2*t*t+c3*t*t*t)/(t*t)
    return V*SQ+V*t*S-SzQ/t-Sz-SA*Rt
def anti(t,up,c):
    S,SQ,SzQ,Sz,SA=c
    if not up: return SQ*t*t/2+S*t*t*t/3-Sz*t-SzQ*t.log()-SA*t*t/3
    F=h0*SQ*t+(h0*S-eta*SQ)*t*t/2-eta*S*t*t*t/3-Sz*t-SzQ*t.log()
    return F-SA*((h0-c2)*t-(eta+c3)*t*t/2+N0/t)
C=arb(0); ok=True; worst=None; first=None; boxes=0; lowC=[]
for a,b in zip(pts,pts[1:]):
    w=float((b-a).mid())
    if w<1e-20: continue
    mid=(a.mid()+b.mid())/2; up=float(mid)>0.5; c=coeffs(mid)
    Cb=C+anti(b,up,c)-anti(a,up,c)
    # positivity of C on [a,b]
    stack=[(a,b,C,0)]
    start_piece = first is None
    if start_piece:
        lo_d=None; n=64
        for i in range(n):
            u=a+(b-a)*i/n; v=a+(b-a)*(i+1)/n
            d=dens(u.union(v),up,c)
            assert d>0, ('Delta not positive near x0',d)
        first=(float(a.mid()),float(b.mid()),float((dens(a,up,c)*a).mid()))
    else:
        while stack:
            u,v,Cu,depth=stack.pop(); boxes+=1
            d=dens(u.union(v),up,c)
            low=Cu+(v-u)*(d.lower() if not d>0 else arb(0))
            if low>0: continue
            if depth>30: ok=False; print('FAIL near',u,Cu,d); stack=[]; break
            m=(u+v)/2; Cm=Cu+anti(m,up,c)-anti(u,up,c)
            stack.append((u,m,Cu,depth+1)); stack.append((m,v,Cm,depth+1))
    C=Cb
    if not C>0: ok=False; print('C not positive at',b,C); break
    lowC.append((float(C.mid()),float(b.mid())))
    if not ok: break
later=min(x for x in lowC if x[1]>x0/G+1/300)
print('eta=%s rounds %d per %d pieces %d subboxes %d x0=%.4f x1=%.4f snapped %d g=ga with ga>1/2: %d'%(eta,len(info),per,len(pts)-1,boxes,x0/G,x1/G,snapped,atga))
print('  Delta at x0+ %.3e; min C at breakpoints beyond x0+1/300: %.4e at %.4f; C(x1)=%s'%(first[2],later[0],later[1],C.str(8)))
print('  C>0 on (x0,x1] CERTIFIED:',ok,' %.0fs'%(time.time()-T0))
