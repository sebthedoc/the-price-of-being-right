# interval (Krawczyk) proof of the limit root for three-level demand (atoms), G=d/2 on [0,2], and of both signs.
from mpmath import iv, mp, mpf, findroot, matrix
iv.dps=50; mp.dps=50
L=['0.1','0.4','40']; W=['0.3','0.65','0.05']
# V<U (U=x+Z+, V=Z-) exactly when i>=j (U from level i, V from level j), valid for x in (0.02,0.28)
def build(c):
    z=[c.mpf(s) for s in L]; w=[c.mpf(s) for s in W]; rho=2*sum(a*b for a,b in zip(z,w)); cc=c.mpf(1)/2
    def st(x):
        R=Rb=P=Q=Pb=Qb=c.mpf(0)
        for i in range(3):
            for j in range(3):
                U=x+z[i]; V=z[j]; p=w[i]*w[j]
                if j<=i: R+=p*V/U; Rb+=p; P+=p*V/U**2; Q+=p/U
                else: R+=p; Rb+=p*U/V; Pb+=p/V; Qb+=p*U/V**2
        return R,Rb,P,Q,Pb,Qb
    def F(d,q):
        al=(1-d)/2; x=(1-q)/al; R,Rb,P,Q,Pb,Qb=st(x)
        return d*(R+Rb)-(Rb-R), R-rho*cc/(q+rho*cc)
    def J(d,q):
        al=(1-d)/2; x=(1-q)/al; R,Rb,P,Q,Pb,Qb=st(x)
        xd=x/(1-d); xq=-1/al; Rx=-P; Rbx=Pb; ap=rho*cc/(q+rho*cc)**2
        return [[(R+Rb)+(d*(Rx+Rbx)-(Rbx-Rx))*xd, (d*(Rx+Rbx)-(Rbx-Rx))*xq],[Rx*xd, Rx*xq+ap]]
    return st,F,J,rho,cc
st,F,J,rho,cc=build(mp)
d,q=findroot([lambda a,b:F(a,b)[0],lambda a,b:F(a,b)[1]],(mpf('0.0888'),mpf('0.96936')))
print('root d=',mp.nstr(d,20),'q=',mp.nstr(q,20),'x=',mp.nstr(2*(1-q)/(1-d),20))
st,F,J,rho,cc=build(iv)
r=mpf('1e-12'); D=iv.mpf([d-r,d+r]); Qv=iv.mpf([q-r,q+r])
def inv(M):
    det=M[0][0]*M[1][1]-M[0][1]*M[1][0]; return [[M[1][1]/det,-M[0][1]/det],[-M[1][0]/det,M[0][0]/det]],det
Y,_=inv(J(iv.mpf(d),iv.mpf(q))); Y=[[iv.mpf(mpf(t.mid)) for t in row] for row in Y]
f=F(iv.mpf(d),iv.mpf(q)); JX=J(D,Qv); dv=[D-iv.mpf(d),Qv-iv.mpf(q)]
ok=True
for i,(c0,X) in enumerate([(d,D),(q,Qv)]):
    K=iv.mpf(c0)-sum(Y[i][j]*f[j] for j in range(2))+sum(((1 if i==k else 0)-sum(Y[i][j]*JX[j][k] for j in range(2)))*dv[k] for k in range(2))
    inside = K.a>X.a and K.b<X.b; ok&=bool(inside); print('Krawczyk component',i,'inside:',bool(inside))
# slopes with respect to eps=Phi(-sigma) on the whole box
al=(1-D)/2; x=(1-Qv)/al; R,Rb,P,Qy,Pb,Qby=st(x); beta=1/(1-D); m=1/al; ap=rho*cc/(Qv+rho*cc)**2
k=iv.sqrt((1+D)/(1-D)); K1=P*k+Qy/k; Kb=Pb*k+Qby/k
M=[[-P*x*beta, P*m+ap],[R+Rb-(1-D)*Pb*x*beta, -(1+D)*ap+(1-D)*Pb*m]]
Mi,det=inv(M); rhs=[-m*K1, -(1-D)*m*Kb]
dd=Mi[0][0]*rhs[0]+Mi[0][1]*rhs[1]; dq=Mi[1][0]*rhs[0]+Mi[1][1]*rhs[1]
dS=2*R/(1-D)**2*dd-2*D/(1-D)*ap*dq; dP=-dq-(k+1/k)
print('det',mp.nstr(mpf(det.a),8),mp.nstr(mpf(det.b),8)); print('d adverse/d eps in',mp.nstr(mpf(dS.a),10),mp.nstr(mpf(dS.b),10)); print('d participation/d eps in',mp.nstr(mpf(dP.a),10),mp.nstr(mpf(dP.b),10))
print('limit adverse',mp.nstr(mpf((Rb-R).mid),10),'limit participation',mp.nstr(mpf((1-Qv).mid),10))
