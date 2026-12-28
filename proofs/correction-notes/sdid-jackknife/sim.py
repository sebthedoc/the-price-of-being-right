import numpy as np, sys
def proj(v):
    s=np.sort(v)[::-1]; c=np.cumsum(s)-1; k=np.nonzero(s-c/np.arange(1,len(v)+1)>0)[0][-1]
    return np.maximum(v-c[k]/(k+1),0)
def fit(A,b,pen,it=1500):
    A=A-A.mean(0); b=b-b.mean()
    L=np.linalg.norm(A,2)**2+pen; x=np.full(A.shape[1],1/A.shape[1]); y=x; t=1.0
    for k in range(it):
        x1=proj(y-(A.T@(A@y-b)+pen*y)/L); t1=(1+(1+4*t*t)**.5)/2
        y=x1+(t-1)/t1*(x1-x); done=k>50 and np.abs(x1-x).max()<1e-8; x,t=x1,t1
        if done: break
    return x
def run(N,T,m,n,R,default,seed):
    rng=np.random.default_rng(seed); z=1.959963985; rej=0
    for r in range(R):
        Y=rng.standard_normal((N+n,T+m)); C=Y[:N]; tr=Y[N:]
        lam=fit(C[:,:T],C[:,T:].mean(1),0.0)
        d=np.diff(C[:,:T],axis=1); sig2=((d-d.mean())**2).sum()/(N*(T-1))
        z2=((n*m)**.5*sig2) if default else 1e12
        om=fit(C[:,:T].T,tr[:,:T].mean(0),z2*T)
        D=Y[:,T:].mean(1)-Y[:,:T]@lam
        tau=D[N:].mean()-om@D[:N]
        loo=[]
        for j in range(N):
            w=om.copy(); w[j]=0; loo.append(D[N:].mean()-w@D[:N]/w.sum())
        for i in range(n):
            loo.append(np.delete(D[N:],i).mean()-om@D[:N])
        loo=np.array(loo); M=N+n
        V=(M-1)/M*((loo-tau)**2).sum()
        rej+=abs(tau)>z*V**.5
    return rej/R
for a in [(40,20,10,2,3000,True,1),(40,20,10,2,3000,False,1),(200,200,10,2,1000,False,2),(40,20,10,10,2000,True,3)]:
    print("N,T,m,n,R,defaultzeta,seed",a,"size",run(*a),flush=True)
