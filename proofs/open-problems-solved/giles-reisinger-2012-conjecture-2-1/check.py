#!/usr/bin/env python3
"""Numerical evidence for the lower bound (*) in PROOF.md. Needs numpy and scipy. One process, no Monte Carlo.
With s = T-k and F = sigma(M_r, r <= s; M_T):
  E Var(u(T,x)|F) = p2(T;x,x) - int int p2(s;z,z') K(z,z') dz dz',
  K = Gaussian density of (x-z-mu k, x-z'-mu k), covariance k [[1,rho],[rho,1]],
      times (1 - exp(-2zx/k)) (1 - exp(-2z'x/k)),
evaluated by quadrature of the wedge series for p2. Predicted: of order eps^(2g), eps = sqrt(k),
g = pi/(2 arccos(-rho)). This is a numerical check of the exponent, not a proof."""
# Exact E Var(u(T,x) | M up to T-k, M_T) = p2(T;x,x) - int int p2(T-k;z,z') K2(z,z'->x,x)
import numpy as np
from scipy.special import ive, roots_legendre
def p2(t,x,xp,rho,x0,mu):
    S=np.array([[1,rho],[rho,1]]); w,V=np.linalg.eigh(S); A=V@np.diag(w**-.5)@V.T
    al=np.arccos(-rho)
    y1=A[0,0]*x+A[0,1]*xp; y2=A[1,0]*x+A[1,1]*xp
    s0=A@np.array([x0,x0]); r0=np.hypot(*s0); r=np.hypot(y1,y2)
    e=A[:,0]; th=np.arctan2(y2,y1)-np.arctan2(e[1],e[0])
    assert th.min()>-1e-9 and th.max()<al+1e-9
    tot=0
    for n in range(1,80):
        nu=n*np.pi/al
        tot=tot+ive(nu,r*r0/t)*np.sin(n*np.pi*th/al)*np.sin(n*np.pi/2)
    b=A@np.array([mu,mu])
    gir=np.exp(b[0]*(y1-s0[0])+b[1]*(y2-s0[1])-(b@b)*t/2)
    return np.linalg.det(A)*2/(al*t)*np.exp(-(r-r0)**2/(2*t))*tot*gir
def var(k,y,rho,T=0.5,x0=0.5,mu=0.0,n=160,L=10):
    e=np.sqrt(k); a,w=roots_legendre(n); z=(a+1)/2*(y+L); w=w*(y+L)/2
    Z,Zp=np.meshgrid(z,z,indexing='ij'); W=np.outer(w,w)
    a1=y-Z-mu*e; a2=y-Zp-mu*e
    N2=np.exp(-(a1*a1-2*rho*a1*a2+a2*a2)/(2*(1-rho**2)))/(2*np.pi*np.sqrt(1-rho**2))
    K=N2*(-np.expm1(-2*Z*y))*(-np.expm1(-2*Zp*y))
    P=p2(T,np.array([e*y]),np.array([e*y]),rho,x0,mu)[0]
    Q=np.sum(W*K*p2(T-k,e*Z,e*Zp,rho,x0,mu))   # dz dz' = k dZ dZ', K2 = N2/k
    return P-Q,P
for rho in (0.0,0.2,0.5,0.9):
    g=np.pi/(2*np.arccos(-rho)); print(f"rho={rho} predicted slope 2g={2*g:.4f}")
    for y,mu in ((2.0,0.0),(1.0,0.7)):
        prev=None
        for m in range(4,15,2):
            k=4.0**-m; V,P=var(k,y,rho,mu=mu)
            s="" if prev is None or V<=0 else f" slope in eps {np.log2(prev/V)/2:.4f}"
            print(f"  y={y} mu={mu} k=4^-{m}: EVar={V:.5e} EVar/eps^2g={V/k**g:.5e} EVar/Eu^2={V/P:.3e}{s}"); prev=V
    V1=var(4.0**-8,2.0,rho,n=240,L=12)[0]; print("  refined quadrature k=4^-8:",f"{V1:.5e}")
