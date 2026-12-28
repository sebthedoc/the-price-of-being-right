# usage: ver.py alpha d N[,N]   (N may be inf)
exec(open('cert.py').read().replace("al, c, L, R1, R2, d = 1.84, 0.6, 12, 14, 34, float(sys.argv[2])",
     "al, c, L, R1, R2, d = float(sys.argv[1]), 0.5, 12, 22, 44, float(sys.argv[2])").replace("Ns = [int(sys.argv[1])]",
     "Ns = [float(t) for t in sys.argv[3].split(',')]"))
def make(d):
    C = G(d); B = round(9/d)
    w_lo, w_hi = C.wlo, C.whi
    x = C.x[:-1]
    def terms(S, m, j0, j1):
        J = np.arange(j0, j1); i = (C.n0+J)[:, None] + np.arange(-B, B)[None, :]
        ok = (i >= 0) & (i < C.n); ic = np.clip(i, 0, C.n-1)
        f = np.minimum(S[ic], m[:, None]); W = w_hi[C.K-B+np.arange(2*B)]
        p = np.where(ok, f**-al, 0.0)
        v = (p*(rho*f-m[:, None])*W).sum(1); a = (p*(rho*f+m[:, None])*W).sum(1)
        # mass outside the band or the grid: bounded by the maximum of phi_m
        W2 = np.where(ok, 0.0, W[None, :]).sum(1)
        out = (rho-1)*m**(1-al)*(W2 + 2e-30)
        return v + out, a + out
    def H(S, guess=None, its=50):
        J = C.JY+1; res = np.empty(J)
        for j0 in range(0, J, 500):
            j1 = min(J, j0+500)
            if guess is None: lo = np.full(j1-j0, 1e-6); hi = np.full(j1-j0, 1e14)
            else: lo = guess[j0:j1]*0.9; hi = guess[j0:j1]*1.1
            for it in range(its):
                m = np.sqrt(lo*hi); v, _ = terms(S, m, j0, j1)
                lo = np.where(v > 0, m, lo); hi = np.where(v > 0, hi, m)
            res[j0:j1] = hi
        return res
    def check(S, m):
        J = C.JY+1; worst = -1e300
        for j0 in range(0, J, 500):
            j1 = min(J, j0+500); v, a = terms(S, m[j0:j1], j0, j1)
            worst = max(worst, ((v + 1e-11*a)/(1e-11*a)).max())
        return worst <= 0
    def T(S, H_, tail=0):
        g = C.g(H_, tail)
        return g, np.max([C.A(g, N) for N in Ns], axis=0)
    return C, x, H, check, T
def fix(C, x, S):
    r = round((R1+L)/C.d)
    S = np.maximum.accumulate(S); S[r:] = S[r]*np.exp(c*(x[r:]-x[r])); return S/S[C.n0]
S = None
for step, its in ((0.05, 60), (0.02, 40), (d, 16)):
    C, x, H, check, T = make(step)
    r = round((R1+L)/step)
    S = np.exp(c*np.maximum(x, 0)) if S is None else np.exp(np.interp(x, xo, np.log(S)))
    S = fix(C, x, S); h = None
    for it in range(its):
        h = H(S, h, 50 if h is None else 14); g, TS = T(S, h); q = TS[1:]/S
        if it == its-1: break
        S = fix(C, x, 0.3*S + 0.7*TS[:-1]/np.median(q[:r]))
    print('d', step, 'max TS/S below R1', q[:r].max(), flush=True); xo = x
# ---- certification on the finest grid ----
m = h*(1+1e-9)
assert check(S, m), 'H bound failed'
# analytic tail: H*(y) <= K e^{cy} for y >= Y1
a1 = arb(al); r_ = a1/(a1-1); cc = arb(c)
def seg(t, lo, hi): return (arb(t)*t/2).exp()*(Phi_a(hi-t)-Phi_a(lo-t))
def E(k):
    w0 = -k.log()/cc; w1 = arb(R1-Y1)
    assert bool(w0 > w1)
    return ((r_-1)*(1-Phi_a(w0)) + r_*k**(1-a1)*seg(cc*(1-a1), w1, w0) - k**(-a1)*seg(-cc*a1, w1, w0) + (r_-1)*Phi_a(w1))
lo, hi = 0.05, 1.0
for it in range(50):
    mid = (lo+hi)/2
    if bool(E(arb(mid)) <= 0): lo = mid
    else: hi = mid
k = arb(lo); assert bool(E(k) <= 0)
r = round((R1+L)/d)
Bc = arb(float(S[r]))*(-cc*R1).exp(); K = Bc/k
tail = np.array([up(K*(cc*cc/2+cc*arb(float(t))).exp()*Phi_a(arb(float(t))+cc-Y1)) for t in C.x])
g, TS = T(S, m, tail); q = TS[1:]/S*(1+1e-9)
n0 = C.n0
I0 = g[1:n0+1].sum()*d*(1+1e-9)
left = max(((L*g[0]/N + (1-1/N)*(I0+g[0]/L))/(L*S[0]))*(1+1e-9) for N in Ns)
HY = arb(float(m[C.JY])); I = arb(float(g[n0+1:].sum()*d*(1+1e-9)))
den = Bc*(cc*R2).exp(); right = 0
for N in Ns:
    iN = arb(0) if N == float('inf') else 1/arb(N)
    e = HY*Phi_a(arb(Y1-R2))*1/den + (1-iN)*I/(R2*den) + (K/Bc)*(cc*cc/2).exp()*(iN+(1-iN)/(cc*R2))
    right = max(right, up(e))
print('q by x', [(v, round(float(q[C.n0+round(v/d)]),5)) for v in (-6,-1,0,1,3,8,13,18,22,30)])
print('alpha', al, 'N', Ns, 'd', d, 'mu: cells', q.max(), 'at x', x[q.argmax()], 'left', left, 'right', right, 'k', lo)
print('CERTIFIED' if max(q.max(), left, right) < 1 else 'NOT certified')
np.save('cert-S-%s-%s.npy' % (sys.argv[1], sys.argv[3]), S)
