#!/usr/bin/env python3
"""Certificate for Theorem A (a correlated equilibrium above every Nash equilibrium).

  python3 t7_check.py              standard library only, one thread, a few minutes. Parts:
                                   [certified] Theorem A at four parameter sets (interval arithmetic with
                                   outward rounding, continuous prices); [exact] the 3x3 example (rationals);
                                   [floating point] the published ketchup estimate, single products.
  python3 t7_check.py --numerics   extra floating point grid and multiproduct computations (numpy, scipy).

Any failed check ends the run with exit status 1.

Model. Two firms, one product each, cost 0. Consumer types k = 1, 2: weight w_k, price coefficient a_k,
mean utility d_k; a = (1, a2), d = (0, 2), w = (w1, 1-w1). With e_k = exp(d_k - a_k p), f_k = exp(d_k - a_k q),
z_k = e_k/(1+e_k+f_k), r_k = f_k/(1+e_k+f_k), a firm charging p against q earns u(p,q) = p sum_k w_k z_k.
"""
import math, sys
from fractions import Fraction as Fr
from itertools import combinations

INF = math.inf
def require(cond, msg):
    if not cond:
        print("FAILED:", msg); sys.exit(1)

# ----------------------------------------------------------------- interval arithmetic
# math.exp and math.log are within 1 ulp on the platforms used; every result is widened by 2 ulp.
def dn(x): return math.nextafter(math.nextafter(x, -INF), -INF)
def up(x): return math.nextafter(math.nextafter(x, INF), INF)
class I:
    __slots__ = ("l", "h")
    def __init__(s, l, h=None): s.l = l; s.h = l if h is None else h
    def __add__(s, o):
        if type(o) is not I: o = I(o)
        return I(dn(s.l+o.l), up(s.h+o.h))
    __radd__ = __add__
    def __neg__(s): return I(-s.h, -s.l)
    def __sub__(s, o):
        if type(o) is not I: o = I(o)
        return I(dn(s.l-o.h), up(s.h-o.l))
    def __rsub__(s, o): return I(o) - s
    def __mul__(s, o):
        if type(o) is not I: o = I(o)
        v = (s.l*o.l, s.l*o.h, s.h*o.l, s.h*o.h)
        return I(dn(min(v)), up(max(v)))
    __rmul__ = __mul__
    def __truediv__(s, o):
        if type(o) is not I: o = I(o)
        require(o.l > 0 or o.h < 0, "interval division by an interval containing 0")
        return s * I(dn(1/o.h), up(1/o.l))
    def __rtruediv__(s, o): return I(o) / s
    def mid(s): return 0.5*(s.l+s.h)
    def mag(s): return max(abs(s.l), abs(s.h))
    def __repr__(s): return "[%.10f, %.10f]" % (s.l, s.h)
def iexp(x): return I(max(0.0, dn(math.exp(x.l))), up(math.exp(x.h)))
def ilog(x): return I(dn(math.log(x.l)), up(math.log(x.h)))
def isum(it):
    t = I(0)
    for v in it: t = t + v
    return t
def rat(fr): return I(dn(float(fr)), up(float(fr)))
def pct(x):
    """100x rounded DOWN to three decimals, for lines that say 'at least'"""
    v = math.floor(Fr(x)*100000); return "%d.%03d" % (v//1000, v % 1000)

# ----------------------------------------------------------------- the game
def frac(x, y):                       # x/(1+x+y) over boxes x,y >= 0: increasing in x, decreasing in y
    lo = I(x.l)/(1+I(x.l)+I(y.h)); hi = I(x.h)/(1+I(x.h)+I(y.l))
    return I(max(0.0, lo.l), hi.h)

class Game:
    def __init__(s, w1, a2):
        s.a = (1, a2); s.d = (0, 2); s.w1 = w1
        s.W = (rat(w1), rat(1-w1)); s.fw = (float(w1), float(1-w1))
    def parts(s, p, q):
        for k in (0, 1):
            a = s.a[k]
            e = iexp(s.d[k]-a*p); f = iexp(s.d[k]-a*q)
            yield s.W[k], a, frac(e, f), frac(f, e)
    def u(s, p, q):   return p*isum(W*z for W, a, z, r in s.parts(p, q))
    def up(s, p, q):  return isum(W*z*(1-a*p*(1-z)) for W, a, z, r in s.parts(p, q))           # du/dp
    def upp(s, p, q): return isum(W*a*z*(1-z)*(a*p*(1-2*z)-2) for W, a, z, r in s.parts(p, q))  # d2u/dp2
    def uq(s, p, q):  return p*isum(W*a*z*r for W, a, z, r in s.parts(p, q))                  # du/dq
    def upq(s, p, q): return isum(W*a*z*r*(1-a*p*(1-2*z)) for W, a, z, r in s.parts(p, q))     # d2u/dpdq
    def everything(s, p, q):
        u = up_ = uq = upp = upq = I(0)
        for W, a, z, r in s.parts(p, q):
            Wz = W*z; Wazr = W*a*z*r; ap = a*p
            u = u+Wz; up_ = up_+Wz*(1-ap*(1-z)); upp = upp+Wz*a*(1-z)*(ap*(1-2*z)-2)
            uq = uq+Wazr; upq = upq+Wazr*(1-ap*(1-2*z))
        return p*u, up_, p*uq, upp, upq
    def cs(s, p, q):                                                                           # consumer surplus
        return isum(W*ilog(1+iexp(s.d[k]-s.a[k]*p)+iexp(s.d[k]-s.a[k]*q))/s.a[k] for k, W in enumerate(s.W))
    # floating point versions, used only to guess what is then proved
    def fu(s, p, q):
        t = 0.0
        for k in (0, 1):
            e = math.exp(s.d[k]-s.a[k]*p); f = math.exp(s.d[k]-s.a[k]*q); t += s.fw[k]*e/(1+e+f)
        return p*t
    def fup(s, p, q):
        t = 0.0
        for k in (0, 1):
            e = math.exp(s.d[k]-s.a[k]*p); f = math.exp(s.d[k]-s.a[k]*q); z = e/(1+e+f)
            t += s.fw[k]*z*(1-s.a[k]*p*(1-z))
        return t
    def fbest(s, q, lo, hi):
        i = max(range(101), key=lambda i: s.fu(lo+(hi-lo)*i/100, q))
        a, b = max(lo, lo+(hi-lo)*(i-1)/100), min(hi, lo+(hi-lo)*(i+1)/100)
        for _ in range(45):
            m = .5*(a+b)
            if s.fup(m, q) > 0: a = m
            else: b = m
        return a

# ----------------------------------------------------------------- F1: never a best reply
def holds(g, reason, P, iv):
    """reason valid for all own prices in P and all rival prices in the interval iv"""
    st = [iv]; n = 0
    while st:
        lo, hi = st.pop(); n += 1
        if n > 200000: return False
        q = I(lo, hi)
        if reason == "inc": ok = g.up(P, q).l > 0
        elif reason == "dec": ok = g.up(P, q).h < 0
        else: ok = g.u(P, q).h < g.u(I(reason), q).l
        if ok: continue
        m = 0.5*(lo+hi) if hi < INF else 2*lo+1
        if not (lo < m < hi) or hi-lo < 1e-6: return False
        st += [(lo, m), (m, hi)]
    return True

def eliminate(g, piece, R, tests):
    """prove: no price in piece is a best reply to any belief on the union R of rival price intervals.
    Each sub-piece gets one reason valid for every rival price in R, so it survives averaging."""
    qs = []
    for lo, hi in R:
        h2 = hi if hi < INF else lo+20
        qs += [lo+(h2-lo)*j/8 for j in range(9)]
    st = [piece]; n = 0
    while st:
        a, b = st.pop(); n += 1
        require(n < 100000, "too many pieces")
        pm = 0.5*(a+b)
        cands = []
        if all(g.fup(pm, q) > 0 for q in qs): cands.append("inc")
        if all(g.fup(pm, q) < 0 for q in qs): cands.append("dec")
        cands += [t for t in tests if all(g.fu(t, q) > g.fu(pm, q) for q in qs)]
        if not any(all(holds(g, c, I(a, b), iv) for iv in R) for c in cands):
            require(b-a > 1e-6, "cannot eliminate price piece %r" % ((a, b),))
            st += [(a, pm), (pm, b)]
    return n

def hull(g, qs, pad_l, pad_h):
    lo = [g.fbest(q, 0.02, 0.8) for q in qs]; hi = [g.fbest(q, 0.8, 1.9) for q in qs]
    return [(min(lo)-pad_l, max(lo)+pad_l), (min(hi)-pad_h, max(hi)+pad_h)]

def price_boxes(g):
    """three nested pairs of boxes (guessed in floating point, proved by eliminate)"""
    first = hull(g, [j*0.02 for j in range(151)]+[5.0, 10.0, 60.0], 0.01, 0.03)
    second = hull(g, [B[0]+(B[1]-B[0])*j/20 for B in first for j in range(21)], 0.004, 0.012)
    third = hull(g, [B[0]+(B[1]-B[0])*j/20 for B in second for j in range(21)], 0.0012, 0.004)
    return [first, second, third]

def F1(g):
    boxes = price_boxes(g)
    # prices above 3: u(p,q) <= sum w p exp(d - a p), decreasing for p >= 1, and u(t,q) >= u(t,0)
    tail = isum(W*3*iexp(I(g.d[k]-3*g.a[k])) for k, W in enumerate(g.W))
    require(tail.h < g.u(I(1.17), I(0)).l, "tail")
    R = [(0.0, INF)]; total = 0
    for box in boxes:
        tests = sorted(set([.1, .15, .19, .25, .4, .7, 1.0, 1.19, 1.3] +
                  [g.fbest(q, lo, hi) for q in (0.0, .175, .2, .35, .42, 1.17, 9.0) for lo, hi in ((.02, .8), (.8, 1.9))]))
        for piece in ((0.0, box[0][0]), (box[0][1], box[1][0]), (box[1][1], 3.0)):
            total += eliminate(g, piece, R, tests)
        R = list(box)
    for inner, outer in zip(boxes[2], boxes[1]):
        require(outer[0] <= inner[0] and inner[1] <= outer[1], "boxes nested")
    return boxes[-1][0], boxes[-1][1], total

# ----------------------------------------------------------------- helpers on boxes
def pieces(B, n):
    a, b = B
    return [I(a+(b-a)*i/n, b if i == n-1 else a+(b-a)*(i+1)/n) for i in range(n)]
def forall(test, boxes, what, minw=1e-7):
    st = [list(boxes)]; n = 0
    while st:
        b = st.pop(); n += 1
        require(n < 400000, "box limit: " + what)
        if test(*[I(*x) for x in b]): continue
        i = max(range(len(b)), key=lambda j: b[j][1]-b[j][0]); lo, hi = b[i]
        require(hi-lo > minw, "not true: " + what)
        m = 0.5*(lo+hi)
        st.append(b[:i]+[(lo, m)]+b[i+1:]); st.append(b[:i]+[(m, hi)]+b[i+1:])

def val(g, p, belief): return isum(pr*g.u(p, q) for pr, q in belief)
def best(g, B, belief):
    """enclosure of the maximiser of expected profit in B; needs F2 (concavity on B with margin 0.001)"""
    f = lambda x: isum(pr*g.up(I(x), q) for pr, q in belief)
    a, b = B[0]-1e-3, B[1]+1e-3
    require(f(a).l > 0 and f(b).h < 0, "no interior maximum in %r" % (B,))
    for _ in range(60):
        m = 0.5*(a+b); v = f(m)
        if v.l > 0: a = m
        elif v.h < 0: b = m
        else: break
    mid = 0.5*(a+b)
    for k in range(48, 8, -1):
        e = 2.0**(-k)
        if f(mid-e).l > 0 and f(mid+e).h < 0: return I(mid-e, mid+e)
    return I(a, b)

# ----------------------------------------------------------------- Krawczyk: all mixed-mixed equilibria
def system(g, X, jacobian):
    """X = (x1,y1,m1,x2,y2,m2): low price, high price, probability of the low price, for both firms.
    Equations per firm against the rival's mix: du/dp = 0 at x and at y, and u(x) - u(y) = 0."""
    F = [None]*6; J = [[I(0)]*6 for _ in range(6)]
    for i in (0, 1):
        o, r = 3*i, 3*(1-i)
        x, y, xr, yr, m = X[o], X[o+1], X[r], X[r+1], X[r+2]
        xx, xy, yx, yy = g.everything(x, xr), g.everything(x, yr), g.everything(y, xr), g.everything(y, yr)
        n = 1-m
        F[o] = m*xx[1]+n*xy[1]
        F[o+1] = m*yx[1]+n*yy[1]
        F[o+2] = m*(xx[0]-yx[0])+n*(xy[0]-yy[0])
        if jacobian:
            J[o][o] = m*xx[3]+n*xy[3]; J[o][r] = m*xx[4]; J[o][r+1] = n*xy[4]; J[o][r+2] = xx[1]-xy[1]
            J[o+1][o+1] = m*yx[3]+n*yy[3]; J[o+1][r] = m*yx[4]; J[o+1][r+1] = n*yy[4]; J[o+1][r+2] = yx[1]-yy[1]
            J[o+2][o] = F[o]; J[o+2][o+1] = -F[o+1]
            J[o+2][r] = m*(xx[2]-yx[2]); J[o+2][r+1] = n*(xy[2]-yy[2])
            J[o+2][r+2] = (xx[0]-yx[0])-(xy[0]-yy[0])
    return F, J

def inverse(M):
    n = len(M); A = [r[:]+[float(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[p][c]) < 1e-14: return None
        A[c], A[p] = A[p], A[c]; v = A[c][c]; A[c] = [t/v for t in A[c]]
        for r in range(n):
            if r != c:
                f = A[r][c]; A[r] = [s-f*t for s, t in zip(A[r], A[c])]
    return [r[n:] for r in A]

def krawczyk(g, X):
    """one step. Returns (None, False) if X holds no solution, else (contracted box, proved), where
    proved means K(X) lies in the interior of X: then X holds exactly one solution."""
    c = [I(v.mid()) for v in X]
    Fc = system(g, c, False)[0]; J = system(g, X, True)[1]
    d = [X[j]-c[j] for j in range(6)]
    for i in range(6):
        mv = Fc[i]+isum(J[i][j]*d[j] for j in range(6))
        if mv.l > 0 or mv.h < 0: return None, False
    C = inverse([[J[i][j].mid() for j in range(6)] for i in range(6)])
    if C is None: return X, False
    K = []
    for i in range(6):
        v = c[i]-isum(C[i][k]*Fc[k] for k in range(6))
        for j in range(6):
            v = v+((1.0 if i == j else 0.0)-isum(C[i][k]*J[k][j] for k in range(6)))*d[j]
        K.append(v)
    proved = all(X[i].l < K[i].l and K[i].h < X[i].h for i in range(6))
    new = []
    for i in range(6):
        lo, hi = max(K[i].l, X[i].l), min(K[i].h, X[i].h)
        if lo > hi: return None, False
        new.append(I(lo, hi))
    return new, proved

def all_mixed(g, L, H):
    scale = [L[1]-L[0], H[1]-H[0], 1.0]*2
    st = [[I(*L), I(*H), I(0.0, 1.0), I(*L), I(*H), I(0.0, 1.0)]]; found = []; n = 0
    while st:
        X = st.pop(); n += 1
        require(n < 1500000, "Krawczyk box limit")
        proved = False
        for it in range(12):
            if X[0].l > X[3].h: X = None; break              # the firms can be swapped: take x1 <= x2
            before = sum(v.h-v.l for v in X)
            X2, pr = krawczyk(g, X); proved = proved or pr
            if X2 is None: X = None; break
            X = X2
            if sum(v.h-v.l for v in X) > 0.7*before: break
        if X is None: continue
        w = [(X[i].h-X[i].l)/scale[i] for i in range(6)]
        if proved and max(w) < 1e-7: found.append(X); continue
        k = max(range(6), key=lambda i: w[i])
        require(w[k] > 1e-10, "unresolved box")
        m = X[k].l+0.5003*(X[k].h-X[k].l)
        st.append(X[:k]+[I(X[k].l, m)]+X[k+1:]); st.append(X[:k]+[I(m, X[k].h)]+X[k+1:])
    clusters = []
    for s in found:
        for c in clusters:
            if all(s[i].l <= c[i].h+1e-6 and c[i].l <= s[i].h+1e-6 for i in range(6)):
                c[:] = [I(min(s[i].l, c[i].l), max(s[i].h, c[i].h)) for i in range(6)]; break
        else: clusters.append(list(s))
    for c in clusters:            # one solution per cluster: a slightly larger box passes the test
        wide = [I(c[i].l-1e-7*scale[i], c[i].h+1e-7*scale[i]) for i in range(6)]
        require(krawczyk(g, wide)[1], "uniqueness in a cluster")
        sw = c[3:]+c[:3]          # firms exchanged: also a solution, inside the same box, so the same one
        require(all(wide[i].l <= sw[i].l and sw[i].h <= wide[i].h for i in range(6)), "symmetric solution")
    return clusters, n

# ----------------------------------------------------------------- Theorem A for one parameter set
def theorem_A(w1, a2, show=False):
    g = Game(w1, a2)
    print("\n[certified] price coefficients (1, %d), weight of type 1 = %s" % (a2, w1))
    L, H, n = F1(g)
    print("  F1  every price used in a NE or CE, and every best reply to a belief on L and H, lies in L=(%.5f, %.5f) or H=(%.5f, %.5f)" % (L+H))
    for P in (L, H):
        for Q in (L, H):
            forall(lambda p, q: g.upp(p, q).h < 0, [(P[0]-1e-3, P[1]+1e-3), Q], "F2 concavity")
    print("  F2  profit strictly concave in own price on L and H (margin 0.001), rival in L or H")
    forall(lambda x, y, q: g.uq(x, q).l > g.uq(y, q).h, [L, H, L], "F3")
    print("  F3  D(q) = max_L u(.,q) - max_H u(.,q) increases on L")
    def D(q):
        b = [(I(1), I(q))]
        return val(g, best(g, L, b), b) - val(g, best(g, H, b), b)
    lo, hi = L
    require(D(lo).h < 0 < D(hi).l, "sign of D")
    for _ in range(60):
        m = 0.5*(lo+hi); v = D(m)
        if v.h < 0: lo = m
        elif v.l > 0: hi = m
        else: break
    mid = 0.5*(lo+hi); q = None
    for k in range(45, 8, -1):
        e = 2.0**(-k)
        if D(mid-e).h < 0 and D(mid+e).l > 0: q = I(mid-e, mid+e); break
    require(q is not None, "q*")
    sure = [(I(1), q)]
    h = best(g, H, sure); l = best(g, L, sure)
    require(all(L[0] <= v.l and v.h <= L[1] for v in (q, l)) and H[0] <= h.l and h.h <= H[1], "q*, l(q*) in L, H* in H")
    print("      q* =", q, " H* =", h, " l(q*) =", l)
    forall(lambda x: g.up(I(q.h), x).l > 0, [H], "l(h) > q*")
    forall(lambda x: g.up(x, x).h < 0, [(q.l, L[1])], "l(x) < x")
    for c in pieces(H, 1500):                       # u(l(q*), c) > max_H u(., c)
        m = I(g.fbest(c.mid(), H[0], H[1])); require(H[0] <= m.l <= H[1], "tangent point in H")
        top = g.u(m, c) + I(g.up(m, c).mag())*(I(H[1])-H[0])       # tangent bound, profit concave on H
        require(g.u(l, c).l > top.h, "g > 0 on H")
    print("  F4  l(h) > q* for h in H; l(x) < x for x in [q*, %.5f]; u(l(q*), h) > max_H u(., h) for h in H" % L[1])

    # the correlated equilibrium
    a, b = g.up(q, q), g.up(q, h)
    require(a.h < 0 < b.l, "signs for lambda")
    lam = b/(b-a); mix = [(lam, q), (1-lam, h)]
    margin = val(g, q, mix) - val(g, best(g, H, mix), mix)
    require(margin.l > 0 and 0 < lam.l and lam.h < 1, "CE obedience")
    y = (1-lam)/(2-lam); x = 1-2*y
    ce = (q + (1-lam)*h)/(2-lam)
    cs_ce = x*g.cs(q, q) + 2*y*g.cs(q, h)
    print("  CE  lambda =", lam, " P(q*,q*) =", x, " P(q*,H*) = P(H*,q*) =", y)
    print("      told q*: gain over the best high price", margin)
    print("      mean price", ce, " consumer surplus", cs_ce)
    if show:
        print("      hand check values (p, q: u, du/dp):")
        for nm, p in (("q*", q), ("H*", h)):
            for nm2, r in (("q*", q), ("H*", h)):
                print("        (%s,%s): u = %.10f  du/dp = %.10f" % (nm, nm2, g.u(p, r).mid(), g.up(p, r).mid()))

    # Nash equilibria.  One firm sure (price q*), the other mixes l(q*) and H*
    a, b = g.up(q, l), g.up(q, h)
    require(a.h < 0 < b.l, "signs, asymmetric")
    m = b/(b-a); mix_i = [(m, l), (1-m, h)]
    slack = val(g, q, mix_i) - val(g, best(g, H, mix_i), mix_i)
    require(0 < m.l and m.h < 1, "probability, asymmetric")
    require(slack.l > 0 or slack.h < 0, "sign of the sure firm's margin")
    exists = slack.l > 0
    if exists:
        price_a = (q + m*l + (1-m)*h)/2
        cs_a = m*g.cs(q, l) + (1-m)*g.cs(q, h)
        print("  NE  (asymmetric, two of them) sure q*; rival: l(q*) w.p.", m, ", else H*; sure firm's margin", slack)
        print("      mean price", price_a, " surplus", cs_a)
    else:
        print("  NE  no asymmetric equilibrium: against the only candidate mix the sure firm gains by a high price,")
        print("      its margin is", slack, "(rival: l(q*) w.p.", m, ")")
    sols, n = all_mixed(g, L, H)
    require(len(sols) == 1, "expected exactly one mixed-mixed solution, got %d" % len(sols))
    s = sols[0]
    require(all(0 < s[i].l and s[i].h < 1 for i in (2, 5)), "probabilities interior")
    price_s = (s[2]*s[0]+(1-s[2])*s[1]+s[5]*s[3]+(1-s[5])*s[4])/2
    cs_s = (s[2]*s[5]*g.cs(s[0], s[3]) + s[2]*(1-s[5])*g.cs(s[0], s[4])
            + (1-s[2])*s[5]*g.cs(s[1], s[3]) + (1-s[2])*(1-s[5])*g.cs(s[1], s[4]))
    print("  NE  (both mix) exactly one solution in L x H x [0,1], both firms: (%d boxes)" % n)
    print("      low %.9f  high %.9f  probability of low %.9f" % (s[0].mid(), s[1].mid(), s[2].mid()))
    print("      second firm: low %.9f  high %.9f  probability %.9f" % (s[3].mid(), s[4].mid(), s[5].mid()))
    print("      mean price", price_s, " surplus", cs_s)
    top = max(price_a.h, price_s.h) if exists else price_s.h
    low_cs = min(cs_a.l, cs_s.l) if exists else cs_s.l
    cs0 = g.cs(I(0), I(0))
    excess = ((I(ce.l)-I(top))/I(top)).l; harm = ((I(low_cs)-I(cs_ce.h))/(I(cs0.h)-I(low_cs))).l
    require(excess > 0.01 and harm > 0, "gap")
    print("  RESULT exactly %s; CE mean price exceeds %s by >= %s%%" %
          ("three Nash equilibria" if exists else "one Nash equilibrium", "all of them" if exists else "it", pct(excess)))
    print("         extra consumer harm over every Nash equilibrium >= %s%%  (surplus at cost %.9f)" % (pct(harm), cs0.mid()))

# ----------------------------------------------------------------- 3x3, valid for the exact logit profits
def finite_robust():
    """Statement S: every payoff matrix within 1/2 of U (in units of 1e-6), hence the exact logit profits
    (checked above to lie there). Each line is the worst case over that box, in exact rationals."""
    U = [[56150, 56449, 78347], [56139, 56439, 78491], [56350, 56394, 74635]]
    h = Fr(1, 2)
    lo = lambda i, k, j: (U[i][j]-h) - (U[k][j]+h)          # smallest A[i][j]-A[k][j]
    hi = lambda i, k, j: (U[i][j]+h) - (U[k][j]-h)          # largest
    # CE (15,1,1)/17 on (.177,.177), (.177,1.167), (1.167,.177)
    require(15*lo(0,1,0)+lo(0,1,2) > 0, "S: told .177, against .179")
    require(15*lo(0,2,0)+lo(0,2,2) > 0, "S: told .177, against 1.167")
    require(lo(2,0,0) > 0 and lo(2,1,0) > 0, "S: told 1.167")
    ce = (16*Fr(177,1000)+Fr(1167,1000))/17
    # every Nash equilibrium: the bounds used in the hand proof
    c0 = hi(2,0,0)/(hi(2,0,0)-hi(2,0,2))                    # rival's weight on 1.167 above this: never 1.167
    require(hi(2,0,1) < 0 < hi(2,0,0) and hi(2,0,2) < 0, "S: signs")
    case_a = Fr(177,1000)+Fr(2,1000)+Fr(990,1000)*c0
    require(lo(0,1,0) > 0 and lo(0,1,1) > 0 and hi(0,1,2) < 0, "S: signs of .177 minus .179")
    s = hi(0,1,0)/(hi(0,1,0)-hi(0,1,2))
    case_b = (Fr(177,1000)+Fr(990,1000)*s + Fr(179,1000))/2
    top = max(case_a, case_b)
    require(ce > top, "S: gap")
    print("  S   any payoffs within 1/2 of these (so also the exact logit profits): (15,1,1)/17 is a CE with mean price")
    print("      %s = %.6f; every Nash mean price is at most %.6f (cases %.6f, %.6f); excess >= %s%%" %
          (ce, float(ce), float(top), float(case_a), float(case_b), pct((ce-top)/top)))
    g = Game(Fr(1, 3), 12)
    P = [Fr(177,1000), Fr(179,1000), Fr(1167,1000)]
    u = lambda i, j: g.u(rat(P[i]), rat(P[j]))
    v = 434*(u(0,0)-u(1,0)) + 33*(u(0,2)-u(1,2))
    require(v.h < 0, "expected: the integer-game CE fails with exact profits")
    print("      note: the law (434,33,33)/500 of the rounded game is NOT a CE with exact profits (slack %.2e < 0)" % (v.mid()/467))

# ----------------------------------------------------------------- 3x3 example, exact rationals
def finite_example():
    print("\n[exact] 3x3 game: prices {0.177, 0.179, 1.167}")
    P = [Fr(177, 1000), Fr(179, 1000), Fr(1167, 1000)]
    U = [[56150, 56449, 78347], [56139, 56439, 78491], [56350, 56394, 74635]]
    g = Game(Fr(1, 3), 12)
    for i in range(3):
        for j in range(3):
            v = g.u(rat(P[i]), rat(P[j]))*1000000
            require(U[i][j]-0.5 < v.l and v.h < U[i][j]+0.5, "payoff is not the rounded profit")
    print("  payoffs (profit x 1e6, rounded; checked by intervals):", U)
    U = [[Fr(v) for v in r] for r in U]
    def solve(M):
        n = len(M)
        for c in range(n):
            p = next((r for r in range(c, n) if M[r][c] != 0), None)
            if p is None: return None
            M[c], M[p] = M[p], M[c]
            for r in range(n):
                if r != c and M[r][c] != 0:
                    f = M[r][c]/M[c][c]; M[r] = [x-f*y for x, y in zip(M[r], M[c])]
        return [M[i][n]/M[i][i] for i in range(n)]
    pay = lambda y: [sum(U[i][j]*y[j] for j in range(3)) for i in range(3)]
    def mix(S, T):               # mixed strategy on T making all of S equally good and best
        M = [[U[a][t] for t in T]+[Fr(-1), Fr(0)] for a in S] + [[Fr(1)]*len(T)+[Fr(0), Fr(1)]]
        r = solve(M)
        if r is None or min(r[:len(T)]) < 0: return None
        y = [Fr(0)]*3
        for t, v in zip(T, r): y[t] = v
        return y if max(pay(y)) <= r[len(T)] else None
    for j in range(3):           # nondegeneracy: a mixed strategy with support k has at most k best replies
        col = sorted(U[i][j] for i in range(3))
        require(col[-1] > col[-2], "tie")
    for T in combinations(range(3), 2):
        roots = []
        for a, b in ((0, 1), (0, 2)):
            x = U[a][T[0]]-U[b][T[0]]; y = U[a][T[1]]-U[b][T[1]]
            require(x != y, "parallel payoffs")
            roots.append(y/(y-x))
        require(roots[0] != roots[1] or not 0 <= roots[0] <= 1, "degenerate")
    nes = []
    for k in (1, 2, 3):
        for S in combinations(range(3), k):
            for T in combinations(range(3), k):
                y, x = mix(S, T), mix(T, S)
                if x and y and (x, y) not in nes: nes.append((x, y))
    price = lambda mu: sum(mu[i][j]*(P[i]+P[j])/2 for i in range(3) for j in range(3))
    vals = [price([[x[i]*y[j] for j in range(3)] for i in range(3)]) for x, y in nes]
    require(len(nes) == 3, "three equilibria")
    for (x, y), v in zip(nes, vals):
        print("  Nash equilibrium", [str(t) for t in x], [str(t) for t in y], "mean price %.7f" % v)
    b = Fr(33, 500)
    mu = [[1-2*b, 0, b], [0, 0, 0], [b, 0, 0]]
    require(sum(sum(r) for r in mu) == 1 and min(min(r) for r in mu) >= 0, "distribution")
    for i in range(3):
        for d in range(3):
            require(sum(mu[i][j]*(U[d][j]-U[i][j]) for j in range(3)) <= 0, "row obedience")
            require(sum(mu[j][i]*(U[d][j]-U[i][j]) for j in range(3)) <= 0, "column obedience")
    require(price(mu) == Fr(12117, 50000) and price(mu) > max(vals), "finite gap")
    print("  correlated equilibrium P(0.177,0.177)=217/250, P(0.177,1.167)=P(1.167,0.177)=33/500")
    print("  mean price 12117/50000 = %.5f exceeds the highest Nash mean price %.7f by %.3f%%" %
          (price(mu), max(vals), 100*(price(mu)/max(vals)-1)))

def main():
    finite_example(); finite_robust(); sys.stdout.flush()
    for w1, a2, show in ((Fr(1, 3), 12, True), (Fr(4045, 10000), 10, False),
                         (Fr(5085, 10000), 8, False), (Fr(578, 1000), 7, False)):
        theorem_A(w1, a2, show); sys.stdout.flush()

# ================= published estimate (floating point, not certified) =========
EST = {"2-segment": ([.69, .31], [.5746, 2.8216],
        {"H32": [.09, 7.18], "U32": [-.49, 7.05], "H28": [.40, 6.68], "H44": [-1.12, 5.91]}),
       "3-segment": ([.33, .37, .30], [.4458, .9446, 2.1414],
        {"H32": [-.65, 1.88, 3.65], "U32": [-.67, -.27, 5.39], "H28": [.05, 1.92, 1.64], "H44": [-1.09, -1.03, 3.45]})}
def published():
    print("\n[floating point] published ketchup estimate (prices in cents per ounce): iterate best-reply intervals")
    wholesale = {"H32": 2.9, "U32": 2.9, "H28": 3.1, "H44": 2.3}
    worst = 0; peaks_max = 0
    for name, (w, a, D) in EST.items():
        for store in (.91, -.65):
            for label, cost in (("wholesale", wholesale), ("0", 0), ("1", 1), ("2", 2)):
                for h in ("H32", "H28", "H44"):
                    c = [cost[h], cost["U32"]] if isinstance(cost, dict) else [cost, cost]
                    d = [[x+store for x in D[h]], [x+store for x in D["U32"]]]
                    def deriv(i, p, q):
                        s = g = 0.0
                        for k in range(len(w)):
                            e = math.exp(d[i][k]-a[k]*p); f = math.exp(d[1-i][k]-a[k]*q); Z = 1+e+f
                            s += w[k]*e/Z; g += w[k]*a[k]*e*(1+f)/Z**2
                        return s-(p-c[i])*g
                    def br(i, q):
                        lo, hi = c[i], 40.0
                        for _ in range(45):
                            m = .5*(lo+hi)
                            if deriv(i, m, q) > 0: lo = m
                            else: hi = m
                        return lo
                    box = [[c[0], 40.0], [c[1], 40.0]]
                    for it in range(60):
                        old = [b[:] for b in box]
                        for i in (0, 1):
                            l, u_ = box[1-i]
                            n_ = 400 if it < 2 else 40
                            v = [br(i, l+(u_-l)*j/n_) for j in range(n_+1)]
                            box[i] = [min(v), max(v)]
                        if max(b[1]-b[0] for b in box) < 1e-9: break
                    for i in (0, 1):   # one peak in own price?
                        for q in (c[1-i], box[1-i][0], 6.0, 40.0):
                            sg = [deriv(i, c[i]+j*.02, q) > 0 for j in range(1000)]
                            peaks_max = max(peaks_max, sum(x != y for x, y in zip(sg, sg[1:])))
                    width = max(b[1]-b[0] for b in box); worst = max(worst, width)
                    if h == "H32": print("  %s store %+.2f cost %-9s %s vs Hunts32: prices %.4f, %.4f  width %.1e" %
                                         (name, store, label, h, box[0][0], box[1][0], width))
    print("  48 cases (three Heinz sizes, each against Hunts 32): largest final width %.1e cents," % worst)
    print("  largest number of sign changes of the profit derivative %d (1 = one peak)" % peaks_max)
    require(worst < 1e-6 and peaks_max == 1, "published case not reduced to a point")

# ================= extra numerics (needs numpy and scipy): --numerics ==========
def grid_game(prof, boxes, n, rounds):
    """Multiproduct game on product grids.  Iterated strict dominance by pure strategies (exact for
    the grid game), then re-grid the hull of the survivors plus one step and repeat (the re-gridding
    is a heuristic).  Returns the last survivors and their payoffs."""
    import numpy as np
    def mesh(box, m):
        g = [np.linspace(l, h, m) for l, h in box]
        return np.array(np.meshgrid(*g, indexing="ij")).reshape(len(box), -1).T
    def keep_rows(M):
        order = np.argsort(-M.sum(1)); alive = np.ones(len(M), bool)
        for t in order:                      # strongest candidates first
            if alive[t]:
                alive &= ~np.all(M[t] > M+1e-13, axis=1)
        return alive
    for rnd in range(rounds):
        S = [mesh(boxes[i], n[i]) for i in (0, 1)]
        U0 = prof(S[0], S[1], 0); U1 = prof(S[1], S[0], 1)          # own strategy x rival strategy
        r = [np.arange(len(S[0])), np.arange(len(S[1]))]
        while True:
            changed = False
            for i, U in ((0, U0), (1, U1)):
                al = keep_rows(U[np.ix_(r[i], r[1-i])])
                if not al.all(): r[i] = r[i][al]; changed = True
            if not changed: break
        new = []
        for i in (0, 1):
            step = [(h-l)/(n[i]-1) for l, h in boxes[i]]; P = S[i][r[i]]
            new.append([[P[:, j].min()-step[j], P[:, j].max()+step[j]] for j in range(P.shape[1])])
        last = (S[0][r[0]], S[1][r[1]], U0[np.ix_(r[0], r[1])], U1[np.ix_(r[1], r[0])].T,
                max((h-l)/(n[i]-1) for i in (0, 1) for l, h in boxes[i]))
        boxes = new
    return last

def ce_max(U0, U1, obj):
    """largest expected obj over correlated equilibria of the bimatrix game, deviations added as needed"""
    import numpy as np
    from scipy.optimize import linprog
    from scipy import sparse
    n, m = U0.shape; idx = np.arange(n*m).reshape(n, m)
    dev = [[set([int(U0.sum(1).argmax())]) for i in range(n)], [set([int(U1.sum(0).argmax())]) for j in range(m)]]
    for it in range(300):
        rows = []; cols = []; vals = []; k = 0
        for U, ix, dv in ((U0, idx, dev[0]), (U1.T, idx.T, dev[1])):
            for i in range(len(dv)):
                for t in dv[i]:
                    rows += [k]*U.shape[1]; cols += ix[i].tolist(); vals += (U[t]-U[i]).tolist(); k += 1
        A = sparse.csr_matrix((np.array(vals)*1e3, (rows, cols)), shape=(k, n*m))
        r = linprog(-obj.ravel(), A_ub=A, b_ub=np.zeros(k), A_eq=np.ones((1, n*m)), b_eq=[1], method="highs")
        assert r.status == 0
        mu = r.x.reshape(n, m); add = 0
        for U, mm, dv in ((U0, mu, dev[0]), (U1.T, mu.T, dev[1])):
            G = U @ mm.T - (U*mm).sum(1)
            for i in range(len(dv)):
                t = int(G[:, i].argmax())
                if G[t, i] > 1e-11 and t not in dv[i]: dv[i].add(t); add += 1
        if not add: break
    return -r.fun

def numerics():
    import numpy as np
    from scipy.optimize import linprog, minimize
    from scipy import sparse
    a = np.array([1., 12.]); w = np.array([1/3, 2/3]); d = np.array([0., 2.])
    def tab(p, q):
        e = np.exp(d[:, None]-a[:, None]*p[None, :]); f = np.exp(d[:, None]-a[:, None]*q[None, :])
        D = 1+e[:, :, None]+f[:, None, :]
        return p[:, None]*np.tensordot(w, e[:, :, None]/D, 1), np.tensordot(w/a, np.log(D), 1)
    def iesds(U):
        r = np.arange(len(U))
        while True:
            M = U[np.ix_(r, r)]
            keep = np.array([not np.any(np.all(M > M[i]+1e-12, axis=1)) for i in range(len(M))])
            if keep.all(): return r
            r = r[keep]
    def ce(U, obj):
        n = len(U); idx = np.arange(n*n).reshape(n, n); rows = []; cols = []; vals = []; k = 0
        for who in (idx, idx.T):
            for i in range(n):
                for j in range(n):
                    if i != j:
                        rows += [k]*n; cols += who[i].tolist(); vals += (U[j]-U[i]).tolist(); k += 1
        A = sparse.csr_matrix((vals, (rows, cols)), shape=(k, n*n))
        res = linprog(-obj.ravel(), A_ub=A, b_ub=np.zeros(k), A_eq=np.ones((1, n*n)), b_eq=[1], method="highs",
                      options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
        assert res.status == 0
        return res.x.reshape(n, n)
    print("\nNumerics for the example (floating point). Uniform grid on [0.15, 1.30]; off-grid = best")
    print("continuous deviation against the grid optimum, summed over recommendations, relative to profit")
    fine = np.linspace(.1, 1.5, 6000)
    for n in (48, 96, 192, 384):
        p = np.linspace(.15, 1.30, n); U, CS = tab(p, p); r = iesds(U); p = p[r]; U = U[np.ix_(r, r)]
        obj = (p[:, None]+p[None, :])/2; mu = ce(U, obj)
        dev = tab(fine, p)[0] @ mu.T
        gain = (dev.max(0)-(U*mu).sum(1)).clip(0).sum()
        print("  grid %3d (%3d survive elimination): largest CE mean price %.5f, off-grid gain %.3f%%"
              % (n, len(p), (obj*mu).sum(), 100*gain/(U*mu).sum()))
    print("  grids refined inside the certified price boxes only:")
    for n in (20, 40, 80):
        p = np.r_[np.linspace(.1748, .2, n), np.linspace(1.167, 1.23, n)]; U, CS = tab(p, p)
        obj = (p[:, None]+p[None, :])/2
        print("  %3d+%-3d points: largest CE mean price %.5f, lowest CE surplus %.5f"
              % (n, n, (obj*ce(U, obj)).sum(), (CS*ce(U, -CS)).sum()), flush=True)
    print("\nTwo identical products per firm (utility d - ln 2 each), grid game on price pairs:")
    def two(P, Q, i):
        e = np.exp((d-np.log(2))[None, :, None]-a[None, :, None]*P[:, None, :])
        f = np.exp((d-np.log(2))[None, :, None]-a[None, :, None]*Q[:, None, :])
        D = 1+e.sum(2)[:, None, :]+f.sum(2)[None, :, :]
        return (((e*P[:, None, :]).sum(2))[:, None, :]/D*w).sum(2)
    for n in (24, 36, 60):
        for rounds in (2, 5):
            P, Q, U0, U1, h = grid_game(two, [[[.02, 2.5]]*2, [[.02, 2.5]]*2], (n, n), rounds)
            obj = (P.mean(1)[:, None]+Q.mean(1)[None, :])/2
            pure = np.argwhere((U0 >= U0.max(0)-1e-13) & (U1 >= U1.max(1, keepdims=True)-1e-13))
            print("  %d points per price, %d zoom(s), step %.4f: survivors %d x %d, largest CE mean price %.5f,"
                  " pure equilibria %d with mean price at most %s" % (n, rounds-1, h, len(P), len(Q),
                  ce_max(U0, U1, obj), len(pure), "%.5f" % max(obj[i, j] for i, j in pure) if len(pure) else "-"),
                  flush=True)
            if len(P) <= 3: print("      surviving price pairs", np.round(P, 3).tolist())
    print("\nPublished estimate, multiproduct (Heinz 32, 28, 44 against Hunts 32), dollars per ounce.")
    print("Grid game on [cost, cost+0.06] per product, zoomed four times.  NE = pure equilibrium of")
    print("the continuous game from best-reply iteration (8 starts); CE = largest mean price over")
    print("correlated equilibria of the final grid game.")
    ws = {"H32": .029, "U32": .029, "H28": .031, "H44": .023}
    fam = ["H32", "H28", "H44"]
    for name, (W_, A_, D_) in EST.items():
        W_ = np.array(W_); A_ = np.array(A_)*100
        for store in (.91, -.65):
            for label, cost in (("wholesale", ws), ("0", 0), (".01", .01), (".02", .02)):
                c = [np.array([cost[x] if isinstance(cost, dict) else cost for x in f]) for f in (fam, ["U32"])]
                dd = [np.array([D_[x] for x in f]).T+store for f in (fam, ["U32"])]
                def prof(P, Q, i):
                    eP = np.exp(dd[i][None]-A_[None, :, None]*P[:, None, :])
                    eQ = np.exp(dd[1-i][None]-A_[None, :, None]*Q[:, None, :])
                    den = 1+eP.sum(2)[:, None, :]+eQ.sum(2)[None, :, :]
                    return (((P-c[i])[:, None, :]*eP).sum(2)[:, None, :]/den*W_).sum(2)
                rng = np.random.default_rng(0); found = []
                for start in range(8):
                    x = [c[i]+rng.uniform(.002, .05, len(c[i])) for i in (0, 1)]
                    for k in range(80):
                        old = [z.copy() for z in x]
                        for i in (0, 1):
                            f = lambda p: -float(prof(p[None], x[1-i][None], i)[0, 0])*1e4
                            x[i] = minimize(f, x[i], method="Nelder-Mead",
                                            options={"xatol": 1e-8, "fatol": 1e-11, "maxiter": 3000}).x
                        if max(np.abs(x[i]-old[i]).max() for i in (0, 1)) < 1e-6: break
                    z = np.r_[x[0], x[1]]
                    if not any(np.abs(z-y).max() < 1e-4 for y in found): found.append(z)
                boxes = [[[v, v+.06] for v in c[i]] for i in (0, 1)]
                P, Q, U0, U1, h = grid_game(prof, boxes, (9, 41), 5)
                obj = (P.sum(1)[:, None]+Q[:, 0][None, :])/4
                print("  %s store %+.2f cost %-9s NE %d found %s mean %.5f | grid step %.1e, survivors %d x %d, CE %.5f" %
                      (name, store, label, len(found), np.round(found[0], 4).tolist(),
                       max((y[:3].sum()+y[3])/4 for y in found), h, len(P), len(Q), ce_max(U0, U1, obj)), flush=True)

if __name__ == "__main__":
    if "--numerics" in sys.argv: numerics()
    else: main(); published(); print("\nALL CHECKS PASSED")
