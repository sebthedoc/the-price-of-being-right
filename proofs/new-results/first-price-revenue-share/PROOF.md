# A revenue share for first-price auctions with value-by-value learners: proof

Paper proof; the theorem is also checked in Lean ([RevenueShare.lean](RevenueShare.lean)). The expected highest bid is assumed finite. Checked by a second AI agent; not refereed.

## Theorem

N >= 2 bidders, values independent with a common law F on [0, infinity), E v finite, S = E[second highest
value]. Take any joint law of values and bids in which, for each i, the law of the others' bids does not
depend on v_i (NS; this contains every common-signal equilibrium), and no bidder gains, value by value,
from another bid: u_i(v) >= E[(v - d) 1{M_i < d} | v_i = v], M_i the highest other bid. Any tie rule,
asymmetric strategies. Then the revenue R satisfies

    R >= c_N S,   c_N = (sqrt N - 1)/(sqrt N + 1).

c_2 = 3 - 2 sqrt 2 = 0.1716, c_3 = 0.268, c_10 = 0.519, c_100 = 0.818, and c_N -> 1.
With average regret at most eps: R >= c_N S - N (sqrt N - 1) eps.

## Lemma (one deviation for all types together)

Let v(t), t uniform on (0,1), be the quantile function, kap > 0, and d(t) the solution of

    kap d'(t) = v(t) - d(t),  d(0) = 0,   that is d(t) = (1/kap) int_0^t e^{-(t-r)/kap} v(r) dr.

d is nondecreasing and d(t) <= v(t). Let type t of bidder i bid d(t). M_i is independent of t (here NS is
used). With H(z) = P(M_i >= z),

    E u_i >= int (v - d)(1 - H(d)) dt = E v - E d - kap int d'(t) H(d(t)) dt
           = E v - E d - kap int_0^{d(1)} H(z) dz >= E v - E d - kap E M_i,

and E d = int v(r) (1 - e^{-(1-r)/kap}) dr. No property of F is used: the choice of d makes the density of
the deviation bid, weighted by value minus bid, constant.

## Proof of the theorem

M_i <= highest bid, so E M_i <= R. Sum over i and use sum_i E u_i <= E max v - R:

    (N kap - 1) R >= N E v - E max v - N E d = N int v(r) (e^{-(1-r)/kap} - r^{N-1}) dr.      (*)

Put kap = 1/(N - sqrt N) > 1/N. Then N kap - 1 = 1/(sqrt N - 1). With the density
w(r) = N (N-1) r^{N-2} (1-r) of the second highest quantile, S = int v w, and it is enough that

    int v(r) [ N (e^{-(1-r)/kap} - r^{N-1}) - w(r)/(sqrt N + 1) ] dr >= 0

for every nondecreasing v >= 0, that is, that the integral of the bracket over (a,1) is >= 0 for every a.
With s = 1 - a that integral is

    f(s) = N kap (1 - e^{-s/kap}) - (1 - a^N) - (1 - N a^{N-1} + (N-1) a^N)/(sqrt N + 1).

f(0) = 0, and using (N-1)/(sqrt N + 1) = sqrt N - 1,

    f'(s)/N = e^{-s/kap} - a^{N-2} (1 + (sqrt N - 2) s).

Now a^{N-2} <= e^{-(N-2)s} and 0 < 1 + (sqrt N - 2) s <= e^{(sqrt N - 2) s}. The product is at most
e^{-(N - sqrt N)s} = e^{-s/kap}. So f' >= 0, hence f >= 0. QED

With average regret eps each E u_i loses at most eps, and (*) loses N eps.
