# A shared minimum seller and arbitrarily many uncertain buyers

Status: Lean checks both the bound of 1+1/e for finite distributions in this class (`BicShared.shared_min_upper`) and that it cannot be improved (`BicShared.shared_min_sharp`); standard axioms only. Written by AI, checked by a second AI agent; no human referee. No priority is claimed. The Lean files are [BicShared.lean](BicShared.lean) with [BicGap.lean](BicGap.lean); the text below is the argument in words, and the Lean proof need not follow it step by step.

## Proven

For finite nonnegative values, consider the support of strictly beneficial trades.
Suppose every seller value except the minimum in this support occurs with only
one buyer value there. The best deterministic BIC, ex-post IR, single-price
bilateral trade mechanism has OPT/ALG at most 1+1/e. The bound is sharp as a
supremum by the previously established L family ([RESULT.md](RESULT.md), Theorem A).
This covers arbitrarily many buyer types with nontrivial conditional laws.
It rules out improving the lower bound by attaching any number of disjoint
positive-seller columns to the same zero seller.

Proof. Use no trade outside the beneficial support. At a true profile with
seller at least buyer, any deviation yields nonpositive utility relative to
keeping the endowment, by IR for the other agent. Such profiles add common
welfare. Subtract the minimum active seller value from both values and restore
it to trade prices at the end. This preserves incentives and adds common
welfare on the active support. Call the shared seller zero. Columns without
zero can trade at their buyer value throughout, since their sellers are
private to that column and no other report trades with those sellers.
They also add common welfare. Empty cases are immediate.

Index remaining columns by i with buyer value b_i. Measure masses in each
column multiplied by b_i. Let a_i>0 be the mass at zero in these units,
Y_i(x) the cumulative positive mass through normalized seller x=s/b_i,
P_i=Y_i(1), P=sum P_i and M=max a_i. Thus OPT=P+sum a_i.
All incentive comparisons below use unnormalized probabilities.

### A mechanism guaranteeing P+M

Choose h=b_k with a_k=M. Trade all positive sellers at their buyer value.
At zero, trade exactly with buyers at least h at price h. Buyers face a
common offer at zero and cannot improve at private sellers. Positive sellers
get the largest possible price. Zero receives at least M in expected
unnormalized payments, and reporting any positive seller yields at most
a_i in its unique column.

### A mechanism losing at most (P+M)/e

For each column and budget t>=0 define

    R_i(t) = max_{x in {0, positive normalized sellers in i}, a_i x <= t}
                 min(a_i x, (1-x) Y_i(x)).
    R(t) = sum_i R_i(t).

Choose T the largest grid point a_i x (including zero) with R(T)>=T.
Every grid point g>T satisfies R(g)<g. For t>=T let g(t) be the largest
grid point at most t. Then R(t)=R(g(t)), so either g(t)=T and R(t)=R(T),
or g(t)>T and R(t)<g(t)<=t. This also covers T being the last grid point.
Write c_i=R_i(T) and let x_i attain this maximum.
Trade at zero at price b_i c_i/a_i. Trade positive sellers through x_i at
price b_i x_i. These prices satisfy IR. Each positive seller faces a cutoff
price and the zero report pays no more. Zero earns R(T), whereas imitating
a positive seller pays at most a_i x_i<=T. Each buyer earns at least a_i
since (1-x_i)Y_i(x_i)>=c_i. A different report trades at most at zero,
yielding at most a_i. This proves BIC.

Put D_i(t)=R_i(t)-c_i for t>T and zero otherwise. For any 0<=z<1 with
Y_i(z)>Y_i(x_i), take the last normalized seller x<=z. Then x>x_i and

    (1-z) Y_i(z) <= c_i + D_i(a_i z).

Indeed if a_i x<=T the cap a_i x is strictly larger than c_i, so the raw
second argument of the minimum is at most c_i. Otherwise R(a_i x)<a_i x
forces the same minimum to use its second argument, bounded by R_i(a_i z).

Let q=1-1/e and L_i be the welfare lost in column i. Integrating the
untraded mass over z from 0 to 1 counts each missed seller with weight
1-s/b_i. On [q,1] this mass is at most P_i-Y_i(x_i). On [0,q] use the
preceding bound when the mass is positive. In particular

    (Y_i(z)-Y_i(x_i))_+
      <= (c_i+D_i(a_i z))/(1-z) - c_i

because Y_i(x_i)>=c_i and the right side is nonnegative. Hence

    L_i - P_i/e
      <= (c_i-Y_i(x_i))/e + integral_0^{q a_i} D_i(t)/(a_i-t) dt.

The last integrals can be pooled. A jump of size d in D_i at u contributes
d times max(0, 1+ln(1-u/a_i)) if u<a_i, and zero otherwise. This contribution
only increases weakly on replacing a_i by M. Summing the finitely many jumps
and using sum D_i(t)<=t gives the bound below. Indeed the sum is zero
through T and while g(t)=T. For g(t)>T it equals R(t)-R(T)<=R(t)<t.

    sum L_i - P/e <= integral_0^{q M} t/(M-t) dt = M/e.

The better mechanism therefore has welfare W>=P+M and OPT-W<=(P+M)/e,
which proves the claim.

## Computed

Run `python3 check_shared_seller.py` in this folder. With seed 271828,
500 finite cases passed exact rational checks of IR, every unilateral report
within the type sets, and both welfare inequalities (using 2.718282 in
place of e as a slightly stronger finite sample check). These computations
test the constructions. The proof uses the exact logarithmic integrals above.

## Open

The unrestricted interval remains [1+1/e, e/(e-1)]. In a finite example
exceeding the lower endpoint, some seller above the minimum active seller
must have multiple beneficial buyer partners. The argument fails with shared positive sellers because imitating one of
them can collect payments in several columns and a buyer can deviate there.
