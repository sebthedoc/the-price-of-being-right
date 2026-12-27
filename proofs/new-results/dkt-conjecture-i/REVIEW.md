# Independent review of DKT-I, 28 December 2026 (PASS)

The counterexample to the decomposition itself passes. The upper bound controls the full deterministic-service supremum. The comparison never substitutes the quasi-Bernoulli value for that supremum. I independently verified the three finite certificates. The derivative language, the integer index and the variance threshold need the precision below. No unresolved gap affecting the disproof was found.

## Exact wording supported

“In the GI/GI/1 queue with independent i.i.d. nonnegative interarrival and service sequences, normalize the mean interarrival time to one. Write v for the interarrival variance, rho for mean service, and D* for the supremum of the stationary mean wait over interarrival laws with these moments and deterministic service rho. At rho = (1+v)/5, for v in {1/135, 1/150, 1/1000} and for every sufficiently small positive v, the supremum over both laws with service variance sigma² strictly exceeds D* + sigma²/[2(1-rho)] whenever sigma² >= t², where t = (1-rho)(15/16)v⁴/(1+v)⁵. This disproves Daley, Kreinin and Trengove's Conjecture I. The excess is bounded below by (5/128 - o(1))v⁸ as v tends to zero.”

The deterministic-service corollary is supported for each fixed integer m >= 3, at rho = (1+v)/m. The leading gain over F0(v) is (m/16)v^(2m-2). Do not extend the quantifier to real m. The proof uses n=m and an exact lattice resonance. Do not claim the exact excess, optimality of the service perturbation, joint attainment, a general sharp bound or priority. The larger numerical examples and the round-one claims are outside this certificate.

## Source identification

- I read the [1992 scan, printed p. 209, PDF p. 33](https://www.columbia.edu/~ww2040/8100F16/Daley_Kreinin_Trengove_1992.pdf#page=33). Conjecture I, equation (10.9a), adds the service variance divided by 2(1-rho) times the mean interarrival time in the denominator to the deterministic-service supremum. Setting that mean to one gives exactly the target. Equation (10.9b) separately identifies a candidate arrival maximizer.
- [Van Leeuwaarden, arXiv:2612.14595](https://arxiv.org/abs/2612.14595) listed only v1 when checked. I read [Section 2, Proposition 3 and the discussion of the main result](https://arxiv.org/pdf/2612.14595). The classes have exact variances and allow zero. The additive term uses service variance, not squared coefficient of variation. The paper's combined disproof alone does not distinguish the conjectures.
- [Zenodo 25017923](https://zenodo.org/records/25017923) marked itself latest, version 0.1.0-candidate. The [open PDF](https://zenodo.org/records/25017923/files/worst-case-queueing-delay-two-moments-0.1.0-candidate.pdf) separates the deterministic result from the remaining decomposition in Section 10 item 6. The review found no later resolution in the searches made. This does not establish priority.

## Independent finite certificate

Run `python3 independent.py` from this directory. The checked output is in `independent.out`. No author program was run or imported. This uses exact fractions, integer upper square roots, and one-sided powers with 115-digit Decimal arithmetic. For integer base n use the correctly rounded log padded by one adjacent number in the direction selected by the exponent sign. Multiply by the rational exponent exactly, round the quotient upwards, then pad the correctly rounded exponential upwards. All remaining operations on the bounds are rational. The printed last lines round the difference down. This is a separate implementation with a rational bisection cutoff for short contacts and an intentionally earlier start for one far tail.

| 1/v | Short cutoff | Positive slope margin, rounded | Safe K lower index | Upper on D* - H(F0), rounded | Net service lower, rounded | Rigorous excess greater than |
|---:|---:|---:|---:|---:|---:|---:|
| 135 | .15831 | .01967 | 3 | 2.87468645e-18 | 2.95444563e-18 | 7.975918807287051e-20 |
| 150 | .15065 | .06997 | 3 | 1.23563880e-18 | 1.28141901e-18 | 4.578020240165471e-20 |
| 1000 | .05992 | .46297 | 24 | 3.13125313e-25 | 3.47979117e-25 | 3.485380474e-26 |

The service standard deviations t are approximately 2.17217842e-9, 1.43068281e-9 and 7.46074658e-13 respectively. Use the exact formula for boundary inclusion. The comparison cancels H(F0) symbolically. It never subtracts estimates of two waits of size 10^-3. The displayed lower bounds are on the difference of suprema after the variance adjustment, not measurements of its actual value.

## Proof audit

### Compactness, variation, duality and attainment

The Hermite interpolation error for exp(-theta u) has the sign of its negative third derivative times u(u-1-v)^2. The quadratic coefficient is positive by strict convexity. Its expectation is therefore bounded above by that at F0. With z<1 the tail after N in H is at most rho z^(N+1)/(1-z). Tightness, uniform integrability of first moments and lower semicontinuity of second moments give weak compactness of K. Each finite summand is bounded and continuous. The exact-variance class by itself need not be weakly closed.

Along the mixture of F* and any competitor, the absolute derivative of the nth Spitzer term is at most 2 n rho exp(theta rho) z^(n-1), uniformly along the segment. This follows by conditioning on the differentiated coordinate and bounding the remaining n-1 arrivals by the same Laplace envelope. Thus the series can be differentiated, and phi is bounded continuous. First-order optimality suffices for the linear functional without concavity of H.

To justify the abbreviated Slater step, define V(x,b) as the supremum of E phi for mean x and second moment at most b. This finite concave function has a supporting supergradient at (1,1+v), interior to x>0, b>x². Its second coefficient gamma is nonnegative by monotonicity. Applying the supporting plane to point masses gives the polynomial majorant (or approach the boundary from within). At F* equality is forced in both the majorization and the moment inequality multiplied by gamma. Continuity gives contact on the entire support. A nonnegative affine majorant on the half-line cannot decrease. A quadratic with negative vertex is also increasing there. Both contradict Phi < rho. Hence gamma>0 and the variance constraint is active. In particular D* is attained for the regimes proved here. The upper bound only needs the relaxed maximum. This does not prove attainment for general parameters.

### Contacts and spreading

The n=1 quadratic inequality follows for u<=rho from 2rho<=1+v and is trivial above rho. Summing the higher bounds gives the stated Phi envelope. At u>=rho, each residual payoff is at most k rho for n=k+1, producing the sharper r envelope. Using an upper bound on Phi enlarges the vertex interval and decreases the curvature lower bound. On [0,rho] the contact exclusion function is increasing since 2 gamma_lo c_lo < 1 and c_lo>rho. A short contact exists because support entirely above or at rho would give zero wait. On the surviving interval use monotonicity of r in a difference quotient for q-phi. The positive slope bound rules out every positive short contact even if phi has corners. All other contacts lie within w of c. The three width iterations start at rho and use only certified lower bounds on the contact location. This proves an atom at zero and a localized conditional long law. It does not imply that the long law has just two points.

For fixed integer m>=3, z is O(v^(1-1/m)), the residual at zero is O(v^(1-2/m)), and Phi is O(v). Thus the vertex tends to 1, the curvature bounds tend to 1/m, and the short cutoff can tend to zero with a positive limiting slope 1-2/m. The initial long width already tends to zero. Consequently K* tends to infinity and the geometric off-resonance remainder is smaller than every fixed power of v.

Conditional on K long gaps, the centered perturbation has variance K s². At resonance the stop-loss gain is at most half its first absolute moment. For K>=2 use binom(mK,K) <= [m^m/(m-1)^(m-1)]^K from the binomial theorem and sqrt(K)/(mK)<=1/m. Off resonance a crossing requires |n-mK|<=K(v+2w)/rho, with upper displacement at most 2Kw/rho. Equality at a boundary cannot enlarge the bound. K=0 contributes nothing. The count of admissible integers is at most 1+(e1+e2)K. Bounding binom(n,K) by 2^n and sqrt(K)/n by one gives precisely the geometric tail in the certificate. No discarded finite horizon remains. The independent computation sums from the smaller of 12 and the floor of the certified lower bound on K*, so even the last case overcounts. The independent rational comparison verifies safe indices for these cases.

### Cost of spreading and matching lower bound

Fix rho when varying w. Step 3 and the matching lower bound require a finite-difference or almost-everywhere reading. The derivative need not exist at binomial payoff kinks. With K long arrivals the weight is proportional to w^(n-K)/(1+w)^n. On an active payoff K/n < rho/(1+w), so its derivative is nonnegative. The adverse derivative of the payoff itself costs at most (K/n) binom(n,K) v^(n-K). Sum over n>=ceil(mK/(1+v)) using 2v<1, then over K>=1. This gives z3/[(1-z3)(1-2v)]. Integrate each finite piecewise smooth sum before passing to the limit. No everywhere derivative is required.

For the matching lower bound the positive derivative from n>=2 is uniformly o(1). For small v, activity requires n-K>=ceil(n/2) and in fact n-K>=2 for n=2. Bound the total by summing rho n 2^n v^(ceil(n/2)-1) for n>=3 and O(v) for n=2. The adverse bound also tends to zero. The slope in finite differences is therefore rho+o(1). For the symmetric spread choose v0 from v-v0=s²/(1+v0), taking the root near v. Existence follows from s²=o(v) and monotonicity there. The long gaps are positive and variance is exactly v. At n=m, K=1 the gain is p q^(m-1)(s-p s²)/2 for small v. With s=m v^(m-1)/4 the net coefficient is m/16, matching the upper bound. These details fill the short argument for the matching lower bound.

### Service law, variance extension and nonattainment issue

The fair-sign sum has positive-part expectation (10+15+5)/32=15/16 at m=5. The event with one long arrival has probability m p q^(m-1) and the Spitzer factor cancels m. Every other term is nonnegative after conditional Jensen. The optimizer of the resulting quadratic is t, not the conditional arrival spread s used earlier. The certificate checks t<rho. The difference in leading coefficients is 45/128 minus 40/128.

For sigma²=t² the two-point service works directly. For fixed sigma²>t² let C_H put probability rho/H at H and the rest at zero. Mix B with C_H using weight (sigma²-t²)/(rho(H-rho)-t²) on C_H for sufficiently large H. Both components have mean rho and the mixture has exactly the desired variance. It converges weakly to B and every law is bounded individually. The bounded F0 and B meet Proposition 3 of van Leeuwaarden. The limiting extra wait is (sigma²-t²)/(2(1-rho)). Strict separation therefore also holds for some finite H, without needing the joint supremum to be attained. No interchange of a weak limit and an unbounded mean is assumed.

## Editorial qualifications

Use t² for the service threshold throughout. Replace “about” by “a certified lower bound of about” in the gap sentence. Specify integer m and finite differences, and retain the distinction between the two conjectures. These qualifications do not change the DKT-I verdict. The interval calculation verifies scalar inequalities. The functional analysis and the infinite-series comparisons are hand arguments.
