# Torsion Multiplier Conjecture (arXiv:2612.09665v2): Partial Theorem and Verification

Problem 281 (solved in part, `math.CO`, Sig 5/5).
Primary source: Tao Feng, Lihong Kang, Lukas Kölsch, Bernhard Schmidt, and Qing Xiang, "Counterexamples to the multiplier conjecture for abelian difference sets", `arXiv:2612.09665v2` (`math.CO`, submitted 6 December 2026, updated 11 December 2026), Section 7, Conjecture 7.1, p. 12. (Note: `arXiv:2612.07668v2` explicitly states it was merged into and superseded by `arXiv:2612.09665v2`.)

Independent audit: `swarm6/gate/feng-multiplier/GATE.md` (verdict `PASS`, 29 December 2026). Both minor non-substantive errata identified in the gate review (the Case (i) restriction notation and the mutually exclusive breakdown of the 459 Theorem A tuples) are corrected below. No Lean 4 formalisation yet.

## 1. Exact statement and definitions

Let G be a finite abelian group of order v and exponent e. A (v, k, lambda) difference set in G is an element D in Z[G] with coefficients in {0, 1} such that D D^(-1) = n + lambda G, where n = k - lambda is the order of D and 0 < k < v. For an integer t coprime to v, D^(t) denotes the image of D under g -> tg.

Verbatim Conjecture 7.1 (Section 7, p. 12 of `arXiv:2612.09665v2`):

> Conjecture 7.1 (Torsion Multiplier Conjecture). Let D be a (v, k, λ) difference set in an abelian group G, let n = k − λ, and let p be a prime with p | n and p ∤ v. Then D(p) = U D for some torsion unit U of Q[G].

By Lemma 6.1, for any prime p not dividing v there is a unique unit U in Q[G] with D^(p) = U D, namely U = (1/n)(D^(p) D^(-1) - lambda G). The prime p is a classical multiplier if and only if U is in G (equivalently U is in Z[G], Proposition 7.3(b)). By Proposition 7.2, U is a torsion unit if and only if: (b) chi(D^(p))/chi(D) is a root of unity for every character chi of G; (c) chi(D) and chi(D^(p)) generate the same ideal of Z[zeta_v] for every character chi of G; (d) chi(U) is an algebraic integer for every character chi of G.

By Theorem 7.4, if gcd(v, n) = 1 then every torsion multiplier is a classical multiplier, so Conjecture 7.1 is equivalent to the classical Multiplier Conjecture in the coprime case. For all previously known infinite families with gcd(v, n) > 1 (McFarland, Spence, Davis-Jedwab, Chen, Hadamard), every prime divisor of n divides v (Remark 7.7(c)), so the hypothesis is vacuous. The five new families in `arXiv:2612.09665v2` (McF, McFc, Sp, Spc, Had) are the first known abelian difference sets with gcd(v, n) > 1 and a prime p | n, p not dividing v.

Status check (29 December 2026): no proof or counterexample to Conjecture 7.1 is known in the literature or online.

## 2. Computational verification on arXiv:2612.09665v2 and classical families

- Smallest counterexample to the classical Multiplier Conjecture: E with parameters (765, 192, 48) in G = Z_3^2 x Z_85 (Section 2, p. 3; McF with q = 3, d = 1, m = 2; n = 144 = 2^4 * 3^2, gcd(v, n) = 9, p = 2). Directly constructed and verified:
  - |E| = 192, every nonzero difference occurs exactly lambda = 48 times.
  - p = 2 is not a classical multiplier (U is not in G).
  - The intersection sizes |E^(2) cap (E + g)| take values in {32, 48, 64, 80}, matching p. 14 of `arXiv:2612.09665v2`.
  - 9U lies in Z[G] with coefficients in {-1, 0, 1, 2}, so U has coefficients in {-1/9, 0, 1/9, 2/9}, matching Remark 6.5.
  - Exact group-ring multiplication gives U^5 = 1 (with 9^5 = 59049), confirming U is a torsion unit of order 5.
- Paley (prime q <= 83, q = 3 mod 4): gcd(v, n) = 1, and every prime p | n satisfies the Legendre symbol (p/q) = 1, so p is a classical multiplier (hence a torsion multiplier).
- Twin-prime-power (q < 100): n = ((q+1)/2)^2 and gcd(v, n) = 1, so Conjecture 7.1 reduces to the classical conjecture by Theorem 7.4.
- Singer and Gordon-Mills-Welch: n = q^d is a prime power with p not dividing v, covered by Proposition 7.6 (and the First/Second Multiplier Theorems).

## 3. Theorem A: Decomposition-group and self-conjugacy criterion

The following theorem strengthens the ideal-invariance argument (Remark 7.7(d)) to a purely arithmetic condition on the group exponent e = exp(G), with no assumption on gcd(v, n) and no assumption on the structure of D.

Theorem A (Decomposition-group and self-conjugacy criterion for torsion multipliers). Let D be a (v, k, lambda) difference set in a finite abelian group G of exponent e, let n = k - lambda, and let p be a prime with p | n and p not dividing v. For each prime divisor q != p of n, let e_q be the largest divisor of e coprime to q. Suppose that for every prime q != p dividing n, at least one of the following holds:
  (i) q is self-conjugate modulo e_q, i.e., there exists an integer j >= 0 with q^j = -1 (mod e_q); or
  (ii) there exists an integer j >= 0 with p = q^j (mod e_q).
Then p is a torsion multiplier of D.

Proof. By Proposition 7.2(c), it suffices to show that for every character chi of G, the principal ideals (chi(D)) and (sigma_p(chi(D))) coincide in Z[zeta_v], where sigma_p(zeta_v) = zeta_v^p. For chi = 1, chi(D) = k is rational and fixed by sigma_p. Let chi != 1 have order w | e. Then chi(D) lies in Z[zeta_w] and satisfies chi(D) * conj(chi(D)) = n > 0 (since 0 < k < v). Factor the ideal (chi(D)) in the Dedekind domain Z[zeta_w] as the product over all primes q | n of I_q, where I_q is a product of prime ideals of Z[zeta_w] lying above q. It suffices to show sigma_p(I_q) = I_q for every prime q | n.

For q = p: since p does not divide v, p does not divide w, so p is unramified in Q(zeta_w) and sigma_p is the Frobenius automorphism of every prime ideal P | p in Gal(Q(zeta_w)/Q), fixing each P. Hence sigma_p(I_p) = I_p.

For q != p: write w = q^b w_q with q not dividing w_q, so w_q | e_q. Since q is unramified in Q(zeta_{w_q}) and totally ramified of index phi(q^b) in Q(zeta_{q^b}), and the two fields have coprime discriminants, every prime ideal P_0 of Z[zeta_{w_q}] above q satisfies P_0 Z[zeta_w] = P^{phi(q^b)} for a unique prime ideal P of Z[zeta_w]. This holds in all cases, including b = 0 (phi(1) = 1), q = 2 with b = 1 (zeta_2 = -1, phi(2) = 1), q = 2 with b >= 2 (phi(2^b) = 2^{b-1}), and odd q with b >= 1.

Case (i): q^j = -1 (mod e_q) implies q^j = -1 (mod w_q). (This includes w_q = 1 and j = 0 when e_q | 2.) Since q does not divide w_q, sigma_q|_{Q(zeta_{w_q})} is the Frobenius automorphism of every prime ideal P_0 of Z[zeta_{w_q}] above q and fixes every P_0. Therefore complex conjugation c on Q(zeta_w) satisfies c|_{Q(zeta_{w_q})} = (sigma_q|_{Q(zeta_{w_q})})^j and fixes every P_0. From c(P)^{phi(q^b)} = c(P_0) Z[zeta_w] = P_0 Z[zeta_w] = P^{phi(q^b)} and unique factorization of ideals in Z[zeta_w], we obtain c(P) = P for every P | q. Thus conj(I_q) = I_q, so I_q^2 = (q)^{v_q(n)} = prod_{P | q} P^{v_q(n) phi(q^b)}. Comparing exponents at each P | q gives 2 v_P(I_q) = v_q(n) phi(q^b), so v_P(I_q) = (1/2) v_q(n) phi(q^b) is independent of P. Because sigma_p permutes the prime ideals of Z[zeta_w] above q, we conclude sigma_p(I_q) = I_q.

Case (ii): p = q^j (mod e_q) implies p = q^j (mod w_q). Hence sigma_p|_{Q(zeta_{w_q})} = (sigma_q|_{Q(zeta_{w_q})})^j fixes every prime ideal P_0 of Z[zeta_{w_q}] above q. By total ramification, sigma_p(P)^{phi(q^b)} = sigma_p(P_0) Z[zeta_w] = P_0 Z[zeta_w] = P^{phi(q^b)}, so sigma_p(P) = P for every P | q. Hence sigma_p(I_q) = I_q.

(Remark on parity in Case (i): when q = 2 and b = 1, v is even so det(A)^2 = k^2 n^{v-1} forces n to be a square, hence v_2(n) is even; when b = 0, I_q^2 = (q)^{v_q(n)} with q unramified forces v_q(n) even; when q is odd and b >= 1 (or q = 2 and b >= 2), phi(q^b) is even. In every case v_P(I_q) is guaranteed to be an integer.)

Extending ideals from Z[zeta_w] to Z[zeta_v] preserves equality, so (sigma_p(chi(D))) = (chi(D)) in Z[zeta_v]. By Proposition 7.2(c), U = (1/n)(D^(p) D^(-1) - lambda G) is a torsion unit of Q[G]. QED.

Corollary. If n is self-conjugate modulo exp(G), then every prime p | n with p not dividing v is a torsion multiplier of D.

## 4. Non-trivial application and coverage benchmark

1. Application to a non-classical counterexample in Feng et al.: for the family McFc with q = 5, d = 1, m = 2, we have (v, k, lambda) = (147350, 121945, 100920), G = Z_5^2 x Z_5894, exp(G) = lcm(5, 5894) = 29470, n = k - lambda = 21025 = 5^2 * 29^2, gcd(v, n) = 25, and p = 29. By Theorem 6.2 of `arXiv:2612.09665v2`, p = 29 is not a classical multiplier of the constructed difference set E. Also n_1 = 841 <= lambda = 100920 (and <= 4380 for the complement), so the Second Multiplier Theorem does not apply. Condition (ii) (`29 = 5^j mod 5894`) does not hold. However, e_5 = 5894 = 2 * 7 * 421 and 5^{105} = 5893 = -1 (mod 5894) (with j = 105 the smallest positive exponent). Since q = 5 is the only prime divisor of n other than p = 29, Theorem A proves unconditionally that p = 29 is a torsion multiplier of every (147350, 121945, 100920) difference set in any abelian group of exponent 29470.

2. Benchmark on feasible parameter triples with v <= 5000, k <= v/2, gcd(v, n) > 1, and a prime p | n, p not dividing v (passing k(k-1) = lambda(v-1) and even-v squareness of n; 1047 (v, k, lambda, p) tuples):
  - First Multiplier Theorem (p > lambda): 11 (1.1%)
  - Second Multiplier Theorem (n_1 > lambda, largest divisor of n coprime to v): 48 (4.6%)
  - Corollary 7.5 hypothesis (n / gcd(v, n) > lambda): 217 (20.7%)
  - Theorem A (even at worst-case exponent e = v): 459 (43.8%)
  - Theorem A where the Second Multiplier Theorem does not apply (n_1 <= lambda): 434 (41.5%)
  - Mutually exclusive breakdown of all 459 Theorem A tuples: 90 satisfy condition (i) for all q only, 207 satisfy condition (ii) for all q only, 147 satisfy both (i) for all q and (ii) for all q, and 15 are genuinely mixed.

3. Note on the five Feng et al. families: for 33 of the 34 sampled parameter sets with v < 10^12, Theorem A does not apply (because q is not self-conjugate mod e_q and p is not a power of q mod e_q). Those families satisfy Conjecture 7.1 instead because their character sums factor through a relative difference set R with order a power of p (Proposition 7.6 / Remark 7.7(b)). No counterexample to Conjecture 7.1 was found.

## 5. What remains open

- Conjecture 7.1 remains open in general. A counterexample requires a difference set D with gcd(v, n) > 1, a prime p | n not dividing v, another prime q | n dividing v, and a character chi of G for which sigma_p does not fix the q-part of the ideal (chi(D)) in Z[zeta_{ord(chi)}].
- Formalizing Theorem A in Lean 4 is straightforward given ideal factorization in cyclotomic rings, and would provide a clean verified partial result toward Conjecture 7.1.

## 6. Note on gate verification scope

The independent gate audit (`swarm6/gate/feng-multiplier/GATE.md`, verdict `PASS`) verified Conjecture 7.1 and referenced results verbatim against `arXiv:2612.09665v2`, audited Theorem A and its Corollary line by line, and independently reproduced in Python both the `McFc(q=5, d=1, m=2)` application and the full `459/1047` benchmark numbers (along with the mutually exclusive `(90, 207, 147, 15)` breakdown). The direct construction of `(765, 192, 48)` `E` and `U^5 = 1`, the Paley/twin-prime/Singer scripts, and the `33/34` Feng et al. sample with `v < 10^12` were not re-run during the gate audit, though the cited paper values for `(765, 192, 48)` match Table 2, Remark 6.5, and p. 14 of `arXiv:2612.09665v2`.
