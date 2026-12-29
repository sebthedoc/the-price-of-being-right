# Problem 293: Rota's basis conjecture (one full-circuit valuation-1 singular basis extension in odd ranks)

- Status: solved in part (`part`, `math.CO`, Sig 5/5)
- Source: G.-C. Rota (1989); R. Huang and G.-C. Rota, "On the relations of various conjectures on Latin squares and straightening coefficients", Discrete Math. 128 (1994), 225-236; primary reference extended: Eren Ercan, "Linear saturation for Rota's basis conjecture in every rank, and two copies in almost every even rank", `arXiv:2612.11180v1` (7 Dec 2026), Section 14
- Edition: `v53.229`
- Verification: independently audited in `swarm6/gate/rota-1989/GATE.md` (verdict `PASS`, 30 December 2026; ledger `V-11340`). No Lean 4 formalisation yet.

## Files

- `PROOF.md`: literature audit through 29 December 2026 (including companion comparison with Ercan `arXiv:2612.11136v1`, Section 6, Theorem 33 and Corollary 24), Theorem 1 (valuation-1 singular basis extension of Ercan's Section 14 pivot argument at residue characteristic 2), Lemma 2 (integral representation of rank-n whirls W^n), Corollary 3 (honestly framed illustrative alternative proof for whirls with t in {0, 1, n - 1, n}), and Section 4 (Laplace obstruction for valuation-1 matrices).

## Summary

Rota's basis conjecture (1989; Huang and Rota 1994) asks whether any n labelled bases of a rank-n matroid can be partitioned into n disjoint transversal bases. The conjecture remains open in general (and for general vector spaces over characteristic zero in odd ranks n >= 5).

Ercan (`arXiv:2612.11180v1`, Theorem 14.1 and Corollary 14.6) proves the conjecture for all regular matroids of rank n = m + 1 when m >= 2 is even and the ordinary Alon-Tarsi count AT(m) is nonzero (unconditionally all odd n <= 121 and n in {q, q + 2} for odd primes q), using common good reduction at p = 2 so all n input bases lie in GL_n(Z_(2)).

Theorem 1 observes that Ercan's pivot argument (Lemma 14.3 and Proposition 14.4) extends to tuples over a characteristic-zero field K and a discrete valuation ring (A, m_A) with uniformizer pi and residue field k = A / m_A of characteristic 2 in which B_2, ..., B_n lie in GL_n(A), one basis B_1 lies in M_n(A) with v_pi(det B_1) = 1, and every element of B_1 lies in the unique mod-2 circuit of B_1 (full-support right kernel w of B_1 mod m_A). Compared with `arXiv:2612.11180v1` and `arXiv:2612.11136v1` (Theorem 33), Theorem 1 is new in two settings: (i) every covered composite odd rank n = m + 1 with AT(m) != 0 (unconditionally all composite odd n <= 121, such as n = 9, 15, 21, 25, ..., 121, and infinitely many composite odd n = q + 2 for odd primes q == 1 mod 3), even for totally unimodular prefixes B_2, ..., B_n; and (ii) every covered prime odd rank n = p when B_2, ..., B_p lie in GL_p(A) at residue characteristic 2 without good reduction at p.

Lemma 2 gives an explicit integral representation of rank-n whirls W^n with det(R) = 2 and det(B) in {-1, +1} for every spanning tree B of W_n. Because every whirl W^n and all its parallel extensions are transversal (Oxley, Matroid Theory, 2nd ed., Section 8.4; Matthews 1977) and hence strongly base-orderable (Brualdi 1971; Mason 1972; Ingleton and Piff 1973), Rota's basis conjecture for whirls is already resolved unconditionally by Davies and McDiarmid (1976, Theorem 2) and Wild (1994). Corollary 3 is therefore included strictly as an illustrative alternative proof for t in {0, 1, n - 1, n} copies of R, not as a new resolution of whirls. Section 4 proves a Laplace obstruction showing that B_1[supp(phi), supp(w)] cannot be identically zero for any valuation-1 matrix B_1 in M_n(A).

Rota's basis conjecture itself remains open in general.
