# Release notes: v53.229

Date: 29 December 2026, 22:36 UTC

Problem 293 (`part`, `math.CO`, Sig 5/5): `rota-basis-conjecture`.
Source: G.-C. Rota (1989); R. Huang and G.-C. Rota, Discrete Math. 128 (1994), 225-236; primary reference extended: Eren Ercan, "Linear saturation for Rota's basis conjecture in every rank, and two copies in almost every even rank", `arXiv:2612.11180v1` (7 Dec 2026), Section 14.

- Theorem 1 (valuation-1 singular basis extension): extends Ercan's Section 14 pivot argument (Lemma 14.3 and Proposition 14.4) over a characteristic-zero field K and a discrete valuation ring `(A, m_A)` with uniformizer `pi` and residue field `k = A / m_A` of characteristic 2 to tuples in which `B_2, ..., B_n` lie in `GL_n(A)`, one basis `B_1` lies in `M_n(A)` with `v_pi(det B_1) = 1`, and every element of `B_1` lies in the unique mod-2 circuit of `B_1` (full-support right kernel `w` of `B_1 mod m_A`).
- Novelty relative to `arXiv:2612.11180v1` and `arXiv:2612.11136v1` (Theorem 33): Theorem 1 is new in (i) every covered composite odd rank `n = m + 1` with `AT(m) != 0` (unconditionally all composite odd `n <= 121`, such as `n = 9, 15, 21, 25, ..., 121`, and infinitely many composite odd `n = q + 2` for odd primes `q == 1 mod 3`), even for totally unimodular prefixes `B_2, ..., B_n`; and (ii) every covered prime odd rank `n = p` when `B_2, ..., B_p` lie in `GL_p(A)` at residue characteristic 2 without good reduction at `p`.
- Lemma 2 and Corollary 3: Lemma 2 gives an explicit integral representation of rank-n whirls `W^n` with `det(R) = 2` and `det(B) in {-1, +1}` for every spanning tree `B` of `W_n`. Because every whirl `W^n` and all its parallel extensions are transversal (Oxley, Matroid Theory, 2nd ed., Section 8.4; Matthews 1977) and hence strongly base-orderable (Brualdi 1971; Mason 1972; Ingleton and Piff 1973), Rota's basis conjecture for whirls is already resolved unconditionally by Davies and McDiarmid (1976, Theorem 2) and Wild (1994). Corollary 3 is framed strictly as an illustrative alternative proof for `t in {0, 1, n - 1, n}` copies of `R`, not as a new resolution of whirls.
- Section 4 (auxiliary observation): Laplace obstruction proving that `B_1[supp(phi), supp(w)]` cannot be identically zero for any matrix `B_1 in M_n(A)` with `v_pi(det B_1) = 1`.
- Verification: independently audited in `swarm6/gate/rota-1989/GATE.md` (verdict `PASS`, 30 December 2026) and recorded in `verification/ledger/` as `V-11340`. Both `arXiv:2612.11180v1` and companion paper `arXiv:2612.11136v1` were checked verbatim; literature audited through 29 December 2026. Independent computational verification checked Lemma 2 (`n = 2..6`), whirl transversality (`n = 3..6`), strong base-orderability of `W^4` (2116/2116 pairs), and end-to-end Theorem 1 instances over Q (`n = 3, 5, 9`) and `k = F_4`. No Lean 4 formalisation yet.
- Counts: 282 entries = 279 solved open problems (194 in full, 85 in part) + 2 earlier + 1 withdrawn; 28 disagreements unchanged.

Links:
- [Problem 293 page](https://sebthedoc.github.io/the-price-of-being-right/solved/rota-basis-conjecture.html)
- [PROOF.md](../proofs/open-problems-solved/rota-basis-conjecture/PROOF.md)
- [README.md](../proofs/open-problems-solved/rota-basis-conjecture/README.md)
