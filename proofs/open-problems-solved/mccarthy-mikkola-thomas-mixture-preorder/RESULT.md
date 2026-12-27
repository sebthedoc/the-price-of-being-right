# A closed mixture preorder is always multi-representable

27 December 2026. Proof and Lean file by AI, checked by a second AI agent; no human referee. We have found no earlier solution, but the literature search was not exhaustive.

**Answer: yes.** With the weak topology, Cl (closed graph) implies MR (multi-representation). With the paper's Theorem 2.5
(MR ⇒ Cl), Cl ⇔ MR for every mixture space, in any dimension.

## The question

McCarthy, Mikkola, Thomas, "Expected utility theory on mixture spaces without the completeness axiom"
(arXiv 2102.06898v1; J. Math. Economics 97 (2021) 102538): "For us, it is an open question whether Cl and MR are
equivalent."

## Proven

Setting: M is a convex set in a real vector space V; ≿ is a preorder on M with strong independence
(x ≿ y ⇔ xαz ≿ yαz for α in (0,1)); M carries the weak topology; the graph of ≿ is closed in M × M.

**Proof.** Let Φ be all linear functionals on V that are monotone for ≿. Suppose u(x0) ≥ u(y0) for every u in Φ. We show
x0 ≿ y0.

1. Let w be a point of M, E = span(M − w), and C = {λ(x − y) : λ > 0, x ≿ y}. C is a convex cone in E, and
   x − y = λ(x′ − y′) with x′ ≿ y′ implies x ≿ y (standard, by strong independence). Put z = x0 − y0 ∈ E. Every linear
   g on E that is nonnegative on C extends to an element of Φ, so g(z) ≥ 0.
2. For a finite set F of linear functionals on V and ε > 0, let N = {a ∈ M − w : |f(a)| ≤ ε for all f ∈ F} and
   U = N − N. U is convex, symmetric, and absorbing in E.
3. Therefore C meets z + U. If not, z is not in C + U, a convex set containing 0 in its algebraic interior.
   Hahn–Banach with the gauge of C + U gives g with g(z) = 1 and g ≤ 1 on C + U. Since C is a cone, g ≤ 0 on C. Then −g
   contradicts step 1.
4. So there are c ∈ C and a, b ∈ N with c = z + a − b. The points P = (x0 + w + a)/2 and Q = (y0 + w + b)/2 lie in M,
   and P − Q = c/2, so P ≿ Q.
5. Index by (F, ε). Then a → 0 and b → 0 weakly, so P → (x0 + w)/2 and Q → (y0 + w)/2, both in M. The graph is closed,
   so (x0 + w)/2 ≿ (y0 + w)/2. By strong independence, x0 ≿ y0. ∎

**Why it works.** The weak closure of the cone C is approached by z + (a − b), where the error splits into two pieces
that each lie in M − w and each tend to 0. So the approximating pairs converge inside M. No assumption on the dimension
or on countable domination is used.

**Consistency with the paper.** Its examples of MC or Con without MR (4.3, 4.12) do not have closed graphs, so there is
no conflict. Con is still not sufficient (their Theorem 2.5).

## Lean

[`Mixture.lean`](Mixture.lean) (Lean 4.36.0, Mathlib v4.36.0):

- `closed_mixture_preorder_multi_representable`: Cl ⇒ MR
- `multi_representable_closed`: MR ⇒ Cl

Both compile with no `sorry`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`. Only linter
warnings remain. To check:

    lake env lean Mixture.lean      # in a project with Mathlib, Lean 4.36.0

**Modelling choices (check these when reviewing).**

- The mixture space is taken as a convex subset of a real vector space. The classical embedding theorem for mixture
  spaces (used by the paper in §4.1) is **not** formalised.
- The weak topology is induced by all linear functionals on V. Mixture-preserving functions on a convex set are
  restrictions of affine functions, so this is the paper's topology; that identification is also not formalised.
- The representation found consists of restrictions of linear functionals, which are mixture-preserving.

## Computed

Nothing numerical.

## Status search (27 December 2026)

- arXiv lists only v1. A revised repository copy of the article (ora.ox.ac.uk) still calls the question open. The
  publisher's version was not read.
- P. Leonetti, *Expected multi-utility representations of preferences over lotteries*, arXiv:2210.04739, treats the
  special case where M consists of finitely supported lotteries on a set.
- Semantic Scholar lists 11 citing works. Titles, and abstracts or citation contexts where given, show no answer.
  Full texts were **not** read.
- Three web searches found no answer.
- OpenAlex was not available (daily limit).

## Open / not done

- **Novelty is not certain.** The argument is short and elementary (a neighbourhood argument in the finest locally
  convex topology). It could be folklore in functional analysis; one targeted search found nothing. The authors or a
  specialist in ordered vector spaces would know.
- No independent human review of the proof or of the Lean statement.
- Not addressed: the paper's other questions (a useful necessary and sufficient strengthening of MC without topology;
  whether Cl can be weakened to Con in the Dubra–Maccheroni–Ok theorem).
- The authors have not been contacted.
