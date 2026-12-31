import RouteN
import LemmaF
import LemmaG

/-!
EXISTENCE-v41, App. D s. 16.5: every near-equal six-player game has a stable set. All 15 pairs are
within `ε` of `a`, every triple within `ε` of `b` or of `1 - b`; `0 < a < 1/11`, `b < 3a/2`,
`ε ≤ a/10`, `13 ε ≤ 3a/2 - b`. The routes S (s. 14 with `c = a - 6e`), N (s. 15), F, G are applied
after relabelling the players; a finite check over the 1024 strong/weak systems shows that one of
them always applies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open Finset

namespace VNM.NearEqualAll

variable (v : Finset (Fin 6) → ℝ)

/-- The near-equal games. -/
structure Near (a b ε : ℝ) : Prop where
  zero : ∀ i, v {i} = 0
  sa : Superadditive v
  cs : ConstantSum v
  one : v univ = 1
  pairs : ∀ S : Finset (Fin 6), S.card = 2 → |v S - a| ≤ ε
  triples : ∀ S : Finset (Fin 6), S.card = 3 → |v S - b| ≤ ε ∨ |v S - (1 - b)| ≤ ε

variable {v}

/-! ### Relabelling -/

/-- The game with the players renamed. -/
def rel (σ : Equiv.Perm (Fin 6)) (v : Finset (Fin 6) → ℝ) : Finset (Fin 6) → ℝ :=
  fun S => v (S.map σ.toEmbedding)

lemma map_compl (σ : Equiv.Perm (Fin 6)) (S : Finset (Fin 6)) :
    Sᶜ.map σ.toEmbedding = (S.map σ.toEmbedding)ᶜ := by
  ext i
  rw [mem_compl, mem_map_equiv, mem_map_equiv, mem_compl]

lemma Near.rel {a b ε : ℝ} (h : Near v a b ε) (σ : Equiv.Perm (Fin 6)) :
    Near (rel σ v) a b ε := by
  refine ⟨fun i => ?_, fun S U d => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩
  · unfold NearEqualAll.rel; rw [map_singleton]; exact h.zero _
  · unfold NearEqualAll.rel; rw [map_union]; exact h.sa _ _ ((disjoint_map _).2 d)
  · unfold NearEqualAll.rel; rw [map_compl, map_univ_equiv]; exact h.cs _
  · unfold NearEqualAll.rel; rw [map_univ_equiv]; exact h.one
  · exact h.pairs _ (by rw [card_map]; exact k)
  · exact h.triples _ (by rw [card_map]; exact k)

lemma dom_rel (σ : Equiv.Perm (Fin 6)) (x y : Fin 6 → ℝ) (d : Dominates v x y) :
    Dominates (rel σ v) (fun i => x (σ i)) (fun i => y (σ i)) := by
  obtain ⟨S, ne, le, lt⟩ := d
  have e : (S.map σ.symm.toEmbedding).map σ.toEmbedding = S := by
    ext i
    rw [mem_map_equiv, mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  refine ⟨S.map σ.symm.toEmbedding, ne.map, ?_, fun i hi => ?_⟩
  · have s : ∑ i ∈ S.map σ.symm.toEmbedding, x (σ i) = ∑ i ∈ S, x i := by
      rw [sum_map]; exact sum_congr rfl fun i _ => by simp
    unfold rel
    rw [e, s]; exact le
  · rw [mem_map_equiv, Equiv.symm_symm] at hi
    exact lt _ hi

lemma imp_rel (σ : Equiv.Perm (Fin 6)) (x : Fin 6 → ℝ) :
    x ∈ imputations (rel σ v) ↔ (fun i => x (σ.symm i)) ∈ imputations v := by
  unfold imputations rel
  simp only [Set.mem_setOf_eq, map_univ_equiv, map_singleton, Equiv.coe_toEmbedding]
  rw [Equiv.sum_comp σ.symm x]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · have := h (σ.symm i)
    rwa [Equiv.apply_symm_apply] at this
  · have := h (σ i)
    rwa [Equiv.symm_apply_apply] at this

lemma solvable_rel (σ : Equiv.Perm (Fin 6)) (h : Solvable (rel σ v)) : Solvable v := by
  obtain ⟨K, hK⟩ := h
  have back : ∀ y : Fin 6 → ℝ, (fun i => (fun j => y (σ j)) (σ.symm i)) = y := fun y => by
    funext i; simp
  refine ⟨{y | (fun i => y (σ i)) ∈ K}, isStable_of (fun y hy => ?_) (fun x hx y hy d => ?_)
    (fun y hy out => ?_)⟩
  · have := (imp_rel σ _).1 (hK.1 hy)
    rwa [back] at this
  · exact hK.internal hx hy (dom_rel σ x y d)
  · have yI : (fun i => y (σ i)) ∈ imputations (rel σ v) := (imp_rel σ _).2 (by rwa [back])
    obtain ⟨x, xK, S, ne, le, lt⟩ := hK.external yI out
    refine ⟨fun i => x (σ.symm i), ?_, S.map σ.toEmbedding, ne.map, ?_, fun i hi => ?_⟩
    · show (fun i => x (σ.symm (σ i))) ∈ K
      simpa only [Equiv.symm_apply_apply] using xK
    · have s : ∑ i ∈ S.map σ.toEmbedding, x (σ.symm i) = ∑ i ∈ S, x i := by
        rw [sum_map]; exact sum_congr rfl fun i _ => by simp
      rw [s]; exact le
    · rw [mem_map_equiv] at hi
      have := lt _ hi
      simpa only [Equiv.apply_symm_apply] using this

/-! ### Strong and weak triples -/

section Bounds

variable {a b e : ℝ}

/-- The assumptions of the routes, with a positive spread `e`. -/
structure Good (v : Finset (Fin 6) → ℝ) (a b e : ℝ) : Prop extends Near v a b e where
  e0 : 0 < e
  e10 : 10 * e ≤ a
  e13 : 13 * e ≤ 3 * a / 2 - b
  a11 : a < 1 / 11

lemma Good.rel (h : Good v a b e) (σ : Equiv.Perm (Fin 6)) : Good (rel σ v) a b e :=
  ⟨h.toNear.rel σ, h.e0, h.e10, h.e13, h.a11⟩

lemma Good.pair (h : Good v a b e) (S : Finset (Fin 6)) (k : S.card = 2 := by decide) :
    a - e ≤ v S ∧ v S ≤ a + e := by
  have := abs_le.1 (h.pairs S k)
  constructor <;> linarith [this.1, this.2]

lemma Good.strong (h : Good v a b e) (S : Finset (Fin 6)) (s : 1 / 2 < v S)
    (k : S.card = 3 := by decide) : 1 - b - e ≤ v S ∧ v S ≤ 1 - b + e := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  rcases h.triples S k with t | t <;> have := abs_le.1 t
  · exfalso; linarith [this.2]
  · constructor <;> linarith [this.1, this.2]

lemma Good.weak (h : Good v a b e) (S : Finset (Fin 6)) (s : ¬ 1 / 2 < v S)
    (k : S.card = 3 := by decide) : b - e ≤ v S ∧ v S ≤ b + e := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  rcases h.triples S k with t | t <;> have := abs_le.1 t
  · constructor <;> linarith [this.1, this.2]
  · exfalso; exact s (by linarith [this.1])

/-- The complement of a strong triple is weak. -/
lemma Good.co_s (h : Good v a b e) (S U : Finset (Fin 6)) (s : 1 / 2 < v S)
    (c : Sᶜ = U := by decide) : v U = 1 - v S ∧ ¬ 1 / 2 < v U := by
  have := h.cs S
  rw [c, h.one] at this
  exact ⟨by linarith, not_lt.2 (by linarith)⟩

/-- The complement of a weak triple is strong. -/
lemma Good.co_w (h : Good v a b e) (S U : Finset (Fin 6)) (s : ¬ 1 / 2 < v S)
    (k : S.card = 3 := by decide) (c : Sᶜ = U := by decide) :
    v U = 1 - v S ∧ 1 / 2 < v U := by
  have := h.cs S
  rw [c, h.one] at this
  have w := h.weak S s k
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  exact ⟨by linarith, by linarith [w.2]⟩

lemma Good.compl2 (h : Good v a b e) (S U : Finset (Fin 6)) (c : Sᶜ = U := by decide) :
    v U = 1 - v S := by
  have := h.cs S
  rw [c, h.one] at this
  linarith

lemma Good.mono (h : Good v a b e) (S : Finset (Fin 6)) (i : Fin 6) (U : Finset (Fin 6))
    (d : Disjoint S {i} := by decide) (u : S ∪ {i} = U := by decide) : v S ≤ v U := by
  have := h.sa S {i} d
  rw [h.zero, add_zero, u] at this
  exact this

/-! ### The four routes, on fixed labels -/

open VNM.NearEqualGeneral in
/-- The bounds that give H1-H5. -/
lemma h25 (h : Good v a b e) (s150 : 1 / 2 < v {1, 5, 0}) (s153 : 1 / 2 < v {1, 5, 3})
    (w154 : ¬ 1 / 2 < v {1, 5, 4}) (w152 : ¬ 1 / 2 < v {1, 5, 2}) :
    RouteN.H25 (parc v (a - 6 * e)) ∧ a - e ≤ (parc v (a - 6 * e)).wm ∧
      (parc v (a - 6 * e)).A ≤ a + e := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  have p02 := h.pair {0, 2}
  have p03 := h.pair {0, 3}
  have p04 := h.pair {0, 4}
  have p23 := h.pair {2, 3}
  have p24 := h.pair {2, 4}
  have p34 := h.pair {3, 4}
  have p15 := h.pair {1, 5}
  have s1 := h.strong _ (h.co_w {1, 5, 2} {0, 3, 4} w152).2
  have s2 := h.strong _ (h.co_w {1, 5, 4} {0, 2, 3} w154).2
  have r0 := h.weak _ (h.co_s {1, 5, 0} {2, 3, 4} s150).2
  have r3 := h.weak _ (h.co_s {1, 5, 3} {0, 2, 4} s153).2
  have vT : v {0, 2, 3, 4} = 1 - v {1, 5} := h.compl2 {1, 5} {0, 2, 3, 4}
  have m1 := h.mono {0, 3, 4} 2 {0, 2, 3, 4}
  have m2 := h.mono {0, 2, 3} 4 {0, 2, 3, 4}
  set g := parc v (a - 6 * e) with hg
  have gp : g.p = a - 6 * e := rfl
  have gq : g.q = 1 - (a - 6 * e) := rfl
  change a - e ≤ g.a02 ∧ g.a02 ≤ a + e at p02
  change a - e ≤ g.a03 ∧ g.a03 ≤ a + e at p03
  change a - e ≤ g.a04 ∧ g.a04 ≤ a + e at p04
  change a - e ≤ g.a23 ∧ g.a23 ≤ a + e at p23
  change a - e ≤ g.a24 ∧ g.a24 ≤ a + e at p24
  change a - e ≤ g.a34 ∧ g.a34 ≤ a + e at p34
  change 1 - b - e ≤ g.s1 ∧ g.s1 ≤ 1 - b + e at s1
  change 1 - b - e ≤ g.s2 ∧ g.s2 ≤ 1 - b + e at s2
  change b - e ≤ g.r0 ∧ g.r0 ≤ b + e at r0
  change b - e ≤ g.r3 ∧ g.r3 ≤ b + e at r3
  change g.s1 ≤ v {0, 2, 3, 4} at m1
  change g.s2 ≤ v {0, 2, 3, 4} at m2
  have wl : a - e ≤ g.wm :=
    le_min (le_min p02.1 p04.1) (le_min p23.1 p34.1)
  have wu : g.wm ≤ a + e := (min_le_left _ _).trans ((min_le_left _ _).trans p02.2)
  have Au : g.A ≤ a + e :=
    max_le p02.2 (max_le p03.2 (max_le p04.2 (max_le p23.2 (max_le p24.2 p34.2))))
  have Al : a - e ≤ g.A := p02.1.trans (le_max_left _ _)
  have h1l : 5 * e ≤ g.h1 := by unfold G.h1; linarith [p15.1]
  have h2l : 5 * e ≤ g.h2 := by unfold G.h2; linarith [p15.1]
  have h1l' : b - a + 5 * e ≤ g.h1 := by unfold G.h1; linarith
  have h2l' : b - a + 5 * e ≤ g.h2 := by unfold G.h2; linarith
  have f1u : g.f1 ≤ a / 2 + 3 / 2 * e := by unfold G.f1; linarith
  have f1l : a / 2 - 3 / 2 * e ≤ g.f1 := by unfold G.f1; linarith
  have f2u : g.f2 ≤ a / 2 + 3 / 2 * e := by unfold G.f2 G.f1; linarith
  have f2l : a / 2 - 3 / 2 * e ≤ g.f2 := by unfold G.f2 G.f1; linarith
  have kl : 4 * e < g.kap := by unfold G.kap G.sg G.f1 G.h1; linarith
  have dX : |g.dX| ≤ 4 * e := by
    have : g.dX = g.a04 - g.a02 + (g.s2 - g.s1) := by unfold G.dX G.f2 G.f1; ring
    rw [this, abs_le]; constructor <;> linarith
  have dY : |g.dY| ≤ 4 * e := by
    have : g.dY = g.a34 - g.a23 + (g.s2 - g.s1) := by unfold G.dY G.f2 G.f1; ring
    rw [this, abs_le]; constructor <;> linarith
  have dX' := abs_le.1 dX
  have dY' := abs_le.1 dY
  have du : g.du ≤ 4 * e := max_le (by linarith) (max_le dX'.2 dY'.2)
  have dv : g.dv ≤ 4 * e :=
    max_le (by linarith) (max_le (by linarith [dX'.1]) (by linarith [dY'.1]))
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩, wl, Au⟩

open VNM.NearEqualGeneral in
theorem route_O (h : Good v a b e) (s150 : 1 / 2 < v {1, 5, 0}) (s153 : 1 / 2 < v {1, 5, 3})
    (w154 : ¬ 1 / 2 < v {1, 5, 4}) (w152 : ¬ 1 / 2 < v {1, 5, 2})
    (s104 : 1 / 2 < v {1, 0, 4}) (s132 : 1 / 2 < v {1, 3, 2}) : Solvable v := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  obtain ⟨H, wl, Au⟩ := h25 h s150 s153 w154 w152
  have k1 := h.weak _ (h.co_s {1, 0, 4} {2, 3, 5} s104).2
  have k3 := h.weak _ (h.co_s {1, 3, 2} {0, 4, 5} s132).2
  have p03 := h.pair {0, 3}
  set g := parc v (a - 6 * e) with hg
  have gp : g.p = a - 6 * e := rfl
  change a - e ≤ g.a03 ∧ g.a03 ≤ a + e at p03
  change b - e ≤ g.k1 ∧ g.k1 ≤ b + e at k1
  change b - e ≤ g.k3 ∧ g.k3 ≤ b + e at k3
  have Ku : g.K ≤ b + e := max_le k1.2 k3.2
  have H' : g.Hyp :=
    ⟨by linarith, by linarith [p03.1], H.H2, H.H3a, H.H3b, H.H3c, H.H3d, H.H4a, H.H4b, H.H4c,
      H.H5a, H.H5b, H.H5c, H.H5d, H.H5e, H.H5f, by linarith⟩
  exact ⟨_, stable_c h.sa h.zero h.cs h.one (a - 6 * e) (by linarith) H'⟩

open VNM.NearEqualGeneral in
theorem route_N (h : Good v a b e) (s150 : 1 / 2 < v {1, 5, 0}) (s153 : 1 / 2 < v {1, 5, 3})
    (w154 : ¬ 1 / 2 < v {1, 5, 4}) (w152 : ¬ 1 / 2 < v {1, 5, 2})
    (s103 : 1 / 2 < v {1, 0, 3}) (s142 : 1 / 2 < v {1, 4, 2}) : Solvable v := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  obtain ⟨H, wl, Au⟩ := h25 h s150 s153 w154 w152
  have r245 := h.weak _ (h.co_s {1, 0, 3} {2, 4, 5} s103).2
  have r035 := h.weak _ (h.co_s {1, 4, 2} {0, 3, 5} s142).2
  have wA : (parc v (a - 6 * e)).wm ≤ (parc v (a - 6 * e)).A :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (le_max_left _ _)
  exact RouteN.solvable h.sa h.zero h.cs h.one (a - 6 * e) (by linarith) H (by linarith)
    (by linarith [r245.2]) (by linarith [r035.2])

/-- `T = N - {1,5}`. -/
abbrev T : Finset (Fin 6) := {0, 2, 3, 4}

theorem route_F (h : Good v a b e) (s150 : 1 / 2 < v {1, 5, 0}) (s152 : 1 / 2 < v {1, 5, 2})
    (s153 : 1 / 2 < v {1, 5, 3}) (s154 : 1 / 2 < v {1, 5, 4}) : Solvable v := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  have p15 := h.pair {1, 5}
  have H : LemmaF.Hyp v T 1 5 (a + e) (b + e) (a + e) ((a + e) / 2) := by
    refine ⟨h.zero, ?_, h.sa, h.one, by decide, by decide, by decide,
      h.compl2 {1, 5} T, fun t ht => ?_, fun i _ j _ ij => ?_, fun t ht => ?_, fun t ht => ?_,
      le_rfl, by linarith, by linarith [p15.2], by linarith [p15.2], by linarith [p15.2],
      by linarith [p15.2], by linarith [p15.2], by linarith [p15.2], by linarith [p15.2]⟩
    · have := h.cs ∅
      rw [compl_empty] at this
      linarith
    · simp only [T, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact h.compl2 {5, 0} _
      · exact h.compl2 {5, 2} _
      · exact h.compl2 {5, 3} _
      · exact h.compl2 {5, 4} _
    · exact (h.pair _ (card_pair ij)).2
    · simp only [T, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [show T.erase 0 = ({2, 3, 4} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 0} _ s150).2).2
      · rw [show T.erase 2 = ({0, 3, 4} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 2} _ s152).2).2
      · rw [show T.erase 3 = ({0, 2, 4} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 3} _ s153).2).2
      · rw [show T.erase 4 = ({0, 2, 3} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 4} _ s154).2).2
    · simp only [T, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact (h.pair {5, 0}).2
      · exact (h.pair {5, 2}).2
      · exact (h.pair {5, 3}).2
      · exact (h.pair {5, 4}).2
  exact H.solvable

theorem route_G (h : Good v a b e) (s150 : 1 / 2 < v {1, 5, 0}) (s153 : 1 / 2 < v {1, 5, 3})
    (s154 : 1 / 2 < v {1, 5, 4}) (s103 : 1 / 2 < v {1, 0, 3}) (s104 : 1 / 2 < v {1, 0, 4})
    (s134 : 1 / 2 < v {1, 3, 4}) (s034 : 1 / 2 < v {0, 3, 4}) : Solvable v := by
  have e0 := h.e0
  have e13 := h.e13
  have e10 := h.e10
  have a11 := h.a11
  have p15 := h.pair {1, 5}
  have S := h.strong _ s034
  have e2 : T.erase 2 = ({0, 3, 4} : Finset (Fin 6)) := by decide
  have H : LemmaG.Hyp v T 1 5 2 (a + e) (b + e) := by
    refine ⟨h.zero, h.sa, h.one, by decide, by decide, by decide, by decide, h.compl2 {1, 5} T,
      fun i _ j _ ij => (h.pair _ (card_pair ij)).2, fun x hx xs => ?_, by linarith, ?_, ?_,
      fun x hx y hy xs ys xy => ?_⟩
    · simp only [T, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [show T.erase 0 = ({2, 3, 4} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 0} _ s150).2).2
      · exact absurd rfl xs
      · rw [show T.erase 3 = ({0, 2, 4} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 3} _ s153).2).2
      · rw [show T.erase 4 = ({0, 2, 3} : Finset (Fin 6)) by decide]
        exact (h.weak _ (h.co_s {1, 5, 4} _ s154).2).2
    · rw [e2]; linarith [S.1, p15.2]
    · rw [e2]
      have : max (a + e) (b + e) < 1 / 3 - b - e := max_lt (by linarith [S.1, S.2]) (by
        linarith [S.1, S.2])
      linarith [S.1]
    · have key : ∀ U : Finset (Fin 6), 1 / 2 < v U → U.card = 3 → 2 / 3 < v U - v {1, 5} :=
        fun U s k => by linarith [(h.strong U s k).1, p15.2]
      simp only [T, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl xy
          | exact absurd rfl xs
          | exact absurd rfl ys
          | exact key _ s103 (by decide)
          | exact key _ s104 (by decide)
          | exact key _ s134 (by decide)
          | (rw [show ({1, 3, 0} : Finset (Fin 6)) = {1, 0, 3} by decide]
             exact key _ s103 (by decide))
          | (rw [show ({1, 4, 0} : Finset (Fin 6)) = {1, 0, 4} by decide]
             exact key _ s104 (by decide))
          | (rw [show ({1, 4, 3} : Finset (Fin 6)) = {1, 3, 4} by decide]
             exact key _ s134 (by decide))
  exact H.solvable

end Bounds

/-! ### The finite check over the strong/weak systems -/

/-- The ten triples through player `0`; their complements are the other ten. -/
def trip : Fin 10 → Finset (Fin 6) := ![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {0, 3, 5}, {0, 4, 5}]

/-- A coalition as a bit mask. -/
def mask (S : Finset (Fin 6)) : ℕ := ∑ i ∈ S, 2 ^ (i : ℕ)

/-- Is the triple with mask `t` strong in the system `m`? -/
def bit (m t : ℕ) : Bool :=
  if t = 7 then m.testBit 0 else if t = 11 then m.testBit 1 else if t = 19 then m.testBit 2
  else if t = 35 then m.testBit 3 else if t = 13 then m.testBit 4 else if t = 21 then m.testBit 5
  else if t = 37 then m.testBit 6 else if t = 25 then m.testBit 7 else if t = 41 then m.testBit 8
  else if t = 49 then m.testBit 9
  else if t = 56 then !m.testBit 0 else if t = 52 then !m.testBit 1
  else if t = 44 then !m.testBit 2 else if t = 28 then !m.testBit 3
  else if t = 50 then !m.testBit 4 else if t = 42 then !m.testBit 5
  else if t = 26 then !m.testBit 6 else if t = 38 then !m.testBit 7
  else if t = 22 then !m.testBit 8 else !m.testBit 9

inductive Route | o | n | f | g

/-- What a route needs, on its fixed labels. -/
def req : Route → List (Fin 6 × Fin 6 × Fin 6 × Bool)
  | .o => [(1, 5, 0, true), (1, 5, 3, true), (1, 5, 4, false), (1, 5, 2, false), (1, 0, 4, true),
      (1, 3, 2, true)]
  | .n => [(1, 5, 0, true), (1, 5, 3, true), (1, 5, 4, false), (1, 5, 2, false), (1, 0, 3, true),
      (1, 4, 2, true)]
  | .f => [(1, 5, 0, true), (1, 5, 2, true), (1, 5, 3, true), (1, 5, 4, true)]
  | .g => [(1, 5, 0, true), (1, 5, 3, true), (1, 5, 4, true), (1, 0, 3, true), (1, 0, 4, true),
      (1, 3, 4, true), (0, 3, 4, true)]

/-- Does the system `m` meet the route after relabelling by `p`? -/
def check (m : ℕ) (c : Route × (Fin 6 → Fin 6)) : Bool :=
  (req c.1).all fun r =>
    bit m (2 ^ (c.2 r.1 : ℕ) + 2 ^ (c.2 r.2.1 : ℕ) + 2 ^ (c.2 r.2.2.1 : ℕ)) == r.2.2.2

/-- The relabellings used. -/
def certs : List (Route × (Fin 6 → Fin 6)) :=
  [(.f, ![0,1,2,3,4,5]),
    (.f, ![0,2,1,3,5,4]),
    (.f, ![1,0,2,4,5,3]),
    (.f, ![0,1,2,3,5,4]),
    (.f, ![0,2,1,3,4,5]),
    (.f, ![0,1,2,4,5,3]),
    (.f, ![1,0,2,3,4,5]),
    (.f, ![0,3,1,2,5,4]),
    (.f, ![1,0,3,4,5,2]),
    (.f, ![0,1,3,4,5,2]),
    (.f, ![0,3,1,2,4,5]),
    (.f, ![1,0,2,3,5,4]),
    (.f, ![0,2,1,4,5,3]),
    (.f, ![0,4,1,2,3,5]),
    (.f, ![2,0,3,4,5,1]),
    (.o, ![0,1,2,3,4,5]),
    (.o, ![0,1,2,4,3,5]),
    (.o, ![0,1,2,5,3,4]),
    (.o, ![0,1,3,2,4,5]),
    (.o, ![0,2,1,4,5,3]),
    (.o, ![0,2,1,5,4,3]),
    (.o, ![0,2,4,3,1,5]),
    (.o, ![0,3,1,4,5,2]),
    (.o, ![0,3,1,5,4,2]),
    (.o, ![0,4,1,5,3,2]),
    (.o, ![1,2,3,4,5,0]),
    (.o, ![1,2,4,5,3,0]),
    (.n, ![1,0,2,4,3,5]),
    (.n, ![1,2,0,5,4,3]),
    (.n, ![1,4,0,3,5,2]),
    (.n, ![1,5,0,4,2,3]),
    (.n, ![2,0,1,3,4,5]),
    (.n, ![2,0,1,3,5,4]),
    (.n, ![2,3,0,4,1,5]),
    (.n, ![3,1,0,5,2,4]),
    (.n, ![0,1,3,5,4,2]),
    (.n, ![0,1,4,3,5,2]),
    (.n, ![0,2,3,5,4,1]),
    (.n, ![0,3,2,4,5,1]),
    (.n, ![0,5,1,4,3,2]),
    (.n, ![1,2,0,5,3,4]),
    (.n, ![1,2,4,3,5,0]),
    (.n, ![1,3,4,2,5,0]),
    (.n, ![1,5,2,4,3,0]),
    (.n, ![2,3,0,4,5,1]),
    (.n, ![2,4,0,5,3,1]),
    (.o, ![0,3,4,5,2,1]),
    (.n, ![0,2,1,3,5,4]),
    (.n, ![0,2,1,4,3,5]),
    (.n, ![0,4,2,1,3,5]),
    (.n, ![1,5,0,2,4,3]),
    (.n, ![2,3,1,4,5,0]),
    (.n, ![2,5,1,3,4,0]),
    (.n, ![3,0,2,4,5,1]),
    (.n, ![3,1,0,5,4,2]),
    (.o, ![0,3,2,5,1,4]),
    (.n, ![0,1,2,4,5,3]),
    (.n, ![0,1,2,5,3,4]),
    (.n, ![0,3,1,2,4,5]),
    (.n, ![0,4,2,1,5,3]),
    (.n, ![0,4,3,1,5,2]),
    (.n, ![1,3,0,2,4,5]),
    (.n, ![1,4,0,3,2,5]),
    (.n, ![2,1,0,5,3,4]),
    (.n, ![3,5,0,4,1,2]),
    (.o, ![1,4,2,5,3,0]),
    (.o, ![2,3,5,4,0,1]),
    (.o, ![2,4,1,5,0,3]),
    (.o, ![3,4,1,5,0,2]),
    (.o, ![1,3,2,4,5,0]),
    (.o, ![1,3,2,5,0,4]),
    (.n, ![1,5,0,2,3,4]),
    (.n, ![2,0,1,5,4,3]),
    (.n, ![2,5,0,3,4,1]),
    (.n, ![3,2,0,4,1,5]),
    (.n, ![3,5,1,4,2,0]),
    (.n, ![4,0,2,5,3,1]),
    (.n, ![4,1,2,5,3,0]),
    (.o, ![2,3,4,5,0,1]),
    (.n, ![0,3,1,2,5,4]),
    (.n, ![0,4,1,2,5,3]),
    (.n, ![1,2,3,4,5,0]),
    (.n, ![2,0,1,4,5,3]),
    (.o, ![0,1,4,5,2,3]),
    (.o, ![1,2,0,3,4,5]),
    (.n, ![0,1,2,3,5,4]),
    (.n, ![0,2,4,3,5,1]),
    (.n, ![0,3,4,2,5,1]),
    (.n, ![0,4,1,3,5,2]),
    (.n, ![1,2,0,4,3,5]),
    (.n, ![1,2,3,5,4,0]),
    (.g, ![0,1,2,3,4,5]),
    (.g, ![0,1,3,2,4,5]),
    (.g, ![0,1,4,2,3,5]),
    (.g, ![0,1,5,2,3,4]),
    (.g, ![0,2,1,3,4,5]),
    (.g, ![1,2,0,3,4,5])]

lemma certs_inj : ∀ c ∈ certs, Function.Injective c.2 := by decide

set_option maxRecDepth 100000 in
/-- Every one of the 1024 systems is met. -/
lemma cover : ∀ m < 1024, certs.any (check m) = true := by decide

/-- **Every near-equal six-player game has a stable set.** -/
theorem near_equal (v : Finset (Fin 6) → ℝ) (a b ε : ℝ) (a0 : 0 < a) (a11 : a < 1 / 11)
    (ab : b < 3 * a / 2) (ε1 : ε ≤ a / 10) (ε2 : 13 * ε ≤ 3 * a / 2 - b)
    (h : Near v a b ε) : Solvable v := by
  -- a positive spread
  set e := min (a / 10) ((3 * a / 2 - b) / 13) with he
  have e0 : 0 < e := lt_min (by linarith) (by linarith)
  have εe : ε ≤ e := le_min ε1 (by linarith)
  have m1 : e ≤ a / 10 := min_le_left _ _
  have m2 : e ≤ (3 * a / 2 - b) / 13 := min_le_right _ _
  have G : Good v a b e :=
    ⟨⟨h.zero, h.sa, h.cs, h.one, fun S k => (h.pairs S k).trans εe,
      fun S k => (h.triples S k).imp (fun t => t.trans εe) (fun t => t.trans εe)⟩,
      e0, by linarith, by linarith, a11⟩
  set f : Fin 10 → Bool := fun k => decide (1 / 2 < v (trip k)) with hf
  set m := Nat.ofBits f with hm
  have mlt : m < 1024 := Nat.ofBits_lt_two_pow f
  have tb : ∀ k : Fin 10, m.testBit k = f k := fun k => by
    rw [hm, Nat.testBit_ofBits, dif_pos k.2]
  -- the bit of every triple tells whether it is strong
  have strong : ∀ S : Finset (Fin 6), S.card = 3 → (bit m (mask S) = true ↔ 1 / 2 < v S) := by
    intro S k
    have all : ∀ S : Finset (Fin 6), S.card = 3 → ∃ j : Fin 10, S = trip j ∨ S = (trip j)ᶜ := by
      decide
    have c3 : ∀ j, (trip j).card = 3 := by decide
    have low : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)) = m.testBit j := by
      intro m j
      fin_cases j <;> rfl
    have high : ∀ (m : ℕ) (j : Fin 10), bit m (mask (trip j)ᶜ) = !m.testBit j := by
      intro m j
      fin_cases j <;> rfl
    obtain ⟨j, rfl | rfl⟩ := all S k
    · rw [low, tb, hf]; exact decide_eq_true_iff
    · rw [high, tb, hf]
      have cs := h.cs (trip j)
      rw [h.one] at cs
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro w
        have := (G.co_w (trip j) _ w (c3 j) rfl).2
        exact this
      · intro s w
        have := (G.co_s (trip j) _ w rfl).2
        exact this s
  have := cover m mlt
  rw [List.any_eq_true] at this
  obtain ⟨⟨r, p⟩, mem, ok⟩ := this
  set σ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective p (Finite.injective_iff_bijective.1 (certs_inj _ mem)) with hσ
  have G' := G.rel σ
  refine solvable_rel σ ?_
  unfold check at ok
  rw [List.all_eq_true] at ok
  have val : ∀ x y z : Fin 6, ∀ w : Bool, (x, y, z, w) ∈ req r → x ≠ y → x ≠ z → y ≠ z →
      (w = true → 1 / 2 < rel σ v {x, y, z}) ∧ (w = false → ¬ 1 / 2 < rel σ v {x, y, z}) := by
    intro x y z w hr xy xz yz
    have := ok _ hr
    rw [beq_iff_eq] at this
    have inj := certs_inj _ mem
    have pxy : p x ≠ p y := fun k => xy (inj k)
    have pxz : p x ≠ p z := fun k => xz (inj k)
    have pyz : p y ≠ p z := fun k => yz (inj k)
    have img : ({x, y, z} : Finset (Fin 6)).map σ.toEmbedding = {p x, p y, p z} := by
      rw [map_insert, map_insert, map_singleton]; rfl
    have card : ({p x, p y, p z} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by simp [pxy, pxz]), card_pair pyz]
    have msk : mask {p x, p y, p z} = 2 ^ (p x : ℕ) + 2 ^ (p y : ℕ) + 2 ^ (p z : ℕ) := by
      unfold mask
      rw [sum_insert (by simp [pxy, pxz]), sum_pair pyz, add_assoc]
    have s := strong _ card
    rw [msk, this] at s
    unfold rel
    rw [img]
    exact ⟨fun k => s.1 k, fun k c => by rw [k] at s; exact Bool.false_ne_true (s.2 c)⟩
  have yes : ∀ x y z : Fin 6, (x, y, z, true) ∈ req r → x ≠ y → x ≠ z → y ≠ z →
      1 / 2 < rel σ v {x, y, z} := fun x y z m a b c => (val x y z true m a b c).1 rfl
  have no : ∀ x y z : Fin 6, (x, y, z, false) ∈ req r → x ≠ y → x ≠ z → y ≠ z →
      ¬ 1 / 2 < rel σ v {x, y, z} := fun x y z m a b c => (val x y z false m a b c).2 rfl
  cases r
  · exact route_O G' (yes 1 5 0 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 3 (by simp [req]) (by decide) (by decide) (by decide))
      (no 1 5 4 (by simp [req]) (by decide) (by decide) (by decide))
      (no 1 5 2 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 0 4 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 3 2 (by simp [req]) (by decide) (by decide) (by decide))
  · exact route_N G' (yes 1 5 0 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 3 (by simp [req]) (by decide) (by decide) (by decide))
      (no 1 5 4 (by simp [req]) (by decide) (by decide) (by decide))
      (no 1 5 2 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 0 3 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 4 2 (by simp [req]) (by decide) (by decide) (by decide))
  · exact route_F G' (yes 1 5 0 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 2 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 3 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 4 (by simp [req]) (by decide) (by decide) (by decide))
  · exact route_G G' (yes 1 5 0 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 3 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 5 4 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 0 3 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 0 4 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 1 3 4 (by simp [req]) (by decide) (by decide) (by decide))
      (yes 0 3 4 (by simp [req]) (by decide) (by decide) (by decide))

/-! ### A member: the hypotheses are not empty -/

/-- All pairs `1/20`, every triple through player `0` strong. -/
noncomputable def member : Finset (Fin 6) → ℝ := fun S =>
  if S.card ≤ 1 then 0
  else if S.card = 2 then 1 / 20
  else if S.card = 3 then (if 0 ∈ S then 93 / 100 else 7 / 100)
  else if S.card = 4 then 19 / 20
  else 1

/-- The worth by size and by whether player `0` is in. -/
noncomputable def val (n : ℕ) (z : Bool) : ℝ :=
  if n ≤ 1 then 0
  else if n = 2 then 1 / 20
  else if n = 3 then (if z then 93 / 100 else 7 / 100)
  else if n = 4 then 19 / 20
  else 1

lemma member_val (S : Finset (Fin 6)) : member S = val S.card (decide (0 ∈ S)) := by
  unfold member val
  simp only [decide_eq_true_eq]

lemma val_add : ∀ n < 7, ∀ k < 7, n + k ≤ 6 → ∀ x y : Bool, (x && y) = false →
    (n = 0 → x = false) → (k = 0 → y = false) → val n x + val k y ≤ val (n + k) (x || y) := by
  intro n hn k hk h x y xy x0 y0
  interval_cases n <;> interval_cases k <;> cases x <;> cases y <;>
    simp [val] at * <;> norm_num

lemma val_compl : ∀ n < 7, ∀ x : Bool, (n = 0 → x = false) → (n = 6 → x = true) →
    val n x + val (6 - n) (!x) = 1 := by
  intro n hn x x0 x6
  interval_cases n <;> cases x <;> simp [val] at * <;> norm_num

lemma member_near : Near member (1 / 20) (7 / 100) 0 := by
  have lt7 : ∀ S : Finset (Fin 6), S.card < 7 := fun S =>
    Nat.lt_succ_of_le (le_trans (card_le_univ S) (by simp))
  have emp : ∀ S : Finset (Fin 6), S.card = 0 → decide ((0 : Fin 6) ∈ S) = false := fun S k => by
    rw [card_eq_zero] at k; subst k; rfl
  refine ⟨fun i => ?_, fun S U d => ?_, fun S => ?_, ?_, fun S k => ?_, fun S k => ?_⟩
  · rw [member_val, card_singleton]; simp [val]
  · rw [member_val, member_val, member_val, card_union_of_disjoint d,
      show decide ((0 : Fin 6) ∈ S ∪ U) = (decide (0 ∈ S) || decide (0 ∈ U)) by simp]
    refine val_add _ (lt7 S) _ (lt7 U) ?_ _ _ ?_ (emp S) (emp U)
    · rw [← card_union_of_disjoint d]
      exact Nat.lt_succ_iff.1 (lt7 _)
    · rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h : (0 : Fin 6) ∈ S
      · exact Or.inr (disjoint_left.1 d h)
      · exact Or.inl h
  · rw [member_val, member_val, member_val, card_compl, Fintype.card_fin,
      show decide ((0 : Fin 6) ∈ Sᶜ) = !decide (0 ∈ S) by simp]
    have u : val (univ : Finset (Fin 6)).card (decide ((0 : Fin 6) ∈ (univ : Finset (Fin 6)))) = 1 := by
      simp [val]
    rw [u]
    refine val_compl _ (lt7 S) _ (emp S) fun k => ?_
    have : S = univ := eq_univ_of_card S (by simpa using k)
    simp [this]
  · rw [member_val]; simp [val]
  · rw [member_val, k]; simp [val]
  · rw [member_val, k]
    by_cases h : (0 : Fin 6) ∈ S
    · right; simp [val, h]; norm_num
    · left; simp [val, h]

theorem member_solvable : Solvable member :=
  near_equal member (1 / 20) (7 / 100) 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) member_near

end VNM.NearEqualAll

#print axioms VNM.NearEqualAll.cover
#print axioms VNM.NearEqualAll.near_equal
#print axioms VNM.NearEqualAll.member_solvable
