import AKEqualAll

/-!
# Equal risk tolerances: at least three equilibria on a nonempty open set of beliefs

The degree theorem of the companion manuscript is NOT formalised here. It is the explicit hypothesis
`AKThreeEquilibria.DegreeTheorem δ` of every headline theorem (no axiom is declared): if all
equilibria of a game are regular, the signs of `det J_r` over them add up to `+1`.
That the equilibrium conditions describe Nash equilibrium is the theorem of Anthropelos and
Kardaras, cited and not formalised.

Machine-checked, given that hypothesis:
* `AKThreeEquilibria.three_equilibria_equal_tolerances`: `δ_i = 1/n`, `n ≥ 7` and `m ≥ 4`, or
  `n ≥ 5` and `m ≥ 5`;
* `AKThreeEquilibria.three_equilibria_all_n4_m3`: every `n ≥ 4`, `m ≥ 3`, suitable tolerances;
* `AKThreeEquilibria.three_equilibria_of_negative_witness`: the general step.

The argument: `Psi` sends an allocation with its pricing measure to the beliefs under which it is
an equilibrium; `dPsi` is invertible exactly where `det J_r ≠ 0` (`det_fderiv_Psi`); Sard's theorem
gives a regular value near a witness with `det J_r < 0`; the hypothesis gives three equilibria
there; the inverse function theorem keeps them nearby.
-/

namespace AKThreeEquilibria

open AKAllN4 AKEqualAll
open scoped BigOperators Topology
open Filter MeasureTheory

/-- The degree theorem of the companion manuscript, as a HYPOTHESIS (it is not formalised here):
if every equilibrium of a game with these risk tolerances is regular (`det J_r ≠ 0`), then the
equilibria are finitely many and the signs of `det J_r` over them add up to `+1`. -/
def DegreeTheorem {N M : ℕ} (δ : Fin (N + 1) → ℝ) : Prop :=
  ∀ (Qs : Fin (M + 1) → ℝ) (Cs : Fin (N + 1) → Fin (M + 1) → ℝ),
    (∀ w, 0 < Qs w) → (∑ w, Qs w = 1) → (∀ w, ∑ i, Cs i w = 0) →
    (∀ i, ∑ w, Qs w * Cs i w = 0) →
    (∀ z C p, IsEquilibrium δ Qs Cs z C p → (JrStd δ p C).det ≠ 0) →
    ∃ s : Finset ((Fin (N + 1) → ℝ) × (Fin (N + 1) → Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ)),
      (∀ t, t ∈ s ↔ IsEquilibrium δ Qs Cs t.1 t.2.1 t.2.2) ∧
      ∑ t ∈ s, (SignType.sign (JrStd δ t.2.2 t.2.1).det : ℤ) = 1

/-! ### The determinant of `J` on the sum-zero space does not depend on the reference agent -/

section Ref
variable {I : Type*} [Fintype I] [DecidableEq I]

def H0 (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {u | ∑ i, u i = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [ha, mul_zero]

def ext0 (ref : I) (a : {i : I // i ≠ ref} → ℝ) : I → ℝ :=
  fun i => if h : i = ref then -∑ j, a j else a ⟨i, h⟩

lemma sum_split (ref : I) (f : I → ℝ) :
    ∑ i, f i = f ref + ∑ j : {i : I // i ≠ ref}, f j.1 := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ ref),
    Finset.sum_subtype (p := fun i => i ≠ ref) (Finset.univ.erase ref) (fun x => by simp) f]

def coordEquiv (ref : I) : H0 I ≃ₗ[ℝ] ({i : I // i ≠ ref} → ℝ) where
  toFun u := fun i => u.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨ext0 ref a, by
    show ∑ i, ext0 ref a i = 0
    rw [sum_split ref]
    have : ∀ j : {i : I // i ≠ ref}, ext0 ref a j.1 = a j := fun j => by simp [ext0, j.2]
    simp only [this]
    simp [ext0]⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    show ext0 ref (fun i => u.1 i.1) i = u.1 i
    unfold ext0
    split_ifs with h
    · have hu : ∑ i, u.1 i = 0 := u.2
      rw [sum_split ref] at hu
      rw [h]; linarith
    · rfl
  right_inv a := by
    funext i
    show ext0 ref a i.1 = a i
    simp [ext0, i.2]

lemma det_ref_indep (J : Matrix I I ℝ) (hcol : ∀ j, ∑ i, J i j = 0) (r r' : I) :
    (Matrix.of fun i j : {i : I // i ≠ r} => J i.1 j.1 - J i.1 r).det =
    (Matrix.of fun i j : {i : I // i ≠ r'} => J i.1 j.1 - J i.1 r').det := by
  have hm : ∀ u ∈ H0 I, (Matrix.toLin' J) u ∈ H0 I := by
    intro u _
    show ∑ i, (Matrix.toLin' J) u i = 0
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hcol]
  set f := (Matrix.toLin' J).restrict hm with hf
  have key : ∀ r : I, (Matrix.of fun i j : {i : I // i ≠ r} => J i.1 j.1 - J i.1 r).det
      = LinearMap.det f := by
    intro r
    rw [← LinearMap.det_toMatrix (Module.Basis.ofEquivFun (coordEquiv r))]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
    show _ = (Matrix.toLin' J) (ext0 r (Pi.single j 1)) i.1
    have he : ext0 r (Pi.single j (1:ℝ)) = Pi.single j.1 1 - Pi.single r 1 := by
      funext k
      unfold ext0
      split_ifs with h
      · subst h
        simp [Pi.single_apply, j.2.symm]
      · simp [Pi.single_apply, h, Subtype.ext_iff]
    rw [he, map_sub]
    simp
  rw [key r, key r']

end Ref

lemma det_JrStd_eq {N : ℕ} {Ω : Type*} [Fintype Ω] (δ : Fin (N + 1) → ℝ) (q : Ω → ℝ)
    (C : Fin (N + 1) → Ω → ℝ) (hcol : ∀ j, ∑ i, JFun δ q C i j = 0) (ref : Fin (N + 1)) :
    (JrStd δ q C).det = (JrFun δ q C ref).det := by
  have h1 : (JrStd δ q C).det = (JrFun δ q C (Fin.last N)).det := by
    let e : Fin N ≃ {i : Fin (N + 1) // i ≠ Fin.last N} :=
      { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun i => i.1.castPred i.2
        left_inv := fun i => by simp
        right_inv := fun i => by simp }
    rw [← Matrix.det_submatrix_equiv_self e (JrFun δ q C (Fin.last N))]
    rfl
  rw [h1]
  exact det_ref_indep (JFun δ q C) hcol _ _

/-! ### Coordinates on beliefs and on allocations with their pricing measure -/

variable {N M : ℕ}

/-- `n (m - 1)` coordinates, `n = N + 1`, `m = M + 1`. -/
abbrev V (N M : ℕ) := (Fin M → ℝ) × (Fin N → Fin M → ℝ)

/-- Probability from coordinates. -/
def qc (x : V N M) : Fin (M + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) x.1 (1 - ∑ w, x.1 w)

/-- Allocation of the first `N` agents. -/
noncomputable def Dc (x : V N M) (i : Fin N) : Fin (M + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (x.2 i) (-(∑ w, x.1 w * x.2 i w) / (1 - ∑ w, x.1 w))

/-- Allocation from coordinates: the last state is fixed by zero price, the last agent by
market clearing. -/
noncomputable def Cc (x : V N M) : Fin (N + 1) → Fin (M + 1) → ℝ :=
  Fin.snoc (α := fun _ => Fin (M + 1) → ℝ) (Dc x) (fun w => -∑ i, Dc x i w)

def coord (q : Fin (M + 1) → ℝ) (C : Fin (N + 1) → Fin (M + 1) → ℝ) : V N M :=
  (fun w => q w.castSucc, fun i w => C i.castSucc w.castSucc)

@[simp] lemma qc_cs (x : V N M) (w : Fin M) : qc x w.castSucc = x.1 w := by simp [qc]
lemma qc_last (x : V N M) : qc x (Fin.last M) = 1 - ∑ w, x.1 w := by simp [qc]
@[simp] lemma Cc_cs (x : V N M) (i : Fin N) : Cc x i.castSucc = Dc x i := by simp [Cc]
lemma Cc_last (x : V N M) (w : Fin (M + 1)) : Cc x (Fin.last N) w = -∑ i, Dc x i w := by simp [Cc]
@[simp] lemma Dc_cs (x : V N M) (i : Fin N) (w : Fin M) : Dc x i w.castSucc = x.2 i w := by
  simp [Dc]
lemma Dc_last (x : V N M) (i : Fin N) :
    Dc x i (Fin.last M) = -(∑ w, x.1 w * x.2 i w) / (1 - ∑ w, x.1 w) := by simp [Dc]

lemma coord_chart (x : V N M) : coord (qc x) (Cc x) = x := by
  ext <;> simp [coord]

lemma qc_sum (x : V N M) : ∑ w, qc x w = 1 := by
  rw [Fin.sum_univ_castSucc]; simp [qc_last]

lemma Cc_col (x : V N M) (w : Fin (M + 1)) : ∑ i, Cc x i w = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [Cc_last]

lemma Cc_mean (x : V N M) (hq : qc x (Fin.last M) ≠ 0) (i : Fin (N + 1)) :
    ∑ w, qc x w * Cc x i w = 0 := by
  have hD : ∀ i : Fin N, ∑ w, qc x w * Dc x i w = 0 := by
    intro i
    rw [qc_last] at hq
    rw [Fin.sum_univ_castSucc]
    simp only [qc_cs, Dc_cs, qc_last, Dc_last]
    rw [mul_div_cancel₀ _ hq]; ring
  induction i using Fin.lastCases with
  | last =>
    simp only [Cc_last, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [hD]
  | cast i => simp only [Cc_cs]; exact hD i

/-- Two probability-and-allocation pairs satisfying the linear constraints agree once their
coordinates do. -/
lemma chart_coord (q : Fin (M + 1) → ℝ) (C : Fin (N + 1) → Fin (M + 1) → ℝ)
    (hq : ∑ w, q w = 1) (hql : q (Fin.last M) ≠ 0) (hcol : ∀ w, ∑ i, C i w = 0)
    (hmean : ∀ i, ∑ w, q w * C i w = 0) :
    qc (coord q C) = q ∧ Cc (coord q C) = C := by
  have h1 : qc (coord q C) = q := by
    funext w
    induction w using Fin.lastCases with
    | last =>
      rw [qc_last]
      rw [Fin.sum_univ_castSucc] at hq
      simp only [coord]; linarith
    | cast w => simp [coord]
  refine ⟨h1, ?_⟩
  have hD : ∀ i : Fin N, Dc (coord q C) i = C i.castSucc := by
    intro i
    funext w
    induction w using Fin.lastCases with
    | last =>
      have hl : (1 - ∑ w, (coord q C).1 w) = q (Fin.last M) := by
        rw [← qc_last, h1]
      rw [Dc_last, hl, div_eq_iff hql]
      have := hmean i.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simp only [coord]; linarith
    | cast w => simp [coord]
  funext i
  induction i using Fin.lastCases with
  | last =>
    funext w
    rw [Cc_last]
    simp only [hD]
    have := hcol w
    rw [Fin.sum_univ_castSucc] at this
    linarith
  | cast i => rw [Cc_cs, hD]

/-! ### The map `Ψ` from (allocation, pricing measure) to beliefs -/

variable (δ : Fin (N + 1) → ℝ)

noncomputable def Mx (x : V N M) (w : Fin (M + 1)) : ℝ :=
  ∑ j, δ j * Real.log (1 + Cc x j w / (1 - δ j))

noncomputable def Zx (x : V N M) : ℝ := ∑ v, qc x v * Real.exp (Mx δ x v)

noncomputable def Qx (x : V N M) (w : Fin (M + 1)) : ℝ := qc x w * Real.exp (Mx δ x w) / Zx δ x

noncomputable def Hx (x : V N M) (i : Fin (N + 1)) (w : Fin (M + 1)) : ℝ :=
  Cc x i w + δ i * Real.log (1 + Cc x i w / (1 - δ i)) - δ i * Mx δ x w

noncomputable def zx (x : V N M) (i : Fin (N + 1)) : ℝ := ∑ w, Qx δ x w * Hx δ x i w

noncomputable def Csx (x : V N M) (i : Fin (N + 1)) (w : Fin (M + 1)) : ℝ :=
  Hx δ x i w - zx δ x i

noncomputable def Psi (x : V N M) : V N M := coord (Qx δ x) (Csx δ x)

def Dom : Set (V N M) := {x | (∀ w, 0 < qc x w) ∧ ∀ i w, 0 < Cc x i w + (1 - δ i)}

variable {δ} (hδ : ∀ i, 0 < δ i) (hsum : ∑ i, δ i = 1) (hlt : ∀ i, δ i < 1)

include hsum in
lemma dNeg' (i : Fin (N + 1)) : deltaNeg δ i = 1 - δ i := by rw [deltaNeg, hsum]

include hlt in
lemma one_add_pos {x : V N M} (hx : x ∈ Dom δ) (i : Fin (N + 1)) (w : Fin (M + 1)) :
    0 < 1 + Cc x i w / (1 - δ i) := by
  have h1 : 0 < 1 - δ i := by linarith [hlt i]
  have h2 := hx.2 i w
  have : 0 < (Cc x i w + (1 - δ i)) / (1 - δ i) := div_pos h2 h1
  rwa [add_div, div_self h1.ne', add_comm] at this

lemma Zx_pos {x : V N M} (hx : x ∈ Dom δ) : 0 < Zx δ x :=
  Finset.sum_pos (fun w _ => mul_pos (hx.1 w) (Real.exp_pos _)) Finset.univ_nonempty

lemma Qx_pos {x : V N M} (hx : x ∈ Dom δ) (w : Fin (M + 1)) : 0 < Qx δ x w :=
  div_pos (mul_pos (hx.1 w) (Real.exp_pos _)) (Zx_pos hx)

lemma Qx_sum {x : V N M} (hx : x ∈ Dom δ) : ∑ w, Qx δ x w = 1 := by
  unfold Qx; rw [← Finset.sum_div]; exact div_self (Zx_pos hx).ne'

include hsum in
lemma Hx_col (x : V N M) (w : Fin (M + 1)) : ∑ i, Hx δ x i w = 0 := by
  unfold Hx
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Cc_col, ← Finset.sum_mul, hsum]
  simp [Mx]

include hsum in
lemma zx_sum (x : V N M) : ∑ i, zx δ x i = 0 := by
  unfold zx
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, Hx_col hsum]

include hsum in
lemma Csx_col (x : V N M) (w : Fin (M + 1)) : ∑ i, Csx δ x i w = 0 := by
  unfold Csx; rw [Finset.sum_sub_distrib, Hx_col hsum, zx_sum hsum, sub_self]

lemma Csx_mean {x : V N M} (hx : x ∈ Dom δ) (i : Fin (N + 1)) :
    ∑ w, Qx δ x w * Csx δ x i w = 0 := by
  unfold Csx
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Qx_sum hx, one_mul]
  simp [zx]

include hsum in
lemma Psi_chart {x : V N M} (hx : x ∈ Dom δ) :
    qc (Psi δ x) = Qx δ x ∧ Cc (Psi δ x) = Csx δ x :=
  chart_coord _ _ (Qx_sum hx) (Qx_pos hx _).ne' (Csx_col hsum x) (Csx_mean hx)

lemma M_eq (hsum : ∑ i, δ i = 1) (C : Fin (N + 1) → Fin (M + 1) → ℝ) (w : Fin (M + 1)) :
    ∑ j, δ j / (∑ k, δ k) * Real.log (1 + C j w / deltaNeg δ j)
      = ∑ j, δ j * Real.log (1 + C j w / (1 - δ j)) := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dNeg' hsum, hsum, div_one]

include hsum in
/-- Every point of `Dom` is an equilibrium of the beliefs `Ψ x`. -/
lemma isEq_of_dom {x : V N M} (hx : x ∈ Dom δ) :
    IsEquilibrium δ (Qx δ x) (Csx δ x) (zx δ x) (Cc x) (qc x) := by
  have hZ := (Zx_pos hx).ne'
  have hdens : ∀ w, Qx δ x w * Real.exp (-Mx δ x w) = qc x w / Zx δ x := by
    intro w
    unfold Qx
    rw [Real.exp_neg]; field_simp
  unfold IsEquilibrium
  simp only [M_eq hsum]
  refine ⟨Qx_pos hx, Qx_sum hx, Csx_col hsum x, Csx_mean hx, zx_sum hsum x,
    fun i w => by rw [dNeg' hsum]; exact hx.2 i w, Cc_col x, fun i w => ?_, fun w => ?_,
    Cc_mean x (hx.1 _).ne'⟩
  · rw [dNeg' hsum]
    show _ = zx δ x i + Csx δ x i w + δ i * Mx δ x w
    unfold Csx Hx; ring
  · show qc x w = Qx δ x w * Real.exp (-Mx δ x w) / ∑ v, Qx δ x v * Real.exp (-Mx δ x v)
    simp only [hdens]
    rw [← Finset.sum_div, qc_sum]; field_simp

include hsum in
/-- Every equilibrium of the beliefs with coordinates `θ` comes from a point of `Ψ⁻¹ θ`. -/
lemma dom_of_isEq {θ : V N M} {z C p}
    (h : IsEquilibrium δ (qc θ) (Cc θ) z C p) :
    coord p C ∈ Dom δ ∧ Psi δ (coord p C) = θ ∧ Cc (coord p C) = C ∧ qc (coord p C) = p ∧
      zx δ (coord p C) = z := by
  unfold IsEquilibrium at h
  simp only [M_eq hsum] at h
  obtain ⟨hQp, hQs, hCs, hCsm, hz, hfeas, hcol, hfoc, hp, hmean⟩ := h
  set Mv : Fin (M + 1) → ℝ := fun w => ∑ j, δ j * Real.log (1 + C j w / (1 - δ j)) with hMv
  have hD : 0 < ∑ v, qc θ v * Real.exp (-Mv v) :=
    Finset.sum_pos (fun w _ => mul_pos (hQp w) (Real.exp_pos _)) Finset.univ_nonempty
  have hppos : ∀ w, 0 < p w := fun w => by
    rw [hp w]; exact div_pos (mul_pos (hQp w) (Real.exp_pos _)) hD
  have hpsum : ∑ w, p w = 1 := by
    simp only [hp]; rw [← Finset.sum_div]; exact div_self hD.ne'
  obtain ⟨hq, hC⟩ := chart_coord p C hpsum (hppos _).ne' hcol hmean
  have hx : coord p C ∈ Dom δ := by
    refine ⟨by rw [hq]; exact hppos, fun i w => ?_⟩
    rw [hC]; rw [← dNeg' hsum]; exact hfeas i w
  have hM : ∀ w, Mx δ (coord p C) w = Mv w := fun w => by unfold Mx; rw [hC]
  set D := ∑ v, qc θ v * Real.exp (-Mv v) with hDdef
  have hNe : ∀ w, p w * Real.exp (Mv w) = qc θ w / D := by
    intro w
    have hp' : p w = qc θ w * Real.exp (-Mv w) / D := hp w
    rw [hp', Real.exp_neg]; field_simp
  have hZ : Zx δ (coord p C) = D⁻¹ := by
    unfold Zx
    simp only [hq, hM, hNe]
    rw [← Finset.sum_div, hQs, one_div]
  have hQx : Qx δ (coord p C) = qc θ := by
    funext w; unfold Qx; rw [hq, hM, hZ, hNe]; field_simp
  have hH : ∀ i w, Hx δ (coord p C) i w = z i + Cc θ i w := by
    intro i w
    unfold Hx
    rw [hC, hM]
    have := hfoc i w
    rw [dNeg' hsum] at this
    linarith
  have hzx : zx δ (coord p C) = z := by
    funext i
    unfold zx
    simp only [hQx, hH, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQs, hCsm, one_mul,
      add_zero]
  have hCsx : Csx δ (coord p C) = Cc θ := by
    funext i w
    unfold Csx
    rw [hH, hzx]; ring
  refine ⟨hx, ?_, hC, hq, hzx⟩
  unfold Psi
  rw [hQx, hCsx, coord_chart]

/-! ### Smoothness -/

lemma cd_qc (x : V N M) (w : Fin (M + 1)) : ContDiffAt ℝ 1 (fun x : V N M => qc x w) x := by
  induction w using Fin.lastCases with
  | last => simp only [qc_last]; fun_prop
  | cast w => simp only [qc_cs]; fun_prop

lemma cd_Dc (x : V N M) (hx : qc x (Fin.last M) ≠ 0) (i : Fin N) (w : Fin (M + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => Dc x i w) x := by
  induction w using Fin.lastCases with
  | last =>
    simp only [Dc_last]
    rw [qc_last] at hx
    exact ContDiffAt.div (by fun_prop) (by fun_prop) hx
  | cast w => simp only [Dc_cs]; fun_prop

lemma cd_Cc (x : V N M) (hx : qc x (Fin.last M) ≠ 0) (i : Fin (N + 1)) (w : Fin (M + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => Cc x i w) x := by
  induction i using Fin.lastCases with
  | last =>
    simp only [Cc_last]
    exact (ContDiffAt.sum fun i _ => cd_Dc x hx i w).neg
  | cast i => simp only [Cc_cs]; exact cd_Dc x hx i w

include hlt in
lemma cd_log {x : V N M} (hx : x ∈ Dom δ) (j : Fin (N + 1)) (w : Fin (M + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => Real.log (1 + Cc x j w / (1 - δ j))) x :=
  (contDiffAt_const.add ((cd_Cc x (hx.1 _).ne' j w).div_const _)).log (one_add_pos hlt hx j w).ne'

include hlt in
lemma cd_Mx {x : V N M} (hx : x ∈ Dom δ) (w : Fin (M + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => Mx δ x w) x :=
  ContDiffAt.sum fun j _ => contDiffAt_const.mul (cd_log hlt hx j w)

include hlt in
lemma cd_Zx {x : V N M} (hx : x ∈ Dom δ) : ContDiffAt ℝ 1 (fun x : V N M => Zx δ x) x :=
  ContDiffAt.sum fun w _ => (cd_qc x w).mul (cd_Mx hlt hx w).exp

include hlt in
lemma cd_Qx {x : V N M} (hx : x ∈ Dom δ) (w : Fin (M + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => Qx δ x w) x :=
  ((cd_qc x w).mul (cd_Mx hlt hx w).exp).div (cd_Zx hlt hx) (Zx_pos hx).ne'

include hlt in
lemma cd_Hx {x : V N M} (hx : x ∈ Dom δ) (i : Fin (N + 1)) (w : Fin (M + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => Hx δ x i w) x :=
  ((cd_Cc x (hx.1 _).ne' i w).add (contDiffAt_const.mul (cd_log hlt hx i w))).sub
    (contDiffAt_const.mul (cd_Mx hlt hx w))

include hlt in
lemma cd_zx {x : V N M} (hx : x ∈ Dom δ) (i : Fin (N + 1)) :
    ContDiffAt ℝ 1 (fun x : V N M => zx δ x i) x :=
  ContDiffAt.sum fun w _ => (cd_Qx hlt hx w).mul (cd_Hx hlt hx i w)

include hlt in
lemma cd_Psi {x : V N M} (hx : x ∈ Dom δ) : ContDiffAt ℝ 1 (Psi δ) x := by
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun w => cd_Qx hlt hx _)
    (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun w => ?_)
  exact (cd_Hx hlt hx _ _).sub (cd_zx hlt hx _)

lemma isOpen_qpos : IsOpen {x : V N M | ∀ w, 0 < qc x w} := by
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun w => isOpen_lt continuous_const ?_
  exact continuous_iff_continuousAt.2 fun x => (cd_qc x w).continuousAt

lemma isOpen_Dom : IsOpen (Dom (M := M) δ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : ∀ᶠ y in 𝓝 x, ∀ w, 0 < qc y w := isOpen_qpos.mem_nhds hx.1
  have h2 : ∀ᶠ y in 𝓝 x, ∀ i w, 0 < Cc y i w + (1 - δ i) := by
    refine eventually_all.2 fun i => eventually_all.2 fun w => ?_
    have : ContinuousAt (fun y : V N M => Cc y i w + (1 - δ i)) x :=
      (cd_Cc x (hx.1 _).ne' i w).continuousAt.add continuousAt_const
    exact this.eventually (lt_mem_nhds (hx.2 i w))
  exact h1.and h2

/-! ### The derivative of `Ψ` is invertible exactly at regular equilibria -/

include hδ hsum hlt in
/-- `dΨ` at `x` has a kernel iff `J_r` at `x` has one. -/
lemma det_fderiv_Psi {x : V N M} (hx : x ∈ Dom δ) :
    (fderiv ℝ (Psi δ) x).det = 0 ↔ (JrStd δ (qc x) (Cc x)).det = 0 := by
  set q := qc x with hqdef
  set C := Cc x with hCdef
  set L := fderiv ℝ (Psi δ) x with hL
  set Mv : Fin (M + 1) → ℝ := Mx δ x with hMv
  set b := bFun δ C with hbdef
  have hq0 : ∀ w, 0 < q w := hx.1
  have hfeas : ∀ i w, 0 < C i w + (1 - δ i) := hx.2
  have hC1 : ∀ i w, 0 < C i w + 1 := fun i w => by
    have := hfeas i w; linarith [hδ i]
  have hb : ∀ i w, b i w = (C i w + (1 - δ i)) / (C i w + 1) := fun i w => by
    simp only [hbdef, bFun, dNeg' hsum, hsum]
  have hbpos : ∀ i w, 0 < b i w := fun i w => by
    rw [hb]; exact div_pos (hfeas i w) (hC1 i w)
  have hS : ∀ w, 0 < SFun δ C w := fun w =>
    Finset.sum_pos (fun i _ => mul_pos (hδ i) (hbpos i w)) Finset.univ_nonempty
  have hsb : ∀ w, ∑ i, δ i * b i w = SFun δ C w := fun w => rfl
  -- directional derivatives
  let dq : V N M → Fin (M + 1) → ℝ := fun v w => fderiv ℝ (fun y : V N M => qc y w) x v
  let dC : V N M → Fin (N + 1) → Fin (M + 1) → ℝ :=
    fun v i w => fderiv ℝ (fun y : V N M => Cc y i w) x v
  have line : ∀ (f : V N M → ℝ), DifferentiableAt ℝ f x → ∀ v,
      HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := fun f hf v =>
    hf.hasFDerivAt.hasLineDerivAt v
  have hqd : ∀ v w, HasDerivAt (fun t : ℝ => qc (x + t • v) w) (dq v w) 0 := fun v w =>
    line _ ((cd_qc x w).differentiableAt one_ne_zero) v
  have hCd : ∀ v i w, HasDerivAt (fun t : ℝ => Cc (x + t • v) i w) (dC v i w) 0 := fun v i w =>
    line _ ((cd_Cc x (hq0 _).ne' i w).differentiableAt one_ne_zero) v
  have h0 : ∀ v : V N M, x + (0:ℝ) • v = x := fun v => by simp
  have hnear : ∀ v : V N M, ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Dom δ := by
    intro v
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by rw [h0]; exact isOpen_Dom.mem_nhds hx)
  have vanish : ∀ (f : ℝ → ℝ) (f' c : ℝ), HasDerivAt f f' 0 → (∀ᶠ t in 𝓝 0, f t = c) →
      f' = 0 := fun f f' c hf he =>
    hf.unique ((hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq he)
  have dq_sum : ∀ v, ∑ w, dq v w = 0 := fun v =>
    vanish _ _ 1 (HasDerivAt.fun_sum fun w _ => hqd v w) (.of_forall fun t => qc_sum _)
  have dC_col : ∀ v w, ∑ i, dC v i w = 0 := fun v w =>
    vanish _ _ 0 (HasDerivAt.fun_sum fun i _ => hCd v i w) (.of_forall fun t => Cc_col _ _)
  have dC_mean : ∀ v i, ∑ w, (dq v w * C i w + q w * dC v i w) = 0 := by
    intro v i
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun w _ => (hqd v w).mul (hCd v i w)
    simp only [h0] at h
    refine vanish _ _ 0 h ?_
    filter_upwards [hnear v] with t ht
    exact Cc_mean _ (ht.1 _).ne' i
  -- derivatives of the pieces of Ψ
  let dM : V N M → Fin (M + 1) → ℝ := fun v w => ∑ j, δ j * (dC v j w / (C j w + (1 - δ j)))
  have hlog : ∀ v j w, HasDerivAt
      (fun t : ℝ => Real.log (1 + Cc (x + t • v) j w / (1 - δ j)))
      (dC v j w / (C j w + (1 - δ j))) 0 := by
    intro v j w
    have h1 : (1 - δ j) ≠ 0 := by have := hlt j; intro h; linarith
    have h2 := (((hCd v j w).div_const (1 - δ j)).const_add 1).log
      (by rw [h0]; exact (one_add_pos hlt hx j w).ne')
    refine h2.congr_deriv ?_
    rw [h0, ← hCdef]
    have h3 := (hfeas j w).ne'
    have h4 : 1 + C j w / (1 - δ j) = (C j w + (1 - δ j)) / (1 - δ j) := by
      field_simp; ring
    rw [h4]; field_simp
  have hMd : ∀ v w, HasDerivAt (fun t : ℝ => Mx δ (x + t • v) w) (dM v w) 0 := fun v w =>
    HasDerivAt.fun_sum fun j _ => (hlog v j w).const_mul (δ j)
  set Z := Zx δ x with hZdef
  have hZ0 : Z ≠ 0 := (Zx_pos hx).ne'
  let dZ : V N M → ℝ := fun v => ∑ w, (dq v w + q w * dM v w) * Real.exp (Mv w)
  have hNd : ∀ v w, HasDerivAt (fun t : ℝ => qc (x + t • v) w * Real.exp (Mx δ (x + t • v) w))
      ((dq v w + q w * dM v w) * Real.exp (Mv w)) 0 := by
    intro v w
    refine ((hqd v w).mul (hMd v w).exp).congr_deriv ?_
    simp only [h0, ← hqdef, ← hMv]; ring
  have hZd : ∀ v, HasDerivAt (fun t : ℝ => Zx δ (x + t • v)) (dZ v) 0 := fun v =>
    HasDerivAt.fun_sum fun w _ => hNd v w
  let dQ : V N M → Fin (M + 1) → ℝ := fun v w =>
    Real.exp (Mv w) / Z * (dq v w + q w * dM v w - q w * (dZ v / Z))
  have hQd : ∀ v w, HasDerivAt (fun t : ℝ => Qx δ (x + t • v) w) (dQ v w) 0 := by
    intro v w
    refine ((hNd v w).div (hZd v) (by rw [h0]; exact hZ0)).congr_deriv ?_
    simp only [h0, ← hqdef, ← hMv, ← hZdef, dQ]
    field_simp
  let dH : V N M → Fin (N + 1) → Fin (M + 1) → ℝ := fun v i w =>
    dC v i w / b i w - δ i * dM v w
  have hHd : ∀ v i w, HasDerivAt (fun t : ℝ => Hx δ (x + t • v) i w) (dH v i w) 0 := by
    intro v i w
    refine (((hCd v i w).add ((hlog v i w).const_mul (δ i))).sub
      ((hMd v w).const_mul (δ i))).congr_deriv ?_
    have h3 := (hfeas i w).ne'
    have h4 := (hC1 i w).ne'
    simp only [dH, hb]
    field_simp
    ring
  let dz : V N M → Fin (N + 1) → ℝ := fun v i =>
    ∑ w, (dQ v w * Hx δ x i w + Qx δ x w * dH v i w)
  have hzd : ∀ v i, HasDerivAt (fun t : ℝ => zx δ (x + t • v) i) (dz v i) 0 := by
    intro v i
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun w _ => (hQd v w).mul (hHd v i w)
    simp only [h0] at h
    exact h
  have hCsd : ∀ v i w, HasDerivAt (fun t : ℝ => Csx δ (x + t • v) i w) (dH v i w - dz v i) 0 :=
    fun v i w => (hHd v i w).sub (hzd v i)
  -- L v in coordinates
  have hLd : ∀ v, HasDerivAt (fun t : ℝ => Psi δ (x + t • v)) (L v) 0 := fun v =>
    ((cd_Psi hlt hx).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hLco : ∀ v, L v = (fun w => dQ v w.castSucc, fun i w => dH v i.castSucc w.castSucc
      - dz v i.castSucc) := by
    intro v
    refine (hLd v).unique (HasDerivAt.prodMk (hasDerivAt_pi.2 fun w => hQd v _)
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun w => hCsd v _ _))
  -- kernel of L
  have ker : ∀ v, L v = 0 ↔ (∀ w, dQ v w = 0) ∧ ∀ i w, dH v i w - dz v i = 0 := by
    intro v
    constructor
    · intro h
      rw [hLco] at h
      have h1 : ∀ w : Fin M, dQ v w.castSucc = 0 := fun w => congrFun (congrArg Prod.fst h) w
      have h2 : ∀ (i : Fin N) (w : Fin M), dH v i.castSucc w.castSucc - dz v i.castSucc = 0 :=
        fun i w => congrFun (congrFun (congrArg Prod.snd h) i) w
      have sQ : ∑ w, dQ v w = 0 :=
        vanish _ _ 1 (HasDerivAt.fun_sum fun w _ => hQd v w)
          ((hnear v).mono fun t ht => Qx_sum ht)
      have hQ : ∀ w, dQ v w = 0 := by
        intro w
        induction w using Fin.lastCases with
        | last => rw [Fin.sum_univ_castSucc] at sQ; simpa [h1] using sQ
        | cast w => exact h1 w
      have hD : ∀ (i : Fin N) w, dH v i.castSucc w - dz v i.castSucc = 0 := by
        intro i w
        induction w using Fin.lastCases with
        | last =>
          have hm := HasDerivAt.fun_sum (u := Finset.univ)
            fun w _ => (hQd v w).mul (hCsd v i.castSucc w)
          simp only [h0] at hm
          have := vanish _ _ 0 hm ((hnear v).mono fun t ht => Csx_mean ht i.castSucc)
          rw [Fin.sum_univ_castSucc] at this
          simp only [hQ, zero_mul, zero_add, h2, mul_zero, Finset.sum_const_zero] at this
          exact (mul_eq_zero.1 this).resolve_left (Qx_pos hx _).ne'
        | cast w => exact h2 i w
      refine ⟨hQ, fun i w => ?_⟩
      induction i using Fin.lastCases with
      | last =>
        have := vanish _ _ 0 (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hCsd v i w)
          (.of_forall fun t => Csx_col hsum _ _)
        rw [Fin.sum_univ_castSucc] at this
        simpa [hD] using this
      | cast i => exact hD i w
    · rintro ⟨h1, h2⟩
      rw [hLco]
      ext
      · exact h1 _
      · exact h2 _ _
  have hcol : ∀ j, ∑ i, JFun δ q C i j = 0 :=
    JFun_col_sum_eq_zero δ q C (Cc_col x) (fun w => (hS w).ne')
  -- the linearised zero-price condition is `J u = 0`
  have Ju : ∀ (u : Fin (N + 1) → ℝ) (m : Fin (M + 1) → ℝ),
      (∀ w, m w = -(∑ j, b j w * u j) / SFun δ C w) → ∀ i,
      ∑ w, (q w * (∑ v, q v * m v - m w) * C i w + q w * (b i w * (u i + δ i * m w)))
        = ∑ j, JFun δ q C i j * u j := by
    intro u m hm i
    set E := ∑ v, q v * m v with hE
    have hmean : ∑ w, q w * C i w = 0 := Cc_mean x (hq0 _).ne' i
    have e1 : ∀ w, q w * (E - m w) * C i w + q w * (b i w * (u i + δ i * m w))
        = E * (q w * C i w) + (u i * (q w * b i w) +
          ∑ j, q w * (C i w - δ i * b i w) * b j w / SFun δ C w * u j) := by
      intro w
      have : ∑ j, q w * (C i w - δ i * b i w) * b j w / SFun δ C w * u j
          = -(q w * (C i w - δ i * b i w) * m w) := by
        have h1 : ∑ j, q w * (C i w - δ i * b i w) * b j w / SFun δ C w * u j
            = q w * (C i w - δ i * b i w) / SFun δ C w * ∑ j, b j w * u j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        rw [h1, hm w]; ring
      rw [this]; ring
    have e2 : ∑ j, JFun δ q C i j * u j
        = u i * (∑ w, q w * b i w) +
          ∑ w, ∑ j, q w * (C i w - δ i * b i w) * b j w / SFun δ C w * u j := by
      simp only [JFun, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, ← hbdef]
      rw [mul_comm]
      simp only [Finset.sum_mul]
    rw [e2]
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, zero_add]
  have Jr_mul : ∀ (u : Fin (N + 1) → ℝ), ∑ j, u j = 0 → ∀ i : Fin N,
      (JrStd δ q C).mulVec (fun j => u j.castSucc) i = ∑ j, JFun δ q C i.castSucc j * u j := by
    intro u hu i
    rw [Fin.sum_univ_castSucc] at hu
    have hl : u (Fin.last N) = -∑ j : Fin N, u j.castSucc := by linarith
    rw [Fin.sum_univ_castSucc (fun j => JFun δ q C i.castSucc j * u j), hl]
    simp only [Matrix.mulVec, dotProduct, JrStd, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hdet : L.det = 0 ↔ ∃ v, v ≠ 0 ∧ L v = 0 := by
    have h1 : L.det = LinearMap.det (L : V N M →ₗ[ℝ] V N M) := rfl
    rw [h1, ← not_iff_not]
    push Not
    constructor
    · intro h v hv hLv
      have := (LinearMap.equivOfDetNeZero _ h).injective
        (a₁ := v) (a₂ := 0) (by rw [map_zero]; exact hLv)
      exact hv this
    · intro h
      have hinj : Function.Injective (L : V N M →ₗ[ℝ] V N M) := by
        refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
        by_contra hne
        exact h v hne hv
      exact (LinearEquiv.ofInjectiveEndo _ hinj).isUnit_det'.ne_zero
  rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · -- kernel of dΨ gives kernel of J_r
    rintro ⟨v, hv, hLv⟩
    obtain ⟨hQ, hH⟩ := (ker v).1 hLv
    set u := dz v with hu
    have hdq : ∀ w, dq v w = q w * (dZ v / Z - dM v w) := by
      intro w
      have h := hQ w
      simp only [dQ, mul_eq_zero, div_eq_zero_iff, (Real.exp_pos (Mv w)).ne', hZ0, or_self,
        false_or] at h
      linear_combination h
    have hdC : ∀ i w, dC v i w = b i w * (u i + δ i * dM v w) := by
      intro i w
      have h : dC v i w / b i w = u i + δ i * dM v w := by
        have := hH i w
        simp only [dH] at this
        linarith
      rw [div_eq_iff (hbpos i w).ne'] at h
      rw [h]; ring
    have hE : dZ v / Z = ∑ w, q w * dM v w := by
      have h := dq_sum v
      simp only [hdq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
      have hq1 : ∑ w, q w = 1 := qc_sum x
      rw [hq1, one_mul] at h
      linarith
    have hdM : ∀ w, dM v w = -(∑ j, b j w * u j) / SFun δ C w := by
      intro w
      have h := dC_col v w
      simp only [hdC, mul_add, Finset.sum_add_distrib] at h
      have h2 : ∑ i, b i w * (δ i * dM v w) = SFun δ C w * dM v w := by
        rw [← hsb, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2] at h
      rw [eq_div_iff (hS w).ne']
      linear_combination h
    have husum : ∑ i, u i = 0 :=
      vanish _ _ 0 (HasDerivAt.fun_sum fun i _ => hzd v i) (.of_forall fun t => zx_sum hsum _)
    have hJu : ∀ i, ∑ j, JFun δ q C i j * u j = 0 := by
      intro i
      rw [← Ju u (dM v) hdM i, ← dC_mean v i]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hdq, hdC, hE]
    refine ⟨fun j => u j.castSucc, fun h => hv ?_, funext fun i => ?_⟩
    swap
    · rw [Jr_mul u husum, hJu]; rfl
    have hu0 : ∀ i, u i = 0 := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.sum_univ_castSucc] at husum
        have h' : ∀ j : Fin N, u j.castSucc = 0 := fun j => congrFun h j
        simpa [h'] using husum
      | cast j => exact congrFun h j
    have hm0 : ∀ w, dM v w = 0 := fun w => by rw [hdM]; simp [hu0]
    have hq' : ∀ w, dq v w = 0 := fun w => by rw [hdq, hE]; simp [hm0]
    have hC' : ∀ i w, dC v i w = 0 := fun i w => by rw [hdC]; simp [hu0, hm0]
    have hco : HasDerivAt (fun t : ℝ => coord (qc (x + t • v)) (Cc (x + t • v)) (N := N))
        (coord (dq v) (dC v)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_pi.2 fun w => hqd v _)
        (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun w => hCd v _ _)
    simp only [coord_chart] at hco
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    rw [hline.unique hco]
    ext <;> simp [coord, hq', hC']
  · -- kernel of J_r gives kernel of dΨ
    rintro ⟨a, ha, hJa⟩
    set u : Fin (N + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) a (-∑ j, a j) with hu
    have hua : ∀ j : Fin N, u j.castSucc = a j := fun j => by simp [hu]
    have husum : ∑ i, u i = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [hu]
    set m : Fin (M + 1) → ℝ := fun w => -(∑ j, b j w * u j) / SFun δ C w with hm
    set E := ∑ v, q v * m v with hE
    set pq : Fin (M + 1) → ℝ := fun w => q w * (E - m w) with hpq
    set pC : Fin (N + 1) → Fin (M + 1) → ℝ := fun i w => b i w * (u i + δ i * m w) with hpC
    have hq1 : ∑ w, q w = 1 := qc_sum x
    have pq_sum : ∑ w, pq w = 0 := by
      simp only [hpq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul, ← hE,
        sub_self]
    have pC_col : ∀ w, ∑ i, pC i w = 0 := by
      intro w
      simp only [hpC, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ i, b i w * (δ i * m w) = SFun δ C w * m w := by
        rw [← hsb, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]; simp only [hm]
      have := (hS w).ne'
      field_simp; ring
    have pC_mean : ∀ i, ∑ w, (pq w * C i w + q w * pC i w) = 0 := by
      have hN : ∀ i : Fin N, ∑ w, (pq w * C i.castSucc w + q w * pC i.castSucc w) = 0 := by
        intro i
        simp only [hpq, hpC]
        rw [Ju u m (fun _ => rfl) i.castSucc, ← Jr_mul u husum]
        simp only [hua]
        rw [hJa]; rfl
      intro i
      induction i using Fin.lastCases with
      | last =>
        have htot : ∑ i, ∑ w, (pq w * C i w + q w * pC i w) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pC_col,
            show ∑ i, C i w = 0 from Cc_col x w]
          ring
        rw [Fin.sum_univ_castSucc] at htot
        simpa only [hN, Finset.sum_const_zero, zero_add] using htot
      | cast i => exact hN i
    set v : V N M := coord pq pC with hv
    have dq_eq : ∀ w, dq v w = pq w := by
      have h1 : ∀ w : Fin M, dq v w.castSucc = pq w.castSucc := by
        intro w
        refine (hqd v _).unique ?_
        simp only [qc_cs, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simpa [hv, coord] using
          ((hasDerivAt_id (0:ℝ)).mul_const (pq w.castSucc)).const_add (x.1 w)
      intro w
      induction w using Fin.lastCases with
      | last =>
        have h2 := dq_sum v
        rw [Fin.sum_univ_castSucc] at h2 pq_sum
        simp only [h1] at h2
        linarith
      | cast w => exact h1 w
    have dC_eq : ∀ i w, dC v i w = pC i w := by
      have h1 : ∀ (i : Fin N) (w : Fin M), dC v i.castSucc w.castSucc = pC i.castSucc w.castSucc := by
        intro i w
        refine (hCd v _ _).unique ?_
        simp only [Cc_cs, Dc_cs, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        simpa [hv, coord] using
          ((hasDerivAt_id (0:ℝ)).mul_const (pC i.castSucc w.castSucc)).const_add (x.2 i w)
      have h2 : ∀ (i : Fin N) w, dC v i.castSucc w = pC i.castSucc w := by
        intro i w
        induction w using Fin.lastCases with
        | last =>
          have e1 := dC_mean v i.castSucc
          have e2 := pC_mean i.castSucc
          simp only [dq_eq] at e1
          rw [Fin.sum_univ_castSucc] at e1 e2
          simp only [h1] at e1
          have : q (Fin.last M) * dC v i.castSucc (Fin.last M)
              = q (Fin.last M) * pC i.castSucc (Fin.last M) := by linarith
          exact mul_left_cancel₀ (hq0 _).ne' this
        | cast w => exact h1 i w
      intro i w
      induction i using Fin.lastCases with
      | last =>
        have e1 := dC_col v w
        have e2 := pC_col w
        rw [Fin.sum_univ_castSucc] at e1 e2
        simp only [h2] at e1
        linarith
      | cast i => exact h2 i w
    have dM_eq : ∀ w, dM v w = m w := by
      intro w
      have h1 : ∀ j, dC v j w / (C j w + (1 - δ j)) = (u j + δ j * m w) / (C j w + 1) := by
        intro j
        rw [dC_eq]; simp only [hpC, hb]
        have := (hfeas j w).ne'
        field_simp
      have h2 : ∀ j, (u j + δ j * m w) / (C j w + 1) = pC j w - (u j + δ j * m w) * 0 -
          pC j w + (u j + δ j * m w) / (C j w + 1) := fun j => by ring
      have h3 : ∀ j, δ j * ((u j + δ j * m w) / (C j w + 1)) = (u j + δ j * m w) / (C j w + 1)
          * (C j w + 1) - (u j + δ j * m w) / (C j w + 1) * (C j w + (1 - δ j)) := fun j => by ring
      have h4 : ∀ j, δ j * ((u j + δ j * m w) / (C j w + 1)) = u j + δ j * m w - pC j w := by
        intro j
        rw [h3, div_mul_cancel₀ _ (hC1 j w).ne']
        simp only [hpC, hb]; ring
      simp only [dM, h1, h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        husum, hsum, pC_col]
      ring
    have dZ_eq : dZ v / Z = E := by
      have hZ' : Z = ∑ w, q w * Real.exp (Mv w) := rfl
      have h1 : dZ v = E * Z := by
        rw [hZ', Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [dq_eq, dM_eq]; simp only [hpq]; ring
      rw [h1, mul_div_cancel_right₀ _ hZ0]
    have hQ0 : ∀ w, dQ v w = 0 := by
      intro w
      simp only [dQ, dq_eq, dM_eq, dZ_eq, hpq]; ring
    have hHu : ∀ i w, dH v i w = u i := by
      intro i w
      simp only [dH, dC_eq, dM_eq, hpC]
      rw [mul_div_cancel_left₀ _ (hbpos i w).ne']; ring
    have hzu : ∀ i, dz v i = u i := by
      intro i
      simp only [dz, hQ0, zero_mul, zero_add, hHu, ← Finset.sum_mul, Qx_sum hx, one_mul]
    refine ⟨v, fun h => ha ?_, (ker v).2 ⟨hQ0, fun i w => by rw [hHu, hzu, sub_self]⟩⟩
    have hq' : ∀ w, pq w = 0 := by
      intro w; rw [← dq_eq, h]; simp [dq]
    have hC' : ∀ i w, pC i w = 0 := by
      intro i w; rw [← dC_eq, h]; simp [dC]
    have hu' : ∀ i w, u i + δ i * m w = 0 := fun i w =>
      (mul_eq_zero.1 (hC' i w)).resolve_left (hbpos i w).ne'
    have hm0 : ∀ w, m w = 0 := by
      intro w
      have h5 : ∑ i, (u i + δ i * m w) = 0 := Finset.sum_eq_zero fun i _ => hu' i w
      rwa [Finset.sum_add_distrib, husum, zero_add, ← Finset.sum_mul, hsum, one_mul] at h5
    funext j
    have := hu' j.castSucc (Fin.last M)
    rwa [hm0, mul_zero, add_zero, hua] at this

/-! ### At least three equilibria on a nonempty open set -/

/-- Three distinct equilibria `(z, C, p)` of the beliefs `(Qs, Cs)`. -/
def ThreeEquilibria {I Ω : Type*} [Fintype I] [Fintype Ω] (δ : I → ℝ) (Qs : Ω → ℝ)
    (Cs : I → Ω → ℝ) : Prop :=
  ∃ z₁ C₁ p₁ z₂ C₂ p₂ z₃ C₃ p₃, IsEquilibrium δ Qs Cs z₁ C₁ p₁ ∧
    IsEquilibrium δ Qs Cs z₂ C₂ p₂ ∧ IsEquilibrium δ Qs Cs z₃ C₃ p₃ ∧
    C₁ ≠ C₂ ∧ C₁ ≠ C₃ ∧ C₂ ≠ C₃

include hδ hsum hlt in
lemma three_of_neg {x0 : V N M} (hx0 : x0 ∈ Dom δ) (hneg : (JrStd δ (qc x0) (Cc x0)).det < 0)
    (hdeg : DegreeTheorem (M := M) δ) :
    ∃ U : Set (V N M), IsOpen U ∧ U.Nonempty ∧ (∀ θ ∈ U, ∀ w, 0 < qc θ w) ∧
      ∀ θ ∈ U, ThreeEquilibria δ (qc θ) (Cc θ) := by
  classical
  -- continuity of `det J_r`
  have hcont : ∀ x ∈ Dom (M := M) δ, ContinuousAt (fun y : V N M => (JrStd δ (qc y) (Cc y)).det) x := by
    intro x hx
    have hq : ∀ w, ContinuousAt (fun y : V N M => qc y w) x := fun w => (cd_qc x w).continuousAt
    have hC : ∀ i w, ContinuousAt (fun y : V N M => Cc y i w) x := fun i w =>
      (cd_Cc x (hx.1 _).ne' i w).continuousAt
    have hden : ∀ i w, Cc x i w + ∑ j, δ j ≠ 0 := fun i w => by
      rw [hsum]; have := hx.2 i w; have := hδ i; intro h; linarith
    have hb : ∀ i w, ContinuousAt (fun y : V N M => bFun δ (Cc y) i w) x := fun i w =>
      ((hC i w).add continuousAt_const).div ((hC i w).add continuousAt_const) (hden i w)
    have hS : ∀ w, ContinuousAt (fun y : V N M => SFun δ (Cc y) w) x := fun w =>
      tendsto_finsetSum _ fun i _ => continuousAt_const.mul (hb i w)
    have hS0 : ∀ w, SFun δ (Cc x) w ≠ 0 := fun w => by
      refine (Finset.sum_pos (fun i _ => mul_pos (hδ i) ?_) Finset.univ_nonempty).ne'
      unfold bFun
      rw [dNeg' hsum, hsum]
      exact div_pos (hx.2 i w) (by linarith [hx.2 i w, hδ i])
    have hJ : ∀ i j, ContinuousAt (fun y : V N M => JFun δ (qc y) (Cc y) i j) x := by
      intro i j
      have A : ∀ g : Fin (M + 1) → V N M → ℝ, (∀ w, ContinuousAt (g w) x) →
          ContinuousAt (fun y => ∑ w, g w y) x := fun g hg => tendsto_finsetSum _ fun w _ => hg w
      have h1 : ContinuousAt (fun y : V N M => if i = j then ∑ w, qc y w * bFun δ (Cc y) i w
          else 0) x := by
        by_cases h : i = j
        · simp only [ite_eq_left h]
          exact A (fun w y => qc y w * bFun δ (Cc y) i w) fun w => (hq w).mul (hb i w)
        · simp only [ite_eq_right h]; exact continuousAt_const
      have h2 : ContinuousAt (fun y : V N M => ∑ w, qc y w * (Cc y i w - δ i * bFun δ (Cc y) i w)
          * bFun δ (Cc y) j w / SFun δ (Cc y) w) x :=
        A (fun w y => qc y w * (Cc y i w - δ i * bFun δ (Cc y) i w) * bFun δ (Cc y) j w
            / SFun δ (Cc y) w) fun w =>
          (((hq w).mul ((hC i w).sub (continuousAt_const.mul (hb i w)))).mul (hb j w)).div
            (hS w) (hS0 w)
      exact h1.add h2
    have hm : ContinuousAt (fun y : V N M => JrStd δ (qc y) (Cc y)) x :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hJ _ _).sub (hJ _ _)
    exact (Continuous.matrix_det continuous_id).continuousAt.comp hm
  set W : Set (V N M) := {x | x ∈ Dom δ ∧ (JrStd δ (qc x) (Cc x)).det < 0} with hW
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.inter_mem (isOpen_Dom.mem_nhds hx.1)
      ((hcont x hx.1).eventually (gt_mem_nhds hx.2))
  -- `Ψ` is a local homeomorphism at regular points, so it maps neighbourhoods to neighbourhoods
  have opn : ∀ x ∈ Dom (M := M) δ, (JrStd δ (qc x) (Cc x)).det ≠ 0 → ∀ s ∈ 𝓝 x,
      Psi δ '' s ∈ 𝓝 (Psi δ x) := by
    intro x hx h0 s hs
    have hd : (fderiv ℝ (Psi δ) x).det ≠ 0 := by
      rw [Ne, det_fderiv_Psi hδ hsum hlt hx]; exact h0
    have hs' := (cd_Psi hlt hx).hasStrictFDerivAt (((cd_Psi hlt hx).differentiableAt one_ne_zero).hasFDerivAt) one_ne_zero
    set e := (fderiv ℝ (Psi δ) x).toContinuousLinearEquivOfDetNeZero hd with he
    have he' : HasStrictFDerivAt (Psi δ) (e : V N M →L[ℝ] V N M) x := hs'
    rw [← he'.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hs
  set U : Set (V N M) := Psi δ '' W with hU
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    exact opn x hx.1 hx.2.ne W (hWo.mem_nhds hx)
  have hx0W : x0 ∈ W := ⟨hx0, hneg⟩
  have hUne : U.Nonempty := ⟨_, x0, hx0W, rfl⟩
  -- Sard: the critical values are a null set
  set K : Set (V N M) := {x | x ∈ Dom δ ∧ (fderiv ℝ (Psi δ) x).det = 0} with hK
  have hnull : (Measure.addHaar : Measure (V N M)) (Psi δ '' K) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar (f' := fderiv ℝ (Psi δ))
      (fun x hx => ((cd_Psi hlt hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hx.2)
  -- a regular value in `U`
  obtain ⟨θ, hθU, hθK⟩ : ∃ θ ∈ U, θ ∉ Psi δ '' K := by
    by_contra h
    push Not at h
    exact (hUo.measure_pos Measure.addHaar hUne).ne' (measure_mono_null h hnull)
  have hqpos : ∀ θ ∈ U, ∀ w, 0 < qc θ w := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(Psi_chart hsum hx.1).1]; exact Qx_pos hx.1
  obtain ⟨x1, hx1, hΨ1⟩ := hθU
  have hbel : ∀ (w : Fin (M + 1)), 0 < qc θ w := hqpos θ ⟨x1, hx1, hΨ1⟩
  have hreg : ∀ z C p, IsEquilibrium δ (qc θ) (Cc θ) z C p → (JrStd δ p C).det ≠ 0 := by
    intro z C p h h0
    obtain ⟨hx, hΨ, hC, hp, _⟩ := dom_of_isEq hsum h
    refine hθK ⟨coord p C, ⟨hx, ?_⟩, hΨ⟩
    rw [det_fderiv_Psi hδ hsum hlt hx, hp, hC]; exact h0
  obtain ⟨s, hs, hsign⟩ := hdeg (qc θ) (Cc θ) hbel (qc_sum θ) (Cc_col θ)
    (Cc_mean θ (hbel _).ne') hreg
  -- one equilibrium is negative, so there are at least two positive ones
  have h1 : IsEquilibrium δ (qc θ) (Cc θ) (zx δ x1) (Cc x1) (qc x1) := by
    obtain ⟨hq, hC⟩ := Psi_chart hsum hx1.1
    rw [← hΨ1, hq, hC]; exact isEq_of_dom hsum hx1.1
  set t1 := (zx δ x1, Cc x1, qc x1) with ht1
  have ht1s : t1 ∈ s := (hs t1).2 h1
  have hcard : 3 ≤ s.card := by
    set f : _ → ℤ := fun t => (SignType.sign (JrStd (Ω := Fin (M + 1)) δ
      (Prod.snd (Prod.snd t)) (Prod.fst (Prod.snd t))).det : ℤ) with hf
    have hf1 : f t1 = -1 := by
      simp only [hf, ht1]; rw [sign_neg hx1.2]; rfl
    have hsumZ : ∑ t ∈ s, f t = 1 := hsign
    have hle : ∑ t ∈ s.erase t1, f t ≤ ((s.erase t1).card : ℤ) := by
      have := Finset.sum_le_card_nsmul (s.erase t1) f 1 (fun t _ => by
        simp only [hf]
        generalize SignType.sign (JrStd δ t.2.2 t.2.1).det = a
        cases a <;> decide)
      simpa using this
    rw [← Finset.add_sum_erase s f ht1s, hf1] at hsumZ
    have := Finset.card_erase_add_one ht1s
    omega
  obtain ⟨a, ha, b', hb', c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hcard
  have inj : ∀ t ∈ s, ∀ t' ∈ s, t.2.1 = t'.2.1 → t = t' := by
    intro t ht t' ht' h
    obtain ⟨_, _, _, hp, hz⟩ := dom_of_isEq hsum ((hs t).1 ht)
    obtain ⟨_, _, _, hp', hz'⟩ := dom_of_isEq hsum ((hs t').1 ht')
    have hpp : t.2.2 = t'.2.2 := by
      have e1 := ((hs t).1 ht).2.2.2.2.2.2.2.2.1
      have e2 := ((hs t').1 ht').2.2.2.2.2.2.2.2.1
      funext w
      rw [e1 w, e2 w, h]
    have hzz : t.1 = t'.1 := by rw [← hz, ← hz', h, hpp]
    exact Prod.ext hzz (Prod.ext h hpp)
  -- the three equilibria are regular, hence persist for all beliefs near `θ`
  have pre : ∀ t ∈ s, ∃ y, y ∈ Dom δ ∧ Psi δ y = θ ∧ coord t.2.2 t.2.1 = y ∧
      (JrStd δ (qc y) (Cc y)).det ≠ 0 ∧ Cc y = t.2.1 := by
    intro t ht
    have h := (hs t).1 ht
    obtain ⟨hx, hΨ, hC, hp, _⟩ := dom_of_isEq hsum h
    exact ⟨_, hx, hΨ, rfl, by rw [hp, hC]; exact hreg _ _ _ h, hC⟩
  obtain ⟨ya, hya, hΨa, hca, hda, hCa⟩ := pre a ha
  obtain ⟨yb, hyb, hΨb, hcb, hdb, hCb⟩ := pre b' hb'
  obtain ⟨yc, hyc, hΨc, hcc, hdc, hCc⟩ := pre c hc
  have dist : ∀ {t t' y y'}, t ∈ s → t' ∈ s → t ≠ t' → Cc (N := N) (M := M) y = t.2.1 →
      Cc y' = t'.2.1 → y ≠ y' := by
    intro t t' y y' ht ht' hne e1 e2 h
    exact hne (inj t ht t' ht' (by rw [← e1, ← e2, h]))
  obtain ⟨Aa, Ab, hAao, hAbo, haA, hbA, dab⟩ := t2_separation (dist ha hb' hab hCa hCb)
  obtain ⟨Ba, Bc, hBao, hBco, haB, hcB, dac⟩ := t2_separation (dist ha hc hac hCa hCc)
  obtain ⟨Gb, Gc, hGbo, hGco, hbG, hcG, dbc⟩ := t2_separation (dist hb' hc hbc hCb hCc)
  set Na := Aa ∩ Ba ∩ Dom (M := M) δ with hNa
  set Nb := Ab ∩ Gb ∩ Dom (M := M) δ with hNb
  set Nc := Bc ∩ Gc ∩ Dom (M := M) δ with hNc
  have ma : Psi δ '' Na ∈ 𝓝 θ := hΨa ▸ opn ya hya hda _
    (inter_mem (inter_mem (hAao.mem_nhds haA) (hBao.mem_nhds haB)) (isOpen_Dom.mem_nhds hya))
  have mb : Psi δ '' Nb ∈ 𝓝 θ := hΨb ▸ opn yb hyb hdb _
    (inter_mem (inter_mem (hAbo.mem_nhds hbA) (hGbo.mem_nhds hbG)) (isOpen_Dom.mem_nhds hyb))
  have mc : Psi δ '' Nc ∈ 𝓝 θ := hΨc ▸ opn yc hyc hdc _
    (inter_mem (inter_mem (hBco.mem_nhds hcB) (hGco.mem_nhds hcG)) (isOpen_Dom.mem_nhds hyc))
  set G := Psi δ '' Na ∩ Psi δ '' Nb ∩ Psi δ '' Nc ∩ {x : V N M | ∀ w, 0 < qc x w} with hG
  have hGn : G ∈ 𝓝 θ :=
    inter_mem (inter_mem (inter_mem ma mb) mc) (isOpen_qpos.mem_nhds hbel)
  refine ⟨interior G, isOpen_interior, ⟨θ, mem_interior_iff_mem_nhds.2 hGn⟩,
    fun θ' h => (interior_subset h).2, fun θ' h => ?_⟩
  obtain ⟨⟨⟨⟨y1, h1y, e1⟩, ⟨y2, h2y, e2⟩⟩, ⟨y3, h3y, e3⟩⟩, _⟩ := interior_subset h
  have eqat : ∀ y ∈ Dom δ, Psi δ y = θ' →
      IsEquilibrium δ (qc θ') (Cc θ') (zx δ y) (Cc y) (qc y) := by
    intro y hy e
    obtain ⟨hq, hC⟩ := Psi_chart hsum hy
    rw [← e, hq, hC]; exact isEq_of_dom hsum hy
  have q1 := eqat y1 h1y.2 e1
  have q2 := eqat y2 h2y.2 e2
  have q3 := eqat y3 h3y.2 e3
  have neC : ∀ y y' : V N M, IsEquilibrium δ (qc θ') (Cc θ') (zx δ y) (Cc y) (qc y) →
      IsEquilibrium δ (qc θ') (Cc θ') (zx δ y') (Cc y') (qc y') → y ≠ y' → Cc y ≠ Cc y' := by
    intro y y' h h' hne hC
    have hp : qc y = qc y' := by
      funext w
      rw [h.2.2.2.2.2.2.2.2.1 w, h'.2.2.2.2.2.2.2.2.1 w, hC]
    exact hne (by rw [← coord_chart y, ← coord_chart y', hp, hC])
  exact ⟨_, _, _, _, _, _, _, _, _, q1, q2, q3,
    neC _ _ q1 q2 (dab.ne_of_mem h1y.1.1 h2y.1.1),
    neC _ _ q1 q3 (dac.ne_of_mem h1y.1.2 h3y.1.1),
    neC _ _ q2 q3 (dbc.ne_of_mem h2y.1.2 h3y.1.2)⟩

/-! ### Statements in terms of beliefs -/

/-- The set of beliefs `(Q*, C*)`: `Q*` positive probabilities, `C*` market clearing with
`E_{Q*} C* = 0`. It carries the subspace topology. -/
def Beliefs (n m : ℕ) : Set ((Fin m → ℝ) × (Fin n → Fin m → ℝ)) :=
  {b | (∀ w, 0 < b.1 w) ∧ ∑ w, b.1 w = 1 ∧ (∀ w, ∑ i, b.2 i w = 0) ∧
    ∀ i, ∑ w, b.1 w * b.2 i w = 0}

/-- **At least three equilibria on a nonempty open set of beliefs**, from any equilibrium with
`det J_r < 0` and GIVEN the degree theorem (hypothesis `hdeg`). -/
theorem three_equilibria_of_negative_witness {N M : ℕ}
    (W : NegJacWitness (Fin (N + 1)) (Fin (M + 1))) (hN : 1 ≤ N)
    (hsum : ∑ i, W.δ i = 1) (hdeg : DegreeTheorem (M := M) W.δ) :
    ∃ U : Set (Beliefs (N + 1) (M + 1)), IsOpen U ∧ U.Nonempty ∧
      ∀ b ∈ U, ThreeEquilibria W.δ b.1.1 b.1.2 := by
  have hlt : ∀ i, W.δ i < 1 := by
    intro i
    have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← hsum]
    exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (W.δ_pos j)
      (fun k _ _ => (W.δ_pos k).le)
  have hmean : ∀ i, ∑ w, W.q w * W.C i w = 0 := W.zero_mean
  obtain ⟨hq, hC⟩ := chart_coord W.q W.C W.q_sum (W.q_pos _).ne' W.market_clearing hmean
  have hx0 : coord W.q W.C ∈ Dom W.δ := by
    refine ⟨by rw [hq]; exact W.q_pos, fun i w => ?_⟩
    rw [hC, ← dNeg' hsum]; exact W.feas i w
  have hneg : (JrStd W.δ (qc (coord W.q W.C)) (Cc (coord W.q W.C))).det < 0 := by
    rw [hq, hC, det_JrStd_eq W.δ W.q W.C W.col_sum W.ref]; exact W.det_neg
  obtain ⟨U, hUo, ⟨θ, hθ⟩, hqpos, h3⟩ := three_of_neg W.δ_pos hsum hlt hx0 hneg hdeg
  set co : Beliefs (N + 1) (M + 1) → V N M := fun b => coord b.1.1 b.1.2 with hco
  have hcoc : Continuous co := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun w => (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_pi fun i => continuous_pi fun w => (continuous_apply _).comp
        ((continuous_apply _).comp (continuous_snd.comp continuous_subtype_val))
  have back : ∀ b : Beliefs (N + 1) (M + 1), qc (co b) = b.1.1 ∧ Cc (co b) = b.1.2 := fun b =>
    chart_coord _ _ b.2.2.1 (b.2.1 _).ne' b.2.2.2.1 b.2.2.2.2
  refine ⟨co ⁻¹' U, hUo.preimage hcoc, ?_, fun b hb => ?_⟩
  · have hb : (qc θ, Cc θ) ∈ Beliefs (N + 1) (M + 1) :=
      ⟨hqpos θ hθ, qc_sum θ, Cc_col θ, Cc_mean θ (hqpos θ hθ _).ne'⟩
    refine ⟨⟨_, hb⟩, ?_⟩
    show coord (qc θ) (Cc θ) ∈ U
    rwa [coord_chart]
  · have := h3 (co b) hb
    rwa [(back b).1, (back b).2] at this

/-- **Equal risk tolerances** `δ_i = 1/n`, for `n ≥ 7` with at least four states and `n ≥ 5` with
at least five: GIVEN the degree theorem, the set of beliefs with at least three equilibria
contains a nonempty open set. -/
theorem three_equilibria_equal_tolerances (N M : ℕ)
    (h : (7 ≤ N + 1 ∧ 4 ≤ M + 1) ∨ (5 ≤ N + 1 ∧ 5 ≤ M + 1))
    (hdeg : DegreeTheorem (N := N) (M := M) (fun _ => 1 / ((N : ℝ) + 1))) :
    ∃ U : Set (Beliefs (N + 1) (M + 1)), IsOpen U ∧ U.Nonempty ∧
      ∀ b ∈ U, ThreeEquilibria (fun _ : Fin (N + 1) => 1 / ((N : ℝ) + 1)) b.1.1 b.1.2 := by
  obtain ⟨W, hW, _⟩ := equal_tolerance_negative_det_all (N + 1) (M + 1) h
  have hWf : W.δ = fun _ => 1 / ((N : ℝ) + 1) := by
    funext i; rw [hW i]; push_cast; rfl
  have hsum : ∑ i, W.δ i = 1 := by
    rw [hWf]; simp; field_simp
  rw [← hWf] at hdeg ⊢
  exact three_equilibria_of_negative_witness W (by omega) hsum hdeg

/-- **All `n ≥ 4` agents and `m ≥ 3` states**, for suitable risk tolerances summing to one,
GIVEN the degree theorem for those tolerances. -/
theorem three_equilibria_all_n4_m3 (N M : ℕ) (hn : 4 ≤ N + 1) (hm : 3 ≤ M + 1) :
    ∃ δ : Fin (N + 1) → ℝ, (∀ i, 0 < δ i) ∧ (∑ i, δ i = 1) ∧
      (DegreeTheorem (M := M) δ →
        ∃ U : Set (Beliefs (N + 1) (M + 1)), IsOpen U ∧ U.Nonempty ∧
          ∀ b ∈ U, ThreeEquilibria δ b.1.1 b.1.2) := by
  obtain ⟨δ, q, C, ref, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    ak_all_n4_m3_counterexample (N + 1) (M + 1) hn hm
  have hS : ∀ w, 0 < SFun δ C w := fun w => by
    refine Finset.sum_pos (fun i _ => mul_pos (h1 i) ?_) Finset.univ_nonempty
    unfold bFun
    have := h5 i w
    refine div_pos this ?_
    unfold deltaNeg at this
    linarith [h1 i]
  let W : NegJacWitness (Fin (N + 1)) (Fin (M + 1)) :=
    ⟨δ, q, C, ref, h1, h3, h4, h5, h6, h7, hS, h8, h9⟩
  exact ⟨δ, h1, h2, fun hdeg => three_equilibria_of_negative_witness W (by omega) h2 hdeg⟩

end AKThreeEquilibria

#print axioms AKThreeEquilibria.three_equilibria_of_negative_witness
#print axioms AKThreeEquilibria.three_equilibria_equal_tolerances
#print axioms AKThreeEquilibria.three_equilibria_all_n4_m3

