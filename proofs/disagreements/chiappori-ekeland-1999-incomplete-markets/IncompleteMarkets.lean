/-
Chiappori, P. A. and Ekeland, I. (1999), "Disaggregation of excess demand functions in
incomplete markets", J. Math. Econ. 31, 111-129, Theorem 1, with the condition T ≤ L
added by the corrigendum (J. Math. Econ. 33 (2000) 531-532). It fails at T = L.

Here K = 2, L = 4, T = 4, N = 2, and Φ(θ) = {(x, A(θ) x) : x in ℝ²}, A(θ) the 2 × 2
matrix with entries θ₀ θ₁ / θ₂ θ₃ (the standard chart of the Grassmannian, so Φ is
non-degenerate).
-/
import Mathlib

open Finset Filter Topology Asymptotics
open scoped ContDiff

set_option maxHeartbeats 1000000

namespace ChiapporiEkelandIncomplete

abbrev R2 := Fin 2 → ℝ
abbrev R3 := Fin 3 → ℝ
abbrev R4 := Fin 4 → ℝ

lemma cdc {n : ℕ} (i : Fin n) : ContDiff ℝ ⊤ (fun x : Fin n → ℝ => x i) :=
  contDiff_apply ℝ (fun _ : Fin n => ℝ) i

/-- The point `(x, A(θ) x)`. -/
def lift (θ : R4) (u : R2) : R4 :=
  ![u 0, u 1, θ 0 * u 0 + θ 1 * u 1, θ 2 * u 0 + θ 3 * u 1]

/-- The space of admissible trades. -/
def Phi (θ : R4) : Set R4 := {z | z 2 = θ 0 * z 0 + θ 1 * z 1 ∧ z 3 = θ 2 * z 0 + θ 3 * z 1}

/-- The first two coordinates. -/
def fstTwo (z : R4) : R2 := ![z 0, z 1]

/-- The conclusion of Theorem 1 at `(θ = 0, zbar)` for the excess demand `Z`: analytic
concave utilities `U n` on convex neighbourhoods `C n` of `zbar n`, analytic demands
`z n` near `0` through `zbar n` that are the unique maximisers of `U n` on `Φ(θ)` within
`C n`, and that add up to `Z`. -/
def Solvable (Z : R4 → R4) (zbar : Fin 2 → R4) : Prop :=
  ∃ (C : Fin 2 → Set R4) (U : Fin 2 → R4 → ℝ) (z : Fin 2 → R4 → R4) (W : Set R4),
    W ∈ 𝓝 0 ∧
    (∀ n, C n ∈ 𝓝 (zbar n) ∧ Convex ℝ (C n) ∧ ConcaveOn ℝ (C n) (U n) ∧
      AnalyticOnNhd ℝ (U n) (C n) ∧ AnalyticOnNhd ℝ (z n) W ∧ z n 0 = zbar n) ∧
    (∀ θ ∈ W, (∀ n, z n θ ∈ C n ∧ z n θ ∈ Phi θ ∧ IsMaxOn (U n) (C n ∩ Phi θ) (z n θ) ∧
        ∀ y ∈ C n ∩ Phi θ, U n (z n θ) ≤ U n y → y = z n θ) ∧
      ∑ n, z n θ = Z θ)

/-! ## Direction of the line along which a demand is constant -/

/-- The matrix `v w'` with `w = (-x₁, x₀)`, as a vector of parameters. -/
def dir (P : R4) : R4 := ![-(P 2 * P 1), P 2 * P 0, -(P 3 * P 1), P 3 * P 0]

lemma lift_mem (θ : R4) (u : R2) : lift θ u ∈ Phi θ := by simp [lift, Phi]

lemma eq_lift {θ z : R4} (h : z ∈ Phi θ) : z = lift θ (fstTwo z) := by
  funext i; fin_cases i <;> simp [lift, fstTwo, h.1.symm, h.2.symm]

/-! ## Data carried by one consumer near a base point -/

/-- `x` is the demand for the first two goods, `v` an analytic vector orthogonal to the
multiplier: `(x, v)` is constant along the line with direction `dir (x, v)`. -/
structure LineData (q : R4) (P : R4 → R4) : Prop where
  analytic : AnalyticAt ℝ P q
  line : ∃ O ∈ 𝓝 q, ∀ θ ∈ O, ∀ r : ℝ, θ + r • dir (P θ) ∈ O → P (θ + r • dir (P θ)) = P θ

/-! ## Polynomial Taylor data in three variables -/

section Taylor
variable {D : ℕ}

abbrev Params (D : ℕ) := Fin 4 × (Fin 3 → Fin (D + 1)) → ℝ

def mono (β : Fin 3 → Fin (D + 1)) (t : R3) : ℝ := ∏ i, t i ^ (β i : ℕ)

def Pc (c : Params D) (t : R3) : R4 := fun j => ∑ β, c (j, β) * mono β t

lemma taylor_box {f : R3 → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ c : (Fin 3 → Fin (D + 1)) → ℝ,
      (fun t => f t - ∑ β, c β * mono β t) =O[𝓝 0] fun t => ‖t‖ ^ (D + 1) := by
  obtain ⟨p, hp⟩ := hf
  have hmem : p.partialSum (D + 1) ∈
      Submodule.span ℝ (Set.range (mono : (Fin 3 → Fin (D + 1)) → R3 → ℝ)) := by
    have hrw : p.partialSum (D + 1) = ∑ k ∈ range (D + 1), ∑ g : Fin k → Fin 3,
        (p k (fun l => Pi.single (g l) 1)) • (fun t : R3 => ∏ l, t (g l)) := by
      funext t
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have ht : (fun _ : Fin k => t) = fun _ : Fin k => ∑ i, t i • (Pi.single i 1 : R3) := by
        funext _ j; simp [Finset.sum_apply, Pi.single_apply]
      rw [ht, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [MultilinearMap.map_smul_univ]
      simp [mul_comm]
    rw [hrw]
    refine Submodule.sum_mem _ fun k hk => Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hcard : ∀ i : Fin 3, (univ.filter fun l => g l = i).card < D + 1 := fun i => by
      have h1 := Finset.card_filter_le (univ : Finset (Fin k)) (fun l => g l = i)
      simp only [card_univ, Fintype.card_fin] at h1
      have h2 := Finset.mem_range.1 hk
      omega
    refine ⟨fun i => ⟨_, hcard i⟩, ?_⟩
    funext t
    simp only [mono]
    rw [← Finset.prod_fiberwise' (univ : Finset (Fin k)) g (fun i => t i)]
    exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨c, ?_⟩
  have h := hp.isBigO_sub_partialSum_pow (D + 1)
  simp only [zero_add] at h
  refine h.congr_left fun t => ?_
  rw [← hc]
  simp [Finset.sum_apply]

lemma taylor_vec {P : R3 → R4} (hP : AnalyticAt ℝ P 0) :
    ∃ c : Params D, (fun t => P t - Pc c t) =O[𝓝 0] fun t => ‖t‖ ^ (D + 1) := by
  have h : ∀ j : Fin 4, ∃ c : (Fin 3 → Fin (D + 1)) → ℝ,
      (fun t => P t j - ∑ β, c β * mono β t) =O[𝓝 0] fun t => ‖t‖ ^ (D + 1) := fun j =>
    taylor_box (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).analyticAt
      (P 0)).comp hP)
  choose c hc using h
  exact ⟨fun p => c p.1 p.2, isBigO_pi.2 fun j => hc j⟩

lemma contDiff_Pc : ContDiff ℝ ⊤ (fun p : Params D × R3 => Pc p.1 p.2) := by
  unfold Pc mono
  refine contDiff_pi.2 fun j => ContDiff.sum fun β _ => ?_
  have h1 : ContDiff ℝ ⊤ (fun c : Params D => c (j, β)) :=
    contDiff_apply ℝ (fun _ : Fin 4 × (Fin 3 → Fin (D + 1)) => ℝ) (j, β)
  exact (h1.comp contDiff_fst).mul
    (contDiff_prod fun i _ => ((cdc i).comp contDiff_snd).pow _)

lemma Pc_zero_const (c : Params D) : Pc c 0 = fun j => c (j, 0) := by
  funext j
  unfold Pc mono
  rw [Finset.sum_eq_single (0 : Fin 3 → Fin (D + 1))]
  · simp
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [Finset.prod_eq_zero (mem_univ i), mul_zero]
    simp only [Pi.zero_apply] at hi ⊢
    exact zero_pow (fun h => hi (Fin.ext h))
  · simp

end Taylor

/-! ## The straightening map and its inverse -/

section Straighten
variable {D : ℕ} (k : Fin 4)

def rm (k : Fin 4) (u : R4) : R3 := fun i => u (k.succAbove i)

lemma contDiff_dir : ContDiff ℝ ⊤ dir := by
  unfold dir
  refine contDiff_pi.2 fun i => ?_
  have h : ∀ j : Fin 4, ContDiff ℝ ⊤ (fun P : R4 => P j) := cdc
  fin_cases i
  exacts [((h 2).mul (h 1)).neg, (h 2).mul (h 0), ((h 3).mul (h 1)).neg, (h 3).mul (h 0)]

def psi (c : Params D) (u : R4) : R4 := u + u k • (dir (Pc c (rm k u)) - Pi.single k 1)

def G (p : Params D × R4) : Params D × R4 := (p.1, psi k p.1 p.2)

lemma contDiff_rm : ContDiff ℝ ⊤ (rm k) :=
  contDiff_pi.2 fun _ => cdc _

lemma contDiff_G : ContDiff ℝ ⊤ (G k : Params D × R4 → Params D × R4) := by
  have h1 : ContDiff ℝ ⊤ (fun p : Params D × R4 => (p.1, rm k p.2)) :=
    contDiff_fst.prodMk (ContDiff.comp (g := rm k) (f := Prod.snd) (contDiff_rm k) contDiff_snd)
  have h2 : ContDiff ℝ ⊤ (fun p : Params D × R4 => Pc p.1 (rm k p.2)) :=
    ContDiff.comp (g := fun q : Params D × R3 => Pc q.1 q.2)
      (f := fun p : Params D × R4 => (p.1, rm k p.2)) contDiff_Pc h1
  have h3 : ContDiff ℝ ⊤ (fun p : Params D × R4 => dir (Pc p.1 (rm k p.2))) :=
    ContDiff.comp (g := dir) (f := fun p : Params D × R4 => Pc p.1 (rm k p.2)) contDiff_dir h2
  have h4 : ContDiff ℝ ⊤ (fun p : Params D × R4 => p.2 k) :=
    ContDiff.comp (g := fun u : R4 => u k) (f := Prod.snd) (cdc k) contDiff_snd
  have h5 : ContDiff ℝ ⊤ (fun p : Params D × R4 =>
      p.2 + p.2 k • (dir (Pc p.1 (rm k p.2)) - Pi.single k 1)) :=
    contDiff_snd.add (h4.smul (h3.sub contDiff_const))
  exact contDiff_fst.prodMk h5

lemma strictOf {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {x : E} (h : ContDiffAt ℝ ω f x) :
    HasStrictFDerivAt f (fderiv ℝ f x) x :=
  h.hasStrictFDerivAt (h.differentiableAt (by simp)).hasFDerivAt (by simp)

/-- Parameters for which the straightening map is a local diffeomorphism at `0`. -/
def good (D : ℕ) (k : Fin 4) : Set (Params D) := {c | dir (Pc c 0) k ≠ 0}

lemma fderiv_G_equiv {c : Params D} (hc : c ∈ good D k) :
    ∃ e : (Params D × R4) ≃L[ℝ] (Params D × R4),
      HasFDerivAt (G k) (e : (Params D × R4) →L[ℝ] (Params D × R4)) (c, 0) := by
  set L := fderiv ℝ (G k : Params D × R4 → Params D × R4) (c, 0) with hL
  have hG : HasFDerivAt (G k) L (c, 0) :=
    ((contDiff_G k).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hval : ∀ (a : Params D) (h : R4),
      L (a, h) = (a, h + h k • (dir (Pc c 0) - Pi.single k 1)) := by
    intro a h
    have hline : HasDerivAt (fun τ : ℝ => ((c, 0) : Params D × R4) + τ • (a, h)) (a, h) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, h) : Params D × R4)).const_add
        ((c, 0) : Params D × R4)
    have hG' : HasFDerivAt (G k) L (((c, 0) : Params D × R4) + (0 : ℝ) • (a, h)) := by
      simpa using hG
    have h1 := hG'.comp_hasDerivAt (0 : ℝ) hline
    set B : ℝ → R4 := fun τ => dir (Pc (c + τ • a) (rm k (τ • h))) - Pi.single k 1 with hB
    have hBd : Differentiable ℝ B := by
      have : ContDiff ℝ ⊤ (fun τ : ℝ => (c + τ • a, rm k (τ • h))) :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
          ((contDiff_rm k).comp (contDiff_id.smul contDiff_const))
      exact (((contDiff_dir.comp (contDiff_Pc.comp this)).sub contDiff_const).differentiable
        (by simp))
    have hB0 : B 0 = dir (Pc c 0) - Pi.single k 1 := by
      have : rm k (0 : R4) = 0 := rfl
      simp [hB, this]
    have h2 : HasDerivAt (fun τ : ℝ => G k (((c, 0) : Params D × R4) + τ • (a, h)))
        (a, h + h k • B 0) 0 := by
      have hfun : (fun τ : ℝ => G k (((c, 0) : Params D × R4) + τ • (a, h)))
          = fun τ => (c + τ • a, τ • h + (τ * h k) • B τ) := by
        funext τ; simp [G, psi, hB]
      rw [hfun]
      have d1 : HasDerivAt (fun τ : ℝ => c + τ • a) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add c
      have d2 : HasDerivAt (fun τ : ℝ => τ • h) h 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
      have d3 : HasDerivAt (fun τ : ℝ => τ * h k) (h k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (h k)
      have d4 := d3.smul (hBd 0).hasDerivAt
      simp only [zero_mul, zero_smul, zero_add] at d4
      exact d1.prodMk (d2.add d4)
    rw [h1.unique h2, hB0]
  have hinj : Function.Injective (L : (Params D × R4) →ₗ[ℝ] (Params D × R4)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, h⟩ h0
    rw [ContinuousLinearMap.coe_coe, hval, Prod.mk_eq_zero] at h0
    obtain ⟨ha, hh⟩ := h0
    have hk : h k = 0 := by
      have := congrFun hh k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, smul_eq_mul,
        Pi.zero_apply] at this
      have h' : h k * dir (Pc c 0) k = 0 := by linear_combination this
      exact (mul_eq_zero.1 h').resolve_right hc
    rw [hk, zero_smul, add_zero] at hh
    rw [ha, hh]; rfl
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  have : ((LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv :
      (Params D × R4) →L[ℝ] (Params D × R4)) = L :=
    ContinuousLinearMap.ext fun x => rfl
  rw [this]; exact hG

/-- A smooth local inverse of the straightening map, jointly in parameters and point. -/
structure Patch (D : ℕ) (k : Fin 4) where
  dom : Set (Params D)
  inv : Params D × R4 → R4
  c0 : Params D
  isOpen_dom : IsOpen dom
  mem : c0 ∈ dom
  zero : ∀ c ∈ dom, inv (c, 0) = 0
  smooth : ∀ c ∈ dom, ContDiffAt ℝ ⊤ inv (c, 0)
  right : ∀ c ∈ dom, ∀ᶠ h in 𝓝 (0 : R4), psi k c (inv (c, h)) = h
  left : ∀ c ∈ dom, ∀ᶠ u in 𝓝 (0 : R4), inv (c, psi k c u) = u

lemma exists_patch {c0 : Params D} (hc : c0 ∈ good D k) : ∃ p : Patch D k, p.c0 = c0 := by
  obtain ⟨e, he⟩ := fderiv_G_equiv k hc
  have hcd : ContDiffAt ℝ ⊤ (G k : Params D × R4 → Params D × R4) (c0, 0) :=
    (contDiff_G k).contDiffAt
  set H := hcd.toOpenPartialHomeomorph (G k) he (by simp) with hH
  have hcoe : (H : Params D × R4 → Params D × R4) = G k :=
    hcd.toOpenPartialHomeomorph_coe he (by simp)
  have hsrc : (c0, 0) ∈ H.source := hcd.mem_toOpenPartialHomeomorph_source he (by simp)
  have hG0 : ∀ c : Params D, G k (c, 0) = (c, 0) := fun c => by simp [G, psi]
  have htgt : (c0, 0) ∈ H.target := by
    have := H.map_source hsrc
    rwa [hcoe, hG0] at this
  have hsymm0 : H.symm (c0, 0) = (c0, 0) := by
    have := H.left_inv hsrc
    rwa [hcoe, hG0] at this
  have hsmooth0 : ContDiffAt ℝ ⊤ H.symm (c0, 0) := by
    refine H.contDiffAt_symm htgt (f₀' := e) ?_ ?_
    · rw [hsymm0, hcoe]; exact he
    · rw [hsymm0, hcoe]; exact hcd
  -- an open set of the target on which the inverse is smooth
  have hev : ∀ᶠ p in 𝓝 ((c0, 0) : Params D × R4), p ∈ H.target ∧ ContDiffAt ℝ ω H.symm p :=
    (H.open_target.eventually_mem htgt).and (hsmooth0.eventually (by simp))
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hev
  -- parameters near `c0` for which `(c, 0)` lies in `V` and in the source
  set dom : Set (Params D) := (fun c => ((c, 0) : Params D × R4)) ⁻¹' (V ∩ H.source)
    with hdom
  have hcont : Continuous (fun c : Params D => ((c, 0) : Params D × R4)) := by fun_prop
  refine ⟨⟨dom, fun p => (H.symm p).2, c0, (hVo.inter H.open_source).preimage hcont,
    ⟨hV0, hsrc⟩, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro c hcd'
    have := H.left_inv hcd'.2
    rw [hcoe, hG0] at this
    simp [this]
  · intro c hcd'
    exact ContDiffAt.comp (g := Prod.snd) (f := H.symm) (c, 0) contDiffAt_snd (hV _ hcd'.1).2
  · intro c hcd'
    have hc2 : Continuous (fun h : R4 => ((c, h) : Params D × R4)) := by fun_prop
    have : ∀ᶠ h in 𝓝 (0 : R4), ((c, h) : Params D × R4) ∈ V :=
      hc2.continuousAt.preimage_mem_nhds (hVo.mem_nhds hcd'.1)
    filter_upwards [this] with h hh
    have h1 := H.right_inv (hV _ hh).1
    rw [hcoe] at h1
    have h2 : (H.symm (c, h)).1 = c := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only [G] at h3
    rwa [h2] at h3
  · intro c hcd'
    have hc2 : Continuous (fun u : R4 => ((c, u) : Params D × R4)) := by fun_prop
    have : ∀ᶠ u in 𝓝 (0 : R4), ((c, u) : Params D × R4) ∈ H.source :=
      hc2.continuousAt.preimage_mem_nhds (H.open_source.mem_nhds hcd'.2)
    filter_upwards [this] with u hu
    have := H.left_inv hu
    rw [hcoe] at this
    exact congrArg Prod.snd this

lemma Patch.smooth_slice {D : ℕ} {k : Fin 4} (p : Patch D k) {c : Params D}
    (hc : c ∈ p.dom) : ContDiffAt ℝ ω (fun h : R4 => p.inv (c, h)) 0 := by
  have hf : ContDiffAt ℝ ω (fun h : R4 => ((c, h) : Params D × R4)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ContDiffAt.comp (g := p.inv) (f := fun h : R4 => ((c, h) : Params D × R4)) 0
    (p.smooth c hc) hf

/-- The function carried by parameters `c` through a patch: `x` in terms of the point. -/
def y (p : Patch D k) (c : Params D) (h : R4) : R2 := fstTwo (Pc c (rm k (p.inv (c, h))))

end Straighten

/-! ## A demand agrees to order `D` with the function carried by its Taylor data -/

section Approx
variable {D : ℕ}

lemma contDiff_fstTwo : ContDiff ℝ ⊤ fstTwo := by
  unfold fstTwo
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  exacts [cdc (0 : Fin 4), cdc (1 : Fin 4)]

def ext (k : Fin 4) (t : R3) : R4 := Fin.insertNth (α := fun _ => ℝ) k 0 t

lemma analyticAt_ext (k : Fin 4) (t : R3) : AnalyticAt ℝ (ext k) t := by
  refine AnalyticAt.pi fun i => ?_
  induction i using Fin.succAboveCases k with
  | x => simp only [ext, Fin.insertNth_apply_same]; exact analyticAt_const
  | p j =>
    simp only [ext, Fin.insertNth_apply_succAbove]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).analyticAt t

lemma ext_rm (k : Fin 4) (w : R4) (hw : w k = 0) : ext k (rm k w) = w := by
  funext i
  induction i using Fin.succAboveCases k with
  | x => simp [ext, hw]
  | p j => simp [ext, rm]

lemma approx {q : R4} {P : R4 → R4} (h : LineData q P) {k : Fin 4} (hk : dir (P q) k ≠ 0) :
    ∃ c ∈ good D k, ∀ p : Patch D k, c ∈ p.dom →
      (fun h : R4 => fstTwo (P (q + h)) - y k p c h) =O[𝓝 0] fun h => ‖h‖ ^ (D + 1) := by
  obtain ⟨O, hO, hline⟩ := h.line
  set Q : R3 → R4 := fun t => P (q + ext k t) with hQ
  have hext0 : ext k 0 = 0 := by
    funext i
    induction i using Fin.succAboveCases k with
    | x => simp [ext]
    | p j => simp [ext]
  have hQan : AnalyticAt ℝ Q 0 := by
    have h1 : AnalyticAt ℝ (fun t => q + ext k t) 0 :=
      analyticAt_const.add (analyticAt_ext k 0)
    have h2 : AnalyticAt ℝ P (q + ext k 0) := by rw [hext0, add_zero]; exact h.analytic
    exact h2.comp (f := fun t => q + ext k t) h1
  have hQ0 : Q 0 = P q := by simp [hQ, hext0]
  obtain ⟨c, hc⟩ := taylor_vec (D := D) hQan
  have hpow : Tendsto (fun t : R3 => ‖t‖ ^ (D + 1)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : R3 => ‖t‖ ^ (D + 1)) := by fun_prop
    simpa using this.tendsto 0
  have hPc0 : Pc c 0 = Q 0 := by
    have hcont : ContinuousAt (fun t => Q t - Pc c t) 0 := by
      refine hQan.continuousAt.sub ?_
      exact (contDiff_Pc.continuous.comp (by fun_prop : Continuous fun t : R3 =>
        (c, t))).continuousAt
    have h0 : (fun t => Q t - Pc c t) 0 = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left le_rfl) (hc.trans_tendsto hpow)
    exact (sub_eq_zero.1 h0).symm
  have hgood : c ∈ good D k := by simpa [good, hPc0, hQ0] using hk
  refine ⟨c, hgood, fun p hp => ?_⟩
  -- the point `u h` with `psi_Q (u h) = h`
  set r : R4 → ℝ := fun h => h k / dir (P (q + h)) k with hr
  set s : R4 → R4 := fun h => q + h + (-r h) • dir (P (q + h)) with hs
  set u : R4 → R4 := fun h => (s h - q) + r h • Pi.single k 1 with hu
  have hcontP : ContinuousAt (fun h : R4 => P (q + h)) 0 := by
    have : ContinuousAt P (q + 0) := by rw [add_zero]; exact h.analytic.continuousAt
    exact this.comp (f := fun h : R4 => q + h) (by fun_prop)
  have hcontd : ContinuousAt (fun h : R4 => dir (P (q + h))) 0 :=
    contDiff_dir.continuous.continuousAt.comp hcontP
  have hdk : dir (P (q + (0 : R4))) k ≠ 0 := by simpa using hk
  have hinvd : ContinuousAt (fun h : R4 => (dir (P (q + h)) k)⁻¹) 0 :=
    ((continuous_apply k).continuousAt.comp hcontd).inv₀ hdk
  have hrO : r =O[𝓝 0] fun h : R4 => ‖h‖ := by
    have h1 : (fun h : R4 => h k) =O[𝓝 0] fun h : R4 => ‖h‖ :=
      IsBigO.of_bound 1 (Eventually.of_forall fun h => by
        simpa using norm_le_pi_norm h k)
    have h2 := h1.mul (hinvd.tendsto.isBigO_one ℝ)
    simpa [hr, div_eq_mul_inv] using h2
  have hid : (fun h : R4 => h) =O[𝓝 0] fun h : R4 => ‖h‖ :=
    (isBigO_refl (fun h : R4 => h) _).norm_right
  have huO : u =O[𝓝 0] fun h : R4 => ‖h‖ := by
    have h1 : (fun h => r h • dir (P (q + h))) =O[𝓝 0] fun h : R4 => ‖h‖ := by
      have := hrO.smul (hcontd.tendsto.isBigO_one ℝ)
      simpa using this
    have h2 : (fun h => r h • (Pi.single k 1 : R4)) =O[𝓝 0] fun h : R4 => ‖h‖ := by
      have := hrO.smul (isBigO_refl (fun _ : R4 => (1 : ℝ)) (𝓝 0) |>.const_smul_left
        (1 : ℝ))
      have h3 : (fun h : R4 => r h • (Pi.single k 1 : R4)) =O[𝓝 0] r :=
        IsBigO.of_bound ‖(Pi.single k 1 : R4)‖ (Eventually.of_forall fun h => by
          rw [norm_smul, mul_comm])
      exact h3.trans hrO
    refine ((hid.sub h1).add h2).congr_left fun h => ?_
    simp only [hu, hs, neg_smul]; abel
  have hnorm : Tendsto (fun h : R4 => ‖h‖) (𝓝 0) (𝓝 0) := tendsto_norm_zero
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := huO.trans_tendsto hnorm
  have hs0 : Tendsto s (𝓝 0) (𝓝 q) := by
    have h1 : Tendsto (fun h => r h • dir (P (q + h))) (𝓝 0) (𝓝 0) := by
      have := (hrO.trans_tendsto hnorm).smul hcontd.tendsto
      simpa using this
    have h2 : Tendsto (fun h : R4 => q + h) (𝓝 0) (𝓝 q) := by
      have : Continuous (fun h : R4 => q + h) := by fun_prop
      simpa using this.tendsto 0
    have h3 := h2.sub h1
    rw [sub_zero] at h3
    refine h3.congr fun h => ?_
    simp only [hs, neg_smul]; abel
  have hmain : ∀ᶠ h in 𝓝 (0 : R4), psi k c (u h) - h = r h • (dir (Pc c (rm k (u h)))
      - dir (Q (rm k (u h)))) ∧ P (q + h) = Q (rm k (u h)) := by
    have hqh : Tendsto (fun h : R4 => q + h) (𝓝 0) (𝓝 q) := by
      have : Continuous (fun h : R4 => q + h) := by fun_prop
      simpa using this.tendsto 0
    have hdne : ∀ᶠ h in 𝓝 (0 : R4), dir (P (q + h)) k ≠ 0 :=
      ((continuous_apply k).continuousAt.comp hcontd).eventually_ne hdk
    filter_upwards [hqh.eventually hO, hs0.eventually hO, hdne] with h h1 h2 h3
    have hsP : P (s h) = P (q + h) := hline _ h1 _ h2
    have hsk : (s h - q) k = 0 := by
      have : r h * dir (P (q + h)) k = h k := div_mul_cancel₀ _ h3
      simp only [hs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -this
    have huk : u h k = r h := by
      simp only [hu, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        hsk, zero_add]
    have hrm : rm k (u h) = rm k (s h - q) := by
      funext i
      simp [hu, rm, Fin.succAbove_ne]
    have hQt : Q (rm k (u h)) = P (q + h) := by
      rw [hrm, hQ]
      simp only [ext_rm k _ hsk, add_sub_cancel]
      exact hsP
    refine ⟨?_, hQt.symm⟩
    have hu' : u h - u h k • (Pi.single k 1 : R4) = s h - q := by
      rw [huk, hu]; simp
    have hsq : s h - q - h = -(r h • dir (Q (rm k (u h)))) := by
      rw [hQt]; simp only [hs, neg_smul]; abel
    have : psi k c (u h) - h = (s h - q - h) + r h • dir (Pc c (rm k (u h))) := by
      rw [psi, smul_sub, ← hu', huk]; abel
    rw [this, hsq, smul_sub]; abel
  have htO : (fun h => rm k (u h)) =O[𝓝 0] fun h : R4 => ‖h‖ := by
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)) huO
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (u h) _
  have ht0 : Tendsto (fun h => rm k (u h)) (𝓝 0) (𝓝 0) := htO.trans_tendsto hnorm
  have hTay : (fun h => Q (rm k (u h)) - Pc c (rm k (u h))) =O[𝓝 0]
      fun h : R4 => ‖h‖ ^ (D + 1) :=
    (hc.comp_tendsto ht0).trans (htO.norm_left.pow (D + 1))
  have hdirO : (fun h => dir (Pc c (rm k (u h))) - dir (Q (rm k (u h)))) =O[𝓝 0]
      fun h : R4 => ‖h‖ ^ (D + 1) := by
    have hstrict : HasStrictFDerivAt dir (fderiv ℝ dir (Q 0)) (Q 0) :=
      strictOf contDiff_dir.contDiffAt
    have h1 : Tendsto (fun h => Pc c (rm k (u h))) (𝓝 0) (𝓝 (Q 0)) := by
      rw [← hPc0]
      exact ((contDiff_Pc.continuous.comp (by fun_prop : Continuous fun t : R3 =>
        (c, t))).tendsto 0).comp ht0
    have h2 : Tendsto (fun h => Q (rm k (u h))) (𝓝 0) (𝓝 (Q 0)) :=
      hQan.continuousAt.tendsto.comp ht0
    have h3 := hstrict.isBigO_sub.comp_tendsto (h1.prodMk_nhds h2)
    exact h3.trans (hTay.neg_left.congr_left fun h => neg_sub _ _)
  have hpsi : (fun h => h - psi k c (u h)) =O[𝓝 0] fun h : R4 => ‖h‖ ^ (D + 1) := by
    have h1 := (hrO.trans_tendsto hnorm).isBigO_one ℝ |>.smul hdirO
    simp only [one_smul] at h1
    refine h1.neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hmain] with h hh
    rw [← hh.1]; abel
  have hinv : (fun h => p.inv (c, h) - u h) =O[𝓝 0] fun h : R4 => ‖h‖ ^ (D + 1) := by
    have hstrict := strictOf (p.smooth_slice hp)
    have h1 : Tendsto (fun h => psi k c (u h)) (𝓝 0) (𝓝 0) := by
      have hcontpsi : Continuous (psi k c) :=
        (contDiff_snd.comp ((contDiff_G k).comp
          (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ⊤ fun u => G k (c, u))).continuous
      have h0 : psi k c 0 = 0 := by simp [psi]
      have := (hcontpsi.tendsto 0).comp hu0
      rwa [h0] at this
    have h3 := hstrict.isBigO_sub.comp_tendsto (Tendsto.prodMk_nhds tendsto_id h1)
    refine (h3.trans hpsi).congr' ?_ EventuallyEq.rfl
    filter_upwards [hu0.eventually (p.left c hp)] with h hh
    simp [hh]
  have hfin : (fun h => fstTwo (Pc c (rm k (p.inv (c, h))))
      - fstTwo (Pc c (rm k (u h)))) =O[𝓝 0] fun h : R4 => ‖h‖ ^ (D + 1) := by
    set F : R4 → R2 := fun w => fstTwo (Pc c (rm k w)) with hF
    have hFcd : ContDiff ℝ ⊤ F :=
      contDiff_fstTwo.comp (contDiff_Pc.comp (contDiff_const.prodMk (contDiff_rm k)))
    have hstrict : HasStrictFDerivAt F (fderiv ℝ F 0) 0 :=
      strictOf hFcd.contDiffAt
    have h1 : Tendsto (fun h => p.inv (c, h)) (𝓝 0) (𝓝 0) := by
      have := (p.smooth_slice hp).continuousAt.tendsto
      rwa [p.zero c hp] at this
    exact (hstrict.isBigO_sub.comp_tendsto (h1.prodMk_nhds hu0)).trans hinv
  have hfst : (fun h => fstTwo (Q (rm k (u h))) - fstTwo (Pc c (rm k (u h)))) =O[𝓝 0]
      fun h : R4 => ‖h‖ ^ (D + 1) := by
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)) hTay
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    fin_cases i
    · exact norm_le_pi_norm (Q (rm k (u h)) - Pc c (rm k (u h))) 0
    · exact norm_le_pi_norm (Q (rm k (u h)) - Pc c (rm k (u h))) 1
  refine (hfst.sub hfin).congr' ?_ EventuallyEq.rfl
  filter_upwards [hmain] with h hh
  simp only [y, hh.2]; abel

end Approx

/-! ## Jets along lines -/

lemma iteratedDeriv_eq_zero_of_isBigO {f : ℝ → ℝ} {D : ℕ} (hf : AnalyticAt ℝ f 0)
    (hO : f =O[𝓝 0] fun t => t ^ (D + 1)) : ∀ n ≤ D, iteratedDeriv n f 0 = 0 := by
  have hord : ((D + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
    by_contra hlt
    rw [not_le] at hlt
    have hne : analyticOrderAt f 0 ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨g, hg, hg0, heq⟩ := (hf.analyticOrderAt_ne_top).1 hne
    set m := analyticOrderNatAt f 0 with hm
    have hmD : m ≤ D := by
      have : (m : ℕ∞) = analyticOrderAt f 0 := Nat.cast_analyticOrderNatAt hne
      rw [← this] at hlt
      have := Nat.cast_lt.1 hlt
      omega
    have h1 : (fun t : ℝ => t ^ m * g t) =O[𝓝[≠] 0] fun t => t ^ (D + 1) := by
      refine (hO.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
      filter_upwards [heq.filter_mono nhdsWithin_le_nhds] with t ht
      simpa using ht
    have h2 : g =O[𝓝[≠] 0] fun t : ℝ => t ^ (D + 1 - m) := by
      have h3 := (isBigO_refl (fun t : ℝ => (t ^ m)⁻¹) (𝓝[≠] 0)).mul h1
      refine h3.congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        field_simp
      · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        have : t ^ (D + 1) = t ^ m * t ^ (D + 1 - m) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; field_simp
    have h4 : Tendsto (fun t : ℝ => t ^ (D + 1 - m)) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => t ^ (D + 1 - m)) := by fun_prop
      have h5 := this.tendsto 0
      rw [zero_pow (by omega)] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (h2.trans_tendsto h4))
  intro n hn
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).1 hord n (by omega)

noncomputable def jet (D : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ range (D + 1), (n.factorial : ℝ)⁻¹ * iteratedDeriv n f 0

lemma jet_poly {D : ℕ} (P : Polynomial ℝ) (hP : P.natDegree ≤ D) :
    jet D (fun t => P.eval t) = P.eval 1 := by
  have hit : ∀ n, iteratedDeriv n (fun t => P.eval t) 0
      = (n.factorial : ℝ) * P.coeff n := by
    intro n
    have : ∀ n, iteratedDeriv n (fun t => P.eval t)
        = fun t => (Polynomial.derivative^[n] P).eval t := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        funext t
        exact Polynomial.deriv _
    rw [this n]
    simp only
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [jet, Polynomial.eval_eq_sum_range' (show P.natDegree < D + 1 by omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hit, one_pow, mul_one, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast n.factorial_ne_zero

lemma jet_congr_bigO {D : ℕ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : (fun t => f t - g t) =O[𝓝 0] fun t => t ^ (D + 1)) : jet D f = jet D g := by
  refine Finset.sum_congr rfl fun n hn => ?_
  have h0 := iteratedDeriv_eq_zero_of_isBigO (hf.sub hg) h n
    (by have := Finset.mem_range.1 hn; omega)
  have hsub : iteratedDeriv n (f - g) 0 = iteratedDeriv n f 0 - iteratedDeriv n g 0 :=
    iteratedDeriv_sub (hf.contDiffAt) (hg.contDiffAt)
  rw [hsub, sub_eq_zero] at h0
  rw [h0]

/-- Derivatives in the second variable stay analytic in both variables. -/
lemma analyticAt_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (c : E) (hF : AnalyticAt ℝ F (c, 0)) (n : ℕ) :
    AnalyticAt ℝ (fun c' => iteratedDeriv n (fun t => F (c', t)) 0) c := by
  set step : (E × ℝ → ℝ) → (E × ℝ → ℝ) := fun H p => fderiv ℝ H p (0, 1) with hstep
  have han : ∀ n, AnalyticAt ℝ (step^[n] F) (c, 0) := by
    intro n
    induction n with
    | zero => exact hF
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((ContinuousLinearMap.apply ℝ ℝ ((0, 1) : E × ℝ)).analyticAt _).comp ih.fderiv
  have heq : ∀ n, ∀ᶠ p in 𝓝 ((c, 0) : E × ℝ),
      iteratedDeriv n (fun t => F (p.1, t)) p.2 = step^[n] F p := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun p => by simp
    | succ n ih =>
      filter_upwards [ih.eventually_nhds, (han n).eventually_analyticAt] with p hp hpa
      have hc : Continuous (fun t : ℝ => ((p.1, t) : E × ℝ)) := by fun_prop
      have h1 : (fun t => iteratedDeriv n (fun t' => F (p.1, t')) t)
          =ᶠ[𝓝 p.2] fun t => step^[n] F (p.1, t) :=
        (hc.tendsto p.2).eventually (p := fun w : E × ℝ =>
          iteratedDeriv n (fun t => F (w.1, t)) w.2 = step^[n] F w) hp
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq h1, Function.iterate_succ_apply']
      have h2 : HasDerivAt (fun t : ℝ => ((p.1, t) : E × ℝ)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hpa.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h2).deriv
  have h3 : AnalyticAt ℝ (fun c' : E => ((c', 0) : E × ℝ)) c :=
    analyticAt_id.prod analyticAt_const
  refine ((han n).comp (f := fun c' : E => ((c', 0) : E × ℝ)) h3).congr ?_
  have hc : Continuous (fun c' : E => ((c', 0) : E × ℝ)) := by fun_prop
  filter_upwards [(hc.tendsto c).eventually (heq n)] with c' hc'
  exact hc'.symm

/-! ## The dimension count -/

section Count
variable (m : ℕ)

abbrev Deg := 4 * m
abbrev Grid := Fin 4 → Fin (m + 1)
abbrev Vals := Fin 2 × Grid m → ℝ

def gpt (g : Grid m) : R4 := fun i => ((g i : ℕ) : ℝ)

variable {m}

lemma analyticAt_y_line {k : Fin 4} (p : Patch (Deg m) k) {c : Params (Deg m)}
    (hc : c ∈ p.dom) (v : R4) (j : Fin 2) :
    AnalyticAt ℝ (fun w : Params (Deg m) × ℝ => y k p w.1 (w.2 • v) j) (c, 0) := by
  set g1 : Params (Deg m) × ℝ → Params (Deg m) × R4 := fun w => (w.1, w.2 • v) with hg1
  have h1 : ContDiffAt ℝ ω g1 (c, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.smul contDiffAt_const)
  have h2 : ContDiffAt ℝ ω (fun w => p.inv (g1 w)) (c, 0) := by
    have h3 : ContDiffAt ℝ ω p.inv (g1 (c, 0)) := by
      have : g1 (c, 0) = (c, 0) := by simp [hg1]
      rw [this]; exact p.smooth c hc
    exact ContDiffAt.comp (g := p.inv) (f := g1) (c, 0) h3 h1
  have h4 : ContDiff ℝ ω (fun q : Params (Deg m) × R4 => fstTwo (Pc q.1 (rm k q.2)) j) := by
    have a1 : ContDiff ℝ ω (fun q : Params (Deg m) × R4 => (q.1, rm k q.2)) :=
      contDiff_fst.prodMk (ContDiff.comp (g := rm k) (f := Prod.snd) (contDiff_rm k)
        contDiff_snd)
    have a2 : ContDiff ℝ ω (fun q : Params (Deg m) × R4 => Pc q.1 (rm k q.2)) :=
      ContDiff.comp (g := fun q : Params (Deg m) × R3 => Pc q.1 q.2)
        (f := fun q : Params (Deg m) × R4 => (q.1, rm k q.2)) contDiff_Pc a1
    have a3 : ContDiff ℝ ω (fun z : R4 => fstTwo z j) :=
      ContDiff.comp (g := fun x : R2 => x j) (f := fstTwo) (cdc j) contDiff_fstTwo
    exact ContDiff.comp (g := fun z : R4 => fstTwo z j)
      (f := fun q : Params (Deg m) × R4 => Pc q.1 (rm k q.2)) a3 a2
  have h5 : ContDiffAt ℝ ω (fun w => (w.1, p.inv (g1 w))) (c, 0) := contDiffAt_fst.prodMk h2
  exact (ContDiffAt.comp (g := fun q : Params (Deg m) × R4 => fstTwo (Pc q.1 (rm k q.2)) j)
    (f := fun w => (w.1, p.inv (g1 w))) (c, 0) h4.contDiffAt h5).analyticAt

/-- The values that one consumer can contribute. -/
noncomputable def J {k : Fin 4} (p : Patch (Deg m) k) (c : Params (Deg m)) : Vals m :=
  fun a => jet (Deg m) (fun t => y k p c (t • gpt m a.2) a.1)

lemma contDiffOn_J {k : Fin 4} (p : Patch (Deg m) k) : ContDiffOn ℝ 1 (J p) p.dom := by
  intro c hc
  refine ContDiffAt.contDiffWithinAt ?_
  refine contDiffAt_pi.2 fun a => ?_
  unfold J jet
  refine ContDiffAt.sum fun n _ => contDiffAt_const.mul ?_
  exact (analyticAt_iteratedDeriv_snd _ c (analyticAt_y_line p hc (gpt m a.2) a.1)
    n).contDiffAt

/-- Countably many patches cover all good parameters. -/
lemma countable_patches (D : ℕ) (k : Fin 4) :
    ∃ S : Set (Patch D k), S.Countable ∧ ∀ c ∈ good D k, ∃ p ∈ S, c ∈ p.dom := by
  have h : ∀ c : good D k, ∃ p : Patch D k, p.c0 = c.1 := fun c => exists_patch k c.2
  choose pf hpf using h
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun c => (pf c).dom) (fun c => (pf c).isOpen_dom)
  refine ⟨pf '' T, hT.image _, fun c hc => ?_⟩
  have hmem : c ∈ ⋃ c', (pf c').dom := by
    refine Set.mem_iUnion.2 ⟨⟨c, hc⟩, ?_⟩
    have := (pf ⟨c, hc⟩).mem
    rwa [hpf] at this
  rw [← hcov] at hmem
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨c', hc', hm⟩ := hmem
  exact ⟨pf c', ⟨c', hc', rfl⟩, hm⟩

/-- One contribution: zero, or `J p c` for a patch in the chosen countable family. -/
structure Piece (m : ℕ) where
  dom : Set (Params (Deg m))
  isOpen_dom : IsOpen dom
  f : Params (Deg m) → Vals m
  smooth : ContDiffOn ℝ 1 f dom

lemma exists_pieces (m : ℕ) : ∃ S : Set (Piece m), S.Countable ∧
    (∃ z ∈ S, ∀ c, c ∈ z.dom ∧ z.f c = 0) ∧
    ∀ k : Fin 4, ∀ c ∈ good (Deg m) k, ∃ p : Patch (Deg m) k,
      c ∈ p.dom ∧ (⟨p.dom, p.isOpen_dom, J p, contDiffOn_J p⟩ : Piece m) ∈ S := by
  choose S hS hcov using fun k => countable_patches (Deg m) k
  set z : Piece m := ⟨Set.univ, isOpen_univ, fun _ => 0, contDiffOn_const⟩ with hz
  refine ⟨{z} ∪ ⋃ k, (fun p => (⟨p.dom, p.isOpen_dom, J p, contDiffOn_J p⟩ : Piece m)) '' S k,
    (Set.countable_singleton z).union (Set.countable_iUnion fun k => (hS k).image _),
    ⟨z, Or.inl rfl, fun c => ⟨trivial, rfl⟩⟩, fun k c hc => ?_⟩
  obtain ⟨p, hp, hm⟩ := hcov k c hc
  exact ⟨p, hm, Or.inr (Set.mem_iUnion.2 ⟨k, p, hp, rfl⟩)⟩

/-- The set of value vectors that two consumers can produce. -/
def Reach (S : Set (Piece m)) : Set (Vals m) :=
  ⋃ a ∈ S, ⋃ b ∈ S, (fun w => a.f w.1 + b.f w.2) '' (a.dom ×ˢ b.dom)

lemma dimH_Reach {S : Set (Piece m)} (hS : S.Countable) :
    dimH (Reach S) ≤ Module.finrank ℝ (Params (Deg m) × Params (Deg m)) := by
  unfold Reach
  rw [dimH_bUnion hS]
  refine iSup₂_le fun a _ => ?_
  rw [dimH_bUnion hS]
  refine iSup₂_le fun b _ => ?_
  have hsm : ContDiffOn ℝ 1 (fun w : Params (Deg m) × Params (Deg m) => a.f w.1 + b.f w.2)
      (a.dom ×ˢ b.dom) :=
    (a.smooth.comp contDiff_fst.contDiffOn Set.mapsTo_fst_prod).add
      (b.smooth.comp contDiff_snd.contDiffOn Set.mapsTo_snd_prod)
  refine (dimH_image_le_of_locally_lipschitzOn fun w hw => ?_).trans ?_
  · have ho : IsOpen (a.dom ×ˢ b.dom) := a.isOpen_dom.prod b.isOpen_dom
    obtain ⟨K, t, ht, hL⟩ := (hsm.contDiffAt (ho.mem_nhds hw)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  · exact (dimH_mono (Set.subset_univ _)).trans (Real.dimH_univ_eq_finrank _).le

end Count

/-! ## Line data from a solution of the printed problem -/

/-- A concave function lies below its tangent plane. -/
lemma le_of_fderiv_zero {C : Set R4} {U : R4 → ℝ} (hU : ConcaveOn ℝ C U) {z0 y0 : R4}
    (hz : z0 ∈ C) (hy : y0 ∈ C) (hd : DifferentiableAt ℝ U z0)
    (h0 : fderiv ℝ U z0 (y0 - z0) = 0) : U y0 ≤ U z0 := by
  set g : ℝ → R4 := ⇑(AffineMap.lineMap (k := ℝ) z0 y0) with hg
  have hg0 : g 0 = z0 := by simp [hg]
  have hg1 : g 1 = y0 := by simp [hg]
  have hcon : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (U ∘ g) := by
    refine (hU.comp_affineMap (AffineMap.lineMap (k := ℝ) z0 y0)).subset (fun t ht => ?_)
      (convex_Icc 0 1)
    exact hU.1.lineMap_mem hz hy ht
  have hder : HasDerivAt (U ∘ g) 0 0 := by
    have h1 : HasDerivAt g (y0 - z0) 0 := AffineMap.hasDerivAt_lineMap
    have h2 : HasFDerivAt U (fderiv ℝ U z0) (g 0) := by rw [hg0]; exact hd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    rwa [h0] at h3
  have := hcon.slope_le_of_hasDerivAt (x := 0) (y := 1) (by simp) (by simp) one_pos hder
  rw [slope_def_field] at this
  simp only [Function.comp_apply, hg0, hg1, sub_zero, div_one] at this
  linarith

lemma exists_const_sign {O : Set R4} (hO : IsOpen O) (hne : O.Nonempty) {f : R4 → R2}
    (hf : ContinuousOn f O) : ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧
      ((∀ θ ∈ O', f θ ≠ 0) ∨ (∀ θ ∈ O', f θ = 0)) := by
  by_cases h : ∀ θ ∈ O, f θ = 0
  · exact ⟨O, subset_rfl, hO, hne, Or.inr h⟩
  · push Not at h
    obtain ⟨θ, hθ, hfθ⟩ := h
    have : IsOpen (O ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hO isOpen_compl_singleton
    exact ⟨_, Set.inter_subset_left, this, ⟨θ, hθ, hfθ⟩, Or.inl fun a ha => ha.2⟩

def ratPt (q : Fin 4 → ℚ) : R4 := fun i => (q i : ℝ)

/-- What a solution gives for one consumer near a suitable rational point. -/
def Good (x : R4 → R2) (q : R4) : Prop :=
  (∀ᶠ θ in 𝓝 q, x θ = 0) ∨
    ∃ P : R4 → R4, LineData q P ∧ dir (P q) ≠ 0 ∧ ∀ᶠ θ in 𝓝 q, fstTwo (P θ) = x θ

lemma structure_of_solvable {Z : R4 → R4} {zbar : Fin 2 → R4} (h : Solvable Z zbar) :
    ∃ (q : Fin 4 → ℚ) (x : Fin 2 → R4 → R2), (∀ n, Good (x n) (ratPt q)) ∧
      ∀ᶠ θ in 𝓝 (ratPt q), x 0 θ + x 1 θ = fstTwo (Z θ) := by
  obtain ⟨C, U, z, W, hW, hC, hz⟩ := h
  have h0W : (0 : R4) ∈ W := mem_of_mem_nhds hW
  have hint : ∀ᶠ θ in 𝓝 (0 : R4), θ ∈ W ∧ ∀ n, z n θ ∈ interior (C n) := by
    refine Filter.Eventually.and hW (eventually_all.2 fun n => ?_)
    obtain ⟨hCn, _, _, _, hzan, hz0⟩ := hC n
    have hc := (hzan 0 h0W).continuousAt
    refine hc.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    rw [hz0]; exact mem_interior_iff_mem_nhds.2 hCn
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hint
  -- the multipliers
  set μ : Fin 2 → R4 → R2 := fun n θ =>
    ![fderiv ℝ (U n) (z n θ) (Pi.single 2 1), fderiv ℝ (U n) (z n θ) (Pi.single 3 1)] with hμ
  have hzan : ∀ n, AnalyticOnNhd ℝ (z n) V := fun n θ hθ => (hC n).2.2.2.2.1 θ (hV θ hθ).1
  have hDan : ∀ n, ∀ θ ∈ V, AnalyticAt ℝ (fun θ => fderiv ℝ (U n) (z n θ)) θ := by
    intro n θ hθ
    have h1 : AnalyticAt ℝ (U n) (z n θ) :=
      (hC n).2.2.2.1 _ (interior_subset ((hV θ hθ).2 n))
    exact h1.fderiv.comp (hzan n θ hθ)
  have hμan : ∀ n, ∀ θ ∈ V, ∀ i, AnalyticAt ℝ (fun θ => μ n θ i) θ := by
    intro n θ hθ i
    have h1 : ∀ e : R4, AnalyticAt ℝ (fun θ => fderiv ℝ (U n) (z n θ) e) θ := fun e =>
      ((ContinuousLinearMap.apply ℝ ℝ e).analyticAt _).comp (hDan n θ hθ)
    fin_cases i
    exacts [h1 _, h1 _]
  have hxan : ∀ n, ∀ θ ∈ V, ∀ i, AnalyticAt ℝ (fun θ => fstTwo (z n θ) i) θ := by
    intro n θ hθ i
    have h1 : ∀ j : Fin 4, AnalyticAt ℝ (fun θ => z n θ j) θ := fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).analyticAt _).comp
        (hzan n θ hθ)
    fin_cases i
    exacts [h1 0, h1 1]
  -- first order condition
  have hfoc : ∀ n, ∀ θ ∈ V, ∀ u : R2, fderiv ℝ (U n) (z n θ) (lift θ u) = 0 := by
    intro n θ hθ u
    have hmem := (hV θ hθ).2 n
    have hsol := (hz θ (hV θ hθ).1).1 n
    have hdiff : DifferentiableAt ℝ (U n) (z n θ) :=
      ((hC n).2.2.2.1 _ (interior_subset hmem)).differentiableAt
    have hline : HasDerivAt (fun t : ℝ => z n θ + t • lift θ u) (lift θ u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (lift θ u)).const_add (z n θ)
    have hder : HasDerivAt (fun t : ℝ => U n (z n θ + t • lift θ u))
        (fderiv ℝ (U n) (z n θ) (lift θ u)) 0 := by
      have h2 : HasFDerivAt (U n) (fderiv ℝ (U n) (z n θ)) (z n θ + (0 : ℝ) • lift θ u) := by
        simpa using hdiff.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) hline
    refine IsLocalMax.hasDerivAt_eq_zero ?_ hder
    have hcont : Continuous (fun t : ℝ => z n θ + t • lift θ u) := by fun_prop
    have h0 : (fun t : ℝ => z n θ + t • lift θ u) 0 = z n θ := by simp
    have : ∀ᶠ t in 𝓝 (0 : ℝ), z n θ + t • lift θ u ∈ interior (C n) :=
      hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hmem))
    filter_upwards [this] with t ht
    have hPhi : z n θ + t • lift θ u ∈ Phi θ := by
      have hz1 := hsol.2.1
      constructor
      · simp [lift]; rw [hz1.1]; ring
      · simp [lift]; rw [hz1.2]; ring
    have := hsol.2.2.1 ⟨interior_subset ht, hPhi⟩
    simpa using this
  -- the demand is constant along lines
  have hline : ∀ n, ∀ θ ∈ V, ∀ v : R2, v 0 * μ n θ 0 + v 1 * μ n θ 1 = 0 → ∀ r : ℝ,
      θ + r • dir ![z n θ 0, z n θ 1, v 0, v 1] ∈ V →
      z n (θ + r • dir ![z n θ 0, z n θ 1, v 0, v 1]) = z n θ := by
    intro n θ hθ v hv r hθ'
    set θ' := θ + r • dir ![z n θ 0, z n θ 1, v 0, v 1] with hθ'def
    have hsol := (hz θ (hV θ hθ).1).1 n
    have hsol' := (hz θ' (hV θ' hθ').1).1 n
    have hmem := interior_subset ((hV θ hθ).2 n)
    have h0' : θ' 0 = θ 0 - r * v 0 * z n θ 1 := by
      show θ 0 + r * (-(v 0 * z n θ 1)) = _
      ring
    have h1' : θ' 1 = θ 1 + r * v 0 * z n θ 0 := by
      show θ 1 + r * (v 0 * z n θ 0) = _
      ring
    have h2' : θ' 2 = θ 2 - r * v 1 * z n θ 1 := by
      show θ 2 + r * (-(v 1 * z n θ 1)) = _
      ring
    have h3' : θ' 3 = θ 3 + r * v 1 * z n θ 0 := by
      show θ 3 + r * (v 1 * z n θ 0) = _
      ring
    have hPhi : z n θ ∈ Phi θ' := by
      have hz1 := hsol.2.1
      refine ⟨?_, ?_⟩
      · rw [h0', h1', hz1.1]; ring
      · rw [h2', h3', hz1.2]; ring
    set d := z n θ' - z n θ with hd
    have hdPhi : d ∈ Phi θ' := by
      have ha := hsol'.2.1
      refine ⟨?_, ?_⟩
      · simp only [hd, Pi.sub_apply]; rw [ha.1, hPhi.1]; ring
      · simp only [hd, Pi.sub_apply]; rw [ha.2, hPhi.2]; ring
    have hzero : fderiv ℝ (U n) (z n θ) (z n θ' - z n θ) = 0 := by
      rw [← hd]
      set u := fstTwo d with hu
      set w : ℝ := r * (z n θ 0 * u 1 - z n θ 1 * u 0) with hw
      have hsplit : d = lift θ u + (w * v 0) • Pi.single 2 1 + (w * v 1) • Pi.single 3 1 := by
        conv_lhs => rw [eq_lift hdPhi, ← hu]
        funext i
        fin_cases i <;> simp [lift, h0', h1', h2', h3', hw, Matrix.vecHead, Matrix.vecTail] <;> ring
      rw [hsplit, map_add, map_add, map_smul, map_smul, hfoc n θ hθ u]
      have e0 : μ n θ 0 = fderiv ℝ (U n) (z n θ) (Pi.single 2 1) := rfl
      have e1 : μ n θ 1 = fderiv ℝ (U n) (z n θ) (Pi.single 3 1) := rfl
      rw [← e0, ← e1, smul_eq_mul, smul_eq_mul]
      linear_combination w * hv
    have hle := le_of_fderiv_zero (hC n).2.2.1 hmem hsol'.1
      ((hC n).2.2.2.1 _ hmem).differentiableAt hzero
    exact (hsol'.2.2.2 _ ⟨hmem, hPhi⟩ hle).symm
  -- an open set on which each `x n` and `μ n` is zero everywhere or nowhere
  set x : Fin 2 → R4 → R2 := fun n θ => fstTwo (z n θ) with hx
  have hxc : ∀ n, ContinuousOn (x n) V := fun n θ hθ =>
    (continuousAt_pi.2 fun i => (hxan n θ hθ i).continuousAt).continuousWithinAt
  have hμc : ∀ n, ContinuousOn (μ n) V := fun n θ hθ =>
    (continuousAt_pi.2 fun i => (hμan n θ hθ i).continuousAt).continuousWithinAt
  obtain ⟨O1, s1, o1, n1, d1⟩ := exists_const_sign hVo ⟨0, hV0⟩ (hxc 0)
  obtain ⟨O2, s2, o2, n2, d2⟩ := exists_const_sign o1 n1 ((hxc 1).mono s1)
  obtain ⟨O3, s3, o3, n3, d3⟩ := exists_const_sign o2 n2 ((hμc 0).mono (s2.trans s1))
  obtain ⟨O4, s4, o4, n4, d4⟩ :=
    exists_const_sign o3 n3 ((hμc 1).mono (s3.trans (s2.trans s1)))
  have hOV : O4 ⊆ V := s4.trans (s3.trans (s2.trans s1))
  have hdx : ∀ n, (∀ θ ∈ O4, x n θ ≠ 0) ∨ (∀ θ ∈ O4, x n θ = 0) := by
    intro n
    fin_cases n
    · exact d1.imp (fun h θ hθ => h θ (s2 (s3 (s4 hθ)))) (fun h θ hθ => h θ (s2 (s3 (s4 hθ))))
    · exact d2.imp (fun h θ hθ => h θ (s3 (s4 hθ))) (fun h θ hθ => h θ (s3 (s4 hθ)))
  have hdμ : ∀ n, (∀ θ ∈ O4, μ n θ ≠ 0) ∨ (∀ θ ∈ O4, μ n θ = 0) := by
    intro n
    fin_cases n
    · exact d3.imp (fun h θ hθ => h θ (s4 hθ)) (fun h θ hθ => h θ (s4 hθ))
    · exact d4
  have hdense : DenseRange ratPt :=
    DenseRange.piMap (f := fun _ : Fin 4 => ((↑) : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.exists_mem_open o4 n4
  have hO4 : O4 ∈ 𝓝 (ratPt q) := o4.mem_nhds hq
  have hqV : ratPt q ∈ V := hOV hq
  refine ⟨q, x, fun n => ?_, ?_⟩
  swap
  · filter_upwards [hO4] with θ hθ
    have := (hz θ (hV θ (hOV hθ)).1).2
    rw [Fin.sum_univ_two] at this
    funext i
    fin_cases i <;> simp [hx, fstTwo, ← this]
  rcases hdx n with hxne | hx0
  swap
  · left
    filter_upwards [hO4] with θ hθ using hx0 θ hθ
  right
  -- the vector orthogonal to the multiplier
  obtain ⟨v, hvan, hvne, hvμ, hvz⟩ : ∃ v : R4 → R2,
      (∀ i, AnalyticAt ℝ (fun θ => v θ i) (ratPt q)) ∧ v (ratPt q) ≠ 0 ∧
      (∀ θ ∈ O4, v θ 0 * μ n θ 0 + v θ 1 * μ n θ 1 = 0) ∧
      (∀ θ θ', z n θ = z n θ' → v θ = v θ') := by
    rcases hdμ n with hne | h0
    · refine ⟨fun θ => ![-(μ n θ 1), μ n θ 0], fun i => ?_, fun h => ?_, fun θ _ => ?_,
        fun θ θ' h => ?_⟩
      · fin_cases i
        exacts [(hμan n _ hqV 1).neg, hμan n _ hqV 0]
      · apply hne _ hq
        have a := congrFun h 0
        have b := congrFun h 1
        simp at a b
        funext i; fin_cases i <;> simp [a, b]
      · simp; ring
      · simp only [hμ, h]
    · refine ⟨fun _ => ![1, 0], fun i => analyticAt_const, fun h => ?_, fun θ hθ => ?_,
        fun _ _ _ => rfl⟩
      · exact one_ne_zero (congrFun h 0)
      · simp [h0 θ hθ]
  set P : R4 → R4 := fun θ => ![z n θ 0, z n θ 1, v θ 0, v θ 1] with hP
  refine ⟨P, ⟨?_, O4, hO4, fun θ hθ r hθ' => ?_⟩, ?_, ?_⟩
  · refine AnalyticAt.pi fun i => ?_
    fin_cases i
    exacts [hxan n _ hqV 0, hxan n _ hqV 1, hvan 0, hvan 1]
  · have h1 := hline n θ (hOV hθ) (v θ) (hvμ θ hθ) r (hOV hθ')
    have h2 := hvz _ _ h1
    change z n (θ + r • dir (P θ)) = z n θ at h1
    change v (θ + r • dir (P θ)) = v θ at h2
    simp only [hP] at h1 h2 ⊢
    rw [h1, h2]
  · intro h
    have hxq := hxne _ hq
    apply hxq
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    have d := congrFun h 3
    simp [dir, hP] at a b c d
    have : v (ratPt q) 0 ≠ 0 ∨ v (ratPt q) 1 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hvne (funext fun i => by fin_cases i; exacts [hh.1, hh.2])
    funext i
    rcases this with hv | hv
    · fin_cases i <;> simp [hx, fstTwo]
      exacts [b.resolve_left hv, a.resolve_left hv]
    · fin_cases i <;> simp [hx, fstTwo]
      exacts [d.resolve_left hv, c.resolve_left hv]
  · exact Eventually.of_forall fun θ => by
      funext i; fin_cases i <;> simp [hP, hx, fstTwo]

/-! ## The counterexample -/

section Final
variable {m : ℕ}

abbrev Coef (m : ℕ) := Fin 2 × Grid m → ℝ

/-- A pair of polynomials of degree at most `m` in each parameter. -/
def Xpoly (a : Coef m) (θ : R4) : R2 := fun j => ∑ α : Grid m, a (j, α) * ∏ i, θ i ^ (α i : ℕ)

lemma analytic_Xpoly (a : Coef m) (θ : R4) : AnalyticAt ℝ (Xpoly a) θ := by
  refine AnalyticAt.pi fun j => Finset.analyticAt_fun_sum _ fun α _ => ?_
  have h : ∀ i : Fin 4, AnalyticAt ℝ (fun x : R4 => x i ^ (α i : ℕ)) θ := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt θ).pow _
  have hp : AnalyticAt ℝ (fun x : R4 => ∏ i : Fin 4, x i ^ (α i : ℕ)) θ :=
    Finset.analyticAt_fun_prod (𝕜 := ℝ) (f := fun (i : Fin 4) (x : R4) => x i ^ (α i : ℕ))
      (c := θ) univ fun i _ => h i
  exact analyticAt_const.mul hp

open Polynomial in
lemma jet_Xpoly (a : Coef m) (q h : R4) (j : Fin 2) :
    jet (Deg m) (fun t => Xpoly a (q + t • h) j) = Xpoly a (q + h) j := by
  set P : Polynomial ℝ := ∑ α : Grid m, C (a (j, α)) * ∏ i, (C (q i) + C (h i) * X) ^ (α i : ℕ)
    with hP
  have hev : (fun t => Xpoly a (q + t • h) j) = fun t => P.eval t := by
    funext t
    simp only [hP, Xpoly, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_add,
      eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [mul_comm])
  have hdeg : P.natDegree ≤ Deg m := by
    refine natDegree_sum_le_of_forall_le _ _ fun α _ => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    have : ∀ i : Fin 4, ((C (q i) + C (h i) * X) ^ (α i : ℕ)).natDegree ≤ m := by
      intro i
      refine natDegree_pow_le.trans ?_
      have h1 : (C (q i) + C (h i) * X).natDegree ≤ 1 := by
        refine natDegree_add_le_of_degree_le (by simp) ?_
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      have h2 : (α i : ℕ) ≤ m := Nat.lt_succ_iff.1 (α i).2
      exact (Nat.mul_le_mul h2 h1).trans (by omega)
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp [Deg]
  rw [hev, jet_poly P hdeg, ← congrFun hev 1, one_smul]

/-- Values at the shifted grid, as a linear map of the coefficients. -/
def evalGrid (q : R4) : Coef m →ₗ[ℝ] Vals m where
  toFun a := fun p => Xpoly a (q + gpt m p.2) p.1
  map_add' a b := by
    funext p; simp [Xpoly, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext p; simp [Xpoly, Finset.mul_sum, mul_assoc]

open MvPolynomial in
lemma evalGrid_injective (q : R4) : Function.Injective (evalGrid (m := m) q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have key : ∀ j : Fin 2,
      (∑ α : Grid m, monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) (a (j, α)))
        = (0 : MvPolynomial (Fin 4) ℝ) := by
    intro j
    set Q : MvPolynomial (Fin 4) ℝ :=
      ∑ α : Grid m, monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) (a (j, α))
      with hQ
    have heval : ∀ θ : R4, MvPolynomial.eval θ Q = Xpoly a θ j := by
      intro θ
      rw [hQ, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
    set S : Fin 4 → Finset ℝ := fun i => (univ : Finset (Fin (m + 1))).image
      fun k : Fin (m + 1) => q i + ((k : ℕ) : ℝ) with hS
    have hcard : ∀ i, (S i).card = m + 1 := fun i => by
      rw [hS, Finset.card_image_of_injective]
      · simp
      · intro k l hkl
        exact Fin.ext (by exact_mod_cast add_left_cancel hkl)
    refine eq_zero_of_eval_zero_at_prod_finset Q S (fun i => ?_) (fun θ hθ => ?_)
    · rw [hcard, Nat.lt_succ_iff, degreeOf_le_iff]
      intro d hd
      have := MvPolynomial.support_sum (R := ℝ) hd
      rw [Finset.mem_biUnion] at this
      obtain ⟨α, _, hα⟩ := this
      have := MvPolynomial.support_monomial_subset hα
      rw [Finset.mem_singleton] at this
      rw [this]
      exact Nat.lt_succ_iff.1 (α i).2
    · have hg : ∀ i, ∃ k : Fin (m + 1), q i + ((k : ℕ) : ℝ) = θ i := fun i => by
        simpa [hS] using hθ i
      choose g hg using hg
      have hθ' : θ = q + gpt m g := funext fun i => (hg i).symm
      rw [heval, hθ']
      exact congrFun ha (j, g)
  funext ⟨j, α⟩
  have := congrArg (fun Q : MvPolynomial (Fin 4) ℝ =>
    Q.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))) (key j)
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at this
  rw [Finset.sum_eq_single α] at this
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact this
  · intro β _ hβ
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    apply hβ
    funext i
    have := DFunLike.congr_fun h i
    exact Fin.ext (by simpa using this)
  · simp

lemma finrank_Coef : Module.finrank ℝ (Coef m) = 2 * (m + 1) ^ 4 := by
  simp [Coef, Grid]

lemma finrank_Params (D : ℕ) : Module.finrank ℝ (Params D) = 4 * (D + 1) ^ 3 := by
  simp [Params]

/-- One consumer near a suitable point: its jet along every grid line is a `Piece` value. -/
lemma piece_of_good {S : Set (Piece m)} (hz : ∃ z ∈ S, ∀ c, c ∈ z.dom ∧ z.f c = 0)
    (hS : ∀ k : Fin 4, ∀ c ∈ good (Deg m) k, ∃ p : Patch (Deg m) k,
      c ∈ p.dom ∧ (⟨p.dom, p.isOpen_dom, J p, contDiffOn_J p⟩ : Piece m) ∈ S)
    {x : R4 → R2} {q : R4} (h : Good x q) :
    ∃ a ∈ S, ∃ c ∈ a.dom, ∃ Y : R4 → R2,
      (∀ (v : R4) (j : Fin 2), AnalyticAt ℝ (fun t : ℝ => Y (t • v) j) 0) ∧
      (fun h : R4 => x (q + h) - Y h) =O[𝓝 0] (fun h => ‖h‖ ^ (Deg m + 1)) ∧
      a.f c = fun e => jet (Deg m) (fun t => Y (t • gpt m e.2) e.1) := by
  rcases h with h0 | ⟨P, hP, hdir, hfst⟩
  · obtain ⟨z, hzS, hz⟩ := hz
    refine ⟨z, hzS, 0, (hz 0).1, fun _ => 0, fun _ _ => analyticAt_const, ?_, ?_⟩
    · have hq : Tendsto (fun h : R4 => q + h) (𝓝 0) (𝓝 q) := by
        have : Continuous (fun h : R4 => q + h) := by fun_prop
        simpa using this.tendsto 0
      refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [hq.eventually h0] with h hh
      simp [hh]
    · rw [(hz 0).2]
      funext e
      simp [jet, iteratedDeriv_const]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hdir
    obtain ⟨c, hc, happ⟩ := approx (D := Deg m) hP (k := k) hk
    obtain ⟨p, hp, hmem⟩ := hS k c hc
    refine ⟨_, hmem, c, hp, y k p c, fun v j => ?_, ?_, rfl⟩
    · have h1 := analyticAt_y_line p hp v j
      have h2 : AnalyticAt ℝ (fun t : ℝ => ((c, t) : Params (Deg m) × ℝ)) 0 :=
        analyticAt_const.prod analyticAt_id
      exact h1.comp (f := fun t : ℝ => ((c, t) : Params (Deg m) × ℝ)) h2
    · have hq : Tendsto (fun h : R4 => q + h) (𝓝 0) (𝓝 q) := by
        have : Continuous (fun h : R4 => q + h) := by fun_prop
        simpa using this.tendsto 0
      refine (happ p hp).congr' ?_ EventuallyEq.rfl
      filter_upwards [hq.eventually hfst] with h hh
      rw [hh]

lemma mem_Reach_of_solvable {S : Set (Piece m)} (hz : ∃ z ∈ S, ∀ c, c ∈ z.dom ∧ z.f c = 0)
    (hS : ∀ k : Fin 4, ∀ c ∈ good (Deg m) k, ∃ p : Patch (Deg m) k,
      c ∈ p.dom ∧ (⟨p.dom, p.isOpen_dom, J p, contDiffOn_J p⟩ : Piece m) ∈ S)
    (a : Coef m) (zbar : Fin 2 → R4) (h : Solvable (fun θ => lift θ (Xpoly a θ)) zbar) :
    ∃ q : Fin 4 → ℚ, evalGrid (ratPt q) a ∈ Reach S := by
  obtain ⟨q, x, hgood, hsum⟩ := structure_of_solvable h
  refine ⟨q, ?_⟩
  obtain ⟨a0, ha0, c0, hc0, Y0, an0, O0, f0⟩ := piece_of_good hz hS (hgood 0)
  obtain ⟨a1, ha1, c1, hc1, Y1, an1, O1, f1⟩ := piece_of_good hz hS (hgood 1)
  have hval : evalGrid (ratPt q) a = a0.f c0 + a1.f c1 := by
    funext ⟨j, g⟩
    rw [Pi.add_apply, f0, f1]
    change Xpoly a (ratPt q + gpt m g) j = jet (Deg m) (fun t => Y0 (t • gpt m g) j)
      + jet (Deg m) (fun t => Y1 (t • gpt m g) j)
    have hadd : jet (Deg m) (fun t => Y0 (t • gpt m g) j)
        + jet (Deg m) (fun t => Y1 (t • gpt m g) j)
        = jet (Deg m) (fun t => Y0 (t • gpt m g) j + Y1 (t • gpt m g) j) := by
      unfold jet
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have e : iteratedDeriv n (fun t : ℝ => Y0 (t • gpt m g) j + Y1 (t • gpt m g) j) (0 : ℝ)
          = iteratedDeriv n (fun t : ℝ => Y0 (t • gpt m g) j) (0 : ℝ)
            + iteratedDeriv n (fun t : ℝ => Y1 (t • gpt m g) j) (0 : ℝ) :=
        iteratedDeriv_add (an0 (gpt m g) j).contDiffAt (an1 (gpt m g) j).contDiffAt
      rw [e, mul_add]
    rw [hadd, ← jet_Xpoly]
    have hline : Tendsto (fun t : ℝ => t • gpt m g) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => t • gpt m g) := by fun_prop
      simpa using this.tendsto 0
    have hXan : AnalyticAt ℝ (fun t : ℝ => Xpoly a (ratPt q + t • gpt m g) j) 0 := by
      have h1 : AnalyticAt ℝ (fun t : ℝ => ratPt q + t • gpt m g) 0 :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).analyticAt _).comp
        (analytic_Xpoly a _)).comp (f := fun t : ℝ => ratPt q + t • gpt m g) h1
    refine jet_congr_bigO hXan ((an0 _ j).add (an1 _ j)) ?_
    have hsmall : (fun t : ℝ => ‖t • gpt m g‖ ^ (Deg m + 1)) =O[𝓝 0]
        fun t => t ^ (Deg m + 1) := by
      refine IsBigO.pow (IsBigO.of_bound ‖gpt m g‖ (Eventually.of_forall fun t => ?_)) _
      rw [norm_norm, norm_smul, mul_comm]
    have hboth := ((O0.add O1).comp_tendsto hline).trans hsmall
    refine IsBigO.trans ?_ hboth
    have hq : Tendsto (fun t : ℝ => ratPt q + t • gpt m g) (𝓝 0) (𝓝 (ratPt q)) := by
      have : Continuous (fun t : ℝ => ratPt q + t • gpt m g) := by fun_prop
      simpa using this.tendsto 0
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hq.eventually hsum] with t ht
    rw [one_mul]
    have hXj : Xpoly a (ratPt q + t • gpt m g) j
        = x 0 (ratPt q + t • gpt m g) j + x 1 (ratPt q + t • gpt m g) j := by
      have := congrFun ht j
      have hf : ∀ (θ : R4) (u : R2), fstTwo (lift θ u) = u := fun θ u => by
        funext i; fin_cases i <;> rfl
      rw [hf] at this
      exact this.symm
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ j)
    congr 1
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, hXj]
    ring
  rw [hval]
  refine Set.mem_iUnion₂.2 ⟨a0, ha0, Set.mem_iUnion₂.2 ⟨a1, ha1, ?_⟩⟩
  exact ⟨(c0, c1), ⟨hc0, hc1⟩, rfl⟩

/-- Coefficients for which no decomposition exists are dense. -/
lemma dense_unsolvable (hm : 8 * (4 * m + 1) ^ 3 < 2 * (m + 1) ^ 4) :
    Dense {a : Coef m | ∀ zbar, ¬ Solvable (fun θ => lift θ (Xpoly a θ)) zbar} := by
  obtain ⟨S, hSc, hz, hS⟩ := exists_pieces m
  have he : ∀ q : Fin 4 → ℚ, ∃ e : Coef m ≃ₗ[ℝ] Vals m,
      ∀ a, e a = evalGrid (ratPt q) a := fun q =>
    ⟨(evalGrid (ratPt q)).linearEquivOfInjective (evalGrid_injective _) rfl, fun _ => rfl⟩
  choose e he using he
  set B : Set (Coef m) := ⋃ q : Fin 4 → ℚ, (fun v => (e q).symm v) '' Reach S with hB
  have hdim : dimH B < Module.finrank ℝ (Coef m) := by
    have h1 : dimH B ≤ Module.finrank ℝ (Params (Deg m) × Params (Deg m)) := by
      rw [hB, dimH_iUnion]
      refine iSup_le fun q => ?_
      have hL := (LinearMap.toContinuousLinearMap
        ((e q).symm : Vals m →ₗ[ℝ] Coef m)).lipschitz
      exact (hL.dimH_image_le _).trans (dimH_Reach hSc)
    refine h1.trans_lt ?_
    rw [Module.finrank_prod, finrank_Params, finrank_Coef]
    exact_mod_cast (by simp only [Deg]; omega :
      4 * (Deg m + 1) ^ 3 + 4 * (Deg m + 1) ^ 3 < 2 * (m + 1) ^ 4)
  refine Dense.mono ?_ (dense_compl_of_dimH_lt_finrank hdim)
  intro a ha zbar hsol
  apply ha
  obtain ⟨q, hq⟩ := mem_Reach_of_solvable hz hS a zbar hsol
  refine Set.mem_iUnion.2 ⟨q, evalGrid (ratPt q) a, hq, ?_⟩
  rw [← he q a]
  exact (e q).symm_apply_apply a

end Final

/-- `θ ↦ Φ(θ)` is the standard chart of the Grassmannian; in particular it is injective. -/
lemma Phi_injective : Function.Injective Phi := by
  intro θ θ' h
  have h1 : ∀ u : R2, lift θ u ∈ Phi θ' := fun u => h ▸ lift_mem θ u
  have a := h1 ![1, 0]
  have b := h1 ![0, 1]
  simp [lift, Phi] at a b
  funext i; fin_cases i
  exacts [a.1, b.1, a.2, b.2]

/-! ## The excess demand can be taken non-degenerate at the base point -/

lemma differentiableAt_Z {m : ℕ} (a : Coef m) (θ : R4) :
    DifferentiableAt ℝ (fun θ => lift θ (Xpoly a θ)) θ := by
  have hX : ∀ j, DifferentiableAt ℝ (fun θ => Xpoly a θ j) θ := fun j =>
    differentiableAt_pi.1 (analytic_Xpoly a θ).differentiableAt j
  have hθ : ∀ i : Fin 4, DifferentiableAt ℝ (fun θ : R4 => θ i) θ := fun i =>
    differentiableAt_pi.1 differentiableAt_id i
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  exacts [hX 0, hX 1, ((hθ 0).mul (hX 0)).add ((hθ 1).mul (hX 1)),
    ((hθ 2).mul (hX 0)).add ((hθ 3).mul (hX 1))]

/-- The derivative of `Z` at `0` depends linearly on the coefficients. -/
noncomputable def dZ (m : ℕ) : Coef m →ₗ[ℝ] (R4 →L[ℝ] R4) where
  toFun a := fderiv ℝ (fun θ => lift θ (Xpoly a θ)) 0
  map_add' a b := by
    have h : (fun θ => lift θ (Xpoly (a + b) θ))
        = (fun θ => lift θ (Xpoly a θ)) + fun θ => lift θ (Xpoly b θ) := by
      funext θ i
      have hX : Xpoly (a + b) θ = Xpoly a θ + Xpoly b θ := by
        funext j; simp [Xpoly, add_mul, Finset.sum_add_distrib]
      fin_cases i <;> simp [lift, hX] <;> ring
    rw [h]; exact fderiv_add (differentiableAt_Z a 0) (differentiableAt_Z b 0)
  map_smul' c a := by
    have h : (fun θ => lift θ (Xpoly (c • a) θ)) = c • fun θ => lift θ (Xpoly a θ) := by
      funext θ i
      have hX : Xpoly (c • a) θ = c • Xpoly a θ := by
        funext j; simp [Xpoly, Finset.mul_sum, mul_assoc]
      fin_cases i <;> simp [lift, hX] <;> ring
    rw [h]; exact fderiv_const_smul (differentiableAt_Z a 0) c

lemma Xpoly_single {m : ℕ} (j : Fin 2) (α : Grid m) (θ : R4) :
    Xpoly (Pi.single (j, α) 1) θ = Pi.single j (∏ i, θ i ^ (α i : ℕ)) := by
  funext j'
  unfold Xpoly
  by_cases h : j' = j
  · subst h
    rw [Finset.sum_eq_single α, Pi.single_eq_same, Pi.single_eq_same, one_mul]
    · intro β _ hβ
      rw [Pi.single_eq_of_ne (by simp [hβ]), zero_mul]
    · simp
  · rw [Pi.single_eq_of_ne h]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [Pi.single_eq_of_ne (by simp [h]), zero_mul]

lemma prod_pow_single {m : ℕ} (hm : 0 < m) (k : Fin 4) (θ : R4) :
    (∏ i, θ i ^ (((Pi.single k ⟨1, by omega⟩ : Grid m) i : Fin (m + 1)) : ℕ)) = θ k := by
  rw [Finset.prod_eq_single k]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]; simp
  · simp

/-- There are coefficients with `X(0) = (1, 1)` and `DZ(0)` injective:
`X(θ) = (1 + θ₁, 1 + θ₃)`. -/
lemma exists_nondegenerate {m : ℕ} (hm : 0 < m) :
    ∃ a : Coef m, a (0, 0) ≠ 0 ∧ a (1, 0) ≠ 0 ∧ Function.Injective (dZ m a) := by
  set one : Fin (m + 1) := ⟨1, by omega⟩ with hone
  have hne : ∀ k : Fin 4, (Pi.single k one : Grid m) ≠ 0 := fun k h => by
    have := congrFun h k
    rw [Pi.single_eq_same] at this
    exact absurd (congrArg Fin.val this) (by simp [hone])
  set a : Coef m := Pi.single (0, 0) 1 + Pi.single (0, Pi.single 1 one) 1
    + Pi.single (1, 0) 1 + Pi.single (1, Pi.single 3 one) 1 with ha
  have h00 : a (0, 0) = 1 := by
    simp [ha, Pi.single_apply, Prod.ext_iff, (hne 1).symm]
  have h10 : a (1, 0) = 1 := by
    simp [ha, Pi.single_apply, Prod.ext_iff, (hne 3).symm]
  have hX : ∀ θ : R4, Xpoly a θ = ![1 + θ 1, 1 + θ 3] := by
    intro θ
    have hadd : ∀ b c : Coef m, Xpoly (b + c) θ = Xpoly b θ + Xpoly c θ := fun b c => by
      funext j; simp [Xpoly, add_mul, Finset.sum_add_distrib]
    have h0 : (∏ i, θ i ^ (((0 : Grid m) i : Fin (m + 1)) : ℕ)) = 1 := by simp
    have h1 : (∏ i, θ i ^ (((Pi.single 1 one : Grid m) i : Fin (m + 1)) : ℕ)) = θ 1 :=
      prod_pow_single hm 1 θ
    have h3 : (∏ i, θ i ^ (((Pi.single 3 one : Grid m) i : Fin (m + 1)) : ℕ)) = θ 3 :=
      prod_pow_single hm 3 θ
    rw [ha, hadd, hadd, hadd, Xpoly_single, Xpoly_single, Xpoly_single, Xpoly_single,
      h0, h1, h3]
    funext j; fin_cases j <;> simp
  refine ⟨a, by rw [h00]; exact one_ne_zero, by rw [h10]; exact one_ne_zero, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro h hh
  have hline : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have hd : HasDerivAt (fun t : ℝ => lift (t • h) (Xpoly a (t • h))) (dZ m a h) 0 := by
    have h1 : HasFDerivAt (fun θ => lift θ (Xpoly a θ)) (dZ m a) ((0 : ℝ) • h) := by
      rw [zero_smul]; exact (differentiableAt_Z a 0).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  rw [hh] at hd
  have hc := hasDerivAt_pi.1 hd
  have hl : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => t * h k) (h k) 0 := fun k => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (h k)
  have e1 : h 1 = 0 := by
    have d : HasDerivAt (fun t : ℝ => 1 + t * h 1) (h 1) 0 := (hl 1).const_add 1
    refine d.unique ((hc 0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [lift, hX]
  have e3 : h 3 = 0 := by
    have d : HasDerivAt (fun t : ℝ => 1 + t * h 3) (h 3) 0 := (hl 3).const_add 1
    refine d.unique ((hc 1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [lift, hX]
  have e0 : h 0 = 0 := by
    have d : HasDerivAt (fun t : ℝ => t * h 0) (h 0) 0 := hl 0
    refine d.unique ((hc 2).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [lift, hX, e1, e3]
  have e2 : h 2 = 0 := by
    have d : HasDerivAt (fun t : ℝ => t * h 2) (h 2) 0 := hl 2
    refine d.unique ((hc 3).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [lift, hX, e1, e3]
  funext i; fin_cases i
  exacts [e0, e1, e2, e3]

lemma counterexample {m : ℕ} (hm : 8 * (4 * m + 1) ^ 3 < 2 * (m + 1) ^ 4) :
    ∃ (X : R4 → R2) (Z : R4 → R4) (zbar : Fin 2 → R4),
      (∀ θ, Z θ = lift θ (X θ)) ∧ (∀ j, ∃ Q : MvPolynomial (Fin 4) ℝ,
        ∀ θ, X θ j = MvPolynomial.eval θ Q) ∧
      AnalyticOnNhd ℝ Z Set.univ ∧ (∀ θ, Z θ ∈ Phi θ) ∧ Z 0 ≠ 0 ∧
      (∀ n, zbar n ∈ Phi 0) ∧ ∑ n, zbar n = Z 0 ∧ LinearIndependent ℝ zbar ∧
      Function.Injective (fderiv ℝ Z 0) ∧ ¬ Solvable Z zbar := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hm
    · exact h
  set O : Set (Coef m) := {a | a (0, 0) ≠ 0 ∧ a (1, 0) ≠ 0 ∧ (dZ m a).det ≠ 0} with hO
  have hinj : ∀ A : R4 →L[ℝ] R4, A.det ≠ 0 ↔ Function.Injective A := by
    intro A
    change LinearMap.det (A : R4 →ₗ[ℝ] R4) ≠ 0 ↔ Function.Injective (A : R4 →ₗ[ℝ] R4)
    rw [← LinearMap.ker_eq_bot, ← isUnit_iff_ne_zero,
      ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot]
  have hopen : IsOpen O := by
    have hdet : Continuous fun a : Coef m => (dZ m a).det :=
      ContinuousLinearMap.continuous_det.comp (dZ m).continuous_of_finiteDimensional
    exact (isOpen_ne_fun (continuous_apply _) continuous_const).inter
      ((isOpen_ne_fun (continuous_apply _) continuous_const).inter
        (isOpen_ne_fun hdet continuous_const))
  have hne : O.Nonempty := by
    obtain ⟨a, h0, h1, h⟩ := exists_nondegenerate hm0
    exact ⟨a, h0, h1, (hinj _).2 h⟩
  obtain ⟨a, ⟨h0, h1, hdet⟩, ha⟩ := (dense_unsolvable hm).inter_open_nonempty _ hopen hne
  have hX0 : ∀ j : Fin 2, Xpoly a 0 j = a (j, 0) := by
    intro j
    unfold Xpoly
    rw [Finset.sum_eq_single (0 : Grid m)]
    · simp
    · intro β _ hβ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
      rw [Finset.prod_eq_zero (mem_univ i), mul_zero]
      exact zero_pow (fun h => hi (Fin.ext h))
    · simp
  have hZ0 : lift 0 (Xpoly a 0) = ![a (0, 0), a (1, 0), 0, 0] := by
    funext i; fin_cases i <;> simp [lift, hX0]
  set zbar : Fin 2 → R4 := ![![a (0, 0), 0, 0, 0], ![0, a (1, 0), 0, 0]] with hzbar
  refine ⟨Xpoly a, fun θ => lift θ (Xpoly a θ), zbar, fun _ => rfl, fun j => ?_, ?_,
    fun θ => lift_mem _ _, ?_, ?_, ?_, ?_, (hinj _).1 hdet, ha zbar⟩
  · refine ⟨∑ α : Grid m, MvPolynomial.C (a (j, α)) * ∏ i, MvPolynomial.X i ^ (α i : ℕ),
      fun θ => ?_⟩
    unfold Xpoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_prod, MvPolynomial.eval_C]
    simp only [map_pow, MvPolynomial.eval_X]
  · intro θ _
    have hX : ∀ j, AnalyticAt ℝ (fun θ => Xpoly a θ j) θ := fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).analyticAt _).comp
        (analytic_Xpoly a θ)
    have hθ : ∀ i : Fin 4, AnalyticAt ℝ (fun θ : R4 => θ i) θ := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt θ
    refine AnalyticAt.pi fun i => ?_
    fin_cases i
    exacts [hX 0, hX 1, ((hθ 0).mul (hX 0)).add ((hθ 1).mul (hX 1)),
      ((hθ 2).mul (hX 0)).add ((hθ 3).mul (hX 1))]
  · intro h
    apply h0
    have := congrFun (hZ0.symm.trans h) 0
    simpa using this
  · intro n; fin_cases n <;> simp [hzbar, Phi]
  · rw [Fin.sum_univ_two]
    change _ = lift 0 (Xpoly a 0)
    rw [hZ0]
    funext i; fin_cases i <;> simp [hzbar]
  · rw [Fintype.linearIndependent_iff]
    intro g hg n
    rw [Fin.sum_univ_two] at hg
    have e0 := congrFun hg 0
    have e1 := congrFun hg 1
    simp [hzbar] at e0 e1
    fin_cases n
    · exact e0.resolve_right h0
    · exact e1.resolve_right h1

/-- **Theorem 1 with `T ≤ L` is false at `T = L = 4`** (`K = 2`, `N = 2`): there are a
polynomial `X` and linearly independent `zbar 0, zbar 1` in `Φ(0)` adding up to `Z(0)`,
with `Z(θ) = (X(θ), A(θ) X(θ)) ∈ Φ(θ)`, such that no concave analytic utilities and
analytic demands decompose `Z` near `0`. -/
theorem theorem_1_false :
    ∃ (X : R4 → R2) (Z : R4 → R4) (zbar : Fin 2 → R4),
      (∀ θ, Z θ = lift θ (X θ)) ∧ (∀ j, ∃ Q : MvPolynomial (Fin 4) ℝ,
        ∀ θ, X θ j = MvPolynomial.eval θ Q) ∧
      AnalyticOnNhd ℝ Z Set.univ ∧ (∀ θ, Z θ ∈ Phi θ) ∧ Z 0 ≠ 0 ∧
      (∀ n, zbar n ∈ Phi 0) ∧ ∑ n, zbar n = Z 0 ∧ LinearIndependent ℝ zbar ∧
      Function.Injective (fderiv ℝ Z 0) ∧ ¬ Solvable Z zbar :=
  counterexample (m := 300) (by norm_num)

/-! ## Non-vacuity: `Solvable` holds for suitable data at the same `Φ` -/

/-- Constant demands `(1, 0)` and `(0, 1)` with concave quadratic utilities. -/
example : Solvable (fun θ => lift θ ![1, 1]) ![lift 0 ![1, 0], lift 0 ![0, 1]] := by
  set b : Fin 2 → R2 := ![![1, 0], ![0, 1]] with hb
  have hbar : ∀ n : Fin 2, (![lift 0 ![1, 0], lift 0 ![0, 1]] : Fin 2 → R4) n = lift 0 (b n) := by
    intro n; fin_cases n <;> rfl
  have han : ∀ u : R2, ∀ θ : R4, AnalyticAt ℝ (fun θ => lift θ u) θ := by
    intro u θ
    have hθ : ∀ i : Fin 4, AnalyticAt ℝ (fun θ : R4 => θ i) θ := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt θ
    refine AnalyticAt.pi fun i => ?_
    fin_cases i
    exacts [analyticAt_const, analyticAt_const,
      ((hθ 0).mul analyticAt_const).add ((hθ 1).mul analyticAt_const),
      ((hθ 2).mul analyticAt_const).add ((hθ 3).mul analyticAt_const)]
  refine ⟨fun _ => Set.univ, fun n z => -((z 0 - b n 0) ^ 2 + (z 1 - b n 1) ^ 2),
    fun n θ => lift θ (b n), Set.univ, univ_mem, fun n => ?_, fun θ _ => ⟨fun n => ?_, ?_⟩⟩
  · refine ⟨univ_mem, convex_univ, ?_, ?_, fun θ _ => han _ θ, ?_⟩
    · refine (ConvexOn.add ?_ ?_).neg
      · exact (Even.convexOn_pow (n := 2) even_two).comp_affineMap
          ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).toAffineMap
            - AffineMap.const ℝ R4 (b n 0))
      · exact (Even.convexOn_pow (n := 2) even_two).comp_affineMap
          ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).toAffineMap
            - AffineMap.const ℝ R4 (b n 1))
    · intro z _
      have hp : ∀ i : Fin 4, AnalyticAt ℝ (fun z : R4 => z i) z := fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt z
      exact ((((hp 0).sub analyticAt_const).pow 2).add
        (((hp 1).sub analyticAt_const).pow 2)).neg
    · exact (hbar n).symm
  · have h0 : lift θ (b n) 0 = b n 0 := rfl
    have h1 : lift θ (b n) 1 = b n 1 := rfl
    refine ⟨trivial, lift_mem _ _, fun y _ => ?_, fun y hy hle => ?_⟩
    · simp only [Set.mem_setOf_eq, h0, h1, sub_self]
      nlinarith [sq_nonneg (y 0 - b n 0), sq_nonneg (y 1 - b n 1)]
    · simp only [h0, h1, sub_self] at hle
      have e0 : (y 0 - b n 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y 0 - b n 0), sq_nonneg (y 1 - b n 1)]
      have e1 : (y 1 - b n 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (y 0 - b n 0), sq_nonneg (y 1 - b n 1)]
      rw [sq_eq_zero_iff, sub_eq_zero] at e0 e1
      rw [eq_lift hy.2]
      congr 1
      funext i; fin_cases i <;> simp [fstTwo, e0, e1]
  · rw [Fin.sum_univ_two]
    funext i; fin_cases i <;> simp [lift, hb]

end ChiapporiEkelandIncomplete

#print axioms ChiapporiEkelandIncomplete.theorem_1_false
