/-
Disproof of Conjecture I of Daley, Kreinin and Trengove (1992), eq. (10.9a):
for GI/GI/1 queues with given means and variances,
  sup E W  =  sup_{arrival laws, constant service} E W  +  σ_s² / (2 (E U - E V)).
-/
import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace DKT

/-! ## Statement -/

/-- Law of a nonnegative random variable with mean `m` and variance `s`. -/
structure IsLaw (μ : Measure ℝ) (m s : ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  nonneg : ∀ᵐ x ∂μ, 0 ≤ x
  memLp : MemLp id 2 μ
  mean : ∫ x, x ∂μ = m
  var : variance id μ = s

/-- Partial sum `S_n`. -/
def walk (ω : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, ω i

/-- Law of `V - U` for independent `U ~ F` (interarrival) and `V ~ G` (service). -/
def incr (F G : Measure ℝ) : Measure ℝ := (G.prod F).map (fun p => p.1 - p.2)

instance (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    IsProbabilityMeasure (incr F G) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Stationary mean waiting time `E sup_{n ≥ 0} S_n` of the GI/GI/1 queue (Loynes). -/
def meanWait (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ n, ENNReal.ofReal (walk ω n) ∂(Measure.infinitePi fun _ : ℕ => incr F G)

/-- Supremum over arrival laws with constant service time `b`. -/
def supDet (a va b : ℝ) : ℝ≥0∞ :=
  ⨆ (F : Measure ℝ) (h : IsLaw F a va), have := h.prob; meanWait F (Measure.dirac b)

/-- Supremum over all arrival and service laws with the given means and variances. -/
def supAll (a va b vb : ℝ) : ℝ≥0∞ :=
  ⨆ (F : Measure ℝ) (G : Measure ℝ) (h : IsLaw F a va) (k : IsLaw G b vb),
    have := h.prob; have := k.prob; meanWait F G

/-- Conjecture I, (10.9a): `a, va` interarrival mean and variance, `b, vb` service. -/
def ConjectureI : Prop :=
  ∀ a va b vb : ℝ, 0 < b → b < a → 0 ≤ va → 0 ≤ vb →
    supAll a va b vb = supDet a va b + ENNReal.ofReal (vb / (2 * (a - b)))

/-! ## Maxima of the walk and Spitzer's identity -/

def shift (ω : ℕ → ℝ) : ℕ → ℝ := fun i => ω (i + 1)

/-- `max_{k ≤ n} S_k`, by the Lindley recursion. -/
def M : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, ω => max 0 (ω 0 + M n (shift ω))

lemma walk_succ' (ω : ℕ → ℝ) (k : ℕ) : walk ω (k + 1) = ω 0 + walk (shift ω) k := by
  simp only [walk, shift, sum_range_succ']; ring

lemma M_nonneg (n : ℕ) (ω) : 0 ≤ M n ω := by
  cases n
  · simp [M]
  · exact le_max_left _ _

lemma walk_le_M : ∀ (n : ℕ) (ω) (k : ℕ), k ≤ n → walk ω k ≤ M n ω := by
  intro n
  induction n with
  | zero => intro ω k hk; simp [Nat.le_zero.1 hk, walk, M]
  | succ n ih =>
    intro ω k hk
    cases k with
    | zero => simpa [walk] using M_nonneg (n + 1) ω
    | succ k =>
      rw [walk_succ']
      exact le_trans (by have := ih (shift ω) k (by omega); linarith) (le_max_right _ _)

lemma M_attained : ∀ (n : ℕ) (ω), ∃ k ≤ n, M n ω = walk ω k := by
  intro n
  induction n with
  | zero => intro ω; exact ⟨0, le_rfl, by simp [M, walk]⟩
  | succ n ih =>
    intro ω
    obtain ⟨k, hk, e⟩ := ih (shift ω)
    rcases le_total (ω 0 + M n (shift ω)) 0 with h | h
    · exact ⟨0, by omega, by simp [M, walk, max_eq_left h]⟩
    · exact ⟨k + 1, by omega, by rw [walk_succ', ← e]; exact max_eq_right h⟩

lemma M_mono (ω) : Monotone fun n => M n ω := by
  intro m n h
  obtain ⟨k, hk, e⟩ := M_attained m ω
  simp only [e]
  exact walk_le_M n ω k (hk.trans h)

lemma iSup_walk (ω) : ⨆ n, ENNReal.ofReal (walk ω n) = ⨆ n, ENNReal.ofReal (M n ω) := by
  apply le_antisymm
  · exact iSup_mono fun n => ENNReal.ofReal_le_ofReal (walk_le_M n ω n le_rfl)
  · refine iSup_le fun n => ?_
    obtain ⟨k, _, e⟩ := M_attained n ω
    rw [e]; exact le_iSup (fun n => ENNReal.ofReal (walk ω n)) k

lemma M_congr : ∀ (n : ℕ) (ω ω' : ℕ → ℝ), (∀ i < n, ω i = ω' i) → M n ω = M n ω' := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro ω ω' h
    simp only [M]
    rw [h 0 (by omega), ih (shift ω) (shift ω') (fun i hi => h (i + 1) (by omega))]

@[fun_prop]
lemma measurable_walk (n : ℕ) : Measurable fun ω => walk ω n := by
  unfold walk; fun_prop

@[fun_prop]
lemma measurable_M (n : ℕ) : Measurable (M n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have : Measurable shift := Measurable.of_eval fun i => measurable_pi_apply _
    exact measurable_const.max ((measurable_pi_apply 0).add (ih.comp this))

/-- n-fold convolution of `μ`. -/
def cpow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => cpow μ n ∗ μ

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (cpow μ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure (cpow μ n ∗ μ))

section Walk
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

local notation "Pw" => Measure.infinitePi (fun _ : ℕ => ν)

lemma mp_eval (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ => ω i) Pw ν :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i

lemma indep_eval : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) Pw :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x) (fun _ => measurable_id)

lemma law_walk (n : ℕ) : (Pw).map (fun ω => walk ω n) = cpow ν n := by
  induction n with
  | zero => simp [walk, cpow]
  | succ n ih =>
    have h : IndepFun (fun ω : ℕ → ℝ => walk ω n) (fun ω => ω n) Pw := by
      have := (indep_eval ν).indepFun_finsetSum_of_notMem (fun i => measurable_pi_apply i)
        (s := range n) (i := n) (by simp)
      have e : (fun ω : ℕ → ℝ => walk ω n) = ∑ i ∈ range n, fun ω : ℕ → ℝ => ω i := by
        funext ω; simp [walk]
      rw [e]; exact this
    have e : (fun ω : ℕ → ℝ => walk ω (n + 1)) = (fun ω => walk ω n) + fun ω => ω n := by
      funext ω; simp [walk, sum_range_succ]
    rw [e, h.map_add_eq_map_conv_map (measurable_walk n) (measurable_pi_apply n), ih,
      (mp_eval ν n).map_eq]
    rfl

lemma integral_walk (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, f (walk ω n) ∂Pw = ∫ s, f s ∂(cpow ν n) := by
  rw [← law_walk ν n, integral_map (measurable_walk n).aemeasurable hf.aestronglyMeasurable]

lemma mp_perm (σ : Equiv.Perm ℕ) : MeasurePreserving (fun (ω : ℕ → ℝ) i => ω (σ i)) Pw Pw := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => ℝ) (fun _ : ℕ => ν) σ.symm
  have e : (fun (ω : ℕ → ℝ) i => ω (σ i))
      = MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) σ.symm := by
    funext ω i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℝ) σ.symm ω (σ i)
    simpa using this.symm
  rw [e]; exact h

lemma integral_perm (σ : Equiv.Perm ℕ) (f : (ℕ → ℝ) → ℝ) (hf : Measurable f) :
    ∫ ω, f (fun i => ω (σ i)) ∂Pw = ∫ ω, f ω ∂Pw := by
  have h := mp_perm ν σ
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

variable (hν : Integrable (fun x : ℝ => x) ν)
include hν

lemma int_eval (i : ℕ) : Integrable (fun ω : ℕ → ℝ => ω i) Pw :=
  (mp_eval ν i).integrable_comp_of_integrable hν

lemma int_walk (n : ℕ) : Integrable (fun ω => walk ω n) Pw :=
  integrable_finsetSum _ fun i _ => int_eval ν hν i

lemma int_M (n : ℕ) : Integrable (M n) Pw := by
  refine Integrable.mono' (g := fun ω => ∑ i ∈ range n, |ω i|)
    (integrable_finsetSum _ fun i _ => (int_eval ν hν i).abs)
    (measurable_M n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨k, hk, e⟩ := M_attained n ω
  rw [Real.norm_of_nonneg (M_nonneg n ω), e]
  exact (sum_le_sum fun i _ => le_abs_self _).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => abs_nonneg _)

lemma spitzer_step (m : ℕ) :
    ∫ ω, M (m + 1) ω ∂Pw
      = ∫ ω, M m ω ∂Pw + (∫ s, max s 0 ∂(cpow ν (m + 1))) / (m + 1) := by
  set E : Set (ℕ → ℝ) := {ω | 0 < walk ω (m + 1)} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (measurable_walk _)
  -- cyclic shift of the first `m+1` coordinates
  set σ : Equiv.Perm ℕ := (finRotate (m + 1)).extendDomain Fin.equivSubtype with hσ
  have hσ1 : ∀ i < m, σ i = i + 1 := by
    intro i hi
    have h := Equiv.Perm.extendDomain_apply_subtype (finRotate (m + 1)) Fin.equivSubtype
      (b := i) (show i < m + 1 by omega)
    rw [hσ, h]
    have : (Fin.equivSubtype.symm ⟨i, show i < m + 1 by omega⟩ : Fin (m + 1))
        = ⟨i, by omega⟩ := rfl
    rw [this, finRotate_of_lt hi]
    rfl
  have hσs : {a | σ a ≠ a} ⊆ ↑(range (m + 1)) := by
    intro a ha
    by_contra h
    exact ha (Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simpa using h))
  have hinv : ∀ (τ : Equiv.Perm ℕ), {a | τ a ≠ a} ⊆ ↑(range (m + 1)) → ∀ ω : ℕ → ℝ,
      walk (fun i => ω (τ i)) (m + 1) = walk ω (m + 1) :=
    fun τ h ω => Equiv.Perm.sum_comp τ (range (m + 1)) ω h
  -- the two symmetries
  have h1 : ∫ ω, E.indicator (fun ω => M m (shift ω)) ω ∂Pw
      = ∫ ω, E.indicator (M m) ω ∂Pw := by
    rw [← integral_perm ν σ (E.indicator (M m)) ((measurable_M m).indicator hEm)]
    congr 1; funext ω
    have hm : M m (fun i => ω (σ i)) = M m (shift ω) :=
      M_congr m _ _ fun i hi => by simp [shift, hσ1 i hi]
    simp only [Set.indicator, hE, Set.mem_setOf_eq, hinv σ hσs, hm]
  have h2 : ∀ j ∈ range (m + 1), ∫ ω, E.indicator (fun ω => ω j) ω ∂Pw
      = ∫ ω, E.indicator (fun ω => ω 0) ω ∂Pw := by
    intro j hj
    set τ := Equiv.swap 0 j
    have hτ : {a | τ a ≠ a} ⊆ ↑(range (m + 1)) := by
      intro a ha
      rcases eq_or_ne a 0 with rfl | h0
      · simp
      rcases eq_or_ne a j with rfl | hj'
      · exact hj
      exact absurd (Equiv.swap_apply_of_ne_of_ne h0 hj') ha
    rw [← integral_perm ν τ (E.indicator fun ω => ω 0) ((measurable_pi_apply 0).indicator hEm)]
    congr 1; funext ω
    have : ω (τ 0) = ω j := by simp [τ]
    simp only [Set.indicator, hE, Set.mem_setOf_eq, hinv τ hτ, this]
  have h3 : (m + 1 : ℝ) * ∫ ω, E.indicator (fun ω => ω 0) ω ∂Pw
      = ∫ s, max s 0 ∂(cpow ν (m + 1)) := by
    rw [← integral_walk ν (m + 1) (fun s => max s 0) (by fun_prop)]
    have : ∑ j ∈ range (m + 1), ∫ ω, E.indicator (fun ω => ω j) ω ∂Pw
        = (m + 1 : ℝ) * ∫ ω, E.indicator (fun ω => ω 0) ω ∂Pw := by
      rw [sum_congr rfl h2]; simp
    rw [← this, ← integral_finsetSum _ fun j _ => (int_eval ν hν j).indicator hEm]
    congr 1; funext ω
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h]
      exact (max_eq_left (le_of_lt h)).symm
    · simp only [Set.indicator_of_notMem h, sum_const_zero]
      exact (max_eq_right (not_lt.1 h)).symm
  -- pointwise decomposition
  have hpt : ∀ ω, M (m + 1) ω = (M m ω - E.indicator (M m) ω)
      + (E.indicator (fun ω => ω 0) ω + E.indicator (fun ω => M m (shift ω)) ω) := by
    intro ω
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h, sub_self, zero_add]
      have h' : 0 < walk ω (m + 1) := h
      have hle : walk ω (m + 1) ≤ ω 0 + M m (shift ω) := by
        rw [walk_succ']; have := walk_le_M m (shift ω) m le_rfl; linarith
      exact max_eq_right (by linarith)
    · simp only [Set.indicator_of_notMem h, sub_zero, add_zero]
      have h' : walk ω (m + 1) ≤ 0 := not_lt.1 h
      refine le_antisymm ?_ (M_mono ω (Nat.le_succ m))
      obtain ⟨k, hk, e⟩ := M_attained (m + 1) ω
      rcases Nat.of_le_succ hk with hk' | hk'
      · rw [e]; exact walk_le_M m ω k hk'
      · rw [e, hk']; exact h'.trans (M_nonneg _ _)
  have i1 : Integrable (fun ω => E.indicator (M m) ω) Pw := (int_M ν hν m).indicator hEm
  have i2 : Integrable (fun ω => E.indicator (fun ω => ω 0) ω) Pw := (int_eval ν hν 0).indicator hEm
  have i3 : Integrable (fun ω => E.indicator (fun ω => M m (shift ω)) ω) Pw := by
    have : Integrable (fun ω => M m (shift ω)) Pw := by
      have h := (mp_perm ν σ).integrable_comp_of_integrable (int_M ν hν m)
      refine h.congr (ae_of_all _ fun ω => ?_)
      exact M_congr m _ _ fun i hi => by simp [shift, hσ1 i hi]
    exact this.indicator hEm
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add (show Integrable (fun ω => M m ω - E.indicator (M m) ω) Pw from (int_M ν hν m).sub i1) (show Integrable (fun ω => E.indicator (fun ω => ω 0) ω
      + E.indicator (fun ω => M m (shift ω)) ω) Pw from i2.add i3),
    integral_sub (int_M ν hν m) i1, integral_add i2 i3, h1, ← h3]
  field_simp
  ring

end Walk

/-- `∑_{n=1}^N E S_n^+ / n`. -/
def H (ν : Measure ℝ) (N : ℕ) : ℝ := ∑ m ∈ range N, (∫ s, max s 0 ∂(cpow ν (m + 1))) / (m + 1)

section Walk
variable (ν : Measure ℝ) [IsProbabilityMeasure ν]
local notation "Pw" => Measure.infinitePi (fun _ : ℕ => ν)
variable (hν : Integrable (fun x : ℝ => x) ν)
include hν

lemma spitzer (N : ℕ) : ∫ ω, M N ω ∂Pw = H ν N := by
  induction N with
  | zero => simp [M, H]
  | succ N ih => rw [spitzer_step ν hν, ih]; simp [H, sum_range_succ]

lemma lintegral_iSup_walk :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (walk ω n) ∂Pw = ⨆ N, ENNReal.ofReal (H ν N) := by
  simp_rw [iSup_walk]
  rw [lintegral_iSup (fun n => (measurable_M n).ennreal_ofReal)
    (fun a b h ω => ENNReal.ofReal_le_ofReal (M_mono ω h))]
  congr 1; funext N
  rw [← spitzer ν hν N, ofReal_integral_eq_lintegral_ofReal (int_M ν hν N)
    (ae_of_all _ (M_nonneg N))]

end Walk

/-! ## Algebra of convolution powers -/

lemma cpow_conv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    cpow (μ ∗ ν) n = cpow μ n ∗ cpow ν n := by
  induction n with
  | zero => simp [cpow]
  | succ n ih =>
    simp only [cpow, ih]
    rw [Measure.conv_assoc, Measure.conv_assoc]
    congr 1
    rw [← Measure.conv_assoc, Measure.conv_comm (cpow ν n) μ, Measure.conv_assoc]

lemma cpow_map (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ →+ ℝ) (hf : Measurable f) (n : ℕ) :
    cpow (μ.map f) n = (cpow μ n).map f := by
  induction n with
  | zero => simp [cpow, Measure.map_dirac' hf]
  | succ n ih => simp only [cpow, ih]; rw [Measure.map_conv_addMonoidHom f hf]

lemma cpow_dirac (c : ℝ) (n : ℕ) : cpow (Measure.dirac c) n = Measure.dirac (n * c) := by
  induction n with
  | zero => simp [cpow]
  | succ n ih =>
    simp only [cpow, ih, Measure.dirac_conv_dirac]
    congr 1; push_cast; ring

lemma finsetSum_conv (s : Finset ℕ) (f : ℕ → Measure ℝ) (hf : ∀ i, IsFiniteMeasure (f i))
    (ν : Measure ℝ) [IsFiniteMeasure ν] : (∑ i ∈ s, f i) ∗ ν = ∑ i ∈ s, f i ∗ ν := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have : IsFiniteMeasure (∑ i ∈ s, f i) := ⟨by
      rw [Measure.finsetSum_apply]; exact ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _⟩
    rw [sum_insert ha, sum_insert ha, Measure.add_conv, ih]

/-- Binomial expansion of the convolution powers of a mixture. -/
lemma cpow_mix (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) (n : ℕ) :
    cpow (a • A + b • B) n = ∑ K ∈ range (n + 1),
      n.choose K • ((a ^ (n - K) * b ^ K) • (cpow A (n - K) ∗ cpow B K)) := by
  have : IsFiniteMeasure (a • A) := A.smul_finite ha
  have : IsFiniteMeasure (b • B) := B.smul_finite hb
  induction n with
  | zero => simp [cpow]
  | succ n ih =>
    rw [sum_choose_succ_nsmul
      (fun K j => (a ^ j * b ^ K) • (cpow A j ∗ cpow B K)) n]
    simp only [cpow]
    have hfin : ∀ K, IsFiniteMeasure
        (n.choose K • ((a ^ (n - K) * b ^ K) • (cpow A (n - K) ∗ cpow B K))) := by
      intro K
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
      exact Measure.smul_finite _ (ENNReal.mul_ne_top (by simp)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ha) (ENNReal.pow_ne_top hb)))
    have : IsFiniteMeasure (a • A + b • B) := inferInstance
    rw [ih, finsetSum_conv _ _ hfin,
      ← sum_add_distrib]
    refine sum_congr rfl fun K hK => ?_
    have hK' : K ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hK)
    have e : n + 1 - K = (n - K) + 1 := by omega
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, smul_smul, smul_smul, e]
    have hc : ((n.choose K : ℝ≥0∞) * (a ^ (n - K) * b ^ K)) ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.pow_ne_top ha)
        (ENNReal.pow_ne_top hb))
    have : IsFiniteMeasure (((n.choose K : ℝ≥0∞) * (a ^ (n - K) * b ^ K))
        • (cpow A (n - K) ∗ cpow B K)) := Measure.smul_finite _ hc
    rw [Measure.conv_add, Measure.conv_smul_right, Measure.conv_smul_right,
      Measure.conv_smul_left, Measure.conv_smul_left, smul_smul, smul_smul]
    congr 1
    · congr 1
      · rw [pow_succ]; ring
      · change (cpow A (n - K) ∗ cpow B K) ∗ A = (cpow A (n - K) ∗ A) ∗ cpow B K
        rw [Measure.conv_assoc, Measure.conv_comm (cpow B K) A, ← Measure.conv_assoc]
    · congr 1
      · rw [pow_succ]; ring
      · change (cpow A (n - K) ∗ cpow B K) ∗ B = cpow A (n - K) ∗ (cpow B K ∗ B)
        rw [Measure.conv_assoc]

lemma ae_conv_of (μ ν : Measure ℝ) [SFinite ν] (p : ℝ → Prop) (hp : MeasurableSet {x | p x})
    (q r : ℝ → Prop) (hq : ∀ᵐ x ∂μ, q x) (hr : ∀ᵐ y ∂ν, r y) (h : ∀ x y, q x → r y → p (x + y))
    [SFinite μ] : ∀ᵐ s ∂(μ ∗ ν), p s := by
  unfold Measure.conv
  rw [ae_map_iff (by fun_prop) hp]
  have h1 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν) |>.ae hq
  have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν) |>.ae hr
  filter_upwards [h1, h2] with z a b using h _ _ a b

lemma cpow_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) (h : ∀ᵐ x ∂μ, c ≤ x) (n : ℕ) :
    ∀ᵐ s ∂(cpow μ n), n * c ≤ s := by
  induction n with
  | zero => simp [cpow, ae_dirac_iff (measurableSet_le measurable_const measurable_id)]
  | succ n ih =>
    refine ae_conv_of _ _ (fun s => ((n + 1 : ℕ) : ℝ) * c ≤ s)
      (measurableSet_le measurable_const measurable_id) _ _ ih h fun x y hx hy => ?_
    push_cast; linarith

/-! ## The payoff `(c - s)^+` -/

/-- Equal to `(c - s)^+` for `s ≥ 0`, and bounded everywhere. -/
def g (c s : ℝ) : ℝ := max (c - max s 0) 0

lemma g_nonneg (c s) : 0 ≤ g c s := le_max_right _ _
lemma g_le (c s) (hc : 0 ≤ c) : g c s ≤ c :=
  max_le (by have := le_max_right s 0; linarith) hc
@[fun_prop] lemma measurable_g (c : ℝ) : Measurable (g c) := by unfold g; fun_prop

lemma int_g (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) : Integrable (g c) μ := by
  refine Integrable.of_bound (measurable_g c).aestronglyMeasurable |c| (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (g_nonneg _ _)]
  exact max_le (by have := le_max_right s 0; have := le_abs_self c; linarith) (abs_nonneg _)

/-- Expansion of `∫ g` over the convolution powers of a mixture. -/
lemma int_g_mix (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (α γ c : ℝ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ s, g c s ∂(cpow (ENNReal.ofReal α • A + ENNReal.ofReal γ • B) n)
      = ∑ K ∈ range (n + 1), (n.choose K : ℝ) * (α ^ (n - K) * γ ^ K)
          * ∫ s, g c s ∂(cpow A (n - K) ∗ cpow B K) := by
  rw [cpow_mix A B _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun K _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hα,
      ENNReal.toReal_ofReal hγ, smul_eq_mul]
  · intro K _
    exact (int_g _ c).smul_measure (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))

/-! ## The two queues in terms of `g` -/

lemma int_id_of (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MemLp id 2 μ) :
    Integrable (fun x : ℝ => x) μ := h.integrable one_le_two

lemma incr_eq_conv (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    incr F G = G ∗ F.map (fun x => -x) := by
  unfold incr Measure.conv
  have h : G.prod (F.map fun x => -x) = (G.prod F).map (Prod.map id fun x => -x) := by
    have := Measure.map_prod_map G F (f := id) (g := fun x : ℝ => -x) measurable_id measurable_neg
    rwa [Measure.map_id] at this
  rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

lemma int_incr (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x : ℝ => x) F) (hG : Integrable (fun x : ℝ => x) G) :
    Integrable (fun x : ℝ => x) (incr F G) := by
  unfold incr
  refine (integrable_map_measure (g := fun x : ℝ => x) aestronglyMeasurable_id (by fun_prop)).2 ?_
  exact (hG.comp_fst F).sub (hF.comp_snd G)

lemma cpow_incr (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] (n : ℕ) :
    cpow (incr F G) n = cpow G n ∗ (cpow F n).map (fun x => -x) := by
  have : IsProbabilityMeasure (F.map fun x : ℝ => -x) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have e := cpow_map F (-AddMonoidHom.id ℝ) (show Measurable fun x : ℝ => -x from measurable_neg) n
  rw [incr_eq_conv, cpow_conv]
  exact congrArg _ e

lemma H_det (F : Measure ℝ) [IsProbabilityMeasure F] (hF : ∀ᵐ x ∂F, 0 ≤ x) (ρ : ℝ) (N : ℕ) :
    H (incr F (Measure.dirac ρ)) N
      = ∑ m ∈ range N, (∫ s, g ((m + 1 : ℕ) * ρ) s ∂(cpow F (m + 1))) / (m + 1) := by
  refine sum_congr rfl fun m _ => ?_
  congr 1
  have : IsProbabilityMeasure ((cpow F (m + 1)).map fun x : ℝ => -x) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [cpow_incr, cpow_dirac, Measure.dirac_conv,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [cpow_ge F 0 hF (m + 1)] with s hs
  rw [mul_zero] at hs
  simp [g, max_eq_left hs, sub_eq_add_neg]

/-! ## The extremal-candidate laws -/

/-- Two-point law `x` w.p. `a`, `y` w.p. `b`. -/
def two (a b x y : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y

lemma two_prob (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    IsProbabilityMeasure (two a b x y) := by
  constructor
  simp [two, ← ENNReal.ofReal_add ha hb, h]

lemma integral_two (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ s, f s ∂(two a b x y) = a * f x + b * f y := by
  have i : ∀ (c z : ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac z) := fun c z =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [two, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    smul_eq_mul, smul_eq_mul]

lemma two_memLp (a b x y : ℝ) : MemLp id 2 (two a b x y) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  have i : ∀ (c z : ℝ), Integrable (fun x : ℝ => id x ^ 2) (ENNReal.ofReal c • Measure.dirac z) :=
    fun c z => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact (i _ _).add_measure (i _ _)

lemma two_law (a b x y m s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hm : a * x + b * y = m) (hs : a * (x - m) ^ 2 + b * (y - m) ^ 2 = s) :
    IsLaw (two a b x y) m s := by
  have := two_prob a b x y ha hb h
  have hm' : ∫ z, z ∂(two a b x y) = m := by
    rw [integral_two a b x y ha hb (fun z => z) measurable_id]; exact hm
  refine ⟨this, ?_, two_memLp .., hm', ?_⟩
  · unfold two
    rw [ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;>
      rw [ae_dirac_iff (show MeasurableSet {z : ℝ | 0 ≤ z} from measurableSet_Ici)] <;> assumption
  · rw [variance_eq_integral aemeasurable_id]
    simp only [id, hm']
    rw [integral_two a b x y ha hb (fun z => (z - m) ^ 2) (by fun_prop)]; exact hs

lemma cpow_two (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ s, f s ∂(cpow (two a b x y) n)
      = ∑ K ∈ range (n + 1), (n.choose K : ℝ) * (a ^ (n - K) * b ^ K)
          * f ((n - K : ℕ) * x + K * y) := by
  unfold two
  rw [cpow_mix _ _ _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, cpow_dirac, Measure.dirac_conv_dirac]
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun K _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb, integral_dirac, smul_eq_mul]
  · intro K _
    exact (integrable_dirac (by simp)).smul_measure (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))

/-! ## Elementary inequalities -/

lemma exp_le_quad (t : ℝ) (ht : t ≤ 1) : Real.exp t ≤ 1 + t + t ^ 2 := by
  rcases le_or_gt (-1) t with h | h
  · have := Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨h, ht⟩)
    have := (abs_le.1 this).2
    linarith
  · have : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

lemma tail_ineq (s c : ℝ) (hc : 0 < c) :
    max (s - c) 0 ≤ (Real.exp (s / 2) - 1 - s / 2) / ((Real.exp (c / 2) - 1) / 2) := by
  have hd : 0 < (Real.exp (c / 2) - 1) / 2 := by
    have := Real.one_lt_exp_iff.2 (show 0 < c / 2 by linarith); linarith
  rw [le_div_iff₀ hd]
  have h0 : 0 ≤ Real.exp (s / 2) - 1 - s / 2 := by
    have := Real.add_one_le_exp (s / 2); linarith
  rcases le_total s c with h | h
  · rw [max_eq_right (by linarith), zero_mul]; exact h0
  · rw [max_eq_left (by linarith)]
    have e : Real.exp (s / 2) = Real.exp (c / 2) * Real.exp ((s - c) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((s - c) / 2))
      (Real.exp_pos (c / 2)).le
    have h2 := Real.add_one_le_exp (c / 2)
    nlinarith

lemma pow_sub_pow_le' (x y : ℝ) (hy : 0 ≤ y) (h : y ≤ x) (n : ℕ) :
    x ^ n - y ^ n ≤ n * x ^ (n - 1) * (x - y) := by
  have hx : 0 ≤ x := hy.trans h
  rw [← geom_sum₂_mul x y n]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  calc ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i) ≤ ∑ i ∈ range n, x ^ (n - 1) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.1 hi
        calc x ^ i * y ^ (n - 1 - i) ≤ x ^ i * x ^ (n - 1 - i) := by
              gcongr
          _ = x ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    _ = n * x ^ (n - 1) := by simp

/-- `α^j (1-α)^K` increases in `α ≤ 1/2` when `j ≥ 4K`. -/
lemma mono_weight (α q : ℝ) (hα : 0 ≤ α) (h : α ≤ q) (hq : q ≤ 1 / 2) (j K : ℕ) (hj : 4 * K ≤ j) :
    α ^ j * (1 - α) ^ K ≤ q ^ j * (1 - q) ^ K := by
  have h4 : α ^ 4 * (1 - α) ≤ q ^ 4 * (1 - q) := by
    have a1 : α ^ 4 ≤ q ^ 4 := by gcongr
    have a2 : α ^ 4 * (q - α) ≤ α * (q ^ 4 - α ^ 4) := by
      have : α ^ 3 * (q - α) ≤ q ^ 4 - α ^ 4 := by
        have : α ^ 3 ≤ q ^ 3 := by gcongr
        have : α ^ 3 * q ≤ q ^ 4 := by
          have := mul_le_mul_of_nonneg_right this (hα.trans h)
          linarith [show q ^ 3 * q = q ^ 4 by ring]
        nlinarith
      have := mul_le_mul_of_nonneg_left this hα
      nlinarith
    have a3 : (q + α) * (q ^ 4 - α ^ 4) ≤ 1 * (q ^ 4 - α ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : ∀ x : ℝ, x ^ (4 * K + i) * (1 - x) ^ K = (x ^ 4 * (1 - x)) ^ K * x ^ i := by
    intro x; rw [pow_add, pow_mul, mul_pow]; ring
  rw [e, e]
  have : 0 ≤ α ^ 4 * (1 - α) := mul_nonneg (pow_nonneg hα 4) (by linarith)
  exact mul_le_mul (pow_le_pow_left₀ this h4 K) (pow_le_pow_left₀ hα h i) (pow_nonneg hα i)
    (pow_nonneg (this.trans h4) K)

lemma sum_geom_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    ∑ k ∈ range N, x ^ k ≤ 1 / (1 - x) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 i

lemma sum_coe_geom_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ) * x ^ k ≤ x / (1 - x) ^ 2 := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hn
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 i)

/-- Pairs `(n, K)` with `1 ≤ K` and `4K < n`. -/
def nearK (n : ℕ) : Finset ℕ := (range (n + 1)).filter fun K => 1 ≤ K ∧ 4 * K < n

lemma sum_choose_le (n : ℕ) (s : Finset ℕ) (hs : s ⊆ range (n + 1)) :
    ∑ K ∈ s, (n.choose K : ℝ) ≤ 2 ^ n := by
  calc ∑ K ∈ s, (n.choose K : ℝ) ≤ ∑ K ∈ range (n + 1), (n.choose K : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.cast_nonneg _
    _ = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n

/-- All pairs with `n ≥ 6` together are of order `t^5`. -/
lemma near_tail (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 10 ^ 6) (N : ℕ) :
    ∑ m ∈ range N, ∑ K ∈ nearK (m + 6), ((m + 6).choose K : ℝ) * (m + 6 : ℕ) * t ^ (m + 6 - K)
      ≤ 500 * t ^ 5 := by
  set r := Real.sqrt t with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = t := Real.sq_sqrt h0
  have hr1 : r ≤ 1 / 1000 := by
    rw [hr, Real.sqrt_le_left (by norm_num)]; exact h1.trans (by norm_num)
  have key : ∀ m, ∑ K ∈ nearK (m + 6), ((m + 6).choose K : ℝ) * (m + 6 : ℕ) * t ^ (m + 6 - K)
      ≤ 64 * t ^ 5 * ((m : ℝ) * (2 * r) ^ m + 6 * (2 * r) ^ m) := by
    intro m
    have hb : ∀ K ∈ nearK (m + 6), ((m + 6).choose K : ℝ) * (m + 6 : ℕ) * t ^ (m + 6 - K)
        ≤ ((m + 6).choose K : ℝ) * ((m + 6 : ℕ) * (t ^ 5 * r ^ m)) := by
      intro K hK
      simp only [nearK, mem_filter, mem_range] at hK
      rw [mul_assoc]
      gcongr
      have e : t ^ (m + 6 - K) = r ^ (2 * (m + 6 - K)) := by rw [pow_mul, hr2]
      have e' : t ^ 5 * r ^ m = r ^ (10 + m) := by rw [← hr2, ← pow_mul, ← pow_add]
      rw [e, e']
      exact pow_le_pow_of_le_one hr0 (hr1.trans (by norm_num)) (by omega)
    refine (sum_le_sum hb).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (sum_choose_le (m + 6) _ (filter_subset _ _))
      (by positivity)).trans (le_of_eq ?_)
    rw [pow_add, mul_pow]; push_cast; ring
  refine (sum_le_sum fun m _ => key m).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have x0 : 0 ≤ 2 * r := by linarith
  have x1 : 2 * r < 1 := by linarith
  have a := sum_coe_geom_le _ x0 x1 N
  have b := sum_geom_le _ x0 x1 N
  have a' : 2 * r / (1 - 2 * r) ^ 2 ≤ 1 := by
    rw [div_le_one (by nlinarith)]; nlinarith
  have b' : 1 / (1 - 2 * r) ≤ 101 / 100 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have t5 : 0 ≤ t ^ 5 := pow_nonneg h0 5
  nlinarith

/-- Splitting of a sum over `n ≤ N` into `n ≤ 5` and `n ≥ 6`. -/
lemma near_split (f : ℕ → ℝ) (N : ℕ) (hN : 5 ≤ N) :
    ∑ m ∈ range N, f (m + 1)
      = f 1 + f 2 + f 3 + f 4 + f 5 + ∑ m ∈ range (N - 5), f (m + 6) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [sum_range_add, show 5 + k - 5 = k by omega]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  congr 1
  exact sum_congr rfl fun m _ => by congr 1; omega

lemma nearK_small : nearK 1 = ∅ ∧ nearK 2 = ∅ ∧ nearK 3 = ∅ ∧ nearK 4 = ∅ ∧ nearK 5 = {1} := by
  decide

lemma near_sum (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 10 ^ 6) (N : ℕ) (hN : 5 ≤ N) :
    ∑ m ∈ range N, ∑ K ∈ nearK (m + 1), ((m + 1).choose K : ℝ) * (m + 1 : ℕ) * t ^ (m + 1 - K)
      ≤ 25 * t ^ 4 + 500 * t ^ 5 := by
  rw [near_split (fun n => ∑ K ∈ nearK n, (n.choose K : ℝ) * (n : ℕ) * t ^ (n - K)) N hN]
  obtain ⟨e1, e2, e3, e4, e5⟩ := nearK_small
  simp only [e1, e2, e3, e4, e5, sum_empty, sum_singleton, zero_add]
  have := near_tail t h0 h1 (N - 5)
  norm_num [Nat.choose_one_right] at this ⊢
  linarith

lemma near_sum' (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 10 ^ 6) (N : ℕ) (hN : 5 ≤ N) :
    ∑ m ∈ range N, ∑ K ∈ nearK (m + 1),
        ((m + 1).choose K : ℝ) / (m + 1 : ℕ) * t ^ (m + 1 - K) * K
      ≤ t ^ 4 + 500 * t ^ 5 := by
  rw [near_split (fun n => ∑ K ∈ nearK n, (n.choose K : ℝ) / (n : ℕ) * t ^ (n - K) * K) N hN]
  obtain ⟨e1, e2, e3, e4, e5⟩ := nearK_small
  simp only [e1, e2, e3, e4, e5, sum_empty, sum_singleton, zero_add]
  have h := near_tail t h0 h1 (N - 5)
  have : ∑ m ∈ range (N - 5), ∑ K ∈ nearK (m + 6),
        ((m + 6).choose K : ℝ) / (m + 6 : ℕ) * t ^ (m + 6 - K) * K
      ≤ ∑ m ∈ range (N - 5), ∑ K ∈ nearK (m + 6),
        ((m + 6).choose K : ℝ) * (m + 6 : ℕ) * t ^ (m + 6 - K) := by
    refine sum_le_sum fun m _ => sum_le_sum fun K hK => ?_
    simp only [nearK, mem_filter, mem_range] at hK
    have hn : (1 : ℝ) ≤ (m + 6 : ℕ) := by exact_mod_cast (show 1 ≤ m + 6 by omega)
    have hK' : (K : ℝ) ≤ (m + 6 : ℕ) := by exact_mod_cast (show K ≤ m + 6 by omega)
    have hc : (0 : ℝ) ≤ ((m + 6).choose K : ℝ) := Nat.cast_nonneg _
    have ht : (0 : ℝ) ≤ t ^ (m + 6 - K) := pow_nonneg h0 _
    calc ((m + 6).choose K : ℝ) / (m + 6 : ℕ) * t ^ (m + 6 - K) * K
        ≤ ((m + 6).choose K : ℝ) / (m + 6 : ℕ) * t ^ (m + 6 - K) * (m + 6 : ℕ) := by gcongr
      _ = ((m + 6).choose K : ℝ) * t ^ (m + 6 - K) := by field_simp
      _ ≤ ((m + 6).choose K : ℝ) * (m + 6 : ℕ) * t ^ (m + 6 - K) := by
          gcongr; exact le_mul_of_one_le_right hc hn
  have c : ((Nat.choose 5 1 : ℕ) : ℝ) = 5 := by norm_num [Nat.choose_one_right]
  rw [c]
  norm_num
  norm_num at this h
  linarith

/-! ## Bounds for sums of the long gaps -/

section Long
variable (B : Measure ℝ) [IsProbabilityMeasure B] (hB : MemLp id 2 B)
include hB

local notation "Q" => Measure.infinitePi (fun _ : ℕ => B)

lemma eval_memLp (i : ℕ) : MemLp (fun ω : ℕ → ℝ => ω i) 2 Q :=
  hB.comp_measurePreserving (mp_eval B i)

lemma walk_mean (K : ℕ) : ∫ ω, walk ω K ∂Q = K * ∫ x, x ∂B := by
  unfold walk
  rw [integral_finsetSum _ fun i _ => (eval_memLp B hB i).integrable one_le_two]
  have : ∀ i, ∫ ω, ω i ∂Q = ∫ x, x ∂B := fun i => by
    have h := integral_map (μ := Q) (φ := fun ω : ℕ → ℝ => ω i) (f := fun x : ℝ => x)
      (mp_eval B i).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [(mp_eval B i).map_eq] at h
    exact h.symm
  simp [this]

lemma walk_var (K : ℕ) : variance (fun ω => walk ω K) Q = K * variance id B := by
  have e : (fun ω : ℕ → ℝ => walk ω K) = ∑ i ∈ range K, fun ω : ℕ → ℝ => ω i := by
    funext ω; simp [walk]
  rw [e, IndepFun.variance_sum (fun i _ => eval_memLp B hB i)
    (fun i _ j _ h => (indep_eval B).indepFun h)]
  have : ∀ i, variance (fun ω : ℕ → ℝ => ω i) Q = variance id B := fun i => by
    conv_rhs => rw [← (mp_eval B i).map_eq]
    rw [variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable]
    rfl
  simp [this]

/-- `E (c - S_K)^+ ≤ (c - K b)^+ + √(K w) / 2`. -/
lemma long_sqrt (c : ℝ) (h0 : ∀ᵐ x ∂B, 0 ≤ x) (K : ℕ) :
    ∫ s, g c s ∂(cpow B K)
      ≤ max (c - K * ∫ x, x ∂B) 0 + Real.sqrt (K * variance id B) / 2 := by
  rw [← integral_walk B K (g c) (measurable_g c)]
  set μ := ∫ x, x ∂B with hμ
  set σ := Real.sqrt (K * variance id B) with hσ
  have hW : MemLp (fun ω => walk ω K) 2 Q := by
    have e : (fun ω : ℕ → ℝ => walk ω K) = fun ω => ∑ i ∈ range K, ω i := rfl
    rw [e]; exact memLp_finsetSum _ fun i _ => eval_memLp B hB i
  have hWi := hW.integrable one_le_two
  set Y := fun ω => walk ω K - K * μ with hY
  have hYL : MemLp Y 2 Q := hW.sub (memLp_const _)
  have hYi : Integrable Y Q := hYL.integrable one_le_two
  have hY0 : ∫ ω, Y ω ∂Q = 0 := by
    rw [hY, integral_sub hWi (integrable_const _), walk_mean B hB]; simp [hμ]
  have hY2 : ∫ ω, Y ω ^ 2 ∂Q = σ ^ 2 := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (variance_nonneg _ _)),
      ← walk_var B hB, variance_eq_integral hWi.aemeasurable, walk_mean B hB]
  have hsq : Integrable (fun ω => Y ω ^ 2) Q := hYL.integrable_sq
  have habs : ∫ ω, |Y ω| ∂Q ≤ σ := by
    have key : ∀ e : ℝ, 0 < e → ∫ ω, |Y ω| ∂Q ≤ (σ ^ 2 / (σ + e) + (σ + e)) / 2 := by
      intro e he
      have hd : 0 < σ + e := by have := Real.sqrt_nonneg (K * variance id B); linarith
      have : ∫ ω, |Y ω| ∂Q ≤ ∫ ω, (Y ω ^ 2 / (σ + e) + (σ + e)) / 2 ∂Q := by
        refine integral_mono hYi.abs (((hsq.div_const _).add (integrable_const _)).div_const _)
          fun ω => ?_
        have : 2 * |Y ω| - (σ + e) ≤ Y ω ^ 2 / (σ + e) := by
          rw [le_div_iff₀ hd]
          nlinarith [sq_nonneg (|Y ω| - (σ + e)), sq_abs (Y ω)]
        simp only; linarith
      rwa [integral_div, integral_add (hsq.div_const _) (integrable_const _), integral_div, hY2,
        integral_const, probReal_univ, one_smul] at this
    refine le_of_forall_pos_le_add fun e he => (key e he).trans ?_
    have hs : 0 ≤ σ := Real.sqrt_nonneg _
    have : σ ^ 2 / (σ + e) ≤ σ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hpos : ∀ᵐ ω ∂Q, 0 ≤ walk ω K := by
    have := cpow_ge B 0 h0 K
    rw [← law_walk B K] at this
    have := ae_of_ae_map (measurable_walk K).aemeasurable this
    simpa using this
  have hpt : ∀ᵐ ω ∂Q, g c (walk ω K) ≤ max (c - K * μ) 0 + (|Y ω| - Y ω) / 2 := by
    filter_upwards [hpos] with ω hω
    have e : (|Y ω| - Y ω) / 2 = max (-Y ω) 0 := by
      rcases le_total 0 (Y ω) with h | h
      · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
    rw [e, g, max_eq_left hω]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h1 := le_max_left (c - K * μ) 0
    have h2 := le_max_left (-Y ω) 0
    have : Y ω = walk ω K - K * μ := rfl
    linarith
  have hig : Integrable (fun ω => g c (walk ω K)) Q := by
    have := int_g (cpow B K) c
    rw [← law_walk B K] at this
    exact this.comp_measurable (measurable_walk K)
  have i2 : Integrable (fun ω => (|Y ω| - Y ω) / 2) Q := (hYi.abs.sub hYi).div_const _
  refine (integral_mono_ae hig ((integrable_const _).add i2) hpt).trans ?_
  rw [integral_add' (integrable_const _) i2, integral_div, integral_sub hYi.abs hYi, hY0,
    integral_const, probReal_univ, one_smul]
  linarith

/-- Exponential bound for `n ≤ 4K`. -/
lemma long_far (ρ : ℝ) (hρ : 0 ≤ ρ) (h0 : ∀ᵐ x ∂B, ρ ≤ x)
    (hb : ∫ x, x ∂B - ρ ≤ 2) (K n : ℕ) (hc : 0 < K * (∫ x, x ∂B) - n * ρ) :
    ∫ s, g (n * ρ) s ∂(cpow B K)
      ≤ ((1 + variance id B / 4) ^ K - 1)
          / ((Real.exp ((K * (∫ x, x ∂B) - n * ρ) / 2) - 1) / 2) := by
  set μ := ∫ x, x ∂B with hμ
  set c := (K : ℝ) * μ - n * ρ with hcd
  set d := (Real.exp (c / 2) - 1) / 2 with hd
  have hd0 : 0 < d := by
    have := Real.one_lt_exp_iff.2 (show 0 < c / 2 by linarith); rw [hd]; linarith
  set f := fun x : ℝ => Real.exp ((μ - x) / 2) with hf
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hfi : Integrable f B := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (Real.exp ((μ - ρ) / 2)) ?_
    filter_upwards [h0] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith)
  have hxi : Integrable (fun x : ℝ => x) B := int_id_of B hB
  have h2i : Integrable (fun x => (x - μ) ^ 2) B := (hB.sub (memLp_const μ)).integrable_sq
  have hm : ∫ x, f x ∂B ≤ 1 + variance id B / 4 := by
    have hv : variance id B = ∫ x, (x - μ) ^ 2 ∂B := by
      rw [variance_eq_integral aemeasurable_id]; rfl
    have i1 : Integrable (fun x => 1 + (μ - x) / 2) B :=
      (integrable_const _).add (((integrable_const _).sub hxi).div_const _)
    have i2 : Integrable (fun x => (x - μ) ^ 2 / 4) B := h2i.div_const _
    have : ∫ x, f x ∂B ≤ ∫ x, (1 + (μ - x) / 2 + (x - μ) ^ 2 / 4) ∂B := by
      refine integral_mono_ae hfi (i1.add i2) ?_
      filter_upwards [h0] with x hx
      have := exp_le_quad ((μ - x) / 2) (by linarith)
      simp only [hf]; nlinarith
    rw [integral_add i1 i2, integral_add (integrable_const _)
      (show Integrable (fun x => (μ - x) / 2) B from ((integrable_const _).sub hxi).div_const _),
      integral_div, integral_div, integral_sub (integrable_const _) hxi, ← hμ, ← hv] at this
    simpa using this
  -- moment generating function of the sum
  set X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => (μ - ω i) / 2 with hX
  have hind : iIndepFun X Q :=
    (indep_eval B).comp (fun _ x => (μ - x) / 2) fun _ => by fun_prop
  have hmgf : ∫ ω, Real.exp (∑ i ∈ range K, X i ω) ∂Q = (∫ x, f x ∂B) ^ K := by
    have h := hind.mgf_sum (t := 1) (fun i => by simp only [hX]; fun_prop) (range K)
    have h1 : ∀ i, mgf (X i) Q 1 = ∫ x, f x ∂B := fun i => by
      conv_rhs => rw [← (mp_eval B i).map_eq]
      rw [integral_map (measurable_pi_apply i).aemeasurable hfm.aestronglyMeasurable]
      simp [mgf, hX, hf]
    simp only [h1, prod_const, card_range] at h
    rw [← h]; simp [mgf]
  have hei : Integrable (fun ω => Real.exp (∑ i ∈ range K, X i ω)) Q := by
    have := hind.integrable_exp_mul_sum (t := 1) (fun i => by simp only [hX]; fun_prop)
      (s := range K) (fun i _ => by
        have := (mp_eval B i).integrable_comp_of_integrable hfi
        simpa [hX, hf, Function.comp_def] using this)
    simpa using this
  have hsum : ∀ ω : ℕ → ℝ, ∑ i ∈ range K, X i ω = (K * μ - walk ω K) / 2 := by
    intro ω
    simp only [hX, walk, ← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [hsum] at hmgf hei
  have hWi : Integrable (fun ω => walk ω K) Q :=
    int_walk B hxi K
  have hpos : ∀ᵐ ω ∂Q, 0 ≤ walk ω K := by
    have := cpow_ge B 0 (h0.mono fun x hx => hρ.trans hx) K
    rw [← law_walk B K] at this
    have := ae_of_ae_map (measurable_walk K).aemeasurable this
    simpa using this
  have hig : Integrable (fun ω => g (n * ρ) (walk ω K)) Q := by
    have := int_g (cpow B K) (n * ρ)
    rw [← law_walk B K] at this
    exact this.comp_measurable (measurable_walk K)
  rw [← integral_walk B K (g (n * ρ)) (measurable_g _)]
  have i1 : Integrable (fun ω => (K * μ - walk ω K) / 2) Q :=
    ((integrable_const _).sub hWi).div_const _
  have i0 : Integrable (fun ω => Real.exp ((K * μ - walk ω K) / 2) - 1) Q :=
    hei.sub (integrable_const _)
  have : ∫ ω, g (n * ρ) (walk ω K) ∂Q
      ≤ ∫ ω, (Real.exp ((K * μ - walk ω K) / 2) - 1 - (K * μ - walk ω K) / 2) / d ∂Q := by
    refine integral_mono_ae hig ((i0.sub i1).div_const _) ?_
    filter_upwards [hpos] with ω hω
    have h := tail_ineq (K * μ - walk ω K) c hc
    have e : K * μ - walk ω K - c = n * ρ - walk ω K := by rw [hcd]; ring
    rw [e, ← hd] at h
    rwa [g, max_eq_left hω]
  refine this.trans ?_
  rw [integral_div, integral_sub i0 i1, integral_sub hei (integrable_const _), hmgf, integral_div,
    integral_sub (integrable_const _) hWi, walk_mean B hB, ← hμ]
  have h0' : 0 ≤ ∫ x, f x ∂B := integral_nonneg fun x => (Real.exp_pos _).le
  simp only [integral_const, probReal_univ, one_smul, sub_self, zero_div, sub_zero]
  gcongr

end Long

/-! ## The upper bound for constant service -/

/-- The data of an arrival law split at `ρ`. -/
structure Split (F : Measure ℝ) (v ρ : ℝ) where
  α : ℝ
  A : Measure ℝ
  B : Measure ℝ
  probA : IsProbabilityMeasure A
  probB : IsProbabilityMeasure B
  α0 : 0 ≤ α
  α1 : α < 1
  eqF : F = ENNReal.ofReal α • A + ENNReal.ofReal (1 - α) • B
  A_mem : ∀ᵐ x ∂A, 0 ≤ x ∧ x < ρ
  B_mem : ∀ᵐ x ∂B, ρ ≤ x
  B_L2 : MemLp id 2 B
  mean : α * (∫ x, x ∂A) + (1 - α) * (∫ x, x ∂B) = 1
  var : α * (1 - ∫ x, x ∂A) ^ 2 / (1 - α) + (1 - α) * variance id B ≤ v

lemma split_exists (F : Measure ℝ) (v ρ : ℝ) (hF : IsLaw F 1 v) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Nonempty (Split F v ρ) := by
  have := hF.prob
  set S : Set ℝ := Set.Iio ρ with hS
  have hSm : MeasurableSet S := measurableSet_Iio
  set α := F.real S with hα
  have hαc : F.real Sᶜ = 1 - α := probReal_compl_eq_one_sub hSm
  have hxi : Integrable (fun x : ℝ => x) F := int_id_of F hF.memLp
  have hx2 : Integrable (fun x : ℝ => x ^ 2) F := hF.memLp.integrable_sq
  have hα1 : α < 1 := by
    refine lt_of_le_of_ne measureReal_le_one fun h => ?_
    have h0 : F Sᶜ = 0 := by
      rw [← measureReal_eq_zero_iff, hαc, h, sub_self]
    have hae : ∀ᵐ x ∂F, x ≤ ρ := by
      have : ∀ᵐ x ∂F, x ∈ S := by rwa [ae_iff]
      exact this.mono fun x hx => le_of_lt hx
    have := integral_mono_ae hxi (integrable_const ρ) hae
    rw [hF.mean] at this
    simp at this
    linarith
  have hBne : F Sᶜ ≠ 0 := by
    intro h
    rw [← measureReal_eq_zero_iff, hαc] at h
    linarith
  set B := F[|Sᶜ] with hBdef
  have hBp : IsProbabilityMeasure B := cond_isProbabilityMeasure hBne
  set A := (if F S = 0 then Measure.dirac 0 else F[|S]) with hAdef
  have hAp : IsProbabilityMeasure A := by
    rw [hAdef]; split
    · infer_instance
    · exact cond_isProbabilityMeasure (by assumption)
  have hofα : ENNReal.ofReal α = F S := ofReal_measureReal
  have hofγ : ENNReal.ofReal (1 - α) = F Sᶜ := by rw [← hαc]; exact ofReal_measureReal
  have hA' : F S • A = F S • F[|S] := by
    rw [hAdef]; split
    · next h => simp [h]
    · rfl
  have eqF : F = ENNReal.ofReal α • A + ENNReal.ofReal (1 - α) • B := by
    rw [hofα, hofγ, hA', hBdef]
    refine Measure.ext fun t _ => ?_
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm (F S), mul_comm (F Sᶜ)]
    exact (cond_add_cond_compl_eq (t := t) hSm F).symm
  have A_mem : ∀ᵐ x ∂A, 0 ≤ x ∧ x < ρ := by
    rw [hAdef]; split
    · rw [ae_dirac_iff]
      · exact ⟨le_rfl, hρ0⟩
      · exact (measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const)
    · refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_of_ae hF.nonneg, ae_restrict_mem hSm] with x a b using ⟨a, b⟩
  have B_mem : ∀ᵐ x ∂B, ρ ≤ x := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem hSm.compl] with x hx
    simpa [hS] using hx
  have B_L2 : MemLp id 2 B := (hF.memLp.restrict Sᶜ).smul_measure (by simpa using hBne)
  have A_L2 : MemLp id 2 A := by
    refine MemLp.of_bound aestronglyMeasurable_id ρ (A_mem.mono fun x hx => ?_)
    rw [id, Real.norm_of_nonneg hx.1]; exact hx.2.le
  -- moments
  have split : ∀ f : ℝ → ℝ, Integrable f A → Integrable f B →
      ∫ x, f x ∂F = α * ∫ x, f x ∂A + (1 - α) * ∫ x, f x ∂B := by
    intro f hfA hfB
    conv_lhs => rw [eqF]
    rw [integral_add_measure (hfA.smul_measure ENNReal.ofReal_ne_top)
      (hfB.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal measureReal_nonneg, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, smul_eq_mul]
  have iA : Integrable (fun x : ℝ => x) A := A_L2.integrable one_le_two
  have iB : Integrable (fun x : ℝ => x) B := B_L2.integrable one_le_two
  have mean := split _ iA iB
  rw [hF.mean] at mean
  have second := split (fun x => x ^ 2) A_L2.integrable_sq B_L2.integrable_sq
  have hF2 : ∫ x, x ^ 2 ∂F = 1 + v := by
    have h := variance_eq_sub hF.memLp
    rw [hF.var] at h
    simp only [Pi.pow_apply, id, hF.mean] at h
    linarith
  have hBv : ∫ x, x ^ 2 ∂B = variance id B + (∫ x, x ∂B) ^ 2 := by
    have h := variance_eq_sub B_L2
    simp only [Pi.pow_apply, id] at h ⊢
    linarith
  have hAv : (∫ x, x ∂A) ^ 2 ≤ ∫ x, x ^ 2 ∂A := by
    have h := variance_eq_sub A_L2
    have h' := variance_nonneg id A
    simp only [Pi.pow_apply, id] at h h'
    linarith
  refine ⟨⟨α, A, B, hAp, hBp, measureReal_nonneg, hα1, eqF, A_mem, B_mem, B_L2, mean.symm, ?_⟩⟩
  rw [hF2, hBv] at second
  have hγ : 0 < 1 - α := by linarith
  have hb : ∫ x, x ∂B = (1 - α * ∫ x, x ∂A) / (1 - α) := by
    rw [eq_div_iff hγ.ne']; linarith
  have key : α * (∫ x, x ∂A) ^ 2 + (1 - α) * (∫ x, x ∂B) ^ 2
      = 1 + α * (1 - ∫ x, x ∂A) ^ 2 / (1 - α) := by
    rw [hb]; field_simp; ring
  have := mul_le_mul_of_nonneg_left hAv (show 0 ≤ α from measureReal_nonneg)
  nlinarith

/-- `H(F)` for constant service `ρ`. -/
def HD (F : Measure ℝ) (ρ : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, (∫ s, g ((m + 1 : ℕ) * ρ) s ∂(cpow F (m + 1))) / (m + 1 : ℕ)

/-- The `(n, K)` term of `H(F0)`, `F0` = `0` w.p. `q`, `1+v` w.p. `1-q`. -/
def T0 (v q ρ : ℝ) (n K : ℕ) : ℝ :=
  (n.choose K : ℝ) * (q ^ (n - K) * (1 - q) ^ K) * max (n * ρ - K * (1 + v)) 0 / n

section Upper
variable (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1 / 10 ^ 9)
include hv hv1

lemma HD_F0 (N : ℕ) :
    HD (two (v / (1 + v)) (1 / (1 + v)) 0 (1 + v)) ((1 + v) / 5) N
      = ∑ m ∈ range N, ∑ K ∈ range (m + 2), T0 v (v / (1 + v)) ((1 + v) / 5) (m + 1) K := by
  refine sum_congr rfl fun m _ => ?_
  rw [cpow_two _ _ _ _ (by positivity) (by positivity) _ _ (measurable_g _), sum_div]
  refine sum_congr rfl fun K _ => ?_
  have e : (1 : ℝ) - v / (1 + v) = 1 / (1 + v) := by field_simp; ring
  have h : g ((m + 1 : ℕ) * ((1 + v) / 5)) (((m + 1 - K : ℕ) : ℝ) * 0 + K * (1 + v))
      = max ((m + 1 : ℕ) * ((1 + v) / 5) - K * (1 + v)) 0 := by
    rw [g, mul_zero, zero_add, max_eq_left (show (0 : ℝ) ≤ K * (1 + v) by positivity)]
  rw [h, T0, e]

set_option maxHeartbeats 4000000 in
theorem upper (F : Measure ℝ) (hF : IsLaw F 1 v) (N : ℕ) (hN : 5 ≤ N) :
    HD F ((1 + v) / 5) N
      ≤ HD (two (v / (1 + v)) (1 / (1 + v)) 0 (1 + v)) ((1 + v) / 5) N + 33 / 100 * v ^ 8 := by
  have := hF.prob
  set ρ := (1 + v) / 5 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ≤ 21 / 100 := by rw [hρ]; linarith
  have hρ3 : 1 / 5 ≤ ρ := by rw [hρ]; linarith
  obtain ⟨S⟩ := split_exists F v ρ hF hρ0 (by linarith)
  obtain ⟨α, A, B, _, _, hα0, hα1, eqF, A_mem, B_mem, B_L2, hmean, hvar⟩ := S
  set a := ∫ x, x ∂A with ha
  set b := ∫ x, x ∂B with hb
  set w := variance id B with hw
  set γ := 1 - α with hγd
  have hγ : 0 < γ := by rw [hγd]; linarith
  have hw0 : 0 ≤ w := variance_nonneg _ _
  have iA : Integrable (fun x : ℝ => x) A := by
    refine (MemLp.of_bound (p := 1) aestronglyMeasurable_id ρ (A_mem.mono fun x hx => ?_)
      ).integrable le_rfl
    rw [id, Real.norm_of_nonneg hx.1]; exact hx.2.le
  have ha0 : 0 ≤ a := integral_nonneg_of_ae (A_mem.mono fun x hx => hx.1)
  have haρ : a ≤ ρ := by
    have := integral_mono_ae iA (integrable_const ρ) (A_mem.mono fun x hx => hx.2.le)
    simpa using this
  -- v' is the variance used by the two means, β what is left
  set v' := α * (1 - a) ^ 2 / γ with hv'
  set β := v - v' with hβd
  have hv'0 : 0 ≤ v' := by rw [hv']; positivity
  have hβw : γ * w ≤ β := by rw [hβd]; linarith
  have hβ0 : 0 ≤ β := le_trans (mul_nonneg hγ.le hw0) hβw
  have hv'v : v' ≤ v := by linarith
  have h1a : 79 / 100 ≤ 1 - a := by linarith
  have h1a2 : 62 / 100 ≤ (1 - a) ^ 2 := by nlinarith
  have hαv' : α * ((1 - a) ^ 2 + v') = v' := by
    have : v' * γ = α * (1 - a) ^ 2 := by rw [hv']; field_simp
    rw [hγd] at this; linear_combination -this
  have hden : 0 < (1 - a) ^ 2 + v' := by linarith
  have hden1 : (1 - a) ^ 2 + v' ≤ 1 + v := by nlinarith
  have hα2v : α ≤ 2 * v := by
    have h1 : α * (62 / 100) ≤ α * ((1 - a) ^ 2 + v') :=
      mul_le_mul_of_nonneg_left (by linarith) hα0
    linarith
  have hγ1 : 1 - 2 * v ≤ γ := by rw [hγd]; linarith
  have hγle : γ ≤ 1 := by rw [hγd]; linarith
  have hw2 : w ≤ 1002 / 1000 * β := by
    have h1 : (999 / 1000) * w ≤ γ * w := mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  have hw1 : w ≤ 1 := by linarith
  set q := v / (1 + v) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqv : q ≤ v := by
    rw [hq, div_le_iff₀ (by linarith)]; nlinarith
  -- α compared with the value at a = 0
  set α' := v' / (1 + v') with hα'
  have hα'0 : 0 ≤ α' := by positivity
  have hα'1 : α' * (1 + v') = v' := by rw [hα']; field_simp
  have hα'q : α' ≤ q - 998 / 1000 * β := by
    have e : q - α' = β / ((1 + v) * (1 + v')) := by
      rw [hq, hα', hβd]; field_simp; ring
    have : 998 / 1000 * β ≤ β / ((1 + v) * (1 + v')) := by
      rw [le_div_iff₀ (by positivity)]
      have : (1 + v) * (1 + v') ≤ 1001 / 1000 := by nlinarith
      nlinarith
    linarith
  have hαα' : α - α' ≤ 33 / 10 * a * v' := by
    have e : (α - α') * (((1 - a) ^ 2 + v') * (1 + v')) = v' * (1 - (1 - a) ^ 2) := by
      linear_combination (1 + v') * hαv' - ((1 - a) ^ 2 + v') * hα'1
    have h1 : v' * (1 - (1 - a) ^ 2) ≤ v' * (2 * a) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hv'0
    have h2 : 62 / 100 ≤ ((1 - a) ^ 2 + v') * (1 + v') :=
      (show 62 / 100 ≤ (1 - a) ^ 2 + v' by linarith).trans
        (le_mul_of_one_le_right hden.le (by linarith))
    rcases le_total (α - α') 0 with h | h
    · exact h.trans (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 h
    have h4 : 0 ≤ a * v' := mul_nonneg ha0 hv'0
    nlinarith
  have hαq : α - q ≤ 4 * a * v' := by
    have : 0 ≤ a * v' := mul_nonneg ha0 hv'0
    nlinarith
  have hαa : a * v' * (998 / 1000) ≤ α * a := by
    have h1 : v' ≤ α * (1 + v) := by
      calc v' = α * ((1 - a) ^ 2 + v') := hαv'.symm
        _ ≤ α * (1 + v) := mul_le_mul_of_nonneg_left hden1 hα0
    have h2 : v' * (998 / 1000) ≤ α := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 ha0
    linarith
  have hpow : ∀ j : ℕ, α ^ j ≤ q ^ j + j * (2 * v) ^ (j - 1) * (4 * a * v') := by
    intro j
    have h4 : 0 ≤ 4 * a * v' := by positivity
    rcases le_total α q with h | h
    · have := pow_le_pow_left₀ hα0 h j
      have : 0 ≤ (j : ℝ) * (2 * v) ^ (j - 1) * (4 * a * v') := by positivity
      linarith
    · have h1 := pow_sub_pow_le' α q hq0 h j
      have h2 : (j : ℝ) * α ^ (j - 1) * (α - q) ≤ j * (2 * v) ^ (j - 1) * (4 * a * v') :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0 hα2v _) (Nat.cast_nonneg _))
          hαq (by linarith) (by positivity)
      linarith
  -- the long mean
  have hbα : γ * (b - 1) = α * (1 - a) := by
    rw [hγd] at *; linear_combination hmean
  have hb1 : 1 ≤ b := by
    have h1 : 0 ≤ α * (1 - a) := mul_nonneg hα0 (by linarith)
    rw [← hbα] at h1
    have := nonneg_of_mul_nonneg_right h1 hγ
    linarith
  have hbv : v - β ≤ b - 1 := by
    have e : v' * γ = α * (1 - a) ^ 2 := by rw [hv']; field_simp
    have h1 : α * (1 - a) ^ 2 ≤ α * (1 - a) := by
      refine mul_le_mul_of_nonneg_left ?_ hα0
      nlinarith
    have h2 : γ * v' ≤ γ * (b - 1) := by rw [hbα]; linarith
    have := le_of_mul_le_mul_left h2 hγ
    rw [hβd]; linarith
  have hb2 : b ≤ 1 + 3 * v := by
    have h1 : α * (1 - a) ≤ 2 * v := by
      have := mul_le_mul_of_nonneg_left (show 1 - a ≤ 1 by linarith) hα0
      linarith
    have h2 : (999 / 1000) * (b - 1) ≤ γ * (b - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  -- expansion of H(F)
  set e : ℕ → ℕ → ℝ := fun n K => ∫ s, g (n * ρ) s ∂(cpow A (n - K) ∗ cpow B K) with he
  have hHD : HD F ρ N = ∑ m ∈ range N, ∑ K ∈ range (m + 2),
      ((m + 1).choose K : ℝ) * (α ^ (m + 1 - K) * γ ^ K) * e (m + 1) K / (m + 1 : ℕ) := by
    refine sum_congr rfl fun m _ => ?_
    conv_lhs => rw [eqF]
    rw [int_g_mix A B α γ _ hα0 hγ.le, sum_div]
  -- drop the short gaps
  have A0 : ∀ j, ∀ᵐ x ∂(cpow A j), 0 ≤ x := fun j =>
    (cpow_ge A 0 (A_mem.mono fun x hx => hx.1) j).mono fun x hx => by simpa using hx
  have hdrop : ∀ n K, e n K ≤ ∫ s, g (n * ρ) s ∂(cpow B K) := by
    intro n K
    have key : ∫ s, g (n * ρ) s ∂(cpow A (n - K) ∗ cpow B K)
        = ∫ x, ∫ y, g (n * ρ) (x + y) ∂(cpow B K) ∂(cpow A (n - K)) :=
      integral_conv (int_g _ _)
    have hmono : ∀ᵐ x ∂(cpow A (n - K)), ∫ y, g (n * ρ) (x + y) ∂(cpow B K)
        ≤ ∫ y, g (n * ρ) y ∂(cpow B K) := by
      filter_upwards [A0 (n - K)] with x hx
      refine integral_mono ?_ (int_g _ _) fun y => ?_
      · refine Integrable.of_bound (by unfold g; fun_prop) (n * ρ) (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (g_nonneg _ _)]; exact g_le _ _ (by positivity)
      · unfold g
        refine max_le_max (sub_le_sub_left (max_le_max ?_ le_rfl) _) le_rfl
        linarith
    have hi : Integrable (fun x => ∫ y, g (n * ρ) (x + y) ∂(cpow B K)) (cpow A (n - K)) := by
      refine Integrable.of_bound ?_ (n * ρ) (ae_of_all _ fun x => ?_)
      · have : Measurable fun p : ℝ × ℝ => g (n * ρ) (p.1 + p.2) := by unfold g; fun_prop
        exact this.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => g_nonneg _ _)]
        have i1 : Integrable (fun y => g (n * ρ) (x + y)) (cpow B K) := by
          refine Integrable.of_bound (by unfold g; fun_prop) (n * ρ) (ae_of_all _ fun y => ?_)
          rw [Real.norm_of_nonneg (g_nonneg _ _)]; exact g_le _ _ (by positivity)
        have := integral_mono i1 (integrable_const ((n : ℝ) * ρ))
          fun y => g_le _ _ (by positivity)
        simpa using this
    have := integral_mono_ae hi (integrable_const _) hmono
    simp only [he]
    rw [key]; simpa using this
  have he0 : ∀ n K, 0 ≤ e n K := fun n K => integral_nonneg fun _ => g_nonneg _ _
  -- K = n : all gaps long
  have B0 : ∀ j : ℕ, ∀ᵐ x ∂(cpow B j), j * ρ ≤ x := fun j => cpow_ge B ρ B_mem j
  have hall : ∀ n, e n n = 0 := by
    intro n
    refine le_antisymm ((hdrop n n).trans (le_of_eq ?_)) (he0 _ _)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [B0 n] with s hs
    have : (n : ℝ) * ρ ≤ max s 0 := hs.trans (le_max_left _ _)
    exact max_eq_right (by linarith)
  -- K = 0
  have hzero : ∀ n, e n 0 ≤ n * ρ := by
    intro n
    refine (hdrop n 0).trans ?_
    simp only [cpow, integral_dirac]
    exact g_le _ _ (by positivity)
  -- n = 1
  have h10 : e 1 0 = ρ - a := by
    have : e 1 0 = ∫ s, g ρ s ∂A := by
      simp only [he, cpow, Nat.sub_zero, Nat.cast_one, one_mul, Measure.dirac_zero_conv,
        Measure.conv_dirac_zero]
    rw [this]
    have : ∫ s, g ρ s ∂A = ∫ s, (ρ - s) ∂A := by
      refine integral_congr_ae (A_mem.mono fun s hs => ?_)
      simp only [g, max_eq_left hs.1]
      exact max_eq_left (by linarith [hs.2])
    rw [this, integral_sub (integrable_const _) iA, ← ha]; simp
  -- all terms with n > 4K
  have hnear : ∀ n K, 1 ≤ K → 4 * K < n →
      (n.choose K : ℝ) * (α ^ (n - K) * γ ^ K) * e n K / n
        ≤ T0 v q ρ n K
          + ((n.choose K : ℝ) * n * (2 * v) ^ (n - K) * (4 * a * v' / (2 * v))
            + (n.choose K : ℝ) / n * α ^ (n - K) * K * (β + Real.sqrt w / 2)) := by
    intro n K hK hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    set j := n - K with hj
    set x0 : ℝ := n * ρ - K * (1 + v) with hx0
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h1 : e n K ≤ max x0 0 + K * (β + Real.sqrt w / 2) := by
      refine (hdrop n K).trans ((long_sqrt B B_L2 _ (B_mem.mono fun x hx => hρ0.le.trans hx)
        K).trans ?_)
      rw [← hb, ← hw]
      have p1 : max (n * ρ - K * b) 0 ≤ max x0 0 + K * β := by
        refine max_le ?_ (add_nonneg (le_max_right _ _) (by positivity))
        have h2 := le_max_left x0 0
        have h3 : (K : ℝ) * (v - β) ≤ K * (b - 1) :=
          mul_le_mul_of_nonneg_left hbv (Nat.cast_nonneg _)
        rw [hx0] at h2 ⊢; linarith
      have p2 : Real.sqrt (K * w) ≤ K * Real.sqrt w := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_left (Nat.cast_nonneg _)]; nlinarith
      nlinarith
    have h2 : α ^ j * γ ^ K * max x0 0
        ≤ q ^ j * (1 - q) ^ K * max x0 0 + n * (j * (2 * v) ^ (j - 1) * (4 * a * v')) := by
      have hr : (0 : ℝ) ≤ n * (j * (2 * v) ^ (j - 1) * (4 * a * v')) := by positivity
      have hq1 : 0 ≤ 1 - q := by linarith
      rcases le_or_gt x0 0 with h | h
      · rw [max_eq_right h]; simpa using hr
      have h5 : 5 * K < n := by
        by_contra hc
        have : (n : ℝ) ≤ 5 * K := by exact_mod_cast (show n ≤ 5 * K by omega)
        have : (n : ℝ) * ρ ≤ 5 * K * ρ := mul_le_mul_of_nonneg_right this hρ0.le
        rw [hρ] at this hx0; linarith
      have hxn : x0 ≤ n := by
        have : (n : ℝ) * ρ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith) hn0.le
        have : (0 : ℝ) ≤ K * (1 + v) := by positivity
        linarith
      rw [max_eq_left h.le]
      rcases le_total α q with hc | hc
      · have := mono_weight α q hα0 hc (by linarith) j K (by omega)
        rw [← hγd] at this
        have := mul_le_mul_of_nonneg_right this h.le
        linarith
      · have hg : γ ^ K ≤ (1 - q) ^ K := pow_le_pow_left₀ hγ.le (by linarith) K
        have h6 : α ^ j * γ ^ K ≤ (q ^ j + j * (2 * v) ^ (j - 1) * (4 * a * v')) * (1 - q) ^ K :=
          mul_le_mul (hpow j) hg (pow_nonneg hγ.le _) ((pow_nonneg hα0 _).trans (hpow j))
        have h7 := mul_le_mul_of_nonneg_right h6 h.le
        have h8 : j * (2 * v) ^ (j - 1) * (4 * a * v') * (1 - q) ^ K * x0
            ≤ j * (2 * v) ^ (j - 1) * (4 * a * v') * 1 * n :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hq1 (by linarith)) (by positivity))
            hxn h.le (by positivity)
        nlinarith
    have h3 : (j : ℝ) * (2 * v) ^ (j - 1) * (4 * a * v')
        ≤ n * (2 * v) ^ j * (4 * a * v' / (2 * v)) := by
      have hj1 : 1 ≤ j := by omega
      have e1 : (2 * v) ^ j * (4 * a * v' / (2 * v)) = (2 * v) ^ (j - 1) * (4 * a * v') := by
        obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h2v : (2 : ℝ) * v ≠ 0 := by positivity
        rw [hi, Nat.add_sub_cancel, pow_succ, mul_assoc, mul_div_cancel₀ _ h2v]
      rw [mul_assoc (n : ℝ), e1, ← mul_assoc]
      have : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      have h := mul_le_mul_of_nonneg_right this
        (show 0 ≤ (2 * v) ^ (j - 1) * (4 * a * v') by positivity)
      linear_combination h
    have hC : (0 : ℝ) ≤ n.choose K := Nat.cast_nonneg _
    have hw' : 0 ≤ α ^ j * γ ^ K := mul_nonneg (pow_nonneg hα0 _) (pow_nonneg hγ.le _)
    have htot : α ^ j * γ ^ K * e n K ≤ q ^ j * (1 - q) ^ K * max x0 0
        + n * (n * (2 * v) ^ j * (4 * a * v' / (2 * v)))
        + α ^ j * (K * (β + Real.sqrt w / 2)) := by
      have m1 := mul_le_mul_of_nonneg_left h1 hw'
      have m2 := mul_le_mul_of_nonneg_left h3 hn0.le
      have m3 : α ^ j * γ ^ K * (K * (β + Real.sqrt w / 2))
          ≤ α ^ j * 1 * (K * (β + Real.sqrt w / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.le hγle)
          (pow_nonneg hα0 _)) (by positivity)
      nlinarith
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htot hC) hn0.le
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
    rw [T0, ← hx0, ← hj]; field_simp; ring
  -- terms with K < n ≤ 4K
  have hfar : ∀ n K, K < n → n ≤ 4 * K →
      (n.choose K : ℝ) * (α ^ (n - K) * γ ^ K) * e n K / n
        ≤ (n.choose K : ℝ) * α ^ (n - K) * γ ^ K * (6 * w * (93 / 100) ^ (K - 1)) := by
    intro n K hKn hn
    have hK : 1 ≤ K := by omega
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast hKn.le
    have hn0 : (0 : ℝ) < n := by linarith
    have hn4 : (n : ℝ) ≤ 4 * K := by exact_mod_cast hn
    have hc : (K : ℝ) / 6 ≤ K * b - n * ρ := by
      have h1 : (K : ℝ) * 1 ≤ K * b := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
      have h2 : (n : ℝ) * ρ ≤ 4 * K * ρ := mul_le_mul_of_nonneg_right hn4 hρ0.le
      have h3 : (K : ℝ) * ρ ≤ K * (5 / 24) :=
        mul_le_mul_of_nonneg_left (by rw [hρ]; linarith) (Nat.cast_nonneg _)
      linarith
    have h1 := (hdrop n K).trans (long_far B B_L2 ρ hρ0.le B_mem (by rw [← hb]; linarith) K n
      (by rw [← hb]; linarith))
    rw [← hb, ← hw] at h1
    set m := 1 + w / 4 with hm
    have hm1 : 1 ≤ m := by rw [hm]; linarith
    obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have hmK : m ^ K - 1 ≤ K * (w / 4) * m ^ k := by
      have := pow_sub_pow_le' m 1 zero_le_one hm1 K
      rw [one_pow, show K - 1 = k by omega] at this
      refine this.trans (le_of_eq ?_)
      rw [show m - 1 = w / 4 by rw [hm]; ring]; ring
    have hexp : (13 / 12 : ℝ) ^ k / 12 ≤ Real.exp ((K * b - n * ρ) / 2) - 1 := by
      have h13 : (13 / 12 : ℝ) ≤ Real.exp (1 / 12) := by
        have := Real.add_one_le_exp (1 / 12 : ℝ); linarith
      have h2 : (13 / 12 : ℝ) ^ K ≤ Real.exp ((K * b - n * ρ) / 2) := by
        refine (pow_le_pow_left₀ (by norm_num) h13 K).trans ?_
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by linarith)
      have h3 : (1 : ℝ) ≤ (13 / 12) ^ k := one_le_pow₀ (by norm_num)
      rw [hk, pow_succ] at h2
      rw [hk]; linarith
    have h2 : e n K ≤ 6 * K * w * (93 / 100) ^ k := by
      refine h1.trans ?_
      have hpos : (0 : ℝ) < (13 / 12) ^ k / 12 := by positivity
      rw [div_le_iff₀ (by linarith)]
      have h3 : m ^ k ≤ (93 / 100) ^ k * (13 / 12) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) (by rw [hm]; linarith) k
      have h4 : (K : ℝ) * (w / 4) * m ^ k ≤ K * (w / 4) * ((93 / 100) ^ k * (13 / 12) ^ k) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : 6 * K * w * (93 / 100) ^ k * (((13 / 12) ^ k / 12) / 2)
          ≤ 6 * K * w * (93 / 100) ^ k * ((Real.exp ((K * b - n * ρ) / 2) - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    rw [show K - 1 = k by omega, div_le_iff₀ hn0]
    have hC : 0 ≤ (n.choose K : ℝ) * (α ^ (n - K) * γ ^ K) := by
      have := hγ.le; positivity
    have h3 : e n K ≤ 6 * w * (93 / 100) ^ k * n := by
      refine h2.trans (le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_left hnK (show 0 ≤ 6 * w * (93 / 100 : ℝ) ^ k by positivity)))
    exact (mul_le_mul_of_nonneg_left h3 hC).trans (le_of_eq (by ring))
  -- the four groups
  set F1 : ℕ → ℝ := fun n => if n = 1 then α * (ρ - a) else ρ * α ^ n with hF1
  set nearE : ℕ → ℝ := fun n => ∑ K ∈ nearK n,
    ((n.choose K : ℝ) * n * (2 * v) ^ (n - K) * (4 * a * v' / (2 * v))
      + (n.choose K : ℝ) / n * α ^ (n - K) * K * (β + Real.sqrt w / 2)) with hnearE
  set farK : ℕ → Finset ℕ := fun n => (range n).filter fun K => 1 ≤ K ∧ n ≤ 4 * K with hfarK
  set farE : ℕ → ℝ := fun n => ∑ K ∈ farK n,
    (n.choose K : ℝ) * α ^ (n - K) * γ ^ K * (6 * w * (93 / 100) ^ (K - 1)) with hfarE
  have hterm : ∀ n, 1 ≤ n →
      ∑ K ∈ range (n + 1), (n.choose K : ℝ) * (α ^ (n - K) * γ ^ K) * e n K / n
        ≤ F1 n + (∑ K ∈ nearK n, T0 v q ρ n K) + nearE n + farE n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set t : ℕ → ℝ := fun K => (n.choose K : ℝ) * (α ^ (n - K) * γ ^ K) * e n K / n with ht
    have hsplit : ∑ K ∈ range (n + 1), t K
        = t 0 + ∑ K ∈ nearK n, t K + ∑ K ∈ farK n, t K := by
      have htn : t n = 0 := by simp [ht, hall]
      have hsub : ∀ s : Finset ℕ, s = (range n).filter (fun K => 1 ≤ K) →
          ∑ K ∈ range n, t K = t 0 + ∑ K ∈ s, t K := by
        intro s hs
        have : range n = insert 0 s := by
          ext K; simp [hs]; omega
        rw [this, sum_insert (by simp [hs])]
      rw [sum_range_succ, htn, add_zero, hsub _ rfl, add_assoc]
      congr 1
      rw [← sum_filter_add_sum_filter_not ((range n).filter fun K => 1 ≤ K) fun K => 4 * K < n]
      congr 1
      · refine sum_congr ?_ fun _ _ => rfl
        ext K; simp [nearK]; omega
      · refine sum_congr ?_ fun _ _ => rfl
        ext K; simp [hfarK]; omega
    have h0 : t 0 ≤ F1 n := by
      simp only [ht, hF1, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
        Nat.sub_zero]
      split
      · next h => subst h; simp [h10]
      · rw [div_le_iff₀ hn0]
        have := mul_le_mul_of_nonneg_left (hzero n) (pow_nonneg hα0 n)
        linarith
    have h1 : ∑ K ∈ nearK n, t K ≤ (∑ K ∈ nearK n, T0 v q ρ n K) + nearE n := by
      rw [hnearE, ← sum_add_distrib]
      refine sum_le_sum fun K hK => ?_
      simp only [nearK, mem_filter] at hK
      exact hnear n K hK.2.1 hK.2.2
    have h2 : ∑ K ∈ farK n, t K ≤ farE n := by
      refine sum_le_sum fun K hK => ?_
      simp only [hfarK, mem_filter, mem_range] at hK
      exact hfar n K hK.1 hK.2.2
    rw [hsplit]; linarith
  have hHF : HD F ρ N ≤ ∑ m ∈ range N, F1 (m + 1)
      + ∑ m ∈ range N, ∑ K ∈ nearK (m + 1), T0 v q ρ (m + 1) K
      + ∑ m ∈ range N, nearE (m + 1) + ∑ m ∈ range N, farE (m + 1) := by
    rw [hHD, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun m _ => hterm (m + 1) (by omega)
  -- H(F0) from below
  have hH0 : ρ * q + ∑ m ∈ range (N - 1), ρ * q ^ (m + 2)
      + ∑ m ∈ range N, ∑ K ∈ nearK (m + 1), T0 v q ρ (m + 1) K
      ≤ HD (two q (1 / (1 + v)) 0 (1 + v)) ρ N := by
    rw [HD_F0 v hv hv1]
    have e1 : ρ * q + ∑ m ∈ range (N - 1), ρ * q ^ (m + 2)
        = ∑ m ∈ range N, T0 v q ρ (m + 1) 0 := by
      have hT : ∀ n : ℕ, 1 ≤ n → T0 v q ρ n 0 = ρ * q ^ n := by
        intro n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have : (0 : ℝ) ≤ n * ρ := by positivity
        simp only [T0, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
          Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, max_eq_left this]
        field_simp
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [sum_range_succ', Nat.add_sub_cancel, add_comm]
      congr 1
      · exact sum_congr rfl fun m _ => (hT _ (by omega)).symm
      · rw [hT 1 le_rfl, pow_one]
    rw [e1, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    have hT0 : ∀ K, 0 ≤ T0 v q ρ (m + 1) K := by
      intro K
      have : 0 ≤ 1 - q := by linarith
      have := le_max_right (((m + 1 : ℕ) : ℝ) * ρ - K * (1 + v)) 0
      unfold T0; positivity
    have h0 : 0 ∉ nearK (m + 1) := by simp [nearK]
    rw [← sum_insert (f := fun K => T0 v q ρ (m + 1) K) h0]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun K _ _ => hT0 K
    intro K hK
    rcases mem_insert.1 hK with rfl | h
    · simp
    · exact (mem_filter.1 h).1
  -- group n = 1 and K = 0
  have hav : 0 ≤ a * v' := mul_nonneg ha0 hv'0
  have hG1 : ∑ m ∈ range N, F1 (m + 1) ≤ ρ * q + ∑ m ∈ range (N - 1), ρ * q ^ (m + 2)
      - 199 / 1000 * β - 1 / 4 * (a * v') := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', Nat.add_sub_cancel]
    have first : F1 (0 + 1) ≤ ρ * q - 199 / 1000 * β - 3 / 10 * (a * v') := by
      simp only [hF1, zero_add, if_true]
      have h1 : α * ρ ≤ (q - 998 / 1000 * β + 33 / 10 * a * v') * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) hρ0.le
      have h2 : a * v' * ρ ≤ a * v' * (21 / 100) := mul_le_mul_of_nonneg_left hρ2 hav
      have h3 : β * (1 / 5) ≤ β * ρ := mul_le_mul_of_nonneg_left hρ3 hβ0
      linarith
    have rest : ∑ m ∈ range k, F1 (m + 1 + 1)
        ≤ ∑ m ∈ range k, ρ * q ^ (m + 2) + 1 / 20 * (a * v') := by
      have hb' : ∀ m ∈ range k, F1 (m + 1 + 1) ≤ ρ * q ^ (m + 2)
          + ρ * (4 * a * v') * (2 * v) * (m * (2 * v) ^ m + 2 * (2 * v) ^ m) := by
        intro m _
        have : F1 (m + 1 + 1) = ρ * α ^ (m + 2) := by simp [hF1]
        rw [this]
        have h := mul_le_mul_of_nonneg_left (hpow (m + 2)) hρ0.le
        refine h.trans (le_of_eq ?_)
        rw [show m + 2 - 1 = m + 1 by omega, pow_succ (2 * v) m]; push_cast; ring
      refine (sum_le_sum hb').trans ?_
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      have x0 : (0 : ℝ) ≤ 2 * v := by linarith
      have x1 : 2 * v < 1 := by linarith
      have s1 := sum_coe_geom_le _ x0 x1 k
      have s2 := sum_geom_le _ x0 x1 k
      have s1' : 2 * v / (1 - 2 * v) ^ 2 ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      have s2' : 1 / (1 - 2 * v) ≤ 101 / 100 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have s : ∑ m ∈ range k, (m : ℝ) * (2 * v) ^ m + 2 * ∑ m ∈ range k, (2 * v) ^ m ≤ 4 := by
        linarith
      have c : ρ * (4 * a * v') * (2 * v) ≤ (a * v') / 100 := by
        have h1 : ρ * v ≤ 1 / 1000 := by
          have := mul_le_mul hρ2 hv1 hv.le (by norm_num)
          linarith
        have := mul_le_mul_of_nonneg_left h1 hav
        linarith
      have c0 : 0 ≤ ρ * (4 * a * v') * (2 * v) := by positivity
      have := mul_le_mul_of_nonneg_left s c0
      linarith
    linarith
  -- group near
  have hsqrt : Real.sqrt w ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]; simpa using hw1
  have hG3 : ∑ m ∈ range N, nearE (m + 1)
      ≤ 1 / 100 * (a * v') + 1 / 1000 * β + 50001 / 100000 * v ^ 4 * Real.sqrt w := by
    have hv6 : 2 * v ≤ 1 / 10 ^ 6 := by linarith
    have s1 := near_sum (2 * v) (by linarith) hv6 N hN
    have s2 := near_sum' α hα0 (hα2v.trans hv6) N hN
    have e1 : ∑ m ∈ range N, nearE (m + 1)
        = (∑ m ∈ range N, ∑ K ∈ nearK (m + 1),
            ((m + 1).choose K : ℝ) * (m + 1 : ℕ) * (2 * v) ^ (m + 1 - K)) * (4 * a * v' / (2 * v))
          + (∑ m ∈ range N, ∑ K ∈ nearK (m + 1),
            ((m + 1).choose K : ℝ) / (m + 1 : ℕ) * α ^ (m + 1 - K) * K) * (β + Real.sqrt w / 2) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul, sum_mul, ← sum_add_distrib]
    rw [e1]
    have c1 : 0 ≤ 4 * a * v' / (2 * v) := by positivity
    have c2 : 0 ≤ β + Real.sqrt w / 2 := by positivity
    have m1 := mul_le_mul_of_nonneg_right s1 c1
    have m2 := mul_le_mul_of_nonneg_right s2 c2
    have t1 : (25 * (2 * v) ^ 4 + 500 * (2 * v) ^ 5) * (4 * a * v' / (2 * v))
        ≤ 1 / 200 * (a * v') := by
      have e : (25 * (2 * v) ^ 4 + 500 * (2 * v) ^ 5) * (4 * a * v' / (2 * v))
          = (800 * v ^ 3 + 32000 * v ^ 4) * (a * v') := by field_simp; ring
      rw [e]
      have h3 : v ^ 3 ≤ (1 / 10 ^ 9) ^ 3 := pow_le_pow_left₀ hv.le hv1 3
      have h4 : v ^ 4 ≤ (1 / 10 ^ 9) ^ 4 := pow_le_pow_left₀ hv.le hv1 4
      exact mul_le_mul_of_nonneg_right
        (by norm_num at h3 h4 ⊢; linarith) hav
    have hα4 : α ^ 4 ≤ v ^ 4 + 128 * v ^ 3 * (a * v') := by
      have h := hpow 4
      have h' : q ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hq0 hqv 4
      have e : ((4 : ℕ) : ℝ) * (2 * v) ^ (4 - 1) * (4 * a * v') = 128 * v ^ 3 * (a * v') := by
        norm_num; ring
      rw [e] at h; linarith
    set R := α ^ 4 + 500 * α ^ 5 with hR
    have hR0 : 0 ≤ R := by positivity
    have hRle : R ≤ α ^ 4 * (1000001 / 1000000) := by
      have h1 : α ^ 5 = α ^ 4 * α := by ring
      have h2 : α * 500 ≤ 1 / 1000000 := by linarith
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hα0 4)
      rw [hR, h1]; linarith
    have hRv : R ≤ v ^ 4 * (1000001 / 1000000) + 129 * v ^ 3 * (a * v') := by
      have h3 : 0 ≤ v ^ 3 * (a * v') := mul_nonneg (pow_nonneg hv.le 3) hav
      nlinarith
    have hv3 : v ^ 3 ≤ 1 / 10 ^ 27 := by
      have := pow_le_pow_left₀ hv.le hv1 3; norm_num at this ⊢; linarith
    have hv4 : v ^ 4 ≤ 1 / 10 ^ 36 := by
      have := pow_le_pow_left₀ hv.le hv1 4; norm_num at this ⊢; linarith
    have tβ : R * β ≤ 1 / 1000 * β := by
      refine mul_le_mul_of_nonneg_right ?_ hβ0
      have h4 : α ^ 4 ≤ (1 / 10 ^ 8) ^ 4 := pow_le_pow_left₀ hα0 (by linarith) 4
      norm_num at h4; linarith
    have tw : R * (Real.sqrt w / 2)
        ≤ 50001 / 100000 * v ^ 4 * Real.sqrt w + 1 / 200 * (a * v') := by
      have h1 := mul_le_mul_of_nonneg_right hRv
        (show 0 ≤ Real.sqrt w / 2 by positivity)
      have h2 : 129 * v ^ 3 * (a * v') * (Real.sqrt w / 2) ≤ 1 / 200 * (a * v') := by
        have h3 : 129 * v ^ 3 * (a * v') ≤ 1 / 200 * (a * v') :=
          mul_le_mul_of_nonneg_right (by linarith) hav
        have h4 := mul_le_mul h3 (show Real.sqrt w / 2 ≤ 1 by linarith) (by positivity)
          (by positivity)
        linarith
      have h5 : 0 ≤ v ^ 4 * Real.sqrt w := mul_nonneg (pow_nonneg hv.le 4) (Real.sqrt_nonneg _)
      nlinarith
    have m3 : R * (β + Real.sqrt w / 2) = R * β + R * (Real.sqrt w / 2) := by ring
    linarith
  -- group far
  have hG4 : ∑ m ∈ range N, farE (m + 1) ≤ 1 / 1000 * β := by
    have hswap : ∑ m ∈ range N, farE (m + 1) ≤ ∑ k ∈ range N,
        6 * w * (93 / 100) ^ k * (γ ^ (k + 1) * ∑ n ∈ range N, ((n + 1 + (k + 1)).choose (k + 1) : ℝ)
          * α ^ (n + 1)) := by
      set f : ℕ → ℕ → ℝ := fun n K =>
        (n.choose K : ℝ) * α ^ (n - K) * γ ^ K * (6 * w * (93 / 100) ^ (K - 1)) with hf
      have hf0 : ∀ n K, 0 ≤ f n K := by
        intro n K; have := hγ.le; positivity
      have h1 : ∀ m ∈ range N, farE (m + 1)
          ≤ ∑ k ∈ range N, if k + 1 < m + 1 then f (m + 1) (k + 1) else 0 := by
        intro m hm
        have hm' := mem_range.1 hm
        have : farE (m + 1) ≤ ∑ K ∈ (range (N + 1)).filter (fun K => 1 ≤ K ∧ K < m + 1),
            f (m + 1) K := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun K _ _ => hf0 _ _
          intro K hK
          simp only [hfarK, mem_filter, mem_range] at hK ⊢
          omega
        refine this.trans (le_of_eq ?_)
        rw [sum_filter, sum_range_succ']
        simp
      refine (sum_le_sum h1).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← sum_filter]
      have h2 : ∑ m ∈ (range N).filter (fun m => k + 1 < m + 1), f (m + 1) (k + 1)
          ≤ ∑ n ∈ range N, f (n + 1 + (k + 1)) (k + 1) := by
        have : (range N).filter (fun m => k + 1 < m + 1) = Ico (k + 1) N := by
          ext m; simp; omega
        rw [this, sum_Ico_eq_sum_range]
        refine (sum_congr rfl fun n _ => ?_).trans_le
          (sum_le_sum_of_subset_of_nonneg (range_mono (show N - (k + 1) ≤ N by omega))
            fun _ _ _ => hf0 _ _)
        congr 1; omega
      refine h2.trans (le_of_eq ?_)
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      simp only [hf, Nat.add_sub_cancel]; ring
    have hnb : ∀ k : ℕ, γ ^ (k + 1) * ∑ n ∈ range N, ((n + 1 + (k + 1)).choose (k + 1) : ℝ)
        * α ^ (n + 1) ≤ (k + 2) * α / γ := by
      intro k
      have hn : ‖α‖ < 1 := by rwa [Real.norm_of_nonneg hα0]
      have hs := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) (k + 1) hn
      have ht := tsum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (k + 1) hn
      have h1 : ∑ n ∈ range (N + 1), ((n + (k + 1)).choose (k + 1) : ℝ) * α ^ n
          ≤ 1 / (1 - α) ^ (k + 1 + 1) := by
        rw [← ht]
        exact hs.sum_le_tsum _ fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα0 _)
      rw [sum_range_succ', ← hγd] at h1
      simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ.le (k + 1))
      have e : γ ^ (k + 1) * (1 / γ ^ (k + 1 + 1)) = 1 / γ := by
        rw [pow_succ γ (k + 1)]; field_simp
      rw [e, mul_add, mul_one] at h2
      have h3 : 1 - ((k : ℝ) + 2) * α ≤ γ ^ (k + 2) := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -α by linarith) (k + 2)
        push_cast at h
        rw [← sub_eq_add_neg, ← hγd] at h
        linarith
      have h4 : 1 / γ - γ ^ (k + 1) ≤ (k + 2) * α / γ := by
        rw [div_sub' hγ.ne']
        apply div_le_div_of_nonneg_right _ hγ.le
        rw [← pow_succ']
        linarith
      linarith
    refine hswap.trans ?_
    have h1 : ∀ k ∈ range N, 6 * w * (93 / 100) ^ k * (γ ^ (k + 1)
          * ∑ n ∈ range N, ((n + 1 + (k + 1)).choose (k + 1) : ℝ) * α ^ (n + 1))
        ≤ 6 * w * (α / γ) * ((k : ℝ) * (93 / 100) ^ k + 2 * (93 / 100) ^ k) := by
      intro k _
      refine (mul_le_mul_of_nonneg_left (hnb k) (by positivity)).trans (le_of_eq ?_)
      ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    have s1 := sum_coe_geom_le (93 / 100) (by norm_num) (by norm_num) N
    have s2 := sum_geom_le (93 / 100) (by norm_num) (by norm_num) N
    norm_num at s1 s2
    have s : ∑ k ∈ range N, (k : ℝ) * (93 / 100) ^ k + 2 * ∑ k ∈ range N, (93 / 100 : ℝ) ^ k
        ≤ 220 := by linarith
    have hαγ : α / γ ≤ 3 * v := by
      rw [div_le_iff₀ hγ]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) / 3 ≤ γ by linarith)
        (show 0 ≤ 3 * v by linarith)
      linarith
    have c0 : 0 ≤ 6 * w * (α / γ) := by have := hγ.le; positivity
    refine (mul_le_mul_of_nonneg_left s c0).trans ?_
    have h2 : w * (α / γ) ≤ (1002 / 1000 * β) * (3 * v) :=
      mul_le_mul hw2 hαγ (div_nonneg hα0 hγ.le) (by linarith)
    have h3 : β * v ≤ β * (1 / 10 ^ 9) := mul_le_mul_of_nonneg_left hv1 hβ0
    nlinarith
  -- conclusion: a quadratic in √β
  have hfin : 50001 / 100000 * v ^ 4 * Real.sqrt w - 197 / 1000 * β ≤ 33 / 100 * v ^ 8 := by
    set s := Real.sqrt β with hs
    have hs2 : s ^ 2 = β := Real.sq_sqrt hβ0
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h1 : Real.sqrt w ≤ 1001 / 1000 * s := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 50001 / 100000 * v ^ 4 by positivity)
    have h3 : v ^ 8 = (v ^ 4) ^ 2 := by ring
    rw [h3, ← hs2]
    nlinarith [sq_nonneg (394 * s - 50060 / 100 * v ^ 4), sq_nonneg (v ^ 4)]
  linarith

/-! ## `H(F0)` is bounded -/

lemma HD_F0_le (N : ℕ) :
    HD (two (v / (1 + v)) (1 / (1 + v)) 0 (1 + v)) ((1 + v) / 5) (N + 5) ≤ 1 := by
  rw [HD_F0 v hv hv1]
  set q := v / (1 + v) with hq
  set ρ := (1 + v) / 5 with hρ
  have hq0 : 0 ≤ q := by positivity
  have hqv : q ≤ v := by
    rw [hq, div_le_iff₀ (by linarith)]; nlinarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ≤ 21 / 100 := by rw [hρ]; linarith
  have hq1 : 0 ≤ 1 - q := by linarith
  have hterm : ∀ m : ℕ, ∑ K ∈ range (m + 2), T0 v q ρ (m + 1) K
      ≤ ρ * q ^ (m + 1) + ∑ K ∈ nearK (m + 1),
          ((m + 1).choose K : ℝ) * (m + 1 : ℕ) * q ^ (m + 1 - K) := by
    intro m
    have hn : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    have hzero : ∀ K ∈ range (m + 2), K ∉ insert 0 (nearK (m + 1)) → T0 v q ρ (m + 1) K = 0 := by
      intro K hK hK'
      simp only [mem_insert, not_or, nearK, mem_filter, mem_range] at hK' hK
      have h4 : m + 1 ≤ 4 * K := by omega
      have : ((m + 1 : ℕ) : ℝ) ≤ 4 * K := by exact_mod_cast h4
      have h5 : ((m + 1 : ℕ) : ℝ) * ρ ≤ 4 * K * ρ := mul_le_mul_of_nonneg_right this hρ0.le
      have h6 : (K : ℝ) * ρ ≤ K * ((1 + v) / 4) :=
        mul_le_mul_of_nonneg_left (by rw [hρ]; linarith) (Nat.cast_nonneg _)
      have : max (((m + 1 : ℕ) : ℝ) * ρ - K * (1 + v)) 0 = 0 := max_eq_right (by linarith)
      simp only [T0, this, mul_zero, zero_div]
    have hsub : insert 0 (nearK (m + 1)) ⊆ range (m + 2) := by
      intro K hK
      rcases mem_insert.1 hK with rfl | h
      · simp
      · exact (mem_filter.1 h).1
    rw [← sum_subset hsub hzero, sum_insert (by simp [nearK])]
    refine add_le_add (le_of_eq ?_) (sum_le_sum fun K _ => ?_)
    · have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ρ := by positivity
      simp only [T0, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
        Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, max_eq_left this]
      field_simp
    · unfold T0
      have h1 : max (((m + 1 : ℕ) : ℝ) * ρ - K * (1 + v)) 0 ≤ ((m + 1 : ℕ) : ℝ) := by
        refine max_le ?_ (by positivity)
        have : ((m + 1 : ℕ) : ℝ) * ρ ≤ ((m + 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : (0 : ℝ) ≤ K * (1 + v) := by positivity
        linarith
      have h2 : q ^ (m + 1 - K) * (1 - q) ^ K ≤ q ^ (m + 1 - K) :=
        mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq1 (by linarith))
      rw [div_le_iff₀ (by linarith)]
      have h3 : ((m + 1).choose K : ℝ) * (q ^ (m + 1 - K) * (1 - q) ^ K)
            * max (((m + 1 : ℕ) : ℝ) * ρ - K * (1 + v)) 0
          ≤ ((m + 1).choose K : ℝ) * q ^ (m + 1 - K) * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) h1 (le_max_right _ _)
          (by positivity)
      refine h3.trans (le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) hn))
  refine (sum_le_sum fun m _ => hterm m).trans ?_
  rw [sum_add_distrib]
  have s1 : ∑ m ∈ range (N + 5), ρ * q ^ (m + 1) ≤ 1 / 2 := by
    have : ∀ m ∈ range (N + 5), ρ * q ^ (m + 1) = ρ * q * q ^ m := fun m _ => by
      rw [pow_succ]; ring
    rw [sum_congr rfl this, ← mul_sum]
    have hq2 : q ≤ 1 / 10 := by linarith
    have h := sum_geom_le q hq0 (by linarith) (N + 5)
    have h' : 1 / (1 - q) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : ρ * q ≤ 21 / 100 * (1 / 10) := mul_le_mul hρ2 hq2 hq0 (by norm_num)
    have := mul_le_mul h1 (h.trans h') (sum_nonneg fun _ _ => pow_nonneg hq0 _) (by norm_num)
    linarith
  have s2 := near_sum q hq0 (by linarith) (N + 5) (by omega)
  have h4 : q ^ 4 ≤ (1 / 10 ^ 9) ^ 4 := pow_le_pow_left₀ hq0 (hqv.trans hv1) 4
  have h5 : q ^ 5 ≤ (1 / 10 ^ 9) ^ 5 := pow_le_pow_left₀ hq0 (hqv.trans hv1) 5
  norm_num at h4 h5
  linarith

end Upper

/-! ## The service side and the conclusion -/

/-- `E (Σ_{i<n} V_i - u)^+` for `V_i = ρ ± t`. -/
def Eg (ρ t : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((1 / 2) ^ (n - j) * (1 / 2) ^ j)
    * max (((n - j : ℕ) * (ρ - t) + j * (ρ + t)) - u) 0

lemma Eg_ge (ρ t : ℝ) (n : ℕ) (u : ℝ) : max (n * ρ - u) 0 ≤ Eg ρ t n u := by
  set c : ℕ → ℝ := fun j => (n.choose j : ℝ) * (1 / 2) ^ n with hc
  set x : ℕ → ℝ := fun j => ((n - j : ℕ) * (ρ - t) + j * (ρ + t)) - u with hx
  have e : Eg ρ t n u = ∑ j ∈ range (n + 1), c j * max (x j) 0 := by
    refine sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    simp only [hc, hx]
    rw [← pow_add, Nat.sub_add_cancel this]
  have hr : ∑ j ∈ range (n + 1), c j * max (x j) 0
      = ∑ j ∈ range (n + 1), c j * max (x (n - j)) 0 := by
    rw [← sum_range_reflect (fun j => c j * max (x j) 0)]
    refine sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show n + 1 - 1 - j = n - j by omega]
    simp only [hc, Nat.choose_symm this]
  have hsum : ∑ j ∈ range (n + 1), c j = 1 := by
    have h : ∑ j ∈ range (n + 1), (n.choose j : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    simp only [hc]
    rw [← sum_mul, h, ← mul_pow]; norm_num
  have key : ∀ j ∈ range (n + 1),
      c j * (2 * max (n * ρ - u) 0) ≤ c j * max (x j) 0 + c j * max (x (n - j)) 0 := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by rw [hc]; positivity)
    have h2 : x j + x (n - j) = 2 * (n * ρ - u) := by
      simp only [hx]
      rw [show n - (n - j) = j by omega, Nat.cast_sub hj']; ring
    have a := le_max_left (x j) 0
    have b := le_max_left (x (n - j)) 0
    have a' := le_max_right (x j) 0
    have b' := le_max_right (x (n - j)) 0
    rcases le_total (n * ρ - u) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have := sum_le_sum key
  rw [← sum_mul, hsum, one_mul, sum_add_distrib, ← hr] at this
  rw [e]; linarith

lemma Eg_five (ρ t : ℝ) (ht : 0 ≤ t) : Eg ρ t 5 (5 * ρ) = 15 / 16 * t := by
  have h : ∀ j : ℕ, j ≤ 5 → ((5 - j : ℕ) * (ρ - t) + j * (ρ + t)) - 5 * ρ = (2 * j - 5) * t := by
    intro j hj
    rw [Nat.cast_sub hj]; push_cast; ring
  unfold Eg
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]
  rw [max_eq_right (show ((2 : ℝ) * (0 : ℕ) - 5) * t ≤ 0 by push_cast; linarith),
    max_eq_right (show ((2 : ℝ) * (1 : ℕ) - 5) * t ≤ 0 by push_cast; linarith),
    max_eq_right (show ((2 : ℝ) * (2 : ℕ) - 5) * t ≤ 0 by push_cast; linarith),
    max_eq_left (show 0 ≤ ((2 : ℝ) * (3 : ℕ) - 5) * t by push_cast; linarith),
    max_eq_left (show 0 ≤ ((2 : ℝ) * (4 : ℕ) - 5) * t by push_cast; linarith),
    max_eq_left (show 0 ≤ ((2 : ℝ) * (5 : ℕ) - 5) * t by push_cast; linarith)]
  simp only [show Nat.choose 5 3 = 10 from rfl, show Nat.choose 5 4 = 5 from rfl,
    show Nat.choose 5 5 = 1 from rfl]
  push_cast
  ring

lemma H_two_service (F : Measure ℝ) [IsProbabilityMeasure F] (hF : ∀ᵐ x ∂F, 0 ≤ x) (ρ t : ℝ)
    [IsProbabilityMeasure (two (1 / 2) (1 / 2) (ρ - t) (ρ + t))] (N : ℕ) :
    H (incr F (two (1 / 2) (1 / 2) (ρ - t) (ρ + t))) N
      = ∑ m ∈ range N, (∫ u, Eg ρ t (m + 1) u ∂(cpow F (m + 1))) / (m + 1) := by
  refine sum_congr rfl fun m _ => ?_
  congr 1
  set G := two (1 / 2) (1 / 2) (ρ - t) (ρ + t) with hG
  set n := m + 1
  have : IsProbabilityMeasure ((cpow F n).map fun x : ℝ => -x) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [cpow_incr]
  rw [Measure.conv_comm]
  have hGfin : ∀ᵐ x ∂(cpow G n), x ≤ n * (|ρ| + |t|) := by
    have h1 : ∀ᵐ x ∂G, -(|ρ| + |t|) ≤ -x := by
      rw [hG, two, ae_add_measure_iff]
      constructor <;> refine Measure.ae_smul_measure ?_ _ <;>
        rw [ae_dirac_iff (measurableSet_le measurable_const measurable_neg)]
      · have := le_abs_self ρ; have := neg_le_abs t; linarith
      · have := le_abs_self ρ; have := le_abs_self t; linarith
    have : IsProbabilityMeasure (G.map fun x : ℝ => -x) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have h2 := cpow_ge (G.map fun x : ℝ => -x) (-(|ρ| + |t|))
      ((ae_map_iff (by fun_prop) (measurableSet_le measurable_const measurable_id)).2 h1) n
    have e := cpow_map G (-AddMonoidHom.id ℝ) (show Measurable fun x : ℝ => -x from
      measurable_neg) n
    have e' : cpow (G.map fun x : ℝ => -x) n = (cpow G n).map fun x => -x := e
    rw [e', ae_map_iff (by fun_prop)
      (show MeasurableSet {z : ℝ | (n : ℝ) * -(|ρ| + |t|) ≤ z} from measurableSet_Ici)] at h2
    exact h2.mono fun x hx => by linarith
  have hint : Integrable (fun s => max s 0) ((cpow F n).map (fun x => -x) ∗ cpow G n) := by
    refine Integrable.of_bound (by fun_prop) (n * (|ρ| + |t|)) ?_
    refine ae_conv_of _ _ (fun s => ‖max s 0‖ ≤ n * (|ρ| + |t|))
      (measurableSet_le (by fun_prop) measurable_const) (fun x => x ≤ 0)
      (fun y => y ≤ n * (|ρ| + |t|)) ?_ hGfin fun x y hx hy => ?_
    · rw [ae_map_iff (by fun_prop) (show MeasurableSet {x : ℝ | x ≤ 0} from measurableSet_Iic)]
      filter_upwards [cpow_ge F 0 hF n] with x hx
      rw [mul_zero] at hx; linarith
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by positivity)
  rw [integral_conv hint, integral_map (by fun_prop)]
  · congr 1; funext u
    rw [cpow_two _ _ _ _ (by norm_num) (by norm_num) n (fun y => max (-u + y) 0) (by fun_prop)]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_add_eq_sub]
  · exact (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => max (p.1 + p.2) 0)
      (by fun_prop)).aestronglyMeasurable

set_option maxHeartbeats 1000000 in
/-- **Main theorem.** For every `0 < v ≤ 10⁻⁹`, with mean interarrival time `1`, interarrival
variance `v`, mean service time `(1+v)/5`, there is a service variance `σ²` for which the
supremum over both laws exceeds the value claimed by Conjecture I by at least `v⁸/50`. -/
theorem dkt_gap (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1 / 10 ^ 9) :
    ∃ σ2 : ℝ, 0 < σ2 ∧
      supDet 1 v ((1 + v) / 5) ≠ ∞ ∧
      supDet 1 v ((1 + v) / 5) + ENNReal.ofReal (σ2 / (2 * (1 - (1 + v) / 5)))
        + ENNReal.ofReal (v ^ 8 / 50) ≤ supAll 1 v ((1 + v) / 5) σ2 := by
  set ρ := (1 + v) / 5 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ≤ 2001 / 10000 := by rw [hρ]; linarith
  set q := v / (1 + v) with hq
  set p := 1 / (1 + v) with hp
  have hq0 : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hpq : q + p = 1 := by rw [hq, hp]; field_simp; ring
  set κ := p * q ^ 4 * (15 / 16) with hκ
  set t := (1 - ρ) * κ with ht
  have hκ0 : 0 < κ := by positivity
  have ht0 : 0 < t := mul_pos (by linarith) hκ0
  have hκ1 : κ ≤ v := by
    have h1 : q ≤ v := by
      rw [hq, div_le_iff₀ (by linarith)]; nlinarith
    have h2 : p ≤ 1 := by rw [hp, div_le_one (by linarith)]; linarith
    have h3 : q ^ 4 ≤ q := pow_le_of_le_one hq0.le (by linarith) (by norm_num)
    have h4 : p * q ^ 4 ≤ 1 * v := mul_le_mul h2 (h3.trans h1) (by positivity) zero_le_one
    rw [hκ]; nlinarith
  have htρ : t ≤ ρ := by
    have h1 : (1 - ρ) * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right (by linarith) hκ0.le
    have : 1 / 5 ≤ ρ := by rw [hρ]; linarith
    rw [ht]; linarith
  set F0 := two q p 0 (1 + v) with hF0
  set G := two (1 / 2) (1 / 2) (ρ - t) (ρ + t) with hG
  have LF : IsLaw F0 1 v := by
    refine two_law _ _ _ _ _ _ hq0.le hp0.le hpq le_rfl (by linarith) ?_ ?_
    · rw [hp]; field_simp; ring
    · rw [hq, hp]; field_simp; ring
  have LG : IsLaw G ρ (t ^ 2) :=
    two_law _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by ring) (by ring)
  have := LF.prob
  have := LG.prob
  have Ld : ∀ (F : Measure ℝ) [IsProbabilityMeasure F], IsLaw F 1 v →
      meanWait F (Measure.dirac ρ) = ⨆ N, ENNReal.ofReal (HD F ρ N) := by
    intro F _ hF
    have hd : Integrable (fun x : ℝ => x) (Measure.dirac ρ) := integrable_dirac (by simp)
    unfold meanWait
    rw [lintegral_iSup_walk _ (int_incr F _ (int_id_of F hF.memLp) hd)]
    congr 1; funext N
    rw [H_det F hF.nonneg]
    simp only [HD, Nat.cast_add, Nat.cast_one]
  have hmono : ∀ (F : Measure ℝ), Monotone (HD F ρ) := by
    intro F a b h
    refine sum_le_sum_of_subset_of_nonneg (range_mono h) fun m _ _ => ?_
    exact div_nonneg (integral_nonneg fun _ => g_nonneg _ _) (Nat.cast_nonneg _)
  have hbdd : BddAbove (Set.range (HD F0 ρ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (hmono F0 (Nat.le_add_right N 5)).trans (HD_F0_le v hv hv1 N)
  set S0 := ⨆ N, HD F0 ρ N with hS0
  have hS00 : 0 ≤ S0 := le_trans (le_of_eq (by simp [HD])) (le_ciSup hbdd 0)
  have hDet : supDet 1 v ρ ≤ ENNReal.ofReal (S0 + 33 / 100 * v ^ 8) := by
    refine iSup₂_le fun F hF => ?_
    have := hF.prob
    change meanWait F (Measure.dirac ρ) ≤ _
    rw [Ld F hF]
    refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
    refine (hmono F (Nat.le_add_right N 5)).trans ((upper v hv hv1 F hF (N + 5) (by omega)).trans
      ?_)
    have := le_ciSup hbdd (N + 5)
    exact add_le_add this le_rfl
  have hGain : ∀ N, 5 ≤ N → HD F0 ρ N + κ * t ≤ H (incr F0 G) N := by
    intro N hN
    rw [H_two_service F0 LF.nonneg]
    have hg : ∀ n : ℕ, ∫ s, g (n * ρ) s ∂(cpow F0 n)
        = ∑ K ∈ range (n + 1), (n.choose K : ℝ) * (q ^ (n - K) * p ^ K)
            * max (n * ρ - K * (1 + v)) 0 := by
      intro n
      rw [cpow_two _ _ _ _ hq0.le hp0.le _ _ (measurable_g _)]
      refine sum_congr rfl fun K _ => ?_
      rw [g, mul_zero, zero_add, max_eq_left (show (0 : ℝ) ≤ K * (1 + v) by positivity)]
    have hE : ∀ n : ℕ, ∫ u, Eg ρ t n u ∂(cpow F0 n)
        = ∑ K ∈ range (n + 1), (n.choose K : ℝ) * (q ^ (n - K) * p ^ K)
            * Eg ρ t n (K * (1 + v)) := by
      intro n
      have hm : Measurable (Eg ρ t n) := by unfold Eg; fun_prop
      rw [cpow_two _ _ _ _ hq0.le hp0.le _ _ hm]
      simp only [mul_zero, zero_add]
    have h5 : (5 : ℝ) * ρ = ((1 : ℕ) : ℝ) * (1 + v) := by rw [hρ]; push_cast; ring
    have hterm : ∀ m : ℕ, (∫ s, g ((m + 1 : ℕ) * ρ) s ∂(cpow F0 (m + 1))) / (m + 1 : ℕ)
        + (if m = 4 then κ * t else 0)
        ≤ (∫ u, Eg ρ t (m + 1) u ∂(cpow F0 (m + 1))) / (m + 1) := by
      intro m
      rw [hg, hE, Nat.cast_add_one]
      have hn : (0 : ℝ) < m + 1 := by positivity
      split
      · next h =>
        subst h
        have h1 : (1 : ℕ) ∈ range (4 + 1 + 1) := by simp
        rw [← add_sum_erase _ _ h1, ← add_sum_erase _ _ h1]
        have rest : ∑ K ∈ (range (4 + 1 + 1)).erase 1, ((4 + 1).choose K : ℝ)
              * (q ^ (4 + 1 - K) * p ^ K) * max (((4 : ℕ) + 1 : ℝ) * ρ - K * (1 + v)) 0
            ≤ ∑ K ∈ (range (4 + 1 + 1)).erase 1, ((4 + 1).choose K : ℝ)
              * (q ^ (4 + 1 - K) * p ^ K) * Eg ρ t (4 + 1) (K * (1 + v)) := by
          refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e : ((4 : ℕ) : ℝ) + 1 = ((4 + 1 : ℕ) : ℝ) := by norm_num
          rw [e]; exact Eg_ge ρ t (4 + 1) (K * (1 + v))
        have z : max (((4 : ℕ) + 1 : ℝ) * ρ - ((1 : ℕ) : ℝ) * (1 + v)) 0 = 0 := by
          have : ((4 : ℕ) + 1 : ℝ) * ρ - ((1 : ℕ) : ℝ) * (1 + v) = 0 := by
            push_cast at h5 ⊢; linarith
          rw [this, max_self]
        have five : Eg ρ t (4 + 1) (((1 : ℕ) : ℝ) * (1 + v)) = 15 / 16 * t := by
          rw [← h5]; exact Eg_five ρ t ht0.le
        rw [z, five, mul_zero, zero_add]
        have c : (((4 + 1).choose 1 : ℕ) : ℝ) * (q ^ (4 + 1 - 1) * p ^ 1) * (15 / 16 * t)
            = 5 * (κ * t) := by
          rw [Nat.choose_one_right, hκ]; push_cast; ring
        rw [c]
        have e5 : (((4 : ℕ) : ℝ) + 1) = 5 := by norm_num
        rw [e5] at rest ⊢
        rw [div_add' _ _ _ (by norm_num : (5 : ℝ) ≠ 0)]
        exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      · rw [add_zero]
        refine div_le_div_of_nonneg_right (sum_le_sum fun K _ =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) hn.le
        have := Eg_ge ρ t (m + 1) (K * (1 + v))
        simpa using this
    have := sum_le_sum (s := range N) fun m _ => hterm m
    rw [sum_add_distrib, sum_ite_eq' (range N) 4 fun _ => κ * t, if_pos (by simp; omega)] at this
    exact this
  have hAll : ENNReal.ofReal (S0 + κ * t) ≤ supAll 1 v ρ (t ^ 2) := by
    have h1 : meanWait F0 G ≤ supAll 1 v ρ (t ^ 2) :=
      le_iSup_of_le F0 (le_iSup_of_le G (le_iSup₂_of_le LF LG le_rfl))
    refine le_trans ?_ h1
    have i := int_incr F0 G (int_id_of F0 LF.memLp) (int_id_of G LG.memLp)
    unfold meanWait
    rw [lintegral_iSup_walk _ i]
    have h2 : ∀ N, ENNReal.ofReal (HD F0 ρ N) ≤ (⨆ N, ENNReal.ofReal (H (incr F0 G) N))
        - ENNReal.ofReal (κ * t) := by
      intro N
      refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
      rw [← ENNReal.ofReal_add (le_trans (le_of_eq (by simp [HD])) (hmono F0 (Nat.zero_le N)))
        (by positivity)]
      refine le_iSup_of_le (N + 5) (ENNReal.ofReal_le_ofReal ?_)
      exact (add_le_add (hmono F0 (Nat.le_add_right N 5)) le_rfl).trans
        (hGain (N + 5) (by omega))
    have h3 : ENNReal.ofReal S0 = ⨆ N, ENNReal.ofReal (HD F0 ρ N) :=
      Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
        (fun _ _ h => ENNReal.ofReal_le_ofReal h) hbdd
    have h4 : ENNReal.ofReal (κ * t) ≤ ⨆ N, ENNReal.ofReal (H (incr F0 G) N) := by
      refine le_iSup_of_le 5 (ENNReal.ofReal_le_ofReal ?_)
      have := hGain 5 le_rfl
      have h0 : 0 ≤ HD F0 ρ 5 := le_trans (le_of_eq (by simp [HD])) (hmono F0 (Nat.zero_le 5))
      linarith
    rw [ENNReal.ofReal_add hS00 (by positivity), h3]
    have := iSup_le h2
    calc _ ≤ (⨆ N, ENNReal.ofReal (H (incr F0 G) N)) - ENNReal.ofReal (κ * t)
          + ENNReal.ofReal (κ * t) := add_le_add this le_rfl
      _ = _ := tsub_add_cancel_of_le h4
  refine ⟨t ^ 2, by positivity, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDet, ?_⟩
  have hnum : S0 + 33 / 100 * v ^ 8 + t ^ 2 / (2 * (1 - ρ)) + v ^ 8 / 50 ≤ S0 + κ * t := by
    have e : t ^ 2 / (2 * (1 - ρ)) = (1 - ρ) * κ ^ 2 / 2 := by
      have : (1 - ρ) ≠ 0 := by intro h; linarith
      rw [ht]; field_simp
    have e2 : κ * t = (1 - ρ) * κ ^ 2 := by rw [ht]; ring
    have hk : 9374 / 10000 * v ^ 4 ≤ κ := by
      have h1 : κ = 15 / 16 * v ^ 4 / (1 + v) ^ 5 := by
        rw [hκ, hp, hq]; field_simp
      rw [h1, le_div_iff₀ (by positivity)]
      have h2 : (1 + v) ^ 5 ≤ 100001 / 100000 := by
        have : (1 + v) ^ 5 ≤ (1 + 1 / 10 ^ 9) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        refine this.trans (by norm_num)
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 9374 / 10000 * v ^ 4 by positivity)
      have : 0 ≤ v ^ 4 := by positivity
      linarith
    have hk2 : (9374 / 10000 * v ^ 4) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
    have h3 : 7999 / 10000 * (9374 / 10000 * v ^ 4) ^ 2 ≤ (1 - ρ) * κ ^ 2 :=
      mul_le_mul (by linarith) hk2 (by positivity) (by linarith)
    have e8 : (9374 / 10000 * v ^ 4) ^ 2 = (9374 / 10000) ^ 2 * v ^ 8 := by ring
    rw [e8] at h3
    have : 0 ≤ v ^ 8 := by positivity
    rw [e, e2]; norm_num at h3; linarith
  have h0 : 0 ≤ t ^ 2 / (2 * (1 - ρ)) := div_nonneg (sq_nonneg _) (by linarith)
  calc supDet 1 v ρ + ENNReal.ofReal (t ^ 2 / (2 * (1 - ρ))) + ENNReal.ofReal (v ^ 8 / 50)
      ≤ ENNReal.ofReal (S0 + 33 / 100 * v ^ 8) + ENNReal.ofReal (t ^ 2 / (2 * (1 - ρ)))
          + ENNReal.ofReal (v ^ 8 / 50) := by gcongr
    _ = ENNReal.ofReal (S0 + 33 / 100 * v ^ 8 + t ^ 2 / (2 * (1 - ρ)) + v ^ 8 / 50) := by
        have : 0 ≤ v ^ 8 := by positivity
        have h1 : 0 ≤ S0 + 33 / 100 * v ^ 8 := add_nonneg hS00 (by positivity)
        rw [← ENNReal.ofReal_add h1 h0, ← ENNReal.ofReal_add (add_nonneg h1 h0) (by positivity)]
    _ ≤ ENNReal.ofReal (S0 + κ * t) := ENNReal.ofReal_le_ofReal hnum
    _ ≤ _ := hAll

/-- **Conjecture I of Daley, Kreinin and Trengove is false.** -/
theorem conjectureI_false : ¬ ConjectureI := by
  intro h
  set v : ℝ := 1 / 10 ^ 9 with hv
  have hv0 : 0 < v := by rw [hv]; positivity
  obtain ⟨σ2, hσ, hfin, hgap⟩ := dkt_gap v hv0 le_rfl
  have h1 := h 1 v ((1 + v) / 5) σ2 (by positivity) (by rw [hv]; norm_num) hv0.le hσ.le
  rw [h1] at hgap
  have h2 : supDet 1 v ((1 + v) / 5) + ENNReal.ofReal (σ2 / (2 * (1 - (1 + v) / 5))) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  have h3 : ENNReal.ofReal (v ^ 8 / 50) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  exact absurd hgap (not_le.2 (ENNReal.lt_add_right h2 h3))

end DKT

#print axioms DKT.conjectureI_false
#print axioms DKT.dkt_gap
