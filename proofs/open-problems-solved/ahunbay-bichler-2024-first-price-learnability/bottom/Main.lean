import Mathlib

/-!
# Theorem 3: the bottom of the law

A first-price auction with `k+1` bidders (`N >= 2`).  Outcome `(s, x)`: `s` the common signal,
`x i = (type, own randomness)` of bidder `i`; types uniform on (0,1); everything independent.  The
model is the one of `swaps-general/Main.lean`; `NFR` is no regret against every fixed bid.

Main statements (end of the file):
* `B88c.bottom`, `B88c.bottom_play` : the theorem.  `Val v`: `v` measurable, strictly increasing,
  `C^1` with `v' > 0` on (0,1), `v(0+) = 0`, integrable; and `(N-1)/N v < β` on `(0,x]`.
* `B88c.normal_bottom` : the normal law with mean `μ > 0` conditioned on `[0,B]`.
* `B88c.control_uniform`, `B88c.control_pool` (with `B88c.good_exists`) : controls.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace B88c

/-- Law of a type: uniform on (0,1). -/
noncomputable def τ : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsProbabilityMeasure τ := ⟨by simp [τ]⟩

section Model
variable {k : ℕ} {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- A play with its tie rule: `B i (s, type, own randomness)` is the bid, `Q i ω b` the
probability that bidder `i` wins when the bids are `b`. -/
structure Rule (k : ℕ) (S R : Type*) [MeasurableSpace S] [MeasurableSpace R] where
  B : Fin (k+1) → S × (ℝ × R) → ℝ
  hBm : ∀ i, Measurable (B i)
  hB0 : ∀ i y, 0 ≤ B i y
  Q : Fin (k+1) → S × (Fin (k+1) → ℝ × R) → (Fin (k+1) → ℝ) → ℝ
  hQm : ∀ i, Measurable (fun p : (S × (Fin (k+1) → ℝ × R)) × (Fin (k+1) → ℝ) => Q i p.1 p.2)
  hQ0 : ∀ i ω b, 0 ≤ Q i ω b
  hQ1 : ∀ ω b, ∑ i, Q i ω b = 1
  hQw : ∀ i ω b, Q i ω b ≠ 0 → ∀ j, b j ≤ b i

variable (G : Rule k S R) (σ : Measure S) (ρ : Measure R)
  [IsProbabilityMeasure σ] [IsProbabilityMeasure ρ]

noncomputable def ν : Measure (ℝ × R) := τ.prod ρ
instance : IsProbabilityMeasure (ν ρ) := by unfold ν; infer_instance
noncomputable def π (k : ℕ) : Measure (Fin (k+1) → ℝ × R) := Measure.pi fun _ => ν ρ
instance : IsProbabilityMeasure (π ρ k) := by unfold π; infer_instance
noncomputable def μ (k : ℕ) : Measure (S × (Fin (k+1) → ℝ × R)) := σ.prod (π ρ k)
instance : IsProbabilityMeasure (μ σ ρ k) := by unfold μ; infer_instance

/-- Replace the type of bidder `i` by `t`. -/
def upd (i : Fin (k+1)) (t : ℝ) (ω : S × (Fin (k+1) → ℝ × R)) : S × (Fin (k+1) → ℝ × R) :=
  (ω.1, Function.update ω.2 i (t, (ω.2 i).2))

def Rule.bids (ω : S × (Fin (k+1) → ℝ × R)) : Fin (k+1) → ℝ := fun j => G.B j (ω.1, ω.2 j)

/-- Bid of bidder `i`. -/
def Rule.b (i : Fin (k+1)) (ω : S × (Fin (k+1) → ℝ × R)) : ℝ := G.B i (ω.1, ω.2 i)

/-- Probability that bidder `i` of type `t` wins. -/
noncomputable def Rule.W (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω) (G.bids (upd i t ω))) ∂(μ σ ρ k)
/-- Expected payment of bidder `i` of type `t`. -/
noncomputable def Rule.Pay (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω) (G.bids (upd i t ω)) * G.b i (upd i t ω))
    ∂(μ σ ρ k)
/-- Win probability of `i`, of type `t`, when its bid `b` is replaced by `g b`. -/
noncomputable def Rule.Wg (g : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω)
    (Function.update (G.bids (upd i t ω)) i (g (G.b i (upd i t ω))))) ∂(μ σ ρ k)
/-- Its expected payment. -/
noncomputable def Rule.Pg (g : ℝ → ℝ) (i : Fin (k+1)) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (G.Q i (upd i t ω)
      (Function.update (G.bids (upd i t ω)) i (g (G.b i (upd i t ω))))
    * g (G.b i (upd i t ω))) ∂(μ σ ρ k)

/-- **No regret against fixed bids**: for every bid `d ≥ 0`, almost every type does not gain by
bidding `d` instead of following, the tie rule applied to the new bid.  Written without
subtraction: `v W_d - P_d ≤ v W - P`. -/
def Rule.NFR (v : ℝ → ℝ) : Prop :=
  ∀ i, ∀ d : ℝ, 0 ≤ d → ∀ᵐ t ∂τ,
    ENNReal.ofReal (v t) * G.Wg σ ρ (fun _ => d) i t + G.Pay σ ρ i t
      ≤ ENNReal.ofReal (v t) * G.W σ ρ i t + G.Pg σ ρ (fun _ => d) i t

lemma Rule.win_alone (i : Fin (k+1)) (ω) (b : Fin (k+1) → ℝ) (h : ∀ j, j ≠ i → b j < b i) :
    G.Q i ω b = 1 := by
  have z : ∀ j, j ≠ i → G.Q j ω b = 0 := by
    intro j hj
    by_contra hq
    exact absurd (G.hQw j ω b hq i) (not_le.2 (h j hj))
  have one := G.hQ1 ω b
  rwa [Finset.sum_eq_single i (fun j _ hj => z j hj) (fun h => absurd (Finset.mem_univ i) h)]
    at one

lemma Rule.win_no (i : Fin (k+1)) (ω) (b : Fin (k+1) → ℝ) (h : ∃ j, b i < b j) :
    G.Q i ω b = 0 := by
  by_contra hq
  obtain ⟨j, hj⟩ := h
  exact absurd (G.hQw i ω b hq j) (not_le.2 hj)

/-- One bidder against `k` independent rivals: if `c` depends on the own coordinate only. -/
lemma lintegral_rivals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (fm : Measurable f) (i : Fin (k+1)) (c h : Ω → ℝ≥0∞) (cr : Ω → ℝ)
    (crm : Measurable cr) (hm : Measurable h) :
    ∫⁻ x, {x : Fin (k+1) → Ω | ∀ j ∈ Finset.univ.erase i, f (x j) < cr (x i)}.indicator
        (fun x => h (x i)) x ∂(Measure.pi fun _ : Fin (k+1) => P)
      = ∫⁻ w, h w * (P {w' | f w' < cr w})^k ∂P := by
  set q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Ω) i with hq
  have mq := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) i
  set E : Set (Fin (k+1) → Ω) :=
    {x | ∀ j ∈ Finset.univ.erase i, f (x j) < cr (x i)} with hE
  have Em : MeasurableSet E := by
    have : E = ⋂ j ∈ Finset.univ.erase i, {x | f (x j) < cr (x i)} := by ext x; simp [hE]
    rw [this]
    exact (Finset.univ.erase i).measurableSet_biInter fun j _ =>
      measurableSet_lt (fm.comp (measurable_pi_apply j)) (crm.comp (measurable_pi_apply i))
  set F : (Fin (k+1) → Ω) → ℝ≥0∞ := E.indicator (fun x => h (x i)) with hF
  have Fm : Measurable F := (hm.comp (measurable_pi_apply i)).indicator Em
  have A : ∫⁻ x, F x ∂(Measure.pi fun _ : Fin (k+1) => P)
      = ∫⁻ w, ∫⁻ z, F (q.symm (w, z)) ∂(Measure.pi fun _ : Fin k => P) ∂P := by
    rw [← (mq.symm _).lintegral_comp Fm]
    exact lintegral_prod (fun z => F (q.symm z)) (Fm.comp q.symm.measurable).aemeasurable
  rw [A]
  refine lintegral_congr fun w => ?_
  have qi : ∀ z : Fin k → Ω, (q.symm (w, z)) i = w := fun z => by
    show (i.insertNth w z : Fin (k+1) → Ω) i = w
    exact Fin.insertNth_apply_same _ _ _
  have qj : ∀ (z : Fin k → Ω) (j : Fin k), (q.symm (w, z)) (i.succAbove j) = z j := fun z j => by
    show (i.insertNth w z : Fin (k+1) → Ω) (i.succAbove j) = z j
    exact Fin.insertNth_apply_succAbove _ _ _ _
  have e : ∀ z : Fin k → Ω, F (q.symm (w, z))
      = (Set.pi univ fun _ : Fin k => {w' | f w' < cr w}).indicator (fun _ => h w) z := by
    intro z
    have m : q.symm (w, z) ∈ E ↔ z ∈ Set.pi univ fun _ : Fin k => {w' | f w' < cr w} := by
      simp only [hE, mem_setOf_eq, mem_univ_pi, qi]
      constructor
      · intro c j
        have := c _ (Finset.mem_erase.2 ⟨Fin.succAbove_ne i j, Finset.mem_univ _⟩)
        rwa [qj] at this
      · intro c l hl
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hl)
        rw [qj]; exact c j
    by_cases c : q.symm (w, z) ∈ E
    · rw [hF, indicator_of_mem c, indicator_of_mem (m.1 c), qi]
    · rw [hF, indicator_of_notMem c, indicator_of_notMem (mt m.2 c)]
  simp only [e]
  rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ : Fin k =>
    measurableSet_lt fm measurable_const), Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ## Plays without ties: everything is a function of one rival's bid law -/

variable (β0 : S × (ℝ × R) → ℝ)

/-- `P(one rival's bid < c | s)`. -/
noncomputable def Fb (s : S) (c : ℝ) : ℝ := (ν ρ).real {w | β0 (s, w) < c}

lemma Fb_meas (βm : Measurable β0) : Measurable (fun p : S × ℝ => Fb ρ β0 p.1 p.2) := by
  have A : MeasurableSet {z : (S × ℝ) × (ℝ × R) | β0 (z.1.1, z.2) < z.1.2} :=
    measurableSet_lt (βm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurable_snd.comp measurable_fst)
  exact (measurable_measure_prodMk_left (ν := ν ρ) A).ennreal_toReal

lemma Fb_nonneg (s : S) (c : ℝ) : 0 ≤ Fb ρ β0 s c := measureReal_nonneg
lemma Fb_le_one (s : S) (c : ℝ) : Fb ρ β0 s c ≤ 1 := measureReal_le_one

/-- No atoms: every level is hit with probability zero. -/
def Atomless : Prop := ∀ s, ∀ c : ℝ, ∀ᵐ w ∂(ν ρ), β0 (s, w) ≠ c

lemma ae_rivals (βm : Measurable β0) (at0 : Atomless ρ β0) (i : Fin (k+1)) (s : S)
    (cr : ℝ × R → ℝ) (crm : Measurable cr)
    (h : ∀ j, j ≠ i → ∀ᵐ x ∂(π ρ k), β0 (s, x j) ≠ cr (x i)) :
    ∀ᵐ x ∂(π ρ k), ∀ j, j ≠ i → β0 (s, x j) ≠ cr (x i) := by
  refine ae_all_iff.2 fun j => ?_
  by_cases ji : j = i
  · exact ae_of_all _ fun x c => absurd ji c
  exact (h j ji).mono fun x hx _ => hx

/-- A rival does not tie with a level that depends on the own coordinate. -/
lemma ae_ne (βm : Measurable β0) (at0 : Atomless ρ β0) (i j : Fin (k+1)) (ji : j ≠ i) (s : S)
    (cr : ℝ × R → ℝ) (crm : Measurable cr) :
    ∀ᵐ x ∂(π ρ k), β0 (s, x j) ≠ cr (x i) := by
  set q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ × R) i with hq
  have mq := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => ν ρ) i
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq ji
  have m2 : MeasurableSet {p : (ℝ × R) × (Fin k → ℝ × R) | β0 (s, p.2 j') ≠ cr p.1} :=
    (measurableSet_eq_fun (βm.comp (measurable_const.prodMk
      ((measurable_pi_apply j').comp measurable_snd))) (crm.comp measurable_fst)).compl
  have A : ∀ᵐ p ∂((ν ρ).prod (Measure.pi fun _ : Fin k => ν ρ)), β0 (s, p.2 j') ≠ cr p.1 := by
    refine (Measure.ae_prod_iff_ae_ae m2).2 (ae_of_all _ fun w => ?_)
    exact (measurePreserving_eval (fun _ : Fin k => ν ρ) j').quasiMeasurePreserving.ae
      (at0 s (cr w))
  have B := mq.quasiMeasurePreserving.ae A
  refine B.mono fun x hx => ?_
  have e1 : (q x).1 = x i := rfl
  have e2 : (q x).2 j' = x j := by
    show x (i.succAbove j') = x j
    rw [hj']
  rwa [e1, e2] at hx

variable (hG : ∀ i, G.B i = β0)
include hG

/-- The win probability against `k` rivals when the own bid is `cr (own coordinate)`. -/
lemma lintegral_win (at0 : Atomless ρ β0) (βm : Measurable β0) (i : Fin (k+1))
    (cr : S × (ℝ × R) → ℝ) (crm : Measurable cr) (h : S × (ℝ × R) → ℝ≥0∞) (hm : Measurable h)
    (Q : S × (Fin (k+1) → ℝ × R) → ℝ) (Qm : Measurable Q)
    (hQ : ∀ ω : S × (Fin (k+1) → ℝ × R),
      (∀ j, j ≠ i → β0 (ω.1, ω.2 j) < cr (ω.1, ω.2 i)) → Q ω = 1)
    (hQ' : ∀ ω : S × (Fin (k+1) → ℝ × R),
      (∃ j, j ≠ i ∧ cr (ω.1, ω.2 i) < β0 (ω.1, ω.2 j)) → Q ω = 0) :
    ∫⁻ ω, ENNReal.ofReal (Q ω) * h (ω.1, ω.2 i) ∂(μ σ ρ k)
      = ∫⁻ s, ∫⁻ w, h (s, w) * ((ν ρ) {w' | β0 (s, w') < cr (s, w)})^k ∂(ν ρ) ∂σ := by
  have m1 : Measurable (fun ω : S × (Fin (k+1) → ℝ × R) =>
      ENNReal.ofReal (Q ω) * h (ω.1, ω.2 i)) :=
    Qm.ennreal_ofReal.mul (hm.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  unfold μ
  rw [lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun s => ?_
  have crs : Measurable (fun w : ℝ × R => cr (s, w)) := crm.comp measurable_prodMk_left
  have hs : Measurable (fun w : ℝ × R => h (s, w)) := hm.comp measurable_prodMk_left
  have ne : ∀ᵐ x ∂(π ρ k), ∀ j, j ≠ i → β0 (s, x j) ≠ cr (s, x i) :=
    ae_rivals ρ β0 βm at0 i s _ crs fun j ji => ae_ne ρ β0 βm at0 i j ji s _ crs
  rw [← lintegral_rivals (ν ρ) (fun w => β0 (s, w)) (βm.comp measurable_prodMk_left) i
    (fun _ => 1) (fun w => h (s, w)) (fun w => cr (s, w)) crs hs]
  refine lintegral_congr_ae (ne.mono fun x hx => ?_)
  by_cases c : x ∈ {x : Fin (k+1) → ℝ × R |
      ∀ j ∈ Finset.univ.erase i, β0 (s, x j) < cr (s, x i)}
  · have : Q (s, x) = 1 := hQ (s, x) fun j ji =>
      c j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩)
    show ENNReal.ofReal (Q (s, x)) * h (s, x i) = _
    rw [this, indicator_of_mem c, ENNReal.ofReal_one, one_mul]
  · have : Q (s, x) = 0 := by
      refine hQ' (s, x) ?_
      simp only [mem_setOf_eq, not_forall] at c
      obtain ⟨j, hj, c⟩ := c
      have ji := Finset.ne_of_mem_erase hj
      exact ⟨j, ji, lt_of_le_of_ne (not_lt.1 c) (hx j ji).symm⟩
    show ENNReal.ofReal (Q (s, x)) * h (s, x i) = _
    rw [this, indicator_of_notMem c, ENNReal.ofReal_zero, zero_mul]

omit hG in
lemma upd_meas_t (i : Fin (k+1)) (t : ℝ) :
    Measurable (fun ω : S × (Fin (k+1) → ℝ × R) => upd i t ω) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact measurable_const.prodMk (((measurable_pi_apply j).comp measurable_snd).snd)
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd

omit hG in
lemma bids_meas : Measurable G.bids :=
  measurable_pi_iff.2 fun j => (G.hBm j).comp
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

/-- With no ties: the win probability and payment of type `t` against fixed bid and following. -/
lemma formulas (at0 : Atomless ρ β0) (βm : Measurable β0) (i : Fin (k+1)) (t d : ℝ) (d0 : 0 ≤ d) :
    G.W σ ρ i t = ∫⁻ s, ∫⁻ r, ENNReal.ofReal ((Fb ρ β0 s (β0 (s, (t, r))))^k) ∂ρ ∂σ ∧
    G.Pay σ ρ i t = ∫⁻ s, ∫⁻ r, ENNReal.ofReal (β0 (s, (t, r)))
      * ENNReal.ofReal ((Fb ρ β0 s (β0 (s, (t, r))))^k) ∂ρ ∂σ ∧
    G.Wg σ ρ (fun _ => d) i t = ∫⁻ s, ENNReal.ofReal ((Fb ρ β0 s d)^k) ∂σ ∧
    G.Pg σ ρ (fun _ => d) i t = ENNReal.ofReal d * G.Wg σ ρ (fun _ => d) i t := by
  have um := upd_meas_t (S := S) (R := R) i t
  have F : ∀ s c, ((ν ρ) {w' | β0 (s, w') < c})^k = ENNReal.ofReal ((Fb ρ β0 s c)^k) := by
    intro s c
    rw [ENNReal.ofReal_pow (Fb_nonneg ρ β0 s c)]
    unfold Fb
    rw [ofReal_measureReal]
  have toρ : ∀ f : R → ℝ≥0∞, Measurable f → ∫⁻ w, f w.2 ∂(ν ρ) = ∫⁻ r, f r ∂ρ := by
    intro f fm
    have mp : MeasurePreserving (Prod.snd : ℝ × R → R) (ν ρ) ρ := by
      unfold ν; exact measurePreserving_snd
    exact mp.lintegral_comp fm
  have upb : ∀ ω : S × (Fin (k+1) → ℝ × R), ∀ j, j ≠ i →
      G.bids (upd i t ω) j = β0 (ω.1, ω.2 j) := by
    intro ω j ji
    show G.B j (ω.1, Function.update ω.2 i _ j) = _
    rw [Function.update_of_ne ji, hG]
  have own : ∀ ω : S × (Fin (k+1) → ℝ × R),
      G.bids (upd i t ω) i = β0 (ω.1, (t, (ω.2 i).2)) := by
    intro ω
    show G.B i (ω.1, Function.update ω.2 i _ i) = _
    rw [Function.update_self, hG]
  set cr : S × (ℝ × R) → ℝ := fun p => β0 (p.1, (t, p.2.2)) with hcr
  have crm : Measurable cr :=
    βm.comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
  set Q : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω => G.Q i (upd i t ω) (G.bids (upd i t ω)) with hQ
  have Qm : Measurable Q := (G.hQm i).comp (um.prodMk ((bids_meas G).comp um))
  have q1 : ∀ ω : S × (Fin (k+1) → ℝ × R),
      (∀ j, j ≠ i → β0 (ω.1, ω.2 j) < cr (ω.1, ω.2 i)) → Q ω = 1 := by
    intro ω h
    refine G.win_alone i _ _ fun j ji => ?_
    rw [upb ω j ji, own ω]; exact h j ji
  have q0 : ∀ ω : S × (Fin (k+1) → ℝ × R),
      (∃ j, j ≠ i ∧ cr (ω.1, ω.2 i) < β0 (ω.1, ω.2 j)) → Q ω = 0 := by
    rintro ω ⟨j, ji, h⟩
    refine G.win_no i _ _ ⟨j, ?_⟩
    rw [upb ω j ji, own ω]; exact h
  have Fm : Measurable (fun p : S × R => Fb ρ β0 p.1 (β0 (p.1, (t, p.2)))) :=
    (Fb_meas ρ β0 βm).comp (measurable_fst.prodMk
      (βm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
  refine ⟨?_, ?_, ?_⟩
  · have := lintegral_win G σ ρ β0 hG at0 βm i cr crm (fun _ => 1) measurable_const Q Qm q1 q0
    simp only [mul_one, one_mul] at this
    unfold Rule.W
    rw [this]
    refine lintegral_congr fun s => ?_
    simp only [F]
    exact toρ (fun r => ENNReal.ofReal ((Fb ρ β0 s (β0 (s, (t, r))))^k))
      ((Fm.comp measurable_prodMk_left).pow_const k).ennreal_ofReal
  · have := lintegral_win G σ ρ β0 hG at0 βm i cr crm (fun p => ENNReal.ofReal (cr p))
      crm.ennreal_ofReal Q Qm q1 q0
    have e : G.Pay σ ρ i t = ∫⁻ ω, ENNReal.ofReal (Q ω) * ENNReal.ofReal (cr (ω.1, ω.2 i))
        ∂(μ σ ρ k) := by
      unfold Rule.Pay
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_mul (G.hQ0 _ _ _)]
      congr 2
      exact own ω
    rw [e, this]
    refine lintegral_congr fun s => ?_
    simp only [F]
    refine toρ (fun r => ENNReal.ofReal (β0 (s, (t, r)))
      * ENNReal.ofReal ((Fb ρ β0 s (β0 (s, (t, r))))^k)) ?_
    exact (βm.comp (measurable_const.prodMk (measurable_const.prodMk
      measurable_id))).ennreal_ofReal.mul
      ((Fm.comp measurable_prodMk_left).pow_const k).ennreal_ofReal
  · set Qd : S × (Fin (k+1) → ℝ × R) → ℝ := fun ω =>
      G.Q i (upd i t ω) (Function.update (G.bids (upd i t ω)) i d) with hQd
    have bm : Measurable (fun ω => Function.update (G.bids (upd i t ω)) i d) := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact measurable_const
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp ((bids_meas G).comp um)
    have Qdm : Measurable Qd := (G.hQm i).comp (um.prodMk bm)
    have W : G.Wg σ ρ (fun _ => d) i t = ∫⁻ s, ENNReal.ofReal ((Fb ρ β0 s d)^k) ∂σ := by
      have := lintegral_win G σ ρ β0 hG at0 βm i (fun _ => d) measurable_const (fun _ => 1)
        measurable_const Qd Qdm
        (fun ω h => G.win_alone i _ _ fun j ji => by
          rw [Function.update_self, Function.update_of_ne ji, upb ω j ji]; exact h j ji)
        (fun ω ⟨j, ji, h⟩ => G.win_no i _ _ ⟨j, by
          rw [Function.update_self, Function.update_of_ne ji, upb ω j ji]; exact h⟩)
      simp only [mul_one, one_mul] at this
      unfold Rule.Wg
      rw [this]
      refine lintegral_congr fun s => ?_
      rw [lintegral_const, measure_univ, mul_one, F]
    refine ⟨W, ?_⟩
    unfold Rule.Pg Rule.Wg
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_mul (G.hQ0 _ _ _), mul_comm]

/-- **Reduction.** For a play without ties with bounded bids, no regret against fixed bids is one
real inequality per type and bid. -/
lemma nfr_of (at0 : Atomless ρ β0) (βm : Measurable β0) (C : ℝ) (βC : ∀ p, β0 p ≤ C)
    {v : ℝ → ℝ} (v0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ v t)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∀ d : ℝ, 0 ≤ d →
      (v t - d) * ∫ s, (Fb ρ β0 s d)^k ∂σ
        ≤ ∫ s, ∫ r, (v t - β0 (s, (t, r))) * (Fb ρ β0 s (β0 (s, (t, r))))^k ∂ρ ∂σ) :
    G.NFR σ ρ v := by
  intro i d d0
  have types : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [types] with t tm
  obtain ⟨eW, eP, eWd, ePd⟩ := formulas G σ ρ β0 hG at0 βm i t d d0
  have β00 : ∀ p, 0 ≤ β0 p := fun p => (hG i) ▸ G.hB0 i p
  have C0 : 0 ≤ C := by
    have : Nonempty (S × (Fin (k+1) → ℝ × R)) := nonempty_of_isProbabilityMeasure (μ σ ρ k)
    obtain ⟨ω⟩ := this
    exact (β00 _).trans (βC (ω.1, ω.2 i))
  set W : S × R → ℝ := fun p => (Fb ρ β0 p.1 (β0 (p.1, (t, p.2))))^k with hW
  set b : S × R → ℝ := fun p => β0 (p.1, (t, p.2)) with hb
  have bm : Measurable b :=
    βm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have Wm : Measurable W := ((Fb_meas ρ β0 βm).comp (measurable_fst.prodMk bm)).pow_const k
  have W0 : ∀ p, 0 ≤ W p := fun p => pow_nonneg (Fb_nonneg ρ β0 _ _) _
  have W1 : ∀ p, W p ≤ 1 := fun p => pow_le_one₀ (Fb_nonneg ρ β0 _ _) (Fb_le_one ρ β0 _ _)
  have Wi : Integrable W (σ.prod ρ) := Integrable.of_bound Wm.aestronglyMeasurable 1
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (W0 p)]; exact W1 p)
  have bWi : Integrable (fun p => b p * W p) (σ.prod ρ) := by
    refine Integrable.of_bound (bm.mul Wm).aestronglyMeasurable C (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (β00 _) (W0 p))]
    exact (mul_le_of_le_one_right (β00 _) (W1 p)).trans (βC _)
  set H : ℝ := ∫ s, (Fb ρ β0 s d)^k ∂σ with hH
  have Hm : Measurable (fun s => (Fb ρ β0 s d)^k) :=
    ((Fb_meas ρ β0 βm).comp (measurable_id.prodMk measurable_const)).pow_const k
  have Hi : Integrable (fun s => (Fb ρ β0 s d)^k) σ := Integrable.of_bound Hm.aestronglyMeasurable
    1 (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Fb_nonneg ρ β0 _ _) _)]
      exact pow_le_one₀ (Fb_nonneg ρ β0 _ _) (Fb_le_one ρ β0 _ _))
  have H0 : 0 ≤ H := integral_nonneg fun s => pow_nonneg (Fb_nonneg ρ β0 _ _) _
  -- the four numbers
  have W' : G.W σ ρ i t = ENNReal.ofReal (∫ p, W p ∂(σ.prod ρ)) := by
    rw [eW, ofReal_integral_eq_lintegral_ofReal Wi (ae_of_all _ W0),
      lintegral_prod _ Wm.ennreal_ofReal.aemeasurable]
  have P' : G.Pay σ ρ i t = ENNReal.ofReal (∫ p, b p * W p ∂(σ.prod ρ)) := by
    rw [eP, ofReal_integral_eq_lintegral_ofReal bWi
        (ae_of_all _ fun p => mul_nonneg (β00 _) (W0 p)),
      lintegral_prod _ (show Measurable (fun p => b p * W p) from bm.mul Wm).ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun s => lintegral_congr fun r => ?_
    exact (ENNReal.ofReal_mul (β00 _)).symm
  have Wd' : G.Wg σ ρ (fun _ => d) i t = ENNReal.ofReal H := by
    rw [eWd, ofReal_integral_eq_lintegral_ofReal Hi
      (ae_of_all _ fun s => pow_nonneg (Fb_nonneg ρ β0 _ _) _)]
  have main := h t tm d d0
  have e : ∫ s, ∫ r, (v t - β0 (s, (t, r))) * (Fb ρ β0 s (β0 (s, (t, r))))^k ∂ρ ∂σ
      = v t * (∫ p, W p ∂(σ.prod ρ)) - ∫ p, b p * W p ∂(σ.prod ρ) := by
    have I : Integrable (fun p => (v t - b p) * W p) (σ.prod ρ) := by
      refine ((Wi.const_mul (v t)).sub bWi).congr (ae_of_all _ fun p => ?_)
      simp only [Pi.sub_apply]; ring
    rw [← integral_const_mul, ← integral_sub (Wi.const_mul _) bWi]
    refine Eq.trans (integral_prod _ I).symm ?_
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [e] at main
  have A0 : 0 ≤ ∫ p, W p ∂(σ.prod ρ) := integral_nonneg W0
  have B0 : 0 ≤ ∫ p, b p * W p ∂(σ.prod ρ) := integral_nonneg fun p => mul_nonneg (β00 _) (W0 p)
  rw [ePd, Wd', W', P', ← ENNReal.ofReal_mul (v0 t tm), ← ENNReal.ofReal_mul (v0 t tm),
    ← ENNReal.ofReal_mul d0, ← ENNReal.ofReal_add (mul_nonneg (v0 t tm) H0) B0,
    ← ENNReal.ofReal_add (mul_nonneg (v0 t tm) A0) (mul_nonneg d0 H0)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end Model
end B88c
/-! ## Log-concave values and the weights (3.1) -/

section Weights
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace B77D

/-- Equilibrium bid with `k` rivals (the same formula as `B73.beta`). -/
def bet (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t^k * ∫ r in Ioo 0 t, r^(k-1) * v r

/-- Values: `v` the (right continuous) quantile function of an atomless law with finite mean,
`a = v(0+)`, strictly increasing. -/
structure JC (v : ℝ → ℝ) (a : ℝ) : Prop where
  a0 : 0 ≤ a
  meas : Measurable v
  rc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousWithinAt v (Ici t) t
  mono : StrictMonoOn v (Ioo 0 1)
  lim : Tendsto v (𝓝[>] 0) (𝓝 a)
  int : IntegrableOn v (Ioo 0 1)

namespace JC

variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k)

include hv in
lemma a_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : a < v t := by
  have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ht.1, (half_lt_self ht.1).trans ht.2⟩
  have : a ≤ v (t/2) := by
    refine le_of_tendsto hv.lim ?_
    filter_upwards [Ioo_mem_nhdsGT h2.1] with s hs
    exact (hv.mono ⟨hs.1, hs.2.trans h2.2⟩ h2 hs.2).le
  exact this.trans_lt (hv.mono h2 ht (half_lt_self ht.1))

/-! ### The equilibrium bid -/

include hv in
lemma intg {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    IntegrableOn (fun r => r^n * v r) (Ioo 0 t) := by
  have i : IntegrableOn v (Ioo 0 t) := hv.int.mono_set (Ioo_subset_Ioo le_rfl ht.2)
  refine Integrable.bdd_mul (c := 1) i (measurable_id.pow_const _).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
  show ‖r^n‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le _)]
  exact pow_le_one₀ hr.1.le (hr.2.le.trans ht.2)

include hk in
lemma int_pow {t : ℝ} (ht : 0 ≤ t) : ∫ r in Ioo 0 t, r^(k-1) = t^k / k := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_pow,
    Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero]
  have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
  rw [this]

include hk in
lemma int_const {t c : ℝ} (ht : 0 < t) : (k:ℝ) / t^k * ∫ r in Ioo 0 t, r^(k-1) * c = c := by
  rw [integral_mul_const, int_pow hk ht.le]
  have : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have : t^k ≠ 0 := pow_ne_zero _ ht.ne'
  field_simp

lemma ipow {t : ℝ} : IntegrableOn (fun r : ℝ => r^(k-1)) (Ioo 0 t) :=
  ((continuous_pow _).integrableOn_Icc (a := 0) (b := t)).mono_set Ioo_subset_Icc_self

include hv hk in
lemma bet_lt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : bet v k t < v t := by
  have c : (0:ℝ) < (k:ℝ) / t^k := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    have := pow_pos ht.1 k
    positivity
  have h2 : t/2 < t := half_lt_self ht.1
  have i := hv.intg ⟨ht.1, ht.2.le⟩ (k-1)
  have ic : IntegrableOn (fun r => r^(k-1) * v t) (Ioo 0 t) := (ipow (k := k)).mul_const _
  have pos : 0 < ∫ r in Ioo 0 t, (r^(k-1) * v t - r^(k-1) * v r) := by
    have nn : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) t)), 0 ≤ r^(k-1) * v t - r^(k-1) * v r := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => sub_nonneg.2 ?_
      exact mul_le_mul_of_nonneg_left (hv.mono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2).le
        (pow_nonneg hr.1.le _)
    have s : Integrable (fun r => r^(k-1) * v t - r^(k-1) * v r) (volume.restrict (Ioo 0 t)) :=
      ic.sub i
    rw [integral_pos_iff_support_of_nonneg_ae nn s]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (0:ℝ) t ⊆ Function.support _ ∩ Ioo 0 t from
      fun r hr => ⟨?_, hr⟩) |>.trans (Measure.le_restrict_apply _ _))
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith [ht.1])
    · refine ne_of_gt (sub_pos.2 ?_)
      exact mul_lt_mul_of_pos_left (hv.mono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2) (pow_pos hr.1 _)
  rw [integral_sub ic i] at pos
  have := mul_pos c pos
  rw [mul_sub, int_const hk ht.1] at this
  unfold bet; linarith

include hv hk in
lemma bet_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hc : ContinuousAt v t) :
    HasDerivAt (bet v k) (k * (v t - bet v k t) / t) t := by
  have ii : IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2 (hv.intg ⟨ht.1, ht.2.le⟩ _)
  have ca : ContinuousAt (fun r => r^(k-1) * v r) t :=
    (continuousAt_id.pow _).mul hc
  have sm : StronglyMeasurableAtFilter (fun r => r^(k-1) * v r) (𝓝 t) volume :=
    ((measurable_id.pow_const _).mul hv.meas).stronglyMeasurable.stronglyMeasurableAtFilter
  have F := intervalIntegral.integral_hasDerivAt_right ii sm ca
  have P : HasDerivAt (fun x : ℝ => (k:ℝ) / x^k) (-(k:ℝ) * k / t^(k+1)) t := by
    have h := ((hasDerivAt_pow k t).inv (pow_ne_zero _ ht.1.ne')).const_mul (k:ℝ)
    have e : (fun x : ℝ => (k:ℝ) * (x^k)⁻¹) = fun x => (k:ℝ) / x^k := by
      funext x; rw [div_eq_mul_inv]
    rw [show ((fun x : ℝ => x^k)⁻¹) = fun x => (x^k)⁻¹ from rfl, e] at h
    refine h.congr_deriv ?_
    have : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have t1 : t^(k-1) ≠ 0 := pow_ne_zero _ ht.1.ne'
    have t0 := ht.1.ne'
    have e1 : t^(k+1) = t^(k-1) * t * t := by rw [pow_succ, this]
    rw [this, e1]; field_simp
  have G := P.mul F
  have e : bet v k =ᶠ[𝓝 t] fun x => (k:ℝ) / x^k * ∫ r in (0:ℝ)..x, r^(k-1) * v r := by
    filter_upwards [Ioi_mem_nhds ht.1] with x hx
    unfold bet
    rw [intervalIntegral.integral_of_le (le_of_lt hx), integral_Ioc_eq_integral_Ioo]
  refine (G.congr_of_eventuallyEq e).congr_deriv ?_
  have b : bet v k t = (k:ℝ) / t^k * ∫ r in (0:ℝ)..t, r^(k-1) * v r := e.self_of_nhds
  rw [b]
  have : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have t1 : t^(k-1) ≠ 0 := pow_ne_zero _ ht.1.ne'
  have := ht.1.ne'
  rw [pow_succ, ‹t^k = _›]; field_simp
  ring

include hv hk in
lemma bet_mono : StrictMonoOn (bet v k) (Ioo 0 1) := by
  intro s hs t ht h
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have sk := pow_pos hs.1 k
  have tk := pow_pos ht.1 k
  -- `t^k β t - s^k β s = k ∫_s^t r^(k-1) v ≥ v s (t^k - s^k)`
  have e : ∀ u ∈ Ioo (0:ℝ) 1, u^k * bet v k u = k * ∫ r in (0:ℝ)..u, r^(k-1) * v r := by
    intro u hu
    unfold bet
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
    have := (pow_pos hu.1 k).ne'
    field_simp
  have ii : ∀ u ∈ Ioo (0:ℝ) 1, IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 u :=
    fun u hu => (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1.le).2
      (hv.intg ⟨hu.1, hu.2.le⟩ _)
  have ist : IntervalIntegrable (fun r => r^(k-1) * v r) volume s t :=
    (ii s hs).symm.trans (ii t ht)
  have low : (∫ r in s..t, r^(k-1) * v s) ≤ ∫ r in s..t, r^(k-1) * v r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo h.le
      (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) ist fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (hv.mono hs ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩ hr.1).le
      (pow_nonneg (hs.1.trans hr.1).le _)
  have val : ∫ r in s..t, r^(k-1) * v s = (t^k - s^k)/k * v s := by
    rw [intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hk]
    have : ((k-1 : ℕ):ℝ) + 1 = k := by rw [Nat.cast_sub hk]; push_cast; ring
    rw [this]
  rw [val] at low
  have split := intervalIntegral.integral_add_adjacent_intervals (ii s hs) ist
  have low' := mul_le_mul_of_nonneg_left low k0.le
  have c : (k:ℝ) * ((t^k - s^k)/k * v s) = (t^k - s^k) * v s := by
    field_simp
  rw [c] at low'
  have pw : s^k < t^k := pow_lt_pow_left₀ h hs.1.le (by omega)
  have bs := hv.bet_lt hk hs
  have m := mul_lt_mul_of_pos_left bs (sub_pos.2 pw)
  have : t^k * bet v k s < t^k * bet v k t := by
    rw [e t ht, ← split, mul_add, ← e s hs]
    nlinarith
  exact lt_of_mul_lt_mul_left this tk.le

include hv hk in
lemma bet_cont : ContinuousOn (bet v k) (Ioo 0 1) := by
  intro t ht
  have ii : IntegrableOn (fun r => r^(k-1) * v r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hv.intg ⟨one_pos, le_rfl⟩ _
  have c := intervalIntegral.continuousOn_primitive_interval ii
  rw [uIcc_of_le zero_le_one] at c
  have c' : ContinuousAt (fun x => ∫ r in (0:ℝ)..x, r^(k-1) * v r) t :=
    c.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have p : ContinuousAt (fun x : ℝ => (k:ℝ) / x^k) t :=
    continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ ht.1.ne')
  refine ((p.mul c').congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds ht.1] with x hx
  unfold bet
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_of_le (le_of_lt hx), integral_Ioc_eq_integral_Ioo]

end JC
end B77D
end
end Weights

section AnalyticD
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B77D

/-- A monotone sandwich determines the increment. -/
lemma sandwich_integral {F r : ℝ → ℝ} {p q : ℝ} (pq : p ≤ q) (ra : AntitoneOn r (Icc p q))
    (h : ∀ z ∈ Icc p q, ∀ w ∈ Icc p q, z ≤ w → (w - z) * r w ≤ F w - F z ∧
      F w - F z ≤ (w - z) * r z) : F q - F p = ∫ z in p..q, r z := by
  have ri : ∀ z ∈ Icc p q, ∀ w ∈ Icc p q, IntervalIntegrable r volume z w := by
    intro z hz w hw
    exact (ra.mono (uIcc_subset_Icc hz hw)).intervalIntegrable
  have bound : ∀ n : ℕ, |F q - F p - ∫ z in p..q, r z| ≤ (q-p)/(n+1) * (r p - r q) := by
    intro n
    set d : ℝ := (q-p)/(n+1) with hd
    have d0 : 0 ≤ d := div_nonneg (sub_nonneg.2 pq) (by positivity)
    set x : ℕ → ℝ := fun i => p + i * d with hx
    have xn : x (n+1) = q := by
      simp only [hx, hd]; push_cast; field_simp; ring
    have x0 : x 0 = p := by simp [hx]
    have mem : ∀ i ≤ n+1, x i ∈ Icc p q := by
      intro i hi
      have : (i:ℝ) * d ≤ ((n+1 : ℕ):ℝ) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) d0
      constructor
      · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) d0
        simp only [hx]; linarith
      · rw [← xn]; simp only [hx]; linarith
    have ind : ∀ m ≤ n+1, |F (x m) - F p - ∫ z in p..(x m), r z| ≤ d * (r p - r (x m)) := by
      intro m
      induction m with
      | zero => intro _; rw [x0]; simp
      | succ m ih =>
        intro hm
        have m1 := mem m (by omega)
        have m2 := mem (m+1) hm
        have step : x (m+1) - x m = d := by simp only [hx]; push_cast; ring
        have le : x m ≤ x (m+1) := by linarith
        have pI : p ∈ Icc p q := ⟨le_rfl, pq⟩
        have S := h _ m1 _ m2 le
        rw [step] at S
        have I1 : d * r (x (m+1)) ≤ ∫ z in (x m)..(x (m+1)), r z := by
          have := intervalIntegral.integral_mono_on le intervalIntegrable_const (ri _ m1 _ m2)
            (f := fun _ => r (x (m+1))) fun z hz =>
              ra ⟨m1.1.trans hz.1, hz.2.trans m2.2⟩ m2 hz.2
          rwa [intervalIntegral.integral_const, step, smul_eq_mul] at this
        have I2 : ∫ z in (x m)..(x (m+1)), r z ≤ d * r (x m) := by
          have := intervalIntegral.integral_mono_on le (ri _ m1 _ m2) intervalIntegrable_const
            (g := fun _ => r (x m)) fun z hz =>
              ra m1 ⟨m1.1.trans hz.1, hz.2.trans m2.2⟩ hz.1
          rwa [intervalIntegral.integral_const, step, smul_eq_mul] at this
        rw [← intervalIntegral.integral_add_adjacent_intervals (ri _ pI _ m1) (ri _ m1 _ m2)]
        have a := abs_le.1 (ih (by omega))
        rw [abs_le]
        constructor <;> nlinarith [a.1, a.2, S.1, S.2]
    have := ind (n+1) le_rfl
    rwa [xn] at this
  have lim : Tendsto (fun n : ℕ => (q-p)/(n+1) * (r p - r q)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (q-p)).mul_const (r p - r q)
    rw [mul_zero, zero_mul] at this
    exact this.congr fun n => by ring
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds lim bound
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

namespace JC

variable {v : ℝ → ℝ} {a : ℝ} (hv : JC v a) {k : ℕ} (hk : 1 ≤ k)

include hv hk in
lemma bet_le_low (hz : a < z) : ∃ u ∈ Ioo (0:ℝ) 1, bet v k u ≤ z := by
  have e1 : ∀ᶠ s in 𝓝[>] (0:ℝ), v s < z := hv.lim.eventually (gt_mem_nhds hz)
  have e2 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨u, h1, h2⟩ := (e1.and e2).exists
  exact ⟨u, h2, (hv.bet_lt hk h2).le.trans h1.le⟩

variable {t : ℝ}


include hv hk in
lemma a_le_bet {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : a ≤ bet v k t := by
  have i := hv.intg ⟨ht.1, ht.2.le⟩ (k-1)
  have ic : IntegrableOn (fun r => r^(k-1) * a) (Ioo 0 t) := (ipow (k := k)).mul_const _
  have le : ∫ r in Ioo 0 t, r^(k-1) * a ≤ ∫ r in Ioo 0 t, r^(k-1) * v r := by
    refine setIntegral_mono_on ic i measurableSet_Ioo fun r hr => ?_
    exact mul_le_mul_of_nonneg_left (hv.a_lt ⟨hr.1, hr.2.trans ht.2⟩).le (pow_nonneg hr.1.le _)
  have := mul_le_mul_of_nonneg_left le (show (0:ℝ) ≤ (k:ℝ)/t^k from
    div_nonneg (Nat.cast_nonneg k) (pow_nonneg ht.1.le k))
  rwa [int_const hk ht.1] at this

include hv hk in
lemma bet_cont_Ioc : ContinuousOn (bet v k) (Ioc 0 1) := by
  intro t ht
  have ii : IntegrableOn (fun r => r^(k-1) * v r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hv.intg ⟨one_pos, le_rfl⟩ _
  have c := intervalIntegral.continuousOn_primitive_interval ii
  rw [uIcc_of_le zero_le_one] at c
  have c' : ContinuousWithinAt (fun x => ∫ r in (0:ℝ)..x, r^(k-1) * v r) (Ioc 0 1) t :=
    (c t ⟨ht.1.le, ht.2⟩).mono Ioc_subset_Icc_self
  have p : ContinuousWithinAt (fun x : ℝ => (k:ℝ) / x^k) (Ioc 0 1) t :=
    (continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ ht.1.ne')).continuousWithinAt
  have e : ∀ x ∈ Ioc (0:ℝ) 1, bet v k x = (k:ℝ) / x^k * ∫ r in (0:ℝ)..x, r^(k-1) * v r := by
    intro x hx
    unfold bet
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  exact (p.mul c').congr e (e t ht)

include hv hk in
/-- `B = β 1` is above `β t`. -/
lemma bet_lt_one {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : bet v k t < bet v k 1 := by
  set s := (t+1)/2 with hs
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨by have := ht.1; positivity, by have := ht.2; linarith⟩
  have ts : t < s := by have := ht.2; rw [hs]; linarith
  refine (hv.bet_mono hk ht sI ts).trans_le ?_
  have c : Tendsto (bet v k) (𝓝[<] 1) (𝓝 (bet v k 1)) := by
    have := (hv.bet_cont_Ioc hk) 1 ⟨one_pos, le_rfl⟩
    have h := this.mono (show Ioo (0:ℝ) 1 ⊆ Ioc 0 1 from Ioo_subset_Ioc_self)
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT one_pos] at h
  refine ge_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsLT sI.2] with u hu
  exact (hv.bet_mono hk sI ⟨sI.1.trans hu.1, hu.2⟩ hu.1).le

include hv hk in
lemma bet_deriv_right {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (bet v k) (k / t * (v t - bet v k t)) (Ioi t) t := by
  have t0 := ht.1
  have ii : IntervalIntegrable (fun r => r^(k-1) * v r) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le t0.le).2 (hv.intg ⟨t0, ht.2.le⟩ _)
  have mem : Ioo (0:ℝ) 1 ∈ 𝓝[Ioi t] t := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds t0 ht.2)
  have dF : HasDerivWithinAt (fun x => ∫ r in (0:ℝ)..x, r^(k-1) * v r) (t^(k-1) * v t) (Ici t) t := by
    refine intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi t) ii
      ⟨_, mem, ((measurable_id.pow_const _).mul hv.meas).aestronglyMeasurable⟩ ?_
    refine Tendsto.mono_left (Tendsto.mul ?_ ((hv.rc t ht).mono Ioi_subset_Ici_self)) inf_le_left
    exact (continuous_pow (k-1)).continuousAt.mono_left nhdsWithin_le_nhds
  have dp : HasDerivAt (fun x : ℝ => (k:ℝ) / x^k) (-(k * (k * t^(k-1))) / (t^k)^2) t := by
    have := (hasDerivAt_const t (k:ℝ)).div (hasDerivAt_pow k t) (pow_ne_zero _ t0.ne')
    refine this.congr_deriv ?_
    ring
  have d := (dp.hasDerivWithinAt (s := Ioi t)).mul (dF.mono Ioi_subset_Ici_self)
  have e : ∀ x, 0 < x → bet v k x = (k:ℝ) / x^k * ∫ r in (0:ℝ)..x, r^(k-1) * v r := by
    intro x hx
    unfold bet
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
  have d' := d.congr_of_eventuallyEq (f₁ := bet v k)
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : t < x); exact e x (t0.trans hx))
    (e t t0)
  refine d'.congr_deriv ?_
  have p : t^k = t^(k-1) * t := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [e t t0, p]
  have := (pow_pos t0 (k-1)).ne'
  field_simp
  ring

/-- `β'`. -/
def gg' (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t * (v t - bet v k t)

include hv hk in
lemma gg_ii {s t : ℝ} (s0 : 0 < s) (st : s ≤ t) (t1 : t ≤ 1) :
    IntervalIntegrable (gg' v k) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le st]
  have sub : Ioo s t ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo s0.le t1
  have cb : ContinuousOn (bet v k) (Icc s t) :=
    (hv.bet_cont_Ioc hk).mono fun u hu => ⟨s0.trans_le hu.1, hu.2.trans t1⟩
  have bi : IntegrableOn (bet v k) (Ioo s t) :=
    (cb.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have vi : IntegrableOn v (Ioo s t) := hv.int.mono_set sub
  have i : IntegrableOn (fun u => v u - bet v k u) (Ioo s t) := vi.sub bi
  refine Integrable.bdd_mul i (c := k/s) (measurable_const.div measurable_id).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  have u0 : 0 < u := s0.trans hu.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) s0 hu.1.le

include hv hk in
/-- `β` is the integral of `β'`. -/
lemma bet_ftc {s t : ℝ} (s0 : 0 < s) (st : s ≤ t) (t1 : t ≤ 1) :
    ∫ u in s..t, gg' v k u = bet v k t - bet v k s := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le st
    ((hv.bet_cont_Ioc hk).mono fun u hu => ⟨s0.trans_le hu.1, hu.2.trans t1⟩)
    (fun u hu => hv.bet_deriv_right hk ⟨s0.trans hu.1, hu.2.trans_le t1⟩) (hv.gg_ii hk s0 st t1)

include hv hk in
/-- Every level between `a` and `B` is an equilibrium bid. -/
lemma bet_surj {c : ℝ} (ac : a < c) (cB : c < bet v k 1) : ∃ t ∈ Ioo (0:ℝ) 1, bet v k t = c := by
  obtain ⟨u, hu, bu⟩ := hv.bet_le_low hk ac
  have cont : ContinuousOn (bet v k) (Icc u 1) :=
    (hv.bet_cont_Ioc hk).mono fun x hx => ⟨hu.1.trans_le hx.1, hx.2⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hu.2.le cont ⟨bu, cB.le⟩
  refine ⟨t, ⟨hu.1.trans_le ht.1, lt_of_le_of_ne ht.2 fun h => ?_⟩, e⟩
  rw [h] at e; exact cB.ne' e

/-! ### The envelope integrals -/

end JC
end B77D
end
end AnalyticD
section Pool
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B88c
open B77D

/-- The values: `v` strictly increasing and `C^1` on `(0,1)` with positive derivative,
`v(0+) = 0`, finite mean. -/
structure Val (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  mono : StrictMonoOn v (Ioo 0 1)
  lim : Tendsto v (𝓝[>] 0) (𝓝 0)
  int : IntegrableOn v (Ioo 0 1)
  cd : ContDiffOn ℝ 1 v (Ioo 0 1)
  dpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < deriv v t

variable {v : ℝ → ℝ} {k : ℕ}

lemma Val.cont (hv : Val v) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ContinuousAt v t :=
  hv.cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)

lemma Val.jc (hv : Val v) : JC v 0 where
  a0 := le_rfl
  meas := hv.meas
  rc := fun t ht => (hv.cont ht).continuousWithinAt
  mono := hv.mono
  lim := hv.lim
  int := hv.int

lemma Val.pos (hv : Val v) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < v t := hv.jc.a_lt ht

/-! ### The equilibrium bid -/

/-- `v(r) r^(k-1)` cut off outside `(0,1)`. -/
noncomputable def vw (v : ℝ → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (Ioo (0:ℝ) 1).indicator (fun r => r^(k-1) * v r) r

/-- The equilibrium bid; equal to `bet` on `[0,1]` and measurable everywhere. -/
noncomputable def β (v : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ := k / t^k * ∫ r in Ioo 0 t, vw v k r

lemma vw_nonneg (hv : Val v) (r : ℝ) : 0 ≤ vw v k r :=
  indicator_nonneg (fun r (hr : r ∈ Ioo (0:ℝ) 1) => mul_nonneg (pow_nonneg hr.1.le _) (hv.pos hr).le) r

lemma vw_int (hv : Val v) : Integrable (vw v k) :=
  (integrable_indicator_iff measurableSet_Ioo).2 (hv.jc.intg ⟨one_pos, le_rfl⟩ _)

lemma β_eq {t : ℝ} (t1 : t ≤ 1) : β v k t = bet v k t := by
  unfold β bet
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact indicator_of_mem (show r ∈ Ioo (0:ℝ) 1 from ⟨hr.1, hr.2.trans_le t1⟩) _

lemma β_meas (hv : Val v) : Measurable (β v k) := by
  have m : Monotone (fun t => ∫ r in Ioo 0 t, vw v k r) := fun x y xy =>
    setIntegral_mono_set (vw_int hv).integrableOn (ae_of_all _ (vw_nonneg hv))
      (ae_of_all _ fun r hr => Ioo_subset_Ioo le_rfl xy hr)
  exact (measurable_const.div (measurable_id.pow_const k)).mul m.measurable

lemma β_zero (hk : 1 ≤ k) : β v k 0 = 0 := by
  unfold β; rw [Ioo_self, setIntegral_empty, mul_zero]

lemma β_pos (hv : Val v) (hk : 1 ≤ k) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) : 0 < β v k t := by
  have h2 : t/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos t0, by linarith⟩
  have h4 : t/4 ∈ Ioo (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  have l : (0:ℝ) ≤ bet v k (t/4) := hv.jc.a_le_bet hk h4
  have m := hv.jc.bet_mono hk h4 h2 (by linarith : t/4 < t/2)
  rw [β_eq t1]
  rcases t1.lt_or_eq with h | h
  · exact (l.trans_lt m).trans (hv.jc.bet_mono hk h2 ⟨t0, h⟩ (half_lt_self t0))
  · rw [h]; rw [h] at h2 m l; exact (l.trans_lt m).trans (hv.jc.bet_lt_one hk h2)

lemma β_nonneg (hv : Val v) (hk : 1 ≤ k) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 ≤ β v k t := by
  rcases t0.lt_or_eq with h | h
  · exact (β_pos hv hk h t1).le
  · rw [← h, β_zero hk]

lemma β_smono (hv : Val v) (hk : 1 ≤ k) : StrictMonoOn (β v k) (Icc 0 1) := by
  intro x hx y hy xy
  have y0 : 0 < y := hx.1.trans_lt xy
  rcases hx.1.lt_or_eq with x0 | x0
  · have xI : x ∈ Ioo (0:ℝ) 1 := ⟨x0, xy.trans_le hy.2⟩
    rw [β_eq xI.2.le, β_eq hy.2]
    rcases hy.2.lt_or_eq with h | h
    · exact hv.jc.bet_mono hk xI ⟨y0, h⟩ xy
    · rw [h]; exact hv.jc.bet_lt_one hk xI
  · rw [← x0, β_zero hk]; exact β_pos hv hk y0 hy.2

lemma β_lt (hv : Val v) (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : β v k t < v t := by
  rw [β_eq ht.2.le]; exact hv.jc.bet_lt hk ht

lemma β_surj (hv : Val v) (hk : 1 ≤ k) {c : ℝ} (c0 : 0 < c) (c1 : c < β v k 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, β v k t = c := by
  obtain ⟨t, ht, e⟩ := hv.jc.bet_surj hk c0 (by rwa [β_eq le_rfl] at c1)
  exact ⟨t, ht, (β_eq ht.2.le).trans e⟩

lemma β_small (hv : Val v) (hk : 1 ≤ k) {c : ℝ} (c0 : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), β v k t < c := by
  have : ∀ᶠ t in 𝓝[>] (0:ℝ), v t < c := hv.lim.eventually (gt_mem_nhds c0)
  filter_upwards [this, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t h1 h2
  exact (β_lt hv hk h2).trans h1

/-! ### Peaks -/

lemma v_wint (hv : Val v) {w : ℝ → ℝ} (wc : Continuous w) {s s' : ℝ} (s0 : 0 ≤ s) (ss : s ≤ s')
    (s1 : s' ≤ 1) : IntervalIntegrable (fun u => w u * v u) volume s s' := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le ss).2 ?_
  have I : IntegrableOn v (Ioo s s') := hv.int.mono_set (Ioo_subset_Ioo s0 s1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (wc.continuousOn (s := Icc s s'))
  refine Integrable.bdd_mul (c := M) I wc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => hM u (Ioo_subset_Icc_self hu))

/-- `∫ w (v t - v)` is nonnegative below `t` and nonpositive above. -/
lemma peak_up (hv : Val v) {w : ℝ → ℝ} (wc : Continuous w) {s s' t : ℝ} (s0 : 0 ≤ s)
    (ss : s ≤ s') (st : s' ≤ t) (ht : t ∈ Ioo (0:ℝ) 1) (wn : ∀ u ∈ Ioo s s', 0 ≤ w u) :
    (∫ u in s..s', w u * v u) ≤ v t * ∫ u in s..s', w u := by
  have s1 : s' ≤ 1 := st.trans ht.2.le
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ss (v_wint hv wc s0 ss s1)
    ((wc.intervalIntegrable _ _).const_mul _) fun u hu => ?_
  have uI : u ∈ Ioo (0:ℝ) 1 := ⟨s0.trans_lt hu.1, hu.2.trans_le s1⟩
  rw [mul_comm (v t)]
  exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn uI ht (hu.2.le.trans st)) (wn u hu)

lemma peak_down (hv : Val v) {w : ℝ → ℝ} (wc : Continuous w) {s s' t : ℝ} (ts : t ≤ s)
    (ss : s ≤ s') (s1 : s' ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) (wn : ∀ u ∈ Ioo s s', 0 ≤ w u) :
    v t * (∫ u in s..s', w u) ≤ ∫ u in s..s', w u * v u := by
  have s0 : 0 ≤ s := ht.1.le.trans ts
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo ss ((wc.intervalIntegrable _ _).const_mul _)
    (v_wint hv wc s0 ss s1) fun u hu => ?_
  have uI : u ∈ Ioo (0:ℝ) 1 := ⟨s0.trans_lt hu.1, hu.2.trans_le s1⟩
  rw [mul_comm (v t)]
  exact mul_le_mul_of_nonneg_left (hv.mono.monotoneOn ht uI (ts.trans hu.1.le)) (wn u hu)

/-- Payoff of type `t` when it wins exactly against types below `s` that bid `β`. -/
noncomputable def Wf (v : ℝ → ℝ) (k : ℕ) (t s : ℝ) : ℝ := (v t - β v k s) * s^k

lemma β_pow (hk : 1 ≤ k) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) :
    β v k s * s^k = ∫ u in (0:ℝ)..s, (k:ℝ) * u^(k-1) * v u := by
  rw [β_eq s1]
  unfold bet
  rw [intervalIntegral.integral_of_le s0.le, integral_Ioc_eq_integral_Ioo,
    show (fun u => (k:ℝ) * u^(k-1) * v u) = fun u => (k:ℝ) * (u^(k-1) * v u) by
      funext u; ring, integral_const_mul]
  have := (pow_pos s0 k).ne'
  field_simp

lemma int_kpow (hk : 1 ≤ k) (c s s' : ℝ) :
    ∫ u in s..s', (k:ℝ) * (c+u)^(k-1) = (c+s')^k - (c+s)^k := by
  have d : ∀ u ∈ uIcc s s', HasDerivAt (fun u => (c+u)^k) ((k:ℝ) * (c+u)^(k-1)) u := by
    intro u _
    simpa using ((hasDerivAt_id u).const_add c).fun_pow k
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((continuous_const.mul ((continuous_const.add continuous_id).pow _)).intervalIntegrable _ _)

lemma Wf_diff (hv : Val v) (hk : 1 ≤ k) (t : ℝ) {s s' : ℝ} (s0 : 0 < s) (ss : s ≤ s')
    (s1 : s' ≤ 1) :
    Wf v k t s' - Wf v k t s
      = v t * (∫ u in s..s', (k:ℝ) * u^(k-1)) - ∫ u in s..s', (k:ℝ) * u^(k-1) * v u := by
  have c : Continuous (fun u : ℝ => (k:ℝ) * u^(k-1)) := continuous_const.mul (continuous_pow _)
  have I := int_kpow hk 0 s s'
  simp only [zero_add] at I
  have A := intervalIntegral.integral_add_adjacent_intervals
    (v_wint hv c le_rfl s0.le (ss.trans s1)) (v_wint hv c s0.le ss s1)
  rw [← β_pow hk s0 (ss.trans s1), ← β_pow hk (s0.trans_le ss) s1] at A
  unfold Wf
  rw [I]; linear_combination A

lemma Wf_up (hv : Val v) (hk : 1 ≤ k) {s s' t : ℝ} (s0 : 0 < s) (ss : s ≤ s') (st : s' ≤ t)
    (ht : t ∈ Ioo (0:ℝ) 1) : Wf v k t s ≤ Wf v k t s' := by
  have c : Continuous (fun u : ℝ => (k:ℝ) * u^(k-1)) := continuous_const.mul (continuous_pow _)
  have := peak_up hv c s0.le ss st ht fun u hu =>
    mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (s0.trans hu.1).le _)
  have d := Wf_diff hv hk t s0 ss (st.trans ht.2.le)
  linarith

lemma Wf_down (hv : Val v) (hk : 1 ≤ k) {s s' t : ℝ} (ts : t ≤ s) (ss : s ≤ s') (s1 : s' ≤ 1)
    (ht : t ∈ Ioo (0:ℝ) 1) : Wf v k t s' ≤ Wf v k t s := by
  have c : Continuous (fun u : ℝ => (k:ℝ) * u^(k-1)) := continuous_const.mul (continuous_pow _)
  have s0 : 0 < s := ht.1.trans_le ts
  have := peak_down hv c ts ss s1 ht fun u hu =>
    mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (s0.trans hu.1).le _)
  have d := Wf_diff hv hk t s0 ss s1
  linarith

lemma Wf_max (hv : Val v) (hk : 1 ≤ k) {s t : ℝ} (s0 : 0 < s) (s1 : s ≤ 1)
    (ht : t ∈ Ioo (0:ℝ) 1) : Wf v k t s ≤ Wf v k t t := by
  rcases le_total s t with h | h
  · exact Wf_up hv hk s0 h le_rfl ht
  · exact Wf_down hv hk le_rfl h s1 ht

/-! ### The pool round -/

/-- Data of the pool round. -/
structure PD where
  x : ℝ
  d : ℝ
  d' : ℝ
  th : ℝ

structure PD.OK (P : PD) : Prop where
  d'0 : 0 < P.d'
  d'd : P.d' < P.d
  dx : P.d < P.x
  x1 : P.x < 1
  th0 : 0 ≤ P.th
  th1 : P.th < 1

noncomputable def PD.y0 (P : PD) : ℝ := P.x - P.d + P.d'

/-- The weight `v(u) dQ(u)^k`. -/
noncomputable def lw (v : ℝ → ℝ) (k : ℕ) (P : PD) (u : ℝ) : ℝ :=
  (k:ℝ) * (P.x - P.d + u)^(k-1) * v u

noncomputable def lnum (v : ℝ → ℝ) (k : ℕ) (P : PD) (t : ℝ) : ℝ :=
  β v k P.d' * P.y0^k + ∫ u in Ioc P.d' (min t P.d), lw v k P u

/-- The bids of the types between `d'` and `d`. -/
noncomputable def lam (v : ℝ → ℝ) (k : ℕ) (P : PD) (t : ℝ) : ℝ :=
  lnum v k P t / (P.x - P.d + t)^k

/-- The pool bid, `U` in `beta(d' U)`. -/
noncomputable def PD.U (P : PD) (t r : ℝ) : ℝ :=
  max 0 (min 1 (if r < P.th then (P.x - t)/(P.x - P.d) else (r - P.th)/(1 - P.th)))

/-- Bids in a pool round. -/
noncomputable def Bp (v : ℝ → ℝ) (k : ℕ) (P : PD) (w : ℝ × ℝ) : ℝ :=
  if w.1 ∈ Ioo (0:ℝ) 1 then
    if w.1 ≤ P.d' then β v k w.1
    else if w.1 ≤ P.d then lam v k P w.1
    else if w.1 ≤ P.x then β v k (P.d' * P.U w.1 w.2)
    else β v k w.1
  else 0

variable {P : PD}

lemma PD.OK.y00 (o : P.OK) : 0 < P.y0 := by
  unfold PD.y0; linarith [o.dx, o.d'0]
lemma PD.OK.U01 (o : P.OK) (t r : ℝ) : P.U t r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma lw_cont (P : PD) : Continuous (fun u : ℝ => (k:ℝ) * (P.x - P.d + u)^(k-1)) :=
  continuous_const.mul ((continuous_const.add continuous_id).pow _)

lemma lw_ii (hv : Val v) (o : P.OK) {s s' : ℝ} (s0 : 0 ≤ s) (ss : s ≤ s') (s1 : s' ≤ 1) :
    IntervalIntegrable (lw v k P) volume s s' := v_wint hv (lw_cont P) s0 ss s1

lemma lnum_eq (o : P.OK) {t : ℝ} (t' : P.d' ≤ t) (td : t ≤ P.d) :
    lnum v k P t = β v k P.d' * P.y0^k + ∫ u in P.d'..t, lw v k P u := by
  unfold lnum
  rw [min_eq_left td, intervalIntegral.integral_of_le t']

lemma lam_mul (hk : 1 ≤ k) (o : P.OK) {t : ℝ} (t' : P.d' ≤ t) :
    lam v k P t * (P.x - P.d + t)^k = lnum v k P t := by
  have : 0 < P.x - P.d + t := by linarith [o.dx, o.d'0]
  unfold lam
  exact div_mul_cancel₀ _ (pow_pos this k).ne'

lemma lam_d' (hk : 1 ≤ k) (o : P.OK) : lam v k P P.d' = β v k P.d' := by
  have e : P.x - P.d + P.d' = P.y0 := rfl
  unfold lam
  rw [lnum_eq o le_rfl o.d'd.le, intervalIntegral.integral_same, add_zero, e,
    mul_div_cancel_right₀ _ (pow_pos o.y00 k).ne']

lemma lnum_step (hv : Val v) (o : P.OK) {s t : ℝ} (s' : P.d' ≤ s) (st : s ≤ t) (td : t ≤ P.d) :
    lnum v k P t = lnum v k P s + ∫ u in s..t, lw v k P u := by
  have d1 : P.d ≤ 1 := (o.dx.trans o.x1).le
  rw [lnum_eq o (s'.trans st) td, lnum_eq o s' (st.trans td), add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (lw_ii hv o o.d'0.le s' ((st.trans td).trans d1))
      (lw_ii hv o (o.d'0.le.trans s') st (td.trans d1))]

/-- `Λ(t,r) = (v t - λ r) Q(r)^k` peaks at `r = t`. -/
noncomputable def Lm (v : ℝ → ℝ) (k : ℕ) (P : PD) (t r : ℝ) : ℝ :=
  v t * (P.x - P.d + r)^k - lnum v k P r

lemma Lm_up (hv : Val v) (hk : 1 ≤ k) (o : P.OK) {s r t : ℝ} (s' : P.d' ≤ s) (sr : s ≤ r)
    (rd : r ≤ P.d) (rt : r ≤ t) (ht : t ∈ Ioo (0:ℝ) 1) : Lm v k P t s ≤ Lm v k P t r := by
  have s0 : 0 ≤ s := o.d'0.le.trans s'
  have := peak_up hv (lw_cont (k := k) P) s0 sr rt ht fun u hu => by
    have : 0 ≤ P.x - P.d + u := by linarith [o.dx, hu.1]
    exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg this _)
  rw [int_kpow hk] at this
  have e := lnum_step (k := k) hv o s' sr rd
  have e' : (∫ u in s..r, lw v k P u)
      = ∫ u in s..r, (k:ℝ) * (P.x - P.d + u)^(k-1) * v u := rfl
  unfold Lm
  rw [e, e']
  linarith

lemma Lm_down (hv : Val v) (hk : 1 ≤ k) (o : P.OK) {s r t : ℝ} (s' : P.d' ≤ s) (ts : t ≤ s)
    (sr : s ≤ r) (rd : r ≤ P.d) (ht : t ∈ Ioo (0:ℝ) 1) : Lm v k P t r ≤ Lm v k P t s := by
  have r1 : r ≤ 1 := rd.trans (o.dx.trans o.x1).le
  have := peak_down hv (lw_cont (k := k) P) ts sr r1 ht fun u hu => by
    have : 0 ≤ P.x - P.d + u := by linarith [o.dx, hu.1, o.d'0]
    exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg this _)
  rw [int_kpow hk] at this
  have e := lnum_step (k := k) hv o s' sr rd
  have e' : (∫ u in s..r, lw v k P u)
      = ∫ u in s..r, (k:ℝ) * (P.x - P.d + u)^(k-1) * v u := rfl
  unfold Lm
  rw [e, e']
  linarith

lemma Lm_eq (hk : 1 ≤ k) (o : P.OK) (t : ℝ) {r : ℝ} (r' : P.d' ≤ r) :
    Lm v k P t r = (v t - lam v k P r) * (P.x - P.d + r)^k := by
  unfold Lm; rw [← lam_mul (v := v) hk o r']; ring

/-- `λ` is strictly increasing and below the value. -/
lemma lam_lt (hv : Val v) (hk : 1 ≤ k) (o : P.OK) {t : ℝ} (t' : P.d' ≤ t) (td : t ≤ P.d) :
    lam v k P t < v t := by
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨o.d'0.trans_le t', td.trans_lt (o.dx.trans o.x1)⟩
  have d'I : P.d' ∈ Ioo (0:ℝ) 1 := ⟨o.d'0, o.d'd.trans (o.dx.trans o.x1)⟩
  have L := Lm_up hv hk o le_rfl t' td le_rfl tI
  rw [Lm_eq hk o t le_rfl, Lm_eq hk o t t', lam_d' hk o] at L
  have b : β v k P.d' < v t :=
    (β_lt hv hk d'I).trans_le (hv.mono.monotoneOn d'I tI t')
  have q : 0 < P.x - P.d + t := by linarith [o.dx, o.d'0]
  have p1 : 0 < (v t - β v k P.d') * (P.x - P.d + P.d')^k :=
    mul_pos (sub_pos.2 b) (pow_pos o.y00 k)
  have := pos_of_mul_pos_left (p1.trans_le L) (pow_nonneg q.le k)
  linarith

lemma lam_mono (hv : Val v) (hk : 1 ≤ k) (o : P.OK) : StrictMonoOn (lam v k P) (Icc P.d' P.d) := by
  intro s hs t ht st
  have d1 : P.d < 1 := o.dx.trans o.x1
  have sI : s ∈ Ioo (0:ℝ) 1 := ⟨o.d'0.trans_le hs.1, hs.2.trans_lt d1⟩
  have q : 0 < P.x - P.d + s := by linarith [o.dx, o.d'0, hs.1]
  have q' : 0 < P.x - P.d + t := by linarith [o.dx, o.d'0, ht.1]
  have qq : (P.x - P.d + s)^k < (P.x - P.d + t)^k :=
    pow_lt_pow_left₀ (by linarith) q.le (by omega)
  have l := lam_lt hv hk o hs.1 hs.2
  have p := peak_down hv (lw_cont (k := k) P) (le_refl s) st.le (ht.2.trans d1.le) sI fun u hu => by
    have : 0 ≤ P.x - P.d + u := by linarith [o.dx, hu.1, o.d'0, hs.1]
    exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg this _)
  rw [int_kpow hk] at p
  have e := lnum_step (k := k) hv o hs.1 st.le ht.2
  have e' : (∫ u in s..t, lw v k P u)
      = ∫ u in s..t, (k:ℝ) * (P.x - P.d + u)^(k-1) * v u := rfl
  rw [e', ← lam_mul (v := v) hk o hs.1, ← lam_mul (v := v) hk o ht.1] at e
  have : lam v k P s * (P.x - P.d + t)^k < lam v k P t * (P.x - P.d + t)^k := by
    have h1 := mul_lt_mul_of_pos_right l (sub_pos.2 qq)
    nlinarith
  exact lt_of_mul_lt_mul_right this (pow_nonneg q'.le k)

lemma lam_low (hv : Val v) (hk : 1 ≤ k) (o : P.OK) {t : ℝ} (t' : P.d' ≤ t) (td : t ≤ P.d) :
    β v k P.d' ≤ lam v k P t := by
  rw [← lam_d' (v := v) hk o]
  exact (lam_mono hv hk o).monotoneOn ⟨le_rfl, o.d'd.le⟩ ⟨t', td⟩ t'

lemma lam_cont (hv : Val v) (hk : 1 ≤ k) (o : P.OK) : ContinuousOn (lam v k P) (Icc P.d' P.d) := by
  have d1 : P.d ≤ 1 := (o.dx.trans o.x1).le
  have I : IntervalIntegrable (lw v k P) volume P.d' P.d := lw_ii hv o o.d'0.le o.d'd.le d1
  have c : ContinuousOn (fun t => β v k P.d' * P.y0^k + ∫ u in P.d'..t, lw v k P u)
      (Icc P.d' P.d) := by
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' I (a := P.d') left_mem_uIcc
    rwa [uIcc_of_le o.d'd.le] at this
  have c2 : ContinuousOn (lnum v k P) (Icc P.d' P.d) :=
    c.congr fun t ht => lnum_eq o ht.1 ht.2
  refine c2.div ((continuous_const.add continuous_id).pow k).continuousOn fun t ht => ?_
  have : 0 < P.x - P.d + t := by linarith [o.dx, o.d'0, ht.1]
  exact (pow_pos this k).ne'

lemma lam_meas (hv : Val v) (o : P.OK) : Measurable (lam v k P) := by
  have d1 : P.d < 1 := o.dx.trans o.x1
  have I : IntegrableOn (lw v k P) (Ioc P.d' P.d) :=
    (lw_ii hv o o.d'0.le o.d'd.le d1.le).1
  have nn : ∀ u ∈ Ioc P.d' P.d, 0 ≤ lw v k P u := fun u hu => by
    have q : 0 ≤ P.x - P.d + u := by linarith [o.dx, o.d'0, hu.1]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg q _))
      (hv.pos ⟨o.d'0.trans hu.1, hu.2.trans_lt d1⟩).le
  have m : Monotone (fun t => ∫ u in Ioc P.d' (min t P.d), lw v k P u) := by
    intro s t st
    refine setIntegral_mono_set (I.mono_set (Ioc_subset_Ioc le_rfl (min_le_right _ _)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => nn u
        ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
      (ae_of_all _ fun u hu => Ioc_subset_Ioc le_rfl (min_le_min st le_rfl) hu)
  exact (measurable_const.add m.measurable).div ((measurable_const.add measurable_id).pow_const k)

lemma U_meas (P : PD) : Measurable (fun w : ℝ × ℝ => P.U w.1 w.2) :=
  measurable_const.max (measurable_const.min (Measurable.ite
    (measurableSet_lt measurable_snd measurable_const)
    ((measurable_const.sub measurable_fst).div_const _)
    ((measurable_snd.sub measurable_const).div_const _)))

lemma Bp_meas (hv : Val v) (o : P.OK) : Measurable (Bp v k P) := by
  have b := β_meas (k := k) hv
  refine Measurable.ite (measurable_fst measurableSet_Ioo) ?_ measurable_const
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (b.comp measurable_fst) ?_
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((lam_meas hv o).comp measurable_fst) ?_
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (b.comp (measurable_const.mul (U_meas P))) (b.comp measurable_fst)

lemma PD.OK.dU (o : P.OK) (t r : ℝ) : P.d' * P.U t r ∈ Icc (0:ℝ) P.d' :=
  ⟨mul_nonneg o.d'0.le (o.U01 t r).1, mul_le_of_le_one_right o.d'0.le (o.U01 t r).2⟩

lemma Bp_nonneg (hv : Val v) (hk : 1 ≤ k) (o : P.OK) (w : ℝ × ℝ) :
    0 ≤ Bp v k P w ∧ Bp v k P w ≤ max (β v k 1) (v P.d) := by
  have d1 : P.d < 1 := o.dx.trans o.x1
  have d'1 : P.d' < 1 := o.d'd.trans d1
  have b1 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ β v k s ∧ β v k s ≤ β v k 1 := fun s s0 s1 =>
    ⟨β_nonneg hv hk s0 s1, (β_smono hv hk).monotoneOn ⟨s0, s1⟩ ⟨zero_le_one, le_rfl⟩ s1⟩
  have B1 := (b1 1 zero_le_one le_rfl).1
  have m1 : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ β v k s ∧ β v k s ≤ max (β v k 1) (v P.d) :=
    fun s s0 s1 => ⟨(b1 s s0 s1).1, (b1 s s0 s1).2.trans (le_max_left _ _)⟩
  unfold Bp
  split
  swap
  · exact ⟨le_rfl, B1.trans (le_max_left _ _)⟩
  rename_i ht
  split
  · exact m1 _ ht.1.le ht.2.le
  rename_i h1
  split
  · rename_i h2
    have t' := (not_le.1 h1).le
    refine ⟨(β_nonneg hv hk o.d'0.le d'1.le).trans (lam_low hv hk o t' h2), ?_⟩
    have l1 := (lam_mono hv hk o).monotoneOn ⟨t', h2⟩ ⟨o.d'd.le, le_rfl⟩ h2
    have l2 := lam_lt hv hk o o.d'd.le le_rfl
    exact (l1.trans l2.le).trans (le_max_right _ _)
  split
  · exact m1 _ (o.dU _ _).1 ((o.dU _ _).2.trans d'1.le)
  · exact m1 _ ht.1.le ht.2.le

end B88c
end
end Pool
section Pool2
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B88c
open B77D

variable {v : ℝ → ℝ} {k : ℕ} {P : PD}

/-- Law of one rival's pool bid. -/
noncomputable def Fp (v : ℝ → ℝ) (k : ℕ) (P : PD) (c : ℝ) : ℝ :=
  (ν τ).real {w | Bp v k P w < c}

lemma Fp_mono : Monotone (Fp v k P) := fun x y xy =>
  measureReal_mono fun w (h : Bp v k P w < x) => lt_of_lt_of_le h xy
lemma Fp_nonneg (c : ℝ) : 0 ≤ Fp v k P c := measureReal_nonneg
lemma Fp_le_one (c : ℝ) : Fp v k P c ≤ 1 := measureReal_le_one

lemma nu_types {E : Set (ℝ × ℝ)} (Em : MeasurableSet E) :
    (ν τ).real E = ∫ t in Ioo (0:ℝ) 1, τ.real (Prod.mk t ⁻¹' E) := by
  unfold ν
  rw [measureReal_def, Measure.prod_apply Em]
  show _ = ∫ t, τ.real (Prod.mk t ⁻¹' E) ∂τ
  exact (integral_toReal (measurable_measure_prodMk_left Em).aemeasurable
    (ae_of_all _ fun t => measure_lt_top _ _)).symm

/-- Cut the types into the four classes. -/
lemma split4 (o : P.OK) {f : ℝ → ℝ} (fi : IntegrableOn f (Ioo 0 1)) :
    ∫ t in Ioo (0:ℝ) 1, f t = (∫ t in Ioc 0 P.d', f t) + (∫ t in Ioc P.d' P.d, f t)
      + (∫ t in Ioc P.d P.x, f t) + ∫ t in Ioo P.x 1, f t := by
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have x0 : 0 < P.x := d0.trans o.dx
  have m : ∀ a b : ℝ, 0 ≤ a → b < 1 → IntegrableOn f (Ioc a b) := fun a b a0 b1 =>
    fi.mono_set fun t ht => ⟨a0.trans_lt ht.1, ht.2.trans_lt b1⟩
  have d1 : P.d < 1 := o.dx.trans o.x1
  have e1 : Ioo (0:ℝ) 1 = Ioc 0 P.x ∪ Ioo P.x 1 := (Ioc_union_Ioo_eq_Ioo x0.le o.x1).symm
  have e2 : Ioc 0 P.x = Ioc 0 P.d ∪ Ioc P.d P.x := (Ioc_union_Ioc_eq_Ioc d0.le o.dx.le).symm
  have e3 : Ioc 0 P.d = Ioc 0 P.d' ∪ Ioc P.d' P.d :=
    (Ioc_union_Ioc_eq_Ioc o.d'0.le o.d'd.le).symm
  have i4 : IntegrableOn f (Ioo P.x 1) := fi.mono_set (Ioo_subset_Ioo x0.le le_rfl)
  rw [e1, setIntegral_union (Set.disjoint_left.2 fun t (h1 : t ∈ Ioc 0 P.x) (h2 : t ∈ Ioo P.x 1) => not_lt.2 h1.2 h2.1)
      measurableSet_Ioo (m 0 P.x le_rfl o.x1) i4, e2,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (m 0 P.d le_rfl d1)
      (m _ _ d0.le o.x1), e3,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (m 0 P.d' le_rfl (o.d'd.trans d1)) (m _ _ o.d'0.le d1)]

lemma slice_int {E : Set (ℝ × ℝ)} (Em : MeasurableSet E) :
    IntegrableOn (fun t => τ.real (Prod.mk t ⁻¹' E)) (Ioo 0 1) := by
  refine Integrable.of_bound
    (measurable_measure_prodMk_left Em).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-- The mass of a set of (type, coin), class by class. -/
lemma nu4 (o : P.OK) {E : Set (ℝ × ℝ)} (Em : MeasurableSet E) {a b c e : ℝ}
    (h1 : ∫ t in Ioc 0 P.d', τ.real (Prod.mk t ⁻¹' E) = a)
    (h2 : ∫ t in Ioc P.d' P.d, τ.real (Prod.mk t ⁻¹' E) = b)
    (h3 : ∫ t in Ioc P.d P.x, τ.real (Prod.mk t ⁻¹' E) = c)
    (h4 : ∫ t in Ioo P.x 1, τ.real (Prod.mk t ⁻¹' E) = e) :
    (ν τ).real E = a + b + c + e := by
  rw [nu_types Em, split4 o (slice_int Em), h1, h2, h3, h4]

/-- A class on which the bid does not use the coin. -/
lemma cls {E : Set (ℝ × ℝ)} {I : Set ℝ} (Im : MeasurableSet I) {J : Set ℝ} (Jm : MeasurableSet J)
    (h : ∀ t ∈ I, ∀ r, (t, r) ∈ E ↔ t ∈ J) :
    ∫ t in I, τ.real (Prod.mk t ⁻¹' E) = volume.real (I ∩ J) := by
  have e : EqOn (fun t => τ.real (Prod.mk t ⁻¹' E)) (J.indicator fun _ => (1:ℝ)) I := by
    intro t ht
    by_cases c : t ∈ J
    · have : Prod.mk t ⁻¹' E = univ := by
        ext r; simpa using (h t ht r).2 c
      simp only [this, probReal_univ, indicator_of_mem c]
    · have : Prod.mk t ⁻¹' E = ∅ := by
        ext r; simpa using fun x => c ((h t ht r).1 x)
      simp only [this, measureReal_empty, indicator_of_notMem c]
  rw [setIntegral_congr_fun Im e, setIntegral_indicator Jm, setIntegral_const, smul_eq_mul,
    mul_one]

lemma Bp1 (o : P.OK) {t r : ℝ} (ht : t ∈ Ioc 0 P.d') : Bp v k P (t, r) = β v k t := by
  have : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt (o.d'd.trans (o.dx.trans o.x1))⟩
  unfold Bp
  rw [if_pos (show (t, r).1 ∈ Ioo (0:ℝ) 1 from this), if_pos (show (t, r).1 ≤ P.d' from ht.2)]
lemma Bp2 (o : P.OK) {t r : ℝ} (ht : t ∈ Ioc P.d' P.d) : Bp v k P (t, r) = lam v k P t := by
  have : t ∈ Ioo (0:ℝ) 1 := ⟨o.d'0.trans ht.1, ht.2.trans_lt (o.dx.trans o.x1)⟩
  unfold Bp
  rw [if_pos (show (t, r).1 ∈ Ioo (0:ℝ) 1 from this),
    if_neg (show ¬ (t, r).1 ≤ P.d' from not_le.2 ht.1), if_pos (show (t, r).1 ≤ P.d from ht.2)]
lemma Bp3 (o : P.OK) {t r : ℝ} (ht : t ∈ Ioc P.d P.x) :
    Bp v k P (t, r) = β v k (P.d' * P.U t r) := by
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have : t ∈ Ioo (0:ℝ) 1 := ⟨d0.trans ht.1, ht.2.trans_lt o.x1⟩
  unfold Bp
  rw [if_pos (show (t, r).1 ∈ Ioo (0:ℝ) 1 from this),
    if_neg (show ¬ (t, r).1 ≤ P.d' from not_le.2 (o.d'd.trans ht.1)),
    if_neg (show ¬ (t, r).1 ≤ P.d from not_le.2 ht.1), if_pos (show (t, r).1 ≤ P.x from ht.2)]
lemma Bp4 (o : P.OK) {t r : ℝ} (ht : t ∈ Ioo P.x 1) : Bp v k P (t, r) = β v k t := by
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have : t ∈ Ioo (0:ℝ) 1 := ⟨(d0.trans o.dx).trans ht.1, ht.2⟩
  have dt : P.d < t := o.dx.trans ht.1
  unfold Bp
  rw [if_pos (show (t, r).1 ∈ Ioo (0:ℝ) 1 from this),
    if_neg (show ¬ (t, r).1 ≤ P.d' from not_le.2 (o.d'd.trans dt)),
    if_neg (show ¬ (t, r).1 ≤ P.d from not_le.2 dt),
    if_neg (show ¬ (t, r).1 ≤ P.x from not_le.2 ht.1)]

/-- The position of a pool type. -/
noncomputable def PD.z (P : PD) (t : ℝ) : ℝ := (P.x - t)/(P.x - P.d)

lemma PD.OK.z01 (o : P.OK) {t : ℝ} (ht : t ∈ Ioc P.d P.x) : P.z t ∈ Ico (0:ℝ) 1 := by
  have p : 0 < P.x - P.d := sub_pos.2 o.dx
  refine ⟨div_nonneg (sub_nonneg.2 ht.2) p.le, ?_⟩
  unfold PD.z; rw [div_lt_one p]; linarith [ht.1]

lemma PD.OK.U_eq (o : P.OK) {t r : ℝ} (ht : t ∈ Ioc P.d P.x) (hr : r ∈ Ioo (0:ℝ) 1) :
    P.U t r = if r < P.th then P.z t else (r - P.th)/(1 - P.th) := by
  have p : 0 < 1 - P.th := sub_pos.2 o.th1
  unfold PD.U
  split
  · have := o.z01 ht
    unfold PD.z at this ⊢
    rw [min_eq_right this.2.le, max_eq_right this.1]
  · rename_i c
    have a : 0 ≤ (r - P.th)/(1 - P.th) := div_nonneg (by linarith [not_lt.1 c]) p.le
    have b : (r - P.th)/(1 - P.th) ≤ 1 := by
      rw [div_le_one p]; linarith [hr.2]
    rw [min_eq_right b, max_eq_right a]

/-- The law of `U` at a pool type. -/
lemma U_law (o : P.OK) {t σ : ℝ} (ht : t ∈ Ioc P.d P.x) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) :
    τ.real {r | P.U t r < σ} = (if P.z t < σ then P.th else 0) + (1 - P.th) * σ := by
  have p : 0 < 1 - P.th := sub_pos.2 o.th1
  set m := σ * (1 - P.th) with hm
  have m0 : 0 ≤ m := mul_nonneg σ0 p.le
  have m1 : m ≤ 1 - P.th := mul_le_of_le_one_left p.le σ1
  set A : Set ℝ := if P.z t < σ then Ioo 0 P.th else ∅ with hA
  have e : ({r | P.U t r < σ} : Set ℝ) =ᵐ[τ] (A ∪ Ico P.th (P.th + m) : Set ℝ) := by
    refine eventuallyEq_set.2 ?_
    have ne : ∀ᵐ r ∂τ, r ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    refine ne.mono fun r hr => ?_
    simp only [mem_setOf_eq, mem_union, o.U_eq ht hr]
    by_cases c : r < P.th
    · rw [if_pos c, hA]
      have n : r ∉ Ico P.th (P.th + m) := fun h => not_le.2 c h.1
      simp only [n, or_false]
      by_cases cz : P.z t < σ
      · rw [if_pos cz]; exact iff_of_true cz ⟨hr.1, c⟩
      · rw [if_neg cz]; exact iff_of_false cz (notMem_empty _)
    · rw [if_neg c, div_lt_iff₀ p, ← hm]
      have n : r ∉ A := by
        rw [hA]; split
        · exact fun h => c h.2
        · exact notMem_empty _
      simp only [n, false_or, mem_Ico]
      exact ⟨fun h => ⟨not_lt.1 c, by linarith⟩, fun h => by linarith [h.2]⟩
  have d : Disjoint A (Ico P.th (P.th + m)) := by
    rw [hA]; split
    · exact Set.disjoint_left.2 fun r h1 h2 => not_le.2 h1.2 h2.1
    · exact Set.empty_disjoint _
  have sub : A ∪ Ico P.th (P.th + m) ⊆ Ico (0:ℝ) 1 := by
    refine union_subset ?_ fun r hr => ⟨o.th0.trans hr.1, hr.2.trans_le (by linarith)⟩
    rw [hA]; split
    · exact fun r hr => ⟨hr.1.le, hr.2.trans o.th1⟩
    · exact empty_subset _
  have τv : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Ico (0:ℝ) 1 → τ.real E = volume.real E := by
    intro E Em Es
    unfold τ
    rw [measureReal_restrict_apply Em]
    refine congrArg ENNReal.toReal (measure_congr (eventuallyEq_set.2 ?_))
    have : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
    refine this.mono fun r r0 => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := Es h
    exact ⟨lt_of_le_of_ne this.1 r0.symm, this.2⟩
  have Am : MeasurableSet A := by rw [hA]; split <;> measurability
  have v1 : volume.real A = if P.z t < σ then P.th else 0 := by
    rw [hA]; split
    · rw [Real.volume_real_Ioo_of_le o.th0, sub_zero]
    · simp
  have fin : volume A ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (subset_union_left.trans sub))
  rw [measureReal_def, measure_congr e, ← measureReal_def,
    τv _ (Am.union measurableSet_Ico) sub,
    measureReal_union d measurableSet_Ico fin (by simp), v1,
    Real.volume_real_Ico_of_le (by linarith)]
  rw [hm]; ring

/-- Conditions under which the pool round works. -/
structure Good (v : ℝ → ℝ) (k : ℕ) (P : PD) (g1 : ℝ) : Prop where
  ok : P.OK
  th : P.th = 4 * (k * P.d / P.x)
  kap : k * P.d / P.x ≤ 1/10
  vd : v P.d < β v k P.x
  om : β v k P.d' ≤ (k * P.d / P.x)/4 * v P.d
  g10 : 0 < g1
  g11 : ∀ t ∈ Icc (P.x/(4*(k+1))) P.x, g1 ≤ β v k t / v t - k/(k+1)
  kg : 6 * (k * P.d / P.x) ≤ g1
  gpos : ∀ t ∈ Ioc 0 P.x, 0 < β v k t / v t - k/(k+1)

variable {g1 : ℝ}

lemma Good.lamd (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) : lam v k P P.d < β v k P.x :=
  (lam_lt hv hk G.ok G.ok.d'd.le le_rfl).trans G.vd

lemma Good.d'x (G : Good v k P g1) : P.d' < P.x := G.ok.d'd.trans G.ok.dx

lemma pool_int (o : P.OK) {σ : ℝ} (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) {E : Set (ℝ × ℝ)}
    (h : ∀ t ∈ Ioc P.d P.x, ∀ r, (t, r) ∈ E ↔ P.U t r < σ) :
    ∫ t in Ioc P.d P.x, τ.real (Prod.mk t ⁻¹' E) = (P.x - P.d) * σ := by
  have p : 0 < P.x - P.d := sub_pos.2 o.dx
  set u := P.x - σ * (P.x - P.d) with hu
  have ud : P.d ≤ u := by
    have := mul_le_of_le_one_left p.le σ1; rw [hu]; linarith
  have ux : u ≤ P.x := by
    have := mul_nonneg σ0 p.le; rw [hu]; linarith
  have e : EqOn (fun t => τ.real (Prod.mk t ⁻¹' E))
      (fun t => (Ioi u).indicator (fun _ => P.th) t + (1 - P.th) * σ) (Ioc P.d P.x) := by
    intro t ht
    have : Prod.mk t ⁻¹' E = {r | P.U t r < σ} := by ext r; exact h t ht r
    show τ.real (Prod.mk t ⁻¹' E) = _
    rw [this, U_law o ht σ0 σ1]
    have iff : P.z t < σ ↔ u < t := by
      unfold PD.z
      rw [div_lt_iff₀ p, hu]; constructor <;> intro <;> linarith
    simp only [indicator_apply, mem_Ioi, iff]
  have I1 : IntegrableOn ((Ioi u).indicator fun _ => P.th) (Ioc P.d P.x) :=
    (integrableOn_const (by simp)).indicator measurableSet_Ioi
  have I2 : IntegrableOn (fun _ : ℝ => (1 - P.th) * σ) (Ioc P.d P.x) :=
    integrableOn_const (by simp)
  have s : Ioc P.d P.x ∩ Ioi u = Ioc u P.x := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨ud.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [setIntegral_congr_fun measurableSet_Ioc e, integral_add I1 I2,
    setIntegral_indicator measurableSet_Ioi, s, setIntegral_const, setIntegral_const,
    Real.volume_real_Ioc_of_le ux, Real.volume_real_Ioc_of_le o.dx.le, hu, smul_eq_mul,
    smul_eq_mul]
  ring

lemma Em_lt (hv : Val v) (o : P.OK) (c : ℝ) : MeasurableSet {w | Bp v k P w < c} :=
  measurableSet_lt (Bp_meas hv o) measurable_const

lemma F1 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {s : ℝ} (s0 : 0 < s) (sd : s ≤ P.d') :
    Fp v k P (β v k s) = s * P.y0 / P.d' := by
  have o := G.ok
  have d'1 : P.d' < 1 := G.d'x.trans o.x1
  have sm := β_smono hv hk
  have sI : s ∈ Icc (0:ℝ) 1 := ⟨s0.le, sd.trans d'1.le⟩
  have d'I : P.d' ∈ Icc (0:ℝ) 1 := ⟨o.d'0.le, d'1.le⟩
  set σ := s / P.d' with hσ
  have σ0 : 0 ≤ σ := div_nonneg s0.le o.d'0.le
  have σ1 : σ ≤ 1 := (div_le_one o.d'0).2 sd
  have Em := Em_lt (k := k) hv o (β v k s)
  unfold Fp
  rw [nu4 o Em (a := s) (b := 0) (c := (P.x - P.d) * σ) (e := 0) ?_ ?_ ?_ ?_]
  · rw [hσ]; unfold PD.y0; have := o.d'0.ne'; field_simp; ring
  · rw [cls measurableSet_Ioc (J := Iio s) measurableSet_Iio fun t ht r => ?_]
    · have : Ioc 0 P.d' ∩ Iio s = Ioo 0 s := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans sd⟩, h.2⟩⟩
      rw [this, Real.volume_real_Ioo_of_le s0.le, sub_zero]
    · show Bp v k P (t, r) < β v k s ↔ t < s
      rw [Bp1 o ht]
      exact sm.lt_iff_lt ⟨ht.1.le, ht.2.trans d'1.le⟩ sI
  · rw [cls measurableSet_Ioc (J := ∅) MeasurableSet.empty fun t ht r => ?_]
    · simp
    · show Bp v k P (t, r) < β v k s ↔ t ∈ (∅ : Set ℝ)
      rw [Bp2 o ht]
      refine iff_of_false (not_lt.2 ?_) (notMem_empty _)
      exact (sm.monotoneOn sI d'I sd).trans (lam_low hv hk o ht.1.le ht.2)
  · refine pool_int o σ0 σ1 fun t ht r => ?_
    show Bp v k P (t, r) < β v k s ↔ P.U t r < σ
    rw [Bp3 o ht, sm.lt_iff_lt ⟨(o.dU t r).1, (o.dU t r).2.trans d'1.le⟩ sI, hσ,
      lt_div_iff₀ o.d'0, mul_comm]
  · rw [cls measurableSet_Ioo (J := ∅) MeasurableSet.empty fun t ht r => ?_]
    · simp
    · show Bp v k P (t, r) < β v k s ↔ t ∈ (∅ : Set ℝ)
      rw [Bp4 o ht]
      refine iff_of_false (not_lt.2 ?_) (notMem_empty _)
      have x0 : 0 ≤ P.x := (o.d'0.trans G.d'x).le
      exact sm.monotoneOn sI ⟨x0.trans ht.1.le, ht.2.le⟩ ((sd.trans G.d'x.le).trans ht.1.le)

/-- Every bid of a type up to `x` is at most `max (β d') (λ d)`, below `β x`. -/
lemma low_bids (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t r : ℝ} (ht : t ∈ Ioc 0 P.x) :
    Bp v k P (t, r) ≤ lam v k P P.d := by
  have o := G.ok
  have d'1 : P.d' < 1 := G.d'x.trans o.x1
  have sm := β_smono hv hk
  have d'I : P.d' ∈ Icc (0:ℝ) 1 := ⟨o.d'0.le, d'1.le⟩
  have l := lam_low hv hk o o.d'd.le le_rfl
  rcases le_or_gt t P.d' with h1 | h1
  · rw [Bp1 o ⟨ht.1, h1⟩]
    exact (sm.monotoneOn ⟨ht.1.le, h1.trans d'1.le⟩ d'I h1).trans l
  rcases le_or_gt t P.d with h2 | h2
  · rw [Bp2 o ⟨h1, h2⟩]
    exact (lam_mono hv hk o).monotoneOn ⟨h1.le, h2⟩ ⟨o.d'd.le, le_rfl⟩ h2
  · rw [Bp3 o ⟨h2, ht.2⟩]
    exact (sm.monotoneOn ⟨(o.dU t r).1, (o.dU t r).2.trans d'1.le⟩ d'I (o.dU t r).2).trans l

lemma F2 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {s : ℝ} (s' : P.d' < s) (sd : s ≤ P.d) :
    Fp v k P (lam v k P s) = P.x - P.d + s := by
  have o := G.ok
  have d'1 : P.d' < 1 := G.d'x.trans o.x1
  have sm := β_smono hv hk
  have d'I : P.d' ∈ Icc (0:ℝ) 1 := ⟨o.d'0.le, d'1.le⟩
  have lm := lam_mono (k := k) hv hk o
  have sI : s ∈ Icc P.d' P.d := ⟨s'.le, sd⟩
  have dI : P.d' ∈ Icc P.d' P.d := ⟨le_rfl, o.d'd.le⟩
  have low : β v k P.d' < lam v k P s := by rw [← lam_d' (v := v) hk o]; exact lm dI sI s'
  have Em := Em_lt (k := k) hv o (lam v k P s)
  unfold Fp
  rw [nu4 o Em (a := P.d') (b := s - P.d') (c := P.x - P.d) (e := 0) ?_ ?_ ?_ ?_]
  · ring
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r => ?_]
    · rw [inter_univ, Real.volume_real_Ioc_of_le o.d'0.le, sub_zero]
    · show Bp v k P (t, r) < lam v k P s ↔ t ∈ (univ : Set ℝ)
      rw [Bp1 o ht]
      exact iff_of_true ((sm.monotoneOn ⟨ht.1.le, ht.2.trans d'1.le⟩ d'I ht.2).trans_lt low)
        (mem_univ _)
  · rw [cls measurableSet_Ioc (J := Iio s) measurableSet_Iio fun t ht r => ?_]
    · have : Ioc P.d' P.d ∩ Iio s = Ioo P.d' s := by
        ext t
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans sd⟩, h.2⟩⟩
      rw [this, Real.volume_real_Ioo_of_le s'.le]
    · show Bp v k P (t, r) < lam v k P s ↔ t < s
      rw [Bp2 o ht]
      exact lm.lt_iff_lt ⟨ht.1.le, ht.2⟩ sI
  · have := pool_int o zero_le_one le_rfl (E := {w | Bp v k P w < lam v k P s})
    have e : ∫ t in Ioc P.d P.x, τ.real (Prod.mk t ⁻¹' {w | Bp v k P w < lam v k P s})
        = volume.real (Ioc P.d P.x ∩ univ) := by
      refine cls measurableSet_Ioc MeasurableSet.univ fun t ht r => ?_
      show Bp v k P (t, r) < lam v k P s ↔ t ∈ (univ : Set ℝ)
      rw [Bp3 o ht]
      refine iff_of_true (lt_of_le_of_lt ?_ low) (mem_univ _)
      exact sm.monotoneOn ⟨(o.dU t r).1, (o.dU t r).2.trans d'1.le⟩ d'I (o.dU t r).2
    rw [e, inter_univ, Real.volume_real_Ioc_of_le o.dx.le]
  · rw [cls measurableSet_Ioo (J := ∅) MeasurableSet.empty fun t ht r => ?_]
    · simp
    · show Bp v k P (t, r) < lam v k P s ↔ t ∈ (∅ : Set ℝ)
      rw [Bp4 o ht]
      refine iff_of_false (not_lt.2 ?_) (notMem_empty _)
      have x0 : 0 < P.x := o.d'0.trans G.d'x
      have h1 : lam v k P s < β v k P.x :=
        (lm.monotoneOn sI ⟨o.d'd.le, le_rfl⟩ sd).trans_lt (G.lamd hv hk)
      exact h1.le.trans (sm.monotoneOn ⟨x0.le, o.x1.le⟩ ⟨x0.le.trans ht.1.le, ht.2.le⟩ ht.1.le)

lemma F3 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {c : ℝ} (lc : lam v k P P.d < c)
    (cx : c ≤ β v k P.x) : Fp v k P c = P.x := by
  have o := G.ok
  have sm := β_smono hv hk
  have x0 : 0 < P.x := o.d'0.trans G.d'x
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have low : ∀ t ∈ Ioc 0 P.x, ∀ r, (t, r) ∈ {w | Bp v k P w < c} ↔ t ∈ (univ : Set ℝ) :=
    fun t ht r => iff_of_true (show Bp v k P (t, r) < c from
      (low_bids hv hk G ht).trans_lt lc) (mem_univ _)
  have Em := Em_lt (k := k) hv o c
  unfold Fp
  rw [nu4 o Em (a := P.d') (b := P.d - P.d') (c := P.x - P.d) (e := 0) ?_ ?_ ?_ ?_]
  · ring
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r =>
      low t ⟨ht.1, ht.2.trans G.d'x.le⟩ r, inter_univ, Real.volume_real_Ioc_of_le o.d'0.le, sub_zero]
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r =>
      low t ⟨o.d'0.trans ht.1, ht.2.trans o.dx.le⟩ r, inter_univ, Real.volume_real_Ioc_of_le o.d'd.le]
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r =>
      low t ⟨d0.trans ht.1, ht.2⟩ r, inter_univ, Real.volume_real_Ioc_of_le o.dx.le]
  · rw [cls measurableSet_Ioo (J := ∅) MeasurableSet.empty fun t ht r => ?_]
    · simp
    · show Bp v k P (t, r) < c ↔ t ∈ (∅ : Set ℝ)
      rw [Bp4 o ht]
      refine iff_of_false (not_lt.2 ?_) (notMem_empty _)
      exact cx.trans (sm.monotoneOn ⟨x0.le, o.x1.le⟩ ⟨x0.le.trans ht.1.le, ht.2.le⟩ ht.1.le)

lemma F4 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {s : ℝ} (xs : P.x ≤ s) (s1 : s ≤ 1) :
    Fp v k P (β v k s) = s := by
  have o := G.ok
  have sm := β_smono hv hk
  have x0 : 0 < P.x := o.d'0.trans G.d'x
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have xI : P.x ∈ Icc (0:ℝ) 1 := ⟨x0.le, o.x1.le⟩
  have sI : s ∈ Icc (0:ℝ) 1 := ⟨x0.le.trans xs, s1⟩
  have low : ∀ t ∈ Ioc 0 P.x, ∀ r, (t, r) ∈ {w | Bp v k P w < β v k s} ↔ t ∈ (univ : Set ℝ) :=
    fun t ht r => iff_of_true (show Bp v k P (t, r) < β v k s from
      ((low_bids hv hk G ht).trans_lt (G.lamd hv hk)).trans_le (sm.monotoneOn xI sI xs))
      (mem_univ _)
  have Em := Em_lt (k := k) hv o (β v k s)
  unfold Fp
  rw [nu4 o Em (a := P.d') (b := P.d - P.d') (c := P.x - P.d) (e := s - P.x) ?_ ?_ ?_ ?_]
  · ring
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r =>
      low t ⟨ht.1, ht.2.trans G.d'x.le⟩ r, inter_univ, Real.volume_real_Ioc_of_le o.d'0.le, sub_zero]
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r =>
      low t ⟨o.d'0.trans ht.1, ht.2.trans o.dx.le⟩ r, inter_univ, Real.volume_real_Ioc_of_le o.d'd.le]
  · rw [cls measurableSet_Ioc (J := univ) MeasurableSet.univ fun t ht r =>
      low t ⟨d0.trans ht.1, ht.2⟩ r, inter_univ, Real.volume_real_Ioc_of_le o.dx.le]
  · rw [cls measurableSet_Ioo (J := Iio s) measurableSet_Iio fun t ht r => ?_]
    · have : Ioo P.x 1 ∩ Iio s = Ioo P.x s := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le s1⟩, h.2⟩⟩
      rw [this, Real.volume_real_Ioo_of_le xs]
    · show Bp v k P (t, r) < β v k s ↔ t < s
      rw [Bp4 o ht]
      exact sm.lt_iff_lt ⟨x0.le.trans ht.1.le, ht.2.le⟩ sI

lemma F0 (hv : Val v) (hk : 1 ≤ k) (o : P.OK) {c : ℝ} (c0 : c ≤ 0) : Fp v k P c = 0 := by
  have : {w | Bp v k P w < c} = ∅ := by
    ext w
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
    exact c0.trans (Bp_nonneg hv hk o w).1
  unfold Fp; rw [this, measureReal_empty]

/-- The pool round has no atoms. -/
lemma Bp_atomless (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) (c : ℝ) :
    ∀ᵐ w ∂(ν τ), Bp v k P w ≠ c := by
  have o := G.ok
  have sm := β_smono hv hk
  have d'1 : P.d' < 1 := G.d'x.trans o.x1
  have x0 : 0 < P.x := o.d'0.trans G.d'x
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have Em : MeasurableSet {w | Bp v k P w = c} :=
    measurableSet_eq_fun (Bp_meas hv o) measurable_const
  have null : ∀ I : Set ℝ, MeasurableSet I → (∀ᵐ t ∂(volume.restrict I),
      τ.real (Prod.mk t ⁻¹' {w | Bp v k P w = c}) = 0) →
      ∫ t in I, τ.real (Prod.mk t ⁻¹' {w | Bp v k P w = c}) = 0 := fun I _ h =>
    integral_eq_zero_of_ae h
  have once : ∀ (I : Set ℝ), MeasurableSet I → (∀ t ∈ I, ∀ r r', Bp v k P (t, r) = Bp v k P (t, r'))
      → Set.Subsingleton {t | t ∈ I ∧ Bp v k P (t, 0) = c} →
      ∀ᵐ t ∂(volume.restrict I), τ.real (Prod.mk t ⁻¹' {w | Bp v k P w = c}) = 0 := by
    intro I Im indep sub
    have : ∀ᵐ t : ℝ, t ∉ {t | t ∈ I ∧ Bp v k P (t, 0) = c} :=
      measure_eq_zero_iff_ae_notMem.1 (sub.measure_zero _)
    filter_upwards [ae_restrict_of_ae this, ae_restrict_mem Im] with t h1 h2
    have : Prod.mk t ⁻¹' {w | Bp v k P w = c} = ∅ := by
      ext r
      simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => h1 ⟨h2, (indep t h2 0 r).trans h⟩
    rw [this, measureReal_empty]
  have zero : (ν τ).real {w | Bp v k P w = c} = 0 := by
    rw [nu4 o Em (a := 0) (b := 0) (c := 0) (e := 0) ?_ ?_ ?_ ?_]
    · ring
    · refine null _ measurableSet_Ioc (once _ measurableSet_Ioc
        (fun t ht r r' => by rw [Bp1 o ht, Bp1 o ht]) fun a ha b hb => ?_)
      have h := ha.2.trans hb.2.symm
      rw [Bp1 o ha.1, Bp1 o hb.1] at h
      exact sm.injOn ⟨ha.1.1.le, ha.1.2.trans d'1.le⟩ ⟨hb.1.1.le, hb.1.2.trans d'1.le⟩ h
    · refine null _ measurableSet_Ioc (once _ measurableSet_Ioc
        (fun t ht r r' => by rw [Bp2 o ht, Bp2 o ht]) fun a ha b hb => ?_)
      have h := ha.2.trans hb.2.symm
      rw [Bp2 o ha.1, Bp2 o hb.1] at h
      exact (lam_mono hv hk o).injOn ⟨ha.1.1.le, ha.1.2⟩ ⟨hb.1.1.le, hb.1.2⟩ h
    · refine null _ measurableSet_Ioc ?_
      by_cases ex : ∃ s ∈ Icc (0:ℝ) 1, β v k (P.d' * s) = c
      swap
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have : Prod.mk t ⁻¹' {w | Bp v k P w = c} = ∅ := by
          ext r
          simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
          rw [Bp3 o ht]
          exact fun h => ex ⟨_, o.U01 t r, h⟩
        rw [this, measureReal_empty]
      obtain ⟨s, sI, es⟩ := ex
      have ne : ∀ᵐ t : ℝ, t ≠ P.x - s * (P.x - P.d) := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ne] with t ht tn
      have zs : P.z t ≠ s := by
        intro h
        apply tn
        unfold PD.z at h
        rw [div_eq_iff (sub_pos.2 o.dx).ne'] at h
        linarith
      have m : ∀ u ∈ Icc (0:ℝ) 1, P.d' * u ∈ Icc (0:ℝ) 1 := fun u hu =>
        ⟨mul_nonneg o.d'0.le hu.1, (mul_le_of_le_one_right o.d'0.le hu.2).trans d'1.le⟩
      have z : τ (Prod.mk t ⁻¹' {w | Bp v k P w = c}) = 0 := by
        have fin : ∀ᵐ r ∂τ, r ∈ Ioo (0:ℝ) 1 ∧ r ≠ P.th + s * (1 - P.th) := by
          have : ∀ᵐ r : ℝ, r ≠ P.th + s * (1 - P.th) := by simp [ae_iff, measure_singleton]
          unfold τ
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae this] with r h1 h2
          exact ⟨h1, h2⟩
        refine measure_eq_zero_iff_ae_notMem.2 (fin.mono fun r hr h => ?_)
        have h' : Bp v k P (t, r) = c := h
        rw [Bp3 o ht, ← es] at h'
        have e := sm.injOn (m _ (o.U01 t r)) (m _ sI) h'
        have e' : P.U t r = s := mul_left_cancel₀ o.d'0.ne' e
        rw [o.U_eq ht hr.1] at e'
        split at e'
        · exact zs e'
        · rw [div_eq_iff (sub_pos.2 o.th1).ne'] at e'
          exact hr.2 (by linarith)
      rw [measureReal_def, z, ENNReal.toReal_zero]
    · refine null _ measurableSet_Ioo (once _ measurableSet_Ioo
        (fun t ht r r' => by rw [Bp4 o ht, Bp4 o ht]) fun a ha b hb => ?_)
      have h := ha.2.trans hb.2.symm
      rw [Bp4 o ha.1, Bp4 o hb.1] at h
      exact sm.injOn ⟨x0.le.trans ha.1.1.le, ha.1.2.le⟩ ⟨x0.le.trans hb.1.1.le, hb.1.2.le⟩ h
  exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 zero)

end B88c
end
end Pool2
section Pool3
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B88c
open B77D

variable {v : ℝ → ℝ} {k : ℕ} {P : PD} {g1 : ℝ}

/-- Expected payoff of a type that follows, in a pool round. -/
noncomputable def fol (v : ℝ → ℝ) (k : ℕ) (P : PD) (t : ℝ) : ℝ :=
  ∫ r, (v t - Bp v k P (t, r)) * (Fp v k P (Bp v k P (t, r)))^k ∂τ

lemma fol_const {t c : ℝ} (h : ∀ r, Bp v k P (t, r) = c) :
    fol v k P t = (v t - c) * (Fp v k P c)^k := by
  unfold fol
  rw [integral_congr_ae (ae_of_all _ fun r => by simp only [h r] :
    (fun r => (v t - Bp v k P (t, r)) * (Fp v k P (Bp v k P (t, r)))^k)
      =ᵐ[τ] fun _ => (v t - c) * (Fp v k P c)^k), integral_const, probReal_univ, one_smul]

lemma fol1 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioc 0 P.d') :
    fol v k P t = (v t - β v k t) * (t * P.y0 / P.d')^k := by
  rw [fol_const (fun r => Bp1 G.ok ht), F1 hv hk G ht.1 ht.2]

lemma fol2 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioc P.d' P.d) :
    fol v k P t = (v t - lam v k P t) * (P.x - P.d + t)^k := by
  rw [fol_const (fun r => Bp2 G.ok ht), F2 hv hk G ht.1 ht.2]

lemma fol4 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioo P.x 1) :
    fol v k P t = (v t - β v k t) * t^k := by
  rw [fol_const (fun r => Bp4 G.ok ht), F4 hv hk G ht.1.le ht.2.le]

lemma U_pow (o : P.OK) {t : ℝ} (ht : t ∈ Ioc P.d P.x) (k : ℕ) :
    ∫ r, (P.U t r)^k ∂τ = P.th * (P.z t)^k + (1 - P.th)/(k+1) := by
  have p : 0 < 1 - P.th := sub_pos.2 o.th1
  set g : ℝ → ℝ := fun r => (P.U t r)^k with hg
  have e : ∫ r, g r ∂τ = ∫ r in (0:ℝ)..1, g r := by
    unfold τ
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have gm : Measurable g :=
    ((U_meas P).comp (measurable_const.prodMk measurable_id)).pow_const k
  have gi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' gm.aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    show ‖(P.U t r)^k‖ ≤ (1:ℝ)
    rw [norm_pow, Real.norm_of_nonneg (o.U01 t r).1]
    exact pow_le_one₀ (o.U01 t r).1 (o.U01 t r).2
  have A : ∫ r in (0:ℝ)..P.th, g r = P.th * (P.z t)^k := by
    have : ∫ r in (0:ℝ)..P.th, g r = ∫ r in (0:ℝ)..P.th, (P.z t)^k := by
      refine intervalIntegral.integral_congr_ae ?_
      have ne : ∀ᵐ r : ℝ, r ≠ P.th := by simp [ae_iff, measure_singleton]
      refine ne.mono fun r rn hr => ?_
      rw [uIoc_of_le o.th0] at hr
      have rI : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1, hr.2.trans_lt o.th1⟩
      show (P.U t r)^k = _
      rw [o.U_eq ht rI, if_pos (lt_of_le_of_ne hr.2 rn)]
    rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have B : ∫ r in P.th..1, g r = (1 - P.th)/(k+1) := by
    have : ∫ r in P.th..1, g r = ∫ r in P.th..1, ((r - P.th)/(1 - P.th))^k := by
      refine intervalIntegral.integral_congr_ae ?_
      have ne : ∀ᵐ r : ℝ, r ≠ 1 := by simp [ae_iff, measure_singleton]
      refine ne.mono fun r rn hr => ?_
      rw [uIoc_of_le o.th1.le] at hr
      have rI : r ∈ Ioo (0:ℝ) 1 := ⟨o.th0.trans_lt hr.1, lt_of_le_of_ne hr.2 rn⟩
      show (P.U t r)^k = _
      rw [o.U_eq ht rI, if_neg (not_lt.2 hr.1.le)]
    have d : ∀ r ∈ uIcc P.th 1, HasDerivAt
        (fun r => (1 - P.th)/(k+1) * ((r - P.th)/(1 - P.th))^(k+1))
        (((r - P.th)/(1 - P.th))^k) r := by
      intro r _
      have h := ((((hasDerivAt_id r).sub_const P.th).div_const (1 - P.th)).fun_pow
        (k+1)).const_mul ((1 - P.th)/(k+1))
      refine h.congr_deriv ?_
      have : ((k:ℝ)+1) ≠ 0 := by positivity
      have := p.ne'
      simp only [id, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (((continuous_id.sub continuous_const).div_const _).pow _ |>.intervalIntegrable _ _)]
    rw [sub_self, zero_div, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero,
      div_self p.ne', one_pow, mul_one]
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals (gi 0 P.th) (gi P.th 1), A, B]

lemma fol3 (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioc P.d P.x) :
    (v t - β v k P.d') * P.y0^k * (P.th * (P.z t)^k + (1 - P.th)/(k+1)) ≤ fol v k P t := by
  have o := G.ok
  have d'1 : P.d' < 1 := G.d'x.trans o.x1
  have sm := β_smono hv hk
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨d0.trans ht.1, ht.2.trans_lt o.x1⟩
  have d'I : P.d' ∈ Ioo (0:ℝ) 1 := ⟨o.d'0, d'1⟩
  have vb : 0 ≤ v t - β v k P.d' := by
    have := (β_lt hv hk d'I).trans_le (hv.mono.monotoneOn d'I tI (o.d'd.trans ht.1).le)
    linarith
  have m : ∀ r, P.d' * P.U t r ∈ Icc (0:ℝ) 1 := fun r =>
    ⟨(o.dU t r).1, (o.dU t r).2.trans d'1.le⟩
  have val : ∀ r, Fp v k P (β v k (P.d' * P.U t r)) = P.y0 * P.U t r := by
    intro r
    rcases (o.U01 t r).1.lt_or_eq with h | h
    · rw [F1 hv hk G (mul_pos o.d'0 h) (o.dU t r).2]
      have := o.d'0.ne'
      field_simp
    · rw [← h, mul_zero, mul_zero, β_zero hk, F0 hv hk o le_rfl]
  have e : fol v k P t = ∫ r, (v t - β v k (P.d' * P.U t r)) * (P.y0 * P.U t r)^k ∂τ := by
    unfold fol
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    beta_reduce
    rw [Bp3 o ht, val]
  have Um : Measurable (fun r => P.U t r) :=
    (U_meas P).comp (measurable_const.prodMk measurable_id)
  have I1 : Integrable (fun r => (v t - β v k P.d') * P.y0^k * (P.U t r)^k) τ := by
    refine Integrable.const_mul (Integrable.of_bound (Um.pow_const k).aestronglyMeasurable 1
      (ae_of_all _ fun r => ?_)) _
    rw [norm_pow, Real.norm_of_nonneg (o.U01 t r).1]
    exact pow_le_one₀ (o.U01 t r).1 (o.U01 t r).2
  have I2 : Integrable (fun r => (v t - β v k (P.d' * P.U t r)) * (P.y0 * P.U t r)^k) τ := by
    refine Integrable.of_bound ((measurable_const.sub ((β_meas hv).comp
      (measurable_const.mul Um))).mul ((measurable_const.mul Um).pow_const k)).aestronglyMeasurable
      (v t * P.y0^k) (ae_of_all _ fun r => ?_)
    have b0 := β_nonneg hv hk (m r).1 (m r).2
    have b1 : β v k (P.d' * P.U t r) ≤ β v k P.d' :=
      sm.monotoneOn (m r) ⟨o.d'0.le, d'1.le⟩ (o.dU t r).2
    have yU : 0 ≤ P.y0 * P.U t r := mul_nonneg o.y00.le (o.U01 t r).1
    rw [norm_mul, norm_pow, Real.norm_of_nonneg yU,
      Real.norm_of_nonneg (by linarith : 0 ≤ v t - β v k (P.d' * P.U t r))]
    refine mul_le_mul (by linarith) (pow_le_pow_left₀ yU
      (mul_le_of_le_one_right o.y00.le (o.U01 t r).2) _) (pow_nonneg yU _) (hv.pos tI).le
  rw [e, ← U_pow o ht, ← integral_const_mul]
  refine integral_mono I1 I2 fun r => ?_
  have b1 : β v k (P.d' * P.U t r) ≤ β v k P.d' :=
    sm.monotoneOn (m r) ⟨o.d'0.le, d'1.le⟩ (o.dU t r).2
  show (v t - β v k P.d') * P.y0^k * (P.U t r)^k
    ≤ (v t - β v k (P.d' * P.U t r)) * (P.y0 * P.U t r)^k
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg o.y00.le _)) (pow_nonneg (o.U01 t r).1 _)

/-- **`D_p`**: what a pool type earns above `R(t) x^k`. -/
lemma Dp (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioc P.d P.x) :
    v t * P.x^k * min (β v k t / v t - k/(k+1)) (g1/2) ≤ fol v k P t - (v t - β v k t) * P.x^k := by
  have o := G.ok
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have x0 : 0 < P.x := d0.trans o.dx
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨d0.trans ht.1, ht.2.trans_lt o.x1⟩
  have dI : P.d ∈ Ioo (0:ℝ) 1 := ⟨d0, o.dx.trans o.x1⟩
  have vt := hv.pos tI
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have kk : (0:ℝ) < k+1 := by positivity
  set kap := (k:ℝ) * P.d / P.x with hkap
  have kap0 : 0 < kap := by positivity
  have kap1 : kap ≤ 1/10 := G.kap
  have th : P.th = 4 * kap := G.th
  set g := β v k t / v t - k/(k+1) with hg
  set z := P.z t with hz
  have z01 := o.z01 ht
  -- the three factors
  have om : (1 - kap/4) * v t ≤ v t - β v k P.d' := by
    have h1 := G.om
    have h2 : v P.d ≤ v t := hv.mono.monotoneOn dI tI ht.1.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ kap/4 by positivity)
    linarith
  have yk : (1 - kap) * P.x^k ≤ P.y0^k := by
    have e : P.x - P.d = P.x * (1 + (-(P.d/P.x))) := by field_simp; ring
    have le : P.x - P.d ≤ P.y0 := by unfold PD.y0; linarith [o.d'0]
    have dx1 : P.d/P.x ≤ 1 := (div_le_one x0).2 o.dx.le
    have B := one_add_mul_le_pow (a := -(P.d/P.x)) (by linarith) k
    have e2 : (1:ℝ) + k * (-(P.d/P.x)) = 1 - kap := by rw [hkap]; ring
    rw [e2] at B
    refine le_trans ?_ (pow_le_pow_left₀ (sub_nonneg.2 o.dx.le) le k)
    rw [e, mul_pow, mul_comm (P.x^k)]
    exact mul_le_mul_of_nonneg_right B (pow_nonneg x0.le _)
  set K := P.th * z^k + (1 - P.th)/(k+1) with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ 1 - P.th := by rw [th]; linarith
    exact add_nonneg (mul_nonneg o.th0 (pow_nonneg z01.1 _)) (div_nonneg this kk.le)
  have KK : (k+1) * K = 1 + P.th * ((k+1) * z^k - 1) := by
    rw [hK]; field_simp; ring
  have main : 1 - (k+1) * (g - min g (g1/2)) ≤ (1 - kap/4) * (1 - kap) * ((k+1) * K) := by
    have mg : min g (g1/2) ≤ g := min_le_left _ _
    rcases le_or_gt t (P.x/(4*(k+1))) with c | c
    · have zk : (3/4:ℝ) ≤ z^k := by
        set r : ℝ := 1/(4*(k+1)) with hr
        have r0 : 0 ≤ r := by positivity
        have r1 : r ≤ 1/8 := by
          rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        have zr : 1 - r ≤ z := by
          have h1 : 1 - t/P.x ≤ z := by
            rw [hz]; unfold PD.z
            rw [le_div_iff₀ (sub_pos.2 o.dx)]
            have : 0 ≤ t/P.x * P.d := mul_nonneg (div_nonneg tI.1.le x0.le) d0.le
            have e : (1 - t/P.x) * (P.x - P.d) = P.x - t - P.d + t/P.x * P.d := by
              field_simp; ring
            have : t/P.x * P.d ≤ P.d := mul_le_of_le_one_left d0.le ((div_le_one x0).2 ht.2)
            rw [e]; linarith
          have h2 : t/P.x ≤ r := by
            rw [div_le_iff₀ x0, hr]
            exact c.trans_eq (by ring)
          linarith
        have B := one_add_mul_le_pow (a := -r) (by linarith) k
        have e1 : (1:ℝ) + -r = 1 - r := by ring
        rw [e1] at B
        have kr : (k:ℝ) * r ≤ 1/4 := by
          rw [hr, mul_one_div, div_le_iff₀ (by positivity)]; linarith
        have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 - r) zr k
        nlinarith
      have h1 : 1 + 2*kap ≤ (k+1) * K := by
        rw [KK, th]
        have : (3/2:ℝ) ≤ (k+1) * z^k := by
          have := mul_le_mul (show (2:ℝ) ≤ k+1 by linarith) zk (by norm_num) kk.le
          linarith
        nlinarith
      have h2 : 1 ≤ (1 - kap/4) * (1 - kap) * (1 + 2*kap) := by
        have : (1 - kap/4) * (1 - kap) * (1 + 2*kap) - 1
            = kap * (3/4 - 9/4 * kap + kap^2/2) := by ring
        have : 0 ≤ kap * (3/4 - 9/4 * kap + kap^2/2) :=
          mul_nonneg kap0.le (by nlinarith [sq_nonneg kap])
        linarith
      have h3 : (1 - kap/4) * (1 - kap) * (1 + 2*kap) ≤ (1 - kap/4) * (1 - kap) * ((k+1) * K) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (by linarith))
      have : 0 ≤ (k+1) * (g - min g (g1/2)) := mul_nonneg kk.le (sub_nonneg.2 mg)
      linarith
    · have gg : g1 ≤ g := G.g11 t ⟨c.le, ht.2⟩
      have h1 : 1 - 4*kap ≤ (k+1) * K := by
        rw [KK, th]
        have : 0 ≤ (k+1) * z^k := mul_nonneg kk.le (pow_nonneg z01.1 _)
        nlinarith
      have h2 : 1 - 6*kap ≤ (1 - kap/4) * (1 - kap) * (1 - 4*kap) := by
        have : (1 - kap/4) * (1 - kap) * (1 - 4*kap) - (1 - 6*kap)
            = kap * (3/4 + 21/4 * kap - kap^2) := by ring
        have : 0 ≤ kap * (3/4 + 21/4 * kap - kap^2) :=
          mul_nonneg kap0.le (by nlinarith [sq_nonneg kap])
        linarith
      have h3 : (1 - kap/4) * (1 - kap) * (1 - 4*kap) ≤ (1 - kap/4) * (1 - kap) * ((k+1) * K) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (by linarith))
      have h4 : g1 ≤ (k+1) * (g - min g (g1/2)) := by
        have m2 : min g (g1/2) ≤ g1/2 := min_le_right _ _
        have := mul_le_mul (show (2:ℝ) ≤ k+1 by linarith) (show g1/2 ≤ g - min g (g1/2) by linarith)
          (by have := G.g10; positivity) kk.le
        linarith
      have := G.kg
      rw [← hkap] at this
      linarith
  -- assemble
  have F := fol3 hv hk G ht
  rw [← hz, ← hK] at F
  have prod : (1 - kap/4) * v t * ((1 - kap) * P.x^k) * K
      ≤ (v t - β v k P.d') * P.y0^k * K := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul om yk
      (mul_nonneg (by linarith) (pow_nonneg x0.le _)) ?_) K0
    exact le_trans (mul_nonneg (by linarith) vt.le) om
  have Re : v t - β v k t = v t * (1/(k+1) - g) := by
    rw [hg]; have := vt.ne'; field_simp; ring
  have fin : v t * P.x^k * (1/(k+1) - (g - min g (g1/2)))
      ≤ (1 - kap/4) * v t * ((1 - kap) * P.x^k) * K := by
    have h := div_le_div_of_nonneg_right main kk.le
    have e1 : (1 - (k+1) * (g - min g (g1/2))) / (k+1) = 1/(k+1) - (g - min g (g1/2)) := by
      field_simp
    have e2 : (1 - kap/4) * (1 - kap) * ((k+1) * K) / (k+1) = (1 - kap/4) * (1 - kap) * K := by
      field_simp
    rw [e1, e2] at h
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg vt.le (pow_nonneg x0.le k))).trans_eq ?_
    ring
  rw [Re]
  have := fin.trans (prod.trans F)
  linarith

lemma Dp_nonneg (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioc P.d P.x) :
    (v t - β v k t) * P.x^k ≤ fol v k P t := by
  have o := G.ok
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have x0 : 0 < P.x := d0.trans o.dx
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨d0.trans ht.1, ht.2.trans_lt o.x1⟩
  have h := Dp hv hk G ht
  have g0 : 0 ≤ min (β v k t / v t - k/(k+1)) (g1/2) :=
    le_min (G.gpos t ⟨tI.1, ht.2⟩).le (by have := G.g10; positivity)
  have := mul_nonneg (mul_nonneg (hv.pos tI).le (pow_nonneg x0.le k)) g0
  linarith

/-- Following earns something nonnegative. -/
lemma fol_nonneg (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ fol v k P t := by
  have o := G.ok
  have R : 0 ≤ v t - β v k t := (sub_pos.2 (β_lt hv hk ht)).le
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  rcases le_or_gt t P.d' with h1 | h1
  · rw [fol1 hv hk G ⟨ht.1, h1⟩]
    exact mul_nonneg R (pow_nonneg (div_nonneg (mul_nonneg ht.1.le o.y00.le) o.d'0.le) _)
  rcases le_or_gt t P.d with h2 | h2
  · rw [fol2 hv hk G ⟨h1, h2⟩]
    exact mul_nonneg (sub_nonneg.2 (lam_lt hv hk o h1.le h2).le)
      (pow_nonneg (by linarith [o.dx, o.d'0]) _)
  rcases le_or_gt t P.x with h3 | h3
  · exact le_trans (mul_nonneg R (pow_nonneg (d0.trans o.dx).le _)) (Dp_nonneg hv hk G ⟨h2, h3⟩)
  · rw [fol4 hv hk G ⟨h3, ht.2⟩]; exact mul_nonneg R (pow_nonneg ht.1.le _)

/-- Types up to `d` are best replying. -/
lemma low_types (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t c : ℝ} (ht : t ∈ Ioc 0 P.d)
    (c0 : 0 < c) : (v t - c) * (Fp v k P c)^k ≤ fol v k P t := by
  have o := G.ok
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have x0 : 0 < P.x := d0.trans o.dx
  have d1 : P.d < 1 := o.dx.trans o.x1
  have d'1 : P.d' < 1 := o.d'd.trans d1
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt d1⟩
  have dI : P.d ∈ Ioo (0:ℝ) 1 := ⟨d0, d1⟩
  have F0' := fol_nonneg hv hk G tI
  rcases le_or_gt (β v k P.x) c with hc | hc
  · have : v t - c ≤ 0 := by
      have := (hv.mono.monotoneOn tI dI ht.2).trans_lt G.vd
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg this (pow_nonneg (Fp_nonneg c) _)).trans F0'
  -- the value of `Φ` at `β s`, `s ≤ d'`, and at `λ r`
  have A : ∀ s ∈ Ioc 0 P.d', (v t - β v k s) * (Fp v k P (β v k s))^k
      = (P.y0/P.d')^k * Wf v k t s := by
    intro s hs
    rw [F1 hv hk G hs.1 hs.2]
    unfold Wf
    rw [show s * P.y0 / P.d' = (P.y0/P.d') * s by ring, mul_pow]; ring
  have d'F : (P.y0/P.d')^k * Wf v k t P.d' = Lm v k P t P.d' := by
    rw [Lm_eq hk o t le_rfl, lam_d' hk o, ← A P.d' ⟨o.d'0, le_rfl⟩, F1 hv hk G o.d'0 le_rfl,
      mul_div_cancel_left₀ _ o.d'0.ne']
    rfl
  have B : t ≤ P.d' → fol v k P t = (P.y0/P.d')^k * Wf v k t t := fun h => by
    rw [fol1 hv hk G ⟨ht.1, h⟩]; unfold Wf
    rw [show t * P.y0 / P.d' = (P.y0/P.d') * t by ring, mul_pow]; ring
  have C : P.d' < t → fol v k P t = Lm v k P t t := fun h => by
    rw [fol2 hv hk G ⟨h, ht.2⟩, Lm_eq hk o t h.le]
  have y' : 0 ≤ (P.y0/P.d')^k := pow_nonneg (div_nonneg o.y00.le o.d'0.le) _
  have D : ∀ r ∈ Icc P.d' P.d, Lm v k P t r ≤ fol v k P t := by
    intro r hr
    rcases le_or_gt t P.d' with h | h
    · refine (Lm_down hv hk o le_rfl h hr.1 hr.2 tI).trans ?_
      rw [← d'F, B h]
      exact mul_le_mul_of_nonneg_left (Wf_max hv hk o.d'0 d'1.le tI) y'
    · rw [C h]
      rcases le_total r t with c | c
      · exact Lm_up hv hk o hr.1 c ht.2 le_rfl tI
      · exact Lm_down hv hk o h.le le_rfl c hr.2 tI
  have sm := β_smono hv hk
  rcases le_or_gt c (β v k P.d') with h1 | h1
  · obtain ⟨s, hs, es⟩ : ∃ s ∈ Ioc 0 P.d', β v k s = c := by
      rcases h1.lt_or_eq with h | h
      · have d'x : β v k P.d' < β v k 1 := sm ⟨o.d'0.le, d'1.le⟩ ⟨zero_le_one, le_rfl⟩ d'1
        obtain ⟨s, sI, es⟩ := β_surj hv hk c0 (h.trans d'x)
        refine ⟨s, ⟨sI.1, le_of_lt ?_⟩, es⟩
        exact (sm.lt_iff_lt ⟨sI.1.le, sI.2.le⟩ ⟨o.d'0.le, d'1.le⟩).1 (es ▸ h)
      · exact ⟨P.d', ⟨o.d'0, le_rfl⟩, h.symm⟩
    rw [← es, A s hs]
    rcases le_or_gt t P.d' with h | h
    · rw [B h]
      exact mul_le_mul_of_nonneg_left (Wf_max hv hk hs.1 (hs.2.trans d'1.le) tI) y'
    · have m := mul_le_mul_of_nonneg_left (Wf_up hv hk hs.1 hs.2 h.le tI) y'
      rw [d'F] at m
      exact m.trans (D P.d' ⟨le_rfl, o.d'd.le⟩)
  rcases le_or_gt c (lam v k P P.d) with h2 | h2
  · have iv := intermediate_value_Icc o.d'd.le (lam_cont (k := k) hv hk o)
    obtain ⟨r, hr, er⟩ := iv ⟨(lam_d' (v := v) hk o).le.trans h1.le, h2⟩
    have r' : P.d' < r := by
      refine lt_of_le_of_ne hr.1 fun e => ?_
      rw [← e, lam_d' hk o] at er
      exact h1.ne er
    rw [← er, F2 hv hk G r' hr.2, ← Lm_eq hk o t hr.1]
    exact D r hr
  · rw [F3 hv hk G h2 hc.le]
    have m : (v t - c) * P.x^k ≤ Lm v k P t P.d := by
      rw [Lm_eq hk o t o.d'd.le, show P.x - P.d + P.d = P.x by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg x0.le _)
    exact m.trans (D P.d ⟨o.d'd.le, le_rfl⟩)

/-- Types above `d` do not gain by a bid that is at least `β x`. -/
lemma high_bids (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {t c : ℝ} (ht : t ∈ Ioo P.d 1)
    (hc : β v k P.x ≤ c) : (v t - c) * (Fp v k P c)^k ≤ fol v k P t := by
  have o := G.ok
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have x0 : 0 < P.x := d0.trans o.dx
  have tI : t ∈ Ioo (0:ℝ) 1 := ⟨d0.trans ht.1, ht.2⟩
  have sm := β_smono hv hk
  have xI : P.x ∈ Icc (0:ℝ) 1 := ⟨x0.le, o.x1.le⟩
  obtain ⟨s, hs, le⟩ : ∃ s ∈ Icc P.x 1,
      (v t - c) * (Fp v k P c)^k ≤ Wf v k t s := by
    rcases le_or_gt (β v k 1) c with h | h
    · have F1' : Fp v k P c = 1 := by
        refine le_antisymm (Fp_le_one c) ?_
        have := Fp_mono (v := v) (k := k) (P := P) h
        rwa [F4 hv hk G o.x1.le le_rfl] at this
      refine ⟨1, ⟨o.x1.le, le_rfl⟩, ?_⟩
      unfold Wf; rw [F1']; simp only [one_pow, mul_one]; linarith
    · have c0 : 0 < c := (β_pos hv hk x0 o.x1.le).trans_le hc
      obtain ⟨s, sI, es⟩ := β_surj hv hk c0 h
      have xs : P.x ≤ s := (sm.le_iff_le xI ⟨sI.1.le, sI.2.le⟩).1 (es ▸ hc)
      refine ⟨s, ⟨xs, sI.2.le⟩, le_of_eq ?_⟩
      unfold Wf; rw [← es, F4 hv hk G xs sI.2.le]
  refine le.trans ?_
  rcases le_or_gt t P.x with h | h
  · refine (Wf_down hv hk h hs.1 hs.2 tI).trans ?_
    unfold Wf
    have m : β v k t ≤ β v k P.x := sm.monotoneOn ⟨tI.1.le, tI.2.le⟩ xI h
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg x0.le _))
      (Dp_nonneg hv hk G ⟨ht.1, h⟩)
  · rw [fol4 hv hk G ⟨h, ht.2⟩]
    exact Wf_max hv hk (x0.trans_le hs.1) hs.2 tI

lemma Fp_le_x (hv : Val v) (hk : 1 ≤ k) (G : Good v k P g1) {c : ℝ} (hc : c ≤ β v k P.x) :
    Fp v k P c ≤ P.x := by
  have := Fp_mono (v := v) (k := k) (P := P) hc
  rwa [F4 hv hk G le_rfl G.ok.x1.le] at this

end B88c
end
end Pool3
section Usual
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B88c
open B77D

variable {v : ℝ → ℝ} {k : ℕ}

/-! The usual round, in the coordinate `u = t^k`. -/

def rt (k : ℕ) (u : ℝ) : ℝ := u^((k:ℝ)⁻¹)
def vv (v : ℝ → ℝ) (k : ℕ) (w : ℝ) : ℝ := v (rt k w)
/-- the equilibrium bid in the coordinate `u` -/
def aa (v : ℝ → ℝ) (k : ℕ) (w : ℝ) : ℝ := β v k (rt k w)
def a1 (v : ℝ → ℝ) (k : ℕ) (w : ℝ) : ℝ := (vv v k w - aa v k w)/w
def vv' (v : ℝ → ℝ) (k : ℕ) (w : ℝ) : ℝ := deriv v (rt k w) * ((k:ℝ)⁻¹ * w^((k:ℝ)⁻¹ - 1))
def a2 (v : ℝ → ℝ) (k : ℕ) (w : ℝ) : ℝ := (vv' v k w - 2 * a1 v k w)/w
/-- the gap function -/
def Lf (v : ℝ → ℝ) (k : ℕ) (u w : ℝ) : ℝ := vv v k u * (u - w) - (aa v k u * u - aa v k w * w)

lemma ik (hk : 1 ≤ k) : (0:ℝ) < (k:ℝ)⁻¹ := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  positivity

lemma rt_pow (hk : 1 ≤ k) {w : ℝ} (w0 : 0 ≤ w) : (rt k w)^k = w :=
  Real.rpow_inv_natCast_pow w0 (by omega)
lemma pow_rt (hk : 1 ≤ k) {t : ℝ} (t0 : 0 ≤ t) : rt k (t^k) = t :=
  Real.pow_rpow_inv_natCast t0 (by omega)
lemma rt_zero (hk : 1 ≤ k) : rt k 0 = 0 := Real.zero_rpow (ik hk).ne'
lemma rt_one : rt k 1 = 1 := Real.one_rpow _
lemma rt_smono (hk : 1 ≤ k) : StrictMonoOn (rt k) (Ici 0) :=
  fun _ hx _ _ h => Real.rpow_lt_rpow hx h (ik hk)
lemma rt_I (hk : 1 ≤ k) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) : rt k w ∈ Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg w0 _, Real.rpow_le_one w0 w1 (ik hk).le⟩
lemma rt_O (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) : rt k w ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos w0 _, Real.rpow_lt_one w0.le w1 (ik hk)⟩

lemma vv_meas (hv : Val v) : Measurable (vv v k) :=
  hv.meas.comp (measurable_id.pow_const _)

lemma aa_meas (hv : Val v) : Measurable (aa v k) :=
  (β_meas hv).comp (measurable_id.pow_const _)

lemma aa_zero (hk : 1 ≤ k) : aa v k 0 = 0 := by unfold aa; rw [rt_zero hk, β_zero hk]

lemma aa_smono (hv : Val v) (hk : 1 ≤ k) : StrictMonoOn (aa v k) (Icc 0 1) :=
  fun x hx y hy h => β_smono hv hk (rt_I hk hx.1 hx.2) (rt_I hk hy.1 hy.2)
    (rt_smono hk hx.1 hy.1 h)

/-- change of variables `y = r^k` -/
lemma cov (hk : 1 ≤ k) {t : ℝ} (t0 : 0 < t) :
    (fun r => r^k) '' Ioo 0 t = Ioo 0 (t^k) := by
  have k0 : k ≠ 0 := by omega
  ext y; constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨pow_pos hr.1 _, pow_lt_pow_left₀ hr.2 hr.1.le k0⟩
  · intro hy
    have h := rt_pow hk hy.1.le
    refine ⟨rt k y, ⟨Real.rpow_pos_of_pos hy.1 _, ?_⟩, h⟩
    exact lt_of_pow_lt_pow_left₀ k t0.le (h.symm ▸ hy.2)

lemma cov_abs (hk : 1 ≤ k) {t r : ℝ} (hr : r ∈ Ioo 0 t) :
    |(k:ℝ) * r^(k-1)| • vv v k (r^k) = k * (r^(k-1) * v r) := by
  have : 0 ≤ (k:ℝ) * r^(k-1) := by have := hr.1; positivity
  rw [abs_of_nonneg this, smul_eq_mul]
  unfold vv; rw [pow_rt hk hr.1.le]; ring

lemma vv_int (hv : Val v) (hk : 1 ≤ k) : IntegrableOn (vv v k) (Ioo 0 1) := by
  have k0 : k ≠ 0 := by omega
  have c := cov hk (t := 1) one_pos
  rw [one_pow] at c
  have H := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0:ℝ) 1)
    (f := fun r => r^k) (f' := fun r => (k:ℝ) * r^(k-1)) measurableSet_Ioo
    (fun x _ => (hasDerivAt_pow k x).hasDerivWithinAt)
    (fun x hx y hy h => (pow_left_inj₀ hx.1.le hy.1.le k0).1 h) (vv v k)
  rw [c] at H
  rw [H]
  refine IntegrableOn.congr_fun (Integrable.const_mul (hv.jc.intg ⟨one_pos, le_rfl⟩ (k-1))
    (k:ℝ)) (fun r hr => (cov_abs hk hr).symm) measurableSet_Ioo

lemma aa_int (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    aa v k w * w = ∫ y in (0:ℝ)..w, vv v k y := by
  rcases w0.lt_or_eq with w0' | h
  swap
  · rw [← h, mul_zero, intervalIntegral.integral_same]
  have k0 : k ≠ 0 := by omega
  set t := rt k w with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos w0' _
  have tk : t^k = w := rt_pow hk w0
  have t1 : t ≤ 1 := (rt_I hk w0 w1).2
  have c := cov hk t0
  rw [tk] at c
  have H := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) t)
    (f := fun r => r^k) (f' := fun r => (k:ℝ) * r^(k-1)) measurableSet_Ioo
    (fun x _ => (hasDerivAt_pow k x).hasDerivWithinAt)
    (fun x hx y hy h => (pow_left_inj₀ hx.1.le hy.1.le k0).1 h) (vv v k)
  rw [c] at H
  rw [intervalIntegral.integral_of_le w0, integral_Ioc_eq_integral_Ioo, H,
    setIntegral_congr_fun measurableSet_Ioo (fun r hr => cov_abs (v := v) hk hr),
    integral_const_mul]
  unfold aa β
  rw [← ht, tk]
  have e : ∫ r in Ioo 0 t, vw v k r = ∫ r in Ioo 0 t, r^(k-1) * v r := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    unfold vw
    exact indicator_of_mem (show r ∈ Ioo (0:ℝ) 1 from ⟨hr.1, hr.2.trans_le t1⟩) _
  rw [e]; have := w0'.ne'; field_simp

lemma vv_ii (hv : Val v) (hk : 1 ≤ k) {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    IntervalIntegrable (vv v k) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le xy]
  exact (vv_int hv hk).mono_set (Ioo_subset_Ioo x0 y1)

lemma vv_cont (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) :
    ContinuousAt (vv v k) w :=
  (hv.cont (rt_O hk w0 w1)).comp (Real.continuousAt_rpow_const w _ (Or.inl w0.ne'))

lemma vv_deriv (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) :
    HasDerivAt (vv v k) (vv' v k w) w := by
  have h1 : HasDerivAt v (deriv v (rt k w)) (rt k w) :=
    ((hv.cd.contDiffAt (isOpen_Ioo.mem_nhds (rt_O hk w0 w1))).differentiableAt
      one_ne_zero).hasDerivAt
  exact h1.comp w (Real.hasDerivAt_rpow_const (Or.inl w0.ne'))

lemma aa_deriv (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) :
    HasDerivAt (aa v k) (a1 v k w) w := by
  have I : HasDerivAt (fun z => ∫ y in (0:ℝ)..z, vv v k y) (vv v k w) w :=
    intervalIntegral.integral_hasDerivAt_right (vv_ii hv hk le_rfl w0.le w1.le)
      (vv_meas hv).stronglyMeasurable.stronglyMeasurableAtFilter (vv_cont hv hk w0 w1)
  have q := I.fun_div (hasDerivAt_id w) w0.ne'
  have e : (fun z => (∫ y in (0:ℝ)..z, vv v k y) / id z) =ᶠ[𝓝 w] aa v k := by
    filter_upwards [isOpen_Ioo.mem_nhds (show w ∈ Ioo (0:ℝ) 1 from ⟨w0, w1⟩)] with z hz
    rw [id, ← aa_int hv hk hz.1.le hz.2.le, mul_div_cancel_right₀ _ hz.1.ne']
  refine (q.congr_of_eventuallyEq e.symm).congr_deriv ?_
  unfold a1
  rw [← aa_int hv hk w0.le w1.le]
  simp only [id]
  have := w0.ne'
  field_simp

lemma a1_deriv (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) :
    HasDerivAt (a1 v k) (a2 v k w) w := by
  have q := ((vv_deriv hv hk w0 w1).sub (aa_deriv hv hk w0 w1)).fun_div (hasDerivAt_id w) w0.ne'
  refine q.congr_deriv ?_
  unfold a2 a1
  simp only [id, Pi.sub_apply]
  have := w0.ne'
  field_simp
  ring

lemma a1_pos (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) : 0 < a1 v k w :=
  div_pos (sub_pos.2 (β_lt hv hk (rt_O hk w0 w1))) w0

lemma vv'_cont (hv : Val v) (hk : 1 ≤ k) {w : ℝ} (w0 : 0 < w) (w1 : w < 1) :
    ContinuousAt (vv' v k) w := by
  have d : ContinuousAt (deriv v) (rt k w) :=
    ((hv.cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (isOpen_Ioo.mem_nhds (rt_O hk w0 w1)))
  exact (d.comp (Real.continuousAt_rpow_const w _ (Or.inl w0.ne'))).mul
    (continuousAt_const.mul (Real.continuousAt_rpow_const w _ (Or.inl w0.ne')))

/-- bounds for `a'`, `a''` on a compact inside `(0,1)`, and a lower bound for `vv'` -/
lemma cpt (hv : Val v) (hk : 1 ≤ k) {lo hi : ℝ} (lo0 : 0 < lo) (lh : lo ≤ hi) (hi1 : hi < 1) :
    ∃ amin amax K m : ℝ, 0 < amin ∧ 0 < amax ∧ 0 ≤ K ∧ 0 < m ∧ ∀ w ∈ Icc lo hi,
      amin ≤ a1 v k w ∧ a1 v k w ≤ amax ∧ |a2 v k w| ≤ K ∧ m ≤ vv' v k w := by
  have I : ∀ w ∈ Icc lo hi, 0 < w ∧ w < 1 := fun w h => ⟨lo0.trans_le h.1, h.2.trans_lt hi1⟩
  have ne : (Icc lo hi).Nonempty := ⟨lo, le_rfl, lh⟩
  have c1 : ContinuousOn (a1 v k) (Icc lo hi) := fun w h =>
    (a1_deriv hv hk (I w h).1 (I w h).2).continuousAt.continuousWithinAt
  have cv : ContinuousOn (vv' v k) (Icc lo hi) := fun w h =>
    (vv'_cont hv hk (I w h).1 (I w h).2).continuousWithinAt
  have c2 : ContinuousOn (a2 v k) (Icc lo hi) :=
    (cv.sub (continuousOn_const.mul c1)).div continuousOn_id fun w h => (I w h).1.ne'
  obtain ⟨x, hx, mn⟩ := isCompact_Icc.exists_isMinOn ne c1
  obtain ⟨y, hy, mx⟩ := isCompact_Icc.exists_isMaxOn ne c1
  obtain ⟨z, hz, mz⟩ := isCompact_Icc.exists_isMinOn ne cv
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn c2
  refine ⟨a1 v k x, a1 v k y, K, vv' v k z, a1_pos hv hk (I x hx).1 (I x hx).2,
    a1_pos hv hk (I y hy).1 (I y hy).2, (norm_nonneg _).trans (hK x hx), ?_,
    fun w h => ⟨mn h, mx h, hK w h, mz h⟩⟩
  refine mul_pos (hv.dpos _ (rt_O hk (I z hz).1 (I z hz).2)) (mul_pos (ik hk)
    (Real.rpow_pos_of_pos (I z hz).1 _))

section Cpt
variable {lo hi amin amax K m : ℝ}

lemma aa_lip (hv : Val v) (hk : 1 ≤ k) (lo0 : 0 < lo) (hi1 : hi < 1)
    (B : ∀ w ∈ Icc lo hi, amin ≤ a1 v k w ∧ a1 v k w ≤ amax ∧ |a2 v k w| ≤ K ∧ m ≤ vv' v k w)
    {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (xy : x ≤ y) :
    amin * (y - x) ≤ aa v k y - aa v k x ∧ aa v k y - aa v k x ≤ amax * (y - x) := by
  have d : ∀ w ∈ Icc lo hi, HasDerivAt (aa v k) (a1 v k w) w := fun w h =>
    aa_deriv hv hk (lo0.trans_le h.1) (h.2.trans_lt hi1)
  have c : ContinuousOn (aa v k) (Icc lo hi) := fun w h => (d w h).continuousAt.continuousWithinAt
  have dd : DifferentiableOn ℝ (aa v k) (interior (Icc lo hi)) := fun w h =>
    (d w (interior_subset h)).differentiableAt.differentiableWithinAt
  constructor
  · refine (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv c dd (fun w h => ?_) x hx y hy xy
    rw [(d w (interior_subset h)).deriv]; exact (B w (interior_subset h)).1
  · refine (convex_Icc lo hi).image_sub_le_mul_sub_of_deriv_le c dd (fun w h => ?_) x hx y hy xy
    rw [(d w (interior_subset h)).deriv]; exact (B w (interior_subset h)).2.1

lemma aa_taylor (hv : Val v) (hk : 1 ≤ k) (lo0 : 0 < lo) (hi1 : hi < 1) (K0 : 0 ≤ K)
    (B : ∀ w ∈ Icc lo hi, amin ≤ a1 v k w ∧ a1 v k w ≤ amax ∧ |a2 v k w| ≤ K ∧ m ≤ vv' v k w)
    {x y : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    |aa v k y - aa v k x - a1 v k x * (y - x)| ≤ K * (y - x)^2 := by
  have I : uIcc x y ⊆ Icc lo hi := uIcc_subset_Icc hx hy
  have D : ∀ w ∈ uIcc x y, HasDerivAt (fun z => aa v k z - a1 v k x * z) (a1 v k w - a1 v k x) w := by
    intro w h
    have h' := I h
    refine ((aa_deriv hv hk (lo0.trans_le h'.1) (h'.2.trans_lt hi1)).sub
      ((hasDerivAt_id w).const_mul (a1 v k x))).congr_deriv ?_
    rw [mul_one]
  have bd : ∀ w ∈ uIcc x y, ‖a1 v k w - a1 v k x‖ ≤ K * |y - x| := by
    intro w h
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := K)
      (f := a1 v k) (f' := a2 v k) (s := Icc lo hi)
      (fun z hz => (a1_deriv hv hk (lo0.trans_le hz.1) (hz.2.trans_lt hi1)).hasDerivWithinAt)
      (fun z hz => (B z hz).2.2.1) (convex_Icc lo hi) hx (I h)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K0)
    exact abs_sub_left_of_mem_uIcc h
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun w h => (D w h).hasDerivWithinAt) bd (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← pow_two] at this
  refine le_of_eq_of_le (congrArg _ ?_) this
  ring

end Cpt

/-! ### the gap function -/

lemma Lf_int (hv : Val v) (hk : 1 ≤ k) {u w : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (w0 : 0 ≤ w)
    (w1 : w ≤ 1) : Lf v k u w = ∫ y in w..u, (vv v k u - vv v k y) := by
  have h : IntervalIntegrable (vv v k) volume w u := by
    rcases le_total w u with c | c
    · exact vv_ii hv hk w0 c u1
    · exact (vv_ii hv hk u0 c w1).symm
  have e := intervalIntegral.integral_interval_sub_left (vv_ii hv hk le_rfl u0 u1)
    (vv_ii hv hk le_rfl w0 w1)
  unfold Lf
  rw [aa_int hv hk u0 u1, aa_int hv hk w0 w1, intervalIntegral.integral_sub
    intervalIntegrable_const h, intervalIntegral.integral_const, smul_eq_mul, e]
  ring

lemma vv_mono (hv : Val v) (hk : 1 ≤ k) : StrictMonoOn (vv v k) (Ioo 0 1) :=
  fun x hx y hy h => hv.mono (rt_O hk hx.1 hx.2) (rt_O hk hy.1 hy.2)
    (rt_smono hk hx.1.le hy.1.le h)

lemma Lf_nonneg (hv : Val v) (hk : 1 ≤ k) {u w : ℝ} (u0 : 0 < u) (u1 : u < 1) (w0 : 0 ≤ w)
    (w1 : w ≤ 1) : 0 ≤ Lf v k u w := by
  rw [Lf_int hv hk u0.le u1.le w0 w1]
  rcases le_total w u with c | c
  · have := intervalIntegral.integral_mono_on_of_le_Ioo c
      (intervalIntegrable_const (c := (0:ℝ)))
      ((intervalIntegrable_const (c := vv v k u)).sub (vv_ii hv hk w0 c u1.le))
      (fun y hy => sub_nonneg.2 ((vv_mono hv hk).monotoneOn
        ⟨w0.trans_lt hy.1, hy.2.trans u1⟩ ⟨u0, u1⟩ hy.2.le))
    simpa using this
  · have := intervalIntegral.integral_mono_on_of_le_Ioo c
      ((intervalIntegrable_const (c := vv v k u)).sub (vv_ii hv hk u0.le c w1))
      (intervalIntegrable_const (c := (0:ℝ)))
      (fun y hy => sub_nonpos.2 ((vv_mono hv hk).monotoneOn ⟨u0, u1⟩
        ⟨u0.trans hy.1, hy.2.trans_le w1⟩ hy.1.le))
    rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_zero, Pi.sub_apply] at this
    linarith

/-- further from `u` on the left, the gap is larger -/
lemma Lf_left (hv : Val v) (hk : 1 ≤ k) {u w1 w2 : ℝ} (u1 : u < 1) (w0 : 0 ≤ w1) (h : w1 ≤ w2)
    (h' : w2 ≤ u) (u0 : 0 < u) : Lf v k u w2 ≤ Lf v k u w1 := by
  have w21 : w2 ≤ 1 := h'.trans u1.le
  have H := Lf_nonneg hv hk (u := u) (w := w2) u0 u1 (w0.trans h) w21
  have e : Lf v k u w1 - Lf v k u w2 = ∫ y in w1..w2, (vv v k u - vv v k y) := by
    rw [Lf_int hv hk u0.le u1.le w0 (h.trans w21), Lf_int hv hk u0.le u1.le (w0.trans h) w21]
    have f : ∀ a b, 0 ≤ a → a ≤ b → b ≤ u →
        IntervalIntegrable (fun y => vv v k u - vv v k y) volume a b := fun a b a0 ab bu =>
      intervalIntegrable_const.sub (vv_ii hv hk a0 ab (bu.trans u1.le))
    rw [← intervalIntegral.integral_add_adjacent_intervals (f w1 w2 w0 h h')
      (f w2 u (w0.trans h) h' le_rfl)]
    ring
  have := intervalIntegral.integral_mono_on_of_le_Ioo h (intervalIntegrable_const (c := (0:ℝ)))
    ((intervalIntegrable_const (c := vv v k u)).sub (vv_ii hv hk w0 h w21))
    (fun y hy => sub_nonneg.2 ((vv_mono hv hk).monotoneOn
      ⟨w0.trans_lt hy.1, (hy.2.trans_le h').trans u1⟩ ⟨u0, u1⟩ (hy.2.le.trans h')))
  simp only [intervalIntegral.integral_zero, Pi.sub_apply] at this
  linarith

/-- a larger `u` above `w` gives a larger gap -/
lemma Lf_right (hv : Val v) (hk : 1 ≤ k) {w u1 u2 : ℝ} (w0 : 0 ≤ w) (h : w ≤ u1) (h' : u1 ≤ u2)
    (u10 : 0 < u1) (u21 : u2 < 1) : Lf v k u1 w ≤ Lf v k u2 w := by
  have u11 : u1 < 1 := h'.trans_lt u21
  have u20 : 0 < u2 := u10.trans_le h'
  have w1 : w ≤ 1 := h.trans u11.le
  have m : vv v k u1 ≤ vv v k u2 :=
    (vv_mono hv hk).monotoneOn ⟨u10, u11⟩ ⟨u20, u21⟩ h'
  -- `Lf u2 w - Lf u1 w = Lf u2 u1 + (vv u2 - vv u1) (u1 - w)`
  have e : Lf v k u2 w = Lf v k u1 w + Lf v k u2 u1 + (vv v k u2 - vv v k u1) * (u1 - w) := by
    unfold Lf; ring
  rw [e]
  have := Lf_nonneg hv hk u20 u21 u10.le u11.le
  have := mul_nonneg (sub_nonneg.2 m) (sub_nonneg.2 h)
  linarith

/-- the mirror image: `u` further below `w` -/
lemma Lf_right' (hv : Val v) (hk : 1 ≤ k) {w u1 u2 : ℝ} (h : u1 ≤ u2) (h' : u2 ≤ w)
    (u10 : 0 < u1) (w1 : w ≤ 1) (u21 : u2 < 1) : Lf v k u2 w ≤ Lf v k u1 w := by
  have u11 : u1 < 1 := h.trans_lt u21
  have u20 : 0 < u2 := u10.trans_le h
  have m : vv v k u1 ≤ vv v k u2 :=
    (vv_mono hv hk).monotoneOn ⟨u10, u11⟩ ⟨u20, u21⟩ h
  have e : Lf v k u1 w = Lf v k u2 w + Lf v k u1 u2 + (vv v k u2 - vv v k u1) * (w - u2) := by
    unfold Lf; ring
  rw [e]
  have := Lf_nonneg hv hk u10 u11 u20.le u21.le
  have := mul_nonneg (sub_nonneg.2 m) (sub_nonneg.2 h')
  linarith

lemma Lf_quad (hv : Val v) (hk : 1 ≤ k) {lo hi amin amax K m : ℝ} (lo0 : 0 < lo) (hi1 : hi < 1)
    (B : ∀ w ∈ Icc lo hi, amin ≤ a1 v k w ∧ a1 v k w ≤ amax ∧ |a2 v k w| ≤ K ∧ m ≤ vv' v k w)
    {u w : ℝ} (hu : u ∈ Icc lo hi) (hw : w ∈ Icc lo hi) : m/2 * (u - w)^2 ≤ Lf v k u w := by
  have I : ∀ z ∈ Icc lo hi, 0 < z ∧ z < 1 := fun z h => ⟨lo0.trans_le h.1, h.2.trans_lt hi1⟩
  have d : ∀ z ∈ Icc lo hi, HasDerivAt (vv v k) (vv' v k z) z := fun z h =>
    vv_deriv hv hk (I z h).1 (I z h).2
  have c : ContinuousOn (vv v k) (Icc lo hi) := fun z h => (d z h).continuousAt.continuousWithinAt
  have mv : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → m * (y - x) ≤ vv v k y - vv v k x :=
    fun x hx y hy xy => (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv c
      (fun z h => (d z (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun z h => by rw [(d z (interior_subset h)).deriv]; exact (B z (interior_subset h)).2.2.2)
      x hx y hy xy
  rw [Lf_int hv hk (I u hu).1.le (I u hu).2.le (I w hw).1.le (I w hw).2.le]
  have lin : ∀ a b : ℝ, ∫ y in a..b, m * (u - y) = m * ((u - a)^2 - (u - b)^2)/2 := by
    intro a b
    have h : ∀ y ∈ uIcc a b, HasDerivAt (fun y => -(m * (u - y)^2 / 2)) (m * (u - y)) y := by
      intro y _
      refine ((((hasDerivAt_id y).const_sub u).fun_pow 2).const_mul m |>.div_const 2 |>.neg
        ).congr_deriv ?_
      simp only [id]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    ring
  have ci : ∀ a b : ℝ, IntervalIntegrable (fun y => m * (u - y)) volume a b := fun a b =>
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rcases le_total w u with h | h
  · have sub : Icc w u ⊆ Icc lo hi := Icc_subset_Icc hw.1 hu.2
    have ii : IntervalIntegrable (fun y => vv v k u - vv v k y) volume w u :=
      intervalIntegrable_const.sub (vv_ii hv hk (I w hw).1.le h (I u hu).2.le)
    have := intervalIntegral.integral_mono_on h (ci w u) ii fun y hy => mv y (sub hy) u hu hy.2
    rw [lin] at this
    linear_combination this
  · have sub : Icc u w ⊆ Icc lo hi := Icc_subset_Icc hu.1 hw.2
    have ii : IntervalIntegrable (fun y => vv v k u - vv v k y) volume u w :=
      intervalIntegrable_const.sub (vv_ii hv hk (I u hu).1.le h (I w hw).2.le)
    have := intervalIntegral.integral_mono_on h ii (ci u w) fun y hy => by
      have := mv u hu y (sub hy) hy.1
      linarith
    rw [lin] at this
    rw [intervalIntegral.integral_symm]
    linear_combination this

end B88c
end
end Usual
section Main
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B88c
open B77D

variable {v : ℝ → ℝ} {k : ℕ}

/-! ### the shift `κ` and the inverse of `w ↦ w + e κ w` -/

def kp (U1 U2 Y : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  min 1 (max 0 ((w - U1)/(U2 - U1))) * (max 0 (min 1 (Y - w)))^n

section Kp
variable {U1 U2 Y : ℝ} {n : ℕ}

lemma kp_I (w : ℝ) : kp U1 U2 Y n w ∈ Icc (0:ℝ) 1 := by
  have a0 : 0 ≤ min 1 (max 0 ((w - U1)/(U2 - U1))) := le_min zero_le_one (le_max_left _ _)
  have b0 : 0 ≤ max 0 (min 1 (Y - w)) := le_max_left _ _
  have b1 : max 0 (min 1 (Y - w)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  exact ⟨mul_nonneg a0 (pow_nonneg b0 _),
    mul_le_one₀ (min_le_left _ _) (pow_nonneg b0 _) (pow_le_one₀ b0 b1)⟩

lemma kp_cont : Continuous (kp U1 U2 Y n) := by
  unfold kp
  fun_prop

lemma kp_lip (h : U1 < U2) (x y : ℝ) :
    |kp U1 U2 Y n x - kp U1 U2 Y n y| ≤ (1/(U2 - U1) + n) * |x - y| := by
  set r : ℝ → ℝ := fun w => min 1 (max 0 ((w - U1)/(U2 - U1))) with hr
  set m : ℝ → ℝ := fun w => max 0 (min 1 (Y - w)) with hm
  have e : ∀ w, kp U1 U2 Y n w = r w * (m w)^n := fun w => rfl
  have d : 0 < U2 - U1 := sub_pos.2 h
  have r0 : ∀ w, 0 ≤ r w := fun w => le_min zero_le_one (le_max_left _ _)
  have r1 : ∀ w, r w ≤ 1 := fun w => min_le_left _ _
  have m0 : ∀ w, 0 ≤ m w := fun w => le_max_left _ _
  have m1 : ∀ w, m w ≤ 1 := fun w => max_le zero_le_one (min_le_left _ _)
  have rl : |r x - r y| ≤ 1/(U2 - U1) * |x - y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos d]
    exact le_of_eq (by rw [show x - U1 - (y - U1) = x - y by ring]; ring)
  have ml : |m x - m y| ≤ |x - y| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show Y - x - (Y - y) = -(x - y) by ring, abs_neg]
  have pl : |(m x)^n - (m y)^n| ≤ n * |x - y| := by
    refine (abs_pow_sub_pow_le (m x) (m y) n).trans ?_
    have mx : max |m x| |m y| ≤ 1 := by
      rw [abs_of_nonneg (m0 x), abs_of_nonneg (m0 y)]; exact max_le (m1 x) (m1 y)
    have mx0 : 0 ≤ max |m x| |m y| := (abs_nonneg _).trans (le_max_left _ _)
    calc |m x - m y| * n * max |m x| |m y| ^ (n-1) ≤ |x - y| * n * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right ml (Nat.cast_nonneg _))
            (pow_le_one₀ mx0 mx) (pow_nonneg mx0 _)
            (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      _ = n * |x - y| := by ring
  rw [e, e, show r x * m x ^ n - r y * m y ^ n
    = r x * (m x ^ n - m y ^ n) + (r x - r y) * m y ^ n by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (r0 x), abs_of_nonneg (pow_nonneg (m0 y) n), add_mul,
    add_comm (1/(U2 - U1) * |x - y|)]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (r1 x)).trans pl)
    ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (m0 y) (m1 y))).trans rl)

lemma kp_low (h : U1 < U2) {w : ℝ} (hw : w ≤ U1) : kp U1 U2 Y n w = 0 := by
  unfold kp
  have : (w - U1)/(U2 - U1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hw) (sub_pos.2 h).le
  rw [max_eq_left this, min_eq_right zero_le_one, zero_mul]

lemma kp_high (hn : n ≠ 0) {w : ℝ} (hw : Y ≤ w) : kp U1 U2 Y n w = 0 := by
  unfold kp
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hw)), zero_pow hn, mul_zero]

lemma kp_mid (h : U1 < U2) (Y1 : Y ≤ 1) {w : ℝ} (w0 : 0 ≤ w) (hw : U2 ≤ w) :
    kp U1 U2 Y n w = (max 0 (Y - w))^n := by
  unfold kp
  have : 1 ≤ (w - U1)/(U2 - U1) := (one_le_div (sub_pos.2 h)).2 (by linarith)
  rw [max_eq_right (zero_le_one.trans this), min_eq_left this, one_mul,
    min_eq_right (by linarith : Y - w ≤ 1)]

end Kp

def gi (h : ℝ → ℝ) (e u : ℝ) : ℝ := sInf {w | w ∈ Icc (0:ℝ) 1 ∧ min u 1 ≤ w + e * h w}

section Gi
variable {h : ℝ → ℝ} {e L : ℝ}

structure Sh (h : ℝ → ℝ) (e L : ℝ) : Prop where
  cont : Continuous h
  h0 : h 0 = 0
  h1 : h 1 = 0
  lip : ∀ x y, |h x - h y| ≤ L * |x - y|
  small : |e| * L ≤ 1/2

lemma Sh.f_mono (S : Sh h e L) {x y : ℝ} (xy : x ≤ y) :
    (y - x)/2 ≤ (y + e * h y) - (x + e * h x) := by
  have a : |e * (h y - h x)| ≤ (y - x)/2 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (S.lip y x) (abs_nonneg e)
    rw [abs_of_nonneg (sub_nonneg.2 xy), ← mul_assoc] at this
    have := mul_le_mul_of_nonneg_right S.small (sub_nonneg.2 xy)
    linarith
  have := (abs_le.1 a).1
  have : e * (h y - h x) = e * h y - e * h x := by ring
  linarith

lemma Sh.f_smono (S : Sh h e L) : StrictMono (fun w => w + e * h w) := fun x y xy => by
  have := S.f_mono xy.le
  show x + e * h x < y + e * h y
  linarith

lemma gi_bdd (u : ℝ) : BddBelow {w | w ∈ Icc (0:ℝ) 1 ∧ min u 1 ≤ w + e * h w} :=
  ⟨0, fun _ h => h.1.1⟩

lemma Sh.ne (S : Sh h e L) (u : ℝ) :
    (1:ℝ) ∈ {w | w ∈ Icc (0:ℝ) 1 ∧ min u 1 ≤ w + e * h w} :=
  ⟨⟨zero_le_one, le_rfl⟩, by rw [S.h1, mul_zero, add_zero]; exact min_le_right _ _⟩

lemma Sh.gi_I (S : Sh h e L) (u : ℝ) : gi h e u ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf ⟨1, S.ne u⟩ fun _ w => w.1.1, csInf_le (gi_bdd u) (S.ne u)⟩

lemma Sh.gi_mono (S : Sh h e L) : Monotone (gi h e) := fun x y xy =>
  csInf_le_csInf (gi_bdd x) ⟨1, S.ne y⟩ fun _ w =>
    ⟨w.1, (min_le_min xy le_rfl).trans w.2⟩

lemma Sh.gi_spec (S : Sh h e L) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    gi h e u + e * h (gi h e u) = u := by
  have c : ContinuousOn (fun w => w + e * h w) (Icc 0 1) :=
    (continuous_id.add (continuous_const.mul S.cont)).continuousOn
  obtain ⟨w, wI, ew⟩ : u ∈ (fun w => w + e * h w) '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one c ?_
    rw [S.h0, S.h1]; simpa using ⟨u0, u1⟩
  have : gi h e u = w := by
    refine le_antisymm (csInf_le (gi_bdd u) ⟨wI, ?_⟩) (le_csInf ⟨1, S.ne u⟩ fun z hz => ?_)
    · rw [min_eq_left u1]; exact ew.ge
    · have := hz.2
      rw [min_eq_left u1] at this
      exact S.f_smono.le_iff_le.1 (ew.le.trans this)
  rw [this]; exact ew

lemma Sh.gi_lt (S : Sh h e L) {u w : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    gi h e u < w ↔ u < w + e * h w := by
  have := S.f_smono.lt_iff_lt (a := gi h e u) (b := w)
  rw [S.gi_spec u0 u1] at this
  exact this.symm

end Gi

/-! ### the bid of the usual round -/

def ub (v : ℝ → ℝ) (k : ℕ) (h : ℝ → ℝ) (e t : ℝ) : ℝ := aa v k (gi h e (t^k))

section Ub
variable {h : ℝ → ℝ} {e L : ℝ}

lemma ub_meas (hv : Val v) (S : Sh h e L) : Measurable (ub v k h e) :=
  (aa_meas hv).comp (S.gi_mono.measurable.comp (measurable_id.pow_const k))

lemma ub_I (hv : Val v) (hk : 1 ≤ k) (S : Sh h e L) (t : ℝ) :
    ub v k h e t ∈ Icc 0 (aa v k 1) := by
  have g := S.gi_I (t^k)
  have m := (aa_smono hv hk).monotoneOn
  have a := m (left_mem_Icc.2 zero_le_one) g g.1
  rw [aa_zero hk] at a
  exact ⟨a, m g (right_mem_Icc.2 zero_le_one) g.2⟩

/-- **The winning probability of one rival**: `(w + e h w)^(1/k)`. -/
lemma ub_law (hv : Val v) (hk : 1 ≤ k) (S : Sh h e L) {w : ℝ} (wI : w ∈ Icc (0:ℝ) 1)
    (hI : w + e * h w ∈ Icc (0:ℝ) 1) :
    (τ.real {t | ub v k h e t < aa v k w})^k = w + e * h w := by
  have k0 : k ≠ 0 := by omega
  have r := rt_I hk hI.1 hI.2
  have es : {t | ub v k h e t < aa v k w} ∩ Ioo 0 1 = Ioo 0 (rt k (w + e * h w)) := by
    ext t
    have key : t ∈ Ioo (0:ℝ) 1 → (ub v k h e t < aa v k w ↔ t < rt k (w + e * h w)) := by
      intro ht
      have tk0 : 0 ≤ t^k := pow_nonneg ht.1.le _
      have tk1 : t^k ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      unfold ub
      rw [(aa_smono hv hk).lt_iff_lt (S.gi_I _) wI, S.gi_lt tk0 tk1]
      conv_rhs => rw [← pow_rt hk ht.1.le]
      exact ((rt_smono hk).lt_iff_lt tk0 hI.1).symm
    exact ⟨fun x => ⟨x.2.1, (key x.2).1 x.1⟩,
      fun x => ⟨(key ⟨x.1, x.2.trans_le r.2⟩).2 x.2, x.1, x.2.trans_le r.2⟩⟩
  have : τ.real {t | ub v k h e t < aa v k w} = rt k (w + e * h w) := by
    unfold τ
    rw [measureReal_restrict_apply' measurableSet_Ioo, es, Real.volume_real_Ioo_of_le r.1,
      sub_zero]
  rw [this, rt_pow hk hI.1]

lemma ub_inj (hv : Val v) (hk : 1 ≤ k) (S : Sh h e L) (c : ℝ) :
    ∀ᵐ t ∂τ, ub v k h e t ≠ c := by
  have k0 : k ≠ 0 := by omega
  have sub : Set.Subsingleton {t | t ∈ Ioo (0:ℝ) 1 ∧ ub v k h e t = c} := by
    intro x hx y hy
    have q : gi h e (x^k) = gi h e (y^k) :=
      (aa_smono hv hk).injOn (S.gi_I _) (S.gi_I _) (hx.2.trans hy.2.symm)
    have s : ∀ t ∈ Ioo (0:ℝ) 1, gi h e (t^k) + e * h (gi h e (t^k)) = t^k := fun t ht =>
      S.gi_spec (pow_nonneg ht.1.le _) (pow_le_one₀ ht.1.le ht.2.le)
    have : x^k = y^k := by rw [← s x hx.1, ← s y hy.1, q]
    exact (pow_left_inj₀ hx.1.1.le hy.1.1.le k0).1 this
  unfold τ
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [sub.countable.ae_notMem volume] with t ht h1 h2
  exact ht ⟨h1, h2⟩

end Ub

lemma ev_le {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : f 0 < g 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f ε ≤ g ε :=
  nhdsWithin_le_nhds (((cf.tendsto 0).eventually_lt (cg.tendsto 0) h).mono fun _ => le_of_lt)

/-! ### the three-point common signal -/

def sig (ε : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal ε • Measure.dirac 0 + ENNReal.ofReal ((1-ε)/2) • Measure.dirac 1
    + ENNReal.ofReal ((1-ε)/2) • Measure.dirac 2

lemma sig_prob {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) : IsProbabilityMeasure (sig ε) := by
  constructor
  have h : 0 ≤ (1-ε)/2 := by linarith
  simp only [sig, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add e0 h, ← ENNReal.ofReal_add (add_nonneg e0 h) h,
    ← ENNReal.ofReal_one]
  congr 1; ring

lemma sig_int {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (f : Fin 3 → ℝ) :
    ∫ s, f s ∂(sig ε) = ε * f 0 + (1-ε)/2 * (f 1 + f 2) := by
  have h : 0 ≤ (1-ε)/2 := by linarith
  have i : ∀ (c : ℝ) (a : Fin 3), Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
    fun c a => (Integrable.of_finite (μ := Measure.dirac a)).smul_measure ENNReal.ofReal_ne_top
  unfold sig
  rw [integral_add_measure ((i _ _).add_measure (i _ _)) (i _ _),
    integral_add_measure (i _ _) (i _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal e0,
    ENNReal.toReal_ofReal h, smul_eq_mul]
  ring

end B88c
end
end Main
section Theorem
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace B88c
open B77D

variable {v : ℝ → ℝ} {k : ℕ}

set_option maxHeartbeats 2000000 in
/-- **The bottom of the law.**  The play: with probability `ε` the pool round, otherwise the usual
round with one of two shifts.  No ties, no regret against fixed bids, and not `β`. -/
theorem bottom_play (hv : Val v) (hk : 1 ≤ k) {x : ℝ} (x0 : 0 < x) (x1 : x < 1)
    (H : ∀ t ∈ Ioc 0 x, (k:ℝ)/(k+1) * v t < β v k t) :
    ∃ (β0 : Fin 3 × (ℝ × ℝ) → ℝ) (σ : Measure (Fin 3)), IsProbabilityMeasure σ ∧
      Measurable β0 ∧ (∀ p, 0 ≤ β0 p) ∧ (∀ p, β0 p ≤ β v k 1) ∧
      (∀ s c, ∀ᵐ w ∂ν τ, β0 (s,w) ≠ c) ∧
      (∀ G : Rule k (Fin 3) ℝ, (∀ i, G.B i = β0) → G.NFR σ τ v) ∧
      0 < (σ.prod (ν τ)) {p | β0 p ≠ β v k p.2.1} := by
  have k0 : k ≠ 0 := by omega
  have kR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have sm := β_smono hv hk
  -- the fixed points of the construction
  set U1 := (x/4)^k with hU1
  set U2 := (x/2)^k with hU2
  set U3 := (3*x/4)^k with hU3
  set X := x^k with hX
  set Y := ((x+1)/2)^k with hY
  set M := (X+Y)/2 with hM
  have U10 : 0 < U1 := pow_pos (by linarith) _
  have U12 : U1 < U2 := pow_lt_pow_left₀ (by linarith) (by linarith) k0
  have U23 : U2 < U3 := pow_lt_pow_left₀ (by linarith) (by linarith) k0
  have U3X : U3 < X := pow_lt_pow_left₀ (by linarith) (by linarith) k0
  have XY : X < Y := pow_lt_pow_left₀ (by linarith) x0.le k0
  have Y1 : Y < 1 := pow_lt_one₀ (by linarith) (by linarith) k0
  have X0 : 0 < X := pow_pos x0 _
  have X1 : X ≤ 1 := pow_le_one₀ x0.le x1.le
  have XM : X < M := by rw [hM]; linarith
  have MY : M < Y := by rw [hM]; linarith
  set lo := U1/2 with hlo
  set hi := (1+Y)/2 with hhi
  have lo0 : 0 < lo := by rw [hlo]; linarith
  have Yhi : Y < hi := by rw [hhi]; linarith
  have hi1 : hi < 1 := by rw [hhi]; linarith
  have lU1 : lo < U1 := by rw [hlo]; linarith
  obtain ⟨amin, amax, K, m, amin0, amax0, K0, m0, Bd⟩ :=
    cpt (v := v) (k := k) hv hk lo0 (show lo ≤ hi by linarith) hi1
  have J : ∀ z, lo ≤ z → z ≤ hi → z ∈ Icc lo hi := fun z a b => ⟨a, b⟩
  set c2 := m/2 with hc2
  have c20 : 0 < c2 := by rw [hc2]; linarith
  set n := ⌈2*(2*K+1)/amin⌉₊ + 2 with hn
  have n2 : 2 ≤ n := by omega
  have n0 : n ≠ 0 := by omega
  have nR : (2:ℝ) ≤ n := by exact_mod_cast n2
  have nK : 1 ≤ amin * n/2 - 2*K := by
    have h1 : 2*(2*K+1)/amin ≤ (n:ℝ) := by
      have := Nat.le_ceil (2*(2*K+1)/amin)
      have e : (n:ℝ) = (⌈2*(2*K+1)/amin⌉₊ : ℝ) + 2 := by rw [hn]; push_cast; ring
      linarith
    rw [div_le_iff₀ amin0] at h1
    linarith
  set Lk := 1/(U2 - U1) + (n:ℝ) with hLk
  have Lk0 : 0 < Lk := by
    have : 0 < 1/(U2 - U1) := one_div_pos.2 (sub_pos.2 U12)
    rw [hLk]; linarith
  set C1 := amax * Lk + K with hC1
  have C10 : 0 < C1 := by have := mul_pos amax0 Lk0; rw [hC1]; linarith
  set h := kp U1 U2 Y n with hh
  -- the gap `β/v - (N-1)/N`
  set g : ℝ → ℝ := fun t => β v k t / v t - k/(k+1) with hg
  have gpos : ∀ t ∈ Ioc 0 x, 0 < g t := by
    intro t ht
    have vt := hv.pos ⟨ht.1, ht.2.trans_lt x1⟩
    have := H t ht
    rw [hg]
    exact sub_pos.2 ((lt_div_iff₀ vt).2 this)
  have gmin : ∀ a, 0 < a → a ≤ x → ∃ c, 0 < c ∧ ∀ t ∈ Icc a x, c ≤ g t := by
    intro a a0 ax
    have I : ∀ t ∈ Icc a x, t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨a0.trans_le ht.1, ht.2.trans_lt x1⟩
    have c : ContinuousOn g (Icc a x) := by
      have cv : ContinuousOn v (Icc a x) := fun t ht => (hv.cont (I t ht)).continuousWithinAt
      have cβ : ContinuousOn (β v k) (Icc a x) :=
        (hv.jc.bet_cont_Ioc hk).mono (fun t ht => ⟨(I t ht).1, (I t ht).2.le⟩) |>.congr
          fun t ht => β_eq (I t ht).2.le
      exact (cβ.div cv fun t ht => (hv.pos (I t ht)).ne').sub continuousOn_const
    obtain ⟨y, hy, mn⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, ax⟩ c
    exact ⟨g y, gpos y ⟨(I y hy).1, hy.2⟩, fun t ht => mn ht⟩
  have kk : (0:ℝ) < k+1 := by positivity
  set x4 := x/(4*(k+1)) with hx4
  have x40 : 0 < x4 := by rw [hx4]; positivity
  have x4x : x4 ≤ x := by
    rw [hx4]; exact div_le_self x0.le (by linarith)
  obtain ⟨g1, g10, g1b⟩ := gmin x4 x40 x4x
  have x4I : x/4 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  set c1 := v (x/4) * X * (g1/2) with hc1
  have c10 : 0 < c1 := mul_pos (mul_pos (hv.pos x4I) X0) (by linarith)
  set η := c1/(2*C1) with hη
  have η0 : 0 < η := div_pos c10 (by linarith)
  -- the pool parameters `δ`, `δ'`
  have βx : 0 < β v k x := β_pos hv hk x0 x1.le
  have F1 : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ x/4 ∧ (k:ℝ)*d/x ≤ 1/10 ∧ 6*((k:ℝ)*d/x) ≤ g1 ∧ v d < β v k x := by
    have c : Continuous (fun d : ℝ => (k:ℝ)*d/x) := by fun_prop
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact ev_le continuous_id continuous_const (show (0:ℝ) < x/4 by linarith)
    · exact ev_le c continuous_const (show (k:ℝ)*0/x < 1/10 by norm_num)
    · exact ev_le (continuous_const.mul c) continuous_const
        (show 6*((k:ℝ)*0/x) < g1 by simpa using g10)
    · exact hv.lim.eventually (gt_mem_nhds βx)
  obtain ⟨d, ⟨d4, dk, dg, dv⟩, d0⟩ := (F1.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  replace d0 : (0:ℝ) < d := d0
  have dx : d < x := by linarith
  have d1 : d < 1 := dx.trans x1
  have dI : d ∈ Ioo (0:ℝ) 1 := ⟨d0, d1⟩
  set kap := (k:ℝ)*d/x with hkap
  have kap0 : 0 < kap := by positivity
  have F2 : ∀ᶠ d' in 𝓝[>] (0:ℝ), d' < d ∧ β v k d' < kap/4 * v d := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds d0)) (β_small hv hk ?_)
    exact mul_pos (by linarith) (hv.pos dI)
  obtain ⟨d', ⟨d'd, d'β⟩, d'0⟩ := (F2.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  replace d'0 : (0:ℝ) < d' := d'0
  set P : PD := ⟨x, d, d', 4*kap⟩ with hP
  have o : P.OK := ⟨d'0, d'd, dx, x1, show (0:ℝ) ≤ 4*kap by linarith,
    show 4*kap < (1:ℝ) by linarith⟩
  have G : Good v k P g1 := by
    refine ⟨o, rfl, dk, dv, d'β.le, g10, fun t ht => g1b t ?_, dg, fun t ht => gpos t ht⟩
    exact ht
  -- constants that depend on `δ`
  have dk0 : 0 < d^k := pow_pos d0 _
  have dkU1 : d^k ≤ U1 := pow_le_pow_left₀ d0.le d4 k
  set lo1 := d^k/2 with hlo1
  have lo10 : 0 < lo1 := by rw [hlo1]; linarith
  have U11 : U1 < 1 := (U12.trans (U23.trans (U3X.trans XY))).trans Y1
  obtain ⟨bmin, bmax, bK, bm, bmin0, bmax0, _, bm0, Bd1⟩ :=
    cpt (v := v) (k := k) hv hk lo10 (show lo1 ≤ U1 by rw [hlo1]; linarith) U11
  set c4 := bm/2 with hc4
  have c40 : 0 < c4 := by rw [hc4]; linarith
  obtain ⟨gd, gd0, gdb⟩ := gmin d d0 dx.le
  set dmin := v d * X * min gd (g1/2) with hdmin
  have dmin0 : 0 < dmin := mul_pos (mul_pos (hv.pos dI) X0) (lt_min gd0 (by linarith))
  set τ0 := min (c1/(2*amax)) lo with hτ0
  have τ00 : 0 < τ0 := lt_min (div_pos c10 (by linarith)) lo0
  set τ1 := min lo1 (dmin/bmax) with hτ1
  have τ10 : 0 < τ1 := lt_min lo10 (div_pos dmin0 bmax0)
  set κ0 := ((Y - X)/2)^n with hκ0
  have κ00 : 0 < κ0 := pow_pos (by linarith) _
  set B1 := β v k 1 with hB1
  have B10 : 0 < B1 := β_pos hv hk one_pos le_rfl
  set E1 := c2 * ((Y-X)/2)^2 with hE1
  set E2 := c2 * (X-U3)^2 with hE2
  set E3 := c2 * τ0^2 with hE3
  set E4 := c4 * τ1^2 with hE4
  have E10 : 0 < E1 := mul_pos c20 (pow_pos (by linarith) _)
  have E20 : 0 < E2 := mul_pos c20 (pow_pos (by linarith) _)
  have E30 : 0 < E3 := mul_pos c20 (pow_pos τ00 _)
  have E40 : 0 < E4 := mul_pos c40 (pow_pos τ10 _)
  -- the pool weight `ε`
  have cs : Continuous (fun ε : ℝ => Real.sqrt (η*ε)) := by fun_prop
  have s0' : Real.sqrt (η*0) = 0 := by rw [mul_zero, Real.sqrt_zero]
  have sm' : ∀ (f : ℝ → ℝ), Continuous f → ∀ b, f 0 < b →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), f (Real.sqrt (η*ε)) ≤ b := fun f cf b fb =>
    ev_le (cf.comp cs) continuous_const (by show f (Real.sqrt (η*0)) < b; rwa [s0'])
  have wt : ∀ (B E : ℝ), 0 < E → ∀ᶠ ε in 𝓝[>] (0:ℝ), ε * B ≤ (1-ε) * E := fun B E E0 =>
    ev_le (by fun_prop) (by fun_prop) (by simpa using E0)
  have F3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ 1/2 ∧ Real.sqrt (η*ε) ≤ lo ∧ Real.sqrt (η*ε) ≤ (1-Y)/2 ∧
      Real.sqrt (η*ε) ≤ U3 - U2 ∧ Real.sqrt (η*ε) ≤ 1/(4*n) ∧ Real.sqrt (η*ε) * Lk ≤ 1/2 ∧
      C1 * Real.sqrt (η*ε)^2 ≤ E2 ∧ C1 * Real.sqrt (η*ε)^2 ≤ E3/2 ∧ ε*B1 ≤ (1-ε)*E1 ∧
      ε*B1 ≤ (1-ε)*E2 ∧ ε*B1 ≤ (1-ε)*(E3/2) ∧ ε*B1 ≤ (1-ε)*E4 ∧
      ε*amax^2 ≤ (1-ε)^2 * (4*c2*X*κ0^2*η/2) := by
    refine (ev_le continuous_id continuous_const (show (0:ℝ) < 1/2 by norm_num)).and
      ((sm' (fun s => s) continuous_id _ lo0).and
      ((sm' (fun s => s) continuous_id _ (show (0:ℝ) < (1-Y)/2 by linarith)).and
      ((sm' (fun s => s) continuous_id _ (show (0:ℝ) < U3-U2 by linarith)).and
      ((sm' (fun s => s) continuous_id _ (show (0:ℝ) < 1/(4*n) by positivity)).and
      ((sm' (fun s => s*Lk) (by fun_prop) _ (show (0:ℝ)*Lk < 1/2 by norm_num)).and
      ((sm' (fun s => C1*s^2) (by fun_prop) _ (show C1*(0:ℝ)^2 < E2 by simpa using E20)).and
      ((sm' (fun s => C1*s^2) (by fun_prop) _
        (show C1*(0:ℝ)^2 < E3/2 by simpa using half_pos E30)).and
      ((wt _ _ E10).and ((wt _ _ E20).and ((wt _ _ (half_pos E30)).and ((wt _ _ E40).and ?_)))))))))))
    refine ev_le (by fun_prop) (by fun_prop) ?_
    have : 0 < 4*c2*X*κ0^2*η/2 := by positivity
    simpa using this
  obtain ⟨ε, ⟨eh, s1, s2, s3, s4, s5, s6, s7, w1, w2, w3, w4, w5⟩, ε0⟩ :=
    (F3.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  replace ε0 : (0:ℝ) < ε := ε0
  have ε1 : ε ≤ 1 := by linarith
  have ε1' : (0:ℝ) ≤ 1 - ε := by linarith
  set s := Real.sqrt (η*ε) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (mul_pos η0 ε0)
  have s2' : s^2 = η*ε := Real.sq_sqrt (mul_pos η0 ε0).le
  have Sh' : ∀ e : ℝ, |e| = s → Sh h e Lk := fun e he =>
    ⟨kp_cont, kp_low U12 U10.le, kp_high n0 Y1.le, kp_lip U12, by rw [he]; exact s5⟩
  have Sp : Sh h s Lk := Sh' s (abs_of_pos s0)
  have Sm : Sh h (-s) Lk := Sh' (-s) (by rw [abs_neg, abs_of_pos s0])
  have h01 : ∀ w, h w ∈ Icc (0:ℝ) 1 := fun w => kp_I w
  -- the play
  set β0 : Fin 3 × (ℝ × ℝ) → ℝ := fun p =>
    if p.1 = 0 then Bp v k P p.2 else if p.1 = 1 then ub v k h s p.2.1 else ub v k h (-s) p.2.1
    with hβ0
  have b00 : ∀ w, β0 (0,w) = Bp v k P w := fun w => by simp [hβ0]
  have b01 : ∀ w, β0 (1,w) = ub v k h s w.1 := fun w => by simp [hβ0]
  have b02 : ∀ w, β0 (2,w) = ub v k h (-s) w.1 := fun w => by
    simp only [hβ0, show ((2:Fin 3) = 0) = False by decide, show ((2:Fin 3) = 1) = False by decide,
      if_false]
  have βm : Measurable β0 := by
    refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((Bp_meas hv o).comp measurable_snd) (Measurable.ite
      (measurableSet_eq_fun measurable_fst measurable_const)
      ((ub_meas hv Sp).comp (measurable_fst.comp measurable_snd))
      ((ub_meas hv Sm).comp (measurable_fst.comp measurable_snd)))
  have fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have β00 : ∀ p, 0 ≤ β0 p := by
    rintro ⟨a, w⟩
    rcases fin3 a with rfl | rfl | rfl
    · rw [b00]; exact (Bp_nonneg hv hk o w).1
    · rw [b01]; exact (ub_I hv hk Sp _).1
    · rw [b02]; exact (ub_I hv hk Sm _).1
  have β1le : ∀ p, β0 p ≤ B1 := by
    rintro ⟨a, w⟩
    have a1' : aa v k 1 = B1 := by unfold aa; rw [rt_one]
    rcases fin3 a with rfl | rfl | rfl
    · rw [b00]
      refine (Bp_nonneg hv hk o w).2.trans (max_le le_rfl ?_)
      exact dv.le.trans (sm.monotoneOn ⟨x0.le, x1.le⟩ ⟨zero_le_one, le_rfl⟩ x1.le)
    · rw [b01, ← a1']; exact (ub_I hv hk Sp _).2
    · rw [b02, ← a1']; exact (ub_I hv hk Sm _).2
  have atm : ∀ a c, ∀ᵐ w ∂ν τ, β0 (a,w) ≠ c := by
    intro a c
    have lift : ∀ f : ℝ → ℝ, Measurable f → (∀ᵐ t ∂τ, f t ≠ c) → ∀ᵐ w ∂ν τ, f w.1 ≠ c := by
      intro f fm hf
      unfold ν
      exact Measure.quasiMeasurePreserving_fst.ae hf
    rcases fin3 a with rfl | rfl | rfl
    · simp only [b00]; exact Bp_atomless hv hk G c
    · simp only [b01]; exact lift _ (ub_meas hv Sp) (ub_inj hv hk Sp c)
    · simp only [b02]; exact lift _ (ub_meas hv Sm) (ub_inj hv hk Sm c)
  haveI : IsProbabilityMeasure (sig ε) := sig_prob ε0.le ε1
  refine ⟨β0, sig ε, inferInstance, βm, β00, β1le, atm, ?_, ?_⟩
  swap
  · -- not the equilibrium
    have sub : ({0} : Set (Fin 3)) ×ˢ (Ioo d x ×ˢ (univ : Set ℝ))
        ⊆ {p | β0 p ≠ β v k p.2.1} := by
      rintro ⟨a, t, r⟩ ⟨ha, ht, -⟩
      have a0 : a = 0 := ha
      subst a0
      have tI : t ∈ Ioo (0:ℝ) 1 := ⟨d0.trans ht.1, ht.2.trans x1⟩
      show β0 (0,(t,r)) ≠ β v k t
      rw [b00, Bp3 o ⟨ht.1, ht.2.le⟩]
      refine ne_of_lt ((sm.monotoneOn ?_ ⟨d'0.le, (d'd.trans d1).le⟩ (o.dU t r).2).trans_lt
        (sm ⟨d'0.le, (d'd.trans d1).le⟩ ⟨tI.1.le, tI.2.le⟩ (d'd.trans ht.1)))
      exact ⟨(o.dU t r).1, (o.dU t r).2.trans (d'd.trans d1).le⟩
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    have s00 : (0 : ℝ≥0∞) < sig ε {0} := by
      have : ENNReal.ofReal ε ≤ sig ε {0} := by
        unfold sig
        simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine le_trans ?_ (le_trans le_self_add le_self_add)
        rw [Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
      exact (ENNReal.ofReal_pos.2 ε0).trans_le this
    have t00 : (0 : ℝ≥0∞) < τ (Ioo d x) := by
      unfold τ
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Ioo d0.le x1.le), Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    unfold ν
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    exact ENNReal.mul_pos s00.ne' t00.ne'
  intro Gm hG
  refine nfr_of Gm (sig ε) τ β0 hG atm βm B1 β1le (fun t ht => (hv.pos ht).le) ?_
  intro t ht D D0
  have vt := hv.pos ht
  set u := t^k with hu
  have u0 : 0 < u := pow_pos ht.1 _
  have u1 : u < 1 := pow_lt_one₀ ht.1.le ht.2 k0
  have rtu : rt k u = t := pow_rt hk ht.1.le
  have au : aa v k u = β v k t := by unfold aa; rw [rtu]
  have vu : vv v k u = v t := by unfold vv; rw [rtu]
  set p := gi h s u with hp
  set q := gi h (-s) u with hq
  have pI : p ∈ Icc (0:ℝ) 1 := Sp.gi_I u
  have qI : q ∈ Icc (0:ℝ) 1 := Sm.gi_I u
  have ep : p + s * h p = u := Sp.gi_spec u0.le u1.le
  have eq : q + (-s) * h q = u := Sm.gi_spec u0.le u1.le
  set j := (aa v k p + aa v k q)/2 - aa v k u with hj
  -- the usual rounds as probabilities
  have Fb0 : ∀ c, Fb τ β0 0 c = Fp v k P c := fun c => by
    unfold Fb Fp
    exact congrArg _ (Set.ext fun w => by simp only [mem_setOf_eq, b00])
  have Fbu : ∀ (a : Fin 3) (e : ℝ), (∀ w, β0 (a,w) = ub v k h e w.1) → ∀ c,
      Fb τ β0 a c = τ.real {t | ub v k h e t < c} := by
    intro a e he c
    unfold Fb ν
    have : {w : ℝ × ℝ | β0 (a,w) < c} = {t | ub v k h e t < c} ×ˢ univ := by
      ext w; simp [he]
    rw [this, measureReal_prod_prod, probReal_univ, mul_one]
  have law : ∀ (e : ℝ), |e| = s → ∀ w ∈ Icc (0:ℝ) 1,
      (τ.real {t | ub v k h e t < aa v k w})^k = w + e * h w := by
    intro e he w wI
    have S := Sh' e he
    refine ub_law hv hk S wI ?_
    have a := S.f_mono wI.1
    have b := S.f_mono wI.2
    rw [S.h0] at a
    rw [S.h1] at b
    simp only [mul_zero, add_zero] at a b
    constructor <;> linarith [wI.1, wI.2]
  have Fp0 : Fp v k P 0 = 0 := F0 hv hk o le_rfl
  have F0u : (0:ℝ)^k = 0 := zero_pow k0
  have fol0 := fol_nonneg hv hk G ht
  -- the inequality in terms of `w`
  have main : ∀ w ∈ Icc (0:ℝ) 1,
      ε * ((v t - aa v k w) * (Fp v k P (aa v k w))^k - fol v k P t)
        + (1-ε) * (-(Lf v k u w) + u * j) ≤ 0 := by
    intro w wI
    set Gp := (v t - aa v k w) * (Fp v k P (aa v k w))^k - fol v k P t with hGp
    have a0 : 0 ≤ aa v k w := by
      have := (aa_smono hv hk).monotoneOn (left_mem_Icc.2 zero_le_one) wI wI.1
      rwa [aa_zero hk] at this
    have L0 := Lf_nonneg hv hk u0 u1 wI.1 wI.2
    -- the shift part
    have j0 : u ≤ U1 ∨ Y ≤ u → j = 0 := by
      intro c
      have h0 : h u = 0 := by
        rcases c with c | c
        · exact kp_low U12 c
        · exact kp_high n0 c
      have a : p = u := (Sp.f_smono.injective (by
        show p + s * h p = u + s * h u
        rw [ep, h0, mul_zero, add_zero]))
      have b : q = u := (Sm.f_smono.injective (by
        show q + (-s) * h q = u + (-s) * h u
        rw [eq, h0, mul_zero, add_zero]))
      rw [hj, a, b]; ring
    have hp0 := (h01 p).1
    have hp1 := (h01 p).2
    have hq0 := (h01 q).1
    have hq1 := (h01 q).2
    have D1 : s * h p = u - p := by linarith
    have D2 : s * h q = q - u := by linarith
    have D1s : s * h p ≤ s := mul_le_of_le_one_right s0.le hp1
    have D2s : s * h q ≤ s := mul_le_of_le_one_right s0.le hq1
    have pu : p ≤ u := by linarith [mul_nonneg s0.le hp0]
    have uq : u ≤ q := by linarith [mul_nonneg s0.le hq0]
    have inJ : U1 < u → u < Y → u ∈ Icc lo hi ∧ p ∈ Icc lo hi ∧ q ∈ Icc lo hi := by
      intro a b
      refine ⟨J u (by linarith) (by linarith), J p (by rw [hlo] at s1 ⊢; linarith) (by linarith),
        J q (by linarith) (by rw [hhi]; linarith)⟩
    have T : U1 < u → u < Y →
        |aa v k p - aa v k u - a1 v k u * (p - u)| ≤ K * (s * h p)^2 ∧
        |aa v k q - aa v k u - a1 v k u * (q - u)| ≤ K * (s * h q)^2 := by
      intro a b
      obtain ⟨uJ, pJ, qJ⟩ := inJ a b
      have t1 := aa_taylor hv hk lo0 hi1 K0 Bd uJ pJ
      have t2 := aa_taylor hv hk lo0 hi1 K0 Bd uJ qJ
      rw [show (p-u)^2 = (s * h p)^2 by rw [D1]; ring] at t1
      rw [← D2] at t2 ⊢
      exact ⟨t1, t2⟩
    have jabs : |j| ≤ C1 * s^2 := by
      by_cases c : U1 < u ∧ u < Y
      swap
      · rw [j0 (by
          rcases le_or_gt u U1 with a | a
          · exact Or.inl a
          · exact Or.inr (not_lt.1 fun b => c ⟨a, b⟩)), abs_zero]
        exact mul_nonneg C10.le (sq_nonneg _)
      obtain ⟨t1, t2⟩ := T c.1 c.2
      have uJ := (inJ c.1 c.2).1
      have A := Bd u uJ
      have dd : |s * h q - s * h p| ≤ 2 * s^2 * Lk := by
        have l := kp_lip (Y := Y) (n := n) U12 q p
        rw [← hh, ← hLk, abs_of_nonneg (by linarith : (0:ℝ) ≤ q - p)] at l
        rw [← mul_sub, abs_mul, abs_of_pos s0]
        have h1 : q - p ≤ 2*s := by linarith
        have := mul_le_mul_of_nonneg_left (l.trans (mul_le_mul_of_nonneg_left h1 Lk0.le)) s0.le
        linarith
      have sq1 : (s * h p)^2 ≤ s^2 := pow_le_pow_left₀ (mul_nonneg s0.le hp0) D1s 2
      have sq2 : (s * h q)^2 ≤ s^2 := pow_le_pow_left₀ (mul_nonneg s0.le hq0) D2s 2
      have main' : |a1 v k u * (s * h q - s * h p)| ≤ amax * (2 * s^2 * Lk) := by
        rw [abs_mul, abs_of_nonneg (amin0.le.trans A.1)]
        exact mul_le_mul A.2.1 dd (abs_nonneg _) amax0.le
      have t1' := t1.trans (mul_le_mul_of_nonneg_left sq1 K0)
      have t2' := t2.trans (mul_le_mul_of_nonneg_left sq2 K0)
      have e : 2 * j = a1 v k u * (s * h q - s * h p)
          + (aa v k p - aa v k u - a1 v k u * (p - u))
          + (aa v k q - aa v k u - a1 v k u * (q - u)) := by
        rw [hj, D1, D2]; ring
      have : |2 * j| ≤ 2 * (C1 * s^2) := by
        rw [e]
        refine (abs_add_three _ _ _).trans ?_
        have : amax * (2 * s^2 * Lk) + K * s^2 + K * s^2 = 2 * (C1 * s^2) := by rw [hC1]; ring
        linarith
      rw [abs_mul, abs_two] at this
      linarith
    have jn : U3 ≤ u → u < Y → j ≤ -(s^2 * (h u)^2/2) := by
      intro a b
      have aU : U1 < u := (U12.trans U23).trans_le a
      obtain ⟨t1, t2⟩ := T aU b
      obtain ⟨uJ, pJ, qJ⟩ := inJ aU b
      have A := Bd u uJ
      have pU : U2 ≤ p := by linarith
      have p0 : 0 ≤ p := pI.1
      have hm : ∀ z, U2 ≤ z → h z = (max 0 (Y - z))^n := fun z hz =>
        kp_mid U12 Y1.le (le_trans (U10.trans U12).le hz) hz
      set Dp' := Y - p with hDp
      have Dp0 : 0 < Dp' := by linarith
      have Dp1 : Dp' ≤ 1 := by linarith
      have hpD : h p = Dp'^n := by rw [hm p pU, max_eq_right Dp0.le]
      have hqp : h q ≤ h p := by
        rw [hm q (by linarith), hm p pU]
        exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) _
      have D21 : s * h q ≤ s * h p := mul_le_mul_of_nonneg_left hqp s0.le
      have D1D : s * h p ≤ s * Dp' := by
        rw [hpD]
        exact mul_le_mul_of_nonneg_left (by
          have := pow_le_pow_of_le_one Dp0.le Dp1 (show 1 ≤ n by omega)
          simpa using this) s0.le
      set e := s * h p + s * h q with he
      have e0 : 0 ≤ e := add_nonneg (mul_nonneg s0.le hp0) (mul_nonneg s0.le hq0)
      have eD : e ≤ 2*s*Dp' := by linarith
      have sn : 2*s*n ≤ 1/2 := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*n)] at s4
        linarith
      set θ := e/Dp' with hθ
      have θ0 : 0 ≤ θ := div_nonneg e0 Dp0.le
      have θs : θ ≤ 2*s := by rw [hθ, div_le_iff₀ Dp0]; exact eD
      have nθ : (n:ℝ) * θ ≤ 1/2 := by
        have := mul_le_mul_of_nonneg_left θs (Nat.cast_nonneg (α := ℝ) n)
        linarith
      have θ1 : θ ≤ 1/4 := by
        have := mul_le_mul_of_nonneg_right nR θ0
        linarith
      have fac : Y - q = Dp' * (1 - θ) := by
        have : Dp' * θ = e := by rw [hθ]; field_simp
        rw [mul_sub, mul_one, this, hDp, he]; linarith
      have Yq : 0 < Y - q := by rw [fac]; exact mul_pos Dp0 (by linarith)
      have hqD : h q = (Y - q)^n := by rw [hm q (by linarith), max_eq_right Yq.le]
      have half : ∀ i ≤ n, Dp'^i/2 ≤ (Y - q)^i := by
        intro i hi'
        rw [fac, mul_pow]
        have B := one_add_mul_le_pow (a := -θ) (by linarith) i
        have e1 : (1:ℝ) + -θ = 1 - θ := by ring
        rw [e1] at B
        have : (i:ℝ) * θ ≤ 1/2 := le_trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hi') θ0) nθ
        have h2 : (1/2:ℝ) ≤ (1-θ)^i := by linarith
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg Dp0.le i)
        linarith
      have h2q : s * h p ≤ 2 * (s * h q) := by
        have := half n le_rfl
        rw [← hqD, ← hpD] at this
        have := mul_le_mul_of_nonneg_left this s0.le
        linarith
      have conv : (Y-q)^n + n * (Y-q)^(n-1) * e ≤ Dp'^n := by
        have eq' : Dp' = (Y - q) + e := by rw [hDp, he, D1, D2]; ring
        have B := one_add_mul_le_pow (a := e/(Y-q))
          (le_trans (by norm_num) (div_nonneg e0 Yq.le)) n
        have := mul_le_mul_of_nonneg_left B (pow_nonneg Yq.le n)
        have e1 : (Y-q)^n * (1 + n * (e/(Y-q))) = (Y-q)^n + n * (Y-q)^(n-1) * e := by
          have pw : (Y-q)^n = (Y-q)^(n-1) * (Y-q) := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          have := Yq.ne'
          rw [pw]; field_simp
        have e2 : (Y-q)^n * (1 + e/(Y-q))^n = Dp'^n := by
          rw [← mul_pow, eq']
          congr 1
          have := Yq.ne'
          field_simp
        rwa [e1, e2] at this
      have gap : n * (s * h p)^2/2 ≤ s * h p - s * h q := by
        have h1 := half (n-1) (by omega)
        have e1 : s * h p ≤ e := by
          rw [he]; exact le_add_of_nonneg_right (mul_nonneg s0.le hq0)
        have h2 : n * (Dp'^(n-1)/2) * (s * h p) ≤ n * (Y-q)^(n-1) * e :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) e1
            (mul_nonneg s0.le hp0) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg Yq.le _))
        have h3 : n * (Y-q)^(n-1) * e ≤ h p - h q := by
          rw [hpD, hqD]; linarith
        have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) s0.le
        have h5 : s * h p ≤ s * Dp'^(n-1) := by
          rw [hpD]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one Dp0.le Dp1 (by omega)) s0.le
        have h6 : n * (s * h p)^2/2 ≤ s * (n * (Dp'^(n-1)/2) * (s * h p)) := by
          have := mul_le_mul_of_nonneg_left h5
            (show 0 ≤ (n:ℝ) * (s * h p)/2 from
              div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg s0.le hp0)) zero_le_two)
          linarith
        linarith
      have two : 2 * j ≤ -(s * h p)^2 := by
        have e1 : 2 * j = -(a1 v k u * (s * h p - s * h q))
            + (aa v k p - aa v k u - a1 v k u * (p - u))
            + (aa v k q - aa v k u - a1 v k u * (q - u)) := by
          rw [hj, D1, D2]; ring
        have sq : (s * h q)^2 ≤ (s * h p)^2 := pow_le_pow_left₀ (mul_nonneg s0.le hq0) D21 2
        have t1' := (abs_le.1 t1).2
        have t2' := (abs_le.1 (t2.trans (mul_le_mul_of_nonneg_left sq K0))).2
        have m1 : amin * (n * (s * h p)^2/2) ≤ a1 v k u * (s * h p - s * h q) :=
          mul_le_mul A.1 gap (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) zero_le_two)
            (amin0.le.trans A.1)
        have m2 := mul_le_mul_of_nonneg_right nK (sq_nonneg (s * h p))
        linarith
      have hu' : h u ≤ h p := by
        have uU : U2 ≤ u := U23.le.trans a
        rw [hm u uU, hm p pU]
        exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) _
      have := pow_le_pow_left₀ (mul_nonneg s0.le (h01 u).1)
        (mul_le_mul_of_nonneg_left hu' s0.le) 2
      rw [mul_pow] at this
      linarith
    have jle : U3 ≤ u → j ≤ 0 := by
      intro a
      rcases lt_or_ge u Y with b | b
      · have := jn a b
        have : 0 ≤ s^2 * (h u)^2/2 := by positivity
        linarith
      · exact (j0 (Or.inr b)).le
    have cs2 : C1 * s^2 = c1 * ε/2 := by
      rw [s2', hη]; have := C10.ne'; field_simp
    have ujle : u * j ≤ C1 * s^2 := by
      have h1 : u * j ≤ u * |j| := mul_le_mul_of_nonneg_left (le_abs_self _) u0.le
      have h2 := mul_le_of_le_one_left (abs_nonneg j) u1.le
      linarith
    have aX : aa v k X = β v k x := by unfold aa; rw [hX, pow_rt hk x0.le]
    have XI : X ∈ Icc (0:ℝ) 1 := ⟨X0.le, X1⟩
    have c0eq : aa v k w = 0 → Gp = -(fol v k P t) := fun c => by
      rw [hGp, c, Fp0, F0u, mul_zero, zero_sub]
    rcases le_or_gt t d with td | td
    · -- types up to `δ`
      have gp : Gp ≤ 0 := by
        rcases a0.lt_or_eq with c | c
        · exact sub_nonpos.2 (low_types hv hk G ⟨ht.1, td⟩ c)
        · rw [c0eq c.symm]; linarith
      have : j = 0 := j0 (Or.inl ((pow_le_pow_left₀ ht.1.le td k).trans dkU1))
      rw [this, mul_zero, add_zero]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ε0.le gp)
        (mul_nonpos_of_nonneg_of_nonpos ε1' (neg_nonpos.2 L0))
    rcases le_or_gt X w with Xw | wX
    · -- bids at least `β x`
      have gp : Gp ≤ 0 := by
        have c : β v k P.x ≤ aa v k w := aX ▸ (aa_smono hv hk).monotoneOn XI wI Xw
        exact sub_nonpos.2 (high_bids hv hk G ⟨td, ht.2⟩ c)
      have gu : -(Lf v k u w) + u * j ≤ 0 := by
        by_cases c : U1 < u ∧ u < U3
        · have uJ : u ∈ Icc lo hi := J u (by linarith [c.1]) (by linarith [c.2])
          have XJ : X ∈ Icc lo hi := J X (by linarith) (by linarith)
          have q1 := Lf_quad hv hk lo0 hi1 Bd uJ XJ
          have q2 : Lf v k u X ≤ Lf v k u w := by
            have e : Lf v k u w = Lf v k u X + Lf v k X w + (vv v k X - vv v k u) * (w - X) := by
              unfold Lf; ring
            have X1' : X < 1 := XY.trans Y1
            have := Lf_nonneg hv hk X0 X1' wI.1 wI.2
            have := mul_nonneg (sub_nonneg.2 ((vv_mono hv hk).monotoneOn ⟨u0, u1⟩ ⟨X0, X1'⟩
              (c.2.trans U3X).le)) (sub_nonneg.2 Xw)
            linarith
          have q3 : E2 ≤ c2 * (u - X)^2 := by
            refine mul_le_mul_of_nonneg_left ?_ c20.le
            rw [show (u-X)^2 = (X-u)^2 by ring]
            exact pow_le_pow_left₀ (by linarith) (by linarith [c.2]) 2
          rw [← hc2] at q1
          linarith
        · have : j ≤ 0 := by
            rcases le_or_gt u U1 with a | a
            · exact (j0 (Or.inl a)).le
            · exact jle (not_lt.1 fun b => c ⟨a, b⟩)
          have := mul_nonpos_of_nonneg_of_nonpos u0.le this
          linarith
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ε0.le gp)
        (mul_nonpos_of_nonneg_of_nonpos ε1' gu)
    -- types above `δ`, bids below `β x`
    set Dt : ℝ := if t ≤ x then v t * X * min (g t) (g1/2) else 0 with hDt
    have Dt0 : 0 ≤ Dt := by
      rw [hDt]; split
      · next c => exact mul_nonneg (mul_nonneg vt.le X0.le)
                    (le_min (gpos t ⟨ht.1, c⟩).le (by linarith))
      · exact le_rfl
    have folD : (v t - β v k t) * X + Dt ≤ fol v k P t := by
      rw [hDt]; split
      · next c =>
        have h0 : v t * X * min (g t) (g1/2) ≤ fol v k P t - (v t - β v k t) * X :=
          Dp hv hk G ⟨td, c⟩
        linarith
      · next c =>
        rw [add_zero, fol4 hv hk G ⟨not_le.1 c, ht.2⟩]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x0.le (not_le.1 c).le k)
          (sub_nonneg.2 (β_lt hv hk ht).le)
    have gp : Gp ≤ max ((β v k t - aa v k w) * X) 0 - Dt := by
      have F1' : Fp v k P (aa v k w) ≤ x := by
        refine Fp_le_x hv hk G ?_
        exact aX ▸ (aa_smono hv hk).monotoneOn wI XI wX.le
      have Fk : (Fp v k P (aa v k w))^k ≤ X := pow_le_pow_left₀ (Fp_nonneg _) F1' k
      have Fk0 := pow_nonneg (Fp_nonneg (v := v) (k := k) (P := P) (aa v k w)) k
      have R0 : 0 ≤ (v t - β v k t) * X := mul_nonneg (sub_nonneg.2 (β_lt hv hk ht).le) X0.le
      rcases le_total (aa v k w) (v t) with c | c
      · have h1 := mul_le_mul_of_nonneg_left Fk (sub_nonneg.2 c)
        have h2 := le_max_left ((β v k t - aa v k w) * X) 0
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 c) Fk0
        have h2 := le_max_right ((β v k t - aa v k w) * X) 0
        linarith
    have gpB : Gp ≤ B1 := by
      have h1 : β v k t ≤ B1 := sm.monotoneOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le
      have h2 : (β v k t - aa v k w) * X ≤ B1 := by
        rcases le_total 0 (β v k t - aa v k w) with c | c
        · exact (mul_le_of_le_one_right c X1).trans (by linarith)
        · exact (mul_nonpos_of_nonpos_of_nonneg c X0.le).trans B10.le
      have := max_le h2 B10.le
      linarith
    have close : ∀ E : ℝ, -(Lf v k u w) + u * j ≤ -E → ε * B1 ≤ (1-ε) * E →
        ε * Gp + (1-ε) * (-(Lf v k u w) + u * j) ≤ 0 := by
      intro E a b
      have h1 := mul_le_mul_of_nonneg_left gpB ε0.le
      have h2 := mul_le_mul_of_nonneg_left a ε1'
      linarith
    have wJ : lo ≤ w → w ∈ Icc lo hi := fun a => J w a (by linarith)
    rcases le_or_gt M u with Mu | uM
    · -- `u ≥ M`
      refine close E1 ?_ w1
      have jz : j ≤ 0 := jle (by linarith)
      have MJ : M ∈ Icc lo hi := J M (by linarith) (by linarith)
      have XJ : X ∈ Icc lo hi := J X (by linarith) (by linarith)
      have q1 := Lf_quad hv hk lo0 hi1 Bd MJ XJ
      rw [← hc2, show M - X = (Y-X)/2 by rw [hM]; ring] at q1
      have q2 := Lf_right hv hk X0.le XM.le Mu (X0.trans XM) u1
      have q3 := Lf_left hv hk u1 wI.1 wX.le (XM.le.trans Mu) u0
      have := mul_nonpos_of_nonneg_of_nonpos u0.le jz
      linarith
    rcases le_or_gt X u with Xu | uX
    · -- `X ≤ u < M`
      have uY : u < Y := uM.trans MY
      have U3u : U3 ≤ u := U3X.le.trans Xu
      have uJ : u ∈ Icc lo hi := J u (by linarith) (by linarith)
      have hu0 : κ0 ≤ h u := by
        have e : h u = (max 0 (Y - u))^n :=
          kp_mid U12 Y1.le u0.le (U23.le.trans U3u)
        rw [e, hκ0, max_eq_right (by linarith)]
        exact pow_le_pow_left₀ (by linarith)
          (by rw [hM] at uM; linarith) _
      have uj : u * j ≤ -(X * (s^2 * κ0^2/2)) := by
        have h1 := jn U3u uY
        have h2 : s^2 * κ0^2 ≤ s^2 * (h u)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ κ00.le hu0 2) (sq_nonneg _)
        have h3 : X * (s^2 * κ0^2/2) ≤ u * (-j) :=
          mul_le_mul Xu (by linarith) (by positivity) u0.le
        linarith
      rcases le_or_gt U3 w with U3w | wU3
      · have wJ' := wJ (by linarith)
        have wu : w ≤ u := wX.le.trans Xu
        have q1 := Lf_quad hv hk lo0 hi1 Bd uJ wJ'
        rw [← hc2] at q1
        have l := (aa_lip hv hk lo0 hi1 Bd wJ' uJ wu).2
        rw [au] at l
        set z := u - w with hz
        have z0 : 0 ≤ z := sub_nonneg.2 wu
        have gp' : Gp ≤ amax * z := by
          have h1 : (β v k t - aa v k w) * X ≤ amax * z := by
            refine le_trans (mul_le_mul_of_nonneg_right l X0.le) ?_
            exact mul_le_of_le_one_right (mul_nonneg amax0.le z0) X1
          have := max_le h1 (mul_nonneg amax0.le z0)
          linarith
        set Pc := (1-ε) * c2 with hPc
        set Q := (1-ε) * (X * (s^2 * κ0^2/2)) with hQ
        have Pc0 : 0 < Pc := mul_pos (by linarith) c20
        have disc : (ε * amax)^2 ≤ 4 * Pc * Q := by
          have h1 := mul_le_mul_of_nonneg_left w5 ε0.le
          have e1 : ε * (ε * amax^2) = (ε * amax)^2 := by ring
          have e2 : ε * ((1-ε)^2 * (4*c2*X*κ0^2*η/2)) = 4 * Pc * Q := by
            rw [hPc, hQ, s2']; ring
          linarith
        have quad : 0 ≤ Pc * z^2 - (ε * amax) * z + Q := by
          have : 0 ≤ 4 * Pc * (Pc * z^2 - (ε * amax) * z + Q) := by
            have e : 4 * Pc * (Pc * z^2 - (ε * amax) * z + Q)
                = (2 * Pc * z - ε * amax)^2 + (4 * Pc * Q - (ε * amax)^2) := by ring
            rw [e]; exact add_nonneg (sq_nonneg _) (sub_nonneg.2 disc)
          exact nonneg_of_mul_nonneg_right this (by linarith)
        have h1 := mul_le_mul_of_nonneg_left gp' ε0.le
        have h2 : -(Lf v k u w) + u * j ≤ -(c2 * z^2) - X * (s^2 * κ0^2/2) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 ε1'
        rw [hPc, hQ] at quad
        linarith
      · refine close E2 ?_ w2
        have XJ : X ∈ Icc lo hi := J X (by linarith) (by linarith)
        have U3J : U3 ∈ Icc lo hi := J U3 (by linarith) (by linarith)
        have q1 := Lf_quad hv hk lo0 hi1 Bd XJ U3J
        rw [← hc2] at q1
        have X1' : X < 1 := XY.trans Y1
        have q2 := Lf_right hv hk (u1 := X) (u2 := u) (w := U3) (by linarith) U3X.le Xu X0 u1
        have q3 := Lf_left hv hk u1 wI.1 wU3.le U3u u0
        have : u * j ≤ 0 := uj.trans (neg_nonpos.2 (by positivity))
        linarith
    rcases le_or_gt U1 u with U1u | uU1
    · -- `U1 ≤ u < X`
      have tx4 : x/4 ≤ t := le_of_pow_le_pow_left₀ k0 ht.1.le U1u
      have tx : t ≤ x := (lt_of_pow_lt_pow_left₀ k x0.le uX).le
      have c1D : c1 ≤ Dt := by
        rw [hDt, if_pos tx, hc1]
        have h1 : v (x/4) ≤ v t := hv.mono.monotoneOn x4I ht tx4
        have h2 : g1 ≤ g t := g1b t ⟨le_trans (by
          rw [hx4]
          exact div_le_div_of_nonneg_left x0.le (by norm_num) (by linarith)) tx4, tx⟩
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 X0.le)
          (le_min (by linarith) le_rfl) (by linarith) (mul_nonneg vt.le X0.le)
      have uJ : u ∈ Icc lo hi := J u (by linarith) (by linarith)
      have τa : τ0 ≤ c1/(2*amax) := min_le_left _ _
      have τl : τ0 ≤ lo := min_le_right _ _
      rcases le_or_gt (u - w) τ0 with c | c
      · have gp' : Gp ≤ -(c1/2) := by
          have h1 : (β v k t - aa v k w) * X ≤ c1/2 := by
            rcases le_total w u with wu | uw
            · have wJ' := wJ (by rw [hlo] at τl ⊢; linarith)
              have l := (aa_lip hv hk lo0 hi1 Bd wJ' uJ wu).2
              rw [au] at l
              have h2 : amax * (u - w) ≤ c1/2 := by
                have := mul_le_mul_of_nonneg_left (c.trans τa) amax0.le
                have e : amax * (c1/(2*amax)) = c1/2 := by have := amax0.ne'; field_simp
                linarith
              refine le_trans (mul_le_mul_of_nonneg_right (l.trans h2) X0.le) ?_
              exact mul_le_of_le_one_right (by linarith) X1
            · have := (aa_smono hv hk).monotoneOn ⟨u0.le, u1.le⟩ wI uw
              rw [au] at this
              exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) X0.le).trans (by linarith)
          have := max_le h1 (show (0:ℝ) ≤ c1/2 by linarith)
          linarith
        have h1 := mul_le_mul_of_nonneg_left gp' ε0.le
        have h2 : -(Lf v k u w) + u * j ≤ c1 * ε/2 := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 ε1'
        have h4 : 0 ≤ ε * (c1 * ε) := by positivity
        linarith
      · refine close (E3/2) ?_ w3
        have zJ : u - τ0 ∈ Icc lo hi :=
          J _ (by rw [hlo] at τl ⊢; linarith) (by linarith)
        have q1 := Lf_quad hv hk lo0 hi1 Bd uJ zJ
        rw [← hc2, show u - (u - τ0) = τ0 by ring] at q1
        have q2 := Lf_left hv hk (u := u) (w1 := w) (w2 := u - τ0) u1 wI.1 (by linarith)
          (by linarith) u0
        linarith
    · -- `u < U1`
      have tx : t ≤ x := by
        have : t ≤ x/4 := (lt_of_pow_lt_pow_left₀ k (by linarith) uU1).le
        linarith
      have jz : j = 0 := j0 (Or.inl uU1.le)
      have dD : dmin ≤ Dt := by
        rw [hDt, if_pos tx, hdmin]
        have h1 : v d ≤ v t := hv.mono.monotoneOn dI ht td.le
        have h2 : gd ≤ g t := gdb t ⟨td.le, tx⟩
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 X0.le) (min_le_min h2 le_rfl)
          (le_min gd0.le (by linarith)) (mul_nonneg vt.le X0.le)
      have du : d^k ≤ u := pow_le_pow_left₀ d0.le td.le k
      have τl : τ1 ≤ lo1 := min_le_left _ _
      have τb : τ1 ≤ dmin/bmax := min_le_right _ _
      have uJ : u ∈ Icc lo1 U1 := ⟨by rw [hlo1]; linarith, uU1.le⟩
      rcases le_or_gt (u - w) τ1 with c | c
      · have gp' : Gp ≤ 0 := by
          have h1 : (β v k t - aa v k w) * X ≤ dmin := by
            rcases le_total w u with wu | uw
            · have wJ' : w ∈ Icc lo1 U1 := ⟨by rw [hlo1] at τl ⊢; linarith, wu.trans uU1.le⟩
              have l := (aa_lip hv hk lo10 U11 Bd1 wJ' uJ wu).2
              rw [au] at l
              have h2 : bmax * (u - w) ≤ dmin := by
                have := mul_le_mul_of_nonneg_left (c.trans τb) bmax0.le
                have e : bmax * (dmin/bmax) = dmin := by have := bmax0.ne'; field_simp
                linarith
              refine le_trans (mul_le_mul_of_nonneg_right (l.trans h2) X0.le) ?_
              exact mul_le_of_le_one_right dmin0.le X1
            · have := (aa_smono hv hk).monotoneOn ⟨u0.le, u1.le⟩ wI uw
              rw [au] at this
              exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) X0.le).trans dmin0.le
          have := max_le h1 dmin0.le
          linarith
        rw [jz, mul_zero, add_zero]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ε0.le gp')
          (mul_nonpos_of_nonneg_of_nonpos ε1' (neg_nonpos.2 L0))
      · refine close E4 ?_ w4
        have zJ : u - τ1 ∈ Icc lo1 U1 :=
          ⟨by rw [hlo1] at τl ⊢; linarith, by linarith⟩
        have q1 := Lf_quad hv hk lo10 U11 Bd1 uJ zJ
        rw [← hc4, show u - (u - τ1) = τ1 by ring] at q1
        have q2 := Lf_left hv hk (u := u) (w1 := w) (w2 := u - τ1) u1 wI.1 (by linarith)
          (by linarith) u0
        rw [jz, mul_zero, add_zero]
        linarith
  -- reduce a bid `D` to a point `w`
  have red : ∀ w ∈ Icc (0:ℝ) 1, ∀ c, aa v k w ≤ c → (∀ a, Fb τ β0 a c = Fb τ β0 a (aa v k w)) →
      (v t - c) * ∫ a, (Fb τ β0 a c)^k ∂(sig ε)
        ≤ ∫ a, ∫ r, (v t - β0 (a,(t,r))) * (Fb τ β0 a (β0 (a,(t,r))))^k ∂τ ∂(sig ε) := by
    intro w wI c cw FF
    have R0 : ∫ r, (v t - β0 (0,(t,r))) * (Fb τ β0 0 (β0 (0,(t,r))))^k ∂τ = fol v k P t := by
      unfold fol
      exact integral_congr_ae (ae_of_all _ fun r => by simp only [b00, Fb0])
    have side : ∀ (a : Fin 3) (e : ℝ), |e| = s → (∀ w, β0 (a,w) = ub v k h e w.1) →
        ∫ r, (v t - β0 (a,(t,r))) * (Fb τ β0 a (β0 (a,(t,r))))^k ∂τ
          = (v t - aa v k (gi h e u)) * u := by
      intro a e he hb
      have S := Sh' e he
      have val : (Fb τ β0 a (aa v k (gi h e u)))^k = u := by
        rw [Fbu a e hb, law e he _ (S.gi_I u), S.gi_spec u0.le u1.le]
      have : ∀ r, (v t - β0 (a,(t,r))) * (Fb τ β0 a (β0 (a,(t,r))))^k
          = (v t - aa v k (gi h e u)) * u := fun r => by
        rw [hb]; unfold ub; rw [← hu, val]
      rw [integral_congr_ae (ae_of_all _ this), integral_const, probReal_univ, one_smul]
    have se : |(-s)| = s := by rw [abs_neg, abs_of_pos s0]
    rw [sig_int ε0.le ε1, sig_int ε0.le ε1, R0, side 1 s (abs_of_pos s0) b01, side 2 (-s) se b02,
      ← hp, ← hq]
    have l1 : (Fb τ β0 1 c)^k = w + s * h w := by
      rw [FF, Fbu 1 s b01, law s (abs_of_pos s0) w wI]
    have l2 : (Fb τ β0 2 c)^k = w + (-s) * h w := by
      rw [FF, Fbu 2 (-s) b02, law (-s) se w wI]
    have l0 : (Fb τ β0 0 c)^k = (Fp v k P (aa v k w))^k := by rw [FF, Fb0]
    rw [l0, l1, l2]
    have H0 : 0 ≤ (Fp v k P (aa v k w))^k := pow_nonneg (Fp_nonneg _) _
    have H1 : 0 ≤ (w + s * h w) := l1 ▸ pow_nonneg (by unfold Fb; exact measureReal_nonneg) _
    have H2 : 0 ≤ (w + (-s) * h w) := l2 ▸ pow_nonneg (by unfold Fb; exact measureReal_nonneg) _
    have mono : (v t - c) * (ε * (Fp v k P (aa v k w))^k
          + (1-ε)/2 * ((w + s * h w) + (w + (-s) * h w)))
        ≤ (v t - aa v k w) * (ε * (Fp v k P (aa v k w))^k
          + (1-ε)/2 * ((w + s * h w) + (w + (-s) * h w))) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (add_nonneg (mul_nonneg ε0.le H0) (mul_nonneg (by linarith) (add_nonneg H1 H2)))
    have m := main w wI
    have eL : (v t - aa v k w) * w - (v t - (aa v k p + aa v k q)/2) * u
        = -(Lf v k u w) + u * j := by
      unfold Lf; rw [vu, hj]; ring
    rw [← eL] at m
    linarith
  have a1' : aa v k 1 = B1 := by unfold aa; rw [rt_one]
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases le_or_gt B1 D with BD | DB
  · -- bids at least `β 1`
    refine red 1 one D (a1' ▸ BD) fun a => ?_
    have full : ∀ c, B1 ≤ c → Fb τ β0 a c = 1 := by
      intro c hc
      have ae1 : ∀ᵐ w ∂ν τ, β0 (a,w) < c := by
        filter_upwards [atm a B1] with w hw
        exact (lt_of_le_of_ne (β1le _) hw).trans_le hc
      unfold Fb
      rw [measureReal_congr (t := univ) (eventuallyEq_univ.2 ae1), probReal_univ]
    rw [a1', full D BD, full B1 le_rfl]
  · obtain ⟨w, wI, ew⟩ : ∃ w ∈ Icc (0:ℝ) 1, aa v k w = D := by
      rcases D0.lt_or_eq with c | c
      · obtain ⟨t', t'I, e⟩ := β_surj hv hk c DB
        refine ⟨t'^k, ⟨pow_nonneg t'I.1.le _, pow_le_one₀ t'I.1.le t'I.2.le⟩, ?_⟩
        unfold aa; rw [pow_rt hk t'I.1.le, e]
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [aa_zero hk, c]⟩
    exact red w wI D ew.le fun a => by rw [ew]

end B88c
end
end Theorem
section Final
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace B88c
open B77D

variable {v : ℝ → ℝ} {k : ℕ}

/-! ### a tie rule exists -/

open Classical in
/-- Equal split among the highest bids. -/
def splitQ (i : Fin (k+1)) (b : Fin (k+1) → ℝ) : ℝ :=
  if (∀ j, b j ≤ b i) then (∑ l, if (∀ j, b j ≤ b l) then (1:ℝ) else 0)⁻¹ else 0

lemma splitQ_meas (i : Fin (k+1)) : Measurable (splitQ (k := k) i) := by
  have hm : ∀ i : Fin (k+1), MeasurableSet {b : Fin (k+1) → ℝ | ∀ j, b j ≤ b i} := by
    intro i
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j)
      (measurable_pi_apply i)
  refine Measurable.ite (hm i) (measurable_inv.comp ?_) measurable_const
  exact Finset.measurable_fun_sum _ fun l _ => Measurable.ite (hm l) measurable_const
    measurable_const

lemma splitQ_nonneg (i : Fin (k+1)) (b) : 0 ≤ splitQ (k := k) i b := by
  unfold splitQ; split
  · exact inv_nonneg.2 (Finset.sum_nonneg fun l _ => by split <;> norm_num)
  · exact le_rfl

lemma splitQ_sum (b : Fin (k+1) → ℝ) : ∑ i, splitQ (k := k) i b = 1 := by
  classical
  unfold splitQ
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_boole]
  refine mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ?_))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩

/-- **Theorem 3.** -/
theorem bottom (hv : Val v) (hk : 1 ≤ k) {x : ℝ} (x0 : 0 < x) (x1 : x < 1)
    (H : ∀ t ∈ Ioc 0 x, (k:ℝ)/(k+1) * v t < β v k t) :
    ∃ (σ : Measure (Fin 3)) (_ : IsProbabilityMeasure σ) (G : Rule k (Fin 3) ℝ),
      (∀ i, G.B i = G.B 0) ∧ G.NFR σ τ v ∧ (∀ i s c, ∀ᵐ w ∂ν τ, G.B i (s,w) ≠ c) ∧
      ∀ i, 0 < (σ.prod (ν τ)) {p | G.B i p ≠ β v k p.2.1} := by
  obtain ⟨β0, σ, σp, βm, β0n, _, atm, all, ne⟩ := bottom_play hv hk x0 x1 H
  let G : Rule k (Fin 3) ℝ :=
    { B := fun _ => β0, hBm := fun _ => βm, hB0 := fun _ y => β0n y
      Q := fun i _ b => splitQ i b
      hQm := fun i => (splitQ_meas i).comp measurable_snd
      hQ0 := fun i _ b => splitQ_nonneg i b
      hQ1 := fun _ b => splitQ_sum b
      hQw := fun i _ b h j => by
        unfold splitQ at h
        split at h
        · next c => exact c j
        · exact absurd rfl h }
  exact ⟨σ, σp, G, fun _ => rfl, all G fun _ => rfl, fun _ => atm, fun _ => ne⟩

/-! ### controls -/

/-- For the uniform law `v t = t` the hypothesis fails at every type: `β` is exactly
`(N-1)/N · v`. -/
lemma control_uniform (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    β (fun r => r) k t = (k:ℝ)/(k+1) * t := by
  have e : ∫ r in Ioo 0 t, vw (fun r => r) k r = t^(k+1)/(k+1) := by
    have : ∫ r in Ioo 0 t, vw (fun r => r) k r = ∫ r in Ioo 0 t, r^k := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      unfold vw
      rw [indicator_of_mem (show r ∈ Ioo (0:ℝ) 1 from ⟨hr.1, hr.2.trans_le ht.2⟩),
        ← pow_succ, Nat.sub_add_cancel hk]
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  unfold β
  rw [e, pow_succ]
  have := (pow_pos ht.1 k).ne'
  have : ((k:ℝ)+1) ≠ 0 := by positivity
  field_simp

/-- **An over-strong claim fails**: the pool round alone does leave regret.  Types just above `x`
gain by a bid below `β x`; this is why the usual rounds are mixed in. -/
lemma control_pool (hv : Val v) (hk : 1 ≤ k) {P : PD} {g1 : ℝ} (G : Good v k P g1) :
    ∃ c > 0, ∀ᶠ t in 𝓝[>] P.x, fol v k P t < (v t - c) * (Fp v k P c)^k := by
  have o := G.ok
  have d0 : 0 < P.d := o.d'0.trans o.d'd
  have x0 : 0 < P.x := d0.trans o.dx
  have xI : P.x ∈ Ioo (0:ℝ) 1 := ⟨x0, o.x1⟩
  have l := G.lamd hv hk
  have l0 : 0 < lam v k P P.d := by
    refine lt_of_lt_of_le (β_pos hv hk o.d'0 (o.d'd.trans (o.dx.trans o.x1)).le) ?_
    rw [← lam_d' (v := v) hk o]
    exact (lam_mono hv hk o).monotoneOn ⟨le_rfl, o.d'd.le⟩ ⟨o.d'd.le, le_rfl⟩ o.d'd.le
  set c := (lam v k P P.d + β v k P.x)/2 with hc
  have c1 : lam v k P P.d < c := by rw [hc]; linarith
  have c2 : c < β v k P.x := by rw [hc]; linarith
  refine ⟨c, l0.trans c1, ?_⟩
  have Fc : Fp v k P c = P.x := F3 hv hk G c1 c2.le
  have cβ : ContinuousAt (β v k) P.x := by
    have h : ContinuousAt (bet v k) P.x :=
      (hv.jc.bet_cont hk).continuousAt (isOpen_Ioo.mem_nhds xI)
    refine h.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds xI] with t ht
    exact (β_eq ht.2.le).symm
  have cf : ContinuousAt (fun t => (v t - c) * P.x^k - (v t - β v k t) * t^k) P.x :=
    (((hv.cont xI).sub continuousAt_const).mul continuousAt_const).sub
      (((hv.cont xI).sub cβ).mul (continuousAt_id.pow k))
  have pos : 0 < (v P.x - c) * P.x^k - (v P.x - β v k P.x) * P.x^k := by
    rw [← sub_mul]
    exact mul_pos (by linarith) (pow_pos x0 _)
  have e := (cf.eventually (lt_mem_nhds pos))
  filter_upwards [nhdsWithin_le_nhds e, nhdsWithin_le_nhds (gt_mem_nhds o.x1),
    self_mem_nhdsWithin] with t h1 h2 h3
  rw [fol4 hv hk G ⟨h3, h2⟩, Fc]
  linarith

/-- The parameters that `control_pool` speaks about exist under the hypothesis. -/
lemma good_exists (hv : Val v) (hk : 1 ≤ k) {x : ℝ} (x0 : 0 < x) (x1 : x < 1)
    (H : ∀ t ∈ Ioc 0 x, (k:ℝ)/(k+1) * v t < β v k t) :
    ∃ (P : PD) (g1 : ℝ), Good v k P g1 ∧ P.x = x := by
  have kR : (1:ℝ) ≤ k := by exact_mod_cast hk
  set g : ℝ → ℝ := fun t => β v k t / v t - k/(k+1) with hg
  have gpos : ∀ t ∈ Ioc 0 x, 0 < g t := fun t ht =>
    sub_pos.2 ((lt_div_iff₀ (hv.pos ⟨ht.1, ht.2.trans_lt x1⟩)).2 (H t ht))
  set x4 := x/(4*(k+1)) with hx4
  have x40 : 0 < x4 := by rw [hx4]; positivity
  have x4x : x4 ≤ x := by rw [hx4]; exact div_le_self x0.le (by linarith)
  obtain ⟨g1, g10, g1b⟩ : ∃ c, 0 < c ∧ ∀ t ∈ Icc x4 x, c ≤ g t := by
    have I : ∀ t ∈ Icc x4 x, t ∈ Ioo (0:ℝ) 1 := fun t ht =>
      ⟨x40.trans_le ht.1, ht.2.trans_lt x1⟩
    have c : ContinuousOn g (Icc x4 x) := by
      have cv : ContinuousOn v (Icc x4 x) := fun t ht => (hv.cont (I t ht)).continuousWithinAt
      have cβ : ContinuousOn (β v k) (Icc x4 x) :=
        (hv.jc.bet_cont_Ioc hk).mono (fun t ht => ⟨(I t ht).1, (I t ht).2.le⟩) |>.congr
          fun t ht => β_eq (I t ht).2.le
      exact (cβ.div cv fun t ht => (hv.pos (I t ht)).ne').sub continuousOn_const
    obtain ⟨y, hy, mn⟩ := isCompact_Icc.exists_isMinOn ⟨x4, le_rfl, x4x⟩ c
    exact ⟨g y, gpos y ⟨(I y hy).1, hy.2⟩, fun t ht => mn ht⟩
  have βx : 0 < β v k x := β_pos hv hk x0 x1.le
  have F1 : ∀ᶠ d in 𝓝[>] (0:ℝ),
      d ≤ x/4 ∧ (k:ℝ)*d/x ≤ 1/10 ∧ 6*((k:ℝ)*d/x) ≤ g1 ∧ v d < β v k x := by
    have c : Continuous (fun d : ℝ => (k:ℝ)*d/x) := by fun_prop
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · exact ev_le continuous_id continuous_const (show (0:ℝ) < x/4 by linarith)
    · exact ev_le c continuous_const (show (k:ℝ)*0/x < 1/10 by norm_num)
    · exact ev_le (continuous_const.mul c) continuous_const
        (show 6*((k:ℝ)*0/x) < g1 by simpa using g10)
    · exact hv.lim.eventually (gt_mem_nhds βx)
  obtain ⟨d, ⟨d4, dk, dg, dv⟩, d0⟩ :=
    (F1.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  replace d0 : (0:ℝ) < d := d0
  have dx : d < x := by linarith
  have dI : d ∈ Ioo (0:ℝ) 1 := ⟨d0, dx.trans x1⟩
  set kap := (k:ℝ)*d/x with hkap
  have kap0 : 0 < kap := by positivity
  have F2 : ∀ᶠ d' in 𝓝[>] (0:ℝ), d' < d ∧ β v k d' < kap/4 * v d :=
    Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds d0))
      (β_small hv hk (mul_pos (by linarith) (hv.pos dI)))
  obtain ⟨d', ⟨d'd, d'β⟩, d'0⟩ := (F2.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  replace d'0 : (0:ℝ) < d' := d'0
  have o : PD.OK ⟨x, d, d', 4*kap⟩ := ⟨d'0, d'd, dx, x1, show (0:ℝ) ≤ 4*kap by linarith,
    show 4*kap < (1:ℝ) by linarith⟩
  exact ⟨⟨x, d, d', 4*kap⟩, g1, ⟨o, rfl, dk, dv, d'β.le, g10, fun t ht => g1b t ht, dg,
    fun t ht => gpos t ht⟩, rfl⟩

/-! ### concavity near the bottom gives the hypothesis -/

lemma hyp_of_concave (hv : Val v) (hk : 1 ≤ k) {x : ℝ} (x0 : 0 < x) (x1 : x < 1)
    (cc : StrictConcaveOn ℝ (Ioc 0 x) v) :
    ∀ t ∈ Ioc 0 x, (k:ℝ)/(k+1) * v t < β v k t := by
  intro t ht
  have t1 : t < 1 := ht.2.trans_lt x1
  have weak : ∀ r ∈ Ioo 0 t, v t * r / t ≤ v r := by
    intro r hr
    have lim : Tendsto (fun a => v a + (v t - v a) * ((r - a)/(t - a))) (𝓝[>] 0)
        (𝓝 (0 + (v t - 0) * ((r - 0)/(t - 0)))) := by
      have i : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      exact hv.lim.add ((tendsto_const_nhds.sub hv.lim).mul
        ((tendsto_const_nhds.sub i).div (tendsto_const_nhds.sub i)
          (by rw [sub_zero]; exact ht.1.ne')))
    have e : (0:ℝ) + (v t - 0) * ((r - 0)/(t - 0)) = v t * r / t := by ring
    rw [e] at lim
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with a ha
    have at' : a < t := ha.2.trans hr.2
    set w := (r - a)/(t - a) with hw
    have w0 : 0 ≤ w := div_nonneg (by linarith [ha.2]) (by linarith)
    have w1 : w ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hr.2])
    have := cc.concaveOn.2 ⟨ha.1, at'.le.trans ht.2⟩ ⟨ht.1, ht.2⟩ (sub_nonneg.2 w1) w0
      (sub_add_cancel 1 w)
    simp only [smul_eq_mul] at this
    have pt : (1-w) * a + w * t = r := by
      have h0 : t - a ≠ 0 := by linarith
      have h1 : w * (t - a) = r - a := by rw [hw, div_mul_cancel₀ _ h0]
      linear_combination h1
    rw [pt] at this
    linarith
  have strict : ∀ r ∈ Ioo 0 t, v t * r / t < v r := by
    intro r hr
    have m : r/2 ∈ Ioo 0 t := ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
    have h1 := weak _ m
    have d : 0 < t - r/2 := by linarith [m.2]
    set w := (r - r/2)/(t - r/2) with hw
    have w0 : 0 < w := div_pos (by linarith [hr.1]) d
    have w1 : w < 1 := (div_lt_one d).2 (by linarith [hr.2])
    have := cc.2 ⟨m.1, m.2.le.trans ht.2⟩ ⟨ht.1, ht.2⟩ m.2.ne (sub_pos.2 w1) w0
      (sub_add_cancel 1 w)
    simp only [smul_eq_mul] at this
    have pt : (1-w) * (r/2) + w * t = r := by
      have h1 : w * (t - r/2) = r - r/2 := by rw [hw, div_mul_cancel₀ _ d.ne']
      linear_combination h1
    rw [pt] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_pos.2 w1).le
    have e : (1-w) * (v t * (r/2) / t) + w * v t = v t * r / t := by
      have : v t * r / t = v t / t * ((1-w) * (r/2) + w * t) := by rw [pt]; ring
      rw [this]
      have := ht.1.ne'
      field_simp
    linarith
  rw [β_eq t1.le]
  unfold bet
  have i1 : IntegrableOn (fun r => r^(k-1) * v r) (Ioo 0 t) := hv.jc.intg ⟨ht.1, t1.le⟩ _
  have i2 : IntegrableOn (fun r => r^(k-1) * (v t * r / t)) (Ioo 0 t) := by
    refine (Continuous.integrableOn_Icc (a := 0) (b := t) ?_).mono_set Ioo_subset_Icc_self
    fun_prop
  have I : ∫ r in Ioo 0 t, r^(k-1) * (v t * r / t) = v t / t * (t^(k+1)/(k+1)) := by
    have : ∫ r in Ioo 0 t, r^(k-1) * (v t * r / t) = ∫ r in Ioo 0 t, v t / t * r^k := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      have : r^(k-1) * r = r^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
      show r^(k-1) * (v t * r / t) = v t / t * r^k
      rw [← this]; ring
    rw [this, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
  have lt : ∫ r in Ioo 0 t, r^(k-1) * (v t * r / t) < ∫ r in Ioo 0 t, r^(k-1) * v r := by
    have nn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)]
        (fun r => r^(k-1) * v r - r^(k-1) * (v t * r / t)) :=
      (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr =>
        sub_nonneg.2 (mul_le_mul_of_nonneg_left (strict r hr).le (pow_nonneg hr.1.le (k-1))))
    have i3 : IntegrableOn (fun r => r^(k-1) * v r - r^(k-1) * (v t * r / t)) (Ioo 0 t) :=
      i1.sub i2
    rw [← sub_pos, ← integral_sub i1 i2]
    refine (setIntegral_pos_iff_support_of_nonneg_ae nn i3).2 ?_
    have sub : Ioo 0 t ⊆ Function.support (fun r => r^(k-1) * v r - r^(k-1) * (v t * r / t))
        ∩ Ioo 0 t := fun r hr => by
      refine ⟨ne_of_gt (sub_pos.2 (mul_lt_mul_of_pos_left (strict r hr) (pow_pos hr.1 _))), hr⟩
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith [ht.1]
  have tk := pow_pos ht.1 k
  have kk : (0:ℝ) < k := by exact_mod_cast hk
  have := mul_lt_mul_of_pos_left lt (div_pos kk tk)
  rw [I] at this
  refine lt_of_eq_of_lt ?_ this
  rw [pow_succ]
  have := tk.ne'; have := ht.1.ne'
  have : ((k:ℝ)+1) ≠ 0 := by positivity
  field_simp

/-! ### the normal law with positive mean, conditioned on `[0,B]` -/

theorem normal_value (μ : ℝ) (s : ℝ≥0) (B : ℝ) (μ0 : 0 < μ) (s0 : s ≠ 0) (B0 : 0 < B) :
    ∃ v : ℝ → ℝ, Val v ∧ τ.map v = (gaussianReal μ s)[|Icc 0 B] ∧
      ∃ x, 0 < x ∧ x < 1 ∧ StrictConcaveOn ℝ (Ioc 0 x) v := by
  set f := gaussianPDFReal μ s with hf
  have fc : Continuous f := by rw [hf]; unfold gaussianPDFReal; fun_prop
  have fp : ∀ y, 0 < f y := fun y => gaussianPDFReal_pos μ s y s0
  have ii : ∀ a b, IntervalIntegrable f volume a b := fun a b => fc.intervalIntegrable a b
  set Z := ∫ y in (0:ℝ)..B, f y with hZ
  have Z0 : 0 < Z := intervalIntegral.intervalIntegral_pos_of_pos (ii 0 B) fp B0
  set F : ℝ → ℝ := fun y => (∫ z in (0:ℝ)..y, f z)/Z with hF
  have Fd : ∀ y, HasDerivAt F (f y / Z) y := fun y =>
    (intervalIntegral.integral_hasDerivAt_right (ii 0 y)
      fc.stronglyMeasurable.stronglyMeasurableAtFilter fc.continuousAt).div_const Z
  have Fm : StrictMono F := strictMono_of_deriv_pos fun y => by
    rw [(Fd y).deriv]; exact div_pos (fp y) Z0
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun y => (Fd y).continuousAt
  have F0 : F 0 = 0 := by simp [hF]
  have FB : F B = 1 := by
    show (∫ z in (0:ℝ)..B, f z)/Z = 1
    rw [← hZ, div_self Z0.ne']
  set v : ℝ → ℝ := fun t => sInf {y | y ∈ Icc (0:ℝ) B ∧ min t 1 ≤ F y} with hv
  have bdd : ∀ t, BddBelow {y | y ∈ Icc (0:ℝ) B ∧ min t 1 ≤ F y} :=
    fun t => ⟨0, fun _ h => h.1.1⟩
  have ne : ∀ t, B ∈ {y | y ∈ Icc (0:ℝ) B ∧ min t 1 ≤ F y} :=
    fun t => ⟨⟨B0.le, le_rfl⟩, FB.symm ▸ min_le_right _ _⟩
  have vI : ∀ t, v t ∈ Icc (0:ℝ) B := fun t =>
    ⟨le_csInf ⟨B, ne t⟩ fun _ h => h.1.1, csInf_le (bdd t) (ne t)⟩
  have vmono : Monotone v := fun a b ab =>
    csInf_le_csInf (bdd a) ⟨B, ne b⟩ fun _ h => ⟨h.1, (min_le_min ab le_rfl).trans h.2⟩
  have spec : ∀ t ∈ Icc (0:ℝ) 1, F (v t) = t := by
    intro t ht
    obtain ⟨y, yI, ey⟩ : t ∈ F '' Icc 0 B := by
      refine intermediate_value_Icc B0.le Fc.continuousOn ?_
      rw [F0, FB]; exact ht
    have : v t = y := by
      refine le_antisymm (csInf_le (bdd t) ⟨yI, ?_⟩) (le_csInf ⟨B, ne t⟩ fun z hz => ?_)
      · rw [min_eq_left ht.2]; exact ey.ge
      · have := hz.2
        rw [min_eq_left ht.2] at this
        exact Fm.le_iff_le.1 (ey.le.trans this)
    rw [this]; exact ey
  have vle : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, v t ≤ y ↔ t ≤ F y := fun t ht y => by
    have := Fm.le_iff_le (a := v t) (b := y)
    rw [spec t ht] at this
    exact this.symm
  have vlt : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, v t < y ↔ t < F y := fun t ht y => by
    have := Fm.lt_iff_lt (a := v t) (b := y)
    rw [spec t ht] at this
    exact this.symm
  have vgt : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, y < v t ↔ F y < t := fun t ht y => by
    have := Fm.lt_iff_lt (a := y) (b := v t)
    rw [spec t ht] at this
    exact this.symm
  have vsm : StrictMonoOn v (Ioo 0 1) := fun a ha b hb ab => by
    rw [vgt b (Ioo_subset_Icc_self hb), spec a (Ioo_subset_Icc_self ha)]; exact ab
  have vc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousAt v t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [isOpen_Ioo.mem_nhds ht, lt_mem_nhds ((vgt t ht' a).1 ha)] with r hr h
      exact (vgt r (Ioo_subset_Icc_self hr) a).2 h
    · filter_upwards [isOpen_Ioo.mem_nhds ht, gt_mem_nhds ((vlt t ht' a).1 ha)] with r hr h
      exact (vlt r (Ioo_subset_Icc_self hr) a).2 h
  have vd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt v (f (v t) / Z)⁻¹ t := by
    intro t ht
    refine HasDerivAt.of_local_left_inverse (vc t ht) (Fd (v t))
      (div_pos (fp _) Z0).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact spec r (Ioo_subset_Icc_self hr)
  have dc : ContinuousOn (fun t => (f (v t) / Z)⁻¹) (Ioo 0 1) := fun t ht =>
    (((fc.continuousAt.comp (vc t ht)).div_const Z).inv₀
      (div_pos (fp _) Z0).ne').continuousWithinAt
  have vC1 : ContDiffOn ℝ 1 v (Ioo 0 1) := by
    have h : ContDiffOn ℝ (0+1) v (Ioo 0 1) := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
        ⟨fun t ht => (vd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact dc.congr fun t ht => (vd t ht).deriv
    simpa using h
  have vlim : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (vI t).1,
      fun a ha => ?_⟩
    have Fa : 0 < F a := F0 ▸ Fm ha
    filter_upwards [Ioo_mem_nhdsGT (lt_min Fa one_pos)] with t ht
    exact (vlt t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩ a).2
      (ht.2.trans_le (min_le_left _ _))
  have vint : IntegrableOn v (Ioo 0 1) := by
    refine Integrable.of_bound vmono.measurable.aestronglyMeasurable B (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (vI t).1]; exact (vI t).2
  have V : Val v := ⟨vmono.measurable, vsm, vlim, vint, vC1, fun t ht => by
    rw [(vd t ht).deriv]; exact inv_pos.2 (div_pos (fp _) Z0)⟩
  -- the law
  have gauss : ∀ a b : ℝ, a ≤ b → (gaussianReal μ s).real (Icc a b) = ∫ y in a..b, f y := by
    intro a b ab
    rw [measureReal_def, gaussianReal_apply_eq_integral μ s0, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Icc fun y _ => (fp y).le), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ab]
  have cdf : ∀ y ∈ Icc (0:ℝ) B, τ.real (v ⁻¹' Iic y) = F y := by
    intro y hy
    have F1 : F y ≤ 1 := FB ▸ Fm.monotone hy.2
    have F00 : 0 ≤ F y := F0 ▸ Fm.monotone hy.1
    have es : v ⁻¹' Iic y =ᵐ[τ] Iic (F y) := by
      unfold τ
      refine eventuallyEq_set.2 ?_
      exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
        vle t (Ioo_subset_Icc_self ht) y)
    rw [measureReal_congr es]
    unfold τ
    rw [measureReal_restrict_apply measurableSet_Iic]
    have this : (Ioo (0:ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc (0:ℝ) 1 := Ioo_ae_eq_Ioc
    have e : (Iic (F y) ∩ Ioo 0 1 : Set ℝ) =ᵐ[volume] (Iic (F y) ∩ Ioc 0 1 : Set ℝ) :=
      eventuallyEq_set.2 ((eventuallyEq_set.1 this).mono fun t ht => and_congr Iff.rfl ht)
    rw [measureReal_congr e, inter_comm, Ioc_inter_Iic, min_eq_right F1,
      Real.volume_real_Ioc_of_le F00, sub_zero]
  have gI : (gaussianReal μ s).real (Icc 0 B) = Z := gauss 0 B B0.le
  have gI0 : gaussianReal μ s (Icc 0 B) ≠ 0 := fun h => by
    rw [measureReal_def, h] at gI
    exact Z0.ne' (by simpa using gI.symm)
  haveI : IsProbabilityMeasure ((gaussianReal μ s)[|Icc 0 B]) := cond_isProbabilityMeasure gI0
  haveI : IsProbabilityMeasure (τ.map v) :=
    (Measure.isProbabilityMeasure_map_iff vmono.measurable.aemeasurable).2 inferInstance
  have law : τ.map v = (gaussianReal μ s)[|Icc 0 B] := by
    have cr : ∀ y, ((gaussianReal μ s)[|Icc 0 B]).real (Iic y)
        = Z⁻¹ * (gaussianReal μ s).real (Icc 0 B ∩ Iic y) := by
      intro y
      rw [measureReal_def, cond_apply measurableSet_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, gI, ← measureReal_def]
    have H : ∀ y, (τ.map v).real (Iic y) = ((gaussianReal μ s)[|Icc 0 B]).real (Iic y) := by
      intro y
      rw [map_measureReal_apply vmono.measurable measurableSet_Iic, cr]
      rcases lt_or_ge y 0 with y0 | y0
      · have a : v ⁻¹' Iic y = ∅ := eq_empty_of_forall_notMem fun t ht =>
          absurd ((vI t).1.trans ht) (not_le.2 y0)
        have b : Icc 0 B ∩ Iic y = ∅ := eq_empty_of_forall_notMem fun z hz =>
          absurd (hz.1.1.trans hz.2) (not_le.2 y0)
        rw [a, b, measureReal_empty, measureReal_empty, mul_zero]
      rcases le_or_gt y B with yB | yB
      · have b : Icc 0 B ∩ Iic y = Icc 0 y := by
          ext z; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans yB⟩, h.2⟩⟩
        rw [cdf y ⟨y0, yB⟩, b, gauss 0 y y0]
        show (∫ z in (0:ℝ)..y, f z)/Z = _
        rw [div_eq_inv_mul]
      · have a : v ⁻¹' Iic y = univ := eq_univ_of_forall fun t => (vI t).2.trans yB.le
        have b : Icc 0 B ∩ Iic y = Icc 0 B := inter_eq_left.2 fun z hz => hz.2.trans yB.le
        rw [a, b, probReal_univ, gI, inv_mul_cancel₀ Z0.ne']
    refine Measure.ext_of_Iic _ _ fun y => ?_
    exact (measureReal_eq_measureReal_iff).1 (H y)
  -- concavity near the bottom
  set m := min μ (B/2) with hm
  have m0 : 0 < m := lt_min μ0 (by linarith)
  have mB : m < B := (min_le_right _ _).trans_lt (by linarith)
  have Fm1 : F m < 1 := FB ▸ Fm mB
  have Fm0 : 0 < F m := F0 ▸ Fm m0
  refine ⟨v, V, law, F m, Fm0, Fm1, ?_⟩
  have I : Ioc 0 (F m) ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt Fm1⟩
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioc _ _)
    (fun t ht => (vc t (I ht)).continuousWithinAt) ?_
  rw [interior_Ioc]
  intro a ha b hb ab
  have aI := I (Ioo_subset_Ioc_self ha)
  have bI := I (Ioo_subset_Ioc_self hb)
  rw [(vd a aI).deriv, (vd b bI).deriv]
  have bm : v b ≤ m := (vle b (Ioo_subset_Icc_self bI) m).2 hb.2.le
  have vab := vsm aI bI ab
  have fab : f (v a) < f (v b) := by
    rw [hf]
    unfold gaussianPDFReal
    have mμ : v b ≤ μ := bm.trans (min_le_left _ _)
    have sR : (0:ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 s0
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (div_lt_div_of_pos_right ?_
      (by positivity))) (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
    have : (v b - μ)^2 < (v a - μ)^2 := by
      have h1 : (μ - v b)^2 < (μ - v a)^2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      nlinarith
    linarith
  have h := div_lt_div_of_pos_right fab Z0
  exact inv_strictAnti₀ (div_pos (fp _) Z0) h

/-- **The normal law with positive mean, conditioned on `[0,B]`**: values drawn from it admit a
play without regret that is not the equilibrium. -/
theorem normal_bottom (μ : ℝ) (s : ℝ≥0) (B : ℝ) (μ0 : 0 < μ) (s0 : s ≠ 0) (B0 : 0 < B)
    (hk : 1 ≤ k) :
    ∃ v : ℝ → ℝ, Val v ∧ τ.map v = (gaussianReal μ s)[|Icc 0 B] ∧
      ∃ (σ : Measure (Fin 3)) (_ : IsProbabilityMeasure σ) (G : Rule k (Fin 3) ℝ),
        (∀ i, G.B i = G.B 0) ∧ G.NFR σ τ v ∧ (∀ i s c, ∀ᵐ w ∂ν τ, G.B i (s,w) ≠ c) ∧
        ∀ i, 0 < (σ.prod (ν τ)) {p | G.B i p ≠ β v k p.2.1} := by
  obtain ⟨v, V, law, x, x0, x1, cc⟩ := normal_value μ s B μ0 s0 B0
  exact ⟨v, V, law, bottom V hk x0 x1 (hyp_of_concave V hk x0 x1 cc)⟩

end B88c
end
end Final

#print axioms B88c.bottom_play
#print axioms B88c.bottom
#print axioms B88c.normal_bottom
#print axioms B88c.control_uniform
#print axioms B88c.control_pool
#print axioms B88c.good_exists
