import Mathlib

/-!
Jonathan Levin, "Relational Incentive Contracts", American Economic Review 93(3) (2003), 835-857.
Statement concerned: Theorem 7 (p.846), the clause "It specifies some e <= e^FB".

The clause does not hold as printed. Part 1 defines the subjective performance setting in general,
part 2 the printed statement, part 3 the example and the refutation.
-/

namespace LV7

open Set MeasureTheory intervalIntegral

/-! ## Part 1. The model (pp.838-846 and the secondary appendix, pp.1-3) -/

/- p.838-839: effort in [0, ebar], output with density f(y|e) on [yL, yH], cost c(e) (p.846: "the
agent's environment is not stochastic"), outside payoffs ubar, pibar. `f y e` is f(y|e). -/
structure Setting where
  yL : ℝ
  yH : ℝ
  ebar : ℝ
  f : ℝ → ℝ → ℝ
  c : ℝ → ℝ
  ubar : ℝ
  pibar : ℝ

namespace Setting

variable (P : Setting)

def Y : Set ℝ := Icc P.yL P.yH
def E : Set ℝ := Icc 0 P.ebar
def sbar : ℝ := P.ubar + P.pibar
def out : ℝ × ℝ := (P.ubar, P.pibar)
/- expectation of g(y) given effort e -/
noncomputable def Ex (g : ℝ → ℝ) (e : ℝ) : ℝ := ∫ y in P.yL..P.yH, g y * P.f y e
/- distribution function F(y|e) -/
noncomputable def F (y e : ℝ) : ℝ := ∫ t in P.yL..y, P.f t e
/- p.839: S(e) = E[y|e] - c(e) -/
noncomputable def S (e : ℝ) : ℝ := P.Ex (fun y => y) e - P.c e

end Setting

/- The assumptions in force in Section IV. p.846: "I maintain the assumptions on costs and output
from the previous section." p.839: common support, c(0) = 0, c increasing, and "for all theta,
max_e S(e, theta) > sbar >= S(0, theta)". p.842: E = [0, ebar], "c_e, c_ee > 0", "S(e, theta) is
differentiable and concave in e with an interior maximizer e^FB". p.845: "the density of F(y|e) has
the monotone likelihood ratio property and F(y|e = c^{-1}(x; theta)) is convex in x". The maximiser
is required to be unique, which only narrows the class of settings (and so strengthens a
refutation). -/
structure Assumptions (P : Setting) (eFB : ℝ) : Prop where
  support : P.yL < P.yH
  ebar_pos : 0 < P.ebar
  f_cont : Continuous (fun p : ℝ × ℝ => P.f p.1 p.2)
  f_pos : ∀ y ∈ P.Y, ∀ e ∈ P.E, 0 < P.f y e
  f_one : ∀ e ∈ P.E, ∫ y in P.yL..P.yH, P.f y e = 1
  f_diff : ∀ y ∈ P.Y, Differentiable ℝ (fun e => P.f y e)
  mlrp : ∀ e ∈ P.E, StrictMonoOn (fun y => deriv (fun x => P.f y x) e / P.f y e) P.Y
  convexity : ∀ y ∈ P.Y, ConvexOn ℝ (P.c '' P.E)
    (fun x => P.F y (Function.invFunOn P.c P.E x))
  c_zero : P.c 0 = 0
  c_diff : Differentiable ℝ P.c
  c_diff2 : Differentiable ℝ (deriv P.c)
  c_pos : ∀ e ∈ P.E, 0 < deriv P.c e
  c_pos2 : ∀ e ∈ P.E, 0 < deriv (deriv P.c) e
  S_diff : DifferentiableOn ℝ P.S P.E
  S_concave : ConcaveOn ℝ P.E P.S
  fb_interior : eFB ∈ Ioo 0 P.ebar
  fb_max : ∀ e ∈ P.E, e ≠ eFB → P.S e < P.S eFB
  trade : P.sbar < P.S eFB
  no_effort : P.S 0 ≤ P.sbar

/- One period of a full review contract: effort, salary, adjustment b(report), and the payoffs
u(y), pi(y) of the continuation. Under full review and truthful reporting the report is y. -/
structure Period where
  e : ℝ
  w : ℝ
  b : ℝ → ℝ
  cu : ℝ → ℝ
  cp : ℝ → ℝ

section Recursive

variable (P : Setting) (δ : ℝ)

/- Secondary appendix, p.1: u and pi of a contract. -/
noncomputable def uval (p : Period) : ℝ :=
  (1 - δ) * P.Ex (fun y => p.w + p.b y - P.c p.e) p.e + δ * P.Ex p.cu p.e
noncomputable def pval (p : Period) : ℝ :=
  (1 - δ) * P.Ex (fun y => y - p.w - p.b y) p.e + δ * P.Ex p.cp p.e
noncomputable def val (p : Period) : ℝ × ℝ := (uval P δ p, pval P δ p)
noncomputable def surplus (p : Period) : ℝ := uval P δ p + pval P δ p

/- Secondary appendix, p.1, conditions (i)-(v), with continuation values taken from V, the outside
option, or (public randomisation, which only enlarges the class) their convex hull. The effort is
restricted to A; A = univ is the paper's class. The agent's condition (ii) is global and multiplied
by (1 - δ). -/
structure Generates (A : Set ℝ) (V : Set (ℝ × ℝ)) (p : Period) : Prop where
  eff : p.e ∈ P.E
  effA : p.e ∈ A
  mb : Measurable p.b
  mu : Measurable p.cu
  mp : Measurable p.cp
  cont : ∀ y ∈ P.Y, (p.cu y, p.cp y) ∈ convexHull ℝ (insert P.out V)
  part_u : P.ubar ≤ uval P δ p
  part_p : P.pibar ≤ pval P δ p
  agent : ∀ x ∈ P.E,
    P.Ex (fun y => (1 - δ) * p.b y + δ * p.cu y) x - (1 - δ) * P.c x ≤
    P.Ex (fun y => (1 - δ) * p.b y + δ * p.cu y) p.e - (1 - δ) * P.c p.e
  truthful : ∀ y ∈ P.Y, ∀ y' ∈ P.Y,
    -(1 - δ) * p.b y + δ * p.cp y = -(1 - δ) * p.b y' + δ * p.cp y'
  pay_p : ∀ y ∈ P.Y, δ * P.pibar ≤ -(1 - δ) * p.b y + δ * p.cp y
  pay_a : ∀ y ∈ P.Y, δ * P.ubar ≤ (1 - δ) * p.b y + δ * p.cu y

/- A bounded set of payoff pairs each of which is produced by the outside option, by a trading
period, or by a period without trade, with continuations in the set itself. The union of all such
sets is the set of payoffs of self-enforcing full review contracts (the recursive form). -/
structure SelfGen (A : Set ℝ) (V : Set (ℝ × ℝ)) : Prop where
  bdd : ∃ M, ∀ v ∈ V, v.1 + v.2 ≤ M
  gen : ∀ v ∈ V, v = P.out ∨ (∃ p, Generates P δ A V p ∧ v = val P δ p) ∨
    (P.ubar ≤ v.1 ∧ P.pibar ≤ v.2 ∧
      ∃ v' ∈ convexHull ℝ (insert P.out V), v = (1 - δ) • P.out + δ • v')

def SelfEnforcing (p : Period) : Prop :=
  ∃ V, SelfGen P δ univ V ∧ Generates P δ univ V p

/- p.840: "a self-enforced contract is optimal if no other self-enforcing contract generates higher
expected surplus". Every payoff pair of every self-generating set is compared. -/
def Optimal (p : Period) : Prop :=
  SelfEnforcing P δ p ∧ ∀ V, SelfGen P δ univ V → ∀ v ∈ V, v.1 + v.2 ≤ surplus P δ p

/- Definition 2 (p.846): the same terms in every period of trade, and continuation with
probability α(y), otherwise separation for ever. -/
def IsTermination (p : Period) : Prop :=
  ∃ α : ℝ → ℝ, Measurable α ∧ (∀ y, α y ∈ Icc (0 : ℝ) 1) ∧
    (∀ y, p.cu y = P.ubar + α y * (uval P δ p - P.ubar)) ∧
    (∀ y, p.cp y = P.pibar + α y * (pval P δ p - P.pibar))

end Recursive

/-! ## Part 2. The printed statement -/

/- Theorem 7 (p.846): "If an optimal full review contract exists, a termination contract can
achieve this optimum. An optimal termination contract takes a one-step form. It specifies some
e <= e^FB and a threshold". Only the weakest content of the effort bound is kept: SOME optimal
termination contract has e <= e^FB. The hypothesis that some contract beats the outside surplus is
added, which only weakens the statement. -/
def Theorem7Bound : Prop :=
  ∀ (P : Setting) (eFB δ : ℝ), Assumptions P eFB → δ ∈ Ico (0 : ℝ) 1 →
    (∃ q, SelfEnforcing P δ q ∧ P.sbar < surplus P δ q) → (∃ p, Optimal P δ p) →
    ∃ p, Optimal P δ p ∧ IsTermination P δ p ∧ p.e ≤ eFB

/-! ## General facts -/

/- the payoffs of a self-enforcing contract belong to a self-generating set -/
lemma exists_selfGen_mem {P : Setting} {δ : ℝ} {q : Period} (hq : SelfEnforcing P δ q) :
    ∃ W, SelfGen P δ univ W ∧ val P δ q ∈ W := by
  obtain ⟨V, hV, hg⟩ := hq
  have mono : ∀ r : Period, Generates P δ univ V r →
      Generates P δ univ (insert (val P δ q) V) r := fun r g =>
    { g with
      cont := fun y hy =>
        convexHull_mono (insert_subset_insert (subset_insert _ _)) (g.cont y hy) }
  refine ⟨insert (val P δ q) V, ⟨?_, ?_⟩, mem_insert _ _⟩
  · obtain ⟨M, hM⟩ := hV.bdd
    refine ⟨max M (surplus P δ q), fun v hv => ?_⟩
    rcases hv with rfl | hv
    · exact le_max_right _ _
    · exact (hM v hv).trans (le_max_left _ _)
  · intro v hv
    rcases hv with rfl | hv
    · exact Or.inr (Or.inl ⟨q, mono q hg, rfl⟩)
    · rcases hV.gen v hv with h | ⟨r, hr, h⟩ | ⟨h1, h2, v', hv', h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨r, mono r hr, h⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, v',
          convexHull_mono (insert_subset_insert (subset_insert _ _)) hv', h⟩)

lemma selfEnforcing_le {P : Setting} {δ : ℝ} {p q : Period} (hp : Optimal P δ p)
    (hq : SelfEnforcing P δ q) : surplus P δ q ≤ surplus P δ p := by
  obtain ⟨W, hW, hm⟩ := exists_selfGen_mem hq
  exact hp.2 W hW _ hm

/- payoffs above the outside ones with surplus at most m -/
def box (P : Setting) (m : ℝ) : Set (ℝ × ℝ) :=
  {v | P.ubar ≤ v.1 ∧ P.pibar ≤ v.2 ∧ v.1 + v.2 ≤ m}

lemma convex_box (P : Setting) (m : ℝ) : Convex ℝ (box P m) := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left k1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left k2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left k3 hb]

lemma hull_box {P : Setting} {V : Set (ℝ × ℝ)} {m : ℝ} (hm : P.sbar ≤ m)
    (hV : ∀ v ∈ V, v ∈ box P m) : convexHull ℝ (insert P.out V) ⊆ box P m := by
  refine convexHull_min ?_ (convex_box P m)
  rintro v (rfl | hv)
  · exact ⟨le_rfl, le_rfl, hm⟩
  · exact hV v hv

lemma mem_box_of_selfGen {P : Setting} {δ m : ℝ} {A : Set ℝ} {V : Set (ℝ × ℝ)}
    (hV : SelfGen P δ A V) (hm : ∀ v ∈ V, v.1 + v.2 ≤ m) :
    ∀ v ∈ V, v ∈ box P m := by
  intro v hv
  refine ⟨?_, ?_, hm v hv⟩ <;> rcases hV.gen v hv with rfl | ⟨p, hp, rfl⟩ | ⟨h1, h2, _⟩
  exacts [le_rfl, hp.part_u, h1, le_rfl, hp.part_p, h2]

lemma ii_of_bdd {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hg : Measurable g)
    (h : ∀ y ∈ Icc a b, |g y| ≤ C) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne
    hg.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun y hy => by simpa [Real.norm_eq_abs] using h y hy

/-! ## Part 3. The example

Output y in [0, 27/5]; with z = 5y/27 the density of z is 1 - e + 2ez; e in [0, 9/10];
c = e^2/2 + e/10; outside surplus 27/10. -/

noncomputable def ex (ubar : ℝ) : Setting where
  yL := 0
  yH := 27 / 5
  ebar := 9 / 10
  f y e := 5 / 27 * (1 - e + 2 * e * (5 * y / 27))
  c e := e ^ 2 / 2 + e / 10
  ubar := ubar
  pibar := 27 / 10 - ubar

lemma ex_sbar (ubar : ℝ) : (ex ubar).sbar = 27 / 10 := by
  simp [Setting.sbar, ex]

/- the two parts of the density: f(y|e) = g1 - e g2(y) -/
noncomputable def g1 (_ : ℝ) : ℝ := 5 / 27
noncomputable def g2 (y : ℝ) : ℝ := 5 / 27 * (1 - 2 * (5 * y / 27))

lemma ex_f (ubar y e : ℝ) : (ex ubar).f y e = g1 y - e * g2 y := by
  simp only [ex, g1, g2]; ring

lemma cont_g1 : Continuous g1 := by unfold g1; fun_prop
lemma cont_g2 : Continuous g2 := by unfold g2; fun_prop

lemma Ex_split (ubar e : ℝ) (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 (27 / 5)) :
    (ex ubar).Ex g e =
      (∫ y in (0 : ℝ)..27 / 5, g y * g1 y) - e * ∫ y in (0 : ℝ)..27 / 5, g y * g2 y := by
  have h1 := hg.mul_continuousOn (g := g1) cont_g1.continuousOn
  have h2 := hg.mul_continuousOn (g := g2) cont_g2.continuousOn
  unfold Setting.Ex
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h2.const_mul e)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [ex_f]; ring

/- integrals of 1 and of the linear part up to 27/5 z -/
lemma int_g1 (z : ℝ) : ∫ y in (0 : ℝ)..27 / 5 * z, g1 y = z := by
  simp only [g1, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma int_g2 (z : ℝ) : ∫ y in (0 : ℝ)..27 / 5 * z, g2 y = z - z ^ 2 := by
  have : ∀ y : ℝ, g2 y = 5 / 27 - (5 / 27 * (10 / 27)) * y := fun y => by unfold g2; ring
  simp only [this]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_id.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

lemma int_g1' : ∫ y in (0 : ℝ)..27 / 5, g1 y = 1 := by
  simpa using int_g1 1

lemma int_g2' : ∫ y in (0 : ℝ)..27 / 5, g2 y = 0 := by
  simpa using int_g2 1

lemma Ex_const (ubar e k : ℝ) : (ex ubar).Ex (fun _ => k) e = k := by
  rw [Ex_split _ _ _ intervalIntegrable_const]
  simp only [intervalIntegral.integral_const_mul, int_g1', int_g2']; ring

lemma ii_f (ubar e : ℝ) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (27 / 5)) :
    IntervalIntegrable (fun y => g y * (ex ubar).f y e) volume 0 (27 / 5) :=
  hg.mul_continuousOn (by simp only [ex]; fun_prop)

lemma Ex_add (ubar e : ℝ) {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (27 / 5))
    (hh : IntervalIntegrable h volume 0 (27 / 5)) :
    (ex ubar).Ex (fun y => g y + h y) e = (ex ubar).Ex g e + (ex ubar).Ex h e := by
  unfold Setting.Ex
  simp only [add_mul]
  exact intervalIntegral.integral_add (ii_f ubar e hg) (ii_f ubar e hh)

lemma Ex_smul (ubar e k : ℝ) (g : ℝ → ℝ) :
    (ex ubar).Ex (fun y => k * g y) e = k * (ex ubar).Ex g e := by
  unfold Setting.Ex
  simp only [mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

lemma Ex_y (ubar e : ℝ) : (ex ubar).Ex (fun y => y) e = 27 / 5 * (1 / 2 + e / 6) := by
  have h : ∀ y : ℝ, y * (ex ubar).f y e =
      (5 / 27 * (1 - e)) * y + (5 / 27 * (10 / 27 * e)) * y ^ 2 := fun y => by
    simp only [ex]; ring
  unfold Setting.Ex
  simp only [h]
  rw [intervalIntegral.integral_add (intervalIntegrable_id.const_mul _)
      ((intervalIntegrable_pow 2).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [ex]
  ring

lemma ex_S (ubar e : ℝ) : (ex ubar).S e = 27 / 10 + 4 * e / 5 - e ^ 2 / 2 := by
  unfold Setting.S
  rw [Ex_y]
  simp only [ex]; ring

/-! ### The surplus identity and the agent's condition -/

/- What a generated period gives when continuation surplus is at most m: a loss function t with
values in [0, δ (m - sbar)/(1 - δ)], surplus (1-δ)(S - E t) + δ m, and the agent's global condition
in terms of the slope a = ∫ t g2 of the expected loss. -/
lemma loss {ubar δ m : ℝ} {A : Set ℝ} {V : Set (ℝ × ℝ)} {p : Period}
    (hδ : δ ∈ Ico (0 : ℝ) 1) (hm : 27 / 10 ≤ m) (hV : ∀ v ∈ V, v ∈ box (ex ubar) m)
    (hp : Generates (ex ubar) δ A V p) :
    ∃ t : ℝ → ℝ, Measurable t ∧ (∀ y ∈ Icc (0 : ℝ) (27 / 5),
        0 ≤ t y ∧ t y ≤ δ * (m - 27 / 10) / (1 - δ)) ∧
      surplus (ex ubar) δ p =
        (1 - δ) * ((ex ubar).S p.e - (ex ubar).Ex t p.e) + δ * m ∧
      ∀ x ∈ Icc (0 : ℝ) (9 / 10),
        (x - p.e) * (∫ y in (0 : ℝ)..27 / 5, t y * g2 y) ≤
          (x ^ 2 / 2 + x / 10) - (p.e ^ 2 / 2 + p.e / 10) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have h1δ : 0 < 1 - δ := by linarith
  have hsb : (ex ubar).sbar ≤ m := by rw [ex_sbar]; exact hm
  have hc : ∀ y ∈ Icc (0 : ℝ) (27 / 5), (p.cu y, p.cp y) ∈ box (ex ubar) m := fun y hy =>
    hull_box hsb hV (hp.cont y hy)
  have hL : (0 : ℝ) ≤ 27 / 5 := by norm_num
  have h0 : (0 : ℝ) ∈ (ex ubar).Y := ⟨le_rfl, hL⟩
  have iu : IntervalIntegrable p.cu volume 0 (27 / 5) := by
    refine ii_of_bdd (C := |ubar| + |m - (27 / 10 - ubar)|) hL hp.mu fun y hy => ?_
    obtain ⟨a, b, c⟩ := hc y hy
    simp only [ex] at a b c
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le ubar, abs_nonneg (m - (27 / 10 - ubar))]
    · linarith [abs_nonneg ubar, le_abs_self (m - (27 / 10 - ubar))]
  have ip : IntervalIntegrable p.cp volume 0 (27 / 5) := by
    refine ii_of_bdd (C := |27 / 10 - ubar| + |m - ubar|) hL hp.mp fun y hy => ?_
    obtain ⟨a, b, c⟩ := hc y hy
    simp only [ex] at a b c
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le (27 / 10 - ubar), abs_nonneg (m - ubar)]
    · linarith [abs_nonneg (27 / 10 - ubar), le_abs_self (m - ubar)]
  set K := -(1 - δ) * p.b 0 + δ * p.cp 0 with hK
  have hb : ∀ y ∈ Icc (0 : ℝ) (27 / 5), p.b y = (δ * p.cp y - K) / (1 - δ) := by
    intro y hy
    have h := hp.truthful y hy 0 h0
    rw [← hK] at h
    rw [eq_div_iff h1δ.ne']
    linear_combination -h
  have ib : IntervalIntegrable p.b volume 0 (27 / 5) := by
    have h : IntervalIntegrable (fun y => (δ * p.cp y - K) / (1 - δ)) volume 0 (27 / 5) :=
      ((ip.const_mul δ).sub intervalIntegrable_const).div_const _
    refine h.congr fun y hy => ?_
    rw [uIoc_of_le hL] at hy
    exact (hb y (Ioc_subset_Icc_self hy)).symm
  set k := δ / (1 - δ) with hk
  set t : ℝ → ℝ := fun y => k * (m - (p.cu y + p.cp y)) with ht
  have it : IntervalIntegrable t volume 0 (27 / 5) :=
    (intervalIntegrable_const.sub (iu.add ip)).const_mul k
  have htm : Measurable t := ((hp.mu.add hp.mp).const_sub m).const_mul k
  have hk0 : 0 ≤ k := div_nonneg hδ0 h1δ.le
  have htb : ∀ y ∈ Icc (0 : ℝ) (27 / 5), 0 ≤ t y ∧ t y ≤ δ * (m - 27 / 10) / (1 - δ) := by
    intro y hy
    obtain ⟨a, b, c⟩ := hc y hy
    simp only [ex] at a b c
    refine ⟨mul_nonneg hk0 (by linarith), ?_⟩
    have : t y ≤ k * (m - 27 / 10) := mul_le_mul_of_nonneg_left (by linarith) hk0
    exact this.trans_eq (by rw [hk]; ring)
  have hkd : (1 - δ) * k = δ := by rw [hk]; field_simp
  have Et : ∀ x, (1 - δ) * (ex ubar).Ex t x =
      δ * m - δ * ((ex ubar).Ex p.cu x + (ex ubar).Ex p.cp x) := by
    intro x
    have e1 : t = fun y => k * m + ((-k) * p.cu y + (-k) * p.cp y) := by
      funext y; simp only [ht]; ring
    rw [e1, Ex_add _ _ intervalIntegrable_const ((iu.const_mul _).add (ip.const_mul _)),
      Ex_add _ _ (iu.const_mul _) (ip.const_mul _), Ex_const, Ex_smul, Ex_smul]
    linear_combination (m - (ex ubar).Ex p.cu x - (ex ubar).Ex p.cp x) * hkd
  refine ⟨t, htm, htb, ?_, ?_⟩
  · have u1 : (ex ubar).Ex (fun y => p.w + p.b y - (ex ubar).c p.e) p.e =
        (p.w - (ex ubar).c p.e) + (ex ubar).Ex p.b p.e := by
      have : (fun y => p.w + p.b y - (ex ubar).c p.e) =
          fun y => (p.w - (ex ubar).c p.e) + p.b y := by funext y; ring
      rw [this, Ex_add _ _ intervalIntegrable_const ib, Ex_const]
    have u2 : (ex ubar).Ex (fun y => y - p.w - p.b y) p.e =
        (ex ubar).Ex (fun y => y) p.e - p.w - (ex ubar).Ex p.b p.e := by
      have : (fun y => y - p.w - p.b y) =
          fun y => y + ((-p.w) + (-1) * p.b y) := by funext y; ring
      rw [this, Ex_add (g := fun y => y) _ _ intervalIntegrable_id
          (intervalIntegrable_const.add (ib.const_mul _)),
        Ex_add _ _ intervalIntegrable_const (ib.const_mul _), Ex_const, Ex_smul]
      ring
    unfold surplus uval pval Setting.S
    rw [u1, u2]
    linear_combination Et p.e
  · intro x hx
    have hag := hp.agent x hx
    have obj : ∀ x, (ex ubar).Ex (fun y => (1 - δ) * p.b y + δ * p.cu y) x =
        (δ * m - K) - (1 - δ) * (ex ubar).Ex t x := by
      intro x
      have e1 : (ex ubar).Ex (fun y => (1 - δ) * p.b y + δ * p.cu y) x =
          (ex ubar).Ex (fun y => -K + (δ * p.cu y + δ * p.cp y)) x := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        have hy' : y ∈ Icc (0 : ℝ) (27 / 5) := by
          have := hy; simp only [ex] at this; rwa [uIcc_of_le hL] at this
        show ((1 - δ) * p.b y + δ * p.cu y) * _ = (-K + (δ * p.cu y + δ * p.cp y)) * _
        rw [hb y hy']
        congr 1
        field_simp
        ring
      rw [e1, Ex_add _ _ intervalIntegrable_const ((iu.const_mul _).add (ip.const_mul _)),
        Ex_add _ _ (iu.const_mul _) (ip.const_mul _), Ex_const, Ex_smul, Ex_smul]
      linear_combination Et x
    rw [obj, obj, Ex_split _ x t it, Ex_split _ p.e t it] at hag
    simp only [ex] at hag
    refine le_of_mul_le_mul_left ?_ h1δ
    linear_combination hag

/- the slope condition turned into first order inequalities -/
lemma foc_pos {a e : ℝ} (he : e ∈ Icc (0 : ℝ) (9 / 10)) (h0 : 0 < e)
    (h : ∀ x ∈ Icc (0 : ℝ) (9 / 10),
      (x - e) * a ≤ (x ^ 2 / 2 + x / 10) - (e ^ 2 / 2 + e / 10)) : e + 1 / 10 ≤ a := by
  by_contra hc
  push Not at hc
  set d := min e (e + 1 / 10 - a) with hd
  have hd0 : 0 < d := lt_min h0 (by linarith)
  have hde : d ≤ e := min_le_left _ _
  have hda : d ≤ e + 1 / 10 - a := min_le_right _ _
  have := h (e - d) ⟨by linarith, by linarith [he.2]⟩
  nlinarith [mul_le_mul_of_nonneg_left hda hd0.le]

lemma foc_lt {a e : ℝ} (he : e ∈ Icc (0 : ℝ) (9 / 10)) (h1 : e < 9 / 10)
    (h : ∀ x ∈ Icc (0 : ℝ) (9 / 10),
      (x - e) * a ≤ (x ^ 2 / 2 + x / 10) - (e ^ 2 / 2 + e / 10)) : a ≤ e + 1 / 10 := by
  by_contra hc
  push Not at hc
  set d := min (9 / 10 - e) (a - (e + 1 / 10)) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hde : d ≤ 9 / 10 - e := min_le_left _ _
  have hda : d ≤ a - (e + 1 / 10) := min_le_right _ _
  have := h (e + d) ⟨by linarith [he.1], by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hda hd0.le]

/-! ### The upper bound for effort at most 4/5 (R20 section 3.2) -/

lemma bound_low {ubar δ m : ℝ} {A : Set ℝ} {V : Set (ℝ × ℝ)} {p : Period}
    (hδ : δ ∈ Ico (0 : ℝ) 1) (hm : 27 / 10 ≤ m) (hV : ∀ v ∈ V, v ∈ box (ex ubar) m)
    (hp : Generates (ex ubar) δ A V p) (he : p.e ≤ 4 / 5) :
    surplus (ex ubar) δ p ≤ (1 - δ) * (27 / 10 + 7 / 50) + δ * m := by
  obtain ⟨t, htm, htb, hs, hag⟩ := loss hδ hm hV hp
  have h1δ : 0 ≤ 1 - δ := by linarith [hδ.2]
  have heE : p.e ∈ Icc (0 : ℝ) (9 / 10) := hp.eff
  have hL : (0 : ℝ) ≤ 27 / 5 := by norm_num
  have it : IntervalIntegrable t volume 0 (27 / 5) := by
    refine ii_of_bdd (C := δ * (m - 27 / 10) / (1 - δ)) hL htm fun y hy => ?_
    rw [abs_of_nonneg (htb y hy).1]; exact (htb y hy).2
  have Et0 : 0 ≤ (ex ubar).Ex t p.e := by
    refine intervalIntegral.integral_nonneg hL fun y hy => mul_nonneg (htb y hy).1 ?_
    simp only [ex]
    have := mul_nonneg heE.1 hy.1
    have := heE.2
    nlinarith
  rw [hs, ex_S]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ h1δ) le_rfl
  rcases eq_or_lt_of_le heE.1 with h0 | h0
  · rw [← h0] at Et0 ⊢; linarith
  have ha := foc_pos heE h0 hag
  have key : (1 - p.e) * (∫ y in (0 : ℝ)..27 / 5, t y * g2 y) ≤ (ex ubar).Ex t p.e := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL
      ((it.mul_continuousOn cont_g2.continuousOn).const_mul _) (ii_f ubar p.e it) fun y hy => ?_
    have h : (ex ubar).f y p.e - (1 - p.e) * g2 y = 5 / 27 * (2 * (5 * y / 27)) := by
      simp only [ex, g2]; ring
    have hy0 := hy.1
    have := mul_nonneg (htb y hy).1
      (show 0 ≤ (ex ubar).f y p.e - (1 - p.e) * g2 y by rw [h]; linarith)
    nlinarith
  have h1 : (1 - p.e) * (p.e + 1 / 10) ≤ (ex ubar).Ex t p.e :=
    (mul_le_mul_of_nonneg_left ha (by linarith)).trans key
  nlinarith [mul_nonneg h0.le (show 0 ≤ 4 / 5 - p.e by linarith)]

/- Every full review contract whose effort is at most 4/5 in every period has surplus at most
27/10 + 7/50, for every discount factor. -/
theorem low_effort_bound (ubar δ : ℝ) (hδ : δ ∈ Ico (0 : ℝ) 1) (V : Set (ℝ × ℝ))
    (hV : SelfGen (ex ubar) δ (Iic (4 / 5)) V) : ∀ v ∈ V, v.1 + v.2 ≤ 27 / 10 + 7 / 50 := by
  intro v hv
  have h1δ : 0 < 1 - δ := by linarith [hδ.2]
  have hbdd : BddAbove ((fun v : ℝ × ℝ => v.1 + v.2) '' V) := by
    obtain ⟨M, hM⟩ := hV.bdd
    exact ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hM w hw⟩
  set s := sSup ((fun v : ℝ × ℝ => v.1 + v.2) '' V) with hs
  set m := max s (27 / 10) with hmdef
  have hm : 27 / 10 ≤ m := le_max_right _ _
  have hle : ∀ w ∈ V, w.1 + w.2 ≤ m := fun w hw =>
    (le_csSup hbdd ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  have hbox := mem_box_of_selfGen hV hle
  have step : ∀ w ∈ V, w.1 + w.2 ≤ (1 - δ) * (27 / 10 + 7 / 50) + δ * m := by
    intro w hw
    have base : (1 - δ) * (27 / 10) + δ * m ≤ (1 - δ) * (27 / 10 + 7 / 50) + δ * m := by
      linarith
    rcases hV.gen w hw with rfl | ⟨p, hp, rfl⟩ | ⟨_, _, v', hv', rfl⟩
    · have : (27 : ℝ) / 10 ≤ (1 - δ) * (27 / 10) + δ * m := by
        nlinarith [mul_le_mul_of_nonneg_left hm hδ.1]
      simp only [Setting.out, ex]; linarith
    · exact bound_low hδ hm hbox hp hp.effA
    · have h := (hull_box (by rw [ex_sbar]; exact hm) hbox hv').2.2
      have := mul_le_mul_of_nonneg_left h hδ.1
      refine le_trans ?_ base
      simp only [Setting.out, ex, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      linarith
  have h1 : s ≤ (1 - δ) * (27 / 10 + 7 / 50) + δ * m :=
    csSup_le ⟨_, v, hv, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact step w hw)
  have h2 : m ≤ 27 / 10 + 7 / 50 := by
    rcases le_total s (27 / 10) with h | h
    · rw [hmdef, max_eq_right h]; norm_num
    · rw [hmdef, max_eq_left h] at h1 ⊢
      exact le_of_mul_le_mul_left (by linarith) h1δ
  exact (hle v hv).trans h2

/-! ### Step losses are cheapest (Neyman-Pearson) -/

noncomputable def step (z a b : ℝ) : ℝ → ℝ := fun y => if y < 27 / 5 * z then a else b

lemma meas_step (z a b : ℝ) : Measurable (step z a b) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma int_step {z a b : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun y => step z a b y * g y) volume 0 (27 / 5) ∧
    ∫ y in (0 : ℝ)..27 / 5, step z a b y * g y =
      a * (∫ y in (0 : ℝ)..27 / 5 * z, g y) + b * ∫ y in (27 / 5 * z)..27 / 5, g y := by
  have h0 : 0 ≤ 27 / 5 * z := by linarith [hz.1]
  have h1 : 27 / 5 * z ≤ 27 / 5 := by linarith [hz.2]
  have e1 : ∀ᵐ y : ℝ, y ∈ uIoc 0 (27 / 5 * z) → a * g y = step z a b y * g y := by
    have hne : ∀ᵐ y : ℝ, y ≠ 27 / 5 * z := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with y hy h
    rw [uIoc_of_le h0] at h
    simp only [step, ite_eq_left (lt_of_le_of_ne h.2 hy)]
  have e2 : ∀ᵐ y : ℝ, y ∈ uIoc (27 / 5 * z) (27 / 5) → b * g y = step z a b y * g y := by
    refine Filter.Eventually.of_forall fun y h => ?_
    rw [uIoc_of_le h1] at h
    simp only [step, ite_eq_right (not_lt.2 h.1.le)]
  have i1 : IntervalIntegrable (fun y => step z a b y * g y) volume 0 (27 / 5 * z) :=
    ((hg.const_mul a).intervalIntegrable _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 e1)
  have i2 : IntervalIntegrable (fun y => step z a b y * g y) volume (27 / 5 * z) (27 / 5) :=
    ((hg.const_mul b).intervalIntegrable _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 e2)
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_ae e1, ← intervalIntegral.integral_congr_ae e2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma ii_step {z a b : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (step z a b) volume 0 (27 / 5) := by
  simpa using (int_step (a := a) (b := b) hz (continuous_const (y := (1 : ℝ)))).1

lemma Ex_step {z a b : ℝ} (ubar e : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (ex ubar).Ex (step z a b) e = b + (a - b) * (z - e * (z - z ^ 2)) := by
  have c1 : ∫ y in (27 / 5 * z)..27 / 5, g1 y = 1 - z := by
    rw [← integral_interval_sub_left (cont_g1.intervalIntegrable 0 _)
      (cont_g1.intervalIntegrable 0 _), int_g1, int_g1']
  have c2 : ∫ y in (27 / 5 * z)..27 / 5, g2 y = -(z - z ^ 2) := by
    rw [← integral_interval_sub_left (cont_g2.intervalIntegrable 0 _)
      (cont_g2.intervalIntegrable 0 _), int_g2, int_g2', zero_sub]
  rw [Ex_split _ _ _ (ii_step hz), (int_step hz cont_g1).2, (int_step hz cont_g2).2,
    c1, c2, int_g1, int_g2]
  ring

/- If a loss t with values in [0, T] has slope at least that of the step loss at z <= 1/2, then its
expected value is at least that of the step. -/
lemma neyman_pearson {ubar e T z : ℝ} {t : ℝ → ℝ} (he : e ∈ Icc (0 : ℝ) (9 / 10))
    (hz : z ∈ Icc (0 : ℝ) (1 / 2)) (htm : Measurable t)
    (ht : ∀ y ∈ Icc (0 : ℝ) (27 / 5), 0 ≤ t y ∧ t y ≤ T)
    (ha : T * (z - z ^ 2) ≤ ∫ y in (0 : ℝ)..27 / 5, t y * g2 y) :
    T * (z - e * (z - z ^ 2)) ≤ (ex ubar).Ex t e := by
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hL : (0 : ℝ) ≤ 27 / 5 := by norm_num
  have it : IntervalIntegrable t volume 0 (27 / 5) := by
    refine ii_of_bdd (C := T) hL htm fun y hy => ?_
    rw [abs_of_nonneg (ht y hy).1]; exact (ht y hy).2
  have Est : (ex ubar).Ex (step z T 0) e = T * (z - e * (z - z ^ 2)) := by
    rw [Ex_step _ _ hz1]; ring
  have Ast : ∫ y in (0 : ℝ)..27 / 5, step z T 0 y * g2 y = T * (z - z ^ 2) := by
    rw [(int_step hz1 cont_g2).2, int_g2]; ring
  have id := it.sub (ii_step (a := T) (b := 0) hz1)
  have dA : ∫ y in (0 : ℝ)..27 / 5, (t y - step z T 0 y) * g2 y =
      (∫ y in (0 : ℝ)..27 / 5, t y * g2 y) - T * (z - z ^ 2) := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (it.mul_continuousOn cont_g2.continuousOn)
      (int_step hz1 cont_g2).1, Ast]
  have dE : ∫ y in (0 : ℝ)..27 / 5, (t y - step z T 0 y) * (ex ubar).f y e =
      (ex ubar).Ex t e - T * (z - e * (z - z ^ 2)) := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (ii_f ubar e it) (ii_f ubar e (ii_step hz1)), ← Est]
    rfl
  rw [← sub_nonneg, ← dE]
  /- the sign of t - step -/
  have sgn : ∀ y ∈ Icc (0 : ℝ) (27 / 5),
      (y < 27 / 5 * z → t y - step z T 0 y ≤ 0) ∧ (¬y < 27 / 5 * z → 0 ≤ t y - step z T 0 y) := by
    intro y hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [step, ite_eq_left h]; linarith [(ht y hy).2]
    · simp only [step, ite_eq_right h]; linarith [(ht y hy).1]
  rcases lt_or_eq_of_le hz.2 with hz2 | hz2
  · set l := (1 - e + 2 * e * z) / (1 - 2 * z) with hl
    have h2z : 0 < 1 - 2 * z := by linarith
    have hl0 : 0 ≤ l := by
      refine div_nonneg ?_ h2z.le
      nlinarith [mul_nonneg he.1 hz.1, he.2]
    have hlz : l * (1 - 2 * z) = 1 - e + 2 * e * z := by rw [hl]; field_simp
    have pt : ∀ y ∈ Icc (0 : ℝ) (27 / 5),
        l * ((t y - step z T 0 y) * g2 y) ≤ (t y - step z T 0 y) * (ex ubar).f y e := by
      intro y hy
      have h : (ex ubar).f y e - l * g2 y = 5 / 27 * ((2 * e + 2 * l) * (5 * y / 27 - z)) := by
        simp only [ex, g2]; linear_combination (-5 / 27 : ℝ) * hlz
      have hc : 0 ≤ 2 * e + 2 * l := by linarith [he.1]
      have : 0 ≤ (t y - step z T 0 y) * ((ex ubar).f y e - l * g2 y) := by
        by_cases hy' : y < 27 / 5 * z
        · refine mul_nonneg_of_nonpos_of_nonpos ((sgn y hy).1 hy') ?_
          rw [h]
          have := mul_nonpos_of_nonneg_of_nonpos hc (show 5 * y / 27 - z ≤ 0 by linarith)
          linarith
        · refine mul_nonneg ((sgn y hy).2 hy') ?_
          rw [h]
          have := mul_nonneg hc (show 0 ≤ 5 * y / 27 - z by linarith [not_lt.1 hy'])
          linarith
      nlinarith
    have := intervalIntegral.integral_mono_on hL
      ((id.mul_continuousOn cont_g2.continuousOn).const_mul l) (ii_f ubar e id) pt
    rw [intervalIntegral.integral_const_mul, dA] at this
    exact le_trans (mul_nonneg hl0 (by linarith)) this
  · /- threshold 1/2: then t equals the step almost everywhere -/
    have neg : ∀ y ∈ Icc (0 : ℝ) (27 / 5), 0 ≤ -((t y - step z T 0 y) * g2 y) := by
      intro y hy
      rw [neg_nonneg]
      by_cases hy' : y < 27 / 5 * z
      · refine mul_nonpos_of_nonpos_of_nonneg ((sgn y hy).1 hy') ?_
        unfold g2; rw [hz2] at hy'; linarith
      · refine mul_nonpos_of_nonneg_of_nonpos ((sgn y hy).2 hy') ?_
        unfold g2; rw [hz2] at hy'; linarith [not_lt.1 hy']
    have ig := (id.mul_continuousOn cont_g2.continuousOn).neg
    have ae0 : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (27 / 5))]
        fun y => -((t y - step z T 0 y) * g2 y) :=
      (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun y hy => neg y (Ioc_subset_Icc_self hy))
    have int0 : ∫ y in (0 : ℝ)..27 / 5, -((t y - step z T 0 y) * g2 y) = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg hL neg)
      rw [intervalIntegral.integral_neg, dA]; linarith
    have z0 := (integral_eq_zero_iff_of_le_of_nonneg_ae hL ae0 ig).1 int0
    have hne : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) (27 / 5))), y ≠ 27 / 10 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    have : ∫ y in (0 : ℝ)..27 / 5, (t y - step z T 0 y) * (ex ubar).f y e = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      have := (ae_restrict_iff' measurableSet_Ioc).1 (z0.and hne)
      filter_upwards [this] with y hy h
      rw [uIoc_of_le hL] at h
      obtain ⟨h1, h2⟩ := hy h
      have h3 : g2 y ≠ 0 := by
        unfold g2
        intro hg
        exact h2 (by linarith)
      have h4 : (t y - step z T 0 y) * g2 y = 0 := neg_eq_zero.1 h1
      rw [(mul_eq_zero.1 h4).resolve_right h3, zero_mul]
    rw [this]

/-! ### The step termination contract -/

noncomputable def stepContract (ubar _δ e z V : ℝ) : Period where
  e := e
  w := (ex ubar).Ex (fun y => y) e - (27 / 10 - ubar)
  b := fun _ => 0
  cu := step z ubar (ubar + (V - 27 / 10))
  cp := fun _ => 27 / 10 - ubar

/- Effort e = T z(1-z) - 1/10 with T = δ (V - 27/10)/(1-δ), flat pay, termination below the
threshold, and V = S(e) - T F(z|e): self-enforcing with surplus V. -/
lemma stepContract_ok {ubar δ e z V : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hV : 27 / 10 ≤ V)
    (hz : z ∈ Icc (0 : ℝ) 1) (he : e ∈ Icc (0 : ℝ) (9 / 10))
    (hic : δ * (V - 27 / 10) / (1 - δ) * (z - z ^ 2) = e + 1 / 10)
    (hval : (ex ubar).S e - δ * (V - 27 / 10) / (1 - δ) * (z - e * (z - z ^ 2)) = V) :
    surplus (ex ubar) δ (stepContract ubar δ e z V) = V ∧
    SelfEnforcing (ex ubar) δ (stepContract ubar δ e z V) ∧
    IsTermination (ex ubar) δ (stepContract ubar δ e z V) ∧
    (ex ubar).pibar = pval (ex ubar) δ (stepContract ubar δ e z V) := by
  set p := stepContract ubar δ e z V with hp
  have h1δ : 0 < 1 - δ := by linarith [hδ.2]
  set T := δ * (V - 27 / 10) / (1 - δ) with hT
  have hTd : (1 - δ) * T = δ * (V - 27 / 10) := by rw [hT]; field_simp
  have Ecu : ∀ x, (ex ubar).Ex p.cu x =
      ubar + (V - 27 / 10) - (V - 27 / 10) * (z - x * (z - z ^ 2)) := by
    intro x
    show (ex ubar).Ex (step z ubar (ubar + (V - 27 / 10))) x = _
    rw [Ex_step _ _ hz]; ring
  have hpv : pval (ex ubar) δ p = 27 / 10 - ubar := by
    have h : (fun y => y - p.w - p.b y) = fun y => y + (-p.w) := by
      funext y; simp only [hp, stepContract]; ring
    unfold pval
    rw [h, Ex_add (g := fun y => y) _ _ intervalIntegrable_id intervalIntegrable_const, Ex_const]
    simp only [hp, stepContract, Ex_const]
    ring
  have huv : uval (ex ubar) δ p = V - (27 / 10 - ubar) := by
    have h : (fun y => p.w + p.b y - (ex ubar).c p.e) = fun _ => p.w - (ex ubar).c e := by
      funext y; simp only [hp, stepContract]; ring
    unfold uval
    rw [h, Ex_const, Ecu]
    have hw : p.w - (ex ubar).c e = (ex ubar).S e - (27 / 10 - ubar) := by
      simp only [hp, stepContract, Setting.S]; ring
    have he' : p.e = e := rfl
    rw [hw, he']
    linear_combination (1 - δ) * hval + (z - e * (z - z ^ 2)) * hTd
  have hsur : surplus (ex ubar) δ p = V := by unfold surplus; rw [hpv, huv]; ring
  have hgen : Generates (ex ubar) δ univ {val (ex ubar) δ p} p := by
    have hmem : ∀ y, (p.cu y, p.cp y) ∈
        convexHull ℝ (insert (ex ubar).out {val (ex ubar) δ p}) := by
      intro y
      refine subset_convexHull ℝ _ ?_
      by_cases h : y < 27 / 5 * z
      · refine Or.inl (Prod.ext ?_ rfl)
        simp [hp, stepContract, step, h, Setting.out, ex]
      · refine Or.inr (Prod.ext ?_ ?_)
        · simp only [val, huv]; simp only [hp, stepContract, step, ite_eq_right h]; ring
        · simp only [val, hpv]; simp [hp, stepContract]
    exact
      { eff := he
        effA := mem_univ _
        mb := measurable_const
        mu := meas_step _ _ _
        mp := measurable_const
        cont := fun y _ => hmem y
        part_u := by rw [huv]; simp only [ex]; linarith
        part_p := by rw [hpv]; exact le_rfl
        agent := by
          intro x hx
          have obj : ∀ x, (ex ubar).Ex (fun y => (1 - δ) * p.b y + δ * p.cu y) x =
              δ * (ubar + (V - 27 / 10) - (V - 27 / 10) * (z - x * (z - z ^ 2))) := by
            intro x
            have : (fun y => (1 - δ) * p.b y + δ * p.cu y) = fun y => δ * p.cu y := by
              funext y; simp only [hp, stepContract]; ring
            rw [this, Ex_smul, Ecu]
          rw [obj, obj]
          have he' : p.e = e := rfl
          rw [he']
          simp only [ex]
          have key : ∀ x, δ * (ubar + (V - 27 / 10) - (V - 27 / 10) * (z - x * (z - z ^ 2))) -
              (1 - δ) * (x ^ 2 / 2 + x / 10) =
              δ * (ubar + (V - 27 / 10) * (1 - z)) +
                (1 - δ) * (x * (e + 1 / 10) - (x ^ 2 / 2 + x / 10)) := by
            intro x
            linear_combination (-(x * (z - z ^ 2))) * hTd + (1 - δ) * x * hic
          rw [key, key]
          have : x * (e + 1 / 10) - (x ^ 2 / 2 + x / 10) ≤
              e * (e + 1 / 10) - (e ^ 2 / 2 + e / 10) := by nlinarith [sq_nonneg (x - e)]
          have := mul_le_mul_of_nonneg_left this h1δ.le
          linarith
        truthful := fun y _ y' _ => by simp only [hp, stepContract]
        pay_p := fun y _ => by simp [hp, stepContract, ex]
        pay_a := fun y _ => by
          have : ubar ≤ p.cu y := by
            simp only [hp, stepContract, step]; split <;> linarith
          have := mul_le_mul_of_nonneg_left this hδ.1
          simp only [hp, stepContract, ex] at this ⊢
          linarith }
  have hsg : SelfGen (ex ubar) δ univ {val (ex ubar) δ p} := by
    refine ⟨⟨V, ?_⟩, ?_⟩
    · rintro v rfl; exact hsur.le
    · rintro v rfl
      exact Or.inr (Or.inl ⟨p, hgen, rfl⟩)
  refine ⟨hsur, ⟨_, hsg, hgen⟩, ?_, by rw [hpv]; rfl⟩
  refine ⟨step z 0 1, meas_step _ _ _, ?_, ?_, ?_⟩
  · intro y; unfold step; split <;> norm_num
  · intro y
    rw [huv]
    simp only [hp, stepContract, step, ex]
    split <;> ring
  · intro y
    rw [hpv]
    simp [hp, stepContract, ex]

/-! ### The better contract (R20 section 3.3) -/

noncomputable def δ0 : ℝ := 24624000 / 24648479
noncomputable def better (ubar : ℝ) : Period :=
  stepContract ubar δ0 (17 / 20) (1 / 180) (27 / 10 + 24479 / 143200)

lemma δ0_mem : δ0 ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num [δ0]

theorem better_ok (ubar : ℝ) :
    surplus (ex ubar) δ0 (better ubar) = 27 / 10 + 24479 / 143200 ∧
    SelfEnforcing (ex ubar) δ0 (better ubar) ∧ IsTermination (ex ubar) δ0 (better ubar) ∧
    (ex ubar).pibar = pval (ex ubar) δ0 (better ubar) := by
  refine stepContract_ok δ0_mem (by norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num [δ0]) ?_
  rw [ex_S]; norm_num [δ0]

/- The better contract in the words of Theorem 7 (with the author's corrected salary formula):
b = δ/(1-δ) (s - sbar - k), w = ubar + c(e) + k - δ/(1-δ) ((1 - F)(s - sbar) - k), and
s = sbar + (1-δ) E[y - c - sbar] / (1 - δ (1 - F)), with k = s - sbar, so b = 0. -/
theorem better_printed_form (ubar : ℝ) :
    let p := better ubar
    let s := surplus (ex ubar) δ0 p
    let k := s - 27 / 10
    let Fh := (ex ubar).F (3 / 100) (17 / 20)
    p.e = 17 / 20 ∧ (∀ y, p.b y = δ0 / (1 - δ0) * (s - 27 / 10 - k)) ∧
    k ∈ Icc 0 (s - 27 / 10) ∧
    p.w = ubar + (ex ubar).c p.e + k - δ0 / (1 - δ0) * ((1 - Fh) * (s - 27 / 10) - k) ∧
    s = 27 / 10 + (1 - δ0) * ((ex ubar).S p.e - 27 / 10) / (1 - δ0 * (1 - Fh)) := by
  intro p s k Fh
  have hs : s = 27 / 10 + 24479 / 143200 := (better_ok ubar).1
  have hF : Fh = 557 / 648000 := by
    have h3 : (3 / 100 : ℝ) = 27 / 5 * (1 / 180) := by norm_num
    show (∫ t in (0 : ℝ)..3 / 100, (ex ubar).f t (17 / 20)) = _
    simp only [ex_f]
    rw [intervalIntegral.integral_sub (cont_g1.intervalIntegrable _ _)
      ((cont_g2.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, h3,
      int_g1, int_g2]
    norm_num
  have hk : k = 24479 / 143200 := by simp only [k, hs]; ring
  have he : p.e = 17 / 20 := rfl
  refine ⟨he, fun y => ?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) = _
    simp only [k]; ring
  · rw [hk, hs]; norm_num
  · have hw : p.w = 27 / 5 * (1 / 2 + (17 / 20) / 6) - (27 / 10 - ubar) := by
      simp only [p, better, stepContract, Ex_y]
    rw [hw, hk, hs, hF, he]; simp only [ex, δ0]; ring
  · rw [hs, he, ex_S, hF]; norm_num [δ0]

/-! ### Existence of an optimum (R20 section 3.4) -/

noncomputable def Tl (δ V : ℝ) : ℝ := δ * (V - 27 / 10) / (1 - δ)
/- effort induced by the step loss of size Tl at z, and the surplus net of the loss -/
noncomputable def eff (δ V z : ℝ) : ℝ := Tl δ V * (z - z ^ 2) - 1 / 10
noncomputable def net (δ V z : ℝ) : ℝ :=
  27 / 10 + 4 * eff δ V z / 5 - eff δ V z ^ 2 / 2 -
    Tl δ V * (z - eff δ V z * (z - z ^ 2))
noncomputable def K (δ V : ℝ) : Set ℝ := Icc 0 (1 / 2) ∩ eff δ V ⁻¹' Icc 0 (9 / 10)
/- the best that step losses (or no effort) give -/
noncomputable def M (δ V : ℝ) : ℝ := sSup (insert (27 / 10) (net δ V '' K δ V))

lemma cont_eff (δ V : ℝ) : Continuous (eff δ V) := by unfold eff; fun_prop
lemma cont_net (δ V : ℝ) : Continuous (net δ V) := by
  have := cont_eff δ V
  unfold net; fun_prop

lemma compact_M (δ V : ℝ) : IsCompact (insert (27 / 10) (net δ V '' K δ V)) :=
  ((isCompact_Icc.inter_right (isClosed_Icc.preimage (cont_eff δ V))).image
    (cont_net δ V)).insert _

lemma M_mem (δ V : ℝ) : M δ V ∈ insert (27 / 10) (net δ V '' K δ V) :=
  (compact_M δ V).sSup_mem (insert_nonempty _ _)

lemma le_M {δ V a : ℝ} (ha : a ∈ insert (27 / 10) (net δ V '' K δ V)) : a ≤ M δ V :=
  le_csSup (compact_M δ V).bddAbove ha

lemma Tl_nonneg {δ V : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hV : 27 / 10 ≤ V) : 0 ≤ Tl δ V :=
  div_nonneg (mul_nonneg hδ.1 (by linarith)) (by linarith [hδ.2])

lemma M_le {δ V : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hV : 27 / 10 ≤ V) :
    M δ V ≤ 27 / 10 + 8 / 25 := by
  rcases M_mem δ V with h | ⟨z, ⟨hz, he⟩, h⟩
  · rw [h]; norm_num
  rw [← h]
  have he' : eff δ V z ∈ Icc (0 : ℝ) (9 / 10) := he
  have h1 : 0 ≤ z - eff δ V z * (z - z ^ 2) := by
    have : eff δ V z * (1 - z) ≤ 1 := by
      nlinarith [he'.1, he'.2, hz.1, mul_nonneg he'.1 hz.1]
    nlinarith [mul_le_mul_of_nonneg_left this hz.1]
  unfold net
  nlinarith [mul_nonneg (Tl_nonneg hδ hV) h1, sq_nonneg (eff δ V z - 4 / 5)]

/- any loss bounded by Tl δ V that gives effort e costs at least as much as some step -/
lemma le_step {ubar δ V e : ℝ} {t : ℝ → ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hV : 27 / 10 ≤ V)
    (he : e ∈ Icc (0 : ℝ) (9 / 10)) (htm : Measurable t)
    (ht : ∀ y ∈ Icc (0 : ℝ) (27 / 5), 0 ≤ t y ∧ t y ≤ Tl δ V)
    (ha : e + 1 / 10 ≤ ∫ y in (0 : ℝ)..27 / 5, t y * g2 y) :
    (ex ubar).S e - (ex ubar).Ex t e ≤ M δ V := by
  set T := Tl δ V with hT
  have hT0 : 0 ≤ T := Tl_nonneg hδ hV
  have hL : (0 : ℝ) ≤ 27 / 5 := by norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have it : IntervalIntegrable t volume 0 (27 / 5) := by
    refine ii_of_bdd (C := T) hL htm fun y hy => ?_
    rw [abs_of_nonneg (ht y hy).1]; exact (ht y hy).2
  /- the slope is at most T/4 -/
  have amax : ∫ y in (0 : ℝ)..27 / 5, t y * g2 y ≤ T * (1 / 4) := by
    have h : ∫ y in (0 : ℝ)..27 / 5, step (1 / 2) T 0 y * g2 y = T * (1 / 4) := by
      rw [(int_step hhalf cont_g2).2, int_g2]; ring
    rw [← h]
    refine intervalIntegral.integral_mono_on hL (it.mul_continuousOn cont_g2.continuousOn)
      (int_step hhalf cont_g2).1 fun y hy => ?_
    by_cases hy' : y < 27 / 5 * (1 / 2)
    · simp only [step, ite_eq_left hy']
      exact mul_le_mul_of_nonneg_right (ht y hy).2 (by unfold g2; linarith)
    · simp only [step, ite_eq_right hy', zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (ht y hy).1
        (by unfold g2; linarith [not_lt.1 hy'])
  have hTe : e + 1 / 10 ≤ T * (1 / 4) := ha.trans amax
  obtain ⟨z, hz, hze⟩ : ∃ z ∈ Icc (0 : ℝ) (1 / 2), T * (z - z ^ 2) = e + 1 / 10 := by
    have hc : ContinuousOn (fun z : ℝ => T * (z - z ^ 2)) (Icc 0 (1 / 2)) :=
      (by fun_prop : Continuous fun z : ℝ => T * (z - z ^ 2)).continuousOn
    have := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
    have hm : e + 1 / 10 ∈ Icc (T * ((0 : ℝ) - 0 ^ 2)) (T * (1 / 2 - (1 / 2) ^ 2)) := by
      refine ⟨by linarith [he.1], ?_⟩
      norm_num
      linarith
    exact this hm
  have hee : eff δ V z = e := by unfold eff; rw [← hT, hze]; ring
  have np := neyman_pearson (ubar := ubar) he hz htm ht (hze.trans_le ha)
  refine le_trans ?_ (le_M (δ := δ) (V := V) (Or.inr ⟨z, ⟨hz, ?_⟩, rfl⟩))
  · unfold net
    rw [hee, ← hT, ex_S]
    linarith
  · show eff δ V z ∈ Icc (0 : ℝ) (9 / 10)
    rw [hee]; exact he

lemma M_mono {δ V W : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) (hV : 27 / 10 ≤ V) (hVW : V ≤ W) :
    M δ V ≤ M δ W := by
  rcases M_mem δ V with h | ⟨z, ⟨hz, he⟩, h⟩
  · rw [h]; exact le_M (mem_insert _ _)
  rw [← h]
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hTV := Tl_nonneg hδ hV
  have hTVW : Tl δ V ≤ Tl δ W :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ.1)
      (by linarith [hδ.2])
  have key := le_step (ubar := 0) (t := step z (Tl δ V) 0) (e := eff δ V z) hδ
    (hV.trans hVW) he (meas_step _ _ _)
    (fun y _ => by
      unfold step; split
      · exact ⟨hTV, hTVW⟩
      · exact ⟨le_rfl, hTV.trans hTVW⟩)
    (by rw [(int_step hz1 cont_g2).2, int_g2]; unfold eff; linarith)
  rw [ex_S, Ex_step _ _ hz1] at key
  unfold net
  linarith

/- every generated period: surplus at most (1-δ) M(m) + δ m -/
lemma bound_all {ubar δ m : ℝ} {A : Set ℝ} {V : Set (ℝ × ℝ)} {p : Period}
    (hδ : δ ∈ Ico (0 : ℝ) 1) (hm : 27 / 10 ≤ m) (hV : ∀ v ∈ V, v ∈ box (ex ubar) m)
    (hp : Generates (ex ubar) δ A V p) :
    surplus (ex ubar) δ p ≤ (1 - δ) * M δ m + δ * m := by
  obtain ⟨t, htm, htb, hs, hag⟩ := loss hδ hm hV hp
  have h1δ : 0 ≤ 1 - δ := by linarith [hδ.2]
  have heE : p.e ∈ Icc (0 : ℝ) (9 / 10) := hp.eff
  rw [hs]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ h1δ) le_rfl
  rcases eq_or_lt_of_le heE.1 with h0 | h0
  · have Et0 : 0 ≤ (ex ubar).Ex t p.e := by
      refine intervalIntegral.integral_nonneg (by simp only [ex]; norm_num) fun y hy =>
        mul_nonneg (htb y hy).1 ?_
      rw [← h0]; simp only [ex]; norm_num
    have : (ex ubar).S p.e = 27 / 10 := by rw [ex_S, ← h0]; norm_num
    have := le_M (δ := δ) (V := m) (mem_insert _ _)
    linarith
  · exact le_step hδ hm heE htm htb (foc_pos heE h0 hag)

/- the largest fixed point of M bounds every payoff of every self-enforcing contract -/
noncomputable def Vstar (δ : ℝ) : ℝ := sSup {V | V ∈ Icc (27 / 10) (27 / 10 + 8 / 25) ∧ V ≤ M δ V}

lemma Vstar_spec {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) :
    27 / 10 ≤ Vstar δ ∧ M δ (Vstar δ) = Vstar δ ∧
    ∀ V, 27 / 10 ≤ V → V ≤ M δ V → V ≤ Vstar δ := by
  set X := {V | V ∈ Icc (27 / 10 : ℝ) (27 / 10 + 8 / 25) ∧ V ≤ M δ V} with hX
  have hb : BddAbove X := ⟨27 / 10 + 8 / 25, fun V hV => hV.1.2⟩
  have h0 : (27 / 10 : ℝ) ∈ X := ⟨⟨le_rfl, by norm_num⟩, le_M (mem_insert _ _)⟩
  have hge : 27 / 10 ≤ Vstar δ := le_csSup hb h0
  have hle : Vstar δ ≤ 27 / 10 + 8 / 25 := csSup_le ⟨_, h0⟩ fun V hV => hV.1.2
  have h1 : Vstar δ ≤ M δ (Vstar δ) :=
    csSup_le ⟨_, h0⟩ fun V hV => hV.2.trans (M_mono hδ hV.1.1 (le_csSup hb hV))
  have h2 : M δ (Vstar δ) ∈ X :=
    ⟨⟨le_M (mem_insert _ _), M_le hδ hge⟩, M_mono hδ hge h1⟩
  refine ⟨hge, le_antisymm (le_csSup hb h2) h1, fun V hV hVM => ?_⟩
  exact le_csSup hb ⟨⟨hV, hVM.trans (M_le hδ hV)⟩, hVM⟩

lemma values_le {ubar δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) 1) {A : Set ℝ} {V : Set (ℝ × ℝ)}
    (hV : SelfGen (ex ubar) δ A V) : ∀ v ∈ V, v.1 + v.2 ≤ Vstar δ := by
  intro v hv
  have h1δ : 0 < 1 - δ := by linarith [hδ.2]
  have hbdd : BddAbove ((fun v : ℝ × ℝ => v.1 + v.2) '' V) := by
    obtain ⟨B, hB⟩ := hV.bdd
    exact ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact hB w hw⟩
  set s := sSup ((fun v : ℝ × ℝ => v.1 + v.2) '' V) with hs
  set m := max s (27 / 10) with hmdef
  have hm : 27 / 10 ≤ m := le_max_right _ _
  have hle : ∀ w ∈ V, w.1 + w.2 ≤ m := fun w hw =>
    (le_csSup hbdd ⟨w, hw, rfl⟩).trans (le_max_left _ _)
  have hbox := mem_box_of_selfGen hV hle
  have hM : (27 / 10 : ℝ) ≤ M δ m := le_M (mem_insert _ _)
  have step : ∀ w ∈ V, w.1 + w.2 ≤ (1 - δ) * M δ m + δ * m := by
    intro w hw
    have base : (1 - δ) * (27 / 10) + δ * m ≤ (1 - δ) * M δ m + δ * m :=
      add_le_add (mul_le_mul_of_nonneg_left hM h1δ.le) le_rfl
    rcases hV.gen w hw with rfl | ⟨p, hp, rfl⟩ | ⟨_, _, v', hv', rfl⟩
    · have : (27 : ℝ) / 10 ≤ (1 - δ) * (27 / 10) + δ * m := by
        nlinarith [mul_le_mul_of_nonneg_left hm hδ.1]
      simp only [Setting.out, ex]; linarith
    · exact bound_all hδ hm hbox hp
    · have h := (hull_box (by rw [ex_sbar]; exact hm) hbox hv').2.2
      have := mul_le_mul_of_nonneg_left h hδ.1
      refine le_trans ?_ base
      simp only [Setting.out, ex, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      linarith
  have h1 : s ≤ (1 - δ) * M δ m + δ * m :=
    csSup_le ⟨_, v, hv, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact step w hw)
  have h2 : m ≤ M δ m := by
    rcases le_total s (27 / 10) with h | h
    · have : m = 27 / 10 := max_eq_right h
      linarith
    · have : m = s := max_eq_left h
      rw [← this] at h1
      exact le_of_mul_le_mul_left (by linarith) h1δ
  exact (hle v hv).trans ((Vstar_spec hδ).2.2 m hm h2)

/- At δ0 an optimal contract exists, and it can be taken to be a termination contract. -/
theorem exists_optimal (ubar : ℝ) :
    ∃ p, Optimal (ex ubar) δ0 p ∧ IsTermination (ex ubar) δ0 p := by
  have hδ := δ0_mem
  obtain ⟨hge, hfix, _⟩ := Vstar_spec hδ
  have hbig : 27 / 10 < Vstar δ0 := by
    obtain ⟨hs, hq, _⟩ := better_ok ubar
    obtain ⟨W, hW, hm⟩ := exists_selfGen_mem hq
    have : surplus (ex ubar) δ0 (better ubar) ≤ Vstar δ0 := values_le hδ hW _ hm
    rw [hs] at this
    linarith
  rcases M_mem δ0 (Vstar δ0) with h | ⟨z, ⟨hz, he⟩, h⟩
  · rw [hfix] at h; linarith
  rw [hfix] at h
  have hz1 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  obtain ⟨hs, hse, ht, _⟩ := stepContract_ok (ubar := ubar) (e := eff δ0 (Vstar δ0) z) hδ hge hz1 he
    (by show Tl δ0 (Vstar δ0) * (z - z ^ 2) = _; unfold eff; ring)
    (by
      show (ex ubar).S _ - Tl δ0 (Vstar δ0) * _ = _
      rw [ex_S]; exact h)
  refine ⟨_, ⟨hse, fun W hW v hv => ?_⟩, ht⟩
  rw [hs]; exact values_le hδ hW v hv

/-! ### The assumptions of the paper hold -/

lemma ex_deriv_c (ubar : ℝ) : deriv (ex ubar).c = fun e => e + 1 / 10 := by
  funext e
  have : HasDerivAt (fun e : ℝ => e ^ 2 / 2 + e / 10) (e + 1 / 10) e := by
    have := ((hasDerivAt_pow 2 e).div_const 2).add ((hasDerivAt_id e).div_const 10)
    refine this.congr_deriv ?_
    push_cast; ring
  exact this.deriv

/- F(y|c^{-1}(x)) is convex in x: F is affine in e with a nonpositive coefficient and c^{-1} is
concave. -/
lemma ex_convexity (ubar y : ℝ) (hy : y ∈ (ex ubar).Y) :
    ConvexOn ℝ ((ex ubar).c '' (ex ubar).E)
      (fun x => (ex ubar).F y (Function.invFunOn (ex ubar).c (ex ubar).E x)) := by
  set P := ex ubar with hP
  have hy' : y ∈ Icc (0 : ℝ) (27 / 5) := hy
  set z := 5 * y / 27 with hz
  have hyz : y = 27 / 5 * z := by rw [hz]; ring
  have hF : ∀ e, P.F y e = z - e * (z - z ^ 2) := by
    intro e
    show (∫ t in (0 : ℝ)..y, P.f t e) = _
    simp only [hP, ex_f]
    rw [intervalIntegral.integral_sub (cont_g1.intervalIntegrable _ _)
      ((cont_g2.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, hyz,
      int_g1, int_g2]
  have hcoef : 0 ≤ z - z ^ 2 := by
    have h0 : 0 ≤ z := by rw [hz]; linarith [hy'.1]
    have h1 : z ≤ 1 := by rw [hz]; linarith [hy'.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  have hE : P.E = Icc (0 : ℝ) (9 / 10) := rfl
  have hc : ∀ e, P.c e = e ^ 2 / 2 + e / 10 := fun _ => rfl
  have inv : ∀ x ∈ P.c '' P.E, Function.invFunOn P.c P.E x ∈ Icc (0 : ℝ) (9 / 10) ∧
      (Function.invFunOn P.c P.E x) ^ 2 / 2 + (Function.invFunOn P.c P.E x) / 10 = x :=
    fun x hx => ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have himg : Convex ℝ (P.c '' P.E) := by
    refine ((convex_Icc (0 : ℝ) (9 / 10)).isPreconnected.image _ ?_).ordConnected.convex
    exact (by fun_prop : Continuous fun e : ℝ => e ^ 2 / 2 + e / 10).continuousOn
  refine ⟨himg, fun x1 h1 x2 h2 a b ha hb hab => ?_⟩
  have h3 := himg h1 h2 ha hb hab
  obtain ⟨m1, e1⟩ := inv _ h1
  obtain ⟨m2, e2⟩ := inv _ h2
  obtain ⟨m3, e3⟩ := inv _ h3
  simp only [smul_eq_mul] at e3 m3 ⊢
  simp only [hF]
  set u := Function.invFunOn P.c P.E x1
  set v := Function.invFunOn P.c P.E x2
  set w := Function.invFunOn P.c P.E (a * x1 + b * x2)
  have key : a * u + b * v ≤ w := by
    by_contra hlt
    push Not at hlt
    obtain rfl : b = 1 - a := by linarith
    have hw0 := m3.1
    have h4 : w ^ 2 / 2 + w / 10 < (a * u + (1 - a) * v) ^ 2 / 2 + (a * u + (1 - a) * v) / 10 := by
      nlinarith
    have h5 : (a * u + (1 - a) * v) ^ 2 ≤ a * u ^ 2 + (1 - a) * v ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
    rw [e3, ← e1, ← e2] at h4
    nlinarith
  have := mul_le_mul_of_nonneg_right key hcoef
  obtain rfl : b = 1 - a := by linarith
  nlinarith

lemma ex_assumptions (ubar : ℝ) : Assumptions (ex ubar) (4 / 5) := by
  have hS : (ex ubar).S = fun e => 27 / 10 + 4 * e / 5 - e ^ 2 / 2 := funext (ex_S ubar)
  have hfe : ∀ y e : ℝ, deriv (fun x => (ex ubar).f y x) e = -g2 y := by
    intro y e
    have : HasDerivAt (fun x => g1 y - x * g2 y) (-g2 y) e := by
      have := ((hasDerivAt_id e).mul_const (g2 y)).const_sub (g1 y)
      simpa using this
    simp only [ex_f]
    exact this.deriv
  refine
    { support := by simp only [ex]; norm_num
      ebar_pos := by simp only [ex]; norm_num
      f_cont := by simp only [ex]; fun_prop
      f_pos := ?_
      f_one := ?_
      f_diff := fun y _ => by simp only [ex]; fun_prop
      mlrp := ?_
      convexity := ex_convexity ubar
      c_zero := by simp [ex]
      c_diff := by simp only [ex]; fun_prop
      c_diff2 := by rw [ex_deriv_c]; fun_prop
      c_pos := ?_
      c_pos2 := ?_
      S_diff := by rw [hS]; fun_prop
      S_concave := ?_
      fb_interior := by simp only [ex]; constructor <;> norm_num
      fb_max := ?_
      trade := by rw [ex_sbar, ex_S]; norm_num
      no_effort := by rw [ex_sbar, ex_S]; norm_num }
  · intro y hy e he
    have hy' : y ∈ Icc (0 : ℝ) (27 / 5) := hy
    have he' : e ∈ Icc (0 : ℝ) (9 / 10) := he
    simp only [ex]
    have := mul_nonneg he'.1 hy'.1
    have := he'.2
    nlinarith
  · intro e _
    have := Ex_const ubar e 1
    simpa [Setting.Ex] using this
  · intro e he y hy y' hy' hlt
    have he' : e ∈ Icc (0 : ℝ) (9 / 10) := he
    have pos : ∀ y ∈ (ex ubar).Y, 0 < (ex ubar).f y e := by
      intro y hy
      have hy' : y ∈ Icc (0 : ℝ) (27 / 5) := hy
      simp only [ex]
      have := mul_nonneg he'.1 hy'.1
      have := he'.2
      nlinarith
    simp only [hfe]
    rw [div_lt_div_iff₀ (pos y hy) (pos y' hy')]
    simp only [ex_f]
    have : g2 y' < g2 y := by unfold g2; linarith
    unfold g1
    nlinarith
  · intro e he
    have he' : e ∈ Icc (0 : ℝ) (9 / 10) := he
    rw [ex_deriv_c]; show 0 < e + 1 / 10
    linarith [he'.1]
  · intro e _
    have : deriv (fun e : ℝ => e + 1 / 10) e = 1 := by simp
    rw [ex_deriv_c, this]; norm_num
  · rw [hS]
    refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · intro e _ hne
    rw [hS]
    have : 0 < (e - 4 / 5) ^ 2 := by positivity
    show 27 / 10 + 4 * e / 5 - e ^ 2 / 2 < 27 / 10 + 4 * (4 / 5) / 5 - (4 / 5) ^ 2 / 2
    nlinarith

/-! ### Conclusion -/

/- In the example, at δ0, every optimal contract (of any form) has first period effort above the
first best 4/5. -/
theorem optimal_effort_above_first_best (ubar : ℝ) (p : Period) (hp : Optimal (ex ubar) δ0 p) :
    4 / 5 < p.e := by
  by_contra h
  push Not at h
  have hδ := δ0_mem
  have h1δ : 0 < 1 - δ0 := by linarith [hδ.2]
  obtain ⟨_, hq, _⟩ := better_ok ubar
  have hbet := selfEnforcing_le hp hq
  rw [(better_ok ubar).1] at hbet
  obtain ⟨V, hVg, hg⟩ := hp.1
  have hm : (27 / 10 : ℝ) ≤ surplus (ex ubar) δ0 p := by linarith
  have hbox := mem_box_of_selfGen hVg (hp.2 V hVg)
  have := bound_low hδ hm hbox hg h
  have h2 : surplus (ex ubar) δ0 p ≤ 27 / 10 + 7 / 50 :=
    le_of_mul_le_mul_left (by linarith) h1δ
  linarith

/- An optimal payoff pair does not come from the outside option or from a period without trade, so
every optimal contract trades in its first period and is covered by the theorem above. -/
theorem optimal_value_trades (ubar : ℝ) (V : Set (ℝ × ℝ)) (hV : SelfGen (ex ubar) δ0 univ V)
    (v : ℝ × ℝ) (hv : v ∈ V)
    (hopt : ∀ W, SelfGen (ex ubar) δ0 univ W → ∀ w ∈ W, w.1 + w.2 ≤ v.1 + v.2) :
    ∃ p, Optimal (ex ubar) δ0 p ∧ val (ex ubar) δ0 p = v := by
  have hδ := δ0_mem
  have h1δ : 0 < 1 - δ0 := by linarith [hδ.2]
  have hbig : 27 / 10 < v.1 + v.2 := by
    obtain ⟨hs, hq, _⟩ := better_ok ubar
    obtain ⟨W, hW, hm⟩ := exists_selfGen_mem hq
    have h : surplus (ex ubar) δ0 (better ubar) ≤ v.1 + v.2 := hopt W hW _ hm
    rw [hs] at h
    linarith
  rcases hV.gen v hv with rfl | ⟨p, hp, rfl⟩ | ⟨_, _, v', hv', h⟩
  · simp only [Setting.out, ex] at hbig; linarith
  · exact ⟨p, ⟨⟨V, hV, hp⟩, hopt⟩, rfl⟩
  · exfalso
    have hsb : (ex ubar).sbar ≤ v.1 + v.2 := by rw [ex_sbar]; exact hbig.le
    have hbox := mem_box_of_selfGen hV (hopt V hV)
    have h' := (hull_box hsb hbox hv').2.2
    have e : v.1 + v.2 = (1 - δ0) * (27 / 10) + δ0 * (v'.1 + v'.2) := by
      rw [h]
      simp only [Setting.out, ex, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    have := mul_le_mul_of_nonneg_left h' hδ.1
    have h2 : v.1 + v.2 ≤ 27 / 10 := le_of_mul_le_mul_left (by linarith) h1δ
    linarith

/- The printed effort bound of Theorem 7 is false. -/
theorem theorem7_effort_bound_false : ¬Theorem7Bound := by
  intro H
  obtain ⟨hs, hq, _⟩ := better_ok 1
  have hex : ∃ q, SelfEnforcing (ex 1) δ0 q ∧ (ex 1).sbar < surplus (ex 1) δ0 q :=
    ⟨_, hq, by rw [hs, ex_sbar]; norm_num⟩
  obtain ⟨p0, hp0, _⟩ := exists_optimal 1
  obtain ⟨p, hp, _, he⟩ := H (ex 1) (4 / 5) δ0 (ex_assumptions 1) δ0_mem hex ⟨p0, hp0⟩
  exact absurd he (not_le.2 (optimal_effort_above_first_best 1 p hp))

#print axioms low_effort_bound
#print axioms better_ok
#print axioms better_printed_form
#print axioms exists_optimal
#print axioms ex_assumptions
#print axioms optimal_effort_above_first_best
#print axioms optimal_value_trades
#print axioms theorem7_effort_bound_false

end LV7
