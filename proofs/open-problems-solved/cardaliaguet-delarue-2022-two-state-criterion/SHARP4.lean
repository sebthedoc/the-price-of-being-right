/- SHARP4.lean: MAIN9.md, section 5.8: failure of convergence for 0 < beta < 1/2, g in C^3, beta not in E_g.
Uses L9's PLAN2/PLAN3 (births, lemma10, birth_window, diss_curve, weak_eq), SHARP3.lemma13 with one product test
function, FIN, and Lemma 12 (ii) (L21's L12.lemma12ii, through HALF.lemma12ii_holds). -/
import HALFJ
import PLAN3
import EX23

set_option linter.all false
set_option maxHeartbeats 1000000

namespace SHARP4

open Set Real Finset MeasureTheory Filter Exit
open scoped Topology NNReal

variable {g g1 g2 g3 : ℝ → ℝ} {β S : ℝ}

/-- beta is not in E_g (MAIN9.md, section 3.1); here m(y) = 1 + g(y)/(2 lambda(y)) -/
def NotExc (β : ℝ) (g g1 g2 : ℝ → ℝ) : Prop :=
  ∀ y ∈ Ioo (0:ℝ) 1, 0 < PLAN.lam g g1 y → PLAN.lam1 g1 g2 y = 0 → PLAN.qf g g1 y < 1 →
    β ≠ 1 / (2 * (1 + g y / (2 * PLAN.lam g g1 y))^2)

lemma fin_data (C : PLAN.C3 g g1 g2 g3) : FIN.Data g g1 :=
  ⟨fun y hy => PLAN.g_pos C.toC2.toC1 hy, C.anti, C.der, C.cont1⟩

/-! ## the window: a C^1 step -/

noncomputable def om (z : ℝ) : ℝ := 2 * (max 0 z)^2 - 4 * (max 0 (z - 1/2))^2 + 2 * (max 0 (z - 1))^2
noncomputable def om' (z : ℝ) : ℝ := 4 * max 0 z - 8 * max 0 (z - 1/2) + 4 * max 0 (z - 1)

lemma om_der (z : ℝ) : HasDerivAt om (om' z) z := by
  have h : ∀ c : ℝ, HasDerivAt (fun z => (max 0 (z - c))^2) (2 * max 0 (z - c)) z := fun c => by
    have := (SHARP.max0sq_der (z - c)).comp z ((hasDerivAt_id z).sub_const c)
    simpa [Function.comp_def] using this
  have h0 := SHARP.max0sq_der z
  refine (((h0.const_mul 2).sub ((h (1/2)).const_mul 4)).add ((h 1).const_mul 2)).congr_deriv ?_
  unfold om'; ring

lemma om_le0 {z : ℝ} (h : z ≤ 0) : om z = 0 := by
  unfold om
  rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma om_ge1 {z : ℝ} (h : 1 ≤ z) : om z = 1 := by
  unfold om
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma om'_nonneg (z : ℝ) : 0 ≤ om' z := by
  unfold om'
  rcases le_total z 0 with a | a
  · rw [max_eq_left a, max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  rcases le_total z (1/2) with b | b
  · rw [max_eq_right a, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
  rcases le_total z 1 with c | c
  · rw [max_eq_right a, max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  · rw [max_eq_right a, max_eq_right (by linarith), max_eq_right (by linarith)]; linarith

lemma om_mono : Monotone om := monotone_of_hasDerivAt_nonneg om_der om'_nonneg

lemma om_range (z : ℝ) : 0 ≤ om z ∧ om z ≤ 1 := by
  constructor
  · rcases le_total z 0 with a | a
    · rw [om_le0 a]
    · exact (om_le0 le_rfl) ▸ om_mono a
  · rcases le_total 1 z with a | a
    · rw [om_ge1 a]
    · exact (om_ge1 le_rfl) ▸ om_mono a

lemma om'_lip (a b : ℝ) : |om' a - om' b| ≤ 16 * |a - b| := by
  have h : ∀ c : ℝ, |max 0 (a - c) - max 0 (b - c)| ≤ |a - b| := fun c => by
    have := abs_max_sub_max_le_abs (a - c) (b - c) 0
    rw [max_comm (a - c), max_comm (b - c)] at this
    rwa [show a - c - (b - c) = a - b by ring] at this
  have h0 := abs_le.1 (h 0)
  simp only [sub_zero] at h0
  have h1 := abs_le.1 (h (1/2))
  have h2 := abs_le.1 (h 1)
  unfold om'
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma om_step (z : ℝ) {h : ℝ} (h0 : 0 < h) : om (z + h) - om z ≤ h * om' z + 16 * h^2 := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope om om' (show z < z + h by linarith)
    (continuous_iff_continuousAt.2 fun u => (om_der u).continuousAt).continuousOn (fun u _ => om_der u)
  have l := (le_abs_self _).trans (om'_lip c z)
  rw [abs_of_nonneg (by linarith [hc.1] : (0:ℝ) ≤ c - z)] at l
  have e' : om (z + h) - om z = om' c * h := by
    rw [e, show z + h - z = h by ring]; field_simp
  rw [e']
  have : om' c ≤ om' z + 16 * h := by linarith [hc.2]
  have := mul_le_mul_of_nonneg_right this h0.le
  nlinarith

/-! ## near the fibre of a birth, beta (1 + s g(y)/2)^2 is on the same side of theta as on the fibre -/

section births
variable (C : PLAN.C3 g g1 g2 g3) {y0 t0 x0 d : ℝ} (B : PLAN.Birth g g1 y0 t0 x0 d)
include C B

lemma kc : ContinuousOn (fun p : ℝ × ℝ => β * (1 + p.2 * g p.1/2)^2) (Icc (0:ℝ) 1 ×ˢ Icc 0 t0) := by
  have G : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Icc (0:ℝ) 1 ×ˢ Icc 0 t0) :=
    C.cont.comp continuousOn_fst fun p hp => hp.1
  exact continuousOn_const.mul ((continuousOn_const.add ((continuousOn_snd.mul G).div_const _)).pow 2)

lemma Xc : ContinuousOn (fun p : ℝ × ℝ => PLAN.X g p.1 p.2) (Icc (0:ℝ) 1 ×ˢ Icc 0 t0) := by
  have G : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Icc (0:ℝ) 1 ×ˢ Icc 0 t0) :=
    C.cont.comp continuousOn_fst fun p hp => hp.1
  unfold PLAN.X
  exact continuousOn_fst.mul ((continuousOn_const.add ((continuousOn_snd.mul G).div_const _)).pow 2)

omit C B in
/-- a positive function on a compact set stays away from 0 -/
lemma away {K : Set (ℝ × ℝ)} (Kc : IsCompact K) {h : ℝ × ℝ → ℝ} (hc : ContinuousOn h K) (pos : ∀ p ∈ K, 0 < h p) :
    ∃ η > 0, ∀ p ∈ K, η < h p := by
  rcases K.eq_empty_or_nonempty with e | ne
  · exact ⟨1, one_pos, fun p hp => by rw [e] at hp; exact absurd hp (Set.notMem_empty _)⟩
  obtain ⟨p, hp, m⟩ := Kc.exists_isMinOn ne hc
  refine ⟨h p/2, half_pos (pos p hp), fun q hq => ?_⟩
  have h1 : h p ≤ h q := m hq
  have h2 := pos p hp
  linarith

/-- case A: above theta to the whole left -/
lemma near_high (β0 : 0 ≤ β) {θ : ℝ} (hF : ∀ y ∈ PLAN.Fib g t0 x0, θ < β * (1 + t0 * g y/2)^2) :
    ∃ η > 0, ∀ y ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 t0, t0 - η ≤ s → PLAN.X g y s ≤ x0 + η →
      θ ≤ β * (1 + s * g y/2)^2 := by
  have tp := B.t_pos
  have x01 := B.x_lt C.toC2
  set R := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) t0 with hR
  set K := R ∩ (fun p : ℝ × ℝ => β * (1 + p.2 * g p.1/2)^2) ⁻¹' Iic θ with hK
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((kc C B).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Iic) inter_subset_left
  have hc : ContinuousOn (fun p : ℝ × ℝ => max (PLAN.X g p.1 p.2 - x0) (t0 - p.2)) K :=
    (((Xc C B).mono inter_subset_left).sub continuousOn_const).sup (continuousOn_const.sub continuousOn_snd)
  obtain ⟨η, η0, h⟩ := away Kc hc fun p hp => by
    by_contra c
    push Not at c
    obtain ⟨c1, c2⟩ := max_le_iff.1 c
    obtain ⟨⟨y01, s01⟩, kp⟩ := hp
    have se : p.2 = t0 := le_antisymm s01.2 (by linarith)
    rw [se] at c1
    have kp' : β * (1 + t0 * g p.1/2)^2 ≤ θ := by rw [← se]; exact kp
    -- a label of the fibre to the right of p.1
    have cont : ContinuousOn (fun w => PLAN.X g w t0) (Icc p.1 1) := by
      unfold PLAN.X
      exact continuousOn_id.mul ((continuousOn_const.add ((continuousOn_const.mul
        (C.cont.mono (Icc_subset_Icc_left y01.1))).div_const _)).pow 2)
    have one := PLAN.X_one C.toC2.toC1 tp.le
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc y01.2 cont
      (show x0 ∈ Icc (PLAN.X g p.1 t0) (PLAN.X g 1 t0) from ⟨by linarith, by linarith⟩)
    have wI : w ∈ Icc (0:ℝ) 1 := ⟨y01.1.trans hw.1, hw.2⟩
    have hi := hF w ⟨wI, e⟩
    have gg : g w ≤ g p.1 := C.anti y01 wI hw.1
    have q0 : 0 ≤ 1 + t0 * g w/2 := by
      have := mul_nonneg tp.le (PLAN.g_pos C.toC2.toC1 wI).le; linarith
    have q1 : (1 + t0 * g w/2)^2 ≤ (1 + t0 * g p.1/2)^2 := by
      have := mul_le_mul_of_nonneg_left gg tp.le
      exact pow_le_pow_left₀ q0 (by linarith) 2
    have := mul_le_mul_of_nonneg_left q1 β0
    linarith
  refine ⟨η, η0, fun y hy s hs s1 X1 => ?_⟩
  by_contra c
  push Not at c
  have := h (y, s) ⟨⟨hy, hs⟩, c.le⟩
  exact absurd this (not_lt.2 (max_le (by linarith) (by linarith)))

/-- case B: below theta near (t0,x0) -/
lemma near_low {θ : ℝ} (hF : ∀ y ∈ PLAN.Fib g t0 x0, β * (1 + t0 * g y/2)^2 < θ) :
    ∃ η > 0, ∀ y ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 t0, t0 - η ≤ s → x0 - η ≤ PLAN.X g y s → PLAN.X g y s ≤ x0 + η →
      β * (1 + s * g y/2)^2 ≤ θ := by
  set R := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) t0 with hR
  set K := R ∩ (fun p : ℝ × ℝ => β * (1 + p.2 * g p.1/2)^2) ⁻¹' Ici θ with hK
  have Kc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((kc C B).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici) inter_subset_left
  have hc : ContinuousOn (fun p : ℝ × ℝ => max |PLAN.X g p.1 p.2 - x0| (t0 - p.2)) K :=
    (((Xc C B).mono inter_subset_left).sub continuousOn_const).abs.sup (continuousOn_const.sub continuousOn_snd)
  obtain ⟨η, η0, h⟩ := away Kc hc fun p hp => by
    by_contra c
    push Not at c
    obtain ⟨c1, c2⟩ := max_le_iff.1 c
    obtain ⟨⟨y01, s01⟩, kp⟩ := hp
    have se : p.2 = t0 := le_antisymm s01.2 (by linarith)
    have e : PLAN.X g p.1 t0 = x0 := by
      have h := abs_nonpos_iff.1 c1
      rw [se] at h; linarith
    have := hF p.1 ⟨y01, e⟩
    have kp' : θ ≤ β * (1 + t0 * g p.1/2)^2 := by rw [← se]; exact kp
    linarith
  refine ⟨η, η0, fun y hy s hs s1 X0 X1 => ?_⟩
  by_contra c
  push Not at c
  have := h (y, s) ⟨⟨hy, hs⟩, c.le⟩
  exact absurd this (not_lt.2 (max_le (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)))

/-- beta not in E_g: one strict sign on the whole fibre, with a margin -/
lemma sides (β0 : 0 < β) (β2 : β < 1/2) (NE : NotExc β g g1 g2) :
    (∃ θ, 1/2 < θ ∧ θ ≤ 1 ∧ ∀ y ∈ PLAN.Fib g t0 x0, θ < β * (1 + t0 * g y/2)^2) ∨
    (∃ θ, 0 ≤ θ ∧ θ < 1/2 ∧ ∀ y ∈ PLAN.Fib g t0 x0, β * (1 + t0 * g y/2)^2 < θ) := by
  have tp := B.t_pos
  obtain ⟨Fc, hF⟩ := PLAN.lemmaF C.toC2 B
  set k : ℝ → ℝ := fun y => β * (1 + t0 * g y/2)^2 with hk
  have kc' : ContinuousOn k (PLAN.Fib g t0 x0) :=
    continuousOn_const.mul ((continuousOn_const.add ((continuousOn_const.mul
      (C.cont.mono fun y (hy : y ∈ PLAN.Fib g t0 x0) => hy.1)).div_const _)).pow 2)
  have ne : ∀ y ∈ PLAN.Fib g t0 x0, k y ≠ 1/2 := by
    intro y hy e
    obtain ⟨yo, l, l1, q⟩ := hF y hy
    have lp : 0 < PLAN.lam g g1 y := by rw [l]; exact one_div_pos.2 tp
    refine NE y yo lp l1 (by rw [q]; exact B.x_lt C.toC2) ?_
    have m : g y / (2 * PLAN.lam g g1 y) = t0 * g y/2 := by rw [l]; field_simp
    rw [m]
    have q0 : 0 < 1 + t0 * g y/2 := by
      have := mul_nonneg tp.le (PLAN.g_pos C.toC2.toC1 hy.1).le; linarith
    have e' : β * (1 + t0 * g y/2)^2 = 1/2 := e
    rw [eq_div_iff (by positivity)]
    linear_combination 2 * e'
  have Fne : (PLAN.Fib g t0 x0).Nonempty := ⟨y0, B.mem⟩
  -- connectedness
  have pc : IsPreconnected (PLAN.Fib g t0 x0) := by
    refine (convex_iff_ordConnected.2 ⟨fun a ha b hb y hy => ?_⟩).isPreconnected
    exact PLAN.fib_between C.toC2 B ha hb hy.1 hy.2
  have side : (∀ y ∈ PLAN.Fib g t0 x0, 1/2 < k y) ∨ (∀ y ∈ PLAN.Fib g t0 x0, k y < 1/2) := by
    by_contra c
    rw [not_or] at c
    obtain ⟨c1, c2⟩ := c
    push Not at c1 c2
    obtain ⟨a, ha, a1⟩ := c1
    obtain ⟨b, hb, b1⟩ := c2
    obtain ⟨w, hw, e⟩ := pc.intermediate_value ha hb kc' ⟨a1, b1⟩
    exact ne w hw e
  rcases side with h | h
  · obtain ⟨p, hp, m⟩ := Fc.exists_isMinOn Fne kc'
    have hp' := h p hp
    refine Or.inl ⟨min 1 ((1/2 + k p)/2), lt_min (by norm_num) (by linarith), min_le_left _ _, fun y hy => ?_⟩
    have l : k p ≤ k y := m hy
    exact (min_le_right _ _).trans_lt (by change (1/2 + k p)/2 < k y; linarith)
  · obtain ⟨p, hp, m⟩ := Fc.exists_isMaxOn Fne kc'
    have hp' := h p hp
    have k0 : 0 ≤ k p := mul_nonneg β0.le (sq_nonneg _)
    refine Or.inr ⟨(1/2 + k p)/2, by linarith, by linarith, fun y hy => ?_⟩
    have l : k y ≤ k p := m hy
    change k y < (1/2 + k p)/2
    linarith

end births

/-! ## Lemma 12 (ii) at time s, and the window bound (8) -/

/-- M (a_i - theta e_i)(s) is small from above where beta q^2 <= theta -/
lemma pos_init (d : FIN.Data g g1) (β0 : 0 ≤ β) {s x1 θ : ℝ} (s0 : 0 ≤ s) (x10 : 0 ≤ x1) (x11 : x1 ≤ 1)
    (R : L12.Region g g1 s x1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) {e : ℝ} (e0 : 0 < e) :
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, FIN.Sys β s g M V W → ∀ i, 1 ≤ i → i < M → (i:ℝ)/M ≤ x1 →
      β * (1 + s * L12.G g s ((i:ℝ)/M)/2)^2 ≤ θ → (M:ℝ) * (FIN.av V i s - θ * FIN.ev V W i s) ≤ e := by
  filter_upwards [HALF.lemma12ii_holds d β0 s x1 s0 x10 x11 R (e/3) (by linarith), eventually_gt_atTop 0]
    with M hM M0 V W sys i i1 iM xx k
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  obtain ⟨A, B⟩ := hM V W sys s ⟨s0, le_rfl⟩
  set x := (i:ℝ)/M with hx
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have a1 := abs_le.1 (A i iM xx)
  have b1 := abs_le.1 (B i i1 iM.le xx)
  rw [← hx] at a1 b1
  have gn := HALF.Gx_nonpos d s0 x11 R x0 xx
  have qp : 0 < 1 + s * L12.G g s x/2 := by
    unfold L12.G
    exact L12.D_pos d s0 (L12.Y_spec d s0 x0 (xx.trans x11)).1
  set q := 1 + s * L12.G g s x/2 with hq
  set γ := L12.Gx g g1 s x with hγ
  have eV : L12.Vx β g g1 s x = -β * γ := rfl
  have eW : L12.Wx β g g1 s x = -β * γ + γ / q^2 := rfl
  rw [eV] at a1
  rw [eW] at b1
  have ee : FIN.ev V W i s = (W (i-1) s - W i s) + (V (i+1) s - V i s) := by
    unfold FIN.ev FIN.rv
    rw [Nat.sub_add_cancel i1]; ring
  have ea : FIN.av V i s = V (i+1) s - V i s := rfl
  have main : -γ * (β - θ/q^2) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.2 ((le_div_iff₀ (pow_pos qp 2)).2 k))
  rw [ee, ea]
  set a := V (i+1) s - V i s with haa
  set w := W (i-1) s - W i s with hww
  have h1 : θ * (-(-β * γ + γ / q^2) + (-β * γ) - 2*(e/3)) ≤ θ * ((M:ℝ) * w + M * a) :=
    mul_le_mul_of_nonneg_left (by linarith [a1.1, b1.1]) θ0
  have h2 : θ * (2*(e/3)) ≤ 2*(e/3) := mul_le_of_le_one_left (by linarith) θ1
  have h3 : -γ * (β - θ/q^2) = -β * γ + θ * (γ / q^2) := by ring
  have h4 : θ * (-(-β * γ + γ / q^2) + (-β * γ) - 2*(e/3)) = -(θ * (γ / q^2)) - θ * (2*(e/3)) := by ring
  have h5 : (M:ℝ) * (a - θ * (w + a)) = M * a - θ * (M * w + M * a) := by ring
  rw [h5]
  linarith [a1.2]

/-- **the bound (8)**: the sum of (a - theta e)^+ over the sites in [x1l, x1] is O(tau), t in [s, t0 + 2 tau] -/
lemma window_bound (d : FIN.Data g g1) (β0 : 0 ≤ β) (β1 : β ≤ 1) {t0 τ x0 x1 θ : ℝ} (τ0 : 0 < τ) (sτ : τ ≤ t0)
    (uS : t0 + 2*τ ≤ S) (x10 : 0 ≤ x1) (x11 : x1 ≤ 1) (R : L12.Region g g1 (t0 - τ) x1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (xa0 : 0 ≤ x0 - (7 * g 0 + 2)*τ)
    (κ : ∀ x, x0 - (7 * g 0 + 2)*τ ≤ x → x ≤ x1 → β * (1 + (t0-τ) * L12.G g (t0-τ) x/2)^2 ≤ θ) :
    ∀ᶠ M : ℕ in atTop, ∀ V W : ℕ → ℝ → ℝ, FIN.Sys β S g M V W → ∀ t ∈ Icc (t0 - τ) (t0 + 2*τ), ∀ I < M,
      (I:ℝ)/M ≤ x1 → ∀ J : Finset ℕ, (∀ i ∈ J, 1 ≤ i ∧ i ≤ I ∧ x0 - (g 0 + 1)*τ ≤ (i:ℝ)/M) →
        ∑ i ∈ J, max (FIN.av V i t - θ * FIN.ev V W i t) 0 ≤ (6 * g 0 * (β * g 0) + 1) * τ := by
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  set v := g 0 with hv
  set s := t0 - τ with hs
  set u := t0 + 2*τ with hu
  set xa := x0 - (7 * v + 2)*τ with hxa
  have s0 : 0 ≤ s := by linarith
  have su : s ≤ u := by linarith
  have us : u - s = 3*τ := by rw [hs, hu]; ring
  have βv : 0 ≤ β * v := mul_nonneg β0 g0.le
  set C0 := 2 * v * (β * v) with hC0
  have C00 : 0 ≤ C0 := by positivity
  set k : ℕ → ℝ := fun M => 16 * v / ((M:ℝ) * τ^2) with hk
  have kl : Tendsto k atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (16 * v / τ^2)
    rw [mul_zero] at h
    refine h.congr fun M => ?_
    simp only [hk]
    rw [mul_one_div, div_div, mul_comm (τ^2)]
  set e := τ/12 with he
  have e0 : 0 < e := by positivity
  -- the last factor tends to (C0 3 tau + e)
  have lim : Tendsto (fun M => (1 + k M * (3*τ)) * (e + k M * (3*τ) * (β * v) + C0 * (3*τ))) atTop
      (𝓝 ((1 + 0 * (3*τ)) * (e + 0 * (3*τ) * (β * v) + C0 * (3*τ)))) :=
    ((kl.mul_const _).const_add 1).mul (((( kl.mul_const _).mul_const _).const_add e).add_const _)
  have lt : (1 + 0 * (3*τ)) * (e + 0 * (3*τ) * (β * v) + C0 * (3*τ)) < (6 * v * (β * v) + 1) * τ := by
    have h : (6 * v * (β * v) + 1) * τ = C0 * (3*τ) + τ := by rw [hC0]; ring
    rw [h, he]; linarith
  filter_upwards [pos_init d β0 s0 x10 x11 R θ0 θ1 e0, eventually_gt_atTop 0, lim.eventually_le_const lt]
    with M hM M0 hlim V W sys t ht I IM Ix J hJ
  have Mr : (0:ℝ) < M := by exact_mod_cast M0
  have k0 : 0 ≤ k M := by simp only [hk]; positivity
  set N := 1 + k M * (3*τ) with hN
  have N0 : 0 < N := by have := mul_nonneg k0 (show 0 ≤ 3*τ by linarith); linarith
  set z : ℕ → ℝ → ℝ := fun i t => ((i:ℝ)/M - xa - 2*v*(t - s))/τ with hz
  set w : ℕ → ℝ → ℝ := fun i t => (om (z i t) + k M * (u - t))/N with hw
  set wd : ℕ → ℝ → ℝ := fun i t => (om' (z i t) * (-(2*v)/τ) - k M)/N with hwd
  set f : ℕ → ℝ → ℝ := fun i t => FIN.av V i t - θ * FIN.ev V W i t with hf
  have sub : Icc s u ⊆ Icc 0 S := Icc_subset_Icc s0 uS
  have Ile : ∀ i, i ≤ I → i < M := fun i h => lt_of_le_of_lt h IM
  have zd : ∀ i t, HasDerivAt (z i) (-(2*v)/τ) t := fun i t => by
    have h := ((((hasDerivAt_id t).sub_const s).const_mul (2*v)).const_sub ((i:ℝ)/M - xa)).div_const τ
    refine h.congr_deriv ?_
    ring
  have wder : ∀ i t, HasDerivAt (w i) (wd i t) t := fun i t => by
    have h := (((om_der (z i t)).comp t (zd i t)).add (((hasDerivAt_id t).const_sub u).const_mul (k M))).div_const N
    refine h.congr_deriv ?_
    simp only [hwd]; ring
  have wr : ∀ i, ∀ t ∈ Icc s u, 0 ≤ w i t ∧ w i t ≤ 1 := by
    intro i t ht
    have o := om_range (z i t)
    have h1 : 0 ≤ k M * (u - t) := mul_nonneg k0 (by linarith [ht.2])
    have h2 : k M * (u - t) ≤ k M * (3*τ) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) k0
    exact ⟨div_nonneg (by linarith [o.1]) N0.le, (div_le_one N0).2 (by rw [hN]; linarith [o.2])⟩
  have sum_a : ∀ t ∈ Icc s u, ∀ J' : Finset ℕ, (∀ i ∈ J', i < M) → ∑ i ∈ J', FIN.av V i t ≤ β * v := by
    intro t ht J' hJ'
    have nn : ∀ i ∈ Finset.range M, 0 ≤ FIN.av V i t := fun i hi =>
      FIN.a_nonneg d β0 sys (Finset.mem_range.1 hi) (sub ht)
    refine (sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.2 (hJ' i hi)) fun i hi _ => nn i hi).trans ?_
    have eq : ∑ i ∈ Finset.range M, FIN.av V i t = V M t - V 0 t := Finset.sum_range_sub (fun i => V i t) M
    have b := FIN.V_bounds d β0 sys le_rfl (sub ht)
    rw [eq]
    linarith [(b.2 M le_rfl).2, (b.2 0 (Nat.zero_le _)).1]
  have tr := HALF.transport_pos (s := s) (u := u) (B := v) (C := C0) (I := I) (FIN.pp V W) (FIN.pbar V W)
    f (FIN.Sv θ V W) w wd g0.le
    (fun i hi t ht => by
      have p := FIN.p_range d β0 sys (Ile i hi).le (sub ht)
      exact ⟨p.1.le, p.2.1⟩)
    (fun i i1 hi t ht => by
      have p := FIN.p_range d β0 sys (Ile i hi).le (sub ht)
      have q := FIN.p_range d β0 sys (show i-1 ≤ M by have := Ile i hi; omega) (sub ht)
      unfold FIN.pbar
      exact ⟨by linarith [p.1, q.1], by linarith [p.2.1, q.2.1]⟩)
    (fun i i1 hi t ht => (FIN.lemma2 sys θ i1 (Ile i hi) (sub ht)).mono sub)
    (fun i _ _ t _ => (wder i t).hasDerivWithinAt)
    (fun i _ _ t ht => wr i t ht)
    (fun i i1 iI t ht => by
      have iM : i < M := Ile i iI.le
      have p := FIN.p_range d β0 sys iM.le (sub ht)
      have zs : z (i+1) t = z i t + 1/((M:ℝ)*τ) := by
        simp only [hz]; push_cast; field_simp; ring
      set h := 1/((M:ℝ)*τ) with hh
      have h0 : 0 < h := by positivity
      have st := om_step (z i t) h0
      have mo : om (z i t) ≤ om (z (i+1) t) := om_mono (by rw [zs]; linarith)
      have ip : (i:ℝ) * FIN.pp V W i t ≤ M * v :=
        mul_le_mul (by exact_mod_cast iM.le) p.2.1 p.1.le Mr.le
      have key : (i:ℝ) * FIN.pp V W i t * (om (z (i+1) t) - om (z i t))
          ≤ om' (z i t) * (v/τ) + k M := by
        have h1 := mul_le_mul ip (le_refl (om (z (i+1) t) - om (z i t))) (sub_nonneg.2 mo)
          (mul_nonneg Mr.le g0.le)
        have h2 : om (z (i+1) t) - om (z i t) ≤ h * om' (z i t) + 16 * h^2 := by rw [zs]; exact st
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg Mr.le g0.le)
        have e1 : (M:ℝ) * v * (h * om' (z i t) + 16 * h^2) = om' (z i t) * (v/τ) + k M := by
          simp only [hh, hk]; field_simp
        linarith
      have e2 : wd i t + (i:ℝ) * FIN.pp V W i t * (w (i+1) t - w i t)
          = (om' (z i t) * (-(2*v)/τ) - k M + (i:ℝ) * FIN.pp V W i t * (om (z (i+1) t) - om (z i t))) / N := by
        simp only [hwd, hw]; ring
      rw [e2]
      refine div_nonpos_of_nonpos_of_nonneg ?_ N0.le
      have h4 : 0 ≤ om' (z i t) * (v/τ) := mul_nonneg (om'_nonneg _) (div_nonneg g0.le τ0.le)
      have e3 : om' (z i t) * (-(2*v)/τ) = -2 * (om' (z i t) * (v/τ)) := by ring
      linarith)
    (fun _ t _ => by
      refine div_nonpos_of_nonpos_of_nonneg ?_ N0.le
      have h4 : om' (z I t) * (-(2*v)/τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (om'_nonneg _) (div_nonpos_of_nonpos_of_nonneg (by linarith) τ0.le)
      linarith)
    (fun t ht => by
      have one : ∀ i ∈ Finset.Icc 1 I, w i t * max (FIN.Sv θ V W i t) 0
          ≤ v * (FIN.av V (i-1) t + FIN.av V i t) := by
        intro i hi
        have h := Finset.mem_Icc.1 hi
        have sb := FIN.S_bounds d β0 sys θ0 θ1 h.1 (Ile i h.2) (sub ht)
        rw [max_eq_left sb.1]
        exact (mul_le_of_le_one_left sb.1 (wr i t ht).2).trans sb.2
      refine (sum_le_sum one).trans ?_
      rw [← mul_sum, sum_add_distrib]
      have h1 : ∑ i ∈ Finset.Icc 1 I, FIN.av V (i-1) t = ∑ j ∈ Finset.range I, FIN.av V j t := by
        rw [show Finset.Icc 1 I = Finset.Ico 1 (I+1) from (Finset.Ico_add_one_right_eq_Icc 1 I).symm,
          Finset.sum_Ico_eq_sum_range]
        refine sum_congr (by rw [Nat.add_sub_cancel]) fun j _ => by rw [Nat.add_sub_cancel_left]
      have h2 := sum_a t ht (Finset.range I) fun i hi => lt_trans (Finset.mem_range.1 hi) IM
      have h3 := sum_a t ht (Finset.Icc 1 I) fun i hi => Ile i (Finset.mem_Icc.1 hi).2
      rw [h1, hC0]
      have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) g0.le
      linarith)
    ht
  -- at time s
  have at_s : ∑ i ∈ Finset.Icc 1 I, w i s * max (f i s) 0 ≤ e + k M * (3*τ) * (β * v) := by
    have sI : s ∈ Icc s u := ⟨le_rfl, su⟩
    have one : ∀ i ∈ Finset.Icc 1 I, w i s * max (f i s) 0 ≤ e/M + k M * (3*τ) * FIN.av V i s := by
      intro i hi
      have h := Finset.mem_Icc.1 hi
      have iM := Ile i h.2
      have an := FIN.a_nonneg d β0 sys iM (sub sI)
      have en := FIN.lemma4_e_nonneg d β0 β1 sys h.1 iM (sub sI)
      have fa : max (f i s) 0 ≤ FIN.av V i s := max_le (by
        have := mul_nonneg θ0 en; simp only [hf]; linarith) an
      have f0 : 0 ≤ max (f i s) 0 := le_max_right _ _
      have kk : 0 ≤ k M * (3*τ) := mul_nonneg k0 (by linarith)
      have o := om_range (z i s)
      have w1 : w i s ≤ om (z i s) + k M * (3*τ) := by
        simp only [hw, us]
        exact div_le_self (add_nonneg o.1 kk) (by rw [hN]; linarith)
      have main : om (z i s) * max (f i s) 0 ≤ e/M := by
        rcases le_or_gt ((i:ℝ)/M) xa with c | c
        · have : z i s ≤ 0 := by
            simp only [hz, sub_self, mul_zero, sub_zero]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) τ0.le
          rw [om_le0 this, zero_mul]; positivity
        have xi : (i:ℝ)/M ≤ x1 := (div_le_div_of_nonneg_right (by exact_mod_cast h.2) Mr.le).trans Ix
        have m := hM V W (HALF.sys_mono (le_trans su uS) sys) i h.1 iM xi (κ _ c.le xi)
        have fle : max (f i s) 0 ≤ e/M := max_le (by
          rw [le_div_iff₀ Mr, mul_comm]; exact m) (by positivity)
        exact (mul_le_of_le_one_left f0 o.2).trans fle
      have := mul_le_mul_of_nonneg_right w1 f0
      have h2 := mul_le_mul_of_nonneg_left fa kk
      rw [add_mul] at this
      linarith
    refine (sum_le_sum one).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left
      (sum_a s sI _ fun i hi => Ile i (Finset.mem_Icc.1 hi).2) (mul_nonneg k0 (by linarith)))
    rw [← mul_div_assoc, div_le_iff₀ Mr, mul_comm e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast IM.le) e0.le
  -- at time t
  have lo : ∑ i ∈ J, max (f i t) 0 ≤ N * ∑ i ∈ Finset.Icc 1 I, w i t * max (f i t) 0 := by
    rw [mul_sum]
    have inc : J ⊆ Finset.Icc 1 I := fun i hi => Finset.mem_Icc.2 ⟨(hJ i hi).1, (hJ i hi).2.1⟩
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg inc fun i _ _ =>
      mul_nonneg N0.le (mul_nonneg (wr i t ht).1 (le_max_right _ _)))
    have z1 : 1 ≤ z i t := by
      have := (hJ i hi).2.2
      simp only [hz]
      rw [one_le_div τ0]
      have h1 : 2*v*(t - s) ≤ 2*v*(3*τ) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
      have e1 : (g 0 + 1)*τ = v*τ + τ := by rw [hv]; ring
      rw [hxa]
      nlinarith
    have e1 : N * (w i t * max (f i t) 0) = (om (z i t) + k M * (u - t)) * max (f i t) 0 := by
      simp only [hw]; field_simp
    rw [e1, om_ge1 z1]
    exact le_mul_of_one_le_left (le_max_right _ _)
      (le_add_of_nonneg_right (mul_nonneg k0 (by linarith [ht.2])))
  have step : ∑ i ∈ Finset.Icc 1 I, w i t * max (f i t) 0 ≤ e + k M * (3*τ) * (β * v) + C0 * (3*τ) := by
    have h := mul_le_mul_of_nonneg_left (show t - s ≤ 3*τ by linarith [ht.2]) C00
    linarith
  exact lo.trans ((mul_le_mul_of_nonneg_left step N0.le).trans hlim)

/-! ## the data of the limit -/

noncomputable def rr (S : ℝ) (M : ℕ → ℕ) (V W : ℕ → ℕ → ℝ → ℝ) (n i : ℕ) : ℝ → ℝ :=
  if i < M n then FIN.ext S (FIN.rv (V n) (W n) i) else fun _ => 0
noncomputable def aa (S : ℝ) (M : ℕ → ℕ) (V : ℕ → ℕ → ℝ → ℝ) (n i : ℕ) : ℝ → ℝ :=
  if i < M n then FIN.ext S (FIN.av (V n) i) else fun _ => 0

/-- convergence on (t0,T2) x (0,1) gives SHARP3's data on every smaller window -/
lemma data_of (d : FIN.Data g g1) (β0 : 0 ≤ β) {M : ℕ → ℕ} {V W : ℕ → ℕ → ℝ → ℝ}
    (sys : ∀ n, FIN.Sys β S g (M n) (V n) (W n)) (M0 : ∀ n, 0 < M n) (Mlim : Tendsto M atTop atTop)
    {t0 T2 t1 t2 lo hi : ℝ} (a0 : 0 < t0) (h1 : t0 ≤ t1) (t12 : t1 < t2) (h2 : t2 ≤ T2) (t2S : t2 < S) (TS : T2 ≤ S)
    (conv : Tendsto (fun n => ∫ t in t0..T2, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0)) :
    SHARP.Data t1 t2 lo hi (g 0 + β * g 0) M (rr S M V W) (aa S M V) (PLAN.zval g) := by
  have C := JOIN.cost_of d
  have g0 : 0 < g 0 := d.pos 0 ⟨le_rfl, zero_le_one⟩
  have βg : 0 ≤ β * g 0 := mul_nonneg β0 g0.le
  have t02 : t0 < T2 := by linarith
  have S0 : 0 ≤ S := by linarith
  set K : ℝ := g 0 + β * g 0 with hK
  have K0 : 0 ≤ K := by rw [hK]; linarith
  set r := rr S M V W with hr
  set a := aa S M V with ha
  have inS : ∀ t ∈ Icc t1 t2, t ∈ Icc 0 S := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have rv_eq : ∀ n i, i < M n → ∀ t ∈ Icc 0 S, r n i t = FIN.rv (V n) (W n) i t := fun n i hi t ht => by
    simp only [hr, rr, if_pos hi]; exact FIN.ext_eq _ ht
  have av_eq : ∀ n i, i < M n → ∀ t ∈ Icc 0 S, a n i t = FIN.av (V n) i t := fun n i hi t ht => by
    simp only [ha, aa, if_pos hi]; exact FIN.ext_eq _ ht
  have Wc : ∀ n i, i ≤ M n → ContinuousOn (W n i) (Icc 0 S) := fun n i hi t ht =>
    ((sys n).Weq i hi t ht).continuousWithinAt
  have pr : ∀ n i, i ≤ M n → ∀ t ∈ Icc 0 S, 0 < FIN.pp (V n) (W n) i t ∧ FIN.pp (V n) (W n) i t ≤ g 0 := by
    intro n i hi t ht
    have h := FIN.p_bounds d β0 (sys n) le_rfl hi ht
    exact ⟨h.2.2, h.2.1.trans (FIN.Zt_le g0 ht.1)⟩
  have ar : ∀ n i, i < M n → ∀ t ∈ Icc 0 S, 0 ≤ FIN.av (V n) i t ∧ FIN.av (V n) i t ≤ β * g 0 :=
    fun n i hi t ht => ⟨FIN.a_nonneg d β0 (sys n) hi ht, FIN.a_le d β0 (sys n) hi ht⟩
  have F : ∀ n, SHARP.Fin2 t1 t2 K (M n) (r n) (a n) := by
    intro n
    refine ⟨M0 n, fun i => ?_, fun i => ?_, fun i i1 iM t ht => ?_, fun i iM t ht => ?_, fun i iM t ht => ?_,
      fun t ht => ?_⟩
    · by_cases hi : i < M n
      · simp only [hr, rr, if_pos hi]
        exact FIN.ext_cont S0 ((Wc n i hi.le).sub (FIN.V_cont (sys n) (i := i+1) hi))
      · simp only [hr, rr, if_neg hi]; exact continuous_const
    · by_cases hi : i < M n
      · simp only [ha, aa, if_pos hi]
        exact FIN.ext_cont S0 ((FIN.V_cont (sys n) (i := i+1) hi).sub (FIN.V_cont (sys n) (i := i) hi.le))
      · simp only [ha, aa, if_neg hi]; exact continuous_const
    · have tS : 0 < t ∧ t < S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have i1M : i - 1 < M n := by omega
      have der := (FIN.eq2 (sys n) iM (inS t ht)).hasDerivAt (Icc_mem_nhds tS.1 tS.2)
      have ev : r n i =ᶠ[𝓝 t] FIN.rv (V n) (W n) i := by
        filter_upwards [Ioo_mem_nhds tS.1 tS.2] with u hu
        exact rv_eq n i iM u (Ioo_subset_Icc_self hu)
      refine (der.congr_of_eventuallyEq ev).congr_deriv ?_
      rw [rv_eq n i iM t (inS t ht), rv_eq n (i-1) i1M t (inS t ht), av_eq n i iM t (inS t ht)]
      unfold FIN.cv FIN.ev
      ring
    · rw [rv_eq n i iM t (inS t ht)]
      have p := pr n i iM.le t (inS t ht)
      have q := ar n i iM t (inS t ht)
      have e : FIN.rv (V n) (W n) i t = FIN.pp (V n) (W n) i t - FIN.av (V n) i t := by
        unfold FIN.rv FIN.pp FIN.av; ring
      rw [e, hK]
      exact abs_le.2 ⟨by linarith [p.1, q.2], by linarith [p.2, q.1]⟩
    · rw [av_eq n i iM t (inS t ht)]
      have q := ar n i iM t (inS t ht)
      exact ⟨q.1, by rw [hK]; linarith [q.2]⟩
    · rw [sum_congr rfl fun i hi => av_eq n i (Finset.mem_range.1 hi) t (inS t ht)]
      have e : ∑ i ∈ Finset.range (M n), FIN.av (V n) i t = V n (M n) t - V n 0 t :=
        Finset.sum_range_sub (fun i => V n i t) (M n)
      have b := FIN.V_bounds d β0 (sys n) le_rfl (inS t ht)
      rw [e, hK]
      linarith [(b.2 (M n) le_rfl).2, (b.2 0 (Nat.zero_le _)).1]
  -- the convergence, in the form of SHARP3
  set f : ℕ → ℕ → ℝ → ℝ := fun n i => if i ≤ M n then FIN.ext S (FIN.pp (V n) (W n) i) else fun _ => 0 with hf
  set E : ℕ → ℝ × ℝ → ℝ := fun n q => |f n (min ⌊q.2 * (M n)⌋₊ (M n)) q.1 - PLAN.zval g q.1 q.2| with hE
  have fc : ∀ n i, Continuous (f n i) := by
    intro n i
    by_cases hi : i ≤ M n
    · simp only [hf, if_pos hi]
      exact FIN.ext_cont S0 (FIN.p_cont (sys n) hi)
    · simp only [hf, if_neg hi]; exact continuous_const
  have fe : ∀ n i, i ≤ M n → ∀ t ∈ Icc 0 S, f n i t = FIN.pp (V n) (W n) i t := fun n i hi t ht => by
    simp only [hf, if_pos hi]; exact FIN.ext_eq _ ht
  have zm : Measurable fun q : ℝ × ℝ => PLAN.zval g q.1 q.2 := PLAN.zval_meas C
  have Em : ∀ n, Measurable (E n) := by
    intro n
    have h : Measurable (fun p : ℝ × ℕ => f n p.2 p.1) :=
      measurable_from_prod_countable_left fun i => (fc n i).measurable
    have j : Measurable fun q : ℝ × ℝ => min ⌊q.2 * (M n)⌋₊ (M n) :=
      (Nat.measurable_floor.comp (measurable_snd.mul_const _)).min measurable_const
    exact ((h.comp (measurable_fst.prodMk j)).sub zm).norm
  have Ei : ∀ n, Integrable (E n) (SHARP.mu t0 T2) := by
    intro n
    refine SHARP.mu_int (C := g 0 + g 0) (Em n) fun q h1 _ => ?_
    have tS : q.1 ∈ Icc 0 S := ⟨by linarith [h1.1], h1.2.trans TS⟩
    have j : min ⌊q.2 * (M n)⌋₊ (M n) ≤ M n := min_le_right _ _
    simp only [hE, abs_abs]
    have p := pr n _ j q.1 tS
    refine (abs_sub _ _).trans (add_le_add ?_ (PLAN.zval_bd C _ _))
    rw [fe n _ j q.1 tS, abs_of_pos p.1]
    exact p.2
  have ne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by rw [ae_iff]; simp
  have floor_lt : ∀ (n : ℕ) (x : ℝ), 0 < x → x < 1 → ⌊x * (M n)⌋₊ < M n := by
    intro n x x0' x1
    have Mr : (0:ℝ) < M n := by exact_mod_cast M0 n
    rw [Nat.floor_lt (mul_nonneg x0'.le Mr.le)]
    have := mul_lt_mul_of_pos_right x1 Mr
    rwa [one_mul] at this
  have iter : ∀ n, ∫ q, E n q ∂(SHARP.mu t0 T2)
      = ∫ t in t0..T2, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x| := by
    intro n
    rw [SHARP.mu_iter t02.le (Ei n)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le t02.le] at ht
    have tS : t ∈ Icc 0 S := ⟨by linarith [ht.1], ht.2.trans TS⟩
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ne1] with x x1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have lt := floor_lt n x hx.1 (lt_of_le_of_ne hx.2 x1)
    simp only [hE, JOIN.pN]
    rw [min_eq_left lt.le, fe n _ lt.le t tS]
  refine ⟨t12, K0, F, Mlim, PLAN.zval_meas C, fun t x => (PLAN.zval_bd C t x).trans (by rw [hK]; linarith), ?_⟩
  have sub : Ioc t1 t2 ×ˢ Ioc (0:ℝ) 1 ⊆ Ioc t0 T2 ×ˢ Ioc (0:ℝ) 1 :=
    Set.prod_mono (Ioc_subset_Ioc h1 h2) Subset.rfl
  have le : SHARP.mu t1 t2 ≤ SHARP.mu t0 T2 := by
    unfold SHARP.mu
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono sub le_rfl
  refine squeeze_zero (fun n => integral_nonneg fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
    (fun n => ?_) (conv.congr fun n => (iter n).symm)
  have E0 : 0 ≤ᵐ[SHARP.mu t0 T2] E n := Eventually.of_forall fun q => abs_nonneg _
  refine le_trans ?_ (integral_mono_measure le E0 (Ei n))
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun q => Set.indicator_nonneg (fun _ _ => abs_nonneg _) q)
    ((Ei n).mono_measure le) ?_
  have ne2 : ∀ᵐ q ∂(SHARP.mu t1 t2), q.2 ≠ 1 := by
    unfold SHARP.mu
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ne1)
  filter_upwards [SHARP.mu_ae t1 t2, ne2] with q hq q1
  have tS := inS q.1 hq.1
  have lt := floor_lt n q.2 hq.2.1 (lt_of_le_of_ne hq.2.2 q1)
  have idx : SHARP.idx (M n) q.2 = ⌊q.2 * (M n)⌋₊ := min_eq_left (by omega)
  unfold SHARP.on
  refine (Set.indicator_le_self' (fun _ _ => abs_nonneg _) q).trans ?_
  simp only [SHARP.hat, hE, idx]
  rw [min_eq_left lt.le, fe n _ lt.le q.1 tS, rv_eq n _ lt q.1 tS, av_eq n _ lt q.1 tS]
  refine le_of_eq (congrArg abs ?_)
  unfold FIN.rv FIN.av FIN.pp; ring

/-! ## the test function -/

/-- psi(t) chi((x - xm)/ep), psi(t) = chi((t - tm)/r) -/
noncomputable def psi (tm r t : ℝ) : ℝ := SHARP.chi ((t - tm)/r)
noncomputable def psid (tm r t : ℝ) : ℝ := SHARP.chi' ((t - tm)/r) / r
noncomputable def Ph (tm r xm ep : ℝ) (q : ℝ × ℝ) : ℝ := psi tm r q.1 * SHARP.chi ((q.2 - xm)/ep)

lemma psi_der (tm r t : ℝ) : HasDerivAt (psi tm r) (psid tm r t) t := by
  have h := ((hasDerivAt_id t).sub_const tm).div_const r
  refine ((SHARP.chi_der _).comp t h).congr_deriv ?_
  unfold psid; simp only [id_eq]; ring

lemma psi_cut {tm r : ℝ} (r0 : 0 < r) : SHARP.Cut (tm - r) (tm + r) (max 1 (4/r)) (psi tm r) (psid tm r) := by
  refine ⟨psi_der tm r, ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · exact (SHARP.chi'_cont.comp ((continuous_id.sub continuous_const).div_const _)).div_const _
  · have h := SHARP.chi_bd ((t - tm)/r)
    refine le_trans ?_ (le_max_left _ _)
    rw [psi, abs_of_nonneg h.1]; exact h.2
  · refine le_trans ?_ (le_max_right _ _)
    rw [psid, abs_div, abs_of_pos r0]
    exact div_le_div_of_nonneg_right (SHARP.chi'_bd _) r0.le
  · have e : (tm - r - tm)/r = -1 := by field_simp; ring
    rw [psi, e]; exact (SHARP.chi_out (by norm_num)).1
  · have e : (tm + r - tm)/r = 1 := by field_simp; ring
    rw [psi, e]; exact (SHARP.chi_out (by norm_num)).1

/-- outside its window the step and its derivative vanish -/
lemma psi_out {tm r t : ℝ} (r0 : 0 < r) (h : t ∉ Ioo (tm - r) (tm + r)) : psi tm r t = 0 ∧ psid tm r t = 0 := by
  have : 1 ≤ |(t - tm)/r| := by
    rw [abs_div, abs_of_pos r0, one_le_div r0]
    by_contra c
    push Not at c
    have := abs_lt.1 c
    exact h ⟨by linarith, by linarith⟩
  obtain ⟨a, b⟩ := SHARP.chi_out this
  exact ⟨a, by rw [psid, b, zero_div]⟩

lemma Ph_nonneg (tm r xm ep : ℝ) (q : ℝ × ℝ) : 0 ≤ Ph tm r xm ep q :=
  mul_nonneg (SHARP.chi_bd _).1 (SHARP.chi_bd _).1

lemma Ph_le (tm r xm ep : ℝ) (q : ℝ × ℝ) : Ph tm r xm ep q ≤ 1 :=
  mul_le_one₀ (SHARP.chi_bd _).2 (SHARP.chi_bd _).1 (SHARP.chi_bd _).2

lemma Ph_fderiv (tm r xm ep : ℝ) (q : ℝ × ℝ) :
    fderiv ℝ (Ph tm r xm ep) q (1,0) = psid tm r q.1 * SHARP.chi ((q.2 - xm)/ep) ∧
    fderiv ℝ (Ph tm r xm ep) q (0,1) = psi tm r q.1 * (SHARP.chi' ((q.2 - xm)/ep) / ep) := by
  have h1 := (psi_der tm r q.1).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
  have h2x : HasDerivAt (fun x => SHARP.chi ((x - xm)/ep)) (SHARP.chi' ((q.2 - xm)/ep) / ep) q.2 := by
    have h := ((hasDerivAt_id q.2).sub_const xm).div_const ep
    refine ((SHARP.chi_der _).comp q.2 h).congr_deriv ?_
    simp only [id_eq]; ring
  have h2 := h2x.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))
  have h : HasFDerivAt (Ph tm r xm ep) _ q := h1.mul h2
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
  constructor <;> ring

lemma Ph_lip {tm r xm ep : ℝ} (r0 : 0 < r) (e0 : 0 < ep) :
    LipschitzWith (4/r + 4/ep).toNNReal (Ph tm r xm ep) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have d1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq]; exact le_max_left _ _
  have d2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq]; exact le_max_right _ _
  set a := psi tm r p.1 with ha
  set a' := psi tm r q.1 with ha'
  set b := SHARP.chi ((p.2 - xm)/ep) with hb
  set b' := SHARP.chi ((q.2 - xm)/ep) with hb'
  have A : |a - a'| ≤ 4/r * dist p q := by
    have h := SHARP.chi_lip ((p.1 - tm)/r) ((q.1 - tm)/r)
    have e : |(p.1 - tm)/r - (q.1 - tm)/r| = |p.1 - q.1|/r := by
      rw [div_sub_div_same, abs_div, abs_of_pos r0]; congr 2; ring
    rw [e] at h
    refine h.trans ?_
    have := div_le_div_of_nonneg_right d1 r0.le
    calc 4 * (|p.1 - q.1| / r) ≤ 4 * (dist p q / r) := by linarith
      _ = 4/r * dist p q := by ring
  have B' : |b - b'| ≤ 4/ep * dist p q := by
    have h := SHARP.chi_lip ((p.2 - xm)/ep) ((q.2 - xm)/ep)
    have e : |(p.2 - xm)/ep - (q.2 - xm)/ep| = |p.2 - q.2|/ep := by
      rw [div_sub_div_same, abs_div, abs_of_pos e0]; congr 2; ring
    rw [e] at h
    refine h.trans ?_
    have := div_le_div_of_nonneg_right d2 e0.le
    calc 4 * (|p.2 - q.2| / ep) ≤ 4 * (dist p q / ep) := by linarith
      _ = 4/ep * dist p q := by ring
  have bb : |b| ≤ 1 := by
    have h := SHARP.chi_bd ((p.2 - xm)/ep)
    rw [abs_of_nonneg h.1]; exact h.2
  have aa' : |a'| ≤ 1 := by
    have h := SHARP.chi_bd ((q.1 - tm)/r)
    change |SHARP.chi ((q.1 - tm)/r)| ≤ 1
    rw [abs_of_nonneg h.1]; exact h.2
  have e : Ph tm r xm ep p - Ph tm r xm ep q = (a - a') * b + a' * (b - b') := by
    unfold Ph; rw [← ha, ← ha', ← hb, ← hb']; ring
  rw [e, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) bb).trans A
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) aa').trans B'

lemma Ph_supp {tm r xm ep : ℝ} (r0 : 0 < r) (e0 : 0 < ep) {q : ℝ × ℝ}
    (h : q.1 ∉ Ioo (tm - r) (tm + r) ∨ q.2 ∉ Ioo (xm - ep) (xm + ep)) :
    Ph tm r xm ep q = 0 ∧ fderiv ℝ (Ph tm r xm ep) q (1,0) = 0 ∧ fderiv ℝ (Ph tm r xm ep) q (0,1) = 0 := by
  obtain ⟨d1, d2⟩ := Ph_fderiv tm r xm ep q
  rw [d1, d2]
  unfold Ph
  rcases h with h | h
  · obtain ⟨a, b⟩ := psi_out r0 h
    rw [a, b]; simp
  · have : 1 ≤ |(q.2 - xm)/ep| := by
      rw [abs_div, abs_of_pos e0, one_le_div e0]
      by_contra c
      push Not at c
      have := abs_lt.1 c
      exact h ⟨by linarith, by linarith⟩
    obtain ⟨a, b⟩ := SHARP.chi_out this
    rw [a, b]; simp

/-! ## dissipation: at least c tau^(5/2), at most what lemma13 leaves -/

/-- lemma13, turned into an upper bound for the dissipation -/
lemma diss_upper {t1 t2 lo hi K B' L' : ℝ} {M : ℕ → ℕ} {r a : ℕ → ℕ → ℝ → ℝ} {z : ℝ → ℝ → ℝ}
    {Φ Φt Φx : ℝ → ℝ → ℝ} (D : SHARP.Data t1 t2 lo hi K M r a z) (T : SHARP.Test t1 t2 lo hi B' L' Φ Φt Φx)
    (planner : SHARP.wk t1 t2 Φ Φt Φx z (fun v => v) (fun v => v^2/2) (fun _ => 0) = 0)
    (Φc : ∀ x, Continuous fun t => Φ t x) {A Bc Q σ : ℝ} (B0 : 0 ≤ Bc) {qq : ℕ → ℕ → ℝ → ℝ}
    (qc : ∀ n i, i < M n → ContinuousOn (qq n i) (Icc t1 t2))
    (point : ∀ᶠ n in atTop, ∀ t ∈ Icc t1 t2, ∀ i < M n,
      Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) * (r n i t * (r n (i-1) t - r n i t)^2 / 2 + (r n (i-1) t - r n i t)^3 / 3
          - r n i t * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)) / 2)
        ≤ A * σ * (Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n))
            * ((2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t)))
          + Bc * (Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) * qq n i t))
    (small : ∀ᶠ n in atTop, ∀ t ∈ Icc t1 t2,
      ∑ i ∈ Finset.range (M n), Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) * qq n i t ≤ Q) :
    SHARP.wk t1 t2 Φ Φt Φx z (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) ≤ Bc * (Q * (t2 - t1)) := by
  have t12 := D.t12.le
  obtain ⟨L1, L2⟩ := SHARP.lemma13 D T planner
  have lim := ((L1.const_mul (A * σ)).add_const (Bc * (Q * (t2 - t1))))
  rw [mul_zero, zero_add] at lim
  refine le_of_tendsto_of_tendsto L2 lim ?_
  filter_upwards [point, small] with n hp hs
  set w : ℕ → ℝ → ℝ := fun i t => Φ t ((i:ℝ)/(M n)) * ((i:ℝ)/(M n)) with hw
  set c : ℕ → ℝ → ℝ := fun i t => (2 * a n i t - (r n (i-1) t - r n i t)) * (r n (i-1) t - r n i t) with hc
  have rc := (D.fin n).rc
  have ac := (D.fin n).ac
  have wc : ∀ i, Continuous (w i) := fun i => (Φc _).mul continuous_const
  have cc : ∀ i, Continuous (c i) := fun i =>
    ((continuous_const.mul (ac i)).sub ((rc (i-1)).sub (rc i))).mul ((rc (i-1)).sub (rc i))
  have i1 : IntervalIntegrable (fun t => ∑ i ∈ Finset.range (M n), w i t * c i t) volume t1 t2 :=
    (continuous_finsetSum _ fun i _ => (wc i).mul (cc i)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ∑ i ∈ Finset.range (M n), w i t * qq n i t) volume t1 t2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le t12]
    exact continuousOn_finsetSum _ fun i hi => (wc i).continuousOn.mul (qc n i (Finset.mem_range.1 hi))
  have i0 : IntervalIntegrable (fun t => ∑ i ∈ Finset.range (M n), w i t
      * (r n i t * (r n (i-1) t - r n i t)^2 / 2 + (r n (i-1) t - r n i t)^3 / 3 - r n i t * c i t / 2))
      volume t1 t2 := by
    refine Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ => (wc i).mul ?_) _ _
    exact ((((rc i).mul (((rc (i-1)).sub (rc i)).pow 2)).div_const _).add
      ((((rc (i-1)).sub (rc i)).pow 3).div_const _)).sub (((rc i).mul (cc i)).div_const _)
  have mono : (∫ t in t1..t2, ∑ i ∈ Finset.range (M n), w i t
      * (r n i t * (r n (i-1) t - r n i t)^2 / 2 + (r n (i-1) t - r n i t)^3 / 3 - r n i t * c i t / 2))
      ≤ ∫ t in t1..t2, (A * σ * (∑ i ∈ Finset.range (M n), w i t * c i t) + Bc * Q) := by
    refine intervalIntegral.integral_mono_on t12 i0 ((i1.const_mul _).add intervalIntegrable_const) fun t ht => ?_
    refine (sum_le_sum fun i hi => hp t ht i (Finset.mem_range.1 hi)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs t ht) B0)
  rw [intervalIntegral.integral_add (i1.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at mono
  have e : (t2 - t1) * (Bc * Q) = Bc * (Q * (t2 - t1)) := by ring
  rw [e] at mono
  exact mono

/-! ## the algebra of the two cases: e = e_i >= 0, f = a_i - theta e_i, c = (2 a_i - e_i) e_i = (2 f +- k e) e -/

/-- case A, theta > 1/2 -/
lemma alg_A {K A1 k e f q r : ℝ} (K0 : 0 ≤ K) (A10 : 0 ≤ A1) (hA : A1 = K/2 + 2*K/3 + K) (k0 : 0 < k)
    (e0 : 0 ≤ e) (eK : e ≤ 2*K) (rb : |r| ≤ K) (q0 : 0 ≤ q) (fq : -q ≤ f) :
    r * e^2 / 2 + e^3 / 3 - r * ((2*f + k*e) * e) / 2
      ≤ (A1/k + K/2) * ((2*f + k*e) * e) + (A1 * (4*K)/k + 4*K*K + A1 * 4/k^2 + K) * q := by
  set c := (2*f + k*e) * e with hc
  have low : k * e^2 - 2 * (q * e) ≤ c := by
    have h := mul_le_mul_of_nonneg_right fq e0
    have e5 : c = 2 * (f * e) + k * e^2 := by rw [hc]; ring
    linarith only [h, e5]
  have qe : q * e ≤ q * (2*K) := mul_le_mul_of_nonneg_left eK q0
  have ke : 0 ≤ k * e^2 := mul_nonneg k0.le (sq_nonneg _)
  have Kq : 0 ≤ K * q := mul_nonneg K0 q0
  have absc : |c| ≤ c + 8 * (K*q) := by
    refine abs_le.2 ⟨by linarith only [low, qe, ke, Kq], by linarith only [Kq]⟩
  have e2 : e^2 ≤ (c + 4 * (K*q))/k := by
    rw [le_div_iff₀ k0]
    have : e^2 * k = k * e^2 := by ring
    linarith only [low, qe, this]
  have second : r * e^2 / 2 + e^3 / 3 - r * c / 2 ≤ A1 * e^2 + K/2 * |c| := by
    have h1 : r * e^2 ≤ K * e^2 := mul_le_mul_of_nonneg_right ((le_abs_self r).trans rb) (sq_nonneg _)
    have h2 : e^3 ≤ 2*K * e^2 := by
      have h := mul_le_mul_of_nonneg_right eK (sq_nonneg e)
      have e3 : e^3 = e * e^2 := by ring
      linarith only [h, e3]
    have h3 : -(r * c) ≤ K * |c| := by
      have h := neg_le_abs (r * c)
      rw [abs_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right rb (abs_nonneg _))
    have Ke : 0 ≤ K * e^2 := mul_nonneg K0 (sq_nonneg _)
    have e4 : A1 * e^2 = (K * e^2)/2 + (2*K*e^2)/3 + K * e^2 := by rw [hA]; ring
    have e5 : K/2 * |c| = (K * |c|)/2 := by ring
    linarith only [h1, h2, h3, Ke, e4, e5]
  have m1 := mul_le_mul_of_nonneg_left e2 A10
  have m2 := mul_le_mul_of_nonneg_left absc (show 0 ≤ K/2 by linarith only [K0])
  have e6 : A1 * ((c + 4 * (K*q))/k) + K/2 * (c + 8 * (K*q))
      = (A1/k + K/2) * c + (A1 * (4*K)/k + 4*K*K) * q := by ring
  have m5 : (A1 * (4*K)/k + 4*K*K) * q ≤ (A1 * (4*K)/k + 4*K*K + A1 * 4/k^2 + K) * q := by
    refine mul_le_mul_of_nonneg_right ?_ q0
    have h2 : 0 ≤ A1 * 4/k^2 := div_nonneg (mul_nonneg A10 (by norm_num)) (sq_nonneg _)
    linarith only [h2, K0]
  linarith only [second, m1, m2, e6, m5]

/-- case B, theta < 1/2 -/
lemma alg_B {K A1 k e f h r : ℝ} (K0 : 0 ≤ K) (A10 : 0 ≤ A1) (hA : A1 = K/2 + 2*K/3 + K) (k0 : 0 < k)
    (e0 : 0 ≤ e) (eK : e ≤ 2*K) (rb : |r| ≤ K) (h0 : 0 ≤ h) (fh : f ≤ h) :
    r * e^2 / 2 + e^3 / 3 - r * ((2*f + -k*e) * e) / 2
      ≤ (2 * (A1/k) + K/2) * -1 * ((2*f + -k*e) * e) + (A1 * (4*K)/k + 4*K*K + A1 * 4/k^2 + K) * h^2 := by
  set c := (2*f + -k*e) * e with hc
  have up : c ≤ 2 * (h * e) - k * e^2 := by
    have h1 := mul_le_mul_of_nonneg_right fh e0
    have e5 : c = 2 * (f * e) - k * e^2 := by rw [hc]; ring
    linarith only [h1, e5]
  have young : 2 * (h * e) ≤ k/2 * e^2 + 2/k * h^2 := by
    have h1 : 0 ≤ (k * e - 2*h)^2 / (2*k) := div_nonneg (sq_nonneg _) (by linarith only [k0])
    have e9 : (k * e - 2*h)^2 / (2*k) = k/2 * e^2 + 2/k * h^2 - 2 * (h * e) := by
      have := k0.ne'
      field_simp; ring
    linarith only [h1, e9]
  have e2 : e^2 ≤ 2/k * (-c) + 4/k^2 * h^2 := by
    have h1 : k/2 * e^2 ≤ -c + 2/k * h^2 := by linarith only [up, young]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2/k from div_nonneg zero_le_two k0.le)
    have e10 : 2/k * (k/2 * e^2) = e^2 := by have := k0.ne'; field_simp
    have e11 : 2/k * (-c + 2/k * h^2) = 2/k * (-c) + 4/k^2 * h^2 := by ring
    linarith only [h2, e10, e11]
  have ke : 0 ≤ k * e^2 := mul_nonneg k0.le (sq_nonneg _)
  have he : 0 ≤ h * e := mul_nonneg h0 e0
  have two : 4 * (h * e) ≤ 2 * h^2 + 2 * e^2 := by
    have h2 := two_mul_le_add_sq h e
    linarith only [h2]
  have absc : |c| ≤ -c + 2 * h^2 + 2 * e^2 := by
    exact abs_le.2 ⟨by linarith only [sq_nonneg h, sq_nonneg e], by linarith only [up, two, ke]⟩
  have second : r * e^2 / 2 + e^3 / 3 - r * c / 2 ≤ (K/2 + 2*K/3) * e^2 + K/2 * |c| := by
    have h1 : r * e^2 ≤ K * e^2 := mul_le_mul_of_nonneg_right ((le_abs_self r).trans rb) (sq_nonneg _)
    have h2 : e^3 ≤ 2*K * e^2 := by
      have h := mul_le_mul_of_nonneg_right eK (sq_nonneg e)
      have e3 : e^3 = e * e^2 := by ring
      linarith only [h, e3]
    have h3 : -(r * c) ≤ K * |c| := by
      have h := neg_le_abs (r * c)
      rw [abs_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right rb (abs_nonneg _))
    have e4 : (K/2 + 2*K/3) * e^2 = (K * e^2)/2 + (2*K*e^2)/3 := by ring
    have e5 : K/2 * |c| = (K * |c|)/2 := by ring
    linarith only [h1, h2, h3, e4, e5]
  have s1 : r * e^2 / 2 + e^3 / 3 - r * c / 2 ≤ A1 * e^2 + K/2 * (-c) + K * h^2 := by
    have m2 := mul_le_mul_of_nonneg_left absc (show 0 ≤ K/2 by linarith only [K0])
    have e12 : K/2 * (-c + 2 * h^2 + 2 * e^2) = K/2 * (-c) + K * h^2 + K * e^2 := by ring
    have e13 : A1 * e^2 = (K/2 + 2*K/3) * e^2 + K * e^2 := by rw [hA]; ring
    linarith only [second, m2, e12, e13]
  have m1 := mul_le_mul_of_nonneg_left e2 A10
  have e14 : A1 * (2/k * (-c) + 4/k^2 * h^2) = 2 * (A1/k) * (-c) + (A1 * 4/k^2) * h^2 := by ring
  have m5 : (A1 * 4/k^2 + K) * h^2 ≤ (A1 * (4*K)/k + 4*K*K + A1 * 4/k^2 + K) * h^2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : 0 ≤ A1 * (4*K)/k := div_nonneg (mul_nonneg A10 (by linarith only [K0])) k0.le
    have h3 : 0 ≤ 4*K*K := mul_nonneg (by linarith only [K0]) K0
    linarith only [h1, h3]
  have e15 : (2 * (A1/k) + K/2) * -1 * c = 2 * (A1/k) * (-c) + K/2 * (-c) := by ring
  linarith only [s1, m1, e14, m5, e15]

/-! ## failure at a birth -/

/-- **MAIN9.md, section 5.8, at a birth**: for 0 < beta < 1/2 not in E_g and every T2 > t0, the finite system does
not converge to the planner's z in L^1((t0,T2) x (0,1)) -/
theorem at_birth (C : PLAN.C3 g g1 g2 g3) {y0 t0 x0 d : ℝ} (B : PLAN.Birth g g1 y0 t0 x0 d) (β0 : 0 < β)
    (β2 : β < 1/2) (NE : NotExc β g g1 g2) {T2 : ℝ} (t0T : t0 < T2) (TS : T2 ≤ S) (M : ℕ → ℕ)
    (Mlim : Tendsto M atTop atTop) (V W : ℕ → ℕ → ℝ → ℝ) (sys : ∀ n, FIN.Sys β S g (M n) (V n) (W n)) :
    ¬ Tendsto (fun n => ∫ t in t0..T2, ∫ x in (0:ℝ)..1, |JOIN.pN (V n) (W n) (M n) t x - PLAN.zval g t x|)
      atTop (𝓝 0) := by
  intro conv
  have dd := fin_data C
  have Cc := C.toCost
  have β0' := β0.le
  have β1 : β ≤ 1 := by linarith
  have g0 : 0 < g 0 := dd.pos 0 ⟨le_rfl, zero_le_one⟩
  set v := g 0 with hv
  have tp := B.t_pos
  have x0p := B.x_pos C.toC2
  have x01 := B.x_lt C.toC2
  have d0 := B.d0
  have d1 := B.d1
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (Mlim.eventually_ge_atTop 1)
  have shift : Tendsto (fun n : ℕ => n + N0) atTop atTop := tendsto_add_atTop_nat N0
  set M' : ℕ → ℕ := fun n => M (n + N0) with hM'
  set V' : ℕ → ℕ → ℝ → ℝ := fun n => V (n + N0) with hV'
  set W' : ℕ → ℕ → ℝ → ℝ := fun n => W (n + N0) with hW'
  have sys' : ∀ n, FIN.Sys β S g (M' n) (V' n) (W' n) := fun n => sys (n + N0)
  have M0 : ∀ n, 0 < M' n := fun n => hN0 (n + N0) (Nat.le_add_left _ _)
  have M'lim : Tendsto M' atTop atTop := Mlim.comp shift
  have conv' : Tendsto (fun n => ∫ t in t0..T2, ∫ x in (0:ℝ)..1,
      |JOIN.pN (V' n) (W' n) (M' n) t x - PLAN.zval g t x|) atTop (𝓝 0) := conv.comp shift
  obtain ⟨tb, cb, c1, σ, t0b, cb0, c10, σl, σ0, σrg, σge, J⟩ := PLAN.birth_window C B
  set K : ℝ := g 0 + β * g 0 with hK
  have K0 : 0 ≤ K := by
    have : 0 ≤ β * g 0 := mul_nonneg β0' g0.le
    rw [hK]; linarith
  -- the case distinction, with its neighbourhood and its constants
  obtain ⟨θ, θ0, θ1, η, η0, side⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∃ η > 0,
      (1/2 < θ ∧ ∀ y ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 t0, t0 - η ≤ s → PLAN.X g y s ≤ x0 + η →
        θ ≤ β * (1 + s * g y/2)^2) ∨
      (θ < 1/2 ∧ ∀ y ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 t0, t0 - η ≤ s → x0 - η ≤ PLAN.X g y s →
        PLAN.X g y s ≤ x0 + η → β * (1 + s * g y/2)^2 ≤ θ) := by
    rcases sides C B β0 β2 NE with ⟨θ, h1, h2, h3⟩ | ⟨θ, h1, h2, h3⟩
    · obtain ⟨η, η0, h⟩ := near_high C B β0' h3
      exact ⟨θ, by linarith, h2, η, η0, Or.inl ⟨h1, h⟩⟩
    · obtain ⟨η, η0, h⟩ := near_low C B h3
      exact ⟨θ, h1, by linarith, η, η0, Or.inr ⟨h2, h⟩⟩
  set k : ℝ := |2*θ - 1| with hk
  have k0 : 0 < k := by
    rw [hk, abs_pos]
    rcases side with ⟨h, -⟩ | ⟨h, -⟩ <;> intro e <;> linarith
  set C1 : ℝ := 6 * g 0 * (β * g 0) + 1 with hC1
  have C10 : 0 < C1 := by
    have : 0 ≤ g 0 * (β * g 0) := mul_nonneg g0.le (mul_nonneg β0' g0.le)
    rw [hC1]; nlinarith
  set A1 : ℝ := K/2 + 2*K/3 + K with hA1
  have A10 : 0 ≤ A1 := by rw [hA1]; linarith
  -- the two constants of the upper bound, independent of tau
  set Ac : ℝ := if 1/2 < θ then A1/k + K/2 else 2 * (A1/k) + K/2 with hAc
  set Bc : ℝ := A1 * (4*K)/k + 4*K*K + A1 * 4/k^2 + K with hBc
  have Bc0 : 0 ≤ Bc := by
    have h1 : 0 ≤ A1 * (4*K)/k := div_nonneg (mul_nonneg A10 (by linarith)) k0.le
    have h2 : 0 ≤ A1 * 4/k^2 := div_nonneg (mul_nonneg A10 (by norm_num)) (sq_nonneg _)
    have h3 : 0 ≤ 4*K*K := by positivity
    rw [hBc]; linarith
  set κ : ℝ := (81/256) * x0 * c1^3 / 24 with hκ
  have κ0 : 0 < κ := by positivity
  -- choice of tau
  set δ : ℝ := min d (η/2) with hδ
  have δ0 : 0 < δ := lt_min d0 (half_pos η0)
  set x1 := x0 + δ with hx1
  have x11 : x1 < 1 := by have := min_le_left d (η/2); rw [← hδ] at this; linarith
  have δη : δ ≤ η/2 := min_le_right _ _
  have δd : δ ≤ d := min_le_left _ _
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ τ in 𝓝[>] (0:ℝ), a * τ < b := by
    intro a b b0
    have h : Tendsto (fun τ : ℝ => a * τ) (𝓝[>] 0) (𝓝 (a * 0)) :=
      (tendsto_id.const_mul a).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h
    exact h.eventually_lt_const b0
  have sq : ∀ᶠ τ in 𝓝[>] (0:ℝ), Bc * C1^2 * sqrt τ < κ := by
    have h : Tendsto (fun τ : ℝ => Bc * C1^2 * sqrt τ) (𝓝[>] 0) (𝓝 (Bc * C1^2 * sqrt 0)) :=
      ((continuous_sqrt.tendsto 0).const_mul _).mono_left nhdsWithin_le_nhds
    rw [sqrt_zero, mul_zero] at h
    exact h.eventually_lt_const κ0
  obtain ⟨τ, τ0, H⟩ : ∃ τ : ℝ, 0 < τ ∧ (1 * τ < t0 ∧ 1 * τ < η ∧ (7 * g 0 + 2) * τ < η ∧ (7 * g 0 + 2) * τ < x0 ∧
      (3 * g 0 + 1) * τ < δ ∧ (2 * g 0) * τ < min x0 (1 - x0)/4 ∧ 2 * τ < tb - t0 ∧ 2 * τ < T2 - t0 ∧
      Bc * C1^2 * sqrt τ < κ) := by
    have h := (small 1 t0 tp).and ((small 1 η η0).and ((small (7 * g 0 + 2) η η0).and
      ((small (7 * g 0 + 2) x0 x0p).and ((small (3 * g 0 + 1) δ δ0).and
      ((small (2 * g 0) (min x0 (1 - x0)/4) (div_pos (lt_min x0p (by linarith)) (by norm_num))).and
      ((small 2 (tb - t0) (by linarith)).and ((small 2 (T2 - t0) (by linarith)).and sq)))))))
    have p : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ := self_mem_nhdsWithin
    exact (p.and h).exists
  obtain ⟨τt, τη, τη7, τx, τδ, τc, τb, τT, τs⟩ := H
  rw [one_mul] at τt τη
  set t1 := t0 + τ with ht1
  set t2 := t0 + 2*τ with ht2
  set tm := t0 + 3*τ/2 with htm
  set rd := τ/2 with hrd
  set xm := x0 + v*τ with hxm
  set ep := 2*v*τ with hep
  have rd0 : 0 < rd := half_pos τ0
  have ep0 : 0 < ep := by positivity
  have e1 : tm - rd = t1 := by rw [htm, hrd, ht1]; ring
  have e2 : tm + rd = t2 := by rw [htm, hrd, ht2]; ring
  have t12 : t1 < t2 := by linarith
  have vτ : 0 < v*τ := mul_pos g0 τ0
  set cc := min x0 (1 - x0)/2 with hcc
  have cc0 : 0 < cc := half_pos (lt_min x0p (by linarith))
  have ccx : cc ≤ x0/2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
  have ccy : cc ≤ (1 - x0)/2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have τc' : ep < cc/2 := by
    have e' : min x0 (1 - x0)/4 = cc/2 := by rw [hcc]; ring
    rwa [e'] at τc
  have vτc : v*τ ≤ cc/4 := by
    have e : ep = 2 * (v*τ) := by rw [hep]; ring
    linarith
  -- the test function
  have Tube : SHARP.Tube t1 t2 cc ep 0 (fun _ => xm) := by
    refine ⟨LipschitzWith.const _, fun t _ => ⟨?_, ?_⟩, ep0, τc'.le⟩
    · rw [hxm]; linarith
    · rw [hxm]; linarith
  have Cut : SHARP.Cut t1 t2 (max 1 (4/rd)) (psi tm rd) (psid tm rd) := by
    have h := psi_cut (tm := tm) rd0
    rwa [e1, e2] at h
  obtain ⟨B', L', Ts⟩ := SHARP.tube_test cc0 Cut Tube
  have planner := SHARP.tube_of_lip (z := PLAN.zval g) t12 cc0 Cut Tube (fun Φ L c c0 ch lip out => by
    have h := PLAN.weak_eq Cc (show 0 < t1 by linarith) t12.le c0 ch lip out
    exact h)
  have D := data_of (S := S) (lo := cc/2) (hi := 1 - cc/2) (t1 := t1) (t2 := t2) dd β0' sys' M0 M'lim tp
    (show t0 ≤ t1 by linarith) t12 (show t2 ≤ T2 by linarith) (show t2 < S by linarith) TS conv'
  -- sites seen by the test function
  set Φ := SHARP.Phi (fun _ => xm) (psi tm rd) ep with hΦ
  have Φ01 : ∀ t x, 0 ≤ Φ t x ∧ Φ t x ≤ 1 := fun t x =>
    ⟨Ph_nonneg tm rd xm ep (t, x), Ph_le tm rd xm ep (t, x)⟩
  have Φc : ∀ x, Continuous fun t => Φ t x := fun x =>
    (continuous_iff_continuousAt.2 fun t => (psi_der tm rd t).continuousAt).mul continuous_const
  have supp : ∀ t x, Φ t x ≠ 0 → x0 - (g 0 + 1)*τ ≤ x ∧ x ≤ x0 + 3*v*τ := by
    intro t x h
    have h' : x ∈ Ioo (xm - ep) (xm + ep) := by
      by_contra c
      exact h ((Ph_supp (tm := tm) rd0 ep0 (q := (t, x)) (Or.inr c)).1)
    have e : (g 0 + 1)*τ = v*τ + τ := by rw [hv]; ring
    have f : xm - ep = x0 - v*τ := by rw [hxm, hep]; ring
    have f' : xm + ep = x0 + 3*v*τ := by rw [hxm, hep]; ring
    rw [f, f'] at h'
    exact ⟨by rw [e]; linarith [h'.1], h'.2.le⟩
  have x3 : x0 + 3*v*τ ≤ x1 := by
    have e : (3 * g 0 + 1) * τ = 3*v*τ + τ := by rw [hv]; ring
    rw [hx1]; linarith
  have inS : ∀ t ∈ Icc t1 t2, t ∈ Icc 0 S := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the smooth time s
  set s := t0 - τ with hs
  have s0 : 0 ≤ s := by linarith
  have R : L12.Region g g1 s x1 := by
    intro t ht y hy hX
    exact B.before y hy t ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩ (le_trans (show PLAN.X g y t ≤ x1 by unfold PLAN.X; unfold L12.X at hX; exact hX) (show x1 ≤ x0 + d by linarith only [hx1, δd]))
  have sI : s ∈ Icc 0 t0 := ⟨s0, by linarith⟩
  have sη : t0 - η ≤ s := by linarith
  -- the two cases give the same two facts
  set f : ℕ → ℕ → ℝ → ℝ := fun n i t => FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t with hf
  set sg : ℝ := if 1/2 < θ then 1 else -1 with hsg
  set qq : ℕ → ℕ → ℝ → ℝ := fun n i t => if i = 0 then 0 else
    if 1/2 < θ then max (-(f n i t)) 0 else (max (f n i t) 0)^2 with hqq
  have fcont : ∀ n i, 1 ≤ i → i < M' n → ContinuousOn (f n i) (Icc t1 t2) := by
    intro n i i1 iM t ht
    have sub : Icc t1 t2 ⊆ Icc 0 S := fun u hu => inS u hu
    exact ((FIN.lemma2 (sys' n) θ i1 iM (inS t ht)).mono sub).continuousWithinAt
  have qc : ∀ n i, i < M' n → ContinuousOn (qq n i) (Icc t1 t2) := by
    intro n i iM
    rcases Nat.eq_zero_or_pos i with h | h
    · simp only [hqq, if_pos h]; exact continuousOn_const
    · simp only [hqq, if_neg (Nat.pos_iff_ne_zero.1 h)]
      split
      · exact (fcont n i h iM).neg.sup continuousOn_const
      · exact ((fcont n i h iM).sup continuousOn_const).pow 2
  have point : ∀ᶠ n in atTop, ∀ t ∈ Icc t1 t2, ∀ i < M' n,
      Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) * (rr S M' V' W' n i t * (rr S M' V' W' n (i-1) t - rr S M' V' W' n i t)^2 / 2
          + (rr S M' V' W' n (i-1) t - rr S M' V' W' n i t)^3 / 3
          - rr S M' V' W' n i t * ((2 * aa S M' V' n i t - (rr S M' V' W' n (i-1) t - rr S M' V' W' n i t))
              * (rr S M' V' W' n (i-1) t - rr S M' V' W' n i t)) / 2)
        ≤ Ac * sg * (Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n))
            * ((2 * aa S M' V' n i t - (rr S M' V' W' n (i-1) t - rr S M' V' W' n i t))
              * (rr S M' V' W' n (i-1) t - rr S M' V' W' n i t)))
          + Bc * (Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) * qq n i t) := by
    refine Eventually.of_forall fun n t ht i iM => ?_
    rcases Nat.eq_zero_or_pos i with h | i1
    · subst h; simp
    set w := Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) with hw
    have w0 : 0 ≤ w := mul_nonneg (Φ01 _ _).1 (by positivity)
    have i1M : i - 1 < M' n := by omega
    have p1 := (D.fin n).rb i iM t ht
    have p2 := (D.fin n).rb (i-1) i1M t ht
    have p3 := (D.fin n).ab i iM t ht
    have er : rr S M' V' W' n i t = FIN.rv (V' n) (W' n) i t := by
      simp only [rr, if_pos iM]; exact FIN.ext_eq _ (inS t ht)
    have er' : rr S M' V' W' n (i-1) t = FIN.rv (V' n) (W' n) (i-1) t := by
      simp only [rr, if_pos i1M]; exact FIN.ext_eq _ (inS t ht)
    have ea : aa S M' V' n i t = FIN.av (V' n) i t := by
      simp only [aa, if_pos iM]; exact FIN.ext_eq _ (inS t ht)
    have en := FIN.lemma4_e_nonneg dd β0' β1 (sys' n) i1 iM (inS t ht)
    have ee : rr S M' V' W' n (i-1) t - rr S M' V' W' n i t = FIN.ev (V' n) (W' n) i t := by
      rw [er, er']; rfl
    have eK : FIN.ev (V' n) (W' n) i t ≤ 2*K := by
      rw [← ee]
      have := abs_le.1 p1
      have := abs_le.1 p2
      linarith
    rw [ee]
    have i0 : i ≠ 0 := Nat.pos_iff_ne_zero.1 i1
    have ec : (2 * aa S M' V' n i t - FIN.ev (V' n) (W' n) i t) * FIN.ev (V' n) (W' n) i t
        = (2 * (f n i t) + (2*θ - 1) * FIN.ev (V' n) (W' n) i t) * FIN.ev (V' n) (W' n) i t := by
      simp only [hf, ← ea]; ring
    have key : rr S M' V' W' n i t * (FIN.ev (V' n) (W' n) i t)^2 / 2 + (FIN.ev (V' n) (W' n) i t)^3 / 3
          - rr S M' V' W' n i t * ((2 * aa S M' V' n i t - FIN.ev (V' n) (W' n) i t)
              * FIN.ev (V' n) (W' n) i t) / 2
        ≤ Ac * sg * ((2 * aa S M' V' n i t - FIN.ev (V' n) (W' n) i t) * FIN.ev (V' n) (W' n) i t)
          + Bc * qq n i t := by
      by_cases hθ : 1/2 < θ
      · have kk : k = 2*θ - 1 := by rw [hk, abs_of_pos (by linarith)]
        have es : sg = 1 := by rw [hsg, if_pos hθ]
        have eq : qq n i t = max (-(f n i t)) 0 := by simp only [hqq, if_neg i0, if_pos hθ]
        have eAc : Ac = A1/k + K/2 := by rw [hAc, if_pos hθ]
        rw [es, eq, eAc, mul_one, ec, ← kk, hBc, hA1]
        have q0 : 0 ≤ max (-(f n i t)) 0 := le_max_right _ _
        have fq : -(max (-(f n i t)) 0) ≤ f n i t := by
          have := le_max_left (-(f n i t)) 0; linarith only [this]
        rw [← hA1]
        exact alg_A K0 A10 (by rw [hA1]) k0 en eK p1 q0 fq
      · have hθ' : θ < 1/2 := by
          rcases side with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hθ
          · exact h
        have kk : -k = 2*θ - 1 := by rw [hk, abs_of_neg (by linarith)]; ring
        have es : sg = -1 := by rw [hsg, if_neg hθ]
        have eq : qq n i t = (max (f n i t) 0)^2 := by simp only [hqq, if_neg i0, if_neg hθ]
        have eAc : Ac = 2 * (A1/k) + K/2 := by rw [hAc, if_neg hθ]
        rw [es, eq, eAc, ec, ← kk, hBc]
        exact alg_B K0 A10 (by rw [hA1]) k0 en eK p1 (le_max_right _ _) (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left key w0).trans (le_of_eq ?_)
    ring
  -- the dissipation from below
  set Ψ := Ph tm rd xm ep with hΨ
  have PT : PLAN.Test Ψ (4/rd + 4/ep).toNNReal t1 t2 (cc/2) := by
    refine ⟨Ph_lip rd0 ep0, fun q hq => ?_, by linarith, t12.le, half_pos cc0, by linarith⟩
    refine (Ph_supp (tm := tm) rd0 ep0 (q := q) ?_).1
    by_contra c
    rw [not_or, not_not, not_not, e1, e2] at c
    obtain ⟨c1', c2'⟩ := c
    refine hq ⟨Ioo_subset_Icc_self c1', ?_, ?_⟩
    · have := c2'.1; rw [hxm] at this; linarith
    · have := c2'.2; rw [hxm] at this; linarith
  have inb : ∀ t ∈ Icc t1 t2, t ∈ Icc t0 tb := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have low := PLAN.diss_curve Cc PT (Ph_nonneg tm rd xm ep) σl (fun t ht => by
    have h := σrg t (inb t ht)
    exact ⟨cb0.trans_le h.1, lt_of_le_of_lt h.2 (by linarith)⟩)
  have eqD : PLAN.Diss g Ψ = SHARP.wk t1 t2 Φ (SHARP.Phit (fun _ => xm) (psi tm rd) (psid tm rd) ep)
      (SHARP.Phix (fun _ => xm) (psi tm rd) ep) (PLAN.zval g)
      (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) := by
    have pw : ∀ q : ℝ × ℝ, PLAN.dint g Ψ q = (PLAN.zval g q.1 q.2)^2/2
          * SHARP.Phit (fun _ => xm) (psi tm rd) (psid tm rd) ep q.1 q.2
        + q.2 * ((PLAN.zval g q.1 q.2)^3/3) * SHARP.Phix (fun _ => xm) (psi tm rd) ep q.1 q.2
        - (PLAN.zval g q.1 q.2)^3/6 * Φ q.1 q.2 := by
      intro q
      obtain ⟨d1', d2'⟩ := Ph_fderiv tm rd xm ep q
      unfold PLAN.dint
      rw [hΨ, d1', d2']
      simp only [SHARP.Phit, SHARP.Phix, hΦ, SHARP.Phi, Ph, deriv_const', zero_div, mul_zero, sub_zero]
      ring
    have out : ∀ q : ℝ × ℝ, q ∉ Ioc t1 t2 ×ˢ Ioc (0:ℝ) 1 → PLAN.dint g Ψ q = 0 := by
      intro q hq
      have h : q.1 ∉ Ioo (tm - rd) (tm + rd) ∨ q.2 ∉ Ioo (xm - ep) (xm + ep) := by
        by_contra c
        rw [not_or, not_not, not_not, e1, e2] at c
        obtain ⟨c1', c2'⟩ := c
        refine hq ⟨Ioo_subset_Ioc_self c1', ?_, ?_⟩
        · have := c2'.1; rw [hxm] at this; linarith
        · have := c2'.2; rw [hxm] at this; linarith
      obtain ⟨a1, a2, a3⟩ := Ph_supp (tm := tm) rd0 ep0 (q := q) h
      unfold PLAN.dint
      rw [hΨ, a1, a2, a3]; ring
    have mu : SHARP.mu t1 t2 = volume.restrict (Ioc t1 t2 ×ˢ Ioc (0:ℝ) 1) := Measure.prod_restrict _ _
    unfold PLAN.Diss SHARP.wk
    rw [mu, ← setIntegral_eq_integral_of_forall_compl_eq_zero out]
    exact integral_congr_ae (Eventually.of_forall pw)
  -- integrability of the curve integrand
  set F : ℝ → ℝ := fun t => Ψ (t, σ t) * σ t * (PLAN.jump g σ t)^3/12 with hF
  have inw : ∀ t ∈ Ioc t1 t2, t ∈ Ioc t0 tb := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set δn : ℕ → ℝ := fun n => 1/((n:ℝ)+1) with hδn
  set Jn : ℕ → ℝ → ℝ := fun n t => PLAN.zval g t (σ t - δn n) - PLAN.zval g t (σ t + δn n) with hJn
  have δl : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have δp : ∀ n, 0 < δn n := fun n => by simp only [hδn]; positivity
  have Jlim : ∀ t ∈ Ioc t1 t2, Tendsto (fun n => Jn n t) atTop (𝓝 (PLAN.jump g σ t)) := by
    intro t ht
    obtain ⟨-, l, r⟩ := J t (inw t ht)
    have a : Tendsto (fun n => σ t - δn n) atTop (𝓝[<] σ t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => sub_lt_self _ (δp n)⟩
      simpa using δl.const_sub (σ t)
    have b : Tendsto (fun n => σ t + δn n) atTop (𝓝[>] σ t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => lt_add_of_pos_right _ (δp n)⟩
      simpa using δl.const_add (σ t)
    exact (l.comp a).sub (r.comp b)
  have zm : Measurable fun q : ℝ × ℝ => PLAN.zval g q.1 q.2 := PLAN.zval_meas Cc
  have σm' : Measurable σ := σl.continuous.measurable
  have Jm : ∀ n, Measurable (Jn n) := fun n =>
    (zm.comp (measurable_id.prodMk (σm'.sub_const _))).sub (zm.comp (measurable_id.prodMk (σm'.add_const _)))
  have jm : AEMeasurable (PLAN.jump g σ) (volume.restrict (Ioc t1 t2)) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (Jm n).aemeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using Jlim t ht
  have jb : ∀ t ∈ Ioc t1 t2, |PLAN.jump g σ t| ≤ g 0 + g 0 := by
    intro t ht
    refine le_of_tendsto (Jlim t ht).abs (Eventually.of_forall fun n => ?_)
    exact (abs_sub _ _).trans (add_le_add (PLAN.zval_bd Cc _ _) (PLAN.zval_bd Cc _ _))
  have Ψm : Measurable fun t => Ψ (t, σ t) :=
    (Ph_lip rd0 ep0).continuous.measurable.comp (measurable_id.prodMk σm')
  have Fi : IntegrableOn F (Ioc t1 t2) := by
    refine Integrable.of_bound (((Ψm.aemeasurable.mul σm'.aemeasurable).mul (jm.pow_const 3)).div_const
      _).aestronglyMeasurable ((g 0 + g 0)^3) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := σrg t ⟨(inw t ht).1.le, (inw t ht).2⟩
    have Ψ0 : 0 ≤ Ψ (t, σ t) := Ph_nonneg _ _ _ _ _
    have Ψ1 : Ψ (t, σ t) ≤ 1 := Ph_le _ _ _ _ _
    have σ0' : 0 ≤ σ t := cb0.le.trans h.1
    have σ1 : σ t ≤ 1 := h.2.trans (by linarith)
    have j := pow_le_pow_left₀ (abs_nonneg _) (jb t ht) 3
    have p : Ψ (t, σ t) * σ t ≤ 1 := mul_le_one₀ Ψ1 σ0' σ1
    have q := mul_le_mul p j (pow_nonneg (abs_nonneg _) 3) zero_le_one
    have P3 : 0 ≤ (g 0 + g 0)^3 := by positivity
    simp only [hF]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (mul_nonneg Ψ0 σ0'), abs_pow,
      abs_of_pos (show (0:ℝ) < 12 by norm_num)]
    exact (div_le_self (mul_nonneg (mul_nonneg Ψ0 σ0') (pow_nonneg (abs_nonneg _) 3)) (by norm_num)).trans
      (q.trans_eq (one_mul _))
  have chi_half : ∀ y : ℝ, |y| ≤ 1/2 → 9/16 ≤ SHARP.chi y := by
    intro y hy'
    have y2 : y^2 ≤ 1/4 := by
      have := pow_le_pow_left₀ (abs_nonneg y) hy' 2
      rw [sq_abs] at this
      linarith only [this]
    unfold SHARP.chi
    rw [max_eq_right (by linarith only [y2])]
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 3/4 by norm_num) (show 3/4 ≤ 1 - y^2 by linarith only [y2]) 2
    have e : (3/4 : ℝ)^2 = 9/16 := by norm_num
    rwa [e] at this
  have F0 : ∀ t ∈ Ioc t1 t2, 0 ≤ F t := by
    intro t ht
    have h := σrg t ⟨(inw t ht).1.le, (inw t ht).2⟩
    have j : 0 ≤ PLAN.jump g σ t :=
      (mul_nonneg c10.le (sqrt_nonneg _)).trans (J t (inw t ht)).1
    exact div_nonneg (mul_nonneg (mul_nonneg (Ph_nonneg _ _ _ _ _) (cb0.le.trans h.1)) (pow_nonneg j 3))
      (by norm_num)
  set m : ℝ := 81/256 * x0 * (c1 * sqrt τ)^3 / 12 with hm
  have mid : ∀ t ∈ Ioc (t0 + 5*τ/4) (t0 + 7*τ/4), m ≤ F t := by
    intro t ht
    have ht' : t ∈ Ioc t1 t2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := σrg t ⟨(inw t ht').1.le, (inw t ht').2⟩
    have lo := σge t
    have hi : σ t ≤ x0 + 2*(v*τ) := by
      have d' := σl.dist_le_mul t t0
      rw [σ0, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ g0.le,
        abs_of_nonneg (show 0 ≤ t - t0 by linarith [ht.1])] at d'
      have h1 := (le_abs_self _).trans d'
      have h2 := mul_le_mul_of_nonneg_left (show t - t0 ≤ 2*τ by linarith [ht.2]) g0.le
      have e3 : v * (2*τ) = 2*(v*τ) := by ring
      linarith
    have p1 : 9/16 ≤ psi tm rd t := by
      refine chi_half _ ?_
      rw [abs_div, abs_of_pos rd0, div_le_iff₀ rd0]
      have : |t - tm| ≤ τ/4 := abs_le.2 ⟨by rw [htm]; linarith [ht.1], by rw [htm]; linarith [ht.2]⟩
      rw [hrd]; linarith
    have p2 : 9/16 ≤ SHARP.chi ((σ t - xm)/ep) := by
      refine chi_half _ ?_
      rw [abs_div, abs_of_pos ep0, div_le_iff₀ ep0]
      have : |σ t - xm| ≤ v*τ := abs_le.2 ⟨by rw [hxm]; linarith, by rw [hxm]; linarith⟩
      have e3 : ep = 2*(v*τ) := by rw [hep]; ring
      linarith
    have j1 : c1 * sqrt τ ≤ PLAN.jump g σ t :=
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [ht.1])) c10.le).trans (J t (inw t ht')).1
    have P : 81/256 ≤ Ψ (t, σ t) := by
      have := mul_le_mul p1 p2 (by norm_num) (le_trans (by norm_num) p1)
      have e3 : (9/16 : ℝ) * (9/16) = 81/256 := by norm_num
      rw [e3] at this; exact this
    have cs : 0 ≤ c1 * sqrt τ := mul_nonneg c10.le (sqrt_nonneg _)
    have a := mul_le_mul P lo x0p.le (le_trans (by norm_num) P)
    have b := mul_le_mul a (pow_le_pow_left₀ cs j1 3) (pow_nonneg cs 3)
      (mul_nonneg (le_trans (by norm_num) P) (cb0.le.trans h.1))
    exact div_le_div_of_nonneg_right b (by norm_num)
  have lower : τ/2 * m ≤ ∫ t in Ioc t1 t2, F t := by
    have sub : Ioc (t0 + 5*τ/4) (t0 + 7*τ/4) ⊆ Ioc t1 t2 := Ioc_subset_Ioc (by linarith) (by linarith)
    have h1 : ∫ t in Ioc (t0 + 5*τ/4) (t0 + 7*τ/4), m ≤ ∫ t in Ioc (t0 + 5*τ/4) (t0 + 7*τ/4), F t :=
      setIntegral_mono_on (integrableOn_const (by simp)) (Fi.mono_set sub) measurableSet_Ioc mid
    have h2 : ∫ t in Ioc (t0 + 5*τ/4) (t0 + 7*τ/4), F t ≤ ∫ t in Ioc t1 t2, F t := by
      refine setIntegral_mono_set Fi ?_ (Eventually.of_forall sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using F0 t ht
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h1
    have e3 : t0 + 7*τ/4 - (t0 + 5*τ/4) = τ/2 := by ring
    rw [e3] at h1
    exact h1.trans h2
  have sqp : 0 < sqrt τ := sqrt_pos.2 τ0
  have sq2 : sqrt τ * sqrt τ = τ := mul_self_sqrt τ0.le
  have lowκ : κ * (τ^2 * sqrt τ) ≤ SHARP.wk t1 t2 Φ (SHARP.Phit (fun _ => xm) (psi tm rd) (psid tm rd) ep)
      (SHARP.Phix (fun _ => xm) (psi tm rd) ep) (PLAN.zval g)
      (fun v => v^2/2) (fun v => v^3/3) (fun v => v^3/6) := by
    have e3 : τ/2 * m = κ * (τ^2 * sqrt τ) := by
      have s3 : (sqrt τ)^3 = τ * sqrt τ := by
        rw [pow_succ, sq_sqrt τ0.le]
      rw [hm, hκ, mul_pow, s3]; ring
    rw [← e3, ← eqD]
    exact lower.trans low
  -- the dissipation from above
  have upper : ∀ Q : ℝ, (∀ᶠ n in atTop, ∀ t ∈ Icc t1 t2,
        ∑ i ∈ Finset.range (M' n), Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) * qq n i t ≤ Q) →
      κ * (τ^2 * sqrt τ) ≤ Bc * (Q * τ) := by
    intro Q hQ
    have h := diss_upper D Ts planner Φc Bc0 qc point hQ
    have e3 : t2 - t1 = τ := by rw [ht2, ht1]; ring
    rw [e3] at h
    exact lowκ.trans h
  -- the sites of the test function
  have weight : ∀ t, ∀ n i : ℕ, Φ t ((i:ℝ)/(M' n)) ≠ 0 →
      (i:ℝ)/(M' n) ≤ x1 ∧ i ≤ ⌊x1 * (M' n)⌋₊ ∧ x0 - (g 0 + 1)*τ ≤ (i:ℝ)/(M' n) ∧
      0 ≤ Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) ∧ Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) ≤ 1 := by
    intro t n i h
    have Mr : (0:ℝ) < M' n := by exact_mod_cast M0 n
    obtain ⟨a, b⟩ := supp t _ h
    have le := b.trans x3
    have xn : 0 ≤ (i:ℝ)/(M' n) := by positivity
    refine ⟨le, Nat.le_floor ((div_le_iff₀ Mr).1 le), a, mul_nonneg (Φ01 _ _).1 xn,
      mul_le_one₀ (Φ01 _ _).2 xn (le.trans x11.le)⟩
  have x10 : 0 ≤ x1 := by rw [hx1]; linarith
  have Ilt : ∀ n, ⌊x1 * (M' n)⌋₊ < M' n := by
    intro n
    have Mr : (0:ℝ) < M' n := by exact_mod_cast M0 n
    rw [Nat.floor_lt (mul_nonneg x10 Mr.le)]
    have := mul_lt_mul_of_pos_right x11 Mr
    rwa [one_mul] at this
  have Ix : ∀ n, (⌊x1 * (M' n)⌋₊ : ℝ)/(M' n) ≤ x1 := by
    intro n
    have Mr : (0:ℝ) < M' n := by exact_mod_cast M0 n
    rw [div_le_iff₀ Mr]
    exact Nat.floor_le (mul_nonneg x10 Mr.le)
  have sS : s ≤ S := by linarith
  rcases side with ⟨hθ, near⟩ | ⟨hθ, near⟩
  · -- case A
    set e := κ * (τ * sqrt τ) / (2 * (Bc + 1)) with he
    have e0 : 0 < e := div_pos (mul_pos κ0 (mul_pos τ0 sqp)) (by linarith)
    have κs : ∀ x ∈ Icc 0 x1, θ ≤ β * (1 + s * L12.G g s x/2)^2 := by
      intro x hx
      obtain ⟨y01, yx⟩ := L12.Y_spec dd s0 hx.1 (hx.2.trans x11.le)
      have yx' : PLAN.X g (L12.Y g s x) s = x := by unfold PLAN.X; unfold L12.X at yx; exact yx
      unfold L12.G
      refine near _ y01 s sI sη ?_
      rw [yx']
      exact hx.2.trans (by rw [hx1]; linarith)
    have hQ := upper e (by
      have h := HALF.neg_small (S := S) (HALF.lemma12ii_holds dd β0') dd β0' s0 sS x10 x11.le R θ0 θ1 κs e0
      filter_upwards [M'lim.eventually h] with n hn t ht
      set I := ⌊x1 * (M' n)⌋₊ with hI
      have ts : t ∈ Icc s S := ⟨by linarith [ht.1], (inS t ht).2⟩
      refine le_trans ?_ (hn _ _ (sys' n) t ts I (Ilt n) (Ix n))
      have sub : Finset.Icc 1 I ⊆ Finset.range (M' n) := fun i hi =>
        Finset.mem_range.2 (lt_of_le_of_lt (Finset.mem_Icc.1 hi).2 (Ilt n))
      rw [show ∑ i ∈ Finset.Icc 1 I, max (-(FIN.av (V' n) i t - θ * FIN.ev (V' n) (W' n) i t)) 0
          = ∑ i ∈ Finset.range (M' n), if i ∈ Finset.Icc 1 I then max (-(f n i t)) 0 else 0 by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 sub]]
      refine sum_le_sum fun i hi => ?_
      have nn : 0 ≤ (if i ∈ Finset.Icc 1 I then max (-(f n i t)) 0 else 0) := by
        split
        exacts [le_max_right _ _, le_rfl]
      rcases Nat.eq_zero_or_pos i with h0 | i1
      · simp only [hqq, if_pos h0, mul_zero]; exact nn
      by_cases hw : Φ t ((i:ℝ)/(M' n)) = 0
      · rw [hw, zero_mul, zero_mul]; exact nn
      obtain ⟨-, iI, -, w0, w1⟩ := weight t n i hw
      have mem : i ∈ Finset.Icc 1 I := Finset.mem_Icc.2 ⟨i1, iI⟩
      have eq : qq n i t = max (-(f n i t)) 0 := by
        simp only [hqq, if_neg (Nat.pos_iff_ne_zero.1 i1), if_pos hθ]
      rw [if_pos mem, eq]
      exact mul_le_of_le_one_left (le_max_right _ _) w1)
    have h1 : Bc * (e * τ) < κ * (τ^2 * sqrt τ) := by
      have h2 : Bc * e < κ * (τ * sqrt τ) := by
        have h3 : (Bc + 1) * e = κ * (τ * sqrt τ)/2 := by
          have : Bc + 1 ≠ 0 := by linarith
          rw [he]; field_simp
        have h4 : 0 < κ * (τ * sqrt τ) := mul_pos κ0 (mul_pos τ0 sqp)
        nlinarith
      have := mul_lt_mul_of_pos_right h2 τ0
      have e4 : κ * (τ * sqrt τ) * τ = κ * (τ^2 * sqrt τ) := by ring
      have e5 : Bc * e * τ = Bc * (e * τ) := by ring
      linarith
    linarith
  · -- case B
    have xa0 : 0 ≤ x0 - (7 * g 0 + 2)*τ := by linarith
    have x1η : x1 ≤ x0 + η := by rw [hx1]; linarith
    have κs : ∀ x, x0 - (7 * g 0 + 2)*τ ≤ x → x ≤ x1 → β * (1 + (t0-τ) * L12.G g (t0-τ) x/2)^2 ≤ θ := by
      intro x lo hi
      obtain ⟨y01, yx⟩ := L12.Y_spec dd s0 (xa0.trans lo) (hi.trans x11.le)
      have yx' : PLAN.X g (L12.Y g s x) s = x := by unfold PLAN.X; unfold L12.X at yx; exact yx
      change β * (1 + s * g (L12.Y g s x)/2)^2 ≤ θ
      refine near _ y01 s sI sη ?_ ?_
      · rw [yx']; linarith
      · rw [yx']; exact hi.trans x1η
    have hQ := upper ((C1 * τ)^2) (by
      have h := window_bound (S := S) dd β0' β1 (t0 := t0) (τ := τ) (x0 := x0) (x1 := x1) (θ := θ) τ0 τt.le
        (show t0 + 2*τ ≤ S by linarith) x10 x11.le R θ0 θ1 xa0 κs
      filter_upwards [M'lim.eventually h] with n hn t ht
      set I := ⌊x1 * (M' n)⌋₊ with hI
      set Jf := (Finset.range (M' n)).filter fun i => 1 ≤ i ∧ i ≤ I ∧ x0 - (g 0 + 1)*τ ≤ (i:ℝ)/(M' n) with hJf
      have ts : t ∈ Icc (t0 - τ) (t0 + 2*τ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have bound := hn _ _ (sys' n) t ts I (Ilt n) (Ix n) Jf fun i hi => (Finset.mem_filter.1 hi).2
      rw [← hC1] at bound
      have h1 : ∑ i ∈ Finset.range (M' n), Φ t ((i:ℝ)/(M' n)) * ((i:ℝ)/(M' n)) * qq n i t
          ≤ ∑ i ∈ Jf, (max (f n i t) 0)^2 := by
        rw [hJf, Finset.sum_filter]
        refine sum_le_sum fun i hi => ?_
        have nn : 0 ≤ (if 1 ≤ i ∧ i ≤ I ∧ x0 - (g 0 + 1)*τ ≤ (i:ℝ)/(M' n) then (max (f n i t) 0)^2 else 0) := by
          split
          exacts [sq_nonneg _, le_rfl]
        rcases Nat.eq_zero_or_pos i with h0 | i1
        · simp only [hqq, if_pos h0, mul_zero]; exact nn
        by_cases hw : Φ t ((i:ℝ)/(M' n)) = 0
        · rw [hw, zero_mul, zero_mul]; exact nn
        obtain ⟨-, iI, xl, w0, w1⟩ := weight t n i hw
        have eq : qq n i t = (max (f n i t) 0)^2 := by
          simp only [hqq, if_neg (Nat.pos_iff_ne_zero.1 i1), if_neg (not_lt.2 hθ.le)]
        rw [if_pos ⟨i1, iI, xl⟩, eq]
        exact mul_le_of_le_one_left (sq_nonneg _) w1
      refine h1.trans ((Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => le_max_right _ _).trans ?_)
      exact pow_le_pow_left₀ (sum_nonneg fun i _ => le_max_right _ _) bound 2)
    have h1 : Bc * ((C1 * τ)^2 * τ) < κ * (τ^2 * sqrt τ) := by
      have h2 := mul_lt_mul_of_pos_right τs (mul_pos (pow_pos τ0 2) sqp)
      have e4 : Bc * C1^2 * sqrt τ * (τ^2 * sqrt τ) = Bc * ((C1 * τ)^2 * τ) := by
        have : Bc * C1^2 * sqrt τ * (τ^2 * sqrt τ) = Bc * C1^2 * τ^2 * (sqrt τ * sqrt τ) := by ring
        rw [this, sq2]; ring
      exact e4 ▸ h2
    exact absurd hQ (not_le.2 h1)

end SHARP4
