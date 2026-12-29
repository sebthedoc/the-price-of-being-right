import Mathlib

/-!
# Formalisation of the exact `beta = 129/100 = 1.290` strong-induction certificate (Problem 261)

Companion file to `swarm6/randomized-gd/lean/RandGD.lean` and
`swarm6/randomized-gd/verify_1290.py`.

We prove directly in Lean 4 + Mathlib (with zero `sorry`, zero `admit`, zero `native_decide`,
and only standard axioms `[propext, Classical.choice, Quot.sound]`):

For `c = 97/100`, `beta = 129/100`, and target weight function
  `W 1 = 1`, `W k = (97/100) * k^(129/100)` for `k ≥ 2`:

1. Base case `K = 1`: `W 1 = 1 ≥ (97/100) * 1^(129/100)`.
2. Base case `K = 2` (silver composition): `b_s = W 2 - 2` satisfies `0 ≤ b_s` and `b_s * W 2 ≤ 1`.
3. Small cases `3 ≤ K ≤ 17`: explicit `(k1, k2, k3, a1, p)` with `k1 + k2 + k3 = K` satisfying
   all 12 inequalities of the generalized unequal-block 2-outcome lemma (`ValidR`).
4. Infinite tail `K ≥ 18`: exact mod-9 split `K = 9*m + r` (`m ≥ 2`, `r ∈ Fin 9`) with fixed
   `(a1, p) = (43/1000, 6/25)`. Because each ratio `k_i / k_1 = (a_i * m + d_i) / (4*m + d_1)`
   is monotone in `m`, all infinitely many `K ≥ 18` are covered by a finite collection of
   exact rational interval boxes with certified `lo^100 ≤ x^129 ≤ hi^100` power enclosures.
-/

namespace RandGD1290

section Definitions

/-- Target constant `c = 97/100`. -/
def cConst : ℚ := 97 / 100

/-- Target exponent `beta = 129/100 = 1.290`. -/
def beta : ℚ := 129 / 100

/-- Target deterministic weight sequence: `W 1 = 1`, `W k = (97/100) * k^(129/100)` for `k ≥ 2`. -/
noncomputable def W (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 else (97 / 100 : ℝ) * (k : ℝ) ^ ((129 : ℝ) / 100)

/-- Real-valued parameter validity predicate matching `RandGD.Params.Valid` and the
hypotheses of `RandGD.lemma_3_1_nonneg`. -/
def ValidR (u v w q a1 p : ℝ) : Prop :=
  let b1 := q - 1 - u - v - a1
  let a2 := q - 1 - w
  let s := q - 1 - u - a1
  let one_u_a1 := 1 + u + a1
  let num_lam := b1 * q - v * one_u_a1
  let lam := (q - v) * num_lam / (v * v)
  let cD := (1 + a1) / (u + a1)
  let c1 := cD * (u - a1 * one_u_a1)
  let kappa := c1 + lam * s * (u - a1) / (u + a1)
  let C := s * kappa / (lam * u * u)
  let K := s * (1 + cD / lam + s / (u + a1))
  let t := s * (1 / w + 1 / q)
  let theta := (p / (1 - p)) * lam * w / (q * (1 + a2))
  0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < q ∧
  0 ≤ a1 ∧ 0 ≤ b1 ∧ 0 ≤ a2 ∧
  0 < p ∧ p < 1 ∧
  0 < lam ∧
  0 < num_lam ∧
  1 < C ∧
  1 < t ∧
  w < theta * K ∧
  theta * s < w * (1 - s / q) ∧
  0 < 2 - theta - t ∧
  (1 - theta) ^ 2 < theta * (C - 1) * (2 - theta - t)

end Definitions

section RationalIntervals

/-- Exact closed interval `[lo, hi]` with rational endpoints. -/
structure QBox where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

/-- Membership of a real number in a `QBox`. -/
def QBox.mem (x : ℝ) (I : QBox) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QBox.pt (q : ℚ) : QBox := ⟨q, q⟩

def QBox.add (a b : QBox) : QBox := ⟨a.lo + b.lo, a.hi + b.hi⟩

def QBox.sub (a b : QBox) : QBox := ⟨a.lo - b.hi, a.hi - b.lo⟩

def QBox.mul (a b : QBox) : QBox :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def QBox.invPos (a : QBox) : QBox := ⟨1 / a.hi, 1 / a.lo⟩

def QBox.divPos (a b : QBox) : QBox := QBox.mul a (QBox.invPos b)

def QBox.sq (a : QBox) : QBox :=
  if 0 ≤ a.lo then ⟨a.lo * a.lo, a.hi * a.hi⟩
  else if a.hi ≤ 0 then ⟨a.hi * a.hi, a.lo * a.lo⟩
  else ⟨0, max (a.lo * a.lo) (a.hi * a.hi)⟩

theorem QBox.mem_pt (q : ℚ) : QBox.mem (q : ℝ) (QBox.pt q) := ⟨le_rfl, le_rfl⟩

theorem QBox.mem_add {x y : ℝ} {a b : QBox} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold QBox.mem QBox.add at *
  push_cast
  constructor <;> linarith

theorem QBox.mem_sub {x y : ℝ} {a b : QBox} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  unfold QBox.mem QBox.sub at *
  push_cast
  constructor <;> linarith

theorem QBox.mem_mul {x y : ℝ} {a b : QBox} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  unfold QBox.mem QBox.mul at *
  push_cast
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  set m := min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
               (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi))
  set M := max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
               (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi))
  have hm1 : m ≤ (a.lo : ℝ) * b.lo := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : m ≤ (a.lo : ℝ) * b.hi := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : m ≤ (a.hi : ℝ) * b.lo := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm4 : m ≤ (a.hi : ℝ) * b.hi := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM1 : (a.lo : ℝ) * b.lo ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : (a.lo : ℝ) * b.hi ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : (a.hi : ℝ) * b.lo ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM4 : (a.hi : ℝ) * b.hi ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · by_cases hy0 : 0 ≤ y
    · have hxy : (a.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans hm1 (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hxy)
      · exact le_trans hm2 (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hxy)
    · have hxy : (a.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans hm3 (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hxy)
      · exact le_trans hm4 (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hxy)
  · by_cases hy0 : 0 ≤ y
    · have hxy : x * y ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans hxy (le_trans (mul_le_mul_of_nonneg_left hy2 ha0) hM4)
      · exact le_trans hxy (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)) hM3)
    · have hxy : x * y ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans hxy (le_trans (mul_le_mul_of_nonneg_left hy2 ha0) hM2)
      · exact le_trans hxy (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)) hM1)

theorem QBox.mem_invPos {x : ℝ} {a : QBox} (hx : a.mem x) (hpos : 0 < a.lo) :
    a.invPos.mem (1 / x) := by
  unfold QBox.mem QBox.invPos at *
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hxpos : 0 < x := lt_of_lt_of_le hlo hx.1
  have hhi : 0 < (a.hi : ℝ) := lt_of_lt_of_le hxpos hx.2
  push_cast
  constructor
  · exact one_div_le_one_div_of_le hxpos hx.2
  · exact one_div_le_one_div_of_le hlo hx.1

theorem QBox.mem_divPos {x y : ℝ} {a b : QBox} (hx : a.mem x) (hy : b.mem y) (hpos : 0 < b.lo) :
    (a.divPos b).mem (x / y) := by
  rw [div_eq_mul_one_div]
  exact QBox.mem_mul hx (QBox.mem_invPos hy hpos)

theorem QBox.mem_sq {x : ℝ} {a : QBox} (hx : a.mem x) : a.sq.mem (x ^ 2) := by
  unfold QBox.mem QBox.sq at *
  rcases hx with ⟨hx1, hx2⟩
  split_ifs with h1 h2
  · push_cast
    have hlo : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
    constructor <;> nlinarith
  · push_cast
    have hhi : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor <;> nlinarith
  · push_cast
    constructor
    · nlinarith
    · have h1r : (a.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h1
      have h2r : 0 < (a.hi : ℝ) := by exact_mod_cast lt_of_not_ge h2
      by_cases h0 : 0 ≤ x
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)

/-- Exact rational interval checker for `ValidR`. -/
def checkValidQ (u v w q : QBox) (a1f pf : ℚ) : Bool :=
  let one := QBox.pt 1
  let two := QBox.pt 2
  let a1 := QBox.pt a1f
  let b1 := q.sub one |>.sub u |>.sub v |>.sub a1
  let a2 := q.sub one |>.sub w
  let s := q.sub one |>.sub u |>.sub a1
  let one_u_a1 := one.add u |>.add a1
  let q_sub_v := q.sub v
  let num_lam := (b1.mul q).sub (v.mul one_u_a1)
  let v_sq := v.sq
  let u_a1 := u.add a1
  let u_sq := u.sq
  let lam := (q_sub_v.mul num_lam).divPos v_sq
  let cD := (one.add a1).divPos u_a1
  let c1 := cD.mul (u.sub (a1.mul one_u_a1))
  let kappa := c1.add (((lam.mul s).mul (u.sub a1)).divPos u_a1)
  let C := (s.mul kappa).divPos (lam.mul u_sq)
  let K := s.mul ((one.add (cD.divPos lam)).add (s.divPos u_a1))
  let t := s.mul ((one.divPos w).add (one.divPos q))
  let pratio := QBox.pt (pf / (1 - pf))
  let theta := ((pratio.mul lam).mul w).divPos (q.mul (one.add a2))
  let margin2 := (two.sub theta).sub t
  let cond7 := ((theta.mul (C.sub one)).mul margin2).sub (one.sub theta).sq
  decide (0 < u.lo) &&
  decide (0 < v.lo) &&
  decide (0 < w.lo) &&
  decide (0 < q.lo) &&
  decide (0 ≤ a1f) &&
  decide (0 ≤ b1.lo) &&
  decide (0 ≤ a2.lo) &&
  decide (0 < pf) &&
  decide (pf < 1) &&
  decide (0 < u_a1.lo) &&
  decide (0 < q_sub_v.lo) &&
  decide (0 < num_lam.lo) &&
  decide (0 < v_sq.lo) &&
  decide (0 < u_sq.lo) &&
  decide (0 < lam.lo) &&
  decide (0 < (one.add a2).lo) &&
  decide (0 < (C.sub one).lo) &&
  decide (0 < (t.sub one).lo) &&
  decide (0 < ((theta.mul K).sub w).lo) &&
  decide (0 < ((w.mul (one.sub (s.divPos q))).sub (theta.mul s)).lo) &&
  decide (0 < margin2.lo) &&
  decide (0 < cond7.lo)

/-- Soundness of `checkValidQ`: if the rational box checker returns `true`, then every real point
`(uR, vR, wR, qR)` inside the box satisfies `ValidR`. -/
theorem checkValidQ_sound {u v w q : QBox} {a1f pf : ℚ}
    (hcheck : checkValidQ u v w q a1f pf = true)
    {uR vR wR qR : ℝ}
    (hu : u.mem uR) (hv : v.mem vR) (hw : w.mem wR) (hq : q.mem qR) :
    ValidR uR vR wR qR (a1f : ℝ) (pf : ℝ) := by
  unfold checkValidQ at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0, hv0⟩, hw0⟩, hq0⟩, ha10⟩, hb10⟩, ha20⟩, hp0⟩, hp1⟩,
      hua10⟩, hqv0⟩, hnum0⟩, hvsq0⟩, husq0⟩, hlam0⟩, ha210⟩, hC10⟩, ht10⟩, hK0⟩, h60⟩, hm20⟩, h70⟩
  have hone : (QBox.pt 1).mem (1 : ℝ) := by simpa using QBox.mem_pt (1 : ℚ)
  have htwo : (QBox.pt 2).mem (2 : ℝ) := by simpa using QBox.mem_pt (2 : ℚ)
  have ha1 : (QBox.pt a1f).mem (a1f : ℝ) := QBox.mem_pt a1f
  have hpr : (QBox.pt (pf / (1 - pf))).mem ((pf : ℝ) / (1 - (pf : ℝ))) := by
    have := QBox.mem_pt (pf / (1 - pf))
    simpa [Rat.cast_div, Rat.cast_sub, Rat.cast_one] using this
  have h_b1 := QBox.mem_sub (QBox.mem_sub (QBox.mem_sub (QBox.mem_sub hq hone) hu) hv) ha1
  have h_a2 := QBox.mem_sub (QBox.mem_sub hq hone) hw
  have h_s := QBox.mem_sub (QBox.mem_sub (QBox.mem_sub hq hone) hu) ha1
  have h_one_u_a1 := QBox.mem_add (QBox.mem_add hone hu) ha1
  have h_q_sub_v := QBox.mem_sub hq hv
  have h_num_lam := QBox.mem_sub (QBox.mem_mul h_b1 hq) (QBox.mem_mul hv h_one_u_a1)
  have h_v_sq := QBox.mem_sq hv
  have h_u_a1 := QBox.mem_add hu ha1
  have h_u_sq := QBox.mem_sq hu
  have h_lam := QBox.mem_divPos (QBox.mem_mul h_q_sub_v h_num_lam) h_v_sq hvsq0
  have h_cD := QBox.mem_divPos (QBox.mem_add hone ha1) h_u_a1 hua10
  have h_c1 := QBox.mem_mul h_cD (QBox.mem_sub hu (QBox.mem_mul ha1 h_one_u_a1))
  have h_kappa := QBox.mem_add h_c1
    (QBox.mem_divPos (QBox.mem_mul (QBox.mem_mul h_lam h_s) (QBox.mem_sub hu ha1)) h_u_a1 hua10)
  have h_lam_usq_lo : 0 < (((q.sub v).mul ((q.sub (QBox.pt 1) |>.sub u |>.sub v |>.sub (QBox.pt a1f)).mul q |>.sub (v.mul ((QBox.pt 1).add u |>.add (QBox.pt a1f))))).divPos v.sq |>.mul u.sq).lo := by
    unfold QBox.mul
    have h1 : 0 < (((q.sub v).mul (((q.sub (QBox.pt 1)).sub u |>.sub v |>.sub (QBox.pt a1f)).mul q |>.sub (v.mul (((QBox.pt 1).add u).add (QBox.pt a1f))))).divPos v.sq).lo := hlam0
    have h2 : 0 < u.sq.lo := husq0
    have h1_le : (((q.sub v).mul (((q.sub (QBox.pt 1)).sub u |>.sub v |>.sub (QBox.pt a1f)).mul q |>.sub (v.mul (((QBox.pt 1).add u).add (QBox.pt a1f))))).divPos v.sq).lo ≤
        (((q.sub v).mul (((q.sub (QBox.pt 1)).sub u |>.sub v |>.sub (QBox.pt a1f)).mul q |>.sub (v.mul (((QBox.pt 1).add u).add (QBox.pt a1f))))).divPos v.sq).hi := by
      have : ((((q.sub v).mul (((q.sub (QBox.pt 1)).sub u |>.sub v |>.sub (QBox.pt a1f)).mul q |>.sub (v.mul (((QBox.pt 1).add u).add (QBox.pt a1f))))).divPos v.sq).lo : ℝ) ≤
          ((((q.sub v).mul (((q.sub (QBox.pt 1)).sub u |>.sub v |>.sub (QBox.pt a1f)).mul q |>.sub (v.mul (((QBox.pt 1).add u).add (QBox.pt a1f))))).divPos v.sq).hi : ℝ) :=
        le_trans h_lam.1 h_lam.2
      exact_mod_cast this
    have h2_le : u.sq.lo ≤ u.sq.hi := by
      have : (u.sq.lo : ℝ) ≤ (u.sq.hi : ℝ) := le_trans h_u_sq.1 h_u_sq.2
      exact_mod_cast this
    simp only [lt_min_iff]
    exact ⟨⟨mul_pos h1 h2, mul_pos h1 (lt_of_lt_of_le h2 h2_le)⟩,
           ⟨mul_pos (lt_of_lt_of_le h1 h1_le) h2, mul_pos (lt_of_lt_of_le h1 h1_le) (lt_of_lt_of_le h2 h2_le)⟩⟩
  have h_q_a2_lo : 0 < (q.mul ((QBox.pt 1).add ((q.sub (QBox.pt 1)).sub w))).lo := by
    unfold QBox.mul
    have hq_le : q.lo ≤ q.hi := by
      have : (q.lo : ℝ) ≤ (q.hi : ℝ) := le_trans hq.1 hq.2
      exact_mod_cast this
    have ha2_le : ((QBox.pt 1).add ((q.sub (QBox.pt 1)).sub w)).lo ≤
        ((QBox.pt 1).add ((q.sub (QBox.pt 1)).sub w)).hi := by
      have : (((QBox.pt 1).add ((q.sub (QBox.pt 1)).sub w)).lo : ℝ) ≤
          (((QBox.pt 1).add ((q.sub (QBox.pt 1)).sub w)).hi : ℝ) :=
        le_trans (QBox.mem_add hone h_a2).1 (QBox.mem_add hone h_a2).2
      exact_mod_cast this
    simp only [lt_min_iff]
    exact ⟨⟨mul_pos hq0 ha210, mul_pos hq0 (lt_of_lt_of_le ha210 ha2_le)⟩,
           ⟨mul_pos (lt_of_lt_of_le hq0 hq_le) ha210, mul_pos (lt_of_lt_of_le hq0 hq_le) (lt_of_lt_of_le ha210 ha2_le)⟩⟩
  have h_C := QBox.mem_divPos (QBox.mem_mul h_s h_kappa) (QBox.mem_mul h_lam h_u_sq) h_lam_usq_lo
  have h_K := QBox.mem_mul h_s
    (QBox.mem_add (QBox.mem_add hone (QBox.mem_divPos h_cD h_lam hlam0))
      (QBox.mem_divPos h_s h_u_a1 hua10))
  have h_t := QBox.mem_mul h_s
    (QBox.mem_add (QBox.mem_divPos hone hw hw0) (QBox.mem_divPos hone hq hq0))
  have h_theta := QBox.mem_divPos (QBox.mem_mul (QBox.mem_mul hpr h_lam) hw)
    (QBox.mem_mul hq (QBox.mem_add hone h_a2)) h_q_a2_lo
  have h_C1 := QBox.mem_sub h_C hone
  have h_t1 := QBox.mem_sub h_t hone
  have h_K_cond := QBox.mem_sub (QBox.mem_mul h_theta h_K) hw
  have h_6_cond := QBox.mem_sub (QBox.mem_mul hw (QBox.mem_sub hone (QBox.mem_divPos h_s hq hq0)))
    (QBox.mem_mul h_theta h_s)
  have h_m2 := QBox.mem_sub (QBox.mem_sub htwo h_theta) h_t
  have h_7 := QBox.mem_sub (QBox.mem_mul (QBox.mem_mul h_theta h_C1) h_m2)
    (QBox.mem_sq (QBox.mem_sub hone h_theta))
  unfold ValidR
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by exact_mod_cast hu0) hu.1
  · exact lt_of_lt_of_le (by exact_mod_cast hv0) hv.1
  · exact lt_of_lt_of_le (by exact_mod_cast hw0) hw.1
  · exact lt_of_lt_of_le (by exact_mod_cast hq0) hq.1
  · exact_mod_cast ha10
  · exact le_trans (by exact_mod_cast hb10) h_b1.1
  · exact le_trans (by exact_mod_cast ha20) h_a2.1
  · exact_mod_cast hp0
  · exact_mod_cast hp1
  · simpa [sq] using lt_of_lt_of_le (by exact_mod_cast hlam0) h_lam.1
  · exact lt_of_lt_of_le (by exact_mod_cast hnum0) h_num_lam.1
  · exact sub_pos.mp (by simpa only [sq, mul_assoc] using lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr hC10) h_C1.1)
  · exact sub_pos.mp (lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr ht10) h_t1.1)
  · exact sub_pos.mp (by simpa only [sq] using lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr hK0) h_K_cond.1)
  · exact sub_pos.mp (by simpa only [sq] using lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr h60) h_6_cond.1)
  · simpa only [sq] using lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr hm20) h_m2.1
  · exact sub_pos.mp (by simpa only [sq, mul_assoc] using lt_of_lt_of_le ((Rat.cast_pos (K := ℝ)).mpr h70) h_7.1)

end RationalIntervals

section PowerAndMonotonicity

/-- Real `129/100`-power enclosure from exact rational `100`th/`129`th power bounds. -/
theorem rpow_129_100_ge {x : ℝ} {lo a : ℚ}
    (hlo : 0 ≤ lo) (ha : 0 < a) (hx : (a : ℝ) ≤ x)
    (hpow : lo ^ 100 ≤ a ^ 129) :
    (lo : ℝ) ≤ x ^ ((129 : ℝ) / 100) := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hxR : (0 : ℝ) ≤ x := le_trans (le_of_lt haR) hx
  have h1 : (lo : ℝ) ^ (100 : ℕ) ≤ (a : ℝ) ^ (129 : ℕ) := by exact_mod_cast hpow
  have h2 : (a : ℝ) ^ (129 : ℕ) ≤ x ^ (129 : ℕ) := pow_le_pow_left₀ (le_of_lt haR) hx 129
  have h3 : (lo : ℝ) ^ (100 : ℕ) ≤ (x ^ ((129 : ℝ) / 100)) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ ((129 : ℝ) / 100)) 100, ← Real.rpow_mul hxR]
    norm_num
    exact le_trans h1 h2
  exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (Real.rpow_nonneg hxR _) h3

/-- Upper `129/100`-power enclosure from exact rational `100`th/`129`th power bounds. -/
theorem rpow_129_100_le {x : ℝ} {hi b : ℚ}
    (hhi : 0 ≤ hi) (_hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx : x ≤ (b : ℝ))
    (hpow : b ^ 129 ≤ hi ^ 100) :
    x ^ ((129 : ℝ) / 100) ≤ (hi : ℝ) := by
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  have h1 : x ^ (129 : ℕ) ≤ (b : ℝ) ^ (129 : ℕ) := pow_le_pow_left₀ hx0 hx 129
  have h2 : (b : ℝ) ^ (129 : ℕ) ≤ (hi : ℝ) ^ (100 : ℕ) := by exact_mod_cast hpow
  have h3 : (x ^ ((129 : ℝ) / 100)) ^ (100 : ℕ) ≤ (hi : ℝ) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ ((129 : ℝ) / 100)) 100, ← Real.rpow_mul hx0]
    norm_num
    exact le_trans h1 h2
  exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) hhiR h3

/-- Interval `129/100`-power enclosure from endpoint bounds. -/
theorem rpow_129_100_mem {x : ℝ} {a b lo hi : ℚ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (ha : 0 < a) (hb : 0 ≤ b)
    (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hpow_lo : lo ^ 100 ≤ a ^ 129) (hpow_hi : b ^ 129 ≤ hi ^ 100) :
    QBox.mem (x ^ ((129 : ℝ) / 100)) ⟨lo, hi⟩ :=
  ⟨rpow_129_100_ge hlo ha hxa hpow_lo,
   rpow_129_100_le hhi hb (le_trans (by exact_mod_cast le_of_lt ha) hxa) hxb hpow_hi⟩

/-- Helper turning a cleared-denominator `ℕ` inequality into `(p1/q1)^100 ≤ (p2/q2)^129`. -/
theorem rat_pow100_le_pow129 (p1 q1 p2 q2 : ℕ) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 ^ 100 * q2 ^ 129 ≤ p2 ^ 129 * q1 ^ 100) :
    ((p1 : ℚ) / (q1 : ℚ)) ^ 100 ≤ ((p2 : ℚ) / (q2 : ℚ)) ^ 129 := by
  have hq1q : (0 : ℚ) < (q1 : ℚ) ^ 100 := by positivity
  have hq2q : (0 : ℚ) < (q2 : ℚ) ^ 129 := by positivity
  rw [div_pow, div_pow, div_le_div_iff₀ hq1q hq2q]
  exact_mod_cast h

/-- Helper turning a cleared-denominator `ℕ` inequality into `(p2/q2)^129 ≤ (p1/q1)^100`. -/
theorem rat_pow129_le_pow100 (p2 q2 p1 q1 : ℕ) (hq2 : 0 < q2) (hq1 : 0 < q1)
    (h : p2 ^ 129 * q1 ^ 100 ≤ p1 ^ 100 * q2 ^ 129) :
    ((p2 : ℚ) / (q2 : ℚ)) ^ 129 ≤ ((p1 : ℚ) / (q1 : ℚ)) ^ 100 := by
  have hq2q : (0 : ℚ) < (q2 : ℚ) ^ 129 := by positivity
  have hq1q : (0 : ℚ) < (q1 : ℚ) ^ 100 := by positivity
  rw [div_pow, div_pow, div_le_div_iff₀ hq2q hq1q]
  exact_mod_cast h

/-- Monotonicity of a linear fractional function `(a*m + b) / (c*m + d)` on `[m_lo, m_hi]`. -/
theorem lft_mem_bounded (a b c d m_lo m_hi m : ℕ) (lo_q hi_q : ℚ)
    (hlo : m_lo ≤ m) (hhi : m ≤ m_hi) (hd : 0 < c * m_lo + d)
    (hlo1 : lo_q ≤ (a * m_lo + b : ℚ) / (c * m_lo + d : ℚ))
    (hlo2 : lo_q ≤ (a * m_hi + b : ℚ) / (c * m_hi + d : ℚ))
    (hhi1 : (a * m_lo + b : ℚ) / (c * m_lo + d : ℚ) ≤ hi_q)
    (hhi2 : (a * m_hi + b : ℚ) / (c * m_hi + d : ℚ) ≤ hi_q) :
    (lo_q : ℝ) ≤ ((a * m + b : ℝ) / (c * m + d : ℝ)) ∧
    ((a * m + b : ℝ) / (c * m + d : ℝ)) ≤ (hi_q : ℝ) := by
  have hdm_lo : (0 : ℝ) < (c * m_lo + d : ℝ) := by exact_mod_cast hd
  have hdm : (0 : ℝ) < (c * m + d : ℝ) := by
    have : c * m_lo + d ≤ c * m + d := by gcongr
    exact_mod_cast lt_of_lt_of_le hd this
  have hdm_hi : (0 : ℝ) < (c * m_hi + d : ℝ) := by
    have hlmh : m_lo ≤ m_hi := le_trans hlo hhi
    have : c * m_lo + d ≤ c * m_hi + d := by gcongr
    exact_mod_cast lt_of_lt_of_le hd this
  have hloR : (m_lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
  have hhiR : (m : ℝ) ≤ (m_hi : ℝ) := by exact_mod_cast hhi
  have hlo1R : (lo_q : ℝ) ≤ (a * m_lo + b : ℝ) / (c * m_lo + d : ℝ) := by
    have : (lo_q : ℝ) ≤ (((a * m_lo + b : ℚ) / (c * m_lo + d : ℚ) : ℚ) : ℝ) := by exact_mod_cast hlo1
    simpa using this
  have hlo2R : (lo_q : ℝ) ≤ (a * m_hi + b : ℝ) / (c * m_hi + d : ℝ) := by
    have : (lo_q : ℝ) ≤ (((a * m_hi + b : ℚ) / (c * m_hi + d : ℚ) : ℚ) : ℝ) := by exact_mod_cast hlo2
    simpa using this
  have hhi1R : (a * m_lo + b : ℝ) / (c * m_lo + d : ℝ) ≤ (hi_q : ℝ) := by
    have : (((a * m_lo + b : ℚ) / (c * m_lo + d : ℚ) : ℚ) : ℝ) ≤ (hi_q : ℝ) := by exact_mod_cast hhi1
    simpa using this
  have hhi2R : (a * m_hi + b : ℝ) / (c * m_hi + d : ℝ) ≤ (hi_q : ℝ) := by
    have : (((a * m_hi + b : ℚ) / (c * m_hi + d : ℚ) : ℚ) : ℝ) ≤ (hi_q : ℝ) := by exact_mod_cast hhi2
    simpa using this
  by_cases hdet : (b : ℝ) * c ≤ (a : ℝ) * d
  · constructor
    · exact le_trans hlo1R ((div_le_div_iff₀ hdm_lo hdm).mpr (by nlinarith))
    · exact le_trans ((div_le_div_iff₀ hdm hdm_hi).mpr (by nlinarith)) hhi2R
  · have hdet' : (a : ℝ) * d ≤ (b : ℝ) * c := le_of_not_ge hdet
    constructor
    · exact le_trans hlo2R ((div_le_div_iff₀ hdm_hi hdm).mpr (by nlinarith))
    · exact le_trans ((div_le_div_iff₀ hdm hdm_lo).mpr (by nlinarith)) hhi1R

/-- Monotonicity of `(a*m + b) / (c*m + d)` on the infinite ray `[m_lo, ∞)`. -/
theorem lft_mem_unbounded (a b c d m_lo m : ℕ) (lo_q hi_q : ℚ)
    (hlo : m_lo ≤ m) (hc : 0 < c) (hd : 0 < c * m_lo + d)
    (hlo1 : lo_q ≤ (a * m_lo + b : ℚ) / (c * m_lo + d : ℚ))
    (hlo2 : lo_q ≤ (a : ℚ) / (c : ℚ))
    (hhi1 : (a * m_lo + b : ℚ) / (c * m_lo + d : ℚ) ≤ hi_q)
    (hhi2 : (a : ℚ) / (c : ℚ) ≤ hi_q) :
    (lo_q : ℝ) ≤ ((a * m + b : ℝ) / (c * m + d : ℝ)) ∧
    ((a * m + b : ℝ) / (c * m + d : ℝ)) ≤ (hi_q : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hdm_lo : (0 : ℝ) < (c * m_lo + d : ℝ) := by exact_mod_cast hd
  have hdm : (0 : ℝ) < (c * m + d : ℝ) := by
    have : c * m_lo + d ≤ c * m + d := by gcongr
    exact_mod_cast lt_of_lt_of_le hd this
  have hloR : (m_lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
  have hlo1R : (lo_q : ℝ) ≤ (a * m_lo + b : ℝ) / (c * m_lo + d : ℝ) := by
    have : (lo_q : ℝ) ≤ (((a * m_lo + b : ℚ) / (c * m_lo + d : ℚ) : ℚ) : ℝ) := by exact_mod_cast hlo1
    simpa using this
  have hlo2R : (lo_q : ℝ) ≤ (a : ℝ) / (c : ℝ) := by
    have : (lo_q : ℝ) ≤ (((a : ℚ) / (c : ℚ) : ℚ) : ℝ) := by exact_mod_cast hlo2
    simpa using this
  have hhi1R : (a * m_lo + b : ℝ) / (c * m_lo + d : ℝ) ≤ (hi_q : ℝ) := by
    have : (((a * m_lo + b : ℚ) / (c * m_lo + d : ℚ) : ℚ) : ℝ) ≤ (hi_q : ℝ) := by exact_mod_cast hhi1
    simpa using this
  have hhi2R : (a : ℝ) / (c : ℝ) ≤ (hi_q : ℝ) := by
    have : (((a : ℚ) / (c : ℚ) : ℚ) : ℝ) ≤ (hi_q : ℝ) := by exact_mod_cast hhi2
    simpa using this
  by_cases hdet : (b : ℝ) * c ≤ (a : ℝ) * d
  · constructor
    · exact le_trans hlo1R ((div_le_div_iff₀ hdm_lo hdm).mpr (by nlinarith))
    · exact le_trans ((div_le_div_iff₀ hdm hcR).mpr (by nlinarith)) hhi2R
  · have hdet' : (a : ℝ) * d ≤ (b : ℝ) * c := le_of_not_ge hdet
    constructor
    · exact le_trans hlo2R ((div_le_div_iff₀ hcR hdm).mpr (by nlinarith))
    · exact le_trans ((div_le_div_iff₀ hdm hdm_lo).mpr (by nlinarith)) hhi1R

/-- Cancellation of `c = 97/100` for any `k, k1 ≥ 2`. -/
theorem W_div_W (k k1 : ℕ) (hk : 2 ≤ k) (hk1 : 2 ≤ k1) :
    W k / W k1 = ((k : ℝ) / (k1 : ℝ)) ^ ((129 : ℝ) / 100) := by
  have hk_ne : ¬ k ≤ 1 := by omega
  have hk1_ne : ¬ k1 ≤ 1 := by omega
  simp only [W, hk_ne, hk1_ne, ite_false]
  rw [mul_div_mul_left _ _ (by norm_num : (97 / 100 : ℝ) ≠ 0)]
  rw [← Real.div_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg k1)]

end PowerAndMonotonicity


section BaseCases

/-- Step 1: Base case `K = 1` (`N = 0`). -/
theorem base_K1 : W 1 = 1 ∧ (97 / 100 : ℝ) * (1 : ℝ) ^ ((129 : ℝ) / 100) ≤ W 1 := by
  simp [W]; norm_num

/-- Step 2: Base case `K = 2` (`N = 1`, silver composition):
`b_s = W 2 - 2` satisfies `0 ≤ b_s` and `b_s * W 2 ≤ 1`. -/
theorem base_K2 :
    let b_s := W 2 - 2
    0 ≤ b_s ∧ b_s * W 2 ≤ 1 := by
  have hW2 : W 2 = (97 / 100 : ℝ) * (2 : ℝ) ^ ((129 : ℝ) / 100) := by
    simp [W]
  have hmem := rpow_129_100_mem (x := (2 : ℝ)) (a := (2 / 1 : ℚ)) (b := (2 / 1 : ℚ))
    (lo := (24452 / 10000 : ℚ)) (hi := (24453 / 10000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (rat_pow100_le_pow129 24452 10000 2 1 (by norm_num) (by norm_num) (by norm_num))
    (rat_pow129_le_pow100 2 1 24453 10000 (by norm_num) (by norm_num) (by norm_num))
  rw [hW2]
  rcases hmem with ⟨hlo, hhi⟩
  push_cast at hlo hhi
  constructor <;> nlinarith

end BaseCases

section SmallCases

private theorem small_K3 :
    ValidR (W 1 / W 1) (W 1 / W 1) (W 2 / W 1) (W 3 / W 1)
      ((3 / 25 : ℚ) : ℝ) ((27 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 1) (⟨1, 1⟩) := by simp [W, QBox.mem]
  have hv : QBox.mem (W 1 / W 1) (⟨1, 1⟩) := by simp [W, QBox.mem]
  have hw : QBox.mem (W 2 / W 1) (⟨(592961 / 250000 : ℚ), (2371941 / 1000000 : ℚ)⟩) := by
    have hW : W 2 / W 1 = (97 / 100 : ℝ) * (2 : ℝ) ^ ((129 : ℝ) / 100) := by
      simp [W]
    rw [hW]
    have hm := rpow_129_100_mem (x := (2 : ℝ)) (a := (2 / 1 : ℚ)) (b := (2 / 1 : ℚ))
      (lo := (24452 / 10000 : ℚ)) (hi := (24453 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 24452 10000 2 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 1 24453 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hq : QBox.mem (W 3 / W 1) (⟨(800347 / 200000 : ℚ), (500229 / 125000 : ℚ)⟩) := by
    have hW : W 3 / W 1 = (97 / 100 : ℝ) * (3 : ℝ) ^ ((129 : ℝ) / 100) := by
      simp [W]
    rw [hW]
    have hm := rpow_129_100_mem (x := (3 : ℝ)) (a := (3 / 1 : ℚ)) (b := (3 / 1 : ℚ))
      (lo := (41255 / 10000 : ℚ)) (hi := (41256 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 41255 10000 3 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 1 41256 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K4 :
    ValidR (W 1 / W 1) (W 2 / W 1) (W 3 / W 1) (W 4 / W 1)
      ((11 / 50 : ℚ) : ℝ) ((11 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 1) (⟨1, 1⟩) := by simp [W, QBox.mem]
  have hv : QBox.mem (W 2 / W 1) (⟨(592961 / 250000 : ℚ), (2371941 / 1000000 : ℚ)⟩) := by
    have hW : W 2 / W 1 = (97 / 100 : ℝ) * (2 : ℝ) ^ ((129 : ℝ) / 100) := by
      simp [W]
    rw [hW]
    have hm := rpow_129_100_mem (x := (2 : ℝ)) (a := (2 / 1 : ℚ)) (b := (2 / 1 : ℚ))
      (lo := (24452 / 10000 : ℚ)) (hi := (24453 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 24452 10000 2 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 1 24453 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hw : QBox.mem (W 3 / W 1) (⟨(800347 / 200000 : ℚ), (500229 / 125000 : ℚ)⟩) := by
    have hW : W 3 / W 1 = (97 / 100 : ℝ) * (3 : ℝ) ^ ((129 : ℝ) / 100) := by
      simp [W]
    rw [hW]
    have hm := rpow_129_100_mem (x := (3 : ℝ)) (a := (3 / 1 : ℚ)) (b := (3 / 1 : ℚ))
      (lo := (41255 / 10000 : ℚ)) (hi := (41256 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 41255 10000 3 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 1 41256 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hq : QBox.mem (W 4 / W 1) (⟨(5799921 / 1000000 : ℚ), (2900009 / 500000 : ℚ)⟩) := by
    have hW : W 4 / W 1 = (97 / 100 : ℝ) * (4 : ℝ) ^ ((129 : ℝ) / 100) := by
      simp [W]
    rw [hW]
    have hm := rpow_129_100_mem (x := (4 : ℝ)) (a := (4 / 1 : ℚ)) (b := (4 / 1 : ℚ))
      (lo := (59793 / 10000 : ℚ)) (hi := (59794 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 59793 10000 4 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 1 59794 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K5 :
    ValidR (W 1 / W 2) (W 2 / W 2) (W 3 / W 2) (W 5 / W 2)
      ((83 / 1000 : ℚ) : ℝ) ((27 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 2) (⟨(4089 / 9700 : ℚ), (409 / 970 : ℚ)⟩) := by
    have hW : W 1 / W 2 = (100 / 97 : ℝ) * ((1 : ℝ) / (2 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 2 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (2 : ℝ)) (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ))
      (lo := (4089 / 10000 : ℚ)) (hi := (4090 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 4089 10000 1 2 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 2 4090 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 2 / W 2) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 2 2 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (2 : ℝ)) (a := (2 / 2 : ℚ)) (b := (2 / 2 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 2 2 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 2 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 3 / W 2) (⟨16871 / 10000, 16872 / 10000⟩) := by
    rw [W_div_W 3 2 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (3 : ℝ) / (2 : ℝ)) (a := (3 / 2 : ℚ)) (b := (3 / 2 : ℚ))
      (lo := (16871 / 10000 : ℚ)) (hi := (16872 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 16871 10000 3 2 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 2 16872 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 5 / W 2) (⟨32609 / 10000, 32610 / 10000⟩) := by
    rw [W_div_W 5 2 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (5 : ℝ) / (2 : ℝ)) (a := (5 / 2 : ℚ)) (b := (5 / 2 : ℚ))
      (lo := (32609 / 10000 : ℚ)) (hi := (32610 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 32609 10000 5 2 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 2 32610 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K6 :
    ValidR (W 1 / W 3) (W 2 / W 3) (W 3 / W 3) (W 6 / W 3)
      ((6 / 125 : ℚ) : ℝ) ((21 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 3) (⟨(2423 / 9700 : ℚ), (606 / 2425 : ℚ)⟩) := by
    have hW : W 1 / W 3 = (100 / 97 : ℝ) * ((1 : ℝ) / (3 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 3 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (3 : ℝ)) (a := (1 / 3 : ℚ)) (b := (1 / 3 : ℚ))
      (lo := (2423 / 10000 : ℚ)) (hi := (2424 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 2423 10000 1 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 3 2424 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 2 / W 3) (⟨5927 / 10000, 5928 / 10000⟩) := by
    rw [W_div_W 2 3 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (3 : ℝ)) (a := (2 / 3 : ℚ)) (b := (2 / 3 : ℚ))
      (lo := (5927 / 10000 : ℚ)) (hi := (5928 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 5927 10000 2 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 3 5928 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 3 / W 3) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 3 3 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (3 : ℝ) / (3 : ℝ)) (a := (3 / 3 : ℚ)) (b := (3 / 3 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 3 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 3 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 6 / W 3) (⟨24452 / 10000, 24453 / 10000⟩) := by
    rw [W_div_W 6 3 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (6 : ℝ) / (3 : ℝ)) (a := (6 / 3 : ℚ)) (b := (6 / 3 : ℚ))
      (lo := (24452 / 10000 : ℚ)) (hi := (24453 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 24452 10000 6 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 3 24453 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K7 :
    ValidR (W 1 / W 3) (W 3 / W 3) (W 4 / W 3) (W 7 / W 3)
      ((59 / 1000 : ℚ) : ℝ) ((27 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 3) (⟨(2423 / 9700 : ℚ), (606 / 2425 : ℚ)⟩) := by
    have hW : W 1 / W 3 = (100 / 97 : ℝ) * ((1 : ℝ) / (3 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 3 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 3), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (3 : ℝ)) (a := (1 / 3 : ℚ)) (b := (1 / 3 : ℚ))
      (lo := (2423 / 10000 : ℚ)) (hi := (2424 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 2423 10000 1 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 3 2424 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 3 / W 3) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 3 3 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (3 : ℝ) / (3 : ℝ)) (a := (3 / 3 : ℚ)) (b := (3 / 3 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 3 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 3 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 4 / W 3) (⟨14493 / 10000, 14494 / 10000⟩) := by
    rw [W_div_W 4 3 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (4 : ℝ) / (3 : ℝ)) (a := (4 / 3 : ℚ)) (b := (4 / 3 : ℚ))
      (lo := (14493 / 10000 : ℚ)) (hi := (14494 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 14493 10000 4 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 3 14494 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 7 / W 3) (⟨29832 / 10000, 29833 / 10000⟩) := by
    rw [W_div_W 7 3 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (7 : ℝ) / (3 : ℝ)) (a := (7 / 3 : ℚ)) (b := (7 / 3 : ℚ))
      (lo := (29832 / 10000 : ℚ)) (hi := (29833 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 29832 10000 7 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 3 29833 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K8 :
    ValidR (W 1 / W 4) (W 3 / W 4) (W 4 / W 4) (W 8 / W 4)
      ((41 / 1000 : ℚ) : ℝ) ((23 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 4) (⟨(418 / 2425 : ℚ), (1673 / 9700 : ℚ)⟩) := by
    have hW : W 1 / W 4 = (100 / 97 : ℝ) * ((1 : ℝ) / (4 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 4 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (4 : ℝ)) (a := (1 / 4 : ℚ)) (b := (1 / 4 : ℚ))
      (lo := (1672 / 10000 : ℚ)) (hi := (1673 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 3 / W 4) (⟨6899 / 10000, 6900 / 10000⟩) := by
    rw [W_div_W 3 4 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (3 : ℝ) / (4 : ℝ)) (a := (3 / 4 : ℚ)) (b := (3 / 4 : ℚ))
      (lo := (6899 / 10000 : ℚ)) (hi := (6900 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 6899 10000 3 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 4 6900 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 4 / W 4) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 4 4 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (4 : ℝ) / (4 : ℝ)) (a := (4 / 4 : ℚ)) (b := (4 / 4 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 4 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 4 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 8 / W 4) (⟨24452 / 10000, 24453 / 10000⟩) := by
    rw [W_div_W 8 4 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (8 : ℝ) / (4 : ℝ)) (a := (8 / 4 : ℚ)) (b := (8 / 4 : ℚ))
      (lo := (24452 / 10000 : ℚ)) (hi := (24453 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 24452 10000 8 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 4 24453 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K9 :
    ValidR (W 1 / W 4) (W 4 / W 4) (W 5 / W 4) (W 9 / W 4)
      ((23 / 500 : ℚ) : ℝ) ((13 / 50 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 4) (⟨(418 / 2425 : ℚ), (1673 / 9700 : ℚ)⟩) := by
    have hW : W 1 / W 4 = (100 / 97 : ℝ) * ((1 : ℝ) / (4 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 4 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (4 : ℝ)) (a := (1 / 4 : ℚ)) (b := (1 / 4 : ℚ))
      (lo := (1672 / 10000 : ℚ)) (hi := (1673 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 4 / W 4) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 4 4 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (4 : ℝ) / (4 : ℝ)) (a := (4 / 4 : ℚ)) (b := (4 / 4 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 4 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 4 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 5 / W 4) (⟨13335 / 10000, 13336 / 10000⟩) := by
    rw [W_div_W 5 4 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (5 : ℝ) / (4 : ℝ)) (a := (5 / 4 : ℚ)) (b := (5 / 4 : ℚ))
      (lo := (13335 / 10000 : ℚ)) (hi := (13336 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 4 13336 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 9 / W 4) (⟨28465 / 10000, 28466 / 10000⟩) := by
    rw [W_div_W 9 4 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (9 : ℝ) / (4 : ℝ)) (a := (9 / 4 : ℚ)) (b := (9 / 4 : ℚ))
      (lo := (28465 / 10000 : ℚ)) (hi := (28466 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 4 28466 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K10 :
    ValidR (W 1 / W 5) (W 4 / W 5) (W 5 / W 5) (W 10 / W 5)
      ((7 / 200 : ℚ) : ℝ) ((23 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 5) (⟨(627 / 4850 : ℚ), (251 / 1940 : ℚ)⟩) := by
    have hW : W 1 / W 5 = (100 / 97 : ℝ) * ((1 : ℝ) / (5 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 5 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 5), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (5 : ℝ)) (a := (1 / 5 : ℚ)) (b := (1 / 5 : ℚ))
      (lo := (1254 / 10000 : ℚ)) (hi := (1255 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1254 10000 1 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 5 1255 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 4 / W 5) (⟨7498 / 10000, 7499 / 10000⟩) := by
    rw [W_div_W 4 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (4 : ℝ) / (5 : ℝ)) (a := (4 / 5 : ℚ)) (b := (4 / 5 : ℚ))
      (lo := (7498 / 10000 : ℚ)) (hi := (7499 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 7498 10000 4 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 5 7499 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 5 / W 5) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 5 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (5 : ℝ) / (5 : ℝ)) (a := (5 / 5 : ℚ)) (b := (5 / 5 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 5 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 5 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 10 / W 5) (⟨24452 / 10000, 24453 / 10000⟩) := by
    rw [W_div_W 10 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (10 : ℝ) / (5 : ℝ)) (a := (10 / 5 : ℚ)) (b := (10 / 5 : ℚ))
      (lo := (24452 / 10000 : ℚ)) (hi := (24453 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 24452 10000 10 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 5 24453 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K11 :
    ValidR (W 1 / W 5) (W 5 / W 5) (W 6 / W 5) (W 11 / W 5)
      ((19 / 500 : ℚ) : ℝ) ((1 / 4 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 5) (⟨(627 / 4850 : ℚ), (251 / 1940 : ℚ)⟩) := by
    have hW : W 1 / W 5 = (100 / 97 : ℝ) * ((1 : ℝ) / (5 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 5 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 5), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (5 : ℝ)) (a := (1 / 5 : ℚ)) (b := (1 / 5 : ℚ))
      (lo := (1254 / 10000 : ℚ)) (hi := (1255 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1254 10000 1 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 5 1255 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 5 / W 5) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 5 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (5 : ℝ) / (5 : ℝ)) (a := (5 / 5 : ℚ)) (b := (5 / 5 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 5 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 5 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 6 / W 5) (⟨12651 / 10000, 12652 / 10000⟩) := by
    rw [W_div_W 6 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (6 : ℝ) / (5 : ℝ)) (a := (6 / 5 : ℚ)) (b := (6 / 5 : ℚ))
      (lo := (12651 / 10000 : ℚ)) (hi := (12652 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 12651 10000 6 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 5 12652 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 11 / W 5) (⟨27651 / 10000, 27652 / 10000⟩) := by
    rw [W_div_W 11 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (11 : ℝ) / (5 : ℝ)) (a := (11 / 5 : ℚ)) (b := (11 / 5 : ℚ))
      (lo := (27651 / 10000 : ℚ)) (hi := (27652 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 27651 10000 11 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 5 27652 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K12 :
    ValidR (W 1 / W 5) (W 6 / W 5) (W 7 / W 5) (W 12 / W 5)
      ((41 / 1000 : ℚ) : ℝ) ((13 / 50 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 1 / W 5) (⟨(627 / 4850 : ℚ), (251 / 1940 : ℚ)⟩) := by
    have hW : W 1 / W 5 = (100 / 97 : ℝ) * ((1 : ℝ) / (5 : ℝ)) ^ ((129 : ℝ) / 100) := by
      have hd : ¬ 5 ≤ 1 := by omega
      simp only [W, le_rfl, ite_true, hd, ite_false]
      push_cast
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 5), Real.one_rpow]
      field_simp
    rw [hW]
    have hm := rpow_129_100_mem (x := (1 : ℝ) / (5 : ℝ)) (a := (1 / 5 : ℚ)) (b := (1 / 5 : ℚ))
      (lo := (1254 / 10000 : ℚ)) (hi := (1255 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1254 10000 1 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 5 1255 10000 (by norm_num) (by norm_num) (by norm_num))
    unfold QBox.mem at hm ⊢
    rcases hm with ⟨h1, h2⟩
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  have hv : QBox.mem (W 6 / W 5) (⟨12651 / 10000, 12652 / 10000⟩) := by
    rw [W_div_W 6 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (6 : ℝ) / (5 : ℝ)) (a := (6 / 5 : ℚ)) (b := (6 / 5 : ℚ))
      (lo := (12651 / 10000 : ℚ)) (hi := (12652 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 12651 10000 6 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 5 12652 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 7 / W 5) (⟨15434 / 10000, 15435 / 10000⟩) := by
    rw [W_div_W 7 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (7 : ℝ) / (5 : ℝ)) (a := (7 / 5 : ℚ)) (b := (7 / 5 : ℚ))
      (lo := (15434 / 10000 : ℚ)) (hi := (15435 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 15434 10000 7 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 5 15435 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 12 / W 5) (⟨30936 / 10000, 30937 / 10000⟩) := by
    rw [W_div_W 12 5 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (12 : ℝ) / (5 : ℝ)) (a := (12 / 5 : ℚ)) (b := (12 / 5 : ℚ))
      (lo := (30936 / 10000 : ℚ)) (hi := (30937 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 30936 10000 12 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 5 30937 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K13 :
    ValidR (W 2 / W 6) (W 5 / W 6) (W 7 / W 6) (W 13 / W 6)
      ((1 / 20 : ℚ) : ℝ) ((23 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 2 / W 6) (⟨2423 / 10000, 2424 / 10000⟩) := by
    rw [W_div_W 2 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (6 : ℝ)) (a := (2 / 6 : ℚ)) (b := (2 / 6 : ℚ))
      (lo := (2423 / 10000 : ℚ)) (hi := (2424 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 2423 10000 2 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 6 2424 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W 5 / W 6) (⟨7904 / 10000, 7905 / 10000⟩) := by
    rw [W_div_W 5 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (5 : ℝ) / (6 : ℝ)) (a := (5 / 6 : ℚ)) (b := (5 / 6 : ℚ))
      (lo := (7904 / 10000 : ℚ)) (hi := (7905 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 7904 10000 5 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 6 7905 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 7 / W 6) (⟨12200 / 10000, 12201 / 10000⟩) := by
    rw [W_div_W 7 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (7 : ℝ) / (6 : ℝ)) (a := (7 / 6 : ℚ)) (b := (7 / 6 : ℚ))
      (lo := (12200 / 10000 : ℚ)) (hi := (12201 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 12200 10000 7 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 6 12201 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 13 / W 6) (⟨27112 / 10000, 27113 / 10000⟩) := by
    rw [W_div_W 13 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (13 : ℝ) / (6 : ℝ)) (a := (13 / 6 : ℚ)) (b := (13 / 6 : ℚ))
      (lo := (27112 / 10000 : ℚ)) (hi := (27113 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 27112 10000 13 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 6 27113 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K14 :
    ValidR (W 2 / W 6) (W 6 / W 6) (W 8 / W 6) (W 14 / W 6)
      ((11 / 200 : ℚ) : ℝ) ((1 / 4 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 2 / W 6) (⟨2423 / 10000, 2424 / 10000⟩) := by
    rw [W_div_W 2 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (6 : ℝ)) (a := (2 / 6 : ℚ)) (b := (2 / 6 : ℚ))
      (lo := (2423 / 10000 : ℚ)) (hi := (2424 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 2423 10000 2 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 6 2424 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W 6 / W 6) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 6 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (6 : ℝ) / (6 : ℝ)) (a := (6 / 6 : ℚ)) (b := (6 / 6 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 6 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 6 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 8 / W 6) (⟨14493 / 10000, 14494 / 10000⟩) := by
    rw [W_div_W 8 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (8 : ℝ) / (6 : ℝ)) (a := (8 / 6 : ℚ)) (b := (8 / 6 : ℚ))
      (lo := (14493 / 10000 : ℚ)) (hi := (14494 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 14493 10000 8 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 6 14494 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 14 / W 6) (⟨29832 / 10000, 29833 / 10000⟩) := by
    rw [W_div_W 14 6 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (14 : ℝ) / (6 : ℝ)) (a := (14 / 6 : ℚ)) (b := (14 / 6 : ℚ))
      (lo := (29832 / 10000 : ℚ)) (hi := (29833 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 29832 10000 14 6 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 6 29833 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K15 :
    ValidR (W 2 / W 7) (W 6 / W 7) (W 8 / W 7) (W 15 / W 7)
      ((9 / 200 : ℚ) : ℝ) ((23 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 2 / W 7) (⟨1986 / 10000, 1987 / 10000⟩) := by
    rw [W_div_W 2 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (7 : ℝ)) (a := (2 / 7 : ℚ)) (b := (2 / 7 : ℚ))
      (lo := (1986 / 10000 : ℚ)) (hi := (1987 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1986 10000 2 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 7 1987 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W 6 / W 7) (⟨8196 / 10000, 8197 / 10000⟩) := by
    rw [W_div_W 6 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (6 : ℝ) / (7 : ℝ)) (a := (6 / 7 : ℚ)) (b := (6 / 7 : ℚ))
      (lo := (8196 / 10000 : ℚ)) (hi := (8197 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 8196 10000 6 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 7 8197 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 8 / W 7) (⟨11879 / 10000, 11880 / 10000⟩) := by
    rw [W_div_W 8 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (8 : ℝ) / (7 : ℝ)) (a := (8 / 7 : ℚ)) (b := (8 / 7 : ℚ))
      (lo := (11879 / 10000 : ℚ)) (hi := (11880 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 11879 10000 8 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 7 11880 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 15 / W 7) (⟨26728 / 10000, 26729 / 10000⟩) := by
    rw [W_div_W 15 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (15 : ℝ) / (7 : ℝ)) (a := (15 / 7 : ℚ)) (b := (15 / 7 : ℚ))
      (lo := (26728 / 10000 : ℚ)) (hi := (26729 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 26728 10000 15 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 7 26729 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K16 :
    ValidR (W 2 / W 7) (W 7 / W 7) (W 9 / W 7) (W 16 / W 7)
      ((6 / 125 : ℚ) : ℝ) ((1 / 4 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 2 / W 7) (⟨1986 / 10000, 1987 / 10000⟩) := by
    rw [W_div_W 2 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (7 : ℝ)) (a := (2 / 7 : ℚ)) (b := (2 / 7 : ℚ))
      (lo := (1986 / 10000 : ℚ)) (hi := (1987 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1986 10000 2 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 7 1987 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W 7 / W 7) (⟨10000 / 10000, 10000 / 10000⟩) := by
    rw [W_div_W 7 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (7 : ℝ) / (7 : ℝ)) (a := (7 / 7 : ℚ)) (b := (7 / 7 : ℚ))
      (lo := (10000 / 10000 : ℚ)) (hi := (10000 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 10000 10000 7 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 7 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 9 / W 7) (⟨13829 / 10000, 13830 / 10000⟩) := by
    rw [W_div_W 9 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (9 : ℝ) / (7 : ℝ)) (a := (9 / 7 : ℚ)) (b := (9 / 7 : ℚ))
      (lo := (13829 / 10000 : ℚ)) (hi := (13830 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 13829 10000 9 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 7 13830 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 16 / W 7) (⟨29049 / 10000, 29050 / 10000⟩) := by
    rw [W_div_W 16 7 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (16 : ℝ) / (7 : ℝ)) (a := (16 / 7 : ℚ)) (b := (16 / 7 : ℚ))
      (lo := (29049 / 10000 : ℚ)) (hi := (29050 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 29049 10000 16 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 7 29050 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem small_K17 :
    ValidR (W 2 / W 8) (W 7 / W 8) (W 9 / W 8) (W 17 / W 8)
      ((41 / 1000 : ℚ) : ℝ) ((23 / 100 : ℚ) : ℝ) := by
  have hu : QBox.mem (W 2 / W 8) (⟨1672 / 10000, 1673 / 10000⟩) := by
    rw [W_div_W 2 8 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (2 : ℝ) / (8 : ℝ)) (a := (2 / 8 : ℚ)) (b := (2 / 8 : ℚ))
      (lo := (1672 / 10000 : ℚ)) (hi := (1673 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 1672 10000 2 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 8 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W 7 / W 8) (⟨8417 / 10000, 8418 / 10000⟩) := by
    rw [W_div_W 7 8 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (7 : ℝ) / (8 : ℝ)) (a := (7 / 8 : ℚ)) (b := (7 / 8 : ℚ))
      (lo := (8417 / 10000 : ℚ)) (hi := (8418 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 8417 10000 7 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 8 8418 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W 9 / W 8) (⟨11640 / 10000, 11641 / 10000⟩) := by
    rw [W_div_W 9 8 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (9 : ℝ) / (8 : ℝ)) (a := (9 / 8 : ℚ)) (b := (9 / 8 : ℚ))
      (lo := (11640 / 10000 : ℚ)) (hi := (11641 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 11640 10000 9 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 8 11641 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W 17 / W 8) (⟨26441 / 10000, 26442 / 10000⟩) := by
    rw [W_div_W 17 8 (by omega) (by omega)]
    exact rpow_129_100_mem (x := (17 : ℝ) / (8 : ℝ)) (a := (17 / 8 : ℚ)) (b := (17 / 8 : ℚ))
      (lo := (26441 / 10000 : ℚ)) (hi := (26442 / 10000 : ℚ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (rat_pow100_le_pow129 26441 10000 17 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 8 26442 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

end SmallCases

section InfiniteTail

private theorem ray_r0_b0 (m : ℕ) (hlo : 2 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 0) / W (4 * m + 0))
      (W (5 * m + 0) / W (4 * m + 0)) (W (9 * m + 0) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 0 4 0 2 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 0) / W (4 * m + 0)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 0 4 0 2 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 0) / W (4 * m + 0)) ⟨(13335 / 10000 : ℚ), (13336 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 0 4 0 2 m (5 / 4 : ℚ) (5 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 4 13336 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 0) / W (4 * m + 0)) ⟨(28465 / 10000 : ℚ), (28466 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 0 4 0 2 m (9 / 4 : ℚ) (9 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 4 28466 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r0_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 0) / W (4 * m + 0))
      (W (5 * m + 0) / W (4 * m + 0)) (W (9 * m + 0) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  exact ray_r0_b0 m (by omega)

private theorem ray_r1_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 2 2 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(11640 / 10000 : ℚ), (11641 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 2 2 m (9 / 8 : ℚ) (9 / 8 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 11640 10000 9 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 8 11641 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(15080 / 10000 : ℚ), (15081 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 2 2 m (11 / 8 : ℚ) (11 / 8 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 15080 10000 11 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 8 15081 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(30521 / 10000 : ℚ), (30522 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 2 2 m (19 / 8 : ℚ) (19 / 8 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 30521 10000 19 8 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 8 30522 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 3 3 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(11087 / 10000 : ℚ), (11088 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 3 3 m (13 / 12 : ℚ) (13 / 12 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 11087 10000 13 12 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 12 11088 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(14493 / 10000 : ℚ), (14494 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 3 3 m (4 / 3 : ℚ) (4 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14493 10000 4 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 3 14494 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(29832 / 10000 : ℚ), (29833 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 3 3 m (7 / 3 : ℚ) (7 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29832 10000 7 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 3 29833 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 4 4 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10813 / 10000 : ℚ), (10814 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 4 4 m (17 / 16 : ℚ) (17 / 16 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10813 10000 17 16 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 16 10814 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(14201 / 10000 : ℚ), (14202 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 4 4 m (21 / 16 : ℚ) (21 / 16 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14201 10000 21 16 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 16 14202 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(29489 / 10000 : ℚ), (29490 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 4 4 m (37 / 16 : ℚ) (37 / 16 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29489 10000 37 16 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 16 29490 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 5 5 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10649 / 10000 : ℚ), (10650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 5 5 m (21 / 20 : ℚ) (21 / 20 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10649 10000 21 20 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 20 10650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(14027 / 10000 : ℚ), (14028 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 5 5 m (13 / 10 : ℚ) (13 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14027 10000 13 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 10 14028 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(29283 / 10000 : ℚ), (29284 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 5 5 m (23 / 10 : ℚ) (23 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29283 10000 23 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 10 29284 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 6 6 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10540 / 10000 : ℚ), (10541 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 6 6 m (25 / 24 : ℚ) (25 / 24 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10540 10000 25 24 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 24 10541 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13911 / 10000 : ℚ), (13912 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 6 6 m (31 / 24 : ℚ) (31 / 24 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13911 10000 31 24 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 24 13912 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(29147 / 10000 : ℚ), (29148 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 6 6 m (55 / 24 : ℚ) (55 / 24 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29147 10000 55 24 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 55 24 29148 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 7 7 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10463 / 10000 : ℚ), (10464 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 7 7 m (29 / 28 : ℚ) (29 / 28 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10463 10000 29 28 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 28 10464 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13829 / 10000 : ℚ), (13830 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 7 7 m (9 / 7 : ℚ) (9 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13829 10000 9 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 7 13830 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(29049 / 10000 : ℚ), (29050 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 7 7 m (16 / 7 : ℚ) (16 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29049 10000 16 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 7 29050 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 8 8 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10404 / 10000 : ℚ), (10405 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 8 8 m (33 / 32 : ℚ) (33 / 32 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10404 10000 33 32 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 32 10405 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13767 / 10000 : ℚ), (13768 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 8 8 m (41 / 32 : ℚ) (41 / 32 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13767 10000 41 32 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 32 13768 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28976 / 10000 : ℚ), (28977 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 8 8 m (73 / 32 : ℚ) (73 / 32 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28976 10000 73 32 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 73 32 28977 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 9 9 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10359 / 10000 : ℚ), (10360 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 9 9 m (37 / 36 : ℚ) (37 / 36 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10359 10000 37 36 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 36 10360 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13719 / 10000 : ℚ), (13720 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 9 9 m (23 / 18 : ℚ) (23 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13719 10000 23 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 18 13720 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28919 / 10000 : ℚ), (28920 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 9 9 m (41 / 18 : ℚ) (41 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28919 10000 41 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 18 28920 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 10 10 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10323 / 10000 : ℚ), (10324 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 10 10 m (41 / 40 : ℚ) (41 / 40 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10323 10000 41 40 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 40 10324 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13680 / 10000 : ℚ), (13681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 10 10 m (51 / 40 : ℚ) (51 / 40 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13680 10000 51 40 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 51 40 13681 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28873 / 10000 : ℚ), (28874 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 10 10 m (91 / 40 : ℚ) (91 / 40 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28873 10000 91 40 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 91 40 28874 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 11) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 11 11 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10294 / 10000 : ℚ), (10295 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 11 11 m (45 / 44 : ℚ) (45 / 44 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10294 10000 45 44 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 45 44 10295 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13649 / 10000 : ℚ), (13650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 11 11 m (14 / 11 : ℚ) (14 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13649 10000 14 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 11 13650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28836 / 10000 : ℚ), (28837 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 11 11 m (25 / 11 : ℚ) (25 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28836 10000 25 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 11 28837 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b10 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 12 12 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10269 / 10000 : ℚ), (10270 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 12 12 m (49 / 48 : ℚ) (49 / 48 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10269 10000 49 48 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 48 10270 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13623 / 10000 : ℚ), (13624 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 12 12 m (61 / 48 : ℚ) (61 / 48 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13623 10000 61 48 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 48 13624 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28805 / 10000 : ℚ), (28806 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 12 12 m (109 / 48 : ℚ) (109 / 48 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28805 10000 109 48 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 109 48 28806 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b11 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 13) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 13 13 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10248 / 10000 : ℚ), (10249 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 13 13 m (53 / 52 : ℚ) (53 / 52 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10248 10000 53 52 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 53 52 10249 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13600 / 10000 : ℚ), (13601 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 13 13 m (33 / 26 : ℚ) (33 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13600 10000 33 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 26 13601 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28779 / 10000 : ℚ), (28780 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 13 13 m (59 / 26 : ℚ) (59 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28779 10000 59 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 26 28780 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b12 (m : ℕ) (hlo : 14 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 14 14 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10230 / 10000 : ℚ), (10231 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 14 14 m (57 / 56 : ℚ) (57 / 56 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10230 10000 57 56 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 57 56 10231 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13581 / 10000 : ℚ), (13582 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 14 14 m (71 / 56 : ℚ) (71 / 56 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13581 10000 71 56 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 71 56 13582 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28757 / 10000 : ℚ), (28758 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 14 14 m (127 / 56 : ℚ) (127 / 56 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28757 10000 127 56 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 127 56 28758 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b13 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 15) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 15 15 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10215 / 10000 : ℚ), (10216 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 15 15 m (61 / 60 : ℚ) (61 / 60 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10215 10000 61 60 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 60 10216 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13565 / 10000 : ℚ), (13566 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 15 15 m (19 / 15 : ℚ) (19 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13565 10000 19 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 15 13566 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28737 / 10000 : ℚ), (28738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 15 15 m (34 / 15 : ℚ) (34 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28737 10000 34 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 15 28738 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b14 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 16) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 16 16 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10202 / 10000 : ℚ), (10203 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 16 16 m (65 / 64 : ℚ) (65 / 64 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10202 10000 65 64 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 65 64 10203 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13551 / 10000 : ℚ), (13552 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 16 16 m (81 / 64 : ℚ) (81 / 64 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13551 10000 81 64 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 81 64 13552 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28720 / 10000 : ℚ), (28721 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 16 16 m (145 / 64 : ℚ) (145 / 64 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28720 10000 145 64 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 145 64 28721 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b15 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 17) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 17 17 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10190 / 10000 : ℚ), (10191 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 17 17 m (69 / 68 : ℚ) (69 / 68 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10190 10000 69 68 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 69 68 10191 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13538 / 10000 : ℚ), (13539 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 17 17 m (43 / 34 : ℚ) (43 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13538 10000 43 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 34 13539 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28705 / 10000 : ℚ), (28706 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 17 17 m (77 / 34 : ℚ) (77 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28705 10000 77 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 77 34 28706 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b16 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 18 18 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10179 / 10000 : ℚ), (10180 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 18 18 m (73 / 72 : ℚ) (73 / 72 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10179 10000 73 72 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 73 72 10180 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13527 / 10000 : ℚ), (13528 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 18 18 m (91 / 72 : ℚ) (91 / 72 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13527 10000 91 72 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 91 72 13528 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28692 / 10000 : ℚ), (28693 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 18 18 m (163 / 72 : ℚ) (163 / 72 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28692 10000 163 72 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 163 72 28693 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b17 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 19) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 19 19 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10170 / 10000 : ℚ), (10171 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 19 19 m (77 / 76 : ℚ) (77 / 76 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10170 10000 77 76 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 77 76 10171 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13517 / 10000 : ℚ), (13518 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 19 19 m (24 / 19 : ℚ) (24 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13517 10000 24 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 24 19 13518 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28680 / 10000 : ℚ), (28681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 19 19 m (43 / 19 : ℚ) (43 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28680 10000 43 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 19 28681 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b18 (m : ℕ) (hlo : 20 ≤ m) (hhi : m ≤ 20) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 20 20 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10161 / 10000 : ℚ), (10162 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 20 20 m (81 / 80 : ℚ) (81 / 80 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10161 10000 81 80 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 81 80 10162 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13507 / 10000 : ℚ), (13508 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 20 20 m (101 / 80 : ℚ) (101 / 80 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13507 10000 101 80 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 101 80 13508 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28669 / 10000 : ℚ), (28670 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 20 20 m (181 / 80 : ℚ) (181 / 80 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28669 10000 181 80 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 181 80 28670 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b19 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 22) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 21 22 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10146 / 10000 : ℚ), (10154 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 21 22 m (89 / 88 : ℚ) (85 / 84 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10146 10000 89 88 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 85 84 10154 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13492 / 10000 : ℚ), (13500 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 21 22 m (111 / 88 : ℚ) (53 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13492 10000 111 88 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 53 42 13500 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28650 / 10000 : ℚ), (28660 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 21 22 m (199 / 88 : ℚ) (95 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28650 10000 199 88 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 95 42 28660 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b20 (m : ℕ) (hlo : 23 ≤ m) (hhi : m ≤ 24) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 23 24 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10134 / 10000 : ℚ), (10141 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 23 24 m (97 / 96 : ℚ) (93 / 92 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10134 10000 97 96 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 93 92 10141 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13479 / 10000 : ℚ), (13486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 23 24 m (121 / 96 : ℚ) (29 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13479 10000 121 96 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 23 13486 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28635 / 10000 : ℚ), (28643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 23 24 m (217 / 96 : ℚ) (52 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28635 10000 217 96 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 23 28643 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b21 (m : ℕ) (hlo : 25 ≤ m) (hhi : m ≤ 26) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 25 26 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10124 / 10000 : ℚ), (10130 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 25 26 m (105 / 104 : ℚ) (101 / 100 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10124 10000 105 104 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 101 100 10130 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13468 / 10000 : ℚ), (13474 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 25 26 m (131 / 104 : ℚ) (63 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13468 10000 131 104 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 63 50 13474 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28622 / 10000 : ℚ), (28629 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 25 26 m (235 / 104 : ℚ) (113 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28622 10000 235 104 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 113 50 28629 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b22 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 28) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 27 28 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10115 / 10000 : ℚ), (10120 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 27 28 m (113 / 112 : ℚ) (109 / 108 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10115 10000 113 112 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 109 108 10120 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13458 / 10000 : ℚ), (13464 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 27 28 m (141 / 112 : ℚ) (34 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13458 10000 141 112 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 27 13464 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28611 / 10000 : ℚ), (28617 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 27 28 m (253 / 112 : ℚ) (61 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28611 10000 253 112 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 27 28617 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b23 (m : ℕ) (hlo : 29 ≤ m) (hhi : m ≤ 30) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 29 30 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10107 / 10000 : ℚ), (10112 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 29 30 m (121 / 120 : ℚ) (117 / 116 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10107 10000 121 120 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 117 116 10112 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13450 / 10000 : ℚ), (13455 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 29 30 m (151 / 120 : ℚ) (73 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13450 10000 151 120 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 73 58 13455 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28601 / 10000 : ℚ), (28607 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 29 30 m (271 / 120 : ℚ) (131 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28601 10000 271 120 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 131 58 28607 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b24 (m : ℕ) (hlo : 31 ≤ m) (hhi : m ≤ 33) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 31 33 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10097 / 10000 : ℚ), (10105 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 31 33 m (133 / 132 : ℚ) (125 / 124 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10097 10000 133 132 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 125 124 10105 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13439 / 10000 : ℚ), (13447 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 31 33 m (83 / 66 : ℚ) (39 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13439 10000 83 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 31 13447 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28588 / 10000 : ℚ), (28597 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 31 33 m (149 / 66 : ℚ) (70 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28588 10000 149 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 70 31 28597 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b25 (m : ℕ) (hlo : 34 ≤ m) (hhi : m ≤ 36) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 34 36 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10089 / 10000 : ℚ), (10095 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 34 36 m (145 / 144 : ℚ) (137 / 136 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10089 10000 145 144 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 137 136 10095 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13431 / 10000 : ℚ), (13437 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 34 36 m (181 / 144 : ℚ) (171 / 136 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13431 10000 181 144 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 171 136 13437 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28578 / 10000 : ℚ), (28586 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 34 36 m (325 / 144 : ℚ) (307 / 136 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28578 10000 325 144 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 307 136 28586 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b26 (m : ℕ) (hlo : 37 ≤ m) (hhi : m ≤ 40) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 37 40 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10080 / 10000 : ℚ), (10088 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 37 40 m (161 / 160 : ℚ) (149 / 148 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10080 10000 161 160 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 149 148 10088 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13421 / 10000 : ℚ), (13429 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 37 40 m (201 / 160 : ℚ) (93 / 74 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13421 10000 201 160 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 93 74 13429 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28567 / 10000 : ℚ), (28576 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 37 40 m (361 / 160 : ℚ) (167 / 74 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28567 10000 361 160 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 167 74 28576 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b27 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 45) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 41 45 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10071 / 10000 : ℚ), (10079 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 41 45 m (181 / 180 : ℚ) (165 / 164 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10071 10000 181 180 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 165 164 10079 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13412 / 10000 : ℚ), (13420 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 41 45 m (113 / 90 : ℚ) (103 / 82 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13412 10000 113 90 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 103 82 13420 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28555 / 10000 : ℚ), (28565 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 41 45 m (203 / 90 : ℚ) (185 / 82 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28555 10000 203 90 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 185 82 28565 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b28 (m : ℕ) (hlo : 46 ≤ m) (hhi : m ≤ 51) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 46 51 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10063 / 10000 : ℚ), (10071 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 46 51 m (205 / 204 : ℚ) (185 / 184 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10063 10000 205 204 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 185 184 10071 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13403 / 10000 : ℚ), (13411 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 46 51 m (64 / 51 : ℚ) (231 / 184 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13403 10000 64 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 231 184 13411 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28545 / 10000 : ℚ), (28555 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 46 51 m (115 / 51 : ℚ) (415 / 184 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28545 10000 115 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 415 184 28555 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b29 (m : ℕ) (hlo : 52 ≤ m) (hhi : m ≤ 58) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 52 58 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10055 / 10000 : ℚ), (10063 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 52 58 m (233 / 232 : ℚ) (209 / 208 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10055 10000 233 232 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 209 208 10063 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13394 / 10000 : ℚ), (13402 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 52 58 m (291 / 232 : ℚ) (261 / 208 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13394 10000 291 232 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 261 208 13402 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28535 / 10000 : ℚ), (28544 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 52 58 m (523 / 232 : ℚ) (469 / 208 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28535 10000 523 232 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 469 208 28544 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b30 (m : ℕ) (hlo : 59 ≤ m) (hhi : m ≤ 68) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 59 68 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10047 / 10000 : ℚ), (10055 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 59 68 m (273 / 272 : ℚ) (237 / 236 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10047 10000 273 272 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 237 236 10055 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13386 / 10000 : ℚ), (13394 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 59 68 m (341 / 272 : ℚ) (74 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13386 10000 341 272 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 74 59 13394 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28525 / 10000 : ℚ), (28535 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 59 68 m (613 / 272 : ℚ) (133 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28525 10000 613 272 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 133 59 28535 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b31 (m : ℕ) (hlo : 69 ≤ m) (hhi : m ≤ 82) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 69 82 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10039 / 10000 : ℚ), (10047 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 69 82 m (329 / 328 : ℚ) (277 / 276 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10039 10000 329 328 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 277 276 10047 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13377 / 10000 : ℚ), (13386 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 69 82 m (411 / 328 : ℚ) (173 / 138 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13377 10000 411 328 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 173 138 13386 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28515 / 10000 : ℚ), (28525 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 69 82 m (739 / 328 : ℚ) (311 / 138 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28515 10000 739 328 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 311 138 28525 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b32 (m : ℕ) (hlo : 83 ≤ m) (hhi : m ≤ 102) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 83 102 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10031 / 10000 : ℚ), (10039 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 83 102 m (409 / 408 : ℚ) (333 / 332 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10031 10000 409 408 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 333 332 10039 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13369 / 10000 : ℚ), (13378 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 83 102 m (511 / 408 : ℚ) (104 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13369 10000 511 408 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 104 83 13378 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28505 / 10000 : ℚ), (28515 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 83 102 m (919 / 408 : ℚ) (187 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28505 10000 919 408 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 187 83 28515 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b33 (m : ℕ) (hlo : 103 ≤ m) (hhi : m ≤ 134) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 103 134 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10024 / 10000 : ℚ), (10032 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 103 134 m (537 / 536 : ℚ) (413 / 412 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10024 10000 537 536 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 413 412 10032 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13361 / 10000 : ℚ), (13370 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 103 134 m (671 / 536 : ℚ) (129 / 103 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13361 10000 671 536 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 129 103 13370 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28495 / 10000 : ℚ), (28505 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 103 134 m (1207 / 536 : ℚ) (232 / 103 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28495 10000 1207 536 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 232 103 28505 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b34 (m : ℕ) (hlo : 135 ≤ m) (hhi : m ≤ 196) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 135 196 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10016 / 10000 : ℚ), (10024 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 135 196 m (785 / 784 : ℚ) (541 / 540 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10016 10000 785 784 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 541 540 10024 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13353 / 10000 : ℚ), (13362 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 135 196 m (981 / 784 : ℚ) (169 / 135 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13353 10000 981 784 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 169 135 13362 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28486 / 10000 : ℚ), (28496 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 135 196 m (1765 / 784 : ℚ) (304 / 135 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28486 10000 1765 784 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 304 135 28496 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b35 (m : ℕ) (hlo : 197 ≤ m) (hhi : m ≤ 358) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 197 358 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10009 / 10000 : ℚ), (10017 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 197 358 m (1433 / 1432 : ℚ) (789 / 788 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10009 10000 1433 1432 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 789 788 10017 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13345 / 10000 : ℚ), (13354 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 197 358 m (1791 / 1432 : ℚ) (493 / 394 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13345 10000 1791 1432 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 493 394 13354 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28476 / 10000 : ℚ), (28486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 197 358 m (3223 / 1432 : ℚ) (887 / 394 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28476 10000 3223 1432 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 887 394 28486 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b36 (m : ℕ) (hlo : 359 ≤ m) (hhi : m ≤ 2371) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 0 359 2371 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10001 / 10000 : ℚ), (10009 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 0 359 2371 m (9485 / 9484 : ℚ) (1437 / 1436 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10001 10000 9485 9484 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1437 1436 10009 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13337 / 10000 : ℚ), (13346 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 0 359 2371 m (2964 / 2371 : ℚ) (449 / 359 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13337 10000 2964 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 449 359 13346 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28467 / 10000 : ℚ), (28477 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 1 4 0 359 2371 m (5335 / 2371 : ℚ) (808 / 359 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28467 10000 5335 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 808 359 28477 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_b37 (m : ℕ) (hlo : 2372 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 0)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 0 4 0 2372 m (1 / 4 : ℚ) (1 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 0)) ⟨(10000 / 10000 : ℚ), (10002 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 1 4 0 2372 m (1 / 1 : ℚ) (9489 / 9488 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9489 9488 10002 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 0)) ⟨(13335 / 10000 : ℚ), (13338 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 1 4 0 2372 m (5 / 4 : ℚ) (11861 / 9488 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11861 9488 13338 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 1) / W (4 * m + 0)) ⟨(28465 / 10000 : ℚ), (28467 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 1) (4 * m + 0) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 1 4 0 2372 m (9 / 4 : ℚ) (21349 / 9488 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 1 : ℕ) : ℝ) / ((4 * m + 0 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 1) / (4 * m + 0) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21349 9488 28467 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r1_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 0)) (W (4 * m + 1) / W (4 * m + 0))
      (W (5 * m + 1) / W (4 * m + 0)) (W (9 * m + 1) / W (4 * m + 0))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r1_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r1_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r1_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r1_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r1_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r1_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r1_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r1_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r1_b8 m (by omega) h8
  by_cases h9 : m ≤ 11
  · exact ray_r1_b9 m (by omega) h9
  by_cases h10 : m ≤ 12
  · exact ray_r1_b10 m (by omega) h10
  by_cases h11 : m ≤ 13
  · exact ray_r1_b11 m (by omega) h11
  by_cases h12 : m ≤ 14
  · exact ray_r1_b12 m (by omega) h12
  by_cases h13 : m ≤ 15
  · exact ray_r1_b13 m (by omega) h13
  by_cases h14 : m ≤ 16
  · exact ray_r1_b14 m (by omega) h14
  by_cases h15 : m ≤ 17
  · exact ray_r1_b15 m (by omega) h15
  by_cases h16 : m ≤ 18
  · exact ray_r1_b16 m (by omega) h16
  by_cases h17 : m ≤ 19
  · exact ray_r1_b17 m (by omega) h17
  by_cases h18 : m ≤ 20
  · exact ray_r1_b18 m (by omega) h18
  by_cases h19 : m ≤ 22
  · exact ray_r1_b19 m (by omega) h19
  by_cases h20 : m ≤ 24
  · exact ray_r1_b20 m (by omega) h20
  by_cases h21 : m ≤ 26
  · exact ray_r1_b21 m (by omega) h21
  by_cases h22 : m ≤ 28
  · exact ray_r1_b22 m (by omega) h22
  by_cases h23 : m ≤ 30
  · exact ray_r1_b23 m (by omega) h23
  by_cases h24 : m ≤ 33
  · exact ray_r1_b24 m (by omega) h24
  by_cases h25 : m ≤ 36
  · exact ray_r1_b25 m (by omega) h25
  by_cases h26 : m ≤ 40
  · exact ray_r1_b26 m (by omega) h26
  by_cases h27 : m ≤ 45
  · exact ray_r1_b27 m (by omega) h27
  by_cases h28 : m ≤ 51
  · exact ray_r1_b28 m (by omega) h28
  by_cases h29 : m ≤ 58
  · exact ray_r1_b29 m (by omega) h29
  by_cases h30 : m ≤ 68
  · exact ray_r1_b30 m (by omega) h30
  by_cases h31 : m ≤ 82
  · exact ray_r1_b31 m (by omega) h31
  by_cases h32 : m ≤ 102
  · exact ray_r1_b32 m (by omega) h32
  by_cases h33 : m ≤ 134
  · exact ray_r1_b33 m (by omega) h33
  by_cases h34 : m ≤ 196
  · exact ray_r1_b34 m (by omega) h34
  by_cases h35 : m ≤ 358
  · exact ray_r1_b35 m (by omega) h35
  by_cases h36 : m ≤ 2371
  · exact ray_r1_b36 m (by omega) h36
  exact ray_r1_b37 m (by omega)

private theorem ray_r2_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1436 / 10000 : ℚ), (1437 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 2 2 m (2 / 9 : ℚ) (2 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1436 10000 2 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 9 1437 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 2 2 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(12954 / 10000 : ℚ), (12955 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 2 2 m (11 / 9 : ℚ) (11 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 12954 10000 11 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 9 12955 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28012 / 10000 : ℚ), (28013 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 2 2 m (20 / 9 : ℚ) (20 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28012 10000 20 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 20 9 28013 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1508 / 10000 : ℚ), (1509 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 3 3 m (3 / 13 : ℚ) (3 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1508 10000 3 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 13 1509 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 3 3 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13071 / 10000 : ℚ), (13072 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 3 3 m (16 / 13 : ℚ) (16 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13071 10000 16 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 13 13072 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28151 / 10000 : ℚ), (28152 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 3 3 m (29 / 13 : ℚ) (29 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28151 10000 29 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 13 28152 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1546 / 10000 : ℚ), (1547 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 4 4 m (4 / 17 : ℚ) (4 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1546 10000 4 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 17 1547 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 4 4 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13133 / 10000 : ℚ), (13134 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 4 4 m (21 / 17 : ℚ) (21 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13133 10000 21 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 17 13134 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28225 / 10000 : ℚ), (28226 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 4 4 m (38 / 17 : ℚ) (38 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28225 10000 38 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 38 17 28226 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1570 / 10000 : ℚ), (1571 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 5 5 m (5 / 21 : ℚ) (5 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1570 10000 5 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 21 1571 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 5 5 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13172 / 10000 : ℚ), (13173 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 5 5 m (26 / 21 : ℚ) (26 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13172 10000 26 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 26 21 13173 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28271 / 10000 : ℚ), (28272 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 5 5 m (47 / 21 : ℚ) (47 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28271 10000 47 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 47 21 28272 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1586 / 10000 : ℚ), (1587 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 6 6 m (6 / 25 : ℚ) (6 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1586 10000 6 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 25 1587 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 6 6 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13198 / 10000 : ℚ), (13199 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 6 6 m (31 / 25 : ℚ) (31 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13198 10000 31 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 25 13199 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28302 / 10000 : ℚ), (28303 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 6 6 m (56 / 25 : ℚ) (56 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28302 10000 56 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 56 25 28303 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1598 / 10000 : ℚ), (1599 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 7 7 m (7 / 29 : ℚ) (7 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1598 10000 7 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 29 1599 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 7 7 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13217 / 10000 : ℚ), (13218 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 7 7 m (36 / 29 : ℚ) (36 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13217 10000 36 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 36 29 13218 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28324 / 10000 : ℚ), (28325 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 7 7 m (65 / 29 : ℚ) (65 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28324 10000 65 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 65 29 28325 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1607 / 10000 : ℚ), (1608 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 8 8 m (8 / 33 : ℚ) (8 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1607 10000 8 33 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 33 1608 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 8 8 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13231 / 10000 : ℚ), (13232 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 8 8 m (41 / 33 : ℚ) (41 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13231 10000 41 33 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 33 13232 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28341 / 10000 : ℚ), (28342 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 8 8 m (74 / 33 : ℚ) (74 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28341 10000 74 33 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 74 33 28342 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1614 / 10000 : ℚ), (1615 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 9 9 m (9 / 37 : ℚ) (9 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1614 10000 9 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 37 1615 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 9 9 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13242 / 10000 : ℚ), (13243 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 9 9 m (46 / 37 : ℚ) (46 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13242 10000 46 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 46 37 13243 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28355 / 10000 : ℚ), (28356 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 9 9 m (83 / 37 : ℚ) (83 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28355 10000 83 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 83 37 28356 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1619 / 10000 : ℚ), (1620 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 10 10 m (10 / 41 : ℚ) (10 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1619 10000 10 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 41 1620 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 10 10 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13251 / 10000 : ℚ), (13252 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 10 10 m (51 / 41 : ℚ) (51 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13251 10000 51 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 51 41 13252 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28365 / 10000 : ℚ), (28366 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 10 10 m (92 / 41 : ℚ) (92 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28365 10000 92 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 92 41 28366 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1624 / 10000 : ℚ), (1629 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 11 12 m (11 / 45 : ℚ) (12 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1624 10000 11 45 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 49 1629 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 11 12 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13259 / 10000 : ℚ), (13266 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 11 12 m (56 / 45 : ℚ) (61 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13259 10000 56 45 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 49 13266 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28374 / 10000 : ℚ), (28383 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 11 12 m (101 / 45 : ℚ) (110 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28374 10000 101 45 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 110 49 28383 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b10 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1631 / 10000 : ℚ), (1635 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 13 14 m (13 / 53 : ℚ) (14 / 57 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1631 10000 13 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 57 1635 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 13 14 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13270 / 10000 : ℚ), (13276 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 13 14 m (66 / 53 : ℚ) (71 / 57 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13270 10000 66 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 71 57 13276 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28388 / 10000 : ℚ), (28394 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 13 14 m (119 / 53 : ℚ) (128 / 57 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28388 10000 119 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 128 57 28394 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b11 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 17) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1637 / 10000 : ℚ), (1642 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 15 17 m (15 / 61 : ℚ) (17 / 69 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1637 10000 15 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 69 1642 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 15 17 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13279 / 10000 : ℚ), (13286 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 15 17 m (76 / 61 : ℚ) (86 / 69 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13279 10000 76 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 86 69 13286 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28398 / 10000 : ℚ), (28407 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 15 17 m (137 / 61 : ℚ) (155 / 69 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28398 10000 137 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 155 69 28407 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b12 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 21) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1642 / 10000 : ℚ), (1648 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 18 21 m (18 / 73 : ℚ) (21 / 85 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1642 10000 18 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 85 1648 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 18 21 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13288 / 10000 : ℚ), (13296 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 18 21 m (91 / 73 : ℚ) (106 / 85 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13288 10000 91 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 106 85 13296 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28409 / 10000 : ℚ), (28418 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 18 21 m (164 / 73 : ℚ) (191 / 85 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28409 10000 164 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 191 85 28418 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b13 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 27) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1648 / 10000 : ℚ), (1653 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 22 27 m (22 / 89 : ℚ) (27 / 109 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1648 10000 22 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 27 109 1653 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 22 27 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13296 / 10000 : ℚ), (13305 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 22 27 m (111 / 89 : ℚ) (136 / 109 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13296 10000 111 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 136 109 13305 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28419 / 10000 : ℚ), (28428 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 22 27 m (200 / 89 : ℚ) (245 / 109 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28419 10000 200 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 245 109 28428 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b14 (m : ℕ) (hlo : 28 ≤ m) (hhi : m ≤ 37) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1653 / 10000 : ℚ), (1658 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 28 37 m (28 / 113 : ℚ) (37 / 149 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1653 10000 28 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 149 1658 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 28 37 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13305 / 10000 : ℚ), (13313 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 28 37 m (141 / 113 : ℚ) (186 / 149 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13305 10000 141 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 186 149 13313 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28429 / 10000 : ℚ), (28438 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 28 37 m (254 / 113 : ℚ) (335 / 149 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28429 10000 254 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 335 149 28438 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b15 (m : ℕ) (hlo : 38 ≤ m) (hhi : m ≤ 58) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1658 / 10000 : ℚ), (1664 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 38 58 m (38 / 153 : ℚ) (58 / 233 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1658 10000 38 153 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 58 233 1664 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 38 58 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13313 / 10000 : ℚ), (13321 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 38 58 m (191 / 153 : ℚ) (291 / 233 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13313 10000 191 153 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 291 233 13321 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28438 / 10000 : ℚ), (28448 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 38 58 m (344 / 153 : ℚ) (524 / 233 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28438 10000 344 153 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 524 233 28448 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b16 (m : ℕ) (hlo : 59 ≤ m) (hhi : m ≤ 122) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1663 / 10000 : ℚ), (1668 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 59 122 m (59 / 237 : ℚ) (122 / 489 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1663 10000 59 237 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 122 489 1668 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 1 4 1 59 122 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13321 / 10000 : ℚ), (13329 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 1 4 1 59 122 m (296 / 237 : ℚ) (611 / 489 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13321 10000 296 237 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 611 489 13329 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28448 / 10000 : ℚ), (28457 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 2 4 1 59 122 m (533 / 237 : ℚ) (1100 / 489 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28448 10000 533 237 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1100 489 28457 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_b17 (m : ℕ) (hlo : 123 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1668 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 0 4 1 123 m (123 / 493 : ℚ) (1 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1668 10000 123 493 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 1) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 1 4 1 123 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 1) / W (4 * m + 1)) ⟨(13328 / 10000 : ℚ), (13336 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 1) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 1 4 1 123 m (616 / 493 : ℚ) (5 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 1 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 1) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13328 10000 616 493 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 4 13336 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 2) / W (4 * m + 1)) ⟨(28457 / 10000 : ℚ), (28466 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 2 4 1 123 m (1109 / 493 : ℚ) (9 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28457 10000 1109 493 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 4 28466 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r2_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 1) / W (4 * m + 1))
      (W (5 * m + 1) / W (4 * m + 1)) (W (9 * m + 2) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r2_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r2_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r2_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r2_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r2_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r2_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r2_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r2_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r2_b8 m (by omega) h8
  by_cases h9 : m ≤ 12
  · exact ray_r2_b9 m (by omega) h9
  by_cases h10 : m ≤ 14
  · exact ray_r2_b10 m (by omega) h10
  by_cases h11 : m ≤ 17
  · exact ray_r2_b11 m (by omega) h11
  by_cases h12 : m ≤ 21
  · exact ray_r2_b12 m (by omega) h12
  by_cases h13 : m ≤ 27
  · exact ray_r2_b13 m (by omega) h13
  by_cases h14 : m ≤ 37
  · exact ray_r2_b14 m (by omega) h14
  by_cases h15 : m ≤ 58
  · exact ray_r2_b15 m (by omega) h15
  by_cases h16 : m ≤ 122
  · exact ray_r2_b16 m (by omega) h16
  exact ray_r2_b17 m (by omega)

private theorem ray_r3_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1436 / 10000 : ℚ), (1437 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 2 2 m (2 / 9 : ℚ) (2 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1436 10000 2 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 9 1437 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(11455 / 10000 : ℚ), (11456 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 2 2 m (10 / 9 : ℚ) (10 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 11455 10000 10 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 9 11456 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(14493 / 10000 : ℚ), (14494 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 2 2 m (4 / 3 : ℚ) (4 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14493 10000 4 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 3 14494 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(29832 / 10000 : ℚ), (29833 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 2 2 m (7 / 3 : ℚ) (7 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29832 10000 7 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 3 29833 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1508 / 10000 : ℚ), (1509 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 3 3 m (3 / 13 : ℚ) (3 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1508 10000 3 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 13 1509 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(11003 / 10000 : ℚ), (11004 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 3 3 m (14 / 13 : ℚ) (14 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 11003 10000 14 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 13 11004 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(14134 / 10000 : ℚ), (14135 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 3 3 m (17 / 13 : ℚ) (17 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14134 10000 17 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 13 14135 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(29410 / 10000 : ℚ), (29411 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 3 3 m (30 / 13 : ℚ) (30 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29410 10000 30 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 30 13 29411 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1546 / 10000 : ℚ), (1547 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 4 4 m (4 / 17 : ℚ) (4 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1546 10000 4 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 17 1547 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10765 / 10000 : ℚ), (10766 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 4 4 m (18 / 17 : ℚ) (18 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10765 10000 18 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 18 17 10766 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13945 / 10000 : ℚ), (13946 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 4 4 m (22 / 17 : ℚ) (22 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13945 10000 22 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 22 17 13946 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(29187 / 10000 : ℚ), (29188 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 4 4 m (39 / 17 : ℚ) (39 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29187 10000 39 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 17 29188 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1570 / 10000 : ℚ), (1571 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 5 5 m (5 / 21 : ℚ) (5 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1570 10000 5 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 21 1571 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10618 / 10000 : ℚ), (10619 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 5 5 m (22 / 21 : ℚ) (22 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10618 10000 22 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 22 21 10619 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13829 / 10000 : ℚ), (13830 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 5 5 m (9 / 7 : ℚ) (9 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13829 10000 9 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 7 13830 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(29049 / 10000 : ℚ), (29050 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 5 5 m (16 / 7 : ℚ) (16 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29049 10000 16 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 7 29050 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1586 / 10000 : ℚ), (1587 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 6 6 m (6 / 25 : ℚ) (6 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1586 10000 6 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 25 1587 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10518 / 10000 : ℚ), (10519 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 6 6 m (26 / 25 : ℚ) (26 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10518 10000 26 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 26 25 10519 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13749 / 10000 : ℚ), (13750 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 6 6 m (32 / 25 : ℚ) (32 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13749 10000 32 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 32 25 13750 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28955 / 10000 : ℚ), (28956 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 6 6 m (57 / 25 : ℚ) (57 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28955 10000 57 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 57 25 28956 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1598 / 10000 : ℚ), (1599 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 7 7 m (7 / 29 : ℚ) (7 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1598 10000 7 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 29 1599 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10447 / 10000 : ℚ), (10448 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 7 7 m (30 / 29 : ℚ) (30 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10447 10000 30 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 30 29 10448 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13692 / 10000 : ℚ), (13693 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 7 7 m (37 / 29 : ℚ) (37 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13692 10000 37 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 29 13693 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28888 / 10000 : ℚ), (28889 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 7 7 m (66 / 29 : ℚ) (66 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28888 10000 66 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 66 29 28889 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1607 / 10000 : ℚ), (1608 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 8 8 m (8 / 33 : ℚ) (8 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1607 10000 8 33 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 33 1608 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10392 / 10000 : ℚ), (10393 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 8 8 m (34 / 33 : ℚ) (34 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10392 10000 34 33 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 33 10393 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13649 / 10000 : ℚ), (13650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 8 8 m (14 / 11 : ℚ) (14 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13649 10000 14 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 11 13650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28836 / 10000 : ℚ), (28837 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 8 8 m (25 / 11 : ℚ) (25 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28836 10000 25 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 11 28837 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1614 / 10000 : ℚ), (1615 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 9 9 m (9 / 37 : ℚ) (9 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1614 10000 9 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 37 1615 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10350 / 10000 : ℚ), (10351 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 9 9 m (38 / 37 : ℚ) (38 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10350 10000 38 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 38 37 10351 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13615 / 10000 : ℚ), (13616 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 9 9 m (47 / 37 : ℚ) (47 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13615 10000 47 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 47 37 13616 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28796 / 10000 : ℚ), (28797 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 9 9 m (84 / 37 : ℚ) (84 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28796 10000 84 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 84 37 28797 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1619 / 10000 : ℚ), (1620 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 10 10 m (10 / 41 : ℚ) (10 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1619 10000 10 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 41 1620 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10315 / 10000 : ℚ), (10316 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 10 10 m (42 / 41 : ℚ) (42 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10315 10000 42 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 42 41 10316 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13587 / 10000 : ℚ), (13588 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 10 10 m (52 / 41 : ℚ) (52 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13587 10000 52 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 41 13588 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28764 / 10000 : ℚ), (28765 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 10 10 m (93 / 41 : ℚ) (93 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28764 10000 93 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 93 41 28765 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 11) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1624 / 10000 : ℚ), (1625 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 11 11 m (11 / 45 : ℚ) (11 / 45 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1624 10000 11 45 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 45 1625 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10287 / 10000 : ℚ), (10288 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 11 11 m (46 / 45 : ℚ) (46 / 45 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10287 10000 46 45 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 46 45 10288 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13565 / 10000 : ℚ), (13566 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 11 11 m (19 / 15 : ℚ) (19 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13565 10000 19 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 15 13566 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28737 / 10000 : ℚ), (28738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 11 11 m (34 / 15 : ℚ) (34 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28737 10000 34 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 15 28738 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b10 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1628 / 10000 : ℚ), (1629 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 12 12 m (12 / 49 : ℚ) (12 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1628 10000 12 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 49 1629 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10264 / 10000 : ℚ), (10265 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 12 12 m (50 / 49 : ℚ) (50 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10264 10000 50 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 50 49 10265 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13546 / 10000 : ℚ), (13547 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 12 12 m (62 / 49 : ℚ) (62 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13546 10000 62 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 62 49 13547 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28715 / 10000 : ℚ), (28716 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 12 12 m (111 / 49 : ℚ) (111 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28715 10000 111 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 111 49 28716 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b11 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 13) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1631 / 10000 : ℚ), (1632 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 13 13 m (13 / 53 : ℚ) (13 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1631 10000 13 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 53 1632 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10244 / 10000 : ℚ), (10245 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 13 13 m (54 / 53 : ℚ) (54 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10244 10000 54 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 54 53 10245 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13530 / 10000 : ℚ), (13531 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 13 13 m (67 / 53 : ℚ) (67 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13530 10000 67 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 67 53 13531 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28696 / 10000 : ℚ), (28697 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 13 13 m (120 / 53 : ℚ) (120 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28696 10000 120 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 120 53 28697 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b12 (m : ℕ) (hlo : 14 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1634 / 10000 : ℚ), (1635 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 14 14 m (14 / 57 : ℚ) (14 / 57 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1634 10000 14 57 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 57 1635 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10226 / 10000 : ℚ), (10227 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 14 14 m (58 / 57 : ℚ) (58 / 57 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10226 10000 58 57 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 58 57 10227 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13517 / 10000 : ℚ), (13518 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 14 14 m (24 / 19 : ℚ) (24 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13517 10000 24 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 24 19 13518 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28680 / 10000 : ℚ), (28681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 14 14 m (43 / 19 : ℚ) (43 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28680 10000 43 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 19 28681 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b13 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 15) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1637 / 10000 : ℚ), (1638 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 15 15 m (15 / 61 : ℚ) (15 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1637 10000 15 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 61 1638 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10211 / 10000 : ℚ), (10212 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 15 15 m (62 / 61 : ℚ) (62 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10211 10000 62 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 62 61 10212 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13505 / 10000 : ℚ), (13506 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 15 15 m (77 / 61 : ℚ) (77 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13505 10000 77 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 77 61 13506 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28666 / 10000 : ℚ), (28667 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 15 15 m (138 / 61 : ℚ) (138 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28666 10000 138 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 138 61 28667 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b14 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 16) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1639 / 10000 : ℚ), (1640 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 16 16 m (16 / 65 : ℚ) (16 / 65 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1639 10000 16 65 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 65 1640 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10198 / 10000 : ℚ), (10199 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 16 16 m (66 / 65 : ℚ) (66 / 65 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10198 10000 66 65 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 66 65 10199 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13494 / 10000 : ℚ), (13495 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 16 16 m (82 / 65 : ℚ) (82 / 65 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13494 10000 82 65 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 82 65 13495 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28653 / 10000 : ℚ), (28654 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 16 16 m (147 / 65 : ℚ) (147 / 65 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28653 10000 147 65 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 147 65 28654 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b15 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 17) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1641 / 10000 : ℚ), (1642 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 17 17 m (17 / 69 : ℚ) (17 / 69 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1641 10000 17 69 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 69 1642 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10187 / 10000 : ℚ), (10188 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 17 17 m (70 / 69 : ℚ) (70 / 69 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10187 10000 70 69 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 70 69 10188 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13485 / 10000 : ℚ), (13486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 17 17 m (29 / 23 : ℚ) (29 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13485 10000 29 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 23 13486 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28642 / 10000 : ℚ), (28643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 17 17 m (52 / 23 : ℚ) (52 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28642 10000 52 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 23 28643 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b16 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1642 / 10000 : ℚ), (1643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 18 18 m (18 / 73 : ℚ) (18 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1642 10000 18 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 18 73 1643 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10177 / 10000 : ℚ), (10178 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 18 18 m (74 / 73 : ℚ) (74 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10177 10000 74 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 74 73 10178 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13477 / 10000 : ℚ), (13478 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 18 18 m (92 / 73 : ℚ) (92 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13477 10000 92 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 92 73 13478 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28633 / 10000 : ℚ), (28634 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 18 18 m (165 / 73 : ℚ) (165 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28633 10000 165 73 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 165 73 28634 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b17 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 19) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1644 / 10000 : ℚ), (1645 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 19 19 m (19 / 77 : ℚ) (19 / 77 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1644 10000 19 77 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 77 1645 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10167 / 10000 : ℚ), (10168 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 19 19 m (78 / 77 : ℚ) (78 / 77 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10167 10000 78 77 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 78 77 10168 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13469 / 10000 : ℚ), (13470 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 19 19 m (97 / 77 : ℚ) (97 / 77 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13469 10000 97 77 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 97 77 13470 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28624 / 10000 : ℚ), (28625 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 19 19 m (174 / 77 : ℚ) (174 / 77 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28624 10000 174 77 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 174 77 28625 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b18 (m : ℕ) (hlo : 20 ≤ m) (hhi : m ≤ 20) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1645 / 10000 : ℚ), (1646 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 20 20 m (20 / 81 : ℚ) (20 / 81 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1645 10000 20 81 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 20 81 1646 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10159 / 10000 : ℚ), (10160 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 20 20 m (82 / 81 : ℚ) (82 / 81 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10159 10000 82 81 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 82 81 10160 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13463 / 10000 : ℚ), (13464 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 20 20 m (34 / 27 : ℚ) (34 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13463 10000 34 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 27 13464 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28616 / 10000 : ℚ), (28617 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 20 20 m (61 / 27 : ℚ) (61 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28616 10000 61 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 27 28617 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b19 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 22) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1647 / 10000 : ℚ), (1649 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 21 22 m (21 / 85 : ℚ) (22 / 89 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1647 10000 21 85 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 22 89 1649 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10145 / 10000 : ℚ), (10153 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 21 22 m (90 / 89 : ℚ) (86 / 85 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10145 10000 90 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 86 85 10153 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13451 / 10000 : ℚ), (13458 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 21 22 m (112 / 89 : ℚ) (107 / 85 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13451 10000 112 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 107 85 13458 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28602 / 10000 : ℚ), (28610 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 21 22 m (201 / 89 : ℚ) (192 / 85 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28602 10000 201 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 192 85 28610 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b20 (m : ℕ) (hlo : 23 ≤ m) (hhi : m ≤ 24) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1649 / 10000 : ℚ), (1651 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 23 24 m (23 / 93 : ℚ) (24 / 97 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1649 10000 23 93 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 24 97 1651 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10133 / 10000 : ℚ), (10139 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 23 24 m (98 / 97 : ℚ) (94 / 93 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10133 10000 98 97 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 94 93 10139 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13442 / 10000 : ℚ), (13447 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 23 24 m (122 / 97 : ℚ) (39 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13442 10000 122 97 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 31 13447 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28591 / 10000 : ℚ), (28597 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 23 24 m (219 / 97 : ℚ) (70 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28591 10000 219 97 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 70 31 28597 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b21 (m : ℕ) (hlo : 25 ≤ m) (hhi : m ≤ 26) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1651 / 10000 : ℚ), (1652 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 25 26 m (25 / 101 : ℚ) (26 / 105 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1651 10000 25 101 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 26 105 1652 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10123 / 10000 : ℚ), (10128 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 25 26 m (106 / 105 : ℚ) (102 / 101 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10123 10000 106 105 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 102 101 10128 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13434 / 10000 : ℚ), (13438 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 25 26 m (44 / 35 : ℚ) (127 / 101 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13434 10000 44 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 127 101 13438 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28581 / 10000 : ℚ), (28587 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 25 26 m (79 / 35 : ℚ) (228 / 101 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28581 10000 79 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 228 101 28587 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b22 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 28) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1652 / 10000 : ℚ), (1654 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 27 28 m (27 / 109 : ℚ) (28 / 113 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1652 10000 27 109 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 28 113 1654 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10114 / 10000 : ℚ), (10119 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 27 28 m (114 / 113 : ℚ) (110 / 109 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10114 10000 114 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 110 109 10119 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13427 / 10000 : ℚ), (13431 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 27 28 m (142 / 113 : ℚ) (137 / 109 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13427 10000 142 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 137 109 13431 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28573 / 10000 : ℚ), (28578 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 27 28 m (255 / 113 : ℚ) (246 / 109 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28573 10000 255 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 246 109 28578 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b23 (m : ℕ) (hlo : 29 ≤ m) (hhi : m ≤ 31) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1653 / 10000 : ℚ), (1656 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 29 31 m (29 / 117 : ℚ) (31 / 125 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1653 10000 29 117 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 125 1656 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10103 / 10000 : ℚ), (10111 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 29 31 m (126 / 125 : ℚ) (118 / 117 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10103 10000 126 125 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 118 117 10111 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13418 / 10000 : ℚ), (13424 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 29 31 m (157 / 125 : ℚ) (49 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13418 10000 157 125 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 39 13424 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28563 / 10000 : ℚ), (28570 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 29 31 m (282 / 125 : ℚ) (88 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28563 10000 282 125 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 88 39 28570 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b24 (m : ℕ) (hlo : 32 ≤ m) (hhi : m ≤ 34) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1655 / 10000 : ℚ), (1657 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 32 34 m (32 / 129 : ℚ) (34 / 137 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1655 10000 32 129 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 137 1657 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10094 / 10000 : ℚ), (10101 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 32 34 m (138 / 137 : ℚ) (130 / 129 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10094 10000 138 137 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 130 129 10101 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13411 / 10000 : ℚ), (13416 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 32 34 m (172 / 137 : ℚ) (54 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13411 10000 172 137 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 54 43 13416 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28554 / 10000 : ℚ), (28561 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 32 34 m (309 / 137 : ℚ) (97 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28554 10000 309 137 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 97 43 28561 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b25 (m : ℕ) (hlo : 35 ≤ m) (hhi : m ≤ 38) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1657 / 10000 : ℚ), (1659 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 35 38 m (35 / 141 : ℚ) (38 / 153 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1657 10000 35 141 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 38 153 1659 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10084 / 10000 : ℚ), (10092 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 35 38 m (154 / 153 : ℚ) (142 / 141 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10084 10000 154 153 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 142 141 10092 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13403 / 10000 : ℚ), (13409 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 35 38 m (64 / 51 : ℚ) (59 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13403 10000 64 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 47 13409 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28545 / 10000 : ℚ), (28553 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 35 38 m (115 / 51 : ℚ) (106 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28545 10000 115 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 106 47 28553 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b26 (m : ℕ) (hlo : 39 ≤ m) (hhi : m ≤ 43) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1658 / 10000 : ℚ), (1660 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 39 43 m (39 / 157 : ℚ) (43 / 173 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1658 10000 39 157 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 173 1660 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10074 / 10000 : ℚ), (10083 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 39 43 m (174 / 173 : ℚ) (158 / 157 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10074 10000 174 173 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 158 157 10083 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13395 / 10000 : ℚ), (13402 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 39 43 m (217 / 173 : ℚ) (197 / 157 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13395 10000 217 173 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 197 157 13402 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28536 / 10000 : ℚ), (28544 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 39 43 m (390 / 173 : ℚ) (354 / 157 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28536 10000 390 173 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 354 157 28544 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b27 (m : ℕ) (hlo : 44 ≤ m) (hhi : m ≤ 49) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1660 / 10000 : ℚ), (1662 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 44 49 m (44 / 177 : ℚ) (49 / 197 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1660 10000 44 177 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 197 1662 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10065 / 10000 : ℚ), (10073 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 44 49 m (198 / 197 : ℚ) (178 / 177 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10065 10000 198 197 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 178 177 10073 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13388 / 10000 : ℚ), (13394 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 44 49 m (247 / 197 : ℚ) (74 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13388 10000 247 197 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 74 59 13394 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28527 / 10000 : ℚ), (28535 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 44 49 m (444 / 197 : ℚ) (133 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28527 10000 444 197 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 133 59 28535 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b28 (m : ℕ) (hlo : 50 ≤ m) (hhi : m ≤ 56) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1661 / 10000 : ℚ), (1663 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 50 56 m (50 / 201 : ℚ) (56 / 225 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1661 10000 50 201 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 56 225 1663 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10057 / 10000 : ℚ), (10065 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 50 56 m (226 / 225 : ℚ) (202 / 201 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10057 10000 226 225 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 202 201 10065 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13381 / 10000 : ℚ), (13388 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 50 56 m (94 / 75 : ℚ) (84 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13381 10000 94 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 84 67 13388 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28519 / 10000 : ℚ), (28527 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 50 56 m (169 / 75 : ℚ) (151 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28519 10000 169 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 151 67 28527 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b29 (m : ℕ) (hlo : 57 ≤ m) (hhi : m ≤ 65) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1662 / 10000 : ℚ), (1665 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 57 65 m (57 / 229 : ℚ) (65 / 261 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1662 10000 57 229 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 65 261 1665 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10049 / 10000 : ℚ), (10057 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 57 65 m (262 / 261 : ℚ) (230 / 229 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10049 10000 262 261 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 230 229 10057 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13375 / 10000 : ℚ), (13381 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 57 65 m (109 / 87 : ℚ) (287 / 229 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13375 10000 109 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 287 229 13381 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28512 / 10000 : ℚ), (28519 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 57 65 m (196 / 87 : ℚ) (516 / 229 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28512 10000 196 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 516 229 28519 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b30 (m : ℕ) (hlo : 66 ≤ m) (hhi : m ≤ 78) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1664 / 10000 : ℚ), (1666 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 66 78 m (66 / 265 : ℚ) (78 / 313 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1664 10000 66 265 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 78 313 1666 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10041 / 10000 : ℚ), (10049 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 66 78 m (314 / 313 : ℚ) (266 / 265 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10041 10000 314 313 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 266 265 10049 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13368 / 10000 : ℚ), (13375 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 66 78 m (392 / 313 : ℚ) (332 / 265 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13368 10000 392 313 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 332 265 13375 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28504 / 10000 : ℚ), (28512 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 66 78 m (705 / 313 : ℚ) (597 / 265 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28504 10000 705 313 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 597 265 28512 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b31 (m : ℕ) (hlo : 79 ≤ m) (hhi : m ≤ 99) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1665 / 10000 : ℚ), (1667 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 79 99 m (79 / 317 : ℚ) (99 / 397 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1665 10000 79 317 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 99 397 1667 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10032 / 10000 : ℚ), (10041 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 79 99 m (398 / 397 : ℚ) (318 / 317 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10032 10000 398 397 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 318 317 10041 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13361 / 10000 : ℚ), (13369 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 79 99 m (497 / 397 : ℚ) (397 / 317 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13361 10000 497 397 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 397 317 13369 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28496 / 10000 : ℚ), (28504 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 79 99 m (894 / 397 : ℚ) (714 / 317 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28496 10000 894 397 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 714 317 28504 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b32 (m : ℕ) (hlo : 100 ≤ m) (hhi : m ≤ 134) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1667 / 10000 : ℚ), (1669 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 100 134 m (100 / 401 : ℚ) (134 / 537 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1667 10000 100 401 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 134 537 1669 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10024 / 10000 : ℚ), (10033 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 100 134 m (538 / 537 : ℚ) (402 / 401 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10024 10000 538 537 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 402 401 10033 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13354 / 10000 : ℚ), (13362 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 100 134 m (224 / 179 : ℚ) (502 / 401 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13354 10000 224 179 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 502 401 13362 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28488 / 10000 : ℚ), (28496 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 100 134 m (403 / 179 : ℚ) (903 / 401 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28488 10000 403 179 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 903 401 28496 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b33 (m : ℕ) (hlo : 135 ≤ m) (hhi : m ≤ 207) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1668 / 10000 : ℚ), (1670 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 135 207 m (135 / 541 : ℚ) (207 / 829 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1668 10000 135 541 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 207 829 1670 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10015 / 10000 : ℚ), (10024 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 135 207 m (830 / 829 : ℚ) (542 / 541 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10015 10000 830 829 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 542 541 10024 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13348 / 10000 : ℚ), (13355 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 135 207 m (1037 / 829 : ℚ) (677 / 541 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13348 10000 1037 829 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 677 541 13355 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28480 / 10000 : ℚ), (28488 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 135 207 m (1866 / 829 : ℚ) (1218 / 541 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28480 10000 1866 829 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1218 541 28488 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b34 (m : ℕ) (hlo : 208 ≤ m) (hhi : m ≤ 402) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1669 / 10000 : ℚ), (1672 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 1 208 402 m (208 / 833 : ℚ) (402 / 1609 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1669 10000 208 833 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 402 1609 1672 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10008 / 10000 : ℚ), (10016 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 1 208 402 m (1610 / 1609 : ℚ) (834 / 833 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10008 10000 1610 1609 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 834 833 10016 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13342 / 10000 : ℚ), (13349 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 1 208 402 m (2012 / 1609 : ℚ) (1042 / 833 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13342 10000 2012 1609 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1042 833 13349 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28472 / 10000 : ℚ), (28480 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 3 4 1 208 402 m (3621 / 1609 : ℚ) (1875 / 833 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28472 10000 3621 1609 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1875 833 28480 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_b35 (m : ℕ) (hlo : 403 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 1)) ⟨(1671 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 0 4 1 403 m (403 / 1613 : ℚ) (1 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1671 10000 403 1613 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 1)) ⟨(10000 / 10000 : ℚ), (10008 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 2 4 1 403 m (1 / 1 : ℚ) (1614 / 1613 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1614 1613 10008 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 1)) ⟨(13335 / 10000 : ℚ), (13343 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 2 4 1 403 m (5 / 4 : ℚ) (2017 / 1613 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2017 1613 13343 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 3) / W (4 * m + 1)) ⟨(28465 / 10000 : ℚ), (28473 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 3) (4 * m + 1) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 3 4 1 403 m (9 / 4 : ℚ) (3630 / 1613 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 3 : ℕ) : ℝ) / ((4 * m + 1 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 3) / (4 * m + 1) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3630 1613 28473 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r3_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 1)) (W (4 * m + 2) / W (4 * m + 1))
      (W (5 * m + 2) / W (4 * m + 1)) (W (9 * m + 3) / W (4 * m + 1))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r3_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r3_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r3_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r3_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r3_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r3_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r3_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r3_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r3_b8 m (by omega) h8
  by_cases h9 : m ≤ 11
  · exact ray_r3_b9 m (by omega) h9
  by_cases h10 : m ≤ 12
  · exact ray_r3_b10 m (by omega) h10
  by_cases h11 : m ≤ 13
  · exact ray_r3_b11 m (by omega) h11
  by_cases h12 : m ≤ 14
  · exact ray_r3_b12 m (by omega) h12
  by_cases h13 : m ≤ 15
  · exact ray_r3_b13 m (by omega) h13
  by_cases h14 : m ≤ 16
  · exact ray_r3_b14 m (by omega) h14
  by_cases h15 : m ≤ 17
  · exact ray_r3_b15 m (by omega) h15
  by_cases h16 : m ≤ 18
  · exact ray_r3_b16 m (by omega) h16
  by_cases h17 : m ≤ 19
  · exact ray_r3_b17 m (by omega) h17
  by_cases h18 : m ≤ 20
  · exact ray_r3_b18 m (by omega) h18
  by_cases h19 : m ≤ 22
  · exact ray_r3_b19 m (by omega) h19
  by_cases h20 : m ≤ 24
  · exact ray_r3_b20 m (by omega) h20
  by_cases h21 : m ≤ 26
  · exact ray_r3_b21 m (by omega) h21
  by_cases h22 : m ≤ 28
  · exact ray_r3_b22 m (by omega) h22
  by_cases h23 : m ≤ 31
  · exact ray_r3_b23 m (by omega) h23
  by_cases h24 : m ≤ 34
  · exact ray_r3_b24 m (by omega) h24
  by_cases h25 : m ≤ 38
  · exact ray_r3_b25 m (by omega) h25
  by_cases h26 : m ≤ 43
  · exact ray_r3_b26 m (by omega) h26
  by_cases h27 : m ≤ 49
  · exact ray_r3_b27 m (by omega) h27
  by_cases h28 : m ≤ 56
  · exact ray_r3_b28 m (by omega) h28
  by_cases h29 : m ≤ 65
  · exact ray_r3_b29 m (by omega) h29
  by_cases h30 : m ≤ 78
  · exact ray_r3_b30 m (by omega) h30
  by_cases h31 : m ≤ 99
  · exact ray_r3_b31 m (by omega) h31
  by_cases h32 : m ≤ 134
  · exact ray_r3_b32 m (by omega) h32
  by_cases h33 : m ≤ 207
  · exact ray_r3_b33 m (by omega) h33
  by_cases h34 : m ≤ 402
  · exact ray_r3_b34 m (by omega) h34
  exact ray_r3_b35 m (by omega)

private theorem ray_r4_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1254 / 10000 : ℚ), (1255 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 2 2 m (1 / 5 : ℚ) (1 / 5 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1254 10000 1 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 5 1255 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 2 2 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(12651 / 10000 : ℚ), (12652 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 2 2 m (6 / 5 : ℚ) (6 / 5 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 12651 10000 6 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 5 12652 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(27651 / 10000 : ℚ), (27652 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 2 2 m (11 / 5 : ℚ) (11 / 5 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 27651 10000 11 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 5 27652 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1370 / 10000 : ℚ), (1371 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 3 3 m (3 / 14 : ℚ) (3 / 14 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1370 10000 3 14 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 14 1371 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 3 3 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(12846 / 10000 : ℚ), (12847 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 3 3 m (17 / 14 : ℚ) (17 / 14 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 12846 10000 17 14 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 14 12847 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(27883 / 10000 : ℚ), (27884 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 3 3 m (31 / 14 : ℚ) (31 / 14 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 27883 10000 31 14 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 14 27884 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1436 / 10000 : ℚ), (1437 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 4 4 m (2 / 9 : ℚ) (2 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1436 10000 2 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 9 1437 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 4 4 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(12954 / 10000 : ℚ), (12955 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 4 4 m (11 / 9 : ℚ) (11 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 12954 10000 11 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 9 12955 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28012 / 10000 : ℚ), (28013 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 4 4 m (20 / 9 : ℚ) (20 / 9 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28012 10000 20 9 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 20 9 28013 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1478 / 10000 : ℚ), (1479 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 5 5 m (5 / 22 : ℚ) (5 / 22 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1478 10000 5 22 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 22 1479 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 5 5 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13023 / 10000 : ℚ), (13024 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 5 5 m (27 / 22 : ℚ) (27 / 22 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13023 10000 27 22 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 27 22 13024 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28094 / 10000 : ℚ), (28095 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 5 5 m (49 / 22 : ℚ) (49 / 22 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28094 10000 49 22 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 22 28095 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1508 / 10000 : ℚ), (1509 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 6 6 m (3 / 13 : ℚ) (3 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1508 10000 3 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 13 1509 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 6 6 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13071 / 10000 : ℚ), (13072 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 6 6 m (16 / 13 : ℚ) (16 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13071 10000 16 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 13 13072 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28151 / 10000 : ℚ), (28152 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 6 6 m (29 / 13 : ℚ) (29 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28151 10000 29 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 13 28152 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1529 / 10000 : ℚ), (1530 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 7 7 m (7 / 30 : ℚ) (7 / 30 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1529 10000 7 30 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 30 1530 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 7 7 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13106 / 10000 : ℚ), (13107 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 7 7 m (37 / 30 : ℚ) (37 / 30 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13106 10000 37 30 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 30 13107 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28193 / 10000 : ℚ), (28194 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 7 7 m (67 / 30 : ℚ) (67 / 30 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28193 10000 67 30 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 67 30 28194 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1546 / 10000 : ℚ), (1547 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 8 8 m (4 / 17 : ℚ) (4 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1546 10000 4 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 17 1547 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 8 8 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13133 / 10000 : ℚ), (13134 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 8 8 m (21 / 17 : ℚ) (21 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13133 10000 21 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 17 13134 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28225 / 10000 : ℚ), (28226 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 8 8 m (38 / 17 : ℚ) (38 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28225 10000 38 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 38 17 28226 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1559 / 10000 : ℚ), (1560 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 9 9 m (9 / 38 : ℚ) (9 / 38 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1559 10000 9 38 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 38 1560 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 9 9 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13154 / 10000 : ℚ), (13155 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 9 9 m (47 / 38 : ℚ) (47 / 38 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13154 10000 47 38 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 47 38 13155 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28250 / 10000 : ℚ), (28251 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 9 9 m (85 / 38 : ℚ) (85 / 38 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28250 10000 85 38 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 85 38 28251 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1570 / 10000 : ℚ), (1571 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 10 10 m (5 / 21 : ℚ) (5 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1570 10000 5 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 21 1571 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 10 10 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13172 / 10000 : ℚ), (13173 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 10 10 m (26 / 21 : ℚ) (26 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13172 10000 26 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 26 21 13173 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28271 / 10000 : ℚ), (28272 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 10 10 m (47 / 21 : ℚ) (47 / 21 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28271 10000 47 21 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 47 21 28272 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 11) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1579 / 10000 : ℚ), (1580 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 11 11 m (11 / 46 : ℚ) (11 / 46 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1579 10000 11 46 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 46 1580 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 11 11 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13186 / 10000 : ℚ), (13187 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 11 11 m (57 / 46 : ℚ) (57 / 46 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13186 10000 57 46 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 57 46 13187 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28288 / 10000 : ℚ), (28289 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 11 11 m (103 / 46 : ℚ) (103 / 46 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28288 10000 103 46 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 103 46 28289 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b10 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1586 / 10000 : ℚ), (1587 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 12 12 m (6 / 25 : ℚ) (6 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1586 10000 6 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 25 1587 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 12 12 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13198 / 10000 : ℚ), (13199 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 12 12 m (31 / 25 : ℚ) (31 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13198 10000 31 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 25 13199 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28302 / 10000 : ℚ), (28303 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 12 12 m (56 / 25 : ℚ) (56 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28302 10000 56 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 56 25 28303 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b11 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 13) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1592 / 10000 : ℚ), (1593 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 13 13 m (13 / 54 : ℚ) (13 / 54 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1592 10000 13 54 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 54 1593 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 13 13 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13208 / 10000 : ℚ), (13209 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 13 13 m (67 / 54 : ℚ) (67 / 54 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13208 10000 67 54 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 67 54 13209 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28314 / 10000 : ℚ), (28315 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 13 13 m (121 / 54 : ℚ) (121 / 54 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28314 10000 121 54 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 121 54 28315 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b12 (m : ℕ) (hlo : 14 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1598 / 10000 : ℚ), (1599 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 14 14 m (7 / 29 : ℚ) (7 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1598 10000 7 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 29 1599 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 14 14 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13217 / 10000 : ℚ), (13218 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 14 14 m (36 / 29 : ℚ) (36 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13217 10000 36 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 36 29 13218 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28324 / 10000 : ℚ), (28325 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 14 14 m (65 / 29 : ℚ) (65 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28324 10000 65 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 65 29 28325 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b13 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 16) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1603 / 10000 : ℚ), (1608 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 15 16 m (15 / 62 : ℚ) (8 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1603 10000 15 62 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 33 1608 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 15 16 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13224 / 10000 : ℚ), (13232 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 15 16 m (77 / 62 : ℚ) (41 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13224 10000 77 62 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 33 13232 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28333 / 10000 : ℚ), (28342 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 15 16 m (139 / 62 : ℚ) (74 / 33 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28333 10000 139 62 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 74 33 28342 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b14 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1611 / 10000 : ℚ), (1615 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 17 18 m (17 / 70 : ℚ) (9 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1611 10000 17 70 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 37 1615 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 17 18 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13237 / 10000 : ℚ), (13243 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 17 18 m (87 / 70 : ℚ) (46 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13237 10000 87 70 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 46 37 13243 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28348 / 10000 : ℚ), (28356 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 17 18 m (157 / 70 : ℚ) (83 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28348 10000 157 70 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 83 37 28356 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b15 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 20) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1617 / 10000 : ℚ), (1620 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 19 20 m (19 / 78 : ℚ) (10 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1617 10000 19 78 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 41 1620 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 19 20 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13247 / 10000 : ℚ), (13252 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 19 20 m (97 / 78 : ℚ) (51 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13247 10000 97 78 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 51 41 13252 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28360 / 10000 : ℚ), (28366 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 19 20 m (175 / 78 : ℚ) (92 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28360 10000 175 78 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 92 41 28366 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b16 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 23) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1622 / 10000 : ℚ), (1627 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 21 23 m (21 / 86 : ℚ) (23 / 94 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1622 10000 21 86 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 94 1627 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 21 23 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13255 / 10000 : ℚ), (13263 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 21 23 m (107 / 86 : ℚ) (117 / 94 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13255 10000 107 86 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 117 94 13263 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28370 / 10000 : ℚ), (28379 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 21 23 m (193 / 86 : ℚ) (211 / 94 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28370 10000 193 86 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 211 94 28379 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b17 (m : ℕ) (hlo : 24 ≤ m) (hhi : m ≤ 26) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1628 / 10000 : ℚ), (1632 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 24 26 m (12 / 49 : ℚ) (13 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1628 10000 12 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 53 1632 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 24 26 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13265 / 10000 : ℚ), (13271 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 24 26 m (61 / 49 : ℚ) (66 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13265 10000 61 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 66 53 13271 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28382 / 10000 : ℚ), (28389 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 24 26 m (110 / 49 : ℚ) (119 / 53 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28382 10000 110 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 119 53 28389 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b18 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 30) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1633 / 10000 : ℚ), (1638 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 27 30 m (27 / 110 : ℚ) (15 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1633 10000 27 110 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 61 1638 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 27 30 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13273 / 10000 : ℚ), (13280 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 27 30 m (137 / 110 : ℚ) (76 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13273 10000 137 110 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 76 61 13280 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28391 / 10000 : ℚ), (28399 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 27 30 m (247 / 110 : ℚ) (137 / 61 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28391 10000 247 110 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 137 61 28399 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b19 (m : ℕ) (hlo : 31 ≤ m) (hhi : m ≤ 36) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1638 / 10000 : ℚ), (1643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 31 36 m (31 / 126 : ℚ) (18 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1638 10000 31 126 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 18 73 1643 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 31 36 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13281 / 10000 : ℚ), (13289 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 31 36 m (157 / 126 : ℚ) (91 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13281 10000 157 126 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 91 73 13289 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28400 / 10000 : ℚ), (28410 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 31 36 m (283 / 126 : ℚ) (164 / 73 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28400 10000 283 126 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 164 73 28410 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b20 (m : ℕ) (hlo : 37 ≤ m) (hhi : m ≤ 43) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1643 / 10000 : ℚ), (1648 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 37 43 m (37 / 150 : ℚ) (43 / 174 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1643 10000 37 150 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 174 1648 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 37 43 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13289 / 10000 : ℚ), (13297 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 37 43 m (187 / 150 : ℚ) (217 / 174 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13289 10000 187 150 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 217 174 13297 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28410 / 10000 : ℚ), (28419 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 37 43 m (337 / 150 : ℚ) (391 / 174 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28410 10000 337 150 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 391 174 28419 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b21 (m : ℕ) (hlo : 44 ≤ m) (hhi : m ≤ 55) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1648 / 10000 : ℚ), (1653 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 44 55 m (22 / 89 : ℚ) (55 / 222 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1648 10000 22 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 55 222 1653 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 44 55 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13296 / 10000 : ℚ), (13305 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 44 55 m (111 / 89 : ℚ) (277 / 222 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13296 10000 111 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 277 222 13305 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28419 / 10000 : ℚ), (28429 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 44 55 m (200 / 89 : ℚ) (499 / 222 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28419 10000 200 89 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 499 222 28429 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b22 (m : ℕ) (hlo : 56 ≤ m) (hhi : m ≤ 74) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1653 / 10000 : ℚ), (1658 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 56 74 m (28 / 113 : ℚ) (37 / 149 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1653 10000 28 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 149 1658 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 56 74 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13305 / 10000 : ℚ), (13313 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 56 74 m (141 / 113 : ℚ) (186 / 149 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13305 10000 141 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 186 149 13313 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28429 / 10000 : ℚ), (28438 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 56 74 m (254 / 113 : ℚ) (335 / 149 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28429 10000 254 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 335 149 28438 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b23 (m : ℕ) (hlo : 75 ≤ m) (hhi : m ≤ 114) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1658 / 10000 : ℚ), (1663 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 75 114 m (75 / 302 : ℚ) (57 / 229 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1658 10000 75 302 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 57 229 1663 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 75 114 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13312 / 10000 : ℚ), (13321 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 75 114 m (377 / 302 : ℚ) (286 / 229 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13312 10000 377 302 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 286 229 13321 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28438 / 10000 : ℚ), (28448 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 75 114 m (679 / 302 : ℚ) (515 / 229 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28438 10000 679 302 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 515 229 28448 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b24 (m : ℕ) (hlo : 115 ≤ m) (hhi : m ≤ 244) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1663 / 10000 : ℚ), (1668 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 0 4 2 115 244 m (115 / 462 : ℚ) (122 / 489 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1663 10000 115 462 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 122 489 1668 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 115 244 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13320 / 10000 : ℚ), (13329 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 2 4 2 115 244 m (577 / 462 : ℚ) (611 / 489 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13320 10000 577 462 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 611 489 13329 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28447 / 10000 : ℚ), (28457 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 4 4 2 115 244 m (1039 / 462 : ℚ) (1100 / 489 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28447 10000 1039 462 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1100 489 28457 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_b25 (m : ℕ) (hlo : 245 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 0) / W (4 * m + 2)) ⟨(1668 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 0) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 0 4 2 245 m (245 / 982 : ℚ) (1 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 0 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 0) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1668 10000 245 982 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 4 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 2 4 2 245 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 2) / W (4 * m + 2)) ⟨(13328 / 10000 : ℚ), (13336 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 2 4 2 245 m (1227 / 982 : ℚ) (5 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13328 10000 1227 982 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 4 13336 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 4) / W (4 * m + 2)) ⟨(28456 / 10000 : ℚ), (28466 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 4 4 2 245 m (2209 / 982 : ℚ) (9 / 4 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28456 10000 2209 982 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 4 28466 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r4_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 0) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 2) / W (4 * m + 2)) (W (9 * m + 4) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r4_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r4_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r4_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r4_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r4_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r4_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r4_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r4_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r4_b8 m (by omega) h8
  by_cases h9 : m ≤ 11
  · exact ray_r4_b9 m (by omega) h9
  by_cases h10 : m ≤ 12
  · exact ray_r4_b10 m (by omega) h10
  by_cases h11 : m ≤ 13
  · exact ray_r4_b11 m (by omega) h11
  by_cases h12 : m ≤ 14
  · exact ray_r4_b12 m (by omega) h12
  by_cases h13 : m ≤ 16
  · exact ray_r4_b13 m (by omega) h13
  by_cases h14 : m ≤ 18
  · exact ray_r4_b14 m (by omega) h14
  by_cases h15 : m ≤ 20
  · exact ray_r4_b15 m (by omega) h15
  by_cases h16 : m ≤ 23
  · exact ray_r4_b16 m (by omega) h16
  by_cases h17 : m ≤ 26
  · exact ray_r4_b17 m (by omega) h17
  by_cases h18 : m ≤ 30
  · exact ray_r4_b18 m (by omega) h18
  by_cases h19 : m ≤ 36
  · exact ray_r4_b19 m (by omega) h19
  by_cases h20 : m ≤ 43
  · exact ray_r4_b20 m (by omega) h20
  by_cases h21 : m ≤ 55
  · exact ray_r4_b21 m (by omega) h21
  by_cases h22 : m ≤ 74
  · exact ray_r4_b22 m (by omega) h22
  by_cases h23 : m ≤ 114
  · exact ray_r4_b23 m (by omega) h23
  by_cases h24 : m ≤ 244
  · exact ray_r4_b24 m (by omega) h24
  exact ray_r4_b25 m (by omega)

private theorem ray_r5_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(2115 / 10000 : ℚ), (2116 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 2 2 m (3 / 10 : ℚ) (3 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 2115 10000 3 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 10 2116 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 2 2 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(14027 / 10000 : ℚ), (14028 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 2 2 m (13 / 10 : ℚ) (13 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14027 10000 13 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 10 14028 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(29283 / 10000 : ℚ), (29284 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 2 2 m (23 / 10 : ℚ) (23 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29283 10000 23 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 10 29284 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1986 / 10000 : ℚ), (1987 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 3 3 m (2 / 7 : ℚ) (2 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1986 10000 2 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 7 1987 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 3 3 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13829 / 10000 : ℚ), (13830 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 3 3 m (9 / 7 : ℚ) (9 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13829 10000 9 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 7 13830 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(29049 / 10000 : ℚ), (29050 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 3 3 m (16 / 7 : ℚ) (16 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29049 10000 16 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 7 29050 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1915 / 10000 : ℚ), (1916 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 4 4 m (5 / 18 : ℚ) (5 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1915 10000 5 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 18 1916 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 4 4 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13719 / 10000 : ℚ), (13720 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 4 4 m (23 / 18 : ℚ) (23 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13719 10000 23 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 18 13720 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28919 / 10000 : ℚ), (28920 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 4 4 m (41 / 18 : ℚ) (41 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28919 10000 41 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 18 28920 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1871 / 10000 : ℚ), (1872 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 5 5 m (3 / 11 : ℚ) (3 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1871 10000 3 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 11 1872 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 5 5 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13649 / 10000 : ℚ), (13650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 5 5 m (14 / 11 : ℚ) (14 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13649 10000 14 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 11 13650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28836 / 10000 : ℚ), (28837 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 5 5 m (25 / 11 : ℚ) (25 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28836 10000 25 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 11 28837 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1840 / 10000 : ℚ), (1841 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 6 6 m (7 / 26 : ℚ) (7 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1840 10000 7 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 26 1841 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 6 6 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13600 / 10000 : ℚ), (13601 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 6 6 m (33 / 26 : ℚ) (33 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13600 10000 33 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 26 13601 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28779 / 10000 : ℚ), (28780 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 6 6 m (59 / 26 : ℚ) (59 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28779 10000 59 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 26 28780 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1817 / 10000 : ℚ), (1818 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 7 7 m (4 / 15 : ℚ) (4 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1817 10000 4 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 15 1818 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 7 7 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13565 / 10000 : ℚ), (13566 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 7 7 m (19 / 15 : ℚ) (19 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13565 10000 19 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 15 13566 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28737 / 10000 : ℚ), (28738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 7 7 m (34 / 15 : ℚ) (34 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28737 10000 34 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 15 28738 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1800 / 10000 : ℚ), (1801 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 8 8 m (9 / 34 : ℚ) (9 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1800 10000 9 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 34 1801 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 8 8 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13538 / 10000 : ℚ), (13539 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 8 8 m (43 / 34 : ℚ) (43 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13538 10000 43 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 34 13539 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28705 / 10000 : ℚ), (28706 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 8 8 m (77 / 34 : ℚ) (77 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28705 10000 77 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 77 34 28706 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1786 / 10000 : ℚ), (1787 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 9 9 m (5 / 19 : ℚ) (5 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1786 10000 5 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 19 1787 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 9 9 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13517 / 10000 : ℚ), (13518 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 9 9 m (24 / 19 : ℚ) (24 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13517 10000 24 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 24 19 13518 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28680 / 10000 : ℚ), (28681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 9 9 m (43 / 19 : ℚ) (43 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28680 10000 43 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 19 28681 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1775 / 10000 : ℚ), (1776 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 10 10 m (11 / 42 : ℚ) (11 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1775 10000 11 42 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 42 1776 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 10 10 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13499 / 10000 : ℚ), (13500 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 10 10 m (53 / 42 : ℚ) (53 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13499 10000 53 42 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 53 42 13500 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28659 / 10000 : ℚ), (28660 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 10 10 m (95 / 42 : ℚ) (95 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28659 10000 95 42 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 95 42 28660 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 11) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1766 / 10000 : ℚ), (1767 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 11 11 m (6 / 23 : ℚ) (6 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1766 10000 6 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 23 1767 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 11 11 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13485 / 10000 : ℚ), (13486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 11 11 m (29 / 23 : ℚ) (29 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13485 10000 29 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 23 13486 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28642 / 10000 : ℚ), (28643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 11 11 m (52 / 23 : ℚ) (52 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28642 10000 52 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 23 28643 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b10 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1759 / 10000 : ℚ), (1760 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 12 12 m (13 / 50 : ℚ) (13 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1759 10000 13 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 50 1760 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 12 12 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13473 / 10000 : ℚ), (13474 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 12 12 m (63 / 50 : ℚ) (63 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13473 10000 63 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 63 50 13474 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28628 / 10000 : ℚ), (28629 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 12 12 m (113 / 50 : ℚ) (113 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28628 10000 113 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 113 50 28629 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b11 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 13) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1752 / 10000 : ℚ), (1753 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 13 13 m (7 / 27 : ℚ) (7 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1752 10000 7 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 27 1753 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 13 13 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13463 / 10000 : ℚ), (13464 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 13 13 m (34 / 27 : ℚ) (34 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13463 10000 34 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 27 13464 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28616 / 10000 : ℚ), (28617 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 13 13 m (61 / 27 : ℚ) (61 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28616 10000 61 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 27 28617 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b12 (m : ℕ) (hlo : 14 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1747 / 10000 : ℚ), (1748 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 14 14 m (15 / 58 : ℚ) (15 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1747 10000 15 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 58 1748 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 14 14 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13454 / 10000 : ℚ), (13455 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 14 14 m (73 / 58 : ℚ) (73 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13454 10000 73 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 73 58 13455 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28606 / 10000 : ℚ), (28607 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 14 14 m (131 / 58 : ℚ) (131 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28606 10000 131 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 131 58 28607 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b13 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 16) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1738 / 10000 : ℚ), (1743 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 15 16 m (17 / 66 : ℚ) (8 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1738 10000 17 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 31 1743 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 15 16 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13439 / 10000 : ℚ), (13447 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 15 16 m (83 / 66 : ℚ) (39 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13439 10000 83 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 31 13447 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28588 / 10000 : ℚ), (28597 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 15 16 m (149 / 66 : ℚ) (70 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28588 10000 149 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 70 31 28597 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b14 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1730 / 10000 : ℚ), (1735 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 17 18 m (19 / 74 : ℚ) (9 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1730 10000 19 74 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 35 1735 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 17 18 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13428 / 10000 : ℚ), (13435 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 17 18 m (93 / 74 : ℚ) (44 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13428 10000 93 74 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 44 35 13435 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28575 / 10000 : ℚ), (28582 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 17 18 m (167 / 74 : ℚ) (79 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28575 10000 167 74 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 79 35 28582 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b15 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 21) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1722 / 10000 : ℚ), (1728 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 19 21 m (11 / 43 : ℚ) (10 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1722 10000 11 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 39 1728 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 19 21 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13415 / 10000 : ℚ), (13424 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 19 21 m (54 / 43 : ℚ) (49 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13415 10000 54 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 39 13424 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28560 / 10000 : ℚ), (28570 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 19 21 m (97 / 43 : ℚ) (88 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28560 10000 97 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 88 39 28570 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b16 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 24) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1716 / 10000 : ℚ), (1721 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 22 24 m (25 / 98 : ℚ) (23 / 90 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1716 10000 25 98 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 90 1721 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 22 24 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13405 / 10000 : ℚ), (13413 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 22 24 m (123 / 98 : ℚ) (113 / 90 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13405 10000 123 98 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 113 90 13413 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28548 / 10000 : ℚ), (28556 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 22 24 m (221 / 98 : ℚ) (203 / 90 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28548 10000 221 98 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 203 90 28556 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b17 (m : ℕ) (hlo : 25 ≤ m) (hhi : m ≤ 28) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1710 / 10000 : ℚ), (1715 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 25 28 m (29 / 114 : ℚ) (13 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1710 10000 29 114 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 51 1715 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 25 28 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13396 / 10000 : ℚ), (13404 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 25 28 m (143 / 114 : ℚ) (64 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13396 10000 143 114 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 64 51 13404 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28536 / 10000 : ℚ), (28546 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 25 28 m (257 / 114 : ℚ) (115 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28536 10000 257 114 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 115 51 28546 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b18 (m : ℕ) (hlo : 29 ≤ m) (hhi : m ≤ 33) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1704 / 10000 : ℚ), (1710 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 29 33 m (17 / 67 : ℚ) (15 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1704 10000 17 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 59 1710 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 29 33 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13387 / 10000 : ℚ), (13394 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 29 33 m (84 / 67 : ℚ) (74 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13387 10000 84 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 74 59 13394 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28526 / 10000 : ℚ), (28535 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 29 33 m (151 / 67 : ℚ) (133 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28526 10000 151 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 133 59 28535 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b19 (m : ℕ) (hlo : 34 ≤ m) (hhi : m ≤ 40) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1699 / 10000 : ℚ), (1704 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 34 40 m (41 / 162 : ℚ) (35 / 138 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1699 10000 41 162 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 35 138 1704 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 34 40 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13378 / 10000 : ℚ), (13386 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 34 40 m (203 / 162 : ℚ) (173 / 138 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13378 10000 203 162 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 173 138 13386 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28515 / 10000 : ℚ), (28525 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 34 40 m (365 / 162 : ℚ) (311 / 138 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28515 10000 365 162 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 311 138 28525 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b20 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 50) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1693 / 10000 : ℚ), (1699 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 41 50 m (51 / 202 : ℚ) (21 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1693 10000 51 202 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 83 1699 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 41 50 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13369 / 10000 : ℚ), (13378 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 41 50 m (253 / 202 : ℚ) (104 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13369 10000 253 202 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 104 83 13378 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28505 / 10000 : ℚ), (28515 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 41 50 m (455 / 202 : ℚ) (187 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28505 10000 455 202 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 187 83 28515 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b21 (m : ℕ) (hlo : 51 ≤ m) (hhi : m ≤ 67) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1688 / 10000 : ℚ), (1694 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 51 67 m (34 / 135 : ℚ) (26 / 103 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1688 10000 34 135 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 26 103 1694 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 51 67 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13361 / 10000 : ℚ), (13370 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 51 67 m (169 / 135 : ℚ) (129 / 103 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13361 10000 169 135 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 129 103 13370 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28495 / 10000 : ℚ), (28505 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 51 67 m (304 / 135 : ℚ) (232 / 103 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28495 10000 304 135 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 232 103 28505 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b22 (m : ℕ) (hlo : 68 ≤ m) (hhi : m ≤ 97) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1683 / 10000 : ℚ), (1689 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 68 97 m (49 / 195 : ℚ) (69 / 274 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1683 10000 49 195 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 69 274 1689 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 68 97 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13353 / 10000 : ℚ), (13361 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 68 97 m (244 / 195 : ℚ) (343 / 274 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13353 10000 244 195 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 343 274 13361 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28486 / 10000 : ℚ), (28496 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 68 97 m (439 / 195 : ℚ) (617 / 274 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28486 10000 439 195 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 617 274 28496 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b23 (m : ℕ) (hlo : 98 ≤ m) (hhi : m ≤ 183) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1678 / 10000 : ℚ), (1684 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 98 183 m (92 / 367 : ℚ) (99 / 394 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1678 10000 92 367 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 99 394 1684 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 98 183 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13345 / 10000 : ℚ), (13354 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 98 183 m (459 / 367 : ℚ) (493 / 394 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13345 10000 459 367 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 493 394 13354 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28476 / 10000 : ℚ), (28486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 98 183 m (826 / 367 : ℚ) (887 / 394 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28476 10000 826 367 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 887 394 28486 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b24 (m : ℕ) (hlo : 184 ≤ m) (hhi : m ≤ 1185) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1673 / 10000 : ℚ), (1679 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 184 1185 m (593 / 2371 : ℚ) (185 / 738 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1673 10000 593 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 185 738 1679 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 2 4 2 184 1185 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13337 / 10000 : ℚ), (13345 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 3 4 2 184 1185 m (2964 / 2371 : ℚ) (923 / 738 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13337 10000 2964 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 923 738 13345 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28467 / 10000 : ℚ), (28477 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 5 4 2 184 1185 m (5335 / 2371 : ℚ) (1661 / 738 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28467 10000 5335 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1661 738 28477 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_b25 (m : ℕ) (hlo : 1186 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1672 / 10000 : ℚ), (1674 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 1 4 2 1186 m (1 / 4 : ℚ) (1187 / 4746 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1187 4746 1674 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 2) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 2) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 2 4 2 1186 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 2 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 2) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 3) / W (4 * m + 2)) ⟨(13335 / 10000 : ℚ), (13338 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 3 4 2 1186 m (5 / 4 : ℚ) (5933 / 4746 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5933 4746 13338 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 5) / W (4 * m + 2)) ⟨(28465 / 10000 : ℚ), (28467 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 5) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 5 4 2 1186 m (9 / 4 : ℚ) (10679 / 4746 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 5 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 5) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10679 4746 28467 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r5_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 2) / W (4 * m + 2))
      (W (5 * m + 3) / W (4 * m + 2)) (W (9 * m + 5) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r5_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r5_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r5_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r5_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r5_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r5_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r5_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r5_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r5_b8 m (by omega) h8
  by_cases h9 : m ≤ 11
  · exact ray_r5_b9 m (by omega) h9
  by_cases h10 : m ≤ 12
  · exact ray_r5_b10 m (by omega) h10
  by_cases h11 : m ≤ 13
  · exact ray_r5_b11 m (by omega) h11
  by_cases h12 : m ≤ 14
  · exact ray_r5_b12 m (by omega) h12
  by_cases h13 : m ≤ 16
  · exact ray_r5_b13 m (by omega) h13
  by_cases h14 : m ≤ 18
  · exact ray_r5_b14 m (by omega) h14
  by_cases h15 : m ≤ 21
  · exact ray_r5_b15 m (by omega) h15
  by_cases h16 : m ≤ 24
  · exact ray_r5_b16 m (by omega) h16
  by_cases h17 : m ≤ 28
  · exact ray_r5_b17 m (by omega) h17
  by_cases h18 : m ≤ 33
  · exact ray_r5_b18 m (by omega) h18
  by_cases h19 : m ≤ 40
  · exact ray_r5_b19 m (by omega) h19
  by_cases h20 : m ≤ 50
  · exact ray_r5_b20 m (by omega) h20
  by_cases h21 : m ≤ 67
  · exact ray_r5_b21 m (by omega) h21
  by_cases h22 : m ≤ 97
  · exact ray_r5_b22 m (by omega) h22
  by_cases h23 : m ≤ 183
  · exact ray_r5_b23 m (by omega) h23
  by_cases h24 : m ≤ 1185
  · exact ray_r5_b24 m (by omega) h24
  exact ray_r5_b25 m (by omega)

private theorem ray_r6_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(2115 / 10000 : ℚ), (2116 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 2 2 m (3 / 10 : ℚ) (3 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 2115 10000 3 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 10 2116 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(11308 / 10000 : ℚ), (11309 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 2 2 m (11 / 10 : ℚ) (11 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 11308 10000 11 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 10 11309 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(15434 / 10000 : ℚ), (15435 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 2 2 m (7 / 5 : ℚ) (7 / 5 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 15434 10000 7 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 5 15435 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(30936 / 10000 : ℚ), (30937 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 2 2 m (12 / 5 : ℚ) (12 / 5 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 30936 10000 12 5 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 5 30937 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1986 / 10000 : ℚ), (1987 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 3 3 m (2 / 7 : ℚ) (2 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1986 10000 2 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2 7 1987 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10930 / 10000 : ℚ), (10931 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 3 3 m (15 / 14 : ℚ) (15 / 14 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10930 10000 15 14 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 14 10931 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(14828 / 10000 : ℚ), (14829 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 3 3 m (19 / 14 : ℚ) (19 / 14 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14828 10000 19 14 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 14 14829 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(30225 / 10000 : ℚ), (30226 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 3 3 m (33 / 14 : ℚ) (33 / 14 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 30225 10000 33 14 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 14 30226 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1915 / 10000 : ℚ), (1916 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 4 4 m (5 / 18 : ℚ) (5 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1915 10000 5 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 18 1916 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10722 / 10000 : ℚ), (10723 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 4 4 m (19 / 18 : ℚ) (19 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10722 10000 19 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 18 10723 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(14493 / 10000 : ℚ), (14494 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 4 4 m (4 / 3 : ℚ) (4 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14493 10000 4 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 3 14494 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29832 / 10000 : ℚ), (29833 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 4 4 m (7 / 3 : ℚ) (7 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29832 10000 7 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 3 29833 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1871 / 10000 : ℚ), (1872 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 5 5 m (3 / 11 : ℚ) (3 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1871 10000 3 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 11 1872 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10590 / 10000 : ℚ), (10591 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 5 5 m (23 / 22 : ℚ) (23 / 22 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10590 10000 23 22 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 22 10591 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(14281 / 10000 : ℚ), (14282 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 5 5 m (29 / 22 : ℚ) (29 / 22 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14281 10000 29 22 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 22 14282 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29582 / 10000 : ℚ), (29583 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 5 5 m (51 / 22 : ℚ) (51 / 22 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29582 10000 51 22 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 51 22 29583 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1840 / 10000 : ℚ), (1841 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 6 6 m (7 / 26 : ℚ) (7 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1840 10000 7 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 26 1841 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10498 / 10000 : ℚ), (10499 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 6 6 m (27 / 26 : ℚ) (27 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10498 10000 27 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 27 26 10499 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(14134 / 10000 : ℚ), (14135 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 6 6 m (17 / 13 : ℚ) (17 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14134 10000 17 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 13 14135 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29410 / 10000 : ℚ), (29411 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 6 6 m (30 / 13 : ℚ) (30 / 13 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29410 10000 30 13 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 30 13 29411 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1817 / 10000 : ℚ), (1818 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 7 7 m (4 / 15 : ℚ) (4 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1817 10000 4 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 15 1818 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10432 / 10000 : ℚ), (10433 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 7 7 m (31 / 30 : ℚ) (31 / 30 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10432 10000 31 30 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 30 10433 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(14027 / 10000 : ℚ), (14028 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 7 7 m (13 / 10 : ℚ) (13 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14027 10000 13 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 10 14028 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29283 / 10000 : ℚ), (29284 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 7 7 m (23 / 10 : ℚ) (23 / 10 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29283 10000 23 10 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 10 29284 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1800 / 10000 : ℚ), (1801 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 8 8 m (9 / 34 : ℚ) (9 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1800 10000 9 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 34 1801 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10381 / 10000 : ℚ), (10382 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 8 8 m (35 / 34 : ℚ) (35 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10381 10000 35 34 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 35 34 10382 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13945 / 10000 : ℚ), (13946 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 8 8 m (22 / 17 : ℚ) (22 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13945 10000 22 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 22 17 13946 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29187 / 10000 : ℚ), (29188 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 8 8 m (39 / 17 : ℚ) (39 / 17 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29187 10000 39 17 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 17 29188 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1786 / 10000 : ℚ), (1787 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 9 9 m (5 / 19 : ℚ) (5 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1786 10000 5 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 19 1787 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10340 / 10000 : ℚ), (10341 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 9 9 m (39 / 38 : ℚ) (39 / 38 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10340 10000 39 38 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 38 10341 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13881 / 10000 : ℚ), (13882 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 9 9 m (49 / 38 : ℚ) (49 / 38 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13881 10000 49 38 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 38 13882 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29111 / 10000 : ℚ), (29112 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 9 9 m (87 / 38 : ℚ) (87 / 38 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29111 10000 87 38 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 87 38 29112 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1775 / 10000 : ℚ), (1776 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 10 10 m (11 / 42 : ℚ) (11 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1775 10000 11 42 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 42 1776 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10308 / 10000 : ℚ), (10309 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 10 10 m (43 / 42 : ℚ) (43 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10308 10000 43 42 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 42 10309 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13829 / 10000 : ℚ), (13830 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 10 10 m (9 / 7 : ℚ) (9 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13829 10000 9 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 7 13830 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(29049 / 10000 : ℚ), (29050 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 10 10 m (16 / 7 : ℚ) (16 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29049 10000 16 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 7 29050 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 11) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1766 / 10000 : ℚ), (1767 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 11 11 m (6 / 23 : ℚ) (6 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1766 10000 6 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 23 1767 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10281 / 10000 : ℚ), (10282 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 11 11 m (47 / 46 : ℚ) (47 / 46 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10281 10000 47 46 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 47 46 10282 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13786 / 10000 : ℚ), (13787 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 11 11 m (59 / 46 : ℚ) (59 / 46 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13786 10000 59 46 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 46 13787 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28998 / 10000 : ℚ), (28999 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 11 11 m (105 / 46 : ℚ) (105 / 46 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28998 10000 105 46 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 105 46 28999 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b10 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1759 / 10000 : ℚ), (1760 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 12 12 m (13 / 50 : ℚ) (13 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1759 10000 13 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 50 1760 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10258 / 10000 : ℚ), (10259 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 12 12 m (51 / 50 : ℚ) (51 / 50 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10258 10000 51 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 51 50 10259 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13749 / 10000 : ℚ), (13750 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 12 12 m (32 / 25 : ℚ) (32 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13749 10000 32 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 32 25 13750 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28955 / 10000 : ℚ), (28956 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 12 12 m (57 / 25 : ℚ) (57 / 25 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28955 10000 57 25 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 57 25 28956 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b11 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 13) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1752 / 10000 : ℚ), (1753 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 13 13 m (7 / 27 : ℚ) (7 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1752 10000 7 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 27 1753 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10239 / 10000 : ℚ), (10240 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 13 13 m (55 / 54 : ℚ) (55 / 54 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10239 10000 55 54 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 55 54 10240 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13719 / 10000 : ℚ), (13720 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 13 13 m (23 / 18 : ℚ) (23 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13719 10000 23 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 18 13720 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28919 / 10000 : ℚ), (28920 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 13 13 m (41 / 18 : ℚ) (41 / 18 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28919 10000 41 18 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 18 28920 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b12 (m : ℕ) (hlo : 14 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1747 / 10000 : ℚ), (1748 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 14 14 m (15 / 58 : ℚ) (15 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1747 10000 15 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 58 1748 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10222 / 10000 : ℚ), (10223 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 14 14 m (59 / 58 : ℚ) (59 / 58 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10222 10000 59 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 58 10223 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13692 / 10000 : ℚ), (13693 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 14 14 m (37 / 29 : ℚ) (37 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13692 10000 37 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 37 29 13693 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28888 / 10000 : ℚ), (28889 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 14 14 m (66 / 29 : ℚ) (66 / 29 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28888 10000 66 29 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 66 29 28889 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b13 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 15) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1742 / 10000 : ℚ), (1743 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 15 15 m (8 / 31 : ℚ) (8 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1742 10000 8 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 31 1743 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10208 / 10000 : ℚ), (10209 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 15 15 m (63 / 62 : ℚ) (63 / 62 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10208 10000 63 62 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 63 62 10209 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13669 / 10000 : ℚ), (13670 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 15 15 m (79 / 62 : ℚ) (79 / 62 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13669 10000 79 62 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 79 62 13670 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28860 / 10000 : ℚ), (28861 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 15 15 m (141 / 62 : ℚ) (141 / 62 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28860 10000 141 62 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 141 62 28861 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b14 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 16) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1738 / 10000 : ℚ), (1739 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 16 16 m (17 / 66 : ℚ) (17 / 66 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1738 10000 17 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 66 1739 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10195 / 10000 : ℚ), (10196 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 16 16 m (67 / 66 : ℚ) (67 / 66 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10195 10000 67 66 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 67 66 10196 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13649 / 10000 : ℚ), (13650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 16 16 m (14 / 11 : ℚ) (14 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13649 10000 14 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 11 13650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28836 / 10000 : ℚ), (28837 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 16 16 m (25 / 11 : ℚ) (25 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28836 10000 25 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 11 28837 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b15 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 17) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1734 / 10000 : ℚ), (1735 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 17 17 m (9 / 35 : ℚ) (9 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1734 10000 9 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 35 1735 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10184 / 10000 : ℚ), (10185 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 17 17 m (71 / 70 : ℚ) (71 / 70 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10184 10000 71 70 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 71 70 10185 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13631 / 10000 : ℚ), (13632 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 17 17 m (89 / 70 : ℚ) (89 / 70 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13631 10000 89 70 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 89 70 13632 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28815 / 10000 : ℚ), (28816 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 17 17 m (159 / 70 : ℚ) (159 / 70 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28815 10000 159 70 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 159 70 28816 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b16 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1730 / 10000 : ℚ), (1731 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 18 18 m (19 / 74 : ℚ) (19 / 74 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1730 10000 19 74 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 74 1731 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10174 / 10000 : ℚ), (10175 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 18 18 m (75 / 74 : ℚ) (75 / 74 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10174 10000 75 74 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 75 74 10175 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13615 / 10000 : ℚ), (13616 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 18 18 m (47 / 37 : ℚ) (47 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13615 10000 47 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 47 37 13616 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28796 / 10000 : ℚ), (28797 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 18 18 m (84 / 37 : ℚ) (84 / 37 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28796 10000 84 37 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 84 37 28797 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b17 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 19) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1727 / 10000 : ℚ), (1728 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 19 19 m (10 / 39 : ℚ) (10 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1727 10000 10 39 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 39 1728 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10165 / 10000 : ℚ), (10166 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 19 19 m (79 / 78 : ℚ) (79 / 78 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10165 10000 79 78 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 79 78 10166 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13600 / 10000 : ℚ), (13601 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 19 19 m (33 / 26 : ℚ) (33 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13600 10000 33 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 26 13601 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28779 / 10000 : ℚ), (28780 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 19 19 m (59 / 26 : ℚ) (59 / 26 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28779 10000 59 26 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 26 28780 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b18 (m : ℕ) (hlo : 20 ≤ m) (hhi : m ≤ 20) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1725 / 10000 : ℚ), (1726 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 20 20 m (21 / 82 : ℚ) (21 / 82 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1725 10000 21 82 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 82 1726 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10157 / 10000 : ℚ), (10158 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 20 20 m (83 / 82 : ℚ) (83 / 82 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10157 10000 83 82 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 83 82 10158 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13587 / 10000 : ℚ), (13588 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 20 20 m (52 / 41 : ℚ) (52 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13587 10000 52 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 41 13588 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28764 / 10000 : ℚ), (28765 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 20 20 m (93 / 41 : ℚ) (93 / 41 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28764 10000 93 41 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 93 41 28765 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b19 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 21) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1722 / 10000 : ℚ), (1723 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 21 21 m (11 / 43 : ℚ) (11 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1722 10000 11 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 43 1723 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10150 / 10000 : ℚ), (10151 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 21 21 m (87 / 86 : ℚ) (87 / 86 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10150 10000 87 86 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 87 86 10151 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13576 / 10000 : ℚ), (13577 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 21 21 m (109 / 86 : ℚ) (109 / 86 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13576 10000 109 86 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 109 86 13577 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28750 / 10000 : ℚ), (28751 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 21 21 m (195 / 86 : ℚ) (195 / 86 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28750 10000 195 86 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 195 86 28751 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b20 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 22) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1720 / 10000 : ℚ), (1721 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 22 22 m (23 / 90 : ℚ) (23 / 90 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1720 10000 23 90 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 90 1721 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10143 / 10000 : ℚ), (10144 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 22 22 m (91 / 90 : ℚ) (91 / 90 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10143 10000 91 90 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 91 90 10144 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13565 / 10000 : ℚ), (13566 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 22 22 m (19 / 15 : ℚ) (19 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13565 10000 19 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 15 13566 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28737 / 10000 : ℚ), (28738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 22 22 m (34 / 15 : ℚ) (34 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28737 10000 34 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 15 28738 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b21 (m : ℕ) (hlo : 23 ≤ m) (hhi : m ≤ 23) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1718 / 10000 : ℚ), (1719 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 23 23 m (12 / 47 : ℚ) (12 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1718 10000 12 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 47 1719 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10137 / 10000 : ℚ), (10138 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 23 23 m (95 / 94 : ℚ) (95 / 94 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10137 10000 95 94 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 95 94 10138 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13555 / 10000 : ℚ), (13556 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 23 23 m (119 / 94 : ℚ) (119 / 94 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13555 10000 119 94 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 119 94 13556 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28725 / 10000 : ℚ), (28726 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 23 23 m (213 / 94 : ℚ) (213 / 94 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28725 10000 213 94 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 213 94 28726 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b22 (m : ℕ) (hlo : 24 ≤ m) (hhi : m ≤ 24) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1716 / 10000 : ℚ), (1717 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 24 24 m (25 / 98 : ℚ) (25 / 98 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1716 10000 25 98 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 98 1717 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10131 / 10000 : ℚ), (10132 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 24 24 m (99 / 98 : ℚ) (99 / 98 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10131 10000 99 98 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 99 98 10132 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13546 / 10000 : ℚ), (13547 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 24 24 m (62 / 49 : ℚ) (62 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13546 10000 62 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 62 49 13547 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28715 / 10000 : ℚ), (28716 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 24 24 m (111 / 49 : ℚ) (111 / 49 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28715 10000 111 49 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 111 49 28716 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b23 (m : ℕ) (hlo : 25 ≤ m) (hhi : m ≤ 26) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1713 / 10000 : ℚ), (1715 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 25 26 m (27 / 106 : ℚ) (13 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1713 10000 27 106 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 51 1715 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10121 / 10000 : ℚ), (10127 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 25 26 m (107 / 106 : ℚ) (103 / 102 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10121 10000 107 106 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 103 102 10127 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13530 / 10000 : ℚ), (13539 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 25 26 m (67 / 53 : ℚ) (43 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13530 10000 67 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 34 13539 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28696 / 10000 : ℚ), (28706 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 25 26 m (120 / 53 : ℚ) (77 / 34 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28696 10000 120 53 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 77 34 28706 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b24 (m : ℕ) (hlo : 27 ≤ m) (hhi : m ≤ 28) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1710 / 10000 : ℚ), (1712 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 27 28 m (29 / 114 : ℚ) (14 / 55 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1710 10000 29 114 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 55 1712 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10113 / 10000 : ℚ), (10118 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 27 28 m (115 / 114 : ℚ) (111 / 110 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10113 10000 115 114 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 111 110 10118 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13517 / 10000 : ℚ), (13524 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 27 28 m (24 / 19 : ℚ) (139 / 110 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13517 10000 24 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 139 110 13524 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28680 / 10000 : ℚ), (28689 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 27 28 m (43 / 19 : ℚ) (249 / 110 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28680 10000 43 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 249 110 28689 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b25 (m : ℕ) (hlo : 29 ≤ m) (hhi : m ≤ 30) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1707 / 10000 : ℚ), (1710 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 29 30 m (31 / 122 : ℚ) (15 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1707 10000 31 122 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 59 1710 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10105 / 10000 : ℚ), (10110 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 29 30 m (123 / 122 : ℚ) (119 / 118 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10105 10000 123 122 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 119 118 10110 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13505 / 10000 : ℚ), (13511 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 29 30 m (77 / 61 : ℚ) (149 / 118 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13505 10000 77 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 149 118 13511 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28666 / 10000 : ℚ), (28673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 29 30 m (138 / 61 : ℚ) (267 / 118 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28666 10000 138 61 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 267 118 28673 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b26 (m : ℕ) (hlo : 31 ≤ m) (hhi : m ≤ 32) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1705 / 10000 : ℚ), (1707 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 31 32 m (33 / 130 : ℚ) (16 / 63 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1705 10000 33 130 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 63 1707 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10099 / 10000 : ℚ), (10103 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 31 32 m (131 / 130 : ℚ) (127 / 126 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10099 10000 131 130 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 127 126 10103 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13494 / 10000 : ℚ), (13500 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 31 32 m (82 / 65 : ℚ) (53 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13494 10000 82 65 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 53 42 13500 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28653 / 10000 : ℚ), (28660 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 31 32 m (147 / 65 : ℚ) (95 / 42 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28653 10000 147 65 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 95 42 28660 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b27 (m : ℕ) (hlo : 33 ≤ m) (hhi : m ≤ 34) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1703 / 10000 : ℚ), (1705 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 33 34 m (35 / 138 : ℚ) (17 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1703 10000 35 138 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 67 1705 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10093 / 10000 : ℚ), (10097 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 33 34 m (139 / 138 : ℚ) (135 / 134 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10093 10000 139 138 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 135 134 10097 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13485 / 10000 : ℚ), (13490 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 33 34 m (29 / 23 : ℚ) (169 / 134 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13485 10000 29 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 169 134 13490 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28642 / 10000 : ℚ), (28649 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 33 34 m (52 / 23 : ℚ) (303 / 134 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28642 10000 52 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 303 134 28649 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b28 (m : ℕ) (hlo : 35 ≤ m) (hhi : m ≤ 37) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1701 / 10000 : ℚ), (1703 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 35 37 m (19 / 75 : ℚ) (18 / 71 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1701 10000 19 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 18 71 1703 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10086 / 10000 : ℚ), (10091 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 35 37 m (151 / 150 : ℚ) (143 / 142 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10086 10000 151 150 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 143 142 10091 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13473 / 10000 : ℚ), (13482 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 35 37 m (63 / 50 : ℚ) (179 / 142 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13473 10000 63 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 179 142 13482 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28628 / 10000 : ℚ), (28638 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 35 37 m (113 / 50 : ℚ) (321 / 142 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28628 10000 113 50 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 321 142 28638 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b29 (m : ℕ) (hlo : 38 ≤ m) (hhi : m ≤ 40) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1699 / 10000 : ℚ), (1701 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 38 40 m (41 / 162 : ℚ) (39 / 154 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1699 10000 41 162 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 154 1701 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10079 / 10000 : ℚ), (10084 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 38 40 m (163 / 162 : ℚ) (155 / 154 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10079 10000 163 162 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 155 154 10084 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13463 / 10000 : ℚ), (13470 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 38 40 m (34 / 27 : ℚ) (97 / 77 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13463 10000 34 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 97 77 13470 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28616 / 10000 : ℚ), (28625 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 38 40 m (61 / 27 : ℚ) (174 / 77 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28616 10000 61 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 174 77 28625 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b30 (m : ℕ) (hlo : 41 ≤ m) (hhi : m ≤ 43) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1697 / 10000 : ℚ), (1699 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 41 43 m (22 / 87 : ℚ) (21 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1697 10000 22 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 83 1699 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10074 / 10000 : ℚ), (10078 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 41 43 m (175 / 174 : ℚ) (167 / 166 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10074 10000 175 174 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 167 166 10078 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13454 / 10000 : ℚ), (13461 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 41 43 m (73 / 58 : ℚ) (209 / 166 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13454 10000 73 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 209 166 13461 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28606 / 10000 : ℚ), (28613 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 41 43 m (131 / 58 : ℚ) (375 / 166 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28606 10000 131 58 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 375 166 28613 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b31 (m : ℕ) (hlo : 44 ≤ m) (hhi : m ≤ 47) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1695 / 10000 : ℚ), (1697 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 44 47 m (24 / 95 : ℚ) (45 / 178 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1695 10000 24 95 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 45 178 1697 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10067 / 10000 : ℚ), (10073 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 44 47 m (191 / 190 : ℚ) (179 / 178 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10067 10000 191 190 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 179 178 10073 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13444 / 10000 : ℚ), (13452 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 44 47 m (239 / 190 : ℚ) (112 / 89 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13444 10000 239 190 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 112 89 13452 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28594 / 10000 : ℚ), (28603 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 44 47 m (429 / 190 : ℚ) (201 / 89 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28594 10000 429 190 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 201 89 28603 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b32 (m : ℕ) (hlo : 48 ≤ m) (hhi : m ≤ 51) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1693 / 10000 : ℚ), (1695 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 48 51 m (26 / 103 : ℚ) (49 / 194 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1693 10000 26 103 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 194 1695 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10062 / 10000 : ℚ), (10067 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 48 51 m (207 / 206 : ℚ) (195 / 194 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10062 10000 207 206 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 195 194 10067 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13435 / 10000 : ℚ), (13443 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 48 51 m (259 / 206 : ℚ) (122 / 97 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13435 10000 259 206 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 122 97 13443 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28584 / 10000 : ℚ), (28592 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 48 51 m (465 / 206 : ℚ) (219 / 97 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28584 10000 465 206 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 219 97 28592 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b33 (m : ℕ) (hlo : 52 ≤ m) (hhi : m ≤ 56) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1691 / 10000 : ℚ), (1693 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 52 56 m (57 / 226 : ℚ) (53 / 210 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1691 10000 57 226 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 53 210 1693 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10057 / 10000 : ℚ), (10062 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 52 56 m (227 / 226 : ℚ) (211 / 210 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10057 10000 227 226 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 211 210 10062 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13427 / 10000 : ℚ), (13435 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 52 56 m (142 / 113 : ℚ) (44 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13427 10000 142 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 44 35 13435 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28573 / 10000 : ℚ), (28582 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 52 56 m (255 / 113 : ℚ) (79 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28573 10000 255 113 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 79 35 28582 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b34 (m : ℕ) (hlo : 57 ≤ m) (hhi : m ≤ 62) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1689 / 10000 : ℚ), (1692 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 57 62 m (63 / 250 : ℚ) (29 / 115 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1689 10000 63 250 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 115 1692 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10051 / 10000 : ℚ), (10057 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 57 62 m (251 / 250 : ℚ) (231 / 230 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10051 10000 251 250 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 231 230 10057 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13418 / 10000 : ℚ), (13426 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 57 62 m (157 / 125 : ℚ) (289 / 230 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13418 10000 157 125 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 289 230 13426 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28563 / 10000 : ℚ), (28572 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 57 62 m (282 / 125 : ℚ) (519 / 230 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28563 10000 282 125 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 519 230 28572 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b35 (m : ℕ) (hlo : 63 ≤ m) (hhi : m ≤ 69) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1687 / 10000 : ℚ), (1690 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 63 69 m (35 / 139 : ℚ) (32 / 127 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1687 10000 35 139 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 32 127 1690 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10046 / 10000 : ℚ), (10051 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 63 69 m (279 / 278 : ℚ) (255 / 254 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10046 10000 279 278 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 255 254 10051 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13409 / 10000 : ℚ), (13417 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 63 69 m (349 / 278 : ℚ) (319 / 254 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13409 10000 349 278 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 319 254 13417 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28553 / 10000 : ℚ), (28562 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 63 69 m (627 / 278 : ℚ) (573 / 254 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28553 10000 627 278 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 573 254 28562 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b36 (m : ℕ) (hlo : 70 ≤ m) (hhi : m ≤ 78) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1686 / 10000 : ℚ), (1688 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 70 78 m (79 / 314 : ℚ) (71 / 282 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1686 10000 79 314 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 71 282 1688 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10041 / 10000 : ℚ), (10046 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 70 78 m (315 / 314 : ℚ) (283 / 282 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10041 10000 315 314 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 283 282 10046 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13401 / 10000 : ℚ), (13409 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 70 78 m (197 / 157 : ℚ) (59 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13401 10000 197 157 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 47 13409 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28543 / 10000 : ℚ), (28553 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 70 78 m (354 / 157 : ℚ) (106 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28543 10000 354 157 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 106 47 28553 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b37 (m : ℕ) (hlo : 79 ≤ m) (hhi : m ≤ 89) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1684 / 10000 : ℚ), (1686 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 79 89 m (45 / 179 : ℚ) (40 / 159 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1684 10000 45 179 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 40 159 1686 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10036 / 10000 : ℚ), (10041 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 79 89 m (359 / 358 : ℚ) (319 / 318 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10036 10000 359 358 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 319 318 10041 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13393 / 10000 : ℚ), (13401 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 79 89 m (449 / 358 : ℚ) (133 / 106 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13393 10000 449 358 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 133 106 13401 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28533 / 10000 : ℚ), (28543 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 79 89 m (807 / 358 : ℚ) (239 / 106 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28533 10000 807 358 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 239 106 28543 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b38 (m : ℕ) (hlo : 90 ≤ m) (hhi : m ≤ 103) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1682 / 10000 : ℚ), (1685 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 90 103 m (52 / 207 : ℚ) (91 / 362 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1682 10000 52 207 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 91 362 1685 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10031 / 10000 : ℚ), (10036 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 90 103 m (415 / 414 : ℚ) (363 / 362 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10031 10000 415 414 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 363 362 10036 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13385 / 10000 : ℚ), (13393 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 90 103 m (173 / 138 : ℚ) (227 / 181 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13385 10000 173 138 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 227 181 13393 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28524 / 10000 : ℚ), (28533 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 90 103 m (311 / 138 : ℚ) (408 / 181 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28524 10000 311 138 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 408 181 28533 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b39 (m : ℕ) (hlo : 104 ≤ m) (hhi : m ≤ 125) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1681 / 10000 : ℚ), (1683 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 104 125 m (63 / 251 : ℚ) (105 / 418 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1681 10000 63 251 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 105 418 1683 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10025 / 10000 : ℚ), (10031 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 104 125 m (503 / 502 : ℚ) (419 / 418 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10025 10000 503 502 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 419 418 10031 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13376 / 10000 : ℚ), (13386 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 104 125 m (629 / 502 : ℚ) (262 / 209 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13376 10000 629 502 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 262 209 13386 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28514 / 10000 : ℚ), (28524 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 104 125 m (1131 / 502 : ℚ) (471 / 209 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28514 10000 1131 502 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 471 209 28524 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b40 (m : ℕ) (hlo : 126 ≤ m) (hhi : m ≤ 157) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1679 / 10000 : ℚ), (1681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 126 157 m (79 / 315 : ℚ) (127 / 506 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1679 10000 79 315 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 127 506 1681 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10020 / 10000 : ℚ), (10026 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 126 157 m (631 / 630 : ℚ) (507 / 506 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10020 10000 631 630 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 507 506 10026 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13368 / 10000 : ℚ), (13377 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 126 157 m (263 / 210 : ℚ) (317 / 253 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13368 10000 263 210 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 317 253 13377 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28504 / 10000 : ℚ), (28514 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 126 157 m (473 / 210 : ℚ) (570 / 253 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28504 10000 473 210 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 570 253 28514 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b41 (m : ℕ) (hlo : 158 ≤ m) (hhi : m ≤ 205) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1677 / 10000 : ℚ), (1680 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 158 205 m (103 / 411 : ℚ) (159 / 634 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1677 10000 103 411 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 159 634 1680 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10015 / 10000 : ℚ), (10021 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 158 205 m (823 / 822 : ℚ) (635 / 634 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10015 10000 823 822 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 635 634 10021 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13360 / 10000 : ℚ), (13369 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 158 205 m (343 / 274 : ℚ) (397 / 317 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13360 10000 343 274 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 397 317 13369 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28495 / 10000 : ℚ), (28504 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 158 205 m (617 / 274 : ℚ) (714 / 317 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28495 10000 617 274 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 714 317 28504 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b42 (m : ℕ) (hlo : 206 ≤ m) (hhi : m ≤ 300) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1676 / 10000 : ℚ), (1678 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 206 300 m (301 / 1202 : ℚ) (207 / 826 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1676 10000 301 1202 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 207 826 1678 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10010 / 10000 : ℚ), (10016 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 206 300 m (1203 / 1202 : ℚ) (827 / 826 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10010 10000 1203 1202 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 827 826 10016 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13352 / 10000 : ℚ), (13361 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 206 300 m (752 / 601 : ℚ) (517 / 413 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13352 10000 752 601 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 517 413 13361 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28485 / 10000 : ℚ), (28495 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 206 300 m (1353 / 601 : ℚ) (930 / 413 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28485 10000 1353 601 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 930 413 28495 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b43 (m : ℕ) (hlo : 301 ≤ m) (hhi : m ≤ 570) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1674 / 10000 : ℚ), (1676 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 301 570 m (571 / 2282 : ℚ) (151 / 603 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1674 10000 571 2282 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 151 603 1676 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10005 / 10000 : ℚ), (10011 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 301 570 m (2283 / 2282 : ℚ) (1207 / 1206 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10005 10000 2283 2282 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1207 1206 10011 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13344 / 10000 : ℚ), (13353 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 301 570 m (1427 / 1141 : ℚ) (503 / 402 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13344 10000 1427 1141 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 503 402 13353 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28476 / 10000 : ℚ), (28486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 301 570 m (2568 / 1141 : ℚ) (905 / 402 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28476 10000 2568 1141 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 905 402 28486 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b44 (m : ℕ) (hlo : 571 ≤ m) (hhi : m ≤ 3556) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1672 / 10000 : ℚ), (1675 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 2 571 3556 m (3557 / 14226 : ℚ) (286 / 1143 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 3557 14226 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 286 1143 1675 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10006 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 2 571 3556 m (14227 / 14226 : ℚ) (2287 / 2286 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 14227 14226 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2287 2286 10006 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13337 / 10000 : ℚ), (13345 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 2 571 3556 m (2964 / 2371 : ℚ) (953 / 762 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13337 10000 2964 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 953 762 13345 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28467 / 10000 : ℚ), (28476 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 6 4 2 571 3556 m (5335 / 2371 : ℚ) (1715 / 762 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28467 10000 5335 2371 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1715 762 28476 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_b45 (m : ℕ) (hlo : 3557 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 2)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 1 4 2 3557 m (1 / 4 : ℚ) (1779 / 7115 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1779 7115 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 2)) ⟨(10000 / 10000 : ℚ), (10001 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 3 4 2 3557 m (1 / 1 : ℚ) (14231 / 14230 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14231 14230 10001 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 2)) ⟨(13335 / 10000 : ℚ), (13338 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 4 4 2 3557 m (5 / 4 : ℚ) (17789 / 14230 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17789 14230 13338 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 6) / W (4 * m + 2)) ⟨(28465 / 10000 : ℚ), (28467 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 6) (4 * m + 2) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 6 4 2 3557 m (9 / 4 : ℚ) (32019 / 14230 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 6 : ℕ) : ℝ) / ((4 * m + 2 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 6) / (4 * m + 2) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 32019 14230 28467 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r6_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 2)) (W (4 * m + 3) / W (4 * m + 2))
      (W (5 * m + 4) / W (4 * m + 2)) (W (9 * m + 6) / W (4 * m + 2))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r6_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r6_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r6_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r6_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r6_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r6_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r6_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r6_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r6_b8 m (by omega) h8
  by_cases h9 : m ≤ 11
  · exact ray_r6_b9 m (by omega) h9
  by_cases h10 : m ≤ 12
  · exact ray_r6_b10 m (by omega) h10
  by_cases h11 : m ≤ 13
  · exact ray_r6_b11 m (by omega) h11
  by_cases h12 : m ≤ 14
  · exact ray_r6_b12 m (by omega) h12
  by_cases h13 : m ≤ 15
  · exact ray_r6_b13 m (by omega) h13
  by_cases h14 : m ≤ 16
  · exact ray_r6_b14 m (by omega) h14
  by_cases h15 : m ≤ 17
  · exact ray_r6_b15 m (by omega) h15
  by_cases h16 : m ≤ 18
  · exact ray_r6_b16 m (by omega) h16
  by_cases h17 : m ≤ 19
  · exact ray_r6_b17 m (by omega) h17
  by_cases h18 : m ≤ 20
  · exact ray_r6_b18 m (by omega) h18
  by_cases h19 : m ≤ 21
  · exact ray_r6_b19 m (by omega) h19
  by_cases h20 : m ≤ 22
  · exact ray_r6_b20 m (by omega) h20
  by_cases h21 : m ≤ 23
  · exact ray_r6_b21 m (by omega) h21
  by_cases h22 : m ≤ 24
  · exact ray_r6_b22 m (by omega) h22
  by_cases h23 : m ≤ 26
  · exact ray_r6_b23 m (by omega) h23
  by_cases h24 : m ≤ 28
  · exact ray_r6_b24 m (by omega) h24
  by_cases h25 : m ≤ 30
  · exact ray_r6_b25 m (by omega) h25
  by_cases h26 : m ≤ 32
  · exact ray_r6_b26 m (by omega) h26
  by_cases h27 : m ≤ 34
  · exact ray_r6_b27 m (by omega) h27
  by_cases h28 : m ≤ 37
  · exact ray_r6_b28 m (by omega) h28
  by_cases h29 : m ≤ 40
  · exact ray_r6_b29 m (by omega) h29
  by_cases h30 : m ≤ 43
  · exact ray_r6_b30 m (by omega) h30
  by_cases h31 : m ≤ 47
  · exact ray_r6_b31 m (by omega) h31
  by_cases h32 : m ≤ 51
  · exact ray_r6_b32 m (by omega) h32
  by_cases h33 : m ≤ 56
  · exact ray_r6_b33 m (by omega) h33
  by_cases h34 : m ≤ 62
  · exact ray_r6_b34 m (by omega) h34
  by_cases h35 : m ≤ 69
  · exact ray_r6_b35 m (by omega) h35
  by_cases h36 : m ≤ 78
  · exact ray_r6_b36 m (by omega) h36
  by_cases h37 : m ≤ 89
  · exact ray_r6_b37 m (by omega) h37
  by_cases h38 : m ≤ 103
  · exact ray_r6_b38 m (by omega) h38
  by_cases h39 : m ≤ 125
  · exact ray_r6_b39 m (by omega) h39
  by_cases h40 : m ≤ 157
  · exact ray_r6_b40 m (by omega) h40
  by_cases h41 : m ≤ 205
  · exact ray_r6_b41 m (by omega) h41
  by_cases h42 : m ≤ 300
  · exact ray_r6_b42 m (by omega) h42
  by_cases h43 : m ≤ 570
  · exact ray_r6_b43 m (by omega) h43
  by_cases h44 : m ≤ 3556
  · exact ray_r6_b44 m (by omega) h44
  exact ray_r6_b45 m (by omega)

private theorem ray_r7_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1871 / 10000 : ℚ), (1872 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 2 2 m (3 / 11 : ℚ) (3 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1871 10000 3 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 11 1872 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 2 2 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13649 / 10000 : ℚ), (13650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 2 2 m (14 / 11 : ℚ) (14 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13649 10000 14 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 11 13650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28836 / 10000 : ℚ), (28837 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 2 2 m (25 / 11 : ℚ) (25 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28836 10000 25 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 11 28837 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1817 / 10000 : ℚ), (1818 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 3 3 m (4 / 15 : ℚ) (4 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1817 10000 4 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 15 1818 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 3 3 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13565 / 10000 : ℚ), (13566 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 3 3 m (19 / 15 : ℚ) (19 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13565 10000 19 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 15 13566 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28737 / 10000 : ℚ), (28738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 3 3 m (34 / 15 : ℚ) (34 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28737 10000 34 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 15 28738 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1786 / 10000 : ℚ), (1787 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 4 4 m (5 / 19 : ℚ) (5 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1786 10000 5 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 19 1787 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 4 4 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13517 / 10000 : ℚ), (13518 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 4 4 m (24 / 19 : ℚ) (24 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13517 10000 24 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 24 19 13518 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28680 / 10000 : ℚ), (28681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 4 4 m (43 / 19 : ℚ) (43 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28680 10000 43 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 43 19 28681 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1766 / 10000 : ℚ), (1767 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 5 5 m (6 / 23 : ℚ) (6 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1766 10000 6 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 23 1767 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 5 5 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13485 / 10000 : ℚ), (13486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 5 5 m (29 / 23 : ℚ) (29 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13485 10000 29 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 23 13486 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28642 / 10000 : ℚ), (28643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 5 5 m (52 / 23 : ℚ) (52 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28642 10000 52 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 23 28643 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1752 / 10000 : ℚ), (1753 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 6 6 m (7 / 27 : ℚ) (7 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1752 10000 7 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 27 1753 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 6 6 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13463 / 10000 : ℚ), (13464 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 6 6 m (34 / 27 : ℚ) (34 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13463 10000 34 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 27 13464 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28616 / 10000 : ℚ), (28617 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 6 6 m (61 / 27 : ℚ) (61 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28616 10000 61 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 61 27 28617 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1742 / 10000 : ℚ), (1743 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 7 7 m (8 / 31 : ℚ) (8 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1742 10000 8 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 31 1743 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 7 7 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13446 / 10000 : ℚ), (13447 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 7 7 m (39 / 31 : ℚ) (39 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13446 10000 39 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 39 31 13447 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28596 / 10000 : ℚ), (28597 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 7 7 m (70 / 31 : ℚ) (70 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28596 10000 70 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 70 31 28597 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1734 / 10000 : ℚ), (1735 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 8 8 m (9 / 35 : ℚ) (9 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1734 10000 9 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 35 1735 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 8 8 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13434 / 10000 : ℚ), (13435 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 8 8 m (44 / 35 : ℚ) (44 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13434 10000 44 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 44 35 13435 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28581 / 10000 : ℚ), (28582 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 8 8 m (79 / 35 : ℚ) (79 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28581 10000 79 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 79 35 28582 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1722 / 10000 : ℚ), (1728 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 9 10 m (11 / 43 : ℚ) (10 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1722 10000 11 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 39 1728 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 9 10 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13415 / 10000 : ℚ), (13424 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 9 10 m (54 / 43 : ℚ) (49 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13415 10000 54 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 39 13424 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28560 / 10000 : ℚ), (28570 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 9 10 m (97 / 43 : ℚ) (88 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28560 10000 97 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 88 39 28570 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b8 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1714 / 10000 : ℚ), (1719 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 11 12 m (13 / 51 : ℚ) (12 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1714 10000 13 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 47 1719 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 11 12 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13403 / 10000 : ℚ), (13409 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 11 12 m (64 / 51 : ℚ) (59 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13403 10000 64 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 59 47 13409 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28545 / 10000 : ℚ), (28553 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 11 12 m (115 / 51 : ℚ) (106 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28545 10000 115 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 106 47 28553 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b9 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 15) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1706 / 10000 : ℚ), (1712 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 13 15 m (16 / 63 : ℚ) (14 / 55 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1706 10000 16 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 55 1712 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 13 15 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13390 / 10000 : ℚ), (13399 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 13 15 m (79 / 63 : ℚ) (69 / 55 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13390 10000 79 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 69 55 13399 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28530 / 10000 : ℚ), (28540 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 13 15 m (142 / 63 : ℚ) (124 / 55 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28530 10000 142 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 124 55 28540 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b10 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1701 / 10000 : ℚ), (1705 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 16 18 m (19 / 75 : ℚ) (17 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1701 10000 19 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 67 1705 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 16 18 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13381 / 10000 : ℚ), (13388 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 16 18 m (94 / 75 : ℚ) (84 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13381 10000 94 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 84 67 13388 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28519 / 10000 : ℚ), (28527 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 16 18 m (169 / 75 : ℚ) (151 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28519 10000 169 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 151 67 28527 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b11 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 23) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1695 / 10000 : ℚ), (1700 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 19 23 m (24 / 95 : ℚ) (20 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1695 10000 24 95 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 20 79 1700 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 19 23 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13371 / 10000 : ℚ), (13380 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 19 23 m (119 / 95 : ℚ) (99 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13371 10000 119 95 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 99 79 13380 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28508 / 10000 : ℚ), (28517 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 19 23 m (214 / 95 : ℚ) (178 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28508 10000 214 95 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 178 79 28517 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b12 (m : ℕ) (hlo : 24 ≤ m) (hhi : m ≤ 31) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1689 / 10000 : ℚ), (1695 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 24 31 m (32 / 127 : ℚ) (25 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1689 10000 32 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 99 1695 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 24 31 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13362 / 10000 : ℚ), (13371 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 24 31 m (159 / 127 : ℚ) (124 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13362 10000 159 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 124 99 13371 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28497 / 10000 : ℚ), (28507 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 24 31 m (286 / 127 : ℚ) (223 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28497 10000 286 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 223 99 28507 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b13 (m : ℕ) (hlo : 32 ≤ m) (hhi : m ≤ 46) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1683 / 10000 : ℚ), (1689 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 32 46 m (47 / 187 : ℚ) (33 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1683 10000 47 187 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 131 1689 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 32 46 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13354 / 10000 : ℚ), (13362 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 32 46 m (234 / 187 : ℚ) (164 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13354 10000 234 187 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 164 131 13362 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28487 / 10000 : ℚ), (28497 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 32 46 m (421 / 187 : ℚ) (295 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28487 10000 421 187 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 295 131 28497 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b14 (m : ℕ) (hlo : 47 ≤ m) (hhi : m ≤ 82) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1678 / 10000 : ℚ), (1684 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 47 82 m (83 / 331 : ℚ) (48 / 191 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1678 10000 83 331 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 48 191 1684 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 47 82 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13346 / 10000 : ℚ), (13354 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 47 82 m (414 / 331 : ℚ) (239 / 191 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13346 10000 414 331 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 239 191 13354 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28477 / 10000 : ℚ), (28487 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 47 82 m (745 / 331 : ℚ) (430 / 191 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28477 10000 745 331 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 430 191 28487 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b15 (m : ℕ) (hlo : 83 ≤ m) (hhi : m ≤ 363) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1673 / 10000 : ℚ), (1679 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 83 363 m (364 / 1455 : ℚ) (84 / 335 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1673 10000 364 1455 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 84 335 1679 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 3 4 3 83 363 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13338 / 10000 : ℚ), (13346 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 4 4 3 83 363 m (1819 / 1455 : ℚ) (419 / 335 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13338 10000 1819 1455 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 419 335 13346 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28468 / 10000 : ℚ), (28478 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 7 4 3 83 363 m (3274 / 1455 : ℚ) (754 / 335 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28468 10000 3274 1455 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 754 335 28478 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_b16 (m : ℕ) (hlo : 364 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1672 / 10000 : ℚ), (1674 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 1 4 3 364 m (1 / 4 : ℚ) (365 / 1459 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 365 1459 1674 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 3) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10000 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 3) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 3 4 3 364 m (1 / 1 : ℚ) (1 / 1 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 3 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 3) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1 1 10000 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 4) / W (4 * m + 3)) ⟨(13335 / 10000 : ℚ), (13338 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 4 4 3 364 m (5 / 4 : ℚ) (1824 / 1459 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1824 1459 13338 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 7) / W (4 * m + 3)) ⟨(28465 / 10000 : ℚ), (28469 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 7) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 7 4 3 364 m (9 / 4 : ℚ) (3283 / 1459 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 7 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 7) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3283 1459 28469 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r7_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 3) / W (4 * m + 3))
      (W (5 * m + 4) / W (4 * m + 3)) (W (9 * m + 7) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r7_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r7_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r7_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r7_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r7_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r7_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r7_b6 m (by omega) h6
  by_cases h7 : m ≤ 10
  · exact ray_r7_b7 m (by omega) h7
  by_cases h8 : m ≤ 12
  · exact ray_r7_b8 m (by omega) h8
  by_cases h9 : m ≤ 15
  · exact ray_r7_b9 m (by omega) h9
  by_cases h10 : m ≤ 18
  · exact ray_r7_b10 m (by omega) h10
  by_cases h11 : m ≤ 23
  · exact ray_r7_b11 m (by omega) h11
  by_cases h12 : m ≤ 31
  · exact ray_r7_b12 m (by omega) h12
  by_cases h13 : m ≤ 46
  · exact ray_r7_b13 m (by omega) h13
  by_cases h14 : m ≤ 82
  · exact ray_r7_b14 m (by omega) h14
  by_cases h15 : m ≤ 363
  · exact ray_r7_b15 m (by omega) h15
  exact ray_r7_b16 m (by omega)

private theorem ray_r8_b0 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 2) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1871 / 10000 : ℚ), (1872 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 2 2 m (3 / 11 : ℚ) (3 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1871 10000 3 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 3 11 1872 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(11187 / 10000 : ℚ), (11188 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 2 2 m (12 / 11 : ℚ) (12 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 11187 10000 12 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 11 11188 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(14919 / 10000 : ℚ), (14920 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 2 2 m (15 / 11 : ℚ) (15 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14919 10000 15 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 11 14920 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(30333 / 10000 : ℚ), (30334 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 2 2 m (26 / 11 : ℚ) (26 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 30333 10000 26 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 26 11 30334 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b1 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 3) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1817 / 10000 : ℚ), (1818 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 3 3 m (4 / 15 : ℚ) (4 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1817 10000 4 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 15 1818 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10868 / 10000 : ℚ), (10869 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 3 3 m (16 / 15 : ℚ) (16 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10868 10000 16 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 15 10869 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(14493 / 10000 : ℚ), (14494 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 3 3 m (4 / 3 : ℚ) (4 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14493 10000 4 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4 3 14494 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(29832 / 10000 : ℚ), (29833 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 3 3 m (7 / 3 : ℚ) (7 / 3 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29832 10000 7 3 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 3 29833 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b2 (m : ℕ) (hlo : 4 ≤ m) (hhi : m ≤ 4) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1786 / 10000 : ℚ), (1787 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 4 4 m (5 / 19 : ℚ) (5 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1786 10000 5 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 5 19 1787 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10684 / 10000 : ℚ), (10685 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 4 4 m (20 / 19 : ℚ) (20 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10684 10000 20 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 20 19 10685 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(14247 / 10000 : ℚ), (14248 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 4 4 m (25 / 19 : ℚ) (25 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14247 10000 25 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 19 14248 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(29543 / 10000 : ℚ), (29544 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 4 4 m (44 / 19 : ℚ) (44 / 19 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29543 10000 44 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 44 19 29544 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b3 (m : ℕ) (hlo : 5 ≤ m) (hhi : m ≤ 5) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1766 / 10000 : ℚ), (1767 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 5 5 m (6 / 23 : ℚ) (6 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1766 10000 6 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 6 23 1767 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10564 / 10000 : ℚ), (10565 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 5 5 m (24 / 23 : ℚ) (24 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10564 10000 24 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 24 23 10565 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(14088 / 10000 : ℚ), (14089 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 5 5 m (30 / 23 : ℚ) (30 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 14088 10000 30 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 30 23 14089 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(29355 / 10000 : ℚ), (29356 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 5 5 m (53 / 23 : ℚ) (53 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29355 10000 53 23 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 53 23 29356 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b4 (m : ℕ) (hlo : 6 ≤ m) (hhi : m ≤ 6) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1752 / 10000 : ℚ), (1753 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 6 6 m (7 / 27 : ℚ) (7 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1752 10000 7 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 7 27 1753 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10480 / 10000 : ℚ), (10481 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 6 6 m (28 / 27 : ℚ) (28 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10480 10000 28 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 28 27 10481 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13976 / 10000 : ℚ), (13977 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 6 6 m (35 / 27 : ℚ) (35 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13976 10000 35 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 35 27 13977 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(29223 / 10000 : ℚ), (29224 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 6 6 m (62 / 27 : ℚ) (62 / 27 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29223 10000 62 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 62 27 29224 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b5 (m : ℕ) (hlo : 7 ≤ m) (hhi : m ≤ 7) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1742 / 10000 : ℚ), (1743 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 7 7 m (8 / 31 : ℚ) (8 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1742 10000 8 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 8 31 1743 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10418 / 10000 : ℚ), (10419 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 7 7 m (32 / 31 : ℚ) (32 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10418 10000 32 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 32 31 10419 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13893 / 10000 : ℚ), (13894 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 7 7 m (40 / 31 : ℚ) (40 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13893 10000 40 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 40 31 13894 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(29125 / 10000 : ℚ), (29126 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 7 7 m (71 / 31 : ℚ) (71 / 31 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29125 10000 71 31 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 71 31 29126 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b6 (m : ℕ) (hlo : 8 ≤ m) (hhi : m ≤ 8) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1734 / 10000 : ℚ), (1735 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 8 8 m (9 / 35 : ℚ) (9 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1734 10000 9 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 35 1735 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10370 / 10000 : ℚ), (10371 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 8 8 m (36 / 35 : ℚ) (36 / 35 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10370 10000 36 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 36 35 10371 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13829 / 10000 : ℚ), (13830 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 8 8 m (9 / 7 : ℚ) (9 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13829 10000 9 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 9 7 13830 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(29049 / 10000 : ℚ), (29050 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 8 8 m (16 / 7 : ℚ) (16 / 7 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 29049 10000 16 7 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 7 29050 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b7 (m : ℕ) (hlo : 9 ≤ m) (hhi : m ≤ 9) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1727 / 10000 : ℚ), (1728 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 9 9 m (10 / 39 : ℚ) (10 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1727 10000 10 39 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 10 39 1728 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10331 / 10000 : ℚ), (10332 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 9 9 m (40 / 39 : ℚ) (40 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10331 10000 40 39 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 40 39 10332 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13778 / 10000 : ℚ), (13779 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 9 9 m (50 / 39 : ℚ) (50 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13778 10000 50 39 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 50 39 13779 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28989 / 10000 : ℚ), (28990 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 9 9 m (89 / 39 : ℚ) (89 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28989 10000 89 39 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 89 39 28990 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b8 (m : ℕ) (hlo : 10 ≤ m) (hhi : m ≤ 10) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1722 / 10000 : ℚ), (1723 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 10 10 m (11 / 43 : ℚ) (11 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1722 10000 11 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 11 43 1723 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10301 / 10000 : ℚ), (10302 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 10 10 m (44 / 43 : ℚ) (44 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10301 10000 44 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 44 43 10302 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13737 / 10000 : ℚ), (13738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 10 10 m (55 / 43 : ℚ) (55 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13737 10000 55 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 55 43 13738 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28940 / 10000 : ℚ), (28941 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 10 10 m (98 / 43 : ℚ) (98 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28940 10000 98 43 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 98 43 28941 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b9 (m : ℕ) (hlo : 11 ≤ m) (hhi : m ≤ 11) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1718 / 10000 : ℚ), (1719 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 11 11 m (12 / 47 : ℚ) (12 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1718 10000 12 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12 47 1719 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10275 / 10000 : ℚ), (10276 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 11 11 m (48 / 47 : ℚ) (48 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10275 10000 48 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 48 47 10276 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13702 / 10000 : ℚ), (13703 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 11 11 m (60 / 47 : ℚ) (60 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13702 10000 60 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 60 47 13703 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28900 / 10000 : ℚ), (28901 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 11 11 m (107 / 47 : ℚ) (107 / 47 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28900 10000 107 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 107 47 28901 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b10 (m : ℕ) (hlo : 12 ≤ m) (hhi : m ≤ 12) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1714 / 10000 : ℚ), (1715 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 12 12 m (13 / 51 : ℚ) (13 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1714 10000 13 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 13 51 1715 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10253 / 10000 : ℚ), (10254 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 12 12 m (52 / 51 : ℚ) (52 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10253 10000 52 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 51 10254 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13673 / 10000 : ℚ), (13674 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 12 12 m (65 / 51 : ℚ) (65 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13673 10000 65 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 65 51 13674 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28865 / 10000 : ℚ), (28866 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 12 12 m (116 / 51 : ℚ) (116 / 51 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28865 10000 116 51 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 116 51 28866 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b11 (m : ℕ) (hlo : 13 ≤ m) (hhi : m ≤ 13) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1711 / 10000 : ℚ), (1712 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 13 13 m (14 / 55 : ℚ) (14 / 55 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1711 10000 14 55 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 55 1712 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10235 / 10000 : ℚ), (10236 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 13 13 m (56 / 55 : ℚ) (56 / 55 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10235 10000 56 55 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 56 55 10236 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13649 / 10000 : ℚ), (13650 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 13 13 m (14 / 11 : ℚ) (14 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13649 10000 14 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 14 11 13650 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28836 / 10000 : ℚ), (28837 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 13 13 m (25 / 11 : ℚ) (25 / 11 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28836 10000 25 11 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 11 28837 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b12 (m : ℕ) (hlo : 14 ≤ m) (hhi : m ≤ 14) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1709 / 10000 : ℚ), (1710 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 14 14 m (15 / 59 : ℚ) (15 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1709 10000 15 59 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 15 59 1710 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10219 / 10000 : ℚ), (10220 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 14 14 m (60 / 59 : ℚ) (60 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10219 10000 60 59 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 60 59 10220 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13627 / 10000 : ℚ), (13628 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 14 14 m (75 / 59 : ℚ) (75 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13627 10000 75 59 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 75 59 13628 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28811 / 10000 : ℚ), (28812 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 14 14 m (134 / 59 : ℚ) (134 / 59 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28811 10000 134 59 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 134 59 28812 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b13 (m : ℕ) (hlo : 15 ≤ m) (hhi : m ≤ 15) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1706 / 10000 : ℚ), (1707 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 15 15 m (16 / 63 : ℚ) (16 / 63 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1706 10000 16 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 16 63 1707 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10205 / 10000 : ℚ), (10206 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 15 15 m (64 / 63 : ℚ) (64 / 63 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10205 10000 64 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 64 63 10206 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13609 / 10000 : ℚ), (13610 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 15 15 m (80 / 63 : ℚ) (80 / 63 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13609 10000 80 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 80 63 13610 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28789 / 10000 : ℚ), (28790 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 15 15 m (143 / 63 : ℚ) (143 / 63 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28789 10000 143 63 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 143 63 28790 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b14 (m : ℕ) (hlo : 16 ≤ m) (hhi : m ≤ 16) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1704 / 10000 : ℚ), (1705 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 16 16 m (17 / 67 : ℚ) (17 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1704 10000 17 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 17 67 1705 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10192 / 10000 : ℚ), (10193 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 16 16 m (68 / 67 : ℚ) (68 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10192 10000 68 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 68 67 10193 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13592 / 10000 : ℚ), (13593 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 16 16 m (85 / 67 : ℚ) (85 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13592 10000 85 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 85 67 13593 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28770 / 10000 : ℚ), (28771 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 16 16 m (152 / 67 : ℚ) (152 / 67 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28770 10000 152 67 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 152 67 28771 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b15 (m : ℕ) (hlo : 17 ≤ m) (hhi : m ≤ 17) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1702 / 10000 : ℚ), (1703 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 17 17 m (18 / 71 : ℚ) (18 / 71 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1702 10000 18 71 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 18 71 1703 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10182 / 10000 : ℚ), (10183 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 17 17 m (72 / 71 : ℚ) (72 / 71 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10182 10000 72 71 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 72 71 10183 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13578 / 10000 : ℚ), (13579 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 17 17 m (90 / 71 : ℚ) (90 / 71 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13578 10000 90 71 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 90 71 13579 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28752 / 10000 : ℚ), (28753 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 17 17 m (161 / 71 : ℚ) (161 / 71 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28752 10000 161 71 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 161 71 28753 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b16 (m : ℕ) (hlo : 18 ≤ m) (hhi : m ≤ 18) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1701 / 10000 : ℚ), (1702 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 18 18 m (19 / 75 : ℚ) (19 / 75 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1701 10000 19 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 75 1702 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10172 / 10000 : ℚ), (10173 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 18 18 m (76 / 75 : ℚ) (76 / 75 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10172 10000 76 75 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 76 75 10173 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13565 / 10000 : ℚ), (13566 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 18 18 m (19 / 15 : ℚ) (19 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13565 10000 19 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 19 15 13566 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28737 / 10000 : ℚ), (28738 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 18 18 m (34 / 15 : ℚ) (34 / 15 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28737 10000 34 15 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 34 15 28738 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b17 (m : ℕ) (hlo : 19 ≤ m) (hhi : m ≤ 19) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1699 / 10000 : ℚ), (1700 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 19 19 m (20 / 79 : ℚ) (20 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1699 10000 20 79 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 20 79 1700 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10163 / 10000 : ℚ), (10164 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 19 19 m (80 / 79 : ℚ) (80 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10163 10000 80 79 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 80 79 10164 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13553 / 10000 : ℚ), (13554 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 19 19 m (100 / 79 : ℚ) (100 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13553 10000 100 79 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 100 79 13554 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28723 / 10000 : ℚ), (28724 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 19 19 m (179 / 79 : ℚ) (179 / 79 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28723 10000 179 79 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 179 79 28724 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b18 (m : ℕ) (hlo : 20 ≤ m) (hhi : m ≤ 20) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1698 / 10000 : ℚ), (1699 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 20 20 m (21 / 83 : ℚ) (21 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1698 10000 21 83 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 21 83 1699 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10155 / 10000 : ℚ), (10156 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 20 20 m (84 / 83 : ℚ) (84 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10155 10000 84 83 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 84 83 10156 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13543 / 10000 : ℚ), (13544 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 20 20 m (105 / 83 : ℚ) (105 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13543 10000 105 83 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 105 83 13544 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28711 / 10000 : ℚ), (28712 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 20 20 m (188 / 83 : ℚ) (188 / 83 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28711 10000 188 83 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 188 83 28712 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b19 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 21) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1697 / 10000 : ℚ), (1698 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 21 21 m (22 / 87 : ℚ) (22 / 87 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1697 10000 22 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 22 87 1698 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10148 / 10000 : ℚ), (10149 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 21 21 m (88 / 87 : ℚ) (88 / 87 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10148 10000 88 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 88 87 10149 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13533 / 10000 : ℚ), (13534 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 21 21 m (110 / 87 : ℚ) (110 / 87 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13533 10000 110 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 110 87 13534 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28699 / 10000 : ℚ), (28700 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 21 21 m (197 / 87 : ℚ) (197 / 87 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28699 10000 197 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 197 87 28700 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b20 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 23) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1695 / 10000 : ℚ), (1697 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 22 23 m (24 / 95 : ℚ) (23 / 91 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1695 10000 24 95 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 23 91 1697 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10135 / 10000 : ℚ), (10142 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 22 23 m (96 / 95 : ℚ) (92 / 91 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10135 10000 96 95 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 92 91 10142 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13517 / 10000 : ℚ), (13525 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 22 23 m (24 / 19 : ℚ) (115 / 91 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13517 10000 24 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 115 91 13525 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28680 / 10000 : ℚ), (28690 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 22 23 m (43 / 19 : ℚ) (206 / 91 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28680 10000 43 19 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 206 91 28690 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b21 (m : ℕ) (hlo : 24 ≤ m) (hhi : m ≤ 25) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1693 / 10000 : ℚ), (1695 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 24 25 m (26 / 103 : ℚ) (25 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1693 10000 26 103 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 25 99 1695 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10125 / 10000 : ℚ), (10131 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 24 25 m (104 / 103 : ℚ) (100 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10125 10000 104 103 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 100 99 10131 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13502 / 10000 : ℚ), (13510 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 24 25 m (130 / 103 : ℚ) (125 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13502 10000 130 103 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 125 99 13510 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28663 / 10000 : ℚ), (28672 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 24 25 m (233 / 103 : ℚ) (224 / 99 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28663 10000 233 103 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 224 99 28672 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b22 (m : ℕ) (hlo : 26 ≤ m) (hhi : m ≤ 27) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1691 / 10000 : ℚ), (1693 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 26 27 m (28 / 111 : ℚ) (27 / 107 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1691 10000 28 111 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 27 107 1693 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10116 / 10000 : ℚ), (10121 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 26 27 m (112 / 111 : ℚ) (108 / 107 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10116 10000 112 111 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 108 107 10121 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13490 / 10000 : ℚ), (13497 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 26 27 m (140 / 111 : ℚ) (135 / 107 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13490 10000 140 111 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 135 107 13497 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28649 / 10000 : ℚ), (28657 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 26 27 m (251 / 111 : ℚ) (242 / 107 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28649 10000 251 111 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 242 107 28657 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b23 (m : ℕ) (hlo : 28 ≤ m) (hhi : m ≤ 29) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1690 / 10000 : ℚ), (1692 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 28 29 m (30 / 119 : ℚ) (29 / 115 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1690 10000 30 119 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 115 1692 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10108 / 10000 : ℚ), (10113 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 28 29 m (120 / 119 : ℚ) (116 / 115 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10108 10000 120 119 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 116 115 10113 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13480 / 10000 : ℚ), (13486 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 28 29 m (150 / 119 : ℚ) (29 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13480 10000 150 119 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 29 23 13486 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28636 / 10000 : ℚ), (28643 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 28 29 m (269 / 119 : ℚ) (52 / 23 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28636 10000 269 119 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 52 23 28643 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b24 (m : ℕ) (hlo : 30 ≤ m) (hhi : m ≤ 31) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1689 / 10000 : ℚ), (1690 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 30 31 m (32 / 127 : ℚ) (31 / 123 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1689 10000 32 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 31 123 1690 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10101 / 10000 : ℚ), (10106 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 30 31 m (128 / 127 : ℚ) (124 / 123 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10101 10000 128 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 124 123 10106 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13471 / 10000 : ℚ), (13476 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 30 31 m (160 / 127 : ℚ) (155 / 123 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13471 10000 160 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 155 123 13476 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28626 / 10000 : ℚ), (28632 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 30 31 m (287 / 127 : ℚ) (278 / 123 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28626 10000 287 127 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 278 123 28632 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b25 (m : ℕ) (hlo : 32 ≤ m) (hhi : m ≤ 33) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1688 / 10000 : ℚ), (1689 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 32 33 m (34 / 135 : ℚ) (33 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1688 10000 34 135 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 33 131 1689 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10095 / 10000 : ℚ), (10099 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 32 33 m (136 / 135 : ℚ) (132 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10095 10000 136 135 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 132 131 10099 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13463 / 10000 : ℚ), (13468 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 32 33 m (34 / 27 : ℚ) (165 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13463 10000 34 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 165 131 13468 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28616 / 10000 : ℚ), (28622 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 32 33 m (61 / 27 : ℚ) (296 / 131 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28616 10000 61 27 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 296 131 28622 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b26 (m : ℕ) (hlo : 34 ≤ m) (hhi : m ≤ 36) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1687 / 10000 : ℚ), (1688 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 34 36 m (37 / 147 : ℚ) (35 / 139 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1687 10000 37 147 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 35 139 1688 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10087 / 10000 : ℚ), (10093 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 34 36 m (148 / 147 : ℚ) (140 / 139 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10087 10000 148 147 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 140 139 10093 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13452 / 10000 : ℚ), (13460 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 34 36 m (185 / 147 : ℚ) (175 / 139 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13452 10000 185 147 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 175 139 13460 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28604 / 10000 : ℚ), (28613 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 34 36 m (332 / 147 : ℚ) (314 / 139 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28604 10000 332 147 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 314 139 28613 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b27 (m : ℕ) (hlo : 37 ≤ m) (hhi : m ≤ 39) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1685 / 10000 : ℚ), (1687 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 37 39 m (40 / 159 : ℚ) (38 / 151 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1685 10000 40 159 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 38 151 1687 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10081 / 10000 : ℚ), (10086 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 37 39 m (160 / 159 : ℚ) (152 / 151 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10081 10000 160 159 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 152 151 10086 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13443 / 10000 : ℚ), (13450 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 37 39 m (200 / 159 : ℚ) (190 / 151 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13443 10000 200 159 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 190 151 13450 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28593 / 10000 : ℚ), (28601 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 37 39 m (359 / 159 : ℚ) (341 / 151 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28593 10000 359 159 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 341 151 28601 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b28 (m : ℕ) (hlo : 40 ≤ m) (hhi : m ≤ 43) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1684 / 10000 : ℚ), (1686 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 40 43 m (44 / 175 : ℚ) (41 / 163 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1684 10000 44 175 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 41 163 1686 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10073 / 10000 : ℚ), (10080 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 40 43 m (176 / 175 : ℚ) (164 / 163 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10073 10000 176 175 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 164 163 10080 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13434 / 10000 : ℚ), (13442 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 40 43 m (44 / 35 : ℚ) (205 / 163 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13434 10000 44 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 205 163 13442 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28581 / 10000 : ℚ), (28591 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 40 43 m (79 / 35 : ℚ) (368 / 163 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28581 10000 79 35 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 368 163 28591 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b29 (m : ℕ) (hlo : 44 ≤ m) (hhi : m ≤ 47) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1683 / 10000 : ℚ), (1685 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 44 47 m (48 / 191 : ℚ) (45 / 179 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1683 10000 48 191 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 45 179 1685 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10067 / 10000 : ℚ), (10073 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 44 47 m (192 / 191 : ℚ) (180 / 179 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10067 10000 192 191 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 180 179 10073 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13425 / 10000 : ℚ), (13432 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 44 47 m (240 / 191 : ℚ) (225 / 179 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13425 10000 240 191 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 225 179 13432 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28572 / 10000 : ℚ), (28580 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 44 47 m (431 / 191 : ℚ) (404 / 179 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28572 10000 431 191 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 404 179 28580 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b30 (m : ℕ) (hlo : 48 ≤ m) (hhi : m ≤ 52) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1682 / 10000 : ℚ), (1684 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 48 52 m (53 / 211 : ℚ) (49 / 195 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1682 10000 53 211 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 195 1684 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10061 / 10000 : ℚ), (10067 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 48 52 m (212 / 211 : ℚ) (196 / 195 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10061 10000 212 211 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 196 195 10067 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13417 / 10000 : ℚ), (13424 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 48 52 m (265 / 211 : ℚ) (49 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13417 10000 265 211 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 49 39 13424 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28561 / 10000 : ℚ), (28570 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 48 52 m (476 / 211 : ℚ) (88 / 39 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28561 10000 476 211 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 88 39 28570 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b31 (m : ℕ) (hlo : 53 ≤ m) (hhi : m ≤ 58) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1681 / 10000 : ℚ), (1683 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 53 58 m (59 / 235 : ℚ) (54 / 215 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1681 10000 59 235 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 54 215 1683 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10054 / 10000 : ℚ), (10061 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 53 58 m (236 / 235 : ℚ) (216 / 215 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10054 10000 236 235 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 216 215 10061 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13408 / 10000 : ℚ), (13416 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 53 58 m (59 / 47 : ℚ) (54 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13408 10000 59 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 54 43 13416 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28552 / 10000 : ℚ), (28561 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 53 58 m (106 / 47 : ℚ) (97 / 43 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28552 10000 106 47 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 97 43 28561 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b32 (m : ℕ) (hlo : 59 ≤ m) (hhi : m ≤ 66) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1680 / 10000 : ℚ), (1682 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 59 66 m (67 / 267 : ℚ) (60 / 239 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1680 10000 67 267 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 60 239 1682 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10048 / 10000 : ℚ), (10055 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 59 66 m (268 / 267 : ℚ) (240 / 239 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10048 10000 268 267 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 240 239 10055 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13400 / 10000 : ℚ), (13408 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 59 66 m (335 / 267 : ℚ) (300 / 239 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13400 10000 335 267 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 300 239 13408 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28541 / 10000 : ℚ), (28551 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 59 66 m (602 / 267 : ℚ) (539 / 239 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28541 10000 602 267 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 539 239 28551 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b33 (m : ℕ) (hlo : 67 ≤ m) (hhi : m ≤ 76) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1679 / 10000 : ℚ), (1681 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 67 76 m (77 / 307 : ℚ) (68 / 271 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1679 10000 77 307 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 68 271 1681 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10042 / 10000 : ℚ), (10048 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 67 76 m (308 / 307 : ℚ) (272 / 271 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10042 10000 308 307 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 272 271 10048 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13391 / 10000 : ℚ), (13400 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 67 76 m (385 / 307 : ℚ) (340 / 271 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13391 10000 385 307 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 340 271 13400 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28531 / 10000 : ℚ), (28541 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 67 76 m (692 / 307 : ℚ) (611 / 271 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28531 10000 692 307 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 611 271 28541 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b34 (m : ℕ) (hlo : 77 ≤ m) (hhi : m ≤ 90) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1678 / 10000 : ℚ), (1680 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 77 90 m (91 / 363 : ℚ) (78 / 311 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1678 10000 91 363 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 78 311 1680 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10035 / 10000 : ℚ), (10042 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 77 90 m (364 / 363 : ℚ) (312 / 311 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10035 10000 364 363 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 312 311 10042 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13383 / 10000 : ℚ), (13391 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 77 90 m (455 / 363 : ℚ) (390 / 311 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13383 10000 455 363 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 390 311 13391 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28521 / 10000 : ℚ), (28531 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 77 90 m (818 / 363 : ℚ) (701 / 311 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28521 10000 818 363 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 701 311 28531 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b35 (m : ℕ) (hlo : 91 ≤ m) (hhi : m ≤ 108) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1677 / 10000 : ℚ), (1679 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 91 108 m (109 / 435 : ℚ) (92 / 367 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1677 10000 109 435 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 92 367 1679 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10029 / 10000 : ℚ), (10036 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 91 108 m (436 / 435 : ℚ) (368 / 367 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10029 10000 436 435 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 368 367 10036 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13375 / 10000 : ℚ), (13383 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 91 108 m (109 / 87 : ℚ) (460 / 367 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13375 10000 109 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 460 367 13383 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28512 / 10000 : ℚ), (28521 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 91 108 m (196 / 87 : ℚ) (827 / 367 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28512 10000 196 87 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 827 367 28521 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b36 (m : ℕ) (hlo : 109 ≤ m) (hhi : m ≤ 136) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1676 / 10000 : ℚ), (1678 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 109 136 m (137 / 547 : ℚ) (110 / 439 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1676 10000 137 547 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 110 439 1678 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10023 / 10000 : ℚ), (10030 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 109 136 m (548 / 547 : ℚ) (440 / 439 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10023 10000 548 547 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 440 439 10030 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13367 / 10000 : ℚ), (13375 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 109 136 m (685 / 547 : ℚ) (550 / 439 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13367 10000 685 547 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 550 439 13375 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28502 / 10000 : ℚ), (28512 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 109 136 m (1232 / 547 : ℚ) (989 / 439 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28502 10000 1232 547 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 989 439 28512 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b37 (m : ℕ) (hlo : 137 ≤ m) (hhi : m ≤ 178) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1675 / 10000 : ℚ), (1677 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 137 178 m (179 / 715 : ℚ) (138 / 551 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1675 10000 179 715 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 138 551 1677 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10018 / 10000 : ℚ), (10024 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 137 178 m (716 / 715 : ℚ) (552 / 551 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10018 10000 716 715 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 552 551 10024 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13359 / 10000 : ℚ), (13367 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 137 178 m (179 / 143 : ℚ) (690 / 551 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13359 10000 179 143 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 690 551 13367 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28493 / 10000 : ℚ), (28503 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 137 178 m (322 / 143 : ℚ) (1241 / 551 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28493 10000 322 143 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1241 551 28503 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b38 (m : ℕ) (hlo : 179 ≤ m) (hhi : m ≤ 268) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1674 / 10000 : ℚ), (1676 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 179 268 m (269 / 1075 : ℚ) (180 / 719 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1674 10000 269 1075 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 180 719 1676 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10012 / 10000 : ℚ), (10018 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 179 268 m (1076 / 1075 : ℚ) (720 / 719 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10012 10000 1076 1075 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 720 719 10018 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13351 / 10000 : ℚ), (13360 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 179 268 m (269 / 215 : ℚ) (900 / 719 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13351 10000 269 215 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 900 719 13360 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28484 / 10000 : ℚ), (28494 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 179 268 m (484 / 215 : ℚ) (1619 / 719 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28484 10000 484 215 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1619 719 28494 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b39 (m : ℕ) (hlo : 269 ≤ m) (hhi : m ≤ 523) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1673 / 10000 : ℚ), (1675 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 269 523 m (524 / 2095 : ℚ) (270 / 1079 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1673 10000 524 2095 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 270 1079 1675 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10006 / 10000 : ℚ), (10012 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 269 523 m (2096 / 2095 : ℚ) (1080 / 1079 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10006 10000 2096 2095 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1080 1079 10012 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13343 / 10000 : ℚ), (13352 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 269 523 m (524 / 419 : ℚ) (1350 / 1079 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13343 10000 524 419 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 1350 1079 13352 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28475 / 10000 : ℚ), (28485 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 269 523 m (943 / 419 : ℚ) (2429 / 1079 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28475 10000 943 419 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2429 1079 28485 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b40 (m : ℕ) (hlo : 524 ≤ m) (hhi : m ≤ 12000) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1672 / 10000 : ℚ), (1674 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 1 1 4 3 524 12000 m (12001 / 48003 : ℚ) (525 / 2099 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 12001 48003 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 525 2099 1674 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10007 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 4 4 4 3 524 12000 m (48004 / 48003 : ℚ) (2100 / 2099 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 48004 48003 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2100 2099 10007 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13336 / 10000 : ℚ), (13344 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 5 5 4 3 524 12000 m (60005 / 48003 : ℚ) (2625 / 2099 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13336 10000 60005 48003 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 2625 2099 13344 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28465 / 10000 : ℚ), (28475 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_bounded 9 8 4 3 524 12000 m (108008 / 48003 : ℚ) (4724 / 2099 : ℚ) hlo hhi (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 108008 48003 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 4724 2099 28475 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_b41 (m : ℕ) (hlo : 12001 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  have hu : QBox.mem (W (1 * m + 1) / W (4 * m + 3)) ⟨(1672 / 10000 : ℚ), (1673 / 10000 : ℚ)⟩ := by
    rw [W_div_W (1 * m + 1) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 1 1 4 3 12001 m (1 / 4 : ℚ) (12002 / 48007 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((1 * m + 1 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((1 : ℝ) * m + 1) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 1672 10000 1 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 12002 48007 1673 10000 (by norm_num) (by norm_num) (by norm_num))
  have hv : QBox.mem (W (4 * m + 4) / W (4 * m + 3)) ⟨(10000 / 10000 : ℚ), (10001 / 10000 : ℚ)⟩ := by
    rw [W_div_W (4 * m + 4) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 4 4 4 3 12001 m (1 / 1 : ℚ) (48008 / 48007 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((4 * m + 4 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((4 : ℝ) * m + 4) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 10000 10000 1 1 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 48008 48007 10001 10000 (by norm_num) (by norm_num) (by norm_num))
  have hw : QBox.mem (W (5 * m + 5) / W (4 * m + 3)) ⟨(13335 / 10000 : ℚ), (13336 / 10000 : ℚ)⟩ := by
    rw [W_div_W (5 * m + 5) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 5 5 4 3 12001 m (5 / 4 : ℚ) (60010 / 48007 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((5 * m + 5 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((5 : ℝ) * m + 5) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 13335 10000 5 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 60010 48007 13336 10000 (by norm_num) (by norm_num) (by norm_num))
  have hq : QBox.mem (W (9 * m + 8) / W (4 * m + 3)) ⟨(28465 / 10000 : ℚ), (28466 / 10000 : ℚ)⟩ := by
    rw [W_div_W (9 * m + 8) (4 * m + 3) (by omega) (by omega)]
    have hl := lft_mem_unbounded 9 8 4 3 12001 m (9 / 4 : ℚ) (108017 / 48007 : ℚ) hlo (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcast : ((9 * m + 8 : ℕ) : ℝ) / ((4 * m + 3 : ℕ) : ℝ) =
        ((9 : ℝ) * m + 8) / (4 * m + 3) := by push_cast; ring
    rw [hcast]
    exact rpow_129_100_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
      (rat_pow100_le_pow129 28465 10000 9 4 (by norm_num) (by norm_num) (by norm_num))
      (rat_pow129_le_pow100 108017 48007 28466 10000 (by norm_num) (by norm_num) (by norm_num))
  exact checkValidQ_sound (by norm_num [checkValidQ, QBox.pt, QBox.add, QBox.sub, QBox.mul, QBox.invPos, QBox.divPos, QBox.sq]) hu hv hw hq

private theorem ray_r8_all (m : ℕ) (hm : 2 ≤ m) :
    ValidR (W (1 * m + 1) / W (4 * m + 3)) (W (4 * m + 4) / W (4 * m + 3))
      (W (5 * m + 5) / W (4 * m + 3)) (W (9 * m + 8) / W (4 * m + 3))
      ((43 / 1000 : ℚ) : ℝ) ((6 / 25 : ℚ) : ℝ) := by
  by_cases h0 : m ≤ 2
  · exact ray_r8_b0 m (by omega) h0
  by_cases h1 : m ≤ 3
  · exact ray_r8_b1 m (by omega) h1
  by_cases h2 : m ≤ 4
  · exact ray_r8_b2 m (by omega) h2
  by_cases h3 : m ≤ 5
  · exact ray_r8_b3 m (by omega) h3
  by_cases h4 : m ≤ 6
  · exact ray_r8_b4 m (by omega) h4
  by_cases h5 : m ≤ 7
  · exact ray_r8_b5 m (by omega) h5
  by_cases h6 : m ≤ 8
  · exact ray_r8_b6 m (by omega) h6
  by_cases h7 : m ≤ 9
  · exact ray_r8_b7 m (by omega) h7
  by_cases h8 : m ≤ 10
  · exact ray_r8_b8 m (by omega) h8
  by_cases h9 : m ≤ 11
  · exact ray_r8_b9 m (by omega) h9
  by_cases h10 : m ≤ 12
  · exact ray_r8_b10 m (by omega) h10
  by_cases h11 : m ≤ 13
  · exact ray_r8_b11 m (by omega) h11
  by_cases h12 : m ≤ 14
  · exact ray_r8_b12 m (by omega) h12
  by_cases h13 : m ≤ 15
  · exact ray_r8_b13 m (by omega) h13
  by_cases h14 : m ≤ 16
  · exact ray_r8_b14 m (by omega) h14
  by_cases h15 : m ≤ 17
  · exact ray_r8_b15 m (by omega) h15
  by_cases h16 : m ≤ 18
  · exact ray_r8_b16 m (by omega) h16
  by_cases h17 : m ≤ 19
  · exact ray_r8_b17 m (by omega) h17
  by_cases h18 : m ≤ 20
  · exact ray_r8_b18 m (by omega) h18
  by_cases h19 : m ≤ 21
  · exact ray_r8_b19 m (by omega) h19
  by_cases h20 : m ≤ 23
  · exact ray_r8_b20 m (by omega) h20
  by_cases h21 : m ≤ 25
  · exact ray_r8_b21 m (by omega) h21
  by_cases h22 : m ≤ 27
  · exact ray_r8_b22 m (by omega) h22
  by_cases h23 : m ≤ 29
  · exact ray_r8_b23 m (by omega) h23
  by_cases h24 : m ≤ 31
  · exact ray_r8_b24 m (by omega) h24
  by_cases h25 : m ≤ 33
  · exact ray_r8_b25 m (by omega) h25
  by_cases h26 : m ≤ 36
  · exact ray_r8_b26 m (by omega) h26
  by_cases h27 : m ≤ 39
  · exact ray_r8_b27 m (by omega) h27
  by_cases h28 : m ≤ 43
  · exact ray_r8_b28 m (by omega) h28
  by_cases h29 : m ≤ 47
  · exact ray_r8_b29 m (by omega) h29
  by_cases h30 : m ≤ 52
  · exact ray_r8_b30 m (by omega) h30
  by_cases h31 : m ≤ 58
  · exact ray_r8_b31 m (by omega) h31
  by_cases h32 : m ≤ 66
  · exact ray_r8_b32 m (by omega) h32
  by_cases h33 : m ≤ 76
  · exact ray_r8_b33 m (by omega) h33
  by_cases h34 : m ≤ 90
  · exact ray_r8_b34 m (by omega) h34
  by_cases h35 : m ≤ 108
  · exact ray_r8_b35 m (by omega) h35
  by_cases h36 : m ≤ 136
  · exact ray_r8_b36 m (by omega) h36
  by_cases h37 : m ≤ 178
  · exact ray_r8_b37 m (by omega) h37
  by_cases h38 : m ≤ 268
  · exact ray_r8_b38 m (by omega) h38
  by_cases h39 : m ≤ 523
  · exact ray_r8_b39 m (by omega) h39
  by_cases h40 : m ≤ 12000
  · exact ray_r8_b40 m (by omega) h40
  exact ray_r8_b41 m (by omega)

end InfiniteTail

section MainTheorem

/-- Strong-induction step for every `K ≥ 3`: there exist positive integers `k1, k2, k3`
summing to `K` and rationals `a1, p` such that the generalized unequal-block 2-outcome
inequality system `ValidR` holds at `W k_i / W k1`. -/
theorem certificate_1290_step (K : ℕ) (hK : 3 ≤ K) :
    ∃ k1 k2 k3 : ℕ, ∃ a1 p : ℚ,
      1 ≤ k1 ∧ 1 ≤ k2 ∧ 1 ≤ k3 ∧ k1 + k2 + k3 = K ∧
      ValidR (W k2 / W k1) (W k3 / W k1) (W (k2 + k3) / W k1) (W K / W k1) (a1 : ℝ) (p : ℝ) := by
  by_cases hsmall : K ≤ 17
  · interval_cases K
    · exact ⟨1, 1, 1, (3 / 25 : ℚ), (27 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K3⟩
    · exact ⟨1, 1, 2, (11 / 50 : ℚ), (11 / 25 : ℚ), by omega, by omega, by omega, by omega, small_K4⟩
    · exact ⟨2, 1, 2, (83 / 1000 : ℚ), (27 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K5⟩
    · exact ⟨3, 1, 2, (6 / 125 : ℚ), (21 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K6⟩
    · exact ⟨3, 1, 3, (59 / 1000 : ℚ), (27 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K7⟩
    · exact ⟨4, 1, 3, (41 / 1000 : ℚ), (23 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K8⟩
    · exact ⟨4, 1, 4, (23 / 500 : ℚ), (13 / 50 : ℚ), by omega, by omega, by omega, by omega, small_K9⟩
    · exact ⟨5, 1, 4, (7 / 200 : ℚ), (23 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K10⟩
    · exact ⟨5, 1, 5, (19 / 500 : ℚ), (1 / 4 : ℚ), by omega, by omega, by omega, by omega, small_K11⟩
    · exact ⟨5, 1, 6, (41 / 1000 : ℚ), (13 / 50 : ℚ), by omega, by omega, by omega, by omega, small_K12⟩
    · exact ⟨6, 2, 5, (1 / 20 : ℚ), (23 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K13⟩
    · exact ⟨6, 2, 6, (11 / 200 : ℚ), (1 / 4 : ℚ), by omega, by omega, by omega, by omega, small_K14⟩
    · exact ⟨7, 2, 6, (9 / 200 : ℚ), (23 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K15⟩
    · exact ⟨7, 2, 7, (6 / 125 : ℚ), (1 / 4 : ℚ), by omega, by omega, by omega, by omega, small_K16⟩
    · exact ⟨8, 2, 7, (41 / 1000 : ℚ), (23 / 100 : ℚ), by omega, by omega, by omega, by omega, small_K17⟩
  · have hge : 18 ≤ K := by omega
    let m := K / 9
    let r := K % 9
    have hm : 2 ≤ m := by omega
    have hKeq : K = 9 * m + r := by omega
    have hr : r < 9 := Nat.mod_lt K (by norm_num)
    interval_cases r
    · refine ⟨4 * m + 0, 1 * m + 0, 4 * m + 0, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 0 + (4 * m + 0) = 5 * m + 0 := by omega
      rw [hsum, hKeq]
      exact ray_r0_all m hm
    · refine ⟨4 * m + 0, 1 * m + 0, 4 * m + 1, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 0 + (4 * m + 1) = 5 * m + 1 := by omega
      rw [hsum, hKeq]
      exact ray_r1_all m hm
    · refine ⟨4 * m + 1, 1 * m + 0, 4 * m + 1, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 0 + (4 * m + 1) = 5 * m + 1 := by omega
      rw [hsum, hKeq]
      exact ray_r2_all m hm
    · refine ⟨4 * m + 1, 1 * m + 0, 4 * m + 2, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 0 + (4 * m + 2) = 5 * m + 2 := by omega
      rw [hsum, hKeq]
      exact ray_r3_all m hm
    · refine ⟨4 * m + 2, 1 * m + 0, 4 * m + 2, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 0 + (4 * m + 2) = 5 * m + 2 := by omega
      rw [hsum, hKeq]
      exact ray_r4_all m hm
    · refine ⟨4 * m + 2, 1 * m + 1, 4 * m + 2, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 1 + (4 * m + 2) = 5 * m + 3 := by omega
      rw [hsum, hKeq]
      exact ray_r5_all m hm
    · refine ⟨4 * m + 2, 1 * m + 1, 4 * m + 3, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 1 + (4 * m + 3) = 5 * m + 4 := by omega
      rw [hsum, hKeq]
      exact ray_r6_all m hm
    · refine ⟨4 * m + 3, 1 * m + 1, 4 * m + 3, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 1 + (4 * m + 3) = 5 * m + 4 := by omega
      rw [hsum, hKeq]
      exact ray_r7_all m hm
    · refine ⟨4 * m + 3, 1 * m + 1, 4 * m + 4, 43 / 1000, 6 / 25, by omega, by omega, by omega, by omega, ?_⟩
      have hsum : 1 * m + 1 + (4 * m + 4) = 5 * m + 5 := by omega
      rw [hsum, hKeq]
      exact ray_r8_all m hm

/-- Complete exact `beta = 129/100 = 1.290` strong-induction certificate for ALL `K ≥ 1`. -/
theorem certificate_1290_all (K : ℕ) (_hK : 1 ≤ K) :
    (K = 1 → W 1 = 1 ∧ (97 / 100 : ℝ) * (1 : ℝ) ^ ((129 : ℝ) / 100) ≤ W 1) ∧
    (K = 2 → 0 ≤ W 2 - 2 ∧ (W 2 - 2) * W 2 ≤ 1) ∧
    (3 ≤ K → ∃ k1 k2 k3 : ℕ, ∃ a1 p : ℚ,
      1 ≤ k1 ∧ 1 ≤ k2 ∧ 1 ≤ k3 ∧ k1 + k2 + k3 = K ∧
      ValidR (W k2 / W k1) (W k3 / W k1) (W (k2 + k3) / W k1) (W K / W k1) (a1 : ℝ) (p : ℝ)) :=
  ⟨fun _ => base_K1, fun _ => base_K2, fun h3 => certificate_1290_step K h3⟩

end MainTheorem

end RandGD1290

#print axioms RandGD1290.base_K1
#print axioms RandGD1290.base_K2
#print axioms RandGD1290.checkValidQ_sound
#print axioms RandGD1290.certificate_1290_step
#print axioms RandGD1290.certificate_1290_all
