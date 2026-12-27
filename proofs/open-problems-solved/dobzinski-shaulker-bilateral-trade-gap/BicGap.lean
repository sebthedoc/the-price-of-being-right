/-
Theorem A: for deterministic, Bayesian incentive compatible, ex-post IR bilateral trade with a
joint (correlated) value distribution, no mechanism guarantees a ratio better than 1 + 1/e.

Model (Dobzinski–Shaulker, arXiv 2308.09964v2, Section 2): a mechanism says for every profile
whether there is trade (`x`) and at which price (`p`); the buyer pays `p` to the seller only on trade;
on trade, seller value ≤ p ≤ buyer value. Each side reports its own value and takes expectations
over the other side's value conditional on its own value (inequalities below are multiplied by the
positive marginal mass, so masses need not be normalised).

Instance: written for this check (λ = 1/2, c = 2, `t i = 2(1+(i+1)/n²)/n`).
Seller types `j < n` (type 0 has value 0), buyer types `i < n+1` (types `i < n` are the low buyers,
type `n` has value 1).
-/
import Mathlib

namespace BicGap

open Finset Filter Topology

noncomputable section

variable (n : ℕ)

def t (i : ℕ) : ℝ := 2 * (1 + ((i : ℝ) + 1) / (n : ℝ) ^ 2) / n

def τ : ℝ := t n (n - 1)

def b (i : ℕ) : ℝ := τ n / 2 * (1 / 2) ^ (n - 1 - i)

def s : ℕ → ℝ
  | 0 => t n 0
  | i + 1 => 1 - (1 - s i) * (1 - t n (i + 1) - t n i + t n (i + 1) / 2) / (1 - t n i)

def Fc (i : ℕ) : ℝ := (1 - t n i) / (1 - s n i)

def G (i : ℕ) : ℝ := if i < n then t n i / b n i else 1

/-- seller's value -/
def sv (j : ℕ) : ℝ := if j = 0 then 0 else s n j

/-- buyer's value -/
def bv (i : ℕ) : ℝ := if i < n then b n i else 1

/-- unnormalised joint mass of (seller type j, buyer type i) -/
def μ (j i : ℕ) : ℝ :=
  if j = 0 then (if i < n then G n i - G n (i + 1) else 1)
  else (if i < n then 0 else Fc n j - Fc n (j - 1))

/-- deterministic, ex-post IR, BIC mechanism -/
structure IsBIC (x : ℕ → ℕ → Bool) (p : ℕ → ℕ → ℝ) : Prop where
  ir : ∀ j < n, ∀ i < n + 1, x j i = true → sv n j ≤ p j i ∧ p j i ≤ bv n i
  seller : ∀ j < n, ∀ j' < n,
    ∑ i ∈ range (n + 1), μ n j i * (if x j' i then p j' i - sv n j else 0)
      ≤ ∑ i ∈ range (n + 1), μ n j i * (if x j i then p j i - sv n j else 0)
  buyer : ∀ i < n + 1, ∀ i' < n + 1,
    ∑ j ∈ range n, μ n j i * (if x j i' then bv n i - p j i' else 0)
      ≤ ∑ j ∈ range n, μ n j i * (if x j i then bv n i - p j i else 0)

def welfare (x : ℕ → ℕ → Bool) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range (n + 1), μ n j i * (if x j i then bv n i else sv n j)

def opt : ℝ := ∑ j ∈ range n, ∑ i ∈ range (n + 1), μ n j i * max (sv n j) (bv n i)

/-! ### Facts about the instance (all for `n ≥ 10`) -/

variable {n}

lemma nR (hn : 10 ≤ n) : (10 : ℝ) ≤ n := by exact_mod_cast hn

lemma t_pos (hn : 10 ≤ n) (i : ℕ) : 0 < t n i := by
  have h := nR hn
  have hn0 : (0:ℝ) < n := by linarith
  unfold t; positivity

lemma t_strict (hn : 10 ≤ n) {i k : ℕ} (h : i < k) : t n i < t n k := by
  have h' := nR hn
  have hn0 : (0:ℝ) < n := by linarith
  have : (i:ℝ) < k := by exact_mod_cast h
  unfold t; gcongr

lemma t_mono (hn : 10 ≤ n) {i k : ℕ} (h : i ≤ k) : t n i ≤ t n k := by
  rcases h.lt_or_eq with h | h
  · exact (t_strict hn h).le
  · rw [h]

lemma τ_lt (hn : 10 ≤ n) : τ n < 1 / 4 := by
  have h := nR hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : 1 ≤ n := by omega
    push_cast [Nat.cast_sub this]; ring
  unfold τ t
  rw [hc, div_lt_iff₀ hn0]
  have h1 : (n:ℝ) / (n:ℝ)^2 ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma t_le_τ (hn : 10 ≤ n) {i : ℕ} (hi : i < n) : t n i ≤ τ n :=
  t_mono hn (by omega)

lemma t_lt (hn : 10 ≤ n) {i : ℕ} (hi : i < n) : t n i < 1 / 4 :=
  lt_of_le_of_lt (t_le_τ hn hi) (τ_lt hn)

/-- `t i > t (i+1) / 2` -/
lemma d_pos (hn : 10 ≤ n) (i : ℕ) : 0 < t n i - t n (i + 1) / 2 := by
  have h := nR hn
  have hn0 : (0:ℝ) < n := by linarith
  have e : t n i - t n (i + 1) / 2 = (1 + (i:ℝ) / (n:ℝ)^2) / n := by
    unfold t; push_cast; field_simp; ring
  rw [e]; positivity

lemma s_lt_one (hn : 10 ≤ n) : ∀ i < n, s n i < 1 := by
  intro i
  induction i with
  | zero => intro h; simp only [s]; linarith [t_lt hn h]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := t_lt hn (show k < n by omega)
    have h3 := t_lt hn hk
    have h4 := t_pos hn (k+1)
    simp only [s]
    have : 0 < (1 - s n k) * (1 - t n (k + 1) - t n k + t n (k + 1) / 2) / (1 - t n k) := by
      apply div_pos
      · apply mul_pos <;> linarith
      · linarith
    linarith

/-- the factor in the recursion for `Fc` -/
lemma Fc_succ (hn : 10 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    Fc n (i + 1) = Fc n i *
      (1 + (t n i - t n (i + 1) / 2) / (1 - t n (i + 1) - t n i + t n (i + 1) / 2)) := by
  have h1 := s_lt_one hn i (by omega)
  have h2 := t_lt hn (show i < n by omega)
  have h3 := t_lt hn hi
  have h4 := t_pos hn (i+1)
  have e1 : (1 - s n i) ≠ 0 := by linarith
  have e2 : (1 - t n i) ≠ 0 := by linarith
  have e3 : (1 - t n (i + 1) - t n i + t n (i + 1) / 2) ≠ 0 := by
    intro h; linarith
  have e4 : 1 - s n (i+1)
      = (1 - s n i) * (1 - t n (i + 1) - t n i + t n (i + 1) / 2) / (1 - t n i) := by
    simp only [s]; ring
  have ht : 1 - t n (i + 1) = (1 - t n (i + 1) - t n i + t n (i + 1) / 2)
      + (t n i - t n (i + 1) / 2) := by ring
  have gen : ∀ a c q d : ℝ, a ≠ 0 → c ≠ 0 → q ≠ 0 →
      (q + d) / (a * q / c) = c / a * (1 + d / q) := by
    intro a c q d ha hc hq; field_simp
  have hF : Fc n (i + 1) = (1 - t n (i + 1)) / (1 - s n (i + 1)) := rfl
  have hF' : Fc n i = (1 - t n i) / (1 - s n i) := rfl
  rw [hF, hF', e4]
  conv_lhs => arg 1; rw [ht]
  exact gen _ _ _ _ e1 e2 e3

lemma Fc_zero (hn : 10 ≤ n) : Fc n 0 = 1 := by
  have h2 := t_lt hn (show 0 < n by omega)
  have : (1 - t n 0) ≠ 0 := by linarith
  simp only [Fc, s]; exact div_self this

lemma Fc_pos (hn : 10 ≤ n) {i : ℕ} (hi : i < n) : 0 < Fc n i := by
  apply div_pos
  · linarith [t_lt hn hi]
  · linarith [s_lt_one hn i hi]

lemma Fc_strict (hn : 10 ≤ n) {i : ℕ} (hi : i + 1 < n) : Fc n i < Fc n (i + 1) := by
  rw [Fc_succ hn hi]
  have hF := Fc_pos hn (show i < n by omega)
  have h2 := t_lt hn (show i < n by omega)
  have h3 := t_lt hn hi
  have h4 := t_pos hn (i+1)
  have : 0 < (t n i - t n (i + 1) / 2) / (1 - t n (i + 1) - t n i + t n (i + 1) / 2) :=
    div_pos (d_pos hn i) (by linarith)
  nlinarith

lemma s_strict (hn : 10 ≤ n) {i : ℕ} (hi : i + 1 < n) : s n i < s n (i + 1) := by
  have h1 := s_lt_one hn i (by omega)
  have h2 := t_lt hn (show i < n by omega)
  have h4 := t_pos hn (i+1)
  have e2 : 0 < (1 - t n i) := by linarith
  have : (1 - s n i) * (1 - t n (i + 1) - t n i + t n (i + 1) / 2) / (1 - t n i) < 1 - s n i := by
    rw [div_lt_iff₀ e2]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    linarith
  simp only [s]; linarith

lemma s_ge (hn : 10 ≤ n) : ∀ i < n, t n 0 ≤ s n i := by
  intro i
  induction i with
  | zero => intro _; simp [s]
  | succ k ih => intro hk; linarith [ih (by omega), s_strict hn hk]

lemma τ_pos (hn : 10 ≤ n) : 0 < τ n := t_pos hn _

lemma b_pos (hn : 10 ≤ n) (i : ℕ) : 0 < b n i := by
  have := τ_pos hn
  unfold b; positivity

lemma b_le (hn : 10 ≤ n) (i : ℕ) : b n i ≤ τ n / 2 := by
  have := τ_pos hn
  unfold b
  have : ((1:ℝ)/2)^(n-1-i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma b_lt_t0 (hn : 10 ≤ n) (i : ℕ) : b n i < t n 0 := by
  refine lt_of_le_of_lt (b_le hn i) ?_
  have h := nR hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : 1 ≤ n := by omega
    push_cast [Nat.cast_sub this]; ring
  have key : t n 0 - τ n / 2 = (1 + 2 / (n:ℝ)^2 - 1 / n) / n := by
    unfold τ t; rw [hc]; push_cast; field_simp; ring
  have h1 : 1 / (n:ℝ) ≤ 1 / 10 := by gcongr
  have h2 : 0 < 2 / (n:ℝ)^2 := by positivity
  have : 0 < (1 + 2 / (n:ℝ)^2 - 1 / n) / n := div_pos (by linarith) hn0
  linarith

lemma b_succ (hn : 10 ≤ n) {i : ℕ} (hi : i + 1 < n) : b n (i + 1) = 2 * b n i := by
  unfold b
  have : n - 1 - i = (n - 1 - (i+1)) + 1 := by omega
  rw [this, pow_succ]; ring

lemma G_last (hn : 10 ≤ n) : G n (n - 1) = 2 := by
  have h : n - 1 < n := by omega
  have hb : b n (n-1) = τ n / 2 := by simp [b]
  have hτ := τ_pos hn
  simp only [G, ite_eq_left h, hb]
  change τ n / (τ n / 2) = 2
  field_simp

/-- mass times value of a low buyer -/
lemma xb (hn : 10 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    (G n i - G n (i + 1)) * b n i = t n i - t n (i + 1) / 2 := by
  have h0 : i < n := by omega
  have hb := b_pos hn i
  simp only [G, ite_eq_left h0, ite_eq_left hi, b_succ hn hi]
  field_simp

lemma x_pos (hn : 10 ≤ n) {i : ℕ} (hi : i < n) : 0 < G n i - G n (i + 1) := by
  by_cases h : i + 1 < n
  · have := xb hn h
    have hb := b_pos hn i
    have hd := d_pos hn i
    by_contra hc
    nlinarith [not_lt.mp hc]
  · have e : i = n - 1 := by omega
    have : i + 1 = n := by omega
    have h2 : G n (i+1) = 1 := by simp [G, this]
    rw [h2, e, G_last hn]; norm_num

lemma μ_nonneg (hn : 10 ≤ n) {j i : ℕ} (hj : j < n) : 0 ≤ μ n j i := by
  unfold μ
  split_ifs with h1 h2 h2
  · exact (x_pos hn h2).le
  · norm_num
  · norm_num
  · have e : j - 1 + 1 = j := by omega
    have := Fc_strict hn (show (j-1) + 1 < n by omega)
    rw [e] at this; linarith

/-! ### Sums -/

variable (n)

def x_ (i : ℕ) : ℝ := G n i - G n (i + 1)
def y_ (j : ℕ) : ℝ := Fc n j - Fc n (j - 1)
/-- low buyers' total gain from index `i` on -/
def A (i : ℕ) : ℝ := ∑ l ∈ Ico i n, x_ n l * b n l
/-- positive sellers' total gain up to index `j` -/
def C (j : ℕ) : ℝ := ∑ r ∈ Ico 1 (j + 1), y_ n r * (1 - s n r)
def D : ℝ := C n (n - 1)
def S : ℝ := ∑ r ∈ Ico 1 n, y_ n r * s n r
/-- the best welfare -/
def W : ℝ := S n + 1 + A n 0

variable {n}

lemma step (hn : 10 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    x_ n i * b n i = y_ n (i + 1) * (1 - s n (i + 1)) := by
  have e1 : (1 - s n (i+1)) ≠ 0 := by linarith [s_lt_one hn (i+1) hi]
  have e2 : (1 - s n i) ≠ 0 := by linarith [s_lt_one hn i (by omega)]
  have e3 : (1 - t n i) ≠ 0 := by linarith [t_lt hn (show i < n by omega)]
  have hs : 1 - s n (i+1)
      = (1 - s n i) * (1 - t n (i + 1) - t n i + t n (i + 1) / 2) / (1 - t n i) := by
    simp only [s]; ring
  have h1 : Fc n (i+1) * (1 - s n (i+1)) = 1 - t n (i+1) := div_mul_cancel₀ _ e1
  have h2 : Fc n i * (1 - s n (i+1)) = 1 - t n (i + 1) - t n i + t n (i + 1) / 2 := by
    rw [hs]; unfold Fc; field_simp
  have h3 := xb hn hi
  unfold x_ y_
  rw [h3, Nat.add_sub_cancel, sub_mul, h1, h2]; ring

lemma AC (hn : 10 ≤ n) : ∀ i < n, A n i + C n i = A n 0 := by
  intro i
  induction i with
  | zero => intro _; simp [C]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : A n k = x_ n k * b n k + A n (k+1) := by
      unfold A; rw [sum_eq_sum_Ico_succ_bot (show k < n by omega)]
    have h3 : C n (k+1) = C n k + y_ n (k+1) * (1 - s n (k+1)) := by
      unfold C; rw [sum_Ico_succ_top (show 1 ≤ k+1 by omega)]
    have h4 := step hn hk
    linarith

lemma xb_nonneg (hn : 10 ≤ n) {l : ℕ} (hl : l < n) : 0 ≤ x_ n l * b n l :=
  mul_nonneg (x_pos hn hl).le (b_pos hn l).le

lemma y_nonneg (hn : 10 ≤ n) {r : ℕ} (hr : 1 ≤ r) (hr' : r < n) : 0 ≤ y_ n r := by
  have e : r - 1 + 1 = r := by omega
  have := Fc_strict hn (show (r-1) + 1 < n by omega)
  rw [e] at this; unfold y_; linarith

lemma yg_nonneg (hn : 10 ≤ n) {r : ℕ} (hr : 1 ≤ r) (hr' : r < n) : 0 ≤ y_ n r * (1 - s n r) :=
  mul_nonneg (y_nonneg hn hr hr') (by linarith [s_lt_one hn r hr'])

lemma C_mono (hn : 10 ≤ n) {j k : ℕ} (h : j ≤ k) (hk : k < n) : C n j ≤ C n k := by
  apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
  intro r hr _
  rw [mem_Ico] at hr
  exact yg_nonneg hn hr.1 (by omega)

lemma C_nonneg (hn : 10 ≤ n) {j : ℕ} (hj : j < n) : 0 ≤ C n j := by
  have := C_mono hn (Nat.zero_le j) hj
  simpa [C] using this

lemma X_sum (hn : 10 ≤ n) {i : ℕ} (hi : i < n) : ∑ l ∈ Ico i n, x_ n l = G n i - 1 := by
  have h : G n n = 1 := by simp [G]
  unfold x_
  rw [sum_Ico_eq_sub _ hi.le, sum_range_sub' (G n), sum_range_sub' (G n), h]; ring

lemma Y_sum (hn : 10 ≤ n) (j : ℕ) : ∑ r ∈ Ico 1 (j+1), y_ n r = Fc n j - 1 := by
  rw [sum_Ico_eq_sum_range]
  have : ∀ k, y_ n (1 + k) = Fc n (k+1) - Fc n k := by
    intro k; unfold y_; rw [add_comm 1 k, Nat.add_sub_cancel]
  simp only [this, Nat.add_sub_cancel]
  rw [sum_range_sub (Fc n), Fc_zero hn]

/-! ### Splitting the double sums -/

lemma sum_low_high (f : ℕ → ℝ) : ∑ i ∈ range (n + 1), f i = (∑ i ∈ range n, f i) + f n :=
  sum_range_succ f n

lemma sum_seller (hn : 10 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ range n, f j = f 0 + ∑ r ∈ Ico 1 n, f r := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (show 0 < n by omega)]

/-- the seller-0 row and the buyer-`n` column carry all the mass -/
lemma double_sum (hn : 10 ≤ n) (g : ℕ → ℕ → ℝ) :
    ∑ j ∈ range n, ∑ i ∈ range (n + 1), μ n j i * g j i
      = (∑ i ∈ range n, x_ n i * g 0 i) + g 0 n + ∑ r ∈ Ico 1 n, y_ n r * g r n := by
  rw [sum_seller hn, sum_low_high]
  have h0 : ∑ i ∈ range n, μ n 0 i * g 0 i = ∑ i ∈ range n, x_ n i * g 0 i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp [μ, x_, hi]
  have h1 : μ n 0 n * g 0 n = g 0 n := by simp [μ]
  have h2 : ∑ r ∈ Ico 1 n, ∑ i ∈ range (n + 1), μ n r i * g r i = ∑ r ∈ Ico 1 n, y_ n r * g r n := by
    apply sum_congr rfl
    intro r hr
    rw [mem_Ico] at hr
    have hr0 : r ≠ 0 := by omega
    rw [sum_low_high]
    have : ∑ i ∈ range n, μ n r i * g r i = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      simp [μ, hr0, hi]
    rw [this]
    simp [μ, y_, hr0]
  rw [h0, h1, h2]

/-! ### Every BIC mechanism has welfare at most `W` -/

lemma sv_pos_eq {r : ℕ} (hr : 1 ≤ r) : sv n r = s n r := by
  have : r ≠ 0 := by omega
  simp [sv, this]

lemma no_low_trade (hn : 10 ≤ n) {x p} (M : IsBIC n x p) {r i : ℕ}
    (hr : 1 ≤ r) (hr' : r < n) (hi : i < n) : x r i = false := by
  by_contra h
  have h' : x r i = true := by simpa using h
  have h1 := M.ir r hr' i (by omega) h'
  rw [sv_pos_eq hr] at h1
  have h2 : bv n i = b n i := by simp [bv, hi]
  have := b_lt_t0 hn i
  have := s_ge hn r hr'
  linarith [h1.1, h1.2]

lemma welfare_eq (hn : 10 ≤ n) (x : ℕ → ℕ → Bool) :
    welfare n x = S n + (if x 0 n then 1 else 0)
      + (∑ i ∈ range n, if x 0 i then x_ n i * b n i else 0)
      + ∑ r ∈ Ico 1 n, if x r n then y_ n r * (1 - s n r) else 0 := by
  unfold welfare
  rw [double_sum hn (fun j i => if x j i then bv n i else sv n j)]
  have h1 : ∑ i ∈ range n, x_ n i * (if x 0 i then bv n i else sv n 0)
      = ∑ i ∈ range n, if x 0 i then x_ n i * b n i else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    split_ifs <;> simp [bv, sv, hi]
  have h2 : (if x 0 n then bv n n else sv n 0) = (if x 0 n then (1:ℝ) else 0) := by
    split_ifs <;> simp [bv, sv]
  have h3 : ∑ r ∈ Ico 1 n, y_ n r * (if x r n then bv n n else sv n r)
      = S n + ∑ r ∈ Ico 1 n, if x r n then y_ n r * (1 - s n r) else 0 := by
    unfold S
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [mem_Ico] at hr
    rw [sv_pos_eq hr.1]
    have : bv n n = 1 := by simp [bv]
    split_ifs
    · rw [this]; ring
    · ring
  rw [h1, h2, h3]; ring

theorem welfare_le (hn : 10 ≤ n) {x p} (M : IsBIC n x p) : welfare n x ≤ W n := by
  have hn0 : 0 < n := by omega
  have hbvn : bv n n = 1 := by simp [bv]
  have hbv : ∀ i < n, bv n i = b n i := by intro i hi; simp [bv, hi]
  have hsv0 : sv n 0 = 0 := by simp [sv]
  -- low buyers: upward closed, one price
  have low : ∀ i < n, ∀ k < n, i < k → x 0 i = true → x 0 k = true ∧ p 0 k = p 0 i := by
    intro i hi k hk hik hx
    have one : ∀ m < n, ∀ a < n + 1, ∀ f : ℕ → ℕ → ℝ,
        ∑ j ∈ range n, μ n j m * f j a = x_ n m * f 0 a + ∑ r ∈ Ico 1 n, μ n r m * f r a := by
      intro m hm a _ f
      rw [sum_seller hn]
      simp [μ, x_, hm]
    have zero : ∀ m < n, ∀ f : ℕ → ℝ, ∑ r ∈ Ico 1 n, μ n r m * f r = 0 := by
      intro m hm f
      apply sum_eq_zero
      intro r hr
      rw [mem_Ico] at hr
      have : r ≠ 0 := by omega
      simp [μ, this, hm]
    have dev : ∀ m < n, ∀ a < n + 1, ∀ a' < n + 1,
        (if x 0 a' then bv n m - p 0 a' else 0) ≤ (if x 0 a then bv n m - p 0 a else 0)
          → True := fun _ _ _ _ _ _ _ => trivial
    have ic : ∀ m < n, ∀ a < n + 1,
        (if x 0 a then b n m - p 0 a else 0) ≤ (if x 0 m then b n m - p 0 m else 0) := by
      intro m hm a ha
      have h := M.buyer m (by omega) a ha
      rw [one m hm a ha (fun j i => if x j i then bv n m - p j i else 0),
        one m hm m (by omega) (fun j i => if x j i then bv n m - p j i else 0),
        zero m hm, zero m hm, add_zero, add_zero, hbv m hm] at h
      exact le_of_mul_le_mul_left h (x_pos hn hm)
    have hpi : p 0 i ≤ b n i := by
      have := (M.ir 0 hn0 i (by omega) hx).2
      rwa [hbv i hi] at this
    have hbik : b n i < b n k := by
      have : (2:ℝ)^0 = 1 := pow_zero _
      unfold b
      apply mul_lt_mul_of_pos_left _ (by linarith [τ_pos hn])
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h1 := ic k hk i (by omega)
    rw [ite_eq_left hx] at h1
    have hk' : x 0 k = true := by
      by_contra hc
      rw [ite_eq_right hc] at h1
      linarith
    rw [ite_eq_left hk'] at h1
    have h2 := ic i hi k (by omega)
    rw [ite_eq_left hx, ite_eq_left hk'] at h2
    exact ⟨hk', by linarith⟩
  -- positive sellers: downward closed, one price
  have high : ∀ r, 1 ≤ r → ∀ q < n, r < q → x q n = true → x r n = true ∧ p r n = p q n := by
    intro r hr q hq hrq hx
    have row : ∀ m, 1 ≤ m → ∀ a < n, ∀ v : ℝ,
        ∑ i ∈ range (n + 1), μ n m i * (if x a i then p a i - v else 0)
          = y_ n m * (if x a n then p a n - v else 0) := by
      intro m hm a ha v
      have hm0 : m ≠ 0 := by omega
      rw [sum_low_high]
      have : ∑ i ∈ range n, μ n m i * (if x a i then p a i - v else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        simp [μ, hm0, hi]
      rw [this]
      simp [μ, y_, hm0]
    have ic : ∀ m, 1 ≤ m → m < n → ∀ a < n,
        (if x a n then p a n - s n m else 0) ≤ (if x m n then p m n - s n m else 0) := by
      intro m hm hm' a ha
      have h := M.seller m hm' a ha
      rw [row m hm a ha, row m hm m hm', sv_pos_eq hm] at h
      have ypos : 0 < y_ n m := by
        have e : m - 1 + 1 = m := by omega
        have := Fc_strict hn (show (m-1) + 1 < n by omega)
        rw [e] at this; unfold y_; linarith
      exact le_of_mul_le_mul_left h ypos
    have hr' : r < n := by omega
    have hsq : s n q ≤ p q n := by
      have := (M.ir q hq n (by omega) hx).1
      rwa [sv_pos_eq (by omega : 1 ≤ q)] at this
    have hsrq : s n r < s n q := by
      have key : ∀ d, r + d + 1 < n → s n r < s n (r + d + 1) := by
        intro d
        induction d with
        | zero => intro h; exact s_strict hn h
        | succ d ih => intro h; exact lt_trans (ih (by omega)) (s_strict hn h)
      have e : r + (q - r - 1) + 1 = q := by omega
      have := key (q - r - 1) (by omega)
      rwa [e] at this
    have h1 := ic r hr hr' q hq
    rw [ite_eq_left hx] at h1
    have hr'' : x r n = true := by
      by_contra hc
      rw [ite_eq_right hc] at h1
      linarith
    rw [ite_eq_left hr''] at h1
    have h2 := ic q (by omega) hq r hr'
    rw [ite_eq_left hx, ite_eq_left hr''] at h2
    exact ⟨hr'', by linarith⟩
  -- the two trading sets
  set T := (range n).filter (fun i => x 0 i = true) with hT
  set U := (Ico 1 n).filter (fun r => x r n = true) with hU
  have hw : welfare n x = S n + (if x 0 n then 1 else 0)
      + ∑ i ∈ T, x_ n i * b n i + ∑ r ∈ U, y_ n r * (1 - s n r) := by
    rw [welfare_eq hn, hT, hU, sum_filter, sum_filter]
  have h01 : (if x 0 n then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have TleA : ∑ i ∈ T, x_ n i * b n i ≤ A n 0 := by
    unfold A
    rw [← range_eq_Ico]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro l hl _
    exact xb_nonneg hn (mem_range.mp hl)
  have UleC : ∑ r ∈ U, y_ n r * (1 - s n r) ≤ C n (n-1) := by
    unfold C
    rw [show n - 1 + 1 = n by omega]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro r hr _
    rw [mem_Ico] at hr
    exact yg_nonneg hn hr.1 hr.2
  have CleA : C n (n-1) ≤ A n 0 := by
    have h1 := AC hn (n-1) (by omega)
    have h2 : 0 ≤ A n (n-1) := by
      apply sum_nonneg
      intro l hl
      rw [mem_Ico] at hl
      exact xb_nonneg hn hl.2
    linarith
  rw [hw]
  unfold W
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, sum_empty]; linarith
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · rw [hUe, sum_empty]; linarith
  -- both sides non-empty
  set i0 := T.min' hTne with hi0
  set j0 := U.max' hUne with hj0
  have mi := T.min'_mem hTne
  have mj := U.max'_mem hUne
  rw [← hi0] at mi
  rw [← hj0] at mj
  rw [hT, mem_filter, mem_range] at mi
  rw [hU, mem_filter, mem_Ico] at mj
  obtain ⟨hin, hix⟩ := mi
  obtain ⟨⟨hj1, hjn⟩, hjx⟩ := mj
  have Teq : T = Ico i0 n := by
    ext k
    rw [mem_Ico]
    constructor
    · intro hk
      refine ⟨T.min'_le k hk, ?_⟩
      rw [hT, mem_filter, mem_range] at hk; exact hk.1
    · rintro ⟨h1, h2⟩
      rw [hT, mem_filter, mem_range]
      refine ⟨h2, ?_⟩
      rcases h1.lt_or_eq with h | h
      · exact (low i0 hin k h2 h hix).1
      · rw [← h]; exact hix
  have Ueq : U = Ico 1 (j0+1) := by
    ext k
    rw [mem_Ico]
    constructor
    · intro hk
      have := U.le_max' k hk
      rw [hU, mem_filter, mem_Ico] at hk
      exact ⟨hk.1.1, by omega⟩
    · rintro ⟨h1, h2⟩
      rw [hU, mem_filter, mem_Ico]
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rcases (Nat.lt_succ_iff.mp h2).lt_or_eq with h | h
      · exact (high k h1 j0 hjn h hjx).1
      · rw [h]; exact hjx
  have TA : ∑ i ∈ T, x_ n i * b n i = A n i0 := by rw [Teq]; rfl
  have UC : ∑ r ∈ U, y_ n r * (1 - s n r) = C n j0 := by rw [Ueq]; rfl
  set α := p 0 i0 with hα
  set β := p j0 n with hβ
  set X := G n i0 - 1 with hX
  set Y := Fc n j0 - 1 with hY
  have hαb : α ≤ b n i0 := by
    have := (M.ir 0 hn0 i0 (by omega) hix).2
    rwa [hbv i0 hin] at this
  have hsβ : s n j0 ≤ β := by
    have := (M.ir j0 hjn n (by omega) hjx).1
    rwa [sv_pos_eq hj1] at this
  have hβ1 : β ≤ 1 := by
    have := (M.ir j0 hjn n (by omega) hjx).2
    rwa [hbvn] at this
  have hXpos : 0 ≤ X := by
    rw [hX, ← X_sum hn hin]
    apply sum_nonneg
    intro l hl
    rw [mem_Ico] at hl
    exact (x_pos hn hl.2).le
  have hYpos : 0 ≤ Y := by
    rw [hY, ← Y_sum hn]
    apply sum_nonneg
    intro r hr
    rw [mem_Ico] at hr
    exact y_nonneg hn hr.1 (by omega)
  -- seller 0 reporting j0
  have sell : (if x 0 n then p 0 n else 0) + X * α ≥ β := by
    have h := M.seller 0 hn0 j0 hjn
    rw [sum_low_high, sum_low_high, hsv0] at h
    have l1 : ∑ i ∈ range n, μ n 0 i * (if x j0 i then p j0 i - 0 else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [mem_range] at hi
      rw [no_low_trade hn M hj1 hjn hi]; simp
    have l2 : ∑ i ∈ range n, μ n 0 i * (if x 0 i then p 0 i - 0 else 0) = X * α := by
      have e : ∀ i ∈ range n, μ n 0 i * (if x 0 i then p 0 i - 0 else 0)
          = if x 0 i = true then x_ n i * α else 0 := by
        intro i hi
        rw [mem_range] at hi
        by_cases hc : x 0 i = true
        · have hiT : i ∈ T := by rw [hT, mem_filter, mem_range]; exact ⟨hi, hc⟩
          have : p 0 i = α := by
            rcases (T.min'_le i hiT).lt_or_eq with h | h
            · exact (low i0 hin i hi (hi0 ▸ h) hix).2
            · rw [hα, hi0, h]
          simp [μ, x_, hi, hc, this]
        · simp [hc]
      rw [sum_congr rfl e, ← sum_filter, ← hT, Teq, ← sum_mul, X_sum hn hin]
    rw [l1, l2, ite_eq_left hjx] at h
    have m1 : μ n 0 n = 1 := by simp [μ]
    rw [m1] at h
    split_ifs at h ⊢ <;> linarith
  -- high buyer reporting low type i0
  have buy : (if x 0 n then 1 - p 0 n else 0) + Y * (1 - β) ≥ 1 - α := by
    have h := M.buyer n (by omega) i0 (by omega)
    rw [sum_seller hn, sum_seller hn, hbvn] at h
    have l1 : ∑ r ∈ Ico 1 n, μ n r n * (if x r i0 then 1 - p r i0 else 0) = 0 := by
      apply sum_eq_zero
      intro r hr
      rw [mem_Ico] at hr
      rw [no_low_trade hn M hr.1 hr.2 hin]; simp
    have l2 : ∑ r ∈ Ico 1 n, μ n r n * (if x r n then 1 - p r n else 0) = Y * (1 - β) := by
      have e : ∀ r ∈ Ico 1 n, μ n r n * (if x r n then 1 - p r n else 0)
          = if x r n = true then y_ n r * (1 - β) else 0 := by
        intro r hr
        rw [mem_Ico] at hr
        have hr0 : r ≠ 0 := by omega
        by_cases hc : x r n = true
        · have hrU : r ∈ U := by rw [hU, mem_filter, mem_Ico]; exact ⟨hr, hc⟩
          have : p r n = β := by
            rcases (U.le_max' r hrU).lt_or_eq with h | h
            · exact (high r hr.1 j0 hjn (hj0 ▸ h) hjx).2
            · rw [hβ, hj0, h]
          simp [μ, y_, hr0, hc, this]
        · simp [hc]
      rw [sum_congr rfl e, ← sum_filter, ← hU, Ueq, ← sum_mul, Y_sum hn]
    have m1 : μ n 0 n = 1 := by simp [μ]
    rw [l1, l2, m1, ite_eq_left hix] at h
    rw [← hα] at h
    split_ifs at h ⊢ <;> linarith
  -- the two identities of the instance
  have hR : b n i0 * (1 + X) = t n i0 := by
    have hb := (b_pos hn i0).ne'
    rw [hX]; simp only [G, ite_eq_left hin]; field_simp; ring
  have hUU : (1 - s n j0) * (1 + Y) = 1 - t n j0 := by
    have e1 : (1 - s n j0) ≠ 0 := by linarith [s_lt_one hn j0 hjn]
    rw [hY]; unfold Fc; field_simp; ring
  have hs1 := s_lt_one hn j0 hjn
  have k1 : Y * (1 - β) ≤ Y * (1 - s n j0) := mul_le_mul_of_nonneg_left (by linarith) hYpos
  have k2 : X * α ≤ X * b n i0 := mul_le_mul_of_nonneg_left hαb hXpos
  rw [TA, UC]
  have hji : j0 ≤ i0 := by
    by_contra hc
    have hlt := t_strict hn (not_le.mp hc)
    by_cases h0 : x 0 n = true
    · rw [ite_eq_left h0] at sell buy
      nlinarith
    · rw [ite_eq_right h0] at sell buy
      have := t_lt hn hin
      have := t_pos hn j0
      nlinarith
  have := C_mono hn hji hin
  have := AC hn i0 hin
  linarith

/-! ### Non-vacuity: the fixed price 0 is BIC -/

theorem exists_BIC (hn : 10 ≤ n) : ∃ x p, IsBIC n x p := by
  refine ⟨fun j _ => decide (j = 0), fun _ _ => 0, ?_, ?_, ?_⟩
  · intro j _ i _ h
    have hj : j = 0 := by simpa using h
    subst hj
    refine ⟨by simp [sv], ?_⟩
    unfold bv; split_ifs
    · exact (b_pos hn i).le
    · norm_num
  · intro j hj j' _
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (μ_nonneg hn hj)
    by_cases h : j = 0
    · subst h; simp [sv]
    · have hs : 0 ≤ sv n j := by
        rw [sv_pos_eq (by omega : 1 ≤ j)]
        exact le_trans (t_pos hn 0).le (s_ge hn j hj)
      simp [h]
      split_ifs <;> linarith
  · intro i _ i' _
    exact le_refl _

/-! ### `opt = W + D` and the limit -/

lemma opt_eq (hn : 10 ≤ n) : opt n = W n + D n := by
  unfold opt
  rw [double_sum hn (fun j i => max (sv n j) (bv n i))]
  have h1 : ∑ i ∈ range n, x_ n i * max (sv n 0) (bv n i) = A n 0 := by
    unfold A
    rw [← range_eq_Ico]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have : max (sv n 0) (bv n i) = b n i := by
      simp [sv, bv, hi, (b_pos hn i).le]
    rw [this]
  have h2 : max (sv n 0) (bv n n) = 1 := by simp [sv, bv]
  have h3 : ∑ r ∈ Ico 1 n, y_ n r * max (sv n r) (bv n n) = S n + D n := by
    unfold S D C
    rw [show n - 1 + 1 = n by omega, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    rw [mem_Ico] at hr
    have : max (sv n r) (bv n n) = 1 := by
      rw [sv_pos_eq hr.1]
      have : bv n n = 1 := by simp [bv]
      rw [this]
      exact max_eq_right (s_lt_one hn r hr.2).le
    rw [this]; ring
  rw [h1, h2, h3]; unfold W; ring

lemma D_eq (hn : 10 ≤ n) : D n = ∑ i ∈ range (n - 1), (t n i - t n (i + 1) / 2) := by
  have e : D n = ∑ i ∈ range (n - 1), y_ n (i+1) * (1 - s n (i+1)) := by
    unfold D C
    rw [sum_Ico_eq_sum_range]
    apply sum_congr (by rw [Nat.add_sub_cancel])
    intro k _
    rw [add_comm 1 k]
  rw [e]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h : i + 1 < n := by omega
  rw [← step hn h]; exact xb hn h

lemma W_eq (hn : 10 ≤ n) : W n = Fc n (n - 1) + τ n - b n (n - 1) := by
  have hl : n - 1 < n := by omega
  have h1 := AC hn (n-1) hl
  have h2 : A n (n-1) = τ n - b n (n-1) := by
    unfold A
    rw [sum_eq_sum_Ico_succ_bot hl, show n - 1 + 1 = n by omega, Ico_self, sum_empty, add_zero]
    have e : G n (n-1+1) = 1 := by
      rw [show n - 1 + 1 = n by omega]; simp [G]
    have hb : b n (n-1) = τ n / 2 := by simp [b]
    unfold x_
    rw [e, G_last hn, hb]; ring
  have h3 : S n + D n = Fc n (n-1) - 1 := by
    have : S n + D n = ∑ r ∈ Ico 1 n, y_ n r := by
      unfold S D C
      rw [show n - 1 + 1 = n by omega, ← sum_add_distrib]
      exact sum_congr rfl (fun r _ => by ring)
    rw [this, ← Y_sum hn (n-1), show n - 1 + 1 = n by omega]
  unfold W
  have : D n = C n (n-1) := rfl
  linarith

lemma D_nonneg (hn : 10 ≤ n) : 0 ≤ D n := C_nonneg hn (by omega)

lemma Fc_le (hn : 10 ≤ n) :
    Fc n (n - 1) ≤ Real.exp (D n / (1 - 2 * τ n)) := by
  have hτ := τ_lt hn
  have hden : 0 < 1 - 2 * τ n := by linarith
  have key : ∀ k < n, Fc n k
      ≤ Real.exp ((∑ i ∈ range k, (t n i - t n (i + 1) / 2)) / (1 - 2 * τ n)) := by
    intro k
    induction k with
    | zero => intro _; rw [Fc_zero hn]; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [Fc_succ hn hk, sum_range_succ, add_div, Real.exp_add]
      have hd := d_pos hn k
      have h2 := t_le_τ hn (show k < n by omega)
      have h3 := t_le_τ hn hk
      have h4 := t_pos hn (k+1)
      have hq : 1 - 2 * τ n ≤ 1 - t n (k + 1) - t n k + t n (k + 1) / 2 := by linarith
      have h5 : 1 + (t n k - t n (k + 1) / 2) / (1 - t n (k + 1) - t n k + t n (k + 1) / 2)
          ≤ Real.exp ((t n k - t n (k + 1) / 2) / (1 - 2 * τ n)) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        have : (t n k - t n (k + 1) / 2) / (1 - t n (k + 1) - t n k + t n (k + 1) / 2)
            ≤ (t n k - t n (k + 1) / 2) / (1 - 2 * τ n) := by
          gcongr
        linarith
      have h6 : 0 ≤ 1 + (t n k - t n (k + 1) / 2) / (1 - t n (k + 1) - t n k + t n (k + 1) / 2) := by
        have : 0 ≤ (t n k - t n (k + 1) / 2) / (1 - t n (k + 1) - t n k + t n (k + 1) / 2) :=
          div_nonneg hd.le (by linarith)
        linarith
      exact mul_le_mul h1 h5 h6 (Real.exp_pos _).le
  have := key (n-1) (by omega)
  rwa [← D_eq hn] at this

lemma D_bounds (hn : 10 ≤ n) :
    1 - 1 / (n:ℝ) ≤ D n ∧ D n ≤ 1 + 1 / (n:ℝ) := by
  have h := nR hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    have : 1 ≤ n := by omega
    push_cast [Nat.cast_sub this]; ring
  have term : ∀ i ∈ range (n-1), 1 / (n:ℝ) ≤ t n i - t n (i+1) / 2
      ∧ t n i - t n (i+1) / 2 ≤ (1 + 1 / n) / n := by
    intro i hi
    rw [mem_range] at hi
    have e : t n i - t n (i + 1) / 2 = (1 + (i:ℝ) / (n:ℝ)^2) / n := by
      unfold t; push_cast; field_simp; ring
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
    have h0 : 0 ≤ (i:ℝ) / (n:ℝ)^2 := by positivity
    have h1 : (i:ℝ) / (n:ℝ)^2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    rw [e]
    constructor
    · gcongr; linarith
    · gcongr
  rw [D_eq hn]
  constructor
  · have := sum_le_sum (fun i hi => (term i hi).1)
    rw [sum_const, card_range, nsmul_eq_mul, hc] at this
    have e : ((n:ℝ) - 1) * (1 / n) = 1 - 1 / n := by field_simp
    linarith
  · have := sum_le_sum (fun i hi => (term i hi).2)
    rw [sum_const, card_range, nsmul_eq_mul, hc] at this
    have e : ((n:ℝ) - 1) * ((1 + 1 / n) / n) ≤ 1 + 1 / n := by
      rw [mul_div_assoc', div_le_iff₀ hn0]
      have : 0 < 1 + 1 / (n:ℝ) := by positivity
      nlinarith
    linarith

lemma D_tendsto : Tendsto D atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n hn using (D_bounds hn).1
  · filter_upwards [eventually_ge_atTop 10] with n hn using (D_bounds hn).2

lemma τ_tendsto : Tendsto τ atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => 4 * (1 / (n:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (4:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with n hn using (τ_pos hn).le
  · filter_upwards [eventually_ge_atTop 10] with n hn
    have h := nR hn
    have hn0 : (0:ℝ) < n := by linarith
    have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      have : 1 ≤ n := by omega
      push_cast [Nat.cast_sub this]; ring
    have h1 : (n:ℝ) / (n:ℝ)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    unfold τ t
    rw [hc, mul_one_div]
    gcongr
    linarith

/-- different types have different values, and all low buyer values lie below all positive seller values -/
theorem values_distinct (hn : 10 ≤ n) :
    (∀ j k, j < k → k < n → sv n j < sv n k) ∧ (∀ i k, i < k → k < n + 1 → bv n i < bv n k) := by
  have smono : ∀ j d, j + d + 1 < n → s n j < s n (j + d + 1) := by
    intro j d
    induction d with
    | zero => intro h; exact s_strict hn h
    | succ d ih => intro h; exact lt_trans (ih (by omega)) (s_strict hn h)
  constructor
  · intro j k hjk hk
    rw [sv_pos_eq (by omega : 1 ≤ k)]
    by_cases hj : j = 0
    · subst hj
      simp only [sv, ite_true]
      exact lt_of_lt_of_le (t_pos hn 0) (s_ge hn k hk)
    · rw [sv_pos_eq (by omega : 1 ≤ j)]
      have e : j + (k - j - 1) + 1 = k := by omega
      have := smono j (k - j - 1) (by omega)
      rwa [e] at this
  · intro i k hik hk
    have hi : i < n := by omega
    by_cases h : k < n
    · simp only [bv, ite_eq_left hi, ite_eq_left h, b]
      apply mul_lt_mul_of_pos_left _ (by linarith [τ_pos hn])
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    · simp only [bv, ite_eq_left hi, ite_eq_right h]
      have := b_le hn i
      have := τ_lt hn
      linarith

lemma welfare_nonneg (hn : 10 ≤ n) (x : ℕ → ℕ → Bool) : 0 ≤ welfare n x := by
  apply sum_nonneg
  intro j hj
  apply sum_nonneg
  intro i _
  rw [mem_range] at hj
  apply mul_nonneg (μ_nonneg hn hj)
  split_ifs
  · unfold bv; split_ifs
    · exact (b_pos hn i).le
    · norm_num
  · unfold sv; split_ifs
    · norm_num
    · exact le_trans (t_pos hn 0).le (s_ge hn j hj)

/-- **Theorem A.** For every `ε > 0` there is a finite joint distribution (nonnegative masses,
positive optimum, distinct values) on which every deterministic BIC ex-post-IR mechanism satisfies
`(1 + 1/e - ε) * welfare ≤ opt`; such mechanisms exist. -/
theorem main (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, (∀ j < n, ∀ i < n + 1, 0 ≤ μ n j i) ∧ 0 < opt n ∧ (∃ x p, IsBIC n x p) ∧
      (∀ j k, j < k → k < n → sv n j < sv n k) ∧ (∀ i k, i < k → k < n + 1 → bv n i < bv n k) ∧
      ∀ x p, IsBIC n x p → (1 + Real.exp (-1) - ε) * welfare n x ≤ opt n := by
  have lim : Tendsto (fun n => D n - Real.exp (D n / (1 - 2 * τ n)) * (Real.exp (-1) - ε)
      - τ n * (Real.exp (-1) - ε)) atTop (𝓝 (1 - Real.exp 1 * (Real.exp (-1) - ε) - 0 * (Real.exp (-1) - ε))) := by
    have hq : Tendsto (fun n => D n / (1 - 2 * τ n)) atTop (𝓝 1) := by
      have hb : Tendsto (fun n => 1 - 2 * τ n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (τ_tendsto.const_mul (2:ℝ))
      have := D_tendsto.div hb one_ne_zero
      rw [div_one] at this
      exact this
    have he : Tendsto (fun n => Real.exp (D n / (1 - 2 * τ n))) atTop (𝓝 (Real.exp 1)) :=
      (Real.continuous_exp.tendsto 1).comp hq
    exact (D_tendsto.sub (he.mul_const _)).sub (τ_tendsto.mul_const _)
  have pos : 0 < 1 - Real.exp 1 * (Real.exp (-1) - ε) - 0 * (Real.exp (-1) - ε) := by
    have e : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; simp
    have : 0 < Real.exp 1 * ε := mul_pos (Real.exp_pos _) hε
    nlinarith
  obtain ⟨n, hlim, hn⟩ := ((lim.eventually_const_lt pos).and (eventually_ge_atTop 10)).exists
  have hn0 : 0 < n := by omega
  have hDn := D_nonneg hn
  have hWpos : 0 < W n := by
    rw [W_eq hn]
    have h1 := Fc_pos hn (show n - 1 < n by omega)
    have h2 := b_le hn (n-1)
    have h3 := τ_pos hn
    linarith
  refine ⟨n, fun j hj i _ => μ_nonneg hn hj, ?_, exists_BIC hn,
    (values_distinct hn).1, (values_distinct hn).2, ?_⟩
  · rw [opt_eq hn]; linarith
  intro x p M
  have hw := welfare_nonneg hn x
  have hle := welfare_le hn M
  have hWE : W n ≤ Real.exp (D n / (1 - 2 * τ n)) + τ n := by
    rw [W_eq hn]
    have := Fc_le hn
    have := (b_pos hn (n-1)).le
    linarith
  have key : W n * (Real.exp (-1) - ε) ≤ D n := by
    by_cases h : 0 ≤ Real.exp (-1) - ε
    · have := mul_le_mul_of_nonneg_right hWE h
      nlinarith
    · have : W n * (Real.exp (-1) - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hWpos.le (le_of_not_ge h)
      linarith
  rw [opt_eq hn]
  by_cases h : 0 ≤ 1 + Real.exp (-1) - ε
  · have := mul_le_mul_of_nonneg_left hle h
    nlinarith
  · have : (1 + Real.exp (-1) - ε) * welfare n x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hw
    linarith

end

end BicGap

#print axioms BicGap.main
