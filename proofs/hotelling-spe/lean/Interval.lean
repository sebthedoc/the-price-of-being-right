import Mathlib

/-!
Kernel-checkable interval arithmetic with forward derivatives, and a Krawczyk existence theorem.

* numbers are integer intervals at scale `2^48`;
* the only transcendental primitive is `f(s) = exp(k s) / (B - s)^n`: a polynomial approximation is
  computed (untrusted) and then verified through the residual of `(B-s) f' = (k (B-s) + n) f`;
* from it: `exp` and `∫₀ᴸ sᵐ exp(k s)/(B-s)ⁿ ds`, which are monotone in `k, L, B`;
* programs are straight-line lists of operations, so shared subterms are computed once.
-/

open Set intervalIntegral MeasureTheory

namespace IA

def S : Int := 281474976710656

lemma S_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S]
lemma S_ne : (S : ℝ) ≠ 0 := S_pos.ne'

structure Iv where
  lo : Int
  hi : Int

def Iv.Has (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * S ∧ x * S ≤ (I.hi : ℝ)

def fdiv (a b : Int) : Int := if 0 < b then Int.ediv a b else Int.ediv (-a) (-b)
def cdiv (a b : Int) : Int := -(fdiv (-a) b)

lemma fdiv_le (a : Int) {b : Int} (hb : b ≠ 0) : ((fdiv a b : Int) : ℝ) ≤ (a : ℝ) / b := by
  have pos : ∀ (a b : Int), 0 < b → ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / b := by
    intro a b hb
    have h : Int.ediv a b * b ≤ a := Int.ediv_mul_le a hb.ne'
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [le_div_iff₀ hb']
    exact_mod_cast h
  unfold fdiv
  split_ifs with h
  · exact pos a b h
  · have := pos (-a) (-b) (by omega)
    push_cast at this
    rwa [neg_div_neg_eq] at this

lemma le_cdiv (a : Int) {b : Int} (hb : b ≠ 0) : (a : ℝ) / b ≤ ((cdiv a b : Int) : ℝ) := by
  have h := fdiv_le (-a) hb
  unfold cdiv
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

def Iv.ofRat (n d : Int) : Iv := ⟨fdiv (n * S) d, cdiv (n * S) d⟩
def Iv.pt (a : Int) : Iv := ⟨a, a⟩
def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Iv.neg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩
def Iv.sub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def imin (a b : Int) : Int := if a ≤ b then a else b
def imax (a b : Int) : Int := if a ≤ b then b else a
def Iv.mul (a b : Iv) : Iv :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨fdiv (imin (imin p q) (imin r s)) S, cdiv (imax (imax p q) (imax r s)) S⟩
def Iv.inv (a : Iv) : Option Iv :=
  if 0 < a.lo ∨ a.hi < 0 then some ⟨fdiv (S * S) a.hi, cdiv (S * S) a.lo⟩ else none
def Iv.abs (a : Iv) : Iv := ⟨0, imax (-a.lo) a.hi⟩

/-- Upper bound of `|x|` for `x ∈ a`, scaled. -/
def Iv.mag (a : Iv) : Int := imax (-a.lo) a.hi

lemma imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin; split_ifs <;> omega

lemma imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax; split_ifs <;> omega

lemma Has_pt (a : Int) : (Iv.pt a).Has ((a : ℝ) / S) := by
  unfold Iv.Has Iv.pt
  rw [div_mul_cancel₀ _ S_ne]
  exact ⟨le_rfl, le_rfl⟩

lemma Has_int (m : Int) : (Iv.pt (m * S)).Has (m : ℝ) := by
  unfold Iv.Has Iv.pt; push_cast; exact ⟨le_rfl, le_rfl⟩

lemma Has_ofRat (n : Int) {d : Int} (hd : 0 < d) : (Iv.ofRat n d).Has ((n : ℝ) / d) := by
  have e : (n : ℝ) / d * S = ((n * S : Int) : ℝ) / d := by push_cast; ring
  exact ⟨e ▸ fdiv_le _ hd.ne', e ▸ le_cdiv _ hd.ne'⟩

lemma Has_add {a b : Iv} {x y : ℝ} (hx : a.Has x) (hy : b.Has y) : (a.add b).Has (x + y) := by
  unfold Iv.Has Iv.add at *
  push_cast; rw [add_mul]
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma Has_neg {a : Iv} {x : ℝ} (hx : a.Has x) : a.neg.Has (-x) := by
  unfold Iv.Has Iv.neg at *
  push_cast; rw [neg_mul]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma Has_sub {a b : Iv} {x y : ℝ} (hx : a.Has x) (hy : b.Has y) : (a.sub b).Has (x - y) := by
  unfold Iv.Has Iv.sub at *
  push_cast; rw [sub_mul]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

lemma prod_bounds {a b c d X Y : ℝ} (h1 : a ≤ X) (h2 : X ≤ b) (h3 : c ≤ Y) (h4 : Y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y ∧
    X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have key : ∀ u : ℝ, min (u * c) (u * d) ≤ u * Y ∧ u * Y ≤ max (u * c) (u * d) := by
    intro u
    rcases le_total 0 u with h | h
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left h3 h),
        le_trans (mul_le_mul_of_nonneg_left h4 h) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left h4 h),
        le_trans (mul_le_mul_of_nonpos_left h3 h) (le_max_left _ _)⟩
  rcases le_total 0 Y with h | h
  · exact ⟨le_trans (le_trans (min_le_left _ _) (key a).1) (mul_le_mul_of_nonneg_right h1 h),
      le_trans (mul_le_mul_of_nonneg_right h2 h) (le_trans (key b).2 (le_max_right _ _))⟩
  · exact ⟨le_trans (le_trans (min_le_right _ _) (key b).1) (mul_le_mul_of_nonpos_right h2 h),
      le_trans (mul_le_mul_of_nonpos_right h1 h) (le_trans (key a).2 (le_max_left _ _))⟩

lemma Has_mul {a b : Iv} {x y : ℝ} (hx : a.Has x) (hy : b.Has y) : (a.mul b).Has (x * y) := by
  have h := prod_bounds hx.1 hx.2 hy.1 hy.2
  have e : x * y * S = (x * S) * (y * S) / S := by
    have := S_ne; field_simp
  unfold Iv.Has Iv.mul
  simp only [imin_eq, imax_eq]
  constructor
  · refine le_trans (fdiv_le _ (by norm_num [S])) ?_
    rw [e]
    refine div_le_div_of_nonneg_right ?_ S_pos.le
    push_cast
    exact h.1
  · refine le_trans ?_ (le_cdiv _ (by norm_num [S]))
    rw [e]
    refine div_le_div_of_nonneg_right ?_ S_pos.le
    push_cast
    exact h.2

lemma Has_inv {a r : Iv} {x : ℝ} (h : a.inv = some r) (hx : a.Has x) : r.Has x⁻¹ ∧ x ≠ 0 := by
  unfold Iv.inv at h
  split_ifs at h with hc
  cases h
  have hS := S_pos
  have hsign : (0 < (a.lo : ℝ)) ∨ ((a.hi : ℝ) < 0) := by exact_mod_cast hc
  have hx0 : x ≠ 0 := by
    rintro rfl
    rcases hx with ⟨h1, h2⟩
    rw [zero_mul] at h1 h2
    rcases hsign with h | h <;> linarith
  refine ⟨?_, hx0⟩
  have hX : x * S ≠ 0 := mul_ne_zero hx0 S_ne
  have e : x⁻¹ * S = (S : ℝ) * S / (x * S) := by
    have := S_ne; field_simp
  have hlohi : a.lo ≤ a.hi := by exact_mod_cast le_trans hx.1 hx.2
  -- both ends and `x * S` have the same sign
  have main : (S : ℝ) * S / a.hi ≤ S * S / (x * S) ∧ (S : ℝ) * S / (x * S) ≤ S * S / a.lo
      ∧ 0 < a.hi * a.lo := by
    have hSS : (0 : ℝ) < S * S := mul_pos hS hS
    rcases hsign with hp | hn
    · have hXp : 0 < x * S := lt_of_lt_of_le hp hx.1
      have hhi : (0 : ℝ) < a.hi := lt_of_lt_of_le hXp hx.2
      refine ⟨div_le_div_of_nonneg_left hSS.le hXp hx.2,
        div_le_div_of_nonneg_left hSS.le hp hx.1, ?_⟩
      exact mul_pos (by exact_mod_cast hhi) (by exact_mod_cast hp)
    · have hXn : x * S < 0 := lt_of_le_of_lt hx.2 hn
      have hlo : (a.lo : ℝ) < 0 := lt_of_le_of_lt hx.1 hXn
      have key : ∀ u v : ℝ, u ≤ v → v < 0 → (S : ℝ) * S / v ≤ S * S / u := by
        intro u v huv hv
        have hu : u < 0 := lt_of_le_of_lt huv hv
        have := div_le_div_of_nonneg_left hSS.le (neg_pos.2 hv) (neg_le_neg huv)
        rw [div_neg, div_neg] at this
        linarith
      refine ⟨key _ _ hx.2 hn, key _ _ hx.1 hXn, ?_⟩
      exact mul_pos_of_neg_of_neg (by exact_mod_cast hn) (by exact_mod_cast hlo)
  have hsgn : (0 < a.hi ∧ 0 < a.lo) ∨ (a.hi < 0 ∧ a.lo < 0) := by
    rcases mul_pos_iff.1 main.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have flo : ((fdiv (S * S) a.hi : Int) : ℝ) ≤ (S : ℝ) * S / a.hi := by
    simpa using fdiv_le (S * S) (show a.hi ≠ 0 by omega)
  have fhi : (S : ℝ) * S / a.lo ≤ ((cdiv (S * S) a.lo : Int) : ℝ) := by
    simpa using le_cdiv (S * S) (show a.lo ≠ 0 by omega)
  unfold Iv.Has
  rw [e]
  exact ⟨le_trans flo main.1, le_trans main.2.1 fhi⟩

lemma Has_mag {a : Iv} {x : ℝ} (hx : a.Has x) : |x| ≤ (a.mag : ℝ) / S := by
  have hS := S_pos
  rw [le_div_iff₀ hS]
  have : |x| * S = |x * S| := by rw [abs_mul, abs_of_pos hS]
  rw [this, Iv.mag, imax_eq, abs_le]
  push_cast
  constructor
  · have := le_max_left (-(a.lo : ℝ)) a.hi
    linarith [hx.1]
  · exact le_trans hx.2 (le_max_right _ _)

/-! ## Polynomials with integer coefficients -/

def ev : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, s => c + s * ev cs s

def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def psmul (k : Int) (p : List Int) : List Int := p.map (k * ·)

/-- `(a + b s) p` -/
def plin (a b : Int) (p : List Int) : List Int := padd (psmul a p) (0 :: psmul b p)

def pderivAux : Int → List Int → List Int
  | _, [] => []
  | i, c :: cs => (i * c) :: pderivAux (i + 1) cs

def pderiv : List Int → List Int
  | [] => []
  | _ :: cs => pderivAux 1 cs

lemma ev_padd : ∀ (p q : List Int) (s : ℝ), ev (padd p q) s = ev p s + ev q s
  | [], q, s => by simp [padd, ev]
  | a :: p, [], s => by simp [padd, ev]
  | a :: p, b :: q, s => by
    simp only [padd, ev, ev_padd p q s]; push_cast; ring

lemma ev_psmul (k : Int) : ∀ (p : List Int) (s : ℝ), ev (psmul k p) s = k * ev p s
  | [], s => by simp [psmul, ev]
  | a :: p, s => by
    have := ev_psmul k p s
    simp only [psmul, List.map_cons, ev] at this ⊢
    rw [this]; push_cast; ring

lemma ev_plin (a b : Int) (p : List Int) (s : ℝ) : ev (plin a b p) s = (a + b * s) * ev p s := by
  unfold plin
  rw [ev_padd, ev_psmul]
  simp only [ev, ev_psmul]; push_cast; ring

lemma ev_hasDerivAux : ∀ (cs : List Int) (i : Int) (s : ℝ), ∃ d : ℝ,
    HasDerivAt (ev cs) d s ∧ ev (pderivAux i cs) s = i * ev cs s + s * d
  | [], i, s => ⟨0, by simpa [ev] using hasDerivAt_const s (0 : ℝ), by simp [pderivAux, ev]⟩
  | c :: cs, i, s => by
    obtain ⟨d, hd, h⟩ := ev_hasDerivAux cs (i + 1) s
    refine ⟨ev cs s + s * d, ?_, ?_⟩
    · have := ((hasDerivAt_id s).mul hd).const_add (c : ℝ)
      simpa [ev, Pi.mul_def] using this
    · simp only [pderivAux, ev, h]; push_cast; ring

lemma ev_hasDeriv (p : List Int) (s : ℝ) : HasDerivAt (ev p) (ev (pderiv p) s) s := by
  cases p with
  | nil => simpa [ev, pderiv] using hasDerivAt_const s (0 : ℝ)
  | cons c cs =>
    obtain ⟨d, hd, h⟩ := ev_hasDerivAux cs 1 s
    have := ((hasDerivAt_id s).mul hd).const_add (c : ℝ)
    have e : ev (pderiv (c :: cs)) s = ev cs s + s * d := by simpa [pderiv] using h
    rw [e]; simpa [ev, Pi.mul_def] using this

lemma ev_le : ∀ (p : List Int) (s L : ℝ), 0 ≤ s → s ≤ L →
    |ev p s| ≤ ev (p.map fun c => |c|) L ∧ 0 ≤ ev (p.map fun c => |c|) L
  | [], s, L, _, _ => by simp [ev]
  | c :: cs, s, L, h0, hL => by
    obtain ⟨h1, h2⟩ := ev_le cs s L h0 hL
    simp only [List.map_cons, ev, Int.cast_abs]
    refine ⟨?_, add_nonneg (abs_nonneg _) (mul_nonneg (h0.trans hL) h2)⟩
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hL h1 (abs_nonneg _) (h0.trans hL)

/-- Interval Horner evaluation. -/
def hev (L : Iv) : List Int → Iv
  | [] => Iv.pt 0
  | c :: cs => (Iv.pt (c * S)).add (L.mul (hev L cs))

lemma Has_hev {L : Iv} {x : ℝ} (hx : L.Has x) : ∀ p : List Int, (hev L p).Has (ev p x)
  | [] => by simp [hev, ev, Iv.Has, Iv.pt]
  | c :: cs => by
    simp only [hev, ev]
    exact Has_add (Has_int c) (Has_mul hx (Has_hev hx cs))

/-! ## The verified primitive `exp(k s) / (B - s)^n` -/

/-- Untrusted choice of the number of Taylor terms: until `(L/B)^N` is about `2⁻³⁶`. -/
def nT (L B : Int) : Nat → Int → Nat
  | 0, _ => 0
  | f + 1, p => if p ≤ 4096 then 0 else nT L B f (fdiv (p * L) B) + 1

/-- Untrusted Taylor coefficients (scaled by `S`). -/
def coeffs (n K B : Int) : Nat → Int → Int → Int → List Int
  | 0, _, cur, _ => [cur]
  | m + 1, d, cur, prev =>
    cur :: coeffs n K B m (d + 1)
      (fdiv (cur * (K * B + (n + d) * (S * S)) - K * prev * S) (B * (d + 1) * S)) cur

/-- `S³ ((B - s) p' - (k (B - s) + n) p)` as a polynomial. -/
def resid (n K B : Int) (C : List Int) : List Int :=
  padd (plin (B * S) (-(S * S)) (pderiv C))
    (psmul (-1) (plin (K * B + n * (S * S)) (-(K * S)) C))

def ipow (a : Iv) : Nat → Iv
  | 0 => Iv.pt S
  | n + 1 => a.mul (ipow a n)

lemma Has_ipow {a : Iv} {x : ℝ} (hx : a.Has x) : ∀ n, (ipow a n).Has (x ^ n)
  | 0 => by simp [ipow, Iv.Has, Iv.pt]
  | n + 1 => by rw [ipow, pow_succ']; exact Has_mul hx (Has_ipow hx n)

structure Exp where
  C : List Int
  δ : Int

/-- Approximation of `exp(k s)/(B-s)^n` on `[0, L]`, with a verified error bound `δ`. -/
def expand (n : Nat) (K B L : Int) : Option Exp :=
  if 0 ≤ L ∧ L < B then
    match (ipow (Iv.pt B) n).inv, (Iv.pt (B - L)).inv with
    | some f0, some g =>
      let C := coeffs n K B (nT L B 120 S + 4) 0 f0.lo 0
      let R := hev (Iv.pt L) ((resid n K B C).map fun c => |c|)
      -- `R / S³` bounds the residual
      let R1 : Iv := ⟨0, cdiv R.hi (S * S * S)⟩
      let eps0 := ((Iv.pt f0.lo).sub f0).mag
      let ML := ((Iv.pt (imax K (-K))).add ((Iv.pt ((n : Int) * S)).mul g)).mul (Iv.pt L)
      let m := (cdiv ML.hi S).toNat
      let inner := (Iv.pt eps0).add (((Iv.pt L).mul R1).mul g)
      some ⟨C, ((Iv.pt (3 ^ m * S)).mul inner).hi⟩
    | _, _ => none
  else none

noncomputable def fn (n : Nat) (k B s : ℝ) : ℝ := Real.exp (k * s) / (B - s) ^ n

lemma fn_hasDeriv (n : Nat) (k B s : ℝ) (h : B - s ≠ 0) :
    HasDerivAt (fn n k B) (fn n k B s * (k + n / (B - s))) s := by
  have h1 : HasDerivAt (fun t => Real.exp (k * t)) (Real.exp (k * s) * k) s := by
    have h0 : HasDerivAt (fun t : ℝ => k * t) k s := by simpa using (hasDerivAt_id s).const_mul k
    exact h0.exp
  have h2 : HasDerivAt (fun t => (B - t) ^ n) (n * (B - s) ^ (n - 1) * (-1)) s := by
    have := (((hasDerivAt_id s).const_sub B).pow n)
    simpa [Pi.pow_def] using this
  have h3 := h1.div h2 (pow_ne_zero n h)
  refine h3.congr_deriv ?_
  unfold fn
  cases n with
  | zero => simp
  | succ m =>
    have : (B - s) ^ m ≠ 0 := pow_ne_zero _ h
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring

lemma ev_coeffs_zero (n K B : Int) (m : Nat) (d cur prev : Int) :
    ev (coeffs n K B m d cur prev) 0 = cur := by
  cases m <;> simp [coeffs, ev]

attribute [local irreducible] coeffs nT in
lemma expand_sound {n : Nat} {K B L : Int} {e : Exp} (h : expand n K B L = some e) :
    0 ≤ (L : ℝ) / S ∧ (L : ℝ) / S < (B : ℝ) / S ∧
    ∀ s ∈ Icc (0 : ℝ) ((L : ℝ) / S),
      |ev e.C s / S - fn n ((K : ℝ) / S) ((B : ℝ) / S) s| ≤ (e.δ : ℝ) / S := by
  unfold expand at h
  split_ifs at h with hc
  split at h
  swap
  · cases h
  rename_i f0 g hf0 hg
  dsimp only at h
  simp only [Option.some.injEq] at h
  subst h
  have hS := S_pos
  set k : ℝ := (K : ℝ) / S with hk
  set b : ℝ := (B : ℝ) / S with hb
  set l : ℝ := (L : ℝ) / S with hl
  have hl0 : 0 ≤ l := div_nonneg (by exact_mod_cast hc.1) hS.le
  have hlb : l < b := div_lt_div_of_pos_right (by exact_mod_cast hc.2) hS
  refine ⟨hl0, hlb, ?_⟩
  have hbl : 0 < b - l := sub_pos.2 hlb
  have HL : (Iv.pt L).Has l := Has_pt L
  have Hf0 : f0.Has (b ^ n)⁻¹ := (Has_inv hf0 (Has_ipow (Has_pt B) n)).1
  have Hg : g.Has (b - l)⁻¹ := by
    have := (Has_inv hg (Has_pt (B - L))).1
    push_cast at this
    rwa [sub_div] at this
  set C := coeffs n K B (nT L B 120 S + 4) 0 f0.lo 0 with hC
  set Rp := hev (Iv.pt L) ((resid n K B C).map fun c => |c|) with hR
  have HRp := Has_hev HL ((resid n K B C).map fun c => |c|)
  rw [← hR] at HRp
  set R : ℝ := ((cdiv Rp.hi (S * S * S) : Int) : ℝ) / S with hRdef
  set E := ev ((resid n K B C).map fun c => |c|) l with hE
  have hE0 : 0 ≤ E := (ev_le _ 0 l le_rfl hl0).2
  have hER : E / S ^ 3 ≤ R := by
    have h1 : E ≤ (Rp.hi : ℝ) / S := (le_div_iff₀ hS).2 HRp.2
    have h2 := le_cdiv Rp.hi (show (S * S * S : Int) ≠ 0 by norm_num [S])
    have h3 : E / S ^ 3 ≤ (Rp.hi : ℝ) / ((S * S * S : Int) : ℝ) / S := by
      have e : (Rp.hi : ℝ) / ((S * S * S : Int) : ℝ) / S = (Rp.hi : ℝ) / S / S ^ 3 := by
        push_cast; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    exact le_trans h3 (div_le_div_of_nonneg_right h2 hS.le)
  have hR0 : 0 ≤ R := le_trans (div_nonneg hE0 (by positivity)) hER
  have HR1 : (⟨0, cdiv Rp.hi (S * S * S)⟩ : Iv).Has R := by
    constructor
    · simpa using mul_nonneg hR0 hS.le
    · exact le_of_eq (div_mul_cancel₀ _ S_ne)
  set ep : ℝ := (((Iv.pt f0.lo).sub f0).mag : ℝ) / S with hep
  have hf00 : |(f0.lo : ℝ) / S - (b ^ n)⁻¹| ≤ ep :=
    Has_mag (Has_sub (Has_pt f0.lo) Hf0)
  set inner := (Iv.pt ((Iv.pt f0.lo).sub f0).mag).add
    (((Iv.pt L).mul ⟨0, cdiv Rp.hi (S * S * S)⟩).mul g) with hinner
  have Hinner : inner.Has (ep + l * R * (b - l)⁻¹) :=
    Has_add (Has_pt _) (Has_mul (Has_mul HL HR1) Hg)
  have hMpt : (Iv.pt (imax K (-K))).Has |k| := by
    have e : |k| = ((imax K (-K) : Int) : ℝ) / S := by
      rw [imax_eq, hk, abs_div, abs_of_pos hS]; push_cast; rfl
    rw [e]; exact Has_pt _
  set ML := ((Iv.pt (imax K (-K))).add ((Iv.pt ((n : Int) * S)).mul g)).mul (Iv.pt L) with hML
  set M : ℝ := |k| + n * (b - l)⁻¹ with hM
  have HML : ML.Has (M * l) := by
    have Hn : (Iv.pt ((n : Int) * S)).Has (n : ℝ) := by simpa using Has_int (n : Int)
    exact Has_mul (Has_add hMpt (Has_mul Hn Hg)) HL
  set m := (cdiv ML.hi S).toNat with hm
  have hMm : M * l ≤ m := by
    have h1 : M * l ≤ (ML.hi : ℝ) / S := (le_div_iff₀ hS).2 HML.2
    have h2 := le_cdiv ML.hi (show (S : Int) ≠ 0 by norm_num [S])
    have h3 : ((cdiv ML.hi S : Int) : ℝ) ≤ (m : ℝ) := by
      rw [hm]; exact_mod_cast Int.self_le_toNat _
    linarith
  have hM0 : 0 ≤ M := add_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hbl.le))
  have Htot : (((Iv.pt (3 ^ m * S)).mul inner)).Has ((3 : ℝ) ^ m * (ep + l * R * (b - l)⁻¹)) := by
    refine Has_mul ?_ Hinner
    have := Has_int ((3 : Int) ^ m)
    simpa using this
  intro s hs
  refine le_trans ?_ ((le_div_iff₀ hS).2 Htot.2)
  -- Gronwall
  set err : ℝ → ℝ := fun t => ev C t / S - fn n k b t with herr
  have hbs : ∀ t ∈ Icc (0 : ℝ) l, b - l ≤ b - t ∧ 0 < b - t := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hder : ∀ t ∈ Icc (0 : ℝ) l, HasDerivAt err
      (ev (pderiv C) t / S - fn n k b t * (k + n / (b - t))) t := by
    intro t ht
    exact ((ev_hasDeriv C t).div_const _).sub (fn_hasDeriv n k b t (hbs t ht).2.ne')
  have hres : ∀ t : ℝ, ev (resid n K B C) t / S ^ 3
      = ((b - t) * ev (pderiv C) t - (k * (b - t) + n) * ev C t) / S := by
    intro t
    unfold resid
    rw [ev_padd, ev_psmul, ev_plin, ev_plin, hk, hb]
    push_cast
    have := S_ne
    field_simp
    ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) l,
      ‖ev (pderiv C) t / S - fn n k b t * (k + n / (b - t))‖ ≤ M * ‖err t‖ + R * (b - l)⁻¹ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) l := ⟨ht.1, ht.2.le⟩
    obtain ⟨h1, h2⟩ := hbs t ht'
    have hne := h2.ne'
    have e : ev (pderiv C) t / S - fn n k b t * (k + n / (b - t))
        = (k + n / (b - t)) * err t + ev (resid n K B C) t / S ^ 3 / (b - t) := by
      rw [hres, herr]
      have := S_ne
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) h2.le), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hbl h1) (Nat.cast_nonneg _)
    · have h3 : |ev (resid n K B C) t| ≤ E := (ev_le _ t l ht.1 ht.2.le).1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, abs_div,
        abs_of_pos (show (0 : ℝ) < S ^ 3 by positivity), div_eq_mul_inv]
      refine mul_le_mul ?_ (inv_anti₀ hbl h1) (inv_nonneg.2 h2.le) hR0
      exact le_trans (div_le_div_of_nonneg_right h3 (by positivity)) hER
  have h0 : ‖err 0‖ ≤ ep := by
    have e : err 0 = (f0.lo : ℝ) / S - (b ^ n)⁻¹ := by
      have : ev C 0 = f0.lo := by
        rw [hC, ev_coeffs_zero]
      simp [herr, this, fn]
    rw [e, Real.norm_eq_abs]; exact hf00
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := err)
    (f' := fun t => ev (pderiv C) t / S - fn n k b t * (k + n / (b - t)))
    (δ := ep) (K := M) (ε := R * (b - l)⁻¹) (a := 0) (b := l)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0 hbound s hs
  rw [sub_zero, Real.norm_eq_abs] at hg
  refine le_trans hg ?_
  have hep0 : 0 ≤ ep := le_trans (norm_nonneg _) h0
  have heps : 0 ≤ R * (b - l)⁻¹ := mul_nonneg hR0 (inv_nonneg.2 hbl.le)
  have hexp : Real.exp (M * s) ≤ 3 ^ m := by
    have h1 : M * s ≤ m := le_trans (mul_le_mul_of_nonneg_left hs.2 hM0) hMm
    refine le_trans (Real.exp_le_exp.2 h1) ?_
    have e : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hgb : gronwallBound ep M (R * (b - l)⁻¹) s ≤ Real.exp (M * s) * (ep + R * (b - l)⁻¹ * s) := by
    unfold gronwallBound
    split_ifs with hM00
    · rw [hM00, zero_mul, Real.exp_zero, one_mul]
    · have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM00)
      have h1 : Real.exp (M * s) - 1 ≤ M * s * Real.exp (M * s) := by
        have h2 := Real.add_one_le_exp (-(M * s))
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (M * s)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
        linarith
      have h4 : R * (b - l)⁻¹ / M * (Real.exp (M * s) - 1)
          ≤ R * (b - l)⁻¹ / M * (M * s * Real.exp (M * s)) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg heps hM0)
      have e : R * (b - l)⁻¹ / M * (M * s * Real.exp (M * s))
          = R * (b - l)⁻¹ * s * Real.exp (M * s) := by field_simp
      nlinarith
  refine le_trans hgb ?_
  refine mul_le_mul hexp ?_ (add_nonneg hep0 (mul_nonneg heps hs.1)) (by positivity)
  have := mul_le_mul_of_nonneg_left hs.2 heps
  nlinarith

/-! ## `exp` and the integrals -/

/-- `exp (u / S)` at a point. -/
def expPt (U : Int) : Option Iv :=
  let K := if 0 ≤ U then S else -S
  let L := if 0 ≤ U then U else -U
  (expand 0 K (L + S) L).map fun e => (hev (Iv.pt L) e.C).add ⟨-e.δ, e.δ⟩
-- (`hev` evaluates `Σ Cᵢ xⁱ` with `Cᵢ` scaled by `S`, hence the division below)

lemma Has_div_S {I : Iv} {x : ℝ} (h : I.Has x) :
    (⟨fdiv I.lo S, cdiv I.hi S⟩ : Iv).Has (x / S) := by
  have hS : (S : Int) ≠ 0 := by norm_num [S]
  have e : x / S * S = x * S / S := by field_simp
  constructor
  · show ((fdiv I.lo S : Int) : ℝ) ≤ x / S * S
    rw [e]
    exact le_trans (fdiv_le _ hS) (div_le_div_of_nonneg_right h.1 S_pos.le)
  · show x / S * S ≤ ((cdiv I.hi S : Int) : ℝ)
    rw [e]
    exact le_trans (div_le_div_of_nonneg_right h.2 S_pos.le) (le_cdiv _ hS)

def sdiv (I : Iv) : Iv := ⟨fdiv I.lo S, cdiv I.hi S⟩

/-- Enclosure of `p(x)/S ± δ/S`. -/
def polyAt (e : Exp) (L : Int) : Iv := (sdiv (hev (Iv.pt L) e.C)).add ⟨-e.δ, e.δ⟩

lemma Has_polyAt {n : Nat} {K B L : Int} {e : Exp} (h : expand n K B L = some e) :
    (polyAt e L).Has (fn n ((K : ℝ) / S) ((B : ℝ) / S) ((L : ℝ) / S)) := by
  obtain ⟨h0, _, hs⟩ := expand_sound h
  have hb := hs _ ⟨h0, le_rfl⟩
  have HP : (sdiv (hev (Iv.pt L) e.C)).Has (ev e.C ((L : ℝ) / S) / S) :=
    Has_div_S (Has_hev (Has_pt L) e.C)
  set p := ev e.C ((L : ℝ) / S) / S
  set f := fn n ((K : ℝ) / S) ((B : ℝ) / S) ((L : ℝ) / S)
  have Hd : (⟨-e.δ, e.δ⟩ : Iv).Has (f - p) := by
    have h1 := (abs_le.1 (show |p - f| ≤ (e.δ : ℝ) / S from hb))
    have hS := S_pos
    have e1 : (e.δ : ℝ) / S * S = e.δ := div_mul_cancel₀ _ S_ne
    constructor
    · show ((-e.δ : Int) : ℝ) ≤ (f - p) * S
      have := mul_le_mul_of_nonneg_right (show -((e.δ : ℝ) / S) ≤ f - p by linarith [h1.2]) hS.le
      rw [neg_mul, e1] at this
      simpa using this
    · show (f - p) * S ≤ (e.δ : ℝ)
      have := mul_le_mul_of_nonneg_right (show f - p ≤ (e.δ : ℝ) / S by linarith [h1.1]) hS.le
      rwa [e1] at this
  have := Has_add HP Hd
  rwa [add_sub_cancel] at this

def expAt (U : Int) : Option Iv :=
  let K := if 0 ≤ U then S else -S
  let L := if 0 ≤ U then U else -U
  (expand 0 K (L + S) L).map fun e => polyAt e L

lemma Has_expAt {U : Int} {r : Iv} (h : expAt U = some r) : r.Has (Real.exp ((U : ℝ) / S)) := by
  unfold expAt at h
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have := Has_polyAt he
  have e1 : fn 0 ((↑(if 0 ≤ U then S else -S) : ℝ) / S)
      ((↑((if 0 ≤ U then U else -U) + S) : ℝ) / S) ((↑(if 0 ≤ U then U else -U) : ℝ) / S)
      = Real.exp ((U : ℝ) / S) := by
    unfold fn
    rw [pow_zero, div_one]
    congr 1
    have := S_ne
    split_ifs <;> push_cast <;> field_simp
  rwa [e1] at this

def iexp (u : Iv) : Option Iv :=
  match expAt u.lo, expAt u.hi with
  | some a, some b => some ⟨a.lo, b.hi⟩
  | _, _ => none

lemma Has_iexp {u r : Iv} {x : ℝ} (h : iexp u = some r) (hx : u.Has x) : r.Has (Real.exp x) := by
  unfold iexp at h
  split at h
  swap
  · cases h
  rename_i a b ha hb
  cases h
  have hS := S_pos
  have h1 : (u.lo : ℝ) / S ≤ x := (div_le_iff₀ hS).2 hx.1
  have h2 : x ≤ (u.hi : ℝ) / S := (le_div_iff₀ hS).2 hx.2
  exact ⟨le_trans (Has_expAt ha).1 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1) hS.le),
    le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2) hS.le) (Has_expAt hb).2⟩

/-- `∫₀ᴸ sᵐ exp(k s) / (B - s)ⁿ ds`. -/
noncomputable def J (m n : Nat) (k L B : ℝ) : ℝ := ∫ s in (0 : ℝ)..L, s ^ m * fn n k B s

/-- `Σ Cᵢ Lⁱ / (i + j)` -/
def hint (L : Iv) : List Int → Int → Iv
  | [], _ => Iv.pt 0
  | c :: cs, j => (Iv.ofRat c j).add (L.mul (hint L cs (j + 1)))

noncomputable def evi : List Int → Nat → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, j, x => (c : ℝ) / j + x * evi cs (j + 1) x

lemma Has_hint {L : Iv} {x : ℝ} (hx : L.Has x) : ∀ (p : List Int) (j : Nat), 0 < j →
    (hint L p (j : Int)).Has (evi p j x)
  | [], _, _ => by simp [hint, evi, Iv.Has, Iv.pt]
  | c :: cs, j, hj => by
    simp only [hint, evi]
    refine Has_add ?_ (Has_mul hx ?_)
    · have := Has_ofRat c (d := (j : Int)) (by exact_mod_cast hj)
      simpa using this
    · have := Has_hint hx cs (j + 1) (by omega)
      simpa using this

lemma integral_evi : ∀ (p : List Int) (m : Nat) (l : ℝ),
    ∫ s in (0 : ℝ)..l, s ^ m * ev p s = l ^ (m + 1) * evi p (m + 1) l
  | [], m, l => by simp [ev, evi]
  | c :: cs, m, l => by
    have hcont : Continuous (ev cs) :=
      continuous_iff_continuousAt.2 fun s => (ev_hasDeriv cs s).continuousAt
    have e : (fun s => s ^ m * ev (c :: cs) s)
        = fun s => (c : ℝ) * s ^ m + s ^ (m + 1) * ev cs s := by
      funext s; simp only [ev]; ring
    rw [e, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, integral_pow,
      integral_evi cs (m + 1) l]
    simp only [evi, zero_pow (Nat.succ_ne_zero m), sub_zero]
    push_cast
    ring

/-- The integral at a point. -/
def jPt (m n : Nat) (K L B : Int) : Option Iv :=
  (expand n K B L).map fun e =>
    (ipow (Iv.pt L) (m + 1)).mul
      ((sdiv (hint (Iv.pt L) e.C ((m + 1 : Nat) : Int))).add ⟨-e.δ, e.δ⟩)

lemma fn_continuousOn (n : Nat) (k B l : ℝ) (h : l < B) : ContinuousOn (fn n k B) (Icc 0 l) := by
  intro s hs
  exact (fn_hasDeriv n k B s (by linarith [hs.2])).continuousAt.continuousWithinAt

lemma Has_of_abs {d : Int} {x : ℝ} (h : |x| ≤ (d : ℝ) / S) : (⟨-d, d⟩ : Iv).Has x := by
  have hS := S_pos
  have h1 := abs_le.1 h
  have e1 : (d : ℝ) / S * S = d := div_mul_cancel₀ _ S_ne
  constructor
  · show ((-d : Int) : ℝ) ≤ x * S
    have := mul_le_mul_of_nonneg_right h1.1 hS.le
    rw [neg_mul, e1] at this
    simpa using this
  · show x * S ≤ (d : ℝ)
    have := mul_le_mul_of_nonneg_right h1.2 hS.le
    rwa [e1] at this

lemma Has_jPt {m n : Nat} {K L B : Int} {r : Iv} (h : jPt m n K L B = some r) :
    r.Has (J m n ((K : ℝ) / S) ((L : ℝ) / S) ((B : ℝ) / S)) ∧ 0 ≤ (L : ℝ) / S ∧
      (L : ℝ) / S < (B : ℝ) / S := by
  unfold jPt at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨h0, hlb, hs⟩ := expand_sound he
  refine ⟨?_, h0, hlb⟩
  set k : ℝ := (K : ℝ) / S
  set b : ℝ := (B : ℝ) / S
  set l : ℝ := (L : ℝ) / S with hl
  have hS := S_pos
  set d : ℝ := (e.δ : ℝ) / S with hd
  have hcont : Continuous (ev e.C) :=
    continuous_iff_continuousAt.2 fun s => (ev_hasDeriv e.C s).continuousAt
  have i1 : IntervalIntegrable (fun s => s ^ m * (ev e.C s / S)) volume 0 l := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun s => s ^ m * fn n k b s) volume 0 l := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0]
    exact (continuous_pow m).continuousOn.mul (fn_continuousOn n k b l hlb)
  set P := ∫ s in (0 : ℝ)..l, s ^ m * (ev e.C s / S) with hP
  have hPval : P = l ^ (m + 1) * (evi e.C (m + 1) l / S) := by
    have e1 : (fun s => s ^ m * (ev e.C s / S)) = fun s => (s ^ m * ev e.C s) / S := by
      funext s; ring
    rw [hP, e1, intervalIntegral.integral_div, integral_evi]; ring
  have hl1 : 0 ≤ l ^ (m + 1) := pow_nonneg h0 _
  have herr : |J m n k l b - P| ≤ l ^ (m + 1) * d := by
    unfold J
    rw [hP, ← intervalIntegral.integral_sub i2 i1]
    have hb : ∀ s ∈ uIoc 0 l, ‖s ^ m * fn n k b s - s ^ m * (ev e.C s / S)‖ ≤ l ^ m * d := by
      intro s hs'
      rw [uIoc_of_le h0] at hs'
      have hs'' : s ∈ Icc (0 : ℝ) l := ⟨hs'.1.le, hs'.2⟩
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (pow_nonneg hs''.1 _), Real.norm_eq_abs,
        abs_sub_comm]
      exact mul_le_mul (pow_le_pow_left₀ hs''.1 hs''.2 _) (hs s hs'') (abs_nonneg _)
        (pow_nonneg h0 _)
    have := norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg h0, Real.norm_eq_abs] at this
    refine le_trans this (le_of_eq ?_)
    rw [pow_succ]; ring
  -- write `J = l^(m+1) * (value + correction)`
  have key : ∃ c : ℝ, J m n k l b = l ^ (m + 1) * (evi e.C (m + 1) l / S + c) ∧ |c| ≤ d := by
    by_cases hz : l ^ (m + 1) = 0
    · refine ⟨0, ?_, ?_⟩
      · rw [hz, zero_mul]
        have : l = 0 := pow_eq_zero_iff (Nat.succ_ne_zero m) |>.1 hz
        rw [this]; simp [J]
      · rw [abs_zero]
        exact le_trans (abs_nonneg _) (hs 0 ⟨le_rfl, h0⟩)
    · have hpos : 0 < l ^ (m + 1) := lt_of_le_of_ne hl1 (Ne.symm hz)
      refine ⟨(J m n k l b - P) / l ^ (m + 1), ?_, ?_⟩
      · rw [mul_add, mul_div_cancel₀ _ hz, ← hPval]; ring
      · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, mul_comm]
        exact herr
  obtain ⟨c, hc, hcd⟩ := key
  rw [hc]
  refine Has_mul (Has_ipow (Has_pt L) (m + 1)) (Has_add ?_ (Has_of_abs hcd))
  exact Has_div_S (Has_hint (Has_pt L) e.C (m + 1) (Nat.succ_pos m))

lemma J_mono (m n : Nat) {k₁ k₂ l₁ l₂ b₁ b₂ : ℝ} (hk : k₁ ≤ k₂) (hl0 : 0 ≤ l₁) (hl : l₁ ≤ l₂)
    (hb : b₂ ≤ b₁) (h : l₂ < b₂) : J m n k₁ l₁ b₁ ≤ J m n k₂ l₂ b₂ := by
  unfold J
  have h02 : 0 ≤ l₂ := hl0.trans hl
  have cont : ∀ (k b l : ℝ), l < b → 0 ≤ l →
      IntervalIntegrable (fun s => s ^ m * fn n k b s) volume 0 l := by
    intro k b l h h0
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h0]
    exact (continuous_pow m).continuousOn.mul (fn_continuousOn n k b l h)
  have nonneg : ∀ s ∈ Icc (0 : ℝ) l₂, 0 ≤ s ^ m * fn n k₂ b₂ s := by
    intro s hs
    have : 0 < b₂ - s := by linarith [hs.2]
    exact mul_nonneg (pow_nonneg hs.1 _) (div_nonneg (Real.exp_pos _).le (pow_nonneg this.le _))
  refine le_trans (integral_mono_on hl0 (cont k₁ b₁ l₁ (by linarith) hl0)
    (cont k₂ b₂ l₁ (by linarith) hl0) ?_) ?_
  · intro s hs
    have h1 : 0 < b₂ - s := by linarith [hs.2]
    have h2 : b₂ - s ≤ b₁ - s := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1 _)
    unfold fn
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk hs.1))
      (pow_pos h1 _) (pow_le_pow_left₀ h1.le h2 _)
  · refine integral_mono_interval le_rfl hl0 hl ?_ (cont k₂ b₂ l₂ h h02)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    exact nonneg s ⟨hs.1.le, hs.2⟩

/-- Interval version of `J`, using monotonicity in `k, L, B`. -/
def iJ (m n : Nat) (k L B : Iv) : Option Iv :=
  if 0 ≤ L.lo ∧ L.hi < B.lo then
    match jPt m n k.lo L.lo B.hi, jPt m n k.hi L.hi B.lo with
    | some a, some b => some ⟨a.lo, b.hi⟩
    | _, _ => none
  else none

lemma Has_iJ {m n : Nat} {k L B r : Iv} {x y z : ℝ} (h : iJ m n k L B = some r)
    (hk : k.Has x) (hL : L.Has y) (hB : B.Has z) :
    r.Has (J m n x y z) ∧ 0 ≤ y ∧ y < z := by
  unfold iJ at h
  split_ifs at h with hc
  split at h
  swap
  · cases h
  rename_i a b ha hb
  cases h
  have hS := S_pos
  have lo : ∀ {I : Iv} {t : ℝ}, I.Has t → (I.lo : ℝ) / S ≤ t ∧ t ≤ (I.hi : ℝ) / S :=
    fun h => ⟨(div_le_iff₀ hS).2 h.1, (le_div_iff₀ hS).2 h.2⟩
  have hl0 : (0 : ℝ) ≤ (L.lo : ℝ) / S := div_nonneg (by exact_mod_cast hc.1) hS.le
  have hlt : (L.hi : ℝ) / S < (B.lo : ℝ) / S :=
    div_lt_div_of_pos_right (by exact_mod_cast hc.2) hS
  have hy0 : 0 ≤ y := le_trans hl0 (lo hL).1
  have hyz : y < z := lt_of_le_of_lt (lo hL).2 (lt_of_lt_of_le hlt (lo hB).1)
  refine ⟨⟨?_, ?_⟩, hy0, hyz⟩
  · refine le_trans (Has_jPt ha).1.1 (mul_le_mul_of_nonneg_right ?_ hS.le)
    exact J_mono m n (lo hk).1 hl0 (lo hL).1 (lo hB).2 hyz
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hS.le) (Has_jPt hb).1.2
    exact J_mono m n (lo hk).2 hy0 (lo hL).2 (lo hB).1 hlt

/-! ## Derivative of `J 0 2` in `(k, L, B)` -/

/-- The integrand after `s = L u`. -/
noncomputable def h (p : ℝ × ℝ × ℝ) (u : ℝ) : ℝ :=
  p.2.1 * Real.exp (p.1 * (p.2.1 * u)) / (p.2.2 - p.2.1 * u) ^ 2

noncomputable def h' (p : ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  let E := Real.exp (p.1 * (p.2.1 * u))
  let D := p.2.2 - p.2.1 * u
  (p.2.1 * E * (p.2.1 * u) / D ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  + (E / D ^ 2 + p.2.1 * E * (p.1 * u) / D ^ 2 + 2 * p.2.1 * E * u / D ^ 3) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  + (-2 * p.2.1 * E / D ^ 3) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

lemma h_hasFDeriv (p : ℝ × ℝ × ℝ) (u : ℝ) (hD : p.2.2 - p.2.1 * u ≠ 0) :
    HasFDerivAt (fun q => h q u) (h' p u) p := by
  have hk : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hL : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have hB : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have hLu := hL.mul_const u
  have hE := (hk.mul hLu).exp
  have hN := hL.mul hE
  have hD' := (hB.sub hLu).pow 2
  have hI := (hasDerivAt_inv (pow_ne_zero 2 hD)).comp_hasFDerivAt p hD'
  have hall := hN.mul hI
  have e : (fun q => h q u) = fun q : ℝ × ℝ × ℝ =>
      q.2.1 * Real.exp (q.1 * (q.2.1 * u)) * ((q.2.2 - q.2.1 * u) ^ 2)⁻¹ := by
    funext q; rw [h, div_eq_mul_inv]
  rw [e]
  refine hall.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨a, b, c⟩ := v
  simp only [h', Function.comp_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma J_eq_h (k l b : ℝ) : J 0 2 k l b = ∫ u in (0 : ℝ)..1, h (k, l, b) u := by
  have e : (fun u => h (k, l, b) u) = fun u => l * fn 2 k b (l * u) := by
    funext u; simp only [h, fn]; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left]
  simp [J]

/-- The derivative of `J 0 2` as a linear form. -/
noncomputable def Jd (k l b : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  J 1 2 k l b • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  + (Real.exp (k * l) / (b - l) ^ 2) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  + (-2 * J 0 3 k l b) •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

lemma J_hasFDeriv (k l b : ℝ) (h0 : 0 ≤ l) (hlb : l < b) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => J 0 2 p.1 p.2.1 p.2.2) (Jd k l b) (k, l, b) := by
  set p0 : ℝ × ℝ × ℝ := (k, l, b) with hp0
  -- a neighbourhood on which the denominator stays away from 0
  set ρ := (b - l) / 4 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hD : ∀ p ∈ Metric.closedBall p0 ρ, ∀ u ∈ Icc (0 : ℝ) 1, 0 < p.2.2 - p.2.1 * u := by
    intro p hp u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have h1 : |p.2.1 - l| ≤ ρ := by
      have := le_trans (norm_fst_le (p - p0).2) (le_trans (norm_snd_le (p - p0)) hp)
      simpa [hp0] using this
    have h2 : |p.2.2 - b| ≤ ρ := by
      have := le_trans (norm_snd_le (p - p0).2) (le_trans (norm_snd_le (p - p0)) hp)
      simpa [hp0] using this
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    have h5 : p.2.1 * u ≤ l + ρ := by
      rcases le_total 0 p.2.1 with hs | hs
      · have := mul_le_mul_of_nonneg_left hu.2 hs
        linarith [h3.2]
      · have := mul_nonpos_of_nonpos_of_nonneg hs hu.1
        linarith
    rw [hρ] at h5 h4
    linarith [h4.1]
  have hcont : ∀ p ∈ Metric.closedBall p0 ρ, ContinuousOn (h p) (Icc 0 1) := by
    intro p hp
    show ContinuousOn (fun u => p.2.1 * Real.exp (p.1 * (p.2.1 * u)) / (p.2.2 - p.2.1 * u) ^ 2) (Icc 0 1)
    have c1 : Continuous fun u : ℝ => p.2.1 * u := continuous_const.mul continuous_id
    have cN : Continuous fun u : ℝ => p.2.1 * Real.exp (p.1 * (p.2.1 * u)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul c1))
    have cD : Continuous fun u : ℝ => (p.2.2 - p.2.1 * u) ^ 2 := (continuous_const.sub c1).pow 2
    exact cN.continuousOn.div cD.continuousOn fun u hu => pow_ne_zero _ (hD p hp u hu).ne'
  have hcont' : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ℝ => h' w.1 w.2)
      (Metric.closedBall p0 ρ ×ˢ Icc 0 1) := by
    have hne : ∀ w ∈ Metric.closedBall p0 ρ ×ˢ Icc (0 : ℝ) 1, w.1.2.2 - w.1.2.1 * w.2 ≠ 0 :=
      fun w hw => (hD w.1 hw.1 w.2 hw.2).ne'
    have ck : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.1 := continuous_fst.comp continuous_fst
    have cl : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have cb : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => w.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    have cu : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => w.2 := continuous_snd
    have cE : Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => Real.exp (w.1.1 * (w.1.2.1 * w.2)) :=
      Real.continuous_exp.comp (ck.mul (cl.mul cu))
    have cD : ∀ n : ℕ, Continuous fun w : (ℝ × ℝ × ℝ) × ℝ => (w.1.2.2 - w.1.2.1 * w.2) ^ n :=
      fun n => (cb.sub (cl.mul cu)).pow n
    have dv : ∀ (N : (ℝ × ℝ × ℝ) × ℝ → ℝ), Continuous N → ∀ n : ℕ,
        ContinuousOn (fun w => N w / (w.1.2.2 - w.1.2.1 * w.2) ^ n)
          (Metric.closedBall p0 ρ ×ˢ Icc 0 1) :=
      fun N hN n => hN.continuousOn.div (cD n).continuousOn fun w hw => pow_ne_zero _ (hne w hw)
    have h1 := dv _ ((cl.mul cE).mul (cl.mul cu)) 2
    have h2 := ((dv _ cE 2).add (dv _ ((cl.mul cE).mul (ck.mul cu)) 2)).add
      (dv _ (((continuous_const (y := (2:ℝ))).mul cl |>.mul cE).mul cu) 3)
    have h3 := dv _ (((continuous_const (y := (-2:ℝ))).mul cl).mul cE) 3
    exact ((h1.smul continuousOn_const).add (h2.smul continuousOn_const)).add
      (h3.smul continuousOn_const)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p0 ρ).prod isCompact_Icc).exists_bound_of_continuousOn hcont'
  have hp0mem : p0 ∈ Metric.closedBall p0 ρ := Metric.mem_closedBall_self hρ0.le
  have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hslice : ContinuousOn (h' p0) (Icc 0 1) := by
    have := hcont'.comp (show ContinuousOn (fun u : ℝ => (p0, u)) (Icc 0 1) by fun_prop)
      (fun u hu => ⟨hp0mem, hu⟩)
    exact this
  have key : HasFDerivAt (fun p => ∫ u in (0 : ℝ)..1, h p u) (∫ u in (0 : ℝ)..1, h' p0 u) p0 := by
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.closedBall p0 ρ) (bound := fun _ => M) (F' := h')
      (Metric.closedBall_mem_nhds p0 hρ0) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_)
    · filter_upwards [Metric.closedBall_mem_nhds p0 hρ0] with p hp
      exact ((hcont p hp).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · exact ((hcont p0 hp0mem).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    · exact (hslice.mono hsub).aestronglyMeasurable measurableSet_uIoc
    · exact Filter.Eventually.of_forall fun u hu p hp => hM (p, u) ⟨hp, hsub hu⟩
    · refine Filter.Eventually.of_forall fun u hu p hp => ?_
      exact h_hasFDeriv p u (hD p hp u (hsub hu)).ne'
  have e : (fun p : ℝ × ℝ × ℝ => J 0 2 p.1 p.2.1 p.2.2) = fun p => ∫ u in (0 : ℝ)..1, h p u := by
    funext p; exact J_eq_h _ _ _
  rw [e]
  refine key.congr_fderiv ?_
  -- identify the integral of the derivative
  have hi : IntervalIntegrable (h' p0) volume 0 1 :=
    (hslice.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hi]
  have hDu : ∀ u ∈ uIcc (0 : ℝ) 1, b - l * u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact (hD p0 hp0mem u hu).ne'
  set A : ℝ → ℝ := fun u => l * (l * u * Real.exp (k * (l * u)) / (b - l * u) ^ 2) with hA
  set Bf : ℝ → ℝ := fun u => Real.exp (k * (l * u)) / (b - l * u) ^ 2
    + l * Real.exp (k * (l * u)) * (k * u) / (b - l * u) ^ 2
    + 2 * l * Real.exp (k * (l * u)) * u / (b - l * u) ^ 3 with hBf
  set Cf : ℝ → ℝ := fun u => l * (Real.exp (k * (l * u)) / (b - l * u) ^ 3) with hCf
  have ev1 : ∀ u, h' p0 u v = A u * v.1 + Bf u * v.2.1 + (-2 * Cf u) * v.2.2 := by
    intro u
    obtain ⟨x, y, z⟩ := v
    simp only [h', hp0, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, hA, hBf, hCf]
    ring
  have c0 : Continuous fun u : ℝ => l * u := continuous_const.mul continuous_id
  have cE : Continuous fun u : ℝ => Real.exp (k * (l * u)) :=
    Real.continuous_exp.comp (continuous_const.mul c0)
  have cD : ∀ n : ℕ, Continuous fun u : ℝ => (b - l * u) ^ n := fun n => (continuous_const.sub c0).pow n
  have dv : ∀ (N : ℝ → ℝ), Continuous N → ∀ n : ℕ,
      ContinuousOn (fun u => N u / (b - l * u) ^ n) (uIcc 0 1) :=
    fun N hN n => hN.continuousOn.div (cD n).continuousOn fun u hu => pow_ne_zero _ (hDu u hu)
  have cA : IntervalIntegrable A volume 0 1 :=
    (continuousOn_const.mul (dv _ (c0.mul cE) 2)).intervalIntegrable
  have cB : IntervalIntegrable Bf volume 0 1 := by
    have h1 := dv _ cE 2
    have h2 := dv _ (((continuous_const (y := l)).mul cE).mul
      ((continuous_const (y := k)).mul continuous_id)) 2
    have h3 := dv _ ((((continuous_const (y := (2:ℝ))).mul (continuous_const (y := l))).mul cE).mul
      continuous_id) 3
    exact ((h1.add h2).add h3).intervalIntegrable
  have cC : IntervalIntegrable Cf volume 0 1 :=
    (continuousOn_const.mul (dv _ cE 3)).intervalIntegrable
  simp_rw [ev1]
  rw [intervalIntegral.integral_add ((cA.mul_const _).add (cB.mul_const _))
    ((cC.const_mul (-2)).mul_const _),
    intervalIntegral.integral_add (cA.mul_const _) (cB.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul (-2 : ℝ) Cf]
  have vA : ∫ u in (0 : ℝ)..1, A u = J 1 2 k l b := by
    have e : A = fun u => l * (fun s => s * fn 2 k b s) (l * u) := by
      funext u; simp only [hA, fn]; ring
    rw [e, intervalIntegral.integral_const_mul,
      intervalIntegral.mul_integral_comp_mul_left (f := fun s => s * fn 2 k b s)]
    simp [J]
  have vC : ∫ u in (0 : ℝ)..1, Cf u = J 0 3 k l b := by
    have e : Cf = fun u => l * fn 3 k b (l * u) := by
      funext u; simp only [hCf, fn]
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left]
    simp [J]
  have vB : ∫ u in (0 : ℝ)..1, Bf u = Real.exp (k * l) / (b - l) ^ 2 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u => u * fn 2 k b (l * u)) (Bf u) u := by
      intro u hu
      have hne := hDu u hu
      have h1 := (fn_hasDeriv 2 k b (l * u) hne).comp u ((hasDerivAt_id u).const_mul l)
      have h2 := (hasDerivAt_id u).mul h1
      refine h2.congr_deriv ?_
      simp only [hBf, fn, Function.comp_apply, id_eq]
      push_cast
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd cB]
    simp [fn]
  rw [vA, vB, vC]
  obtain ⟨x, y, z⟩ := v
  simp only [Jd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]

/-! ## Straight-line programs with forward derivatives -/

inductive Op where
  | rat (n d : Int)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | inv (a : Nat)
  | exp (a : Nat)
  /-- `∫₀ᴸ exp(k s)/(B - s)² ds` with `k, L, B` the given slots. -/
  | int (k L B : Nat)

structure Dual where
  v : Iv
  g : List Iv

def zipI (f : Iv → Iv → Iv) : List Iv → List Iv → List Iv
  | a :: p, b :: q => f a b :: zipI f p q
  | _, _ => []

def mapI (f : Iv → Iv) : List Iv → List Iv
  | [] => []
  | a :: p => f a :: mapI f p

/-- One operation on the slots computed so far. `d` is the number of inputs. -/
def step (d : Nat) (s : List Dual) : Op → Option Dual
  | .rat n q => if 0 < q then some ⟨Iv.ofRat n q, List.replicate d (Iv.pt 0)⟩ else none
  | .add a b => do
    let x ← s[a]?; let y ← s[b]?
    some ⟨x.v.add y.v, zipI Iv.add x.g y.g⟩
  | .sub a b => do
    let x ← s[a]?; let y ← s[b]?
    some ⟨x.v.sub y.v, zipI Iv.sub x.g y.g⟩
  | .mul a b => do
    let x ← s[a]?; let y ← s[b]?
    some ⟨x.v.mul y.v, zipI (fun p q => (p.mul y.v).add (x.v.mul q)) x.g y.g⟩
  | .inv a => do
    let x ← s[a]?; let r ← x.v.inv
    let r2 := (r.mul r).neg
    some ⟨r, mapI (fun p => r2.mul p) x.g⟩
  | .exp a => do
    let x ← s[a]?; let r ← iexp x.v
    some ⟨r, mapI (fun p => r.mul p) x.g⟩
  | .int k L B => do
    let k ← s[k]?; let L ← s[L]?; let B ← s[B]?
    let v ← iJ 0 2 k.v L.v B.v
    let dk ← iJ 1 2 k.v L.v B.v
    let db ← iJ 0 3 k.v L.v B.v
    let e ← iexp (k.v.mul L.v)
    let q ← ((B.v.sub L.v).mul (B.v.sub L.v)).inv
    let dl := e.mul q
    let db' := (Iv.pt (-2 * S)).mul db
    some ⟨v, zipI (fun a bc => a.add bc) (mapI (fun p => dk.mul p) k.g)
      (zipI Iv.add (mapI (fun p => dl.mul p) L.g) (mapI (fun p => db'.mul p) B.g))⟩

def run (d : Nat) : List Op → List Dual → Option (List Dual)
  | [], s => some s
  | op :: rest, s =>
    match step d s op with
    | some r => run d rest (s ++ [r])
    | none => none

/-- Real value of one operation. -/
noncomputable def rstep (s : List ℝ) : Op → ℝ
  | .rat n q => (n : ℝ) / q
  | .add a b => s.getD a 0 + s.getD b 0
  | .sub a b => s.getD a 0 - s.getD b 0
  | .mul a b => s.getD a 0 * s.getD b 0
  | .inv a => (s.getD a 0)⁻¹
  | .exp a => Real.exp (s.getD a 0)
  | .int k L B => J 0 2 (s.getD k 0) (s.getD L 0) (s.getD B 0)

noncomputable def rrun : List Op → List ℝ → List ℝ
  | [], s => s
  | op :: rest, s => rrun rest (s ++ [rstep s op])

def dot : List ℝ → List ℝ → ℝ
  | a :: p, b :: q => a * b + dot p q
  | _, _ => 0

def HasL : List Iv → List ℝ → Prop
  | [], [] => True
  | a :: p, x :: q => a.Has x ∧ HasL p q
  | _, _ => False

/-- The path `f` has value in `D.v` at `t`, and derivative `g · γ'` with `g ∈ D.g`. -/
def Good (γ' : List ℝ) (t : ℝ) (D : Dual) (f : ℝ → ℝ) : Prop :=
  D.v.Has (f t) ∧ ∃ g, HasL D.g g ∧ g.length = γ'.length ∧ HasDerivAt f (dot g γ') t

lemma HasL_zero : ∀ d, HasL (List.replicate d (Iv.pt 0)) (List.replicate d 0)
  | 0 => trivial
  | d + 1 => ⟨by simp [Iv.Has, Iv.pt], HasL_zero d⟩

lemma dot_zero : ∀ (d : Nat) (v : List ℝ), dot (List.replicate d 0) v = 0
  | 0, v => by simp [dot]
  | d + 1, [] => by simp [dot]
  | d + 1, a :: v => by simp [List.replicate_succ, dot, dot_zero d v]

lemma HasL_map {f : Iv → Iv} {φ : ℝ → ℝ} (H : ∀ I x, I.Has x → (f I).Has (φ x)) :
    ∀ {G g}, HasL G g → HasL (mapI f G) (g.map φ)
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h (by simp [HasL])
  | _ :: _, [], h => absurd h (by simp [HasL])
  | _ :: _, _ :: _, h => ⟨H _ _ h.1, HasL_map H h.2⟩

lemma HasL_zip {f : Iv → Iv → Iv} {φ : ℝ → ℝ → ℝ}
    (H : ∀ I J x y, I.Has x → J.Has y → (f I J).Has (φ x y)) :
    ∀ {G1 g1 G2 g2}, HasL G1 g1 → HasL G2 g2 → g1.length = g2.length →
      HasL (zipI f G1 G2) (List.zipWith φ g1 g2)
  | [], [], [], [], _, _, _ => trivial
  | [], [], [], _ :: _, _, _, hl => by simp at hl
  | [], [], _ :: _, [], _, h, _ => absurd h (by simp [HasL])
  | [], [], _ :: _, _ :: _, _, _, hl => by simp at hl
  | [], _ :: _, _, _, h, _, _ => absurd h (by simp [HasL])
  | _ :: _, [], _, _, h, _, _ => absurd h (by simp [HasL])
  | _ :: _, _ :: _, [], [], _, _, hl => by simp at hl
  | _ :: _, _ :: _, [], _ :: _, _, h, _ => absurd h (by simp [HasL])
  | _ :: _, _ :: _, _ :: _, [], _, h, _ => absurd h (by simp [HasL])
  | _ :: _, _ :: _, _ :: _, _ :: _, h1, h2, hl =>
    ⟨H _ _ _ _ h1.1 h2.1, HasL_zip H h1.2 h2.2 (by simpa using hl)⟩

lemma dot_map (c : ℝ) : ∀ (g v : List ℝ), dot (g.map (c * ·)) v = c * dot g v
  | [], v => by simp [dot]
  | a :: g, [] => by simp [dot]
  | a :: g, b :: v => by simp [dot, dot_map c g v]; ring

lemma dot_zip (p q : ℝ) : ∀ (g1 g2 v : List ℝ), g1.length = v.length → g2.length = v.length →
    dot (List.zipWith (fun a b => p * a + q * b) g1 g2) v = p * dot g1 v + q * dot g2 v
  | [], [], [], _, _ => by simp [dot]
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | a :: g1, b :: g2, c :: v, h1, h2 => by
    simp only [List.zipWith_cons_cons, dot]
    rw [dot_zip p q g1 g2 v (by simpa using h1) (by simpa using h2)]; ring

/-- Slot-wise correspondence. -/
def Inv (γ' : List ℝ) (t : ℝ) : List Dual → List (ℝ → ℝ) → Prop
  | [], [] => True
  | D :: Ds, f :: fs => Good γ' t D f ∧ Inv γ' t Ds fs
  | _, _ => False

lemma Inv_get {γ' t} : ∀ {Ds fs} (_ : Inv γ' t Ds fs) (a : Nat) (D : Dual), Ds[a]? = some D →
    ∃ f, fs[a]? = some f ∧ Good γ' t D f
  | [], [], _, a, D, h => by simp at h
  | [], _ :: _, h, _, _, _ => absurd h (by simp [Inv])
  | _ :: _, [], h, _, _, _ => absurd h (by simp [Inv])
  | _ :: _, f :: _, h, 0, D, e => by
    simp at e; subst e; exact ⟨f, rfl, h.1⟩
  | _ :: _, _ :: _, h, a + 1, D, e => by
    simpa using Inv_get h.2 a D (by simpa using e)

lemma Inv_append {γ' t D f} : ∀ {Ds fs}, Inv γ' t Ds fs → Good γ' t D f →
    Inv γ' t (Ds ++ [D]) (fs ++ [f])
  | [], [], _, g => ⟨g, trivial⟩
  | [], _ :: _, h, _ => absurd h (by simp [Inv])
  | _ :: _, [], h, _ => absurd h (by simp [Inv])
  | _ :: _, _ :: _, h, g => ⟨h.1, Inv_append h.2 g⟩

lemma getD_map (fs : List (ℝ → ℝ)) (a : Nat) (f : ℝ → ℝ) (h : fs[a]? = some f) (t : ℝ) :
    (fs.map fun f => f t).getD a 0 = f t := by
  simp [List.getD_eq_getElem?_getD, h]

lemma step_sound {d : Nat} {γ' : List ℝ} {t : ℝ} {Ds : List Dual} {fs : List (ℝ → ℝ)}
    (hd : γ'.length = d) (hI : Inv γ' t Ds fs) {op : Op} {D : Dual} (h : step d Ds op = some D) :
    Good γ' t D (fun s => rstep (fs.map fun f => f s) op) := by
  have get : ∀ a x, Ds[a]? = some x → ∃ f, (∀ s, (fs.map fun f => f s).getD a 0 = f s) ∧
      Good γ' t x f := by
    intro a x hx
    obtain ⟨f, hf, G⟩ := Inv_get hI a x hx
    exact ⟨f, fun s => getD_map fs a f hf s, G⟩
  cases op with
  | rat n q =>
    simp only [step] at h
    split_ifs at h with hq
    cases h
    refine ⟨Has_ofRat n hq, List.replicate d 0, HasL_zero d, by simp [hd], ?_⟩
    rw [dot_zero]
    exact hasDerivAt_const t _
  | add a b =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨f, ef, Gf, g1, h1, l1, d1⟩ := get a x hx
    obtain ⟨f2, ef2, Gf2, g2, h2, l2, d2⟩ := get b y hy
    simp only [rstep, ef, ef2]
    refine ⟨Has_add Gf Gf2, _, HasL_zip (φ := fun p q => (1:ℝ) * p + 1 * q)
      (fun _ _ _ _ a b => by simpa using Has_add a b) h1 h2 (l1.trans l2.symm),
      by simp [l1, l2], ?_⟩
    rw [dot_zip 1 1 g1 g2 γ' l1 l2, one_mul, one_mul]
    exact d1.add d2
  | sub a b =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨f, ef, Gf, g1, h1, l1, d1⟩ := get a x hx
    obtain ⟨f2, ef2, Gf2, g2, h2, l2, d2⟩ := get b y hy
    simp only [rstep, ef, ef2]
    refine ⟨Has_sub Gf Gf2, _, HasL_zip (φ := fun p q => (1:ℝ) * p + (-1) * q)
      (fun _ _ _ _ a b => by simpa [sub_eq_add_neg] using Has_sub a b) h1 h2 (l1.trans l2.symm),
      by simp [l1, l2], ?_⟩
    rw [dot_zip 1 (-1) g1 g2 γ' l1 l2, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact d1.sub d2
  | mul a b =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    obtain ⟨f, ef, Gf, g1, h1, l1, d1⟩ := get a x hx
    obtain ⟨f2, ef2, Gf2, g2, h2, l2, d2⟩ := get b y hy
    simp only [rstep, ef, ef2]
    refine ⟨Has_mul Gf Gf2, _, HasL_zip (φ := fun p q => f2 t * p + f t * q)
      (fun _ _ p q a b => by
        have := Has_add (Has_mul a Gf2) (Has_mul Gf b)
        rwa [mul_comm p] at this) h1 h2 (l1.trans l2.symm),
      by simp [l1, l2], ?_⟩
    rw [dot_zip _ _ g1 g2 γ' l1 l2]
    refine (d1.mul d2).congr_deriv ?_
    ring
  | inv a =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    obtain ⟨f, ef, Gf, g1, h1, l1, d1⟩ := get a x hx
    obtain ⟨Hr, h0⟩ := Has_inv hr Gf
    simp only [rstep, ef]
    have H2 := Has_neg (Has_mul Hr Hr)
    refine ⟨Hr, _, HasL_map (φ := fun p => -((f t)⁻¹ * (f t)⁻¹) * p)
      (fun _ _ a => Has_mul H2 a) h1, by simp [l1], ?_⟩
    rw [dot_map]
    refine (d1.inv h0).congr_deriv ?_
    field_simp
  | exp a =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    obtain ⟨f, ef, Gf, g1, h1, l1, d1⟩ := get a x hx
    have Hr := Has_iexp hr Gf
    simp only [rstep, ef]
    refine ⟨Hr, _, HasL_map (φ := fun p => Real.exp (f t) * p)
      (fun _ _ a => Has_mul Hr a) h1, by simp [l1], ?_⟩
    rw [dot_map]
    exact d1.exp
  | int k L B =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, w, hw, v, hv, dk, hdk, db, hdb, e, he, q, hq, rfl⟩ := h
    obtain ⟨fk, ek, Gk, gk, h1, l1, d1⟩ := get k x hx
    obtain ⟨fl, el, Gl, gl, h2, l2, d2⟩ := get L y hy
    obtain ⟨fb, eb, Gb, gb, h3, l3, d3⟩ := get B w hw
    obtain ⟨Hv, h0, hlb⟩ := Has_iJ hv Gk Gl Gb
    have Hdk := (Has_iJ hdk Gk Gl Gb).1
    have Hdb := (Has_iJ hdb Gk Gl Gb).1
    have He := Has_iexp he (Has_mul Gk Gl)
    have Hq := (Has_inv hq (Has_mul (Has_sub Gb Gl) (Has_sub Gb Gl))).1
    simp only [rstep, ek, el, eb]
    set cK := J 1 2 (fk t) (fl t) (fb t)
    set cL := Real.exp (fk t * fl t) * ((fb t - fl t) * (fb t - fl t))⁻¹
    set cB := -2 * J 0 3 (fk t) (fl t) (fb t)
    have Hcl : (e.mul q).Has cL := Has_mul He Hq
    have Hcb : ((Iv.pt (-2 * S)).mul db).Has cB := by
      have := Has_int (-2)
      exact Has_mul (by simpa using this) Hdb
    have hLB : (List.zipWith (fun a b => cL * a + cB * b) gl gb).length = γ'.length := by
      simp [l2, l3]
    have z1 := HasL_zip (f := Iv.add)
      (φ := fun p q => (1:ℝ) * p + 1 * q) (fun _ _ _ _ a b => by simpa using Has_add a b)
      (HasL_map (φ := fun p => cL * p) (fun _ _ a => Has_mul Hcl a) h2)
      (HasL_map (φ := fun p => cB * p) (fun _ _ a => Has_mul Hcb a) h3) (by simp [l2, l3])
    have z2 := HasL_zip (f := fun a bc => a.add bc)
      (φ := fun p q => (1:ℝ) * p + 1 * q) (fun _ _ _ _ a b => by simpa using Has_add a b)
      (HasL_map (φ := fun p => cK * p) (fun _ _ a => Has_mul Hdk a) h1) z1 (by simp [l1, l2, l3])
    refine ⟨Hv, _, z2, by simp [l1, l2, l3], ?_⟩
    have hmul : ∀ (c : ℝ) (g : List ℝ), g.length = γ'.length → (g.map (c * ·)).length = γ'.length :=
      fun c g h => by simpa using h
    have inner : (List.zipWith (fun p q => (1:ℝ) * p + 1 * q) (gl.map (cL * ·)) (gb.map (cB * ·))).length
        = γ'.length := by simp [l2, l3]
    rw [dot_zip 1 1 _ _ γ' (hmul _ _ l1) inner,
      dot_zip 1 1 _ _ γ' (hmul _ _ l2) (hmul _ _ l3), dot_map, dot_map, dot_map]
    have key := (J_hasFDeriv (fk t) (fl t) (fb t) h0 hlb).comp_hasDerivAt t
      (d1.prodMk (d2.prodMk d3))
    refine key.congr_deriv ?_
    have hne : fb t - fl t ≠ 0 := sub_ne_zero.2 hlb.ne'
    simp only [Jd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    simp only [cK, cL, cB]
    field_simp
    ring

/-- Paths computed by the program. -/
noncomputable def paths : List Op → List (ℝ → ℝ) → List (ℝ → ℝ)
  | [], fs => fs
  | op :: rest, fs => paths rest (fs ++ [fun s => rstep (fs.map fun f => f s) op])

lemma run_sound {d : Nat} {γ' : List ℝ} {t : ℝ} (hd : γ'.length = d) :
    ∀ (prog : List Op) (Ds R : List Dual) (fs : List (ℝ → ℝ)), Inv γ' t Ds fs →
      run d prog Ds = some R → Inv γ' t R (paths prog fs)
  | [], Ds, R, fs, hI, h => by
    simp only [run, Option.some.injEq] at h; subst h; exact hI
  | op :: rest, Ds, R, fs, hI, h => by
    unfold run at h
    split at h
    swap
    · cases h
    rename_i D hD
    exact run_sound hd rest _ R _ (Inv_append hI (step_sound hd hI hD)) h

lemma paths_apply (s : ℝ) : ∀ (prog : List Op) (fs : List (ℝ → ℝ)),
    (paths prog fs).map (fun f => f s) = rrun prog (fs.map fun f => f s)
  | [], fs => rfl
  | op :: rest, fs => by
    simp only [paths, rrun]
    rw [paths_apply s rest]
    simp

/-! ## Krawczyk -/

/-- Existence and uniqueness of a zero in a box. -/
theorem krawczyk {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (c r e : Fin n → ℝ) (C M : Matrix (Fin n) (Fin n) ℝ) (hr : ∀ i, 0 < r i)
    (hder : ∀ a b : Fin n → ℝ, (∀ i, |a i - c i| ≤ r i) → (∀ i, |b i - c i| ≤ r i) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ J : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |(1 - C * J) i j| ≤ M i j) ∧
        ∀ i, HasDerivAt (fun t => F (a + t • (b - a)) i) (J.mulVec (b - a) i) t)
    (he : ∀ i, |C.mulVec (F c) i| ≤ e i)
    (hlt : ∀ i, e i + ∑ j, M i j * r j < r i) :
    ∃! v : Fin n → ℝ, (∀ i, |v i - c i| ≤ r i) ∧ F v = 0 := by
  classical
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun v => v - C.mulVec (F v) with hg
  have hcmem : ∀ i, |c i - c i| ≤ r i := fun i => by simpa using (hr i).le
  obtain ⟨J0, hJ0, -⟩ := hder c c hcmem hcmem 0 ⟨le_rfl, zero_le_one⟩
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j => le_trans (abs_nonneg _) (hJ0 i j)
  have he0 : ∀ i, 0 ≤ e i := fun i => le_trans (abs_nonneg _) (he i)
  have hseg : ∀ a b : Fin n → ℝ, (∀ i, |a i - c i| ≤ r i) → (∀ i, |b i - c i| ≤ r i) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |(a + t • (b - a)) i - c i| ≤ r i := by
    intro a b ha hb t ht i
    have h1 := abs_le.1 (ha i)
    have h2 := abs_le.1 (hb i)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have e1 : a i + t * (b i - a i) - c i = (1 - t) * (a i - c i) + t * (b i - c i) := by ring
    rw [e1, abs_le]
    have t0 := ht.1
    have t1 : 0 ≤ 1 - t := by linarith [ht.2]
    constructor
    · have := add_le_add (mul_le_mul_of_nonneg_left h1.1 t1) (mul_le_mul_of_nonneg_left h2.1 t0)
      linarith
    · have := add_le_add (mul_le_mul_of_nonneg_left h1.2 t1) (mul_le_mul_of_nonneg_left h2.2 t0)
      linarith
  -- mean value inequality with a bound on the increments
  have hmv : ∀ a b : Fin n → ℝ, (∀ i, |a i - c i| ≤ r i) → (∀ i, |b i - c i| ≤ r i) →
      ∀ d : Fin n → ℝ, (∀ j, |b j - a j| ≤ d j) → ∀ i, |g b i - g a i| ≤ ∑ j, M i j * d j := by
    intro a b ha hb d hd i
    have hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ dv : ℝ,
        HasDerivAt (fun t => g (a + t • (b - a)) i) dv t ∧ ‖dv‖ ≤ ∑ j, M i j * d j := by
      intro t ht
      obtain ⟨J, hJ, hF⟩ := hder a b ha hb t ht
      refine ⟨((1 - C * J).mulVec (b - a)) i, ?_, ?_⟩
      · have h1 : HasDerivAt (fun t : ℝ => (a + t • (b - a)) i) ((b - a) i) t := by
          have := ((hasDerivAt_id t).mul_const ((b - a) i)).const_add (a i)
          simpa using this
        have h2 : HasDerivAt (fun t => C.mulVec (F (a + t • (b - a))) i)
            (C.mulVec (J.mulVec (b - a)) i) t := by
          simp only [Matrix.mulVec, dotProduct]
          exact HasDerivAt.fun_sum fun j _ => (hF j).const_mul (C i j)
        have := h1.sub h2
        refine this.congr_deriv ?_
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
        rfl
      · simp only [Matrix.mulVec, dotProduct]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hJ i j) (hd j) (norm_nonneg _) (hM0 i j)
    choose! dv hdv hbd using hD
    have := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t => g (a + t • (b - a)) i) (C := ∑ j, M i j * d j)
      (fun t ht => (hdv t ht).hasDerivWithinAt) (fun t ht => hbd t ⟨ht.1, ht.2.le⟩)
    simpa [Real.norm_eq_abs] using this
  -- scaled coordinates
  set P : (Fin n → ℝ) → (Fin n → ℝ) := fun w i => c i + r i * w i with hP
  set h : (Fin n → ℝ) → (Fin n → ℝ) := fun w i => (g (P w) i - c i) / r i with hh
  have hPmem : ∀ w : Fin n → ℝ, ‖w‖ ≤ 1 → ∀ i, |P w i - c i| ≤ r i := by
    intro w hw i
    have h1 : |w i| ≤ 1 := by
      have := norm_le_pi_norm w i
      rw [Real.norm_eq_abs] at this
      linarith
    have : P w i - c i = r i * w i := by simp [hP]
    rw [this, abs_mul, abs_of_pos (hr i)]
    calc r i * |w i| ≤ r i * 1 := mul_le_mul_of_nonneg_left h1 (hr i).le
      _ = r i := mul_one _
  -- the contraction factor
  have hq : ∃ q : NNReal, q < 1 ∧ ∀ i, ∑ j, M i j * r j ≤ q * r i := by
    refine ⟨Finset.univ.sup fun i => Real.toNNReal ((∑ j, M i j * r j) / r i), ?_, ?_⟩
    · refine (Finset.sup_lt_iff (by simp)).2 fun i _ => ?_
      rw [Real.toNNReal_lt_one, div_lt_one (hr i)]
      linarith [hlt i, he0 i]
    · intro i
      have h1 : (∑ j, M i j * r j) / r i ≤
          ((Finset.univ.sup fun i => Real.toNNReal ((∑ j, M i j * r j) / r i) : NNReal) : ℝ) := by
        refine le_trans (Real.le_coe_toNNReal _) ?_
        exact_mod_cast Finset.le_sup (f := fun i => Real.toNNReal ((∑ j, M i j * r j) / r i))
          (Finset.mem_univ i)
      rwa [div_le_iff₀ (hr i)] at h1
  obtain ⟨q, hq1, hqr⟩ := hq
  have hmaps : MapsTo h (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h1 := hmv c (P w) hcmem (hPmem w hw) r (fun j => hPmem w hw j) i
    have h2 : |g c i - c i| ≤ e i := by
      have : g c i - c i = -(C.mulVec (F c) i) := by simp [hg]
      rw [this, abs_neg]; exact he i
    have h3 : |g (P w) i - c i| ≤ r i := by
      have := abs_sub_le (g (P w) i) (g c i) (c i)
      linarith [hlt i]
    simp only [hh, Real.norm_eq_abs, abs_div, abs_of_pos (hr i)]
    exact (div_le_one (hr i)).2 h3
  have hcontr : ContractingWith q (hmaps.restrict h _ _) := by
    refine ⟨hq1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have hu : ‖(u : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
    have hv : ‖(v : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    show dist (h u) (h v) ≤ q * dist (u : Fin n → ℝ) v
    refine (dist_pi_le_iff (mul_nonneg q.2 dist_nonneg)).2 fun i => ?_
    set δ := dist (u : Fin n → ℝ) v with hδ
    have hd : ∀ j, |P u j - P v j| ≤ r j * δ := by
      intro j
      have h1 := dist_le_pi_dist (u : Fin n → ℝ) v j
      rw [Real.dist_eq] at h1
      have : P u j - P v j = r j * ((u : Fin n → ℝ) j - (v : Fin n → ℝ) j) := by
        simp [hP]; ring
      rw [this, abs_mul, abs_of_pos (hr j)]
      exact mul_le_mul_of_nonneg_left h1 (hr j).le
    have h1 := hmv (P v) (P u) (hPmem v hv) (hPmem u hu) (fun j => r j * δ) hd i
    have h2 : ∑ j, M i j * (r j * δ) = (∑ j, M i j * r j) * δ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    rw [Real.dist_eq]
    have e1 : h u i - h v i = (g (P u) i - g (P v) i) / r i := by simp only [hh]; ring
    rw [e1, abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i)]
    refine le_trans h1 ?_
    have := mul_le_mul_of_nonneg_right (hqr i) (show 0 ≤ δ from dist_nonneg)
    refine le_trans this (le_of_eq ?_)
    show _ = (q : ℝ) * δ * r i
    ring
  -- `C` is invertible
  have hCinj : ∀ y, C.mulVec y = 0 → y = 0 := by
    have hA : ∀ x, (C * J0).mulVec x = 0 → x = 0 := by
      intro x hx
      set w : Fin n → ℝ := fun i => x i / r i with hw
      have hwle : ‖w‖ ≤ q * ‖w‖ := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg q.2 (norm_nonneg _))).2 fun i => ?_
        have h1 : x i = ((1 - C * J0).mulVec x) i := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero]
        have h2 : |x i| ≤ (∑ j, M i j * r j) * ‖w‖ := by
          rw [h1, Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          have h3 : |x j| ≤ r j * ‖w‖ := by
            have := norm_le_pi_norm w j
            simp only [hw, Real.norm_eq_abs, abs_div, abs_of_pos (hr j)] at this
            rw [div_le_iff₀ (hr j)] at this
            rw [hw, mul_comm]; exact this
          rw [abs_mul, mul_assoc]
          exact mul_le_mul (hJ0 i j) h3 (abs_nonneg _) (hM0 i j)
        have h4 := mul_le_mul_of_nonneg_right (hqr i) (norm_nonneg w)
        rw [Real.norm_eq_abs]
        show |x i / r i| ≤ q * ‖w‖
        rw [abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i)]
        linarith
      have hq1' : (q : ℝ) < 1 := by exact_mod_cast hq1
      have h0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      funext i
      have h1 := congrFun (norm_eq_zero.1 h0) i
      exact (div_eq_zero_iff.1 h1).resolve_right (hr i).ne'
    have hdet : (C * J0).det ≠ 0 := by
      intro h0
      obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      exact hx0 (hA x hx)
    have hC : C.det ≠ 0 := by
      rw [Matrix.det_mul] at hdet
      exact left_ne_zero_of_mul hdet
    intro y hy
    by_contra hy0
    exact hC (Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, hy0, hy⟩)
  -- fixed points are zeros
  have hfix : ∀ w, h w = w ↔ F (P w) = 0 := by
    intro w
    constructor
    · intro hw
      apply hCinj
      funext i
      have h1 := congrFun hw i
      simp only [hh] at h1
      rw [div_eq_iff (hr i).ne'] at h1
      have h2 : g (P w) i = P w i := by
        have : P w i = c i + r i * w i := rfl
        rw [this]; linarith
      simp only [hg, Pi.sub_apply] at h2
      simpa using (by linarith : C.mulVec (F (P w)) i = 0)
    · intro hF
      funext i
      have : g (P w) = P w := by simp [hg, hF]
      show (g (P w) i - c i) / r i = w i
      rw [this]
      show (c i + r i * w i - c i) / r i = w i
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hr i).ne']
  have hcompl : IsComplete (Metric.closedBall (0 : Fin n → ℝ) 1) := Metric.isClosed_closedBall.isComplete
  obtain ⟨w, hw, hwfix, -⟩ := hcontr.exists_fixedPoint' hcompl hmaps
    (x := 0) (Metric.mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  have hwn : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  refine ⟨P w, ⟨hPmem w hwn, (hfix w).1 hwfix⟩, ?_⟩
  rintro v ⟨hv, hFv⟩
  set u : Fin n → ℝ := fun i => (v i - c i) / r i with hu
  have huv : P u = v := by
    funext i; have := (hr i).ne'; simp only [hP, hu]; field_simp; ring
  have hun : ‖u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    simp only [hu, Real.norm_eq_abs, abs_div, abs_of_pos (hr i)]
    exact (div_le_one (hr i)).2 (hv i)
  have hufix : h u = u := (hfix u).2 (by rw [huv]; exact hFv)
  have humem : u ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := mem_closedBall_zero_iff.2 hun
  have h1 : Function.IsFixedPt (hmaps.restrict h _ _) ⟨u, humem⟩ := Subtype.ext hufix
  have h2 : Function.IsFixedPt (hmaps.restrict h _ _) ⟨w, hw⟩ := Subtype.ext hwfix
  have := hcontr.fixedPoint_unique' h1 h2
  rw [← huv]
  exact congrArg P (Subtype.ext_iff.1 this)

end IA

#print axioms IA.krawczyk
#print axioms IA.run_sound
