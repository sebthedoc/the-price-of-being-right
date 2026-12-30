import Mathlib

/-!
# Conjecture 1.1 (Mixed Lorentzianity) of Liu–Wei–Xu, arXiv:2612.38730v1

Counterexamples at `r = 6`, `g = 0`, `ℓ = 0`:
* `a = (2,2,2,2,2,2,4)`, every `s ≥ 595`;
* `a = (1,3,3,3,3,3,3,3)`, every `s ≥ 714`.

Moduli spaces and Witten's class are not in Mathlib.  The intersection numbers enter through a
function `Z` (the genus-0 `6`-spin descendant correlators) constrained by the hypotheses
`Genus0Theory` (never Lean axioms).  See `STATEMENT.md`.
-/

namespace LiuWeiXuFull

open Finset Matrix

/-! ## Part 1. The `sl₂`-invariant dimension count of the PPZ primary formula -/

section SL2

variable {n : ℕ} (b : Fin n → ℕ)

/-- Monomial basis of `⊗ᵢ Sym^{bᵢ} ℂ²` (we work over `ℚ`): `jᵢ` is the power of the second
variable in the `i`-th factor. -/
abbrev Idx := (i : Fin n) → Fin (b i + 1)

/-- The `H`-weight of a basis vector. -/
def wt (j : Idx b) : ℤ := ∑ i, ((b i : ℤ) - 2 * ((j i : ℕ) : ℤ))

variable {b}

/-- Raise the `i`-th exponent. -/
def up (i : Fin n) (j : Idx b) (h : (j i : ℕ) < b i) : Idx b :=
  Function.update j i ⟨(j i : ℕ) + 1, by omega⟩

/-- Lower the `i`-th exponent. -/
def dn (i : Fin n) (j : Idx b) : Idx b :=
  Function.update j i ⟨(j i : ℕ) - 1, by have := (j i).2; omega⟩

/-- `e = x ∂/∂y` on the `i`-th factor, in coordinates. -/
def Ei (i : Fin n) (v : Idx b → ℚ) : Idx b → ℚ := fun j =>
  if h : (j i : ℕ) < b i then (((j i : ℕ) : ℚ) + 1) * v (up i j h) else 0

/-- `f = y ∂/∂x` on the `i`-th factor, in coordinates. -/
def Fi (i : Fin n) (v : Idx b → ℚ) : Idx b → ℚ := fun j =>
  if 0 < (j i : ℕ) then ((b i : ℚ) - ((j i : ℕ) : ℚ) + 1) * v (dn i j) else 0

variable (b)

/-- The action of `e ∈ sl₂` on the tensor product. -/
def opE : (Idx b → ℚ) →ₗ[ℚ] (Idx b → ℚ) where
  toFun v j := ∑ i, Ei i v j
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    unfold Ei; split <;> simp [mul_add]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    unfold Ei; split <;> simp [mul_left_comm]

/-- The action of `f ∈ sl₂`. -/
def opF : (Idx b → ℚ) →ₗ[ℚ] (Idx b → ℚ) where
  toFun v j := ∑ i, Fi i v j
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    unfold Fi; split <;> simp [mul_add]
  map_smul' c v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    unfold Fi; split <;> simp [mul_left_comm]

/-- The action of `h ∈ sl₂`. -/
def opH : (Idx b → ℚ) →ₗ[ℚ] (Idx b → ℚ) where
  toFun v j := (wt b j : ℚ) * v j
  map_add' u v := by funext j; simp [mul_add]
  map_smul' c v := by funext j; simp [mul_left_comm]

/-- The space of `sl₂`-invariants of `⊗ᵢ Sym^{bᵢ}` (equivalently `SL₂`-invariants in
characteristic zero; that standard equivalence is not formalised). -/
def invariants : Submodule ℚ (Idx b → ℚ) :=
  LinearMap.ker (opH b) ⊓ LinearMap.ker (opE b) ⊓ LinearMap.ker (opF b)

variable {b}

lemma comm_ne {i k : Fin n} (hik : i ≠ k) (v : Idx b → ℚ) (j : Idx b) :
    Ei i (Fi k v) j = Fi k (Ei i v) j := by
  have hki : k ≠ i := hik.symm
  unfold Ei Fi up dn
  by_cases h1 : (j i : ℕ) < b i <;> by_cases h2 : 0 < (j k : ℕ) <;>
    simp [h1, h2, Function.update_of_ne hik, Function.update_of_ne hki,
      Function.update_comm hik]
  ring

lemma comm_self (i : Fin n) (v : Idx b → ℚ) (j : Idx b) :
    Ei i (Fi i v) j - Fi i (Ei i v) j = ((b i : ℚ) - 2 * ((j i : ℕ) : ℚ)) * v j := by
  have hj : (j i : ℕ) ≤ b i := by have := (j i).2; omega
  have hEF : Ei i (Fi i v) j
      = ((b i : ℚ) - ((j i : ℕ) : ℚ)) * (((j i : ℕ) : ℚ) + 1) * v j := by
    unfold Ei
    split
    next h =>
      have hback : dn i (up i j h) = j := by
        funext k
        by_cases hk : k = i
        · subst hk; apply Fin.ext; simp [dn, up]
        · simp [dn, up, Function.update_of_ne hk]
      have hv : ((up i j h) i : ℕ) = (j i : ℕ) + 1 := by simp [up]
      unfold Fi
      rw [hv, hback, if_pos (by omega)]
      push_cast; ring
    next h =>
      have : (j i : ℕ) = b i := by omega
      simp [this]
  have hFE : Fi i (Ei i v) j
      = ((j i : ℕ) : ℚ) * ((b i : ℚ) - ((j i : ℕ) : ℚ) + 1) * v j := by
    unfold Fi
    split
    next h =>
      have hv : ((dn i j) i : ℕ) = (j i : ℕ) - 1 := by simp [dn]
      have hlt : ((dn i j) i : ℕ) < b i := by omega
      have hback : up i (dn i j) hlt = j := by
        funext k
        by_cases hk : k = i
        · subst hk; apply Fin.ext; simp [dn, up]; omega
        · simp [dn, up, Function.update_of_ne hk]
      unfold Ei
      rw [dif_pos hlt, hback, hv, Nat.cast_sub (by omega)]
      push_cast; ring
    next h =>
      have : (j i : ℕ) = 0 := by omega
      simp [this]
  rw [hEF, hFE]; ring

/-- `[e, f] = h`. -/
theorem commutator (v : Idx b → ℚ) : opE b (opF b v) - opF b (opE b v) = opH b v := by
  funext j
  have hE : ∀ (w : Fin n → Idx b → ℚ) (i : Fin n),
      Ei i (fun x => ∑ k, w k x) j = ∑ k, Ei i (w k) j := by
    intro w i; unfold Ei; split <;> simp [mul_sum]
  have hF : ∀ (w : Fin n → Idx b → ℚ) (i : Fin n),
      Fi i (fun x => ∑ k, w k x) j = ∑ k, Fi i (w k) j := by
    intro w i; unfold Fi; split <;> simp [mul_sum]
  have h1 : opE b (opF b v) j = ∑ i, ∑ k, Ei i (Fi k v) j := by
    show ∑ i, Ei i (opF b v) j = _
    refine sum_congr rfl (fun i _ => ?_)
    exact hE (fun k => Fi k v) i
  have h2 : opF b (opE b v) j = ∑ i, ∑ k, Fi k (Ei i v) j := by
    rw [sum_comm]
    show ∑ k, Fi k (opE b v) j = _
    refine sum_congr rfl (fun k _ => ?_)
    exact hF (fun i => Ei i v) k
  have h3 : ∀ i, ∑ k, (Ei i (Fi k v) j - Fi k (Ei i v) j)
      = ((b i : ℚ) - 2 * ((j i : ℕ) : ℚ)) * v j := by
    intro i
    rw [sum_eq_single i]
    · exact comm_self i v j
    · intro k _ hk; rw [comm_ne hk.symm, sub_self]
    · simp
  rw [Pi.sub_apply, h1, h2, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, h3]
  show _ = (wt b j : ℚ) * v j
  rw [← sum_mul]
  congr 1
  simp [wt]

variable (b)

/-- Weights of the contravariant (positive definite) form. -/
def gw (j : Idx b) : ℚ := ∏ i, ((Nat.choose (b i) (j i) : ℚ))⁻¹

/-- The contravariant form. -/
def ip (u v : Idx b → ℚ) : ℚ := ∑ j, u j * v j * gw b j

variable {b}

lemma gw_pos (j : Idx b) : 0 < gw b j := by
  refine prod_pos (fun i _ => inv_pos.2 ?_)
  exact_mod_cast Nat.choose_pos (by have := (j i).2; omega)

lemma ip_self_nonneg (u : Idx b → ℚ) : 0 ≤ ip b u u :=
  sum_nonneg (fun j _ => mul_nonneg (mul_self_nonneg _) (gw_pos j).le)

lemma ip_self_eq_zero {u : Idx b → ℚ} (h : ip b u u ≤ 0) : u = 0 := by
  have h0 : ∑ j, u j * u j * gw b j = 0 := le_antisymm h (ip_self_nonneg u)
  rw [sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (mul_self_nonneg _) (gw_pos j).le)] at h0
  funext j
  rcases mul_eq_zero.1 (h0 j (mem_univ _)) with h' | h'
  · exact mul_self_eq_zero.1 h'
  · exact absurd h' (gw_pos j).ne'

lemma gw_up (i : Fin n) (j : Idx b) (h : (j i : ℕ) < b i) :
    (((j i : ℕ) : ℚ) + 1) * gw b j = ((b i : ℚ) - ((j i : ℕ) : ℚ)) * gw b (up i j h) := by
  unfold gw
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun k => ((Nat.choose (b k) ((up i j h) k) : ℚ))⁻¹) (mem_univ i)]
  have hrest : ∏ k ∈ univ.erase i, ((Nat.choose (b k) ((up i j h) k) : ℚ))⁻¹
      = ∏ k ∈ univ.erase i, ((Nat.choose (b k) (j k) : ℚ))⁻¹ := by
    refine prod_congr rfl (fun k hk => ?_)
    simp [up, Function.update_of_ne (ne_of_mem_erase hk)]
  have hi : ((up i j h) i : ℕ) = (j i : ℕ) + 1 := by simp [up]
  rw [hrest, hi]
  have key : (Nat.choose (b i) ((j i : ℕ) + 1) : ℚ) * (((j i : ℕ) : ℚ) + 1)
      = (Nat.choose (b i) (j i) : ℚ) * ((b i : ℚ) - ((j i : ℕ) : ℚ)) := by
    have := Nat.choose_succ_right_eq (b i) (j i)
    have hc : ((Nat.choose (b i) ((j i : ℕ) + 1) * ((j i : ℕ) + 1) : ℕ) : ℚ)
        = ((Nat.choose (b i) (j i) * (b i - (j i : ℕ)) : ℕ) : ℚ) := by rw [this]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le] at hc
    simpa using hc
  have c1 : (Nat.choose (b i) (j i) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos h.le).ne'
  have c2 : (Nat.choose (b i) ((j i : ℕ) + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.succ_le_of_lt h)).ne'
  generalize ∏ k ∈ univ.erase i, ((Nat.choose (b k) (j k) : ℚ))⁻¹ = P
  field_simp
  linear_combination P * key

/-- `e` and `f` are adjoint for the contravariant form. -/
theorem ip_opE (u v : Idx b → ℚ) : ip b (opE b u) v = ip b u (opF b v) := by
  have hL : ip b (opE b u) v = ∑ i, ∑ j, Ei i u j * v j * gw b j := by
    unfold ip opE
    simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_mul]
    exact sum_comm
  have hR : ip b u (opF b v) = ∑ i, ∑ j, u j * Fi i v j * gw b j := by
    unfold ip opF
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_sum, sum_mul]
    exact sum_comm
  rw [hL, hR]
  refine sum_congr rfl (fun i _ => ?_)
  have l : ∑ j, Ei i u j * v j * gw b j
      = ∑ j ∈ univ.filter (fun j : Idx b => (j i : ℕ) < b i), Ei i u j * v j * gw b j := by
    rw [sum_filter_of_ne]
    intro j _ hj
    by_contra hc
    exact hj (by simp [Ei, hc])
  have r : ∑ j, u j * Fi i v j * gw b j
      = ∑ j ∈ univ.filter (fun j : Idx b => 0 < (j i : ℕ)), u j * Fi i v j * gw b j := by
    rw [sum_filter_of_ne]
    intro j _ hj
    by_contra hc
    exact hj (by simp [Fi, hc])
  rw [l, r]
  have hdu : ∀ (j : Idx b) (h : (j i : ℕ) < b i), dn i (up i j h) = j := by
    intro j h
    funext k
    by_cases hk : k = i
    · subst hk; apply Fin.ext; simp [dn, up]
    · simp [dn, up, Function.update_of_ne hk]
  have hup : ∀ (j : Idx b), 0 < (j i : ℕ) → ∀ h : ((dn i j) i : ℕ) < b i,
      up i (dn i j) h = j := by
    intro j h0 h
    funext k
    by_cases hk : k = i
    · subst hk; apply Fin.ext; simp [dn, up]; omega
    · simp [dn, up, Function.update_of_ne hk]
  have hlt : ∀ j : Idx b, 0 < (j i : ℕ) → ((dn i j) i : ℕ) < b i := by
    intro j h0
    have := (j i).2
    simp [dn]; omega
  refine sum_bij' (fun j hj => up i j (mem_filter.1 hj).2) (fun j _ => dn i j)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h := (mem_filter.1 hj).2
    have : ((up i j h) i : ℕ) = (j i : ℕ) + 1 := by simp [up]
    exact mem_filter.2 ⟨mem_univ _, by omega⟩
  · intro j hj
    exact mem_filter.2 ⟨mem_univ _, hlt j (mem_filter.1 hj).2⟩
  · intro j hj
    exact hdu j _
  · intro j hj
    exact hup j (mem_filter.1 hj).2 _
  · intro j hj
    have h := (mem_filter.1 hj).2
    have hi : ((up i j h) i : ℕ) = (j i : ℕ) + 1 := by simp [up]
    have hg := gw_up i j h
    have hu : Ei i u j = (((j i : ℕ) : ℚ) + 1) * u (up i j h) := by rw [Ei, dif_pos h]
    have hv : Fi i v (up i j h) = ((b i : ℚ) - ((j i : ℕ) : ℚ)) * v j := by
      rw [Fi, hi, hdu j h, if_pos (by omega)]
      push_cast; ring
    rw [hu, hv]
    linear_combination (u (up i j h) * v j) * hg

lemma ip_comm (u v : Idx b → ℚ) : ip b u v = ip b v u :=
  sum_congr rfl (fun j _ => by ring)

lemma ip_opF (u v : Idx b → ℚ) : ip b (opF b u) v = ip b u (opE b v) := by
  rw [ip_comm, ← ip_opE, ip_comm]

lemma ip_add_left (u u' v : Idx b → ℚ) : ip b (u + u') v = ip b u v + ip b u' v := by
  simp [ip, add_mul, sum_add_distrib]

/-- Vectors supported in weight `w`. -/
def Supp (w : ℤ) (v : Idx b → ℚ) : Prop := ∀ j, wt b j ≠ w → v j = 0

lemma opH_of_supp {w : ℤ} {v : Idx b → ℚ} (hv : Supp w v) : opH b v = (w : ℚ) • v := by
  funext j
  show (wt b j : ℚ) * v j = (w : ℚ) * v j
  by_cases h : wt b j = w
  · rw [h]
  · simp [hv j h]

lemma wt_up (i : Fin n) (j : Idx b) (h : (j i : ℕ) < b i) : wt b (up i j h) = wt b j - 2 := by
  unfold wt
  rw [← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ (fun k => ((b k : ℤ) - 2 * ((j k : ℕ) : ℤ))) (mem_univ i)]
  have hrest : ∑ k ∈ univ.erase i, ((b k : ℤ) - 2 * (((up i j h) k : ℕ) : ℤ))
      = ∑ k ∈ univ.erase i, ((b k : ℤ) - 2 * ((j k : ℕ) : ℤ)) := by
    refine sum_congr rfl (fun k hk => ?_)
    simp [up, Function.update_of_ne (ne_of_mem_erase hk)]
  have hi : ((up i j h) i : ℕ) = (j i : ℕ) + 1 := by simp [up]
  rw [hrest, hi]
  push_cast; ring

lemma wt_dn (i : Fin n) (j : Idx b) (h : 0 < (j i : ℕ)) : wt b (dn i j) = wt b j + 2 := by
  have hlt : ((dn i j) i : ℕ) < b i := by
    have := (j i).2
    simp [dn]; omega
  have hback : up i (dn i j) hlt = j := by
    funext k
    by_cases hk : k = i
    · subst hk; apply Fin.ext; simp [dn, up]; omega
    · simp [dn, up, Function.update_of_ne hk]
  have := wt_up i (dn i j) hlt
  rw [hback] at this
  omega

lemma supp_opE {w : ℤ} {v : Idx b → ℚ} (hv : Supp w v) : Supp (w + 2) (opE b v) := by
  intro j hj
  show ∑ i, Ei i v j = 0
  refine sum_eq_zero (fun i _ => ?_)
  unfold Ei
  split
  next h => rw [hv _ (by rw [wt_up]; omega), mul_zero]
  next => rfl

lemma supp_opF {w : ℤ} {v : Idx b → ℚ} (hv : Supp w v) : Supp (w - 2) (opF b v) := by
  intro j hj
  show ∑ i, Fi i v j = 0
  refine sum_eq_zero (fun i _ => ?_)
  unfold Fi
  split
  next h => rw [hv _ (by rw [wt_dn i j h]; omega), mul_zero]
  next => rfl

variable (b)

/-- Basis of the weight-`w` space. -/
abbrev WIdx (w : ℤ) := {j : Idx b // wt b j = w}

/-- Extension by zero. -/
def ext (w : ℤ) : (WIdx b w → ℚ) →ₗ[ℚ] (Idx b → ℚ) where
  toFun u j := if h : wt b j = w then u ⟨j, h⟩ else 0
  map_add' u v := by funext j; by_cases h : wt b j = w <;> simp [h]
  map_smul' c v := by funext j; by_cases h : wt b j = w <;> simp [h]

/-- Restriction to weight `w`. -/
def res (w : ℤ) : (Idx b → ℚ) →ₗ[ℚ] (WIdx b w → ℚ) where
  toFun v k := v k.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {b}

lemma res_ext (w : ℤ) (u : WIdx b w → ℚ) : res b w (ext b w u) = u := by
  funext k
  simp [res, ext, k.2]

lemma supp_ext (w : ℤ) (u : WIdx b w → ℚ) : Supp w (ext b w u) :=
  fun j hj => by simp [ext, hj]

lemma ext_res {w : ℤ} {v : Idx b → ℚ} (hv : Supp w v) : ext b w (res b w v) = v := by
  funext j
  by_cases h : wt b j = w
  · simp [ext, res, h]
  · simp [ext, h, hv j h]

/-- **Invariant count**: `dim (⊗ Sym^{bᵢ})^{sl₂} = #(weight 0) − #(weight 2)`. -/
theorem finrank_invariants_add :
    Module.finrank ℚ (invariants b) + Fintype.card (WIdx b 2)
      = Fintype.card (WIdx b 0) := by
  set E₀ : (WIdx b 0 → ℚ) →ₗ[ℚ] (WIdx b 2 → ℚ) := (res b 2) ∘ₗ (opE b) ∘ₗ (ext b 0) with hE₀
  set F₂ : (WIdx b 2 → ℚ) →ₗ[ℚ] (WIdx b 0 → ℚ) := (res b 0) ∘ₗ (opF b) ∘ₗ (ext b 2) with hF₂
  have hEF : ∀ y, E₀ (F₂ y) = res b 2 (opE b (opF b (ext b 2 y))) := by
    intro y
    have hs : Supp 0 (opF b (ext b 2 y)) := by
      have := supp_opF (supp_ext (b := b) 2 y)
      simpa using this
    show res b 2 (opE b (ext b 0 (res b 0 (opF b (ext b 2 y))))) = _
    rw [ext_res hs]
  have hinj : Function.Injective (E₀ ∘ₗ F₂) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    set z := ext b 2 y with hz
    have hzs : Supp 2 z := supp_ext 2 y
    have h1 : opE b (opF b z) = 0 := by
      have hs : Supp 2 (opE b (opF b z)) := by
        have := supp_opE (supp_opF hzs)
        simpa using this
      rw [← ext_res hs]
      have : res b 2 (opE b (opF b z)) = 0 := by
        rw [← hEF y]; exact hy
      rw [this, map_zero]
    have h2 : opE b (opF b z) = opF b (opE b z) + (2 : ℚ) • z := by
      have h := commutator (b := b) z
      rw [opH_of_supp hzs] at h
      rw [sub_eq_iff_eq_add'] at h
      simpa using h
    have h3 : ip b (opE b (opF b z)) z
        = ip b (opE b z) (opE b z) + 2 * ip b z z := by
      rw [h2, ip_add_left, ip_opF]
      congr 1
      simp [ip, mul_sum, mul_assoc]
    have h4 : ip b (opE b (opF b z)) z = 0 := by rw [h1]; simp [ip]
    have h5 : z = 0 := by
      apply ip_self_eq_zero
      have := ip_self_nonneg (opE b z)
      linarith
    rw [← res_ext 2 y, ← hz, h5, map_zero]
  have hsurj : Function.Surjective E₀ := by
    have h := LinearMap.surjective_of_injective hinj
    intro y
    obtain ⟨x, hx⟩ := h y
    exact ⟨F₂ x, hx⟩
  have hker : ∀ u, E₀ u = 0 → ext b 0 u ∈ invariants b := by
    intro u hu
    set z := ext b 0 u with hz
    have hzs : Supp 0 z := supp_ext 0 u
    have hH : opH b z = 0 := by rw [opH_of_supp hzs]; simp
    have hE : opE b z = 0 := by
      have hs : Supp 2 (opE b z) := by simpa using supp_opE hzs
      rw [← ext_res hs]
      have : res b 2 (opE b z) = 0 := hu
      rw [this, map_zero]
    have hF : opF b z = 0 := by
      apply ip_self_eq_zero
      have h := commutator (b := b) z
      rw [hH, hE, map_zero, sub_zero] at h
      rw [ip_opF, h]
      simp [ip]
    exact ⟨⟨hH, hE⟩, hF⟩
  have hsupp : ∀ v ∈ invariants b, Supp 0 v := by
    intro v hv j hj
    have h : (wt b j : ℚ) * v j = 0 := congrFun (LinearMap.mem_ker.1 hv.1.1) j
    rcases mul_eq_zero.1 h with h' | h'
    · exact absurd (by exact_mod_cast h') hj
    · exact h'
  have e : LinearMap.ker E₀ ≃ₗ[ℚ] invariants b :=
    { toFun := fun u => ⟨ext b 0 u.1, hker u.1 u.2⟩
      map_add' := fun x y => by ext1; simp
      map_smul' := fun c x => by ext1; simp
      invFun := fun v => ⟨res b 0 v.1, by
        have h : opE b v.1 = 0 := LinearMap.mem_ker.1 v.2.1.2
        rw [LinearMap.mem_ker]
        show res b 2 (opE b (ext b 0 (res b 0 v.1))) = 0
        rw [ext_res (hsupp v.1 v.2), h, map_zero]⟩
      left_inv := fun u => by ext1; exact res_ext 0 u.1
      right_inv := fun v => by ext1; exact ext_res (hsupp v.1 v.2) }
  have hr := LinearMap.finrank_range_add_finrank_ker E₀
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, e.finrank_eq] at hr
  omega

end SL2

/-- The multiset of weights of `⊗_{k ∈ B} Sym^k`. -/
def weights (B : Multiset ℕ) : Multiset ℤ :=
  (B.map (fun k => (Multiset.range (k + 1)).map (fun j : ℕ => (k : ℤ) - 2 * (j : ℤ)))).Sections.map
    Multiset.sum

/-- Computable form of the `sl₂`-invariant dimension. -/
def dimInv (B : Multiset ℕ) : ℕ := (weights B).count 0 - (weights B).count 2

lemma sections_univ : ∀ {n : ℕ} (b : Fin n → ℕ) (f : (i : Fin n) → Fin (b i + 1) → ℤ),
    Multiset.Sections (univ.val.map (fun i => (univ : Finset (Fin (b i + 1))).val.map (f i)))
      = (univ : Finset (Idx b)).val.map (fun j => univ.val.map (fun i => f i (j i))) := by
  intro n
  induction n with
  | zero =>
    intro b f
    have h : (univ : Finset (Idx b)) = {fun i => i.elim0} := by
      ext j; simp [eq_iff_true_of_subsingleton]
    rw [h]
    simp
  | succ n ih =>
    intro b f
    have hcons : ∀ g : Fin (n + 1) → Multiset ℤ,
        univ.val.map g = g 0 ::ₘ univ.val.map (fun i : Fin n => g i.succ) := by
      intro g
      rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, map_val, Multiset.map_map]
      rfl
    have hcons' : ∀ g : Fin (n + 1) → ℤ,
        univ.val.map g = g 0 ::ₘ univ.val.map (fun i : Fin n => g i.succ) := by
      intro g
      rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, map_val, Multiset.map_map]
      rfl
    have huniv : (univ : Finset (Idx b)).val
        = (univ : Finset (Fin (b 0 + 1))).val.bind (fun x =>
            (univ : Finset (Idx (fun i : Fin n => b i.succ))).val.map
              (fun y => (Fin.cons x y : Idx b))) := by
      have h : (univ : Finset (Idx b))
          = ((univ : Finset (Fin (b 0 + 1))) ×ˢ
              (univ : Finset (Idx (fun i : Fin n => b i.succ)))).map
              (Fin.consEquiv (fun i : Fin (n + 1) => Fin (b i + 1))).toEmbedding := by
        rw [univ_product_univ, map_univ_equiv]
      rw [h, map_val, product_val]
      simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map]
      rfl
    rw [hcons, Multiset.sections_cons, ih (fun i => b i.succ) (fun i => f i.succ), huniv,
      Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr (fun x _ => ?_)
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl (fun y _ => ?_)
    simp only [Function.comp_apply]
    rw [hcons']
    simp

/-- **PPZ invariant count**: `dimInv` is the dimension of the `sl₂`-invariants. -/
theorem finrank_invariants {n : ℕ} (b : Fin n → ℕ) :
    Module.finrank ℚ (invariants b) = dimInv (univ.val.map b) := by
  have hw : weights (univ.val.map b) = (univ : Finset (Idx b)).val.map (wt b) := by
    unfold weights
    rw [Multiset.map_map]
    have hr : ∀ i : Fin n,
        ((fun k => (Multiset.range (k + 1)).map (fun j : ℕ => (k : ℤ) - 2 * (j : ℤ))) ∘ b) i
          = (univ : Finset (Fin (b i + 1))).val.map
              (fun j : Fin (b i + 1) => (b i : ℤ) - 2 * ((j : ℕ) : ℤ)) := by
      intro i
      have : Multiset.range (b i + 1)
          = (univ : Finset (Fin (b i + 1))).val.map Fin.val := by
        rw [Fin.univ_val_map, Multiset.range, List.ofFn_eq_map, List.map_coe_finRange_eq_range]
      simp only [Function.comp_apply, this, Multiset.map_map]
    rw [Multiset.map_congr rfl (fun i _ => hr i),
      sections_univ b (fun i (j : Fin (b i + 1)) => (b i : ℤ) - 2 * ((j : ℕ) : ℤ)), Multiset.map_map]
    rfl
  have hc : ∀ w : ℤ, (weights (univ.val.map b)).count w = Fintype.card (WIdx b w) := by
    intro w
    rw [hw, Multiset.count_map, Fintype.card_subtype, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr (fun _ _ => eq_comm)
  have h := finrank_invariants_add (b := b)
  rw [dimInv, hc, hc]
  omega

end LiuWeiXuFull


namespace LiuWeiXuFull

open Finset Matrix

/-! ## Part 2. Genus-0 `6`-spin correlators: hypotheses, consistency, the intersection numbers -/

/-- A marking `(e, a)`: descendant degree `e` (power of `ψ`), spin label `a`. -/
abbrev Mark := ℕ × ℕ

/-- Stability, label range and the dimension condition for `r = 6`, `g = 0`:
`Σ a = 4 + 6c` and `c + Σ e = n - 3`. -/
def DimOK (m : Multiset Mark) : Prop :=
  3 ≤ Multiset.card m ∧ (∀ x ∈ m, x.2 ≤ 4) ∧ 4 ≤ (m.map Prod.snd).sum ∧
    ((m.map Prod.snd).sum - 4) % 6 = 0 ∧
    ((m.map Prod.snd).sum - 4) / 6 + (m.map Prod.fst).sum + 3 = Multiset.card m

instance : DecidablePred DimOK := fun m => by unfold DimOK; infer_instance

/-- The PPZ primary formula `(n-3)!/r^{n-3} · dim (⊗ Sym^{r-2-aᵢ})^{SL₂}` at `r = 6`. -/
def ppz (A : Multiset ℕ) : ℚ :=
  ((Multiset.card A - 3).factorial : ℚ) / 6 ^ (Multiset.card A - 3)
    * (dimInv (A.map (fun a => 4 - a)) : ℚ)

/-- `ppz` is literally the PPZ expression with the dimension of the space of invariants. -/
theorem ppz_eq_finrank {n : ℕ} (a : Fin n → ℕ) :
    ppz (univ.val.map a) = ((n - 3).factorial : ℚ) / 6 ^ (n - 3)
      * (Module.finrank ℚ (invariants (fun i => 4 - a i)) : ℚ) := by
  rw [ppz, finrank_invariants, Multiset.card_map, Multiset.map_map]
  simp [Function.comp_def]

/-- The right-hand side of the genus-0 topological recursion relation for
`⟨τ_{e+1,a} τ_p τ_q ∏_R⟩`: sum over splittings `R = J ⊔ K` and over the node label `b`. -/
def trrRHS (Z : Multiset Mark → ℚ) (e a : ℕ) (p q : Mark) (R : Multiset Mark) : ℚ :=
  (R.powerset.map (fun J =>
    ∑ b ∈ range 5, Z ((e, a) ::ₘ (0, b) ::ₘ J) * Z ((0, 4 - b) ::ₘ p ::ₘ q ::ₘ (R - J)))).sum

/-- One instance of TRR, together with the value it produces. -/
structure Inst where
  e : ℕ
  a : ℕ
  p : Mark
  q : Mark
  R : List Mark
  val : ℚ

/-- The correlator on the left-hand side of an instance. -/
def Inst.top (I : Inst) : Multiset Mark := (I.e + 1, I.a) ::ₘ I.p ::ₘ I.q ::ₘ (I.R : Multiset Mark)

/-- The finitely many TRR instances used, listed in dependency order. -/
def insts : List Inst := [
  ⟨0, 2, (0,2), (0,2), [(0,2),(0,2)], 1/2⟩,
  ⟨1, 2, (0,4), (0,2), [(0,2),(0,2),(0,2),(0,2)], 1/3⟩,
  ⟨0, 2, (0,4), (0,4), [(0,2),(0,2),(0,2)], 1/6⟩,
  ⟨0, 2, (0,4), (0,2), [(0,0),(0,2)], 1/6⟩,
  ⟨0, 2, (1,2), (0,4), [(0,2),(0,2),(0,2),(0,2)], 5/6⟩,
  ⟨0, 4, (0,4), (0,2), [(0,2),(0,2),(0,2)], 1/12⟩,
  ⟨0, 4, (0,2), (0,2), [(0,0),(0,2)], 1/6⟩,
  ⟨0, 2, (1,4), (0,2), [(0,2),(0,2),(0,2),(0,2)], 1/2⟩,
  ⟨1, 4, (0,2), (0,2), [(0,2),(0,2),(0,2),(0,2)], 7/36⟩,
  ⟨0, 0, (0,2), (0,2), [(0,0)], 1/1⟩,
  ⟨0, 0, (0,4), (0,2), [(0,2),(0,2)], 1/3⟩,
  ⟨1, 0, (1,2), (0,4), [(0,2),(0,2),(0,2),(0,2),(0,2)], 20/9⟩,
  ⟨1, 0, (1,4), (0,2), [(0,2),(0,2),(0,2),(0,2),(0,2)], 25/18⟩,
  ⟨1, 0, (0,4), (0,4), [(0,2),(0,2),(0,2),(0,2)], 1/3⟩,
  ⟨1, 0, (0,4), (0,2), [(0,0),(0,2),(0,2)], 1/3⟩,
  ⟨1, 0, (2,0), (0,4), [(0,2),(0,2),(0,2),(0,2),(0,2),(0,2)], 65/9⟩,
  ⟨1, 0, (0,2), (0,2), [(0,2),(0,2),(0,2)], 5/6⟩,
  ⟨2, 0, (0,4), (0,2), [(0,2),(0,2),(0,2),(0,2),(0,2)], 25/36⟩,
  ⟨0, 1, (0,3), (0,3), [(0,0),(0,3)], 1/6⟩,
  ⟨0, 1, (0,3), (0,3), [(0,3),(0,3),(0,3)], 5/12⟩,
  ⟨1, 1, (0,3), (0,3), [(0,3),(0,3),(0,3),(0,3),(0,3)], 115/216⟩,
  ⟨0, 3, (0,4), (0,3), [(0,3),(0,3),(0,3),(0,3)], 1/9⟩,
  ⟨0, 3, (0,3), (0,3), [(0,1),(0,3),(0,3)], 7/36⟩,
  ⟨0, 1, (1,3), (0,3), [(0,3),(0,3),(0,3),(0,3),(0,3)], 95/108⟩,
  ⟨0, 3, (0,3), (0,3), [(0,0),(0,1)], 1/6⟩,
  ⟨1, 3, (0,3), (0,3), [(0,1),(0,3),(0,3),(0,3),(0,3)], 59/216⟩,
  ⟨0, 3, (1,3), (0,3), [(0,1),(0,3),(0,3),(0,3),(0,3)], 55/108⟩,
  ⟨0, 0, (0,3), (0,3), [(0,1),(0,3)], 1/3⟩,
  ⟨0, 0, (0,4), (0,3), [(0,3),(0,3),(0,3)], 1/3⟩,
  ⟨1, 0, (1,1), (0,3), [(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)], 65/18⟩,
  ⟨0, 0, (0,3), (0,1), [(0,0)], 1/1⟩,
  ⟨1, 0, (1,3), (0,3), [(0,1),(0,3),(0,3),(0,3),(0,3),(0,3)], 115/54⟩,
  ⟨1, 0, (0,3), (0,3), [(0,0),(0,1),(0,3)], 1/3⟩,
  ⟨1, 0, (0,3), (0,3), [(0,1),(0,3),(0,3),(0,3)], 5/9⟩,
  ⟨2, 0, (0,3), (0,3), [(0,1),(0,3),(0,3),(0,3),(0,3),(0,3)], 25/27⟩,
  ⟨1, 0, (0,4), (0,3), [(0,3),(0,3),(0,3),(0,3),(0,3)], 10/27⟩,
  ⟨1, 0, (2,0), (0,3), [(0,1),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)], 280/27⟩ ]

/-- **The assumptions on the correlators** `Z m = ∫_{M̄_{0,n}} W⁶_{0,n}(a) ∏ ψᵢ^{eᵢ}`.
The argument is a multiset, which builds in the `Sₙ`-symmetry. -/
structure Genus0Theory (Z : Multiset Mark → ℚ) : Prop where
  /-- Unstable, out-of-range and wrong-dimension correlators vanish. -/
  vanishing : ∀ m, ¬ DimOK m → Z m = 0
  /-- PPZ Theorem 2: genus-0 primaries. -/
  primary : ∀ A : Multiset ℕ, DimOK (A.map (fun a => (0, a))) →
    Z (A.map (fun a => (0, a))) = ppz A
  /-- Genus-0 topological recursion, only at the instances listed in `insts`. -/
  trr : ∀ I ∈ insts, Z I.top = trrRHS Z I.e I.a I.p I.q (I.R : Multiset Mark)

/-- The stronger (geometric) assumption: TRR at every choice of markings. -/
def FullTRR (Z : Multiset Mark → ℚ) : Prop :=
  ∀ (e a : ℕ) (p q : Mark) (R : Multiset Mark),
    Z ((e + 1, a) ::ₘ p ::ₘ q ::ₘ R) = trrRHS Z e a p q R

lemma Genus0Theory.of_full {Z : Multiset Mark → ℚ}
    (h0 : ∀ m, ¬ DimOK m → Z m = 0)
    (h1 : ∀ A : Multiset ℕ, DimOK (A.map (fun a => (0, a))) → Z (A.map (fun a => (0, a))) = ppz A)
    (h2 : FullTRR Z) : Genus0Theory Z :=
  ⟨h0, h1, fun I _ => h2 I.e I.a I.p I.q I.R⟩

/-- A concrete function satisfying the hypotheses. -/
def Zm (m : Multiset Mark) : ℚ :=
  if DimOK m then
    if (m.map Prod.fst).sum = 0 then ppz (m.map Prod.snd)
    else ((insts.find? (fun I => decide (I.top = m))).map Inst.val).getD 0
  else 0

/-- The sub-correlators on the right-hand side of `I` are all either vanishing, primary, or among
`seen`. -/
def closedAt (seen : List (Multiset Mark)) (I : Inst) : Prop :=
  ∀ J ∈ (I.R : Multiset Mark).powerset, ∀ b ∈ range 5,
    (fun m : Multiset Mark => ¬ DimOK m ∨ (m.map Prod.fst).sum = 0 ∨ m ∈ seen)
        ((I.e, I.a) ::ₘ (0, b) ::ₘ J) ∧
    (fun m : Multiset Mark => ¬ DimOK m ∨ (m.map Prod.fst).sum = 0 ∨ m ∈ seen)
        ((0, 4 - b) ::ₘ I.p ::ₘ I.q ::ₘ ((I.R : Multiset Mark) - J))

instance (seen I) : Decidable (closedAt seen I) := by unfold closedAt; infer_instance

/-- The list is in dependency order. -/
def Closed : List (Multiset Mark) → List Inst → Prop
  | _, [] => True
  | seen, I :: L => closedAt seen I ∧ Closed (I.top :: seen) L

instance decClosed : ∀ seen L, Decidable (Closed seen L)
  | _, [] => isTrue trivial
  | seen, I :: L =>
    have := decClosed (I.top :: seen) L
    inferInstanceAs (Decidable (closedAt seen I ∧ Closed (I.top :: seen) L))

set_option maxRecDepth 100000 in
lemma insts_closed : Closed [] insts := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Consistency**: the model satisfies every TRR instance. -/
lemma Zm_trr : ∀ I ∈ insts, Zm I.top = trrRHS Zm I.e I.a I.p I.q (I.R : Multiset Mark) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma Zm_val : ∀ I ∈ insts, Zm I.top = I.val := by decide +kernel

/-- **Non-vacuity**: the hypotheses are satisfiable. -/
theorem genus0Theory_Zm : Genus0Theory Zm where
  vanishing m h := if_neg h
  primary A h := by
    have h1 : ((A.map (fun a => ((0, a) : Mark))).map Prod.fst).sum = 0 := by
      simp [Multiset.map_map]
    have h2 : (A.map (fun a => ((0, a) : Mark))).map Prod.snd = A := by
      simp [Multiset.map_map]
    rw [Zm, if_pos h, if_pos h1, h2]
  trr := Zm_trr

section
variable {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z)
include hZ

lemma eq_Zm_primary (m : Multiset Mark) (h : ¬ DimOK m ∨ (m.map Prod.fst).sum = 0) :
    Z m = Zm m := by
  by_cases hd : DimOK m
  · have h0 : (m.map Prod.fst).sum = 0 := h.resolve_left (not_not_intro hd)
    have hm : (m.map Prod.snd).map (fun a => ((0, a) : Mark)) = m := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id m]
      refine Multiset.map_congr rfl (fun x hx => ?_)
      have : x.1 = 0 := by
        have := Multiset.sum_eq_zero_iff.1 h0 x.1 (Multiset.mem_map_of_mem _ hx)
        exact this
      exact Prod.ext this.symm rfl
    have h1 := hZ.primary (m.map Prod.snd) (by rwa [hm])
    have h2 := genus0Theory_Zm.primary (m.map Prod.snd) (by rwa [hm])
    rw [hm] at h1 h2
    rw [h1, h2]
  · rw [hZ.vanishing m hd, genus0Theory_Zm.vanishing m hd]

lemma eq_Zm_list : ∀ (L : List Inst) (seen : List (Multiset Mark)),
    (∀ m ∈ seen, Z m = Zm m) → (∀ I ∈ L, I ∈ insts) → Closed seen L →
    ∀ I ∈ L, Z I.top = Zm I.top := by
  intro L
  induction L with
  | nil => simp
  | cons I L ih =>
    intro seen hseen hsub hc
    have hI : I ∈ insts := hsub I (List.mem_cons_self ..)
    have hmem : ∀ m : Multiset Mark,
        (¬ DimOK m ∨ (m.map Prod.fst).sum = 0 ∨ m ∈ seen) → Z m = Zm m := by
      intro m hm
      rcases hm with h | h | h
      · exact eq_Zm_primary hZ m (Or.inl h)
      · exact eq_Zm_primary hZ m (Or.inr h)
      · exact hseen m h
    have htop : Z I.top = Zm I.top := by
      rw [hZ.trr I hI, Zm_trr I hI]
      unfold trrRHS
      congr 1
      refine Multiset.map_congr rfl (fun J hJ => sum_congr rfl (fun b hb => ?_))
      rw [hmem _ (hc.1 J hJ b hb).1, hmem _ (hc.1 J hJ b hb).2]
    intro I' hI'
    rcases List.mem_cons.1 hI' with rfl | h
    · exact htop
    · refine ih (I.top :: seen) ?_ (fun J hJ => hsub J (List.mem_cons_of_mem _ hJ)) hc.2 I' h
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact htop
      · exact hseen m hm

/-- Every correlator at the top of a listed instance is determined by the hypotheses. -/
theorem eq_Zm_of_mem (m : Multiset Mark) (h : m ∈ insts.map Inst.top) : Z m = Zm m := by
  obtain ⟨I, hI, rfl⟩ := List.mem_map.1 h
  exact eq_Zm_list hZ insts [] (by simp) (fun _ h => h) insts_closed I hI

end

/-! ### The eight intersection numbers of each counterexample -/

/-- Markings `(eᵢ, aᵢ)` of the correlator with spin labels `a` and `ψ`-exponents `e`. -/
def marks {n : ℕ} (a e : Fin n → ℕ) : Multiset Mark := univ.val.map (fun i => (e i, a i))

def a₁ : Fin 7 → ℕ := ![2, 2, 2, 2, 2, 2, 4]
def a₂ : Fin 8 → ℕ := ![1, 3, 3, 3, 3, 3, 3, 3]

/-- Unit exponent vector `δᵢ`. -/
def δ {n : ℕ} (i : Fin n) : Fin n → ℕ := fun k => if k = i then 1 else 0

/-- `∫ W ψᵢψⱼ`, `∫ W ψᵢ κ₁`, `∫ W κ₁²`, `∫ W κ₂` written through correlators
(`κ_k = π_*ψ^{k+1}`; `π_*(ψ²ψ²) = κ₁² + κ₂`). -/
def Kpsi {n : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ) (i : Fin n) : ℚ :=
  Z ((2, 0) ::ₘ marks a (δ i))
def Kk2 {n : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ) : ℚ := Z ((3, 0) ::ₘ marks a 0)
def Kk11 {n : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ) : ℚ :=
  Z ((2, 0) ::ₘ (2, 0) ::ₘ marks a 0) - Kk2 Z a

def P₁ (i j : Fin 7) : ℚ :=
  if i = 6 then (if j = 6 then 7/36 else 1/2)
  else if j = 6 then 1/2 else if i = j then 1/3 else 5/6
def q₁ (i : Fin 7) : ℚ := if i = 6 then 25/18 else 20/9
def P₂ (i j : Fin 8) : ℚ :=
  if i = 0 then (if j = 0 then 115/216 else 95/108)
  else if j = 0 then 95/108 else if i = j then 59/216 else 55/108
def q₂ (i : Fin 8) : ℚ := if i = 0 then 65/18 else 115/54

set_option maxRecDepth 100000 in
lemma mem₁ : (∀ i j : Fin 7, marks a₁ (δ i + δ j) ∈ insts.map Inst.top ∧
      Zm (marks a₁ (δ i + δ j)) = P₁ i j) ∧
    (∀ i : Fin 7, ((2, 0) ::ₘ marks a₁ (δ i)) ∈ insts.map Inst.top ∧ Kpsi Zm a₁ i = q₁ i) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma mem₂ : (∀ i j : Fin 8, marks a₂ (δ i + δ j) ∈ insts.map Inst.top ∧
      Zm (marks a₂ (δ i + δ j)) = P₂ i j) ∧
    (∀ i : Fin 8, ((2, 0) ::ₘ marks a₂ (δ i)) ∈ insts.map Inst.top ∧ Kpsi Zm a₂ i = q₂ i) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma memk₁ : ((3, 0) ::ₘ marks a₁ 0) ∈ insts.map Inst.top ∧
    ((2, 0) ::ₘ (2, 0) ::ₘ marks a₁ 0) ∈ insts.map Inst.top ∧
    Kk2 Zm a₁ = 25/36 ∧ Kk11 Zm a₁ = 235/36 := by decide +kernel

set_option maxRecDepth 100000 in
lemma memk₂ : ((3, 0) ::ₘ marks a₂ 0) ∈ insts.map Inst.top ∧
    ((2, 0) ::ₘ (2, 0) ::ₘ marks a₂ 0) ∈ insts.map Inst.top ∧
    Kk2 Zm a₂ = 25/27 ∧ Kk11 Zm a₂ = 85/9 := by decide +kernel

/-- **The intersection numbers, counterexample 1** (`a = (2,2,2,2,2,2,4)`). -/
theorem numbers₁ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    (∀ i j, Z (marks a₁ (δ i + δ j)) = P₁ i j) ∧ (∀ i, Kpsi Z a₁ i = q₁ i) ∧
    Kk11 Z a₁ = 235/36 ∧ Kk2 Z a₁ = 25/36 := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_, ?_⟩
  · rw [eq_Zm_of_mem hZ _ (mem₁.1 i j).1, (mem₁.1 i j).2]
  · rw [Kpsi, eq_Zm_of_mem hZ _ (mem₁.2 i).1]; exact (mem₁.2 i).2
  · rw [Kk11, Kk2, eq_Zm_of_mem hZ _ memk₁.2.1, eq_Zm_of_mem hZ _ memk₁.1]; exact memk₁.2.2.2
  · rw [Kk2, eq_Zm_of_mem hZ _ memk₁.1]; exact memk₁.2.2.1

/-- **The intersection numbers, counterexample 2** (`a = (1,3,3,3,3,3,3,3)`). -/
theorem numbers₂ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    (∀ i j, Z (marks a₂ (δ i + δ j)) = P₂ i j) ∧ (∀ i, Kpsi Z a₂ i = q₂ i) ∧
    Kk11 Z a₂ = 85/9 ∧ Kk2 Z a₂ = 25/27 := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_, ?_⟩
  · rw [eq_Zm_of_mem hZ _ (mem₂.1 i j).1, (mem₂.1 i j).2]
  · rw [Kpsi, eq_Zm_of_mem hZ _ (mem₂.2 i).1]; exact (mem₂.2 i).2
  · rw [Kk11, Kk2, eq_Zm_of_mem hZ _ memk₂.2.1, eq_Zm_of_mem hZ _ memk₂.1]; exact memk₂.2.2.2
  · rw [Kk2, eq_Zm_of_mem hZ _ memk₂.1]; exact memk₂.2.2.1

end LiuWeiXuFull


namespace LiuWeiXuFull

open Finset Matrix MvPolynomial

/-! ## Part 3. Lorentzian polynomials (Brändén–Huh) -/

section Lorentzian

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `M`-convexity (exchange property) of a set of exponent vectors. -/
def MConvex (S : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ γ ∈ S, ∀ i, γ i < α i → ∃ j, α j < γ j ∧
    α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S ∧
    γ + Finsupp.single i 1 - Finsupp.single j 1 ∈ S

/-- The (constant) Hessian matrix of a quadratic form, over `ℝ`. -/
noncomputable def hessian (g : MvPolynomial σ ℚ) : Matrix σ σ ℝ :=
  Matrix.of fun i j => ((constantCoeff (pderiv i (pderiv j g)) : ℚ) : ℝ)

lemma pderiv_comm' (i j : σ) (g : MvPolynomial σ ℚ) :
    pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
  ext m
  simp only [coeff_pderiv, add_right_comm m (Finsupp.single i 1)]
  by_cases h : i = j
  · subst h; rfl
  · simp [Ne.symm h, h]
    ring

lemma hessian_isHermitian (g : MvPolynomial σ ℚ) : (hessian g).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun i j => ?_)
  simp only [hessian, of_apply, star_trivial]
  rw [pderiv_comm']

/-- Number of positive eigenvalues of a real symmetric matrix. -/
noncomputable def posEig {H : Matrix σ σ ℝ} (hH : H.IsHermitian) : ℕ :=
  (univ.filter (fun i => 0 < hH.eigenvalues i)).card

/-- `∂^β`. -/
noncomputable def dpow (β : σ →₀ ℕ) (g : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  β.toMultiset.toList.foldr (fun i h => pderiv i h) g

/-- **Lorentzian** polynomials of degree `d` (Brändén–Huh, Definition 2.1 / Theorem 2.25, the
criterion used in §2.1 of the paper): homogeneous of degree `d`, nonnegative coefficients,
`M`-convex support, and every Hessian of an order-`(d-2)` derivative has at most one positive
eigenvalue (for `d < 2` the last condition is automatically true). -/
def IsLorentzian (d : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  f.IsHomogeneous d ∧ (∀ α, 0 ≤ f.coeff α) ∧ MConvex f.support ∧
    ∀ β : σ →₀ ℕ, β.degree = d - 2 → posEig (hessian_isHermitian (dpow β f)) ≤ 1

/-- Two `H`-orthogonal vectors with positive squares force two positive eigenvalues. -/
theorem two_le_posEig {H : Matrix σ σ ℝ} (hH : H.IsHermitian) (u v : σ → ℝ)
    (hu : 0 < u ⬝ᵥ H *ᵥ u) (hv : 0 < v ⬝ᵥ H *ᵥ v) (huv : u ⬝ᵥ H *ᵥ v = 0) :
    2 ≤ posEig hH := by
  by_contra hcon
  have hle : (univ.filter (fun i => 0 < hH.eigenvalues i)).card ≤ 1 := by
    unfold posEig at hcon; omega
  have hsym : Hᵀ = H := by simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq
  have hvu : v ⬝ᵥ H *ᵥ u = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm, huv]
  set e : σ → σ → ℝ := fun i => ⇑(hH.eigenvectorBasis i) with he
  set co : (σ → ℝ) → σ → ℝ := fun z i => e i ⬝ᵥ z with hco
  have expand : ∀ z : σ → ℝ, z = ∑ i, co z i • e i := by
    intro z
    have h := hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 z)
    have h' := congrArg (fun w : EuclideanSpace ℝ σ => (WithLp.ofLp w)) h
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h'
    conv_lhs => rw [← h']
    refine sum_congr rfl (fun i _ => ?_)
    congr 1
    simp only [hco, he, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_comm _ _
  have quad : ∀ z : σ → ℝ, z ⬝ᵥ H *ᵥ z = ∑ i, hH.eigenvalues i * (co z i) ^ 2 := by
    intro z
    have h : H *ᵥ z = ∑ i, (co z i * hH.eigenvalues i) • e i := by
      conv_lhs => rw [expand z]
      rw [mulVec_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mulVec_smul, he, hH.mulVec_eigenvectorBasis, smul_smul]
    rw [h, dotProduct_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [dotProduct_smul, dotProduct_comm z]
    simp only [hco, smul_eq_mul]
    ring
  have key : ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      ∀ i, 0 < hH.eigenvalues i → x * co u i + y * co v i = 0 := by
    rcases (univ.filter (fun i => 0 < hH.eigenvalues i)).eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · refine ⟨1, 0, Or.inl one_ne_zero, fun i hi => ?_⟩
      have : i ∈ univ.filter (fun i => 0 < hH.eigenvalues i) := by simpa using hi
      rw [h0] at this; simp at this
    · have huniq : ∀ i, 0 < hH.eigenvalues i → i = k := fun i hi =>
        card_le_one.1 hle i (by simpa using hi) k hk
      by_cases h : co u k = 0 ∧ co v k = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, fun i hi => ?_⟩
        rw [huniq i hi, h.1]; ring
      · refine ⟨co v k, -co u k, ?_, fun i hi => ?_⟩
        · rcases not_and_or.1 h with h' | h'
          · exact Or.inr (neg_ne_zero.2 h')
          · exact Or.inl h'
        · rw [huniq i hi]; ring
  obtain ⟨x, y, hxy, hz⟩ := key
  have hneg : (x • u + y • v) ⬝ᵥ H *ᵥ (x • u + y • v) ≤ 0 := by
    rw [quad]
    refine sum_nonpos (fun i _ => ?_)
    have hc : co (x • u + y • v) i = x * co u i + y * co v i := by
      simp only [hco, dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hi : 0 < hH.eigenvalues i
    · rw [hc, hz i hi]; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (sq_nonneg _)
  have hexp : (x • u + y • v) ⬝ᵥ H *ᵥ (x • u + y • v)
      = x ^ 2 * (u ⬝ᵥ H *ᵥ u) + y ^ 2 * (v ⬝ᵥ H *ᵥ v) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, huv, hvu]
    ring
  rw [hexp] at hneg
  rcases hxy with h | h
  · have : 0 < x ^ 2 := by positivity
    have := mul_pos this hu
    have := mul_nonneg (sq_nonneg y) hv.le
    linarith
  · have : 0 < y ^ 2 := by positivity
    have := mul_pos this hv
    have := mul_nonneg (sq_nonneg x) hu.le
    linarith

/-- Sanity check that the definition is not empty: `0` is Lorentzian. -/
example : IsLorentzian 2 (0 : MvPolynomial σ ℚ) := by
  refine ⟨isHomogeneous_zero _ _ _, by simp, by simp [MConvex], fun β hβ => ?_⟩
  have h0 : β = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hβ
  subst h0
  have hz : hessian (dpow 0 (0 : MvPolynomial σ ℚ)) = 0 := by
    ext i j; simp [hessian, dpow]
  unfold posEig
  have : ∀ i, (hessian_isHermitian (dpow 0 (0 : MvPolynomial σ ℚ))).eigenvalues i = 0 := by
    intro i
    have := (hessian_isHermitian (dpow 0 (0 : MvPolynomial σ ℚ))).eigenvalues_eq_zero_iff.2 hz
    exact congrFun this i
  simp [this]

/-- Sanity check in the other direction: the nonzero polynomial `x_k²` is Lorentzian. -/
example (k : σ) : IsLorentzian 2 (X k ^ 2 : MvPolynomial σ ℚ) := by
  have hX : (X k ^ 2 : MvPolynomial σ ℚ) = monomial (Finsupp.single k 2) 1 := by
    rw [X_pow_eq_monomial]
  have hH : ∀ i j, hessian (X k ^ 2 : MvPolynomial σ ℚ) i j
      = if i = k ∧ j = k then 2 else 0 := by
    intro i j
    simp only [hessian, of_apply, pow_two, pderiv_mul, pderiv_X, map_add]
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp [hi, hj, Ne.symm, Pi.single_apply] <;> norm_num
  refine ⟨?_, ?_, ?_, fun β hβ => ?_⟩
  · exact (isHomogeneous_X _ _).pow 2
  · intro α
    rw [hX, coeff_monomial]; split <;> norm_num
  · have hs : (X k ^ 2 : MvPolynomial σ ℚ).support = {Finsupp.single k 2} := by
      classical
      rw [hX, support_monomial, if_neg one_ne_zero]
    intro α hα γ hγ i hi
    rw [hs, mem_singleton] at hα hγ
    subst hα hγ
    exact absurd hi (lt_irrefl _)
  · have h0 : β = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hβ
    subst h0
    have hd : dpow 0 (X k ^ 2 : MvPolynomial σ ℚ) = X k ^ 2 := by simp [dpow]
    set h := hessian_isHermitian (dpow 0 (X k ^ 2 : MvPolynomial σ ℚ))
    refine card_le_one.2 (fun i hi j hj => ?_)
    by_contra hij
    have quad : ∀ x y : σ → ℝ, x ⬝ᵥ hessian (dpow 0 (X k ^ 2 : MvPolynomial σ ℚ)) *ᵥ y
        = 2 * x k * y k := by
      intro x y
      rw [hd]
      simp only [dotProduct, mulVec, hH, ite_and, ite_mul, zero_mul, sum_ite_irrel,
        sum_ite_eq', mem_univ, if_true, sum_const_zero, mul_ite, mul_zero]
      ring
    have orth : ∀ a b : σ, ⇑(h.eigenvectorBasis a) ⬝ᵥ
        hessian (dpow 0 (X k ^ 2 : MvPolynomial σ ℚ)) *ᵥ ⇑(h.eigenvectorBasis b)
          = h.eigenvalues b * (if a = b then 1 else 0) := by
      intro a b
      rw [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
      congr 1
      have := orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal b a
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
      simpa [eq_comm] using this
    have pos : ∀ a, 0 < h.eigenvalues a → ⇑(h.eigenvectorBasis a) k ≠ 0 := by
      intro a ha h0
      have := orth a a
      rw [quad, h0, if_pos rfl] at this
      linarith
    have hz := orth i j
    rw [quad, if_neg hij, mul_zero] at hz
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pos i (by simpa using hi)))
      (pos j (by simpa using hj)) hz

end Lorentzian

/-! ## Part 4. The polynomial `F` of eq. (1.1) and the counterexamples -/

/-- `∫ W ψ^e ∏ κ_{k}` for the multiset `ks` of the nonzero `κ`-indices.  Only `|ks| ≤ 2` is
defined; nothing else occurs in total degree `2`. -/
def baseInt (Z : Multiset Mark → ℚ) (m : Multiset Mark) (ks : Multiset ℕ) : ℚ :=
  match ks.sort (· ≤ ·) with
  | [] => Z m
  | [k] => Z ((k + 1, 0) ::ₘ m)
  | [k, l] => Z ((k + 1, 0) ::ₘ (l + 1, 0) ::ₘ m) - Z ((k + l + 1, 0) ::ₘ m)
  | _ => 0

/-- `I(e, k)` of eq. (1.1) with `g = 0`, `ℓ = 0`: each `κ₀` is the scalar `κ₀ = 2g-2+n = n-2`. -/
def Iint {n s : ℕ} (Z : Multiset Mark → ℚ) (a e : Fin n → ℕ) (k : Fin s → ℕ) : ℚ :=
  ((n : ℚ) - 2) ^ (univ.filter (fun u => k u = 0)).card *
    baseInt Z (marks a e) ((univ.val.map k).filter (· ≠ 0))

/-- `F_{0,a;s,0}` of eq. (1.1): variables `inl i = xᵢ`, `inr u = y_u`; degree `d = 2`. -/
noncomputable def F {n : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ) (s : ℕ) :
    MvPolynomial (Fin n ⊕ Fin s) ℚ :=
  ∑ α ∈ (univ : Finset (Fin n ⊕ Fin s)).finsuppAntidiag 2,
    monomial α (Iint Z a (fun i => α (Sum.inl i)) (fun u => α (Sum.inr u))
      / ∏ v, ((α v).factorial : ℚ))

variable {n s : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ)

lemma coeff_F (α : Fin n ⊕ Fin s →₀ ℕ) (h : α.degree = 2) :
    (F Z a s).coeff α = Iint Z a (fun i => α (Sum.inl i)) (fun u => α (Sum.inr u))
      / ∏ v, ((α v).factorial : ℚ) := by
  have hmem : α ∈ (univ : Finset (Fin n ⊕ Fin s)).finsuppAntidiag 2 := by
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    rw [← h, Finsupp.degree_eq_sum]
  unfold F
  rw [coeff_sum, sum_eq_single α]
  · rw [coeff_monomial, if_pos rfl]
  · intro β _ hβ; rw [coeff_monomial, if_neg hβ]
  · intro h'; exact absurd hmem h'

lemma F_isHomogeneous : (F Z a s).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ (fun α hα => ?_)
  refine isHomogeneous_monomial _ ?_
  rw [mem_finsuppAntidiag] at hα
  rw [Finsupp.degree_eq_sum]
  exact hα.1

/-- The Hessian of `F` has the intersection numbers `I(εᵥ + ε_w)` as entries. -/
lemma hessian_F (v w : Fin n ⊕ Fin s) :
    hessian (F Z a s) v w =
      ((Iint Z a (fun i => (Finsupp.single v 1 + Finsupp.single w 1 : Fin n ⊕ Fin s →₀ ℕ) (Sum.inl i))
        (fun u => (Finsupp.single v 1 + Finsupp.single w 1 : Fin n ⊕ Fin s →₀ ℕ) (Sum.inr u))
          : ℚ) : ℝ) := by
  set α : Fin n ⊕ Fin s →₀ ℕ := Finsupp.single v 1 + Finsupp.single w 1 with hα
  have hdeg : α.degree = 2 := by
    rw [hα, map_add, Finsupp.degree_single, Finsupp.degree_single]
  simp only [hessian, of_apply]
  congr 1
  rw [constantCoeff_eq, coeff_pderiv, coeff_pderiv, zero_add, ← hα, coeff_F Z a α hdeg]
  have hfac : ∏ x, ((α x).factorial : ℚ) = ((Finsupp.single v 1 w : ℕ) : ℚ) + 1 := by
    by_cases h : v = w
    · subst h
      rw [prod_eq_single v]
      · simp [hα, one_add_one_eq_two]
      · intro x _ hx; simp [hα, hx.symm]
      · simp
    · rw [prod_eq_one]
      · simp [h]
      · intro x _
        have : α x ≤ 1 := by
          simp only [hα, Finsupp.add_apply, Finsupp.single_apply]
          split <;> split <;> simp_all
        rw [Nat.factorial_eq_one.2 this, Nat.cast_one]
  rw [hfac]
  have hne : ((Finsupp.single v 1 w : ℕ) : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  rw [div_mul_cancel₀ _ hne]
  simp

end LiuWeiXuFull

namespace LiuWeiXuFull

open Finset Matrix MvPolynomial

variable {n : ℕ}

/-! ## Part 5. The block form of the Hessian and the theorems -/

lemma filter_map_eq {s : ℕ} (k : Fin s → ℕ) :
    (univ.val.map k).filter (· ≠ 0) = (univ.filter (fun u => k u ≠ 0)).val.map k := by
  rw [Multiset.filter_map, filter_val]; rfl

lemma card_zero_add {s : ℕ} (k : Fin s → ℕ) :
    (univ.filter (fun u => k u = 0)).card + (univ.filter (fun u => k u ≠ 0)).card = s := by
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- `I(e, 0)`. -/
lemma Iint_zero {s : ℕ} (Z : Multiset Mark → ℚ) (a e : Fin n → ℕ) :
    Iint Z a e (0 : Fin s → ℕ) = ((n : ℚ) - 2) ^ s * Z (marks a e) := by
  have h : ((univ : Finset (Fin s)).val.map (0 : Fin s → ℕ)).filter (· ≠ 0) = 0 := by
    rw [filter_map_eq]; simp
  unfold Iint baseInt
  rw [h]
  simp

/-- `I(e, k)` when `k` has one nonzero entry `c` at `u`. -/
lemma Iint_one {t : ℕ} (Z : Multiset Mark → ℚ) (a e : Fin n → ℕ) (k : Fin (t + 1) → ℕ)
    (u : Fin (t + 1)) (c : ℕ) (hc : c ≠ 0) (hk : ∀ w, k w = if w = u then c else 0) :
    Iint Z a e k = ((n : ℚ) - 2) ^ t * Z ((c + 1, 0) ::ₘ marks a e) := by
  have hne : univ.filter (fun w => k w ≠ 0) = {u} := by
    ext w; by_cases h : w = u <;> simp [hk, h, hc]
  have hz : (univ.filter (fun w => k w = 0)).card = t := by
    have := card_zero_add k
    rw [hne, card_singleton] at this; omega
  have hm : (univ.val.map k).filter (· ≠ 0) = {c} := by
    rw [filter_map_eq, hne]; simp [hk]
  unfold Iint baseInt
  rw [hz, hm, Multiset.sort_singleton]

/-- `I(e, k)` when `k = 1` at two distinct places. -/
lemma Iint_two {t : ℕ} (Z : Multiset Mark → ℚ) (a e : Fin n → ℕ) (k : Fin (t + 2) → ℕ)
    (u v : Fin (t + 2)) (huv : u ≠ v) (hk : ∀ w, k w = if w = u ∨ w = v then 1 else 0) :
    Iint Z a e k = ((n : ℚ) - 2) ^ t *
      (Z ((2, 0) ::ₘ (2, 0) ::ₘ marks a e) - Z ((3, 0) ::ₘ marks a e)) := by
  have hne : univ.filter (fun w => k w ≠ 0) = {u, v} := by
    ext w; by_cases h : w = u <;> by_cases h' : w = v <;> simp [hk, h, h']
  have hz : (univ.filter (fun w => k w = 0)).card = t := by
    have := card_zero_add k
    rw [hne, card_pair huv] at this; omega
  have hm : (univ.val.map k).filter (· ≠ 0) = {1, 1} := by
    rw [filter_map_eq, hne, insert_val_of_notMem (by simpa using huv)]
    simp [hk]
  have hs : ({1, 1} : Multiset ℕ).sort (· ≤ ·) = [1, 1] := by
    rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  unfold Iint baseInt
  rw [hz, hm, hs]

/-- The bilinear form of the Hessian on vectors constant on the `y`-variables. -/
theorem blockForm {t : ℕ} (Z : Multiset Mark → ℚ) (a : Fin n → ℕ) (P : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (Q R : ℚ)
    (hP : ∀ i j, Z (marks a (δ i + δ j)) = P i j) (hq : ∀ i, Kpsi Z a i = q i)
    (hQ : Kk11 Z a = Q) (hR : Kk2 Z a = R)
    (x x' : Fin n → ℝ) (g g' : ℝ) :
    (Sum.elim x (fun _ : Fin (t + 2) => g / (t + 2))) ⬝ᵥ
        hessian (F Z a (t + 2)) *ᵥ (Sum.elim x' (fun _ : Fin (t + 2) => g' / (t + 2)))
      = ((n : ℝ) - 2) ^ t *
        (((n : ℝ) - 2) ^ 2 * (∑ i, ∑ j, x i * (P i j : ℝ) * x' j)
          + ((n : ℝ) - 2) * g' * (∑ i, (q i : ℝ) * x i)
          + ((n : ℝ) - 2) * g * (∑ i, (q i : ℝ) * x' i)
          + g * g' * ((Q : ℝ) + (((n : ℝ) - 2) * (R : ℝ) - (Q : ℝ)) / (t + 2))) := by
  set K : ℝ := (n : ℝ) - 2 with hK
  have hcast : (((n : ℚ) - 2 : ℚ) : ℝ) = K := by rw [hK]; push_cast; ring
  have hxx : ∀ i j, hessian (F Z a (t + 2)) (Sum.inl i) (Sum.inl j)
      = K ^ (t + 2) * (P i j : ℝ) := by
    intro i j
    rw [hessian_F]
    have he : (fun i' => (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 :
        Fin n ⊕ Fin (t + 2) →₀ ℕ) (Sum.inl i')) = δ i + δ j := by
      funext k; simp [δ, Finsupp.single_apply, eq_comm]
    have hk : (fun u => (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inl j) 1 :
        Fin n ⊕ Fin (t + 2) →₀ ℕ) (Sum.inr u)) = 0 := by
      funext k; simp
    rw [he, hk, Iint_zero, hP, Rat.cast_mul, Rat.cast_pow, hcast]
  have hxy : ∀ i u, hessian (F Z a (t + 2)) (Sum.inl i) (Sum.inr u)
      = K ^ (t + 1) * (q i : ℝ) := by
    intro i u
    rw [hessian_F]
    have he : (fun i' => (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr u) 1 :
        Fin n ⊕ Fin (t + 2) →₀ ℕ) (Sum.inl i')) = δ i := by
      funext k; simp [δ, Finsupp.single_apply, eq_comm]
    rw [he, Iint_one (t := t + 1) Z a (δ i) _ u 1 one_ne_zero
      (fun w => by simp [Finsupp.single_apply, eq_comm]), Rat.cast_mul, Rat.cast_pow, hcast,
      ← hq i]
    rfl
  have hyx : ∀ i u, hessian (F Z a (t + 2)) (Sum.inr u) (Sum.inl i)
      = K ^ (t + 1) * (q i : ℝ) := by
    intro i u
    rw [← hxy i u]
    exact (hessian_isHermitian _).apply _ _
  have hyy : ∀ u v, hessian (F Z a (t + 2)) (Sum.inr u) (Sum.inr v)
      = K ^ t * (Q : ℝ) + (if u = v then K ^ t * (K * R - Q) else 0) := by
    intro u v
    rw [hessian_F]
    have he : (fun i' => (Finsupp.single (Sum.inr u) 1 + Finsupp.single (Sum.inr v) 1 :
        Fin n ⊕ Fin (t + 2) →₀ ℕ) (Sum.inl i')) = 0 := by
      funext k; simp
    rw [he]
    by_cases h : u = v
    · subst h
      rw [Iint_one (t := t + 1) Z a 0 _ u 2 two_ne_zero
        (fun w => by
          by_cases hw : w = u
          · subst hw; simp
          · simp [hw, Ne.symm hw])]
      have hR' : Z ((2 + 1, 0) ::ₘ marks a 0) = R := hR
      rw [hR', if_pos rfl, Rat.cast_mul, Rat.cast_pow, hcast]
      ring
    · rw [Iint_two (t := t) Z a 0 _ u v h
        (fun w => by
          by_cases hu : w = u
          · subst hu; simp [h, Ne.symm h]
          · by_cases hv : w = v
            · subst hv; simp [hu, Ne.symm hu]
            · simp [hu, hv, Ne.symm hu, Ne.symm hv])]
      have hQ' : Z ((2, 0) ::ₘ (2, 0) ::ₘ marks a 0) - Z ((3, 0) ::ₘ marks a 0) = Q := hQ
      rw [hQ', if_neg h, add_zero, Rat.cast_mul, Rat.cast_pow, hcast]
  have hs : ((t : ℝ) + 2) ≠ 0 := by positivity
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [hxx, hxy, hyx, hyy, mul_add, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : ∑ i, x i * ∑ j, K ^ (t + 2) * (P i j : ℝ) * x' j
      = K ^ (t + 2) * ∑ i, ∑ j, x i * (P i j : ℝ) * x' j := by
    simp only [mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have e2 : ∑ i, x i * (((t + 2 : ℕ) : ℝ) * (K ^ (t + 1) * (q i : ℝ) * (g' / (t + 2))))
      = K ^ (t + 1) * g' * ∑ i, (q i : ℝ) * x i := by
    simp only [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    push_cast; field_simp
  have e3 : ∑ j, K ^ (t + 1) * (q j : ℝ) * x' j
      = K ^ (t + 1) * ∑ i, (q i : ℝ) * x' i := by
    simp only [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  rw [e1, e2, e3]
  push_cast
  field_simp
  ring

/-- Non-Lorentzian and nonzero from two orthogonal positive vectors. -/
lemma conclude {σ : Type*} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ ℚ)
    (u v : σ → ℝ) (hu : 0 < u ⬝ᵥ hessian f *ᵥ u) (hv : 0 < v ⬝ᵥ hessian f *ᵥ v)
    (huv : u ⬝ᵥ hessian f *ᵥ v = 0) :
    2 ≤ posEig (hessian_isHermitian f) ∧ f ≠ 0 ∧ ¬ IsLorentzian 2 f := by
  have h2 := two_le_posEig (hessian_isHermitian f) u v hu hv huv
  refine ⟨h2, ?_, ?_⟩
  · intro h
    have : hessian f = 0 := by
      subst h; ext i j; simp [hessian]
    rw [this] at hu; simp at hu
  · intro h
    have h1 := h.2.2.2 0 (by simp)
    have hd : dpow 0 f = f := by simp [dpow]
    simp only [hd] at h1
    omega

/-- **Counterexample 1**: `r = 6`, `g = 0`, `a = (2,2,2,2,2,2,4)`, every `s ≥ 595`. -/
theorem counterexample₁ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) (s : ℕ) (hs : 595 ≤ s) :
    2 ≤ posEig (hessian_isHermitian (F Z a₁ s)) ∧ F Z a₁ s ≠ 0 ∧
      ¬ IsLorentzian 2 (F Z a₁ s) := by
  obtain ⟨hP, hq, hQ, hR⟩ := numbers₁ hZ
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have ht : (595 : ℝ) ≤ (t : ℝ) + 2 := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have B := blockForm (t := t) Z a₁ P₁ q₁ (235/36) (25/36) hP hq hQ hR
  set xv : ℝ → ℝ → Fin 7 → ℝ := fun α β i => if i = 6 then β / 5 else α / 5 with hxv
  set V : ℝ → ℝ → ℝ → Fin 7 ⊕ Fin (t + 2) → ℝ :=
    fun α β γ => Sum.elim (xv α β) (fun _ => γ / (t + 2)) with hV
  have G : ∀ α β γ α' β' γ' : ℝ, V α β γ ⬝ᵥ hessian (F Z a₁ (t + 2)) *ᵥ V α' β' γ'
      = 5 ^ t * (27 * α * α' + 3 * (α * β' + β * α') + 40/3 * (α * γ' + γ * α')
          + 7/36 * β * β' + 25/18 * (β * γ' + γ * β')
          + (235/36 - 55 / (18 * ((t : ℝ) + 2))) * γ * γ') := by
    intro α β γ α' β' γ'
    have h7 : (6 : Fin 7) = Fin.last 6 := rfl
    rw [hV]
    simp only
    rw [B]
    have h5 : ((7 : ℕ) : ℝ) - 2 = 5 := by norm_num
    rw [h5]
    congr 1
    simp only [hxv, Fin.sum_univ_seven, P₁, q₁, Fin.reduceEq, if_true, if_false]
    push_cast
    field_simp
    ring
  refine conclude _ (V 1 0 0) (V 13487 21417 (-32130)) ?_ ?_ ?_
  · rw [G]
    refine mul_pos (by positivity) ?_
    norm_num
  · rw [G]
    refine mul_pos (by positivity) ?_
    have h : 55 / (18 * ((t : ℝ) + 2)) ≤ 55 / (18 * 595) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    generalize 55 / (18 * ((t : ℝ) + 2)) = y at h ⊢
    norm_num at h ⊢
    linarith
  · rw [G]
    ring

/-- **Counterexample 2**: `r = 6`, `g = 0`, `a = (1,3,3,3,3,3,3,3)`, every `s ≥ 714`. -/
theorem counterexample₂ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) (s : ℕ) (hs : 714 ≤ s) :
    2 ≤ posEig (hessian_isHermitian (F Z a₂ s)) ∧ F Z a₂ s ≠ 0 ∧
      ¬ IsLorentzian 2 (F Z a₂ s) := by
  obtain ⟨hP, hq, hQ, hR⟩ := numbers₂ hZ
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have ht : (714 : ℝ) ≤ (t : ℝ) + 2 := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have B := blockForm (t := t) Z a₂ P₂ q₂ (85/9) (25/27) hP hq hQ hR
  set xv : ℝ → ℝ → Fin 8 → ℝ := fun α β i => if i = 0 then β / 6 else α / 6 with hxv
  set V : ℝ → ℝ → ℝ → Fin 8 ⊕ Fin (t + 2) → ℝ :=
    fun α β γ => Sum.elim (xv α β) (fun _ => γ / (t + 2)) with hV
  have G : ∀ α β γ α' β' γ' : ℝ, V α β γ ⬝ᵥ hessian (F Z a₂ (t + 2)) *ᵥ V α' β' γ'
      = 6 ^ t * (5033/216 * α * α' + 665/108 * (α * β' + β * α')
          + 805/54 * (α * γ' + γ * α') + 115/216 * β * β' + 65/18 * (β * γ' + γ * β')
          + (85/9 - 35 / (9 * ((t : ℝ) + 2))) * γ * γ') := by
    intro α β γ α' β' γ'
    rw [hV]
    simp only
    rw [B]
    have h6 : ((8 : ℕ) : ℝ) - 2 = 6 := by norm_num
    rw [h6]
    congr 1
    simp only [hxv, Fin.sum_univ_eight, P₂, q₂, Fin.reduceEq, if_true, if_false]
    push_cast
    field_simp
    ring
  refine conclude _ (V 1 0 0) (V 24290 12993 (-43333)) ?_ ?_ ?_
  · rw [G]
    refine mul_pos (by positivity) ?_
    norm_num
  · rw [G]
    refine mul_pos (by positivity) ?_
    have h : 35 / (9 * ((t : ℝ) + 2)) ≤ 35 / (9 * 714) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    generalize 35 / (9 * ((t : ℝ) + 2)) = y at h ⊢
    norm_num at h ⊢
    linarith
  · rw [G]
    ring

/-- **The instance of Conjecture 1.1 at `a = (2,2,2,2,2,2,4)` is false** ("Lorentzian or
identically zero for every `s`"). -/
theorem conjecture_false₁ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    ¬ ∀ s : ℕ, IsLorentzian 2 (F Z a₁ s) ∨ F Z a₁ s = 0 := by
  intro h
  obtain ⟨-, h0, hL⟩ := counterexample₁ hZ 595 le_rfl
  exact (h 595).elim hL h0

theorem conjecture_false₂ {Z : Multiset Mark → ℚ} (hZ : Genus0Theory Z) :
    ¬ ∀ s : ℕ, IsLorentzian 2 (F Z a₂ s) ∨ F Z a₂ s = 0 := by
  intro h
  obtain ⟨-, h0, hL⟩ := counterexample₂ hZ 714 le_rfl
  exact (h 714).elim hL h0

/-- **Non-vacuity**: the hypotheses hold for the explicit function `Zm`, so the conclusions are
about an existing polynomial. -/
example : ∃ Z, Genus0Theory Z ∧ F Z a₁ 595 ≠ 0 ∧ ¬ IsLorentzian 2 (F Z a₁ 595) :=
  ⟨Zm, genus0Theory_Zm, (counterexample₁ genus0Theory_Zm 595 le_rfl).2⟩

/-- The degrees are the ones claimed: `c = 2`, `d = 2` and `c = 3`, `d = 2`. -/
example : (∑ i, a₁ i) = (6 - 2) + 6 * 2 ∧ (∑ i, a₂ i) = (6 - 2) + 6 * 3 := by decide

#print axioms finrank_invariants
#print axioms ppz_eq_finrank
#print axioms Genus0Theory.of_full
#print axioms eq_Zm_of_mem
#print axioms blockForm
#print axioms genus0Theory_Zm
#print axioms numbers₁
#print axioms numbers₂
#print axioms F_isHomogeneous
#print axioms hessian_F
#print axioms two_le_posEig
#print axioms counterexample₁
#print axioms counterexample₂
#print axioms conjecture_false₁
#print axioms conjecture_false₂

end LiuWeiXuFull
