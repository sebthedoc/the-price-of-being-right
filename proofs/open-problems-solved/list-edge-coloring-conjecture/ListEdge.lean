import Mathlib

/-!
# Formalisation of the flagship result of `list-edge-coloring-gp`

Part A: `PROOF_OMEGA.md`, Theorem 1 (`ListEdge.theorem1`).
Part B: `PROOF_OMEGA.md`, Corollary 2 (`ListEdge.corollary2`).
See `STATEMENT.md` for what is and is not covered.
-/

namespace ListEdge

open Finset MvPolynomial Matrix

/-! ## Statement -/

/-- The `i`-th smallest (`i = 0, 1, ...`) element of `{0, ..., p-1} \ {0, a}`, for `1 ≤ a < p`
(see `keep_strictMono` and `range_keep`). -/
def keep (a i : ℕ) : ℕ := if i + 1 < a then i + 1 else i + 2

/-- `W(a, b)` of `PROOF_OMEGA.md`: a bijection `φ : F_p \ {0,a} → F_p \ {0,b}` is written as
`φ (keep a i) = keep b (σ i)` with `σ` a permutation of the `p - 2` positions, so that `sgn φ`
with respect to the increasing orders is `sign σ`. The sum runs over those `φ` whose differences
`φ u - u` are pairwise distinct mod `p`. -/
def W (p a b : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (p - 2)),
    if Function.Injective (fun i : Fin (p - 2) => (keep b (σ i) : ZMod p) - (keep a i : ZMod p))
    then (Equiv.Perm.sign σ : ℤ) else 0

/-- `Ω_p = W(1,1)`. -/
def Omega (p : ℕ) : ℤ := W p 1 1

theorem keep_strictMono (a : ℕ) : StrictMono (keep a) := by
  intro i j h
  unfold keep
  split_ifs <;> omega

theorem range_keep {p a : ℕ} (ha : 1 ≤ a) (hap : a < p) :
    Set.range (fun i : Fin (p - 2) => keep a i) = {u | u < p ∧ u ≠ 0 ∧ u ≠ a} := by
  ext u
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    simp only [keep]
    split_ifs <;> omega
  · rintro ⟨h1, h2, h3⟩
    by_cases h : u < a
    · refine ⟨⟨u - 1, by omega⟩, ?_⟩
      simp only [keep]
      split_ifs <;> omega
    · refine ⟨⟨u - 2, by omega⟩, ?_⟩
      simp only [keep]
      split_ifs <;> omega

/-! ## The squarefree coefficient -/

section Coeff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exponent vector of `∏_v x_v`. -/
noncomputable def allOne (V : Type*) [Fintype V] : V →₀ ℕ := Finsupp.equivFunOnFinite.symm 1

@[simp] theorem allOne_apply (v : V) : allOne V v = 1 := rfl

theorem sum_single_eq_allOne_iff {ι : Type*} [Fintype ι] (f : ι → V) :
    (∑ i, Finsupp.single (f i) 1) = allOne V ↔ Function.Bijective f := by
  have key : ∀ v, (∑ i, Finsupp.single (f i) 1) v = #{i | f i = v} := by
    intro v
    rw [Finsupp.finsetSum_apply, card_filter]
    exact sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  constructor
  · intro h
    have h1 : ∀ v, #{i | f i = v} = 1 := fun v => by rw [← key, h, allOne_apply]
    rw [Function.bijective_iff_existsUnique]
    intro v
    obtain ⟨i, hi⟩ := card_eq_one.1 (h1 v)
    have hmem : ∀ j, f j = v ↔ j = i := fun j => by
      have := Finset.ext_iff.1 hi j
      simpa using this
    exact ⟨i, (hmem i).2 rfl, fun j hj => (hmem j).1 hj⟩
  · intro h
    ext v
    rw [key, allOne_apply, card_eq_one]
    obtain ⟨i, hi, hu⟩ := (Function.bijective_iff_existsUnique f).1 h v
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu j, fun e => e ▸ hi⟩

/-- The coefficient of `∏ x_v` in a product of `|ι|` linear forms is a permanent. -/
theorem coeff_allOne_prod {K : Type*} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → V → K) :
    (∏ i, ∑ d, C (a i d) * X d).coeff (allOne V) = ∑ σ : ι ≃ V, ∏ i, a i (σ i) := by
  rw [Fintype.prod_sum, coeff_sum]
  have h1 : ∀ f : ι → V, (∏ i, C (a i (f i)) * X (f i) : MvPolynomial V K).coeff (allOne V)
      = if Function.Bijective f then ∏ i, a i (f i) else 0 := by
    intro f
    have h2 : (∏ i, X (f i) : MvPolynomial V K)
        = monomial (∑ i, Finsupp.single (f i) 1) 1 := by
      rw [monomial_sum_one]
      rfl
    rw [prod_mul_distrib, ← map_prod, coeff_C_mul, h2, coeff_monomial]
    simp only [sum_single_eq_allOne_iff, mul_ite, mul_one, mul_zero]
  simp only [h1]
  rw [← sum_filter]
  refine (sum_bij (fun (σ : ι ≃ V) _ => (σ : ι → V)) ?_ ?_ ?_ ?_).symm
  · intro σ _
    simp [σ.bijective]
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (by simpa using hf), mem_univ _, rfl⟩
  · intro σ _
    rfl

theorem coeff_allOne_rename {K : Type*} [CommRing K] (e : V ≃ V) (q : MvPolynomial V K) :
    (rename e q).coeff (allOne V) = q.coeff (allOne V) := by
  have h : Finsupp.mapDomain e (allOne V) = allOne V := by
    ext v
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  conv_lhs => rw [← h]
  rw [coeff_rename_mapDomain _ e.injective]

theorem coeff_single_add_single_sq {K : Type*} [CommRing K] {c c' : V} (h : c ≠ c') :
    ((∑ d : V, X d) ^ 2 : MvPolynomial V K).coeff (Finsupp.single c 1 + Finsupp.single c' 1) = 2 := by
  have h1 : ∀ x y : V, (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ)
      = Finsupp.single c 1 + Finsupp.single c' 1 ↔ (x = c ∧ y = c') ∨ (x = c' ∧ y = c) := by
    intro x y
    constructor
    · intro e
      rcases (Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero).1 e with
        h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'.2
      · omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  have h2 : ∀ x y : V, (X x * X y : MvPolynomial V K).coeff (Finsupp.single c 1 + Finsupp.single c' 1)
      = (if x = c ∧ y = c' then 1 else 0) + (if x = c' ∧ y = c then 1 else 0) := by
    intro x y
    rw [show (X x * X y : MvPolynomial V K)
        = monomial (Finsupp.single x 1 + Finsupp.single y 1) 1 by
      simp [X, monomial_mul], coeff_monomial]
    simp only [h1]
    by_cases hA : x = c ∧ y = c'
    · have hB : ¬(x = c' ∧ y = c) := fun hB => h (hA.1.symm.trans hB.1)
      simp [hA, h]
    · simp [hA]
  rw [sq, sum_mul_sum, coeff_sum]
  simp only [coeff_sum, h2, sum_add_distrib, ite_and]
  simp [one_add_one_eq_two]

/-- `[∏ x] (s² · ∏_i x_{d i})` is `2` if the `d i` are distinct and `0` otherwise, when the
number of indices is `|V| - 2`. -/
theorem coeff_allOne_sq_mul_prod {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι + 2 = Fintype.card V) (d : ι → V) :
    ((∑ v : V, X v) ^ 2 * ∏ i, X (d i) : MvPolynomial V K).coeff (allOne V)
      = if Function.Injective d then 2 else 0 := by
  have h2 : (∏ i, X (d i) : MvPolynomial V K) = monomial (∑ i, Finsupp.single (d i) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  rw [h2, coeff_mul_monomial', mul_one]
  have hle : (∑ i, Finsupp.single (d i) 1) ≤ allOne V ↔ Function.Injective d := by
    classical
    have key : ∀ v, (∑ i, Finsupp.single (d i) 1) v = #{i | d i = v} := by
      intro v
      rw [Finsupp.finsetSum_apply, card_filter]
      exact sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
    constructor
    · intro h i j hij
      have := h (d i)
      rw [key, allOne_apply, card_le_one] at this
      exact this i (by simp) j (by simp [hij])
    · intro h v
      rw [key, allOne_apply, card_le_one]
      intro i hi j hj
      simp only [mem_filter, mem_univ, true_and] at hi hj
      exact h (hi.trans hj.symm)
  simp only [hle]
  split_ifs with hd
  swap
  · rfl
  have hc : #(univ \ univ.image d) = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hd, card_univ, card_univ]
    omega
  obtain ⟨c, c', hne, hcc⟩ := card_eq_two.1 hc
  have hsub : allOne V - ∑ i, Finsupp.single (d i) 1
      = Finsupp.single c 1 + Finsupp.single c' 1 := by
    ext v
    rw [Finsupp.tsub_apply, Finsupp.add_apply, allOne_apply, Finsupp.finsetSum_apply]
    have hv : (∑ i, Finsupp.single (d i) 1 v : ℕ) = if v ∈ univ.image d then 1 else 0 := by
      split_ifs with hm
      · obtain ⟨i, _, rfl⟩ := mem_image.1 hm
        rw [sum_eq_single i]
        · simp
        · intro j _ hj
          exact Finsupp.single_eq_of_ne fun e => hj (hd e.symm)
        · simp
      · exact sum_eq_zero fun i _ =>
          Finsupp.single_eq_of_ne fun e => hm (mem_image.2 ⟨i, mem_univ _, e.symm⟩)
    rw [hv]
    have hmem : v ∉ univ.image d ↔ v = c ∨ v = c' := by
      have := Finset.ext_iff.1 hcc v
      simpa [-mem_image] using this
    by_cases hm : v ∈ univ.image d
    · have h' : ¬(v = c ∨ v = c') := fun h => (hmem.2 h) hm
      rw [not_or] at h'
      rw [if_pos hm, Finsupp.single_eq_of_ne h'.1, Finsupp.single_eq_of_ne h'.2]
      rfl
    · rw [if_neg hm]
      rcases hmem.1 hm with rfl | rfl
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
        rfl
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
  rw [hsub, coeff_single_add_single_sq hne]

end Coeff

/-! ## Theorem 1 -/

section Main

variable {p : ℕ} [Fact p.Prime]

/-- `ω^t`, `ω = exp(2πi/p)`. -/
noncomputable abbrev ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar

abbrev R (p : ℕ) := MvPolynomial (ZMod p) ℂ

/-- `λ_k = ∑_d ω^{kd} x_d`. -/
noncomputable def lam (k : ZMod p) : R p := ∑ d, C (ψ (k * d)) * X d

theorem psi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) :=
  map_prod (ψ (p := p)).toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

theorem lam_zero : lam (0 : ZMod p) = ∑ d, X d := by
  simp [lam]

theorem lam_ne_zero (k : ZMod p) : lam k ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff (Finsupp.single 0 1)) h
  simp [lam, coeff_sum, coeff_X', Finsupp.single_left_inj] at this

theorem rename_add_lam (j : ZMod p) :
    rename (Equiv.addRight 1) (lam j) = C (ψ (-j)) * lam j := by
  unfold lam
  rw [map_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun d => ?_
  simp only [map_mul, rename_C, rename_X, Equiv.coe_addRight]
  rw [← mul_assoc, ← map_mul, ← AddChar.map_add_eq_mul]
  congr 3
  ring

theorem rename_mul_lam (j : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    rename (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)) (lam j) = lam (c * j) := by
  unfold lam
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)) _ _ fun d => ?_
  simp only [map_mul, rename_C, rename_X, Equiv.mulLeft₀_apply]
  congr 3
  field_simp

/-- `∏_{j ∉ {k,l}} λ_j`. -/
noncomputable def Pi2 (k l : ZMod p) : R p := ∏ j ∈ univ \ {k, l}, lam j

/-- `A_{k,l}`. -/
noncomputable def A (k l : ZMod p) : ℂ := (lam 0 ^ 2 * Pi2 k l).coeff (allOne (ZMod p))

theorem sum_zmod_eq_zero (hp : p ≠ 2) : ∑ j : ZMod p, j = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h : ∑ j : ZMod p, j = -∑ j : ZMod p, j := by
    rw [← sum_neg_distrib]
    exact (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun _ => rfl).symm
  have : (2 : ZMod p) * ∑ j : ZMod p, j = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left h2

theorem A_eq_zero (hp : p ≠ 2) {k l : ZMod p} (hkl : k ≠ l) (h : k + l ≠ 0) : A k l = 0 := by
  have hr : rename (Equiv.addRight 1) (lam 0 ^ 2 * Pi2 k l)
      = C (ψ (k + l)) * (lam 0 ^ 2 * Pi2 k l) := by
    unfold Pi2
    rw [map_mul, map_pow, rename_add_lam, neg_zero, AddChar.map_zero_eq_one, map_one, one_mul,
      map_prod]
    simp only [rename_add_lam]
    have hs : ∑ j ∈ univ \ {k, l}, -j = k + l := by
      have h1 := sum_sdiff (f := fun j : ZMod p => j) (subset_univ {k, l})
      rw [sum_pair hkl, sum_zmod_eq_zero hp] at h1
      rw [sum_neg_distrib]
      linear_combination -h1
    rw [prod_mul_distrib, ← map_prod, ← psi_sum, hs]
    ring
  have h1 : A k l = ψ (k + l) * A k l := by
    unfold A
    conv_lhs => rw [← coeff_allOne_rename (Equiv.addRight 1)]
    rw [hr, coeff_C_mul]
  have h2 : ψ (k + l) ≠ 1 := by
    intro e
    apply h
    apply ZMod.injective_stdAddChar
    rw [e, AddChar.map_zero_eq_one]
  by_contra h3
  exact h2 (mul_right_cancel₀ h3 (h1.symm.trans (one_mul _).symm))

theorem A_scale {c : ZMod p} (hc : c ≠ 0) : A c (-c) = A 1 (-1 : ZMod p) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod p ≃ ZMod p, ∀ j, rename e (lam j) = lam (c * j) :=
    ⟨_, fun j => rename_mul_lam j hc⟩
  have hPi : rename e (Pi2 1 (-1 : ZMod p)) = Pi2 c (-c) := by
    unfold Pi2
    rw [map_prod]
    refine prod_equiv (Equiv.mulLeft₀ c hc) (fun j => ?_) (fun j _ => he j)
    have h1 : j = 1 ↔ c * j = c :=
      ⟨fun h => by rw [h, mul_one], fun h => mul_left_cancel₀ hc (by rw [h, mul_one])⟩
    have h2 : j = -1 ↔ c * j = -c :=
      ⟨fun h => by rw [h, mul_neg_one],
        fun h => mul_left_cancel₀ hc (by rw [h, mul_neg_one])⟩
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Equiv.mulLeft₀_apply,
      h1, h2]
  have hr : rename e (lam 0 ^ 2 * Pi2 1 (-1 : ZMod p)) = lam 0 ^ 2 * Pi2 c (-c) := by
    rw [map_mul, map_pow, he, mul_zero, hPi]
  unfold A
  rw [← hr, coeff_allOne_rename]

/-! ### The circulant minor -/

/-- The first two rows/columns `{0, b}` and the rest in increasing order. -/
def ord (b : ℕ) : Fin 2 ⊕ Fin (p - 2) → ZMod p
  | .inl i => ((![0, b] i : ℕ) : ZMod p)
  | .inr i => (keep b i : ZMod p)

theorem ord_bijective {b : ℕ} (hb : 1 ≤ b) (hbp : b < p) : Function.Bijective (ord (p := p) b) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  swap
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    omega
  let f : Fin 2 ⊕ Fin (p - 2) → ℕ := Sum.elim (fun i => ![0, b] i) (fun i => keep b i)
  have hf : ∀ x, ord (p := p) b x = (f x : ZMod p) := by rintro (i | i) <;> rfl
  have hlt : ∀ x, f x < p := by
    rintro (i | i)
    · fin_cases i <;> simp [f] <;> omega
    · have := i.isLt
      simp only [f, Sum.elim_inr, keep]
      split_ifs <;> omega
  have hinj : Function.Injective f := by
    have hk : ∀ i : Fin (p - 2), keep b i ≠ 0 ∧ keep b i ≠ b := by
      intro i
      unfold keep
      split_ifs <;> omega
    rintro (i | i) (j | j) h
    · congr 1
      fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> omega
    · exfalso
      have := hk j
      fin_cases i <;> simp [f] at h <;> omega
    · exfalso
      have := hk i
      fin_cases j <;> simp [f] at h <;> omega
    · congr 1
      exact Fin.ext ((keep_strictMono b).injective h)
  intro x y h
  apply hinj
  rw [hf, hf, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h
  exact h

noncomputable def ordE (b : ℕ) (hb : 1 ≤ b) (hbp : b < p) : Fin 2 ⊕ Fin (p - 2) ≃ ZMod p :=
  Equiv.ofBijective _ (ord_bijective hb hbp)

/-- The permutation carrying the row order to the column order. -/
noncomputable def shiftPerm (b : ℕ) (hb : 1 ≤ b) (hbp : b < p) : Equiv.Perm (ZMod p) :=
  (ordE 1 le_rfl (Fact.out : p.Prime).one_lt).symm.trans (ordE b hb hbp)

theorem shiftPerm_ord (b : ℕ) (hb : 1 ≤ b) (hbp : b < p) (x : Fin 2 ⊕ Fin (p - 2)) :
    shiftPerm b hb hbp (ord 1 x) = ord b x := by
  have : (ordE (p := p) 1 le_rfl (Fact.out : p.Prime).one_lt).symm (ord 1 x) = x :=
    (Equiv.symm_apply_eq _).2 rfl
  simp only [shiftPerm, Equiv.trans_apply, this]
  rfl

theorem sign_shiftPerm (b : ℕ) (hb : 1 ≤ b) (hbp : b < p) :
    Equiv.Perm.sign (shiftPerm (p := p) b hb hbp) = (-1) ^ (b - 1) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  induction b, hb using Nat.le_induction with
  | base =>
    have : shiftPerm (p := p) 1 le_rfl hbp = Equiv.refl _ := by
      unfold shiftPerm
      exact Equiv.symm_trans_self _
    rw [this]
    simp
  | succ b hb ih =>
    have hbp' : b < p := by omega
    have hne : (b : ZMod p) ≠ ((b + 1 : ℕ) : ZMod p) := by
      intro h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbp', Nat.mod_eq_of_lt hbp] at h
      omega
    have hstep : shiftPerm (p := p) (b + 1) (by omega) hbp
        = (shiftPerm b hb hbp').trans (Equiv.swap (b : ZMod p) ((b + 1 : ℕ) : ZMod p)) := by
      apply Equiv.ext
      intro u
      obtain ⟨x, rfl⟩ := (ordE (p := p) 1 le_rfl hp1).surjective u
      change shiftPerm (b + 1) _ hbp (ord 1 x)
        = Equiv.swap (b : ZMod p) ((b + 1 : ℕ) : ZMod p) (shiftPerm b hb hbp' (ord 1 x))
      rw [shiftPerm_ord, shiftPerm_ord]
      have other : ∀ n : ℕ, n < p → n ≠ b → n ≠ b + 1 →
          Equiv.swap (b : ZMod p) ((b + 1 : ℕ) : ZMod p) (n : ZMod p) = n := by
        intro n hn h1 h2
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hbp'] at h
          exact h1 h
        · intro h
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hbp] at h
          exact h2 h
      rcases x with i | i
      · fin_cases i
        · change ((0 : ℕ) : ZMod p) = Equiv.swap _ _ ((0 : ℕ) : ZMod p)
          rw [other 0 (by omega) (by omega) (by omega)]
        · change ((b + 1 : ℕ) : ZMod p) = Equiv.swap _ _ (b : ZMod p)
          rw [Equiv.swap_apply_left]
      · have hi := i.isLt
        change (keep (b + 1) i : ZMod p) = Equiv.swap _ _ (keep b i : ZMod p)
        rcases lt_trichotomy ((i : ℕ) + 1) b with h | h | h
        · have e1 : keep b i = i + 1 := by simp [keep, h]
          have e2 : keep (b + 1) i = i + 1 := by unfold keep; rw [if_pos (by omega)]
          rw [e1, e2, other _ (by omega) (by omega) (by omega)]
        · have e1 : keep b i = b + 1 := by unfold keep; rw [if_neg (by omega)]; omega
          have e2 : keep (b + 1) i = b := by unfold keep; rw [if_pos (by omega)]; exact h
          rw [e1, e2, Equiv.swap_apply_right]
        · have e1 : keep b i = i + 2 := by unfold keep; rw [if_neg (by omega)]
          have e2 : keep (b + 1) i = i + 2 := by unfold keep; rw [if_neg (by omega)]
          rw [e1, e2, other _ (by omega) (by omega) (by omega)]
    rw [hstep, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap hne, ih]
    rw [show b + 1 - 1 = (b - 1) + 1 by omega, pow_succ']

/-- `det M_{{0,1},{0,b}}(x)`. -/
noncomputable def minor (b : ℕ) : Matrix (Fin (p - 2)) (Fin (p - 2)) (R p) :=
  Matrix.of fun i j => X ((keep b j : ZMod p) - (keep 1 i : ZMod p))

theorem cancel_two {K : Type*} [Field K] (P a b t : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    P * (a * b) * (t * (a⁻¹ * b⁻¹)) = t * P := by
  field_simp

set_option maxHeartbeats 2000000 in
/-- Identity (2) of `PROOF_OMEGA.md`, with the sum over ordered pairs. -/
theorem minor_identity (b : ℕ) (hb : 1 ≤ b) (hbp : b < p) :
    (-1) ^ (b - 1) * (minor (p := p) b).det
      = C ((p : ℂ)⁻¹ ^ 2) * ∑ k : ZMod p, ∑ l : ZMod p,
          C (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * Pi2 k l := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply IsFractionRing.injective (R p) (FractionRing (R p))
  set ι : R p →+* FractionRing (R p) := algebraMap (R p) (FractionRing (R p)) with hι
  set c : ℂ →+* FractionRing (R p) := ι.comp C with hc
  have hC : ∀ z : ℂ, ι (C z) = c z := fun _ => rfl
  set μ : ZMod p → FractionRing (R p) := fun k => ι (lam k) with hμ
  have hμ0 : ∀ k, μ k ≠ 0 := fun k => by
    simpa [hμ] using (map_ne_zero_iff ι (IsFractionRing.injective _ _)).2 (lam_ne_zero k)
  set F : Matrix (ZMod p) (ZMod p) (FractionRing (R p)) :=
    Matrix.of fun j k => c (ψ (j * k)) with hF
  set G : Matrix (ZMod p) (ZMod p) (FractionRing (R p)) :=
    Matrix.of fun j k => c ((p : ℂ)⁻¹) * c (ψ (-(j * k))) with hG
  set M : Matrix (ZMod p) (ZMod p) (FractionRing (R p)) :=
    Matrix.of fun i j => ι (X (j - i)) with hM
  have hFG : F * G = 1 := by
    ext u v
    have h1 : (F * G) u v = c ((p : ℂ)⁻¹ * ∑ k : ZMod p, ψ (k * (u - v))) := by
      rw [Matrix.mul_apply, map_mul, map_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [hF, hG, of_apply]
      rw [mul_left_comm, ← map_mul c (ψ _), ← AddChar.map_add_eq_mul]
      congr 3
      ring
    rw [h1, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, Matrix.one_apply]
    by_cases h : u = v
    · simp [h, hp0]
    · simp [h, sub_eq_zero]
  have hMF : M * F = F * diagonal μ := by
    ext i k
    rw [mul_diagonal, Matrix.mul_apply]
    have h1 : F i k * μ k = ∑ d : ZMod p, c (ψ ((i + d) * k)) * ι (X d) := by
      simp only [hμ, lam, map_sum, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [map_mul ι, hC, hF, of_apply, ← mul_assoc, ← map_mul c, ← AddChar.map_add_eq_mul]
      congr 3
      ring
    rw [h1]
    refine (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun d => ?_).symm
    simp only [hM, hF, of_apply, Equiv.coe_addLeft, add_sub_cancel_left]
    rw [mul_comm]
  have hdet : M.det = ∏ k, μ k := by
    have h1 := congrArg det hMF
    rw [det_mul, det_mul, det_diagonal, mul_comm] at h1
    have h2 : F.det ≠ 0 := by
      intro h
      have := congrArg det hFG
      rw [det_mul, det_one, h, zero_mul] at this
      exact zero_ne_one this
    exact mul_left_cancel₀ h2 h1
  set Mi : Matrix (ZMod p) (ZMod p) (FractionRing (R p)) := F * diagonal (fun k => (μ k)⁻¹) * G
    with hMi
  have hMMi : M * Mi = 1 := by
    have h1 : diagonal μ * diagonal (fun k => (μ k)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext k
      exact mul_inv_cancel₀ (hμ0 k)
    rw [hMi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMF, Matrix.mul_assoc F, h1, Matrix.mul_one,
      hFG]
  have hMiv : ∀ u v, Mi u v
      = c ((p : ℂ)⁻¹) * ∑ k : ZMod p, c (ψ (k * (u - v))) * (μ k)⁻¹ := by
    intro u v
    rw [hMi, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal]
    simp only [hF, hG, of_apply]
    have : c (ψ (k * (u - v))) = c (ψ (u * k)) * c (ψ (-(k * v))) := by
      rw [← map_mul c, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    rw [this]
    ring
  -- Jacobi's complementary minor theorem for a 2 × 2 block
  set r := ordE (p := p) 1 le_rfl hp1 with hr
  set s := ordE (p := p) b hb hbp with hs
  set N := M.submatrix r s with hN
  set Ni := Mi.submatrix s r with hNi
  have hNNi : N * Ni = 1 := by
    rw [hN, hNi, submatrix_mul_equiv, hMMi, submatrix_one_equiv]
  have hD : N.toBlocks₂₂ = (minor (p := p) b).map ι := by
    ext i j
    rfl
  have hJ : N.det * Ni.toBlocks₁₁.det = N.toBlocks₂₂.det := by
    have h1 : N * fromBlocks Ni.toBlocks₁₁ 0 Ni.toBlocks₂₁ 1
        = fromBlocks 1 N.toBlocks₁₂ 0 N.toBlocks₂₂ := by
      have h2 := hNNi
      conv_lhs at h2 => rw [← fromBlocks_toBlocks N, ← fromBlocks_toBlocks Ni, fromBlocks_multiply]
      rw [← fromBlocks_one, fromBlocks_inj] at h2
      conv_lhs => rw [← fromBlocks_toBlocks N]
      rw [fromBlocks_multiply, h2.1, h2.2.2.1]
      simp
    have h3 := congrArg det h1
    rwa [det_mul, det_fromBlocks_zero₁₂, det_one, mul_one, det_fromBlocks_zero₂₁, det_one,
      one_mul] at h3
  have hNdet : N.det = (-1) ^ (b - 1) * M.det := by
    have h1 : N = (M.submatrix id (shiftPerm b hb hbp)).submatrix r r := by
      ext x y
      rw [hN]
      simp only [submatrix_apply, id]
      congr 1
      exact (shiftPerm_ord b hb hbp y).symm
    rw [h1, det_submatrix_equiv_self, det_permute', sign_shiftPerm]
    push_cast
    rfl
  have hP : Ni.toBlocks₁₁.det = c ((p : ℂ)⁻¹) ^ 2 * ∑ k : ZMod p, ∑ l : ZMod p,
      c (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * ((μ k)⁻¹ * (μ l)⁻¹) := by
    have h00 : Ni.toBlocks₁₁ 0 0 = Mi 0 0 := by
      change Mi ((0 : ℕ) : ZMod p) ((0 : ℕ) : ZMod p) = _
      rw [Nat.cast_zero]
    have h01 : Ni.toBlocks₁₁ 0 1 = Mi 0 1 := by
      change Mi ((0 : ℕ) : ZMod p) ((1 : ℕ) : ZMod p) = _
      rw [Nat.cast_zero, Nat.cast_one]
    have h10 : Ni.toBlocks₁₁ 1 0 = Mi b 0 := by
      change Mi (b : ZMod p) ((0 : ℕ) : ZMod p) = _
      rw [Nat.cast_zero]
    have h11 : Ni.toBlocks₁₁ 1 1 = Mi b 1 := by
      change Mi (b : ZMod p) ((1 : ℕ) : ZMod p) = _
      rw [Nat.cast_one]
    rw [det_fin_two, h00, h01, h10, h11]
    simp only [hMiv]
    rw [show ∀ q X Y Z W : FractionRing (R p),
        (q * X) * (q * Y) - (q * Z) * (q * W) = q ^ 2 * (X * Y - Z * W) from
      fun _ _ _ _ _ => by ring]
    congr 1
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    have m : ∀ x y z w : ZMod p, x + y = z + w →
        c (ψ x) * c (ψ y) = c (ψ z) * c (ψ w) := by
      intro x y z w h
      rw [← map_mul c, ← map_mul c, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, h]
    have m1 : c (ψ (k * (0 - 0))) * c (ψ (l * ((b : ZMod p) - 1)))
        = c (ψ (l * ((b : ZMod p) - 1))) := by
      simp
    have m2 : c (ψ (k * (0 - 1))) * c (ψ (l * ((b : ZMod p) - 0)))
        = c (ψ (l * (b : ZMod p) - k)) := by
      rw [← map_mul c, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    rw [map_sub c]
    linear_combination ((μ k)⁻¹ * (μ l)⁻¹) * m1 - ((μ k)⁻¹ * (μ l)⁻¹) * m2
  have key : ((minor (p := p) b).map ι).det
      = (-1) ^ (b - 1) * ((∏ k, μ k) * Ni.toBlocks₁₁.det) := by
    rw [← hD, ← hJ, hNdet, hdet]
    ring
  have hmap : ι (minor (p := p) b).det = ((minor (p := p) b).map ι).det :=
    RingHom.map_det ι _
  have hsign : ((-1) ^ (b - 1) * (-1) ^ (b - 1) : FractionRing (R p)) = 1 := by
    rw [← mul_pow]
    simp
  have hsum : (∏ k, μ k) * (∑ k : ZMod p, ∑ l : ZMod p,
        c (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * ((μ k)⁻¹ * (μ l)⁻¹))
      = ∑ k : ZMod p, ∑ l : ZMod p,
        c (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * ι (Pi2 k l) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rcases eq_or_ne k l with rfl | hkl
    · have : k * ((b : ZMod p) - 1) = k * (b : ZMod p) - k := by ring
      rw [this, sub_self, map_zero, zero_mul, zero_mul, mul_zero]
    · have h1 : (∏ j, μ j) = ι (Pi2 k l) * (μ k * μ l) := by
        rw [← prod_sdiff (subset_univ {k, l}), prod_pair hkl]
        simp only [Pi2, map_prod, hμ]
      rw [h1]
      exact cancel_two _ _ _ _ (hμ0 k) (hμ0 l)
  rw [map_mul ι, map_pow, map_neg, map_one, hmap, key, ← mul_assoc, hsign, one_mul, hP,
    map_mul ι, hC, map_pow c, mul_left_comm, hsum]
  simp only [map_sum ι, map_mul ι, hC]

/-- Identity (1): `2 W(1,b) = [∏x] (s² det M)`. -/
theorem two_W (b : ℕ) :
    (lam 0 ^ 2 * (minor (p := p) b).det).coeff (allOne (ZMod p)) = 2 * (W p 1 b : ℂ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [← det_transpose, det_apply', mul_sum, coeff_sum, W, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h1 : (∏ i, (minor (p := p) b)ᵀ (σ i) i)
      = ∏ i : Fin (p - 2), X ((keep b (σ i) : ZMod p) - (keep 1 i : ZMod p)) := rfl
  rw [h1, lam_zero, mul_left_comm, ← map_intCast (C : ℂ →+* R p), coeff_C_mul,
    coeff_allOne_sq_mul_prod (by rw [Fintype.card_fin, ZMod.card]; omega)]
  split_ifs <;> simp [mul_comm]

theorem sum_psi_ne_zero (m : ZMod p) :
    ∑ k ∈ univ.erase (0 : ZMod p), ψ (k * m) = (if m = 0 then (p : ℂ) else 0) - 1 := by
  rw [sum_erase_eq_sub (mem_univ _), AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card, zero_mul, AddChar.map_zero_eq_one]
  split_ifs <;> simp

/-- The relation (3) after Steps 3 and 4: all terms are `A = A_{1,-1}` or zero. -/
theorem W_formula (hp : p ≠ 2) (b : ℕ) (hb : 1 ≤ b) (hbp : b < p) :
    2 * (-1) ^ (b - 1) * (W p 1 b : ℂ)
      = (p : ℂ)⁻¹ ^ 2 * A (1 : ZMod p) (-1) *
        ((if (b : ZMod p) - 1 = 0 then (p : ℂ) else 0)
          - (if (b : ZMod p) + 1 = 0 then (p : ℂ) else 0)) := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h := congrArg (fun q => (lam 0 ^ 2 * q).coeff (allOne (ZMod p))) (minor_identity b hb hbp)
  rw [show (lam 0 ^ 2 * ((-1) ^ (b - 1) * (minor (p := p) b).det) : R p)
      = C ((-1) ^ (b - 1)) * (lam 0 ^ 2 * (minor (p := p) b).det) by
    rw [map_pow, map_neg, map_one]; ring, coeff_C_mul, two_W] at h
  rw [mul_left_comm (lam 0 ^ 2), coeff_C_mul, mul_sum, coeff_sum] at h
  have h3 : ∀ k : ZMod p, (lam 0 ^ 2 * ∑ l : ZMod p,
        C (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * Pi2 k l).coeff (allOne (ZMod p))
      = ∑ l : ZMod p, (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * A k l := by
    intro k
    rw [mul_sum, coeff_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, coeff_C_mul, A]
  have h4 : ∀ k : ZMod p,
      ∑ l : ZMod p, (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * A k l
        = if k = 0 then 0 else
          (ψ (k * -((b : ZMod p) - 1)) - ψ (k * -((b : ZMod p) + 1))) * A (1 : ZMod p) (-1) := by
    intro k
    have vanish : ∀ l, l ≠ -k →
        (ψ (l * ((b : ZMod p) - 1)) - ψ (l * (b : ZMod p) - k)) * A k l = 0 := by
      intro l hl
      rcases eq_or_ne k l with rfl | hkl
      · have : k * ((b : ZMod p) - 1) = k * (b : ZMod p) - k := by ring
        rw [this, sub_self, zero_mul]
      · rw [A_eq_zero hp hkl (fun e => hl (by linear_combination e)), mul_zero]
    rw [sum_eq_single (-k) (fun l _ hl => vanish l hl) (by simp)]
    split_ifs with hk
    · subst hk
      simp
    · have e1 : -k * ((b : ZMod p) - 1) = k * -((b : ZMod p) - 1) := by ring
      have e2 : -k * (b : ZMod p) - k = k * -((b : ZMod p) + 1) := by ring
      rw [A_scale hk, e1, e2]
  simp only [h3, h4] at h
  have h5 : ∑ k : ZMod p, (if k = 0 then (0 : ℂ) else
        (ψ (k * -((b : ZMod p) - 1)) - ψ (k * -((b : ZMod p) + 1))) * A (1 : ZMod p) (-1))
      = A (1 : ZMod p) (-1) *
        ((if (b : ZMod p) - 1 = 0 then (p : ℂ) else 0)
          - (if (b : ZMod p) + 1 = 0 then (p : ℂ) else 0)) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), if_pos rfl, zero_add]
    rw [sum_congr rfl fun k hk => if_neg (ne_of_mem_erase hk), ← sum_mul, sum_sub_distrib,
      sum_psi_ne_zero, sum_psi_ne_zero]
    simp only [neg_eq_zero]
    ring
  rw [h5] at h
  linear_combination h

/-! ### Step 6 -/

/-- The sequence `r`: `r_1 = r_{-1} = 0` and `r_j = j` otherwise. -/
def rr (i : ZMod p) : ZMod p := if i = 1 ∨ i = -1 then 0 else i

def weight (σ : Equiv.Perm (ZMod p)) : ZMod p := ∑ i, rr i * σ i

/-- `N(t)`. -/
def Nt (t : ZMod p) : ℕ := #{σ : Equiv.Perm (ZMod p) | weight σ = t}

theorem one_ne_neg_one' (hp : p ≠ 2) : (1 : ZMod p) ≠ -1 := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  intro h
  exact h2 (by linear_combination h)

theorem prod_lam_rr (hp : p ≠ 2) : ∏ i : ZMod p, lam (rr i) = lam 0 ^ 2 * Pi2 (1 : ZMod p) (-1) := by
  have h := prod_sdiff (f := fun i : ZMod p => lam (rr i)) (subset_univ {(1 : ZMod p), -1})
  rw [prod_pair (one_ne_neg_one' hp)] at h
  have h1 : lam (rr (1 : ZMod p)) = lam (0 : ZMod p) :=
    congrArg lam (if_pos (Or.inl rfl))
  have h2 : lam (rr (-1 : ZMod p)) = lam (0 : ZMod p) :=
    congrArg lam (if_pos (Or.inr rfl))
  have h3 : ∏ i ∈ univ \ {(1 : ZMod p), -1}, lam (rr i) = Pi2 (1 : ZMod p) (-1) := by
    refine prod_congr rfl fun j hj => ?_
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hj
    exact congrArg lam (if_neg hj)
  rw [h1, h2, h3] at h
  rw [← h, sq, mul_comm]

theorem sum_rr (hp : p ≠ 2) : ∑ i : ZMod p, rr i = 0 := by
  have h := sum_sdiff (f := fun j : ZMod p => j) (subset_univ {(1 : ZMod p), -1})
  have h' := sum_sdiff (f := rr) (subset_univ {(1 : ZMod p), -1})
  rw [sum_pair (one_ne_neg_one' hp), sum_zmod_eq_zero hp] at h
  rw [sum_pair (one_ne_neg_one' hp)] at h'
  have h1 : ∑ x ∈ univ \ {(1 : ZMod p), -1}, rr x = ∑ x ∈ univ \ {(1 : ZMod p), -1}, x := by
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hj
    rw [rr, if_neg hj]
  have h2 : rr (1 : ZMod p) = 0 := by simp [rr]
  have h3 : rr (-1 : ZMod p) = 0 := by simp [rr]
  rw [h1, h2, h3] at h'
  linear_combination h - h'

theorem Nt_const {t : ZMod p} (ht : t ≠ 0) : Nt t = Nt (1 : ZMod p) := by
  unfold Nt
  refine (card_equiv (Equiv.mulLeft (Equiv.mulLeft₀ t ht)) fun σ => ?_).symm
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft]
  have : weight (Equiv.mulLeft₀ t ht * σ) = t * weight σ := by
    simp only [weight, mul_sum, Equiv.Perm.mul_apply, Equiv.mulLeft₀_apply]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  exact ⟨fun h => by rw [h, mul_one], fun h => mul_left_cancel₀ ht (by rw [h, mul_one])⟩

theorem A_eq_N (hp : p ≠ 2) :
    A (1 : ZMod p) (-1) = (Nt (0 : ZMod p) : ℂ) - (Nt (1 : ZMod p) : ℂ) := by
  have h1 : A (1 : ZMod p) (-1) = ∑ σ : Equiv.Perm (ZMod p), ψ (weight σ) := by
    rw [A, ← prod_lam_rr hp]
    unfold lam
    rw [coeff_allOne_prod]
    exact sum_congr rfl fun σ _ => (psi_sum _ _).symm
  have h2 : ∑ σ : Equiv.Perm (ZMod p), ψ (weight σ) = ∑ t : ZMod p, (Nt t : ℂ) * ψ t := by
    rw [← sum_fiberwise_of_maps_to (g := weight) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul, Nt]
  have h3 : ∑ t ∈ univ.erase (0 : ZMod p), ψ t = -1 := by
    have := sum_psi_ne_zero (p := p) 1
    simpa using this
  rw [h1, h2, ← add_sum_erase _ _ (mem_univ (0 : ZMod p)), AddChar.map_zero_eq_one, mul_one,
    sum_congr rfl fun t ht => by rw [Nt_const (ne_of_mem_erase ht)], ← mul_sum, h3]
  ring

theorem factorial_eq_N : p.factorial = Nt (0 : ZMod p) + (p - 1) * Nt (1 : ZMod p) := by
  have h : #(univ : Finset (Equiv.Perm (ZMod p))) = ∑ t : ZMod p, Nt t :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_perm, ZMod.card] at h
  rw [h, ← add_sum_erase _ _ (mem_univ (0 : ZMod p)),
    sum_congr rfl fun t ht => Nt_const (ne_of_mem_erase ht), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul]

theorem p_dvd_N0 (hp : p ≠ 2) : p ∣ Nt (0 : ZMod p) := by
  have htr : ∀ (a : ZMod p) (σ : Equiv.Perm (ZMod p)),
      weight (Equiv.addRight a * σ) = weight σ := by
    intro a σ
    simp only [weight, Equiv.Perm.mul_apply, Equiv.coe_addRight, mul_add]
    rw [sum_add_distrib, ← sum_mul, sum_rr hp, zero_mul, add_zero]
  set S := ({σ : Equiv.Perm (ZMod p) | weight σ = 0} : Finset _) with hS
  have h : #S = ∑ a : ZMod p, #(S.filter fun σ => σ 0 = a) :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hc : ∀ a : ZMod p, #(S.filter fun σ => σ 0 = a) = #(S.filter fun σ => σ 0 = 0) := by
    intro a
    refine (card_equiv (Equiv.mulLeft (Equiv.addRight a)) fun σ => ?_).symm
    simp only [hS, mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, htr, Equiv.Perm.mul_apply,
      Equiv.coe_addRight, add_eq_right]
  change p ∣ #S
  rw [h, sum_congr rfl fun a _ => hc a, sum_const, card_univ, ZMod.card, smul_eq_mul]
  exact dvd_mul_right _ _

/-- `A = 2 p Ω_p`. -/
theorem A_eq (hp : p ≠ 2) : A (1 : ZMod p) (-1) = 2 * p * (Omega p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h := W_formula hp 1 le_rfl (Fact.out : p.Prime).one_lt
  rw [Nat.cast_one, sub_self, if_pos rfl, one_add_one_eq_two, if_neg h2, Nat.sub_self, pow_zero,
    mul_one, sub_zero] at h
  rw [Omega, mul_right_comm, h]
  field_simp

end Main

/-! ### The headline theorems -/

variable (p : ℕ) [Fact p.Prime]

/-- Theorem 1, part 1. -/
theorem theorem1_part1 (hp : p ≠ 2) (b : ℕ) (hb2 : 2 ≤ b) (hbp : b ≤ p - 2) : W p 1 b = 0 := by
  have hlt : b < p := by omega
  have h := W_formula (p := p) hp b (by omega) hlt
  have h1 : (b : ZMod p) - 1 ≠ 0 := by
    have : ((b - 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => by have := Nat.le_of_dvd (by omega) d; omega
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have h2 : (b : ZMod p) + 1 ≠ 0 := by
    have : ((b + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => by have := Nat.le_of_dvd (by omega) d; omega
    simpa using this
  rw [if_neg h1, if_neg h2, sub_zero, mul_zero] at h
  have h3 : (2 * (-1) ^ (b - 1) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
  exact_mod_cast (mul_eq_zero.1 h).resolve_left h3

/-- Theorem 1, part 2. -/
theorem theorem1_part2 (hp : p ≠ 2) : W p 1 (p - 1) = W p 1 1 := by
  have hpr : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have h := W_formula (p := p) hp (p - 1) (by omega) (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hb : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h1 : ((p - 1 : ℕ) : ZMod p) - 1 ≠ 0 := by
    rw [hb]
    intro e
    exact h2 (by linear_combination -e)
  have h3 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by rw [hb, neg_add_cancel]
  have hodd : Odd (p - 1 - 1) := by
    obtain ⟨m, hm⟩ := hpr.odd_of_ne_two hp
    exact ⟨m - 1, by omega⟩
  rw [if_neg h1, if_pos h3, hodd.neg_one_pow, A_eq hp, Omega] at h
  have : (W p 1 (p - 1) : ℂ) = (W p 1 1 : ℂ) := by
    apply mul_right_cancel₀ hp0
    field_simp at h
    linear_combination -h
  exact_mod_cast this

/-- Theorem 1, part 3: `-2 Ω_p = 1 (mod p)`. -/
theorem theorem1_part3' (hp : p ≠ 2) : (-2 * (Omega p : ZMod p)) = 1 := by
  have hpr : p.Prime := Fact.out
  have hA := A_eq_N (p := p) hp
  rw [A_eq hp] at hA
  have hZ : 2 * (p : ℤ) * Omega p = (Nt (0 : ZMod p) : ℤ) - (Nt (1 : ZMod p) : ℤ) := by
    exact_mod_cast hA
  have hf : ((p.factorial : ℕ) : ℤ)
      = (Nt (0 : ZMod p) : ℤ) + ((p : ℤ) - 1) * (Nt (1 : ZMod p) : ℤ) := by
    rw [factorial_eq_N, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
  have hfac : (p.factorial : ℤ) = (p : ℤ) * ((p - 1).factorial : ℤ) := by
    exact_mod_cast (Nat.mul_factorial_pred hpr.ne_zero).symm
  have h5 : (Nt (0 : ZMod p) : ℤ)
      = ((p - 1).factorial : ℤ) + 2 * ((p : ℤ) - 1) * Omega p := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    apply mul_left_cancel₀ hp0
    linear_combination hf.symm.trans hfac - ((p : ℤ) - 1) * hZ
  have h0 : (Nt (0 : ZMod p) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (p_dvd_N0 hp)
  have h6 := congrArg (fun z : ℤ => (z : ZMod p)) h5
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
    Int.cast_one, ZMod.natCast_self, ZMod.wilsons_lemma, h0] at h6
  linear_combination -h6

/-- Theorem 1, part 3: `Ω_p = (p-1)/2 (mod p)`. -/
theorem theorem1_part3 (hp : p ≠ 2) : (Omega p : ZMod p) = (((p - 1) / 2 : ℕ) : ZMod p) := by
  have hpr : p.Prime := Fact.out
  have h := theorem1_part3' p hp
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h3 : 2 * (((p - 1) / 2 : ℕ) : ZMod p) = -1 := by
    have e : 2 * ((p - 1) / 2) + 1 = p := by
      obtain ⟨m, hm⟩ := hpr.odd_of_ne_two hp
      omega
    have := congrArg (fun n : ℕ => (n : ZMod p)) e
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at this
    linear_combination this
  apply mul_left_cancel₀ h2
  rw [h3]
  linear_combination -h

/-- **Theorem 1** of `PROOF_OMEGA.md`. -/
theorem theorem1 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (∀ b, 2 ≤ b → b ≤ p - 2 → W p 1 b = 0) ∧
    (W p 1 (p - 1) = W p 1 1 ∧ W p 1 1 = Omega p) ∧
    ((Omega p : ZMod p) = (((p - 1) / 2 : ℕ) : ZMod p) ∧ -2 * (Omega p : ZMod p) = 1) :=
  ⟨theorem1_part1 p hp, ⟨theorem1_part2 p hp, rfl⟩, theorem1_part3 p hp, theorem1_part3' p hp⟩

/-! ### Non-vacuity -/

example : Omega 3 = 1 := by decide
example : Omega 5 = -3 := by decide
example : W 5 1 2 = 0 := by decide
example : W 5 1 4 = -3 := by decide
set_option maxRecDepth 20000 in
example : Omega 7 = 3 := by decide

end ListEdge



/-!
# Part B: Corollary 2
General facts on Alon–Tarsi orientations, paintability and list colouring.
-/

namespace ListEdge

open Finset MvPolynomial

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Definitions -/

/-- `D` is an orientation of `H`: exactly one of the two arcs of every edge. -/
def IsOrientation (H : SimpleGraph V) (D : Finset (V × V)) : Prop :=
  (∀ a ∈ D, H.Adj a.1 a.2) ∧ ∀ u v, H.Adj u v → ((u, v) ∈ D ↔ (v, u) ∉ D)

def outdeg (D : Finset (V × V)) (v : V) : ℕ := #{a ∈ D | a.1 = v}

def indeg (D : Finset (V × V)) (v : V) : ℕ := #{a ∈ D | a.2 = v}

/-- A set of arcs is Eulerian if every vertex has equal in- and out-degree. -/
def IsEulerian (A : Finset (V × V)) : Prop := ∀ v, indeg A v = outdeg A v

instance (A : Finset (V × V)) : Decidable (IsEulerian A) := by unfold IsEulerian; infer_instance

/-- Number of even Eulerian spanning subdigraphs of `D`. -/
def EE (D : Finset (V × V)) : ℕ := #{A ∈ D.powerset | IsEulerian A ∧ Even #A}

/-- Number of odd Eulerian spanning subdigraphs of `D`. -/
def EO (D : Finset (V × V)) : ℕ := #{A ∈ D.powerset | IsEulerian A ∧ Odd #A}

/-- The Alon–Tarsi number: the least `k` such that some orientation with all outdegrees `< k`
has `EE ≠ EO`. -/
noncomputable def alonTarsiNumber (H : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D, IsOrientation H D ∧ (∀ v, outdeg D v < k) ∧ EE D ≠ EO D}

/-- Schauz's game of Mr. Paint and Mrs. Correct. `S` is the set of uncoloured vertices and `α v`
the number of erasers left at `v`. Whatever nonempty `U ⊆ S` Mr. Paint marks, Mrs. Correct colours
an independent `C ⊆ U` with the colour of this round and spends one eraser at each other marked
vertex. `α + 1` is the list size. -/
inductive Paintable (H : SimpleGraph V) : Finset V → (V → ℕ) → Prop where
  | strategy (S : Finset V) (α : V → ℕ) (C : Finset V → Finset V)
      (legal : ∀ U ⊆ S, U.Nonempty → C U ⊆ U ∧ (∀ u ∈ C U, ∀ v ∈ C U, ¬H.Adj u v) ∧
        ∀ u ∈ U \ C U, 0 < α u)
      (next : ∀ U ⊆ S, U.Nonempty →
        Paintable H (S \ C U) (fun v => if v ∈ U \ C U then α v - 1 else α v)) :
      Paintable H S α

/-- The recursive rule of the game. -/
theorem Paintable.intro {H : SimpleGraph V} (S : Finset V) (α : V → ℕ)
    (step : ∀ U ⊆ S, U.Nonempty → ∃ C ⊆ U, (∀ u ∈ C, ∀ v ∈ C, ¬H.Adj u v) ∧
      (∀ u ∈ U \ C, 0 < α u) ∧
      Paintable H (S \ C) (fun v => if v ∈ U \ C then α v - 1 else α v)) :
    Paintable H S α := by
  have h : ∀ U : Finset V, ∃ C : Finset V, U ⊆ S → U.Nonempty → C ⊆ U ∧
      (∀ u ∈ C, ∀ v ∈ C, ¬H.Adj u v) ∧ (∀ u ∈ U \ C, 0 < α u) ∧
      Paintable H (S \ C) (fun v => if v ∈ U \ C then α v - 1 else α v) := by
    intro U
    by_cases hU : U ⊆ S ∧ U.Nonempty
    · obtain ⟨C, a, b, c, d⟩ := step U hU.1 hU.2
      exact ⟨C, fun _ _ => ⟨a, b, c, d⟩⟩
    · exact ⟨∅, fun a b => absurd ⟨a, b⟩ hU⟩
  choose C hC using h
  exact Paintable.strategy S α C
    (fun U a b => ⟨(hC U a b).1, (hC U a b).2.1, (hC U a b).2.2.1⟩)
    (fun U a b => (hC U a b).2.2.2)

/-- `H` is `k`-paintable (online `k`-choosable). -/
def IsPaintable (H : SimpleGraph V) (k : ℕ) : Prop := 0 < k ∧ Paintable H univ (fun _ => k - 1)

noncomputable def paintNumber (H : SimpleGraph V) : ℕ := sInf {k | IsPaintable H k}

/-- Every assignment of lists of size at least `k` admits a proper colouring from the lists. -/
def ListColorable (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, k ≤ #(L v)) → ∃ c : H.Coloring ℕ, ∀ v, c v ∈ L v

noncomputable def listChromaticNumber (H : SimpleGraph V) : ℕ := sInf {k | ListColorable H k}

/-! ### The graph polynomial of a set of arcs -/

noncomputable def arcPoly (D : Finset (V × V)) : MvPolynomial V ℤ :=
  ∏ a ∈ D, (X a.1 - X a.2)

theorem arcPoly_isHomogeneous (D : Finset (V × V)) : (arcPoly D).IsHomogeneous #D := by
  have := IsHomogeneous.prod D (fun a => (X a.1 - X a.2 : MvPolynomial V ℤ)) (fun _ => 1)
    (fun a _ => (isHomogeneous_X ℤ a.1).sub (isHomogeneous_X ℤ a.2))
  simpa [arcPoly] using this

theorem sum_single_apply (A : Finset (V × V)) (g : V × V → V) (v : V) :
    (∑ a ∈ A, Finsupp.single (g a) 1) v = #{a ∈ A | g a = v} := by
  rw [Finsupp.finsetSum_apply, card_filter]
  exact sum_congr rfl fun a _ => by rw [Finsupp.single_apply]

/-- Expansion: choosing the head in the arcs of `A` and the tail elsewhere. -/
theorem arcPoly_expand (D : Finset (V × V)) :
    arcPoly D = ∑ A ∈ D.powerset, monomial
      (∑ a ∈ A, Finsupp.single a.2 1 + ∑ a ∈ D \ A, Finsupp.single a.1 1) ((-1 : ℤ) ^ #A) := by
  have h : arcPoly D = ∏ a ∈ D, (-(X a.2) + X a.1 : MvPolynomial V ℤ) :=
    prod_congr rfl fun a _ => by ring
  rw [h, prod_add]
  refine sum_congr rfl fun A _ => ?_
  have h1 : ∀ (B : Finset (V × V)) (g : V × V → V),
      (∏ a ∈ B, X (g a) : MvPolynomial V ℤ) = monomial (∑ a ∈ B, Finsupp.single (g a) 1) 1 := by
    intro B g
    rw [monomial_sum_one]
    rfl
  rw [prod_neg, h1, h1, mul_assoc, monomial_mul_monomial, mul_one,
    show ((-1) ^ #A : MvPolynomial V ℤ) = C ((-1) ^ #A) by simp, C_mul_monomial, mul_one]

noncomputable def outdegF (D : Finset (V × V)) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (outdeg D)

@[simp] theorem outdegF_apply (D : Finset (V × V)) (v : V) : outdegF D v = outdeg D v := rfl

/-- Alon–Tarsi: the coefficient at the outdegree vector is `EE - EO`. -/
theorem coeff_arcPoly_outdeg (D : Finset (V × V)) :
    (arcPoly D).coeff (outdegF D) = (EE D : ℤ) - (EO D : ℤ) := by
  have h : ∀ A ∈ D.powerset,
      (∑ a ∈ A, Finsupp.single a.2 1 + ∑ a ∈ D \ A, Finsupp.single a.1 1 = outdegF D)
        ↔ IsEulerian A := by
    intro A hA
    rw [mem_powerset] at hA
    have key : ∀ v, outdeg D v = #{a ∈ D \ A | a.1 = v} + outdeg A v := by
      intro v
      unfold outdeg
      rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
        sdiff_union_of_subset hA]
    rw [Finsupp.ext_iff]
    refine forall_congr' fun v => ?_
    rw [Finsupp.add_apply, sum_single_apply, sum_single_apply, outdegF_apply, key]
    unfold indeg
    omega
  rw [arcPoly_expand, coeff_sum]
  simp only [coeff_monomial]
  rw [← sum_filter, filter_congr h]
  unfold EE EO
  rw [← filter_filter, ← filter_filter]
  set E := {A ∈ D.powerset | IsEulerian A}
  rw [← sum_filter_add_sum_filter_not E (fun A => Even #A)]
  rw [sum_congr rfl fun A hA => (mem_filter.1 hA).2.neg_one_pow, sum_const,
    sum_congr rfl fun A hA => (Nat.not_even_iff_odd.1 (mem_filter.1 hA).2).neg_one_pow, sum_const]
  simp only [Nat.not_even_iff_odd, nsmul_eq_mul, mul_one, mul_neg]
  rw [sub_eq_add_neg]

/-! ### A nonzero coefficient gives list colourings -/

theorem exists_listColoring {H : SimpleGraph V} {D : Finset (V × V)} (hD : IsOrientation H D)
    (t : V →₀ ℕ) (ht : (arcPoly D).coeff t ≠ 0) (L : V → Finset ℕ) (hL : ∀ v, t v < #(L v)) :
    ∃ c : H.Coloring ℕ, ∀ v, c v ∈ L v := by
  have hP : arcPoly D ≠ 0 := fun h => ht (by simp [h])
  have hdeg : (arcPoly D).totalDegree = t.degree := by
    rw [(arcPoly_isHomogeneous D).totalDegree hP]
    have := (arcPoly_isHomogeneous D) ht
    rw [Finsupp.weight_apply] at this
    rw [← this, Finsupp.degree_apply, Finsupp.sum]
    simp
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (arcPoly D) t ht hdeg
    (fun v => (L v).map Nat.castEmbedding) (by simpa using hL)
  have : ∀ v, ∃ n ∈ L v, (n : ℤ) = s v := fun v => by simpa using hs v
  choose c hc hcs using this
  refine ⟨SimpleGraph.Coloring.mk c ?_, hc⟩
  intro u v huv h
  apply hne
  have he : s u = s v := by rw [← hcs, ← hcs, h]
  unfold arcPoly
  rw [map_prod]
  by_cases hm : (u, v) ∈ D
  · exact prod_eq_zero hm (by simp [he])
  · have : (v, u) ∈ D := by
      by_contra h'
      exact hm ((hD.2 u v huv).2 h')
    exact prod_eq_zero this (by simp [he])

/-! ### A nonzero coefficient gives paintability (Schauz 2010) -/

/-- `∑` of the coefficients of `q` at exponents equal to `γ` off `C` and `≥ γ` on `C`. -/
noncomputable def tail (q : MvPolynomial V ℤ) (γ : V → ℕ) (C : Finset V) : ℤ :=
  ∑ δ ∈ q.support with (∀ v ∉ C, δ v = γ v) ∧ (∀ v ∈ C, γ v ≤ δ v), q.coeff δ

theorem tail_step (q : MvPolynomial V ℤ) (γ : V → ℕ) (C : Finset V) {u : V} (hu : u ∈ C)
    (hγ : 0 < γ u) :
    tail q (Function.update γ u (γ u - 1)) C
      = tail q γ C + tail q (Function.update γ u (γ u - 1)) (C.erase u) := by
  unfold tail
  set γ' := Function.update γ u (γ u - 1) with hγ'
  have h1 : γ' u = γ u - 1 := by simp [hγ']
  have h2 : ∀ v, v ≠ u → γ' v = γ v := fun v hv => by simp [hγ', hv]
  rw [← sum_filter_add_sum_filter_not
    (q.support.filter fun δ => (∀ v ∉ C, δ v = γ' v) ∧ (∀ v ∈ C, γ' v ≤ δ v))
    (fun δ => γ u ≤ δ u), filter_filter, filter_filter]
  congr 1
  · refine sum_congr (filter_congr fun δ _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rw [a v hv, h2 v (fun e => hv (e ▸ hu))]
      · by_cases e : v = u
        · exact e ▸ c
        · exact h2 v e ▸ b v hv
    · rintro ⟨a, b⟩
      refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, b u hu⟩
      · rw [a v hv, h2 v (fun e => hv (e ▸ hu))]
      · by_cases e : v = u
        · subst e
          have := b v hv
          omega
        · rw [h2 v e]
          exact b v hv
  · refine sum_congr (filter_congr fun δ _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨fun v hv => ?_, fun v hv => b v (mem_of_mem_erase hv)⟩
      by_cases e : v = u
      · have := b u hu
        rw [e, h1]
        omega
      · exact a v fun h => hv (mem_erase.2 ⟨e, h⟩)
    · rintro ⟨a, b⟩
      have hu' : δ u = γ u - 1 := by rw [a u (notMem_erase _ _), h1]
      refine ⟨⟨fun v hv => a v fun h => hv (mem_of_mem_erase h), fun v hv => ?_⟩, by omega⟩
      by_cases e : v = u
      · rw [e, h1, hu']
      · exact b v (mem_erase.2 ⟨e, hv⟩)

/-- Schauz, Lemma 2.2 (iv). -/
theorem exists_tail (q : MvPolynomial V ℤ) (γ : V → ℕ) (C : Finset V) (h : tail q γ C ≠ 0) :
    ∃ C' ⊆ C, ∃ γ' : V → ℕ, (∀ v, γ' v ≤ γ v) ∧ (∀ v ∈ C', γ' v = 0) ∧
      (∀ v ∈ C \ C', γ' v < γ v) ∧ tail q γ' C' ≠ 0 := by
  induction hn : ∑ v ∈ C, γ v + #C using Nat.strong_induction_on generalizing γ C with
  | _ n ih =>
    by_cases h0 : ∀ v ∈ C, γ v = 0
    · exact ⟨C, Subset.rfl, γ, fun _ => le_rfl, h0, by simp, h⟩
    push Not at h0
    obtain ⟨u, hu, hu0⟩ := h0
    have hγ : 0 < γ u := Nat.pos_of_ne_zero hu0
    set γ1 := Function.update γ u (γ u - 1) with hγ1
    have hle : ∀ v, γ1 v ≤ γ v := fun v => by
      by_cases e : v = u
      · subst e
        simp [hγ1]
      · simp [hγ1, e]
    have hlt : γ1 u < γ u := by
      simp only [hγ1, Function.update_self]
      omega
    have hstep := tail_step q γ C hu hγ
    rw [← hγ1] at hstep
    by_cases h1 : tail q γ1 C = 0
    · have h2 : tail q γ1 (C.erase u) ≠ 0 := fun h2 => h (by rw [h1, h2, add_zero] at hstep; exact hstep.symm)
      have hm : ∑ v ∈ C.erase u, γ1 v + #(C.erase u) < n := by
        have e1 : ∑ v ∈ C.erase u, γ1 v ≤ ∑ v ∈ C, γ v :=
          (sum_le_sum fun v _ => hle v).trans (sum_le_sum_of_subset (erase_subset _ _))
        have e2 := card_erase_lt_of_mem hu
        omega
      obtain ⟨C', hC', γ', a, b, c, d⟩ := ih _ hm γ1 (C.erase u) h2 rfl
      refine ⟨C', hC'.trans (erase_subset _ _), γ', fun v => (a v).trans (hle v), b,
        fun v hv => ?_, d⟩
      rw [mem_sdiff] at hv
      by_cases e : v = u
      · subst e
        exact (a v).trans_lt hlt
      · exact (c v (mem_sdiff.2 ⟨mem_erase.2 ⟨e, hv.1⟩, hv.2⟩)).trans_le (hle v)
    · have hm : ∑ v ∈ C, γ1 v + #C < n := by
        have : ∑ v ∈ C, γ1 v < ∑ v ∈ C, γ v := sum_lt_sum (fun v _ => hle v) ⟨u, hu, hlt⟩
        omega
      obtain ⟨C', hC', γ', a, b, c, d⟩ := ih _ hm γ1 C h1 rfl
      exact ⟨C', hC', γ', fun v => (a v).trans (hle v), b, fun v hv => (c v hv).trans_le (hle v), d⟩

/-- When `γ` vanishes on `C`, the tail sum is a coefficient of `q` with `x_C := 1`. -/
theorem tail_eq_coeff (q : MvPolynomial V ℤ) (γ : V →₀ ℕ) (C : Finset V) (hγ : ∀ v ∈ C, γ v = 0) :
    tail q γ C = (aeval (fun v => if v ∈ C then (1 : MvPolynomial V ℤ) else X v) q).coeff γ := by
  have hm : ∀ (δ : V →₀ ℕ) (r : ℤ),
      aeval (fun v => if v ∈ C then (1 : MvPolynomial V ℤ) else X v) (monomial δ r)
        = monomial (δ.filter (· ∉ C)) r := by
    intro δ r
    rw [aeval_monomial, monomial_eq, algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ C
    · simp [hv]
    · simp [hv]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [hm, coeff_monomial]
  rw [← sum_filter]
  refine sum_congr (filter_congr fun δ _ => ?_) fun _ _ => rfl
  constructor
  · rintro ⟨a, _⟩
    ext v
    by_cases hv : v ∈ C
    · simp [hv, hγ v hv]
    · simp [hv, a v hv]
  · intro e
    refine ⟨fun v hv => ?_, fun v hv => by simp [hγ v hv]⟩
    rw [← e]
    simp [hv]

def within (D : Finset (V × V)) (S : Finset V) : Finset (V × V) := {a ∈ D | a.1 ∈ S ∧ a.2 ∈ S}

theorem paintable_of_coeff {H : SimpleGraph V} {D : Finset (V × V)} (hD : IsOrientation H D)
    (S : Finset V) (α : V → ℕ) (β : V →₀ ℕ) (hβ : ∀ v, β v ≤ α v)
    (h : (arcPoly (within D S)).coeff β ≠ 0) : Paintable H S α := by
  induction hn : ∑ v ∈ S, α v + #S using Nat.strong_induction_on generalizing S α β with
  | _ n ih =>
    refine Paintable.intro S α fun U hUS hU => ?_
    set q := arcPoly (within D S) with hq
    have h0 : tail q β U ≠ 0 := by
      have : tail q β U = q.coeff β := by
        unfold tail
        rw [sum_eq_single β]
        · intro δ hδ hne
          exfalso
          rw [mem_filter, mem_support_iff] at hδ
          have hle : β ≤ δ := fun v => by
            by_cases hv : v ∈ U
            · exact hδ.2.2 v hv
            · exact (hδ.2.1 v hv).ge
          have d1 := (arcPoly_isHomogeneous (within D S)) hδ.1
          have d2 := (arcPoly_isHomogeneous (within D S)) h
          rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at d1 d2
          have e : β + (δ - β) = δ := add_tsub_cancel_of_le hle
          have e' := congrArg Finsupp.degree e
          rw [map_add, d1, d2] at e'
          have : δ - β = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
          exact hne (by rw [← e, this, add_zero])
        · intro hn'
          refine (notMem_support_iff.1 fun hs => hn' (mem_filter.2 ⟨hs, ?_, ?_⟩))
          · exact fun _ _ => rfl
          · exact fun _ _ => le_rfl
      rwa [this]
    obtain ⟨C, hCU, γ, hγβ, hγ0, hγlt, hT⟩ := exists_tail q β U h0
    set γF : V →₀ ℕ := Finsupp.equivFunOnFinite.symm γ with hγF
    have hT' := tail_eq_coeff q γF C (fun v hv => hγ0 v hv)
    change tail q γ C = _ at hT'
    rw [hT'] at hT
    set f : V → MvPolynomial V ℤ := fun v => if v ∈ C then 1 else X v with hf
    have hind : ∀ u ∈ C, ∀ v ∈ C, ¬H.Adj u v := by
      intro u hu v hv huv
      apply hT
      have harc : ∃ a ∈ within D S, a.1 ∈ C ∧ a.2 ∈ C := by
        by_cases hm : (u, v) ∈ D
        · exact ⟨(u, v), mem_filter.2 ⟨hm, hUS (hCU hu), hUS (hCU hv)⟩, hu, hv⟩
        · have : (v, u) ∈ D := by
            by_contra h'
            exact hm ((hD.2 u v huv).2 h')
          exact ⟨(v, u), mem_filter.2 ⟨this, hUS (hCU hv), hUS (hCU hu)⟩, hv, hu⟩
      obtain ⟨a, ha, h1, h2⟩ := harc
      have : aeval f q = 0 := by
        rw [hq, arcPoly, map_prod]
        exact prod_eq_zero ha (by simp [hf, h1, h2])
      rw [this]
      rfl
    have hfac : aeval f q = arcPoly (within D (S \ C))
        * ∏ a ∈ within D S \ within D (S \ C), aeval f (X a.1 - X a.2 : MvPolynomial V ℤ) := by
      have hsub : within D (S \ C) ⊆ within D S := by
        intro a ha
        simp only [within, mem_filter, mem_sdiff] at ha ⊢
        exact ⟨ha.1, ha.2.1.1, ha.2.2.1⟩
      rw [hq, arcPoly, map_prod, ← prod_sdiff hsub, mul_comm]
      congr 1
      refine prod_congr rfl fun a ha => ?_
      simp only [within, mem_filter, mem_sdiff] at ha
      simp [hf, ha.2.1.2, ha.2.2.2]
    have hβ' : ∃ β' : V →₀ ℕ, β' ≤ γF ∧ (arcPoly (within D (S \ C))).coeff β' ≠ 0 := by
      rw [hfac, coeff_mul] at hT
      obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hT
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      exact ⟨x.1, hx ▸ le_self_add, left_ne_zero_of_mul hne⟩
    obtain ⟨β', hβ'le, hβ'ne⟩ := hβ'
    have hγU : ∀ u ∈ U \ C, γ u < α u := fun u hu => (hγlt u hu).trans_le (hβ u)
    refine ⟨C, hCU, hind, fun u hu => (Nat.zero_le _).trans_lt (hγU u hu), ?_⟩
    set α' : V → ℕ := fun v => if v ∈ U \ C then α v - 1 else α v with hα'
    have hα'le : ∀ v, α' v ≤ α v := fun v => by
      simp only [hα']
      split_ifs <;> omega
    have hm : ∑ v ∈ S \ C, α' v + #(S \ C) < n := by
      obtain ⟨u, hu⟩ := hU
      have e1 : ∑ v ∈ S \ C, α' v ≤ ∑ v ∈ S, α v :=
        (sum_le_sum fun v _ => hα'le v).trans (sum_le_sum_of_subset sdiff_subset)
      by_cases hC : C.Nonempty
      · have : #(S \ C) < #S := by
          apply card_lt_card
          obtain ⟨c, hc⟩ := hC
          exact ⟨sdiff_subset, fun hs => (mem_sdiff.1 (hs (hUS (hCU hc)))).2 hc⟩
        omega
      · rw [not_nonempty_iff_eq_empty] at hC
        have : ∑ v ∈ S, α' v < ∑ v ∈ S, α v := by
          refine sum_lt_sum (fun v _ => hα'le v) ⟨u, hUS hu, ?_⟩
          have hu' : u ∈ U \ C := by simp [hC, hu]
          have := hγU u hu'
          simp only [hα', if_pos hu']
          omega
        rw [hC, sdiff_empty]
        omega
    refine ih _ hm (S \ C) α' β' (fun v => ?_) hβ'ne rfl
    have h1 : β' v ≤ γ v := hβ'le v
    simp only [hα']
    split_ifs with hv
    · have := hγU v hv
      omega
    · exact h1.trans ((hγβ v).trans (hβ v))

/-! ### Lower bounds -/

theorem colorable_of_paintable {H : SimpleGraph V} {S : Finset V} {α : V → ℕ}
    (h : Paintable H S α) (k : ℕ) (hk : ∀ v ∈ S, α v < k) :
    ∃ f : V → ℕ, (∀ v ∈ S, f v < k) ∧ ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → f u ≠ f v := by
  induction h generalizing k with
  | strategy S α C₀ legal next ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨hC, hind, hpos⟩ := legal S Subset.rfl hS
    have hk0 : 0 < k := by
      obtain ⟨v, hv⟩ := hS
      exact (Nat.zero_le _).trans_lt (hk v hv)
    set C := C₀ S with hCdef
    have hbound : ∀ v ∈ S \ C, (if v ∈ S \ C then α v - 1 else α v) < k - 1 := by
      intro v hv
      rw [if_pos hv]
      have := hpos v hv
      have := hk v (mem_sdiff.1 hv).1
      omega
    obtain ⟨f, hf, hprop⟩ := ih S Subset.rfl hS (k - 1) hbound
    refine ⟨fun v => if v ∈ C then k - 1 else f v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · dsimp only
      split_ifs with h
      · omega
      · have := hf v (mem_sdiff.2 ⟨hv, h⟩)
        omega
    · dsimp only
      split_ifs with h1 h2 h2
      · exact absurd huv (hind u h1 v h2)
      · have := hf v (mem_sdiff.2 ⟨hv, h2⟩)
        omega
      · have := hf u (mem_sdiff.2 ⟨hu, h1⟩)
        omega
      · exact hprop u (mem_sdiff.2 ⟨hu, h1⟩) v (mem_sdiff.2 ⟨hv, h2⟩) huv

/-- All four parameters equal `k` once `H` has a `k`-clique and an orientation coefficient at
exponents `< k` is nonzero. -/
theorem four_numbers {H : SimpleGraph V} {D : Finset (V × V)} (hD : IsOrientation H D)
    (t : V →₀ ℕ) (ht : (arcPoly D).coeff t ≠ 0) (k : ℕ) (hk : 0 < k) (htk : ∀ v, t v < k)
    (clique : Fin k → V) (hcl : ∀ i j, i ≠ j → H.Adj (clique i) (clique j)) :
    alonTarsiNumber H = k ∧ paintNumber H = k ∧ listChromaticNumber H = k
      ∧ H.chromaticNumber = k := by
  have lower : ∀ (m : ℕ) (f : V → ℕ), (∀ v, f v < m) → (∀ u v, H.Adj u v → f u ≠ f v) → k ≤ m := by
    intro m f hf hp
    have hinj : Function.Injective (fun i => (⟨f (clique i), hf _⟩ : Fin m)) := by
      intro i j h
      by_contra hne
      exact hp _ _ (hcl i j hne) (Fin.mk.inj h)
    simpa using Fintype.card_le_of_injective _ hinj
  have hlist : ListColorable H k := fun L hL =>
    exists_listColoring hD t ht L fun v => (htk v).trans_le (hL v)
  have hcol : H.Colorable k := by
    obtain ⟨c, hc⟩ := hlist (fun _ => range k) (by simp)
    refine ⟨SimpleGraph.Coloring.mk (fun v => (⟨c v, mem_range.1 (hc v)⟩ : Fin k)) ?_⟩
    intro u v huv h
    exact c.valid huv (Fin.mk.inj h)
  have colLower : ∀ m, H.Colorable m → k ≤ m := by
    rintro m ⟨c⟩
    exact lower m (fun v => (c v : ℕ)) (fun v => (c v).isLt)
      fun u v huv h => c.valid huv (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Alon–Tarsi number
    have mem : k ∈ {k | ∃ D, IsOrientation H D ∧ (∀ v, outdeg D v < k) ∧ EE D ≠ EO D} := by
      have h' := ht
      rw [arcPoly_expand, coeff_sum] at h'
      obtain ⟨A, hA, hne⟩ := exists_ne_zero_of_sum_ne_zero h'
      rw [mem_powerset] at hA
      rw [coeff_monomial] at hne
      have hexp : ∑ a ∈ A, Finsupp.single a.2 1 + ∑ a ∈ D \ A, Finsupp.single a.1 1 = t := by
        by_contra hc
        exact hne (if_neg hc)
      -- reverse the arcs of `A`
      set D' := D \ A ∪ A.image Prod.swap with hD'
      have hdisj : Disjoint (D \ A) (A.image Prod.swap) := by
        rw [disjoint_left]
        intro a ha hb
        obtain ⟨b, hbA, rfl⟩ := mem_image.1 hb
        have h1 := (mem_sdiff.1 ha).1
        have h2 := hA hbA
        exact (hD.2 _ _ (hD.1 _ h2)).1 h2 h1
      have hout : outdegF D' = t := by
        ext v
        rw [outdegF_apply, ← hexp, Finsupp.add_apply, sum_single_apply, sum_single_apply]
        unfold outdeg
        rw [hD', filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), filter_image,
          card_image_of_injective _ Prod.swap_injective, add_comm]
        rfl
      have hor : IsOrientation H D' := by
        constructor
        · intro a ha
          rcases mem_union.1 ha with ha | ha
          · exact hD.1 _ (mem_sdiff.1 ha).1
          · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
            exact (hD.1 _ (hA hb)).symm
        · intro u v huv
          have mem' : ∀ x y, (x, y) ∈ D' ↔ ((x, y) ∈ D ∧ (x, y) ∉ A) ∨ (y, x) ∈ A := by
            intro x y
            simp only [hD', mem_union, mem_sdiff, mem_image]
            constructor
            · rintro (h | ⟨⟨a, b⟩, h, e⟩)
              · exact Or.inl h
              · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
                exact Or.inr (e.1 ▸ e.2 ▸ h)
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨_, h, rfl⟩
          have h1 := hD.2 u v huv
          have h2 : (u, v) ∈ A → (u, v) ∈ D := fun h => hA h
          have h3 : (v, u) ∈ A → (v, u) ∈ D := fun h => hA h
          rw [mem', mem']
          tauto
      have hpoly : arcPoly D' = (-1) ^ #A * arcPoly D := by
        unfold arcPoly
        rw [hD', prod_union hdisj, prod_image Prod.swap_injective.injOn, ← prod_sdiff hA]
        have : ∏ x ∈ A, (X x.swap.1 - X x.swap.2 : MvPolynomial V ℤ)
            = (-1) ^ #A * ∏ a ∈ A, (X a.1 - X a.2) := by
          rw [← prod_neg]
          exact prod_congr rfl fun a _ => by simp
        rw [this]
        ring
      refine ⟨D', hor, fun v => ?_, ?_⟩
      · have : outdeg D' v = t v := by rw [← outdegF_apply, hout]
        rw [this]
        exact htk v
      · intro e
        have h1 := coeff_arcPoly_outdeg D'
        rw [e, sub_self, hout, hpoly,
          show ((-1) ^ #A : MvPolynomial V ℤ) = C ((-1) ^ #A) by simp, coeff_C_mul] at h1
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ht h1
    refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨k, mem⟩ ?_)
    rintro m ⟨D', hD', hout, hne⟩
    have hc : (arcPoly D').coeff (outdegF D') ≠ 0 := by
      rw [coeff_arcPoly_outdeg, sub_ne_zero]
      exact_mod_cast hne
    obtain ⟨c, hc'⟩ := exists_listColoring hD' _ hc (fun _ => range m) (by simpa using hout)
    exact lower m c (fun v => mem_range.1 (hc' v)) fun u v huv => c.valid huv
  · -- paint number
    have mem : IsPaintable H k := by
      refine ⟨hk, paintable_of_coeff hD univ (fun _ => k - 1) t
        (fun v => by have := htk v; show t v ≤ k - 1; omega) ?_⟩
      have : within D univ = D := by simp [within]
      rwa [this]
    refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨k, mem⟩ ?_)
    rintro m ⟨hm, hP⟩
    obtain ⟨f, hf, hp⟩ := colorable_of_paintable hP m (fun _ _ => by omega)
    exact lower m f (fun v => hf v (mem_univ _)) fun u v huv => hp u (mem_univ _) v (mem_univ _) huv
  · -- list chromatic number
    refine le_antisymm (Nat.sInf_le hlist) (le_csInf ⟨k, hlist⟩ ?_)
    intro m hm
    obtain ⟨c, hc⟩ := hm (fun _ => range m) (by simp)
    exact lower m c (fun v => mem_range.1 (hc v)) fun u v huv => c.valid huv
  · -- chromatic number
    refine le_antisymm (SimpleGraph.chromaticNumber_le_iff_colorable.2 hcol) ?_
    exact SimpleGraph.le_chromaticNumber_iff_colorable.2 colLower

/-! ### Quantitative Nullstellensatz -/

theorem coeff_eq_sum_eval {γ : Type*} [Fintype γ] [DecidableEq γ] (val : γ → ℚ)
    (hval : Function.Injective val) (k : ℕ) (hk : Fintype.card γ = k + 1)
    (q : MvPolynomial V ℚ) (hq : q.IsHomogeneous (Fintype.card V * k)) :
    q.coeff (Finsupp.equivFunOnFinite.symm fun _ => k)
      = ∑ c : V → γ, eval (fun v => val (c v)) q
          / ∏ v, ∏ b ∈ univ.erase (c v), (val (c v) - val b) := by
  set N : γ → ℚ := fun a => ∏ b ∈ univ.erase a, (val a - val b) with hN
  have lag : ∀ n ≤ k, ∑ a, val a ^ n / N a = if n = k then 1 else 0 := by
    intro n hn
    have h := Lagrange.coeff_eq_sum (s := univ) (v := val) hval.injOn
      (P := (Polynomial.X ^ n : Polynomial ℚ)) (by
        rw [Polynomial.degree_X_pow, card_univ, hk]
        exact_mod_cast Nat.lt_succ_of_le hn)
    rw [card_univ, hk, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [← h]
    simp only [eq_comm]
  set t : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k with ht
  have mono : ∀ δ ∈ q.support, ∑ c : V → γ, (∏ v, val (c v) ^ δ v) / ∏ v, N (c v)
      = if δ = t then 1 else 0 := by
    intro δ hδ
    have h1 : ∑ c : V → γ, (∏ v, val (c v) ^ δ v) / ∏ v, N (c v)
        = ∏ v, ∑ a, val a ^ δ v / N a := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun c _ => (prod_div_distrib _ _).symm
    rw [h1]
    split_ifs with h
    · refine prod_eq_one fun v _ => ?_
      have : δ v = k := by rw [h]; rfl
      rw [this, lag k le_rfl, if_pos rfl]
    · have hd : ∑ v, δ v = ∑ _v : V, k := by
        have := hq (mem_support_iff.1 hδ)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype] at this
        rw [this, sum_const, card_univ, smul_eq_mul]
      have : ∃ v, δ v < k := by
        by_contra hc
        push Not at hc
        apply h
        ext v
        have := (sum_eq_sum_iff_of_le (s := univ) (fun v _ => hc v)).1 hd.symm v (mem_univ _)
        exact this.symm
      obtain ⟨v, hv⟩ := this
      refine prod_eq_zero (mem_univ v) ?_
      rw [lag _ hv.le, if_neg hv.ne]
  have expand : ∑ c : V → γ, eval (fun v => val (c v)) q / ∏ v, N (c v)
      = ∑ δ ∈ q.support, q.coeff δ * ∑ c : V → γ, (∏ v, val (c v) ^ δ v) / ∏ v, N (c v) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [eval_eq', sum_div]
    exact sum_congr rfl fun δ _ => mul_div_assoc _ _ _
  change q.coeff t = ∑ c : V → γ, eval (fun v => val (c v)) q / ∏ v, N (c v)
  rw [expand, sum_congr rfl fun δ hδ => by rw [mono δ hδ]]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with h
  · rfl
  · exact notMem_support_iff.1 h

end General

end ListEdge

/-! ## The graphs `G_p` -/

namespace ListEdge

open Finset MvPolynomial

/-- `G_p = (C_p ⊔ C_p) ∪ (K_{p,p} - M_0)` on `F_p × {0,1}`. -/
def G (p : ℕ) : SimpleGraph (ZMod p × Fin 2) :=
  SimpleGraph.fromRel fun v w => (v.2 = w.2 ∧ w.1 = v.1 + 1) ∨ (v.2 ≠ w.2 ∧ v.1 ≠ w.1)

instance (p : ℕ) : DecidableRel (G p).Adj := by
  unfold G
  intro a b
  simp only [SimpleGraph.fromRel_adj]
  infer_instance

section Gp

variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_zmod (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])

abbrev Cross (p : ℕ) := {q : ZMod p × ZMod p // q.1 ≠ q.2}

/-- Edge names: `x ↦ {(x,0),(x+1,0)}`, `x ↦ {(x,1),(x+1,1)}`, `(x,y) ↦ {(x,0),(y,1)}`. -/
abbrev Edge (p : ℕ) := ZMod p ⊕ ZMod p ⊕ Cross p

def ends : Edge p → Sym2 (ZMod p × Fin 2)
  | .inl x => s((x, 0), (x + 1, 0))
  | .inr (.inl x) => s((x, 1), (x + 1, 1))
  | .inr (.inr q) => s((q.1.1, 0), (q.1.2, 1))

theorem ends_mem_edgeSet (e : Edge p) : ends e ∈ (G p).edgeSet := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  rcases e with x | x | ⟨⟨x, y⟩, h⟩
  · exact ⟨fun c => h1 (by simpa using (Prod.mk.inj c).1.symm), Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨fun c => h1 (by simpa using (Prod.mk.inj c).1.symm), Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    exact ⟨fun c => h01 (Prod.mk.inj c).2, Or.inl (Or.inr ⟨h01, h⟩)⟩

theorem cycle_pair_inj (hp : p ≠ 2) {i : Fin 2} {x y : ZMod p}
    (h : s((x, i), (x + 1, i)) = s((y, i), (y + 1, i))) : x = y := by
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact (Prod.mk.inj h1).1
  · have a := (Prod.mk.inj h1).1
    have b := (Prod.mk.inj h2).1
    exact absurd (show (2 : ZMod p) = 0 by linear_combination b - a) (two_ne_zero_zmod hp)

theorem ends_injective (hp : p ≠ 2) : Function.Injective (ends (p := p)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rintro (x | x | ⟨⟨x, y⟩, h⟩) (x' | x' | ⟨⟨x', y'⟩, h'⟩) e
  · rw [cycle_pair_inj hp e]
  · simp [ends] at e
  · simp [ends] at e
  · simp [ends] at e
  · rw [cycle_pair_inj hp e]
  · simp [ends] at e
  · simp [ends] at e
  · simp [ends] at e
  · simp only [ends, Sym2.eq_iff, Prod.mk.injEq] at e
    rcases e with ⟨⟨a, _⟩, b, _⟩ | ⟨⟨_, c⟩, _⟩
    · subst a b
      rfl
    · exact absurd c h01

theorem ends_surjective (s : Sym2 (ZMod p × Fin 2)) (hs : s ∈ (G p).edgeSet) :
    ∃ e : Edge p, ends e = s := by
  induction s using Sym2.ind with
  | _ a b =>
    obtain ⟨x, i⟩ := a
    obtain ⟨y, j⟩ := b
    obtain ⟨_, hr⟩ := hs
    have cyc : ∀ (x : ZMod p) (i : Fin 2), ∃ e : Edge p, ends e = s((x, i), (x + 1, i)) := by
      intro x i
      fin_cases i
      · exact ⟨.inl x, rfl⟩
      · exact ⟨.inr (.inl x), rfl⟩
    have cross : ∀ (x y : ZMod p) (i j : Fin 2), i ≠ j → x ≠ y →
        ∃ e : Edge p, ends e = s((x, i), (y, j)) := by
      intro x y i j hij hxy
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨.inr (.inr ⟨(x, y), hxy⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨(y, x), hxy.symm⟩), Sym2.eq_swap⟩
      · exact absurd rfl hij
    rcases hr with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · dsimp only at h1 h2
      subst h1 h2
      exact cyc x i
    · exact cross x y i j h1 h2
    · dsimp only at h1 h2
      subst h1 h2
      rw [Sym2.eq_swap]
      exact cyc y j
    · exact cross x y i j h1.symm h2.symm

/-- The edges of `G_p`. -/
noncomputable def edgeEquiv (hp : p ≠ 2) : Edge p ≃ (G p).edgeSet :=
  Equiv.ofBijective (fun e => ⟨ends e, ends_mem_edgeSet e⟩)
    ⟨fun _ _ h => ends_injective hp (Subtype.mk.inj h), fun s => by
      obtain ⟨e, he⟩ := ends_surjective s.1 s.2
      exact ⟨e, Subtype.ext he⟩⟩

/-! ### Local structure at a vertex -/

/-- Names of the `p+1` neighbours of a vertex: the two cycle directions and the `p-1` nonzero
differences `y - x` of cross edges. -/
abbrev Nb (p : ℕ) := Bool ⊕ {d : ZMod p // d ≠ 0}

def loc : ZMod p × Fin 2 → Nb p → Edge p
  | (x, 0), .inl true => .inl x
  | (x, 0), .inl false => .inl (x - 1)
  | (x, 0), .inr d => .inr (.inr ⟨(x, x + d.1), fun h => d.2 (by linear_combination -h)⟩)
  | (x, 1), .inl true => .inr (.inl x)
  | (x, 1), .inl false => .inr (.inl (x - 1))
  | (x, 1), .inr d => .inr (.inr ⟨(x - d.1, x), fun h => d.2 (by linear_combination -h)⟩)

theorem card_Nb : Fintype.card (Nb p) = p + 1 := by
  have := (Fact.out : p.Prime).two_le
  rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype_compl, ZMod.card,
    Fintype.card_subtype_eq]
  omega

theorem mem_ends_iff (e : Edge p) (v : ZMod p × Fin 2) : v ∈ ends e ↔ ∃ n, loc v n = e := by
  obtain ⟨z, i⟩ := v
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  fin_cases i
  · change (z, (0 : Fin 2)) ∈ ends e ↔ ∃ n, loc (z, 0) n = e
    constructor
    · intro h
      rcases e with x | x | ⟨⟨x, y⟩, hxy⟩
      · rcases Sym2.mem_iff.1 h with h | h
        · exact ⟨.inl true, by rw [(Prod.mk.inj h).1]; rfl⟩
        · exact ⟨.inl false, by rw [(Prod.mk.inj h).1]; simp [loc]⟩
      · rcases Sym2.mem_iff.1 h with h | h <;> exact absurd (Prod.mk.inj h).2 h01
      · rcases Sym2.mem_iff.1 h with h | h
        · have := (Prod.mk.inj h).1
          subst this
          exact ⟨.inr ⟨y - z, sub_ne_zero.2 (Ne.symm hxy)⟩, by simp [loc]⟩
        · exact absurd (Prod.mk.inj h).2 h01
    · rintro ⟨(b | d), rfl⟩
      · cases b <;> simp [loc, ends]
      · simp [loc, ends]
  · change (z, (1 : Fin 2)) ∈ ends e ↔ ∃ n, loc (z, 1) n = e
    constructor
    · intro h
      rcases e with x | x | ⟨⟨x, y⟩, hxy⟩
      · rcases Sym2.mem_iff.1 h with h | h <;> exact absurd (Prod.mk.inj h).2 h01.symm
      · rcases Sym2.mem_iff.1 h with h | h
        · exact ⟨.inl true, by rw [(Prod.mk.inj h).1]; rfl⟩
        · exact ⟨.inl false, by rw [(Prod.mk.inj h).1]; simp [loc]⟩
      · rcases Sym2.mem_iff.1 h with h | h
        · exact absurd (Prod.mk.inj h).2 h01.symm
        · have := (Prod.mk.inj h).1
          subst this
          exact ⟨.inr ⟨z - x, sub_ne_zero.2 (Ne.symm hxy)⟩, by simp [loc]⟩
    · rintro ⟨(b | d), rfl⟩
      · cases b <;> simp [loc, ends]
      · simp [loc, ends]

theorem loc_injective (v : ZMod p × Fin 2) : Function.Injective (loc v) := by
  have h1 : ∀ x : ZMod p, x ≠ x - 1 := fun x h => one_ne_zero (α := ZMod p) (by linear_combination h)
  obtain ⟨z, i⟩ := v
  fin_cases i
  · change Function.Injective (loc (z, 0))
    rintro ((_ | _) | d) ((_ | _) | d') h <;> simp [loc, h1, (h1 _).symm] at h ⊢
    exact Subtype.ext h
  · change Function.Injective (loc (z, 1))
    rintro ((_ | _) | d) ((_ | _) | d') h <;> simp [loc, h1, (h1 _).symm] at h ⊢
    exact Subtype.ext h

/-- Translation of edges. -/
def tr (a : ZMod p) : Edge p → Edge p
  | .inl x => .inl (x + a)
  | .inr (.inl x) => .inr (.inl (x + a))
  | .inr (.inr q) => .inr (.inr ⟨(q.1.1 + a, q.1.2 + a), fun h => q.2 (add_right_cancel h)⟩)

theorem tr_zero (e : Edge p) : tr 0 e = e := by
  rcases e with x | x | ⟨⟨x, y⟩, h⟩ <;> simp [tr]

theorem tr_tr (a b : ZMod p) (e : Edge p) : tr a (tr b e) = tr (b + a) e := by
  rcases e with x | x | ⟨⟨x, y⟩, h⟩ <;> simp [tr, add_assoc]

def mv (a : ZMod p) (v : ZMod p × Fin 2) : ZMod p × Fin 2 := (v.1 + a, v.2)

theorem tr_loc (a : ZMod p) (v : ZMod p × Fin 2) (n : Nb p) : tr a (loc v n) = loc (mv a v) n := by
  obtain ⟨z, i⟩ := v
  fin_cases i
  · change tr a (loc (z, 0) n) = loc (z + a, 0) n
    rcases n with (_ | _) | d <;> simp [loc, tr] <;> ring
  · change tr a (loc (z, 1) n) = loc (z + a, 1) n
    rcases n with (_ | _) | d <;> simp [loc, tr] <;> ring

/-! ### Edge colourings and their signs -/

abbrev Col (p : ℕ) := Option (ZMod p)

theorem card_Nb_Col : Fintype.card (Nb p) = Fintype.card (Col p) := by
  rw [card_Nb, Fintype.card_option, ZMod.card]

/-- A fixed reference bijection. -/
noncomputable def ρ : Nb p ≃ Col p := Fintype.equivOfCardEq card_Nb_Col

def Proper (c : Edge p → Col p) : Prop := ∀ v, Function.Injective fun n => c (loc v n)

noncomputable def lc {c : Edge p → Col p} (hc : Proper c) (v : ZMod p × Fin 2) : Nb p ≃ Col p :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hc v, card_Nb_Col⟩)

@[simp] theorem lc_apply {c : Edge p → Col p} (hc : Proper c) (v : ZMod p × Fin 2) (n : Nb p) :
    lc hc v n = c (loc v n) := rfl

/-- The sign of a proper edge colouring: the product over the vertices of the signs of the local
bijections. -/
noncomputable def sg {c : Edge p → Col p} (hc : Proper c) : ℤˣ :=
  ∏ v, Equiv.Perm.sign ((lc hc v).trans ρ.symm)

theorem sg_congr {c c' : Edge p → Col p} (hc : Proper c) (hc' : Proper c') (h : c = c') :
    sg hc = sg hc' := by
  subst h
  rfl

theorem proper_comp (σ : Equiv.Perm (Col p)) {c : Edge p → Col p} (hc : Proper c) :
    Proper (σ ∘ c) := fun v => σ.injective.comp (hc v)

theorem sg_comp (σ : Equiv.Perm (Col p)) {c : Edge p → Col p} (hc : Proper c) :
    sg (proper_comp σ hc) = sg hc := by
  have h : ∀ v, Equiv.Perm.sign ((lc (proper_comp σ hc) v).trans ρ.symm)
      = Equiv.Perm.sign ((ρ.trans σ).trans ρ.symm) * Equiv.Perm.sign ((lc hc v).trans ρ.symm) := by
    intro v
    rw [← map_mul]
    congr 1
    ext n
    simp [Equiv.Perm.mul_apply]
  unfold sg
  rw [prod_congr rfl fun v _ => h v, prod_mul_distrib, prod_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, mul_comm _ 2, pow_mul, Int.units_sq, one_pow, one_mul]

theorem proper_tr (a : ZMod p) {c : Edge p → Col p} (hc : Proper c) : Proper (c ∘ tr a) := by
  intro v
  simpa only [Function.comp_apply, tr_loc] using hc (mv a v)

def mvEquiv (a : ZMod p) : ZMod p × Fin 2 ≃ ZMod p × Fin 2 :=
  (Equiv.addRight a).prodCongr (Equiv.refl _)

theorem sg_tr (a : ZMod p) {c : Edge p → Col p} (hc : Proper c) : sg (proper_tr a hc) = sg hc := by
  refine Fintype.prod_equiv (mvEquiv a) _ _ fun v => ?_
  congr 1
  ext n
  change _ = ρ.symm (c (loc (mv a v) n))
  simp [tr_loc]

/-! ### Normalised colourings and the translation action -/

def v0 : ZMod p × Fin 2 := (0, 0)

def Normal (c : Edge p → Col p) : Prop := Proper c ∧ ∀ n, c (loc v0 n) = ρ n

theorem normal_unique {c c' : Edge p → Col p} (hc : Normal c) (hc' : Normal c')
    (σ : Equiv.Perm (Col p)) (h : c' = σ ∘ c) : c' = c := by
  have : σ = Equiv.refl _ := by
    ext1 x
    obtain ⟨n, rfl⟩ := (ρ (p := p)).surjective x
    have := hc'.2 n
    rw [h, Function.comp_apply, hc.2] at this
    exact this
  rw [h, this]
  rfl

/-- The colour permutation that normalises `c`. -/
noncomputable def nz {c : Edge p → Col p} (hc : Proper c) : Equiv.Perm (Col p) :=
  (lc hc v0).symm.trans ρ

theorem normal_nz {c : Edge p → Col p} (hc : Proper c) : Normal (nz hc ∘ c) := by
  refine ⟨proper_comp _ hc, fun n => ?_⟩
  have : (lc hc v0).symm (c (loc v0 n)) = n := (Equiv.symm_apply_eq _).2 rfl
  simp [nz, this]

abbrev NC (p : ℕ) [Fact p.Prime] := {c : Edge p → Col p // Normal c}

noncomputable def act (a : ZMod p) (c : NC p) : NC p :=
  ⟨nz (proper_tr a c.2.1) ∘ (c.1 ∘ tr a), normal_nz _⟩

theorem act_eq_of (a : ZMod p) (c d : NC p) (σ : Equiv.Perm (Col p)) (h : d.1 = σ ∘ (c.1 ∘ tr a)) :
    act a c = d := by
  apply Subtype.ext
  symm
  refine normal_unique (act a c).2 d.2 ((nz (proper_tr a c.2.1)).symm.trans σ) ?_
  rw [h]
  funext e
  simp [act]

theorem act_zero (c : NC p) : act 0 c = c := by
  refine act_eq_of 0 c c (Equiv.refl _) ?_
  funext e
  simp [tr_zero]

theorem act_act (a b : ZMod p) (c : NC p) : act a (act b c) = act (b + a) c := by
  refine act_eq_of a _ _ ((nz (proper_tr b c.2.1)).symm.trans (nz (proper_tr (b + a) c.2.1))) ?_
  funext e
  simp [act, tr_tr, add_comm a b]

noncomputable def nsg (c : NC p) : ℤ := (sg c.2.1 : ℤ)

theorem nsg_act (a : ZMod p) (c : NC p) : nsg (act a c) = nsg c := by
  exact congrArg Units.val
    ((sg_comp (nz (proper_tr a c.2.1)) (proper_tr a c.2.1)).trans (sg_tr a c.2.1))

/-- Sums of an invariant function under a permutation of order `p` reduce to fixed points. -/
theorem sum_eq_sum_fixed {X : Type*} [Fintype X] [DecidableEq X] (T : Equiv.Perm X)
    (hT : T ^ p = 1) (f : X → ℤ) (hf : ∀ x, f (T x) = f x) :
    ((∑ x, f x : ℤ) : ZMod p) = ((∑ x with T x = x, f x : ℤ) : ZMod p) := by
  have fib : ∀ s : Finset X, ∑ x ∈ s, f x = ∑ y ∈ univ.image f, y * #{x ∈ s | f x = y} := by
    intro s
    rw [← sum_fiberwise_of_maps_to (g := f) (t := univ.image f)
      (fun x _ => mem_image_of_mem _ (mem_univ _))]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun x hx => (mem_filter.1 hx).2, sum_const, nsmul_eq_mul, mul_comm]
  rw [fib, fib, Int.cast_sum, Int.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  congr 1
  refine (ZMod.natCast_eq_natCast_iff _ _ _).2 ?_
  have hinv : ∀ x, f x = y ↔ f (T x) = y := fun x => by rw [hf]
  set T' : Equiv.Perm {x // f x = y} := T.subtypePerm fun x => (hinv x).symm with hT'
  have hpow : T' ^ p ^ 1 = 1 := by
    rw [pow_one, hT', Equiv.Perm.subtypePerm_pow]
    ext x
    simp [hT]
  have hit : (⇑T')^[p ^ 1] = id := by
    rw [← Equiv.Perm.coe_pow, hpow]
    rfl
  have h := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hit
  have e1 : Fintype.card {x // f x = y} = #{x | f x = y} := Fintype.card_subtype _
  have e2 : Fintype.card (Function.fixedPoints T') = #{x ∈ {x | T x = x} | f x = y} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun x => ⟨⟨x.1, (mem_filter.1 x.2).2⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, congrArg Subtype.val x.2⟩, x.1.2⟩
    · exact Subtype.ext (mem_filter.1 (mem_filter.1 x.2).1).2
  rw [e1, e2] at h
  exact h

/-! ### The translation-fixed colourings -/

abbrev U0 (p : ℕ) := {u : ZMod p // u ≠ 0 ∧ u ≠ 1}

theorem card_compl_pair {a b : ZMod p} (h : a ≠ b) :
    Fintype.card {u : ZMod p // u ≠ a ∧ u ≠ b} = p - 2 := by
  rw [Fintype.card_of_subtype (univ \ {a, b}) (by simp [not_or]),
    card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_pair h]

/-- Partial orthomorphisms: `ψ ∈ B(1,1)`. -/
abbrev B1 (p : ℕ) := {ψ : Equiv.Perm (U0 p) // Function.Injective fun u => (ψ u).1 - u.1}

/-- The two lifts `t` of `ψ`. -/
def Lift (ψ : Equiv.Perm (U0 p)) (t : ZMod p) : Prop :=
  t ≠ 0 ∧ ∀ u, (ψ u).1 - u.1 ≠ t ∧ (ψ u).1 - u.1 ≠ -t

instance (ψ : Equiv.Perm (U0 p)) : DecidablePred (Lift ψ) := fun t => by
  unfold Lift; infer_instance

theorem two_mul_ne_zero' (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) : (0 : ZMod p) ≠ 2 * t :=
  (mul_ne_zero (two_ne_zero_zmod hp) ht).symm

section Base

variable (hp : p ≠ 2) (t : ZMod p) (ψ : Equiv.Perm (U0 p))
  (hψ : Function.Injective fun u => (ψ u).1 - u.1) (ht : Lift ψ t)

include hp hψ ht in
/-- `u ↦ φ u - u` is a bijection `F_p \ {0,1} → F_p \ {0,2t}`. -/
theorem diff_bijective : Function.Bijective
    (fun u : U0 p => (⟨(ψ u).1 + t - u.1, by
      constructor
      · intro h
        exact (ht.2 u).2 (by linear_combination h)
      · intro h
        exact (ht.2 u).1 (by linear_combination h)⟩ : {d : ZMod p // d ≠ 0 ∧ d ≠ 2 * t})) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u v h => hψ ?_, ?_⟩
  · have := Subtype.mk.inj h
    dsimp only
    linear_combination this
  · rw [card_compl_pair zero_ne_one, card_compl_pair (two_mul_ne_zero' hp ht.1)]

noncomputable def diffE : U0 p ≃ {d : ZMod p // d ≠ 0 ∧ d ≠ 2 * t} :=
  Equiv.ofBijective _ (diff_bijective hp t ψ hψ ht)

/-- The `τ`-invariant colouring: colour `none` is `M_{2t}`, colour `some s` is `τ^s F_0`. -/
noncomputable def base : Edge p → Col p
  | .inl x => some x
  | .inr (.inl x) => some (x - t)
  | .inr (.inr q) =>
    if h : q.1.2 - q.1.1 = 2 * t then none
    else some (q.1.1 - ((diffE hp t ψ hψ ht).symm
      ⟨q.1.2 - q.1.1, sub_ne_zero.2 q.2.symm, h⟩).1)

/-- Translation of colours. -/
def shift (a : ZMod p) : Equiv.Perm (Col p) := (Equiv.addRight a).optionCongr

theorem base_tr (a : ZMod p) (e : Edge p) :
    base hp t ψ hψ ht (tr a e) = shift a (base hp t ψ hψ ht e) := by
  rcases e with x | x | ⟨⟨x, y⟩, h⟩
  · rfl
  · simp [base, tr, shift]
    ring
  · have e1 : y + a - (x + a) = y - x := by ring
    simp only [base, tr, e1]
    split_ifs with h2
    · rfl
    · simp [shift]
      ring

theorem base_cross (x : ZMod p) (u : U0 p) (y : ZMod p) (h : x ≠ y)
    (hy : y - x = (ψ u).1 + t - u.1) :
    base hp t ψ hψ ht (.inr (.inr ⟨(x, y), h⟩)) = some (x - u.1) := by
  have h2 : y - x ≠ 2 * t := by
    rw [hy]
    intro c
    exact (ht.2 u).1 (by linear_combination c)
  have h3 : (diffE hp t ψ hψ ht).symm ⟨y - x, sub_ne_zero.2 h.symm, h2⟩ = u := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext hy
  simp only [base, dif_neg h2, h3]

theorem base_loc_surj (i : Fin 2) :
    Function.Surjective fun n => base hp t ψ hψ ht (loc (0, i) n) := by
  have h2t : (2 * t : ZMod p) ≠ 0 := (two_mul_ne_zero' hp ht.1).symm
  intro col
  fin_cases i
  · change ∃ n, base hp t ψ hψ ht (loc (0, 0) n) = col
    rcases col with _ | z
    · refine ⟨.inr ⟨2 * t, h2t⟩, ?_⟩
      simp [loc, base]
    by_cases h0 : z = 0
    · exact ⟨.inl true, by simp [loc, base, h0]⟩
    by_cases h1 : z = -1
    · exact ⟨.inl false, by simp [loc, base, h1]⟩
    set u : U0 p := ⟨-z, neg_ne_zero.2 h0, fun c => h1 (by linear_combination -c)⟩ with hu
    have hd := (diffE hp t ψ hψ ht u).2
    refine ⟨.inr ⟨(ψ u).1 + t - u.1, hd.1⟩, ?_⟩
    simp only [loc]
    rw [base_cross hp t ψ hψ ht 0 u _ _ (by ring)]
    simp [hu]
  · change ∃ n, base hp t ψ hψ ht (loc (0, 1) n) = col
    rcases col with _ | z
    · refine ⟨.inr ⟨2 * t, h2t⟩, ?_⟩
      simp [loc, base]
    by_cases h0 : z = -t
    · exact ⟨.inl true, by simp [loc, base, h0]⟩
    by_cases h1 : z = -1 - t
    · exact ⟨.inl false, by simp [loc, base, h1]⟩
    set w : U0 p := ⟨-z - t, fun c => h0 (by linear_combination -c),
      fun c => h1 (by linear_combination -c)⟩ with hw
    set u := ψ.symm w with hu
    have hwu : ψ u = w := ψ.apply_symm_apply w
    have hd := (diffE hp t ψ hψ ht u).2
    refine ⟨.inr ⟨(ψ u).1 + t - u.1, hd.1⟩, ?_⟩
    simp only [loc]
    rw [base_cross hp t ψ hψ ht _ u _ _ (by ring)]
    rw [hwu]
    simp only [hw, Option.some.injEq]
    ring

theorem base_loc (x : ZMod p) (i : Fin 2) (n : Nb p) :
    base hp t ψ hψ ht (loc (x, i) n) = shift x (base hp t ψ hψ ht (loc (0, i) n)) := by
  rw [← base_tr, tr_loc]
  simp [mv]

theorem base_proper : Proper (base hp t ψ hψ ht) := by
  rintro ⟨x, i⟩ n m h
  dsimp only at h
  rw [base_loc, base_loc hp t ψ hψ ht x i m] at h
  exact ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨base_loc_surj hp t ψ hψ ht i, card_Nb_Col⟩).1 ((shift x).injective h)

theorem sign_shift (hp : p ≠ 2) (a : ZMod p) : Equiv.Perm.sign (shift a) = 1 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : shift a ^ p = 1 := by
    have : ∀ n : ℕ, shift a ^ n = shift ((n : ZMod p) * a) := by
      intro n
      induction n with
      | zero => ext x : 1; cases x <;> simp [shift]
      | succ n ih =>
        rw [pow_succ, ih]
        ext x : 1
        cases x <;> simp [shift, Equiv.Perm.mul_apply]
        ring
    rw [this, ZMod.natCast_self, zero_mul]
    ext x : 1
    cases x <;> simp [shift]
  have h2 := congrArg Equiv.Perm.sign h1
  rw [map_pow, map_one] at h2
  rcases Int.units_eq_one_or (Equiv.Perm.sign (shift a)) with h | h
  · exact h
  · rw [h, hodd.neg_one_pow] at h2
    exact h.trans h2

/-- The sign of the invariant colouring is `sgn ψ`. -/
theorem sg_base : sg (base_proper hp t ψ hψ ht) = Equiv.Perm.sign ψ := by
  set hc := base_proper hp t ψ hψ ht with hhc
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : ∀ x i, Equiv.Perm.sign ((lc hc (x, i)).trans ρ.symm)
      = Equiv.Perm.sign ((lc hc (0, i)).trans ρ.symm) := by
    intro x i
    have : (lc hc (x, i)).trans ρ.symm
        = ((ρ.trans (shift x)).trans ρ.symm) * ((lc hc (0, i)).trans ρ.symm) := by
      ext n
      simp [Equiv.Perm.mul_apply, base_loc hp t ψ hψ ht x i]
    rw [this, map_mul]
    have e : (ρ.trans (shift x)).trans ρ.symm = (ρ (p := p)).symm.permCongr (shift x) := rfl
    rw [e, Equiv.Perm.sign_permCongr, sign_shift hp, one_mul]
  have h2 : sg hc = Equiv.Perm.sign ((lc hc (0, 0)).trans ρ.symm)
      * Equiv.Perm.sign ((lc hc (0, 1)).trans ρ.symm) := by
    unfold sg
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, h1, prod_const, card_univ, ZMod.card]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((lc hc (0, 0)).trans ρ.symm)) with a | a <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign ((lc hc (0, 1)).trans ρ.symm)) with b | b <;>
      simp [a, b, hodd.neg_one_pow]
  -- the two local bijections differ by `g = shift (-t) ∘ h`
  set ext : Equiv.Perm (ZMod p) := Equiv.Perm.ofSubtype ψ with hext
  set h : Equiv.Perm (Col p) := ((Equiv.neg (ZMod p)).permCongr ext).optionCongr with hh
  have hg : lc hc (0, 1) = ((lc hc (0, 0)).trans h).trans (shift (-t)) := by
    have e0 : ext 0 = 0 := Equiv.Perm.ofSubtype_apply_of_not_mem ψ (by simp)
    have e1 : ext 1 = 1 := Equiv.Perm.ofSubtype_apply_of_not_mem ψ (by simp)
    have eu : ∀ u : U0 p, ext u.1 = (ψ u).1 := fun u => Equiv.Perm.ofSubtype_apply_coe ψ u
    ext1 n
    rcases n with (_ | _) | d
    · change some (0 - 1 - t) = shift (-t) (h (some (0 - 1)))
      simp [hh, shift, Equiv.permCongr_apply, e1]
      ring
    · change some (0 - t) = shift (-t) (h (some 0))
      simp [hh, shift, Equiv.permCongr_apply, e0]
    · change base hp t ψ hψ ht (.inr (.inr ⟨(0 - d.1, 0), _⟩))
        = shift (-t) (h (base hp t ψ hψ ht (.inr (.inr ⟨(0, 0 + d.1), _⟩))))
      by_cases hd : d.1 = 2 * t
      · simp [base, hd, hh, shift]
      set u := (diffE hp t ψ hψ ht).symm ⟨d.1, d.2, hd⟩ with hu
      have hdu : d.1 = (ψ u).1 + t - u.1 := by
        have := (diffE hp t ψ hψ ht).apply_symm_apply ⟨d.1, d.2, hd⟩
        exact (congrArg Subtype.val this).symm
      rw [base_cross hp t ψ hψ ht _ u _ _ (by rw [← hdu]; ring),
        base_cross hp t ψ hψ ht _ u _ _ (by rw [← hdu]; ring)]
      simp [hh, shift, Equiv.permCongr_apply, eu]
      rw [hdu]
      ring
  have h3 : Equiv.Perm.sign h = Equiv.Perm.sign ψ := by
    rw [hh, Equiv.optionCongr_sign, Equiv.Perm.sign_permCongr, hext, Equiv.Perm.sign_ofSubtype]
  have h4 : (lc hc (0, 1)).trans ρ.symm
      = ((ρ (p := p)).symm.permCongr (shift (-t) * h)) * ((lc hc (0, 0)).trans ρ.symm) := by
    rw [hg]
    ext n
    simp [Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  rw [h2, h4, map_mul, Equiv.Perm.sign_permCongr, map_mul, sign_shift hp, one_mul, h3,
    mul_left_comm, Int.units_mul_self, mul_one]

noncomputable def fixedCol : NC p :=
  ⟨nz (base_proper hp t ψ hψ ht) ∘ base hp t ψ hψ ht, normal_nz _⟩

theorem act_fixedCol (a : ZMod p) : act a (fixedCol hp t ψ hψ ht) = fixedCol hp t ψ hψ ht := by
  set σ := nz (base_proper hp t ψ hψ ht) with hσ
  refine act_eq_of a _ _ ((σ.symm.trans (shift (-a))).trans σ) ?_
  funext e
  change σ (base hp t ψ hψ ht e)
    = σ (shift (-a) (σ.symm (σ (base hp t ψ hψ ht (tr a e)))))
  rw [σ.symm_apply_apply, base_tr]
  congr 1
  cases base hp t ψ hψ ht e <;> simp [shift]

theorem nsg_fixedCol : nsg (fixedCol hp t ψ hψ ht) = (Equiv.Perm.sign ψ : ℤ) := by
  exact congrArg Units.val
    ((sg_comp (nz (base_proper hp t ψ hψ ht)) (base_proper hp t ψ hψ ht)).trans
      (sg_base hp t ψ hψ ht))

end Base

/-- Parameters of the fixed colourings. -/
abbrev Par (p : ℕ) [Fact p.Prime] := (ψ : B1 p) × {t : ZMod p // Lift ψ.1 t}

noncomputable def Φ (hp : p ≠ 2) (x : Par p) : NC p := fixedCol hp x.2.1 x.1.1 x.1.2 x.2.2

theorem Φ_injective (hp : p ≠ 2) : Function.Injective (Φ (p := p) hp) := by
  rintro ⟨⟨ψ, hψ⟩, t, ht⟩ ⟨⟨ψ', hψ'⟩, t', ht'⟩ h
  have h' : ∀ e f, base hp t ψ hψ ht e = base hp t ψ hψ ht f ↔
      base hp t' ψ' hψ' ht' e = base hp t' ψ' hψ' ht' f := by
    intro e f
    have a := congrFun (congrArg Subtype.val h) e
    have b := congrFun (congrArg Subtype.val h) f
    change nz _ _ = nz _ _ at a b
    constructor
    · intro c
      rw [c] at a
      exact (nz _).injective (a.symm.trans b)
    · intro c
      rw [c] at a
      exact (nz _).injective (a.trans b.symm)
  have htt : t = t' := by
    have a : base hp t ψ hψ ht (.inr (.inl t)) = base hp t ψ hψ ht (.inl 0) := by simp [base]
    have := (h' _ _).1 a
    simp only [base, Option.some.injEq] at this
    exact sub_eq_zero.1 this
  subst htt
  have hψψ : ψ = ψ' := by
    ext1 u
    have hd := (diffE hp t ψ hψ ht u).2
    have hne : u.1 ≠ u.1 + ((ψ u).1 + t - u.1) := fun c => hd.1 (show (ψ u).1 + t - u.1 = 0 by linear_combination -c)
    have a : base hp t ψ hψ ht (.inr (.inr ⟨(u.1, u.1 + ((ψ u).1 + t - u.1)), hne⟩))
        = base hp t ψ hψ ht (.inl 0) := by
      rw [base_cross hp t ψ hψ ht _ u _ _ (by ring), sub_self]
      rfl
    have b := (h' _ _).1 a
    have b0 : base hp t ψ' hψ' ht' (.inl 0) = some 0 := rfl
    rw [b0] at b
    simp only [base] at b
    split_ifs at b with c
    set w := (diffE hp t ψ' hψ' ht').symm
      ⟨u.1 + ((ψ u).1 + t - u.1) - u.1, sub_ne_zero.2 hne.symm, c⟩ with hw
    have hwu : w = u := by
      have := Option.some.inj b
      exact Subtype.ext (sub_eq_zero.1 this).symm
    have h3 := congrArg Subtype.val ((diffE hp t ψ' hψ' ht').apply_symm_apply
      ⟨u.1 + ((ψ u).1 + t - u.1) - u.1, sub_ne_zero.2 hne.symm, c⟩)
    rw [← hw, hwu] at h3
    change (ψ' u).1 + t - u.1 = _ at h3
    exact Subtype.ext (by linear_combination -h3)
  subst hψψ
  rfl

theorem Φ_surjective (hp : p ≠ 2) (c : NC p) (hfix : ∀ a, act a c = c) :
    ∃ x, Φ hp x = c := by
  have hc : Proper c.1 := c.2.1
  -- the action on colours
  set σ : ZMod p → Equiv.Perm (Col p) := fun a => (nz (proper_tr a hc)).symm with hσ
  have htr : ∀ a e, c.1 (tr a e) = σ a (c.1 e) := by
    intro a e
    have h := congrFun (congrArg Subtype.val (hfix a)) e
    change nz (proper_tr a hc) (c.1 (tr a e)) = c.1 e at h
    exact ((Equiv.symm_apply_eq _).2 h.symm).symm
  have hsurj : ∀ col, ∃ e, c.1 e = col := by
    intro col
    obtain ⟨n, hn⟩ := (lc hc v0).surjective col
    exact ⟨_, hn⟩
  have hadd : ∀ a b col, σ (a + b) col = σ a (σ b col) := by
    intro a b col
    obtain ⟨e, rfl⟩ := hsurj col
    rw [← htr, ← htr, ← htr, tr_tr, add_comm]
  have h0 : ∀ col, σ 0 col = col := by
    intro col
    obtain ⟨e, rfl⟩ := hsurj col
    rw [← htr, tr_zero]
  set κ := c.1 (.inl 0) with hκ
  have hcyc : ∀ x, c.1 (.inl x) = σ x κ := fun x => by
    rw [hκ, ← htr]
    simp [tr]
  have hadj : c.1 (.inl (-1)) ≠ κ := by
    intro h
    have : (Sum.inl false : Nb p) = Sum.inl true := hc (0, 0) (by
      dsimp only
      simpa [loc] using h)
    simp at this
  have horb : Function.Injective fun a => σ a κ := by
    intro a b h
    by_contra hne
    have hd : a - b ≠ 0 := sub_ne_zero.2 hne
    have h1 : σ (a - b) κ = κ := by
      apply (σ b).injective
      rw [← hadd, show b + (a - b) = a by ring]
      exact h
    have h2 : ∀ n : ℕ, σ ((n : ZMod p) * (a - b)) κ = κ := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, h1, ih]
    have h3 := h2 (((-1) * (a - b)⁻¹ : ZMod p)).val
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one] at h3
    exact hadj (by rw [hcyc, h3])
  -- the missing colour
  obtain ⟨κ1, hκ1⟩ : ∃ κ1, ∀ a, σ a κ ≠ κ1 := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective (fun a => σ a κ) h
    rw [Fintype.card_option, ZMod.card] at this
    omega
  have hfix1 : ∀ a, σ a κ1 = κ1 := by
    have hbij : Function.Bijective (fun o : Col p => o.elim κ1 fun a => σ a κ) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hκ1 b)
      · exact absurd h (hκ1 a)
      · exact congrArg some (horb h)
    intro a
    obtain ⟨(_ | b), h⟩ := hbij.2 (σ a κ1)
    · exact h.symm
    · exfalso
      change σ b κ = σ a κ1 at h
      apply hκ1 (-a + b)
      rw [hadd, h, ← hadd, neg_add_cancel, h0]
  set μ : Equiv.Perm (Col p) := Equiv.ofBijective (fun o : Col p => o.elim κ1 fun a => σ a κ) (by
    rw [← Finite.injective_iff_bijective]
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h.symm (hκ1 b)
    · exact absurd h (hκ1 a)
    · exact congrArg some (horb h)) with hμ
  set d : Edge p → Col p := fun e => μ.symm (c.1 e) with hd
  have hcd : ∀ e, c.1 e = μ (d e) := fun e => (μ.apply_symm_apply _).symm
  have hdprop : Proper d := proper_comp μ.symm hc
  have hdtr : ∀ a e, d (tr a e) = shift a (d e) := by
    intro a e
    apply μ.injective
    rw [← hcd, htr, hcd]
    cases d e with
    | none => exact hfix1 a
    | some s =>
      change σ a (σ s κ) = σ (s + a) κ
      rw [← hadd, add_comm]
  have hd0 : ∀ x, d (.inl x) = some x := by
    intro x
    apply μ.injective
    rw [← hcd, hcyc]
    rfl
  have d_ne : ∀ (v : ZMod p × Fin 2) (n m : Nb p), n ≠ m → d (loc v n) ≠ d (loc v m) :=
    fun v n m h e => h (hdprop v e)
  -- layer 1
  obtain ⟨t, hd1⟩ : ∃ t, ∀ x, d (.inr (.inl x)) = some (x - t) := by
    have h1 : d (.inr (.inl 0)) ≠ none := by
      intro h
      have h2 : d (.inr (.inl (0 - 1))) = none := by
        have := hdtr (-1) (.inr (.inl 0))
        rw [h] at this
        simpa [tr, shift] using this
      exact d_ne (0, 1) (.inl true) (.inl false) (by simp) (h.trans h2.symm)
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h1
    refine ⟨-s, fun x => ?_⟩
    have := hdtr x (.inr (.inl 0))
    rw [hs] at this
    simp only [tr, shift, zero_add, Equiv.optionCongr_apply, Option.map_some,
      Equiv.coe_addRight] at this
    rw [this, sub_neg_eq_add, add_comm]
  -- the cross edges of colour `some 0`
  have hφ : ∀ u : U0 p, ∃ y : ZMod p, ∃ h : u.1 ≠ y, d (.inr (.inr ⟨(u.1, y), h⟩)) = some 0 := by
    intro u
    obtain ⟨n, hn⟩ := (lc hdprop (u.1, 0)).surjective (some 0)
    rw [lc_apply] at hn
    rcases n with (_ | _) | δ
    · change d (.inl (u.1 - 1)) = some 0 at hn
      rw [hd0, Option.some.injEq, sub_eq_zero] at hn
      exact absurd hn u.2.2
    · change d (.inl u.1) = some 0 at hn
      rw [hd0, Option.some.injEq] at hn
      exact absurd hn u.2.1
    · exact ⟨u.1 + δ.1, _, hn⟩
  choose φ hφne hφ0 using hφ
  have hloc0 : ∀ (x y : ZMod p) (h : x ≠ y),
      loc (x, 0) (.inr ⟨y - x, sub_ne_zero.2 h.symm⟩) = .inr (.inr ⟨(x, y), h⟩) := by
    intro x y h
    simp [loc]
  have hloc1 : ∀ (x y : ZMod p) (h : x ≠ y),
      loc (y, 1) (.inr ⟨y - x, sub_ne_zero.2 h.symm⟩) = .inr (.inr ⟨(x, y), h⟩) := by
    intro x y h
    simp [loc]
  have hφU : ∀ u, φ u - t ≠ 0 ∧ φ u - t ≠ 1 := by
    intro u
    constructor
    · intro h
      have e : φ u = t := sub_eq_zero.1 h
      refine d_ne (φ u, 1) (.inr ⟨φ u - u.1, sub_ne_zero.2 (hφne u).symm⟩) (.inl true) (by simp) ?_
      rw [hloc1 _ _ (hφne u), hφ0]
      change some 0 = d (.inr (.inl (φ u)))
      rw [hd1, e, sub_self]
    · intro h
      have e : φ u - 1 = t := by linear_combination h
      refine d_ne (φ u, 1) (.inr ⟨φ u - u.1, sub_ne_zero.2 (hφne u).symm⟩) (.inl false) (by simp) ?_
      rw [hloc1 _ _ (hφne u), hφ0]
      change some 0 = d (.inr (.inl (φ u - 1)))
      rw [hd1, e, sub_self]
  have hφinj : Function.Injective φ := by
    intro u w h
    have hw : w.1 ≠ φ u := h ▸ hφne w
    have e0 : d (.inr (.inr ⟨(w.1, φ u), hw⟩)) = some 0 := by
      have : (⟨(w.1, φ u), hw⟩ : Cross p) = ⟨(w.1, φ w), hφne w⟩ := Subtype.ext (Prod.ext rfl h)
      rw [this, hφ0]
    by_contra hne
    refine d_ne (φ u, 1) (.inr ⟨φ u - u.1, sub_ne_zero.2 (hφne u).symm⟩)
      (.inr ⟨φ u - w.1, sub_ne_zero.2 hw.symm⟩) ?_ ?_
    · intro c
      have := congrArg Subtype.val (Sum.inr.inj c)
      exact hne (Subtype.ext (by linear_combination -this))
    · rw [hloc1 _ _ (hφne u), hloc1 _ _ hw, hφ0, e0]
  set ψf : U0 p → U0 p := fun u => ⟨φ u - t, hφU u⟩ with hψf
  have hψinj : Function.Injective ψf := fun u w h => by
    have := Subtype.mk.inj h
    exact hφinj (by linear_combination this)
  set ψ : Equiv.Perm (U0 p) := Equiv.ofBijective ψf (Finite.injective_iff_bijective.1 hψinj) with hψ
  have hψv : ∀ u, (ψ u).1 = φ u - t := fun u => rfl
  -- the fixed matching
  obtain ⟨δ0, hδ0, hnone⟩ : ∃ δ0 : ZMod p, δ0 ≠ 0 ∧
      ∀ (x y : ZMod p) (h : x ≠ y), d (.inr (.inr ⟨(x, y), h⟩)) = none ↔ y - x = δ0 := by
    obtain ⟨n, hn⟩ := (lc hdprop (0, 0)).surjective none
    rw [lc_apply] at hn
    rcases n with (_ | _) | δ
    · change d (.inl (0 - 1)) = none at hn
      rw [hd0] at hn
      simp at hn
    · change d (.inl 0) = none at hn
      rw [hd0] at hn
      simp at hn
    have hall : ∀ x : ZMod p, d (loc (x, 0) (.inr δ)) = none := by
      intro x
      have := hdtr x (loc (0, 0) (.inr δ))
      rw [hn, tr_loc] at this
      simpa [mv, shift] using this
    refine ⟨δ.1, δ.2, fun x y h => ⟨fun e => ?_, fun e => ?_⟩⟩
    · have : (Sum.inr ⟨y - x, sub_ne_zero.2 h.symm⟩ : Nb p) = Sum.inr δ := by
        apply hdprop (x, 0)
        dsimp only
        rw [hloc0 x y h, e, hall]
      exact congrArg Subtype.val (Sum.inr.inj this)
    · have : (⟨y - x, sub_ne_zero.2 h.symm⟩ : {d : ZMod p // d ≠ 0}) = δ := Subtype.ext e
      rw [← hloc0 x y h, this, hall]
  -- colours of the other cross edges
  have hsome : ∀ (x y : ZMod p) (h : x ≠ y) (s : ZMod p),
      d (.inr (.inr ⟨(x, y), h⟩)) = some s →
      ∃ u : U0 p, u.1 = x - s ∧ y - x = φ u - u.1 := by
    intro x y h s hs
    have hne : x - s ≠ y - s := fun c => h (by linear_combination c)
    have e0 : d (.inr (.inr ⟨(x - s, y - s), hne⟩)) = some 0 := by
      have := hdtr (-s) (.inr (.inr ⟨(x, y), h⟩))
      rw [hs] at this
      simpa [tr, shift, ← sub_eq_add_neg] using this
    have hu : x - s ≠ 0 ∧ x - s ≠ 1 := by
      constructor
      · intro c
        refine d_ne (x - s, 0) (.inr ⟨(y - s) - (x - s), sub_ne_zero.2 hne.symm⟩) (.inl true)
          (by simp) ?_
        rw [hloc0 _ _ hne, e0]
        change some 0 = d (.inl (x - s))
        rw [hd0, c]
      · intro c
        refine d_ne (x - s, 0) (.inr ⟨(y - s) - (x - s), sub_ne_zero.2 hne.symm⟩) (.inl false)
          (by simp) ?_
        rw [hloc0 _ _ hne, e0]
        change some 0 = d (.inl (x - s - 1))
        rw [hd0, c, sub_self]
    set u : U0 p := ⟨x - s, hu⟩ with huu
    have hy : y - s = φ u := by
      have : (Sum.inr ⟨(y - s) - (x - s), sub_ne_zero.2 hne.symm⟩ : Nb p)
          = Sum.inr ⟨φ u - u.1, sub_ne_zero.2 (hφne u).symm⟩ := by
        apply hdprop (x - s, 0)
        dsimp only
        rw [hloc0 _ _ hne, e0, hloc0 _ _ (hφne u), hφ0]
      have := congrArg Subtype.val (Sum.inr.inj this)
      change y - s - (x - s) = φ u - (x - s) at this
      linear_combination this
    refine ⟨u, rfl, ?_⟩
    change y - x = φ u - (x - s)
    linear_combination hy
  set f : U0 p → ZMod p := fun u => φ u - u.1 with hf
  have himg : univ.image f = univ \ {0, δ0} := by
    symm
    apply eq_of_subset_of_card_le
    · intro δ hδ
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hδ
      have h : (0 : ZMod p) ≠ δ := Ne.symm hδ.1
      have : d (.inr (.inr ⟨(0, δ), h⟩)) ≠ none := by
        rw [Ne, hnone, sub_zero]
        exact hδ.2
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 this
      obtain ⟨u, _, hu⟩ := hsome _ _ h s hs
      rw [sub_zero] at hu
      exact mem_image.2 ⟨u, mem_univ _, hu.symm⟩
    · refine card_image_le.trans ?_
      rw [card_univ, card_compl_pair zero_ne_one, card_sdiff_of_subset (subset_univ _), card_univ,
        ZMod.card, card_pair hδ0.symm]
  have hfinj : Function.Injective f := by
    have : #(univ.image f) = #(univ : Finset (U0 p)) := by
      rw [himg, card_univ, card_compl_pair zero_ne_one, card_sdiff_of_subset (subset_univ _),
        card_univ, ZMod.card, card_pair hδ0.symm]
    have h := card_image_iff.1 this
    exact fun a b e => h (mem_univ a) (mem_univ b) e
  have hf0 : ∀ u, f u ≠ 0 ∧ f u ≠ δ0 := by
    intro u
    have : f u ∈ univ \ {0, δ0} := himg ▸ mem_image_of_mem f (mem_univ u)
    simpa [not_or] using this
  have hδt : δ0 = 2 * t := by
    have h1 : ∑ u, f u = -δ0 := by
      have a : ∑ δ ∈ univ.image f, δ = ∑ u, f u := sum_image fun a _ b _ e => hfinj e
      have b := sum_sdiff (f := fun j : ZMod p => j) (subset_univ {0, δ0})
      rw [← himg, a, sum_pair hδ0.symm, sum_zmod_eq_zero hp, zero_add] at b
      linear_combination b
    have h2 : ∑ u, f u = -(2 * t) := by
      have a : ∑ u, f u = ∑ u : U0 p, ((ψ u).1 - u.1) + ∑ _u : U0 p, t := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        simp only [hf, hψv]
        ring
      have hz : ∑ u : U0 p, ((ψ u).1 - u.1) = 0 := by
        rw [sum_sub_distrib, Equiv.sum_comp ψ (fun u : U0 p => u.1), sub_self]
      rw [hz, zero_add, sum_const, card_univ, card_compl_pair zero_ne_one, nsmul_eq_mul,
        Nat.cast_sub (Fact.out : p.Prime).two_le, ZMod.natCast_self] at a
      rw [a]
      push_cast
      ring
    linear_combination h1 - h2
  have ht0 : t ≠ 0 := fun c => hδ0 (by rw [hδt, c, mul_zero])
  have hψorth : Function.Injective fun u => (ψ u).1 - u.1 := by
    intro a b e
    apply hfinj
    simp only [hψv] at e
    simp only [hf]
    linear_combination e
  have hlift : Lift ψ t := by
    refine ⟨ht0, fun u => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [hψv] at e
      exact (hf0 u).2 (by rw [hδt]; simp only [hf]; linear_combination e)
    · rw [hψv] at e
      exact (hf0 u).1 (by simp only [hf]; linear_combination e)
  refine ⟨⟨⟨ψ, hψorth⟩, t, hlift⟩, ?_⟩
  have hbase : d = base hp t ψ hψorth hlift := by
    funext e
    rcases e with x | x | ⟨⟨x, y⟩, h⟩
    · exact hd0 x
    · exact hd1 x
    cases hde : d (.inr (.inr ⟨(x, y), h⟩)) with
    | none =>
      rw [hnone] at hde
      simp only [base]
      rw [dif_pos (hde.trans hδt)]
    | some s =>
      obtain ⟨u, hu, hy⟩ := hsome x y h s hde
      rw [base_cross hp t ψ hψorth hlift x u y h (by rw [hψv, hy]; ring), hu, sub_sub_cancel]
  apply Subtype.ext
  change nz _ ∘ base hp t ψ hψorth hlift = c.1
  refine normal_unique c.2 (normal_nz _) (μ.symm.trans (nz (base_proper hp t ψ hψorth hlift))) ?_
  funext e
  simp only [Function.comp_apply, Equiv.trans_apply, ← hbase, hd]

/-- Each `ψ ∈ B(1,1)` has exactly two lifts. -/
theorem card_lift (hp : p ≠ 2) (ψ : B1 p) : Fintype.card {t : ZMod p // Lift ψ.1 t} = 2 := by
  set f : U0 p → ZMod p := fun u => (ψ.1 u).1 - u.1 with hf
  have hinj : Function.Injective f := ψ.2
  have hsum : ∑ u, f u = 0 := by
    rw [hf, sum_sub_distrib, Equiv.sum_comp ψ.1 (fun u : U0 p => u.1), sub_self]
  have hc : #(univ \ univ.image f) = 2 := by
    have := (Fact.out : p.Prime).two_le
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hinj, card_univ, card_univ,
      ZMod.card, card_compl_pair zero_ne_one]
    omega
  obtain ⟨a, b, hab, hcc⟩ := card_eq_two.1 hc
  have hb : b = -a := by
    have h := sum_sdiff (f := fun j : ZMod p => j) (subset_univ (univ.image f))
    rw [hcc, sum_pair hab, sum_image fun x _ y _ e => hinj e, hsum, add_zero,
      sum_zmod_eq_zero hp] at h
    linear_combination h
  have ha : a ≠ 0 := fun h => hab (by rw [hb, h, neg_zero])
  have hmiss : ∀ z, (∀ u, f u ≠ z) ↔ z = a ∨ z = -a := by
    intro z
    have := Finset.ext_iff.1 hcc z
    rw [hb] at this
    simpa using this
  have hmem : ∀ t, Lift ψ.1 t ↔ t ∈ ({a, -a} : Finset (ZMod p)) := by
    intro t
    rw [mem_insert, mem_singleton]
    constructor
    · intro h
      exact (hmiss t).1 fun u => (h.2 u).1
    · intro h
      have h' : -t = a ∨ -t = -a := by
        rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg a)
      refine ⟨?_, fun u => ⟨(hmiss t).2 h u, (hmiss (-t)).2 h' u⟩⟩
      rcases h with rfl | rfl
      · exact ha
      · exact neg_ne_zero.2 ha
  rw [Fintype.card_of_subtype _ fun t => (hmem t).symm, card_pair]
  intro h
  exact ha ((mul_eq_zero.1 (show (2 : ZMod p) * a = 0 by linear_combination h)).resolve_left
    (two_ne_zero_zmod hp))

theorem Omega_eq_sum_B1 (hp : p ≠ 2) : ∑ ψ : B1 p, (Equiv.Perm.sign ψ.1 : ℤ) = Omega p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk : ∀ i : Fin (p - 2), ((keep 1 i : ℕ) : ZMod p) ≠ 0 ∧ ((keep 1 i : ℕ) : ZMod p) ≠ 1 := by
    intro i
    have hi := i.isLt
    have e : keep 1 i = i + 2 := by unfold keep; rw [if_neg (by omega)]
    rw [e]
    constructor
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => by have := Nat.le_of_dvd (by omega) d; omega
    · intro c
      have : ((i + 1 : ℕ) : ZMod p) = 0 := by
        push_cast at c ⊢
        linear_combination c
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this
      omega
  set g : Fin (p - 2) → U0 p := fun i => ⟨(keep 1 i : ℕ), hk i⟩ with hg
  have hgbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by rw [Fintype.card_fin, card_compl_pair zero_ne_one]⟩
    have hlt : ∀ i : Fin (p - 2), keep 1 i < p := by
      intro i
      have := i.isLt
      unfold keep
      split_ifs <;> omega
    have := Subtype.mk.inj h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)] at this
    exact Fin.ext ((keep_strictMono 1).injective this)
  set e : Fin (p - 2) ≃ U0 p := Equiv.ofBijective g hgbij with he
  unfold Omega W
  rw [← sum_filter]
  symm
  have hiff : ∀ σ : Equiv.Perm (Fin (p - 2)),
      Function.Injective (fun i : Fin (p - 2) => (keep 1 (σ i) : ZMod p) - (keep 1 i : ZMod p))
      ↔ Function.Injective fun u => (e.permCongr σ u).1 - u.1 := by
    intro σ
    have : (fun i : Fin (p - 2) => (keep 1 (σ i) : ZMod p) - (keep 1 i : ZMod p))
        = (fun u => (e.permCongr σ u).1 - u.1) ∘ e := by
      funext i
      rw [Function.comp_apply, Equiv.permCongr_apply, e.symm_apply_apply]
      rfl
    rw [this]
    exact ⟨fun h => Function.Injective.of_comp_right h e.surjective, fun h => h.comp e.injective⟩
  refine sum_bij (fun σ hσ => (⟨e.permCongr σ, (hiff σ).1 (mem_filter.1 hσ).2⟩ : B1 p))
    (fun _ _ => mem_univ _) (fun σ _ τ _ h => ?_) (fun ψ _ => ?_) (fun σ _ => ?_)
  · exact e.permCongr.injective (Subtype.mk.inj h)
  · have hψ : e.permCongr (e.permCongr.symm ψ.1) = ψ.1 := e.permCongr.apply_symm_apply _
    exact ⟨e.permCongr.symm ψ.1, mem_filter.2 ⟨mem_univ _, (hiff _).2 (by rw [hψ]; exact ψ.2)⟩,
      Subtype.ext hψ⟩
  · simp [Equiv.Perm.sign_permCongr]

/-- **Reduction**: the signed number of normalised proper edge colourings (signed
one-factorisations) of `G_p` is `2 Ω_p` mod `p`. -/
theorem signed_count_mod (hp : p ≠ 2) [Fintype (NC p)] :
    ((∑ c : NC p, nsg c : ℤ) : ZMod p) = 2 * (Omega p : ZMod p) := by
  classical
  have hbij : Function.Bijective (act (p := p) 1) := by
    refine Function.bijective_iff_has_inverse.2 ⟨act (-1), fun c => ?_, fun c => ?_⟩
    · rw [act_act, add_neg_cancel, act_zero]
    · rw [act_act, neg_add_cancel, act_zero]
  set T : Equiv.Perm (NC p) := Equiv.ofBijective _ hbij with hT
  have hpow : ∀ (n : ℕ) (c : NC p), (T ^ n) c = act (n : ZMod p) c := by
    intro n c
    induction n with
    | zero => simp [act_zero]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change act 1 (act (n : ZMod p) c) = _
      rw [act_act, Nat.cast_succ]
  have hTp : T ^ p = 1 := by
    ext1 c
    rw [hpow, ZMod.natCast_self, act_zero, Equiv.Perm.one_apply]
  rw [sum_eq_sum_fixed T hTp nsg (fun c => nsg_act 1 c)]
  have hfixed : ({c : NC p | T c = c} : Finset _) = univ.image (Φ hp) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      apply Φ_surjective hp c
      intro a
      have hn : ∀ n : ℕ, (T ^ n) c = c := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, h, ih]
      have := hn a.val
      rwa [hpow, ZMod.natCast_zmod_val] at this
    · rintro ⟨x, rfl⟩
      exact act_fixedCol hp _ _ _ _ 1
  rw [hfixed, sum_image fun a _ b _ h => Φ_injective hp h]
  have h1 : ∑ x : Par p, nsg (Φ hp x) = 2 * Omega p := by
    rw [Fintype.sum_sigma, ← Omega_eq_sum_B1 hp, mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    have : ∀ t : {t : ZMod p // Lift ψ.1 t}, nsg (Φ hp ⟨ψ, t⟩) = (Equiv.Perm.sign ψ.1 : ℤ) :=
      fun t => nsg_fixedCol hp _ _ _ _
    rw [sum_congr rfl fun t _ => this t, sum_const, card_univ, card_lift hp, nsmul_eq_mul,
      Nat.cast_ofNat]
  rw [h1]
  push_cast
  ring

/-! ### The Alon–Tarsi coefficient of the line graph -/

noncomputable instance : DecidablePred (Proper (p := p)) := fun _ => Classical.dec _

noncomputable instance : DecidablePred (Normal (p := p)) := fun _ => Classical.dec _

abbrev PC (p : ℕ) [Fact p.Prime] := {c : Edge p → Col p // Proper c}

noncomputable def psg (c : PC p) : ℤ := (sg c.2 : ℤ)

/-- The signed number of all proper edge colourings is `(p+1)!` times the normalised one. -/
theorem sum_psg : ∑ c : PC p, psg c
    = ((p + 1).factorial : ℤ) * ∑ c : NC p, nsg c := by
  set f : PC p → Equiv.Perm (Col p) × NC p := fun c =>
    ((nz c.2).symm, ⟨nz c.2 ∘ c.1, normal_nz c.2⟩) with hf
  set g : Equiv.Perm (Col p) × NC p → PC p := fun x =>
    ⟨x.1 ∘ x.2.1, proper_comp x.1 x.2.2.1⟩ with hg
  have hgf : Function.LeftInverse g f := by
    intro c
    apply Subtype.ext
    funext e
    exact (nz c.2).symm_apply_apply _
  have hfg : Function.RightInverse g f := by
    rintro ⟨σ, d⟩
    have h1 : (nz (g (σ, d)).2).symm = σ := by
      ext1 x
      obtain ⟨n, rfl⟩ := (ρ (p := p)).surjective x
      have : (nz (g (σ, d)).2).symm (ρ n) = σ (d.1 (loc v0 n)) := by
        simp [nz, hg]
      rw [this, d.2.2]
    refine Prod.ext h1 (Subtype.ext ?_)
    funext e
    change nz (g (σ, d)).2 (σ (d.1 e)) = d.1 e
    have h2 : nz (g (σ, d)).2 = σ.symm := by
      have := congrArg Equiv.symm h1
      simpa using this
    rw [h2, σ.symm_apply_apply]
  set E : PC p ≃ Equiv.Perm (Col p) × NC p := ⟨f, g, hgf, hfg⟩ with hE
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  have h : ∀ (σ : Equiv.Perm (Col p)) (d : NC p), psg (E.symm (σ, d)) = nsg d := by
    intro σ d
    change (sg (proper_comp σ d.2.1) : ℤ) = _
    rw [sg_comp]
    rfl
  simp only [h]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_option, ZMod.card, nsmul_eq_mul]

theorem sum_psg_ne_zero (hp : p ≠ 2) : ∑ c : PC p, psg c ≠ 0 := by
  rw [sum_psg]
  refine mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) fun h => ?_
  have h1 := signed_count_mod (p := p) hp
  rw [h, Int.cast_zero] at h1
  have h2 := theorem1_part3' p hp
  exact one_ne_zero (α := ZMod p) (by linear_combination -h2 + h1)

section Coefficient

variable (hp : p ≠ 2) [LinearOrder (Edge p)]

/-- The line graph of `G_p` on edge names. -/
def LH (p : ℕ) [Fact p.Prime] : SimpleGraph (Edge p) :=
  SimpleGraph.fromRel fun e f => ∃ v : ZMod p × Fin 2, v ∈ ends e ∧ v ∈ ends f

theorem LH_adj (e f : Edge p) : (LH p).Adj e f ↔ e ≠ f ∧ ∃ v : ZMod p × Fin 2, v ∈ ends e ∧ v ∈ ends f := by
  simp only [LH, SimpleGraph.fromRel_adj, ne_eq]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨v, a, b⟩)
  · exact h
  · exact ⟨v, b, a⟩

/-- The arcs of the reference orientation. -/
noncomputable def D0 (p : ℕ) [Fact p.Prime] [LinearOrder (Edge p)] : Finset (Edge p × Edge p) :=
  letI := Classical.decRel (LH p).Adj
  {a | a.1 < a.2 ∧ (LH p).Adj a.1 a.2}

theorem mem_D0 (a : Edge p × Edge p) : a ∈ D0 p ↔ a.1 < a.2 ∧ (LH p).Adj a.1 a.2 := by
  simp [D0]

theorem isOrientation_D0 : IsOrientation (LH p) (D0 p) := by
  refine ⟨fun a ha => ((mem_D0 a).1 ha).2, fun u v h => ?_⟩
  rw [mem_D0, mem_D0]
  have h' := h.symm
  have hne := h.ne
  constructor
  · rintro ⟨a, _⟩ ⟨b, _⟩
    exact lt_asymm a b
  · intro hn
    refine ⟨lt_of_le_of_ne (le_of_not_gt fun c => hn ⟨c, h'⟩) hne, h⟩

noncomputable def nbE : Nb p ≃ Fin (p + 1) := Fintype.equivFinOfCardEq card_Nb

/-- Pairs of neighbours at a vertex. -/
def pairs (p : ℕ) : Finset (Fin (p + 1) × Fin (p + 1)) := {q | q.1 < q.2}

noncomputable def pairEdges (v : ZMod p × Fin 2) (q : Fin (p + 1) × Fin (p + 1)) : Edge p × Edge p :=
  let e := loc v (nbE.symm q.1)
  let f := loc v (nbE.symm q.2)
  if e < f then (e, f) else (f, e)

include hp in
/-- Every arc of the line graph comes from exactly one vertex and one pair. -/
theorem prod_D0 {R : Type*} [CommMonoid R] (g : Edge p × Edge p → R) :
    ∏ a ∈ D0 p, g a = ∏ x ∈ univ ×ˢ pairs p, g (pairEdges x.1 x.2) := by
  have hne : ∀ (v : ZMod p × Fin 2) (q : Fin (p + 1) × Fin (p + 1)), q.1 < q.2 →
      loc v (nbE.symm q.1) ≠ loc v (nbE.symm q.2) := by
    intro v q h c
    exact h.ne (nbE.symm.injective (loc_injective v c))
  have hmem : ∀ (v : ZMod p × Fin 2) n, v ∈ ends (loc v n) := fun v n =>
    (mem_ends_iff _ _).2 ⟨n, rfl⟩
  have hends : ∀ v q, (∀ z : Edge p, z = (pairEdges v q).1 ∨ z = (pairEdges v q).2 ↔
      z = loc v (nbE.symm q.1) ∨ z = loc v (nbE.symm q.2)) := by
    intro v q z
    unfold pairEdges
    dsimp only
    split_ifs
    · rfl
    · exact Or.comm
  symm
  refine prod_bij (fun x _ => pairEdges x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨v, q⟩ hx
    have hq : q.1 < q.2 := (mem_filter.1 (mem_product.1 hx).2).2
    have h := hne v q hq
    rw [mem_D0]
    dsimp only [pairEdges]
    split_ifs with hlt
    · exact ⟨hlt, (LH_adj _ _).2 ⟨h, v, hmem _ _, hmem _ _⟩⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) h.symm,
        (LH_adj _ _).2 ⟨h.symm, v, hmem _ _, hmem _ _⟩⟩
  · rintro ⟨v, q⟩ hx ⟨v', q'⟩ hx' h
    have hq : q.1 < q.2 := (mem_filter.1 (mem_product.1 hx).2).2
    have hq' : q'.1 < q'.2 := (mem_filter.1 (mem_product.1 hx').2).2
    dsimp only at h
    have hset : ∀ z, z = loc v (nbE.symm q.1) ∨ z = loc v (nbE.symm q.2) ↔
        z = loc v' (nbE.symm q'.1) ∨ z = loc v' (nbE.symm q'.2) := by
      intro z
      rw [← hends v q, h, hends v' q']
    have hv : v = v' := by
      by_contra hvv
      have key : ∀ z, z = loc v (nbE.symm q.1) ∨ z = loc v (nbE.symm q.2) → ends z = s(v, v') := by
        intro z hz
        refine (Sym2.mem_and_mem_iff hvv).1 ⟨?_, ?_⟩
        · rcases hz with rfl | rfl <;> exact hmem _ _
        · rcases (hset z).1 hz with rfl | rfl <;> exact hmem _ _
      exact hne v q hq (ends_injective hp
        ((key _ (Or.inl rfl)).trans (key _ (Or.inr rfl)).symm))
    subst hv
    have inj : ∀ i j : Fin (p + 1), loc v (nbE.symm i) = loc v (nbE.symm j) → i = j :=
      fun i j c => nbE.symm.injective (loc_injective v c)
    have a := (hset _).1 (Or.inl rfl)
    have b := (hset _).1 (Or.inr rfl)
    have : q = q' := by
      rcases a with a | a <;> rcases b with b | b <;>
        have a' := inj _ _ a <;> have b' := inj _ _ b
      · omega
      · exact Prod.ext a' b'
      · omega
      · omega
    rw [this]
  · intro a ha
    rw [mem_D0, LH_adj] at ha
    obtain ⟨hlt, hne', v, h1, h2⟩ := ha
    obtain ⟨n, hn⟩ := (mem_ends_iff _ _).1 h1
    obtain ⟨m, hm⟩ := (mem_ends_iff _ _).1 h2
    have hnm : nbE n ≠ nbE m := fun c => hne' (by rw [← hn, ← hm, nbE.injective c])
    rcases lt_or_gt_of_ne hnm with h | h
    · refine ⟨(v, (nbE n, nbE m)), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩, ?_⟩
      simp only [pairEdges, Equiv.symm_apply_apply, hn, hm, if_pos hlt]
    · refine ⟨(v, (nbE m, nbE n)), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩, ?_⟩
      simp only [pairEdges, Equiv.symm_apply_apply, hn, hm, if_neg (lt_asymm hlt)]

theorem prod_pairs_eq_vandermonde (w : Fin (p + 1) → ℚ) :
    ∏ q ∈ pairs p, (w q.2 - w q.1) = (Matrix.vandermonde w).det := by
  rw [Matrix.det_vandermonde, pairs, prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter]
  refine prod_congr ?_ fun _ _ => rfl
  ext j
  simp

theorem vandermonde_perm (w : Fin (p + 1) → ℚ) (σ : Equiv.Perm (Fin (p + 1))) :
    (Matrix.vandermonde (w ∘ σ)).det = (Equiv.Perm.sign σ : ℤ) * (Matrix.vandermonde w).det := by
  rw [← Matrix.det_permute]
  congr 1

include hp in
theorem coeff_line_ne_zero :
    ((arcPoly (D0 p)).coeff (Finsupp.equivFunOnFinite.symm fun _ => p)) ≠ 0 := by
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  set val : Col p → ℚ := fun a => ((nbE (ρ.symm a) : ℕ) : ℚ) with hval
  have hvinj : Function.Injective val := by
    intro a b h
    have h' : (nbE (ρ.symm a) : ℕ) = nbE (ρ.symm b) := by
      simp only [hval] at h
      exact_mod_cast h
    exact ρ.symm.injective (nbE.injective (Fin.ext h'))
  set q : MvPolynomial (Edge p) ℚ := map (Int.castRingHom ℚ) (arcPoly (D0 p)) with hq
  have hcard : Fintype.card (Edge p) * 2 = Fintype.card (ZMod p × Fin 2) * (p + 1) := by
    have h1 : Fintype.card (Cross p) = p * p - p := by
      rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card]
      congr 1
      refine (Fintype.card_congr (β := ZMod p)
        { toFun := fun x => x.1.1
          invFun := fun y => ⟨(y, y), rfl⟩
          left_inv := fun x => Subtype.ext (Prod.ext rfl x.2)
          right_inv := fun _ => rfl }).trans (ZMod.card p)
    have h2 : p ≤ p * p := Nat.le_mul_self p
    rw [Fintype.card_sum, Fintype.card_sum, h1, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    zify [h2]
    ring
  -- every edge lies on exactly two vertices
  have two : ∀ (g : Edge p → ℚ), ∏ v : ZMod p × Fin 2, ∏ n, g (loc v n) = ∏ e, g e ^ 2 := by
    intro g
    have h1 : ∀ v : ZMod p × Fin 2, ∏ n, g (loc v n) = ∏ e, if v ∈ ends e then g e else 1 := by
      intro v
      rw [← prod_filter]
      refine prod_bij (fun n _ => loc v n) (fun n _ => ?_) (fun a _ b _ h => loc_injective v h)
        (fun e he => ?_) (fun _ _ => rfl)
      · exact mem_filter.2 ⟨mem_univ _, (mem_ends_iff _ _).2 ⟨n, rfl⟩⟩
      · obtain ⟨n, hn⟩ := (mem_ends_iff _ _).1 (mem_filter.1 he).2
        exact ⟨n, mem_univ _, hn⟩
    rw [prod_congr rfl fun v _ => h1 v, prod_comm]
    refine prod_congr rfl fun e _ => ?_
    rw [← prod_filter, prod_const]
    congr 1
    have hnd : ¬(ends e).IsDiag := (G p).not_isDiag_of_mem_edgeSet (ends_mem_edgeSet e)
    refine Eq.trans ?_ (Sym2.card_toFinset_of_not_isDiag _ hnd)
    congr 1
    ext v
    simp
  have hsize : ∀ c : PC p, ∀ a, #{e | c.1 e = a} = p := by
    intro c a
    have h := two (fun e => if c.1 e = a then 2 else 1)
    have h1 : ∀ v : ZMod p × Fin 2, ∏ n, (if c.1 (loc v n) = a then (2 : ℚ) else 1) = 2 := by
      intro v
      have : (∏ n, if c.1 (loc v n) = a then (2 : ℚ) else 1)
          = ∏ b, if b = a then (2 : ℚ) else 1 :=
        Equiv.prod_comp (lc c.2 v) (fun b => if b = a then (2 : ℚ) else 1)
      rw [this, prod_ite_eq']
      simp
    rw [prod_congr rfl fun v _ => h1 v, prod_const, card_univ, Fintype.card_prod, ZMod.card,
      Fintype.card_fin, prod_pow, prod_ite, prod_const_one, mul_one, prod_const, ← pow_mul] at h
    have := pow_right_injective₀ (M₀ := ℚ) (by norm_num) (by norm_num) h
    omega
  -- homogeneity
  have hD : #(D0 p) = Fintype.card (Edge p) * p := by
    have h1 : ∏ _a ∈ D0 p, (2 : ℕ) = ∏ x ∈ univ ×ˢ pairs p, 2 := prod_D0 hp (fun _ => (2 : ℕ))
    rw [prod_const, prod_const] at h1
    have h2 := Nat.pow_right_injective le_rfl h1
    have h3 : #(pairs p) * 2 = (p + 1) * p := by
      have e : #(pairs p) = ∑ j : Fin (p + 1), (j : ℕ) := by
        rw [pairs, card_filter, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← card_filter]
        have : ({i | i < j} : Finset (Fin (p + 1))) = Iio j := by
          ext i
          simp
        rw [this, Fin.card_Iio]
      rw [e, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two, Nat.add_sub_cancel]
    rw [card_product, card_univ] at h2
    rw [h2]
    apply Nat.eq_of_mul_eq_mul_right two_pos
    rw [mul_assoc, h3]
    calc Fintype.card (ZMod p × Fin 2) * ((p + 1) * p)
        = Fintype.card (ZMod p × Fin 2) * (p + 1) * p := by ring
      _ = Fintype.card (Edge p) * p * 2 := by rw [← hcard]; ring
  have hhom : q.IsHomogeneous (Fintype.card (Edge p) * p) :=
    hD ▸ (arcPoly_isHomogeneous (D0 p)).map _
  have hq' := coeff_eq_sum_eval val hvinj p (by rw [Fintype.card_option, ZMod.card]) q hhom
  -- evaluation
  have heval : ∀ c : Edge p → Col p,
      eval (fun e => val (c e)) q = ∏ a ∈ D0 p, (val (c a.1) - val (c a.2)) := by
    intro c
    rw [hq, arcPoly, map_prod, map_prod]
    exact prod_congr rfl fun a _ => by simp
  have improper : ∀ c : Edge p → Col p, ¬Proper c → eval (fun e => val (c e)) q = 0 := by
    intro c hc
    simp only [Proper, not_forall] at hc
    obtain ⟨v, hv⟩ := hc
    rw [Function.not_injective_iff] at hv
    obtain ⟨n, m, h, hne⟩ := hv
    have hlne : loc v n ≠ loc v m := fun e => hne (loc_injective v e)
    have hadj : (LH p).Adj (loc v n) (loc v m) :=
      (LH_adj _ _).2 ⟨hlne, v, (mem_ends_iff _ _).2 ⟨n, rfl⟩, (mem_ends_iff _ _).2 ⟨m, rfl⟩⟩
    rw [heval]
    rcases lt_or_gt_of_ne hlne with hlt | hlt
    · exact prod_eq_zero ((mem_D0 (_, _)).2 ⟨hlt, hadj⟩) (by
        show val (c (loc v n)) - val (c (loc v m)) = 0
        rw [h, sub_self])
    · exact prod_eq_zero ((mem_D0 (_, _)).2 ⟨hlt, hadj.symm⟩) (by
        show val (c (loc v m)) - val (c (loc v n)) = 0
        rw [h, sub_self])
  -- value at a proper colouring
  set w0 : Fin (p + 1) → ℚ := fun i => val (ρ (nbE.symm i)) with hw0
  have hw0inj : Function.Injective w0 := hvinj.comp (ρ.injective.comp nbE.symm.injective)
  set ε : (ZMod p × Fin 2) × (Fin (p + 1) × Fin (p + 1)) → ℚ := fun x =>
    if loc x.1 (nbE.symm x.2.1) < loc x.1 (nbE.symm x.2.2) then -1 else 1 with hε
  set K : ℚ := (∏ x ∈ univ ×ˢ pairs p, ε x)
    * ∏ _v : ZMod p × Fin 2, (Matrix.vandermonde w0).det with hK
  have hK0 : K ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.2 fun x _ => ?_) (prod_ne_zero_iff.2 fun _ _ => ?_)
    · simp only [hε]
      split_ifs <;> norm_num
    · exact Matrix.det_vandermonde_ne_zero_iff.2 hw0inj
  have value : ∀ c : PC p, eval (fun e => val (c.1 e)) q = K * (psg c : ℚ) := by
    intro c
    rw [heval, prod_D0 hp (fun a => val (c.1 a.1) - val (c.1 a.2))]
    have h1 : ∀ x : (ZMod p × Fin 2) × (Fin (p + 1) × Fin (p + 1)),
        val (c.1 (pairEdges x.1 x.2).1) - val (c.1 (pairEdges x.1 x.2).2)
          = ε x * (val (c.1 (loc x.1 (nbE.symm x.2.2)))
              - val (c.1 (loc x.1 (nbE.symm x.2.1)))) := by
      intro x
      simp only [pairEdges, hε]
      split_ifs <;> ring
    rw [prod_congr rfl fun x _ => h1 x, prod_mul_distrib]
    have h2 : ∀ v : ZMod p × Fin 2,
        ∏ y ∈ pairs p, (val (c.1 (loc v (nbE.symm y.2))) - val (c.1 (loc v (nbE.symm y.1))))
          = (Equiv.Perm.sign ((lc c.2 v).trans ρ.symm) : ℤ) * (Matrix.vandermonde w0).det := by
      intro v
      set π : Equiv.Perm (Fin (p + 1)) := nbE.permCongr ((lc c.2 v).trans ρ.symm) with hπ
      have : (fun i => val (c.1 (loc v (nbE.symm i)))) = w0 ∘ π := by
        funext i
        simp [hw0, hπ, Equiv.permCongr_apply]
      rw [prod_pairs_eq_vandermonde (fun i => val (c.1 (loc v (nbE.symm i)))), this,
        vandermonde_perm, hπ, Equiv.Perm.sign_permCongr]
    rw [prod_product (univ) (pairs p)
      (fun x => val (c.1 (loc x.1 (nbE.symm x.2.2))) - val (c.1 (loc x.1 (nbE.symm x.2.1)))),
      prod_congr rfl fun v _ => h2 v, prod_mul_distrib, hK, psg, sg]
    push_cast
    ring
  -- the denominators
  set Nd : Col p → ℚ := fun a => ∏ b ∈ univ.erase a, (val a - val b) with hNd
  have hNd0 : ∀ a, Nd a ≠ 0 := fun a => prod_ne_zero_iff.2 fun b hb =>
    sub_ne_zero.2 (hvinj.ne (ne_of_mem_erase hb).symm)
  set M : ℚ := ∏ a, Nd a ^ p with hM
  have hM0 : M ≠ 0 := prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hNd0 a)
  have den : ∀ c : PC p, ∏ e, Nd (c.1 e) = M := by
    intro c
    rw [← prod_fiberwise_of_maps_to (g := c.1) (t := univ) (fun _ _ => mem_univ _), hM]
    refine prod_congr rfl fun a _ => ?_
    rw [prod_congr rfl fun e he => by rw [(mem_filter.1 he).2], prod_const, hsize]
  have total : q.coeff (Finsupp.equivFunOnFinite.symm fun _ => p)
      = K / M * ((∑ c : PC p, psg c : ℤ) : ℚ) := by
    rw [hq']
    rw [← sum_subset (filter_subset (fun c => Proper c) univ)]
    swap
    · intro c _ hc
      rw [improper c (fun h => hc (mem_filter.2 ⟨mem_univ _, h⟩)), zero_div]
    rw [sum_subtype (p := Proper) (univ.filter Proper) (by simp)
      (fun c => eval (fun e => val (c e)) q / ∏ e, ∏ b ∈ univ.erase (c e), (val (c e) - val b))]
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have := den c
    simp only [hNd] at this
    rw [value c, this]
    ring
  intro h
  have h' : q.coeff (Finsupp.equivFunOnFinite.symm fun _ => p) = 0 := by
    rw [hq, coeff_map, h, map_zero]
  rw [total] at h'
  exact mul_ne_zero (div_ne_zero hK0 hM0) (Int.cast_ne_zero.2 (sum_psg_ne_zero hp)) h'

end Coefficient

end Gp

/-! ## Corollary 2 -/

theorem G_card (p : ℕ) [Fact p.Prime] : Fintype.card (ZMod p × Fin 2) = 2 * p := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]

theorem G_regular (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (G p).IsRegularOfDegree (p + 1) := by
  intro v
  rw [← SimpleGraph.card_incidenceSet_eq_degree, ← card_Nb (p := p)]
  symm
  refine Fintype.card_of_bijective (f := fun n => (⟨ends (loc v n),
    ends_mem_edgeSet _, (mem_ends_iff _ _).2 ⟨n, rfl⟩⟩ : (G p).incidenceSet v)) ⟨?_, ?_⟩
  · intro a b h
    exact loc_injective v (ends_injective hp (Subtype.mk.inj h))
  · rintro ⟨s, hs, hv⟩
    obtain ⟨e, rfl⟩ := ends_surjective s hs
    obtain ⟨n, hn⟩ := (mem_ends_iff _ _).1 hv
    exact ⟨n, Subtype.ext (by simp [hn])⟩

/-- **Corollary 2** of `PROOF_OMEGA.md`: `G_p` is a `(p+1)`-regular simple graph on `2p` vertices
with `AT(L(G_p)) = χ'_P(G_p) = χ'_l(G_p) = χ'(G_p) = p + 1`. -/
theorem corollary2 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Fintype.card (ZMod p × Fin 2) = 2 * p ∧ (G p).IsRegularOfDegree (p + 1) ∧
    alonTarsiNumber (G p).lineGraph = p + 1 ∧
    paintNumber (G p).lineGraph = p + 1 ∧
    listChromaticNumber (G p).lineGraph = p + 1 ∧
    (G p).lineGraph.chromaticNumber = ((p + 1 : ℕ) : ℕ∞) := by
  classical
  refine ⟨G_card p, G_regular p hp, ?_⟩
  -- order the edges and transport the reference orientation to `lineGraph`
  letI : LinearOrder (Edge p) :=
    LinearOrder.lift' (Fintype.equivFin (Edge p)) (Fintype.equivFin (Edge p)).injective
  set ι := edgeEquiv (p := p) hp with hι
  have hadj : ∀ e f, (G p).lineGraph.Adj (ι e) (ι f) ↔ (LH p).Adj e f := by
    intro e f
    rw [LH_adj]
    change (ι e ≠ ι f ∧ ((ends e : Set (ZMod p × Fin 2)) ∩ (ends f : Set _)).Nonempty) ↔ _
    exact and_congr ι.injective.ne_iff Iff.rfl
  set j : Edge p × Edge p → (G p).edgeSet × (G p).edgeSet := Prod.map ι ι with hj
  have hjinj : Function.Injective j := ι.injective.prodMap ι.injective
  set D := (D0 p).image j with hDdef
  have hmem : ∀ e f, (ι e, ι f) ∈ D ↔ (e, f) ∈ D0 p := fun e f =>
    hjinj.mem_finset_image (a := (e, f))
  have hD : IsOrientation (G p).lineGraph D := by
    constructor
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      exact (hadj _ _).2 ((isOrientation_D0 (p := p)).1 b hb)
    · intro u v h
      obtain ⟨e, rfl⟩ := ι.surjective u
      obtain ⟨f, rfl⟩ := ι.surjective v
      rw [hmem, hmem]
      exact (isOrientation_D0 (p := p)).2 e f ((hadj e f).1 h)
  set t : (G p).edgeSet →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => p with ht
  have hcoeff : (arcPoly D).coeff t ≠ 0 := by
    have h1 : arcPoly D = rename ι (arcPoly (D0 p)) := by
      unfold arcPoly
      rw [hDdef, prod_image hjinj.injOn, map_prod]
      exact prod_congr rfl fun a _ => by simp [hj]
    have h2 : t = Finsupp.mapDomain ι (Finsupp.equivFunOnFinite.symm fun _ => p) := by
      ext x
      obtain ⟨e, rfl⟩ := ι.surjective x
      rw [Finsupp.mapDomain_equiv_apply]
      simp [ht]
    rw [h1, h2, coeff_rename_mapDomain _ ι.injective]
    exact coeff_line_ne_zero hp
  have v : ZMod p × Fin 2 := (0, 0)
  set clique : Fin (p + 1) → (G p).edgeSet := fun i => ι (loc v (nbE.symm i)) with hcl
  have hclique : ∀ i k, i ≠ k → (G p).lineGraph.Adj (clique i) (clique k) := by
    intro i k h
    refine (hadj _ _).2 ((LH_adj _ _).2 ⟨fun c => h (nbE.symm.injective (loc_injective v c)), v,
      (mem_ends_iff _ _).2 ⟨_, rfl⟩, (mem_ends_iff _ _).2 ⟨_, rfl⟩⟩)
  exact four_numbers hD t hcoeff (p + 1) (Nat.succ_pos _) (fun _ => Nat.lt_succ_self p)
    clique hclique

/-- Non-vacuity: the hypotheses hold for `p = 3` and `p = 5`. -/
example : (G 3).lineGraph.chromaticNumber = 4 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (corollary2 3 (by decide)).2.2.2.2.2

example : listChromaticNumber (G 5).lineGraph = 6 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (corollary2 5 (by decide)).2.2.2.2.1

end ListEdge

#print axioms ListEdge.theorem1
#print axioms ListEdge.corollary2
#print axioms ListEdge.signed_count_mod
#print axioms ListEdge.minor_identity
