import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# What credibility costs a seller who never ends with a loss

J. Tucker-Foltz and R. Zeckhauser, "Cheap Talk in Bilateral Trade" (arXiv 2606.01250v1), footnote 3:
"we do not know if the combination of credibility and ex post IR constraints can reduce the seller's
optimal utility relative to their commitment profit."

Here only the seller is protected from ending with a loss; the buyer takes part if this pays on average.

* `SellerIR.gap`: one good, two buyer types, two seller types. With commitment the seller can earn 11/4.
  If the seller has no reason to play the other type's part *after learning what the buyer chose*,
  the most is 75/28.
* `WholePlan.no_loss`: if credibility only forbids swapping the whole plan, chosen before the buyer's
  choice is known, then it costs nothing, in every finite market.
-/

open Finset

namespace SellerIR
noncomputable section

/-- The share (or chance) of the good, and what the buyer pays. -/
structure Outcome where
  x : ℝ
  p : ℝ
  hx : 0 ≤ x ∧ x ≤ 1

/-- Values of the two buyer types and costs of the two seller types. -/
def v : Fin 2 → ℝ := ![9, 5]
def c : Fin 2 → ℝ := ![0, 8]

def buyerU (i : Fin 2) (o : Outcome) : ℝ := o.x * v i - o.p
def sellerU (k : Fin 2) (o : Outcome) : ℝ := o.p - o.x * c k

/-- A finite protocol written by its strategies: `B` are the buyer's plans, `D` the seller's, `Ω` the
draws of chance, `out` what happens. `b i` and `s k` are the plans prescribed to the types. -/
structure Protocol where
  B : Type
  D : Type
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum : ∑ ω, w ω = 1
  out : B → D → Ω → Outcome
  b : Fin 2 → B
  s : Fin 2 → D

attribute [instance] Protocol.fin

def Protocol.E (P : Protocol) (f : P.Ω → ℝ) : ℝ := ∑ ω, P.w ω * f ω

/-- Buyer type `i` with plan `β`, not knowing the seller's type. -/
def Protocol.buyerEU (P : Protocol) (i : Fin 2) (β : P.B) : ℝ :=
  ∑ k, (1 / 2 : ℝ) * P.E fun ω => buyerU i (P.out β (P.s k) ω)

/-- Seller type `k` playing `δ` against the buyer's plan `β`. -/
def Protocol.sellerAt (P : Protocol) (k : Fin 2) (β : P.B) (δ : P.D) : ℝ :=
  P.E fun ω => sellerU k (P.out β δ ω)

def Protocol.profit (P : Protocol) : ℝ :=
  ∑ i, ∑ k, (1 / 4 : ℝ) * P.sellerAt k (P.b i) (P.s k)

def Protocol.BuyerIC (P : Protocol) : Prop := ∀ i β, P.buyerEU i β ≤ P.buyerEU i (P.b i)
/-- The buyer takes part if this pays on average. -/
def Protocol.BuyerIR (P : Protocol) : Prop := ∀ i, 0 ≤ P.buyerEU i (P.b i)
/-- The seller never ends with a loss. -/
def Protocol.SellerExPostIR (P : Protocol) : Prop :=
  ∀ i k ω, 0 < P.w ω → 0 ≤ sellerU k (P.out (P.b i) (P.s k) ω)
/-- Credibility: after learning the buyer's plan, the seller does not gain by playing the other
type's part, which the buyer cannot detect. -/
def Protocol.Credible (P : Protocol) : Prop :=
  ∀ i k k', P.sellerAt k (P.b i) (P.s k') ≤ P.sellerAt k (P.b i) (P.s k)
/-- The weaker demand: no gain from swapping the whole plan, whatever the buyer will choose. -/
def Protocol.WholePlanCredible (P : Protocol) : Prop :=
  ∀ k k', ∑ i, (1 / 2 : ℝ) * P.sellerAt k (P.b i) (P.s k') ≤
    ∑ i, (1 / 2 : ℝ) * P.sellerAt k (P.b i) (P.s k)

def Protocol.xa (P : Protocol) (i k : Fin 2) : ℝ := P.E fun ω => (P.out (P.b i) (P.s k) ω).x
def Protocol.pa (P : Protocol) (i k : Fin 2) : ℝ := P.E fun ω => (P.out (P.b i) (P.s k) ω).p

lemma E_lin (P : Protocol) (a b : ℝ) (f g : P.Ω → ℝ) :
    P.E (fun ω => a * f ω - b * g ω) = a * P.E f - b * P.E g := by
  unfold Protocol.E
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma sellerAt_eq (P : Protocol) (k i k' : Fin 2) :
    P.sellerAt k (P.b i) (P.s k') = P.pa i k' - c k * P.xa i k' := by
  have h := E_lin P 1 (c k) (fun ω => (P.out (P.b i) (P.s k') ω).p)
    (fun ω => (P.out (P.b i) (P.s k') ω).x)
  rw [one_mul] at h
  unfold Protocol.sellerAt Protocol.pa Protocol.xa
  rw [← h]
  refine congrArg P.E (funext fun ω => ?_)
  unfold sellerU; ring

lemma buyer_eq (P : Protocol) (i j : Fin 2) :
    P.buyerEU i (P.b j) = (v i * P.xa j 0 - P.pa j 0 + (v i * P.xa j 1 - P.pa j 1)) / 2 := by
  have h : ∀ k, (P.E fun ω => buyerU i (P.out (P.b j) (P.s k) ω))
      = v i * P.xa j k - P.pa j k := by
    intro k
    have h := E_lin P (v i) 1 (fun ω => (P.out (P.b j) (P.s k) ω).x)
      (fun ω => (P.out (P.b j) (P.s k) ω).p)
    rw [one_mul] at h
    unfold Protocol.pa Protocol.xa
    rw [← h]
    refine congrArg P.E (funext fun ω => ?_)
    unfold buyerU; ring
  simp only [Protocol.buyerEU, Fin.sum_univ_two, h]; ring

lemma xa_mem (P : Protocol) (i k : Fin 2) : 0 ≤ P.xa i k ∧ P.xa i k ≤ 1 := by
  constructor
  · exact sum_nonneg fun ω _ => mul_nonneg (P.w_nonneg ω) (P.out _ _ ω).hx.1
  · calc P.xa i k ≤ ∑ ω, P.w ω := sum_le_sum fun ω _ =>
          mul_le_of_le_one_right (P.w_nonneg ω) (P.out _ _ ω).hx.2
      _ = 1 := P.w_sum

lemma sellerAt_nonneg (P : Protocol) (h : P.SellerExPostIR) (i k : Fin 2) :
    0 ≤ P.sellerAt k (P.b i) (P.s k) := by
  refine sum_nonneg fun ω _ => ?_
  rcases (P.w_nonneg ω).lt_or_eq with hw | hw
  · exact mul_nonneg hw.le (h i k ω hw)
  · simp [← hw]

/-- No credible protocol gives the seller more than 75/28. -/
theorem credible_le (P : Protocol) (hIC : P.BuyerIC) (hIR : P.BuyerIR)
    (hS : P.SellerExPostIR) (hC : P.Credible) : P.profit ≤ 75 / 28 := by
  have ir := hIR 1
  have ic := hIC 0 (P.b 1)
  have s1 := sellerAt_nonneg P hS 0 1
  have cr := hC 0 0 1
  rw [buyer_eq] at ir
  rw [buyer_eq, buyer_eq] at ic
  rw [sellerAt_eq] at s1
  rw [sellerAt_eq, sellerAt_eq] at cr
  have h1 := xa_mem P 0 0
  have h2 := xa_mem P 0 1
  have h3 := xa_mem P 1 0
  have h4 := xa_mem P 1 1
  simp only [Protocol.profit, sellerAt_eq, Fin.sum_univ_two]
  simp only [v, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
  linarith [h1.2, h2.1, h3.2, h4.1]

/-- A deterministic table of outcomes: buyer's choice, then seller's choice. -/
def table (t : Fin 2 → Fin 2 → Outcome) : Protocol where
  B := Fin 2
  D := Fin 2
  Ω := Unit
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  w_sum := by simp
  out := fun i k _ => t i k
  b := id
  s := id

def committed : Protocol := table
  ![![⟨1, 6, by norm_num⟩, ⟨1, 8, by norm_num⟩], ![⟨1, 5, by norm_num⟩, ⟨0, 0, by norm_num⟩]]

def best : Protocol := table
  ![![⟨1, 40 / 7, by norm_num⟩, ⟨5 / 7, 40 / 7, by norm_num⟩],
    ![⟨1, 5, by norm_num⟩, ⟨0, 0, by norm_num⟩]]

lemma table_E (t) (f : (table t).Ω → ℝ) : (table t).E f = f () :=
  (Fintype.sum_unique fun u : Unit => (1 : ℝ) * f u).trans (one_mul _)

macro "check_table" : tactic => `(tactic|
  (simp only [committed, best, Protocol.BuyerIC, Protocol.BuyerIR, Protocol.SellerExPostIR,
    Protocol.Credible, Protocol.WholePlanCredible, Protocol.profit, Protocol.buyerEU,
    Protocol.sellerAt, table_E] <;>
   simp [Protocol.BuyerIC, Protocol.BuyerIR, Protocol.SellerExPostIR, Protocol.Credible,
    Protocol.WholePlanCredible, Protocol.profit, Protocol.buyerEU, Protocol.sellerAt, table_E,
    committed, best, table, buyerU, sellerU, v, c, Fin.forall_fin_two, Fin.sum_univ_two] <;>
    norm_num))

/-- With commitment the seller earns 11/4; the protocol even resists whole-plan swaps. -/
theorem commitment : committed.BuyerIC ∧ committed.BuyerIR ∧ committed.SellerExPostIR ∧
    committed.WholePlanCredible ∧ committed.profit = 11 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i β
    change Fin 2 at β
    revert i β; check_table
  · check_table
  · check_table
  · check_table
  · check_table

theorem bound_reached : best.BuyerIC ∧ best.BuyerIR ∧ best.SellerExPostIR ∧ best.Credible ∧
    best.profit = 75 / 28 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i β
    change Fin 2 at β
    revert i β; check_table
  · check_table
  · check_table
  · check_table
  · check_table

/-- Credibility reduces the seller's best profit when only the seller is protected. -/
theorem gap : ∃ P : Protocol, P.BuyerIC ∧ P.BuyerIR ∧ P.SellerExPostIR ∧
    ∀ Q : Protocol, Q.BuyerIC → Q.BuyerIR → Q.SellerExPostIR → Q.Credible →
      Q.profit < P.profit := by
  obtain ⟨h1, h2, h3, -, h5⟩ := commitment
  refine ⟨committed, h1, h2, h3, fun Q a b d e => ?_⟩
  have := credible_le Q a b d e
  rw [h5]; linarith

end
end SellerIR

/-!
## Whole-plan credibility is free

Any finite sets of buyer types `T`, seller types `K` and goods `G`; allocations in any compact convex
set `X` containing "nothing"; buyer types with weights `μ`, seller types with probabilities `q`.
A mechanism states the expected allocation and payment for each pair of types.
-/
namespace WholePlan
noncomputable section

/-- A finite system of linear inequalities without a solution `π ≥ 0` has a certificate. -/
lemma alternative {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (a : J → K → ℝ) (b : J → ℝ) (j0 : J) (h0 : ∀ k, 0 < a j0 k)
    (h : ¬ ∃ π : K → ℝ, (∀ k, 0 ≤ π k) ∧ ∀ j, ∑ k, a j k * π k + b j ≤ 0) :
    ∃ y : J → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ k, 0 ≤ ∑ j, y j * a j k) ∧ 0 < ∑ j, y j * b j := by
  have : Nonempty J := ⟨j0⟩
  let g : J → (K → ℝ) → ℝ := fun j π => ∑ k, a j k * π k + b j
  let F : (K → ℝ) → ℝ := fun π => univ.sup' univ_nonempty fun j => g j π
  have hF : Continuous F := by
    refine Continuous.finset_sup'_apply _ fun j _ => ?_
    fun_prop
  let R : K → ℝ := fun k => (|b j0| + 1) / a j0 k
  have hR : ∀ k, 0 ≤ R k := fun k => div_nonneg (by positivity) (h0 k).le
  have hbox : IsCompact (Set.Icc (0 : K → ℝ) R) := isCompact_Icc
  obtain ⟨m, hm, hmin⟩ := hbox.exists_isMinOn ⟨0, le_refl _, hR⟩ hF.continuousOn
  have hFm : 0 < F m := by
    by_contra hc
    exact h ⟨m, fun k => hm.1 k, fun j =>
      (le_sup' (fun j => g j m) (mem_univ j)).trans (not_lt.1 hc)⟩
  set η : ℝ := min (F m) 1 with hη
  have hη0 : 0 < η := lt_min hFm one_pos
  have hlow : ∀ π : K → ℝ, (∀ k, 0 ≤ π k) → η ≤ F π := by
    intro π hπ
    by_cases hin : π ≤ R
    · exact (min_le_left _ _).trans (hmin ⟨hπ, hin⟩)
    · obtain ⟨k, hk⟩ := not_forall.1 hin
      have hk' : |b j0| + 1 < π k * a j0 k := (div_lt_iff₀ (h0 k)).1 (not_le.1 hk)
      have hs : a j0 k * π k ≤ ∑ k, a j0 k * π k :=
        single_le_sum (f := fun k => a j0 k * π k)
          (fun i _ => mul_nonneg (h0 i).le (hπ i)) (mem_univ k)
      have : 1 ≤ g j0 π := by
        have := neg_abs_le (b j0)
        simp only [g]; linarith [mul_comm (π k) (a j0 k)]
      exact (min_le_right _ _).trans (this.trans (le_sup' (fun j => g j π) (mem_univ j0)))
  let O : Set (J → ℝ) := Set.univ.pi fun _ => Set.Iio η
  let U : Set (J → ℝ) := {u | ∃ π : K → ℝ, (∀ k, 0 ≤ π k) ∧ ∀ j, g j π ≤ u j}
  have hOc : Convex ℝ O := convex_pi fun _ _ => convex_Iio η
  have hOo : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have hUc : Convex ℝ U := by
    rintro u ⟨π, hπ, hu⟩ u' ⟨π', hπ', hu'⟩ s t hs ht hst
    refine ⟨s • π + t • π', fun k => ?_, fun j => ?_⟩
    · exact add_nonneg (mul_nonneg hs (hπ k)) (mul_nonneg ht (hπ' k))
    · have e : g j (s • π + t • π') = s * g j π + t * g j π' := by
        have : ∑ k, a j k * (s • π + t • π') k
            = s * ∑ k, a j k * π k + t * ∑ k, a j k * π' k := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp only [g, this]
        linear_combination (-(b j)) * hst
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu j) hs) (mul_le_mul_of_nonneg_left (hu' j) ht)
  have hdisj : Disjoint O U := by
    rw [Set.disjoint_left]
    rintro u hu ⟨π, hπ, hg⟩
    have : F π < η := (sup'_lt_iff _).2 fun j _ => (hg j).trans_lt (hu j (Set.mem_univ j))
    exact absurd (hlow π hπ) (not_le.2 this)
  obtain ⟨f, s, hfO, hfU⟩ := geometric_hahn_banach_open hOc hOo hUc hdisj
  let y : J → ℝ := fun j => f (Pi.single j 1)
  have hf : ∀ u : J → ℝ, f u = ∑ j, y j * u j := by
    intro u
    conv_lhs => rw [← univ_sum_single u]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (Pi.single j (u j) : J → ℝ) = u j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hy : ∀ j, 0 ≤ y j := by
    intro j
    by_contra hc
    have hc : y j < 0 := not_le.1 hc
    have h00 : (0 : J → ℝ) ∈ O := fun _ _ => hη0
    have hs0 : 0 < s := by simpa using hfO 0 h00
    have hmem : (Pi.single j (s / y j) : J → ℝ) ∈ O := by
      intro i _
      show (Pi.single j (s / y j) : J → ℝ) i < η
      rw [Pi.single_apply]; split
      · exact (div_neg_of_pos_of_neg hs0 hc).trans hη0
      · exact hη0
    have := hfO _ hmem
    rw [hf] at this
    simp only [Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
    rw [mul_div_cancel₀ _ hc.ne] at this
    exact lt_irrefl _ this
  have hval : ∀ π : K → ℝ, (∀ k, 0 ≤ π k) → s ≤ ∑ j, y j * g j π := fun π hπ => by
    rw [← hf]; exact hfU _ ⟨π, hπ, fun _ => le_rfl⟩
  have hexp : ∀ π : K → ℝ, ∑ j, y j * g j π
      = ∑ k, (∑ j, y j * a j k) * π k + ∑ j, y j * b j := by
    intro π
    simp only [g, mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  have hspos : 0 < s := by simpa using hfO 0 (fun _ _ => hη0)
  refine ⟨y, hy, fun k => ?_, ?_⟩
  · by_contra hc
    have hc : ∑ j, y j * a j k < 0 := not_le.1 hc
    set B := ∑ j, y j * b j
    set A := ∑ j, y j * a j k with hA
    let t : ℝ := (|B| + 1) / (-A)
    have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
    have := hval (Pi.single k t) (fun i => by
      rw [Pi.single_apply]; split <;> simp [ht])
    rw [hexp] at this
    simp only [Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
    have e : A * t = -(|B| + 1) := by
      have : A ≠ 0 := hc.ne
      simp only [t]; field_simp
    rw [← hA, e] at this
    linarith [le_abs_self B]
  · have := hval 0 (fun _ => le_rfl)
    rw [hexp] at this
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at this
    linarith

variable {T K G : Type*} [Fintype T] [Fintype K] [Fintype G]

structure Market (T K G : Type*) where
  v : T → G → ℝ
  c : K → G → ℝ
  μ : T → ℝ
  q : K → ℝ
  X : Set (G → ℝ)

abbrev Mech (T K G : Type*) := (T → K → G → ℝ) × (T → K → ℝ)

variable (M : Market T K G)

def dot (u z : G → ℝ) : ℝ := ∑ g, u g * z g
def buyer (m : Mech T K G) (t t' : T) : ℝ := ∑ k, M.q k * (dot (M.v t) (m.1 t' k) - m.2 t' k)
/-- The seller's surplus at a pair of types. -/
def surplus (m : Mech T K G) (t : T) (k : K) : ℝ := m.2 t k - dot (M.c k) (m.1 t k)
def margin (m : Mech T K G) (t : T) : ℝ := ∑ k, M.q k * surplus M m t k
def profit (m : Mech T K G) : ℝ := ∑ t, M.μ t * margin M m t

/-- What commitment allows: the buyer tells the truth and takes part, the seller never loses. -/
structure Feasible (m : Mech T K G) : Prop where
  mem : ∀ t k, m.1 t k ∈ M.X
  ic : ∀ t t', buyer M m t t' ≤ buyer M m t t
  ir : ∀ t, 0 ≤ buyer M m t t
  sir : ∀ t k, 0 ≤ surplus M m t k

/-- No seller type gains by swapping the whole plan for that of another type. -/
def WholePlanCredible (m : Mech T K G) : Prop :=
  ∀ k k', ∑ t, M.μ t * (m.2 t k' - dot (M.c k) (m.1 t k')) ≤
    ∑ t, M.μ t * surplus M m t k

lemma cont_dot (u : G → ℝ) {α : Type*} [TopologicalSpace α] {f : α → G → ℝ} (hf : Continuous f) :
    Continuous fun a => dot u (f a) := by
  unfold dot; fun_prop

lemma margin_nonneg (hq : ∀ k, 0 < M.q k) {m} (h : Feasible M m) (t : T) : 0 ≤ margin M m t :=
  sum_nonneg fun k _ => mul_nonneg (hq k).le (h.sir t k)

theorem exists_optimum (hq : ∀ k, 0 < M.q k)
    (hX : IsCompact M.X) (h0 : (0 : G → ℝ) ∈ M.X) :
    ∃ m, Feasible M m ∧ ∀ m', Feasible M m' → profit M m' ≤ profit M m := by
  set S : Set (Mech T K G) := {m | Feasible M m} with hS
  have hz : Feasible M (0 : Mech T K G) := by
    constructor <;> intros <;> simp [buyer, surplus, dot, h0, show
      (0 : Mech T K G).1 = 0 from rfl, show (0 : Mech T K G).2 = 0 from rfl]
    
  have c1 : ∀ t k, Continuous fun m : Mech T K G => m.1 t k := fun t k =>
    (continuous_apply k).comp ((continuous_apply t).comp continuous_fst)
  have c2 : ∀ t k, Continuous fun m : Mech T K G => m.2 t k := fun t k =>
    (continuous_apply k).comp ((continuous_apply t).comp continuous_snd)
  have cb : ∀ t t', Continuous fun m : Mech T K G => buyer M m t t' := fun t t' =>
    continuous_finsetSum _ fun k _ => continuous_const.mul ((cont_dot _ (c1 t' k)).sub (c2 t' k))
  have cs : ∀ t k, Continuous fun m : Mech T K G => surplus M m t k := fun t k =>
    (c2 t k).sub (cont_dot _ (c1 t k))
  have cp : Continuous (profit M : Mech T K G → ℝ) :=
    continuous_finsetSum _ fun t _ => continuous_const.mul
      (continuous_finsetSum _ fun k _ => continuous_const.mul (cs t k))
  have hclosed : IsClosed S := by
    have : S = (⋂ t, ⋂ k, {m | m.1 t k ∈ M.X}) ∩ (⋂ t, ⋂ t', {m | buyer M m t t' ≤ buyer M m t t})
        ∩ (⋂ t, {m | 0 ≤ buyer M m t t}) ∩ (⋂ t, ⋂ k, {m | 0 ≤ surplus M m t k}) := by
      ext m
      simp only [hS, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨⟨⟨h.mem, h.ic⟩, h.ir⟩, h.sir⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    rw [this]
    refine (((isClosed_iInter fun t => isClosed_iInter fun k => hX.isClosed.preimage (c1 t k)).inter
      (isClosed_iInter fun t => isClosed_iInter fun t' => isClosed_le (cb t t') (cb t t))).inter
      (isClosed_iInter fun t => isClosed_le continuous_const (cb t t))).inter
      (isClosed_iInter fun t => isClosed_iInter fun k => isClosed_le continuous_const (cs t k))
  -- payments are bounded on the feasible set
  have bnd : ∀ u : G → ℝ, ∃ C, ∀ z ∈ M.X, |dot u z| ≤ C := by
    intro u
    obtain ⟨C, hC⟩ := hX.exists_bound_of_continuousOn
      (cont_dot u continuous_id).continuousOn
    exact ⟨C, fun z hz => by simpa using hC z hz⟩
  choose Cc hCc using fun k => bnd (M.c k)
  choose Cv hCv using fun t => bnd (M.v t)
  let lo : T → K → ℝ := fun _ k => -Cc k
  let hi : T → K → ℝ := fun t k => (∑ j, M.q j * (Cv t + Cc j)) / M.q k - Cc k
  have hsub : S ⊆ (Set.univ.pi fun _ => Set.univ.pi fun _ => M.X) ×ˢ Set.Icc lo hi := by
    intro m hm
    have hp : ∀ t k, -Cc k ≤ m.2 t k := by
      intro t k
      have := hm.sir t k
      unfold surplus at this
      linarith [(abs_le.1 (hCc k _ (hm.mem t k))).1]
    refine ⟨fun t _ k _ => hm.mem t k, fun t k => hp t k, fun t k => ?_⟩
    have h1 : M.q k * (m.2 t k + Cc k) ≤ ∑ j, M.q j * (m.2 t j + Cc j) :=
      single_le_sum (f := fun j => M.q j * (m.2 t j + Cc j))
        (fun j _ => mul_nonneg (hq j).le (by linarith [hp t j])) (mem_univ k)
    have h2 : ∑ j, M.q j * (m.2 t j + Cc j) ≤ ∑ j, M.q j * (Cv t + Cc j) := by
      have e : ∑ j, M.q j * (m.2 t j + Cc j)
          = ∑ j, M.q j * (dot (M.v t) (m.1 t j) + Cc j) - buyer M m t t := by
        unfold buyer
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      have : ∑ j, M.q j * (dot (M.v t) (m.1 t j) + Cc j) ≤ ∑ j, M.q j * (Cv t + Cc j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.1 (hCv t _ (hm.mem t j))).2]) (hq j).le
      linarith [hm.ir t]
    have : m.2 t k + Cc k ≤ (∑ j, M.q j * (Cv t + Cc j)) / M.q k := by
      rw [le_div_iff₀ (hq k), mul_comm]; exact h1.trans h2
    simp only [hi]; linarith
  have hcomp : IsCompact S :=
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hX).prod isCompact_Icc).of_isClosed_subset
      hclosed hsub
  obtain ⟨m, hm, hmax⟩ := hcomp.exists_isMaxOn ⟨0, hz⟩ cp.continuousOn
  exact ⟨m, hm, fun m' h' => hmax h'⟩

/-- At a commitment optimum the profit covers the information rents of a whole-plan swap. -/
lemma rents [DecidableEq K] (hq : ∀ k, 0 < M.q k) (hq1 : ∑ k, M.q k = 1) (hμ : ∀ t, 0 ≤ M.μ t)
    (hconv : Convex ℝ M.X) (h0 : (0 : G → ℝ) ∈ M.X)
    {m} (hm : Feasible M m) (hmax : ∀ m', Feasible M m' → profit M m' ≤ profit M m) :
    ∃ π : K → ℝ, (∀ k, 0 ≤ π k) ∧ (∑ k, M.q k * π k = profit M m) ∧
      ∀ k k', π k' + ∑ t, M.μ t * (dot (M.c k') (m.1 t k') - dot (M.c k) (m.1 t k')) ≤ π k := by
  set V := profit M m with hV
  set d : K → K → ℝ := fun k k' =>
    ∑ t, M.μ t * (dot (M.c k') (m.1 t k') - dot (M.c k) (m.1 t k')) with hd
  have hV0 : 0 ≤ V := sum_nonneg fun t _ => mul_nonneg (hμ t) (margin_nonneg M hq hm t)
  suffices ∃ π : K → ℝ, (∀ k, 0 ≤ π k) ∧ (∑ k, M.q k * π k ≤ V) ∧
      ∀ k k', π k' + d k k' ≤ π k by
    obtain ⟨π, hπ, hsum, hic⟩ := this
    refine ⟨fun k => π k + (V - ∑ j, M.q j * π j),
      fun k => add_nonneg (hπ k) (by linarith), ?_, fun k k' => ?_⟩
    · simp only [mul_add, sum_add_distrib, ← sum_mul, hq1]; ring
    · have := hic k k'
      simp only [hd] at this
      linarith
  by_contra hcon
  classical
  cases isEmpty_or_nonempty K with
  | inl h => exact hcon ⟨fun _ => 0, fun _ => le_rfl, by simpa using hV0, fun k => (h.false k).elim⟩
  | inr hK =>
  let a : Option (K × K) → K → ℝ := fun j m => match j with
    | none => M.q m
    | some e => (if m = e.2 then 1 else 0) - (if m = e.1 then 1 else 0)
  let b : Option (K × K) → ℝ := fun j => match j with
    | none => -V
    | some e => d e.1 e.2
  have hsys : ¬ ∃ π : K → ℝ, (∀ k, 0 ≤ π k) ∧ ∀ j, ∑ k, a j k * π k + b j ≤ 0 := by
    rintro ⟨π, hπ, h⟩
    refine hcon ⟨π, hπ, ?_, fun k k' => ?_⟩
    · have := h none
      simp only [a, b] at this
      linarith
    · have := h (some (k, k'))
      simp only [a, b, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
        mem_univ, ite_true] at this
      linarith
  obtain ⟨y, hy, hcoef, hpos⟩ := alternative a b none (fun k => hq k) hsys
  set lam := y none with hlam
  set w : K → K → ℝ := fun k k' => y (some (k, k')) with hw
  have hw0 : ∀ k k', 0 ≤ w k k' := fun k k' => hy _
  have hlam0 : 0 ≤ lam := hy _
  set δ : K → ℝ := fun k => lam * M.q k + (∑ j, w j k) - ∑ j, w k j with hδ
  have hδ0 : ∀ k, 0 ≤ δ k := by
    intro m
    have := hcoef m
    rw [Fintype.sum_option, Fintype.sum_prod_type] at this
    simp only [a, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_irrel,
      sum_const_zero, sum_ite_eq, mem_univ, ite_true] at this
    simp only [hδ, hw, hlam]; linarith
  have hgain : lam * V < ∑ k, ∑ k', w k k' * d k k' := by
    rw [Fintype.sum_option, Fintype.sum_prod_type] at hpos
    simp only [b] at hpos
    simp only [hw, hlam]; linarith
  set out : K → ℝ := fun k => ∑ j, w k j with hout
  have hout0 : ∀ k, 0 ≤ out k := fun k => sum_nonneg fun j _ => hw0 k j
  set N : ℝ := 1 + lam + ∑ k, (out k + δ k) / M.q k with hN
  have hterm : ∀ k, 0 ≤ (out k + δ k) / M.q k := fun k =>
    div_nonneg (add_nonneg (hout0 k) (hδ0 k)) (hq k).le
  have hN0 : 0 < N := by
    have := sum_nonneg fun k (_ : k ∈ univ) => hterm k
    linarith
  set ε : ℝ := 1 / N with hε
  have hε0 : 0 < ε := one_div_pos.2 hN0
  have hεlam : 0 ≤ 1 - ε * lam := by
    have : ε * lam ≤ 1 := by
      rw [hε, one_div_mul_eq_div, div_le_one hN0]
      linarith [sum_nonneg fun k (_ : k ∈ univ) => hterm k]
    linarith
  have hshare : ∀ k, ε / M.q k * (out k + δ k) ≤ 1 := by
    intro k
    have h1 : (out k + δ k) / M.q k ≤ N := by
      have := single_le_sum (f := fun k => (out k + δ k) / M.q k) (fun i _ => hterm i) (mem_univ k)
      linarith
    have e : ε / M.q k * (out k + δ k) = (out k + δ k) / M.q k / N := by
      rw [hε]; field_simp
    rw [e, div_le_one hN0]; exact h1
  -- the improved allocation: a mixture of the old allocations and "nothing"
  set z : T → K → G → ℝ := fun t k =>
    m.1 t k + (ε / M.q k) • ((∑ k', w k k' • (m.1 t k' - m.1 t k)) - δ k • m.1 t k) with hz
  have hzX : ∀ t k, z t k ∈ M.X := by
    intro t k
    let wt : Option K → ℝ := fun o => match o with
      | none => ε / M.q k * δ k
      | some k' => ε / M.q k * w k k'
    let pt : Option K → G → ℝ := fun o => match o with
      | none => 0
      | some k' => m.1 t k'
    have hεq : 0 ≤ ε / M.q k := div_nonneg hε0.le (hq k).le
    have htot : ∑ o, wt o = ε / M.q k * (out k + δ k) := by
      rw [Fintype.sum_option]; simp only [wt, ← mul_sum, out]; ring
    have key : z t k = (1 - ∑ o, wt o) • m.1 t k + ∑ o, wt o • pt o := by
      rw [htot, Fintype.sum_option]
      funext g
      simp only [hz, wt, pt, out, smul_zero, zero_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        Finset.sum_apply, smul_eq_mul, mul_sub, sum_sub_distrib, ← sum_mul, mul_assoc, ← mul_sum]
      ring
    have := hconv.sum_mem (t := (univ : Finset (Option (Option K))))
      (w := fun o => match o with
        | none => 1 - ∑ o, wt o
        | some o => wt o)
      (z := fun o => match o with
        | none => m.1 t k
        | some o => pt o)
      (by
        rintro (_ | _ | k') -
        · simp only [htot]; linarith [hshare k]
        · exact mul_nonneg hεq (hδ0 k)
        · exact mul_nonneg hεq (hw0 k k'))
      (by rw [Fintype.sum_option]; simp)
      (by
        rintro (_ | _ | k') -
        · exact hm.mem t k
        · exact h0
        · exact hm.mem t k')
    rw [Fintype.sum_option] at this
    rw [key]; exact this
  -- averaging over the seller's types, every buyer type's row shrinks by the same factor
  have havg : ∀ t (f : K → G → ℝ),
      ∑ k, M.q k * dot (f k) (z t k) = ∑ k, M.q k * dot (f k) (m.1 t k)
        + ε * ∑ k, ((∑ k', w k k' * (dot (f k) (m.1 t k') - dot (f k) (m.1 t k)))
          - δ k * dot (f k) (m.1 t k)) := by
    intro t f
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hdot : dot (f k) (z t k) = dot (f k) (m.1 t k) + ε / M.q k *
        ((∑ k', w k k' * (dot (f k) (m.1 t k') - dot (f k) (m.1 t k)))
          - δ k * dot (f k) (m.1 t k)) := by
      have e : dot (f k) (z t k) = dotProduct (f k) (z t k) := rfl
      have e' : ∀ u, dot (f k) u = dotProduct (f k) u := fun _ => rfl
      simp only [e', hz, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_sum,
        smul_eq_mul]
    rw [hdot]
    have := (hq k).ne'
    field_simp
  have hflow : ∀ h : K → ℝ, ∑ k, ((∑ k', w k k' * (h k' - h k)) - δ k * h k)
      = -lam * ∑ k, M.q k * h k := by
    intro h
    have swap : ∑ k, ∑ k', w k k' * h k' = ∑ k, (∑ j, w j k) * h k := by
      rw [sum_comm]; simp only [sum_mul]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [swap, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by simp only [hδ]; ring
  have hv : ∀ t t', ∑ k, M.q k * dot (M.v t) (z t' k)
      = (1 - ε * lam) * ∑ k, M.q k * dot (M.v t) (m.1 t' k) := by
    intro t t'
    rw [havg t' fun _ => M.v t, hflow]; ring
  set C : T → ℝ := fun t => ∑ k, M.q k * dot (M.c k) (m.1 t k) with hC
  set Cz : T → ℝ := fun t => ∑ k, M.q k * dot (M.c k) (z t k) with hCz
  set P : T → ℝ := fun t => ∑ k, M.q k * m.2 t k with hP
  have hmarg : ∀ t, margin M m t = P t - C t := by
    intro t
    simp only [margin, surplus, hP, hC, mul_sub, sum_sub_distrib]
  set mz : T → ℝ := fun t => (1 - ε * lam) * P t - Cz t with hmz
  have htotal : ∑ t, M.μ t * mz t = V + ε * ((∑ k, ∑ k', w k k' * d k k') - lam * V) := by
    have hVPC : V = ∑ t, M.μ t * P t - ∑ t, M.μ t * C t := by
      rw [hV, profit, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by rw [hmarg]; ring
    have hcost : ∑ t, M.μ t * Cz t = ∑ t, M.μ t * C t
        - ε * ((∑ k, ∑ k', w k k' * d k k') + lam * ∑ t, M.μ t * C t) := by
      have h1 : ∀ t, Cz t = C t + ε * ((∑ k, ∑ k', w k k' *
          (dot (M.c k) (m.1 t k') - dot (M.c k') (m.1 t k'))) - lam * C t) := by
        intro t
        simp only [hCz, hC]
        rw [havg t M.c]
        congr 2
        have := hflow fun k => dot (M.c k) (m.1 t k)
        have split : ∀ k k', w k k' * (dot (M.c k) (m.1 t k') - dot (M.c k) (m.1 t k))
            = w k k' * (dot (M.c k') (m.1 t k') - dot (M.c k) (m.1 t k))
              + w k k' * (dot (M.c k) (m.1 t k') - dot (M.c k') (m.1 t k')) :=
          fun k k' => by ring
        simp only [split, sum_add_distrib, sum_sub_distrib] at this ⊢
        linarith
      have h2 : ∑ t, M.μ t * (∑ k, ∑ k', w k k' *
            (dot (M.c k) (m.1 t k') - dot (M.c k') (m.1 t k')))
          = -∑ k, ∑ k', w k k' * d k k' := by
        simp only [mul_sum]
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun k' _ => ?_
        simp only [hd, mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun t _ => by ring
      have h3 : ∑ t, M.μ t * Cz t = ∑ t, M.μ t * C t
          + ε * (∑ t, M.μ t * (∑ k, ∑ k', w k k' *
              (dot (M.c k) (m.1 t k') - dot (M.c k') (m.1 t k'))))
          - ε * lam * ∑ t, M.μ t * C t := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ => by rw [h1 t]; ring
      rw [h3, h2]; ring
    have : ∑ t, M.μ t * mz t = (1 - ε * lam) * ∑ t, M.μ t * P t - ∑ t, M.μ t * Cz t := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by simp only [hmz]; ring
    rw [this, hcost, hVPC]; ring
  -- row by row, keep the better of the new allocation and plain down-scaling
  set better : T → Prop := fun t => (1 - ε * lam) * margin M m t ≤ mz t
  set x' : T → K → G → ℝ := fun t k => if better t then z t k else (1 - ε * lam) • m.1 t k with hx'
  set s' : T → ℝ := fun t => max (mz t) ((1 - ε * lam) * margin M m t) with hs'
  set m' : Mech T K G := (x', fun t k => dot (M.c k) (x' t k) + s' t) with hm'
  have hsur : ∀ t k, surplus M m' t k = s' t := fun t k => by simp [surplus, hm']
  have hsmul : ∀ (u z : G → ℝ) (r : ℝ), dot u (r • z) = r * dot u z := fun u z r => by
    change dotProduct u (r • z) = r * dotProduct u z
    rw [dotProduct_smul, smul_eq_mul]
  have hvx : ∀ t t', ∑ k, M.q k * dot (M.v t) (x' t' k)
      = (1 - ε * lam) * ∑ k, M.q k * dot (M.v t) (m.1 t' k) := by
    intro t t'
    by_cases hb : better t'
    · simp only [hx', if_pos hb, hv]
    · simp only [hx', if_neg hb, hsmul, mul_sum]
      exact sum_congr rfl fun k _ => by ring
  have hpay : ∀ t, ∑ k, M.q k * m'.2 t k = (1 - ε * lam) * P t := by
    intro t
    have : ∑ k, M.q k * m'.2 t k = ∑ k, M.q k * dot (M.c k) (x' t k) + s' t := by
      simp only [hm', mul_add, sum_add_distrib, ← sum_mul, hq1, one_mul]
    rw [this]
    by_cases hb : better t
    · have hs : s' t = mz t := max_eq_left hb
      simp only [hs, hx', if_pos hb, hmz, hCz]; ring
    · have hs : s' t = (1 - ε * lam) * margin M m t := max_eq_right (le_of_not_ge hb)
      have hc : ∑ k, M.q k * dot (M.c k) (x' t k) = (1 - ε * lam) * C t := by
        simp only [hx', if_neg hb, hsmul, hC, mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [hs, hc, hmarg]; ring
  have hbuyer : ∀ t t', buyer M m' t t' = (1 - ε * lam) * buyer M m t t' := by
    intro t t'
    simp only [buyer, mul_sub, sum_sub_distrib]
    rw [show m'.1 = x' from rfl, hvx, hpay]
  have hfeas : Feasible M m' := by
    refine ⟨fun t k => ?_, fun t t' => ?_, fun t => ?_, fun t k => ?_⟩
    · show x' t k ∈ M.X
      by_cases hb : better t
      · simp only [hx', if_pos hb]; exact hzX t k
      · simp only [hx', if_neg hb]
        exact hconv.smul_mem_of_zero_mem h0 (hm.mem t k)
          ⟨hεlam, by linarith [mul_nonneg hε0.le hlam0]⟩
    · rw [hbuyer, hbuyer]; exact mul_le_mul_of_nonneg_left (hm.ic t t') hεlam
    · rw [hbuyer]; exact mul_nonneg hεlam (hm.ir t)
    · rw [hsur]
      exact le_max_of_le_right (mul_nonneg hεlam (margin_nonneg M hq hm t))
  have hprofit : profit M m' = ∑ t, M.μ t * s' t := by
    refine sum_congr rfl fun t _ => ?_
    simp only [margin, hsur, ← sum_mul, hq1, one_mul]
  have h1 : ∑ t, M.μ t * mz t ≤ profit M m' := by
    rw [hprofit]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hμ t)
  have h2 := hmax m' hfeas
  have h3 : 0 < ε * ((∑ k, ∑ k', w k k' * d k k') - lam * V) := mul_pos hε0 (by linarith)
  linarith

/-- **Whole-plan credibility costs nothing** when only the seller is protected: some protocol that is
optimal under commitment is also whole-plan credible. -/
theorem no_loss [DecidableEq K] (hq : ∀ k, 0 < M.q k) (hq1 : ∑ k, M.q k = 1) (hμ : ∀ t, 0 ≤ M.μ t)
    (hX : IsCompact M.X) (hconv : Convex ℝ M.X) (h0 : (0 : G → ℝ) ∈ M.X) :
    ∃ m, Feasible M m ∧ WholePlanCredible M m ∧ ∀ m', Feasible M m' → profit M m' ≤ profit M m := by
  obtain ⟨m, hm, hmax⟩ := exists_optimum M hq hX h0
  obtain ⟨π, hπ, hsum, hic⟩ := rents M hq hq1 hμ hconv h0 hm hmax
  set V := profit M m with hV
  have hmar := margin_nonneg M hq hm
  have hV0 : 0 ≤ V := sum_nonneg fun t _ => mul_nonneg (hμ t) (hmar t)
  -- split each row's margin over the seller's types in proportion to `π`
  set s : T → K → ℝ := fun t k => if V = 0 then margin M m t else margin M m t * π k / V with hs
  set m' : Mech T K G := (m.1, fun t k => dot (M.c k) (m.1 t k) + s t k) with hm'
  have hsur : ∀ t k, surplus M m' t k = s t k := fun t k => by simp [surplus, hm']
  have hrow : ∀ t, margin M m' t = margin M m t := by
    intro t
    simp only [margin, hsur]
    by_cases h : V = 0
    · simp only [hs, if_pos h, ← sum_mul, hq1, one_mul]; rfl
    · have : ∑ k, M.q k * s t k = margin M m t * (∑ k, M.q k * π k) / V := by
        rw [mul_sum, sum_div]
        exact sum_congr rfl fun k _ => by simp only [hs, if_neg h]; ring
      rw [this, hsum, mul_div_cancel_right₀ _ h]; rfl
  have hpay : ∀ t, ∑ k, M.q k * m'.2 t k = ∑ k, M.q k * m.2 t k := by
    intro t
    have := hrow t
    simp only [margin, surplus, mul_sub, sum_sub_distrib] at this
    have e : m'.1 = m.1 := rfl
    rw [e] at this
    linarith
  have hbuyer : ∀ t t', buyer M m' t t' = buyer M m t t' := by
    intro t t'
    simp only [buyer, mul_sub, sum_sub_distrib, hpay]; rfl
  have hfeas : Feasible M m' := by
    refine ⟨hm.mem, fun t t' => ?_, fun t => ?_, fun t k => ?_⟩
    · rw [hbuyer, hbuyer]; exact hm.ic t t'
    · rw [hbuyer]; exact hm.ir t
    · rw [hsur]; simp only [hs]
      split
      · exact hmar t
      · exact div_nonneg (mul_nonneg (hmar t) (hπ k)) hV0
  have hprofit : profit M m' = V := by
    simp only [profit, hrow]; rfl
  have hplan : ∀ k, ∑ t, M.μ t * s t k = π k := by
    intro k
    by_cases h : V = 0
    · have h1 : ∑ t, M.μ t * s t k = V := by
        simp only [hs, if_pos h]; rfl
      have h2 : M.q k * π k = 0 := by
        refine le_antisymm ?_ (mul_nonneg (hq k).le (hπ k))
        have := single_le_sum (f := fun k => M.q k * π k)
          (fun i _ => mul_nonneg (hq i).le (hπ i)) (mem_univ k)
        linarith
      rw [h1, h, (mul_eq_zero.1 h2).resolve_left (hq k).ne']
    · have : ∑ t, M.μ t * s t k = (∑ t, M.μ t * margin M m t) * π k / V := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun t _ => by simp only [hs, if_neg h]; ring
      rw [this, show ∑ t, M.μ t * margin M m t = V from rfl, mul_div_cancel_left₀ _ h]
  refine ⟨m', hfeas, fun k k' => ?_, fun m'' h'' => hprofit ▸ hmax m'' h''⟩
  have e : ∑ t, M.μ t * (m'.2 t k' - dot (M.c k) (m'.1 t k'))
      = π k' + ∑ t, M.μ t * (dot (M.c k') (m.1 t k') - dot (M.c k) (m.1 t k')) := by
    rw [← hplan k', ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by simp only [hm']; ring
  rw [e]
  simp only [hsur, hplan]
  exact hic k k'

end
end WholePlan

#print axioms SellerIR.credible_le
#print axioms SellerIR.commitment
#print axioms SellerIR.bound_reached
#print axioms SellerIR.gap
#print axioms WholePlan.no_loss

namespace SellerIR
/-- The bound also holds when the buyer randomises over plans: every plan in use is optimal for the
buyer, keeps the seller from a loss and is credible. Then the profit is at most 75/28. -/
theorem credible_le_mixed (P : Protocol) (S : Fin 2 → Finset P.B) (wt : Fin 2 → P.B → ℝ)
    (wt_nonneg : ∀ i, ∀ β ∈ S i, 0 ≤ wt i β) (wt_sum : ∀ i, ∑ β ∈ S i, wt i β = 1)
    (hIC : ∀ i, ∀ β ∈ S i, ∀ β', P.buyerEU i β' ≤ P.buyerEU i β)
    (hIR : ∀ i, ∀ β ∈ S i, 0 ≤ P.buyerEU i β)
    (hS : ∀ i, ∀ β ∈ S i, ∀ k ω, 0 < P.w ω → 0 ≤ sellerU k (P.out β (P.s k) ω))
    (hC : ∀ i, ∀ β ∈ S i, ∀ k k', P.sellerAt k β (P.s k') ≤ P.sellerAt k β (P.s k)) :
    ∑ i, (1 / 2 : ℝ) * ∑ β ∈ S i, wt i β * ∑ k, (1 / 2 : ℝ) * P.sellerAt k β (P.s k)
      ≤ 75 / 28 := by
  set π : P.B → ℝ := fun β => ∑ k, (1 / 2 : ℝ) * P.sellerAt k β (P.s k) with hπ
  have hne : ∀ i, (S i).Nonempty := fun i => by
    by_contra h
    have := wt_sum i
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at this
    simp at this
  choose b hb hmax using fun i => (S i).exists_max_image π (hne i)
  let P' : Protocol := { P with b := b }
  have h := credible_le P' (fun i β => hIC i _ (hb i) β) (fun i => hIR i _ (hb i))
    (fun i k ω hw => hS i _ (hb i) k ω hw) (fun i k k' => hC i _ (hb i) k k')
  have e : P'.profit = ∑ i, (1 / 2 : ℝ) * π (b i) := by
    unfold Protocol.profit
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hπ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    norm_num
    rfl
  rw [e] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ β ∈ S i, wt i β * π β ≤ ∑ β ∈ S i, wt i β * π (b i) :=
        Finset.sum_le_sum fun β hβ => mul_le_mul_of_nonneg_left (hmax i β hβ) (wt_nonneg i β hβ)
    _ = π (b i) := by rw [← Finset.sum_mul, wt_sum, one_mul]
end SellerIR

#print axioms SellerIR.credible_le_mixed
