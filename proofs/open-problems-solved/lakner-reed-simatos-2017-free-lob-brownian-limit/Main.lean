/-
  Main.lean
  ---------------------------------------------------------------------------
  Pure Lean 4.37.1 (zero Mathlib imports, zero `sorry`, zero `native_decide`,
  standard axioms only) formalization of the exact discrete/combinatorial core
  of the Lakner-Reed-Simatos (2017, Stochastic Systems 7(2), arXiv:1312.2340v3,
  Section 6, pp. 48-49) free one-sided LOB Brownian limit conjecture.

  Round 2 upgrades over Round 1:
    1. Extended `BookState` tracking `rNonempty` (non-empty-book drops of
       `pastInf`), `absorbed` (overshoot absorbed on empty-book arrivals),
       and `maxNegEmpty` (maximum negative empty-book jump).
    2. Exact two-sided structural theory:
       - Lower-side family (`∀ s, conv s ≤ s.pastInf`, e.g. `pinnedInf`,
         `drop1Inf`): `rEmpty ≤ -pastInf` and support bound (S).
       - Upper-side family (`∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast →
         s.pastInf ≤ conv s`, covering `pinnedInf`, `lastPrice`, `reset0`,
         and `bounce1Inf`):
           * Exact accounting identity: `-pastInf + absorbed = rEmpty + rNonempty`
           * Exact two-sided bracket: `rNonempty ≤ -pastInf ≤ rEmpty + rNonempty`
       - Intersection (`pinnedInf`): exact equality `-pastInf = rEmpty + rNonempty`
         and `absorbed = 0`.
       - `reset0`: exact lower bound `maxNegEmpty ≤ -pastInf` and upper bound
         `rEmpty ≤ jStar * aArr`.
       - `lastPrice`: exact invariant `pastInf ≤ pLast` and two-sided bracket.
       - Universal bound (every convention): `rEmpty ≤ jStar * aArr`.
    3. Parametric unbounded gap theorems (replacing single counterexamples):
       - `reset0_unbounded_gap`: for ALL `jStar ≥ 0`, `k ≥ 1`, an explicit
         `2k`-step trace yields `rEmpty = k * jStar`, `pastInf = -jStar`,
         `absorbed = (k - 1) * jStar`, so `rEmpty - (-pastInf) = (k - 1) * jStar`.
       - `lastPrice_unbounded_gap_general`: for ALL `jStar ≥ 0`, `k : Nat`,
         an explicit `4k`-step trace yields `pastInf = 0`, `rEmpty = k * jStar`,
         `absorbed = k * jStar`.
       - `lastPrice_unbounded_gap_two_point`: even with jumps restricted
         strictly to `{1, -jStar}` (`jStar ≥ 1`), for ALL `k : Nat`, an
         explicit `6k`-step trace yields `pastInf = k * (1 - jStar)`,
         `rEmpty = k * jStar`, `absorbed = k`, `rEmpty - (-pastInf) = k`.
    4. Exact pathwise discrete Skorokhod identity, convention-independent
       coupling, exact `2^n`-scaled finite-horizon martingale identities,
       abstract Portmanteau contradiction, two-point criterion, and concrete
       nonvacuous witnesses.

  HONEST SCOPE STATEMENT:
  This file is a PARTIAL formalization in pure Lean 4. It does NOT formalize
  Donsker's invariance principle, Lévy's identity, Skorokhod J₁ topology, or
  vague convergence of measures.
-/

namespace LRSFreeLOB

/-! ## Section 1: Jump events and positive/negative parts -/

inductive JumpEvent where
  | arrival (j : Int)
  | removal
  deriving Repr, DecidableEq

def posPartInt (j : Int) : Int :=
  if 0 < j then j else 0

def negPartInt (j : Int) : Int :=
  if j < 0 then -j else 0

theorem posPartInt_nonneg (j : Int) : 0 ≤ posPartInt j := by
  unfold posPartInt
  split <;> omega

theorem negPartInt_nonneg (j : Int) : 0 ≤ negPartInt j := by
  unfold negPartInt
  split <;> omega

theorem jump_decomp (j : Int) : j = posPartInt j - negPartInt j := by
  unfold posPartInt negPartInt
  split <;> split <;> omega

theorem negPartInt_le_of_ge {j jStar : Int} (hj : -jStar ≤ j) (hjStar : 0 ≤ jStar) :
    negPartInt j ≤ jStar := by
  unfold negPartInt
  split <;> omega

/-! ## Section 2: List helpers for the rightmost order -/

def listMax (d : Int) : List Int → Int
  | [] => d
  | [x] => x
  | x :: xs => max x (listMax d xs)

theorem le_listMax_of_mem (d : Int) {xs : List Int} {y : Int} (h : y ∈ xs) :
    y ≤ listMax d xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [listMax]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    | cons z zs =>
      simp only [listMax]
      simp only [List.mem_cons] at h
      cases h with
      | inl hy => omega
      | inr hrest =>
        have := ih (by simpa [List.mem_cons] using hrest)
        omega

theorem listMax_mem_of_ne_nil (d : Int) {xs : List Int} (hne : xs ≠ []) :
    listMax d xs ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil => simp [listMax]
    | cons z zs =>
      have hne' : z :: zs ≠ [] := List.cons_ne_nil z zs
      have hmem := ih hne'
      simp only [listMax]
      by_cases hcmp : x ≤ listMax d (z :: zs)
      · have heq : max x (listMax d (z :: zs)) = listMax d (z :: zs) := by omega
        rw [heq]
        exact List.mem_cons_of_mem x hmem
      · have heq : max x (listMax d (z :: zs)) = x := by omega
        rw [heq]
        exact List.mem_cons_self

def removeFirst (x : Int) : List Int → List Int
  | [] => []
  | y :: ys => if y == x then ys else y :: removeFirst x ys

theorem mem_removeFirst_subset {x y : Int} {xs : List Int}
    (h : y ∈ removeFirst x xs) : y ∈ xs := by
  induction xs with
  | nil => simp [removeFirst] at h
  | cons z zs ih =>
    simp only [removeFirst] at h
    by_cases heq : (z == x) = true
    · simp [heq] at h
      exact List.mem_cons_of_mem z h
    · simp [heq] at h
      cases h with
      | inl hy => exact hy ▸ List.mem_cons_self
      | inr hrest => exact List.mem_cons_of_mem z (ih hrest)

theorem length_removeFirst_of_mem {x : Int} {xs : List Int} (h : x ∈ xs) :
    (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    simp only [removeFirst]
    by_cases heq : (z == x) = true
    · simp [heq]
    · simp [heq]
      have hz_ne : z ≠ x := by
        intro hzx
        have : (z == x) = true := by simp [hzx]
        exact heq this
      simp only [List.mem_cons] at h
      cases h with
      | inl hxz => exact absurd hxz.symm hz_ne
      | inr hrest =>
        have := ih (by simpa [List.mem_cons] using hrest)
        omega

/-! ## Section 3: Order book state and empty-book conventions -/

structure BookState where
  orders : List Int
  pi : Int
  pLast : Int
  pastInf : Int
  aArr : Nat
  aRem : Nat
  rEmpty : Int
  rNonempty : Int
  absorbed : Int
  maxNegEmpty : Int
  deriving Repr, DecidableEq

def initBook : BookState :=
  { orders := []
    pi := 0
    pLast := 0
    pastInf := 0
    aArr := 0
    aRem := 0
    rEmpty := 0
    rNonempty := 0
    absorbed := 0
    maxNegEmpty := 0 }

abbrev EmptyConv := BookState → Int

/-- Convention 1: reference price pinned at past infimum. -/
def pinnedInf : EmptyConv := fun s => s.pastInf

/-- Convention 1b: drop 1 tick below past infimum on empty book. -/
def drop1Inf : EmptyConv := fun s => s.pastInf - 1

/-- Convention 2: stay at the last price before the book became empty. -/
def lastPrice : EmptyConv := fun s => s.pLast

/-- Convention 3: reset to the origin `0` whenever the book is empty. -/
def reset0 : EmptyConv := fun _ => 0

/-- Convention 4: drop 1 tick below the last price when the book is empty. -/
def drop1Last : EmptyConv := fun s => s.pLast - 1

/-- Convention 6: bounce 1 tick above the past infimum when the book is empty. -/
def bounce1Inf : EmptyConv := fun s => s.pastInf + 1

def step (conv : EmptyConv) (s : BookState) (e : JumpEvent) : BookState :=
  match e with
  | .arrival j =>
    match s.orders with
    | [] =>
      let refPi := conv s
      let newPos := refPi + j
      let newInf := min s.pastInf newPos
      let drop := s.pastInf - newInf
      let nj := negPartInt j
      { orders := [newPos]
        pi := newPos
        pLast := newPos
        pastInf := newInf
        aArr := s.aArr + 1
        aRem := s.aRem
        rEmpty := s.rEmpty + nj
        rNonempty := s.rNonempty
        absorbed := s.absorbed + (nj - drop)
        maxNegEmpty := max s.maxNegEmpty nj }
    | o :: os =>
      let newPos := s.pi + j
      let newPi := max s.pi newPos
      { orders := newPos :: o :: os
        pi := newPi
        pLast := newPi
        pastInf := s.pastInf
        aArr := s.aArr
        aRem := s.aRem
        rEmpty := s.rEmpty
        rNonempty := s.rNonempty
        absorbed := s.absorbed
        maxNegEmpty := s.maxNegEmpty }
  | .removal =>
    match s.orders with
    | [] =>
      { s with aRem := s.aRem + 1 }
    | o :: os =>
      let orders' := removeFirst s.pi (o :: os)
      match orders' with
      | [] =>
        let s' := { s with orders := [], pLast := s.pi }
        let pi' := conv s'
        let newInf := min s.pastInf pi'
        { orders := []
          pi := pi'
          pLast := s.pi
          pastInf := newInf
          aArr := s.aArr
          aRem := s.aRem
          rEmpty := s.rEmpty
          rNonempty := s.rNonempty
          absorbed := s.absorbed
          maxNegEmpty := s.maxNegEmpty }
      | o' :: os' =>
        let newPi := listMax s.pi (o' :: os')
        let newInf := min s.pastInf newPi
        let drop := s.pastInf - newInf
        { orders := o' :: os'
          pi := newPi
          pLast := newPi
          pastInf := newInf
          aArr := s.aArr
          aRem := s.aRem
          rEmpty := s.rEmpty
          rNonempty := s.rNonempty + drop
          absorbed := s.absorbed
          maxNegEmpty := s.maxNegEmpty }

def run (conv : EmptyConv) (s : BookState) (trace : List JumpEvent) : BookState :=
  trace.foldl (step conv) s

theorem run_append (conv : EmptyConv) (s : BookState) (t1 t2 : List JumpEvent) :
    run conv s (t1 ++ t2) = run conv (run conv s t1) t2 := by
  simp [run, List.foldl_append]

/-! ## Section 4: Lower-Side Conventions (`conv s ≤ s.pastInf`) -/

structure ValidBook (jStar : Int) (s : BookState) : Prop where
  pastInf_le_zero : s.pastInf ≤ 0
  pastInf_le_pi : s.pastInf ≤ s.pi
  orders_le_pi : ∀ y ∈ s.orders, y ≤ s.pi
  pi_mem_if_nonempty : s.orders ≠ [] → s.pi ∈ s.orders
  support_ge : ∀ y ∈ s.orders, s.pastInf - jStar ≤ y
  rEmpty_le_neg_pastInf : s.rEmpty ≤ -s.pastInf

theorem validBook_init {jStar : Int} : ValidBook jStar initBook where
  pastInf_le_zero := by decide
  pastInf_le_pi := by decide
  orders_le_pi := by intro y hy; cases hy
  pi_mem_if_nonempty := by intro hne; exact absurd rfl hne
  support_ge := by intro y hy; cases hy
  rEmpty_le_neg_pastInf := by decide

/-- Core inductive step for ANY convention with `∀ s, conv s ≤ s.pastInf`. -/
theorem step_preserves_valid
    (conv : EmptyConv)
    (hconv : ∀ s, conv s ≤ s.pastInf)
    {jStar : Int}
    (hjStar : 0 ≤ jStar)
    {s : BookState}
    (hv : ValidBook jStar s)
    (e : JumpEvent)
    (hjump : ∀ j, e = JumpEvent.arrival j → -jStar ≤ j) :
    ValidBook jStar (step conv s e) := by
  cases e with
  | arrival j =>
    have hj : -jStar ≤ j := hjump j rfl
    cases hord : s.orders with
    | nil =>
      simp only [step, hord]
      have href : conv s ≤ s.pastInf := hconv s
      have hdrop : s.rEmpty + negPartInt j ≤ -(min s.pastInf (conv s + j)) := by
        have hprev := hv.rEmpty_le_neg_pastInf
        unfold negPartInt
        split <;> omega
      refine
        { pastInf_le_zero := by dsimp; have := hv.pastInf_le_zero; omega
          pastInf_le_pi := by dsimp; omega
          orders_le_pi := by
            intro y hy
            dsimp at hy ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            omega
          pi_mem_if_nonempty := by
            intro _
            exact List.mem_cons_self
          support_ge := by
            intro y hy
            dsimp at hy ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            omega
          rEmpty_le_neg_pastInf := by dsimp; exact hdrop }
    | cons o os =>
      simp only [step, hord]
      refine
        { pastInf_le_zero := hv.pastInf_le_zero
          pastInf_le_pi := by dsimp; have := hv.pastInf_le_pi; omega
          orders_le_pi := by
            intro y hy
            dsimp at hy ⊢
            simp only [List.mem_cons] at hy
            cases hy with
            | inl hnew => omega
            | inr hold =>
              have hmem : y ∈ s.orders := by rw [hord]; exact List.mem_cons.mpr hold
              have := hv.orders_le_pi y hmem
              omega
          pi_mem_if_nonempty := by
            intro _
            dsimp
            by_cases hcmp : s.pi ≤ s.pi + j
            · have heq : max s.pi (s.pi + j) = s.pi + j := by omega
              rw [heq]
              exact List.mem_cons_self
            · have heq : max s.pi (s.pi + j) = s.pi := by omega
              rw [heq]
              have hne : s.orders ≠ [] := by rw [hord]; exact List.cons_ne_nil o os
              have hmem := hv.pi_mem_if_nonempty hne
              rw [hord] at hmem
              exact List.mem_cons_of_mem (s.pi + j) hmem
          support_ge := by
            intro y hy
            dsimp at hy ⊢
            simp only [List.mem_cons] at hy
            cases hy with
            | inl hnew =>
              have := hv.pastInf_le_pi
              omega
            | inr hold =>
              have hmem : y ∈ s.orders := by rw [hord]; exact List.mem_cons.mpr hold
              exact hv.support_ge y hmem
          rEmpty_le_neg_pastInf := hv.rEmpty_le_neg_pastInf }
  | removal =>
    cases hord : s.orders with
    | nil =>
      simp only [step, hord]
      refine
        { pastInf_le_zero := hv.pastInf_le_zero
          pastInf_le_pi := hv.pastInf_le_pi
          orders_le_pi := by intro y hy; cases hy
          pi_mem_if_nonempty := by intro hne; exact absurd rfl hne
          support_ge := by intro y hy; cases hy
          rEmpty_le_neg_pastInf := hv.rEmpty_le_neg_pastInf }
    | cons o os =>
      simp only [step, hord]
      cases hrem : removeFirst s.pi (o :: os) with
      | nil =>
        simp only
        have href : conv { s with orders := [], pLast := s.pi } ≤ s.pastInf := by
          have h := hconv { s with orders := [], pLast := s.pi }
          simpa using h
        refine
          { pastInf_le_zero := by dsimp; have := hv.pastInf_le_zero; omega
            pastInf_le_pi := by dsimp; omega
            orders_le_pi := by intro y hy; cases hy
            pi_mem_if_nonempty := by intro hne; exact absurd rfl hne
            support_ge := by intro y hy; cases hy
            rEmpty_le_neg_pastInf := by
              dsimp
              have := hv.rEmpty_le_neg_pastInf
              omega }
      | cons o' os' =>
        simp only
        refine
          { pastInf_le_zero := by dsimp; have := hv.pastInf_le_zero; omega
            pastInf_le_pi := by dsimp; omega
            orders_le_pi := by
              intro y hy
              exact le_listMax_of_mem s.pi hy
            pi_mem_if_nonempty := by
              intro _
              exact listMax_mem_of_ne_nil s.pi (List.cons_ne_nil o' os')
            support_ge := by
              intro y hy
              dsimp at hy ⊢
              have hsub : y ∈ removeFirst s.pi (o :: os) := by rw [hrem]; exact hy
              have hmem : y ∈ s.orders := by rw [hord]; exact mem_removeFirst_subset hsub
              have := hv.support_ge y hmem
              omega
            rEmpty_le_neg_pastInf := by
              dsimp
              have := hv.rEmpty_le_neg_pastInf
              omega }

def allJumpsBounded (jStar : Int) (trace : List JumpEvent) : Prop :=
  ∀ e ∈ trace, ∀ j, e = JumpEvent.arrival j → -jStar ≤ j

theorem run_preserves_valid
    (conv : EmptyConv)
    (hconv : ∀ s, conv s ≤ s.pastInf)
    {jStar : Int}
    (hjStar : 0 ≤ jStar)
    {s : BookState}
    (hv : ValidBook jStar s)
    {trace : List JumpEvent}
    (htrace : allJumpsBounded jStar trace) :
    ValidBook jStar (run conv s trace) := by
  induction trace generalizing s with
  | nil => exact hv
  | cons e rest ih =>
    have he : ∀ j, e = JumpEvent.arrival j → -jStar ≤ j :=
      htrace e List.mem_cons_self
    have hrest : allJumpsBounded jStar rest := fun e' he' =>
      htrace e' (List.mem_cons_of_mem e he')
    exact ih (step_preserves_valid conv hconv hjStar hv e he) hrest

theorem run_support_bound
    (conv : EmptyConv)
    (hconv : ∀ s, conv s ≤ s.pastInf)
    {jStar : Int}
    (hjStar : 0 ≤ jStar)
    {trace : List JumpEvent}
    (htrace : allJumpsBounded jStar trace) :
    ∀ y ∈ (run conv initBook trace).orders,
      (run conv initBook trace).pastInf - jStar ≤ y :=
  (run_preserves_valid conv hconv hjStar validBook_init htrace).support_ge

theorem run_empty_lower_bound
    (conv : EmptyConv)
    (hconv : ∀ s, conv s ≤ s.pastInf)
    {jStar : Int}
    (hjStar : 0 ≤ jStar)
    {trace : List JumpEvent}
    (htrace : allJumpsBounded jStar trace) :
    (run conv initBook trace).rEmpty ≤ -(run conv initBook trace).pastInf :=
  (run_preserves_valid conv hconv hjStar validBook_init htrace).rEmpty_le_neg_pastInf

theorem pinnedInf_le_pastInf : ∀ s, pinnedInf s ≤ s.pastInf := by
  intro s; simp [pinnedInf]

theorem drop1Inf_le_pastInf : ∀ s, drop1Inf s ≤ s.pastInf := by
  intro s; simp [drop1Inf]; omega

/-! ## Section 4B: General Structural Bounds for Upper-Side Conventions
    Covers `pinnedInf`, `lastPrice` (Conv 2), `reset0` (Conv 3), and
    `bounce1Inf` (Conv 6) in one unified algebraic invariant! -/

structure UpperValid (s : BookState) : Prop where
  pastInf_le_zero : s.pastInf ≤ 0
  pastInf_le_pi : s.pastInf ≤ s.pi
  pastInf_le_pLast : s.pastInf ≤ s.pLast
  orders_le_pi : ∀ y ∈ s.orders, y ≤ s.pi
  pi_mem_if_nonempty : s.orders ≠ [] → s.pi ∈ s.orders
  rNonempty_nonneg : 0 ≤ s.rNonempty
  absorbed_nonneg : 0 ≤ s.absorbed
  maxNegEmpty_nonneg : 0 ≤ s.maxNegEmpty
  neg_pastInf_decomp : -s.pastInf + s.absorbed = s.rEmpty + s.rNonempty

theorem upperValid_init : UpperValid initBook where
  pastInf_le_zero := by decide
  pastInf_le_pi := by decide
  pastInf_le_pLast := by decide
  orders_le_pi := by intro y hy; cases hy
  pi_mem_if_nonempty := by intro hne; exact absurd rfl hne
  rNonempty_nonneg := by decide
  absorbed_nonneg := by decide
  maxNegEmpty_nonneg := by decide
  neg_pastInf_decomp := by decide

theorem step_preserves_upperValid
    (conv : EmptyConv)
    (hconv : ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ conv s)
    {s : BookState}
    (hu : UpperValid s)
    (e : JumpEvent) :
    UpperValid (step conv s e) := by
  cases e with
  | arrival j =>
    cases hord : s.orders with
    | nil =>
      simp only [step, hord]
      have href : s.pastInf ≤ conv s := hconv s hu.pastInf_le_zero hu.pastInf_le_pLast
      have habs_step : 0 ≤ negPartInt j - (s.pastInf - min s.pastInf (conv s + j)) := by
        unfold negPartInt
        split <;> omega
      have hdecomp := hu.neg_pastInf_decomp
      have habs_prev := hu.absorbed_nonneg
      have hmax_prev := hu.maxNegEmpty_nonneg
      have hnj := negPartInt_nonneg j
      refine
        { pastInf_le_zero := by dsimp; have := hu.pastInf_le_zero; omega
          pastInf_le_pi := by dsimp; omega
          pastInf_le_pLast := by dsimp; omega
          orders_le_pi := by
            intro y hy
            dsimp at hy ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            omega
          pi_mem_if_nonempty := fun _ => List.mem_cons_self
          rNonempty_nonneg := hu.rNonempty_nonneg
          absorbed_nonneg := by dsimp; omega
          maxNegEmpty_nonneg := by dsimp; omega
          neg_pastInf_decomp := by dsimp; omega }
    | cons o os =>
      simp only [step, hord]
      have hpi := hu.pastInf_le_pi
      refine
        { pastInf_le_zero := hu.pastInf_le_zero
          pastInf_le_pi := by dsimp; omega
          pastInf_le_pLast := by dsimp; omega
          orders_le_pi := by
            intro y hy
            dsimp at hy ⊢
            simp only [List.mem_cons] at hy
            cases hy with
            | inl hnew => omega
            | inr hold =>
              have hmem : y ∈ s.orders := by rw [hord]; exact List.mem_cons.mpr hold
              have := hu.orders_le_pi y hmem
              omega
          pi_mem_if_nonempty := by
            intro _
            dsimp
            by_cases hcmp : s.pi ≤ s.pi + j
            · have heq : max s.pi (s.pi + j) = s.pi + j := by omega
              rw [heq]; exact List.mem_cons_self
            · have heq : max s.pi (s.pi + j) = s.pi := by omega
              rw [heq]
              have hne : s.orders ≠ [] := by rw [hord]; exact List.cons_ne_nil o os
              have hmem := hu.pi_mem_if_nonempty hne
              rw [hord] at hmem
              exact List.mem_cons_of_mem (s.pi + j) hmem
          rNonempty_nonneg := hu.rNonempty_nonneg
          absorbed_nonneg := hu.absorbed_nonneg
          maxNegEmpty_nonneg := hu.maxNegEmpty_nonneg
          neg_pastInf_decomp := hu.neg_pastInf_decomp }
  | removal =>
    cases hord : s.orders with
    | nil =>
      simp only [step, hord]
      exact
        { pastInf_le_zero := hu.pastInf_le_zero
          pastInf_le_pi := hu.pastInf_le_pi
          pastInf_le_pLast := hu.pastInf_le_pLast
          orders_le_pi := by intro y hy; cases hy
          pi_mem_if_nonempty := fun hne => absurd rfl hne
          rNonempty_nonneg := hu.rNonempty_nonneg
          absorbed_nonneg := hu.absorbed_nonneg
          maxNegEmpty_nonneg := hu.maxNegEmpty_nonneg
          neg_pastInf_decomp := hu.neg_pastInf_decomp }
    | cons o os =>
      simp only [step, hord]
      cases hrem : removeFirst s.pi (o :: os) with
      | nil =>
        simp only
        have href : s.pastInf ≤ conv { s with orders := [], pLast := s.pi } :=
          hconv { s with orders := [], pLast := s.pi } hu.pastInf_le_zero hu.pastInf_le_pi
        have hmin_eq : min s.pastInf (conv { s with orders := [], pLast := s.pi }) = s.pastInf := by
          omega
        refine
          { pastInf_le_zero := by dsimp; rw [hmin_eq]; exact hu.pastInf_le_zero
            pastInf_le_pi := by dsimp; rw [hmin_eq]; exact href
            pastInf_le_pLast := by dsimp; rw [hmin_eq]; exact hu.pastInf_le_pi
            orders_le_pi := by intro y hy; cases hy
            pi_mem_if_nonempty := fun hne => absurd rfl hne
            rNonempty_nonneg := hu.rNonempty_nonneg
            absorbed_nonneg := hu.absorbed_nonneg
            maxNegEmpty_nonneg := hu.maxNegEmpty_nonneg
            neg_pastInf_decomp := by dsimp; rw [hmin_eq]; exact hu.neg_pastInf_decomp }
      | cons o' os' =>
        simp only
        have hdecomp := hu.neg_pastInf_decomp
        have hne_nn := hu.rNonempty_nonneg
        refine
          { pastInf_le_zero := by dsimp; have := hu.pastInf_le_zero; omega
            pastInf_le_pi := by dsimp; omega
            pastInf_le_pLast := by dsimp; omega
            orders_le_pi := fun y hy => le_listMax_of_mem s.pi hy
            pi_mem_if_nonempty := fun _ => listMax_mem_of_ne_nil s.pi (List.cons_ne_nil o' os')
            rNonempty_nonneg := by dsimp; omega
            absorbed_nonneg := hu.absorbed_nonneg
            maxNegEmpty_nonneg := hu.maxNegEmpty_nonneg
            neg_pastInf_decomp := by dsimp; omega }

theorem run_preserves_upperValid
    (conv : EmptyConv)
    (hconv : ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ conv s)
    {s : BookState}
    (hu : UpperValid s)
    (trace : List JumpEvent) :
    UpperValid (run conv s trace) := by
  induction trace generalizing s with
  | nil => exact hu
  | cons e rest ih => exact ih (step_preserves_upperValid conv hconv hu e)

theorem pinnedInf_ge_pastInf :
    ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ pinnedInf s := by
  intro s _ _; simp [pinnedInf]

theorem lastPrice_ge_pastInf :
    ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ lastPrice s := by
  intro s _ h; exact h

theorem reset0_ge_pastInf :
    ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ reset0 s := by
  intro s h _; exact h

theorem bounce1Inf_ge_pastInf :
    ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ bounce1Inf s := by
  intro s _ _; simp [bounce1Inf]; omega

/-- Universal upper bound on `rEmpty` for EVERY convention and any trace
    with jumps bounded below by `-jStar` (`0 ≤ jStar`). -/
theorem universal_rEmpty_upper_bound
    (conv : EmptyConv)
    {jStar : Int}
    (hjStar : 0 ≤ jStar)
    (trace : List JumpEvent)
    (htrace : allJumpsBounded jStar trace) :
    (run conv initBook trace).rEmpty ≤ jStar * ((run conv initBook trace).aArr : Int) := by
  have hgen : ∀ (s : BookState) (tr : List JumpEvent),
      allJumpsBounded jStar tr →
      s.rEmpty ≤ jStar * (s.aArr : Int) →
      (run conv s tr).rEmpty ≤ jStar * ((run conv s tr).aArr : Int) := by
    intro s tr
    induction tr generalizing s with
    | nil => intro _ h; exact h
    | cons e rest ih =>
      intro htr hs
      have he := htr e List.mem_cons_self
      have hrest : allJumpsBounded jStar rest := fun e' he' =>
        htr e' (List.mem_cons_of_mem e he')
      apply ih _ hrest
      cases e with
      | arrival j =>
        have hj : -jStar ≤ j := he j rfl
        have hnj : negPartInt j ≤ jStar := negPartInt_le_of_ge hj hjStar
        cases hord : s.orders with
        | nil =>
          simp only [step, hord]
          have hmul : jStar * ((s.aArr + 1 : Nat) : Int) = jStar * (s.aArr : Int) + jStar := by
            rw [Int.natCast_add, Int.mul_add]
            omega
          omega
        | cons o os =>
          simp only [step, hord]
          exact hs
      | removal =>
        cases hord : s.orders with
        | nil => simp only [step, hord]; exact hs
        | cons o os =>
          simp only [step, hord]
          cases hrem : removeFirst s.pi (o :: os) with
          | nil => exact hs
          | cons o' os' => exact hs
  exact hgen initBook trace htrace (by simp [initBook])

/-- Exact structural accounting identity and upper bound for EVERY upper-side
    convention (`pinnedInf`, `lastPrice`, `reset0`, `bounce1Inf`). -/
theorem upper_structural_bounds
    (conv : EmptyConv)
    (hconv : ∀ s, s.pastInf ≤ 0 → s.pastInf ≤ s.pLast → s.pastInf ≤ conv s)
    (trace : List JumpEvent) :
    let s := run conv initBook trace;
    -s.pastInf + s.absorbed = s.rEmpty + s.rNonempty ∧
    -s.pastInf ≤ s.rEmpty + s.rNonempty ∧
    0 ≤ s.absorbed ∧
    0 ≤ s.rNonempty ∧
    s.pastInf ≤ s.pLast := by
  have hu := run_preserves_upperValid conv hconv upperValid_init trace
  refine ⟨hu.neg_pastInf_decomp, ?_, hu.absorbed_nonneg, hu.rNonempty_nonneg, hu.pastInf_le_pLast⟩
  have := hu.neg_pastInf_decomp
  have := hu.absorbed_nonneg
  omega

/-- Exact lower bound `rNonempty ≤ -pastInf` for EVERY convention (since
    `pastInf` drops by `ΔrNonempty` on non-empty removals and never increases). -/
theorem rNonempty_le_neg_pastInf_all (conv : EmptyConv) (trace : List JumpEvent) :
    (run conv initBook trace).rNonempty ≤ -(run conv initBook trace).pastInf := by
  have hgen : ∀ (s : BookState) (tr : List JumpEvent),
      s.rNonempty ≤ -s.pastInf →
      (run conv s tr).rNonempty ≤ -(run conv s tr).pastInf := by
    intro s tr
    induction tr generalizing s with
    | nil => intro h; exact h
    | cons e rest ih =>
      intro hs
      apply ih
      cases e with
      | arrival j =>
        cases hord : s.orders with
        | nil => simp only [step, hord]; omega
        | cons o os => simp only [step, hord]; exact hs
      | removal =>
        cases hord : s.orders with
        | nil => simp only [step, hord]; exact hs
        | cons o os =>
          simp only [step, hord]
          cases hrem : removeFirst s.pi (o :: os) with
          | nil => dsimp; omega
          | cons o' os' => dsimp; omega
  exact hgen initBook trace (by decide)

/-- EXACT identity for `pinnedInf` (Convention 1):
    `absorbed = 0` and `-pastInf = rEmpty + rNonempty` on EVERY trace! -/
theorem pinnedInf_exact_identity (trace : List JumpEvent) :
    let s := run pinnedInf initBook trace
    s.absorbed = 0 ∧ -s.pastInf = s.rEmpty + s.rNonempty := by
  have hgen : ∀ (s : BookState) (tr : List JumpEvent),
      s.absorbed = 0 →
      -s.pastInf = s.rEmpty + s.rNonempty →
      (run pinnedInf s tr).absorbed = 0 ∧
      -(run pinnedInf s tr).pastInf = (run pinnedInf s tr).rEmpty + (run pinnedInf s tr).rNonempty := by
    intro s tr
    induction tr generalizing s with
    | nil => intro h1 h2; exact ⟨h1, h2⟩
    | cons e rest ih =>
      intro h1 h2
      apply ih
      · cases e with
        | arrival j =>
          cases hord : s.orders with
          | nil =>
            simp only [step, pinnedInf, hord]
            unfold negPartInt
            split <;> omega
          | cons o os =>
            simp only [step, hord]; exact h1
        | removal =>
          cases hord : s.orders with
          | nil => simp only [step, hord]; exact h1
          | cons o os =>
            simp only [step, hord]
            cases hrem : removeFirst s.pi (o :: os) with
            | nil => exact h1
            | cons o' os' => exact h1
      · cases e with
        | arrival j =>
          cases hord : s.orders with
          | nil =>
            simp only [step, pinnedInf, hord]
            unfold negPartInt
            split <;> omega
          | cons o os =>
            simp only [step, hord]; exact h2
        | removal =>
          cases hord : s.orders with
          | nil => simp only [step, hord]; exact h2
          | cons o os =>
            simp only [step, pinnedInf, hord]
            cases hrem : removeFirst s.pi (o :: os) with
            | nil => dsimp; omega
            | cons o' os' => dsimp; omega
  exact hgen initBook trace rfl (by decide)

/-- EXACT structural bounds for `lastPrice` (Convention 2):
    two-sided bracket `rNonempty ≤ -pastInf ≤ rEmpty + rNonempty`, exact
    overshoot-absorption identity, and `pastInf ≤ pLast`. -/
theorem lastPrice_structural_bounds (trace : List JumpEvent) :
    let s := run lastPrice initBook trace
    s.rNonempty ≤ -s.pastInf ∧
    -s.pastInf ≤ s.rEmpty + s.rNonempty ∧
    -s.pastInf + s.absorbed = s.rEmpty + s.rNonempty ∧
    0 ≤ s.absorbed ∧
    s.pastInf ≤ s.pLast := by
  have h1 := rNonempty_le_neg_pastInf_all lastPrice trace
  have h2 := upper_structural_bounds lastPrice lastPrice_ge_pastInf trace
  exact ⟨h1, h2.2.1, h2.1, h2.2.2.1, h2.2.2.2.2⟩

/-- EXACT structural lower bound `maxNegEmpty ≤ -pastInf` for `reset0` (Conv 3):
    every negative empty-book jump `j < 0` lands directly at `j`, so `-pastInf`
    dominates the largest negative jump taken from an empty book. -/
theorem reset0_maxNegEmpty_le_neg_pastInf (trace : List JumpEvent) :
    (run reset0 initBook trace).maxNegEmpty ≤ -(run reset0 initBook trace).pastInf := by
  have hgen : ∀ (s : BookState) (tr : List JumpEvent),
      s.pastInf ≤ 0 →
      s.maxNegEmpty ≤ -s.pastInf →
      (run reset0 s tr).maxNegEmpty ≤ -(run reset0 s tr).pastInf := by
    intro s tr
    induction tr generalizing s with
    | nil => intro _ h; exact h
    | cons e rest ih =>
      intro hle hmax
      apply ih
      · cases e with
        | arrival j =>
          cases hord : s.orders with
          | nil => simp only [step, reset0, hord]; omega
          | cons o os => simp only [step, hord]; exact hle
        | removal =>
          cases hord : s.orders with
          | nil => simp only [step, hord]; exact hle
          | cons o os =>
            simp only [step, reset0, hord]
            cases hrem : removeFirst s.pi (o :: os) with
            | nil => dsimp; omega
            | cons o' os' => dsimp; omega
      · cases e with
        | arrival j =>
          cases hord : s.orders with
          | nil =>
            simp only [step, reset0, hord]
            unfold negPartInt
            split <;> omega
          | cons o os => simp only [step, hord]; exact hmax
        | removal =>
          cases hord : s.orders with
          | nil => simp only [step, hord]; exact hmax
          | cons o os =>
            simp only [step, reset0, hord]
            cases hrem : removeFirst s.pi (o :: os) with
            | nil => dsimp; omega
            | cons o' os' => dsimp; omega
  exact hgen initBook trace (by decide) (by decide)

/-- Combined EXACT structural bounds for `reset0` (Convention 3). -/
theorem reset0_structural_bounds
    {jStar : Int}
    (hjStar : 0 ≤ jStar)
    (trace : List JumpEvent)
    (htrace : allJumpsBounded jStar trace) :
    let s := run reset0 initBook trace
    s.maxNegEmpty ≤ -s.pastInf ∧
    s.rNonempty ≤ -s.pastInf ∧
    -s.pastInf ≤ s.rEmpty + s.rNonempty ∧
    -s.pastInf + s.absorbed = s.rEmpty + s.rNonempty ∧
    s.rEmpty ≤ jStar * (s.aArr : Int) := by
  have hmax := reset0_maxNegEmpty_le_neg_pastInf trace
  have hrne := rNonempty_le_neg_pastInf_all reset0 trace
  have hup := upper_structural_bounds reset0 reset0_ge_pastInf trace
  have hrub := universal_rEmpty_upper_bound reset0 hjStar trace htrace
  exact ⟨hmax, hrne, hup.2.1, hup.1, hrub⟩

/-! ## Section 4C: Parametric Unbounded Gap Families (Not Single Counterexamples) -/

def repeatTrace (block : List JumpEvent) : Nat → List JumpEvent
  | 0 => []
  | k + 1 => block ++ repeatTrace block k

/-- `reset0` unbounded gap family: repeating `[arrival (-jStar), removal]` `k`
    times yields `rEmpty = k * jStar`, `pastInf = -jStar`, `rNonempty = 0`,
    and `absorbed = (k - 1) * jStar` (for `k ≥ 1`). -/
theorem reset0_unbounded_gap_aux (jStar : Int) (hj : 0 ≤ jStar) (k : Nat)
    (s : BookState) (hord : s.orders = []) (hinf : s.pastInf = -jStar) :
    let t := run reset0 s (repeatTrace [JumpEvent.arrival (-jStar), JumpEvent.removal] k)
    t.orders = [] ∧
    t.pastInf = -jStar ∧
    t.rEmpty = s.rEmpty + (k : Int) * jStar ∧
    t.rNonempty = s.rNonempty ∧
    t.absorbed = s.absorbed + (k : Int) * jStar ∧
    t.aArr = s.aArr + k := by
  induction k generalizing s with
  | zero =>
    simp [repeatTrace, run, hord, hinf]
  | succ k ih =>
    simp only [repeatTrace, run_append]
    have hstep1 :
        run reset0 s [JumpEvent.arrival (-jStar), JumpEvent.removal] =
        { orders := []
          pi := 0
          pLast := -jStar
          pastInf := -jStar
          aArr := s.aArr + 1
          aRem := s.aRem
          rEmpty := s.rEmpty + jStar
          rNonempty := s.rNonempty
          absorbed := s.absorbed + jStar
          maxNegEmpty := max s.maxNegEmpty jStar } := by
      simp only [run, List.foldl_cons, List.foldl_nil, step, reset0, hord, hinf,
                 removeFirst, beq_self_eq_true, ↓reduceIte]
      have hnj : negPartInt (-jStar) = jStar := by
        unfold negPartInt; split <;> omega
      have hmin2 : min (-jStar) 0 = -jStar := by omega
      simp [hnj, hmin2]
    rw [hstep1]
    have hres := ih { orders := [], pi := 0, pLast := -jStar, pastInf := -jStar,
                      aArr := s.aArr + 1, aRem := s.aRem, rEmpty := s.rEmpty + jStar,
                      rNonempty := s.rNonempty, absorbed := s.absorbed + jStar,
                      maxNegEmpty := max s.maxNegEmpty jStar } rfl rfl
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hres
    dsimp only at h3 h4 h5 h6
    have hmul : ((k + 1 : Nat) : Int) * jStar = jStar + (k : Int) * jStar := by
      rw [Int.natCast_add, Int.add_mul]
      omega
    exact ⟨h1, h2, by omega, h4, by omega, by omega⟩

theorem reset0_unbounded_gap (jStar : Int) (hj : 0 ≤ jStar) (k : Nat) (hk : 1 ≤ k) :
    let t := run reset0 initBook (repeatTrace [JumpEvent.arrival (-jStar), JumpEvent.removal] k)
    t.rEmpty = (k : Int) * jStar ∧
    t.pastInf = -jStar ∧
    t.rNonempty = 0 ∧
    t.absorbed = ((k - 1 : Nat) : Int) * jStar ∧
    t.rEmpty - (-t.pastInf) = ((k - 1 : Nat) : Int) * jStar ∧
    t.aArr = k := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [repeatTrace, run_append]
    have hfirst :
        run reset0 initBook [JumpEvent.arrival (-jStar), JumpEvent.removal] =
        { orders := []
          pi := 0
          pLast := -jStar
          pastInf := -jStar
          aArr := 1
          aRem := 0
          rEmpty := jStar
          rNonempty := 0
          absorbed := 0
          maxNegEmpty := jStar } := by
      simp only [run, List.foldl_cons, List.foldl_nil, step, reset0, initBook,
                 removeFirst, beq_self_eq_true, ↓reduceIte]
      have hnj : negPartInt (-jStar) = jStar := by
        unfold negPartInt; split <;> omega
      have hmin0 : min 0 (-jStar) = -jStar := by omega
      have hmin2 : min (-jStar) 0 = -jStar := by omega
      have hmax0 : max 0 jStar = jStar := by omega
      simp [hnj, hmin0, hmin2, hmax0]
    rw [hfirst]
    have hrest := reset0_unbounded_gap_aux jStar hj k'
      { orders := [], pi := 0, pLast := -jStar, pastInf := -jStar,
        aArr := 1, aRem := 0, rEmpty := jStar, rNonempty := 0,
        absorbed := 0, maxNegEmpty := jStar } rfl rfl
    obtain ⟨_, h2, h3, h4, h5, h6⟩ := hrest
    dsimp only at h3 h4 h5 h6
    have hmul : ((k' + 1 : Nat) : Int) * jStar = jStar + (k' : Int) * jStar := by
      rw [Int.natCast_add, Int.add_mul]
      omega
    refine ⟨by omega, h2, h4, by simpa using h5, ?_, by omega⟩
    simp only [Nat.add_sub_cancel]
    omega

/-- `lastPrice` general unbounded gap family: repeating
    `[arrival jStar, removal, arrival (-jStar), removal]` `k` times yields
    `pastInf = 0`, `rEmpty = k * jStar`, `absorbed = k * jStar`! -/
theorem lastPrice_unbounded_gap_general (jStar : Int) (hj : 0 ≤ jStar) (k : Nat) :
    let block := [JumpEvent.arrival jStar, JumpEvent.removal,
                  JumpEvent.arrival (-jStar), JumpEvent.removal]
    let t := run lastPrice initBook (repeatTrace block k)
    t.orders = [] ∧
    t.pLast = 0 ∧
    t.pastInf = 0 ∧
    t.rEmpty = (k : Int) * jStar ∧
    t.rNonempty = 0 ∧
    t.absorbed = (k : Int) * jStar := by
  have hgen : ∀ (m : Nat) (s : BookState),
      s.orders = [] → s.pLast = 0 → s.pastInf = 0 →
      let block := [JumpEvent.arrival jStar, JumpEvent.removal,
                    JumpEvent.arrival (-jStar), JumpEvent.removal]
      let t := run lastPrice s (repeatTrace block m)
      t.orders = [] ∧
      t.pLast = 0 ∧
      t.pastInf = 0 ∧
      t.rEmpty = s.rEmpty + (m : Int) * jStar ∧
      t.rNonempty = s.rNonempty ∧
      t.absorbed = s.absorbed + (m : Int) * jStar := by
    intro m
    induction m with
    | zero =>
      intro s ho hp hi
      simp [repeatTrace, run, ho, hp, hi]
    | succ m ih =>
      intro s ho hp hi
      simp only [repeatTrace, run_append]
      have hblk :
          run lastPrice s [JumpEvent.arrival jStar, JumpEvent.removal,
                           JumpEvent.arrival (-jStar), JumpEvent.removal] =
          { orders := []
            pi := 0
            pLast := 0
            pastInf := 0
            aArr := s.aArr + 2
            aRem := s.aRem
            rEmpty := s.rEmpty + jStar
            rNonempty := s.rNonempty
            absorbed := s.absorbed + jStar
            maxNegEmpty := max s.maxNegEmpty jStar } := by
        simp only [run, List.foldl_cons, List.foldl_nil, step, lastPrice, ho, hp, hi,
                   removeFirst, beq_self_eq_true, ↓reduceIte]
        have hpos : negPartInt jStar = 0 := by
          unfold negPartInt; split <;> omega
        have hneg : negPartInt (-jStar) = jStar := by
          unfold negPartInt; split <;> omega
        have hzero : jStar + -jStar = 0 := by omega
        have hminj : min 0 jStar = 0 := by omega
        have hmax0 : max (max s.maxNegEmpty 0) jStar = max s.maxNegEmpty jStar := by omega
        simp [hpos, hneg, hzero, hminj, hmax0]
      rw [hblk]
      have hres := ih
        { orders := [], pi := 0, pLast := 0, pastInf := 0,
          aArr := s.aArr + 2, aRem := s.aRem, rEmpty := s.rEmpty + jStar,
          rNonempty := s.rNonempty, absorbed := s.absorbed + jStar,
          maxNegEmpty := max s.maxNegEmpty jStar } rfl rfl rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hres
      dsimp only at h4 h5 h6
      have hmul : ((m + 1 : Nat) : Int) * jStar = jStar + (m : Int) * jStar := by
        rw [Int.natCast_add, Int.add_mul]
        omega
      exact ⟨h1, h2, h3, by omega, h5, by omega⟩
  have h := hgen k initBook rfl rfl rfl
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, ?_⟩
  · simpa [initBook] using h.2.2.2.1
  · simpa [initBook] using h.2.2.2.2.2

/-- `lastPrice` unbounded gap family STRICTLY within two-point jumps `{1, -jStar}`
    (for every `jStar ≥ 1` and every `k : Nat`): repeating
    `[arrival 1, arrival 1, removal, removal, arrival (-jStar), removal]` `k` times
    produces `rEmpty = k * jStar`, `pastInf = k * (1 - jStar)`, `absorbed = k`,
    so `rEmpty - (-pastInf) = k` grows without bound! -/
theorem lastPrice_unbounded_gap_two_point (jStar : Int) (hj : 1 ≤ jStar) (k : Nat) :
    let block := [JumpEvent.arrival 1, JumpEvent.arrival 1,
                  JumpEvent.removal, JumpEvent.removal,
                  JumpEvent.arrival (-jStar), JumpEvent.removal]
    let t := run lastPrice initBook (repeatTrace block k)
    t.orders = [] ∧
    t.pLast = (k : Int) * (1 - jStar) ∧
    t.pastInf = (k : Int) * (1 - jStar) ∧
    t.rEmpty = (k : Int) * jStar ∧
    t.rNonempty = 0 ∧
    t.absorbed = (k : Int) ∧
    t.rEmpty - (-t.pastInf) = (k : Int) := by
  have hgen : ∀ (m : Nat) (s : BookState) (p : Int),
      s.orders = [] → s.pLast = p → s.pastInf = p →
      let block := [JumpEvent.arrival 1, JumpEvent.arrival 1,
                    JumpEvent.removal, JumpEvent.removal,
                    JumpEvent.arrival (-jStar), JumpEvent.removal]
      let t := run lastPrice s (repeatTrace block m)
      t.orders = [] ∧
      t.pLast = p + (m : Int) * (1 - jStar) ∧
      t.pastInf = p + (m : Int) * (1 - jStar) ∧
      t.rEmpty = s.rEmpty + (m : Int) * jStar ∧
      t.rNonempty = s.rNonempty ∧
      t.absorbed = s.absorbed + (m : Int) := by
    intro m
    induction m with
    | zero =>
      intro s p ho hp hi
      simp [repeatTrace, run, ho, hp, hi]
    | succ m ih =>
      intro s p ho hp hi
      simp only [repeatTrace, run_append]
      have hblk :
          run lastPrice s [JumpEvent.arrival 1, JumpEvent.arrival 1,
                           JumpEvent.removal, JumpEvent.removal,
                           JumpEvent.arrival (-jStar), JumpEvent.removal] =
          { orders := []
            pi := p + (1 - jStar)
            pLast := p + (1 - jStar)
            pastInf := p + (1 - jStar)
            aArr := s.aArr + 2
            aRem := s.aRem
            rEmpty := s.rEmpty + jStar
            rNonempty := s.rNonempty
            absorbed := s.absorbed + 1
            maxNegEmpty := max s.maxNegEmpty jStar } := by
        simp only [run, List.foldl_cons, List.foldl_nil, step, lastPrice, ho, hp, hi]
        have hpos : negPartInt 1 = 0 := by decide
        have hneg : negPartInt (-jStar) = jStar := by
          unfold negPartInt; split <;> omega
        have hmax1 : max (p + 1) (p + 1 + 1) = p + 1 + 1 := by omega
        have hmin1 : min p (p + 1) = p := by omega
        have hlmax1 : listMax (p + 1 + 1) [p + 1] = p + 1 := by simp [listMax]
        have hmin2 : min p (p + 1 + -jStar) = p + (1 - jStar) := by omega
        have hdrop1 : p - (p + (1 - jStar)) = jStar - 1 := by omega
        have hmax0 : max (max s.maxNegEmpty 0) jStar = max s.maxNegEmpty jStar := by omega
        simp only [hpos, hneg, hmax1, hmin1, hlmax1, hmin2,
                   hdrop1, hmax0, removeFirst, beq_self_eq_true, ↓reduceIte]
        have hpeq : p + 1 + -jStar = p + (1 - jStar) := by omega
        have hsub1 : s.absorbed + (jStar - (jStar - 1)) = s.absorbed + 1 := by omega
        have hmin_self : min (p + (1 - jStar)) (p + (1 - jStar)) = p + (1 - jStar) := by omega
        have hr0 : s.rEmpty + 0 = s.rEmpty := by omega
        simp [hpeq, hsub1, hmin_self, hr0]
      rw [hblk]
      have hres := ih
        { orders := [], pi := p + (1 - jStar), pLast := p + (1 - jStar),
          pastInf := p + (1 - jStar), aArr := s.aArr + 2, aRem := s.aRem,
          rEmpty := s.rEmpty + jStar, rNonempty := s.rNonempty,
          absorbed := s.absorbed + 1, maxNegEmpty := max s.maxNegEmpty jStar }
        (p + (1 - jStar)) rfl rfl rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hres
      dsimp only at h4 h5 h6
      have hmul1 : ((m + 1 : Nat) : Int) * (1 - jStar) = (1 - jStar) + (m : Int) * (1 - jStar) := by
        rw [Int.natCast_add, Int.add_mul]
        omega
      have hmul2 : ((m + 1 : Nat) : Int) * jStar = jStar + (m : Int) * jStar := by
        rw [Int.natCast_add, Int.add_mul]
        omega
      exact ⟨h1, by omega, by omega, by omega, h5, by omega⟩
  have h := hgen k initBook 0 rfl rfl rfl
  refine ⟨h.1, ?_, ?_, ?_, h.2.2.2.2.1, ?_, ?_⟩
  · simpa using h.2.1
  · simpa using h.2.2.1
  · simpa [initBook] using h.2.2.2.1
  · simpa [initBook] using h.2.2.2.2.2
  · have hi : (run lastPrice initBook (repeatTrace [JumpEvent.arrival 1, JumpEvent.arrival 1,
              JumpEvent.removal, JumpEvent.removal,
              JumpEvent.arrival (-jStar), JumpEvent.removal] k)).pastInf = (k : Int) * (1 - jStar) := by
      simpa using h.2.2.1
    have hr : (run lastPrice initBook (repeatTrace [JumpEvent.arrival 1, JumpEvent.arrival 1,
              JumpEvent.removal, JumpEvent.removal,
              JumpEvent.arrival (-jStar), JumpEvent.removal] k)).rEmpty = (k : Int) * jStar := by
      simpa [initBook] using h.2.2.2.1
    rw [hi, hr]
    have hmul : (k : Int) * (1 - jStar) = (k : Int) - (k : Int) * jStar := by
      rw [Int.mul_sub, Int.mul_one]
    omega

/-! ## Section 5: Total Mass Invariance & Discrete Skorokhod Identity -/

structure SkorokhodState where
  y : Int
  minY : Int
  m : Nat
  aRem : Nat
  deriving Repr, DecidableEq

def initSk : SkorokhodState :=
  { y := 0, minY := 0, m := 0, aRem := 0 }

def skStep (s : SkorokhodState) (e : JumpEvent) : SkorokhodState :=
  match e with
  | .arrival _ =>
    { y := s.y + 1
      minY := s.minY
      m := s.m + 1
      aRem := s.aRem }
  | .removal =>
    let y' := s.y - 1
    let minY' := min s.minY y'
    match s.m with
    | 0 =>
      { y := y'
        minY := minY'
        m := 0
        aRem := s.aRem + 1 }
    | m' + 1 =>
      { y := y'
        minY := minY'
        m := m'
        aRem := s.aRem }

def skRun (s : SkorokhodState) (trace : List JumpEvent) : SkorokhodState :=
  trace.foldl skStep s

structure SkInvariant (s : SkorokhodState) : Prop where
  minY_le_zero : s.minY ≤ 0
  m_eq : (s.m : Int) = s.y - s.minY
  aRem_eq : (s.aRem : Int) = -s.minY

theorem skInvariant_init : SkInvariant initSk where
  minY_le_zero := by decide
  m_eq := by decide
  aRem_eq := by decide

theorem skStep_preserves {s : SkorokhodState} (hs : SkInvariant s) (e : JumpEvent) :
    SkInvariant (skStep s e) := by
  cases e with
  | arrival _ =>
    simp only [skStep]
    refine
      { minY_le_zero := hs.minY_le_zero
        m_eq := by dsimp; have := hs.m_eq; omega
        aRem_eq := hs.aRem_eq }
  | removal =>
    cases hm : s.m with
    | zero =>
      simp only [skStep, hm]
      have hmy : s.y = s.minY := by have := hs.m_eq; omega
      refine
        { minY_le_zero := by dsimp; have := hs.minY_le_zero; omega
          m_eq := by dsimp; omega
          aRem_eq := by dsimp; have := hs.aRem_eq; omega }
    | succ m' =>
      simp only [skStep, hm]
      have hmy : s.minY < s.y := by have := hs.m_eq; omega
      refine
        { minY_le_zero := by dsimp; have := hs.minY_le_zero; omega
          m_eq := by dsimp; have := hs.m_eq; omega
          aRem_eq := by dsimp; have := hs.aRem_eq; omega }

theorem skRun_preserves {s : SkorokhodState} (hs : SkInvariant s) (trace : List JumpEvent) :
    SkInvariant (skRun s trace) := by
  induction trace generalizing s with
  | nil => exact hs
  | cons e rest ih => exact ih (skStep_preserves hs e)

theorem skorokhod_mass_identity (trace : List JumpEvent) :
    ((skRun initSk trace).m : Int) = (skRun initSk trace).y - (skRun initSk trace).minY :=
  (skRun_preserves skInvariant_init trace).m_eq

theorem skorokhod_regulator_identity (trace : List JumpEvent) :
    ((skRun initSk trace).aRem : Int) = -(skRun initSk trace).minY :=
  (skRun_preserves skInvariant_init trace).aRem_eq

structure BookSkCoupled (s : BookState) (sk : SkorokhodState) : Prop where
  len_eq : s.orders.length = sk.m
  aRem_eq : s.aRem = sk.aRem
  pi_mem_if_nonempty : s.orders ≠ [] → s.pi ∈ s.orders

theorem step_preserves_coupled
    (conv : EmptyConv)
    {s : BookState}
    {sk : SkorokhodState}
    (hc : BookSkCoupled s sk)
    (e : JumpEvent) :
    BookSkCoupled (step conv s e) (skStep sk e) := by
  cases e with
  | arrival j =>
    cases hord : s.orders with
    | nil =>
      have hm0 : sk.m = 0 := by
        have := hc.len_eq; simp [hord] at this; omega
      simp only [step, skStep, hord, hm0]
      exact
        { len_eq := by simp
          aRem_eq := hc.aRem_eq
          pi_mem_if_nonempty := fun _ => List.mem_cons_self }
    | cons o os =>
      simp only [step, skStep, hord]
      exact
        { len_eq := by
            have := hc.len_eq; simp [hord] at this; simp; omega
          aRem_eq := hc.aRem_eq
          pi_mem_if_nonempty := by
            intro _
            by_cases hcmp : s.pi ≤ s.pi + j
            · have heq : max s.pi (s.pi + j) = s.pi + j := by omega
              rw [heq]; exact List.mem_cons_self
            · have heq : max s.pi (s.pi + j) = s.pi := by omega
              rw [heq]
              have hne : s.orders ≠ [] := by rw [hord]; exact List.cons_ne_nil o os
              have hmem := hc.pi_mem_if_nonempty hne
              rw [hord] at hmem
              exact List.mem_cons_of_mem (s.pi + j) hmem }
  | removal =>
    cases hord : s.orders with
    | nil =>
      have hm0 : sk.m = 0 := by
        have := hc.len_eq; simp [hord] at this; omega
      simp only [step, skStep, hord, hm0]
      exact
        { len_eq := by simp
          aRem_eq := by dsimp; have := hc.aRem_eq; omega
          pi_mem_if_nonempty := fun hne => absurd rfl hne }
    | cons o os =>
      have hne : s.orders ≠ [] := by rw [hord]; exact List.cons_ne_nil o os
      have hmem : s.pi ∈ o :: os := by rw [← hord]; exact hc.pi_mem_if_nonempty hne
      have hlen_rem : (removeFirst s.pi (o :: os)).length + 1 = (o :: os).length :=
        length_removeFirst_of_mem hmem
      have hm_eq : sk.m = (o :: os).length := by
        have := hc.len_eq; rw [hord] at this; exact this.symm
      cases hrem : removeFirst s.pi (o :: os) with
      | nil =>
        have hm1 : sk.m = 1 := by
          rw [hrem] at hlen_rem; rw [hm_eq]
          simp only [List.length_nil, List.length_cons] at hlen_rem ⊢; omega
        simp only [step, skStep, hord, hrem, hm1]
        exact
          { len_eq := by simp
            aRem_eq := hc.aRem_eq
            pi_mem_if_nonempty := fun hne' => absurd rfl hne' }
      | cons o' os' =>
        have hm_succ : ∃ m', sk.m = m' + 1 := by
          rw [hrem] at hlen_rem
          exact ⟨os'.length + 1, by rw [hm_eq]; simp only [List.length_cons] at hlen_rem ⊢; omega⟩
        obtain ⟨m', hm'⟩ := hm_succ
        simp only [step, skStep, hord, hrem, hm']
        exact
          { len_eq := by
              rw [hrem] at hlen_rem
              rw [hm_eq] at hm'
              simp only [List.length_cons] at hlen_rem hm' ⊢
              omega
            aRem_eq := hc.aRem_eq
            pi_mem_if_nonempty := fun _ =>
              listMax_mem_of_ne_nil s.pi (List.cons_ne_nil o' os') }

theorem run_coupled_all_conventions (conv : EmptyConv) (trace : List JumpEvent) :
    (run conv initBook trace).orders.length = (skRun initSk trace).m := by
  have hinit : BookSkCoupled initBook initSk :=
    { len_eq := rfl
      aRem_eq := rfl
      pi_mem_if_nonempty := fun hne => absurd rfl hne }
  have hgen : ∀ (s : BookState) (sk : SkorokhodState) (tr : List JumpEvent),
      BookSkCoupled s sk → BookSkCoupled (run conv s tr) (skRun sk tr) := by
    intro s sk tr
    induction tr generalizing s sk with
    | nil => intro hc; exact hc
    | cons e rest ih => intro hc; exact ih _ _ (step_preserves_coupled conv hc e)
  exact (hgen initBook initSk trace hinit).len_eq

/-! ## Section 6: Exact Finite-Horizon Martingale / Expectation Identities -/

def expM : Nat → Nat → Int
  | 0, m => (m : Int)
  | n + 1, 0 => expM n 1 + expM n 0
  | n + 1, m + 1 => expM n (m + 2) + expM n m

def expAArr : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, 0 => ((2 ^ n : Nat) : Int) + expAArr n 1 + expAArr n 0
  | n + 1, m + 1 => expAArr n (m + 2) + expAArr n m

def expARem : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, 0 => expARem n 1 + (((2 ^ n : Nat) : Int) + expARem n 0)
  | n + 1, m + 1 => expARem n (m + 2) + expARem n m

theorem expAArr_eq_expARem (n m : Nat) : expAArr n m = expARem n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero =>
      simp only [expAArr, expARem, ih 1, ih 0]
      omega
    | succ m' =>
      simp only [expAArr, expARem, ih (m' + 2), ih m']

theorem expM_eq_m_plus_expARem (n m : Nat) :
    expM n m = ((2 ^ n : Nat) : Int) * (m : Int) + expARem n m := by
  induction n generalizing m with
  | zero => simp [expM, expARem]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [expM, expARem, ih 1, ih 0]
      have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]
        exact Int.mul_comm ((2 ^ n : Nat) : Int) 2
      omega
    | succ m' =>
      simp only [expM, expARem, ih (m' + 2), ih m']
      have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul]
        exact Int.mul_comm ((2 ^ n : Nat) : Int) 2
      rw [hpow]
      have hlin :
          ((2 ^ n : Nat) : Int) * ((m' + 2 : Nat) : Int) +
          ((2 ^ n : Nat) : Int) * (m' : Int) =
          2 * ((2 ^ n : Nat) : Int) * ((m' + 1 : Nat) : Int) := by
        calc
          ((2 ^ n : Nat) : Int) * ((m' + 2 : Nat) : Int) +
            ((2 ^ n : Nat) : Int) * (m' : Int)
              = ((2 ^ n : Nat) : Int) * (((m' + 2 : Nat) : Int) + (m' : Int)) := by
                rw [Int.mul_add]
          _ = ((2 ^ n : Nat) : Int) * (2 * ((m' + 1 : Nat) : Int)) := by
                congr 1; omega
          _ = 2 * ((2 ^ n : Nat) : Int) * ((m' + 1 : Nat) : Int) := by
                rw [← Int.mul_assoc, Int.mul_comm ((2 ^ n : Nat) : Int) 2]
      omega

theorem exp_mass_eq_exp_aArr_eq_exp_aRem (n : Nat) :
    expM n 0 = expAArr n 0 ∧ expAArr n 0 = expARem n 0 := by
  have h1 := expM_eq_m_plus_expARem n 0
  have h2 := expAArr_eq_expARem n 0
  simp at h1
  exact ⟨by omega, h2⟩

def expREmpty (eJnegNum : Int) : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, 0 => eJnegNum * ((2 ^ n : Nat) : Int) + expREmpty eJnegNum n 1 + expREmpty eJnegNum n 0
  | n + 1, m + 1 => expREmpty eJnegNum n (m + 2) + expREmpty eJnegNum n m

theorem expREmpty_eq_eJneg_mul_expAArr (eJnegNum : Int) (n m : Nat) :
    expREmpty eJnegNum n m = eJnegNum * expAArr n m := by
  induction n generalizing m with
  | zero => simp [expREmpty, expAArr]
  | succ n ih =>
    cases m with
    | zero =>
      simp only [expREmpty, expAArr, ih 1, ih 0]
      rw [Int.mul_add, Int.mul_add]
    | succ m' =>
      simp only [expREmpty, expAArr, ih (m' + 2), ih m']
      rw [Int.mul_add]

/-! ## Section 7: Abstract Portmanteau Contradiction & Two-Point Criterion -/

theorem portmanteau_contradiction
    (tail : Int → Int → Int)
    (hstrict : ∀ x c₁ c₂, 0 < x → 0 < c₁ → c₁ < c₂ → tail x c₁ < tail x c₂)
    {alpha eJ eJneg x : Int}
    (halpha : 0 < alpha)
    (heJ : 0 < eJ)
    (hgap : eJ < eJneg)
    (hx : 0 < x)
    (hport : tail x (alpha * eJneg) ≤ tail x (alpha * eJ)) : False := by
  have hc1 : 0 < alpha * eJ := Int.mul_pos halpha heJ
  have hlt : alpha * eJ < alpha * eJneg := Int.mul_lt_mul_of_pos_left hgap halpha
  have htail : tail x (alpha * eJ) < tail x (alpha * eJneg) :=
    hstrict x (alpha * eJ) (alpha * eJneg) hx hc1 hlt
  omega

theorem two_point_gap_iff (jStar p q : Int) :
    (0 < p - jStar * (q - p) ∧ p - jStar * (q - p) < jStar * (q - p)) ↔
    (jStar * (q - p) < p ∧ p < 2 * (jStar * (q - p))) := by
  omega

/-! ## Section 8: Concrete Nonvacuous Witnesses -/

theorem witness_dist_A :
    let jStar : Int := 2
    let p : Int := 3
    let q : Int := 4
    let qEJ := p - jStar * (q - p)
    let qEJneg := jStar * (q - p)
    0 < qEJ ∧ qEJ < qEJneg := by
  decide

theorem witness_dist_B :
    let jStar : Int := 3
    let p : Int := 4
    let q : Int := 5
    let qEJ := p - jStar * (q - p)
    let qEJneg := jStar * (q - p)
    0 < qEJ ∧ qEJ < qEJneg := by
  decide

theorem witness_dist_C :
    let jStar : Int := 2
    let p : Int := 5
    let q : Int := 6
    let qEJ := p - jStar * (q - p)
    let qEJneg := jStar * (q - p)
    0 < qEJ ∧ qEJneg < qEJ := by
  decide

def trace_empty_drop : List JumpEvent :=
  [JumpEvent.arrival (-2)]

theorem witness_pinnedInf :
    (run pinnedInf initBook trace_empty_drop).rEmpty = 2 ∧
    (run pinnedInf initBook trace_empty_drop).pastInf = -2 ∧
    (run pinnedInf initBook trace_empty_drop).absorbed = 0 ∧
    (run pinnedInf initBook trace_empty_drop).rEmpty ≤
      -(run pinnedInf initBook trace_empty_drop).pastInf := by
  decide

theorem witness_drop1Inf :
    (run drop1Inf initBook trace_empty_drop).rEmpty = 2 ∧
    (run drop1Inf initBook trace_empty_drop).pastInf = -3 ∧
    (run drop1Inf initBook trace_empty_drop).rEmpty ≤
      -(run drop1Inf initBook trace_empty_drop).pastInf := by
  decide

def trace_lastPrice_counterexample : List JumpEvent :=
  [JumpEvent.arrival 1, JumpEvent.arrival 1, JumpEvent.removal, JumpEvent.removal,
   JumpEvent.arrival (-2)]

theorem witness_lastPrice_not_covered :
    (run lastPrice initBook trace_lastPrice_counterexample).rEmpty = 2 ∧
    (run lastPrice initBook trace_lastPrice_counterexample).pastInf = -1 ∧
    (run lastPrice initBook trace_lastPrice_counterexample).absorbed = 1 ∧
    (run lastPrice initBook trace_lastPrice_counterexample).rEmpty >
      -(run lastPrice initBook trace_lastPrice_counterexample).pastInf := by
  decide

def trace_reset0_counterexample : List JumpEvent :=
  [JumpEvent.arrival (-2), JumpEvent.removal, JumpEvent.arrival (-2)]

theorem witness_reset0_not_covered :
    (run reset0 initBook trace_reset0_counterexample).rEmpty = 4 ∧
    (run reset0 initBook trace_reset0_counterexample).pastInf = -2 ∧
    (run reset0 initBook trace_reset0_counterexample).absorbed = 2 ∧
    (run reset0 initBook trace_reset0_counterexample).rEmpty >
      -(run reset0 initBook trace_reset0_counterexample).pastInf := by
  decide

theorem witness_exp_n4 :
    expM 4 0 = 19 ∧ expAArr 4 0 = 19 ∧ expARem 4 0 = 19 ∧
    expREmpty 2 4 0 = 38 := by
  decide

end LRSFreeLOB
