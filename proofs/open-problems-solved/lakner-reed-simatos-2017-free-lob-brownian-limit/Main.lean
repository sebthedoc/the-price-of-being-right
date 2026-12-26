/-
  Main_draft.lean
  ---------------------------------------------------------------------------
  Pure Lean 4.36 (zero Mathlib imports, zero `sorry`, zero `native_decide`)
  formalization of the exact discrete/combinatorial core of the disproof of
  the Lakner-Reed-Simatos (2017, Stochastic Systems 7(2), arXiv:1312.2340v3,
  Section 6, pp. 48-49) free one-sided LOB Brownian limit conjecture, as
  audited in `wave216-open-problem/night/lakner-reed-simatos/SECOND_READING_2.md`.

  HONEST SCOPE STATEMENT (matching SECOND_READING_2.md, Section 6):
  This file is a PARTIAL formalization. It proves, completely self-contained
  in pure Lean 4:
    1. The discrete order-book dynamics parameterized by an arbitrary
       empty-book reference-price convention `conv : BookState → Int`.
    2. The deterministic support bound (S) and empty-book lower bound (eq. 4)
       for EVERY convention satisfying `∀ s, conv s ≤ s.pastInf`
       (including Convention 1 `pinnedInf` and `drop1Inf`).
    3. Independence of total mass from the jump distribution `J` and from
       every empty-book convention, together with the exact pathwise discrete
       Skorokhod identity `M = Y - minPrefix Y` and `A_rem = -minPrefix Y`.
    4. Exact finite-horizon (2^n-scaled integer) martingale / expectation
       identities `E[M_n] = E[A_arr(n)] = E[A_rem(n)]` and
       `E[R_empty(n)] = E[J⁻] · E[A_arr(n)]`.
    5. The abstract Portmanteau contradiction for `0 < E[J] < E[J⁻]` and the
       exact two-point distribution criterion.
    6. Concrete nonvacuous witnesses: `dist_A`, `dist_B`, `dist_C`, traces
       under `pinnedInf` and `drop1Inf`, and counterexamples showing that
       `lastPrice` (Convention 2) and `reset0` (Convention 3) violate the
       empty-book lower bound (4).

  It does NOT formalize the analytic bridge (Donsker's invariance principle,
  Lévy's identity, Skorokhod J₁ topology, or vague topology on measures),
  which remain outside pure Lean 4 / current Mathlib 4.36.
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
  deriving Repr, DecidableEq

def initBook : BookState :=
  { orders := []
    pi := 0
    pLast := 0
    pastInf := 0
    aArr := 0
    aRem := 0
    rEmpty := 0 }

abbrev EmptyConv := BookState → Int

/-- Convention 1: reference price pinned at past infimum (makes collapse map
    reproduce LRS Section 2.1 with `pi(z) = 0`). -/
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
      { orders := [newPos]
        pi := newPos
        pLast := newPos
        pastInf := newInf
        aArr := s.aArr + 1
        aRem := s.aRem
        rEmpty := s.rEmpty + negPartInt j }
    | o :: os =>
      let newPos := s.pi + j
      let newPi := max s.pi newPos
      { orders := newPos :: o :: os
        pi := newPi
        pLast := newPi
        pastInf := s.pastInf
        aArr := s.aArr
        aRem := s.aRem
        rEmpty := s.rEmpty }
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
          rEmpty := s.rEmpty }
      | o' :: os' =>
        let newPi := listMax s.pi (o' :: os')
        let newInf := min s.pastInf newPi
        { orders := o' :: os'
          pi := newPi
          pLast := newPi
          pastInf := newInf
          aArr := s.aArr
          aRem := s.aRem
          rEmpty := s.rEmpty }

def run (conv : EmptyConv) (s : BookState) (trace : List JumpEvent) : BookState :=
  trace.foldl (step conv) s

/-! ## Section 4: Deterministic Support Bound (S) and Lower Bound (eq. 4) -/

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

/-- Core inductive step: for ANY empty-book convention satisfying
    `∀ s, conv s ≤ s.pastInf`, both the support bound (S) and the
    empty-book lower bound (eq. 4) `rEmpty ≤ -pastInf` are preserved. -/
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
      have hneg : negPartInt j ≤ jStar := by
        unfold negPartInt; split <;> omega
      have hnewInf_le_neg : min s.pastInf (conv s + j) ≤ conv s + j := by omega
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

/-- Deterministic support bound (S) from `SECOND_READING_2.md`. -/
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

/-- Empty-book lower bound (eq. 4) from `SECOND_READING_2.md`:
    for every empty-book convention with `conv s ≤ s.pastInf`,
    `R_empty ≤ -pastInf` holds pathwise. -/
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

/-- Exact pathwise discrete Skorokhod identity: `M = Y - minPrefix Y`. -/
theorem skorokhod_mass_identity (trace : List JumpEvent) :
    ((skRun initSk trace).m : Int) = (skRun initSk trace).y - (skRun initSk trace).minY :=
  (skRun_preserves skInvariant_init trace).m_eq

/-- Exact pathwise local-time / regulator identity: `A_rem = -minPrefix Y`. -/
theorem skorokhod_regulator_identity (trace : List JumpEvent) :
    ((skRun initSk trace).aRem : Int) = -(skRun initSk trace).minY :=
  (skRun_preserves skInvariant_init trace).aRem_eq

/-- Coupling invariant: for EVERY empty-book convention `conv` (even ones NOT
    satisfying `conv s ≤ s.pastInf`!), the book's total order count and
    empty-book removal count agree pathwise with the Skorokhod reflected walk,
    completely independent of the jump sizes `J`. -/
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

/-! ## Section 6: Exact Finite-Horizon Martingale / Expectation Identities
    Scaled by `2^n` so everything stays in exact `Int` arithmetic. -/

/-- `expM n m = 2^n * E[M_n | M_0 = m]` for the symmetric reflected walk. -/
def expM : Nat → Nat → Int
  | 0, m => (m : Int)
  | n + 1, 0 => expM n 1 + expM n 0
  | n + 1, m + 1 => expM n (m + 2) + expM n m

/-- `expAArr n m = 2^n * E[A_arr(n) | M_0 = m]` (arrivals when `M = 0`). -/
def expAArr : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, 0 => ((2 ^ n : Nat) : Int) + expAArr n 1 + expAArr n 0
  | n + 1, m + 1 => expAArr n (m + 2) + expAArr n m

/-- `expARem n m = 2^n * E[A_rem(n) | M_0 = m]` (removals when `M = 0`). -/
def expARem : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, 0 => expARem n 1 + (((2 ^ n : Nat) : Int) + expARem n 0)
  | n + 1, m + 1 => expARem n (m + 2) + expARem n m

/-- Exact finite-horizon identity: `E[A_arr(n)] = E[A_rem(n)]` for all `n, m`. -/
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

/-- Exact finite-horizon identity: `E[M_n | M_0 = m] = m + E[A_rem(n) | M_0 = m]`. -/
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

/-- Scaled expectation of `R_empty(n)`:
    `expREmpty eJnegNum n m = (d * 2^n) * E[R_empty(n) | M_0 = m]`
    where `E[J⁻] = eJnegNum / d`. -/
def expREmpty (eJnegNum : Int) : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, 0 => eJnegNum * ((2 ^ n : Nat) : Int) + expREmpty eJnegNum n 1 + expREmpty eJnegNum n 0
  | n + 1, m + 1 => expREmpty eJnegNum n (m + 2) + expREmpty eJnegNum n m

/-- Exact finite-horizon martingale identity:
    `E[R_empty(n)] = E[J⁻] · E[A_arr(n)]` (cleared of denominator `d * 2^n`). -/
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

/-- Abstract Portmanteau contradiction (final step of `SECOND_READING_2.md`, Section 4):
    If `tail x c` models `P(c * |N| > x)` (strictly increasing in `c > 0` for `x > 0`),
    then `0 < alpha`, `0 < x`, and `0 < eJ < eJneg` strictly contradict the
    Portmanteau inequality `tail x (alpha * eJneg) ≤ tail x (alpha * eJ)`. -/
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

/-- Exact integer arithmetic criterion for a two-point jump law
    `J ∈ {-jStar, 1}` with `P(J = 1) = p / q` (`0 < q`, `0 ≤ p ≤ q`). -/
theorem two_point_gap_iff (jStar p q : Int) :
    (0 < p - jStar * (q - p) ∧ p - jStar * (q - p) < jStar * (q - p)) ↔
    (jStar * (q - p) < p ∧ p < 2 * (jStar * (q - p))) := by
  omega

/-! ## Section 8: Concrete Nonvacuous Witnesses -/

/-- Witness 1 (`dist_A`): `J ∈ {-2, 1}`, `P(J=1)=3/4`, `E[J]=1/4 > 0`, `E[J⁻]=1/2 > E[J]`. -/
theorem witness_dist_A :
    let jStar : Int := 2
    let p : Int := 3
    let q : Int := 4
    let qEJ := p - jStar * (q - p)
    let qEJneg := jStar * (q - p)
    0 < qEJ ∧ qEJ < qEJneg := by
  decide

/-- Witness 2 (`dist_B`): `J ∈ {-3, 1}`, `P(J=1)=4/5`, `E[J]=1/5 > 0`, `E[J⁻]=3/5 > E[J]`. -/
theorem witness_dist_B :
    let jStar : Int := 3
    let p : Int := 4
    let q : Int := 5
    let qEJ := p - jStar * (q - p)
    let qEJneg := jStar * (q - p)
    0 < qEJ ∧ qEJ < qEJneg := by
  decide

/-- Witness 3 (`dist_C`): `J ∈ {-2, 1}`, `P(J=1)=5/6`, `E[J]=1/2 > 0`, `E[J⁻]=1/3 < E[J]`.
    Shows the simple empty-book bound `E[J⁻] < E[J]` does not trigger here. -/
theorem witness_dist_C :
    let jStar : Int := 2
    let p : Int := 5
    let q : Int := 6
    let qEJ := p - jStar * (q - p)
    let qEJneg := jStar * (q - p)
    0 < qEJ ∧ qEJneg < qEJ := by
  decide

/-- Witness 4: Nonvacuous trace under `pinnedInf` (Convention 1) demonstrating
    `rEmpty = 2`, `pastInf = -2`, `rEmpty ≤ -pastInf`, and support bound. -/
def trace_empty_drop : List JumpEvent :=
  [JumpEvent.arrival (-2)]

theorem witness_pinnedInf :
    (run pinnedInf initBook trace_empty_drop).rEmpty = 2 ∧
    (run pinnedInf initBook trace_empty_drop).pastInf = -2 ∧
    (run pinnedInf initBook trace_empty_drop).rEmpty ≤
      -(run pinnedInf initBook trace_empty_drop).pastInf := by
  decide

/-- Witness 5: Same trace under `drop1Inf` (Convention 1b) gives an even deeper
    infimum `pastInf = -3` while `rEmpty = 2`. -/
theorem witness_drop1Inf :
    (run drop1Inf initBook trace_empty_drop).rEmpty = 2 ∧
    (run drop1Inf initBook trace_empty_drop).pastInf = -3 ∧
    (run drop1Inf initBook trace_empty_drop).rEmpty ≤
      -(run drop1Inf initBook trace_empty_drop).pastInf := by
  decide

/-- Witness 6: Concrete counterexample showing `lastPrice` (Convention 2) is NOT
    covered by the empty-book lower bound (4): after reaching price `2`, emptying
    the book leaves `pLast = 2 > pastInf = 0`, so an arrival with `j = -2` lands
    at `0` and contributes `2` to `rEmpty` without lowering `pastInf`! -/
def trace_lastPrice_counterexample : List JumpEvent :=
  [JumpEvent.arrival 1, JumpEvent.arrival 1, JumpEvent.removal, JumpEvent.removal,
   JumpEvent.arrival (-2)]

theorem witness_lastPrice_not_covered :
    (run lastPrice initBook trace_lastPrice_counterexample).rEmpty = 2 ∧
    (run lastPrice initBook trace_lastPrice_counterexample).pastInf = -1 ∧
    (run lastPrice initBook trace_lastPrice_counterexample).rEmpty >
      -(run lastPrice initBook trace_lastPrice_counterexample).pastInf := by
  decide

/-- Witness 7: Concrete counterexample showing `reset0` (Convention 3) is NOT
    covered by the empty-book lower bound (4) once `pastInf < 0`. -/
def trace_reset0_counterexample : List JumpEvent :=
  [JumpEvent.arrival (-2), JumpEvent.removal, JumpEvent.arrival (-2)]

theorem witness_reset0_not_covered :
    (run reset0 initBook trace_reset0_counterexample).rEmpty = 4 ∧
    (run reset0 initBook trace_reset0_counterexample).pastInf = -2 ∧
    (run reset0 initBook trace_reset0_counterexample).rEmpty >
      -(run reset0 initBook trace_reset0_counterexample).pastInf := by
  decide

/-- Witness 8: Exact finite-horizon values at `n = 4`, `m = 0`
    (`E[M_4] = 19/16 = 1.1875`, `E[R_empty(4)] = 2 * 19/16` for `E[J⁻] = 2/d`). -/
theorem witness_exp_n4 :
    expM 4 0 = 19 ∧ expAArr 4 0 = 19 ∧ expARem 4 0 = 19 ∧
    expREmpty 2 4 0 = 38 := by
  decide

end LRSFreeLOB
