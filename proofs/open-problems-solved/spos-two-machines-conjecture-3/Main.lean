import Mathlib

/-!
Conjecture 3 of Chen, Giessler, Mamageishvili, Mihalák, Penna, "Sequential solutions in machine
scheduling games" (arXiv 1611.04159):  "For two machines, the SPoS is 1."   It is FALSE.

Jobs are the players.  They move once each, in an order chosen by the authority (who knows the
instance); a move picks one of two unrelated machines; a player's cost is the final load of the
chosen machine; the outcome is the subgame-perfect equilibrium (backward induction).
-/

namespace Spos

variable {n : ℕ}

/-- Load of machine `m` under allocation `a`; `p m i` = processing time of job `i` on machine `m`. -/
def load (p : Fin 2 → Fin n → ℕ) (a : Fin n → Fin 2) (m : Fin 2) : ℕ :=
  ((List.finRange n).map fun i => if a i = m then p m i else 0).sum

def makespan (p : Fin 2 → Fin n → ℕ) (a : Fin n → Fin 2) : ℕ := max (load p a 0) (load p a 1)

/-- Backward induction.  The list is the order of the remaining players, `a` records the moves made.
`tie j x y` is the tie-breaking rule of player `j`: it decides between the outcomes `x`
(after choosing machine 0) and `y` (after choosing machine 1) when both give the same cost. -/
def spe (p : Fin 2 → Fin n → ℕ) (tie : Fin n → (Fin n → Fin 2) → (Fin n → Fin 2) → Bool) :
    List (Fin n) → (Fin n → Fin 2) → (Fin n → Fin 2)
  | [], a => a
  | j :: js, a =>
    let x := spe p tie js (Function.update a j 0)
    let y := spe p tie js (Function.update a j 1)
    if load p x 0 < load p y 1 then x
    else if load p y 1 < load p x 0 then y
    else if tie j x y then x else y

/-- The counterexample: 6 jobs. -/
def P : Fin 2 → Fin 6 → ℕ := ![![49, 49, 99, 69, 79, 89], ![60, 60, 20, 70, 80, 90]]

/-- An allocation of makespan 180. -/
def best : Fin 6 → Fin 2 := ![0, 0, 1, 1, 0, 1]

lemma best_makespan : makespan P best = 180 := by decide

lemma opt_eq : ∀ a : Fin 6 → Fin 2, 180 ≤ makespan P a := by decide +kernel

/-- Player `j` is never indifferent: the two costs being compared are always different. -/
lemma load0 : ∀ a : Fin 6 → Fin 2, ∀ j, a j = 0 → load P a 0 % 10 ≠ 0 := by decide +kernel

lemma load1 : ∀ a : Fin 6 → Fin 2, load P a 1 % 10 = 0 := by decide +kernel

lemma spe_keeps (p : Fin 2 → Fin n → ℕ) (tie) :
    ∀ (l : List (Fin n)) (a : Fin n → Fin 2) (j), j ∉ l → spe p tie l a j = a j := by
  intro l
  induction l with
  | nil => simp [spe]
  | cons k ks ih =>
    intro a j hj
    have hk : j ≠ k := fun h => hj (by simp [h])
    have hks : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
    simp only [spe]
    split_ifs <;> rw [ih _ _ hks, Function.update_of_ne hk]

/-- Without ties the tie-breaking rule is irrelevant. -/
lemma spe_tie (tie) : ∀ (l : List (Fin 6)), l.Nodup → ∀ a,
    spe P tie l a = spe P (fun _ _ _ => true) l a := by
  intro l
  induction l with
  | nil => intros; rfl
  | cons j js ih =>
    intro h a
    have hj : j ∉ js := (List.nodup_cons.1 h).1
    have hjs := (List.nodup_cons.1 h).2
    simp only [spe, ih hjs]
    have hx : spe P (fun _ _ _ => true) js (Function.update a j 0) j = 0 := by
      rw [spe_keeps _ _ _ _ _ hj, Function.update_self]
    have h0 := load0 _ j hx
    have h1 := load1 (spe P (fun _ _ _ => true) js (Function.update a j 1))
    split_ifs <;> first | rfl | omega

/-! ### A fast copy of the backward induction on bit masks, for kernel evaluation -/

def bit (m j : ℕ) : ℕ := m / 2 ^ j % 2
def w0 (m : ℕ) : ℕ := 49 * (1 - bit m 0) + 49 * (1 - bit m 1) + 99 * (1 - bit m 2)
  + 69 * (1 - bit m 3) + 79 * (1 - bit m 4) + 89 * (1 - bit m 5)
def w1 (m : ℕ) : ℕ := 60 * bit m 0 + 60 * bit m 1 + 20 * bit m 2 + 70 * bit m 3 + 80 * bit m 4
  + 90 * bit m 5

/-- call-by-value: evaluate `x` to a numeral before passing it on -/
def force (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  match x with
  | 0 => f 0
  | k+1 => f (k+1)

lemma force_eq (x f) : force x f = f x := by cases x <;> rfl

def ev : List (Fin 6) → ℕ → ℕ
  | [], m => m
  | j :: js, m =>
    force (ev js m) fun x => force (ev js (m + 2 ^ j.val)) fun y =>
      if w1 y < w0 x then y else x

def alloc (m : ℕ) : Fin 6 → Fin 2 := fun i => if bit m i.val = 0 then 0 else 1

lemma w0_eq : ∀ m < 64, load P (alloc m) 0 = w0 m := by decide +kernel
lemma w1_eq : ∀ m < 64, load P (alloc m) 1 = w1 m := by decide +kernel
lemma update0 : ∀ m < 64, ∀ j : Fin 6, bit m j.val = 0 →
    Function.update (alloc m) j 0 = alloc m ∧ Function.update (alloc m) j 1 = alloc (m + 2 ^ j.val) ∧
    m + 2 ^ j.val < 64 := by decide +kernel
lemma bit_add : ∀ m < 64, ∀ j k : Fin 6, bit m j.val = 0 → bit m k.val = 0 → j ≠ k →
    bit (m + 2 ^ j.val) k.val = 0 := by decide +kernel

lemma ev_spec : ∀ (l : List (Fin 6)), l.Nodup → ∀ m < 64, (∀ j ∈ l, bit m j.val = 0) →
    ev l m < 64 ∧ spe P (fun _ _ _ => true) l (alloc m) = alloc (ev l m) := by
  intro l
  induction l with
  | nil => intro _ m hm _; exact ⟨hm, rfl⟩
  | cons j js ih =>
    intro hn m hm hz
    have hj : j ∉ js := (List.nodup_cons.1 hn).1
    have hjs := (List.nodup_cons.1 hn).2
    obtain ⟨u0, u1, hm'⟩ := update0 m hm j (hz j (by simp))
    obtain ⟨hx, ex⟩ := ih hjs m hm (fun k hk => hz k (List.mem_cons_of_mem _ hk))
    obtain ⟨hy, ey⟩ := ih hjs _ hm' (fun k hk =>
      bit_add m hm j k (hz j (by simp)) (hz k (List.mem_cons_of_mem _ hk))
        (fun h => hj (h ▸ hk)))
    simp only [spe, ev, force_eq, u0, u1, ex, ey, w0_eq _ hx, w1_eq _ hy]
    refine ⟨by split_ifs <;> assumption, ?_⟩
    split_ifs <;> first | rfl | omega

/-- All orders of the `k` players taken from `s`. -/
def orders : ℕ → List (Fin 6) → List (List (Fin 6))
  | 0, _ => [[]]
  | k+1, s => s.flatMap fun j => (orders k (s.erase j)).map (j :: ·)

lemma mem_orders : ∀ (k : ℕ) (s l : List (Fin 6)), l.length = k → l.Nodup → l ⊆ s →
    l ∈ orders k s := by
  intro k
  induction k with
  | zero => intro s l hl _ _; simp [orders, List.length_eq_zero_iff.1 hl]
  | succ k ih =>
    intro s l hl hn hs
    cases l with
    | nil => simp at hl
    | cons j js =>
      simp only [orders, List.mem_flatMap, List.mem_map]
      refine ⟨j, hs (by simp), js, ih _ _ (by simpa using hl) (List.nodup_cons.1 hn).2 ?_, rfl⟩
      intro x hx
      have hne : x ≠ j := fun h => (List.nodup_cons.1 hn).1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hs (List.mem_cons_of_mem _ hx))

lemma all_orders : (orders 6 (List.finRange 6)).all
    (fun l => decide (187 ≤ max (w0 (ev l 0)) (w1 (ev l 0)))) = true := by
  decide +kernel

/-- Every order of the six players and every tie-breaking rule give makespan at least 187,
while the optimum is 180. -/
theorem every_order_bad (tie) (σ : Equiv.Perm (Fin 6)) :
    187 ≤ makespan P (spe P tie (List.ofFn σ) (fun _ => 0)) := by
  have hn : (List.ofFn σ).Nodup := List.nodup_ofFn.2 σ.injective
  have hm := mem_orders 6 (List.finRange 6) (List.ofFn σ) (by simp) hn
    (fun x _ => List.mem_finRange x)
  rw [spe_tie tie _ hn]
  have h0 : (fun _ => 0 : Fin 6 → Fin 2) = alloc 0 := by
    funext i; simp [alloc, bit]
  obtain ⟨hx, ex⟩ := ev_spec _ hn 0 (by norm_num) (fun j _ => by simp [bit])
  rw [h0, ex]
  unfold makespan
  rw [w0_eq _ hx, w1_eq _ hx]
  simpa using List.all_eq_true.1 all_orders _ hm

/-- **Conjecture 3 is false**: there is a two-machine instance with optimum `180` in which, for every
order of the players and every tie-breaking rule, the equilibrium has makespan `≥ 187`.
Hence the sequential price of stability is at least `187/180 > 1`. -/
theorem conjecture_false :
    ∃ (p : Fin 2 → Fin 6 → ℕ) (opt : ℕ), 0 < opt ∧
      (∃ a, makespan p a = opt) ∧ (∀ a, opt ≤ makespan p a) ∧
      ∀ tie (σ : Equiv.Perm (Fin 6)),
        180 * makespan p (spe p tie (List.ofFn σ) (fun _ => 0)) ≥ 187 * opt :=
  ⟨P, 180, by norm_num, ⟨best, best_makespan⟩, opt_eq, fun tie σ => by
    have := every_order_bad tie σ; omega⟩

end Spos

#print axioms Spos.conjecture_false
