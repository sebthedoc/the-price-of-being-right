import Mathlib

/-!
P. Hegarty, A. Martinsson, E. Wedin, "The 'No Justice in the Universe' phenomenon: why honesty of
effort may not be rewarded in tournaments", arXiv 1803.00823v1, Conjecture 4.2: `A*_n = A_n`
for every `n`.  It is false for `n = 4`.
-/

open Finset

namespace HonestTournament

/-! ## The model of Section 2 -/

/-- A tournament with a bounded number of matches: a finite decision tree. `play i j next` plays a
match between `i` and `j` and continues with `next true` if `i` won and `next false` if `j` won.
`chance` is the tournament's own randomness, `done` announces a (random) winner. -/
inductive Tournament (n : ℕ) : Type
  | done (dist : Fin n → ℝ) : Tournament n
  | chance (p : ℝ) (a b : Tournament n) : Tournament n
  | play (i j : Fin n) (next : Bool → Tournament n) : Tournament n

variable {n : ℕ}

/-- The set `M_n`: `P i j` is the probability that `i` beats `j`. -/
def Matches (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i j, P i j + P j i = 1

/-- The win probability `π_k` of the specialisation `(T, P)`. -/
def winProb (P : Fin n → Fin n → ℝ) (k : Fin n) : Tournament n → ℝ
  | .done d => d k
  | .chance p a b => p * winProb P k a + (1 - p) * winProb P k b
  | .play i j next =>
      P i j * winProb P k (next true) + P j i * winProb P k (next false)

/-- All announced distributions and coins are probabilities, and nobody plays themselves. -/
def WellFormed : Tournament n → Prop
  | .done d => (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1
  | .chance p a b => 0 ≤ p ∧ p ≤ 1 ∧ WellFormed a ∧ WellFormed b
  | .play i j next => i ≠ j ∧ ∀ w, WellFormed (next w)

/-- Honesty: in every state, neither player of the announced match gains by losing it. -/
def Honest : Tournament n → Prop
  | .done _ => True
  | .chance _ a b => Honest a ∧ Honest b
  | .play i j next =>
      (∀ P, Matches P →
        winProb P i (next false) ≤ winProb P i (next true) ∧
        winProb P j (next true) ≤ winProb P j (next false)) ∧ ∀ w, Honest (next w)

/-- Symmetry: renaming the players renames the win probabilities. -/
def Symmetric (T : Tournament n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (P Q : Fin n → Fin n → ℝ), Matches P →
    (∀ i j, Q (σ i) (σ j) = P i j) → ∀ i, winProb P i T = winProb Q (σ i) T

/-- The set `D_n`: `p i j` decreases in `i` and increases in `j`. -/
def DoublyMonotone (P : Fin n → Fin n → ℝ) : Prop :=
  Matches P ∧ (∀ j, Antitone fun i => P i j) ∧ ∀ i, Monotone fun j => P i j

/-- The set of achievable win vectors; `A_n` is its closure. -/
def Achievable (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ T : Tournament n, WellFormed T ∧ Symmetric T ∧ Honest T ∧
    ∃ P, DoublyMonotone P ∧ x = fun k => winProb P k T}

/-! ## The polytope `A*_n` of Section 4 -/

/-- The digraphs `G_n`: vertex `i` has the two out-arcs `(i, (G i).1)` and `(i, (G i).2)`. -/
def Admissible (G : Fin n → Fin n × Fin n) : Prop :=
  ∀ i, (G i).1 ≤ i ∧ (G i).2 ≤ i ∧ ((G i).1 = (G i).2 → ((G i).1 : ℕ) = 0 ∨ (G i).1 = i)

def indeg (G : Fin n → Fin n × Fin n) (k : Fin n) : ℕ :=
  (univ.filter fun i => (G i).1 = k).card + (univ.filter fun i => (G i).2 = k).card

/-- `v(G)`, formula (4.7). -/
noncomputable def vec (G : Fin n → Fin n × Fin n) : Fin n → ℝ := fun k => indeg G k / (2 * n)

/-- `A*_n`. -/
noncomputable def Astar (n : ℕ) : Set (Fin n → ℝ) := convexHull ℝ (vec '' {G | Admissible G})

/-! ## The counterexample: every pair plays twice, then a winner is drawn from a table -/

/-- Win weights in 24ths, five bits for each (result, player). -/
def big : ℕ := 0x318c6220c6318c6119460214601986318c6128c6318c6311062190630186111860198600246330061400631106318c6508c6318c6119461194601986318c6220c6318c6018cc020ca118ca0190a0210801948118ca028c8218c8018cc0190a1018a020ca02108002081300a0400841088018cc308ca118ca3184a2210431904118ca320c4418c4318c6128c6318c6219060290611946318c6030c6318c6320861308630186220c6030c610206330060480632086318c6128c6318c651846128c621906318c6030c6318c6300cc218c8310c81014c0194801986300cc130c4320c4308ca2110830946109880118800a06340021500234002308ca518c2328c2318c61310202982328c2230c2328c2000d2018cc110cc001100210802146100d0030c6220c6008d00110c1090c0300c1190803180340020600044000008d0318c6128c6620422310032900328c2330c0428c0310c8140c0330c0411040410013140320c4048c0330c0340401504034040440000600034040348000600034800330c0140c0330c053040140c0330c0330c0048c0330c0318c6508c6318c6119463094601986318c6128c6318c6328465184630946128c6318c600a06330061400633006318c6600c6318c6518468004601986318c6600c6318c6018cc118ca118ca318882208831942218c8128c6518c20284c13048318c6328082300862042330061400653002018cc800c2518c261844a004261882418c4800c2518c2318c6220c6318c6418863208611946318c6030c6318c6328462304632846428063300632846330060480633006318c6600c6318c6518468004641886318c6220c6318c631888420843190411a000220001a4031980129803198030a00402003024010a80003000030030a0030a003024031980509803198011a0011a0001a40319803198031980018120201011810018cc02108019861188c0290621906018500018c302020208c120c8003001204c0318040200018506090231942318c622180319801194632140419403180c1280c3180c218c8028c81198431888030c6319043184a13048302022208803088102823284604046302023184a318c631942518c21218221982319420314231942300124001030810300500018c01a02300501310231942300cc40108301864008c408c800300318c641180319803088c50106311064084c601800220030946419403214000018000181081400018121060218410054031042210400018409064018442046318c6420c2430044190242100008546010441104620043210242100420844210042100300123081030810400100300c1218230050040c2328c23180c4100c318c64200841848430803300606000330c03104c4084c328465200663000428c03208604100329003180c5080c3180c3184a6084801a023184a318c631942310c8500c830984410886008800a82328c2409823118231888600c631904518468004601a023194260142319420181211810118103180c2200c318c62184c1204c51846020106000c409824200832048620804280663000520c001850800c2518c261806c0000618c04188680100519003180c3180c3180c4180a3200a118ca3184a0304a3184a3200a4180a308ca4200842008420843280804008320c43184a6004a3184a5180880008418c4318882110831904318c6410c6318c6219063110601986318c6128c6318c6309464014630186209863018600246309463094630186318c6508c6318c6618068080621906318c6410c6318c6018cc310c8218c8118ca2110811946118ca328c2518c20094c3014830186109882018810206318c66090250182018cc608c4418c481802a080281802518c2610c2518c2318c6128c6318c6518463284611946318c6030c6318c6309461194630186508c6318c610206328460404630186318c6508c6318c6618068080661806318c6030c6318c6300cc400ca308ca300cc3010a0098a300cc118ca308ca3010a4010830148400ca40108002083184a4110431904308ca500c8310c86080a8000822088308ca418c4320c4000d2300cc208cc100d02010c1090c100d0318c6508c60011040108401466000c3090860180430426110051900008d0600c6410c681802c000082000518c2618c0520c0300cc308ca308ca5004c60848318c6300cc040c2328c2318884108831942518086100843042330440504233082310c8508c6328c2618068080662802320c4040c2328c2318c6508c6318c6418866088601986318c6508c6318c6311065010630946410c6600c600a0632846508c631106318c6600c6318c6618069000641886318c6600c6318c6218c8808c0618c081840a084081840618c0808c0618c022104801006094082000c00008184062840808c0618c0418c4900c0618c091800c000091800618c0900c0618c0318c6410c6318c6518466104651846318c6030c6318c6320864188630946520066180651846328460404632086318c6600c6318c6618069000661806318c6410c6318c6

/-- The result of the two matches of each of the six pairs, coded in base three. -/
def code (d : Fin 6 → Fin 3) : ℕ :=
  (d 0 : ℕ) + 3 * d 1 + 9 * d 2 + 27 * d 3 + 81 * d 4 + 243 * d 5

def entry (s i : ℕ) : ℕ := (big >>> (5 * (4 * s + i))) % 32

def digit (s k : ℕ) : ℕ := s / 3 ^ k % 3

/-- The six pairs. -/
def lo : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def hi : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Table facts checked by the kernel. -/
def checkSum : Bool :=
  (List.range 729).all fun s => entry s 0 + entry s 1 + entry s 2 + entry s 3 == 24

def checkMono : Bool :=
  (List.range 729).all fun s => (List.finRange 6).all fun k =>
    digit s k == 2 ||
      (decide (entry s (lo k) ≤ entry (s + 3 ^ (k : ℕ)) (lo k)) &&
        decide (entry (s + 3 ^ (k : ℕ)) (hi k) ≤ entry s (hi k)))

/-- How a transposition of players acts on the coded results. -/
def move (τ : Fin 6 → Fin 6) (flip : Fin 6 → Bool) (s : ℕ) : ℕ :=
  ((List.finRange 6).map fun k =>
    (if flip k then 2 - digit s k else digit s k) * 3 ^ (τ k : ℕ)).sum

def checkSym (σ : Fin 4 → Fin 4) (τ : Fin 6 → Fin 6) (flip : Fin 6 → Bool) : Bool :=
  (List.range 729).all fun s => (List.finRange 4).all fun i =>
    entry (move τ flip s) (σ i) == entry s i

lemma checkSum_true : checkSum = true := by decide +kernel
lemma checkMono_true : checkMono = true := by decide +kernel
lemma sym01 : checkSym (Equiv.swap 0 1) ![0, 3, 4, 1, 2, 5]
    ![true, false, false, false, false, false] = true := by decide +kernel
lemma sym12 : checkSym (Equiv.swap 1 2) ![1, 0, 2, 3, 5, 4]
    ![false, false, false, true, false, false] = true := by decide +kernel
lemma sym23 : checkSym (Equiv.swap 2 3) ![0, 2, 1, 4, 3, 5]
    ![false, false, false, false, false, true] = true := by decide +kernel

/-- The winner distribution after the results `d`. -/
noncomputable def table (d : Fin 6 → Fin 3) : Fin 4 → ℝ := fun i => entry (code d) i / 24

/-- Play pair `(a 0, b 0)` twice, then the next pair, and so on; `d k` counts the wins of `a k`. -/
def build : (m : ℕ) → (Fin m → Fin 4) → (Fin m → Fin 4) →
    ((Fin m → Fin 3) → Tournament 4) → Tournament 4
  | 0, _, _, leaf => leaf Fin.elim0
  | m + 1, a, b, leaf =>
      .play (a 0) (b 0) fun w => .play (a 0) (b 0) fun w' =>
        build m (Fin.tail a) (Fin.tail b) fun d =>
          leaf (Fin.cons (⟨w.toNat + w'.toNat, by
            have := Bool.toNat_le w; have := Bool.toNat_le w'; omega⟩ : Fin 3) d)

noncomputable def T : Tournament 4 := build 6 lo hi fun d => .done (table d)

/-- Probability of `x` wins out of two when each is won with probability `p` and lost with `p'`. -/
def B (p p' : ℝ) (x : Fin 3) : ℝ := ![p' ^ 2, 2 * p * p', p ^ 2] x

def weight (P : Fin 4 → Fin 4 → ℝ) {m : ℕ} (a b : Fin m → Fin 4) (d : Fin m → Fin 3) : ℝ :=
  ∏ k, B (P (a k) (b k)) (P (b k) (a k)) (d k)

lemma winProb_build (P : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    ∀ (m : ℕ) (a b : Fin m → Fin 4) (leaf : (Fin m → Fin 3) → Tournament 4),
      winProb P i (build m a b leaf) = ∑ d, weight P a b d * winProb P i (leaf d) := by
  intro m
  induction m with
  | zero =>
    intro a b leaf
    simp only [build, weight, univ_unique, sum_singleton, univ_eq_empty, prod_empty, one_mul]
    exact congrArg (fun z => winProb P i (leaf z)) (Subsingleton.elim _ _)
  | succ m ih =>
    intro a b leaf
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin 3).sum_comp, Fintype.sum_prod_type]
    have w : ∀ (x : Fin 3) (d : Fin m → Fin 3), weight P a b (Fin.cons x d) =
        B (P (a 0) (b 0)) (P (b 0) (a 0)) x * weight P (Fin.tail a) (Fin.tail b) d := by
      intro x d
      simp [weight, Fin.prod_univ_succ, Fin.tail]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, w, mul_assoc, ← mul_sum]
    simp only [build, winProb, ih, Fin.sum_univ_three, B, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    ring

/-! ### Well-formedness and honesty -/

lemma code_lt (d : Fin 6 → Fin 3) : code d < 729 := by
  unfold code
  have := (d 0).isLt; have := (d 1).isLt; have := (d 2).isLt
  have := (d 3).isLt; have := (d 4).isLt; have := (d 5).isLt
  omega

lemma digit_code (d : Fin 6 → Fin 3) (k : Fin 6) : digit (code d) k = d k := by
  unfold code digit
  have := (d 0).isLt; have := (d 1).isLt; have := (d 2).isLt
  have := (d 3).isLt; have := (d 4).isLt; have := (d 5).isLt
  fin_cases k <;> norm_num <;> omega

lemma table_sum (d : Fin 6 → Fin 3) : ∑ i, table d i = 1 := by
  have h := checkSum_true
  unfold checkSum at h
  rw [List.all_eq_true] at h
  have := h (code d) (List.mem_range.2 (code_lt d))
  rw [beq_iff_eq] at this
  simp only [table, Fin.sum_univ_four, ← add_div]
  rw [div_eq_one_iff_eq (by norm_num)]
  exact_mod_cast this

lemma code_update (d : Fin 6 → Fin 3) (k : Fin 6) (x y : Fin 3) (h : (y : ℕ) = x + 1) :
    code (Function.update d k y) = code (Function.update d k x) + 3 ^ (k : ℕ) := by
  unfold code
  fin_cases k <;> simp [Function.update, h] <;> ring

lemma table_mono (d : Fin 6 → Fin 3) (k : Fin 6) (x y : Fin 3) (h : (y : ℕ) = x + 1) :
    table (Function.update d k x) (lo k) ≤ table (Function.update d k y) (lo k) ∧
    table (Function.update d k y) (hi k) ≤ table (Function.update d k x) (hi k) := by
  have c := checkMono_true
  unfold checkMono at c
  rw [List.all_eq_true] at c
  have c1 := c _ (List.mem_range.2 (code_lt (Function.update d k x)))
  rw [List.all_eq_true] at c1
  have c2 := c1 k (List.mem_finRange k)
  rw [digit_code, Function.update_self] at c2
  have hx : (x : ℕ) ≠ 2 := by have := y.isLt; omega
  simp only [Bool.or_eq_true, beq_iff_eq, hx, false_or, Bool.and_eq_true, decide_eq_true_eq] at c2
  rw [← code_update d k x y h] at c2
  constructor
  · unfold table
    exact div_le_div_of_nonneg_right (by exact_mod_cast c2.1) (by norm_num)
  · unfold table
    exact div_le_div_of_nonneg_right (by exact_mod_cast c2.2) (by norm_num)

lemma wf_build : ∀ (m : ℕ) (a b : Fin m → Fin 4) (leaf : (Fin m → Fin 3) → Tournament 4),
    (∀ k, a k ≠ b k) → (∀ d, WellFormed (leaf d)) → WellFormed (build m a b leaf) := by
  intro m
  induction m with
  | zero => intro a b leaf _ h; exact h _
  | succ m ih =>
    intro a b leaf hab h
    exact ⟨hab 0, fun w => ⟨hab 0, fun w' => ih _ _ _ (fun k => hab k.succ) fun d => h _⟩⟩

/-- A leaf table is monotone for the pairs `(a k, b k)`. -/
def Mono {m : ℕ} (a b : Fin m → Fin 4) (leaf : (Fin m → Fin 3) → Tournament 4) : Prop :=
  ∀ P, Matches P → ∀ (d : Fin m → Fin 3) (k : Fin m) (x y : Fin 3), (y : ℕ) = x + 1 →
    winProb P (a k) (leaf (Function.update d k x)) ≤
      winProb P (a k) (leaf (Function.update d k y)) ∧
    winProb P (b k) (leaf (Function.update d k y)) ≤
      winProb P (b k) (leaf (Function.update d k x))

lemma weight_nonneg {P : Fin 4 → Fin 4 → ℝ} (hP : Matches P) {m : ℕ} (a b : Fin m → Fin 4)
    (d : Fin m → Fin 3) : 0 ≤ weight P a b d := by
  refine prod_nonneg fun k _ => ?_
  have h1 := hP.1 (a k) (b k)
  have h2 := hP.1 (b k) (a k)
  unfold B
  generalize d k = x
  fin_cases x <;> simp <;> positivity

lemma honest_build : ∀ (m : ℕ) (a b : Fin m → Fin 4) (leaf : (Fin m → Fin 3) → Tournament 4),
    (∀ d, Honest (leaf d)) → Mono a b leaf → Honest (build m a b leaf) := by
  intro m
  induction m with
  | zero => intro a b leaf h _; exact h _
  | succ m ih =>
    intro a b leaf h hm
    -- the value after the first pair ended with `x` wins
    have step : ∀ P, Matches P → ∀ x y : Fin 3, (y : ℕ) = x + 1 →
        winProb P (a 0) (build m (Fin.tail a) (Fin.tail b) fun d => leaf (Fin.cons x d)) ≤
          winProb P (a 0) (build m (Fin.tail a) (Fin.tail b) fun d => leaf (Fin.cons y d)) ∧
        winProb P (b 0) (build m (Fin.tail a) (Fin.tail b) fun d => leaf (Fin.cons y d)) ≤
          winProb P (b 0) (build m (Fin.tail a) (Fin.tail b) fun d => leaf (Fin.cons x d)) := by
      intro P hP x y hxy
      have key : ∀ d : Fin m → Fin 3,
          winProb P (a 0) (leaf (Fin.cons x d)) ≤ winProb P (a 0) (leaf (Fin.cons y d)) ∧
          winProb P (b 0) (leaf (Fin.cons y d)) ≤ winProb P (b 0) (leaf (Fin.cons x d)) := by
        intro d
        have := hm P hP (Fin.cons x d) 0 x y hxy
        rwa [Fin.update_cons_zero, Fin.update_cons_zero] at this
      simp only [winProb_build]
      exact ⟨sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (key d).1 (weight_nonneg hP _ _ d),
        sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (key d).2 (weight_nonneg hP _ _ d)⟩
    have rest : ∀ x : Fin 3, Honest (build m (Fin.tail a) (Fin.tail b) fun d => leaf (Fin.cons x d)) := by
      intro x
      refine ih _ _ _ (fun d => h _) fun P hP d k u v huv => ?_
      have := hm P hP (Fin.cons x d) k.succ u v huv
      rwa [← Fin.cons_update, ← Fin.cons_update] at this
    refine ⟨fun P hP => ?_, fun w => ⟨fun P hP => ?_, fun w' => rest _⟩⟩
    · have s01 := step P hP 0 1 rfl
      have s12 := step P hP 1 2 rfl
      have h1 := hP.1 (a 0) (b 0)
      have h2 := hP.1 (b 0) (a 0)
      simp only [winProb, Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left s01.1 h1, mul_le_mul_of_nonneg_left s01.1 h2,
          mul_le_mul_of_nonneg_left s12.1 h1, mul_le_mul_of_nonneg_left s12.1 h2]
      · nlinarith [mul_le_mul_of_nonneg_left s01.2 h1, mul_le_mul_of_nonneg_left s01.2 h2,
          mul_le_mul_of_nonneg_left s12.2 h1, mul_le_mul_of_nonneg_left s12.2 h2]
    · cases w
      · simpa only [Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk] using step P hP 0 1 rfl
      · simpa only [Bool.toNat_true, Bool.toNat_false, Nat.reduceAdd, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk] using step P hP 1 2 rfl

lemma wf_T : WellFormed T := by
  refine wf_build _ _ _ _ (fun k => by fin_cases k <;> decide) fun d => ⟨fun k => ?_, table_sum d⟩
  unfold table; positivity

lemma honest_T : Honest T :=
  honest_build _ _ _ _ (fun _ => trivial) fun _ _ d k x y h => table_mono d k x y h

/-! ### Symmetry -/

lemma winProb_T (P : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    winProb P i T = ∑ d, weight P lo hi d * table d i := by
  rw [T, winProb_build]; rfl

/-- The permutations for which the symmetry identity holds. -/
def Good (σ : Equiv.Perm (Fin 4)) : Prop :=
  ∀ P Q : Fin 4 → Fin 4 → ℝ, (∀ i j, Q (σ i) (σ j) = P i j) → ∀ i, winProb P i T = winProb Q (σ i) T

lemma good_of_check (σ : Equiv.Perm (Fin 4)) (τ : Fin 6 → Fin 6) (flip : Fin 6 → Bool)
    (hτ : Function.Involutive τ) (hf : ∀ k, flip (τ k) = flip k)
    (ends : ∀ k, if flip k then lo (τ k) = σ (hi k) ∧ hi (τ k) = σ (lo k)
      else lo (τ k) = σ (lo k) ∧ hi (τ k) = σ (hi k))
    (hc : checkSym σ τ flip = true) : Good σ := by
  intro P Q hQ i
  let e : Fin 6 → Fin 3 → Fin 3 := fun k x => if flip k then Fin.rev x else x
  have einv : ∀ k x, e k (e k x) = x := by
    intro k x; simp only [e]; split_ifs <;> simp
  let Φ : (Fin 6 → Fin 3) → (Fin 6 → Fin 3) := fun d k => e (τ k) (d (τ k))
  have Φinv : Function.Involutive Φ := by
    intro d; funext k
    have he : e (τ k) = e k := by funext x; simp [e, hf]
    simp only [Φ, hτ k, he]
    exact einv k (d k)
  have Φτ : ∀ d k, Φ d (τ k) = e k (d k) := by
    intro d k; simp only [Φ, hτ k]
  have hw : ∀ d, weight Q lo hi (Φ d) = weight P lo hi d := by
    intro d
    unfold weight
    rw [← Equiv.prod_comp (Function.Involutive.toPerm τ hτ)]
    refine prod_congr rfl fun k _ => ?_
    simp only [Function.Involutive.coe_toPerm, Φτ, e]
    have h := ends k
    split_ifs at h ⊢
    · rw [h.1, h.2, hQ, hQ]
      generalize d k = x
      fin_cases x <;> simp [B] <;> ring
    · rw [h.1, h.2, hQ, hQ]
  have ht : ∀ d, table (Φ d) (σ i) = table d i := by
    intro d
    unfold checkSym at hc
    rw [List.all_eq_true] at hc
    have c1 := hc _ (List.mem_range.2 (code_lt d))
    rw [List.all_eq_true] at c1
    have c2 := c1 i (List.mem_finRange i)
    rw [beq_iff_eq] at c2
    have hm : move τ flip (code d) = code (Φ d) := by
      have : move τ flip (code d) = ∑ k, ((Φ d (τ k) : Fin 3) : ℕ) * 3 ^ (τ k : ℕ) := by
        unfold move
        rw [Fin.sum_univ_def]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        rw [digit_code, Φτ]
        simp only [e]
        split_ifs
        · rw [Fin.val_rev]; congr 1; omega
        · rfl
      rw [this]
      have := Equiv.sum_comp (Function.Involutive.toPerm τ hτ)
        (fun k => ((Φ d k : Fin 3) : ℕ) * 3 ^ (k : ℕ))
      simp only [Function.Involutive.coe_toPerm] at this
      rw [this]
      simp only [Fin.sum_univ_six, code]
      norm_num
      ring
    unfold table
    rw [← hm, c2]
  rw [winProb_T, winProb_T, ← Equiv.sum_comp (Function.Involutive.toPerm Φ Φinv) fun d => weight Q lo hi d * table d (σ i)]
  refine sum_congr rfl fun d _ => ?_
  simp only [Function.Involutive.coe_toPerm, hw, ht]

lemma symmetric_T : Symmetric T := by
  intro σ
  have all : ∀ σ : Equiv.Perm (Fin 4), Good σ := by
    intro σ
    have gen : σ ∈ Submonoid.closure
        (Set.range fun k : Fin 3 => Equiv.swap k.castSucc k.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction gen using Submonoid.closure_induction with
    | mem s hs =>
      obtain ⟨k, rfl⟩ := hs
      fin_cases k
      · exact good_of_check (Equiv.swap 0 1) ![0, 3, 4, 1, 2, 5]
          ![true, false, false, false, false, false]
          (by unfold Function.Involutive; decide) (by decide) (by decide) sym01
      · exact good_of_check (Equiv.swap 1 2) ![1, 0, 2, 3, 5, 4]
          ![false, false, false, true, false, false]
          (by unfold Function.Involutive; decide) (by decide) (by decide) sym12
      · exact good_of_check (Equiv.swap 2 3) ![0, 2, 1, 4, 3, 5]
          ![false, false, false, false, false, true]
          (by unfold Function.Involutive; decide) (by decide) (by decide) sym23
    | one => intro P Q h i; simp only [Equiv.Perm.one_apply] at h ⊢
             rw [show Q = P from funext₂ h]
    | mul s t _ _ hs ht =>
      intro P Q h i
      let M : Fin 4 → Fin 4 → ℝ := fun i j => P (t.symm i) (t.symm j)
      have h1 := ht P M (fun i j => by simp [M]) i
      have h2 := hs M Q (fun i j => by
        have := h (t.symm i) (t.symm j)
        simpa [M, Equiv.Perm.mul_apply] using this) (t i)
      rw [h1, h2, Equiv.Perm.mul_apply]
  intro P Q _ h i
  exact all σ P Q h i

/-! ## The matrices -/

/-- Players 0, 1 are equal, players 2, 3 are equal, and each of 0, 1 always beats 2 and 3. -/
noncomputable def P0 : Fin 4 → Fin 4 → ℝ :=
  ![![1/2, 1/2, 1, 1], ![1/2, 1/2, 1, 1], ![0, 0, 1/2, 1/2], ![0, 0, 1/2, 1/2]]

/-- A strictly doubly monotone matrix. -/
noncomputable def S0 : Fin 4 → Fin 4 → ℝ := fun i j => 1 / 2 + ((j : ℝ) - i) / 8

noncomputable def Pt (t : ℝ) : Fin 4 → Fin 4 → ℝ := fun i j => (1 - t) * P0 i j + t * S0 i j

lemma matches_P0 : Matches P0 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [P0] <;> norm_num

lemma matches_S0 : Matches S0 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [S0] <;> norm_num

lemma matches_Pt {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Matches (Pt t) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg (by linarith) (matches_P0.1 i j))
    (mul_nonneg t0 (matches_S0.1 i j)), fun i j => ?_⟩
  unfold Pt
  linear_combination (1 - t) * matches_P0.2 i j + t * matches_S0.2 i j

lemma P0_col (j : Fin 4) : Antitone fun i => P0 i j := by
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i <;> fin_cases j <;> simp [P0] <;> norm_num

lemma P0_row (i : Fin 4) : Monotone fun j => P0 i j := by
  refine Fin.monotone_iff_le_succ.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [P0] <;> norm_num

lemma Pt_strict {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) :
    (∀ j, StrictAnti fun i => Pt t i j) ∧ ∀ i, StrictMono fun j => Pt t i j := by
  constructor
  · intro j a b hab
    have h1 := mul_le_mul_of_nonneg_left (P0_col j hab.le) (show 0 ≤ 1 - t by linarith)
    have h2 : S0 b j < S0 a j := by
      have : (a : ℝ) < b := by exact_mod_cast hab
      unfold S0; linarith
    have := mul_lt_mul_of_pos_left h2 t0
    simp only [Pt] at h1 ⊢
    linarith
  · intro i a b hab
    have h1 := mul_le_mul_of_nonneg_left (P0_row i hab.le) (show 0 ≤ 1 - t by linarith)
    have h2 : S0 i a < S0 i b := by
      have : (a : ℝ) < b := by exact_mod_cast hab
      unfold S0; linarith
    have := mul_lt_mul_of_pos_left h2 t0
    simp only [Pt] at h1 ⊢
    linarith

lemma value_P0 : winProb P0 0 T = 11 / 48 := by
  have e : ∀ d : Fin 6 → Fin 3, weight P0 lo hi d * table d 0 =
      if d 1 = 2 ∧ d 2 = 2 ∧ d 3 = 2 ∧ d 4 = 2 then
        B (1/2) (1/2) (d 0) * B (1/2) (1/2) (d 5) * table ![d 0, 2, 2, 2, 2, d 5] 0 else 0 := by
    intro d
    have w : weight P0 lo hi d = B (1/2) (1/2) (d 0) * B 1 0 (d 1) * B 1 0 (d 2) * B 1 0 (d 3) *
        B 1 0 (d 4) * B (1/2) (1/2) (d 5) := by
      simp [weight, Fin.prod_univ_six, lo, hi, P0]
    have z : ∀ x : Fin 3, B 1 0 x = if x = 2 then 1 else 0 := by
      intro x; fin_cases x <;> simp [B]
    rw [w, z, z, z, z]
    by_cases h : d 1 = 2 ∧ d 2 = 2 ∧ d 3 = 2 ∧ d 4 = 2
    · rw [ite_eq_left h]
      obtain ⟨h1, h2, h3, h4⟩ := h
      have : d = ![d 0, 2, 2, 2, 2, d 5] := by
        funext k; fin_cases k <;> simp [h1, h2, h3, h4]
      rw [← this]
      simp [h1, h2, h3, h4]
    · rw [ite_eq_right h]
      simp only [not_and_or] at h
      rcases h with h | h | h | h <;> simp [h]
  have res : ∑ d, weight P0 lo hi d * table d 0 =
      ∑ x : Fin 3, ∑ y : Fin 3, B (1/2) (1/2) x * B (1/2) (1/2) y * table ![x, 2, 2, 2, 2, y] 0 := by
    rw [sum_congr rfl fun d _ => e d, ← sum_filter, ← Fintype.sum_prod_type']
    symm
    refine sum_bij' (fun p _ => ![p.1, 2, 2, 2, 2, p.2]) (fun d _ => (d 0, d 5)) ?_ ?_ ?_ ?_ ?_
    · intro p _; simp
    · intro d _; simp
    · intro p _; simp
    · intro d hd
      obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 hd).2
      funext k; fin_cases k <;> simp [h1, h2, h3, h4]
    · intro p _; simp
  rw [winProb_T, res]
  have v : ∀ x y : Fin 3, table ![x, 2, 2, 2, 2, y] 0 =
      (entry (x + 240 + 243 * y) 0 : ℝ) / 24 := by
    intro x y
    have : code ![x, 2, 2, 2, 2, y] = x + 240 + 243 * y := by
      simp [code]
    simp [table, this]
  simp only [v, Fin.sum_univ_three, B, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two]
  have n00 : entry (0 + 240 + 243 * 0) 0 = 6 := by decide +kernel
  have n01 : entry (0 + 240 + 243 * 1) 0 = 4 := by decide +kernel
  have n02 : entry (0 + 240 + 243 * 2) 0 = 6 := by decide +kernel
  have n10 : entry (1 + 240 + 243 * 0) 0 = 6 := by decide +kernel
  have n11 : entry (1 + 240 + 243 * 1) 0 = 4 := by decide +kernel
  have n12 : entry (1 + 240 + 243 * 2) 0 = 6 := by decide +kernel
  have n20 : entry (2 + 240 + 243 * 0) 0 = 6 := by decide +kernel
  have n21 : entry (2 + 240 + 243 * 1) 0 = 8 := by decide +kernel
  have n22 : entry (2 + 240 + 243 * 2) 0 = 6 := by decide +kernel
  rw [n00, n01, n02, n10, n11, n12, n20, n21, n22]
  norm_num

/-! ## The conjecture is false -/

lemma quarter_le_Astar : ∀ x ∈ Astar 4, (1 / 4 : ℝ) ≤ x 0 := by
  have : Astar 4 ⊆ {x | (1 / 4 : ℝ) ≤ x 0} := by
    refine convexHull_min ?_ (convex_halfSpace_ge (LinearMap.proj (R := ℝ) (0 : Fin 4)).isLinear _)
    rintro _ ⟨G, hG, rfl⟩
    have h0 := hG 0
    have a : (G 0).1 = 0 := le_antisymm h0.1 (Fin.zero_le _)
    have b : (G 0).2 = 0 := le_antisymm h0.2.1 (Fin.zero_le _)
    have two : 2 ≤ indeg G 0 := by
      have c1 : 0 < (univ.filter fun i => (G i).1 = 0).card := card_pos.2 ⟨0, by simp [a]⟩
      have c2 : 0 < (univ.filter fun i => (G i).2 = 0).card := card_pos.2 ⟨0, by simp [b]⟩
      unfold indeg; omega
    have : (2 : ℝ) ≤ indeg G 0 := by exact_mod_cast two
    simp only [Set.mem_setOf_eq, vec]
    push_cast
    linarith
  exact fun x hx => this hx

/-- There is an honest symmetric tournament and a strictly doubly monotone `P` for which the best
player wins with probability below `1/4`. -/
theorem best_player_below_quarter :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ winProb (Pt t) 0 T < 1 / 4 := by
  have hB : ∀ (i j : Fin 4) (x : Fin 3), Continuous fun t : ℝ => B (Pt t i j) (Pt t j i) x := by
    intro i j x
    unfold B Pt
    fin_cases x <;> simp <;> fun_prop
  have cont : Continuous fun t : ℝ => winProb (Pt t) 0 T := by
    have h : Continuous fun t : ℝ => ∑ d, (∏ k, B (Pt t (lo k) (hi k)) (Pt t (hi k) (lo k)) (d k)) *
        table d 0 :=
      continuous_finsetSum (univ : Finset (Fin 6 → Fin 3)) fun d _ =>
        (continuous_finsetProd (univ : Finset (Fin 6)) fun k _ => hB _ _ (d k)).mul
          continuous_const
    exact h.congr fun t => (winProb_T (Pt t) 0).symm
  have at0 : winProb (Pt 0) 0 T < 1 / 4 := by
    have : Pt 0 = P0 := by funext i j; simp [Pt]
    rw [this, value_P0]; norm_num
  have ev : ∀ᶠ t in nhds (0 : ℝ), winProb (Pt t) 0 T < 1 / 4 ∧ t < 1 :=
    (cont.continuousAt.eventually_lt continuousAt_const at0).and (eventually_lt_nhds one_pos)
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 ev
  have := h (show dist (ε / 2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  exact ⟨ε / 2, by linarith, this.2.le, this.1⟩

/-- **Conjecture 4.2 of Hegarty, Martinsson and Wedin is false for `n = 4`.** -/
theorem conjecture_4_2_false : closure (Achievable 4) ≠ Astar 4 := by
  intro h
  obtain ⟨t, t0, t1, hlt⟩ := best_player_below_quarter
  have mem : (fun k => winProb (Pt t) k T) ∈ Achievable 4 := by
    have s := Pt_strict t0 t1
    exact ⟨T, wf_T, symmetric_T, honest_T, Pt t,
      ⟨matches_Pt t0.le t1, fun j => (s.1 j).antitone, fun i => (s.2 i).monotone⟩, rfl⟩
  have := quarter_le_Astar _ (h ▸ subset_closure mem)
  linarith

#print axioms conjecture_4_2_false
#print axioms best_player_below_quarter

end HonestTournament
