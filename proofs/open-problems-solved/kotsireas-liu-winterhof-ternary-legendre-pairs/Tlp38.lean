/-!
# Formal verification of a ternary Legendre pair of length 38

Pure Lean 4 kernel-checked proof for the explicit ternary Legendre pair `(seqA, seqB)`
of length `l = 38` recorded in `swarm6/kotsireas-tlp/REPORT.md` (addressing
Conjecture 10 of Kotsireas, Liu, and Winterhof, arXiv:2611.31067v1).

No `sorry`, no `admit`, no `native_decide`, no extra axioms.
-/

namespace Tlp38

/-- Length of the ternary Legendre pair. -/
def len : Nat := 38

/-- Exponent sequence `A` over `{0, 1, 2}` representing `c_j = xi_3^{A[j]}`. -/
def seqA : List Nat :=
  [1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 0, 0, 0, 2, 2, 0, 2, 1, 0,
   1, 0, 2, 2, 1, 1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1]

/-- Exponent sequence `B` over `{0, 1, 2}` representing `c_j = xi_3^{B[j]}`. -/
def seqB : List Nat :=
  [1, 1, 1, 0, 1, 1, 2, 0, 0, 0, 1, 2, 0, 1, 2, 2, 0, 2, 0,
   2, 2, 2, 0, 2, 0, 1, 0, 1, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1]

/-! ## Eisenstein integers `Z[xi_3]` -/

/-- Elements of `Z[xi_3]` represented as `(a, b) ↦ a + b * xi_3`, where `xi_3^2 = -1 - xi_3`. -/
abbrev Eisenstein := Int × Int

def eAdd (x y : Eisenstein) : Eisenstein :=
  (x.1 + y.1, x.2 + y.2)

def eMul (x y : Eisenstein) : Eisenstein :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eConj (x : Eisenstein) : Eisenstein :=
  (x.1 - x.2, -x.2)

/-- `xi_3^r` in the `(1, xi_3)` basis: `1 ↦ (1, 0)`, `xi_3 ↦ (0, 1)`, `xi_3^2 ↦ (-1, -1)`. -/
def xi3Pow (r : Nat) : Eisenstein :=
  match r % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

theorem xi3_sq : eMul (xi3Pow 1) (xi3Pow 1) = (-1, -1) := rfl

theorem xi3_sum_zero : eAdd (eAdd (xi3Pow 0) (xi3Pow 1)) (xi3Pow 2) = (0, 0) := rfl

theorem xi3Pow_mul_conj (a b : Nat) :
    eMul (xi3Pow a) (eConj (xi3Pow b)) = xi3Pow ((a + 2 * b) % 3) := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hmod : (a + 2 * b) % 3 = (a % 3 + 2 * (b % 3)) % 3 := by omega
  rw [hmod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [xi3Pow, eMul, eConj, ha, hb]

/-! ## Compositions, difference counts, and PAF -/

def countVal (xs : List Nat) (r : Nat) : Nat :=
  xs.foldl (fun acc x => if x == r then acc + 1 else acc) 0

def diffAt (xs : List Nat) (s j : Nat) : Nat :=
  (xs.getD j 0 + 2 * xs.getD ((j + s) % len) 0) % 3

def diffCountSeq (xs : List Nat) (s r : Nat) : Nat :=
  (List.range len).foldl (fun acc j => if diffAt xs s j == r then acc + 1 else acc) 0

def diffCount (s r : Nat) : Nat :=
  diffCountSeq seqA s r + diffCountSeq seqB s r

def pafSeq (xs : List Nat) (s : Nat) : Eisenstein :=
  (List.range len).foldl
    (fun acc j =>
      eAdd acc (eMul (xi3Pow (xs.getD j 0)) (eConj (xi3Pow (xs.getD ((j + s) % len) 0)))))
    (0, 0)

def pafSum (s : Nat) : Eisenstein :=
  eAdd (pafSeq seqA s) (pafSeq seqB s)

def eFromCounts (n0 n1 n2 : Nat) : Eisenstein :=
  ((n0 : Int) - (n2 : Int), (n1 : Int) - (n2 : Int))

private theorem eAdd_assoc (x y z : Eisenstein) : eAdd (eAdd x y) z = eAdd x (eAdd y z) := by
  cases x; cases y; cases z
  simp [eAdd, Int.add_assoc]

private theorem foldl_paf_eq_counts (xs : List Nat) (s : Nat) :
    ∀ (js : List Nat) (n0 n1 n2 : Nat),
      js.foldl
        (fun acc j =>
          eAdd acc (eMul (xi3Pow (xs.getD j 0)) (eConj (xi3Pow (xs.getD ((j + s) % len) 0)))))
        (eFromCounts n0 n1 n2) =
      eFromCounts
        (js.foldl (fun acc j => if diffAt xs s j == 0 then acc + 1 else acc) n0)
        (js.foldl (fun acc j => if diffAt xs s j == 1 then acc + 1 else acc) n1)
        (js.foldl (fun acc j => if diffAt xs s j == 2 then acc + 1 else acc) n2) := by
  intro js
  induction js with
  | nil =>
    intro n0 n1 n2
    rfl
  | cons j js ih =>
    intro n0 n1 n2
    simp only [List.foldl_cons]
    rw [xi3Pow_mul_conj]
    change js.foldl _ (eAdd (eFromCounts n0 n1 n2) (xi3Pow (diffAt xs s j))) = _
    have hmod : diffAt xs s j = 0 ∨ diffAt xs s j = 1 ∨ diffAt xs s j = 2 := by
      simp [diffAt]; omega
    rcases hmod with h | h | h
    · have hstep : eAdd (eFromCounts n0 n1 n2) (xi3Pow (diffAt xs s j)) = eFromCounts (n0 + 1) n1 n2 := by
        simp [h, eAdd, eFromCounts, xi3Pow]
        omega
      rw [hstep, h]
      exact ih (n0 + 1) n1 n2
    · have hstep : eAdd (eFromCounts n0 n1 n2) (xi3Pow (diffAt xs s j)) = eFromCounts n0 (n1 + 1) n2 := by
        simp [h, eAdd, eFromCounts, xi3Pow]
        omega
      rw [hstep, h]
      exact ih n0 (n1 + 1) n2
    · have hstep : eAdd (eFromCounts n0 n1 n2) (xi3Pow (diffAt xs s j)) = eFromCounts n0 n1 (n2 + 1) := by
        simp [h, eAdd, eFromCounts, xi3Pow]
        omega
      rw [hstep, h]
      exact ih n0 n1 (n2 + 1)

theorem pafSeq_eq_eFromCounts (xs : List Nat) (s : Nat) :
    pafSeq xs s = eFromCounts (diffCountSeq xs s 0) (diffCountSeq xs s 1) (diffCountSeq xs s 2) := by
  have h0 : (0, 0) = eFromCounts 0 0 0 := rfl
  unfold pafSeq diffCountSeq
  rw [h0]
  exact foldl_paf_eq_counts xs s (List.range len) 0 0 0

theorem pafSum_eq_eFromCounts (s : Nat) :
    pafSum s = eFromCounts (diffCount s 0) (diffCount s 1) (diffCount s 2) := by
  unfold pafSum diffCount
  rw [pafSeq_eq_eFromCounts seqA s, pafSeq_eq_eFromCounts seqB s]
  simp only [eAdd, eFromCounts, Prod.mk.injEq]
  constructor <;> omega

/-! ## Part (a): Lengths and ternary alphabet -/

theorem seqA_length : seqA.length = 38 := by decide

theorem seqB_length : seqB.length = 38 := by decide

theorem seqA_entries_lt_three : ∀ x ∈ seqA, x < 3 := by decide

theorem seqB_entries_lt_three : ∀ x ∈ seqB, x < 3 := by decide

/-! ## Part (b): Symbol compositions `(12, 13, 13)` -/

theorem seqA_composition :
    (countVal seqA 0, countVal seqA 1, countVal seqA 2) = (12, 13, 13) := by decide

theorem seqB_composition :
    (countVal seqB 0, countVal seqB 1, countVal seqB 2) = (12, 13, 13) := by decide

/-! ## Part (c): Exact difference counts and `PAF(A, s) + PAF(B, s) = -2` -/

private def checkAllDiffCounts : Bool :=
  (List.range len).all (fun s =>
    s == 0 ||
    (diffCount s 0 == 24 && diffCount s 1 == 26 && diffCount s 2 == 26))

private theorem checkAllDiffCounts_true : checkAllDiffCounts = true := by decide

theorem diff_counts_all_nonzero (s : Fin 38) (hs : s.val ≠ 0) :
    (diffCount s.val 0, diffCount s.val 1, diffCount s.val 2) = (24, 26, 26) := by
  have hmem : s.val ∈ List.range len := List.mem_range.mpr s.isLt
  have h := List.all_eq_true.mp checkAllDiffCounts_true s.val hmem
  have hs' : (s.val == 0) = false := beq_eq_false_iff_ne.mpr hs
  simp only [hs', Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

theorem pafSum_all_nonzero (s : Fin 38) (hs : s.val ≠ 0) :
    pafSum s.val = (-2, 0) := by
  rw [pafSum_eq_eFromCounts s.val]
  have h := diff_counts_all_nonzero s hs
  have h0 : diffCount s.val 0 = 24 := congrArg Prod.fst h
  have h1 : diffCount s.val 1 = 26 := congrArg (fun p => p.2.1) h
  have h2 : diffCount s.val 2 = 26 := congrArg (fun p => p.2.2) h
  rw [h0, h1, h2]
  decide

/-! ## Summary theorem -/

theorem tlp38_verified :
    seqA.length = 38 ∧
    seqB.length = 38 ∧
    (∀ x ∈ seqA, x < 3) ∧
    (∀ x ∈ seqB, x < 3) ∧
    (countVal seqA 0, countVal seqA 1, countVal seqA 2) = (12, 13, 13) ∧
    (countVal seqB 0, countVal seqB 1, countVal seqB 2) = (12, 13, 13) ∧
    (∀ s : Fin 38, s.val ≠ 0 →
      (diffCount s.val 0, diffCount s.val 1, diffCount s.val 2) = (24, 26, 26) ∧
      pafSum s.val = (-2, 0)) :=
  ⟨seqA_length, seqB_length,
   seqA_entries_lt_three, seqB_entries_lt_three,
   seqA_composition, seqB_composition,
   fun s hs => ⟨diff_counts_all_nonzero s hs, pafSum_all_nonzero s hs⟩⟩

#print axioms seqA_length
#print axioms seqB_length
#print axioms seqA_entries_lt_three
#print axioms seqB_entries_lt_three
#print axioms seqA_composition
#print axioms seqB_composition
#print axioms diff_counts_all_nonzero
#print axioms pafSum_all_nonzero
#print axioms tlp38_verified

end Tlp38
