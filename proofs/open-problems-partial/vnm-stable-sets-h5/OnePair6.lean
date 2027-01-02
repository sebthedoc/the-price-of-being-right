import Joint5

/-!
# Some player has at most one violated pair (results/REDUCTION-ONE-PAIR.md)

Six players, constant sum, pairs at least .275, triples in [.45, .55]. `(i, pq)` is violated if
`(v(pqa) + v(pqb) + v(pqc) - 1) / 2 > v(pq)`, where `a, b, c` are the players outside `{i, p, q}`.
The Boolean part is a verified backtracking search, evaluated by the kernel, after relabelling
player 0 into one of two standard positions.
-/

open Finset

namespace VNM.Six

/-- `(i, pq)` is violated. -/
def Viol (v : Finset (Fin 6) → ℝ) (i p q : Fin 6) : Prop :=
  p ≠ q ∧ i ≠ p ∧ i ≠ q ∧ v {p, q} < (∑ m ∈ univ \ {i, p, q}, v {p, q, m} - 1) / 2

variable {v : Finset (Fin 6) → ℝ}

theorem viol_three {i p q a b c : Fin 6} (n : [p, q, i, a, b, c].Nodup) (h : Viol v i p q) :
    2 * v {p, q} + 1 < v {p, q, a} + v {p, q, b} + v {p, q, c} := by
  have key : ∀ p q i a b c : Fin 6, [p, q, i, a, b, c].Nodup →
      univ \ {i, p, q} = ({a, b, c} : Finset (Fin 6)) := by decide +kernel
  have nd : [a, b, c].Nodup := n.sublist (.cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at nd
  have h4 := h.2.2.2
  rw [key p q i a b c n, sum_insert (by simp [nd.1.1, nd.1.2]), sum_pair nd.2] at h4
  linarith

theorem compl3 (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1) {a b c d e f : Fin 6}
    (n : [a, b, c, d, e, f].Nodup) : v {a, b, c} + v {d, e, f} = 1 := by
  have key : ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      ({a, b, c} : Finset (Fin 6))ᶜ = {d, e, f} := by decide +kernel
  rw [← key a b c d e f n]; exact cs _

theorem swap3 (a b c : Fin 6) : ({a, b, c} : Finset (Fin 6)) = {b, a, c} := insert_comm _ _ _
theorem rot3 (a b c : Fin 6) : ({a, b, c} : Finset (Fin 6)) = {c, a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

/-- Lemma D: `pq` and `ri` disjoint, `(i, jq)` and `(j, is)` are not both violated. -/
theorem lemmaD (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 11 / 40 ≤ v S)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20)
    {i j q s y z : Fin 6} (n : [j, q, i, s, y, z].Nodup)
    (h1 : Viol v i j q) (h2 : Viol v j i s) : False := by
  have n2 : [i, s, j, q, y, z].Nodup := by
    refine (List.Perm.nodup_iff ?_).1 n
    exact (List.perm_append_comm (l₁ := [j, q]) (l₂ := [i, s])).append_right [y, z]
  have a := viol_three (a := s) (b := y) (c := z) (n.sublist (List.Sublist.refl _)) h1
  have b := viol_three (a := q) (b := y) (c := z) n2 h2
  have nd := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at nd
  obtain ⟨⟨jq, ji, js, jy, jz⟩, ⟨qi, qs, qy, qz⟩, ⟨is, iy, iz⟩, ⟨sy, sz⟩, yz⟩ := nd
  have c1 := compl3 cs (a := j) (b := q) (c := y) (d := i) (e := s) (f := z)
    (by simp [jq, ji, js, jy, jz, qi, qs, qy, qz, is, iz, Ne.symm sy, Ne.symm iy, yz, sz])
  have c2 := compl3 cs (a := j) (b := q) (c := z) (d := i) (e := s) (f := y)
    (by simp [jq, ji, js, jy, jz, qi, qs, qy, qz, is, iy, Ne.symm sz, Ne.symm iz, Ne.symm yz, sy])
  have t1 := (three {j, q, s} (card_eq_three.2 ⟨j, q, s, jq, js, qs, rfl⟩)).2
  have t2 := (three {i, s, q} (card_eq_three.2 ⟨i, s, q, is, Ne.symm qi, Ne.symm qs, rfl⟩)).2
  have p1 := two {j, q} (card_pair jq)
  have p2 := two {i, s} (card_pair is)
  linarith

theorem sum_four {p q i a b c : Fin 6} (n : [p, q, i, a, b, c].Nodup) (h : Viol v i p q)
    (f : Fin 6 → ℝ) (hf : ∀ m, f m = v {p, q, m}) :
    2 * v {p, q} + 1 + f i < f i + f a + f b + f c := by
  have := viol_three n h
  rw [hf a, hf b, hf c]; linarith

set_option maxHeartbeats 2000000 in
/-- Lemma M: the three pairs of a partition are not all violated. -/
theorem lemmaM (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 11 / 40 ≤ v S)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20)
    {p q r s t u i j k : Fin 6} (n : [p, q, r, s, t, u].Nodup)
    (h1 : Viol v i p q) (h2 : Viol v j r s) (h3 : Viol v k t u) : False := by
  have nd := n
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true] at nd
  obtain ⟨⟨pq, pr, ps, pt, pu⟩, ⟨qr, qs, qt, qu⟩, ⟨rs, rt, ru⟩, ⟨st, su⟩, tu⟩ := nd
  have other4 : ∀ x p q r s t u : Fin 6, [p, q, r, s, t, u].Nodup → x ≠ p → x ≠ q →
      x = r ∨ x = s ∨ x = t ∨ x = u := by decide +kernel
  -- the sum over the four others of a pair, minus the triple with the violating player
  have S : ∀ (p q a b c d i : Fin 6), [p, q, a, b, c, d].Nodup → Viol v i p q →
      2 * v {p, q} + 1 + v {p, q, i}
        < v {p, q, a} + v {p, q, b} + v {p, q, c} + v {p, q, d} := by
    intro p q a b c d i n h
    have r := other4 i p q a b c d n h.2.1 h.2.2.1
    have m : ∀ w x y z : Fin 6, [p, q, i, x, y, z].Nodup →
        2 * v {p, q} + 1 < v {p, q, x} + v {p, q, y} + v {p, q, z} :=
      fun _ _ _ _ nn => viol_three nn h
    have perm : ∀ x y z : Fin 6, [i, x, y, z].Perm [a, b, c, d] → [p, q, i, x, y, z].Nodup :=
      fun x y z e => (List.Perm.nodup_iff ((e.cons q).cons p)).2 n
    rcases r with rfl | rfl | rfl | rfl
    · have := m p b c d (perm b c d (.refl _)); linarith
    · have := m p a c d (perm a c d (.swap _ _ _)); linarith
    · have := m p a b d (perm a b d
        ((List.perm_middle (a := i) (l₁ := [a, b]) (l₂ := [d])).symm)); linarith
    · have := m p a b c (perm a b c
        ((List.perm_middle (a := i) (l₁ := [a, b, c]) (l₂ := [])).symm)); linarith
  have m1 : [r, s, p, q, t, u].Nodup :=
    (List.Perm.nodup_iff ((List.perm_append_comm (l₁ := [p, q]) (l₂ := [r, s])).append_right
      [t, u])).1 n
  have m2 : [t, u, p, q, r, s].Nodup :=
    (List.Perm.nodup_iff (List.perm_append_comm (l₁ := [p, q, r, s]) (l₂ := [t, u]))).1 n
  have a := S p q r s t u i n h1
  have b := S r s p q t u j m1 h2
  have c := S t u p q r s k m2 h3
  -- the twelve triples form six complementary couples
  have cp : ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Perm [p, q, r, s, t, u] →
      v {a, b, c} + v {d, e, f} = 1 :=
    fun a b c d e f h => compl3 cs ((List.Perm.nodup_iff h).2 n)
  have c1 := cp p q r s t u (.refl _)
  have c2 := cp p q s r t u (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  have c3 := cp p q t r s u (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  have c4 := cp p q u r s t (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  have c5 := cp r s p q t u (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  have c6 := cp r s q p t u (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  have e3 : v {t, u, p} = v {p, t, u} := by rw [rot3 t u p]
  have e4 : v {t, u, q} = v {q, t, u} := by rw [rot3 t u q]
  have e5 : v {t, u, r} = v {r, t, u} := by rw [rot3 t u r]
  have e6 : v {t, u, s} = v {s, t, u} := by rw [rot3 t u s]
  have low : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z → 9 / 20 ≤ v {x, y, z} :=
    fun x y z a b c => (three _ (card_eq_three.2 ⟨x, y, z, a, b, c, rfl⟩)).1
  have third : ∀ x y i : Fin 6, x ≠ y → i ≠ x → i ≠ y → 9 / 20 ≤ v {x, y, i} :=
    fun x y i a b c => low x y i a (Ne.symm b) (Ne.symm c)
  have l1 := third p q i pq h1.2.1 h1.2.2.1
  have l2 := third r s j rs h2.2.1 h2.2.2.1
  have l3 := third t u k tu h3.2.1 h3.2.2.1
  have p1 := two {p, q} (card_pair pq)
  have p2 := two {r, s} (card_pair rs)
  have p3 := two {t, u} (card_pair tu)
  linarith [c1, c2, c3, c4, c5, c6]

/-! ## The Boolean part -/

def cfL0 : List Nat :=
  [(0 : Nat),
   0,
   0,
   0,
   0,
   2^17 + 2^32 + 2^18 + 2^33 + 2^19 + 2^34,
   2^16 + 2^46 + 2^18 + 2^48 + 2^19 + 2^49,
   2^16 + 2^61 + 2^17 + 2^62 + 2^19 + 2^64,
   2^16 + 2^76 + 2^17 + 2^77 + 2^18 + 2^78,
   2^30 + 2^45 + 2^33 + 2^48 + 2^34 + 2^49,
   2^30 + 2^60 + 2^32 + 2^62 + 2^34 + 2^64,
   2^30 + 2^75 + 2^32 + 2^77 + 2^33 + 2^78,
   2^45 + 2^60 + 2^46 + 2^61 + 2^49 + 2^64,
   2^45 + 2^75 + 2^46 + 2^76 + 2^48 + 2^78,
   2^60 + 2^75 + 2^61 + 2^76 + 2^62 + 2^77]

def cfL1 : List Nat :=
  [(0 : Nat),
   2^6 + 2^36 + 2^7 + 2^37 + 2^8 + 2^38,
   2^5 + 2^50 + 2^7 + 2^52 + 2^8 + 2^53,
   2^5 + 2^65 + 2^6 + 2^66 + 2^8 + 2^68,
   2^5 + 2^80 + 2^6 + 2^81 + 2^7 + 2^82,
   0,
   0,
   0,
   0,
   2^30 + 2^45 + 2^37 + 2^52 + 2^38 + 2^53,
   2^30 + 2^60 + 2^36 + 2^66 + 2^38 + 2^68,
   2^30 + 2^75 + 2^36 + 2^81 + 2^37 + 2^82,
   2^45 + 2^60 + 2^50 + 2^65 + 2^53 + 2^68,
   2^45 + 2^75 + 2^50 + 2^80 + 2^52 + 2^82,
   2^60 + 2^75 + 2^65 + 2^80 + 2^66 + 2^81]

def cfL2 : List Nat :=
  [(2^9 + 2^24 + 2^10 + 2^25 + 2^11 + 2^26 : Nat),
   0,
   2^5 + 2^50 + 2^10 + 2^55 + 2^11 + 2^56,
   2^5 + 2^65 + 2^9 + 2^69 + 2^11 + 2^71,
   2^5 + 2^80 + 2^9 + 2^84 + 2^10 + 2^85,
   0,
   2^16 + 2^46 + 2^25 + 2^55 + 2^26 + 2^56,
   2^16 + 2^61 + 2^24 + 2^69 + 2^26 + 2^71,
   2^16 + 2^76 + 2^24 + 2^84 + 2^25 + 2^85,
   0,
   0,
   0,
   2^46 + 2^61 + 2^50 + 2^65 + 2^56 + 2^71,
   2^46 + 2^76 + 2^50 + 2^80 + 2^55 + 2^85,
   2^61 + 2^76 + 2^65 + 2^80 + 2^69 + 2^84]

def cfL3 : List Nat :=
  [(2^9 + 2^24 + 2^12 + 2^27 + 2^13 + 2^28 : Nat),
   2^6 + 2^36 + 2^12 + 2^42 + 2^13 + 2^43,
   0,
   2^6 + 2^66 + 2^9 + 2^69 + 2^13 + 2^73,
   2^6 + 2^81 + 2^9 + 2^84 + 2^12 + 2^87,
   2^17 + 2^32 + 2^27 + 2^42 + 2^28 + 2^43,
   0,
   2^17 + 2^62 + 2^24 + 2^69 + 2^28 + 2^73,
   2^17 + 2^77 + 2^24 + 2^84 + 2^27 + 2^87,
   0,
   2^32 + 2^62 + 2^36 + 2^66 + 2^43 + 2^73,
   2^32 + 2^77 + 2^36 + 2^81 + 2^42 + 2^87,
   0,
   0,
   2^62 + 2^77 + 2^66 + 2^81 + 2^69 + 2^84]

def cfL4 : List Nat :=
  [(2^10 + 2^25 + 2^12 + 2^27 + 2^14 + 2^29 : Nat),
   2^7 + 2^37 + 2^12 + 2^42 + 2^14 + 2^44,
   2^7 + 2^52 + 2^10 + 2^55 + 2^14 + 2^59,
   0,
   2^7 + 2^82 + 2^10 + 2^85 + 2^12 + 2^87,
   2^18 + 2^33 + 2^27 + 2^42 + 2^29 + 2^44,
   2^18 + 2^48 + 2^25 + 2^55 + 2^29 + 2^59,
   0,
   2^18 + 2^78 + 2^25 + 2^85 + 2^27 + 2^87,
   2^33 + 2^48 + 2^37 + 2^52 + 2^44 + 2^59,
   0,
   2^33 + 2^78 + 2^37 + 2^82 + 2^42 + 2^87,
   0,
   2^48 + 2^78 + 2^52 + 2^82 + 2^55 + 2^85,
   0]

def cfL5 : List Nat :=
  [(2^11 + 2^26 + 2^13 + 2^28 + 2^14 + 2^29 : Nat),
   2^8 + 2^38 + 2^13 + 2^43 + 2^14 + 2^44,
   2^8 + 2^53 + 2^11 + 2^56 + 2^14 + 2^59,
   2^8 + 2^68 + 2^11 + 2^71 + 2^13 + 2^73,
   0,
   2^19 + 2^34 + 2^28 + 2^43 + 2^29 + 2^44,
   2^19 + 2^49 + 2^26 + 2^56 + 2^29 + 2^59,
   2^19 + 2^64 + 2^26 + 2^71 + 2^28 + 2^73,
   0,
   2^34 + 2^49 + 2^38 + 2^53 + 2^44 + 2^59,
   2^34 + 2^64 + 2^38 + 2^68 + 2^43 + 2^73,
   0,
   2^49 + 2^64 + 2^53 + 2^68 + 2^56 + 2^71,
   0,
   0]

def cfT (n : Nat) : Nat :=
  (match n / 15 with
    | 0 => cfL0 | 1 => cfL1 | 2 => cfL2 | 3 => cfL3 | 4 => cfL4 | 5 => cfL5 | _ => []).getD (n % 15) 0

def pmi : List (Fin 15 × Fin 15 × Fin 15) :=
  [(0, 9, 14), (0, 10, 13), (0, 11, 12), (1, 6, 14), (1, 7, 13), (1, 8, 12), (2, 5, 14), (2, 7, 11), (2, 8, 10), (3, 5, 13), (3, 6, 11), (3, 8, 9), (4, 5, 12), (4, 6, 10), (4, 7, 9)]

def P1 : Fin 15 → Fin 6 := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4]
def P2 : Fin 15 → Fin 6 := ![1, 2, 3, 4, 5, 2, 3, 4, 5, 3, 4, 5, 4, 5, 5]

/-- The pair masks of the fifteen splits of the six players into three pairs. -/
def pm : List Nat := pmi.map fun t => 2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val

def okE (E : Nat) : Bool := pm.all fun M => E &&& M != M

/-- The pairs `{a, b}` of violated pairs that player `i` may have. -/
def choices (i : Nat) : List (Nat × Nat) :=
  let l := (List.range 15).filter fun k => cfT (15 * i + k) != 0
  l.flatMap fun a => (l.filter fun b => a < b).map fun b => (a, b)

/-- Backtracking: `F` are the forbidden entries, `E` the pairs already used. -/
def go : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | i :: L, F, E => (choices i).any fun c =>
      !F.testBit (15 * i + c.1) && !F.testBit (15 * i + c.2) &&
      okE (E ||| 2 ^ c.1 ||| 2 ^ c.2) &&
      go L (F ||| cfT (15 * i + c.1) ||| cfT (15 * i + c.2)) (E ||| 2 ^ c.1 ||| 2 ^ c.2)

/- Player 0 is put in one of two standard positions by relabelling: its pairs are {12, 13}
(indices 5, 6) or {12, 34} (indices 5, 12). -/
theorem search1 : go [1, 2, 3, 4, 5] (cfT 5 ||| cfT 6) (2 ^ 5 ||| 2 ^ 6) = false := by
  decide +kernel

theorem search2 : go [1, 2, 3, 4, 5] (cfT 5 ||| cfT 12) (2 ^ 5 ||| 2 ^ 12) = false := by
  decide +kernel

theorem go_true (x : Nat → Prop)
    (D : ∀ n m, x n → x m → (cfT n).testBit m = false)
    (M : ∀ E : Nat, (∀ k, E.testBit k = true → ∃ i, x (15 * i + k)) → okE E = true) :
    ∀ (L : List Nat) (F E : Nat), (∀ m, F.testBit m = true → ¬ x m) →
      (∀ k, E.testBit k = true → ∃ i, x (15 * i + k)) →
      (∀ i ∈ L, ∃ c ∈ choices i, x (15 * i + c.1) ∧ x (15 * i + c.2)) → go L F E = true := by
  intro L
  induction L with
  | nil => intros; rfl
  | cons i L ih =>
    intro F E hF hE h
    obtain ⟨c, hc, x1, x2⟩ := h i List.mem_cons_self
    have free : ∀ n, x n → F.testBit n = false := fun n xn => by
      cases q : F.testBit n
      · rfl
      · exact absurd xn (hF n q)
    have hE' : ∀ k, (E ||| 2 ^ c.1 ||| 2 ^ c.2).testBit k = true → ∃ i, x (15 * i + k) := by
      intro k hk
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hk
      rcases hk with (hk | rfl) | rfl
      · exact hE k hk
      · exact ⟨i, x1⟩
      · exact ⟨i, x2⟩
    have hF' : ∀ m, (F ||| cfT (15 * i + c.1) ||| cfT (15 * i + c.2)).testBit m = true → ¬ x m := by
      intro m hm xm
      simp only [Nat.testBit_or, Bool.or_eq_true] at hm
      rcases hm with (hm | hm) | hm
      · exact hF m hm xm
      · rw [D _ _ x1 xm] at hm; exact Bool.false_ne_true hm
      · rw [D _ _ x2 xm] at hm; exact Bool.false_ne_true hm
    refine List.any_eq_true.2 ⟨c, hc, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨free _ x1, free _ x2⟩, M _ hE'⟩,
      ih _ _ hF' hE' fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

/-! ## The theorem -/

def other (k : Fin 15) (j : Fin 6) : Fin 6 := if P1 k = j then P2 k else P1 k

def rest (l : List (Fin 6)) : List (Fin 6) := (List.finRange 6).filter fun m => m ∉ l

theorem table_D : ∀ n < 90, ∀ m < 90, (cfT n).testBit m = true →
    let i : Fin 6 := Fin.ofNat 6 (n / 15)
    let k : Fin 15 := Fin.ofNat 15 (n % 15)
    let j : Fin 6 := Fin.ofNat 6 (m / 15)
    let l : Fin 15 := Fin.ofNat 15 (m % 15)
    let q := other k j
    let s := other l i
    let r := rest [j, q, i, s]
    [j, q, i, s, r.getD 0 0, r.getD 1 0].Nodup ∧
      ({P1 k, P2 k} : Finset (Fin 6)) = {j, q} ∧ ({P1 l, P2 l} : Finset (Fin 6)) = {i, s} := by
  decide +kernel

theorem table_lt : ∀ n < 90, cfT n < 2 ^ 90 := by decide +kernel

theorem table_M : ∀ t ∈ pmi,
    [P1 t.1, P2 t.1, P1 t.2.1, P2 t.2.1, P1 t.2.2, P2 t.2.2].Nodup := by decide +kernel

theorem pair_index : ∀ i p q : Fin 6, p ≠ q → i ≠ p → i ≠ q →
    ∃ k : Fin 15, ({P1 k, P2 k} : Finset (Fin 6)) = {p, q} ∧ i ≠ P1 k ∧ i ≠ P2 k ∧
      P1 k ≠ P2 k ∧ cfT (15 * i.val + k.val) ≠ 0 := by decide +kernel

theorem viol_congr {i p q r s : Fin 6} (e : ({p, q} : Finset (Fin 6)) = {r, s}) (rs : r ≠ s)
    (h1 : i ≠ r) (h2 : i ≠ s) (h : Viol v i p q) : Viol v i r s := by
  have e3 : ∀ m, ({p, q, m} : Finset (Fin 6)) = {r, s, m} := fun m => by
    have := congrArg (· ∪ {m}) e
    simpa only [insert_union, singleton_union] using this
  have h4 := h.2.2.2
  rw [e, sum_congr rfl fun m _ => congrArg v (e3 m)] at h4
  exact ⟨rs, h1, h2, h4⟩

/-- The search, run on a game in which player 0 is in a standard position. -/
theorem core (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 11 / 40 ≤ v S)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20)
    (k0 : Fin 15) (hk : k0 = 6 ∨ k0 = 12) (h5 : Viol v 0 (P1 5) (P2 5))
    (h0 : Viol v 0 (P1 k0) (P2 k0))
    (all2 : ∀ j : Fin 6, ∃ p q r s : Fin 6, Viol v j p q ∧ Viol v j r s ∧
      ({p, q} : Finset (Fin 6)) ≠ {r, s}) : False := by
  let X (n : Nat) : Prop := n < 90 ∧
    Viol v (Fin.ofNat 6 (n / 15)) (P1 (Fin.ofNat 15 (n % 15))) (P2 (Fin.ofNat 15 (n % 15)))
  have at_ : ∀ (i : Fin 6) (k : Fin 15), Viol v i (P1 k) (P2 k) → X (15 * i.val + k.val) := by
    intro i k h
    have hi := i.isLt
    have hk := k.isLt
    have a : Fin.ofNat 6 ((15 * i.val + k.val) / 15) = i := by
      ext; simp only [Fin.val_ofNat]; omega
    have b : Fin.ofNat 15 ((15 * i.val + k.val) % 15) = k := by
      ext; simp only [Fin.val_ofNat]; omega
    exact ⟨by omega, by rw [a, b]; exact h⟩
  have D : ∀ n m, X n → X m → (cfT n).testBit m = false := by
    intro n m hn hm
    cases c : (cfT n).testBit m
    · rfl
    have mlt : m < 90 := by
      by_contra h
      have : cfT n < 2 ^ m :=
        lt_of_lt_of_le (table_lt n hn.1) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow this] at c
      exact absurd c Bool.false_ne_true
    obtain ⟨n2, e1, e2⟩ := table_D n hn.1 m mlt c
    have nd := n2
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at nd
    have h1 := viol_congr e1 nd.1.1 (Ne.symm nd.1.2.1) (Ne.symm nd.2.1.1) hn.2
    have h2 := viol_congr e2 nd.2.2.1.1 nd.1.2.1 nd.1.2.2.1 hm.2
    exact (lemmaD cs two three n2 h1 h2).elim
  have M : ∀ E : Nat, (∀ k, E.testBit k = true → ∃ i, X (15 * i + k)) → okE E = true := by
    intro E hE
    refine List.all_eq_true.2 fun Mk hM => bne_iff_ne.2 fun eq => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hM
    have bit : ∀ k : Fin 15, (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val).testBit k.val = true →
        ∃ i, Viol v i (P1 k) (P2 k) := by
      intro k hk
      rw [← eq, Nat.testBit_and, Bool.and_eq_true] at hk
      obtain ⟨i, hi⟩ := hE _ hk.1
      have hk2 := k.isLt
      have b : Fin.ofNat 15 ((15 * i + k.val) % 15) = k := by
        ext; simp only [Fin.val_ofNat]; omega
      exact ⟨_, b ▸ hi.2⟩
    have bits : ∀ t ∈ pmi,
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val).testBit t.1.val = true ∧
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val).testBit t.2.1.val = true ∧
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val).testBit t.2.2.val = true := by decide +kernel
    obtain ⟨i, a⟩ := bit t.1 (bits t ht).1
    obtain ⟨j, b⟩ := bit t.2.1 (bits t ht).2.1
    obtain ⟨k, c⟩ := bit t.2.2 (bits t ht).2.2
    exact lemmaM cs two three (table_M t ht) a b c
  have all : ∀ i ∈ [1, 2, 3, 4, 5], ∃ c ∈ choices i, X (15 * i + c.1) ∧ X (15 * i + c.2) := by
    intro i hi
    have i6 : i < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    obtain ⟨p, q, r, s, h1, h2, d⟩ := all2 ⟨i, i6⟩
    have ix : ∀ p q : Fin 6, Viol v ⟨i, i6⟩ p q → ∃ k : Fin 15,
        ({P1 k, P2 k} : Finset (Fin 6)) = {p, q} ∧ X (15 * i + k.val) ∧
        cfT (15 * i + k.val) ≠ 0 := by
      intro p q h
      obtain ⟨k, e, a, b, c, d⟩ := pair_index ⟨i, i6⟩ p q h.1 h.2.1 h.2.2.1
      exact ⟨k, e, at_ ⟨i, i6⟩ k (viol_congr e.symm c a b h), d⟩
    obtain ⟨k, ek, xk, nk⟩ := ix p q h1
    obtain ⟨l, el, xl, nl⟩ := ix r s h2
    have kl : k.val ≠ l.val := fun e => d (by rw [← ek, ← el, Fin.ext e])
    have mem : ∀ a b : Fin 15, a.val < b.val → cfT (15 * i + a.val) ≠ 0 →
        cfT (15 * i + b.val) ≠ 0 → (a.val, b.val) ∈ choices i := by
      intro a b ab na nb
      simp only [choices, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq, bne_iff_ne, decide_eq_true_eq]
      exact ⟨a.val, ⟨a.isLt, na⟩, b.val, ⟨⟨b.isLt, nb⟩, ab⟩, rfl, rfl⟩
    rcases lt_or_gt_of_ne kl with h | h
    · exact ⟨_, mem k l h nk nl, xk, xl⟩
    · exact ⟨_, mem l k h nl nk, xl, xk⟩
  have x5 : X 5 := at_ 0 5 h5
  have x0 : X k0.val := by simpa using at_ 0 k0 h0
  have hF : ∀ m, (cfT 5 ||| cfT k0.val).testBit m = true → ¬ X m := by
    intro m hm xm
    rw [Nat.testBit_or, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · rw [D _ _ x5 xm] at hm; exact Bool.false_ne_true hm
    · rw [D _ _ x0 xm] at hm; exact Bool.false_ne_true hm
  have hE : ∀ k, (2 ^ 5 ||| 2 ^ k0.val).testBit k = true → ∃ i, X (15 * i + k) := by
    intro k hk
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with rfl | rfl
    · exact ⟨0, x5⟩
    · exact ⟨0, by simpa using x0⟩
  have t := go_true X D M [1, 2, 3, 4, 5] _ _ hF hE all
  rcases hk with rfl | rfl
  · exact Bool.false_ne_true (search1.symm.trans t)
  · exact Bool.false_ne_true (search2.symm.trans t)

/-- **Some player has at most one violated pair.** -/
theorem one_violated_pair (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 11 / 40 ≤ v S)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) :
    ∃ i : Fin 6, ∀ p q r s : Fin 6, Viol v i p q → Viol v i r s →
      ({p, q} : Finset (Fin 6)) = {r, s} := by
  by_contra con
  have all2 : ∀ j : Fin 6, ∃ p q r s : Fin 6, Viol v j p q ∧ Viol v j r s ∧
      ({p, q} : Finset (Fin 6)) ≠ {r, s} := by
    intro j
    have ne : ¬ ∀ p q r s : Fin 6, Viol v j p q → Viol v j r s →
        ({p, q} : Finset (Fin 6)) = {r, s} := fun h => con ⟨_, h⟩
    push Not at ne
    exact ne
  -- relabelling by `σ`
  have relabel : ∀ σ : Equiv.Perm (Fin 6), σ 0 = 0 → ∀ k0 : Fin 15, k0 = 6 ∨ k0 = 12 →
      Viol v 0 (σ (P1 5)) (σ (P2 5)) → Viol v 0 (σ (P1 k0)) (σ (P2 k0)) → False := by
    intro σ s0 k0 hk h5 h0
    let w : Finset (Fin 6) → ℝ := fun U => v (U.map σ.toEmbedding)
    have img : ∀ S : Finset (Fin 6), (Sᶜ).map σ.toEmbedding = (S.map σ.toEmbedding)ᶜ := by
      intro S; ext x; simp [mem_map_equiv]
    have tr : ∀ i a b : Fin 6, Viol v (σ i) (σ a) (σ b) → Viol w i a b := by
      intro i a b h
      have set : univ \ {σ i, σ a, σ b} = (univ \ {i, a, b} : Finset (Fin 6)).map σ.toEmbedding := by
        ext x; simp [mem_map_equiv, Equiv.symm_apply_eq]
      refine ⟨fun e => h.1 (by rw [e]), fun e => h.2.1 (by rw [e]), fun e => h.2.2.1 (by rw [e]), ?_⟩
      have h4 := h.2.2.2
      rw [set, sum_map] at h4
      simpa only [w, map_insert, map_singleton, Equiv.toEmbedding_apply] using h4
    refine core (v := w) (fun T => ?_) (fun S c => ?_) (fun S c => ?_) k0 hk
      (tr 0 _ _ (by rw [s0]; exact h5)) (tr 0 _ _ (by rw [s0]; exact h0)) (fun j => ?_)
    · show v (T.map σ.toEmbedding) + v ((Tᶜ).map σ.toEmbedding) = 1
      rw [img]; exact cs _
    · exact two _ (by rw [card_map]; exact c)
    · exact three _ (by rw [card_map]; exact c)
    · obtain ⟨p, q, r, s, h1, h2, d⟩ := all2 (σ j)
      have back : ∀ p q : Fin 6, Viol v (σ j) p q → Viol w j (σ.symm p) (σ.symm q) :=
        fun p q h => tr _ _ _ (by simpa only [Equiv.apply_symm_apply] using h)
      refine ⟨_, _, _, _, back p q h1, back r s h2, fun e => d ?_⟩
      have := congrArg (map σ.toEmbedding) e
      simpa only [map_insert, map_singleton, Equiv.toEmbedding_apply,
        Equiv.apply_symm_apply] using this
  have perm : ∀ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup →
      ∃ σ : Equiv.Perm (Fin 6), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d ∧ σ 4 = e := by
    intro a b c d e f n
    have inj : Function.Injective ![a, b, c, d, e, f] := by
      rw [← List.nodup_ofFn]; simpa using n
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), rfl, rfl, rfl, rfl, rfl⟩
  have P : P1 5 = 1 ∧ P2 5 = 2 ∧ P1 6 = 1 ∧ P2 6 = 3 ∧ P1 12 = 3 ∧ P2 12 = 4 := by decide
  -- two violated pairs of player 0 with a common player
  have shared : ∀ a b c : Fin 6, [0, a, b, c].Nodup → Viol v 0 a b → Viol v 0 a c → False := by
    intro a b c n h1 h2
    have key : ∀ a b c : Fin 6, [0, a, b, c].Nodup →
        [0, a, b, c, (rest [0, a, b, c]).getD 0 0, (rest [0, a, b, c]).getD 1 0].Nodup := by
      decide +kernel
    obtain ⟨σ, s0, s1, s2, s3, -⟩ := perm _ _ _ _ _ _ (key a b c n)
    refine relabel σ s0 6 (.inl rfl) ?_ ?_
    · rw [P.1, P.2.1, s1, s2]; exact h1
    · rw [P.2.2.1, P.2.2.2.1, s1, s3]; exact h2
  obtain ⟨p, q, r, s, h1, h2, d⟩ := all2 0
  have swap : ∀ a b : Fin 6, Viol v 0 a b → Viol v 0 b a := fun a b h =>
    viol_congr (pair_comm a b) h.1.symm h.2.2.1 h.2.1 h
  have nd3 : ∀ a b c : Fin 6, Viol v 0 a b → Viol v 0 a c → b ≠ c → [0, a, b, c].Nodup := by
    intro a b c h h' bc
    simp [h.2.1, h.2.2.1, h'.2.2.1, h.1, h'.1, bc]
  have com : ∀ a b c : Fin 6, Viol v 0 a b → Viol v 0 a c → ({a, b} : Finset (Fin 6)) ≠ {a, c} →
      False := fun a b c h h' ne =>
    shared a b c (nd3 a b c h h' fun e => ne (by rw [e])) h h'
  by_cases pr : p = r
  · subst pr; exact com p q s h1 h2 d
  by_cases ps : p = s
  · subst ps; exact com p q r h1 (swap _ _ h2) (by rwa [pair_comm r p] at d)
  by_cases qr : q = r
  · subst qr; exact com q p s (swap _ _ h1) h2 (by rwa [pair_comm p q] at d)
  by_cases qs : q = s
  · subst qs; exact com q p r (swap _ _ h1) (swap _ _ h2) (by rwa [pair_comm p q, pair_comm r q] at d)
  have key : ∀ p q r s : Fin 6, [0, p, q, r, s].Nodup →
      [0, p, q, r, s, (rest [0, p, q, r, s]).getD 0 0].Nodup := by decide +kernel
  have n5 : [0, p, q, r, s].Nodup := by
    simp [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, h1.1, h2.1, pr, ps, qr, qs]
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := perm _ _ _ _ _ _ (key p q r s n5)
  refine relabel σ s0 12 (.inr rfl) ?_ ?_
  · rw [P.1, P.2.1, s1, s2]; exact h1
  · rw [P.2.2.2.2.1, P.2.2.2.2.2, s3, s4]; exact h2

/-! ## The five-player game at that player -/

/-- The restriction of `v` to the players other than `i`. -/
def rst (v : Finset (Fin 6) → ℝ) (i : Fin 6) (U : Finset (Fin 5)) : ℝ :=
  v (U.map i.succAboveEmb)

/-- With (H5)'s hypotheses on top, the five-player game at some `i` is in the region of THEOREM-H5
and satisfies (H5) at every pair except possibly one. -/
theorem h5_except_one (cs : ∀ T : Finset (Fin 6), v T + v Tᶜ = 1)
    (sa : VNM.Superadditive v) (single : ∀ i, v {i} = 0) (univ6 : v univ = 1)
    (two : ∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ v S ∧ v S ≤ 7 / 20)
    (three : ∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ v S ∧ v S ≤ 11 / 20) :
    ∃ i : Fin 6, Tops.Region (rst v i) ∧ ∃ p₀ q₀ : Fin 5, ∀ p q : Fin 5, p ≠ q →
      ({p, q} : Finset (Fin 5)) ≠ {p₀, q₀} → Tops.Pn (rst v i) p q ≤ rst v i {p, q} := by
  obtain ⟨i, h⟩ := one_violated_pair cs
    (fun S c => le_trans (by norm_num) (two S c).1) three
  have card : ∀ U : Finset (Fin 5), (U.map i.succAboveEmb).card = U.card := fun U => card_map _
  have off : ∀ x, i ≠ i.succAboveEmb x := fun x => (Fin.succAbove_ne i x).symm
  have all : (univ : Finset (Fin 5)).map i.succAboveEmb = {i}ᶜ := by
    have key : ∀ i : Fin 6, (univ : Finset (Fin 5)).map i.succAboveEmb = {i}ᶜ := by decide +kernel
    exact key i
  have R : Tops.Region (rst v i) := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have := cs {i}
      rw [single] at this
      unfold rst; rw [all]; linarith
    · intro x; unfold rst; rw [map_singleton]; exact single _
    · intro S c; exact two _ (by rw [card]; exact c)
    · intro S c; exact three _ (by rw [card]; exact c)
    · intro S c
      have c2 : (S.map i.succAboveEmb)ᶜ.card = 2 := by
        rw [card_compl, card, c]; rfl
      have := two _ c2
      have := cs (S.map i.succAboveEmb)
      unfold rst; constructor <;> linarith
    · have := sa ∅ ∅ (disjoint_empty_left _)
      rw [empty_union] at this
      unfold rst; rw [map_empty]; linarith
    · intro S T d
      unfold rst; rw [map_union]; exact sa _ _ ((disjoint_map _).2 d)
  refine ⟨i, R, ?_⟩
  -- violation in the restriction is violation in `v`
  have tr : ∀ p q : Fin 5, p ≠ q → ¬ Tops.Pn (rst v i) p q ≤ rst v i {p, q} →
      Viol v i (i.succAboveEmb p) (i.succAboveEmb q) := by
    intro p q pq no
    have set : univ \ {i, i.succAboveEmb p, i.succAboveEmb q}
        = (univ \ {p, q} : Finset (Fin 5)).map i.succAboveEmb := by
      have key : ∀ (i : Fin 6) (p q : Fin 5),
          univ \ {i, i.succAboveEmb p, i.succAboveEmb q}
            = (univ \ {p, q} : Finset (Fin 5)).map i.succAboveEmb := by decide +kernel
      exact key i p q
    refine ⟨fun e => pq (i.succAboveEmb.injective e), off p, off q, ?_⟩
    have := not_le.1 no
    unfold Tops.Pn rst at this
    rw [set, sum_map]
    simpa only [map_insert, map_singleton] using this
  by_cases ex : ∃ p q : Fin 5, p ≠ q ∧ ¬ Tops.Pn (rst v i) p q ≤ rst v i {p, q}
  · obtain ⟨p₀, q₀, n0, v0⟩ := ex
    refine ⟨p₀, q₀, fun p q pq ne => ?_⟩
    by_contra no
    apply ne
    have e := h _ _ _ _ (tr p q pq no) (tr p₀ q₀ n0 v0)
    apply map_injective i.succAboveEmb
    simpa only [map_insert, map_singleton] using e
  · exact ⟨0, 1, fun p q pq _ => by_contra fun no => ex ⟨p, q, pq, no⟩⟩

/-! ## Witness: the symmetric game with pairs .3, triples .5, four-sets .7 -/

def wn (S : Finset (Fin 6)) : ℕ := [0, 0, 30, 50, 70, 100, 100].getD S.card 0

noncomputable def wv (S : Finset (Fin 6)) : ℝ := wn S / 100

theorem witness : (∀ T, wv T + wv Tᶜ = 1) ∧ VNM.Superadditive wv ∧ (∀ i, wv {i} = 0) ∧
    wv univ = 1 ∧ (∀ S : Finset (Fin 6), S.card = 2 → 7 / 25 ≤ wv S ∧ wv S ≤ 7 / 20) ∧
    (∀ S : Finset (Fin 6), S.card = 3 → 9 / 20 ≤ wv S ∧ wv S ≤ 11 / 20) := by
  have val : ∀ (S : Finset (Fin 6)) (k : ℕ), S.card = k →
      wv S = ([0, 0, 30, 50, 70, 100, 100].getD k 0 : ℕ) / 100 := by
    intro S k h; unfold wv wn; rw [h]
  have c6 : ∀ S : Finset (Fin 6), S.card ≤ 6 := fun S => S.card_le_univ
  refine ⟨fun T => ?_, fun S T d => ?_, fun i => ?_, ?_, fun S c => ?_, fun S c => ?_⟩
  · have key : ∀ k < 7, ([0, 0, 30, 50, 70, 100, 100].getD k 0 : ℕ)
        + [0, 0, 30, 50, 70, 100, 100].getD (6 - k) 0 = 100 := by decide
    have := key T.card (by have := c6 T; omega)
    rw [val T _ rfl, val Tᶜ (6 - T.card) (by rw [card_compl]; rfl), ← add_div, ← Nat.cast_add, this]
    norm_num
  · have key : ∀ a < 7, ∀ b < 7, a + b ≤ 6 → ([0, 0, 30, 50, 70, 100, 100].getD a 0 : ℕ)
        + [0, 0, 30, 50, 70, 100, 100].getD b 0 ≤ [0, 0, 30, 50, 70, 100, 100].getD (a + b) 0 := by
      decide
    have u := card_union_of_disjoint d
    have := c6 (S ∪ T)
    have k := key S.card (by omega) T.card (by omega) (by omega)
    rw [val S _ rfl, val T _ rfl, val (S ∪ T) _ u, ← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast k) (by norm_num)
  · rw [val _ 1 (card_singleton i)]; norm_num [List.getD]
  · rw [val _ 6 rfl]; norm_num [List.getD]
  · rw [val S 2 c]; norm_num [List.getD]
  · rw [val S 3 c]; norm_num [List.getD]

#print axioms lemmaD
#print axioms lemmaM
#print axioms one_violated_pair
#print axioms h5_except_one
#print axioms witness

end VNM.Six
