import P_T1c
import P_T1b
import P_T1a
import Levels
open MeasureTheory Set

namespace Cert.T1c
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] IA.evalAt IA.rrun IA.J

theorem sidesL1 (v : Fin 6 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ (progs 1).condOut, o ∉ ([60, 135] : List Nat) → 0 < evalAt (progs 1).cond o v y x)
    (hq : ∀ o ∈ ([60, 135] : List Nat), 0 ≤ evalAt (progs 1).cond o v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Side y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) ∧
    Side x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) ∧
    0 < estar - (v 4) := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have e5 := (eq5 v y x).symm.trans (heq 5)
  have p0 := lt_of_lt_of_eq (hcond 6 (by decide) (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 7 (by decide) (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 10 (by decide) (by decide)) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 12 (by decide) (by decide)) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 4 (by decide) (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by decide) (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 24 (by decide) (by decide)) (c6 v y x)
  have p7 := le_of_le_of_eq (hq 60 (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 33 (by decide) (by decide)) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 63 (by decide) (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 73 (by decide) (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 75 (by decide) (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 77 (by decide) (by decide)) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 80 (by decide) (by decide)) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 71 (by decide) (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 90 (by decide) (by decide)) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 5 (by decide) (by decide)) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by decide) (by decide)) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 91 (by decide) (by decide)) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 123 (by decide) (by decide)) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 99 (by decide) (by decide)) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 126 (by decide) (by decide)) (c21 v y x)
  have p22 := le_of_le_of_eq (hq 135 (by decide)) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 137 (by decide) (by decide)) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 138 (by decide) (by decide)) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 141 (by decide) (by decide)) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 133 (by decide) (by decide)) (c26 v y x)
  have p27 := lt_of_lt_of_eq (hcond 151 (by decide) (by decide)) (c27 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 104 (by decide)) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 181 (by decide)) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := p7, hdb := p8, hai := p9, hgap := le_of_lt p10, hci := p11, hb3 := p12, densU := p13, densL := by linarith only [e0], gapEq := Or.inr e0, R := p14, II := p15, III := III1, eqA := e1, eqB := Or.inl e2 }
  have f2 : Facts x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := le_of_lt p19, hdb := p20, hai := p21, hgap := p22, hci := p23, hb3 := p24, densU := p25, densL := by linarith only [e3], gapEq := Or.inr e3, R := p26, II := p27, III := III2, eqA := e4, eqB := Or.inl e5 }
  exact ⟨f1.side, f2.side, p3⟩

end Cert.T1c
#print axioms Cert.T1c.sidesL1

namespace Cert.T1b
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] IA.evalAt IA.rrun IA.J

theorem sidesR1 (v : Fin 5 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ (progs 1).condOut, o ∉ ([78] : List Nat) → 0 < evalAt (progs 1).cond o v y x)
    (hq : ∀ o ∈ ([78] : List Nat), 0 ≤ evalAt (progs 1).cond o v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Side y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) (v 2) ∧
    Side x y (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) ∧
    0 < estar - (v 3) := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have p0 := lt_of_lt_of_eq (hcond 5 (by decide) (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 6 (by decide) (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 9 (by decide) (by decide)) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 11 (by decide) (by decide)) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 3 (by decide) (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by decide) (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 24 (by decide) (by decide)) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 33 (by decide) (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 59 (by decide) (by decide)) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 69 (by decide) (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 70 (by decide) (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 72 (by decide) (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 75 (by decide) (by decide)) (c12 v y x)
  have p13 := le_of_le_of_eq (hq 78 (by decide)) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 67 (by decide) (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 87 (by decide) (by decide)) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 4 (by decide) (by decide)) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by decide) (by decide)) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 88 (by decide) (by decide)) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 121 (by decide) (by decide)) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 96 (by decide) (by decide)) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 124 (by decide) (by decide)) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 133 (by decide) (by decide)) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 134 (by decide) (by decide)) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 137 (by decide) (by decide)) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 131 (by decide) (by decide)) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 147 (by decide) (by decide)) (c26 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 100 (by decide)) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 178 (by decide)) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) (v 2) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_eq (sub_self _).symm, hdb := p7, hai := p8, hgap := le_of_lt p9, hci := p10, hb3 := p11, densU := p12, densL := p13, gapEq := Or.inl (sub_self _), R := p14, II := p15, III := III1, eqA := e0, eqB := Or.inl e1 }
  have f2 : Facts x y (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := le_of_lt p19, hdb := p20, hai := p21, hgap := le_of_eq (by ring), hci := p22, hb3 := p23, densU := p24, densL := by linarith only [e2], gapEq := Or.inr e2, R := p25, II := p26, III := III2, eqA := e4, eqB := Or.inr ⟨by ring, e3⟩ }
  exact ⟨f1.side, f2.side, p3⟩

end Cert.T1b
#print axioms Cert.T1b.sidesR1

namespace Cert.T1b
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] IA.evalAt IA.rrun IA.J

theorem sidesL2 (v : Fin 5 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ (progs 1).condOut, o ∉ ([69, 121] : List Nat) → 0 < evalAt (progs 1).cond o v y x)
    (hq : ∀ o ∈ ([69, 121] : List Nat), 0 ≤ evalAt (progs 1).cond o v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Side y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) (v 2) ∧
    Side x y (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) ∧
    0 < estar - (v 3) := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have p0 := lt_of_lt_of_eq (hcond 5 (by decide) (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 6 (by decide) (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 9 (by decide) (by decide)) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 11 (by decide) (by decide)) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 3 (by decide) (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by decide) (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 24 (by decide) (by decide)) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 33 (by decide) (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 59 (by decide) (by decide)) (c8 v y x)
  have p9 := le_of_le_of_eq (hq 69 (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 70 (by decide) (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 72 (by decide) (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 75 (by decide) (by decide)) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 78 (by decide) (by decide)) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 67 (by decide) (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 87 (by decide) (by decide)) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 4 (by decide) (by decide)) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by decide) (by decide)) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 88 (by decide) (by decide)) (c18 v y x)
  have p19 := le_of_le_of_eq (hq 121 (by decide)) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 96 (by decide) (by decide)) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 124 (by decide) (by decide)) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 133 (by decide) (by decide)) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 134 (by decide) (by decide)) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 137 (by decide) (by decide)) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 131 (by decide) (by decide)) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 147 (by decide) (by decide)) (c26 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 100 (by decide)) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 178 (by decide)) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 3) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) (v 2) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_eq (sub_self _).symm, hdb := p7, hai := p8, hgap := p9, hci := p10, hb3 := p11, densU := p12, densL := le_of_lt p13, gapEq := Or.inl (sub_self _), R := p14, II := p15, III := III1, eqA := e0, eqB := Or.inl e1 }
  have f2 : Facts x y (1 - y - x) (v 4) (v 0) ((v 2) - (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := p19, hdb := p20, hai := p21, hgap := le_of_eq (by ring), hci := p22, hb3 := p23, densU := p24, densL := by linarith only [e2], gapEq := Or.inr e2, R := p25, II := p26, III := III2, eqA := e4, eqB := Or.inr ⟨by ring, e3⟩ }
  exact ⟨f1.side, f2.side, p3⟩

end Cert.T1b
#print axioms Cert.T1b.sidesL2

namespace Cert.T1a
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] IA.evalAt IA.rrun IA.J

theorem sidesR2 (v : Fin 4 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ (progs 1).condOut, o ∉ ([134] : List Nat) → 0 < evalAt (progs 1).cond o v y x)
    (hq : ∀ o ∈ ([134] : List Nat), 0 ≤ evalAt (progs 1).cond o v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Side y x (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) ((v 1) + 2 * (1 - y - x)) ∧
    Side x y (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) ∧
    0 < estar - (v 2) := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have p0 := lt_of_lt_of_eq (hcond 4 (by decide) (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 5 (by decide) (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 8 (by decide) (by decide)) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 10 (by decide) (by decide)) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 2 (by decide) (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by decide) (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 23 (by decide) (by decide)) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 32 (by decide) (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 59 (by decide) (by decide)) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 68 (by decide) (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 70 (by decide) (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 73 (by decide) (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 76 (by decide) (by decide)) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 67 (by decide) (by decide)) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 85 (by decide) (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 3 (by decide) (by decide)) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 0 (by decide) (by decide)) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 86 (by decide) (by decide)) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 94 (by decide) (by decide)) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 119 (by decide) (by decide)) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 127 (by decide) (by decide)) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 128 (by decide) (by decide)) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 131 (by decide) (by decide)) (c22 v y x)
  have p23 := le_of_le_of_eq (hq 134 (by decide)) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 126 (by decide) (by decide)) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 143 (by decide) (by decide)) (c25 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 100 (by decide)) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 175 (by decide)) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 2) (v 1) ((v 0) + (1 - y - x)) ((v 0) + (1 - y - x)) ((v 1) + 2 * (1 - y - x)) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_eq (sub_self _).symm, hdb := p7, hai := p8, hgap := le_of_eq (by ring), hci := p9, hb3 := p10, densU := p11, densL := le_of_lt p12, gapEq := Or.inl (sub_self _), R := p13, II := p14, III := III1, eqA := e1, eqB := Or.inr ⟨by ring, e0⟩ }
  have f2 : Facts x y (1 - y - x) (v 3) (v 0) ((v 1) + (1 - y - x)) ((v 1) + (1 - y - x)) ((v 0) + 2 * (1 - y - x)) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p15, ha := p16, hac := p17, hcd := le_of_eq (sub_self _).symm, hdb := p18, hai := p19, hgap := le_of_eq (by ring), hci := p20, hb3 := p21, densU := p22, densL := p23, gapEq := Or.inl (sub_self _), R := p24, II := p25, III := III2, eqA := e3, eqB := Or.inr ⟨by ring, e2⟩ }
  exact ⟨f1.side, f2.side, p3⟩

end Cert.T1a
#print axioms Cert.T1a.sidesR2
