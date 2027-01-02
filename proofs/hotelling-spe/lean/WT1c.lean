import P_T1c
import Levels
open MeasureTheory Set

namespace Cert.T1c
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] IA.evalAt IA.rrun IA.J

/-- The positivity conditions other than `E1 < estar`. -/
def condW : List Nat := (progs 1).condOut.erase 12

theorem sides (v : Fin 6 → ℝ) (y x : ℝ) (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ condW, 0 < evalAt (progs 1).cond o v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Side y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) ∧
    Side x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have e3 := (eq3 v y x).symm.trans (heq 3)
  have e4 := (eq4 v y x).symm.trans (heq 4)
  have e5 := (eq5 v y x).symm.trans (heq 5)
  have p0 := lt_of_lt_of_eq (hcond 6 (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 7 (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 10 (by decide)) (c2 v y x)
  have p4 := lt_of_lt_of_eq (hcond 4 (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 1 (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 24 (by decide)) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 60 (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 33 (by decide)) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 63 (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 73 (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 75 (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 77 (by decide)) (c12 v y x)
  have p13 := lt_of_lt_of_eq (hcond 80 (by decide)) (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 71 (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 90 (by decide)) (c15 v y x)
  have p16 := lt_of_lt_of_eq (hcond 5 (by decide)) (c16 v y x)
  have p17 := lt_of_lt_of_eq (hcond 0 (by decide)) (c17 v y x)
  have p18 := lt_of_lt_of_eq (hcond 91 (by decide)) (c18 v y x)
  have p19 := lt_of_lt_of_eq (hcond 123 (by decide)) (c19 v y x)
  have p20 := lt_of_lt_of_eq (hcond 99 (by decide)) (c20 v y x)
  have p21 := lt_of_lt_of_eq (hcond 126 (by decide)) (c21 v y x)
  have p22 := lt_of_lt_of_eq (hcond 135 (by decide)) (c22 v y x)
  have p23 := lt_of_lt_of_eq (hcond 137 (by decide)) (c23 v y x)
  have p24 := lt_of_lt_of_eq (hcond 138 (by decide)) (c24 v y x)
  have p25 := lt_of_lt_of_eq (hcond 141 (by decide)) (c25 v y x)
  have p26 := lt_of_lt_of_eq (hcond 133 (by decide)) (c26 v y x)
  have p27 := lt_of_lt_of_eq (hcond 151 (by decide)) (c27 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 104 (by decide)) (iii0 v y x u)
  have III2 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 181 (by decide)) (iii1 v y x u)
  have f1 : Facts y x (1 - y - x) (v 4) (v 1) ((v 2) - (1 - y - x)) ((v 0) + (1 - y - x)) (v 3) :=
    { hX := p0, hY := p1, hz := p2, hs := by ring, hE := p4, ha := p5, hac := p6, hcd := le_of_lt p7, hdb := p8, hai := p9, hgap := le_of_lt p10, hci := p11, hb3 := p12, densU := p13, densL := by linarith only [e0], gapEq := Or.inr e0, R := p14, II := p15, III := III1, eqA := e1, eqB := Or.inl e2 }
  have f2 : Facts x y (1 - y - x) (v 5) (v 0) ((v 3) - (1 - y - x)) ((v 1) + (1 - y - x)) (v 2) :=
    { hX := p1, hY := p0, hz := p2, hs := by ring, hE := p16, ha := p17, hac := p18, hcd := le_of_lt p19, hdb := p20, hai := p21, hgap := le_of_lt p22, hci := p23, hb3 := p24, densU := p25, densL := by linarith only [e3], gapEq := Or.inr e3, R := p26, II := p27, III := III2, eqA := e4, eqB := Or.inl e5 }
  exact ⟨f1.side, f2.side⟩

end Cert.T1c
#print axioms Cert.T1c.sides
