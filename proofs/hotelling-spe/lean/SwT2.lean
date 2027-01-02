import P_T2
import Levels
open MeasureTheory Set

namespace Cert
open IA Hotelling MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

structure Facts2w (x y z b1 c E2 : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hs : x + y + z = 1
  hb1 : 0 < b1
  hE2 : 0 < E2
  hac : 0 < c - b1 * b1 / 2
  hcb : 0 < b1 - c
  hg : 0 < b1 * b1 / 2 + 2 * z - b1
  hb3 : 0 < 3 - b1
  hc3 : 0 < 3 - (c + z)
  delta2 : 0 < 1 - T2Fb x z b1 c
  densU : 0 < b1 * b1 - T2Fb x z b1 c * (c * c)
  eq_s : T2sJ x z b1 c E2 * ((c + z) * (c + z)) - 2 * E2 = 0
  eq_b1 : b1 - (b1 * b1 / 2 + z + T2intS2 x z b1 c + (1 + y - x)) / 2 = 0
  eq_K2 : (b1 * b1 / 2 + z) * (x + (T2intS1 x z b1 c E2 + T2sJ x z b1 c E2 * (b1 - c)) / 2) - E2 = 0
  cond_h : 0 ≤ E2 - (b1 - z) * (x + y * T2sJ x z b1 c E2 + ((b1 * b1 / 2 - b1 + 2 * z)
    + T2intS1 x z b1 c E2 + T2sJ x z b1 c E2 * (b1 - c)) / 2)
  R : 0 < x + y * T2sJ x z b1 c E2 + z * T2sJ x z b1 c E2
    - (b1 - z) * (1 - T2sJ x z b1 c E2) / 2
  II : 0 < x + y * T2sJ x z b1 c E2 + z * T2sJ x z b1 c E2
    - (b1 - z) * (1 - T2sJ x z b1 c E2) / 2
    - (c - z) * (y * E2 / (x * ((b1 * b1 / 2 + z) * (b1 * b1 / 2 + z))))
  III : ∀ u ∈ Icc (0:ℝ) 1,
    let t := b1 * b1 / 2 + z + u * (c - b1 * b1 / 2)
    0 < phiJ y x z (b1 * b1 / 2) (c + z) (T2Fb x z b1 c) t
      (fJ x z (b1 * b1 / 2) 0 (u * (c - b1 * b1 / 2)) t)



lemma Facts2w.t2 {x y z b1 c E2 : ℝ} (f : Facts2w x y z b1 c E2) : T2 x y z b1 c E2 := by
  have ea : b1 * b1 / 2 = b1 ^ 2 / 2 := by ring
  have ha1 : 0 < b1 ^ 2 / 2 := by have := f.hb1; positivity
  have hd : 0 < b1 ^ 2 / 2 + z - z := by linarith
  have hsD : sD x E2 z (b1 ^ 2 / 2) c = T2sJ x z b1 c E2 := by
    unfold sD T2sJ; rw [sJ_eq, ea]
  have hF : ∀ t, fJ x z (b1 * b1 / 2) 0 (t - (b1 ^ 2 / 2 + z)) t
      = Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t := by
    intro t; rw [fJ_eq, ea]
  have hFb : T2Fb x z b1 c = Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 (c + z) := by
    rw [← hF]; unfold T2Fb
    have : c - b1 * b1 / 2 = c + z - (b1 ^ 2 / 2 + z) := by ring
    rw [this]
  have hdb : b1 ^ 2 / 2 + z ≤ c + z := by have := f.hac; rw [ea] at this; linarith
  have hint : ∀ t, b1 ^ 2 / 2 + z ≤ t → t ≤ c + z →
      (∫ w in t..(c + z), (1 - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 w))
      = (c + z - t) - (2 * (b1 ^ 2 / 2) * (1 / (t - z) - 1 / c)
          - 2 * x * (T2Fb x z b1 c - Fup x (b1 ^ 2 / 2) z (b1 ^ 2 / 2 + z) 0 t)) := by
    intro t h1 h2
    rw [integral_one_sub_Fup f.hx.ne' hd h1 h2, hFb]
    have : c + z - z = c := by ring
    rw [this]
  refine
    { hx := f.hx, hy := f.hy, hz := f.hz, hs := f.hs, hb1 := f.hb1, hE2 := f.hE2,
      hac := by have := f.hac; rw [ea] at this; linarith, hcb := by linarith [f.hcb],
      hg := by have := f.hg; rw [ea] at this; linarith, hb3 := by linarith [f.hb3],
      hc3 := by linarith [f.hc3], eq_s := ?_, delta2 := ?_, densU := ?_, eq_b1 := ?_,
      eq_K2 := ?_, cond_h := ?_, cond_II := ?_, cond_III := ?_ }
  · have := f.eq_s; rw [hsD]; nlinarith
  · have := f.delta2; rw [hFb] at this; linarith
  · have := f.densU; rw [hFb] at this; nlinarith
  · rw [hint _ le_rfl hdb, Fup_self]
    have := f.eq_b1
    unfold T2intS2 at this; rw [ea] at this
    have e : b1 ^ 2 / 2 + z - z = b1 ^ 2 / 2 := by ring
    rw [e]; linarith
  · have := f.eq_K2
    unfold T2intS1 at this; rw [ea, ← hsD] at this; linarith
  · have := f.cond_h
    unfold T2intS1 at this; rw [ea, ← hsD] at this; linarith
  · have h1 := f.II; have h2 := f.R
    rw [← hsD] at h1 h2
    have e : (b1 * b1 / 2 + z) * (b1 * b1 / 2 + z) = (b1 ^ 2 / 2 + z) ^ 2 := by ring
    rw [e] at h1
    rcases le_total (c - z) 0 with h | h
    · rw [max_eq_left h, zero_mul]; linarith
    · rw [max_eq_right h]; linarith
  · intro t ht
    have hbd : 0 < c - b1 * b1 / 2 := f.hac
    set u := (t - (b1 ^ 2 / 2 + z)) / (c - b1 * b1 / 2) with hu
    have hu01 : u ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [ht.1]) hbd.le, (div_le_one hbd).2 ?_⟩
      rw [ea]; linarith [ht.2]
    have h := f.III u hu01
    have eL : u * (c - b1 * b1 / 2) = t - (b1 ^ 2 / 2 + z) := div_mul_cancel₀ _ hbd.ne'
    have et : b1 * b1 / 2 + z + (t - (b1 ^ 2 / 2 + z)) = t := by rw [ea]; ring
    simp only [eL, et, hF] at h
    have htz : t - z ≠ 0 := by
      have h1 := ht.1; have : 0 < t - z := by linarith
      exact this.ne'
    have hcz : c + z - z ≠ 0 := by
      have h2 := f.hac; have h3 : 0 < c := by linarith
      simpa using h3.ne'
    rw [phiJ_eq f.hx.ne' htz hcz, ea, show c + z - z = c by ring] at h
    rw [hint t ht.1 ht.2]
    exact (sub_pos.1 h).le


end Cert

namespace Cert.T2
open IA Hotelling Cert MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
attribute [local irreducible] IA.evalAt IA.rrun IA.J

theorem factsY0 (v : Fin 3 → ℝ) (y x : ℝ)
    (heq : ∀ i, evalAt (progs 1).eq ((progs 1).eqOut i) v y x = 0)
    (hcond : ∀ o ∈ (progs 1).condOut, o ∉ ([86] : List Nat) → 0 < evalAt (progs 1).cond o v y x)
    (hq : 0 ≤ evalAt (progs 1).cond 86 v y x)
    (hiii : ∀ u ∈ Icc (0 : ℝ) 1, ∀ o ∈ (progs 1).iiiOut,
      0 < (rrun (progs 1).iii (List.ofFn (Fin.snoc (snoc2 v y x) u))).getD o 0) :
    Facts2w x y (1 - y - x) (v 0) (v 1) (v 2) ∧ 0 < estar - (v 0) * (v 0) / 2 := by
  have e0 := (eq0 v y x).symm.trans (heq 0)
  have e1 := (eq1 v y x).symm.trans (heq 1)
  have e2 := (eq2 v y x).symm.trans (heq 2)
  have p0 := lt_of_lt_of_eq (hcond 3 (by decide) (by decide)) (c0 v y x)
  have p1 := lt_of_lt_of_eq (hcond 4 (by decide) (by decide)) (c1 v y x)
  have p2 := lt_of_lt_of_eq (hcond 7 (by decide) (by decide)) (c2 v y x)
  have p3 := lt_of_lt_of_eq (hcond 66 (by decide) (by decide)) (c3 v y x)
  have p4 := lt_of_lt_of_eq (hcond 0 (by decide) (by decide)) (c4 v y x)
  have p5 := lt_of_lt_of_eq (hcond 2 (by decide) (by decide)) (c5 v y x)
  have p6 := lt_of_lt_of_eq (hcond 16 (by decide) (by decide)) (c6 v y x)
  have p7 := lt_of_lt_of_eq (hcond 67 (by decide) (by decide)) (c7 v y x)
  have p8 := lt_of_lt_of_eq (hcond 70 (by decide) (by decide)) (c8 v y x)
  have p9 := lt_of_lt_of_eq (hcond 72 (by decide) (by decide)) (c9 v y x)
  have p10 := lt_of_lt_of_eq (hcond 73 (by decide) (by decide)) (c10 v y x)
  have p11 := lt_of_lt_of_eq (hcond 74 (by decide) (by decide)) (c11 v y x)
  have p12 := lt_of_lt_of_eq (hcond 77 (by decide) (by decide)) (c12 v y x)
  have p13 := le_of_le_of_eq hq (c13 v y x)
  have p14 := lt_of_lt_of_eq (hcond 64 (by decide) (by decide)) (c14 v y x)
  have p15 := lt_of_lt_of_eq (hcond 94 (by decide) (by decide)) (c15 v y x)
  have III1 := fun u (hu : u ∈ Icc (0:ℝ) 1) =>
    lt_of_lt_of_eq (hiii u hu 93 (by decide)) (iii0 v y x u)
  have f : Facts2w x y (1 - y - x) (v 0) (v 1) (v 2) :=
    { hy := p0, hx := p1, hz := p2, hb1 := p4, hE2 := p5, hac := p6, hcb := p7, hg := p8, hb3 := p9, hc3 := p10, delta2 := p11, densU := p12, cond_h := p13, R := p14, II := p15, hs := by ring, III := III1, eq_s := e0, eq_b1 := e1, eq_K2 := e2 }
  exact ⟨f, p3⟩

end Cert.T2
#print axioms Cert.T2.factsY0
