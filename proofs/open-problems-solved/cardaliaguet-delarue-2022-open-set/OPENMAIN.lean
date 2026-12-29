/- OPENMAIN.lean: Theorem O in one statement. Game side (a)-(c): OPENJOIN (with
Lemma T). Control side (d), (e): OPENCTRL. -/
import OPENJOIN
import OPENBRIDGE
import OPENCTRL

set_option linter.all false

namespace OPEN

open Set Real Finset Filter Exit
open scoped Topology NNReal

variable {m : ℕ}

lemma A_10000 {A : ℝ} (hA : exp (300 * ((m:ℝ)+1)) ≤ A) : 10000 ≤ A := by
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have x : (300:ℝ) ≤ 300 * ((m:ℝ)+1) := by linarith
  have q := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 300 * ((m:ℝ)+1) by linarith)
  nlinarith [mul_le_mul x x (by norm_num : (0:ℝ) ≤ 300) (by linarith)]

/-- **Theorem O (a)-(e).**  d = m+1 >= 2 states, A >= e^(300 d), N = M+1 players. One M0, depending on m and A only,
for all base costs g as in O1 and all psi in the open set; F = Fpsi g M psi, horizon 1/m. -/
theorem theoremO (m : ℕ) (m0 : 0 < m) (A : ℝ) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ (g : ℝ → ℝ) (ψ : (Fin (m+1) → ℝ) → ℝ), GBase A g → Pot ψ →
      -- the game: a solution of the Nash system exists
      (∃ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc (Fpsi g M ψ)) (1/m) v) ∧
      (∀ v : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc (Fpsi g M ψ)) (1/m) v →
        -- (a) it is the only one
        (∀ v' : Fin (M+1) → Cfg m M → ℝ → ℝ, NashSysG (tc (Fpsi g M ψ)) (1/m) v' →
          ∀ i x, ∀ t ∈ Set.Icc (0:ℝ) (1/m), v i x t = v' i x t) ∧
        -- (c) values
        (∀ (x : Cfg m M) (i : Fin (M+1)), x i = 0 → Spread A x → ∀ l, l ≠ 0 →
          19/10 ≤ v i x (1/m) - v i (Function.update x i l) (1/m)) ∧
        -- (b) paths
        (∀ x0 : Cfg m M, Spread A x0 →
          (∃ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ COUNT.Master (1/m) v p) ∧
          ∀ p : Cfg m M → ℝ → ℝ, (∀ x, p x 0 = if x = x0 then 1 else 0) → COUNT.Master (1/m) v p →
            (∀ x, ∀ τ ∈ Set.Icc (0:ℝ) (1/m), 0 ≤ p x τ) ∧ (∑ x, p x (1/m) = 1) ∧
            1 - 2 * exp (-(14 * ((m:ℝ)+1) * M / A))
              ≤ ∑ x ∈ univ.filter (fun x : Cfg m M => (cnt x 0 : ℝ) < M/(2*A)), p x (1/m))) ∧
      -- the control problem, from every point of the simplex
      (∀ mu0 ∈ stdSimplex ℝ (Fin (m+1)),
        -- (d)
        (1/2 ≤ mu0 0 →
          (∃ mu al, AdmD (1/(m:ℝ)) mu0 mu al ∧
            runD (1/(m:ℝ)) mu al + Phi g ψ (mu (1/(m:ℝ))) = uO g ψ (1/(m:ℝ)) mu0) ∧
          ∀ mu al, AdmD (1/(m:ℝ)) mu0 mu al →
            runD (1/(m:ℝ)) mu al + Phi g ψ (mu (1/(m:ℝ))) ≤ uO g ψ (1/(m:ℝ)) mu0 →
            34/100 * mu0 0 ≤ mu (1/(m:ℝ)) 0 ∧ 17/100 ≤ mu (1/(m:ℝ)) 0) ∧
        -- (e), difference quotient
        (55/100 ≤ mu0 0 → ∀ j : Fin (m+1), j ≠ 0 →
          (uO g ψ (1/(m:ℝ)) mu0
              - uO g ψ (1/(m:ℝ)) (mu0 - (1/20 : ℝ) • (Pi.single 0 1 - Pi.single j 1))) / (1/20) < 87/100) ∧
        -- (e), derivative
        (55/100 ≤ mu0 0 → ContDiff ℝ 2 ψ →
          (∀ nu ∈ stdSimplex ℝ (Fin (m+1)), ∀ a ∈ stdSimplex ℝ (Fin (m+1)), ∀ b ∈ stdSimplex ℝ (Fin (m+1)),
            fderiv ℝ (fderiv ℝ ψ) nu (a - b) (a - b) ≤ 1) →
          ∀ j : Fin (m+1), j ≠ 0 → ∀ D : ℝ,
          HasDerivWithinAt (fun t : ℝ => uO g ψ (1/(m:ℝ)) (mu0 - t • (Pi.single 0 1 - Pi.single j 1)))
            (-D) (Ici 0) 0 → D < 9/10)) := by
  obtain ⟨M0, h⟩ := theoremO_potential m m0 A hA (lemmaT_holds m0 (by linarith [A_10000 hA]))
  refine ⟨M0, fun M hM g ψ B P => ?_⟩
  have A1 := A_10000 hA
  obtain ⟨ex, game⟩ := h M hM g ψ ⟨B.anti, B.low, B.high, B.lip⟩ P
  refine ⟨ex, game, fun mu0 S => ?_⟩
  obtain ⟨p0, s0⟩ := S
  have T0 : (0:ℝ) ≤ 1/(m:ℝ) := by positivity
  refine ⟨fun x1 => ⟨?_, fun mu al adm min => ?_⟩, fun x1 j j0 => quotient_lt B A1 P m0 p0 s0 x1 j0,
    fun x1 C2 second j j0 D der => deriv_lt B A1 P m0 C2 second p0 s0 x1 j0 der⟩
  · obtain ⟨al, Bd, mu, _, _, adm, least⟩ := exists_min B A1 P T0 p0 s0
    exact ⟨mu, _, adm, (IsLeast.csInf_eq least).symm⟩
  · have k := share_ge B A1 P m0 p0 s0 x1 adm min
    exact ⟨k, by linarith⟩

/-- the **Consequence** of O1: from a start with share at least 1/2 and every target occupied as in Spread, the game
ends with a share of state 0 below 1/(2A) with probability at least 1 - 2 exp(-14 d M/A), and every minimiser of
the planner from the same distribution ends with a share of at least 0.17 -/
theorem theoremO_consequence (m : ℕ) (m0 : 0 < m) (A : ℝ) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M → ∀ (g : ℝ → ℝ) (ψ : (Fin (m+1) → ℝ) → ℝ), GBase A g → Pot ψ →
      ∀ x0 : Cfg m M, Spread A x0 → ((M:ℝ)+1)/2 ≤ cnt x0 0 →
        (∃ (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (p : Cfg m M → ℝ → ℝ), NashSysG (tc (Fpsi g M ψ)) (1/m) v ∧
          (∀ x, p x 0 = if x = x0 then 1 else 0) ∧ COUNT.Master (1/m) v p) ∧
        (∀ (v : Fin (M+1) → Cfg m M → ℝ → ℝ) (p : Cfg m M → ℝ → ℝ), NashSysG (tc (Fpsi g M ψ)) (1/m) v →
          (∀ x, p x 0 = if x = x0 then 1 else 0) → COUNT.Master (1/m) v p →
          1 - 2 * exp (-(14 * ((m:ℝ)+1) * M / A))
            ≤ ∑ x ∈ univ.filter (fun x : Cfg m M => (cnt x 0 : ℝ)/((M:ℝ)+1) < 1/(2*A)), p x (1/m)) ∧
        (∃ mu al, AdmD (1/(m:ℝ)) (fun k => (cnt x0 k : ℝ)/((M:ℝ)+1)) mu al ∧
          runD (1/(m:ℝ)) mu al + Phi g ψ (mu (1/(m:ℝ)))
            = uO g ψ (1/(m:ℝ)) (fun k => (cnt x0 k : ℝ)/((M:ℝ)+1))) ∧
        (∀ mu al, AdmD (1/(m:ℝ)) (fun k => (cnt x0 k : ℝ)/((M:ℝ)+1)) mu al →
          runD (1/(m:ℝ)) mu al + Phi g ψ (mu (1/(m:ℝ)))
            ≤ uO g ψ (1/(m:ℝ)) (fun k => (cnt x0 k : ℝ)/((M:ℝ)+1)) →
          17/100 ≤ mu (1/(m:ℝ)) 0) := by
  obtain ⟨M0, h⟩ := theoremO m m0 A hA
  refine ⟨M0, fun M hM g ψ B P x0 spread half => ?_⟩
  obtain ⟨⟨v, hv⟩, game, ctrl⟩ := h M hM g ψ B P
  have A0 : 0 < A := by linarith [A_10000 hA]
  have N0 : (0:ℝ) < (M:ℝ)+1 := by positivity
  have S : (fun k => (cnt x0 k : ℝ)/((M:ℝ)+1)) ∈ stdSimplex ℝ (Fin (m+1)) := by
    refine ⟨fun k => by positivity, ?_⟩
    have e : ∑ k, cnt x0 k = M+1 := by
      have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (M+1))))
        (t := (univ : Finset (Fin (m+1)))) (f := x0) (fun _ _ => Finset.mem_univ _)
      rw [card_univ, Fintype.card_fin] at this
      exact this.symm
    rw [← sum_div, ← Nat.cast_sum, e, Nat.cast_add, Nat.cast_one, div_self N0.ne']
  have x1 : 1/2 ≤ (cnt x0 0 : ℝ)/((M:ℝ)+1) := by
    rw [le_div_iff₀ N0]; linarith
  obtain ⟨d, _, _⟩ := ctrl _ S
  obtain ⟨dex, dall⟩ := d x1
  obtain ⟨_, _, paths⟩ := game v hv
  obtain ⟨⟨p, p0, Mp⟩, _⟩ := paths x0 spread
  refine ⟨⟨v, p, hv, p0, Mp⟩, fun v' p' hv' p0' Mp' => ?_, dex, fun mu al adm min => (dall mu al adm min).2⟩
  obtain ⟨_, _, paths'⟩ := game v' hv'
  obtain ⟨pos, _, low⟩ := (paths' x0 spread).2 p' p0' Mp'
  refine low.trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => pos x _ ⟨by positivity, le_rfl⟩))
  rw [mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have k := (lt_div_iff₀ (by positivity : (0:ℝ) < 2*A)).1 hx.2
  rw [div_lt_div_iff₀ N0 (by positivity)]
  linarith

/-! ### the hypotheses can be met -/

/-- for every A there is a base cost, psi = 0 is in the set, and it satisfies the bound of the derivative clause -/
theorem hypotheses_met (m : ℕ) (A : ℝ) (hA : exp (300 * ((m:ℝ)+1)) ≤ A) :
    (∃ g, GBase A g) ∧ Pot (fun _ : Fin (m+1) → ℝ => (0:ℝ)) ∧
    ContDiff ℝ 2 (fun _ : Fin (m+1) → ℝ => (0:ℝ)) ∧
    ∀ nu a b : Fin (m+1) → ℝ, fderiv ℝ (fderiv ℝ (fun _ : Fin (m+1) → ℝ => (0:ℝ))) nu (a - b) (a - b) ≤ 1 := by
  refine ⟨⟨_, gbase_exists (by linarith [A_10000 hA])⟩, pot_zero, contDiff_const, fun nu a b => ?_⟩
  have e : fderiv ℝ (fun _ : Fin (m+1) → ℝ => (0:ℝ)) = 0 := by funext x; simp
  rw [e]; simp

/-- psi = k mu_1 mu_2 (at least three states, 0 < k < 1/200) is in the set, and F_1 - F_2 = k (mu_2 - mu_1) there:
the costs do not depend on mu_0 alone -/
theorem pot_mul (m2 : 2 ≤ m) {k : ℝ} (k0 : 0 < k) (k1 : k < 1/200) :
    let i1 : Fin (m+1) := ⟨1, by omega⟩
    let i2 : Fin (m+1) := ⟨2, by omega⟩
    Pot (fun mu : Fin (m+1) → ℝ => k * mu i1 * mu i2) ∧
    ∀ mu : Fin (m+1) → ℝ, gmz (fun mu : Fin (m+1) → ℝ => k * mu i1 * mu i2) mu i1
      - gmz (fun mu : Fin (m+1) → ℝ => k * mu i1 * mu i2) mu i2 = k * (mu i2 - mu i1) := by
  intro i1 i2
  have ne : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have val : ∀ (mu : Fin (m+1) → ℝ) (i : Fin (m+1)),
      gmz (fun mu : Fin (m+1) → ℝ => k * mu i1 * mu i2) mu i
        = k * ((if i = i2 then mu i1 else 0) + (if i = i1 then mu i2 else 0) - (mu i1 + mu i2)/((m:ℝ)+1)) := by
    intro mu i
    have d := ((hasFDerivAt_apply (𝕜 := ℝ) i1 mu).const_mul k).mul (hasFDerivAt_apply (𝕜 := ℝ) i2 mu)
    have e : ∀ j, fderiv ℝ (fun mu : Fin (m+1) → ℝ => k * mu i1 * mu i2) mu (Pi.single j 1)
        = k * ((if j = i2 then mu i1 else 0) + (if j = i1 then mu i2 else 0)) := by
      intro j
      rw [show (fun mu : Fin (m+1) → ℝ => k * mu i1 * mu i2) = (fun y => k * y i1) * (fun f => f i2) from rfl,
        d.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Pi.single_apply, eq_comm (a := i1), eq_comm (a := i2)]
      split_ifs <;> ring
    unfold gmz
    simp only [e, ← mul_sum, sum_add_distrib, sum_ite_eq', Finset.mem_univ, if_true]
    ring
  refine ⟨⟨?_, fun mu S i => ?_⟩, fun mu => ?_⟩
  · have pr : ∀ i : Fin (m+1), ContDiff ℝ 1 (fun mu : Fin (m+1) → ℝ => mu i) := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m+1) => ℝ) i).contDiff
    exact (contDiff_const.mul (pr i1)).mul (pr i2)
  · rw [val, abs_mul, abs_of_pos k0]
    have a0 := S.1 i1
    have b0 := S.1 i2
    have ab : mu i1 + mu i2 ≤ 1 := by
      have := sum_le_sum_of_subset_of_nonneg (f := mu) (subset_univ ({i1, i2} : Finset (Fin (m+1))))
        (fun j _ _ => S.1 j)
      rw [sum_pair ne, S.2] at this
      exact this
    have q0 : 0 ≤ (mu i1 + mu i2)/((m:ℝ)+1) := by positivity
    have q1 : (mu i1 + mu i2)/((m:ℝ)+1) ≤ 1 := by
      refine (div_le_self (by positivity) ?_).trans ab
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have le1 : |(if i = i2 then mu i1 else 0) + (if i = i1 then mu i2 else 0) - (mu i1 + mu i2)/((m:ℝ)+1)| ≤ 1 := by
      rw [abs_le]
      split_ifs with c1 c2 c2 <;> constructor <;> linarith
    exact lt_of_le_of_lt (mul_le_of_le_one_right k0.le le1) k1
  · rw [val, val, if_neg ne, if_pos rfl, if_pos rfl, if_neg ne.symm]
    ring

end OPEN

#print axioms OPEN.theoremO
#print axioms OPEN.theoremO_consequence
#print axioms OPEN.hypotheses_met
#print axioms OPEN.pot_mul
