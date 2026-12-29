/- PLANU.lean: section 2.2, "the formula for u": the planner's least cost is min over 0 <= y <= x of F. -/
import PLAN
import MZPLAN

set_option linter.all false

namespace PLAN

open Set Real Filter MeasureTheory Exit

variable {g : ℝ → ℝ}

/-- the costs of the planner's control problem x' = (1-x) a0 - x a1 with time t to go -/
def ctrl (g : ℝ → ℝ) (t x : ℝ) : Set ℝ :=
  {c | ∃ sh a1 a0 : ℝ → ℝ, Adm t x sh a1 a0 ∧
    c = (∫ s in (0:ℝ)..t, (sh s * (a1 s)^2 + (1 - sh s) * (a0 s)^2)/2) + Gi g (sh t)}

/-- **The formula for u**: the least cost of the control problem exists and equals min F -/
theorem value_formula (C : Cost g) {t x : ℝ} (t0 : 0 < t) (x0 : 0 < x) (x1 : x ≤ 1) :
    IsLeast (ctrl g t x) (uval g t x) := by
  have mono : MonotoneOn (Gi g) (Icc 0 1) := fun a ha b hb ab => by
    have := Gc_cont C
    have m : Monotone (Gc g) := monotone_of_hasDerivAt_nonneg (fun y => Gc_der C y) (fun y => (gc_pos C y).le)
    rw [← Gc_eq ha, ← Gc_eq hb]
    exact m ab
  have m := isMin_ymin C t0 x0.le x1
  obtain ⟨y0, yx, _⟩ := isMin_char C t0 x0 x1 m
  constructor
  · obtain ⟨sh, a1, adm, cost, xT⟩ := path_run (T := t) (x0 := x) (sg := sqrt (ymin g t x)) t0 x1 x0.le
      (sqrt_pos.2 y0) (sqrt_le_sqrt yx.le)
    refine ⟨sh, a1, fun _ => 0, adm, ?_⟩
    rw [cost, xT, sq_sqrt y0.le]
    unfold uval Fy; ring
  · rintro c ⟨sh, a1, a0, adm, rfl⟩
    obtain ⟨y, hy, k⟩ := lower_two mono t0 x0.le x1 adm
    exact (m.2 y hy).trans k

end PLAN

#print axioms PLAN.value_formula
