/-
# Spivak, *Calculus*, 4th edition, Chapter 16: the changed problem

The Chapter 16 text is unchanged apart from one word (see `docs/fourth/chapter16.md`), and
the problem set still consists of Problems 1 and 2. The one mathematical change is in

* **Problem 1(a)**, which in the 4th edition carries the extra hypothesis
  "with `∠AOB ≤ π/4`". This is exactly the hypothesis that the 3rd-edition statement was
  missing (the formula picks the smaller root of the quadratic; see the
  "Correction to Spivak" on `Chapter16.problem1_a` and the counterexample
  `Chapter16.problem1_a_needs_angle`). So the 4th edition is now correct as printed.

`problem1_a` below restates `Chapter16.problem1_a` with the hypothesis in the 4th edition's
own form: `A = (cos θ, sin θ)` with `0 ≤ θ ≤ π/4`.
-/
import SpivakCalculus.Chapter16Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter16

open Set Spivak.Chapter16 Real

/-- `∠AOB ≤ π/4` means `sin θ ≤ cos θ`, i.e. the point `A = (cos θ, sin θ)` lies below the
diagonal. -/
theorem sin_le_cos_of_le_pi_div_four {θ : ℝ} (h0 : 0 ≤ θ) (h4 : θ ≤ π / 4) :
    sin θ ≤ cos θ := by
  have hpi := pi_pos
  rw [← cos_pi_div_two_sub]
  exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

/-- Problem 1(a) (4th edition): for the areas of the triangles `OAB` and `OAC` of Figure 1,
where `A = (cos θ, sin θ)` is on the unit circle with `∠AOB = θ ≤ π/4`, `B = (cos θ, 0)` and
`C = (1, 0)`,
`area OAC = ½ √((1 − √(1 − 16 (area OAB)²))/2)`.

The hypothesis `θ ≤ π/4` is new in the 4th edition and is exactly what the 3rd-edition
statement needed (`Chapter16.problem1_a_needs_angle`). -/
theorem problem1_a {θ : ℝ} (h0 : 0 ≤ θ) (h4 : θ ≤ π / 4) :
    triArea origin (cos θ, sin θ) (1, 0) =
      1 / 2 * √((1 - √(1 - 16 * triArea origin (cos θ, sin θ) (cos θ, 0) ^ 2)) / 2) := by
  have hpi := pi_pos
  have hcirc : cos θ ^ 2 + sin θ ^ 2 = 1 := by
    rw [add_comm]; exact sin_sq_add_cos_sq θ
  exact _root_.Spivak.Chapter16.problem1_a hcirc
    (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))
    (sin_le_cos_of_le_pi_div_four h0 h4)

end Chapter16
end Fourth
end Spivak
