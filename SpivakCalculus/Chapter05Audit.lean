/-
# Spivak, *Calculus*, Chapter 5: audit against the printed book

Additions found necessary when the Chapter 5 formalization (`Chapter05.lean`,
`Chapter05Problems.lean`, `Chapter05ProblemsB.lean`) was checked problem by
problem against the page images of the book (pp. 90–112):

* the **Lemma** of p. 101 (the three estimates behind Theorem 2) was not stated
  (`lemma_1`, `lemma_2`, `lemma_3`);
* 15(xi): the printed limit is `lim_{x→1} (x² − 1)³ sin((1/(x − 1))³)` — the
  cube may be read as applying to `1/(x − 1)` inside the sine; the existing
  `problem15_xi` treats `sin(1/(x − 1))³`, and here is the other reading (the
  answer, `0`, is the same);
* 40(a): the *perimeter* `2rn sin(π/n)` (the existing `problem40_a` gives the
  length of one side);
* 41: the steps of the "simpler proof" are all valid — `|x − a| < δ` really does
  give `√(a² − ε) < x < √(a² + ε)` and hence `|x² − a²| < ε`
  (`problem41_steps_valid`).  The fallacy is that the argument presupposes the
  existence of the square roots `√(a² ± ε)`, which is only proved in Chapter 7
  (Theorem 7-8) from the Intermediate Value Theorem applied to the continuity of
  `x²` — i.e. from the very limit being proved.
-/
import SpivakCalculus.Chapter05ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter05

open Real

/-- **Lemma** (p. 101), part (1): if `|x − x₀| < ε/2` and `|y − y₀| < ε/2`, then
`|(x + y) − (x₀ + y₀)| < ε`. -/
theorem lemma_1 {x x₀ y y₀ ε : ℝ} (hx : |x - x₀| < ε / 2) (hy : |y - y₀| < ε / 2) :
    |(x + y) - (x₀ + y₀)| < ε := by
  calc |(x + y) - (x₀ + y₀)| = |(x - x₀) + (y - y₀)| := by ring_nf
    _ ≤ |x - x₀| + |y - y₀| := abs_add_le _ _
    _ < ε := by linarith

/-- **Lemma** (p. 101), part (2): if `|x − x₀| < min(1, ε/(2(|y₀| + 1)))` and
`|y − y₀| < ε/(2(|x₀| + 1))`, then `|xy − x₀y₀| < ε`. -/
theorem lemma_2 {x x₀ y y₀ ε : ℝ} (hx : |x - x₀| < min 1 (ε / (2 * (|y₀| + 1))))
    (hy : |y - y₀| < ε / (2 * (|x₀| + 1))) : |x * y - x₀ * y₀| < ε := by
  have hA1 : |x - x₀| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hA2 : |x - x₀| < ε / (2 * (|y₀| + 1)) := lt_of_lt_of_le hx (min_le_right _ _)
  have hε : 0 < ε := by
    have := lt_of_le_of_lt (abs_nonneg _) hy
    rwa [div_pos_iff_of_pos_right (by positivity)] at this
  have hxb : |x| < 1 + |x₀| := by
    have := abs_sub_abs_le_abs_sub x x₀; linarith
  have e1 : (1 + |x₀|) * (ε / (2 * (|x₀| + 1))) = ε / 2 := by
    field_simp; ring
  have e2 : |y₀| * (ε / (2 * (|y₀| + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg y₀]
  have h1 : |x| * |y - y₀| ≤ (1 + |x₀|) * (ε / (2 * (|x₀| + 1))) :=
    mul_le_mul hxb.le hy.le (abs_nonneg _) (by positivity)
  have h2 : |y₀| * |x - x₀| ≤ |y₀| * (ε / (2 * (|y₀| + 1))) :=
    mul_le_mul_of_nonneg_left hA2.le (abs_nonneg _)
  calc |x * y - x₀ * y₀| = |x * (y - y₀) + y₀ * (x - x₀)| := by ring_nf
    _ ≤ |x * (y - y₀)| + |y₀ * (x - x₀)| := abs_add_le _ _
    _ = |x| * |y - y₀| + |y₀| * |x - x₀| := by rw [abs_mul, abs_mul]
    _ < ε := by linarith

/-- **Lemma** (p. 101), part (3): if `y₀ ≠ 0` and `|y − y₀| < min(|y₀|/2, ε|y₀|²/2)`,
then `y ≠ 0` and `|1/y − 1/y₀| < ε`. -/
theorem lemma_3 {y y₀ ε : ℝ} (hy₀ : y₀ ≠ 0) (hy : |y - y₀| < min (|y₀| / 2) (ε * |y₀| ^ 2 / 2)) :
    y ≠ 0 ∧ |1 / y - 1 / y₀| < ε := by
  have h1 : |y - y₀| < |y₀| / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : |y - y₀| < ε * |y₀| ^ 2 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hpos : 0 < |y₀| := abs_pos.mpr hy₀
  have hyb : |y₀| / 2 < |y| := by
    have := abs_sub_abs_le_abs_sub y₀ y
    rw [abs_sub_comm] at this; linarith
  have hy0 : y ≠ 0 := by
    intro h; rw [h, abs_zero] at hyb; linarith
  have hyp : 0 < |y| := abs_pos.mpr hy0
  refine ⟨hy0, ?_⟩
  rw [div_sub_div _ _ hy0 hy₀, abs_div, abs_mul, div_lt_iff₀ (by positivity)]
  have : |1 * y₀ - y * 1| = |y - y₀| := by rw [abs_sub_comm]; ring_nf
  rw [this]
  have hε : 0 < ε := by
    have := lt_of_le_of_lt (abs_nonneg _) h2
    by_contra hε; push_neg at hε
    nlinarith [sq_nonneg |y₀|]
  nlinarith [mul_lt_mul_of_pos_left hyb (mul_pos hε hpos)]

/-- Problem 15(xi), read as `(x² − 1)³ sin((1/(x − 1))³)`: the limit at `1` is `0`
(a bounded factor times a factor tending to `0`). -/
theorem problem15_xi' :
    ApproachesLimit (fun x => (x ^ 2 - 1) ^ 3 * Real.sin ((1 / (x - 1)) ^ 3)) 1 0 := by
  have hu : ApproachesLimit (fun x : ℝ => (x ^ 2 - 1) ^ 3) 1 0 :=
    limitOfContinuousAt (by fun_prop) (by norm_num)
  exact problem21_b (M := 1) hu (fun x => Real.abs_sin_le_one _)

/-- Problem 40(a): the perimeter of the regular `n`-gon inscribed in a circle of
radius `r` (`n` sides, each of length `2r sin(π/n)`) is `2rn sin(π/n)`. -/
theorem problem40_a_perimeter {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    n * √((r - r * Real.cos (2 * π / n)) ^ 2 + (0 - r * Real.sin (2 * π / n)) ^ 2) =
      2 * r * n * Real.sin (π / n) := by
  rw [problem40_a hr hn]; ring

/-- Problem 41: every step of the "much simpler proof" is correct once the square
roots exist: with `δ = min(√(a² + ε) − a, a − √(a² − ε))` (`0 < ε < a²`),
`|x − a| < δ` gives `|x² − a²| < ε`.  The fallacy is the (circular) use of the
existence of `√(a² ± ε)`, which Spivak proves only in Chapter 7 from the
continuity of `x²`. -/
theorem problem41_steps_valid {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a ^ 2) {x : ℝ}
    (hx : |x - a| < min (Real.sqrt (a ^ 2 + ε) - a) (a - Real.sqrt (a ^ 2 - ε))) :
    |x ^ 2 - a ^ 2| < ε := by
  obtain ⟨h1, h2⟩ := problem41 ha hε hεa hx
  have e1 := Real.sq_sqrt (show 0 ≤ a ^ 2 - ε by linarith)
  have e2 := Real.sq_sqrt (show 0 ≤ a ^ 2 + ε by positivity)
  have s1 := Real.sqrt_nonneg (a ^ 2 - ε)
  have s2 := Real.sqrt_nonneg (a ^ 2 + ε)
  rw [abs_lt]
  constructor <;> nlinarith

end Chapter05
end Spivak
