/-
# Spivak, *Calculus*, 4th edition, Chapter 15: the changed problems

The 4th-edition Chapter 15 text is word-for-word the 3rd-edition text, and the problem set
keeps the numbering 1–33 (see `docs/fourth/chapter15.md`).  Two items changed
mathematically:

* **Problem 29(c)** is completely rewritten.  Where the 3rd edition defined `tan` on all of
  `ℝ` by `tan(kπ + x') = α⁻¹(x')` and then `cos x = 1/√(1 + tan² x)`, the 4th edition stays
  inside `(-π/2, π/2)`, sets `tan x = α⁻¹(x)` and `sin x = tan x/√(1 + tan² x)`, and asks
  for (i) `lim_{x→(π/2)⁻} sin x = 1`, (ii) `lim_{x→(-π/2)⁺} sin x = -1`,
  (iii) `sin'(x) = sin x/tan x` for `x ≠ 0` and `sin'(0) = 1`, (iv) `sin'' = -sin`
  on `(-π/2, π/2)`.  Formalized here as `problem29_c_i` … `problem29_c_iv`.

* **Problem 32**, closing remark.  The 3rd edition says that a solution of
  `y'' + (x + 1)y = 0` "must have zeros on the positive horizontal axis which are within `π`
  of each other"; the 4th edition says it "must have at least one zero in any interval
  `(nπ, (n+1)π)`".  Formalized as `problem32_example_interval` (for `n : ℕ`; see the
  correction there).

Everything else in the chapter is identical to the 3rd edition and is already proved in
`SpivakCalculus/Chapter15Problems.lean`.
-/
import SpivakCalculus.Chapter15Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter15

open Set Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter15 Real

/-! ## Problem 29(c) (4th edition)

`α(x) = ∫₀ˣ (1 + t²)⁻¹ dt` is `Spivak.Chapter15.alpha`, and its inverse on `(-π/2, π/2)` is
`Spivak.Chapter15.alphaInv`, which is `tan` there (`Chapter15.alphaInv_eq`).  Parts (a) and
(b) are unchanged: `Chapter15.problem29_a`, `Chapter15.problem29_b`. -/

/-- Problem 29(c)'s `sin`: `sin x = tan x/√(1 + tan² x)`, where `tan = α⁻¹`. -/
noncomputable def sinA (x : ℝ) : ℝ := alphaInv x / √(1 + alphaInv x ^ 2)

/-- Problem 29(c)'s `sin'`: `sin x/tan x` away from `0`, and `1` at `0`. -/
noncomputable def sinA' (x : ℝ) : ℝ := if x = 0 then 1 else sinA x / alphaInv x

/-- On `(-π/2, π/2)` the function of Problem 29(c) is the sine. -/
theorem sinA_eq {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : sinA x = sin x := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo hx
  have hsq : √(1 + tan x ^ 2) = 1 / cos x := by
    rw [show (1 + tan x ^ 2) = (cos x ^ 2)⁻¹ by
      rw [← inv_one_add_tan_sq hc.ne', inv_inv], Real.sqrt_inv, Real.sqrt_sq hc.le, one_div]
  rw [sinA, alphaInv_eq hx, hsq, tan_eq_sin_div_cos]
  field_simp

/-- `sinA` agrees with `sin` on a whole neighbourhood of each point of `(-π/2, π/2)`; this is
what makes the derivative computations below local. -/
theorem sinA_eq_near {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    ∃ δ > 0, ∀ y, |y - x| < δ → sinA y = sin y := by
  refine ⟨min (x + π / 2) (π / 2 - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]),
    fun y hy => ?_⟩
  rw [abs_lt] at hy
  have h1 : min (x + π / 2) (π / 2 - x) ≤ x + π / 2 := min_le_left _ _
  have h2 : min (x + π / 2) (π / 2 - x) ≤ π / 2 - x := min_le_right _ _
  exact sinA_eq ⟨by linarith, by linarith⟩

/-- Problem 29(c)(i): `lim_{x→(π/2)⁻} sin x = 1`. -/
theorem problem29_c_i : ApproachesBelow sinA (π / 2) 1 := by
  intro ε hε
  refine ⟨min π ε, lt_min pi_pos hε, fun x hx0 hx => ?_⟩
  have h1 : min π ε ≤ π := min_le_left _ _
  have h2 : min π ε ≤ ε := min_le_right _ _
  have hmem : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  rw [sinA_eq hmem, show (1 : ℝ) = sin (π / 2) from sin_pi_div_two.symm]
  have hne : x ≠ π / 2 := by intro h; rw [h] at hx0; linarith
  have := abs_sin_sub_lt hne
  rw [abs_of_neg (show x - π / 2 < 0 by linarith)] at this
  linarith

/-- Problem 29(c)(ii): `lim_{x→(-π/2)⁺} sin x = -1`. -/
theorem problem29_c_ii : ApproachesAbove sinA (-(π / 2)) (-1) := by
  intro ε hε
  refine ⟨min π ε, lt_min pi_pos hε, fun x hx0 hx => ?_⟩
  have h1 : min π ε ≤ π := min_le_left _ _
  have h2 : min π ε ≤ ε := min_le_right _ _
  have hmem : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  rw [sinA_eq hmem, show (-1 : ℝ) = sin (-(π / 2)) by rw [sin_neg, sin_pi_div_two]]
  have hne : x ≠ -(π / 2) := by intro h; rw [h] at hx0; linarith
  have := abs_sin_sub_lt hne
  rw [abs_of_pos (show (0 : ℝ) < x - -(π / 2) by linarith)] at this
  linarith

/-- On `(-π/2, π/2)` the derivative prescribed by Problem 29(c)(iii) is the cosine. -/
theorem sinA'_eq {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : sinA' x = cos x := by
  by_cases h0 : x = 0
  · rw [sinA', if_pos h0, h0, cos_zero]
  · have hc : 0 < cos x := cos_pos_of_mem_Ioo hx
    have hs : sin x ≠ 0 := by
      rcases lt_trichotomy x 0 with h | h | h
      · exact (sin_neg_of_neg_of_neg_pi_lt h (by linarith [hx.1, pi_pos])).ne
      · exact absurd h h0
      · exact (sin_pos_of_pos_of_lt_pi h (by linarith [hx.2, pi_pos])).ne'
    rw [sinA', if_neg h0, sinA_eq hx, alphaInv_eq hx, tan_eq_sin_div_cos]
    field_simp

/-- Problem 29(c)(iii): `sin'(x) = sin x/tan x` for `x ≠ 0` in `(-π/2, π/2)`, and
`sin'(0) = 1`. -/
theorem problem29_c_iii {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAtPoint sinA x (sinA' x) := by
  obtain ⟨δ, hδ, heq⟩ := sinA_eq_near hx
  rw [sinA'_eq hx]
  exact Chapter09.problem21_b hδ (fun y hy => (heq y hy).symm) (Bridge.hasDeriv_sin x)

/-- Problem 29(c)(iv): `sin''(x) = -sin x` on `(-π/2, π/2)`. -/
theorem problem29_c_iv {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAtPoint sinA' x (-sinA x) := by
  have hcos : HasDerivAtPoint cos x (-sinA x) := by
    rw [sinA_eq hx]; exact Bridge.hasDeriv_cos x
  refine Chapter09.problem21_b (f := cos) (δ := min (x + π / 2) (π / 2 - x))
    (lt_min (by linarith [hx.1]) (by linarith [hx.2])) (fun y hy => ?_) hcos
  · rw [abs_lt] at hy
    have h1 : min (x + π / 2) (π / 2 - x) ≤ x + π / 2 := min_le_left _ _
    have h2 : min (x + π / 2) (π / 2 - x) ≤ π / 2 - x := min_le_right _ _
    exact (sinA'_eq ⟨by linarith, by linarith⟩).symm

/-! ## Problem 32, the closing remark (4th edition) -/

/-- The 4th edition's version of the example closing Problem 32: any solution of
`y'' + (x + 1)y = 0` has at least one zero in the interval `(nπ, (n+1)π)`.

**Correction to Spivak (4th ed.):** the interval must lie in the region where the comparison
with `y'' + y = 0` is available, i.e. `n ≥ 0` (the 3rd edition says "zeros on the *positive*
horizontal axis"); for `n < 0` the coefficient `x + 1` is eventually negative and the
conclusion fails. -/
theorem problem32_example_interval {y y₁ : ℝ → ℝ} (h : ∀ x, HasDerivAtPoint y x (y₁ x))
    (h' : ∀ x, HasDerivAtPoint y₁ x (-(x + 1) * y x)) (n : ℕ) :
    ∃ x ∈ Ioo ((n : ℝ) * π) (((n : ℝ) + 1) * π), y x = 0 := by
  obtain ⟨x, hx, hx0⟩ := Chapter15.problem32_example h h' (c := (n : ℝ) * π) (by positivity)
  exact ⟨x, ⟨hx.1, by have := hx.2; linarith [hx.2]⟩, hx0⟩

end Chapter15
end Fourth
end Spivak
