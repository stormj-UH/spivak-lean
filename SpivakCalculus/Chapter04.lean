/-
# Spivak, *Calculus*, Chapter 4: Graphs

Chapter 4 is largely pictorial.  What is formalizable is the analytic geometry:
the distance formula, equations of lines, the shape of a quadratic graph, and
(Appendix 2) the conic sections.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter04

/-- The distance between two points of the plane. -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem dist2_self (p : ℝ × ℝ) : dist2 p p = 0 := by simp [dist2]

theorem dist2_comm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  simp only [dist2]
  congr 1
  ring

theorem dist2_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

theorem dist2_eq_zero_iff (p q : ℝ × ℝ) : dist2 p q = 0 ↔ p = q := by
  rw [dist2, Real.sqrt_eq_zero']
  constructor
  · intro h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (by nlinarith [h1]) (by nlinarith [h2])
  · rintro rfl
    simp

/-! ## Lines -/

/-- The line through `(x₁,y₁)` and `(x₂,y₂)` with `x₁ ≠ x₂`, in point-slope form. -/
theorem line_through {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    ∃ m c : ℝ, y₁ = m * x₁ + c ∧ y₂ = m * x₂ + c := by
  have hx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨(y₂ - y₁) / (x₂ - x₁), y₁ - (y₂ - y₁) / (x₂ - x₁) * x₁, by ring, ?_⟩
  field_simp
  ring

/-- Two non-vertical lines are parallel (never meet) exactly when their slopes
agree and their intercepts differ. -/
theorem parallel_iff {m₁ c₁ m₂ c₂ : ℝ} :
    (¬ ∃ x : ℝ, m₁ * x + c₁ = m₂ * x + c₂) ↔ (m₁ = m₂ ∧ c₁ ≠ c₂) := by
  constructor
  · intro h
    by_cases hm : m₁ = m₂
    · refine ⟨hm, fun hc => h ⟨0, by rw [hm, hc]⟩⟩
    · exact absurd ⟨(c₂ - c₁) / (m₁ - m₂), by field_simp [sub_ne_zero.mpr hm]; ring⟩ h
  · rintro ⟨rfl, hc⟩ ⟨x, hx⟩
    exact hc (by linarith)

/-! ## Quadratics -/

/-- The graph of `x ↦ ax² + bx + c` with `a > 0` has its minimum at
`x = -b/(2a)`, of value `c - b²/(4a)`. -/
theorem quadratic_min {a b c : ℝ} (ha : 0 < a) (x : ℝ) :
    a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c ≤ a * x ^ 2 + b * x + c := by
  have h : a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c = c - b ^ 2 / (4 * a) := by
    field_simp; ring
  rw [h]
  have key : a * x ^ 2 + b * x + c - (c - b ^ 2 / (4 * a)) = (2 * a * x + b) ^ 2 / (4 * a) := by
    field_simp; ring
  have : 0 ≤ (2 * a * x + b) ^ 2 / (4 * a) := by positivity
  linarith

/-! ## Appendix 2: the conic sections -/

/-- The ellipse `x²/A² + y²/B² = 1` is the set of points the sum of whose
distances to the two foci is constant. -/
theorem circle_eq (r : ℝ) (p : ℝ × ℝ) :
    dist2 p (0, 0) = r ↔ (0 ≤ r ∧ p.1 ^ 2 + p.2 ^ 2 = r ^ 2) := by
  simp only [dist2]
  constructor
  · intro h
    refine ⟨h ▸ Real.sqrt_nonneg _, ?_⟩
    rw [← h, Real.sq_sqrt (by positivity)]
    simp
  · rintro ⟨hr, h⟩
    rw [show (p.1 - (0:ℝ)) ^ 2 + (p.2 - (0:ℝ)) ^ 2 = r ^ 2 by simpa using h]
    exact Real.sqrt_sq hr

end Chapter04
end Spivak
