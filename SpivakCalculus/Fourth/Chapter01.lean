/-
# Spivak, *Calculus*, 4th edition, Chapter 1: Basic Properties of Numbers — changed material

The text of Chapter 1 and 23 of its 25 problems are unchanged from the 3rd
edition (see `SpivakCalculus/Chapter01.lean`, namespace `Spivak.Chapter01`, and
`docs/fourth/chapter01.md` for the concordance).  The only mathematical change is
in **Problem 19** (the Schwarz inequality):

* 19(a) now says that equality holds if `x₁ = λy₁`, `x₂ = λy₂` for some `λ ≥ 0`
  (the 3rd edition omitted `λ ≥ 0`, which made the claim false) —
  `problem19_a`, `problem19_a_zero`, `problem19_a_strict`;
* 19(d) now says that equality holds *only* when `y₁ = y₂ = 0` or `x = λy` with
  `λ ≥ 0` — `problem19_d`, and the full characterisation `problem19_d_iff`.

(Problem 16 now refers to Problem 11-63 instead of 11-57; this is only a
cross-reference.)
-/
import SpivakCalculus.Chapter01

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter01

/-- Problem 19(a) (4th ed.): if `x₁ = λy₁` and `x₂ = λy₂` for some `λ ≥ 0`, then
equality holds in the Schwarz inequality. -/
theorem problem19_a {lam y₁ y₂ : ℝ} (hlam : 0 ≤ lam) :
    (lam * y₁) * y₁ + (lam * y₂) * y₂ =
      Real.sqrt ((lam * y₁) ^ 2 + (lam * y₂) ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) :=
  Spivak.Chapter01.problem19_a_eq hlam

/-- Problem 19(a), second claim: equality also holds if `y₁ = y₂ = 0`. -/
theorem problem19_a_zero (x₁ x₂ : ℝ) :
    x₁ * 0 + x₂ * 0 = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (0 ^ 2 + 0 ^ 2) :=
  Spivak.Chapter01.problem19_a_zero x₁ x₂

/-- Problem 19(a), the remaining case: if `y₁, y₂` are not both `0` and there is
no `λ` with `x = λy`, the inequality is strict (this completes the proof of the
Schwarz inequality, `Spivak.Chapter01.problem19`). -/
theorem problem19_a_strict {x₁ x₂ y₁ y₂ : ℝ} (hy : ¬ (y₁ = 0 ∧ y₂ = 0))
    (hx : ¬ ∃ lam : ℝ, x₁ = lam * y₁ ∧ x₂ = lam * y₂) :
    x₁ * y₁ + x₂ * y₂ < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) :=
  Spivak.Chapter01.problem19_a_strict hy hx

/-- Problem 19(d) (4th ed.): equality holds in the Schwarz inequality only when
`y₁ = y₂ = 0` or there is a number `λ ≥ 0` with `x₁ = λy₁` and `x₂ = λy₂`. -/
theorem problem19_d {x₁ x₂ y₁ y₂ : ℝ}
    (h : x₁ * y₁ + x₂ * y₂ = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2)) :
    (y₁ = 0 ∧ y₂ = 0) ∨ ∃ lam : ℝ, 0 ≤ lam ∧ x₁ = lam * y₁ ∧ x₂ = lam * y₂ := by
  rcases Spivak.Chapter01.problem19_d' h with hy | ⟨lam, h1, h2⟩
  · exact Or.inl hy
  · by_cases hy : y₁ = 0 ∧ y₂ = 0
    · exact Or.inl hy
    · right
      refine ⟨lam, ?_, h1, h2⟩
      have hY : 0 < y₁ ^ 2 + y₂ ^ 2 := by
        by_contra hc
        exact hy ⟨by nlinarith [sq_nonneg y₁, sq_nonneg y₂],
          by nlinarith [sq_nonneg y₁, sq_nonneg y₂]⟩
      subst h1 h2
      have hs : Real.sqrt ((lam * y₁) ^ 2 + (lam * y₂) ^ 2) =
          |lam| * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
        rw [show (lam * y₁) ^ 2 + (lam * y₂) ^ 2 = lam ^ 2 * (y₁ ^ 2 + y₂ ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs]
      have hss : Real.sqrt (y₁ ^ 2 + y₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) =
          y₁ ^ 2 + y₂ ^ 2 := Real.mul_self_sqrt hY.le
      rw [hs] at h
      have : lam * (y₁ ^ 2 + y₂ ^ 2) = |lam| * (y₁ ^ 2 + y₂ ^ 2) := by
        linear_combination h + |lam| * hss
      have hl : lam = |lam| := mul_right_cancel₀ hY.ne' this
      rw [hl]; exact abs_nonneg _

/-- Problems 19(a) and 19(d) together: equality holds in the Schwarz inequality
exactly when `y₁ = y₂ = 0` or `x = λy` for some `λ ≥ 0`. -/
theorem problem19_d_iff (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) ↔
      (y₁ = 0 ∧ y₂ = 0) ∨ ∃ lam : ℝ, 0 ≤ lam ∧ x₁ = lam * y₁ ∧ x₂ = lam * y₂ := by
  refine ⟨problem19_d, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨lam, hlam, rfl, rfl⟩)
  · exact problem19_a_zero x₁ x₂
  · exact problem19_a hlam

/-- The `λ ≥ 0` in 19(d) cannot be dropped from the converse: `x = −y`, `y = (1, 0)`
is a multiple of `y` but gives strict inequality `−1 < 1`. -/
theorem problem19_d_neg_example :
    (-1 : ℝ) * 1 + 0 * 0 < Real.sqrt ((-1) ^ 2 + 0 ^ 2) * Real.sqrt (1 ^ 2 + 0 ^ 2) := by
  norm_num

end Chapter01
end Fourth
end Spivak
