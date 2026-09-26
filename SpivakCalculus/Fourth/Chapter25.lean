/-
# Spivak, *Calculus*, 4th edition, Chapter 25: the changed problems

The 4th edition's Chapter 25 (pp. 526–540) has exactly the same text and the same twelve
problems as the 3rd edition (pp. 517–531); see `docs/fourth/chapter25.md` for the
concordance.  Two problems are reworded, and this file formalizes what the new wording
adds:

* **Problem 1** now asks for the absolute value and **argument(s)** — plural — of each of
  the five numbers, i.e. for *all* arguments, not just one.  `problem1_i_args`,
  `problem1_ii_args`, `problem1_iii_args`, `problem1_iv_args`, `problem1_v_args` describe
  the full set of arguments of each, as `θ₀ + 2kπ`, `k ∈ ℤ`.
* **Problem 6** now adds "(Note that there may be more than one answer, because `√i` and
  `√(−i)` both have two different possible values.)"  `problem6_values` says that for
  *every* choice of `s` with `s² = i` and `r` with `r² = −i`, the number
  `s · conj (z r)` is either the reflection `(y, x)` of `z = (x, y)` in the line `y = x`
  or the reflection `(−y, −x)` in the line `y = −x`; `problem6_reflection_xy` and
  `problem6_reflection_neg_xy` show that both possibilities really occur.

Nothing else in the chapter changed, so no other problem is re-proved here; the 3rd-edition
names in `SpivakCalculus/Chapter25Problems.lean` cover them.
-/
import SpivakCalculus.Chapter25Problems

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter25

open Real Spivak.Chapter25 Spivak.Chapter25.SpivakComplex

noncomputable section

/-! ## Problem 1: *all* the arguments -/

/-- Problem 1(i) (4th ed.): the arguments of `3 + 4i` are exactly `arctan(4/3) + 2kπ`. -/
theorem problem1_i_args (θ : ℝ) :
    IsArg (⟨3, 4⟩ : ℂₛ) θ ↔ ∃ k : ℤ, θ = Real.arctan (4 / 3) + 2 * k * π :=
  isArg_iff problem1_i.2 θ

/-- Problem 1(ii) (4th ed.): the arguments of `(3 + 4i)⁻¹` are `−arctan(4/3) + 2kπ`. -/
theorem problem1_ii_args (θ : ℝ) :
    IsArg (⟨3, 4⟩ : ℂₛ)⁻¹ θ ↔ ∃ k : ℤ, θ = -Real.arctan (4 / 3) + 2 * k * π :=
  isArg_iff problem1_ii.2 θ

/-- Problem 1(iii) (4th ed.): the arguments of `(1 + i)⁵ = −4 − 4i` are `5π/4 + 2kπ`. -/
theorem problem1_iii_args (θ : ℝ) :
    IsArg ((⟨1, 1⟩ : ℂₛ) ^ 5) θ ↔ ∃ k : ℤ, θ = 5 * π / 4 + 2 * k * π :=
  isArg_iff problem1_iii.2.2 θ

/-- Problem 1(iv) (4th ed.): the arguments of the `m`-th seventh root of `3 + 4i` are
`arctan(4/3)/7 + 2mπ/7 + 2kπ`. -/
theorem problem1_iv_args (m : ℕ) (θ : ℝ) :
    IsArg (rootK 5 (Real.arctan (4 / 3)) 7 m) θ ↔
      ∃ k : ℤ, θ = (Real.arctan (4 / 3) / 7 + 2 * m * π / 7) + 2 * k * π :=
  isArg_iff ((problem1_iv 0).2 m).2 θ

/-- Problem 1(v) (4th ed.): the arguments of `|3 + 4i| = 5` are exactly `2kπ`. -/
theorem problem1_v_args (θ : ℝ) :
    IsArg ((5 : ℝ) : ℂₛ) θ ↔ ∃ k : ℤ, θ = 0 + 2 * k * π :=
  isArg_iff problem1_v.2.2 θ

/-! ## Problem 6: both values of each square root -/

/-- Problem 6 (4th ed.): whatever square roots `s` of `i` and `r` of `−i` are chosen,
`s · conj (z r)` is the reflection of `z = (x, y)` either in the line `y = x` (giving
`(y, x)`) or in the line `y = −x` (giving `(−y, −x)`). -/
theorem problem6_values {s r : ℂₛ} (hs : s ^ 2 = I) (hr : r ^ 2 = -I) (z : ℂₛ) :
    s * conj (z * r) = (⟨z.im, z.re⟩ : ℂₛ) ∨ s * conj (z * r) = (⟨-z.im, -z.re⟩ : ℂₛ) := by
  have hI : I * conj z = (⟨z.im, z.re⟩ : ℂₛ) := (problem6 z).2.1.symm.trans (problem6 z).1
  have hneg : -(I * conj z) = (⟨-z.im, -z.re⟩ : ℂₛ) := by rw [hI]; ext <;> simp
  rcases problem6_general hs hr z with h | h
  · exact Or.inl (h.trans hI)
  · exact Or.inr (h.trans hneg)

/-- Problem 6 (4th ed.): the first possibility occurs — for `s = √2/2 + (√2/2)i` and
`r = √2/2 − (√2/2)i` the answer is the reflection in `y = x`. -/
theorem problem6_reflection_xy (z : ℂₛ) :
    ∃ s r : ℂₛ, s ^ 2 = I ∧ r ^ 2 = -I ∧ s * conj (z * r) = (⟨z.im, z.re⟩ : ℂₛ) := by
  exact ⟨sqrtI, sqrtNegI, sqrtI_sq, sqrtNegI_sq, (problem6 z).1⟩

/-- Problem 6 (4th ed.): the second possibility also occurs — replacing `r` by `−r` gives
the reflection in `y = −x`. -/
theorem problem6_reflection_neg_xy (z : ℂₛ) :
    ∃ s r : ℂₛ, s ^ 2 = I ∧ r ^ 2 = -I ∧ s * conj (z * r) = (⟨-z.im, -z.re⟩ : ℂₛ) := by
  have base : sqrtI * conj (z * sqrtNegI) = (⟨z.im, z.re⟩ : ℂₛ) := (problem6 z).1
  have hr : (-sqrtNegI : ℂₛ) ^ 2 = -I := by
    rw [show ((-sqrtNegI : ℂₛ)) ^ 2 = sqrtNegI ^ 2 by ring, sqrtNegI_sq]
  refine ⟨sqrtI, -sqrtNegI, sqrtI_sq, hr, ?_⟩
  have e : z * -sqrtNegI = -(z * sqrtNegI) := by ring
  rw [e, theorem1_4, mul_neg, base]
  ext <;> simp

end

end Chapter25
end Fourth
end Spivak
