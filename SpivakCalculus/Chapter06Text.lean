/-
# Spivak, *Calculus*, Chapter 6: the worked examples of the text

The unnumbered examples and claims of the running text of Chapter 6
(3rd ed., pp. 113–117) that were not already formalized in `Chapter06.lean`
(`const_continuous`, `id_continuous`, `pow_continuous` — the functions
`f(x) = c`, `g(x) = x`, `h(x) = x²` of p. 114 — Theorems 1, 2, 3) or in
`Chapter06Problems.lean` (`problem3_b`: `x` on the rationals and `0` on the
irrationals, continuous at `0` and nowhere else; `problem16_a`: `sin 1/x` has no
limit at `0` while `x sin 1/x` does):

* p. 113–114: `G(x) = x sin 1/x` (`x ≠ 0`), `G(0) = a`, is continuous at `0`
  exactly for `a = 0`; `F(x) = sin 1/x` (`x ≠ 0`), `F(0) = a`, is continuous at
  `0` for no `a`;
* p. 114: Thomae's function is continuous exactly at the irrational points;
* p. 115: a rational function `(bₙxⁿ + ⋯ + b₀)/(cₘxᵐ + ⋯ + c₀)` is continuous at
  every point of its domain, and so is
  `(sin²x + x² + x⁴ sin x)/(sin²⁷x + 4x² sin²x)`;
* p. 115–116: `sin(x²)` is continuous — the example motivating Theorem 2 — and
  so is `sin(x² + sin(x + sin²(x³)))`;
* p. 116: `x sin 1/x` (with the value `0` at `0`) is continuous at every `a`,
  including `a ≠ 0`.
-/
import SpivakCalculus.Chapter06ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter06

open Chapter05 Set

/-! ## `x sin 1/x` and `sin 1/x` extended to `0` (pp. 113–114) -/

/-- p. 113: the extension `G(x) = x sin 1/x` for `x ≠ 0`, `G(0) = a`, is
continuous at `0` exactly when `a = 0`. -/
theorem G_continuous_iff (a : ℝ) :
    ContinuousAtPoint (fun x => if x = 0 then a else x * Real.sin (1 / x)) 0 ↔ a = 0 := by
  have hlim : ApproachesLimit (fun x => if x = 0 then a else x * Real.sin (1 / x)) 0 0 := by
    refine (Chapter05.problem11 (δ₀ := 1) one_pos (g := fun x => if x = 0 then a else
      x * Real.sin (1 / x)) (f := fun x => x * Real.sin (1 / x)) (fun x hx _ => ?_)
      Chapter05.x_mul_sin_inv_approaches)
    have : x ≠ 0 := by
      intro h; rw [h] at hx; simp at hx
    simp [this]
  constructor
  · intro hc
    have := (continuousAtPoint_iff _ _).mp hc
    have := Chapter05.theorem1 this hlim
    simpa using this
  · rintro rfl
    refine (continuousAtPoint_iff _ _).mpr ?_
    simpa using hlim

/-- p. 114: the extension `F(x) = sin 1/x` for `x ≠ 0`, `F(0) = a`, is continuous
at `0` for no value of `a`, because `sin 1/x` has no limit at `0`. -/
theorem F_not_continuous (a : ℝ) :
    ¬ ContinuousAtPoint (fun x => if x = 0 then a else Real.sin (1 / x)) 0 := by
  intro hc
  have h := (continuousAtPoint_iff _ _).mp hc
  refine Chapter05.sin_inv_no_limit ⟨(if (0:ℝ) = 0 then a else Real.sin (1 / 0)), ?_⟩
  refine Chapter05.problem11 (δ₀ := 1) one_pos
    (f := fun x => if x = 0 then a else Real.sin (1 / x)) (fun x hx _ => ?_) h
  have : x ≠ 0 := by intro h'; rw [h'] at hx; simp at hx
  simp [this]

/-! ## Thomae's function (p. 114) -/

/-- Thomae's function takes the value `0` exactly at the irrational points. -/
theorem thomae_eq_zero_iff (a : ℝ) : thomae a = 0 ↔ Irrational a := by
  constructor
  · intro h
    by_contra hir
    rw [Irrational, not_not] at hir
    obtain ⟨q, hq⟩ := hir
    rw [← hq, thomae_rat] at h
    have : (0:ℝ) < 1 / q.den := by
      have : 0 < q.den := q.pos
      positivity
    linarith
  · exact thomae_irrat

/-- p. 114: Thomae's function is continuous at `a` exactly when `a` is
irrational (its limit is `0` everywhere, by Problem 16(c)). -/
theorem thomae_continuous_iff (a : ℝ) : ContinuousAtPoint thomae a ↔ Irrational a := by
  rw [continuousAtPoint_iff, ← thomae_eq_zero_iff]
  constructor
  · intro h; exact Chapter05.theorem1 h (problem16_c a)
  · intro h; rw [h]; exact problem16_c a

/-! ## Rational functions and other quotients (p. 115) -/

/-- p. 115: a rational function `(bₙxⁿ + ⋯ + b₀)/(cₘxᵐ + ⋯ + c₀)` is continuous at
every point of its domain, i.e. wherever the denominator does not vanish. -/
theorem rational_continuous (b c : ℕ → ℝ) (n m : ℕ) {a : ℝ}
    (h : ∑ k ∈ Finset.range m, c k * a ^ k ≠ 0) :
    ContinuousAtPoint
      (fun x => (∑ k ∈ Finset.range n, b k * x ^ k) / ∑ k ∈ Finset.range m, c k * x ^ k) a :=
  Bridge.of_continuousAt (ContinuousAt.div (by fun_prop) (by fun_prop) h)

/-- p. 115: `(sin²x + x² + x⁴ sin x)/(sin²⁷x + 4x² sin²x)` is continuous at every
point of its domain. -/
theorem sin_quotient_continuous {a : ℝ}
    (h : Real.sin a ^ 27 + 4 * a ^ 2 * Real.sin a ^ 2 ≠ 0) :
    ContinuousAtPoint (fun x => (Real.sin x ^ 2 + x ^ 2 + x ^ 4 * Real.sin x) /
      (Real.sin x ^ 27 + 4 * x ^ 2 * Real.sin x ^ 2)) a :=
  Bridge.of_continuousAt (ContinuousAt.div (by fun_prop) (by fun_prop) h)

/-! ## Composition (pp. 115–116) -/

/-- The sine function is continuous everywhere (assumed in this chapter, proved
in Chapter 15). -/
theorem sin_continuous (a : ℝ) : ContinuousAtPoint Real.sin a :=
  Bridge.of_continuousAt Real.continuous_sin.continuousAt

/-- p. 115–116: `sin(x²)` is continuous at every point — the example for which
Theorem 2 (composition) is needed. -/
theorem sin_sq_continuous (a : ℝ) : ContinuousAtPoint (fun x => Real.sin (x ^ 2)) a := by
  have h := theorem2 (g := fun x => x ^ 2) (f := Real.sin) (pow_continuous a 2) (sin_continuous _)
  simpa [Function.comp_def] using h

/-- p. 116: `sin(x² + sin(x + sin²(x³)))` is continuous at every point. -/
theorem sin_nested_continuous (a : ℝ) :
    ContinuousAtPoint (fun x => Real.sin (x ^ 2 + Real.sin (x + Real.sin (x ^ 3) ^ 2))) a :=
  Bridge.of_continuousAt (by fun_prop)

/-! ## `x sin 1/x` away from `0` (p. 116) -/

/-- p. 116: the function `f(x) = x sin 1/x` (`x ≠ 0`), `f(0) = 0`, is continuous at
`a` for every `a`, including `a ≠ 0` (there it agrees near `a` with the
continuous function `x sin 1/x`). -/
theorem x_sin_inv_continuous (a : ℝ) :
    ContinuousAtPoint (fun x => if x = 0 then 0 else x * Real.sin (1 / x)) a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact (G_continuous_iff 0).mpr rfl
  · refine cont_of_loc (δ := |a|) (abs_pos.mpr ha)
      (Bridge.of_continuousAt (f := fun x => x * Real.sin (1 / x)) (by fun_prop (disch := exact ha)))
      (fun x hx => ?_)
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zero_sub, abs_neg] at hx
      exact absurd hx (lt_irrefl _)
    simp [hx0]

end Chapter06
end Spivak
