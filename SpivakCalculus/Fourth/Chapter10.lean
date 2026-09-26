/-
# Spivak, *Calculus*, 4th edition, Chapter 10: the new problems

The 4th edition inserts two problems into the Chapter 10 problem set (so that 3rd-edition
Problems 17–33 become 19–35; see `docs/fourth/chapter10.md`):

* **Problem 17**: functions `f`, `g` with `g` taking on all values, `f ∘ g` and `g`
  differentiable, but `f` not differentiable (`problem17`);
* **Problem 18**: (a) `(f²)' = 2ff'`, (b) `((f')²)' = 2f'f''`, (c) if `f > 0` and
  `(f')² = f + 1/f³`, then `f'' = 1/2 − 3/(2f⁴)` (`problem18_a`, `problem18_b`,
  `problem18_c`).  The "bit of care … at one point" is dividing by `f'`: here
  `(f')² = f + 1/f³ > 0`, so `f'` never vanishes.

Everything is stated with Spivak's `HasDerivAtPoint` / `DifferentiableAtPoint`;
concrete derivatives are computed through `Bridge`.
-/
import SpivakCalculus.Chapter10Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter10

open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Real

/-! ## Problem 17 -/

/-- The "signed square root" `f(y) = sign(y) √|y|`, which undoes `g(x) = x|x|`. -/
noncomputable def sgnSqrt (y : ℝ) : ℝ := if 0 ≤ y then √y else -√(-y)

/-- `g(x) = x|x|` is differentiable everywhere, with `g'(x) = 2|x|`. -/
theorem hasDeriv_mul_abs (x : ℝ) : HasDerivAtPoint (fun t => t * |t|) x (2 * |x|) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · -- near a negative point, `t|t| = -t²`
    have hsq : HasDerivAtPoint (fun t => -1 * t ^ 2) x (2 * |x|) := by
      apply Bridge.of_hasDerivAt
      have h := (hasDerivAt_pow 2 x).const_mul (-1)
      refine h.congr_deriv ?_
      rw [show (2:ℕ) - 1 = 1 from rfl, pow_one, abs_of_neg hx]; push_cast; ring
    refine Spivak.Chapter09.problem21_b (δ := -x) (by linarith) (fun t ht => ?_) hsq
    have : t < 0 := by
      have := (abs_lt.mp ht).2; linarith
    show -1 * t ^ 2 = t * |t|
    rw [abs_of_neg this]; ring
  · subst hx
    have := Spivak.Chapter09.problem15_a (f := fun t => t * |t|) (fun t => by
      rw [abs_mul, abs_abs, ← sq, sq_abs])
    simpa using this
  · have hsq : HasDerivAtPoint (fun t => t ^ 2) x (2 * |x|) := by
      rw [abs_of_pos hx]; exact hasDeriv_sq x
    refine Spivak.Chapter09.problem21_b (δ := x) hx (fun t ht => ?_) hsq
    have : 0 < t := by
      have := (abs_lt.mp ht).1; linarith
    show t ^ 2 = t * |t|
    rw [abs_of_pos this]; ring

theorem sgnSqrt_mul_abs (x : ℝ) : sgnSqrt (x * |x|) = x := by
  unfold sgnSqrt
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), ← sq, Real.sqrt_sq hx]
  · rw [abs_of_neg hx, if_neg (by nlinarith), show -(x * -x) = x ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_neg hx]; ring

theorem abs_sgnSqrt (y : ℝ) : |sgnSqrt y| = |y| ^ (1 / 2 : ℝ) := by
  unfold sgnSqrt
  rw [← Real.sqrt_eq_rpow]
  split_ifs with h
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h]
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (not_le.mp h)]

/-- **Problem 17** (new in the 4th edition): there are functions `f` and `g` such that `g`
takes on all values, `f ∘ g` and `g` are differentiable, but `f` is not differentiable.
Take `g(x) = x|x|` and `f(y) = sign(y)√|y|`: then `f ∘ g` is the identity, while `f` is
not differentiable at `0` (Problem 9-17 with `β = 1/2`). -/
theorem problem17 : ∃ f g : ℝ → ℝ, Function.Surjective g ∧ (∀ x, DifferentiableAtPoint g x) ∧
    (∀ x, DifferentiableAtPoint (f ∘ g) x) ∧ ¬ DifferentiableAtPoint f 0 := by
  refine ⟨sgnSqrt, fun t => t * |t|, ?_, fun x => ⟨_, hasDeriv_mul_abs x⟩, ?_, ?_⟩
  · intro y
    rcases le_or_gt 0 y with hy | hy
    · refine ⟨√y, ?_⟩
      simp only
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hy]
    · refine ⟨-√(-y), ?_⟩
      simp only
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
        Real.mul_self_sqrt (by linarith), neg_neg]
  · intro x
    have hid : (sgnSqrt ∘ fun t => t * |t|) = fun t => 1 * t + 0 := by
      funext t; simp [sgnSqrt_mul_abs]
    rw [hid]; exact ⟨1, hasDeriv_linear 1 0 x⟩
  · refine Spivak.Chapter09.problem17 (β := 1 / 2) (by norm_num) (by norm_num) (fun x => ?_) ?_
    · rw [abs_sgnSqrt]
    · simp [sgnSqrt]

/-! ## Problem 18 -/

/-- **Problem 18(a)**: if `g = f²`, then `g' = 2 f f'`. -/
theorem problem18_a {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAtPoint f x d) :
    HasDerivAtPoint (fun t => f t ^ 2) x (2 * f x * d) := by
  have h := (Bridge.to_hasDerivAt hf).pow 2
  have e : (f ^ 2) = fun t => f t ^ 2 := by funext t; simp
  rw [e] at h
  refine Bridge.of_hasDerivAt (h.congr_deriv ?_)
  rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring

/-- **Problem 18(b)**: if `g = (f')²`, then `g' = 2 f' f''`. -/
theorem problem18_b {f' : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAtPoint f' x d) :
    HasDerivAtPoint (fun t => f' t ^ 2) x (2 * f' x * d) :=
  problem18_a hf

/-- **Problem 18(c)**: if `f > 0` is twice differentiable and `(f')² = f + 1/f³`, then
`f'' = 1/2 − 3/(2f⁴)`.  Differentiating gives `2f'f'' = f' − 3f'/f⁴`; the point needing
care is the division by `f'`, which is legitimate because `(f')² = f + 1/f³ > 0`. -/
theorem problem18_c {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hpos : ∀ x, 0 < f x)
    (heq : ∀ x, f' x ^ 2 = f x + 1 / f x ^ 3) (x : ℝ) :
    f'' x = 1 / 2 - 3 / (2 * f x ^ 4) := by
  have hfx := hpos x
  -- derivative of the left side
  have hL : HasDerivAt (fun t => f' t ^ 2) (2 * f' x * f'' x) x :=
    Bridge.to_hasDerivAt (problem18_b (hf' x))
  -- derivative of the right side
  have hF := Bridge.to_hasDerivAt (hf x)
  have hR : HasDerivAt (fun t => f t + 1 / f t ^ 3) (f' x - 3 * f' x / f x ^ 4) x := by
    have h3 := (hF.pow 3).inv (by simp only [Pi.pow_apply]; exact (pow_pos hfx 3).ne')
    have hR0 := hF.add h3
    have e1 : (f + (f ^ 3)⁻¹) = fun t => f t + 1 / f t ^ 3 := by
      funext t; simp [one_div]
    rw [e1] at hR0
    refine hR0.congr_deriv ?_
    simp only [Pi.pow_apply]
    rw [show (3:ℕ) - 1 = 2 from rfl]
    have h0 : f x ≠ 0 := hfx.ne'
    field_simp
    push_cast
    ring
  have hfun : (fun t => f' t ^ 2) = fun t => f t + 1 / f t ^ 3 := funext heq
  rw [hfun] at hL
  have hu := hL.unique hR
  have hne : f' x ≠ 0 := by
    intro h0
    have := heq x
    rw [h0] at this
    have : 0 < f x + 1 / f x ^ 3 := by positivity
    linarith
  have h4 : f x ^ 4 ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hne)
  rw [hu]; field_simp; ring

end Chapter10
end Fourth
end Spivak
