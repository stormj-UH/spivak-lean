/-
# Spivak, *Calculus*, Chapter 10: Problems

Everything is stated with Spivak's `HasDerivAtPoint` and proved with the rules of
Chapter 10 (sum, product, quotient, chain).  `sin` and `cos` enter only through
their derivatives (`Bridge.hasDeriv_sin`, `Bridge.hasDeriv_cos`), as in the text.
The pure drill of Problem 2 and the notation of Problem 33 are omitted.
-/
import SpivakCalculus.Chapter09Problems
import SpivakCalculus.Chapter07Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter10

open Chapter05 Chapter06 Chapter09 Real

/-! ## Chain-rule shorthands -/

theorem sin_comp {g : ℝ → ℝ} {a dg : ℝ} (hg : HasDerivAtPoint g a dg) :
    HasDerivAtPoint (fun x => sin (g x)) a (cos (g a) * dg) :=
  theorem9 hg (Bridge.hasDeriv_sin (g a))

theorem cos_comp {g : ℝ → ℝ} {a dg : ℝ} (hg : HasDerivAtPoint g a dg) :
    HasDerivAtPoint (fun x => cos (g x)) a (-sin (g a) * dg) :=
  theorem9 hg (Bridge.hasDeriv_cos (g a))

theorem pow_comp {g : ℝ → ℝ} {a dg : ℝ} (n : ℕ) (hg : HasDerivAtPoint g a dg) :
    HasDerivAtPoint (fun x => g x ^ n) a (n * g a ^ (n - 1) * dg) :=
  theorem9 hg (theorem6 (g a) n)

theorem hasDeriv_id (a : ℝ) : HasDerivAtPoint (fun x => x) a 1 := theorem2 a

theorem hasDeriv_sin' (a : ℝ) : HasDerivAtPoint (fun x => sin x) a (cos a) :=
  Bridge.hasDeriv_sin a

theorem hasDeriv_cos' (a : ℝ) : HasDerivAtPoint (fun x => cos x) a (-sin a) :=
  Bridge.hasDeriv_cos a

/-! ## Problem 1 -/

theorem problem1_i (x : ℝ) :
    HasDerivAtPoint (fun x => sin (x + x ^ 2)) x (cos (x + x ^ 2) * (1 + 2 * x)) :=
  sin_comp (theorem3 (hasDeriv_id x) (hasDeriv_sq x))

theorem problem1_ii (x : ℝ) :
    HasDerivAtPoint (fun x => sin x + sin (x ^ 2)) x (cos x + cos (x ^ 2) * (2 * x)) :=
  theorem3 (hasDeriv_sin' x) (sin_comp (hasDeriv_sq x))

theorem problem1_iii (x : ℝ) :
    HasDerivAtPoint (fun x => sin (cos x)) x (cos (cos x) * -sin x) :=
  sin_comp (hasDeriv_cos' x)

theorem problem1_iv (x : ℝ) :
    HasDerivAtPoint (fun x => sin (sin x)) x (cos (sin x) * cos x) :=
  sin_comp (hasDeriv_sin' x)

theorem problem1_v {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => sin (cos x / x)) x
      (cos (cos x / x) * ((-x * sin x - cos x) / x ^ 2)) := by
  have h := sin_comp (theorem8 (hasDeriv_cos' x) (hasDeriv_id x) hx)
  convert h using 2; ring

theorem problem1_vi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => sin (cos x) / x) x
      ((-x * cos (cos x) * sin x - sin (cos x)) / x ^ 2) := by
  have h := theorem8 (problem1_iii x) (hasDeriv_id x) hx
  convert h using 1; ring

theorem problem1_vii (x : ℝ) :
    HasDerivAtPoint (fun x => sin (x + sin x)) x (cos (x + sin x) * (1 + cos x)) :=
  sin_comp (theorem3 (hasDeriv_id x) (hasDeriv_sin' x))

theorem problem1_viii (x : ℝ) :
    HasDerivAtPoint (fun x => sin (cos (sin x))) x
      (cos (cos (sin x)) * (-sin (sin x) * cos x)) :=
  sin_comp (cos_comp (hasDeriv_sin' x))

/-! ## Problem 3: `tan`, `cot`, `sec`, `csc` -/

theorem problem3_tan {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAtPoint (fun x => sin x / cos x) x (1 / cos x ^ 2) := by
  have h := theorem8 (hasDeriv_sin' x) (hasDeriv_cos' x) hx
  convert h using 1
  rw [← sin_sq_add_cos_sq x]; ring

theorem problem3_cot {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAtPoint (fun x => cos x / sin x) x (-1 / sin x ^ 2) := by
  have h := theorem8 (hasDeriv_cos' x) (hasDeriv_sin' x) hx
  convert h using 1
  rw [← sin_sq_add_cos_sq x]; ring

theorem problem3_sec {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAtPoint (fun x => 1 / cos x) x (sin x / cos x ^ 2) := by
  have h := theorem7 (hasDeriv_cos' x) hx
  convert h using 1; ring

theorem problem3_csc {x : ℝ} (hx : sin x ≠ 0) :
    HasDerivAtPoint (fun x => 1 / sin x) x (-cos x / sin x ^ 2) :=
  theorem7 (hasDeriv_sin' x) hx

/-! ## Problems 4 and 5: `f'(f(x))` and `f(f'(x))` -/

theorem problem4_i {x : ℝ} (hx1 : 1 + x ≠ 0) (hx2 : 2 + x ≠ 0) :
    HasDerivAtPoint (fun y => 1 / (1 + y)) (1 / (1 + x)) (-(1 + x) ^ 2 / (2 + x) ^ 2) := by
  have hne : 1 + 1 / (1 + x) ≠ 0 := by
    rw [show 1 + 1 / (1 + x) = (2 + x) / (1 + x) by field_simp; ring]
    exact div_ne_zero hx2 hx1
  have h := theorem7 (theorem3 (theorem1 1 (1 / (1 + x))) (hasDeriv_id (1 / (1 + x)))) hne
  convert h using 1
  rw [show (1:ℝ) + 1 / (1 + x) = (2 + x) / (1 + x) by field_simp; ring, div_pow]
  field_simp
  ring

theorem problem4_ii (x : ℝ) : HasDerivAtPoint sin (sin x) (cos (sin x)) :=
  Bridge.hasDeriv_sin (sin x)

theorem problem4_iii (x : ℝ) : HasDerivAtPoint (fun y => y ^ 2) (x ^ 2) (2 * x ^ 2) :=
  hasDeriv_sq (x ^ 2)

theorem problem4_iv (x : ℝ) : HasDerivAtPoint (fun _ => (17:ℝ)) 17 0 := theorem1 17 17

/-- Problem 5: `f(f'(x))` for `f = 1/x`, `x²`, `17`, `17x`. -/
theorem problem5 {x : ℝ} (hx : x ≠ 0) :
    (HasDerivAtPoint (fun y => 1 / y) x (-1 / x ^ 2) ∧ 1 / (-1 / x ^ 2) = -x ^ 2) ∧
      (HasDerivAtPoint (fun y => y ^ 2) x (2 * x) ∧ (2 * x) ^ 2 = 4 * x ^ 2) ∧
      HasDerivAtPoint (fun _ => (17:ℝ)) x 0 ∧
      (HasDerivAtPoint (fun y => 17 * y) x 17 ∧ (17:ℝ) * 17 = 289) := by
  refine ⟨⟨problem1_a hx, by field_simp⟩, ⟨hasDeriv_sq x, by ring⟩, theorem1 17 x,
    ⟨by simpa using hasDeriv_linear 17 0 x, by norm_num⟩⟩

/-! ## Problem 6: `f'` in terms of `g'` -/

theorem problem6_i {g : ℝ → ℝ} {x a d : ℝ} (hg : HasDerivAtPoint g (x + g a) d) :
    HasDerivAtPoint (fun x => g (x + g a)) x d := problem8_a (g a) hg

theorem problem6_ii {g : ℝ → ℝ} {x a d : ℝ} (hg : HasDerivAtPoint g (x * g a) d) :
    HasDerivAtPoint (fun x => g (x * g a)) x (d * g a) := by
  have h := problem8_b (g a) (by rwa [mul_comm])
  simp only [mul_comm (g a)] at h
  exact h

theorem problem6_iii {g : ℝ → ℝ} {x d d' : ℝ} (hg : HasDerivAtPoint g x d)
    (hg' : HasDerivAtPoint g (x + g x) d') :
    HasDerivAtPoint (fun x => g (x + g x)) x (d' * (1 + d)) :=
  theorem9 (theorem3 (hasDeriv_id x) hg) hg'

theorem problem6_iv {g : ℝ → ℝ} {x a d : ℝ} (hg : HasDerivAtPoint g x d) :
    HasDerivAtPoint (fun x => g x * (x - a)) x (d * (x - a) + g x) := by
  have h := theorem4 hg (sub_deriv (hasDeriv_id x) (theorem1 a x))
  convert h using 1; ring

theorem problem6_v (g : ℝ → ℝ) (x a : ℝ) :
    HasDerivAtPoint (fun x => g a * (x - a)) x (g a) := by
  have h := hasDeriv_linear (g a) (-(g a * a)) x
  convert h using 1; funext y; ring

theorem problem6_vi {f g : ℝ → ℝ} {x d : ℝ} (hf : ∀ x, f (x + 3) = g (x ^ 2))
    (hg : HasDerivAtPoint g ((x - 3) ^ 2) d) :
    HasDerivAtPoint f x (d * (2 * (x - 3))) := by
  have he : f = fun y => g ((y - 3) ^ 2) := by
    funext y; rw [← hf]; ring_nf
  rw [he]
  have hsq : HasDerivAtPoint (fun y => (y - 3) ^ 2) x (2 * (x - 3)) := by
    have := pow_comp 2 (sub_deriv (hasDeriv_id x) (theorem1 3 x))
    convert this using 1; push_cast; ring
  exact theorem9 hsq hg

/-! ## Problems 7 and 8: related rates -/

theorem problem7_a {r : ℝ → ℝ} {t : ℝ} (hr : HasDerivAtPoint r t 4) (h6 : r t = 6) :
    HasDerivAtPoint (fun t => π * r t ^ 2) t (48 * π) := by
  have h := theorem5 π (pow_comp 2 hr)
  convert h using 1; rw [h6]; push_cast; ring

theorem problem7_b {r : ℝ → ℝ} {t : ℝ} (hr : HasDerivAtPoint r t 4) (h6 : r t = 6) :
    HasDerivAtPoint (fun t => 4 / 3 * π * r t ^ 3) t (576 * π) := by
  have h := theorem5 (4 / 3 * π) (pow_comp 3 hr)
  convert h using 1; rw [h6]; push_cast; ring

/-- Problem 7(c): if the area changes at rate 5 when the radius is 3, the volume
changes at rate 30. -/
theorem problem7_c {r : ℝ → ℝ} {t r' : ℝ} (hr : HasDerivAtPoint r t r') (h3 : r t = 3)
    (hA : HasDerivAtPoint (fun t => π * r t ^ 2) t 5) :
    HasDerivAtPoint (fun t => 4 / 3 * π * r t ^ 3) t 30 := by
  have hA' := theorem5 π (pow_comp 2 hr)
  have e := deriv_unique hA' hA
  rw [h3] at e
  push_cast at e
  have h := theorem5 (4 / 3 * π) (pow_comp 3 hr)
  convert h using 1
  rw [h3]; push_cast
  linear_combination -(6:ℝ) * e

/-- Problem 8: the annulus between two circles has constant area `9π`; the outer
area grows at `10π`; when the inner area is `16π` its circumference grows at `5π/2`. -/
theorem problem8 {R r : ℝ → ℝ} {t R' r' : ℝ} (hR : HasDerivAtPoint R t R')
    (hr : HasDerivAtPoint r t r') (hann : ∀ t, π * R t ^ 2 - π * r t ^ 2 = 9 * π)
    (hout : HasDerivAtPoint (fun t => π * R t ^ 2) t (10 * π)) (hin : π * r t ^ 2 = 16 * π)
    (hpos : 0 < r t) :
    HasDerivAtPoint (fun t => 2 * π * r t) t (5 * π / 2) := by
  have hR2 := theorem5 π (pow_comp 2 hR)
  have hr2 := theorem5 π (pow_comp 2 hr)
  have e1 := deriv_unique hR2 hout
  have hconst : HasDerivAtPoint (fun t => π * R t ^ 2 - π * r t ^ 2) t 0 := by
    have : (fun t => π * R t ^ 2 - π * r t ^ 2) = fun _ => 9 * π := funext hann
    rw [this]; exact theorem1 _ t
  have e2 := deriv_unique (sub_deriv hR2 hr2) hconst
  have hr4 : r t = 4 := by
    have : r t ^ 2 = 16 := by
      have := pi_pos
      field_simp at hin; nlinarith
    nlinarith
  rw [hr4] at e2
  push_cast at e1 e2
  have h := theorem5 (2 * π) hr
  convert h using 1
  have := pi_pos
  have hr' : r' = 5 / 4 := by
    have : π * (8 * r' - 10) = 0 := by linear_combination -e2 + e1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  rw [hr']; ring

/-! ## Problem 10 -/

theorem problem10_ii {f k k' : ℝ → ℝ} (hf : HasDerivAtPoint f 0 0) (hf0 : f 0 = 0)
    (hk : ∀ x, HasDerivAtPoint k x (k' x)) : HasDerivAtPoint (k ∘ f) 0 0 := by
  have := theorem9 hf (hk (f 0))
  simpa using this

/-- Problem 10(iii): for `α(x) = h(x²)`, `α'(x²) = h'(x⁴) · 2x²` — *not* `h'(x²)`. -/
theorem problem10_iii {h h' : ℝ → ℝ} (hh : ∀ x, HasDerivAtPoint h x (h' x)) (x : ℝ) :
    HasDerivAtPoint (fun y => h (y ^ 2)) (x ^ 2) (h' (x ^ 4) * (2 * x ^ 2)) := by
  have := theorem9 (hasDeriv_sq (x ^ 2)) (hh ((x ^ 2) ^ 2))
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at this
  exact this

/-- Problem 10(i): with `h(0) = 3`, `h'(0) = sin²(sin 1)`, `(f ∘ h)'(0) = f'(3)·h'(0)`
where `f'(3) = 6 sin(1/3) - cos(1/3)`. -/
theorem problem10_i {h : ℝ → ℝ} (h0 : h 0 = 3)
    (hh : HasDerivAtPoint h 0 (sin (sin 1) ^ 2)) :
    HasDerivAtPoint (fun x => h x ^ 2 * sin (1 / h x)) 0
      ((2 * 3 * sin (1 / 3) - cos (1 / 3)) * sin (sin 1) ^ 2) := by
  have hf := xsqsin_deriv_ne_zero (x := 3) (by norm_num) Bridge.hasDeriv_sin
  have := theorem9 hh (by rw [h0]; exact hf)
  exact this

/-! ## Problem 11 -/

theorem problem11 {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg : HasDerivAtPoint g 0 0) :
    HasDerivAtPoint (fun x => if x = 0 then 0 else g x * sin (1 / x)) 0 0 := by
  apply problem15_b (g := g) _ hg0 hg
  intro x
  split_ifs
  · simp
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-! ## Problem 12: the reciprocal rule from the chain rule -/

theorem problem12 {g : ℝ → ℝ} {a d : ℝ} (hg : HasDerivAtPoint g a d) (hga : g a ≠ 0) :
    HasDerivAtPoint (fun x => 1 / g x) a (-d / g a ^ 2) := by
  have := theorem9 hg (problem1_a hga)
  rw [show -d / g a ^ 2 = -1 / g a ^ 2 * d by ring]
  exact this

/-! ## Problems 13 and 14: tangent lines to conics -/

theorem problem13_a {x : ℝ} (hx : |x| < 1) :
    HasDerivAtPoint (fun x => √(1 - x ^ 2)) x (-x / √(1 - x ^ 2)) := by
  have hpos : 0 < 1 - x ^ 2 := by
    have := abs_lt.mp hx; nlinarith
  have h := theorem9 (sub_deriv (theorem1 1 x) (hasDeriv_sq x)) (problem3 hpos)
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  rw [show -x / √(1 - x ^ 2) = 1 / (2 * √(1 - x ^ 2)) * (0 - 2 * x) by field_simp; ring]
  exact h

/-- Problem 13(b): the tangent line to the upper semicircle at `(a, √(1-a²))`
meets the semicircle only there. -/
theorem problem13_b {a x : ℝ} (ha : |a| < 1) (hx : |x| ≤ 1)
    (h : tangentLine (fun x => √(1 - x ^ 2)) a (-a / √(1 - a ^ 2)) x = √(1 - x ^ 2)) :
    x = a := by
  have hpa : 0 < 1 - a ^ 2 := by have := abs_lt.mp ha; nlinarith
  have hpx : 0 ≤ 1 - x ^ 2 := by have := abs_le.mp hx; nlinarith
  set b := √(1 - a ^ 2) with hb
  set y := √(1 - x ^ 2) with hy
  have hb0 : 0 < b := Real.sqrt_pos.mpr hpa
  have hb2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hpa.le
  have hy2 : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpx
  simp only [tangentLine] at h
  field_simp at h
  have hline : a * x + b * y = 1 := by nlinarith
  have : (x - a) ^ 2 + (y - b) ^ 2 = 0 := by nlinarith
  nlinarith [sq_nonneg (x - a), sq_nonneg (y - b)]

/-- Problem 14 (ellipse): the tangent line `(a/α)(x/α) + (b/β)(y/β) = 1` at a point
`(a, b)` of the ellipse meets it only at `(a, b)`. -/
theorem problem14_ellipse {α β a b x y : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hab : (a / α) ^ 2 + (b / β) ^ 2 = 1) (hxy : (x / α) ^ 2 + (y / β) ^ 2 = 1)
    (hline : (a / α) * (x / α) + (b / β) * (y / β) = 1) : x = a ∧ y = b := by
  have h : (x / α - a / α) ^ 2 + (y / β - b / β) ^ 2 = 0 := by nlinarith
  have h1 : x / α - a / α = 0 := by nlinarith [sq_nonneg (x / α - a / α), sq_nonneg (y / β - b / β)]
  have h2 : y / β - b / β = 0 := by nlinarith [sq_nonneg (x / α - a / α), sq_nonneg (y / β - b / β)]
  rw [← sub_div, div_eq_zero_iff] at h1 h2
  exact ⟨by rcases h1 with h1 | h1 <;> [linarith; exact absurd h1 hα],
    by rcases h2 with h2 | h2 <;> [linarith; exact absurd h2 hβ]⟩

/-- Problem 14 (hyperbola): likewise for `(x/α)² - (y/β)² = 1`. -/
theorem problem14_hyperbola {α β a b x y : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hab : (a / α) ^ 2 - (b / β) ^ 2 = 1) (hxy : (x / α) ^ 2 - (y / β) ^ 2 = 1)
    (hline : (a / α) * (x / α) - (b / β) * (y / β) = 1) : x = a ∧ y = b := by
  set s := a / α; set t := b / β; set p := x / α; set q := y / β
  have e1 : (p - s) ^ 2 = (q - t) ^ 2 := by nlinarith
  have e2 : s * (p - s) = t * (q - t) := by nlinarith
  have e3 : (s ^ 2 - t ^ 2) * (p - s) ^ 2 = 0 := by
    have : s ^ 2 * (p - s) ^ 2 = t ^ 2 * (q - t) ^ 2 := by
      rw [show s ^ 2 * (p - s) ^ 2 = (s * (p - s)) ^ 2 by ring, e2]; ring
    rw [sub_mul, this, e1]; ring
  rw [hab, one_mul] at e3
  have hp : p = s := by nlinarith [sq_nonneg (p - s)]
  have hq : q = t := by
    rw [hp, sub_self] at e1
    nlinarith [sq_nonneg (q - t)]
  have hx : x / α = a / α := hp
  have hy : y / β = b / β := hq
  exact ⟨by field_simp at hx; exact hx, by field_simp at hy; exact hy⟩

/-! ## Problem 15 -/

/-- (a) `f + g` differentiable does not force `f`, `g` differentiable. -/
theorem problem15_a :
    HasDerivAtPoint (fun x => |x| + -|x|) 0 0 ∧ ¬ DifferentiableAtPoint (fun x => |x|) 0 := by
  refine ⟨by simpa using theorem1 0 0, abs_not_differentiable⟩

/-- A differentiable function nonzero at `a` is nonzero near `a`. -/
theorem ne_zero_near {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (ha : f a ≠ 0) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f x ≠ 0 := by
  obtain ⟨δ, hδ, h⟩ := hc (|f a|) (abs_pos.mpr ha)
  refine ⟨δ, hδ, fun x hx hfx => ?_⟩
  have := h x hx
  rw [hfx, zero_sub, abs_neg] at this
  exact lt_irrefl _ this

/-- (b) If `f·g` and `f` are differentiable at `a` and `f(a) ≠ 0`, so is `g`. -/
theorem problem15_b {f g : ℝ → ℝ} {a df dfg : ℝ} (hf : HasDerivAtPoint f a df)
    (hfg : HasDerivAtPoint (fun x => f x * g x) a dfg) (ha : f a ≠ 0) :
    DifferentiableAtPoint g a := by
  obtain ⟨δ, hδ, hnz⟩ := ne_zero_near (Chapter09.theorem1 ⟨df, hf⟩) ha
  exact ⟨_, problem21_b hδ (fun x hx => by field_simp [hnz x hx]) (theorem8 hfg hf ha)⟩

/-! ## Problem 16: `|f|`, `max`, `min` -/

theorem problem16_a {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAtPoint f a d) (ha : f a ≠ 0) :
    DifferentiableAtPoint (fun x => |f x|) a := by
  have hc : ContinuousAtPoint f a := Chapter09.theorem1 ⟨d, hf⟩
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨δ, hδ, h⟩ := Chapter06.theorem3' hc hneg
    exact ⟨-d, problem21_b hδ (fun x hx => by simp [abs_of_neg (h x hx)]) (neg_deriv hf)⟩
  · obtain ⟨δ, hδ, h⟩ := Chapter06.theorem3 hc hpos
    exact ⟨d, problem21_b hδ (fun x hx => by simp [abs_of_pos (h x hx)]) hf⟩

theorem problem16_b : HasDerivAtPoint (fun x => x) 0 1 ∧
    ¬ DifferentiableAtPoint (fun x => |(fun x => x) x|) 0 :=
  ⟨hasDeriv_id 0, abs_not_differentiable⟩

theorem problem16_c {f g : ℝ → ℝ} {a df dg : ℝ} (hf : HasDerivAtPoint f a df)
    (hg : HasDerivAtPoint g a dg) (hne : f a ≠ g a) :
    DifferentiableAtPoint (fun x => max (f x) (g x)) a ∧
      DifferentiableAtPoint (fun x => min (f x) (g x)) a := by
  have hc : ContinuousAtPoint (fun x => f x - g x) a :=
    Chapter09.theorem1 ⟨_, sub_deriv hf hg⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ, h⟩ := Chapter06.theorem3' hc (show f a - g a < 0 by linarith)
    have hle : ∀ x, |x - a| < δ → f x ≤ g x := fun x hx => by
      have : f x - g x < 0 := h x hx; linarith
    exact ⟨⟨dg, problem21_b hδ (fun x hx => (max_eq_right (hle x hx)).symm) hg⟩,
      ⟨df, problem21_b hδ (fun x hx => (min_eq_left (hle x hx)).symm) hf⟩⟩
  · obtain ⟨δ, hδ, h⟩ := Chapter06.theorem3 hc (show 0 < f a - g a by linarith)
    have hle : ∀ x, |x - a| < δ → g x ≤ f x := fun x hx => by
      have : 0 < f x - g x := h x hx; linarith
    exact ⟨⟨df, problem21_b hδ (fun x hx => (max_eq_left (hle x hx)).symm) hf⟩,
      ⟨dg, problem21_b hδ (fun x hx => (min_eq_right (hle x hx)).symm) hg⟩⟩

theorem problem16_d : ¬ DifferentiableAtPoint (fun x => max x (-x)) 0 := by
  have : (fun x : ℝ => max x (-x)) = fun x => |x| := by funext x; rw [abs_eq_max_neg]
  rw [this]; exact abs_not_differentiable

/-! ## Problem 17: the Schwarzian derivative -/

/-- `Df = f'''/f' - (3/2)(f''/f')²`, from the values `f', f'', f'''`. -/
noncomputable def schwarzian (d1 d2 d3 : ℝ) : ℝ := d3 / d1 - 3 / 2 * (d2 / d1) ^ 2

/-- The first three derivatives of `f ∘ g`. -/
theorem comp_derivs {f f1 f2 f3 g g1 g2 g3 : ℝ → ℝ}
    (hf : ∀ x, HasDerivAtPoint f x (f1 x)) (hf1 : ∀ x, HasDerivAtPoint f1 x (f2 x))
    (hf2 : ∀ x, HasDerivAtPoint f2 x (f3 x)) (hg : ∀ x, HasDerivAtPoint g x (g1 x))
    (hg1 : ∀ x, HasDerivAtPoint g1 x (g2 x)) (hg2 : ∀ x, HasDerivAtPoint g2 x (g3 x)) (x : ℝ) :
    HasDerivAtPoint (fun x => f (g x)) x (f1 (g x) * g1 x) ∧
      HasDerivAtPoint (fun x => f1 (g x) * g1 x) x (f2 (g x) * g1 x ^ 2 + f1 (g x) * g2 x) ∧
      HasDerivAtPoint (fun x => f2 (g x) * g1 x ^ 2 + f1 (g x) * g2 x) x
        (f3 (g x) * g1 x ^ 3 + 3 * f2 (g x) * g1 x * g2 x + f1 (g x) * g3 x) := by
  refine ⟨theorem9 (hg x) (hf (g x)), ?_, ?_⟩
  · have h := theorem4 (theorem9 (hg x) (hf1 (g x))) (hg1 x)
    simp only [Function.comp_def] at h
    convert h using 1; ring
  · have h1 := theorem4 (theorem9 (hg x) (hf2 (g x))) (pow_comp 2 (hg1 x))
    have h2 := theorem4 (theorem9 (hg x) (hf1 (g x))) (hg2 x)
    have h := theorem3 h1 h2
    simp only [Function.comp_def] at h
    convert h using 1; push_cast; ring

/-- Problem 17(a): `D(f ∘ g) = (Df ∘ g)·g'² + Dg`. -/
theorem problem17_a {f1 f2 f3 g1 g2 g3 : ℝ} (hf : f1 ≠ 0) (hg : g1 ≠ 0) :
    schwarzian (f1 * g1) (f2 * g1 ^ 2 + f1 * g2) (f3 * g1 ^ 3 + 3 * f2 * g1 * g2 + f1 * g3) =
      schwarzian f1 f2 f3 * g1 ^ 2 + schwarzian g1 g2 g3 := by
  unfold schwarzian
  field_simp
  ring

/-- Problem 17(b): a Möbius transformation `(ax+b)/(cx+d)` has Schwarzian `0`. -/
theorem problem17_b {a b c d x : ℝ} (hdet : a * d - b * c ≠ 0) (hx : c * x + d ≠ 0) :
    HasDerivAtPoint (fun x => (a * x + b) / (c * x + d)) x ((a * d - b * c) / (c * x + d) ^ 2) ∧
      HasDerivAtPoint (fun x => (a * d - b * c) / (c * x + d) ^ 2) x
        (-2 * c * (a * d - b * c) / (c * x + d) ^ 3) ∧
      HasDerivAtPoint (fun x => -2 * c * (a * d - b * c) / (c * x + d) ^ 3) x
        (6 * c ^ 2 * (a * d - b * c) / (c * x + d) ^ 4) ∧
      schwarzian ((a * d - b * c) / (c * x + d) ^ 2) (-2 * c * (a * d - b * c) / (c * x + d) ^ 3)
        (6 * c ^ 2 * (a * d - b * c) / (c * x + d) ^ 4) = 0 := by
  have hl : ∀ p q, HasDerivAtPoint (fun x => p * x + q) x p := fun p q => hasDeriv_linear p q x
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := theorem8 (hl a b) (hl c d) hx
    convert h using 1; field_simp; ring
  · have h := theorem8 (theorem1 (a * d - b * c) x) (pow_comp 2 (hl c d)) (pow_ne_zero 2 hx)
    convert h using 1; push_cast; field_simp; ring
  · have h := theorem8 (theorem1 (-2 * c * (a * d - b * c)) x) (pow_comp 3 (hl c d))
      (pow_ne_zero 3 hx)
    convert h using 1; push_cast; field_simp; ring
  · unfold schwarzian
    field_simp
    ring

/-! ## Problem 18: Leibniz's formula -/

theorem hasDeriv_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {D : ι → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, HasDerivAtPoint (F i) x (D i)) :
    HasDerivAtPoint (fun y => ∑ i ∈ s, F i y) x (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using theorem1 0 x
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact theorem3 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Problem 18: if `F k` and `G k` are the successive derivatives of `f` and `g`, then
`H n = ∑ C(n,k) F k · G (n-k)` are the successive derivatives of `f·g`. -/
theorem problem18 {F G : ℕ → ℝ → ℝ} (hF : ∀ k x, HasDerivAtPoint (F k) x (F (k + 1) x))
    (hG : ∀ k x, HasDerivAtPoint (G k) x (G (k + 1) x)) (n : ℕ) (x : ℝ) :
    HasDerivAtPoint (fun y => ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (F k y * G (n - k) y)) x
      (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * (F k x * G (n + 1 - k) x)) := by
  have h := hasDeriv_finset_sum (Finset.range (n + 1)) (x := x)
    (F := fun k y => (n.choose k : ℝ) * (F k y * G (n - k) y))
    (fun k hk => theorem5 _ (theorem4 (hF k x) (hG (n - k) x)))
  convert h using 1
  rw [Finset.sum_choose_succ_mul (fun i j => F i x * G j x) n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - k = n - k + 1 by omega]
  ring

/-! ## Problem 20: antiderivatives -/

/-- Problem 20(a): `∑ aᵢ xⁱ⁺¹/(i+1)` (plus any constant) has derivative `∑ aᵢ xⁱ`. -/
theorem problem20_a (a : ℕ → ℝ) (n : ℕ) (C x : ℝ) :
    HasDerivAtPoint (fun x => ∑ i ∈ Finset.range (n + 1), a i / (i + 1) * x ^ (i + 1) + C) x
      (∑ i ∈ Finset.range (n + 1), a i * x ^ i) := by
  have h := hasDeriv_finset_sum (Finset.range (n + 1)) (x := x)
    (F := fun i y => a i / (i + 1) * y ^ (i + 1))
    (fun i _ => theorem5 _ (theorem6 x (i + 1)))
  have h2 := theorem3 h (theorem1 C x)
  convert h2 using 1
  rw [add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp

/-- Problem 20(b): `-∑ bₖ/((k-1) xᵏ⁻¹)` has derivative `∑ bₖ/xᵏ` (`k ≥ 2`, `x ≠ 0`). -/
theorem problem20_b (b : ℕ → ℝ) (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => ∑ k ∈ Finset.Icc 2 m, -(b k / ((k - 1 : ℝ) * x ^ (k - 1)))) x
      (∑ k ∈ Finset.Icc 2 m, b k / x ^ k) := by
  apply hasDeriv_finset_sum
  intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk1 : (k - 1 : ℝ) ≠ 0 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have h := neg_deriv (theorem8 (theorem1 (b k) x) (theorem5 (k - 1 : ℝ) (theorem6 x (k - 1)))
    (mul_ne_zero hk1 (pow_ne_zero _ hx)))
  convert h using 1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp only [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
  have e : ((j + 2 : ℕ) : ℝ) - 1 = j + 1 := by push_cast; ring
  rw [e]
  push_cast
  have hj' : ((j:ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-! ## Problem 21: critical points of polynomials -/

/-- (b) For odd `n`, `xⁿ + x` has no critical points. -/
theorem problem21_b {n : ℕ} (hn : Odd n) (x : ℝ) :
    HasDerivAtPoint (fun x => x ^ n + x) x (n * x ^ (n - 1) + 1) ∧ n * x ^ (n - 1) + 1 ≠ 0 := by
  refine ⟨theorem3 (theorem6 x n) (hasDeriv_id x), ?_⟩
  obtain ⟨k, rfl⟩ := hn
  have : (2 * k + 1 - 1) = 2 * k := by omega
  rw [this, pow_mul]
  have := sq_nonneg x
  positivity

/-- (c) For even `n ≥ 2`, `xⁿ` has exactly one critical point. -/
theorem problem21_c {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) (x : ℝ) :
    HasDerivAtPoint (fun x => x ^ n) x (n * x ^ (n - 1)) ∧ (n * x ^ (n - 1) = 0 ↔ x = 0) := by
  refine ⟨theorem6 x n, ⟨fun h => ?_, fun h => by rw [h, zero_pow (by omega), mul_zero]⟩⟩
  rcases mul_eq_zero.mp h with h | h
  · have : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact absurd h this
  · exact pow_eq_zero_iff (by omega) |>.mp h

/-! ## Problem 22: double roots -/

open Polynomial in
theorem problem22_a (f : ℝ[X]) (a : ℝ) :
    (∃ g, f = (X - C a) ^ 2 * g) ↔ f.IsRoot a ∧ f.derivative.IsRoot a := by
  constructor
  · rintro ⟨g, rfl⟩
    constructor
    · simp
    · simp [derivative_mul, derivative_pow]
  · rintro ⟨h0, h1⟩
    obtain ⟨g, hg⟩ := Chapter09.problem20_b f a
    refine ⟨g, ?_⟩
    rw [← hg, h1.eq_zero, h0.eq_zero]
    simp

/-- Problem 22(b): `ax² + bx + c` has a double root exactly when `b² = 4ac`, i.e.
when its graph touches the horizontal axis at its vertex. -/
theorem problem22_b {a b c : ℝ} (ha : a ≠ 0) :
    (∃ r, ∀ x, a * x ^ 2 + b * x + c = a * (x - r) ^ 2) ↔ b ^ 2 = 4 * a * c := by
  constructor
  · rintro ⟨r, hr⟩
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr (-1)
    have hb : b = -2 * a * r := by nlinarith
    have hc : c = a * r ^ 2 := by nlinarith
    rw [hb, hc]; ring
  · intro h
    have hc : c = b ^ 2 / (4 * a) := by field_simp; linarith
    refine ⟨-b / (2 * a), fun x => ?_⟩
    rw [hc]
    field_simp
    ring

/-! ## Problem 23 -/

theorem problem23 {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAtPoint f a d) :
    HasDerivAtPoint (fun x => f x - d * (x - a) - f a) a 0 := by
  have h := sub_deriv (sub_deriv hf (problem6_v (fun _ => d) a a)) (theorem1 (f a) a)
  simpa using h

/-! ## Problem 25: Rolle's theorem for polynomials -/

theorem ivt_sign {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hs : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases lt_or_gt_of_ne (show f a ≠ 0 by intro h; rw [h, zero_mul] at hs; exact lt_irrefl 0 hs)
    with hneg | hpos
  · exact Chapter07.theorem1 hab hc hneg (by nlinarith)
  · have hc' : Chapter07.ContinuousOnIcc (fun x => -f x) a b := by
      intro x hx ε hε
      obtain ⟨δ, hδ, h⟩ := hc x hx ε hε
      exact ⟨δ, hδ, fun y hy => by
        rw [show -f y - -f x = -(f y - f x) by ring, abs_neg]; exact h y hy⟩
    obtain ⟨x, hx, h⟩ := Chapter07.theorem1 hab hc' (show -f a < 0 by linarith)
      (show 0 < -f b by nlinarith)
    exact ⟨x, hx, by simpa using h⟩

open Polynomial in
/-- Problem 25(a),(b): if `a < b` are consecutive roots of `f = (x-a)(x-b)g` with
`g(a), g(b) ≠ 0`, then `g(a)`, `g(b)` have the same sign and `f'` vanishes in `(a, b)`. -/
theorem problem25 {g : ℝ[X]} {a b : ℝ} (hab : a < b) (hga : g.eval a ≠ 0) (hgb : g.eval b ≠ 0)
    (hcons : ∀ x ∈ Set.Ioo a b, ((X - C a) * (X - C b) * g).eval x ≠ 0) :
    0 < g.eval a * g.eval b ∧ ∃ x ∈ Set.Ioo a b, ((X - C a) * (X - C b) * g).derivative.eval x = 0 := by
  have hcont : ∀ p : ℝ[X], Chapter07.ContinuousOnIcc (fun x => p.eval x) a b :=
    fun p => Chapter07.contOn_of_cont p.continuous a b
  have hsame : 0 < g.eval a * g.eval b := by
    by_contra hneg
    push_neg at hneg
    have hlt : g.eval a * g.eval b < 0 :=
      lt_of_le_of_ne hneg (mul_ne_zero hga hgb)
    obtain ⟨x, hx, h0⟩ := ivt_sign hab (hcont g) hlt
    exact hcons x hx (by simp [h0])
  refine ⟨hsame, ?_⟩
  have hda : ((X - C a) * (X - C b) * g).derivative.eval a = (a - b) * g.eval a := by
    simp [derivative_mul]
  have hdb : ((X - C a) * (X - C b) * g).derivative.eval b = (b - a) * g.eval b := by
    simp [derivative_mul]
  apply ivt_sign hab (hcont _)
  rw [hda, hdb]
  have : 0 < (b - a) * (b - a) := by nlinarith
  nlinarith

/-! ## Problems 26 and 27: `f(x) = x·g(x)` -/

theorem problem26 {g : ℝ → ℝ} (hg : ContinuousAtPoint g 0) :
    HasDerivAtPoint (fun x => x * g x) 0 (g 0) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun t ht0 ht => ?_⟩
  have hne := ne_of_abs_sub_zero ht0
  show |((0 + t) * g (0 + t) - 0 * g 0) / t - g 0| < ε
  rw [zero_add, zero_mul, sub_zero, mul_div_cancel_left₀ _ hne]
  exact h t ht

theorem problem27 {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAtPoint f 0 d) (hf0 : f 0 = 0) :
    ∃ g : ℝ → ℝ, ContinuousAtPoint g 0 ∧ ∀ x, f x = x * g x := by
  refine ⟨fun x => if x = 0 then d else f x / x, ?_, fun x => ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · have := h x (by rw [sub_zero]; exact abs_pos.mpr hx0) hx
      simpa [hx0, hf0] using this
  · by_cases hx0 : x = 0
    · simp [hx0, hf0]
    · simp [hx0, mul_div_cancel₀ _ hx0]

/-! ## Problem 28: derivatives of `x⁻ⁿ` -/

theorem hasDeriv_zpow {x : ℝ} (hx : x ≠ 0) (m : ℤ) :
    HasDerivAtPoint (fun y => y ^ m) x (m * x ^ (m - 1)) :=
  Bridge.of_hasDerivAt (hasDerivAt_zpow m x (Or.inl hx))

/-- `f⁽ᵏ⁾(x) = (-1)ᵏ n(n+1)⋯(n+k-1) x⁻ⁿ⁻ᵏ` for `f(x) = x⁻ⁿ`. -/
theorem problem28 (n k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun y => (-1) ^ k * (n.ascFactorial k : ℝ) * y ^ (-(n + k : ℤ))) x
      ((-1) ^ (k + 1) * (n.ascFactorial (k + 1) : ℝ) * x ^ (-(n + (k + 1 : ℕ) : ℤ))) := by
  have h := theorem5 ((-1) ^ k * (n.ascFactorial k : ℝ)) (hasDeriv_zpow hx (-(n + k : ℤ)))
  convert h using 1
  rw [Nat.ascFactorial_succ, show -((n : ℤ) + k) - 1 = -(n + (k + 1 : ℕ) : ℤ) by push_cast; ring]
  push_cast
  ring

theorem problem28_formula {n k : ℕ} (hn : 1 ≤ n) :
    (n - 1).factorial * n.ascFactorial k = (n + k - 1).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, show m + 1 + k - 1 = m + k by omega]
  exact Nat.factorial_mul_ascFactorial m k

/-! ## Problem 29: `x ≠ f(x) g(x)` with `f(0) = g(0) = 0` -/

theorem problem29 : ¬ ∃ f g : ℝ → ℝ, DifferentiableAtPoint f 0 ∧ DifferentiableAtPoint g 0 ∧
    f 0 = 0 ∧ g 0 = 0 ∧ ∀ x, x = f x * g x := by
  rintro ⟨f, g, ⟨df, hf⟩, ⟨dg, hg⟩, hf0, hg0, h⟩
  have h1 := theorem4 hf hg
  have he : (fun x => f x * g x) = fun x => x := funext fun x => (h x).symm
  rw [he] at h1
  have := deriv_unique h1 (hasDeriv_id 0)
  rw [hf0, hg0] at this
  simp at this

/-! ## Problem 30 -/

/-- (a) `1/(x-a)ⁿ`: shift Problem 28 by `a`. -/
theorem problem30_a (n k : ℕ) (a : ℝ) {x : ℝ} (hx : x ≠ a) :
    HasDerivAtPoint (fun y => (-1) ^ k * (n.ascFactorial k : ℝ) * (y - a) ^ (-(n + k : ℤ))) x
      ((-1) ^ (k + 1) * (n.ascFactorial (k + 1) : ℝ) * (x - a) ^ (-(n + (k + 1 : ℕ) : ℤ))) := by
  have h := problem8_a (-a) (problem28 n k (x := x + -a) (by intro h; apply hx; linarith))
  simpa [← sub_eq_add_neg] using h

/-- (b) `1/(x²-1) = ½(1/(x-1) - 1/(x+1))`, so its `k`-th derivative is
`(-1)ᵏ k!/2 · ((x-1)⁻ᵏ⁻¹ - (x+1)⁻ᵏ⁻¹)`. -/
theorem problem30_b (k : ℕ) {x : ℝ} (h1 : x ≠ 1) (h2 : x ≠ -1) :
    (1 / (x ^ 2 - 1) = 1 / 2 * ((x - 1) ^ (-1 : ℤ) - (x - -1) ^ (-1 : ℤ))) ∧
    HasDerivAtPoint (fun y => 1 / 2 * ((-1) ^ k * (k.factorial : ℝ) *
        ((y - 1) ^ (-(1 + k : ℤ)) - (y - -1) ^ (-(1 + k : ℤ))))) x
      (1 / 2 * ((-1) ^ (k + 1) * ((k + 1).factorial : ℝ) *
        ((x - 1) ^ (-(1 + (k + 1 : ℕ) : ℤ)) - (x - -1) ^ (-(1 + (k + 1 : ℕ) : ℤ))))) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hx2 : x - -1 ≠ 0 := by intro h; apply h2; linarith
  refine ⟨?_, ?_⟩
  · rw [zpow_neg_one, zpow_neg_one]
    have : x ^ 2 - 1 = (x - 1) * (x - -1) := by ring
    rw [this]
    field_simp
    ring
  · have ha := problem30_a 1 k 1 h1
    have hb := problem30_a 1 k (-1) h2
    have h := theorem5 (1 / 2) (sub_deriv ha hb)
    simp only [Nat.one_ascFactorial] at h
    convert h using 1
    · funext y; push_cast; ring
    · push_cast; ring

end Chapter10
end Spivak
