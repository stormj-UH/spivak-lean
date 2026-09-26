/-
# Spivak, *Calculus*, Chapter 11: audit additions

Checked against the printed book (pp. 185–226).  Additions:

* Theorem 2 for a local *minimum* (`theorem2_min`); the existing `theorem2` covers maxima.
* Problem 6(a)–(c) (the point of a line closest to a given point, the perpendicular, and
  the distance), previously missing; 6(d) is `problem6_d`.
* Problem 32 exactly as printed: `fg' − f'g = 0`, `a`, `b` adjacent zeros of `f`, and
  `g(a)`, `g(b)` not both `0` (`problem32_printed`).  The existing `problem32` has the
  usual hypothesis `fg' − f'g ≠ 0`.
* Problem 34(d), previously missing: a function differentiable on `[0, 1]` need not be
  Lipschitz of order `1` there (`problem34_d`, with `x² sin(1/x²)`).
* Problem 51(a), "similarly for limits from below" (`problem51_a_below`).
* Problem 27(b), a cleaner counterexample (`problem27_b'`).
-/
import SpivakCalculus.Chapter11ProblemsB
import SpivakCalculus.Chapter11Problems
import SpivakCalculus.Chapter09Problems

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set Real

/-! ## Theorem 2, the local minimum case -/

/-- **Theorem 2** (local minimum): if `f` has a local minimum on `(a, b)` at `x` and is
differentiable at `x`, then `f'(x) = 0`. -/
theorem theorem2_min {f : ℝ → ℝ} {a b x d : ℝ} (hx : x ∈ Ioo a b)
    (hloc : IsLocalMinPoint f (Ioo a b) x) (hd : HasDerivAtPoint f x d) : d = 0 := by
  obtain ⟨δ, hδ, hmem, hmin⟩ := hloc
  have h := theorem2 (f := fun y => -f y) hx ⟨δ, hδ, hmem, fun y hy => neg_le_neg (hmin y hy)⟩
    (neg_deriv hd)
  linarith

/-! ## Problem 6(a)–(c): the distance from a point to a line -/

/-- The point `x̄` of Problem 6(a). -/
noncomputable def p6_xbar (m b x₀ y₀ : ℝ) : ℝ := (x₀ + m * (y₀ - b)) / (1 + m ^ 2)

theorem p6_pos (m : ℝ) : 0 < 1 + m ^ 2 := by positivity

/-- **Problem 6(a)**: for `L` the graph of `f(x) = mx + b` and a point `(x₀, y₀)`, the
square of the distance from `(x₀, y₀)` to `(x, f(x))` has a critical point at
`x̄ = (x₀ + m(y₀ − b))/(1 + m²)`, where it is smallest. -/
theorem problem6_a (m b x₀ y₀ : ℝ) :
    HasDerivAtPoint (fun x => (x - x₀) ^ 2 + (m * x + b - y₀) ^ 2) (p6_xbar m b x₀ y₀) 0 ∧
      ∀ x, (p6_xbar m b x₀ y₀ - x₀) ^ 2 + (m * p6_xbar m b x₀ y₀ + b - y₀) ^ 2 ≤
        (x - x₀) ^ 2 + (m * x + b - y₀) ^ 2 := by
  have hp := p6_pos m
  constructor
  · set t := p6_xbar m b x₀ y₀ with ht
    have h := (((hasDerivAt_id' t).sub_const x₀).pow 2).add
      (((((hasDerivAt_id' t).const_mul m).add_const b).sub_const y₀).pow 2)
    refine Bridge.of_hasDerivAt (h.congr_deriv ?_)
    simp only [ht, p6_xbar]
    field_simp
    ring
  · intro x
    have e : (x - x₀) ^ 2 + (m * x + b - y₀) ^ 2 -
        ((p6_xbar m b x₀ y₀ - x₀) ^ 2 + (m * p6_xbar m b x₀ y₀ + b - y₀) ^ 2) =
        (1 + m ^ 2) * (x - p6_xbar m b x₀ y₀) ^ 2 := by
      simp only [p6_xbar]; field_simp; ring
    nlinarith [mul_nonneg hp.le (sq_nonneg (x - p6_xbar m b x₀ y₀))]

/-- **Problem 6(b)**: the segment from `(x₀, y₀)` to `(x̄, f(x̄))` is perpendicular to `L`
(whose direction is `(1, m)`); conversely this perpendicularity determines `x̄`. -/
theorem problem6_b (m b x₀ y₀ : ℝ) :
    (p6_xbar m b x₀ y₀ - x₀) * 1 + (m * p6_xbar m b x₀ y₀ + b - y₀) * m = 0 ∧
      ∀ x, (x - x₀) * 1 + (m * x + b - y₀) * m = 0 → x = p6_xbar m b x₀ y₀ := by
  have hp := p6_pos m
  constructor
  · simp only [p6_xbar]; field_simp; ring
  · intro x hx
    simp only [p6_xbar]
    rw [eq_div_iff hp.ne']
    linarith

/-- **Problem 6(c)**: the distance from `(x₀, y₀)` to `L` is `|y₀ − mx₀ − b|/√(1 + m²)`. -/
theorem problem6_c (m b x₀ y₀ : ℝ) :
    √((p6_xbar m b x₀ y₀ - x₀) ^ 2 + (m * p6_xbar m b x₀ y₀ + b - y₀) ^ 2) =
      |y₀ - m * x₀ - b| / √(1 + m ^ 2) := by
  have hp := p6_pos m
  have e : (p6_xbar m b x₀ y₀ - x₀) ^ 2 + (m * p6_xbar m b x₀ y₀ + b - y₀) ^ 2 =
      (y₀ - m * x₀ - b) ^ 2 / (1 + m ^ 2) := by
    simp only [p6_xbar]; field_simp; ring
  rw [e, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-! ## Problem 32, as printed -/

/-- **Problem 32**, literally as printed: if `f` and `g` are differentiable with
`fg' − f'g = 0`, `a < b` are adjacent zeros of `f`, and `g(a)`, `g(b)` are not both `0`,
then `g(x) = 0` for some `x` between `a` and `b`.  (If `g ≠ 0` on `(a, b)`, then with
say `g(a) ≠ 0`, `(f/g)' = 0` on `[a, (a+b)/2]`, so `f/g` is constant there, equal to
`f(a)/g(a) = 0`, and `f((a+b)/2) = 0` contradicts adjacency.) -/
theorem problem32_printed {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : ∀ x, HasDerivAtPoint g x (g' x)) (hW : ∀ x, f x * g' x - f' x * g x = 0)
    {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0)
    (hadj : ∀ x ∈ Ioo a b, f x ≠ 0) (hnz : g a ≠ 0 ∨ g b ≠ 0) :
    ∃ x ∈ Ioo a b, g x = 0 := by
  by_contra hcon
  push_neg at hcon
  set c := (a + b) / 2 with hc
  have hcab : c ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hq : ∀ x, g x ≠ 0 → HasDerivAtPoint (fun y => f y / g y) x 0 := by
    intro x hx
    have h := Chapter10.theorem8 (hf x) (hg x) hx
    have e : (g x * f' x - f x * g' x) / g x ^ 2 = 0 := by
      rw [show g x * f' x - f x * g' x = -(f x * g' x - f' x * g x) by ring, hW x]; simp
    rwa [e] at h
  rcases hnz with hga | hgb
  · obtain ⟨ξ, -, hξ⟩ := mvt_of_deriv_Icc (f := fun y => f y / g y) (f' := fun _ => 0)
      (show a < c by linarith) (fun x hx => by
        rcases eq_or_lt_of_le hx.1 with h | h
        · subst h; exact hq _ hga
        · exact hq x (hcon x ⟨h, by linarith [hx.2]⟩))
    simp only [zero_mul, ha, zero_div, sub_zero] at hξ
    rcases div_eq_zero_iff.mp hξ with h | h
    · exact hadj c hcab h
    · exact hcon c hcab h
  · obtain ⟨ξ, -, hξ⟩ := mvt_of_deriv_Icc (f := fun y => f y / g y) (f' := fun _ => 0)
      (show c < b by linarith) (fun x hx => by
        rcases eq_or_lt_of_le hx.2 with h | h
        · subst h; exact hq _ hgb
        · exact hq x (hcon x ⟨by linarith [hx.1], h⟩))
    simp only [zero_mul, hb, zero_div, zero_sub, neg_eq_zero] at hξ
    rcases div_eq_zero_iff.mp hξ with h | h
    · exact hadj c hcab h
    · exact hcon c hcab h

/-! ## Problem 34(d) -/

/-- If `f` is Lipschitz of order `1` with constant `C` on `[a, b]` and differentiable at
an interior point `x`, then `|f'(x)| ≤ C`. -/
theorem abs_deriv_le_of_lipschitz {f : ℝ → ℝ} {a b C x d : ℝ}
    (hL : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ C * |u - v|)
    (hx : x ∈ Ioo a b) (hd : HasDerivAtPoint f x d) : |d| ≤ C := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ, hδ, hδd⟩ := hd (|d| - C) (by linarith)
  set h := min δ (b - x) / 2 with hh
  have hpos : 0 < min δ (b - x) := lt_min hδ (by linarith [hx.2])
  have h0 : 0 < h := by positivity
  have hle1 : h < δ := by
    have := min_le_left δ (b - x); linarith
  have hle2 : h < b - x := by
    have := min_le_right δ (b - x); linarith
  have hq : |(f (x + h) - f x) / h - d| < |d| - C :=
    hδd h (by rw [sub_zero, abs_of_pos h0]; exact h0) (by rw [sub_zero, abs_of_pos h0]; exact hle1)
  have hLip : |f (x + h) - f x| ≤ C * h := by
    have := hL (x + h) ⟨by linarith [hx.1], by linarith⟩ x ⟨hx.1.le, hx.2.le⟩
    rwa [show x + h - x = h by ring, abs_of_pos h0] at this
  have hq2 : |(f (x + h) - f x) / h| ≤ C := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]; exact hLip
  have := abs_sub_abs_le_abs_sub d ((f (x + h) - f x) / h)
  rw [abs_sub_comm] at this
  linarith

/-- `x² sin(1/x²)` (with value `0` at `0`, which Lean's `1/0 = 0` gives automatically). -/
noncomputable def p34_f (x : ℝ) : ℝ := x ^ 2 * Real.sin (1 / x ^ 2)

theorem p34_deriv_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint p34_f x
      (2 * x * Real.sin (1 / x ^ 2) + x ^ 2 * (Real.cos (1 / x ^ 2) * (-(2 * x) / (x ^ 2) ^ 2))) := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 : HasDerivAt (fun y : ℝ => 1 / y ^ 2) (-(2 * x) / (x ^ 2) ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 2 x) hx2
    exact this.congr_deriv (by push_cast; ring)
  have h := (hasDerivAt_pow 2 x).mul h1.sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by push_cast; ring))

theorem p34_deriv_zero : HasDerivAtPoint p34_f 0 0 :=
  Chapter09.problem15_a fun x => by
    rw [p34_f, abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

theorem p34_differentiable (x : ℝ) : DifferentiableAtPoint p34_f x := by
  rcases eq_or_ne x 0 with h | h
  · subst h; exact ⟨0, p34_deriv_zero⟩
  · exact ⟨_, p34_deriv_ne h⟩

/-- **Problem 34(d)**: no — a function differentiable on `[a, b]` need not be Lipschitz of
order `1` on `[a, b]`.  `f(x) = x² sin(1/x²)` is differentiable everywhere, but at
`x = 1/√(2πn)` its derivative is `−2√(2πn)`, which is unbounded, while a Lipschitz
constant `C` would bound `|f'|` by `C`. -/
theorem problem34_d : ∃ f : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, DifferentiableAtPoint f x) ∧
    ¬ ∃ C, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ C * |x - y| := by
  refine ⟨p34_f, fun x _ => p34_differentiable x, ?_⟩
  rintro ⟨C, hC⟩
  set n : ℕ := ⌈C ^ 2⌉₊ + 1 with hn
  set t : ℝ := n * (2 * π) with ht
  have hn1 : (1:ℝ) ≤ n := by rw [hn]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈C ^ 2⌉₊]
  have htn : (n:ℝ) ≤ t := by
    rw [ht]; nlinarith [Real.pi_gt_three]
  have ht1 : 1 < t := by linarith [show (6:ℝ) ≤ t by rw [ht]; nlinarith [Real.pi_gt_three]]
  have htpos : 0 < t := by linarith
  have hC2 : C ^ 2 < t := by
    have : C ^ 2 ≤ ⌈C ^ 2⌉₊ := Nat.le_ceil _
    have : (n:ℝ) = ⌈C ^ 2⌉₊ + 1 := by rw [hn]; push_cast; ring
    linarith
  set x : ℝ := 1 / √t with hx
  have hst : 0 < √t := Real.sqrt_pos.mpr htpos
  have hsq : √t ^ 2 = t := Real.sq_sqrt htpos.le
  have hs1 : 1 < √t := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) ht1
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hst]; exact hs1
  have hxne : x ≠ 0 := hx0.ne'
  have hinv : 1 / x ^ 2 = t := by rw [hx, div_pow, hsq]; field_simp
  have hcos : Real.cos t = 1 := by rw [ht]; exact Real.cos_nat_mul_two_pi n
  have hsin : Real.sin t = 0 := by
    have := Real.sin_sq_add_cos_sq t
    rw [hcos] at this
    nlinarith [sq_nonneg (Real.sin t)]
  have hd := p34_deriv_ne hxne
  rw [hinv, hcos, hsin] at hd
  have hval : 2 * x * 0 + x ^ 2 * (1 * (-(2 * x) / (x ^ 2) ^ 2)) = -(2 * √t) := by
    rw [hx]; field_simp; rw [hsq]; ring
  rw [hval] at hd
  have hbound := abs_deriv_le_of_lipschitz hC ⟨hx0, hx1⟩ hd
  rw [abs_neg, abs_of_pos (by positivity)] at hbound
  -- `2√t > C` since `t > C²`
  have hCt : |C| < √t := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hC2
  linarith [le_abs_self C]

/-! ## Problem 51(a) from below -/

/-- **Problem 51(a)**, the case of limits from below: if `f, g → 0` as `x → a⁻` and
`f'/g' → l` as `x → a⁻`, then `f/g → l` as `x → a⁻`. -/
theorem problem51_a_below {f g f' g' : ℝ → ℝ} {a L δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesBelow f a 0) (hg0 : ApproachesBelow g a 0)
    (hfd : ∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < a - x → a - x < δ₀ → g' x ≠ 0)
    (hlim : ApproachesBelow (fun x => f' x / g' x) a L) :
    ApproachesBelow (fun x => f x / g x) a L := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hlim ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun x hx0 hx => ?_⟩
  obtain ⟨-, ξ, hξ, e⟩ := pM_cauchy_below hf0 hg0 hfd hgd hg' hx0
    (lt_of_lt_of_le hx (min_le_right _ _))
  show |f x / g x - L| < ε
  rw [e]
  exact hd ξ (by linarith [hξ.2]) (by linarith [hξ.1, min_le_left δ δ₀])

/-! ## Problem 27(b) -/

/-- **Problem 27(b)**: without `f(a) = g(a)` the conclusions of 27(a) fail.  With
`f(x) = x`, `g(x) = 1` and `a = 0`: `f' = 1 > 0 = g'` everywhere, but `f(1/2) < g(1/2)`
although `1/2 > a`. -/
theorem problem27_b' :
    (∀ x : ℝ, HasDerivAtPoint (fun x => x) x 1) ∧ (∀ x : ℝ, HasDerivAtPoint (fun _ => (1:ℝ)) x 0) ∧
      (∀ x : ℝ, (0:ℝ) < 1) ∧ ¬ (∀ x : ℝ, 0 < x → (1:ℝ) < x) :=
  ⟨Chapter10.theorem2, fun x => hasDeriv_const 1 x, fun _ => one_pos,
    fun h => by have := h (1 / 2) (by norm_num); norm_num at this⟩

end Chapter11
end Spivak
