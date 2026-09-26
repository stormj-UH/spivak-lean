/-
# Spivak, *Calculus*, Chapter 11: Problems

The problems of Chapter 11, in Spivak's numbering.  The sketching problems
(2, 3, 19–22) and several others are in `Chapter11ProblemsB`; Problems 6(a)–(c), 34(d),
the literal form of 32, the left-hand case of 51(a) and the local-minimum case of
Theorem 2 are in `Chapter11Audit`.  Concrete derivatives are computed through
`Spivak.Bridge`, which shows Spivak's `ε`–`δ` derivative agrees with Mathlib's.
-/
import SpivakCalculus.Chapter11
import SpivakCalculus.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set Real

/-! ## Tools -/

/-- `M` is the maximum value of `f` on `S`: attained, and never exceeded. -/
def IsMaxValueOn (f : ℝ → ℝ) (S : Set ℝ) (M : ℝ) : Prop := (∃ x ∈ S, f x = M) ∧ ∀ x ∈ S, f x ≤ M

/-- `m` is the minimum value of `f` on `S`. -/
def IsMinValueOn (f : ℝ → ℝ) (S : Set ℝ) (m : ℝ) : Prop := (∃ x ∈ S, f x = m) ∧ ∀ x ∈ S, m ≤ f x

/-- The Mean Value Theorem for an everywhere-differentiable function. -/
theorem mvt_global {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) {u v : ℝ}
    (huv : u < v) : ∃ ξ ∈ Ioo u v, f v - f u = f' ξ * (v - u) :=
  mvt_of_deriv_Icc huv (fun x _ => hd x)

/-- Corollary 2 on the whole line: functions with the same derivative everywhere
differ by a constant. -/
theorem corollary2_global {f g d : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (d x))
    (hg : ∀ x, HasDerivAtPoint g x (d x)) (x : ℝ) : f x - g x = f 0 - g 0 := by
  have hfc : ∀ a b, ContinuousOnIcc f a b := fun a b y _ => Chapter09.theorem1 ⟨_, hf y⟩
  have hgc : ∀ a b, ContinuousOnIcc g a b := fun a b y _ => Chapter09.theorem1 ⟨_, hg y⟩
  rcases le_total 0 x with h | h
  · exact corollary2 h (hfc 0 x) (hgc 0 x) (fun y _ => hf y) (fun y _ => hg y)
  · exact (corollary2 h (hfc x 0) (hgc x 0) (fun y _ => hf y) (fun y _ => hg y)).symm

/-- A function with derivative `0` everywhere is constant. -/
theorem const_of_deriv_zero {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x 0) (x y : ℝ) :
    f x = f y := by
  have h := corollary2_global (d := fun _ => 0) (g := fun _ => 0) hf
    (fun x => hasDeriv_const 0 x)
  linarith [h x, h y]

/-! ## Problem 1: maxima and minima on closed intervals -/

theorem problem1_i :
    IsMaxValueOn (fun x => x ^ 3 - x ^ 2 - 8 * x + 1) (Icc (-2:ℝ) 2) (203 / 27) ∧
      IsMinValueOn (fun x => x ^ 3 - x ^ 2 - 8 * x + 1) (Icc (-2:ℝ) 2) (-11) := by
  refine ⟨⟨⟨-4 / 3, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩,
    ⟨⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩⟩
  · -- `203/27 − f(x) = (x + 4/3)²(11/3 − x)`
    have := mul_nonneg (sq_nonneg (x + 4 / 3)) (show (0:ℝ) ≤ 11 / 3 - x by linarith [hx.2])
    show x ^ 3 - x ^ 2 - 8 * x + 1 ≤ 203 / 27
    nlinarith [this]
  · -- `f(x) + 11 = (x − 2)²(x + 3)`
    have := mul_nonneg (sq_nonneg (x - 2)) (show (0:ℝ) ≤ x + 3 by linarith [hx.1])
    show -11 ≤ x ^ 3 - x ^ 2 - 8 * x + 1
    nlinarith [this]

theorem problem1_ii :
    IsMaxValueOn (fun x => x ^ 5 + x + 1) (Icc (-1:ℝ) 1) 3 ∧
      IsMinValueOn (fun x => x ^ 5 + x + 1) (Icc (-1:ℝ) 1) (-1) := by
  have hmono := (Odd.strictMono_pow (R := ℝ) (show Odd 5 by decide)).monotone
  refine ⟨⟨⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩,
    ⟨⟨-1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩⟩
  · have h5 : x ^ 5 ≤ 1 ^ 5 := hmono hx.2
    show x ^ 5 + x + 1 ≤ 3
    linarith [hx.2, one_pow (M := ℝ) 5]
  · have h5 : (-1) ^ 5 ≤ x ^ 5 := hmono hx.1
    show -1 ≤ x ^ 5 + x + 1
    norm_num at h5
    linarith [hx.1]

theorem problem1_iii :
    IsMaxValueOn (fun x => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Icc (-1/2:ℝ) (1/2)) (43 / 16) ∧
      IsMinValueOn (fun x => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Icc (-1/2:ℝ) (1/2)) 0 := by
  refine ⟨⟨⟨-1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩,
    ⟨⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩⟩
  · have h1 : 0 ≤ x + 1 / 2 := by linarith [hx.1]
    have h2 : 0 ≤ 1 / 2 - x := by linarith [hx.2]
    show 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2 ≤ 43 / 16
    nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h1,
      mul_nonneg (mul_nonneg h1 h2) h2, mul_nonneg h1 (sq_nonneg x),
      mul_nonneg h2 (sq_nonneg x), mul_nonneg (mul_nonneg h1 h2) (sq_nonneg x)]
  · -- `f(x) = x²(3x² − 8x + 6)` and the quadratic has no real roots
    have hq : 0 ≤ 3 * x ^ 2 - 8 * x + 6 := by nlinarith [sq_nonneg (x - 4 / 3)]
    show 0 ≤ 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2
    nlinarith [mul_nonneg (sq_nonneg x) hq]

theorem problem1_iv :
    IsMaxValueOn (fun x => 1 / (x ^ 5 + x + 1)) (Icc (-1/2:ℝ) 1) (32 / 15) ∧
      IsMinValueOn (fun x => 1 / (x ^ 5 + x + 1)) (Icc (-1/2:ℝ) 1) (1 / 3) := by
  have hmono := (Odd.strictMono_pow (R := ℝ) (show Odd 5 by decide)).monotone
  -- the denominator increases from `15/32` to `3`
  have hd : ∀ x ∈ Icc (-1/2 : ℝ) 1, 15 / 32 ≤ x ^ 5 + x + 1 ∧ x ^ 5 + x + 1 ≤ 3 := by
    intro x hx
    have h1 : (-1/2 : ℝ) ^ 5 ≤ x ^ 5 := hmono hx.1
    have h2 : x ^ 5 ≤ 1 ^ 5 := hmono hx.2
    norm_num at h1 h2
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨⟨⟨-1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩,
    ⟨⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩⟩
  · have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 15 / 32) (hd x hx).1
    show 1 / (x ^ 5 + x + 1) ≤ 32 / 15
    norm_num at this ⊢
    linarith
  · have := one_div_le_one_div_of_le (by linarith [(hd x hx).1]) (hd x hx).2
    exact this

theorem problem1_v :
    IsMaxValueOn (fun x => (x + 1) / (x ^ 2 + 1)) (Icc (-1:ℝ) (1/2)) ((1 + √2) / 2) ∧
      IsMinValueOn (fun x => (x + 1) / (x ^ 2 + 1)) (Icc (-1:ℝ) (1/2)) 0 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : √2 < 3 / 2 := by nlinarith
  refine ⟨⟨⟨√2 - 1, ⟨by linarith, by linarith⟩, ?_⟩, fun x hx => ?_⟩,
    ⟨⟨-1, ⟨by norm_num, by norm_num⟩, by norm_num⟩, fun x hx => ?_⟩⟩
  · -- the critical point `−1 + √2`
    show (√2 - 1 + 1) / ((√2 - 1) ^ 2 + 1) = (1 + √2) / 2
    rw [div_eq_div_iff (by nlinarith) (by norm_num)]
    linear_combination (1 - √2) * hs
  · show (x + 1) / (x ^ 2 + 1) ≤ (1 + √2) / 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : (1 + √2) * (x ^ 2 + 1) - (x + 1) * 2 = (1 + √2) * (x - (√2 - 1)) ^ 2 := by
      linear_combination (-√2 + 1 + 2 * x) * hs
    nlinarith [e, mul_nonneg (show (0:ℝ) ≤ 1 + √2 by positivity) (sq_nonneg (x - (√2 - 1)))]
  · exact div_nonneg (by linarith [hx.1]) (by positivity)

/-- (vi): `x/(x² − 1)` has neither a maximum nor a minimum on `[0, 5]`: it is
unbounded in both directions near the pole at `1`. -/
theorem problem1_vi :
    (∀ M : ℝ, ∃ x ∈ Icc (0:ℝ) 5, M < x / (x ^ 2 - 1)) ∧
      (∀ M : ℝ, ∃ x ∈ Icc (0:ℝ) 5, x / (x ^ 2 - 1) < M) := by
  constructor
  · intro M
    set t := 1 / (3 * (|M| + 1)) with ht
    have ht0 : 0 < t := by positivity
    have hMt : |M| * t < 1 / 3 := by
      rw [ht, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ht1 : t ≤ 1 / 3 := by
      rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg M]
    refine ⟨1 + t, ⟨by linarith, by linarith⟩, ?_⟩
    have hden : 0 < (1 + t) ^ 2 - 1 := by nlinarith
    rw [lt_div_iff₀ hden]
    have key : M * ((1 + t) ^ 2 - 1) ≤ |M| * t * (2 + t) := by
      rw [show (1 + t) ^ 2 - 1 = t * (2 + t) by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) ht0.le)
        (by linarith)
    nlinarith [mul_lt_mul_of_pos_right hMt (show 0 < 2 + t by linarith)]
  · intro M
    set t := 1 / (3 * (|M| + 1)) with ht
    have ht0 : 0 < t := by positivity
    have hMt : |M| * t < 1 / 3 := by
      rw [ht, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have ht1 : t ≤ 1 / 3 := by
      rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg M]
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    have hden : (1 - t) ^ 2 - 1 < 0 := by nlinarith
    rw [div_lt_iff_of_neg hden]
    have key : -M * (t * (2 - t)) ≤ |M| * t * (2 - t) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_abs M) ht0.le)
        (by linarith)
    have e : M * ((1 - t) ^ 2 - 1) = -M * (t * (2 - t)) := by ring
    nlinarith [mul_lt_mul_of_pos_right hMt (show 0 < 2 - t by linarith)]

/-! ## Problem 4 -/

/-- (a) `∑ (x − aᵢ)²` is smallest at the mean of the `aᵢ`. -/
theorem problem4_a {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (x : ℝ) :
    ∑ i, ((∑ j, a j) / n - a i) ^ 2 ≤ ∑ i, (x - a i) ^ 2 := by
  set m := (∑ j, a j) / n with hm
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hsum : ∑ i, (m - a i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm, mul_div_cancel₀ _ hn', sub_self]
  have hexp : ∑ i, (x - a i) ^ 2 =
      ∑ i, (m - a i) ^ 2 + 2 * (x - m) * ∑ i, (m - a i) + n * (x - m) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [show (n:ℝ) * (x - m) ^ 2 = ∑ _i : Fin n, (x - m) ^ 2 by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hexp, hsum]
  have : (0:ℝ) ≤ n * (x - m) ^ 2 := by positivity
  linarith

/-- (c) For `a > 0`, the maximum of `1/(1+|x|) + 1/(1+|x−a|)` is `(2+a)/(1+a)`. -/
theorem problem4_c {a : ℝ} (ha : 0 < a) :
    IsMaxValueOn (fun x => 1 / (1 + |x|) + 1 / (1 + |x - a|)) univ ((2 + a) / (1 + a)) := by
  refine ⟨⟨0, trivial, ?_⟩, fun x _ => ?_⟩
  · show 1 / (1 + |(0:ℝ)|) + 1 / (1 + |0 - a|) = (2 + a) / (1 + a)
    rw [abs_zero, zero_sub, abs_neg, abs_of_pos ha]
    field_simp
    ring
  show 1 / (1 + |x|) + 1 / (1 + |x - a|) ≤ (2 + a) / (1 + a)
  have hp1 : 0 < 1 + |x| := by positivity
  have hp2 : 0 < 1 + |x - a| := by positivity
  rw [div_add_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (mul_pos hp1 hp2) (by linarith)]
  rcases le_total x 0 with h0 | h0
  · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith : x - a ≤ 0)]
    nlinarith [mul_nonneg (neg_nonneg.mpr h0) ha.le, mul_nonneg (neg_nonneg.mpr h0) (neg_nonneg.mpr h0)]
  rcases le_total x a with ha' | ha'
  · rw [abs_of_nonneg h0, abs_of_nonpos (by linarith : x - a ≤ 0)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr ha')]
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ x - a)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') ha.le, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr ha')]

/-! ## Problem 6(d): distance from a point to a line -/

theorem problem6_d {A B C x₀ y₀ : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    (∀ x y, A * x + B * y + C = 0 →
      (A * x₀ + B * y₀ + C) ^ 2 / (A ^ 2 + B ^ 2) ≤ (x - x₀) ^ 2 + (y - y₀) ^ 2) ∧
    ∃ x y, A * x + B * y + C = 0 ∧
      (x - x₀) ^ 2 + (y - y₀) ^ 2 = (A * x₀ + B * y₀ + C) ^ 2 / (A ^ 2 + B ^ 2) := by
  have hpos : 0 < A ^ 2 + B ^ 2 := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  constructor
  · intro x y hl
    have e : A * x₀ + B * y₀ + C = -(A * (x - x₀) + B * (y - y₀)) := by linarith
    rw [div_le_iff₀ hpos, e, neg_sq]
    -- Cauchy–Schwarz in the plane
    nlinarith [sq_nonneg (A * (y - y₀) - B * (x - x₀))]
  · set k := (A * x₀ + B * y₀ + C) / (A ^ 2 + B ^ 2) with hk
    refine ⟨x₀ - A * k, y₀ - B * k, ?_, ?_⟩
    · rw [hk]; field_simp; ring
    · rw [hk]; field_simp; ring

/-! ## Problem 7: critical points of `f²` -/

/-- `x` is a critical point of `f²` exactly when `f(x) = 0` or `x` is a critical
point of `f`. -/
theorem problem7 {f : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAtPoint f x d) :
    IsCriticalPoint (fun t => f t ^ 2) x ↔ f x = 0 ∨ d = 0 := by
  have h2 : HasDerivAtPoint (fun t => f t ^ 2) x (2 * f x * d) := by
    have h := Chapter10.theorem4 hd hd
    have he : (fun t => f t * f t) = fun t => f t ^ 2 := by funext t; ring
    rw [he, show d * f x + f x * d = 2 * f x * d by ring] at h
    exact h
  constructor
  · intro hc
    have h0 : (0:ℝ) = 2 * f x * d := deriv_unique hc h2
    have : f x * d = 0 := by linarith
    exact mul_eq_zero.mp this
  · rintro (h | h)
    · have h' := h2; rw [h] at h'
      exact (by simpa using h' : HasDerivAtPoint (fun t => f t ^ 2) x 0)
    · have h' := h2; rw [h] at h'
      exact (by simpa using h' : HasDerivAtPoint (fun t => f t ^ 2) x 0)

/-! ## Problems 9–14: optimization -/

/-- Problem 9: among rectangles of perimeter `p`, the square has the largest area. -/
theorem problem9 {x y p : ℝ} (h : 2 * x + 2 * y = p) :
    x * y ≤ (p / 4) ^ 2 ∧ (x * y = (p / 4) ^ 2 ↔ x = y) := by
  have key : (x - y) ^ 2 = 4 * ((p / 4) ^ 2 - x * y) := by rw [← h]; ring
  refine ⟨by nlinarith [sq_nonneg (x - y)], ⟨fun he => ?_, fun he => ?_⟩⟩
  · rw [he, sub_self, mul_zero] at key
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp key]
  · rw [he] at key ⊢
    simp at key
    linarith

/-- Problem 10: a cylinder of volume `V` has least surface area when its height
is its diameter.  With `r₀` the radius satisfying `V = 2π r₀³`, the surface
`2πr² + 2V/r` is smallest at `r = r₀`, where the height `V/(πr₀²)` is `2r₀`. -/
theorem problem10 {V r₀ r : ℝ} (hr₀ : 0 < r₀) (hV : V = 2 * π * r₀ ^ 3) (hr : 0 < r) :
    2 * π * r₀ ^ 2 + 2 * V / r₀ ≤ 2 * π * r ^ 2 + 2 * V / r ∧ V / (π * r₀ ^ 2) = 2 * r₀ := by
  subst hV
  constructor
  · rw [add_div' _ _ _ hr₀.ne', add_div' _ _ _ hr.ne', div_le_div_iff₀ hr₀ hr]
    -- `r³ − 3r₀²r + 2r₀³ = (r − r₀)²(r + 2r₀)`
    have key : 0 ≤ (r - r₀) ^ 2 * (r + 2 * r₀) := by positivity
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hr₀.le) key]
  · field_simp

/-- Problem 11: rotating a right triangle with hypotenuse `a` about a leg of
length `h` gives a cone of volume `(π/3)(a² − h²)h`, largest when `h = a/√3`. -/
theorem problem11 {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    π / 3 * (a ^ 2 - h ^ 2) * h ≤ π / 3 * (a ^ 2 - (a / √3) ^ 2) * (a / √3) := by
  set s := a / √3 with hs
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  have ha2 : a ^ 2 = 3 * s ^ 2 := by
    rw [hs, div_pow, h3]; ring
  have key : (a ^ 2 - h ^ 2) * h ≤ (a ^ 2 - s ^ 2) * s := by
    rw [ha2]
    nlinarith [mul_nonneg (sq_nonneg (h - s)) (show 0 ≤ h + 2 * s by linarith)]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- Problem 13: a circular-sector garden of area `A` needs least fencing
`2R + Rθ = 2R + 2A/R` when `R = √A`, and then `θ = 2A/R² = 2`. -/
theorem problem13 {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    2 * √A + 2 * A / √A ≤ 2 * R + 2 * A / R ∧ 2 * A / (√A) ^ 2 = 2 := by
  have hs : √A ^ 2 = A := Real.sq_sqrt hA.le
  have hs0 : 0 < √A := Real.sqrt_pos.mpr hA
  constructor
  · rw [add_div' _ _ _ hs0.ne', add_div' _ _ _ hR.ne', div_le_div_iff₀ hs0 hR]
    have h3 : √A ^ 3 = A * √A := by rw [pow_succ, hs]
    nlinarith [mul_nonneg (sq_nonneg (R - √A)) hs0.le, hs, h3]
  · rw [hs]; field_simp

/-- Problem 14: a positive number plus its reciprocal is at least `2`. -/
theorem problem14 {x : ℝ} (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have : x + 1 / x - 2 = (x - 1) ^ 2 / x := by field_simp; ring
  have : 0 ≤ (x - 1) ^ 2 / x := by positivity
  linarith

/-! ## Problem 23: polynomial graphs meet at most `max(m, n)` times -/

theorem problem23_a {p q : Polynomial ℝ} (hpq : p ≠ q) (S : Finset ℝ)
    (hS : ∀ x ∈ S, p.eval x = q.eval x) : S.card ≤ max p.natDegree q.natDegree := by
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  refine le_trans (Polynomial.card_le_degree_of_subset_roots ?_) (Polynomial.natDegree_sub_le p q)
  intro x hx
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, hS x hx, sub_self]

/-! ## Problem 25: bounds from bounds on the derivative -/

theorem problem25_a {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hM : ∀ x ∈ Icc a b, M ≤ f' x) :
    f a + M * (b - a) ≤ f b := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · obtain ⟨ξ, hξ, hfξ⟩ := mvt_of_deriv_Icc h hd
    nlinarith [mul_le_mul_of_nonneg_right (hM ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)]

theorem problem25_b {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hM : ∀ x ∈ Icc a b, f' x ≤ M) :
    f b ≤ f a + M * (b - a) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  · obtain ⟨ξ, hξ, hfξ⟩ := mvt_of_deriv_Icc h hd
    nlinarith [mul_le_mul_of_nonneg_right (hM ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)]

/-- (c): if `|f'| ≤ M` then `|f(b) − f(a)| ≤ M(b − a)`. -/
theorem problem25_c {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hM : ∀ x ∈ Icc a b, |f' x| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  have h1 := problem25_a hab hd (fun x hx => neg_le_of_abs_le (hM x hx))
  have h2 := problem25_b hab hd (fun x hx => le_of_abs_le (hM x hx))
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Problem 27 -/

theorem problem27_a {f g f' g' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : ∀ x, HasDerivAtPoint g x (g' x)) (hlt : ∀ x, g' x < f' x) (heq : f a = g a) :
    (∀ x, a < x → g x < f x) ∧ (∀ x, x < a → f x < g x) := by
  have hd : ∀ x, HasDerivAtPoint (fun t => f t - g t) x (f' x - g' x) :=
    fun x => sub_deriv (hf x) (hg x)
  constructor
  · intro x hx
    obtain ⟨ξ, -, hξ⟩ := mvt_global hd hx
    have : 0 < (f' ξ - g' ξ) * (x - a) := mul_pos (by linarith [hlt ξ]) (by linarith)
    linarith
  · intro x hx
    obtain ⟨ξ, -, hξ⟩ := mvt_global hd hx
    have : 0 < (f' ξ - g' ξ) * (a - x) := mul_pos (by linarith [hlt ξ]) (by linarith)
    linarith

/-- (b): without `f(a) = g(a)` the conclusion fails: `f(x) = x`, `g(x) = 1`. -/
theorem problem27_b :
    (∀ x : ℝ, HasDerivAtPoint (fun x => x) x 1) ∧ (∀ x : ℝ, HasDerivAtPoint (fun _ => (1:ℝ)) x 0) ∧
      ¬ ((1:ℝ) < 1) := by
  exact ⟨Chapter10.theorem2, fun x => hasDeriv_const 1 x, lt_irrefl 1⟩

/-! ## Problem 28: antiderivatives -/

theorem problem28_a {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (Real.sin x)) :
    ∃ c, ∀ x, f x = -Real.cos x + c := by
  have hg : ∀ x, HasDerivAtPoint (fun x => -Real.cos x) x (Real.sin x) := fun x => by
    simpa using neg_deriv (Bridge.hasDeriv_cos x)
  exact ⟨f 0 + Real.cos 0, fun x => by linarith [corollary2_global hf hg x]⟩

/-- Problem 28(b): the functions with `f''(x) = x³` are exactly `x⁵/20 + cx + d`.
(An earlier version had `f'(x) = x³`: the OCR had lost a prime.) -/
theorem problem28_b {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (x ^ 3)) :
    ∃ c d, ∀ x, f x = x ^ 5 / 20 + c * x + d := by
  have hg1 : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 4 / 4) x (x ^ 3) := fun x =>
    Bridge.of_hasDerivAt (((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by norm_num))
  set c := f' 0 with hc
  have e1 : ∀ x, f' x = x ^ 4 / 4 + c := fun x => by
    have := corollary2_global hf' hg1 x; norm_num at this; linarith
  have hg0 : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 5 / 20 + c * x) x (x ^ 4 / 4 + c) :=
    fun x => Bridge.of_hasDerivAt ((((hasDerivAt_pow 5 x).div_const 20).add
      ((hasDerivAt_id' x).const_mul c)).congr_deriv (by norm_num; ring))
  have hf2 : ∀ x, HasDerivAtPoint f x (x ^ 4 / 4 + c) := fun x => e1 x ▸ hf x
  refine ⟨c, f 0, fun x => ?_⟩
  have := corollary2_global hf2 hg0 x
  norm_num at this; linarith

/-- Problem 28(b), conversely: every `x⁵/20 + cx + d` has second derivative `x³`. -/
theorem problem28_b_conv (c d x : ℝ) :
    HasDerivAtPoint (fun x => x ^ 5 / 20 + c * x + d) x (x ^ 4 / 4 + c) ∧
      HasDerivAtPoint (fun x => x ^ 4 / 4 + c) x (x ^ 3) :=
  ⟨Bridge.of_hasDerivAt (((((hasDerivAt_pow 5 x).div_const 20).add
      ((hasDerivAt_id' x).const_mul c)).add_const d).congr_deriv (by norm_num; ring)),
    Bridge.of_hasDerivAt ((((hasDerivAt_pow 4 x).div_const 4).add_const c).congr_deriv
      (by norm_num))⟩

/-- Problem 28(c): the functions with `f'''(x) = x + x²` are exactly
`x⁴/24 + x⁵/60 + ax² + bx + c`.  (An earlier version had `f'(x) = x + x²`: the OCR had
lost two primes.) -/
theorem problem28_c {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hf'' : ∀ x, HasDerivAtPoint f'' x (x + x ^ 2)) :
    ∃ a b c, ∀ x, f x = x ^ 4 / 24 + x ^ 5 / 60 + a * x ^ 2 + b * x + c := by
  have hg2 : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 2 / 2 + x ^ 3 / 3) x (x + x ^ 2) :=
    fun x => Bridge.of_hasDerivAt ((((hasDerivAt_pow 2 x).div_const 2).add
      ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by norm_num))
  set A := f'' 0 with hA
  have e2 : ∀ x, f'' x = x ^ 2 / 2 + x ^ 3 / 3 + A := fun x => by
    have := corollary2_global hf'' hg2 x; norm_num at this; linarith
  have hg1 : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 3 / 6 + x ^ 4 / 12 + A * x) x
      (x ^ 2 / 2 + x ^ 3 / 3 + A) :=
    fun x => Bridge.of_hasDerivAt (((((hasDerivAt_pow 3 x).div_const 6).add
      ((hasDerivAt_pow 4 x).div_const 12)).add ((hasDerivAt_id' x).const_mul A)).congr_deriv
      (by norm_num; ring))
  have hf1 : ∀ x, HasDerivAtPoint f' x (x ^ 2 / 2 + x ^ 3 / 3 + A) := fun x => e2 x ▸ hf' x
  set B := f' 0 with hB
  have e1 : ∀ x, f' x = x ^ 3 / 6 + x ^ 4 / 12 + A * x + B := fun x => by
    have := corollary2_global hf1 hg1 x; norm_num at this; linarith
  have hg0 : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 4 / 24 + x ^ 5 / 60 + A / 2 * x ^ 2 + B * x)
      x (x ^ 3 / 6 + x ^ 4 / 12 + A * x + B) :=
    fun x => Bridge.of_hasDerivAt ((((((hasDerivAt_pow 4 x).div_const 24).add
      ((hasDerivAt_pow 5 x).div_const 60)).add ((hasDerivAt_pow 2 x).const_mul (A / 2))).add
      ((hasDerivAt_id' x).const_mul B)).congr_deriv (by norm_num; ring))
  have hf0 : ∀ x, HasDerivAtPoint f x (x ^ 3 / 6 + x ^ 4 / 12 + A * x + B) :=
    fun x => e1 x ▸ hf x
  refine ⟨A / 2, B, f 0, fun x => ?_⟩
  have := corollary2_global hf0 hg0 x
  norm_num at this; linarith

/-- Problem 28(c), conversely: each such function has `f''' = x + x²`. -/
theorem problem28_c_conv (a b c x : ℝ) :
    HasDerivAtPoint (fun x => x ^ 4 / 24 + x ^ 5 / 60 + a * x ^ 2 + b * x + c) x
        (x ^ 3 / 6 + x ^ 4 / 12 + 2 * a * x + b) ∧
      HasDerivAtPoint (fun x => x ^ 3 / 6 + x ^ 4 / 12 + 2 * a * x + b) x
        (x ^ 2 / 2 + x ^ 3 / 3 + 2 * a) ∧
      HasDerivAtPoint (fun x => x ^ 2 / 2 + x ^ 3 / 3 + 2 * a) x (x + x ^ 2) :=
  ⟨Bridge.of_hasDerivAt (((((((hasDerivAt_pow 4 x).div_const 24).add
      ((hasDerivAt_pow 5 x).div_const 60)).add ((hasDerivAt_pow 2 x).const_mul a)).add
      ((hasDerivAt_id' x).const_mul b)).add_const c).congr_deriv (by norm_num; ring)),
    Bridge.of_hasDerivAt ((((((hasDerivAt_pow 3 x).div_const 6).add
      ((hasDerivAt_pow 4 x).div_const 12)).add
      ((hasDerivAt_id' x).const_mul (2 * a))).add_const b).congr_deriv (by norm_num; ring)),
    Bridge.of_hasDerivAt (((((hasDerivAt_pow 2 x).div_const 2).add
      ((hasDerivAt_pow 3 x).div_const 3)).add_const (2 * a)).congr_deriv (by norm_num))⟩

/-! ## Problem 29: falling bodies -/

/-- (a), (b): if `s'' = −32` then `s(t) = −16t² + v₀t + s₀`. -/
theorem problem29_ab {s v : ℝ → ℝ} (hs : ∀ t, HasDerivAtPoint s t (v t))
    (hv : ∀ t, HasDerivAtPoint v t (-32)) (t : ℝ) : s t = -16 * t ^ 2 + v 0 * t + s 0 := by
  have hlin : ∀ t : ℝ, HasDerivAtPoint (fun t => -32 * t) t ((fun _ => (-32:ℝ)) t) :=
    fun t => by simpa using hasDeriv_linear (-32) 0 t
  have hv' : ∀ t, v t = -32 * t + v 0 := by
    intro t
    have := corollary2_global (d := fun _ => -32) hv hlin t
    simp only [mul_zero, sub_zero] at this
    linarith
  have hq : ∀ t, HasDerivAtPoint (fun t => -16 * t ^ 2 + v 0 * t) t (v t) := by
    intro t
    rw [hv' t]
    exact Bridge.of_hasDerivAt ((((hasDerivAt_pow 2 t).const_mul (-16)).add
      ((hasDerivAt_id' t).const_mul (v 0))).congr_deriv (by norm_num; ring))
  have := corollary2_global hs hq t
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    sub_zero] at this
  linarith

/-- (c): thrown up at speed `v`, a weight rises to `v²/64` at time `v/32`, where
its velocity is `0`; it lands at time `v/16` with velocity `−v`. -/
theorem problem29_c (v : ℝ) :
    (∀ t, -16 * t ^ 2 + v * t ≤ v ^ 2 / 64) ∧ -16 * (v / 32) ^ 2 + v * (v / 32) = v ^ 2 / 64 ∧
      -32 * (v / 32) + v = 0 ∧ -16 * (v / 16) ^ 2 + v * (v / 16) = 0 ∧
      -32 * (v / 16) + v = -v :=
  ⟨fun t => by nlinarith [sq_nonneg (t - v / 32)], by ring, by ring, by ring, by ring⟩

/-! ## Problem 30: the cannon ball -/

/-- (a) The path is a parabola: at time `t` the ball is at horizontal position
`x = (v cos α) t`, and its height is a quadratic function of `x`. -/
theorem problem30_a {v α t : ℝ} (hv : v ≠ 0) (hc : Real.cos α ≠ 0) :
    -16 * t ^ 2 + v * Real.sin α * t =
      -16 / (v * Real.cos α) ^ 2 * (v * Real.cos α * t) ^ 2 +
        Real.sin α / Real.cos α * (v * Real.cos α * t) := by
  field_simp

/-- (b) The ball lands at time `v sin α / 16`, having travelled
`v cos α · v sin α / 16 ≤ v²/32`, with equality at `α = π/4`. -/
theorem problem30_b (v α : ℝ) :
    v * Real.cos α * (v * Real.sin α / 16) ≤ v ^ 2 / 32 ∧
      v * Real.cos (π / 4) * (v * Real.sin (π / 4) / 16) = v ^ 2 / 32 := by
  constructor
  · have h : Real.cos α * Real.sin α ≤ 1 / 2 := by
      nlinarith [sq_nonneg (Real.cos α - Real.sin α), Real.sin_sq_add_cos_sq α]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg v)]
  · rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    linear_combination v ^ 2 / 64 * this

/-! ## Problem 31(b): if `f` and `f'` both have limits at `∞`, then `f' → 0` -/

theorem problem31_b {f f' : ℝ → ℝ} {L M : ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hf : ApproachesAtTop f L) (hf' : ApproachesAtTop f' M) : M = 0 := by
  by_contra hM
  have hMpos : 0 < |M| := abs_pos.mpr hM
  obtain ⟨N₁, hN₁⟩ := hf' (|M| / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hf 1 one_pos
  set u := max N₁ N₂ + 1 with hu
  set T := 4 / |M| with hT
  have hTpos : 0 < T := by positivity
  have hu1 : N₁ < u := by rw [hu]; linarith [le_max_left N₁ N₂]
  have hu2 : N₂ < u := by rw [hu]; linarith [le_max_right N₁ N₂]
  obtain ⟨ξ, hξ, hfξ⟩ := mvt_global hd (show u < u + T by linarith)
  have h1 := hN₂ u hu2
  have h2 := hN₂ (u + T) (by linarith)
  have h3 := hN₁ ξ (by linarith [hξ.1])
  -- far out, `|f'| > |M|/2`, so over a stretch of length `4/|M|` the function
  -- moves by more than `2`, though it stays within `1` of `L`
  have h4 : |M| / 2 < |f' ξ| := by
    have := abs_sub_abs_le_abs_sub M (f' ξ)
    rw [abs_sub_comm] at this
    linarith
  have hMT : |M| / 2 * T = 2 := by rw [hT]; field_simp; ring
  have h5 : 2 < |f (u + T) - f u| := by
    rw [hfξ, show u + T - u = T by ring, abs_mul, abs_of_pos hTpos, ← hMT]
    exact mul_lt_mul_of_pos_right h4 hTpos
  have h6 : |f (u + T) - f u| < 2 := by
    calc |f (u + T) - f u| ≤ |f (u + T) - L| + |L - f u| := abs_sub_le _ _ _
      _ < 1 + 1 := by rw [abs_sub_comm L]; exact add_lt_add h2 h1
      _ = 2 := by norm_num
  linarith

/-! ## Problem 32: the zeros of `f` and `g` separate each other -/

/-- Problem 32 in its usual form, with `fg' − f'g ≠ 0` everywhere.  The book prints the
hypothesis as `fg' − f'g = 0`, together with "`a`, `b` adjacent zeros of `f`" and
"`g(a)`, `g(b)` not both `0`"; that literal statement is also true and is proved as
`problem32_printed` in `Chapter11Audit`. -/
theorem problem32 {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : ∀ x, HasDerivAtPoint g x (g' x)) (hW : ∀ x, f x * g' x - f' x * g x ≠ 0)
    {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) : ∃ x ∈ Ioo a b, g x = 0 := by
  by_contra hno
  -- `g` has no zero on `[a, b]`: not inside by assumption, and not at `a` or `b`
  -- since there `fg' − f'g` would vanish
  have hg0 : ∀ x ∈ Icc a b, g x ≠ 0 := by
    intro x hx hgx
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · rw [← h1] at hgx; exact hW a (by rw [ha, hgx]; ring)
    rcases eq_or_lt_of_le hx.2 with h2 | h2
    · rw [h2] at hgx; exact hW b (by rw [hb, hgx]; ring)
    exact hno ⟨x, ⟨h1, h2⟩, hgx⟩
  -- so Rolle's Theorem applies to `f/g`
  have hq : ∀ x ∈ Icc a b, HasDerivAtPoint (fun t => f t / g t) x
      ((g x * f' x - f x * g' x) / g x ^ 2) :=
    fun x hx => Chapter10.theorem8 (hf x) (hg x) (hg0 x hx)
  obtain ⟨x, hx, hx0⟩ := Chapter11.theorem3 hab
    (fun y hy => Chapter09.theorem1 ⟨_, hq y hy⟩) (fun y hy => hq y ⟨hy.1.le, hy.2.le⟩)
    (show f a / g a = f b / g b by rw [ha, hb, zero_div, zero_div])
  have hgx := hg0 x ⟨hx.1.le, hx.2.le⟩
  have h0 : (g x * f' x - f x * g' x) / g x ^ 2 = 0 := hx0
  rcases div_eq_zero_iff.mp h0 with h | h
  · exact hW x (by linarith)
  · exact hgx ((pow_eq_zero_iff two_ne_zero).mp h)

/-! ## Problems 33 and 34: Lipschitz conditions -/

/-- Problem 33: if `|f(x) − f(y)| ≤ |x − y|ⁿ` with `n > 1`, then `f' = 0`, so
`f` is constant. -/
theorem problem33 {f : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n) (h : ∀ x y, |f x - f y| ≤ |x - y| ^ n)
    (x y : ℝ) : f x = f y := by
  refine const_of_deriv_zero (fun a => ?_) x y
  intro ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun t ht0 ht => ?_⟩
  rw [sub_zero] at ht0 ht
  have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have htε : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
  show |(f (a + t) - f a) / t - 0| < ε
  rw [sub_zero, abs_div, div_lt_iff₀ ht0]
  have h1 := h (a + t) a
  rw [add_sub_cancel_left] at h1
  have h2 : |t| ^ n ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht1.le hn
  have h3 : |t| ^ 2 = |t| * |t| := sq _
  have h4 := mul_lt_mul_of_pos_right htε ht0
  linarith

/-- `f` is **Lipschitz of order `α` at `x`**. -/
def LipschitzAt (f : ℝ → ℝ) (α x : ℝ) : Prop :=
  ∃ C, ∃ δ > 0, ∀ y, |y - x| < δ → |f x - f y| ≤ C * |x - y| ^ α

/-- `C rᵅ` is small for small `r ≥ 0`. -/
theorem rpow_small {C ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → C * r ^ α < ε := by
  have hC' : 0 < |C| + 1 := by positivity
  refine ⟨(ε / (|C| + 1)) ^ α⁻¹, by positivity, fun r hr0 hr => ?_⟩
  have h1 : r ^ α < ((ε / (|C| + 1)) ^ α⁻¹) ^ α := Real.rpow_lt_rpow hr0 hr hα
  rw [Real.rpow_inv_rpow (by positivity) hα.ne'] at h1
  have h2 : C * r ^ α ≤ (|C| + 1) * r ^ α :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.rpow_nonneg hr0 α)
  have h3 : (|C| + 1) * r ^ α < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left h1 hC'
  rw [mul_div_cancel₀ _ hC'.ne'] at h3
  linarith

/-- (a) Lipschitz of positive order at `x` implies continuous at `x`. -/
theorem problem34_a {f : ℝ → ℝ} {α x : ℝ} (hα : 0 < α) (hL : LipschitzAt f α x) :
    ContinuousAtPoint f x := by
  obtain ⟨C, δ₀, hδ₀, hC⟩ := hL
  intro ε hε
  obtain ⟨δ₁, hδ₁, hs⟩ := rpow_small (C := C) hε hα
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy => ?_⟩
  have h1 := hC y (lt_of_lt_of_le hy (min_le_left _ _))
  have h2 := hs |x - y| (abs_nonneg _)
    (by rw [abs_sub_comm]; exact lt_of_lt_of_le hy (min_le_right _ _))
  rw [abs_sub_comm]
  linarith

/-- (b) Lipschitz of positive order on an interval implies uniformly continuous
there. -/
theorem problem34_b {f : ℝ → ℝ} {α C a b : ℝ} (hα : 0 < α)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C * |x - y| ^ α) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ → |f x - f y| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := rpow_small (C := C) hε hα
  exact ⟨δ, hδ, fun x hx y hy hxy => lt_of_le_of_lt (hL x hx y hy) (hs _ (abs_nonneg _) hxy)⟩

/-- (c) Differentiable at `x` implies Lipschitz of order `1` at `x`. -/
theorem problem34_c {f : ℝ → ℝ} {x : ℝ} (hd : DifferentiableAtPoint f x) : LipschitzAt f 1 x := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨δ, hδ, hq⟩ := hd 1 one_pos
  refine ⟨|d| + 1, δ, hδ, fun y hy => ?_⟩
  rw [Real.rpow_one]
  by_cases hyx : y = x
  · rw [hyx]; simp
  · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have h : |(f (x + (y - x)) - f x) / (y - x) - d| < 1 :=
      hq (y - x) (by rw [sub_zero]; exact abs_pos.mpr hne) (by rwa [sub_zero])
    rw [show x + (y - x) = y by ring] at h
    have h2 : |(f y - f x) / (y - x)| < |d| + 1 := by
      have := abs_sub_abs_le_abs_sub ((f y - f x) / (y - x)) d
      linarith
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hne)] at h2
    rw [abs_sub_comm (f x), abs_sub_comm x]
    linarith

/-- ... but not conversely: `|x|` is Lipschitz of order `1` at `0` and not
differentiable there. -/
theorem problem34_c_converse_fails :
    LipschitzAt (fun x => |x|) 1 0 ∧ ¬ DifferentiableAtPoint (fun x => |x|) 0 := by
  refine ⟨⟨1, 1, one_pos, fun y _ => ?_⟩, abs_not_differentiable⟩
  simp

/-- (e) Lipschitz of order `α > 1` on `[a, b]` forces `f` to be constant there. -/
theorem problem34_e {f : ℝ → ℝ} {α C a b : ℝ} (hα : 1 < α)
    (hL : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C * |x - y| ^ α) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  rcases eq_or_lt_of_le (le_trans hx.1 hx.2) with hab | hab
  · have : x = a := le_antisymm (hab ▸ hx.2) hx.1
    rw [this]
  -- the derivative vanishes at every interior point
  have hd0 : ∀ z ∈ Ioo a b, HasDerivAtPoint f z 0 := by
    intro z hz ε hε
    obtain ⟨δ₁, hδ₁, hs⟩ := rpow_small (C := C) hε (show 0 < α - 1 by linarith)
    have hr : 0 < min (z - a) (b - z) := lt_min (by linarith [hz.1]) (by linarith [hz.2])
    refine ⟨min δ₁ (min (z - a) (b - z)), lt_min hδ₁ hr, fun t ht0 ht => ?_⟩
    rw [sub_zero] at ht0 ht
    have ht1 : |t| < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < min (z - a) (b - z) := lt_of_lt_of_le ht (min_le_right _ _)
    have hzt : z + t ∈ Icc a b := by
      have := abs_lt.mp (lt_of_lt_of_le ht2 (min_le_left _ _))
      have := abs_lt.mp (lt_of_lt_of_le ht2 (min_le_right _ _))
      constructor <;> linarith
    have h1 := hL (z + t) hzt z ⟨hz.1.le, hz.2.le⟩
    rw [add_sub_cancel_left] at h1
    show |(f (z + t) - f z) / t - 0| < ε
    rw [sub_zero, abs_div, div_lt_iff₀ ht0]
    have hsplit : |t| ^ α = |t| ^ (α - 1) * |t| := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have := hs |t| (abs_nonneg t) ht1
    rw [hsplit, ← mul_assoc] at h1
    nlinarith [mul_lt_mul_of_pos_right this ht0]
  -- so `f` is constant on the interior, by Corollary 1
  have hint : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, f u = f v := by
    have key : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u ≤ v → f v = f u := by
      intro u hu v hv huv
      refine corollary1 (f' := fun _ => 0) huv (fun y hy => ?_) (fun y hy => ?_) (fun _ _ => rfl)
      · exact Chapter09.theorem1 ⟨0, hd0 y ⟨by linarith [hu.1, hy.1], by linarith [hv.2, hy.2]⟩⟩
      · exact hd0 y ⟨by linarith [hu.1, hy.1], by linarith [hv.2, hy.2]⟩
    intro u hu v hv
    rcases le_total u v with h | h
    · exact (key u hu v hv h).symm
    · exact key v hv u hu h
  set m := (a + b) / 2 with hm
  have hmI : m ∈ Ioo a b := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  -- and the endpoints agree with the interior value, since `C rᵅ → 0`
  have hend : ∀ e ∈ Icc a b, (e = a ∨ e = b) → f e = f m := by
    intro e he hab'
    by_contra hne
    have hgap : 0 < |f e - f m| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hs⟩ := rpow_small (C := C) hgap (show 0 < α by linarith)
    set r := min (δ / 2) ((b - a) / 2) with hr
    have hr0 : 0 < r := lt_min (by linarith) (by linarith)
    have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hrba : r ≤ (b - a) / 2 := min_le_right _ _
    rcases hab' with rfl | rfl
    · have htI : e + r ∈ Ioo e b := ⟨by linarith, by linarith⟩
      have h1 := hL e he (e + r) ⟨by linarith, by linarith⟩
      rw [hint (e + r) htI m hmI, show e - (e + r) = -r by ring, abs_neg,
        abs_of_pos hr0] at h1
      linarith [hs r hr0.le hrδ]
    · have htI : e - r ∈ Ioo a e := ⟨by linarith, by linarith⟩
      have h1 := hL e he (e - r) ⟨by linarith, by linarith⟩
      rw [hint (e - r) htI m hmI, show e - (e - r) = r by ring, abs_of_pos hr0] at h1
      linarith [hs r hr0.le hrδ]
  have hfa := hend a ⟨le_rfl, hab.le⟩ (Or.inl rfl)
  rcases eq_or_lt_of_le hx.1 with h1 | h1
  · rw [h1]
  rcases eq_or_lt_of_le hx.2 with h2 | h2
  · rw [h2, hend b ⟨hab.le, le_rfl⟩ (Or.inr rfl), hfa]
  · rw [hint x ⟨h1, h2⟩ m hmI, hfa]

/-! ## Problem 35 -/

/-- If `a₀/1 + a₁/2 + ⋯ + aₙ/(n+1) = 0`, then `a₀ + a₁x + ⋯ + aₙxⁿ` has a root in
`(0, 1)`: Rolle's Theorem for `∑ aᵢ x^{i+1}/(i+1)`. -/
theorem problem35 {n : ℕ} (a : ℕ → ℝ) (h : ∑ i ∈ Finset.range (n + 1), a i / (i + 1) = 0) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∑ i ∈ Finset.range (n + 1), a i * x ^ i = 0 := by
  have hd : ∀ x : ℝ, HasDerivAtPoint
      (fun x => ∑ i ∈ Finset.range (n + 1), a i * x ^ (i + 1) / (i + 1)) x
      (∑ i ∈ Finset.range (n + 1), a i * x ^ i) := by
    intro x
    apply Bridge.of_hasDerivAt
    refine HasDerivAt.fun_sum (A := fun i x => a i * x ^ (i + 1) / (i + 1)) (fun i _ => ?_)
    have hi : (i:ℝ) + 1 ≠ 0 := by positivity
    refine (((hasDerivAt_pow (i + 1) x).const_mul (a i)).div_const ((i:ℝ) + 1)).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  obtain ⟨x, hx, hx0⟩ := Chapter11.theorem3 (by norm_num : (0:ℝ) < 1)
    (fun y _ => Chapter09.theorem1 ⟨_, hd y⟩) (fun y _ => hd y) (by simp [h])
  exact ⟨x, hx, hx0⟩

/-! ## Problems 36 and 37: uniqueness from Rolle's Theorem -/

/-- Problem 36: `x³ − 3x + m` never has two roots in `[0, 1]`. -/
theorem problem36 (m : ℝ) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hfx : x ^ 3 - 3 * x + m = 0) (hfy : y ^ 3 - 3 * y + m = 0) : x = y := by
  have hd : ∀ t : ℝ, HasDerivAtPoint (fun t => t ^ 3 - 3 * t + m) t (3 * t ^ 2 - 3) :=
    fun t => Bridge.of_hasDerivAt ((((hasDerivAt_pow 3 t).sub
      ((hasDerivAt_id' t).const_mul 3)).add_const m).congr_deriv (by norm_num))
  -- a derivative that vanishes in `(0, 1)` is impossible
  have hno : ∀ ξ : ℝ, 0 < ξ → ξ < 1 → 3 * ξ ^ 2 - 3 ≠ 0 := by
    intro ξ h0 h1 h
    nlinarith [mul_pos h0 (sub_pos.mpr h1)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ξ, hξ, h0⟩ := Chapter11.theorem3 h (fun t _ => Chapter09.theorem1 ⟨_, hd t⟩)
      (fun t _ => hd t) (show x ^ 3 - 3 * x + m = y ^ 3 - 3 * y + m by linarith)
    exact hno ξ (by linarith [hξ.1, hx.1]) (by linarith [hξ.2, hy.2]) h0
  · obtain ⟨ξ, hξ, h0⟩ := Chapter11.theorem3 h (fun t _ => Chapter09.theorem1 ⟨_, hd t⟩)
      (fun t _ => hd t) (show y ^ 3 - 3 * y + m = x ^ 3 - 3 * x + m by linarith)
    exact hno ξ (by linarith [hξ.1, hy.1]) (by linarith [hξ.2, hx.2]) h0

/-- Problem 37: if `f` maps `[0, 1]` to itself and `f' ≠ 1`, then `f` has exactly
one fixed point.  Existence is Problem 7-11; uniqueness is the Mean Value
Theorem. -/
theorem problem37 {f f' : ℝ → ℝ} (hcont : ContinuousOnIcc f 0 1)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAtPoint f x (f' x)) (hne : ∀ x ∈ Ioo (0:ℝ) 1, f' x ≠ 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, f x = x ∧ ∀ y ∈ Icc (0:ℝ) 1, f y = y → y = x := by
  obtain ⟨x, hx, hfx⟩ := Chapter07.problem11 hcont hmaps
  refine ⟨x, hx, hfx, fun y hy hfy => ?_⟩
  by_contra hyx
  rcases lt_or_gt_of_ne hyx with h | h
  · obtain ⟨ξ, hξ, hfξ⟩ := Chapter11.theorem4 h
      (fun t ht => hcont t ⟨le_trans hy.1 ht.1, le_trans ht.2 hx.2⟩)
      (fun t ht => hd t ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
    rw [hfx, hfy, div_self (sub_ne_zero.mpr (ne_of_gt h))] at hfξ
    exact hne ξ ⟨lt_of_le_of_lt hy.1 hξ.1, lt_of_lt_of_le hξ.2 hx.2⟩ hfξ
  · obtain ⟨ξ, hξ, hfξ⟩ := Chapter11.theorem4 h
      (fun t ht => hcont t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩)
      (fun t ht => hd t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
    rw [hfx, hfy, div_self (sub_ne_zero.mpr (ne_of_gt h))] at hfξ
    exact hne ξ ⟨lt_of_le_of_lt hx.1 hξ.1, lt_of_lt_of_le hξ.2 hy.2⟩ hfξ

/-! ## Problem 38(a): `x² = cos x` for exactly two numbers -/

theorem problem38_a : ∃ c > 0, ∀ x : ℝ, x ^ 2 - Real.cos x = 0 ↔ x = c ∨ x = -c := by
  set g : ℝ → ℝ := fun x => x ^ 2 - Real.cos x with hg
  have hd : ∀ x, HasDerivAtPoint g x (2 * x + Real.sin x) := fun x =>
    Bridge.of_hasDerivAt (((hasDerivAt_pow 2 x).sub (Real.hasDerivAt_cos x)).congr_deriv
      (by norm_num))
  -- `g' > 0` on `(0, ∞)`
  have hpos : ∀ x, 0 < x → 0 < 2 * x + Real.sin x := by
    intro x hx
    rcases lt_or_ge x 1 with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin x]
  -- so `g` is increasing on `[0, ∞)`
  have hmono : ∀ u v, 0 ≤ u → u < v → g u < g v := by
    intro u v hu huv
    obtain ⟨ξ, hξ, hgξ⟩ := mvt_global hd huv
    have := mul_pos (hpos ξ (by linarith [hξ.1])) (sub_pos.mpr huv)
    linarith
  -- `g(0) < 0 < g(1)`, so the Intermediate Value Theorem gives a zero in `(0, 1)`
  have hg0 : g 0 < 0 := by simp [hg]
  have hg1 : 0 < g 1 := by
    have : Real.cos 1 < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) (by linarith [Real.pi_gt_three])
        (show (0:ℝ) < 1 by norm_num)
      simpa using this
    simp only [hg]; linarith
  obtain ⟨c, hc, hgc⟩ := Chapter07.theorem4 (by norm_num : (0:ℝ) < 1)
    (fun y _ => Chapter09.theorem1 ⟨_, hd y⟩) ⟨hg0, hg1⟩
  have heven : ∀ x, g (-x) = g x := fun x => by simp [hg]
  refine ⟨c, hc.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- a zero at `x` gives one at `|x|`; uniqueness on `[0, ∞)` forces `|x| = c`
    have hgx : g x = 0 := hx
    have habs : g |x| = 0 := by
      rcases abs_choice x with h | h <;> rw [h]
      · exact hgx
      · rw [heven]; exact hgx
    have : |x| = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmono _ _ (abs_nonneg x) h; linarith
      · have := hmono _ _ hc.1.le h; linarith
    rcases abs_choice x with h | h
    · left; linarith
    · right; linarith
  · rcases hx with rfl | rfl
    · exact hgc
    · show g (-c) = 0
      rw [heven]; exact hgc

/-! ## Problem 39(a): a unit trip in unit time needs acceleration `≥ 4` -/

theorem problem39_a {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h0' : f' 0 = 0) (h1' : f' 1 = 0) : ∃ x ∈ Icc (0:ℝ) 1, 4 ≤ |f'' x| := by
  by_contra hno
  push_neg at hno
  have hb : ∀ x ∈ Icc (0:ℝ) 1, -4 < f'' x ∧ f'' x < 4 := fun x hx => abs_lt.mp (hno x hx)
  -- on `[0, 1/2]`, `f' < 4x`, so `2x² − f` increases and `f(1/2) < 1/2`
  have hleft : f (1 / 2) < 1 / 2 := by
    have hq : ∀ x, HasDerivAtPoint (fun t => 2 * t ^ 2 - f t) x (4 * x - f' x) := fun x =>
      sub_deriv (Bridge.of_hasDerivAt (((hasDerivAt_pow 2 x).const_mul 2).congr_deriv
        (by norm_num; ring))) (hf x)
    obtain ⟨ξ, hξ, hqξ⟩ := mvt_global hq (show (0:ℝ) < 1 / 2 by norm_num)
    obtain ⟨ζ, hζ, hfζ⟩ := mvt_global hf' hξ.1
    have hζb := (hb ζ ⟨by linarith [hζ.1], by linarith [hζ.2, hξ.2]⟩).2
    have := mul_lt_mul_of_pos_right hζb hξ.1
    rw [h0'] at hfζ
    rw [h0] at hqξ
    nlinarith
  -- on `[1/2, 1]`, `f' < 4(1 − x)`, so `f + 2(1 − x)²` decreases and `f(1/2) > 1/2`
  have hright : 1 / 2 < f (1 / 2) := by
    have hq : ∀ x, HasDerivAtPoint (fun t => f t + 2 * (1 - t) ^ 2) x (f' x + -4 * (1 - x)) :=
      fun x => Chapter10.theorem3 (hf x) (Bridge.of_hasDerivAt
        ((((hasDerivAt_id' x).const_sub 1).pow 2).const_mul 2 |>.congr_deriv (by norm_num; ring)))
    obtain ⟨ξ, hξ, hqξ⟩ := mvt_global hq (show (1:ℝ) / 2 < 1 by norm_num)
    obtain ⟨ζ, hζ, hfζ⟩ := mvt_global hf' hξ.2
    have hζb := (hb ζ ⟨by linarith [hζ.1, hξ.1], by linarith [hζ.2]⟩).1
    have := mul_lt_mul_of_pos_right (show -f'' ζ < 4 by linarith) (sub_pos.mpr hξ.2)
    rw [h1'] at hfζ
    rw [h1] at hqξ
    nlinarith
  linarith

/-! ## Problem 40: `f' = 1/x` and `f(1) = 0` force `f(xy) = f(x) + f(y)` -/

theorem problem40 {f : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAtPoint f x (1 / x)) (h1 : f 1 = 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f (x * y) = f x + f y := by
  -- `g(t) = f(ty)` also has derivative `1/t`
  have hg : ∀ t, 0 < t → HasDerivAtPoint (fun t => f (t * y)) t (1 / t) := by
    intro t ht
    have hlin : HasDerivAtPoint (fun t => t * y) t y :=
      Bridge.of_hasDerivAt (((hasDerivAt_id' t).mul_const y).congr_deriv (one_mul y))
    have hc := Chapter10.theorem9 hlin (hd (t * y) (mul_pos ht hy))
    rw [show 1 / (t * y) * y = 1 / t by field_simp] at hc
    exact hc
  have hcf : ∀ a b, 0 < a → ContinuousOnIcc f a b :=
    fun a b ha z hz => Chapter09.theorem1 ⟨_, hd z (lt_of_lt_of_le ha hz.1)⟩
  have hcg : ∀ a b, 0 < a → ContinuousOnIcc (fun t => f (t * y)) a b :=
    fun a b ha z hz => Chapter09.theorem1 ⟨_, hg z (lt_of_lt_of_le ha hz.1)⟩
  -- so `g − f` is constant on `(0, ∞)`, equal to its value `f(y)` at `1`
  have key : f (x * y) - f x = f (1 * y) - f 1 := by
    rcases le_total 1 x with h | h
    · exact corollary2 (f' := fun t => 1 / t) h (hcg 1 x one_pos) (hcf 1 x one_pos)
        (fun t ht => hg t (by linarith [ht.1])) (fun t ht => hd t (by linarith [ht.1]))
    · exact (corollary2 (f' := fun t => 1 / t) h (hcg x 1 hx) (hcf x 1 hx)
        (fun t ht => hg t (by linarith [ht.1])) (fun t ht => hd t (by linarith [ht.1]))).symm
  rw [one_mul, h1] at key
  linarith

/-! ## Problem 41 -/

/-- If `f'' + f'g − f = 0`, then `f` cannot have a positive maximum strictly
between two zeros: there `f' = 0` and `f'' ≤ 0` (Theorem 6), while the equation
says `f'' = f > 0`. -/
theorem problem41_aux {f f' f'' g : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (heq : ∀ x, f'' x + f' x * g x - f x = 0)
    {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) : ∀ x ∈ Icc a b, f x ≤ 0 := by
  obtain ⟨M, hM, hmax⟩ := Chapter07.theorem3 hab.le (fun z _ => Chapter09.theorem1 ⟨_, hf z⟩)
  intro x hx
  by_contra hpos
  push_neg at hpos
  have hfM : 0 < f M := lt_of_lt_of_le hpos (hmax x hx)
  -- the maximum is interior
  have hMa : a < M := lt_of_le_of_ne hM.1 (fun h => by rw [← h, ha] at hfM; exact lt_irrefl 0 hfM)
  have hMb : M < b := lt_of_le_of_ne hM.2 (fun h => by rw [h, hb] at hfM; exact lt_irrefl 0 hfM)
  have hcrit : f' M = 0 :=
    Chapter11.theorem1_max ⟨hMa, hMb⟩ (fun y hy => hmax y ⟨hy.1.le, hy.2.le⟩) (hf M)
  set r := min (M - a) (b - M) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hloc : IsLocalMaxPoint f univ M := by
    refine ⟨r, hr0, ⟨trivial, ⟨by linarith, by linarith⟩⟩, fun y hy => hmax y ⟨?_, ?_⟩⟩
    · linarith [hy.2.1, min_le_left (M - a) (b - M)]
    · linarith [hy.2.2, min_le_right (M - a) (b - M)]
  have h6 := theorem6_max (δ₀ := 1) one_pos (fun z _ => hf z) (hf' M) hloc
  have := heq M
  rw [hcrit, zero_mul, add_zero] at this
  linarith

theorem problem41 {f f' f'' g : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (heq : ∀ x, f'' x + f' x * g x - f x = 0)
    {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  have h1 := problem41_aux hf hf' heq hab ha hb x hx
  -- `−f` satisfies the same equation
  have h2 := problem41_aux (f := fun t => -f t) (f' := fun t => -f' t) (f'' := fun t => -f'' t)
    (fun z => neg_deriv (hf z)) (fun z => neg_deriv (hf' z))
    (fun z => by show -f'' z + -f' z * g z - -f z = 0; linarith [heq z]) hab (by simp [ha]) (by simp [hb]) x hx
  have h2' : -f x ≤ 0 := h2
  linarith

/-! ## Problem 42: `n + 1` zeros of `f` give a zero of `f⁽ⁿ⁾` -/

/-- `D k` is the `k`-th derivative of `D 0 = f`. -/
theorem problem42 {n : ℕ} {D : ℕ → ℝ → ℝ}
    (hD : ∀ k < n, ∀ x, HasDerivAtPoint (D k) x (D (k + 1) x))
    {x : ℕ → ℝ} (hmono : ∀ i < n, x i < x (i + 1)) (hzero : ∀ i ≤ n, D 0 (x i) = 0) :
    ∃ c, D n c = 0 := by
  -- for each `k ≤ n`, `D k` has `n − k + 1` increasing zeros
  have key : ∀ k ≤ n, ∃ y : ℕ → ℝ, (∀ i < n - k, y i < y (i + 1)) ∧
      ∀ i ≤ n - k, D k (y i) = 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨x, by simpa using hmono, by simpa using hzero⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy, hy0⟩ := ih (by omega)
      have hk' : k < n := by omega
      -- Rolle between consecutive zeros
      have hrolle : ∀ i < n - k, ∃ z ∈ Ioo (y i) (y (i + 1)), D (k + 1) z = 0 := by
        intro i hi
        exact Chapter11.theorem3 (hy i hi) (fun t _ => Chapter09.theorem1 ⟨_, hD k hk' t⟩)
          (fun t _ => hD k hk' t) (by rw [hy0 i (by omega), hy0 (i + 1) (by omega)])
      choose! z hz hz0 using hrolle
      refine ⟨z, fun i hi => ?_, fun i hi => hz0 i (by omega)⟩
      have h1 := (hz i (by omega)).2
      have h2 := (hz (i + 1) (by omega)).1
      linarith
  obtain ⟨y, -, hy0⟩ := key n le_rfl
  exact ⟨y 0, hy0 0 (by omega)⟩

/-! ## Problem 8: the shortest path via the horizontal axis -/

/-- The path from `(0, a)` to `(x, 0)` to `(1, b)` has length at least
`√((a+b)² + 1)`, with equality at `x = a/(a+b)`, the point where the two angles
with the axis are equal (`x/a = (1−x)/b`). -/
theorem problem8 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    √((a + b) ^ 2 + 1) ≤ √(a ^ 2 + x ^ 2) + √(b ^ 2 + (1 - x) ^ 2) ∧
      √(a ^ 2 + (a / (a + b)) ^ 2) + √(b ^ 2 + (1 - a / (a + b)) ^ 2) = √((a + b) ^ 2 + 1) := by
  constructor
  · set A := a ^ 2 + x ^ 2
    set B := b ^ 2 + (1 - x) ^ 2
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    -- Cauchy–Schwarz: `(ab + x(1−x))² ≤ AB`
    have hAB : (a * b + x * (1 - x)) ^ 2 ≤ A * B := by
      nlinarith [sq_nonneg (a * (1 - x) - b * x)]
    have hsq : a * b + x * (1 - x) ≤ √A * √B := by
      rw [← Real.sqrt_mul hA]
      calc a * b + x * (1 - x) ≤ |a * b + x * (1 - x)| := le_abs_self _
        _ = √((a * b + x * (1 - x)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ √(A * B) := Real.sqrt_le_sqrt hAB
    rw [Real.sqrt_le_left (by positivity)]
    have e : (√A + √B) ^ 2 = A + B + 2 * (√A * √B) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    rw [e]
    nlinarith
  · set S := (a + b) ^ 2 + 1
    have hS : 0 ≤ S := by positivity
    have hab : 0 < a + b := by linarith
    have h1 : √(a ^ 2 + (a / (a + b)) ^ 2) = a / (a + b) * √S := by
      rw [show a ^ 2 + (a / (a + b)) ^ 2 = (a / (a + b) * √S) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hS]; field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    have h2 : √(b ^ 2 + (1 - a / (a + b)) ^ 2) = b / (a + b) * √S := by
      rw [show b ^ 2 + (1 - a / (a + b)) ^ 2 = (b / (a + b) * √S) ^ 2 by
        rw [mul_pow, Real.sq_sqrt hS]; field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h1, h2, ← add_mul, ← add_div, div_self hab.ne', one_mul]

/-! ## Problem 44: `1/9 < √66 − 8 < 1/8`, by the Mean Value Theorem -/

theorem problem44 : 1 / 9 < √66 - 8 ∧ √66 - 8 < 1 / 8 := by
  have hd : ∀ x ∈ Icc (64:ℝ) 66, HasDerivAtPoint Real.sqrt x (1 / (2 * √x)) :=
    fun x hx => Bridge.of_hasDerivAt (Real.hasDerivAt_sqrt (by linarith [hx.1]))
  obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc (by norm_num : (64:ℝ) < 66) hd
  have h64 : √64 = 8 := by
    rw [show (64:ℝ) = 8 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h81 : √81 = 9 := by
    rw [show (81:ℝ) = 9 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  -- `8 < √ξ < 9`
  have hs1 : 8 < √ξ := by rw [← h64]; exact Real.sqrt_lt_sqrt (by norm_num) hξ.1
  have hs2 : √ξ < 9 := by
    rw [← h81]; exact Real.sqrt_lt_sqrt (by linarith [hξ.1]) (by linarith [hξ.2])
  -- `√66 − 8 = 1/√ξ`
  have e : √66 - 8 = 1 / √ξ := by
    rw [← h64, h]; field_simp; norm_num
  rw [e]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-! ## Problem 45: the Mean Value Theorem with one-sided limits at the ends -/

theorem problem45 {f f' : ℝ → ℝ} {a b A B : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hA : ApproachesAbove f a A) (hB : ApproachesBelow f b B) :
    ∃ x ∈ Ioo a b, f' x = (B - A) / (b - a) := by
  -- extend `f` by the limits: `A` on `(−∞, a]`, `B` on `[b, ∞)`
  set F : ℝ → ℝ := fun x => if x ≤ a then A else if b ≤ x then B else f x with hF
  have hFin : ∀ x ∈ Ioo a b, F x = f x := fun x hx => by
    simp only [hF, if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.2)]
  -- near an interior point, `F` and `f` agree
  have hFd : ∀ x ∈ Ioo a b, HasDerivAtPoint F x (f' x) := by
    intro x hx
    have hr : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    refine Chapter05.problem11 hr (fun h hh0 hh => ?_) (hd x hx)
    rw [sub_zero] at hh
    have h1 := abs_lt.mp (lt_of_lt_of_le hh (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le hh (min_le_right _ _))
    show (f (x + h) - f x) / h = (F (x + h) - F x) / h
    rw [hFin x hx, hFin (x + h) ⟨by linarith, by linarith⟩]
  have hFc : ContinuousOnIcc F a b := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hxa | h1
    · -- at `a`: constant on the left, `f → A` on the right
      rw [← hxa]
      intro ε hε
      obtain ⟨δ, hδ, hδA⟩ := hA ε hε
      refine ⟨min δ (b - a), lt_min hδ (by linarith), fun y hy => ?_⟩
      have hFa : F a = A := by simp [hF]
      rw [hFa]
      rcases le_or_gt y a with hyx | hyx
      · simp [hF, hyx, hε]
      · have hy2 := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))
        rw [hFin y ⟨hyx, by linarith⟩]
        exact hδA y (by linarith) (by
          have := lt_of_lt_of_le hy (min_le_left _ _)
          rw [abs_of_pos (by linarith)] at this; exact this)
    rcases eq_or_lt_of_le hx.2 with hxb | h2
    · rw [hxb]
      intro ε hε
      obtain ⟨δ, hδ, hδB⟩ := hB ε hε
      refine ⟨min δ (b - a), lt_min hδ (by linarith), fun y hy => ?_⟩
      have hFb : F b = B := by simp [hF, not_le.mpr hab]
      rw [hFb]
      rcases le_or_gt b y with hyx | hyx
      · simp [hF, hyx, not_le.mpr (lt_of_lt_of_le hab hyx), hε]
      · have hy2 := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))
        rw [hFin y ⟨by linarith, hyx⟩]
        exact hδB y (by linarith) (by
          have := lt_of_lt_of_le hy (min_le_left _ _)
          rw [abs_of_neg (by linarith)] at this; linarith)
    · exact Chapter09.theorem1 ⟨_, hFd x ⟨h1, h2⟩⟩
  obtain ⟨x, hx, hFx⟩ := Chapter11.theorem4 hab hFc hFd
  have hFa : F a = A := by simp [hF]
  have hFb : F b = B := by simp [hF, not_le.mpr hab]
  exact ⟨x, hx, by rw [hFx, hFa, hFb]⟩

/-! ## Problems 46 and 47: variations on the Cauchy Mean Value Theorem -/

theorem problem46 {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIcc f a b) (hgc : ContinuousOnIcc g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (g' x))
    (hgab : g b ≠ g a) (hne : ∀ x ∈ Ioo a b, ¬ (f' x = 0 ∧ g' x = 0)) :
    ∃ x ∈ Ioo a b, (f b - f a) / (g b - g a) = f' x / g' x := by
  obtain ⟨x, hx, h⟩ := theorem8 hab hfc hgc hfd hgd
  have hg' : g' x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact hgab (sub_eq_zero.mp h1)
    · exact hne x hx ⟨h1, h0⟩
  refine ⟨x, hx, ?_⟩
  rw [div_eq_div_iff (sub_ne_zero.mpr hgab) hg']
  linear_combination h

theorem problem47 {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIcc f a b) (hgc : ContinuousOnIcc g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (g' x)) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    ∃ x ∈ Ioo a b, f' x / g' x = (f x - f a) / (g b - g x) := by
  -- "multiply out": Rolle for `(f(x) − f(a))(g(b) − g(x))`
  have hc : ContinuousOnIcc (fun x => (f x - f a) * (g b - g x)) a b := fun y hy =>
    theorem1_mul (sub_continuousOnIcc hfc (fun z _ => const_continuous (f a) z) y hy)
      (sub_continuousOnIcc (fun z _ => const_continuous (g b) z) hgc y hy)
  have hd : ∀ x ∈ Ioo a b, HasDerivAtPoint (fun x => (f x - f a) * (g b - g x)) x
      ((fun x => (f' x - 0) * (g b - g x) + (f x - f a) * (0 - g' x)) x) := fun x hx =>
    Chapter10.theorem4 (sub_deriv (hfd x hx) (hasDeriv_const (f a) x))
      (sub_deriv (hasDeriv_const (g b) x) (hgd x hx))
  obtain ⟨x, hx, h0⟩ := Chapter11.theorem3 hab hc hd
    (show (f a - f a) * (g b - g a) = (f b - f a) * (g b - g b) by ring)
  have h0' : (f' x - 0) * (g b - g x) + (f x - f a) * (0 - g' x) = 0 := h0
  -- `g(x) ≠ g(b)`, or Rolle would give a zero of `g'` in `(x, b)`
  have hgx : g b - g x ≠ 0 := by
    intro h
    obtain ⟨y, hy, hy0⟩ := Chapter11.theorem3 hx.2
      (fun z hz => hgc z ⟨by linarith [hx.1, hz.1], hz.2⟩)
      (fun z hz => hgd z ⟨by linarith [hx.1, hz.1], hz.2⟩) (by linarith)
    exact hg' y ⟨by linarith [hx.1, hy.1], hy.2⟩ hy0
  refine ⟨x, hx, ?_⟩
  rw [div_eq_div_iff (hg' x hx) hgx]
  linear_combination h0'

/-! ## Problems 48–50: l'Hôpital's Rule in use -/

/-- A function continuous at `a` (in Mathlib's sense) approaches its value. -/
theorem limit_of_continuousAt {f : ℝ → ℝ} {a l : ℝ} (hc : ContinuousAt f a) (hl : f a = l) :
    ApproachesLimit f a l := by
  rw [← hl]; exact (continuousAtPoint_iff f a).mp (Bridge.of_continuousAt hc)

/-- Problem 48: the limit is `−4`, and the second use of l'Hôpital's Rule was
illegitimate because `2x − 3 → −1`, not `0`. -/
theorem problem48 :
    ApproachesLimit (fun x => (x ^ 3 + x - 2) / (x ^ 2 - 3 * x + 2)) 1 (-4) ∧
      ApproachesLimit (fun x => 2 * x - 3) 1 (-1) ∧ ¬ ApproachesLimit (fun x => 2 * x - 3) 1 0 := by
  have hlin : ApproachesLimit (fun x : ℝ => 2 * x - 3) 1 (-1) :=
    limit_of_continuousAt (by fun_prop) (by norm_num)
  refine ⟨?_, hlin, fun h0 => by linarith [Chapter05.theorem1 hlin h0]⟩
  -- away from `1`, the quotient is `(x² + x + 2)/(x − 2)`
  have hq : ApproachesLimit (fun x : ℝ => (x ^ 2 + x + 2) / (x - 2)) 1 (-4) :=
    limit_of_continuousAt (by fun_prop (disch := norm_num)) (by norm_num)
  refine Chapter05.problem11 (by norm_num : (0:ℝ) < 1 / 2) (fun x hx0 hx => ?_) hq
  have hx1 : x - 1 ≠ 0 := abs_pos.mp hx0
  have hx2 : x - 2 ≠ 0 := by
    intro h; rw [show x - 1 = 1 + (x - 2) by ring, h, add_zero, abs_one] at hx; norm_num at hx
  have hden : x ^ 2 - 3 * x + 2 ≠ 0 := by
    rw [show x ^ 2 - 3 * x + 2 = (x - 1) * (x - 2) by ring]; exact mul_ne_zero hx1 hx2
  rw [div_eq_div_iff hx2 hden]
  ring

/-- `sin x / x → 1`, itself an application of l'Hôpital's Rule. -/
theorem sin_div_limit : ApproachesLimit (fun x => Real.sin x / x) 0 1 := by
  refine theorem9 (f' := Real.cos) (g' := fun _ => 1) (δ₀ := 1) one_pos
    (limit_of_continuousAt (by fun_prop) (by simp))
    (limit_of_continuousAt (by fun_prop) rfl)
    (fun x _ _ => Bridge.hasDeriv_sin x) (fun x _ _ => Chapter10.theorem2 x)
    (fun _ _ _ => one_ne_zero) ?_
  simpa using limit_of_continuousAt (f := Real.cos) (a := 0) (by fun_prop) Real.cos_zero

/-- Problem 49(i): `x / tan x → 1`. -/
theorem problem49_i : ApproachesLimit (fun x => x / Real.tan x) 0 1 := by
  have hcos : ∀ x : ℝ, |x - 0| < 1 → Real.cos x ≠ 0 := by
    intro x hx
    rw [sub_zero, abs_lt] at hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'
  refine theorem9 (f' := fun _ => 1) (g' := fun x => 1 / Real.cos x ^ 2) (δ₀ := 1) one_pos
    (limit_of_continuousAt (by fun_prop) rfl)
    (limit_of_continuousAt (Real.continuousAt_tan.mpr (by simp)) (by simp))
    (fun x _ _ => Chapter10.theorem2 x)
    (fun x _ hx => Bridge.of_hasDerivAt (Real.hasDerivAt_tan (hcos x hx)))
    (fun x _ hx => by simp [hcos x hx]) ?_
  -- `1 / (1 / cos² x) = cos² x → 1`
  have hc : ApproachesLimit (fun x => Real.cos x ^ 2) 0 1 :=
    limit_of_continuousAt (by fun_prop) (by simp)
  refine Chapter05.problem11 one_pos (fun x _ hx => ?_) hc
  show Real.cos x ^ 2 = 1 / (1 / Real.cos x ^ 2)
  rw [one_div_one_div]

/-- Problem 49(ii): `(cos² x − 1)/x² → −1`. -/
theorem problem49_ii : ApproachesLimit (fun x => (Real.cos x ^ 2 - 1) / x ^ 2) 0 (-1) := by
  refine theorem9 (f' := fun x => -2 * Real.cos x * Real.sin x) (g' := fun x => 2 * x)
    (δ₀ := 1) one_pos
    (limit_of_continuousAt (by fun_prop) (by simp))
    (limit_of_continuousAt (by fun_prop) (by simp))
    (fun x _ _ => Bridge.of_hasDerivAt ((((Real.hasDerivAt_cos x).pow 2).sub_const 1).congr_deriv
      (by norm_num <;> ring)))
    (fun x _ _ => Bridge.of_hasDerivAt ((hasDerivAt_pow 2 x).congr_deriv (by simp)))
    (fun x hx _ => by rw [sub_zero] at hx; exact mul_ne_zero two_ne_zero (abs_pos.mp hx)) ?_
  -- `−2 cos x sin x / 2x = −cos x · (sin x / x) → −1`
  have h := Chapter05.theorem2_mul (limit_of_continuousAt (f := fun x => -Real.cos x) (a := 0)
    (l := -1) (by fun_prop) (by simp)) sin_div_limit
  rw [show (-1 : ℝ) * 1 = -1 by norm_num] at h
  refine Chapter05.problem11 one_pos (fun x hx0 _ => ?_) h
  have hx : x ≠ 0 := by rw [sub_zero] at hx0; exact abs_pos.mp hx0
  show -Real.cos x * (Real.sin x / x) = -2 * Real.cos x * Real.sin x / (2 * x)
  field_simp

/-- Problem 50: if `g(0) = g'(0) = 0` and `g''(0) = 17`, then `f(x) = g(x)/x`
(with `f(0) = 0`) has `f'(0) = 17/2`. -/
theorem problem50 {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAtPoint g x (g' x)) (hg0 : g 0 = 0)
    (hg'0 : g' 0 = 0) (hg'' : HasDerivAtPoint g' 0 17) :
    HasDerivAtPoint (fun x => if x = 0 then 0 else g x / x) 0 (17 / 2) := by
  -- `g'(h)/h → g''(0) = 17`, hence `g'(h)/(2h) → 17/2`
  have h1 : ApproachesLimit (fun h => g' h / h) 0 17 := by
    refine Chapter05.problem11 one_pos (fun h _ _ => ?_) hg''
    show (g' (0 + h) - g' 0) / h = g' h / h
    rw [zero_add, hg'0, sub_zero]
  have h2 := Chapter05.theorem2_mul h1 (const_approaches (1 / 2) 0)
  rw [show (17:ℝ) * (1 / 2) = 17 / 2 by norm_num] at h2
  have h3 : ApproachesLimit (fun h => g' h / (2 * h)) 0 (17 / 2) := by
    refine Chapter05.problem11 one_pos (fun h _ _ => ?_) h2
    show g' h / h * (1 / 2) = g' h / (2 * h)
    ring
  -- so, by l'Hôpital, `g(h)/h² → 17/2`
  have hlim : ApproachesLimit (fun h => g h / h ^ 2) 0 (17 / 2) := by
    refine theorem9 (f' := g') (g' := fun h => 2 * h) (δ₀ := 1) one_pos ?_
      (limit_of_continuousAt (by fun_prop) (by simp)) (fun x _ _ => hg x)
      (fun x _ _ => Bridge.of_hasDerivAt ((hasDerivAt_pow 2 x).congr_deriv (by simp)))
      (fun x hx _ => by rw [sub_zero] at hx; exact mul_ne_zero two_ne_zero (abs_pos.mp hx)) h3
    have := (continuousAtPoint_iff g 0).mp (Chapter09.theorem1 ⟨_, hg 0⟩)
    rwa [hg0] at this
  -- and that is the difference quotient of `f` at `0`
  refine Chapter05.problem11 one_pos (fun h hh0 _ => ?_) hlim
  have hh : h ≠ 0 := by rw [sub_zero] at hh0; exact abs_pos.mp hh0
  show g h / h ^ 2 = ((if 0 + h = 0 then 0 else g (0 + h) / (0 + h)) -
    (if (0:ℝ) = 0 then 0 else g 0 / 0)) / h
  rw [zero_add, if_neg hh, if_pos rfl, sub_zero]
  field_simp

/-! ## Problem 54: Darboux's Theorem -/

/-- (a) A minimum at the left end forces `f'(a) ≥ 0`. -/
theorem problem54_a_left {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hda : HasDerivAtPoint f a (f' a)) (hmin : ∀ x ∈ Icc a b, f a ≤ f x) : 0 ≤ f' a := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hq⟩ := hda (-f' a) (by linarith)
  have hh0 : 0 < min (δ / 2) (b - a) := lt_min (by linarith) (by linarith)
  set h := min (δ / 2) (b - a) with hh
  have q : |(f (a + h) - f a) / h - f' a| < -f' a :=
    hq h (by rw [sub_zero, abs_of_pos hh0]; exact hh0)
      (by rw [sub_zero, abs_of_pos hh0]; linarith [min_le_left (δ / 2) (b - a)])
  have hlt : (f (a + h) - f a) / h < 0 := by linarith [(abs_lt.mp q).2]
  have hge : f a ≤ f (a + h) := hmin (a + h) ⟨by linarith, by linarith [min_le_right (δ / 2) (b - a)]⟩
  have : 0 ≤ (f (a + h) - f a) / h := div_nonneg (by linarith) hh0.le
  linarith

/-- ... and a minimum at the right end forces `f'(b) ≤ 0`. -/
theorem problem54_a_right {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdb : HasDerivAtPoint f b (f' b)) (hmin : ∀ x ∈ Icc a b, f b ≤ f x) : f' b ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  obtain ⟨δ, hδ, hq⟩ := hdb (f' b) hpos
  have hh0 : 0 < min (δ / 2) (b - a) := lt_min (by linarith) (by linarith)
  set h := min (δ / 2) (b - a) with hh
  have q : |(f (b + -h) - f b) / -h - f' b| < f' b :=
    hq (-h) (by rw [sub_zero, abs_neg, abs_of_pos hh0]; exact hh0)
      (by rw [sub_zero, abs_neg, abs_of_pos hh0]; linarith [min_le_left (δ / 2) (b - a)])
  have hlt : 0 < (f (b + -h) - f b) / -h := by linarith [(abs_lt.mp q).1]
  have hge : f b ≤ f (b + -h) :=
    hmin (b + -h) ⟨by linarith [min_le_right (δ / 2) (b - a)], by linarith⟩
  have : (f (b + -h) - f b) / -h ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- (b) If `f'(a) < 0 < f'(b)`, then `f'` vanishes somewhere in `(a, b)`. -/
theorem problem54_b {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (ha : f' a < 0) (hb : 0 < f' b) :
    ∃ x ∈ Ioo a b, f' x = 0 := by
  obtain ⟨m, hm, hmin⟩ := Chapter07.theorem7 hab.le
    (fun x hx => Chapter09.theorem1 ⟨_, hd x hx⟩)
  have hma : m ≠ a := fun h => by
    rw [h] at hmin; linarith [problem54_a_left hab (hd a ⟨le_rfl, hab.le⟩) hmin]
  have hmb : m ≠ b := fun h => by
    rw [h] at hmin; linarith [problem54_a_right hab (hd b ⟨hab.le, le_rfl⟩) hmin]
  have hmI : m ∈ Ioo a b := ⟨lt_of_le_of_ne hm.1 (Ne.symm hma), lt_of_le_of_ne hm.2 hmb⟩
  exact ⟨m, hmI, Chapter11.theorem1_min hmI (fun y hy => hmin y ⟨hy.1.le, hy.2.le⟩) (hd m hm)⟩

/-- (c) **Darboux's Theorem**: a derivative has the intermediate value property. -/
theorem problem54_c {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc : f' a < c ∧ c < f' b) :
    ∃ x ∈ Ioo a b, f' x = c := by
  obtain ⟨x, hx, h⟩ := problem54_b (f := fun t => f t - c * t) (f' := fun t => f' t - c) hab
    (fun x hx => by simpa using sub_deriv (hd x hx) (hasDeriv_linear c 0 x))
    (show f' a - c < 0 by linarith [hc.1]) (show 0 < f' b - c by linarith [hc.2])
  have h' : f' x - c = 0 := h
  exact ⟨x, hx, by linarith⟩

/-! ## Problem 55(a): one-sided limits of `f'` must agree with `f'(a)` -/

theorem problem55_a {f f' : ℝ → ℝ} {a L M δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ x, |x - a| < δ₀ → HasDerivAtPoint f x (f' x))
    (hL : ApproachesAbove f' a L) (hM : ApproachesBelow f' a M) : L = f' a ∧ M = f' a := by
  have hda := hd a (by rw [sub_self, abs_zero]; exact hδ₀)
  have hbetween : ∀ t ∈ Icc (a - δ₀ / 2) (a + δ₀ / 2), HasDerivAtPoint f t (f' t) :=
    fun t ht => hd t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
  constructor
  · by_contra hne
    have hgap : 0 < |L - f' a| / 2 := by
      have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
    obtain ⟨δ₁, hδ₁, hq⟩ := hda _ hgap
    obtain ⟨δ₂, hδ₂, hl⟩ := hL _ hgap
    have hh0 : 0 < min (min δ₁ δ₂) (δ₀ / 2) / 2 := by positivity
    set h := min (min δ₁ δ₂) (δ₀ / 2) / 2 with hh
    have hh1 : h < δ₁ := by
      have := min_le_left (min δ₁ δ₂) (δ₀ / 2); have := min_le_left δ₁ δ₂; linarith
    have hh2 : h < δ₂ := by
      have := min_le_left (min δ₁ δ₂) (δ₀ / 2); have := min_le_right δ₁ δ₂; linarith
    have hh3 : h ≤ δ₀ / 2 := by have := min_le_right (min δ₁ δ₂) (δ₀ / 2); linarith
    obtain ⟨ξ, hξ, hfξ⟩ := mvt_of_deriv_Icc (show a < a + h by linarith)
      (fun t ht => hbetween t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have q1 : |(f (a + h) - f a) / h - f' a| < |L - f' a| / 2 :=
      hq h (by rw [sub_zero, abs_of_pos hh0]; exact hh0) (by rw [sub_zero, abs_of_pos hh0]; exact hh1)
    rw [show (f (a + h) - f a) / h = f' ξ by rw [hfξ, show a + h - a = h by ring]; field_simp] at q1
    have q2 := hl ξ (by linarith [hξ.1]) (by linarith [hξ.2])
    have := abs_sub_le L (f' ξ) (f' a)
    rw [abs_sub_comm L (f' ξ)] at this
    linarith
  · by_contra hne
    have hgap : 0 < |M - f' a| / 2 := by
      have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
    obtain ⟨δ₁, hδ₁, hq⟩ := hda _ hgap
    obtain ⟨δ₂, hδ₂, hl⟩ := hM _ hgap
    have hh0 : 0 < min (min δ₁ δ₂) (δ₀ / 2) / 2 := by positivity
    set h := min (min δ₁ δ₂) (δ₀ / 2) / 2 with hh
    have hh1 : h < δ₁ := by
      have := min_le_left (min δ₁ δ₂) (δ₀ / 2); have := min_le_left δ₁ δ₂; linarith
    have hh2 : h < δ₂ := by
      have := min_le_left (min δ₁ δ₂) (δ₀ / 2); have := min_le_right δ₁ δ₂; linarith
    have hh3 : h ≤ δ₀ / 2 := by have := min_le_right (min δ₁ δ₂) (δ₀ / 2); linarith
    obtain ⟨ξ, hξ, hfξ⟩ := mvt_of_deriv_Icc (show a - h < a by linarith)
      (fun t ht => hbetween t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have q1 : |(f (a + -h) - f a) / -h - f' a| < |M - f' a| / 2 :=
      hq (-h) (by rw [sub_zero, abs_neg, abs_of_pos hh0]; exact hh0)
        (by rw [sub_zero, abs_neg, abs_of_pos hh0]; exact hh1)
    rw [show (f (a + -h) - f a) / -h = f' ξ by
      rw [show a + -h = a - h by ring, show f (a - h) - f a = -(f a - f (a - h)) by ring, hfξ,
        show a - (a - h) = h by ring]; field_simp] at q1
    have q2 := hl ξ (by linarith [hξ.2]) (by linarith [hξ.1])
    have := abs_sub_le M (f' ξ) (f' a)
    rw [abs_sub_comm M (f' ξ)] at this
    linarith

/-! ## Problem 56: if `|f|` is differentiable and `f` continuous, so is `f` -/

theorem problem56 {f : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAtPoint (fun x => |f x|) a d)
    (hc : ContinuousAtPoint f a) : DifferentiableAtPoint f a := by
  rcases lt_trichotomy (f a) 0 with hneg | hzero | hpos
  · -- near `a`, `f < 0`, so `f = −|f|`
    obtain ⟨δ, hδ, hδf⟩ := neg_nbhd hc hneg
    refine ⟨-d, Chapter05.problem11 hδ (fun h _ hh => ?_) (neg_deriv hd)⟩
    rw [sub_zero] at hh
    have h1 : f (a + h) < 0 := hδf (a + h) (by rwa [add_sub_cancel_left])
    show (-|f (a + h)| - -|f a|) / h = (f (a + h) - f a) / h
    rw [abs_of_neg h1, abs_of_neg hneg]; ring
  · -- `f(a) = 0`: `|f|` has a minimum at `a`, so `d = 0`, and then `f'(a) = 0`
    have hd0 : d = 0 := Chapter11.theorem1_min (a := a - 1) (b := a + 1)
      ⟨by linarith, by linarith⟩
      (fun y _ => by show |f a| ≤ |f y|; rw [hzero, abs_zero]; exact abs_nonneg _) hd
    refine ⟨0, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hq⟩ := hd ε hε
    refine ⟨δ, hδ, fun h hh0 hh => ?_⟩
    have h2 : |(|f (a + h)| - |f a|) / h - d| < ε := hq h hh0 hh
    rw [hzero, abs_zero, sub_zero, hd0, sub_zero, abs_div, abs_abs] at h2
    show |(f (a + h) - f a) / h - 0| < ε
    rw [hzero, sub_zero, sub_zero, abs_div]
    exact h2
  · obtain ⟨δ, hδ, hδf⟩ := pos_nbhd hc hpos
    refine ⟨d, Chapter05.problem11 hδ (fun h _ hh => ?_) hd⟩
    rw [sub_zero] at hh
    have h1 : 0 < f (a + h) := hδf (a + h) (by rwa [add_sub_cancel_left])
    show (|f (a + h)| - |f a|) / h = (f (a + h) - f a) / h
    rw [abs_of_pos h1, abs_of_pos hpos]

/-! ## Problem 57(a): `xⁿ + yⁿ = (x + y)ⁿ` for even `n` -/

theorem problem57_a {n : ℕ} (hn : Even n) {x y : ℝ} (hy : y ≠ 0)
    (h : x ^ n + y ^ n = (x + y) ^ n) : x = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · norm_num at h
  by_contra hx
  have hd : ∀ t, HasDerivAtPoint (fun t => t ^ n + y ^ n - (t + y) ^ n) t
      (n * t ^ (n - 1) - n * (t + y) ^ (n - 1)) := fun t =>
    Bridge.of_hasDerivAt ((((hasDerivAt_pow n t).add_const (y ^ n)).sub
      (((hasDerivAt_id' t).add_const y).pow n)).congr_deriv (by ring))
  have hodd : Odd (n - 1) := by rcases hn with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  -- the derivative never vanishes, because `t ↦ t^{n−1}` is one-one
  have key : ∀ ξ : ℝ, n * ξ ^ (n - 1) - n * (ξ + y) ^ (n - 1) ≠ 0 := by
    intro ξ hξ
    have h1 : ξ ^ (n - 1) = (ξ + y) ^ (n - 1) :=
      mul_left_cancel₀ hnR (by linarith)
    have := (hodd.strictMono_pow (R := ℝ)).injective h1
    exact hy (by linarith)
  have hF0 : (0:ℝ) ^ n + y ^ n - (0 + y) ^ n = 0 := by simp [zero_pow hn0.ne']
  have hFx : x ^ n + y ^ n - (x + y) ^ n = 0 := by rw [h]; ring
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨ξ, _, hξ⟩ := Chapter11.theorem3 hlt (fun t _ => Chapter09.theorem1 ⟨_, hd t⟩)
      (fun t _ => hd t) (hFx.trans hF0.symm)
    exact key ξ hξ
  · obtain ⟨ξ, _, hξ⟩ := Chapter11.theorem3 hgt (fun t _ => Chapter09.theorem1 ⟨_, hd t⟩)
      (fun t _ => hd t) (hF0.trans hFx.symm)
    exact key ξ hξ

/-! ## Problems 58–61 -/

/-- Problem 59: if `f'` is increasing, each tangent line meets the graph only at
its point of contact. -/
theorem problem59 {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) (hinc : StrictMono f')
    {a x : ℝ} (hx : x ≠ a) : f x ≠ f a + f' a * (x - a) := by
  intro heq
  rcases lt_or_gt_of_ne hx with h | h
  · obtain ⟨ξ, hξ, hfξ⟩ := mvt_global hd h
    nlinarith [mul_lt_mul_of_pos_right (hinc hξ.2) (sub_pos.mpr h)]
  · obtain ⟨ξ, hξ, hfξ⟩ := mvt_global hd h
    nlinarith [mul_lt_mul_of_pos_right (hinc hξ.1) (sub_pos.mpr h)]

/-- Problem 58: for even `n`, every tangent line to `xⁿ` meets it only once. -/
theorem problem58 {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) {a x : ℝ} (hx : x ≠ a) :
    x ^ n ≠ a ^ n + n * a ^ (n - 1) * (x - a) := by
  have hodd : Odd (n - 1) := by rcases hn with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine problem59 (f := fun x => x ^ n) (f' := fun x => n * x ^ (n - 1))
    (fun x => Chapter10.theorem6 x n) (fun u v huv => ?_) hx
  exact mul_lt_mul_of_pos_left (hodd.strictMono_pow (R := ℝ) huv) hnpos

/-- Problem 60: if `f(0) = 0` and `f'` is increasing, then `f(x)/x` is increasing
on `(0, ∞)`. -/
theorem problem60 {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) (hinc : StrictMono f')
    (h0 : f 0 = 0) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : f x / x < f y / y := by
  obtain ⟨ξ, hξ, h1⟩ := mvt_global hd hx
  obtain ⟨η, hη, h2⟩ := mvt_global hd hxy
  have hlt : f' ξ < f' η := hinc (by linarith [hξ.2, hη.1])
  have hfx : f x = f' ξ * x := by rw [h0] at h1; linarith
  have hfy : f y = f' ξ * x + f' η * (y - x) := by linarith
  rw [div_lt_div_iff₀ hx (by linarith), hfx, hfy]
  nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hx (sub_pos.mpr hxy))]

/-- Problem 61 (Bernoulli's inequality), proved with derivatives.  Spivak states
it for `n ≥ 1`, but for `n = 1` the two sides are equal; the strict inequality
needs `n ≥ 2`. -/
theorem problem61 {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : -1 < x) (hx0 : x ≠ 0) :
    1 + n * x < (1 + x) ^ n := by
  have hd : ∀ t, HasDerivAtPoint (fun t => (1 + t) ^ n - 1 - n * t) t
      (n * (1 + t) ^ (n - 1) - n) := fun t =>
    Bridge.of_hasDerivAt (((((hasDerivAt_id' t).const_add 1).pow n).sub_const 1).sub
      ((hasDerivAt_id' t).const_mul (n:ℝ)) |>.congr_deriv (by ring))
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : n - 1 ≠ 0 := by omega
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd hneg
    have h1 : (1 + ξ) ^ (n - 1) < 1 :=
      pow_lt_one₀ (by linarith [hξ.1]) (by linarith [hξ.2]) hn1
    have h2 : n * (1 + ξ) ^ (n - 1) - n < 0 := by nlinarith
    have h3 := mul_neg_of_neg_of_pos h2 (show 0 < 0 - x by linarith)
    simp only [add_zero, one_pow, mul_zero, sub_zero, sub_self] at h
    linarith
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd hpos
    have h1 : 1 < (1 + ξ) ^ (n - 1) := one_lt_pow₀ (by linarith [hξ.1]) hn1
    have h2 : 0 < n * (1 + ξ) ^ (n - 1) - n := by nlinarith
    have h3 := mul_pos h2 (show 0 < x - 0 by linarith)
    simp only [add_zero, one_pow, mul_zero, sub_zero, sub_self] at h
    linarith

/-- For `n = 1` the inequality is an equality. -/
theorem problem61_n_eq_one (x : ℝ) : (1 + x) ^ 1 = 1 + (1:ℕ) * x := by push_cast; ring

/-! ## Problem 63(a): a positive, continuous derivative makes `f` increasing nearby -/

theorem problem63_a {f f' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ x, |x - a| < δ₀ → HasDerivAtPoint f x (f' x)) (hc : ContinuousAtPoint f' a)
    (hpos : 0 < f' a) :
    ∃ δ > 0, ∀ x y, |x - a| < δ → |y - a| < δ → x < y → f x < f y := by
  obtain ⟨δ₁, hδ₁, hp⟩ := pos_nbhd hc hpos
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x y hx hy hxy => ?_⟩
  have hbetween : ∀ t ∈ Icc x y, |t - a| < min δ₀ δ₁ := fun t ht => by
    rw [abs_lt] at hx hy ⊢; constructor <;> linarith [ht.1, ht.2, hx.1, hy.2]
  obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc hxy
    (fun t ht => hd t (lt_of_lt_of_le (hbetween t ht) (min_le_left _ _)))
  have := hp ξ (lt_of_lt_of_le (hbetween ξ ⟨hξ.1.le, hξ.2.le⟩) (min_le_right _ _))
  nlinarith [mul_pos this (sub_pos.mpr hxy)]

/-! ## Problem 65: increasing at a point -/

/-- `f` is **increasing at `a`**. -/
def IncreasingAt (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ δ > 0, (∀ x, a < x → x < a + δ → f a < f x) ∧ (∀ x, a - δ < x → x < a → f x < f a)

/-- (c) Increasing at `a` and differentiable there gives `f'(a) ≥ 0`. -/
theorem problem65_c {f : ℝ → ℝ} {a d : ℝ} (hinc : IncreasingAt f a) (hd : HasDerivAtPoint f a d) :
    0 ≤ d := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hright, -⟩ := hinc
  obtain ⟨δ₁, hδ₁, hq⟩ := hd (-d) (by linarith)
  have hh0 : 0 < min δ δ₁ / 2 := by positivity
  set h := min δ δ₁ / 2 with hh
  have hhδ : h < δ := by have := min_le_left δ δ₁; linarith
  have hhδ₁ : h < δ₁ := by have := min_le_right δ δ₁; linarith
  have q : |(f (a + h) - f a) / h - d| < -d :=
    hq h (by rw [sub_zero, abs_of_pos hh0]; exact hh0) (by rw [sub_zero, abs_of_pos hh0]; exact hhδ₁)
  have hlt : (f (a + h) - f a) / h < 0 := by linarith [(abs_lt.mp q).2]
  have : 0 < (f (a + h) - f a) / h := div_pos (by linarith [hright (a + h) (by linarith) (by linarith)]) hh0
  linarith

/-- (d) `f'(a) > 0` gives increasing at `a`, straight from the definition. -/
theorem problem65_d {f : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAtPoint f a d) (hpos : 0 < d) :
    IncreasingAt f a := by
  obtain ⟨δ, hδ, hq⟩ := hd d hpos
  refine ⟨δ, hδ, fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · have q : |(f (a + (x - a)) - f a) / (x - a) - d| < d :=
      hq (x - a) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
        (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
    rw [show a + (x - a) = x by ring] at q
    have : 0 < (f x - f a) / (x - a) := by linarith [(abs_lt.mp q).1]
    have := (div_pos_iff_of_pos_right (show 0 < x - a by linarith)).mp this
    linarith
  · have q : |(f (a + (x - a)) - f a) / (x - a) - d| < d :=
      hq (x - a) (by rw [sub_zero, abs_of_neg (by linarith)]; linarith)
        (by rw [sub_zero, abs_of_neg (by linarith)]; linarith)
    rw [show a + (x - a) = x by ring] at q
    have hq0 : 0 < (f x - f a) / (x - a) := by linarith [(abs_lt.mp q).1]
    by_contra hge
    push_neg at hge
    have : (f x - f a) / (x - a) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- (a) Continuous on `[0, 1]` and increasing at every point: then increasing on
`[0, 1]`.  Following the hint, the minimum of `f` on `[b, c]` must be at `b`. -/
theorem problem65_a {f : ℝ → ℝ} (hcont : ContinuousOnIcc f 0 1)
    (hinc : ∀ a ∈ Icc (0:ℝ) 1, IncreasingAt f a) :
    ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b < c → f b < f c := by
  -- first the weak inequality
  have hle : ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b ≤ c → f b ≤ f c := by
    intro b hb c hc hbc
    obtain ⟨m, hm, hmin⟩ := Chapter07.theorem7 hbc
      (fun x hx => hcont x ⟨le_trans hb.1 hx.1, le_trans hx.2 hc.2⟩)
    rcases eq_or_lt_of_le hm.1 with hmb | hmb
    · rw [hmb]; exact hmin c ⟨hbc, le_rfl⟩
    · -- if the minimum were at `m > b`, points just left of `m` would be lower
      exfalso
      obtain ⟨δ, hδ, -, hleft⟩ := hinc m ⟨le_trans hb.1 hmb.le, le_trans hm.2 hc.2⟩
      set x := max (m - δ / 2) ((b + m) / 2) with hx
      have hx1 : m - δ < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hx2 : x < m := max_lt (by linarith) (by linarith)
      have hxb : b ≤ x := le_trans (by linarith) (le_max_right _ _)
      have := hleft x hx1 hx2
      have := hmin x ⟨hxb, by linarith [hm.2]⟩
      linarith
  intro b hb c hc hbc
  obtain ⟨δ, hδ, hright, -⟩ := hinc b hb
  set x := min (b + δ / 2) ((b + c) / 2) with hx
  have hx1 : b < x := lt_min (by linarith) (by linarith)
  have hx2 : x < b + δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hxc : x ≤ c := le_trans (min_le_right _ _) (by linarith)
  have h1 := hright x hx1 hx2
  have h2 := hle x ⟨by linarith [hb.1], by linarith [hc.2]⟩ c hc hxc
  linarith

/-- (e) Hence, without the Mean Value Theorem: continuous on `[0, 1]` with
`f' > 0` everywhere there means increasing on `[0, 1]`. -/
theorem problem65_e {f f' : ℝ → ℝ} (hcont : ContinuousOnIcc f 0 1)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, HasDerivAtPoint f a (f' a)) (hpos : ∀ a ∈ Icc (0:ℝ) 1, 0 < f' a) :
    ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b < c → f b < f c :=
  problem65_a hcont (fun a ha => problem65_d (hd a ha) (hpos a ha))

/-! ## Problem 31(a): `f` can have a limit at `∞` while `f'` has none -/

theorem problem31_a :
    ApproachesAtTop (fun x => Real.sin (x ^ 2) / x) 0 ∧
      (∀ x, 0 < x → HasDerivAtPoint (fun x => Real.sin (x ^ 2) / x) x
        (2 * Real.cos (x ^ 2) - Real.sin (x ^ 2) / x ^ 2)) ∧
      ¬ ∃ L, ApproachesAtTop (fun x => 2 * Real.cos (x ^ 2) - Real.sin (x ^ 2) / x ^ 2) L := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨1 / ε, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_trans (by positivity) hx
    show |Real.sin (x ^ 2) / x - 0| < ε
    rw [sub_zero, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
    have : 1 < ε * x := by rwa [div_lt_iff₀ hε, mul_comm] at hx
    linarith [Real.abs_sin_le_one (x ^ 2)]
  · intro x hx
    have hs : HasDerivAtPoint (fun x => Real.sin (x ^ 2)) x (Real.cos (x ^ 2) * (2 * x)) :=
      Bridge.of_hasDerivAt ((hasDerivAt_pow 2 x).sin.congr_deriv (by norm_num))
    have h := Chapter10.theorem8 hs (Chapter10.theorem2 x) hx.ne'
    convert h using 1
    field_simp
  · rintro ⟨L, hL⟩
    obtain ⟨N, hN⟩ := hL 1 one_pos
    obtain ⟨k, hk⟩ := exists_nat_gt (max N 0 ^ 2)
    -- at `x = √(mπ)` the derivative is `2(−1)^m`
    have hfar : ∀ m : ℕ, (k:ℝ) ≤ m → N < √(m * π) := by
      intro m hm
      have hm0 : (0:ℝ) ≤ m := by positivity
      have hmπ : (m:ℝ) ≤ m * π := le_mul_of_one_le_right hm0 (by linarith [Real.pi_gt_three])
      calc N ≤ max N 0 := le_max_left _ _
        _ < √(m * π) := (Real.lt_sqrt (le_max_right _ _)).mpr (by linarith)
    have hval : ∀ m : ℕ, 2 * Real.cos (√(m * π) ^ 2) - Real.sin (√(m * π) ^ 2) / √(m * π) ^ 2 =
        2 * (-1) ^ m := by
      intro m
      rw [Real.sq_sqrt (by positivity), Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_div,
        sub_zero]
    have h1 : |2 * Real.cos (√(((2 * k : ℕ) : ℝ) * π) ^ 2) -
        Real.sin (√(((2 * k : ℕ) : ℝ) * π) ^ 2) / √(((2 * k : ℕ) : ℝ) * π) ^ 2 - L| < 1 :=
      hN _ (hfar _ (by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]))
    have h2 : |2 * Real.cos (√(((2 * k + 1 : ℕ) : ℝ) * π) ^ 2) -
        Real.sin (√(((2 * k + 1 : ℕ) : ℝ) * π) ^ 2) / √(((2 * k + 1 : ℕ) : ℝ) * π) ^ 2 - L| < 1 :=
      hN _ (hfar _ (by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]))
    rw [hval, (even_two_mul k).neg_one_pow] at h1
    rw [hval, Odd.neg_one_pow ⟨k, rfl⟩] at h2
    have := abs_lt.mp h1
    have := abs_lt.mp h2
    linarith

/-! ## Problems 51(a) and 52: more forms of l'Hôpital's Rule -/

/-- Problem 51(a): l'Hôpital's Rule for limits from above. -/
theorem problem51_a {f g f' g' : ℝ → ℝ} {a L δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesAbove f a 0) (hg0 : ApproachesAbove g a 0)
    (hfd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < x - a → x - a < δ₀ → g' x ≠ 0)
    (hlim : ApproachesAbove (fun x => f' x / g' x) a L) :
    ApproachesAbove (fun x => f x / g x) a L := by
  -- make both functions `0` on `(−∞, a]`, so they are continuous at `a`
  have hcont : ∀ h H : ℝ → ℝ, ApproachesAbove h a 0 → (∀ x, x ≤ a → H x = 0) →
      (∀ x, a < x → H x = h x) → ContinuousAtPoint H a := by
    intro h H hh hle hgt ε hε
    obtain ⟨δ, hδ, hd⟩ := hh ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [hle a le_rfl]
    rcases le_or_gt x a with hxa | hxa
    · rw [hle x hxa, sub_zero, abs_zero]; exact hε
    · rw [hgt x hxa]
      exact hd x (by linarith) (by linarith [(abs_lt.mp hx).2])
  have hloc : ∀ h H h' : ℝ → ℝ, (∀ x, a < x → H x = h x) → ∀ x, a < x →
      HasDerivAtPoint h x (h' x) → HasDerivAtPoint H x (h' x) := by
    intro h H h' hgt x hx hd
    refine Chapter05.problem11 (show 0 < x - a by linarith) (fun t _ ht => ?_) hd
    rw [sub_zero] at ht
    have : a < x + t := by linarith [(abs_lt.mp ht).1]
    show (h (x + t) - h x) / t = (H (x + t) - H x) / t
    rw [hgt _ this, hgt x hx]
  set F : ℝ → ℝ := fun x => if x ≤ a then 0 else f x with hF
  set G : ℝ → ℝ := fun x => if x ≤ a then 0 else g x with hG
  have hFle : ∀ x, x ≤ a → F x = 0 := fun x hx => by simp [hF, hx]
  have hGle : ∀ x, x ≤ a → G x = 0 := fun x hx => by simp [hG, hx]
  have hFgt : ∀ x, a < x → F x = f x := fun x hx => by simp [hF, not_le.mpr hx]
  have hGgt : ∀ x, a < x → G x = g x := fun x hx => by simp [hG, not_le.mpr hx]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hl⟩ := hlim ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx0 hx => ?_⟩
  have hxδ₀ : x - a < δ₀ := lt_of_lt_of_le hx (min_le_left _ _)
  have hxδ₁ : x - a < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
  have hax : a < x := by linarith
  have hin : ∀ y ∈ Ioo a x, 0 < y - a ∧ y - a < δ₀ := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hFd : ∀ y ∈ Ioo a x, HasDerivAtPoint F y (f' y) := fun y hy =>
    hloc f F f' hFgt y hy.1 (hfd y (hin y hy).1 (hin y hy).2)
  have hGd : ∀ y ∈ Ioo a x, HasDerivAtPoint G y (g' y) := fun y hy =>
    hloc g G g' hGgt y hy.1 (hgd y (hin y hy).1 (hin y hy).2)
  have hcontIcc : ∀ (h H h' : ℝ → ℝ), ApproachesAbove h a 0 → (∀ x, x ≤ a → H x = 0) →
      (∀ x, a < x → H x = h x) → (∀ y, 0 < y - a → y - a < δ₀ → HasDerivAtPoint h y (h' y)) →
      ContinuousOnIcc H a x := by
    intro h H h' hh hle hgt hhd y hy
    rcases eq_or_lt_of_le hy.1 with hya | hya
    · rw [← hya]; exact hcont h H hh hle hgt
    · exact Chapter09.theorem1 ⟨_, hloc h H h' hgt y hya
        (hhd y (by linarith) (by linarith [hy.2]))⟩
  have hFc := hcontIcc f F f' hf0 hFle hFgt hfd
  have hGc := hcontIcc g G g' hg0 hGle hGgt hgd
  have hgx : g x ≠ 0 := by
    intro hgx0
    obtain ⟨η, hη, hη0⟩ := Chapter11.theorem3 hax hGc hGd
      (by rw [hGle a le_rfl, hGgt x hax, hgx0])
    exact hg' η (hin η hη).1 (hin η hη).2 hη0
  obtain ⟨ξ, hξ, hC⟩ := Chapter11.theorem8 hax hFc hGc hFd hGd
  rw [hFle a le_rfl, hGle a le_rfl, hFgt x hax, hGgt x hax] at hC
  have hq : f x / g x = f' ξ / g' ξ := by
    rw [div_eq_div_iff hgx (hg' ξ (hin ξ hξ).1 (hin ξ hξ).2)]
    linear_combination hC
  show |f x / g x - L| < ε
  rw [hq]
  exact hl ξ (hin ξ hξ).1 (by linarith [hξ.2])

/-- Problem 52: l'Hôpital's Rule for `∞/∞` at `∞`, by Spivak's two-step argument.
(Only `g → ∞` is actually used.) -/
theorem problem52 {f g f' g' : ℝ → ℝ} {l N₀ : ℝ}
    (hf : ∀ M, ∃ N, ∀ x, N < x → M < f x) (hg : ∀ M, ∃ N, ∀ x, N < x → M < g x)
    (hfd : ∀ x, N₀ < x → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, N₀ < x → HasDerivAtPoint g x (g' x)) (hg' : ∀ x, N₀ < x → g' x ≠ 0)
    (hlim : ApproachesAtTop (fun x => f' x / g' x) l) :
    ApproachesAtTop (fun x => f x / g x) l := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim (ε / 3) (by positivity)
  set a := max N₀ N₁ + 1 with ha
  have haN₀ : N₀ < a := by rw [ha]; linarith [le_max_left N₀ N₁]
  have haN₁ : N₁ < a := by rw [ha]; linarith [le_max_right N₀ N₁]
  -- (a) by the Cauchy Mean Value Theorem on `[a, x]`
  have hcauchy : ∀ x, a < x → g x - g a ≠ 0 ∧ |(f x - f a) / (g x - g a) - l| < ε / 3 := by
    intro x hx
    have hfc : ContinuousOnIcc f a x := fun y hy =>
      Chapter09.theorem1 ⟨_, hfd y (by linarith [hy.1])⟩
    have hgc : ContinuousOnIcc g a x := fun y hy =>
      Chapter09.theorem1 ⟨_, hgd y (by linarith [hy.1])⟩
    have hgne : g x - g a ≠ 0 := by
      intro h0
      obtain ⟨η, hη, hη0⟩ := Chapter11.theorem3 hx hgc
        (fun y hy => hgd y (by linarith [hy.1])) (by linarith)
      exact hg' η (by linarith [hη.1]) hη0
    obtain ⟨ξ, hξ, hC⟩ := Chapter11.theorem8 hx hfc hgc
      (fun y hy => hfd y (by linarith [hy.1])) (fun y hy => hgd y (by linarith [hy.1]))
    refine ⟨hgne, ?_⟩
    have hq : (f x - f a) / (g x - g a) = f' ξ / g' ξ := by
      rw [div_eq_div_iff hgne (hg' ξ (by linarith [hξ.1]))]
      linear_combination hC
    rw [hq]
    exact hN₁ ξ (by linarith [hξ.1])
  -- (b) since `g → ∞`, the correction terms become small
  obtain ⟨N₂, hN₂⟩ := hg (max (2 * |g a|) (3 * |f a - l * g a| / ε) + 1)
  refine ⟨max a N₂, fun x hx => ?_⟩
  have hxa : a < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hgx := hN₂ x (lt_of_le_of_lt (le_max_right _ _) hx)
  have hm1 := le_max_left (2 * |g a|) (3 * |f a - l * g a| / ε)
  have hm2 := le_max_right (2 * |g a|) (3 * |f a - l * g a| / ε)
  have hgpos : 0 < g x := by linarith [abs_nonneg (g a)]
  obtain ⟨hgne, hC⟩ := hcauchy x hxa
  have key : f x / g x - l =
      ((f x - f a) / (g x - g a) - l) * ((g x - g a) / g x) + (f a - l * g a) / g x := by
    field_simp
    ring
  have h1 : |(g x - g a) / g x| ≤ 2 := by
    rw [abs_div, abs_of_pos hgpos, div_le_iff₀ hgpos, abs_le]
    constructor <;> linarith [neg_abs_le (g a), le_abs_self (g a)]
  have h2 : |(f a - l * g a) / g x| < ε / 3 := by
    rw [abs_div, abs_of_pos hgpos, div_lt_iff₀ hgpos]
    have h3 : 3 * |f a - l * g a| / ε < g x := by linarith
    rw [div_lt_iff₀ hε] at h3
    linarith
  show |f x / g x - l| < ε
  rw [key]
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((f x - f a) / (g x - g a) - l))
  calc |((f x - f a) / (g x - g a) - l) * ((g x - g a) / g x) + (f a - l * g a) / g x|
      ≤ |((f x - f a) / (g x - g a) - l) * ((g x - g a) / g x)| + |(f a - l * g a) / g x| :=
        abs_add_le _ _
    _ = |(f x - f a) / (g x - g a) - l| * |(g x - g a) / g x| + |(f a - l * g a) / g x| := by
        rw [abs_mul]
    _ < ε := by linarith

/-! ## Problem 62: `x⁴ sin²(1/x)` -/

/-- A function within `C t²` of its value at `0` has derivative `0` there. -/
theorem hasDeriv_zero_of_sq_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, |t| < 1 → |f t - f 0| ≤ C * t ^ 2) : HasDerivAtPoint f 0 0 := by
  intro ε hε
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (by positivity), fun t ht0 ht => ?_⟩
  rw [sub_zero] at ht0 ht
  have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : |t| < ε / (C + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  show |(f (0 + t) - f 0) / t - 0| < ε
  rw [zero_add, sub_zero, abs_div, div_lt_iff₀ ht0]
  have h1 := h t ht1
  have h3 : (C + 1) * |t| < ε := by rwa [lt_div_iff₀ (by positivity), mul_comm] at ht2
  have h4 : (C + 1) * |t| * |t| < ε * |t| := mul_lt_mul_of_pos_right h3 ht0
  have h5 : C * t ^ 2 ≤ (C + 1) * |t| * |t| := by nlinarith [sq_abs t, abs_nonneg t]
  linarith

/-- Problem 62: `f(x) = x⁴ sin²(1/x)` has a local minimum at `0` and
`f'(0) = f''(0) = 0`.  (Writing `x⁻¹`, the formula gives `f(0) = 0` by itself,
since `0⁻¹ = 0` in Lean; likewise for `f'`.) -/
theorem problem62 :
    IsLocalMinPoint (fun x : ℝ => x ^ 4 * Real.sin x⁻¹ ^ 2) univ 0 ∧
      (∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 4 * Real.sin x⁻¹ ^ 2) x
        (4 * x ^ 3 * Real.sin x⁻¹ ^ 2 - 2 * x ^ 2 * Real.sin x⁻¹ * Real.cos x⁻¹)) ∧
      HasDerivAtPoint
        (fun x : ℝ => 4 * x ^ 3 * Real.sin x⁻¹ ^ 2 - 2 * x ^ 2 * Real.sin x⁻¹ * Real.cos x⁻¹) 0 0 := by
  refine ⟨⟨1, one_pos, ⟨trivial, ⟨by norm_num, by norm_num⟩⟩, fun y _ => ?_⟩, fun x => ?_, ?_⟩
  · show (0:ℝ) ^ 4 * Real.sin 0⁻¹ ^ 2 ≤ y ^ 4 * Real.sin y⁻¹ ^ 2
    rw [show (0:ℝ) ^ 4 * Real.sin 0⁻¹ ^ 2 = 0 by simp]
    positivity
  · by_cases hx : x = 0
    · subst hx
      rw [show (4 * (0:ℝ) ^ 3 * Real.sin 0⁻¹ ^ 2 - 2 * 0 ^ 2 * Real.sin 0⁻¹ * Real.cos 0⁻¹) = 0 by
        simp]
      refine hasDeriv_zero_of_sq_bound (C := 1) zero_le_one (fun t ht => ?_)
      have hs := Real.sin_sq_le_one t⁻¹
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
        Real.sin_zero, zero_mul, sub_zero, one_mul]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ t ^ 4)]
    · have hs : HasDerivAt (fun y => Real.sin y⁻¹) (Real.cos x⁻¹ * -(x ^ 2)⁻¹) x :=
        (hasDerivAt_inv hx).sin
      have h4 := (hasDerivAt_pow 4 x).mul (hs.fun_pow 2)
      exact Bridge.of_hasDerivAt (h4.congr_deriv (by simp; field_simp; ring))
  · refine hasDeriv_zero_of_sq_bound (C := 6) (by norm_num) (fun t ht => ?_)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero, Real.sin_zero,
      zero_mul, mul_zero, sub_zero, sub_self]
    set s := Real.sin t⁻¹
    set c := Real.cos t⁻¹
    have hs2 : s ^ 2 ≤ 1 := Real.sin_sq_le_one t⁻¹
    have hsc : |s * c| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsc' := abs_le.mp hsc
    have ht' := abs_lt.mp ht
    set A := t ^ 2 * s ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    have hAt : A ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have e : 4 * t ^ 3 * s ^ 2 - 2 * t ^ 2 * s * c = 4 * (t * A) - 2 * (t ^ 2 * (s * c)) := by
      rw [hA]; ring
    rw [e, abs_le]
    constructor <;>
      nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) hA0,
        mul_nonneg (show 0 ≤ 1 + t by linarith) hA0,
        mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - s * c by linarith),
        mul_nonneg (sq_nonneg t) (show 0 ≤ 1 + s * c by linarith)]

/-! ## Problem 63(b), (c): the derivative of `x² sin(1/x)` near `0` -/

theorem problem63_b : ∀ δ > (0:ℝ),
    (∃ x, 0 < x ∧ x < δ ∧ HasDerivAtPoint (fun t => t ^ 2 * Real.sin (1 / t)) x 1) ∧
      (∃ x, 0 < x ∧ x < δ ∧ HasDerivAtPoint (fun t => t ^ 2 * Real.sin (1 / t)) x (-1)) := by
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hsmall : ∀ m : ℕ, (k:ℝ) ≤ m → 1 / ((m:ℝ) * π) < δ := by
    intro m hm
    have hm0 : (0:ℝ) < m := lt_of_lt_of_le hk0 hm
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < k * δ := by rwa [div_lt_iff₀ hδ] at hk
    have h2 : (m:ℝ) ≤ m * π := le_mul_of_one_le_right hm0.le (by linarith [Real.pi_gt_three])
    nlinarith [mul_le_mul_of_nonneg_right hm hδ.le, mul_le_mul_of_nonneg_right h2 hδ.le]
  -- at `x = 1/(mπ)`, `g'(x) = 2x sin(mπ) − cos(mπ) = −(−1)^m`
  have hderiv : ∀ m : ℕ, 0 < (m:ℝ) →
      HasDerivAtPoint (fun t => t ^ 2 * Real.sin (1 / t)) (1 / ((m:ℝ) * π)) (-(-1) ^ m) := by
    intro m hm
    have hx : 1 / ((m:ℝ) * π) ≠ 0 := by positivity
    have h := xsqsin_deriv_ne_zero hx Bridge.hasDeriv_sin
    rw [one_div_one_div, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_sub] at h
    exact h
  constructor
  · have hm : (0:ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨1 / (((2 * k + 1 : ℕ) : ℝ) * π), by positivity,
      hsmall _ (by push_cast; linarith), ?_⟩
    have := hderiv _ hm
    rwa [Odd.neg_one_pow ⟨k, rfl⟩, neg_neg] at this
  · have hm : (0:ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨1 / (((2 * k : ℕ) : ℝ) * π), by positivity,
      hsmall _ (by push_cast; linarith), ?_⟩
    have := hderiv _ hm
    rwa [(even_two_mul k).neg_one_pow] at this

/-- (c) For `0 < α < 1`, `f(x) = αx + x² sin(1/x)` has `f'(0) = α > 0` but is not
increasing on any open interval around `0`. -/
theorem problem63_c {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ δ > (0:ℝ), ∃ u v, -δ < u ∧ u < v ∧ v < δ ∧
      α * v + v ^ 2 * Real.sin (1 / v) < α * u + u ^ 2 * Real.sin (1 / u) := by
  intro δ hδ
  obtain ⟨-, x₀, hx0, hxδ, hd⟩ := problem63_b (δ / 2) (by linarith)
  have hf : HasDerivAtPoint (fun t => α * t + t ^ 2 * Real.sin (1 / t)) x₀ (α + -1) :=
    Chapter10.theorem3 (by simpa using hasDeriv_linear α 0 x₀) hd
  -- `f'(x₀) = α − 1 < 0`, so `f` decreases just to the right of `x₀`
  obtain ⟨δ₁, hδ₁, hq⟩ := hf (1 - α) (by linarith)
  have hh0 : 0 < min δ₁ (δ / 2) / 2 := by positivity
  set h := min δ₁ (δ / 2) / 2 with hh
  have hh1 : h < δ₁ := by have := min_le_left δ₁ (δ / 2); linarith
  have hh2 : h ≤ δ / 4 := by have := min_le_right δ₁ (δ / 2); linarith
  have q : |(α * (x₀ + h) + (x₀ + h) ^ 2 * Real.sin (1 / (x₀ + h)) -
      (α * x₀ + x₀ ^ 2 * Real.sin (1 / x₀))) / h - (α + -1)| < 1 - α :=
    hq h (by rw [sub_zero, abs_of_pos hh0]; exact hh0) (by rw [sub_zero, abs_of_pos hh0]; exact hh1)
  have hneg : (α * (x₀ + h) + (x₀ + h) ^ 2 * Real.sin (1 / (x₀ + h)) -
      (α * x₀ + x₀ ^ 2 * Real.sin (1 / x₀))) / h < 0 := by linarith [(abs_lt.mp q).2]
  refine ⟨x₀, x₀ + h, by linarith, by linarith, by linarith, ?_⟩
  by_contra hc
  push_neg at hc
  have := div_nonneg (sub_nonneg.mpr hc) hh0.le
  linarith

end Chapter11
end Spivak
