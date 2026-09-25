/-
# Spivak, *Calculus*, Chapter 12: Problems (second file)

The problems of Chapter 12 not in `Chapter12Problems`:

* Problem 1 (i), (ii), (iv)–(vii): inverses of `x³ + 1`, `(x − 1)³`, a two-piece
  function, a cyclic permutation of finitely many numbers, `x + [x]`, and the swap of
  the first two decimal digits.
* Problem 2: the graph of `f⁻¹` for increasing/decreasing, positive/negative `f`.
* Problem 7(iv): where `(x + 1)/(x² + 1)` is one-one.
* Problem 10: the Schwarzian derivative of `f⁻¹`.
* Problems 11(c), 12(c), 13(c), 14(a), 14(b) (second derivative), 16: implicit
  differentiation, and the differentiable functions with `f³ − 3f = x`.
* Problem 17: Theorem 5 and `x^{1/n}` in Leibnizian notation.
* Problem 21: existence of `(f⁻¹)⁽ᵏ⁾` (with a correction).
* Problem 24: reflection in the antidiagonal.
* Problem 26: continuous decreasing minorants of a positive decreasing function.
-/
import SpivakCalculus.Chapter12Problems
import SpivakCalculus.Chapter10Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter12

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Chapter11 Chapter11.Appendix Set Real

/-! ## Problem 1: finding inverses -/

/-- The real cube root (`∛y`, for every real `y`). -/
noncomputable def cbrt (y : ℝ) : ℝ := if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))

theorem cbrt_pow (y : ℝ) : cbrt y ^ 3 = y := by
  have key : ∀ z : ℝ, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ 3 = z := fun z hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  unfold cbrt
  split_ifs with h
  · exact key y h
  · rw [neg_pow, key (-y) (by linarith)]; norm_num

theorem cbrt_of_pow (x : ℝ) : cbrt (x ^ 3) = x :=
  (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective (cbrt_pow _)

/-- Problem 1(i): the inverse of `x³ + 1` is `∛(y − 1)`. -/
theorem problem1_i :
    (∀ x : ℝ, cbrt ((x ^ 3 + 1) - 1) = x) ∧ ∀ y : ℝ, cbrt (y - 1) ^ 3 + 1 = y :=
  ⟨fun x => by rw [add_sub_cancel_right, cbrt_of_pow], fun y => by rw [cbrt_pow]; ring⟩

/-- Problem 1(ii): the inverse of `(x − 1)³` is `∛y + 1`. -/
theorem problem1_ii :
    (∀ x : ℝ, cbrt ((x - 1) ^ 3) + 1 = x) ∧ ∀ y : ℝ, ((cbrt y + 1) - 1) ^ 3 = y :=
  ⟨fun x => by rw [cbrt_of_pow]; ring, fun y => by rw [add_sub_cancel_right, cbrt_pow]⟩

/-- The function of Problem 1(iv): `−x²` for `x ≥ 0`, `1 − x³` for `x < 0`. -/
noncomputable def f1iv (x : ℝ) : ℝ := if 0 ≤ x then -x ^ 2 else 1 - x ^ 3

/-- Its inverse: `√(−y)` for `y ≤ 0`, `∛(1 − y)` for `y > 1`. -/
noncomputable def g1iv (y : ℝ) : ℝ := if y ≤ 0 then √(-y) else cbrt (1 - y)

/-- Problem 1(iv): `f` takes exactly the values `y ≤ 0` and `y > 1`, and `g1iv` is its
inverse. -/
theorem problem1_iv :
    (∀ x, g1iv (f1iv x) = x) ∧ (∀ y, y ≤ 0 ∨ 1 < y → f1iv (g1iv y) = y) ∧
      ∀ y, (∃ x, f1iv x = y) ↔ y ≤ 0 ∨ 1 < y := by
  have hf : ∀ x, f1iv x ≤ 0 ∨ 1 < f1iv x := by
    intro x; unfold f1iv; split_ifs with h
    · left; nlinarith
    · right; have : x ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith); linarith
  have hgf : ∀ x, g1iv (f1iv x) = x := by
    intro x; unfold f1iv g1iv
    split_ifs with h1 h2 h2
    · rw [neg_neg, Real.sqrt_sq h1]
    · exact absurd (by nlinarith : -x ^ 2 ≤ 0) h2
    · have : x ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith); linarith
    · rw [sub_sub_cancel, cbrt_of_pow]
  have hfg : ∀ y, y ≤ 0 ∨ 1 < y → f1iv (g1iv y) = y := by
    intro y hy; unfold f1iv g1iv
    rcases hy with hy | hy
    · rw [if_pos hy, if_pos (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]; ring
    · have hy' : ¬ y ≤ 0 := by linarith
      have hc : cbrt (1 - y) < 0 := by
        by_contra h; push_neg at h
        have := pow_nonneg h 3; rw [cbrt_pow] at this; linarith
      rw [if_neg hy', if_neg (not_le.mpr hc), cbrt_pow]; ring
  exact ⟨hgf, hfg, fun y => ⟨fun ⟨x, hx⟩ => hx ▸ hf x, fun hy => ⟨g1iv y, hfg y hy⟩⟩⟩

open Classical in
/-- The function of Problem 1(v): it permutes `a₀, …, aₙ` cyclically (`aᵢ ↦ aᵢ₊₁`,
`aₙ ↦ a₀`) and fixes every other number. -/
noncomputable def cycle {n : ℕ} (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ i, a i = x then a (Classical.choose h + 1) else x

open Classical in
/-- The inverse cycle: `aᵢ₊₁ ↦ aᵢ`, `a₀ ↦ aₙ`. -/
noncomputable def cyclePermInv {n : ℕ} (a : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ i, a i = x then a (Classical.choose h - 1) else x

theorem cyclePerm_apply {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : Function.Injective a) (i : Fin (n + 1)) :
    cycle a (a i) = a (i + 1) ∧ cyclePermInv a (a i) = a (i - 1) := by
  have h : ∃ j, a j = a i := ⟨i, rfl⟩
  have hc : Classical.choose h = i := ha (Classical.choose_spec h)
  constructor
  · simp only [cycle, dif_pos h, hc]
  · simp only [cyclePermInv, dif_pos h, hc]

/-- Problem 1(v): the inverse of the cyclic permutation of distinct numbers
`a₀, …, aₙ` is the cycle in the opposite direction. -/
theorem problem1_v {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : Function.Injective a) :
    (∀ i, cycle a (a i) = a (i + 1)) ∧ (∀ x, (∀ i, a i ≠ x) → cycle a x = x) ∧
      (∀ x, cyclePermInv a (cycle a x) = x) ∧ ∀ x, cycle a (cyclePermInv a x) = x := by
  have hfix : ∀ x, (∀ i, a i ≠ x) → cycle a x = x ∧ cyclePermInv a x = x := by
    intro x hx
    have h : ¬ ∃ i, a i = x := fun ⟨i, hi⟩ => hx i hi
    exact ⟨by simp only [cycle, dif_neg h], by simp only [cyclePermInv, dif_neg h]⟩
  refine ⟨fun i => (cyclePerm_apply ha i).1, fun x hx => (hfix x hx).1, fun x => ?_, fun x => ?_⟩
  · by_cases hx : ∃ i, a i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [(cyclePerm_apply ha i).1, (cyclePerm_apply ha (i + 1)).2, add_sub_cancel_right]
    · push_neg at hx; rw [(hfix x hx).1, (hfix x hx).2]
  · by_cases hx : ∃ i, a i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [(cyclePerm_apply ha i).2, (cyclePerm_apply ha (i - 1)).1, sub_add_cancel]
    · push_neg at hx; rw [(hfix x hx).2, (hfix x hx).1]

/-- Problem 1(vi): `f(x) = x + [x]` takes exactly the values `y` with
`2k ≤ y < 2k + 1` (`k = [y/2]`), and there `f⁻¹(y) = y − [y/2]`. -/
theorem problem1_vi :
    (∀ x : ℝ, (x + ⌊x⌋) - ⌊(x + ⌊x⌋) / 2⌋ = x) ∧
      (∀ y : ℝ, y - 2 * ⌊y / 2⌋ < 1 →
        (y - ⌊y / 2⌋) + ⌊y - ⌊y / 2⌋⌋ = y) ∧
      ∀ y : ℝ, (∃ x : ℝ, x + ⌊x⌋ = y) ↔ y - 2 * ⌊y / 2⌋ < 1 := by
  have key : ∀ x : ℝ, ⌊(x + ⌊x⌋) / 2⌋ = ⌊x⌋ := fun x => by
    rw [Int.floor_eq_iff]
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    constructor <;> linarith
  have back : ∀ y : ℝ, y - 2 * ⌊y / 2⌋ < 1 → ⌊y - ⌊y / 2⌋⌋ = ⌊y / 2⌋ := fun y hy => by
    rw [Int.floor_eq_iff]
    have h1 := Int.floor_le (y / 2)
    constructor <;> linarith
  refine ⟨fun x => by rw [key]; ring, fun y hy => by rw [back y hy]; ring, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    rw [key]
    linarith [Int.lt_floor_add_one x]
  · intro hy
    exact ⟨y - ⌊y / 2⌋, by rw [back y hy]; ring⟩

/-- The function of Problem 1(vii) on `[0, 1)`: swap the first two decimal digits,
`0.a₁a₂a₃… ↦ 0.a₂a₁a₃…`, where `a₁ = [10x]` and `a₂ = [100x] − 10[10x]`. -/
noncomputable def swapDigits (x : ℝ) : ℝ :=
  x + 9 * (((⌊100 * x⌋ - 10 * ⌊10 * x⌋ : ℤ) : ℝ) - ⌊10 * x⌋) / 100

/-- Problem 1(vii): swapping the first two digits is its own inverse on `[0, 1)`
(and indeed exchanges the first two digits). -/
theorem problem1_vii {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    swapDigits x ∈ Ico (0:ℝ) 1 ∧
      ⌊10 * swapDigits x⌋ = ⌊100 * x⌋ - 10 * ⌊10 * x⌋ ∧
      ⌊100 * swapDigits x⌋ - 10 * ⌊10 * swapDigits x⌋ = ⌊10 * x⌋ ∧
      swapDigits (swapDigits x) = x := by
  set a₁ := ⌊10 * x⌋ with ha₁
  set a₂ := ⌊100 * x⌋ - 10 * ⌊10 * x⌋ with ha₂
  have h1 := Int.floor_le (10 * x)
  have h2 := Int.lt_floor_add_one (10 * x)
  have h3 := Int.floor_le (100 * x)
  have h4 := Int.lt_floor_add_one (100 * x)
  have hb1 : (0:ℝ) ≤ a₁ := by
    have : (0:ℤ) ≤ a₁ := Int.floor_nonneg.mpr (by linarith [hx.1]); exact_mod_cast this
  have hb1' : (a₁:ℝ) ≤ 9 := by
    have : a₁ < 10 := Int.floor_lt.mpr (by push_cast; linarith [hx.2]); exact_mod_cast Int.lt_add_one_iff.mp this
  have ha₂r : (a₂:ℝ) = ⌊100 * x⌋ - 10 * a₁ := by rw [ha₂]; push_cast; ring
  -- `0 ≤ a₂ ≤ 9`
  have hb2 : (0:ℝ) ≤ a₂ := by
    have : 10 * a₁ ≤ ⌊100 * x⌋ := Int.le_floor.mpr (by push_cast; linarith)
    rw [ha₂r]; have : (10 * a₁ : ℝ) ≤ ⌊100 * x⌋ := by exact_mod_cast this
    linarith
  have hb2' : (a₂:ℝ) ≤ 9 := by
    have : ⌊100 * x⌋ < 10 * a₁ + 10 := Int.floor_lt.mpr (by push_cast; linarith)
    have : (⌊100 * x⌋ : ℝ) + 1 ≤ 10 * a₁ + 10 := by exact_mod_cast this
    rw [ha₂r]; linarith
  -- the remainder `r = x − a₁/10 − a₂/100 ∈ [0, 1/100)`
  set r := x - a₁ / 10 - a₂ / 100 with hr
  have hr0 : 0 ≤ r := by rw [hr, ha₂r]; linarith
  have hr1 : r < 1 / 100 := by rw [hr, ha₂r]; linarith
  have hs : swapDigits x = a₂ / 10 + a₁ / 100 + r := by
    simp only [swapDigits, ← ha₁, ← ha₂, hr]; ring
  have e1 : ⌊10 * swapDigits x⌋ = a₂ := by
    rw [Int.floor_eq_iff, hs]; constructor <;> linarith
  have e2 : ⌊100 * swapDigits x⌋ = 10 * a₂ + a₁ := by
    rw [Int.floor_eq_iff, hs]; push_cast; constructor <;> linarith
  refine ⟨⟨by rw [hs]; linarith, by rw [hs]; linarith⟩, e1, by rw [e2, e1]; ring, ?_⟩
  show swapDigits x + 9 * (((⌊100 * swapDigits x⌋ - 10 * ⌊10 * swapDigits x⌋ : ℤ) : ℝ)
    - ⌊10 * swapDigits x⌋) / 100 = x
  rw [e1, e2, hs, hr]; push_cast; ring

/-! ## Problem 2: the graph of `f⁻¹` -/

/-- The graph of an inverse is the reflection of the graph: `(y, x)` is on the graph of
`f⁻¹` exactly when `(x, y)` is on the graph of `f`. -/
theorem inv_graph {f g : ℝ → ℝ} (hgf : ∀ x, g (f x) = x) {x y : ℝ} (hy : y ∈ range f) :
    g y = x ↔ f x = y := by
  obtain ⟨t, rfl⟩ := hy
  constructor
  · intro h; rw [hgf] at h; rw [h]
  · intro h; rw [← h, hgf]

/-- Problem 2(i): if `f` is increasing and positive, the graph of `f⁻¹` (the reflection of
the graph of `f` in the diagonal) lies in the right half-plane, and `f⁻¹` is increasing. -/
theorem problem2_i {f g : ℝ → ℝ} (hf : StrictMono f) (hpos : ∀ x, 0 < f x)
    (hgf : ∀ x, g (f x) = x) :
    StrictMonoOn g (range f) ∧ range f ⊆ Ioi 0 ∧ ∀ x, ∀ y ∈ range f, g y = x ↔ f x = y :=
  ⟨problem3 hf hgf, by rintro _ ⟨x, rfl⟩; exact hpos x, fun x y hy => inv_graph hgf hy⟩

/-- Problem 2(ii): increasing and negative: `f⁻¹` is increasing, with graph in the left
half-plane. -/
theorem problem2_ii {f g : ℝ → ℝ} (hf : StrictMono f) (hneg : ∀ x, f x < 0)
    (hgf : ∀ x, g (f x) = x) :
    StrictMonoOn g (range f) ∧ range f ⊆ Iio 0 ∧ ∀ x, ∀ y ∈ range f, g y = x ↔ f x = y :=
  ⟨problem3 hf hgf, by rintro _ ⟨x, rfl⟩; exact hneg x, fun x y hy => inv_graph hgf hy⟩

/-- Problem 2(iii): decreasing and positive: `f⁻¹` is decreasing, with graph in the right
half-plane. -/
theorem problem2_iii {f g : ℝ → ℝ} (hf : StrictAnti f) (hpos : ∀ x, 0 < f x)
    (hgf : ∀ x, g (f x) = x) :
    StrictAntiOn g (range f) ∧ range f ⊆ Ioi 0 ∧ ∀ x, ∀ y ∈ range f, g y = x ↔ f x = y :=
  ⟨problem3_anti hf hgf, by rintro _ ⟨x, rfl⟩; exact hpos x, fun x y hy => inv_graph hgf hy⟩

/-- Problem 2(iv): decreasing and negative: `f⁻¹` is decreasing, with graph in the left
half-plane. -/
theorem problem2_iv {f g : ℝ → ℝ} (hf : StrictAnti f) (hneg : ∀ x, f x < 0)
    (hgf : ∀ x, g (f x) = x) :
    StrictAntiOn g (range f) ∧ range f ⊆ Iio 0 ∧ ∀ x, ∀ y ∈ range f, g y = x ↔ f x = y :=
  ⟨problem3_anti hf hgf, by rintro _ ⟨x, rfl⟩; exact hneg x, fun x y hy => inv_graph hgf hy⟩

/-! ## Problem 7(iv) -/

/-- Problem 7(iv): `(x + 1)/(x² + 1)` has derivative `(1 − 2x − x²)/(x² + 1)²`, which
vanishes at `−1 ± √2`; the function is one-one on `(−∞, −1 − √2]`, on
`[−1 − √2, −1 + √2]` and on `[−1 + √2, ∞)` (decreasing, increasing, decreasing). -/
theorem problem7_iv :
    StrictAntiOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Iic (-1 - √2)) ∧
      StrictMonoOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Icc (-1 - √2) (-1 + √2)) ∧
      StrictAntiOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ici (-1 + √2)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hd : ∀ x : ℝ, HasDerivAtPoint (fun x => (x + 1) / (x ^ 2 + 1)) x
      ((1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2) := fun x =>
    Bridge.of_hasDerivAt ((((hasDerivAt_id' x).add_const 1).fun_div
      ((hasDerivAt_pow 2 x).add_const 1) (by positivity)).congr_deriv (by norm_num; ring))
  refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd huv
    have hv' : v ≤ -1 - √2 := hv
    have hneg : 1 - 2 * ξ - ξ ^ 2 < 0 := by nlinarith [hξ.2]
    have : (1 - 2 * ξ - ξ ^ 2) / (ξ ^ 2 + 1) ^ 2 < 0 := div_neg_of_neg_of_pos hneg (by positivity)
    show (v + 1) / (v ^ 2 + 1) < (u + 1) / (u ^ 2 + 1)
    nlinarith [mul_neg_of_neg_of_pos this (sub_pos.mpr huv)]
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd huv
    have hpos : 0 < 1 - 2 * ξ - ξ ^ 2 := by nlinarith [hξ.1, hξ.2, hu.1, hv.2]
    have : 0 < (1 - 2 * ξ - ξ ^ 2) / (ξ ^ 2 + 1) ^ 2 := div_pos hpos (by positivity)
    show (u + 1) / (u ^ 2 + 1) < (v + 1) / (v ^ 2 + 1)
    nlinarith [mul_pos this (sub_pos.mpr huv)]
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd huv
    have hu' : -1 + √2 ≤ u := hu
    have hneg : 1 - 2 * ξ - ξ ^ 2 < 0 := by nlinarith [hξ.1]
    have : (1 - 2 * ξ - ξ ^ 2) / (ξ ^ 2 + 1) ^ 2 < 0 := div_neg_of_neg_of_pos hneg (by positivity)
    show (v + 1) / (v ^ 2 + 1) < (u + 1) / (u ^ 2 + 1)
    nlinarith [mul_neg_of_neg_of_pos this (sub_pos.mpr huv)]

/-! ## Problems 11(c), 13(c), 14, 16: implicit differentiation -/

/-- Problem 11(c): differentiating `f(x)⁵ + f(x) + x = 0` gives `f'(x) = −1/(5f(x)⁴ + 1)`. -/
theorem problem11_c {f : ℝ → ℝ} {x d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint f x d)
    (heq : ∀ y, |y - x| < η → f y ^ 5 + f y + y = 0) : d = -1 / (5 * f x ^ 4 + 1) := by
  have h1 : HasDerivAtPoint (fun y => f y ^ 5 + f y + y) x (5 * f x ^ 4 * d + d + 1) :=
    Bridge.of_hasDerivAt (((((Bridge.to_hasDerivAt hd).fun_pow 5).fun_add
      (Bridge.to_hasDerivAt hd)).fun_add (hasDerivAt_id' x)).congr_deriv (by norm_num))
  have := deriv_unique h1 (deriv_zero_of_eq_near hη heq)
  have hpos : 0 < 5 * f x ^ 4 + 1 := by positivity
  rw [eq_div_iff hpos.ne']
  linarith

/-- Problem 13(c): differentiating `f(x)³ − 3f(x) = x` gives `(3f(x)² − 3) f'(x) = 1`,
so `f(x) ≠ ±1` and `f'(x) = 1/(3f(x)² − 3)`. -/
theorem problem13_c {f : ℝ → ℝ} {x d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint f x d)
    (heq : ∀ y, |y - x| < η → f y ^ 3 - 3 * f y = y) :
    3 * f x ^ 2 - 3 ≠ 0 ∧ d = 1 / (3 * f x ^ 2 - 3) := by
  have h1 : HasDerivAtPoint (fun y => f y ^ 3 - 3 * f y - y) x ((3 * f x ^ 2 - 3) * d - 1) :=
    Bridge.of_hasDerivAt (((((Bridge.to_hasDerivAt hd).fun_pow 3).fun_sub
      ((Bridge.to_hasDerivAt hd).const_mul 3)).fun_sub (hasDerivAt_id' x)).congr_deriv
        (by norm_num; ring))
  have := deriv_unique h1 (deriv_zero_of_eq_near (c := 0) hη fun y hy => by
    have := heq y hy; linarith)
  have hne : 3 * f x ^ 2 - 3 ≠ 0 := by
    intro h0; rw [h0] at this; linarith
  exact ⟨hne, by rw [eq_div_iff hne]; linarith⟩

/-- Problem 14(a): for a function defined implicitly by `x³ + y³ = 7`,
`f'(x) = −x²/f(x)²` and `f''(x) = −14x/f(x)⁵`. -/
theorem problem14_a {f f' : ℝ → ℝ} {x d₂ η : ℝ} (hη : 0 < η)
    (hd : ∀ y, |y - x| < η → HasDerivAtPoint f y (f' y)) (hd₂ : HasDerivAtPoint f' x d₂)
    (heq : ∀ y, |y - x| < η → y ^ 3 + f y ^ 3 = 7) (hfx : f x ≠ 0) :
    f' x = -x ^ 2 / f x ^ 2 ∧ d₂ = -14 * x / f x ^ 5 := by
  -- first derivatives, at every point near `x` where `f ≠ 0`
  have first : ∀ y, |y - x| < η → f y ≠ 0 → f' y = -y ^ 2 / f y ^ 2 := by
    intro y hy hfy
    have hη' : 0 < η - |y - x| := by linarith
    have h1 : HasDerivAtPoint (fun z => z ^ 3 + f z ^ 3) y (3 * y ^ 2 + 3 * f y ^ 2 * f' y) :=
      Bridge.of_hasDerivAt (((hasDerivAt_pow 3 y).fun_add
        ((Bridge.to_hasDerivAt (hd y hy)).fun_pow 3)).congr_deriv (by norm_num))
    have := deriv_unique h1 (deriv_zero_of_eq_near hη' fun z hz => heq z (by
      calc |z - x| = |(z - y) + (y - x)| := by ring_nf
        _ ≤ |z - y| + |y - x| := abs_add_le _ _
        _ < η := by linarith))
    rw [eq_div_iff (pow_ne_zero 2 hfy)]
    linarith
  have hfc : ContinuousAtPoint f x := Chapter09.theorem1 ⟨_, hd x (by simpa using hη)⟩
  obtain ⟨δ, hδ, hne⟩ := ne_zero_near hfc hfx
  have hf1 := first x (by simpa using hη) hfx
  refine ⟨hf1, ?_⟩
  -- `f' = −y²/f²` near `x`, so `f''(x)` is the derivative of `−y²/f(y)²`
  have hq : HasDerivAtPoint (fun y => -y ^ 2 / f y ^ 2) x
      ((f x ^ 2 * (-(2 * x)) - (-x ^ 2) * (2 * f x * f' x)) / (f x ^ 2) ^ 2) :=
    Bridge.of_hasDerivAt (((hasDerivAt_pow 2 x).neg.fun_div
      ((Bridge.to_hasDerivAt (hd x (by simpa using hη))).fun_pow 2)
      (pow_ne_zero 2 hfx)).congr_deriv (by simp; ring))
  have hloc : ∀ y, |y - x| < min δ η → (fun y => -y ^ 2 / f y ^ 2) y = f' y := fun y hy =>
    (first y (lt_of_lt_of_le hy (min_le_right _ _)) (hne y (lt_of_lt_of_le hy (min_le_left _ _)))).symm
  have := deriv_unique (Chapter09.problem21_b (lt_min hδ hη) hloc hq) hd₂
  rw [← this, hf1]
  have h7 : x ^ 3 + f x ^ 3 = 7 := heq x (by simpa using hη)
  field_simp
  linear_combination (-(2 * x)) * h7

/-- Problem 14(b), second part: for the branch with `f(−1) = 2`, `f''(−1) = 7/16`. -/
theorem problem14_b' {f f' : ℝ → ℝ} {d₂ η : ℝ} (hη : 0 < η)
    (hd : ∀ y, |y - -1| < η → HasDerivAtPoint f y (f' y)) (hd₂ : HasDerivAtPoint f' (-1) d₂)
    (heq : ∀ y, |y - -1| < η → y ^ 3 + f y ^ 3 = 7) (hf : f (-1) = 2) :
    f' (-1) = -1 / 4 ∧ d₂ = 7 / 16 := by
  obtain ⟨h1, h2⟩ := problem14_a hη hd hd₂ heq (by rw [hf]; norm_num)
  rw [hf] at h1 h2
  constructor
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- Problem 16: the Leibnizian computation `4y³ y' + 3y² y' + y + x y' = 0`,
`y' = −y/(4y³ + 3y² + x)`, written in our notation: if `f(t)⁴ + f(t)³ + t f(t) = 1`
near `x` and `f` is differentiable at `x`, then
`4f(x)³ f'(x) + 3f(x)² f'(x) + f(x) + x f'(x) = 0`, and so
`f'(x) = −f(x)/(4f(x)³ + 3f(x)² + x)` when the denominator is not `0`. -/
theorem problem16 {f : ℝ → ℝ} {x d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint f x d)
    (heq : ∀ t, |t - x| < η → f t ^ 4 + f t ^ 3 + t * f t = 1) :
    4 * f x ^ 3 * d + 3 * f x ^ 2 * d + f x + x * d = 0 ∧
      (4 * f x ^ 3 + 3 * f x ^ 2 + x ≠ 0 → d = -f x / (4 * f x ^ 3 + 3 * f x ^ 2 + x)) := by
  have F := Bridge.to_hasDerivAt hd
  have h1 : HasDerivAtPoint (fun t => f t ^ 4 + f t ^ 3 + t * f t) x
      (4 * f x ^ 3 * d + 3 * f x ^ 2 * d + f x + x * d) :=
    Bridge.of_hasDerivAt (((F.fun_pow 4).fun_add (F.fun_pow 3)).fun_add
      ((hasDerivAt_id' x).fun_mul F) |>.congr_deriv (by norm_num; ring))
  have e := deriv_unique h1 (deriv_zero_of_eq_near hη heq)
  exact ⟨e, fun hne => by rw [eq_div_iff hne]; linarith⟩

/-! ## Problem 17: Theorem 5 in Leibnizian notation -/

/-- Problem 17: Theorem 5 reads `dx/dy = 1/(dy/dx)`, where `dx/dy` (the derivative of
`f⁻¹`) is to be computed at `y = f(x)`.  For `y = xⁿ`, `x = y^{1/n}` (`x, y > 0`) the
computation `dx^{1/n}/dx = 1/(dy/dx)`… means: the derivative of `t ↦ t^{1/n}` at `x` is
`1/(n y^{n−1})` with `y = x^{1/n}` — which agrees with `(1/n) x^{1/n − 1}`. -/
theorem problem17 {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun t => t ^ n) (x ^ ((n:ℝ)⁻¹)) (n * (x ^ ((n:ℝ)⁻¹)) ^ (n - 1)) ∧
      HasDerivAtPoint (fun t => t ^ ((n:ℝ)⁻¹)) x (1 / (n * (x ^ ((n:ℝ)⁻¹)) ^ (n - 1))) ∧
      1 / (n * (x ^ ((n:ℝ)⁻¹)) ^ (n - 1)) = (n:ℝ)⁻¹ * x ^ ((n:ℝ)⁻¹ - 1) := by
  set r := x ^ ((n:ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx _
  have hrn : r ^ n = x := Real.rpow_inv_natCast_pow hx.le hn
  have heq : 1 / (n * r ^ (n - 1)) = (n:ℝ)⁻¹ * x ^ ((n:ℝ)⁻¹ - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Real.rpow_sub_one hx.ne', ← hr, ← hrn, Nat.succ_sub_one, pow_succ]
    field_simp
  refine ⟨Chapter10.theorem6 r n, ?_, heq⟩
  rw [heq]; exact root_deriv hn hx

/-! ## Problem 24: reflection in the antidiagonal -/

/-- The reflection of the graph of `f` through the graph of `−I` (the antidiagonal),
`(x, y) ↦ (−y, −x)`, as a relation. -/
def antiReflect (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ x, a = -f x ∧ b = -x

/-- Problem 24: the reflection of the graph of `f` in the antidiagonal is again the graph
of a function exactly when `f` is one-one (and then it is the graph of `x ↦ −f⁻¹(−x)`). -/
theorem problem24 (f : ℝ → ℝ) :
    (IsFunctionRel (antiReflect f) ↔ Function.Injective f) ∧
      ∀ g : ℝ → ℝ, (∀ x, g (f x) = x) → ∀ a b, antiReflect f a b → b = -g (-a) := by
  refine ⟨⟨fun h u v huv => ?_, fun hinj a b c ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ => ?_⟩,
    fun g hg a b ⟨x, h1, h2⟩ => by rw [h1, h2, neg_neg, hg]⟩
  · have := h (-f u) (-u) (-v) ⟨u, rfl, rfl⟩ ⟨v, by rw [huv], rfl⟩
    linarith
  · have : f x = f y := by linarith
    rw [hx2, hy2, hinj this]

/-! ## Problem 10: the Schwarzian derivative of `f⁻¹` -/

/-- Problem 10: suppose `f', f'', f'''` exist everywhere and `f'` never vanishes (so `Df`
exists everywhere), and `g = f⁻¹`.  (a) At every point `b = f(a)` of the domain of `f⁻¹`,
`g'`, `g''`, `g'''` exist (they are `1/f'(g)`, `−f''(g)/f'(g)³` and
`−f'''(g)/f'(g)⁴ + 3f''(g)²/f'(g)⁵`) and `g'(b) ≠ 0`, so `Dg(b)` exists; and
(b) `D(f⁻¹)(b) = −Df(f⁻¹(b)) · ((f⁻¹)'(b))²`. -/
theorem problem10 {f f1 f2 f3 g : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f2 x)) (hf2 : ∀ x, HasDerivAtPoint f2 x (f3 x))
    (hne : ∀ x, f1 x ≠ 0) (hgf : ∀ x, g (f x) = x) (a : ℝ) :
    HasDerivAtPoint g (f a) (1 / f1 (g (f a))) ∧
      HasDerivAtPoint (fun y => 1 / f1 (g y)) (f a) (-f2 (g (f a)) / f1 (g (f a)) ^ 3) ∧
      HasDerivAtPoint (fun y => -f2 (g y) / f1 (g y) ^ 3) (f a)
        (-f3 (g (f a)) / f1 (g (f a)) ^ 4 + 3 * f2 (g (f a)) ^ 2 / f1 (g (f a)) ^ 5) ∧
      1 / f1 (g (f a)) ≠ 0 ∧
      schwarzian (1 / f1 (g (f a))) (-f2 (g (f a)) / f1 (g (f a)) ^ 3)
          (-f3 (g (f a)) / f1 (g (f a)) ^ 4 + 3 * f2 (g (f a)) ^ 2 / f1 (g (f a)) ^ 5) =
        -schwarzian (f1 (g (f a))) (f2 (g (f a))) (f3 (g (f a))) * (1 / f1 (g (f a))) ^ 2 := by
  rw [hgf]
  have hinj : InjOn f univ := fun u _ v _ h => by rw [← hgf u, h, hgf]
  have hG : HasDerivAtPoint g (f a) (1 / f1 a) :=
    theorem5' ordConnected_univ (fun x _ => Chapter09.theorem1 ⟨_, hf x⟩) hinj
      (fun x _ => hgf x) one_pos (subset_univ _) (hf a) (hne a)
  have hA := Bridge.to_hasDerivAt hG
  have hF1 : HasDerivAt (fun y => f1 (g y)) (f2 a * (1 / f1 a)) (f a) := by
    have h := (Bridge.to_hasDerivAt (hf1 (g (f a)))).comp (f a) hA; rw [hgf] at h; exact h
  have hF2 : HasDerivAt (fun y => f2 (g y)) (f3 a * (1 / f1 a)) (f a) := by
    have h := (Bridge.to_hasDerivAt (hf2 (g (f a)))).comp (f a) hA; rw [hgf] at h; exact h
  have e : g (f a) = a := hgf a
  have h1 := hne a
  refine ⟨hG, ?_, ?_, by simpa using h1, ?_⟩
  · refine Bridge.of_hasDerivAt (((hasDerivAt_const (f a) (1:ℝ)).fun_div hF1
      (by rw [e]; exact h1)).congr_deriv ?_)
    rw [e]; field_simp; ring
  · refine Bridge.of_hasDerivAt ((hF2.fun_neg.fun_div (hF1.fun_pow 3)
      (by rw [e]; exact pow_ne_zero 3 h1)).congr_deriv ?_)
    rw [e]; field_simp; ring
  · unfold schwarzian; field_simp; ring

/-! ## Problem 12(c): the functions defined implicitly by `y³ − 3y = x` -/

/-- A continuous function on an interval that takes values below and above `c` takes
the value `c`. -/
theorem ivt_crosses {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint f x) {x y c : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hfx : f x < c) (hfy : c < f y) : ∃ z ∈ I, f z = c := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨z, hz, h⟩ := Chapter07.theorem4 hxy (fun t ht => hc t (hI.out hx hy ht)) ⟨hfx, hfy⟩
    exact ⟨z, hI.out hx hy ⟨hz.1.le, hz.2.le⟩, h⟩
  · linarith
  · obtain ⟨z, hz, h⟩ := Chapter07.theorem5 hxy (fun t ht => hc t (hI.out hy hx ht)) ⟨hfx, hfy⟩
    exact ⟨z, hI.out hy hx ⟨hz.1.le, hz.2.le⟩, h⟩

/-- Problem 12(c), necessity: a differentiable `f` with `f(x)³ − 3f(x) = x` on an open
interval `I` never takes the values `±1` (differentiate!), so by the Intermediate Value
Theorem it stays in one of the three branches `y < −1`, `−1 < y < 1`, `y > 1` of
`y³ − 3y`; accordingly `I ⊆ (−∞, 2)`, `I ⊆ (−2, 2)` or `I ⊆ (−2, ∞)`.  (On each branch
`y³ − 3y` is one-one, so `f` is the inverse of that branch: `problem12_c_unique`.) -/
theorem problem12_c {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hopen : ∀ x ∈ I, ∃ η > 0, ∀ y, |y - x| < η → y ∈ I)
    (hd : ∀ x ∈ I, DifferentiableAtPoint f x) (heq : ∀ x ∈ I, f x ^ 3 - 3 * f x = x) :
    (∀ x ∈ I, f x < -1 ∧ x < 2) ∨ (∀ x ∈ I, -1 < f x ∧ f x < 1 ∧ -2 < x ∧ x < 2) ∨
      (∀ x ∈ I, 1 < f x ∧ -2 < x) := by
  have hne : ∀ x ∈ I, f x ≠ -1 ∧ f x ≠ 1 := by
    intro x hx
    obtain ⟨η, hη, hball⟩ := hopen x hx
    obtain ⟨d, hdx⟩ := hd x hx
    have := (problem13_c hη hdx fun y hy => heq y (hball y hy)).1
    constructor <;> intro h <;> rw [h] at this <;> norm_num at this
  have hc : ∀ x ∈ I, ContinuousAtPoint f x := fun x hx => Chapter09.theorem1 (hd x hx)
  have hval : ∀ x ∈ I, x = f x ^ 3 - 3 * f x := fun x hx => (heq x hx).symm
  by_cases h1 : ∃ x ∈ I, f x < -1
  · obtain ⟨x, hx, hfx⟩ := h1
    left
    intro y hy
    have hfy : f y < -1 := by
      by_contra h; push_neg at h
      obtain ⟨z, hz, hfz⟩ := ivt_crosses hI hc hx hy hfx (lt_of_le_of_ne h (hne y hy).1.symm)
      exact (hne z hz).1 hfz
    refine ⟨hfy, ?_⟩
    rw [hval y hy]; nlinarith [sq_nonneg (f y + 1)]
  by_cases h2 : ∃ x ∈ I, 1 < f x
  · obtain ⟨x, hx, hfx⟩ := h2
    right; right
    intro y hy
    have hfy : 1 < f y := by
      by_contra h; push_neg at h
      obtain ⟨z, hz, hfz⟩ := ivt_crosses hI hc hy hx (lt_of_le_of_ne h (hne y hy).2) hfx
      exact (hne z hz).2 hfz
    refine ⟨hfy, ?_⟩
    rw [hval y hy]; nlinarith [sq_nonneg (f y - 1)]
  push_neg at h1 h2
  right; left
  intro y hy
  have a1 : -1 < f y := lt_of_le_of_ne (h1 y hy) (hne y hy).1.symm
  have a2 : f y < 1 := lt_of_le_of_ne (h2 y hy) (hne y hy).2
  refine ⟨a1, a2, ?_, ?_⟩ <;> rw [hval y hy]
  · nlinarith [sq_nonneg (f y - 1)]
  · nlinarith [sq_nonneg (f y + 1)]

/-- On each branch, `y³ − 3y` is one-one, so two solutions in the same branch agree. -/
theorem problem12_c_unique {y z : ℝ}
    (h : (y < -1 ∧ z < -1) ∨ (-1 < y ∧ y < 1 ∧ -1 < z ∧ z < 1) ∨ (1 < y ∧ 1 < z))
    (e : y ^ 3 - 3 * y = z ^ 3 - 3 * z) : y = z := by
  have key : (y - z) * (y ^ 2 + y * z + z ^ 2 - 3) = 0 := by linear_combination e
  rcases mul_eq_zero.mp key with h0 | h0
  · linarith
  · exfalso
    rcases h with ⟨a, b⟩ | ⟨a, b, c, d⟩ | ⟨a, b⟩
    · nlinarith [mul_pos (neg_pos.mpr (show y + 1 < 0 by linarith))
        (neg_pos.mpr (show z + 1 < 0 by linarith))]
    · nlinarith [mul_pos (show 0 < y + 1 by linarith) (show 0 < 1 - y by linarith),
        mul_pos (show 0 < z + 1 by linarith) (show 0 < 1 - z by linarith),
        mul_pos (show 0 < 1 + y by linarith) (show 0 < 1 - z by linarith),
        mul_pos (show 0 < 1 - y by linarith) (show 0 < 1 + z by linarith)]
    · nlinarith [mul_pos (show 0 < y - 1 by linarith) (show 0 < z - 1 by linarith)]

/-- An inverse of `h` on an open interval `K` where `h' ≠ 0` exists on `J` and is
differentiable, with derivative `1/h'(f⁻¹)` (Theorem 5). -/
theorem branch_inverse {h h' : ℝ → ℝ} {K J : Set ℝ} (hK : K.OrdConnected)
    (hKo : ∀ y ∈ K, ∃ η > 0, Icc (y - η) (y + η) ⊆ K) (hd : ∀ y, HasDerivAtPoint h y (h' y))
    (hinj : InjOn h K) (hne : ∀ y ∈ K, h' y ≠ 0) (hsurj : ∀ x ∈ J, ∃ y ∈ K, h y = x)
    (hmaps : ∀ y ∈ K, h y ∈ J) :
    ∃ f : ℝ → ℝ, ∀ x ∈ J, f x ∈ K ∧ h (f x) = x ∧ HasDerivAtPoint f x (1 / h' (f x)) := by
  classical
  choose F hFK hFh using hsurj
  set f : ℝ → ℝ := fun x => if hx : x ∈ J then F x hx else 0 with hf
  have hfJ : ∀ x (hx : x ∈ J), f x = F x hx := fun x hx => by simp [hf, hx]
  have hgf : ∀ t ∈ K, f (h t) = t := fun t ht => by
    rw [hfJ _ (hmaps t ht)]
    exact hinj (hFK _ _) ht (hFh _ _)
  refine ⟨f, fun x hx => ⟨by rw [hfJ x hx]; exact hFK x hx, by rw [hfJ x hx]; exact hFh x hx, ?_⟩⟩
  have hfK : f x ∈ K := by rw [hfJ x hx]; exact hFK x hx
  have hhf : h (f x) = x := by rw [hfJ x hx]; exact hFh x hx
  obtain ⟨η, hη, hball⟩ := hKo _ hfK
  have := theorem5' hK (fun y _ => Chapter09.theorem1 ⟨_, hd y⟩) hinj hgf hη hball
    (hd (f x)) (hne _ hfK)
  rwa [hhf] at this

theorem cubic_deriv (y : ℝ) : HasDerivAtPoint (fun y => y ^ 3 - 3 * y) y (3 * y ^ 2 - 3) :=
  Bridge.of_hasDerivAt (((hasDerivAt_pow 3 y).fun_sub ((hasDerivAt_id' y).const_mul 3)).congr_deriv
    (by norm_num))

/-- Problem 12(c), existence: each branch of `y³ − 3y` has a differentiable inverse:
on `(−∞, 2)` with values `< −1`, on `(−2, 2)` with values in `(−1, 1)`, and on `(−2, ∞)`
with values `> 1`; each satisfies `f(x)³ − 3f(x) = x` and `f' = 1/(3f² − 3)`. -/
theorem problem12_c_exists :
    (∃ f : ℝ → ℝ, ∀ x ∈ Iio (2:ℝ), f x < -1 ∧ f x ^ 3 - 3 * f x = x ∧
      HasDerivAtPoint f x (1 / (3 * f x ^ 2 - 3))) ∧
    (∃ f : ℝ → ℝ, ∀ x ∈ Ioo (-2:ℝ) 2, f x ∈ Ioo (-1:ℝ) 1 ∧ f x ^ 3 - 3 * f x = x ∧
      HasDerivAtPoint f x (1 / (3 * f x ^ 2 - 3))) ∧
    (∃ f : ℝ → ℝ, ∀ x ∈ Ioi (-2:ℝ), 1 < f x ∧ f x ^ 3 - 3 * f x = x ∧
      HasDerivAtPoint f x (1 / (3 * f x ^ 2 - 3))) := by
  have hcont : ∀ a b, ContinuousOnIcc (fun y : ℝ => y ^ 3 - 3 * y) a b := fun a b y _ =>
    Chapter09.theorem1 ⟨_, cubic_deriv y⟩
  have mono : ∀ {K : Set ℝ}, K.OrdConnected → (∀ y ∈ K, 0 < 3 * y ^ 2 - 3) →
      InjOn (fun y : ℝ => y ^ 3 - 3 * y) K := by
    intro K hK hpos
    have : StrictMonoOn (fun y : ℝ => y ^ 3 - 3 * y) K := by
      intro u hu v hv huv
      obtain ⟨ξ, hξ, h⟩ := mvt_global cubic_deriv huv
      have := hpos ξ (hK.out hu hv ⟨hξ.1.le, hξ.2.le⟩)
      show u ^ 3 - 3 * u < v ^ 3 - 3 * v
      nlinarith [mul_pos this (sub_pos.mpr huv)]
    exact this.injOn
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := branch_inverse (K := Iio (-1)) (J := Iio 2) ordConnected_Iio
      (fun y hy => ⟨(-1 - y) / 2, by simp at hy; linarith, fun t ht => by
        simp only [mem_Iio]; simp at hy; linarith [ht.2]⟩) cubic_deriv
      (mono ordConnected_Iio fun y hy => by simp at hy; nlinarith)
      (fun y hy => by simp at hy; nlinarith)
      (fun x hx => by
        simp only [mem_Iio] at hx ⊢
        set M := |x| + 2
        have hM : 2 ≤ M := by simp [M]
        have hM4 : 0 ≤ M * (M ^ 2 - 4) := mul_nonneg (by linarith) (by nlinarith)
        have hlow : (-M) ^ 3 - 3 * -M < x := by nlinarith [le_abs_self x, neg_abs_le x]
        obtain ⟨y, hy, hy'⟩ := Chapter07.theorem4 (show -M < -1 by linarith) (hcont _ _)
          (c := x) ⟨hlow, by norm_num; exact hx⟩
        exact ⟨y, hy.2, hy'⟩)
      (fun y hy => by simp at hy ⊢; nlinarith [sq_nonneg (y + 1)])
    exact ⟨f, fun x hx => ⟨(hf x hx).1, (hf x hx).2⟩⟩
  · obtain ⟨f, hf⟩ := branch_inverse (K := Ioo (-1) 1) (J := Ioo (-2) 2) ordConnected_Ioo
      (fun y hy => ⟨min (y + 1) (1 - y) / 2, by
        have := hy.1; have := hy.2; exact div_pos (lt_min (by linarith) (by linarith)) two_pos,
        fun t ht => ⟨by
          have := hy.1; have := ht.1; have := min_le_left (y + 1) (1 - y); linarith, by
          have := hy.2; have := ht.2; have := min_le_right (y + 1) (1 - y); linarith⟩⟩) cubic_deriv
      (by
        have : StrictAntiOn (fun y : ℝ => y ^ 3 - 3 * y) (Ioo (-1) 1) := by
          intro u hu v hv huv
          obtain ⟨ξ, hξ, h⟩ := mvt_global cubic_deriv huv
          have : 3 * ξ ^ 2 - 3 < 0 := by nlinarith [hu.1, hv.2, hξ.1, hξ.2]
          show v ^ 3 - 3 * v < u ^ 3 - 3 * u
          nlinarith [mul_neg_of_neg_of_pos this (sub_pos.mpr huv)]
        exact this.injOn)
      (fun y hy => by nlinarith [hy.1, hy.2])
      (fun x hx => by
        obtain ⟨y, hy, hy'⟩ := Chapter07.theorem5 (show (-1:ℝ) < 1 by norm_num) (hcont _ _)
          (c := x) ⟨by norm_num; exact hx.1, by norm_num; exact hx.2⟩
        exact ⟨y, hy, hy'⟩)
      (fun y hy => ⟨by nlinarith [hy.1, hy.2, sq_nonneg (y - 1)],
        by nlinarith [hy.1, hy.2, sq_nonneg (y + 1)]⟩)
    exact ⟨f, fun x hx => ⟨(hf x hx).1, (hf x hx).2⟩⟩
  · obtain ⟨f, hf⟩ := branch_inverse (K := Ioi 1) (J := Ioi (-2)) ordConnected_Ioi
      (fun y hy => ⟨(y - 1) / 2, by simp at hy; linarith, fun t ht => by
        simp only [mem_Ioi]; simp at hy; linarith [ht.1]⟩) cubic_deriv
      (mono ordConnected_Ioi fun y hy => by simp at hy; nlinarith)
      (fun y hy => by simp at hy; nlinarith)
      (fun x hx => by
        simp only [mem_Ioi] at hx ⊢
        set M := |x| + 2
        have hM : 2 ≤ M := by simp [M]
        have hM4 : 0 ≤ M * (M ^ 2 - 4) := mul_nonneg (by linarith) (by nlinarith)
        have hhigh : x < M ^ 3 - 3 * M := by nlinarith [le_abs_self x, neg_abs_le x]
        obtain ⟨y, hy, hy'⟩ := Chapter07.theorem4 (show (1:ℝ) < M by linarith) (hcont _ _)
          (c := x) ⟨by norm_num; exact hx, hhigh⟩
        exact ⟨y, hy.1, hy'⟩)
      (fun y hy => by simp at hy ⊢; nlinarith [sq_nonneg (y - 1)])
    exact ⟨f, fun x hx => ⟨(hf x hx).1, (hf x hx).2⟩⟩

/-! ## Problem 21: higher derivatives of `f⁻¹`

`NthDerivExistsAt n f a` is Spivak's "`f⁽ⁿ⁾(a)` exists" (the same notion as
`Chapter10.NthDerivExists` of Problem 10-19, restated here so that this file depends
only on built modules): for `n = 1` differentiability at `a`, and for `n + 2` that `f'`
exists on an interval around `a` and `(f')⁽ⁿ⁺¹⁾(a)` exists. -/

/-- "`f⁽ⁿ⁾(a)` exists". -/
def NthDerivExistsAt : ℕ → (ℝ → ℝ) → ℝ → Prop
  | 0, _, _ => True
  | 1, f, a => DifferentiableAtPoint f a
  | n + 2, f, a => ∃ f' : ℝ → ℝ, ∃ δ > 0,
      (∀ x, |x - a| < δ → HasDerivAtPoint f x (f' x)) ∧ NthDerivExistsAt (n + 1) f' a

theorem nthAt_mono : ∀ (n : ℕ) {f : ℝ → ℝ} {a : ℝ},
    NthDerivExistsAt (n + 1) f a → NthDerivExistsAt n f a
  | 0, _, _, _ => trivial
  | 1, f, a, ⟨f', δ, hδ, hd, _⟩ => ⟨f' a, hd a (by simpa using hδ)⟩
  | n + 2, f, a, ⟨f', δ, hδ, hd, h⟩ => ⟨f', δ, hδ, hd, nthAt_mono (n + 1) h⟩

theorem nthAt_diff : ∀ (n : ℕ) {f : ℝ → ℝ} {a : ℝ},
    NthDerivExistsAt (n + 1) f a → DifferentiableAtPoint f a
  | 0, _, _, h => h
  | n + 1, _, _, h => nthAt_diff n (nthAt_mono (n + 1) h)

theorem nthAt_const : ∀ (n : ℕ) (c a : ℝ), NthDerivExistsAt n (fun _ => c) a
  | 0, _, _ => trivial
  | 1, c, a => ⟨0, hasDeriv_const c a⟩
  | n + 2, c, a => ⟨fun _ => 0, 1, one_pos, fun x _ => hasDeriv_const c x, nthAt_const (n + 1) 0 a⟩

theorem nthAt_add : ∀ (n : ℕ) {f g : ℝ → ℝ} {a : ℝ},
    NthDerivExistsAt n f a → NthDerivExistsAt n g a → NthDerivExistsAt n (fun x => f x + g x) a
  | 0, _, _, _, _, _ => trivial
  | 1, f, g, a, ⟨df, hf⟩, ⟨dg, hg⟩ => ⟨df + dg, Chapter10.theorem3 hf hg⟩
  | n + 2, f, g, a, ⟨f', δ₁, hδ₁, hf, hf'⟩, ⟨g', δ₂, hδ₂, hg, hg'⟩ =>
    ⟨fun x => f' x + g' x, min δ₁ δ₂, lt_min hδ₁ hδ₂,
      fun x hx => Chapter10.theorem3 (hf x (lt_of_lt_of_le hx (min_le_left _ _)))
        (hg x (lt_of_lt_of_le hx (min_le_right _ _))),
      nthAt_add (n + 1) hf' hg'⟩

theorem nthAt_mul : ∀ (n : ℕ) {f g : ℝ → ℝ} {a : ℝ},
    NthDerivExistsAt n f a → NthDerivExistsAt n g a → NthDerivExistsAt n (fun x => f x * g x) a
  | 0, _, _, _, _, _ => trivial
  | 1, f, g, a, ⟨df, hf⟩, ⟨dg, hg⟩ => ⟨_, Chapter10.theorem4 hf hg⟩
  | n + 2, f, g, a, hF, hG => by
    obtain ⟨f', δ₁, hδ₁, hf, hf'⟩ := hF
    obtain ⟨g', δ₂, hδ₂, hg, hg'⟩ := hG
    have hF1 : NthDerivExistsAt (n + 1) f a := nthAt_mono (n + 1) ⟨f', δ₁, hδ₁, hf, hf'⟩
    have hG1 : NthDerivExistsAt (n + 1) g a := nthAt_mono (n + 1) ⟨g', δ₂, hδ₂, hg, hg'⟩
    exact ⟨fun x => f' x * g x + f x * g' x, min δ₁ δ₂, lt_min hδ₁ hδ₂,
      fun x hx => Chapter10.theorem4 (hf x (lt_of_lt_of_le hx (min_le_left _ _)))
        (hg x (lt_of_lt_of_le hx (min_le_right _ _))),
      nthAt_add (n + 1) (nthAt_mul (n + 1) hf' hG1) (nthAt_mul (n + 1) hF1 hg')⟩

theorem nthAt_comp : ∀ (n : ℕ) {f g : ℝ → ℝ} {a : ℝ},
    NthDerivExistsAt n f (g a) → NthDerivExistsAt n g a → NthDerivExistsAt n (fun x => f (g x)) a
  | 0, _, _, _, _, _ => trivial
  | 1, f, g, a, ⟨df, hf⟩, ⟨dg, hg⟩ => ⟨_, Chapter10.theorem9 hg hf⟩
  | n + 2, f, g, a, hF, hG => by
    obtain ⟨f', δ₁, hδ₁, hf, hf'⟩ := hF
    obtain ⟨g', δ₂, hδ₂, hg, hg'⟩ := hG
    have hG1 : NthDerivExistsAt (n + 1) g a := nthAt_mono (n + 1) ⟨g', δ₂, hδ₂, hg, hg'⟩
    have hgc : ContinuousAtPoint g a := Chapter09.theorem1 ⟨g' a, hg a (by simpa using hδ₂)⟩
    obtain ⟨δ₃, hδ₃, hc⟩ := hgc δ₁ hδ₁
    refine ⟨fun x => f' (g x) * g' x, min δ₂ δ₃, lt_min hδ₂ hδ₃, fun x hx => ?_,
      nthAt_mul (n + 1) (nthAt_comp (n + 1) hf' hG1) hg'⟩
    have := Chapter10.theorem9 (hg x (lt_of_lt_of_le hx (min_le_left _ _)))
      (hf (g x) (hc x (lt_of_lt_of_le hx (min_le_right _ _))))
    simp only [Function.comp_def] at this
    exact this

/-- `1/p` has an `n`-th derivative at `a` if `p` does and `p(a) ≠ 0`. -/
theorem nthAt_recip : ∀ (n : ℕ) {p : ℝ → ℝ} {a : ℝ},
    NthDerivExistsAt n p a → p a ≠ 0 → NthDerivExistsAt n (fun x => 1 / p x) a
  | 0, _, _, _, _ => trivial
  | 1, p, a, ⟨d, hd⟩, h0 => ⟨_, Chapter10.theorem7 hd h0⟩
  | n + 2, p, a, hP, h0 => by
    obtain ⟨p', δ, hδ, hp, hp'⟩ := hP
    have hP1 : NthDerivExistsAt (n + 1) p a := nthAt_mono (n + 1) ⟨p', δ, hδ, hp, hp'⟩
    have hpc : ContinuousAtPoint p a := Chapter09.theorem1 ⟨p' a, hp a (by simpa using hδ)⟩
    obtain ⟨δ', hδ', hne⟩ := ne_zero_near hpc h0
    refine ⟨fun x => (-1 * p' x) * (1 / (p x * p x)), min δ δ', lt_min hδ hδ', fun x hx => ?_,
      nthAt_mul (n + 1) (nthAt_mul (n + 1) (nthAt_const (n + 1) (-1) a) hp')
        (nthAt_recip (n + 1) (nthAt_mul (n + 1) hP1 hP1) (mul_ne_zero h0 h0))⟩
    have hx0 := hne x (lt_of_lt_of_le hx (min_le_right _ _))
    have := Chapter10.theorem7 (hp x (lt_of_lt_of_le hx (min_le_left _ _))) hx0
    convert this using 1
    field_simp

/-- Problem 21: if `f⁽ᵏ⁾(f⁻¹(b))` exists and `f'(f⁻¹(b)) ≠ 0`, then `(f⁻¹)⁽ᵏ⁾(b)` exists.
(`g` is an inverse of `f` on an interval around `b`, continuous there, as Theorem 3
provides.)  The induction uses `(f⁻¹)' = 1/(f' ∘ f⁻¹)` near `b`, Problem 10-19 for the
composite, and the reciprocal rule.

**Correction to Spivak:** the hypothesis "and is nonzero" must refer to `f'(f⁻¹(b))`, not
to `f⁽ᵏ⁾(f⁻¹(b))`: for `f(x) = x³`, `f'''(0) = 6 ≠ 0`, yet `f⁻¹ = ∛` is not even
differentiable at `0` (`problem21_literal_false`). -/
theorem problem21 : ∀ (k : ℕ) {f g : ℝ → ℝ} {b η : ℝ}, 0 < η →
    (∀ y, |y - b| < η → f (g y) = y) → (∀ y, |y - b| < η → ContinuousAtPoint g y) →
    (∀ d, HasDerivAtPoint f (g b) d → d ≠ 0) →
    NthDerivExistsAt k f (g b) → NthDerivExistsAt k g b
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | 1, f, g, b, η, hη, hfg, hgc, hne, ⟨d, hd⟩ =>
    ⟨_, theorem5 hη hfg rfl (hgc b (by simpa using hη)) hd (hne d hd)⟩
  | k + 2, f, g, b, η, hη, hfg, hgc, hne, hF => by
    have hF1 : NthDerivExistsAt (k + 1) f (g b) := nthAt_mono (k + 1) hF
    have IH := problem21 (k + 1) hη hfg hgc hne hF1
    obtain ⟨f', δ, hδ, hf', hF'⟩ := hF
    have hf'c : ContinuousAtPoint f' (g b) := Chapter09.theorem1 (nthAt_diff k hF')
    have hf'0 : f' (g b) ≠ 0 := hne _ (hf' (g b) (by simpa using hδ))
    obtain ⟨δ', hδ', hne'⟩ := ne_zero_near hf'c hf'0
    obtain ⟨δ'', hδ'', hgcb⟩ := hgc b (by simpa using hη) (min δ δ') (lt_min hδ hδ')
    refine ⟨fun y => 1 / f' (g y), min η δ'', lt_min hη hδ'', fun y hy => ?_,
      nthAt_recip (k + 1) (nthAt_comp (k + 1) hF' IH) hf'0⟩
    have hyη : |y - b| < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hgy := hgcb y (lt_of_lt_of_le hy (min_le_right _ _))
    have hgy1 : |g y - g b| < δ := lt_of_lt_of_le hgy (min_le_left _ _)
    have hgy2 : |g y - g b| < δ' := lt_of_lt_of_le hgy (min_le_right _ _)
    refine theorem5 (η := η - |y - b|) (by linarith) (fun z hz => hfg z ?_) rfl (hgc y hyη)
      (hf' (g y) hgy1) (hne' (g y) hgy2)
    calc |z - b| = |(z - y) + (y - b)| := by ring_nf
      _ ≤ |z - y| + |y - b| := abs_add_le _ _
      _ < η := by linarith

/-- The literal reading of Problem 21 is false: `f(x) = x³` has `f'''(0) = 6 ≠ 0`, but
the inverse `∛` has no third (indeed no first) derivative at `0 = f(0)`. -/
theorem problem21_literal_false :
    NthDerivExistsAt 3 (fun x => x ^ 3) (cbrt 0) ∧ HasDerivAtPoint (fun x => 6 * x) 0 6 ∧
      ¬ NthDerivExistsAt 3 cbrt 0 := by
  have h6 : ∀ x : ℝ, HasDerivAtPoint (fun x => 6 * x) x 6 := fun x => by
    simpa using hasDeriv_linear 6 0 x
  refine ⟨⟨fun x => 3 * x ^ 2, 1, one_pos, fun x _ => ?_, fun x => 6 * x, 1, one_pos,
    fun x _ => ?_, ⟨6, h6 _⟩⟩, h6 0, fun h => theorem4_example cbrt_pow (nthAt_diff 2 h)⟩
  · simpa using hasDeriv_cube x
  · convert Chapter10.theorem5 3 (hasDeriv_sq x) using 1; ring

/-! ## Problem 26: a continuous decreasing minorant -/

/-- The broken line through the points `(m, f(m + 1))`, `m ∈ ℤ`. -/
noncomputable def brokenLine (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (⌊x⌋ + 1) + (x - ⌊x⌋) * (f (⌊x⌋ + 2) - f (⌊x⌋ + 1))

/-- The segment of the broken line over `[m, m + 1]`. -/
def brokenSeg (f : ℝ → ℝ) (m : ℤ) (x : ℝ) : ℝ := f (m + 1) + (x - m) * (f (m + 2) - f (m + 1))

theorem brokenLine_eq (f : ℝ → ℝ) (m : ℤ) {x : ℝ} (hx : x ∈ Icc (m : ℝ) (m + 1)) :
    brokenLine f x = brokenSeg f m x := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · have hfl : ⌊x⌋ = m + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (m + 1)
    simp only [brokenLine, brokenSeg]; rw [hfl, h]; push_cast; ring_nf
  · have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hx.1, h⟩
    simp only [brokenLine, brokenSeg, hfl]

theorem brokenLine_floor_mem (x : ℝ) : x ∈ Icc ((⌊x⌋ : ℤ) : ℝ) (⌊x⌋ + 1) :=
  ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

/-- Problem 26(a): if `f > 0` is decreasing, there is a continuous decreasing `g` with
`0 < g ≤ f` — the broken line through the points `(m, f(m + 1))`. -/
theorem problem26_a {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x) (hdec : StrictAnti f) :
    (∀ x, ContinuousAtPoint (brokenLine f) x) ∧ StrictAnti (brokenLine f) ∧
      ∀ x, 0 < brokenLine f x ∧ brokenLine f x ≤ f x := by
  have hslope : ∀ m : ℤ, f ((m : ℝ) + 2) - f (m + 1) < 0 := fun m => by
    have := hdec (show (m : ℝ) + 1 < m + 2 by linarith); linarith
  have hsegc : ∀ m : ℤ, Continuous (brokenSeg f m) := fun m => by unfold brokenSeg; fun_prop
  have hbound : ∀ x, 0 < brokenLine f x ∧ brokenLine f x ≤ f x := by
    intro x
    have hx := brokenLine_floor_mem x
    rw [brokenLine_eq f ⌊x⌋ hx]
    have hs := hslope ⌊x⌋
    have h1 := hpos ((⌊x⌋ : ℝ) + 2)
    have h2 : f ((⌊x⌋ : ℝ) + 1) ≤ f x := hdec.antitone hx.2
    unfold brokenSeg
    constructor
    · nlinarith [hx.1, hx.2]
    · nlinarith [hx.1]
  refine ⟨fun x => ?_, fun x y hxy => ?_, hbound⟩
  · apply Bridge.of_continuousAt
    set m := ⌊x⌋
    have h1 : ContinuousOn (brokenLine f) (Icc ((m - 1 : ℤ) : ℝ) ((m - 1 : ℤ) + 1)) :=
      (hsegc (m - 1)).continuousOn.congr fun t ht => brokenLine_eq f (m - 1) ht
    have h2 : ContinuousOn (brokenLine f) (Icc (m : ℝ) (m + 1)) :=
      (hsegc m).continuousOn.congr fun t ht => brokenLine_eq f m ht
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have hU : Icc ((m - 1 : ℤ) : ℝ) ((m - 1 : ℤ) + 1) ∪ Icc (m : ℝ) (m + 1) = Icc ((m : ℝ) - 1) (m + 1) := by
      push_cast; rw [sub_add_cancel]; exact Icc_union_Icc_eq_Icc (by linarith) (by linarith)
    rw [hU] at h3
    exact h3.continuousAt (Icc_mem_nhds (by linarith [Int.floor_le x]) (Int.lt_floor_add_one x))
  · have hx := brokenLine_floor_mem x
    have hy := brokenLine_floor_mem y
    rw [brokenLine_eq f _ hx, brokenLine_eq f _ hy]
    have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy.le
    rcases eq_or_lt_of_le hfl with h | h
    · rw [← h]; unfold brokenSeg
      nlinarith [hslope ⌊x⌋]
    · have hx' : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
      have hle : (⌊x⌋ : ℝ) + 2 ≤ ⌊y⌋ + 1 := by
        have : ⌊x⌋ + 1 ≤ ⌊y⌋ := h
        have : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ⌊y⌋ := by exact_mod_cast this
        push_cast at this; linarith
      have hmid : f ((⌊y⌋ : ℝ) + 1) ≤ f ((⌊x⌋ : ℝ) + 2) := hdec.antitone hle
      unfold brokenSeg
      nlinarith [hslope ⌊x⌋, hslope ⌊y⌋, hy.1]

/-- Problem 26(b): we can even arrange `lim_{x→∞} g(x)/f(x) = 0`: take the broken line
divided by `1 + eˣ`. -/
theorem problem26_b {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x) (hdec : StrictAnti f) :
    ∃ g : ℝ → ℝ, (∀ x, ContinuousAtPoint g x) ∧ StrictAnti g ∧ (∀ x, 0 < g x ∧ g x ≤ f x) ∧
      ApproachesAtTop (fun x => g x / f x) 0 := by
  obtain ⟨hc, hanti, hb⟩ := problem26_a hpos hdec
  have he : ∀ x, 0 < 1 + Real.exp x := fun x => by positivity
  refine ⟨fun x => brokenLine f x / (1 + Real.exp x), fun x => ?_, fun x y hxy => ?_,
    fun x => ⟨div_pos (hb x).1 (he x), ?_⟩, fun ε hε => ⟨1 / ε, fun x hx => ?_⟩⟩
  · apply Bridge.of_continuousAt
    exact (Bridge.to_continuousAt (hc x)).div (by fun_prop) (he x).ne'
  · show brokenLine f y / (1 + Real.exp y) < brokenLine f x / (1 + Real.exp x)
    have h1 := hanti hxy
    have h2 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
    rw [div_lt_div_iff₀ (he y) (he x)]
    nlinarith [(hb y).1, (hb x).1, Real.exp_pos x]
  · calc brokenLine f x / (1 + Real.exp x) ≤ brokenLine f x / 1 :=
          div_le_div_of_nonneg_left (hb x).1.le one_pos (by linarith [Real.exp_pos x])
      _ ≤ f x := by rw [div_one]; exact (hb x).2
  · have hx0 : 0 < x := lt_trans (by positivity) hx
    have hq : 0 ≤ brokenLine f x / (1 + Real.exp x) / f x :=
      div_nonneg (div_nonneg (hb x).1.le (he x).le) (hpos x).le
    rw [sub_zero, abs_of_nonneg hq, div_div, div_lt_iff₀ (mul_pos (he x) (hpos x))]
    have hex := Real.add_one_le_exp x
    have : 1 < ε * x := by rwa [div_lt_iff₀ hε, mul_comm] at hx
    nlinarith [(hb x).2, hpos x, mul_le_mul_of_nonneg_left hex (hpos x).le]

end Chapter12
end Spivak
