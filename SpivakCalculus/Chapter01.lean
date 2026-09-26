/-
# Spivak, *Calculus*, Chapter 1: Basic Properties of Numbers

Spivak's Chapter 1 lists twelve properties P1–P12 and derives the familiar
algebra of numbers from them.  P1–P9 say that the numbers form a field; P10–P12
(trichotomy, closure of the positives under `+` and `·`) make it an ordered
field.  So the faithful setting for this chapter is an arbitrary linearly
ordered field, which in current Mathlib is spelled

    [Field F] [LinearOrder F] [IsStrictOrderedRing F]

and we use that wherever Spivak's problem really is a consequence of P1–P12.
Problems that mention `√`, `∛`, `π` or `2^x` need more than P1–P12; those are
stated over `ℝ`, and that is flagged in each case.

Every numbered problem of the chapter appears below, with Spivak's numbering
(`problem4_xiii` is Problem 4, part (xiii)).
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Spivak
namespace Chapter01

open Finset

/-! ## The setting

`F` is an arbitrary ordered field: exactly properties P1–P12. -/

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ## Results proved in the text of Chapter 1 -/

/-- Page 4: if `a + x = a` for one `a`, then `x = 0`.  This is the sense in
which P2 characterises `0`. -/
theorem eq_zero_of_add_self_eq (a x : F) (h : a + x = a) : x = 0 := by
  have := congrArg (fun t => -a + t) h
  simpa [← add_assoc] using this

/-- Page 6: `a ≠ 0` may be cancelled from a product. -/
theorem eq_of_mul_eq_mul_left' {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  mul_left_cancel₀ ha h

/-- Page 6: a product is zero only if a factor is. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero' {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  mul_eq_zero.mp h

/-- Page 6: the sample equation `(x-1)(x-2) = 0`. -/
theorem sample_quadratic (x : F) : (x - 1) * (x - 2) = 0 ↔ x = 1 ∨ x = 2 := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Page 7: `a - b = b - a` forces `a = b`.  (Spivak's proof needs `1 + 1 ≠ 0`,
which is why this cannot follow from P1–P9 alone; cf. Problem 25.) -/
theorem eq_of_sub_comm {a b : F} (h : a - b = b - a) : a = b := by linarith

/-- Page 7: `a · 0 = 0`, a consequence of the distributive law P9. -/
theorem mul_zero' (a : F) : a * 0 = 0 := mul_zero a

/-- Page 7: `(-a) · b = -(a · b)`. -/
theorem neg_mul' (a b : F) : (-a) * b = -(a * b) := neg_mul a b

/-- Page 8: the product of two negatives is positive, as forced by P1–P9. -/
theorem neg_mul_neg' (a b : F) : (-a) * (-b) = a * b := neg_mul_neg a b

/-- Page 8: the factorisation used to solve `x² - 3x + 2 = 0`. -/
theorem factor_quadratic (x : F) : (x - 1) * (x - 2) = x ^ 2 - 3 * x + 2 := by ring

/-- Page 10: transitivity of `<`, derived from P10–P12. -/
theorem lt_trans' {a b c : F} (h₁ : a < b) (h₂ : b < c) : a < c := lt_trans h₁ h₂

/-- Page 10: adding the same number preserves `<`. -/
theorem add_lt_add_right' {a b : F} (h : a < b) (c : F) : a + c < b + c := by linarith

/-- Page 10: the product of two negative numbers is positive. -/
theorem mul_pos_of_neg_of_neg' {a b : F} (ha : a < 0) (hb : b < 0) : 0 < a * b :=
  mul_pos_of_neg_of_neg ha hb

/-- Page 10: squares of nonzero numbers are positive. -/
theorem sq_pos_of_ne_zero {a : F} (h : a ≠ 0) : 0 < a ^ 2 := by positivity

/-- Page 10: in particular `1 > 0`, since `1 = 1²`. -/
theorem one_pos' : (0 : F) < 1 := one_pos

/-- **Theorem 1** (page 11), the triangle inequality: `|a + b| ≤ |a| + |b|`.

Spivak's proof is by the four sign cases; we give that proof rather than
citing Mathlib's `abs_add_le`. -/
theorem theorem1 (a b : F) : |a + b| ≤ |a| + |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · -- case (1): a ≥ 0, b ≥ 0; equality holds
    rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith : (0:F) ≤ a + b)]
  · -- case (2): a ≥ 0, b ≤ 0
    rw [abs_of_nonneg ha, abs_of_nonpos hb]
    rcases le_total 0 (a + b) with hab | hab
    · rw [abs_of_nonneg hab]; linarith
    · rw [abs_of_nonpos hab]; linarith
  · -- case (3): a ≤ 0, b ≥ 0, symmetric to case (2)
    rw [abs_of_nonpos ha, abs_of_nonneg hb]
    rcases le_total 0 (a + b) with hab | hab
    · rw [abs_of_nonneg hab]; linarith
    · rw [abs_of_nonpos hab]; linarith
  · -- case (4): a ≤ 0, b ≤ 0; equality holds
    rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith : a + b ≤ (0:F))]
    linarith

/-- Page 12: equality in Theorem 1 exactly when `a` and `b` have the same sign
(or one is `0`). -/
theorem theorem1_eq_iff (a b : F) : |a + b| = |a| + |b| ↔ 0 ≤ a * b := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases mul_neg_iff.mp hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_pos ha, abs_of_neg hb] at h
      rcases le_total 0 (a + b) with hab | hab
      · rw [abs_of_nonneg hab] at h; linarith
      · rw [abs_of_nonpos hab] at h; linarith
    · rw [abs_of_neg ha, abs_of_pos hb] at h
      rcases le_total 0 (a + b) with hab | hab
      · rw [abs_of_nonneg hab] at h; linarith
      · rw [abs_of_nonpos hab] at h; linarith
  · intro h
    rcases mul_nonneg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith : (0:F) ≤ a + b)]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith : a + b ≤ (0:F))]
      ring

/-- Page 12: `1 + 1 ≠ 0` in an ordered field.  Spivak stresses that this needs
P10–P12 (Problem 25 exhibits a field where it fails). -/
theorem one_add_one_ne_zero : (1 : F) + 1 ≠ 0 := by
  have : (0:F) < 1 + 1 := by linarith [one_pos' (F := F)]
  exact ne_of_gt this

/-! ## Problem 1 -/

theorem problem1_i {a x : F} (ha : a ≠ 0) (h : a * x = a) : x = 1 := by
  field_simp at h; exact h

theorem problem1_ii (x y : F) : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring

theorem problem1_iii {x y : F} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have : (x - y) * (x + y) = 0 := by rw [← problem1_ii]; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (by linarith [sub_eq_zero.mp h1])
  · exact Or.inr (by linarith)

theorem problem1_iv (x y : F) : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring

/-- Part (v): `xⁿ - yⁿ = (x - y)(xⁿ⁻¹ + xⁿ⁻²y + ⋯ + yⁿ⁻¹)`, with the middle
factor written as a finite sum. -/
theorem problem1_v (x y : F) (n : ℕ) :
    x ^ n - y ^ n = (x - y) * ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i) := by
  rw [mul_comm, geom_sum₂_mul]

theorem problem1_vi (x y : F) : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by ring

/-- Part (vi), general form: `xⁿ + yⁿ` factors through `x + y` when `n` is odd. -/
theorem problem1_vi' (x y : F) (n : ℕ) (hn : Odd n) : (x + y) ∣ (x ^ n + y ^ n) := by
  simpa using Odd.add_dvd_pow_add_pow x y hn

/-! ## Problem 2

The "proof" that `2 = 1` divides by `x - y`, which is `0` under the assumption
`x = y`.  Every step before that is sound: we show the valid step really does
hold, and that the conclusion drawn from it does not. -/

theorem problem2_valid_step (x y : F) (h : x = y) : (x + y) * (x - y) = y * (x - y) := by
  subst h; ring

theorem problem2_invalid_conclusion :
    ¬ ∀ x y : F, x = y → x + y = y := by
  intro h
  have := h 1 1 rfl
  have h1 : (1:F) + 1 = 1 := this
  have : (1:F) = 0 := by linarith
  exact one_ne_zero this

/-- The cancellation actually used is valid only when `x - y ≠ 0`. -/
theorem problem2_cancellation {x y z : F} (h : z ≠ 0) (he : x * z = y * z) : x = y :=
  mul_right_cancel₀ h he

/-! ## Problem 3 -/

theorem problem3_i (a b c : F) (hb : b ≠ 0) (hc : c ≠ 0) : a / b = a * c / (b * c) := by
  field_simp

theorem problem3_ii (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  field_simp
  try ring

theorem problem3_iii (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  field_simp

theorem problem3_iv (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = a * c / (d * b) := by
  field_simp
  try ring

theorem problem3_v (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = a * d / (b * c) := by
  field_simp

theorem problem3_vi (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = b * c := by
  rw [div_eq_div_iff hb hd, mul_comm b c]

/-- The last question of Problem 3: when is `a/b = b/a`? -/
theorem problem3_vi' (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b = b / a ↔ a = b ∨ a = -b := by
  rw [div_eq_div_iff hb ha]
  constructor
  · intro h; exact problem1_iii (show a ^ 2 = b ^ 2 by nlinarith)
  · rintro (rfl | rfl) <;> ring

/-- A helper used repeatedly in Problem 4: a product of two linear factors is
positive exactly outside the interval between the roots. -/
theorem prod_pos_iff (x a b : F) (hab : a ≤ b) :
    (x - a) * (x - b) > 0 ↔ x < a ∨ b < x := by
  rw [gt_iff_lt, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-! ## Problem 4

"Find all numbers `x` for which …".  Each part is stated as an `iff` describing
the solution set.  Parts (iii), (vi), (ix)–(xii) mention `√`, `∛`, `π` or
exponentials, so they are stated over `ℝ`. -/

theorem problem4_i (x : F) : 4 - x < 3 - 2 * x ↔ x < -1 := by constructor <;> intro h <;> linarith

theorem problem4_ii (x : F) : 5 - x ^ 2 < 8 := by nlinarith [sq_nonneg x]

theorem problem4_iii (x : ℝ) : 5 - x ^ 2 < -2 ↔ Real.sqrt 7 < |x| := by
  rw [show (5 - x ^ 2 < -2) ↔ (7 < x ^ 2) by constructor <;> intro h <;> linarith,
    ← Real.sqrt_lt_sqrt_iff (by norm_num), Real.sqrt_sq_eq_abs]

theorem problem4_iv (x : F) : (x - 1) * (x - 3) > 0 ↔ x < 1 ∨ 3 < x :=
  prod_pos_iff x 1 3 (by norm_num)

theorem problem4_v (x : F) : x ^ 2 - 2 * x + 2 > 0 := by nlinarith [sq_nonneg (x - 1)]

theorem problem4_vi (x : ℝ) :
    x ^ 2 + x + 1 > 2 ↔ x < (-1 - Real.sqrt 5) / 2 ∨ (-1 + Real.sqrt 5) / 2 < x := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [show (x ^ 2 + x + 1 > 2) ↔
      (x - (-1 - Real.sqrt 5) / 2) * (x - (-1 + Real.sqrt 5) / 2) > 0 by
    constructor <;> intro h <;> nlinarith [h5]]
  exact prod_pos_iff x _ _ (by linarith)

theorem problem4_vii (x : F) : x ^ 2 - x + 10 > 16 ↔ x < -2 ∨ 3 < x := by
  rw [show (x ^ 2 - x + 10 > 16) ↔ (x - (-2)) * (x - 3) > 0 by
    constructor <;> intro h <;> nlinarith]
  exact prod_pos_iff x (-2) 3 (by norm_num)

theorem problem4_viii (x : F) : x ^ 2 + x + 1 > 0 := by nlinarith [sq_nonneg (2 * x + 1)]

theorem problem4_ix (x : ℝ) :
    (x - Real.pi) * (x + 5) * (x - 3) > 0 ↔ (-5 < x ∧ x < 3) ∨ Real.pi < x := by
  have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
  constructor
  · intro h
    rcases le_or_gt x (-5) with hx | hx
    · exfalso
      have a1 : x - Real.pi < 0 := by linarith
      have a2 : x + 5 ≤ 0 := by linarith
      have a3 : x - 3 < 0 := by linarith
      have p : 0 ≤ (x - Real.pi) * (x + 5) := by nlinarith
      nlinarith
    · rcases lt_or_ge x 3 with hx3 | hx3
      · exact Or.inl ⟨hx, hx3⟩
      · rcases lt_or_ge Real.pi x with hp | hp
        · exact Or.inr hp
        · exfalso
          have a1 : x - Real.pi ≤ 0 := by linarith
          have a2 : (0:ℝ) < x + 5 := by linarith
          have a3 : (0:ℝ) ≤ x - 3 := by linarith
          have p : (x - Real.pi) * (x + 5) ≤ 0 := by nlinarith
          nlinarith
  · rintro (⟨h1, h2⟩ | h)
    · have a1 : x - Real.pi < 0 := by linarith
      have a2 : (0:ℝ) < x + 5 := by linarith
      have a3 : x - 3 < 0 := by linarith
      have p : (x - Real.pi) * (x + 5) < 0 := mul_neg_of_neg_of_pos a1 a2
      exact mul_pos_of_neg_of_neg p a3
    · have a1 : (0:ℝ) < x - Real.pi := by linarith
      have a2 : (0:ℝ) < x + 5 := by linarith
      have a3 : (0:ℝ) < x - 3 := by linarith
      exact mul_pos (mul_pos a1 a2) a3

theorem problem4_x (x : ℝ) :
    (x - (2:ℝ) ^ ((1:ℝ)/3)) * (x - Real.sqrt 2) > 0 ↔
      x < (2:ℝ) ^ ((1:ℝ)/3) ∨ Real.sqrt 2 < x := by
  have hlt : (2:ℝ) ^ ((1:ℝ)/3) < Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr (by norm_num)
  exact prod_pos_iff x _ _ hlt.le

theorem problem4_xi (x : ℝ) : (2:ℝ) ^ x < 8 ↔ x < 3 := by
  rw [show (8:ℝ) = (2:ℝ) ^ (3:ℝ) by norm_num [Real.rpow_natCast]]
  exact Real.rpow_lt_rpow_left_iff (by norm_num)

theorem problem4_xii (x : ℝ) : x + (3:ℝ) ^ x < 4 ↔ x < 1 := by
  have hmono : StrictMono fun t : ℝ => t + (3:ℝ) ^ t := by
    intro a b hab
    have : (3:ℝ) ^ a < (3:ℝ) ^ b := Real.rpow_lt_rpow_left_iff (by norm_num) |>.mpr hab
    simp only []; linarith
  have h1 : ((1:ℝ) + (3:ℝ) ^ (1:ℝ)) = 4 := by norm_num [Real.rpow_natCast]
  calc x + (3:ℝ) ^ x < 4 ↔ (fun t : ℝ => t + (3:ℝ) ^ t) x < (fun t : ℝ => t + (3:ℝ) ^ t) 1 := by
        simp only []; rw [h1]
    _ ↔ x < 1 := hmono.lt_iff_lt

theorem problem4_xiii (x : F) (hx : x ≠ 0) (hx1 : x ≠ 1) :
    1 / x + 1 / (1 - x) > 0 ↔ (0 < x ∧ x < 1) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have key : 1 / x + 1 / (1 - x) = 1 / (x * (1 - x)) := by field_simp; ring
  rw [key, gt_iff_lt, one_div_pos, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by linarith⟩
    · exfalso; linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, by linarith⟩

theorem problem4_xiv (x : F) : (x - 1) / (x + 1) > 0 ↔ x < -1 ∨ 1 < x := by
  rcases eq_or_ne (x + 1) 0 with h | h
  · rw [h, div_zero]
    constructor
    · intro hc; exact absurd hc (lt_irrefl 0)
    · rintro (hc | hc) <;> linarith
  · rw [gt_iff_lt, div_pos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (hc | hc)
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩

/-! ## Problem 5 -/

theorem problem5_i {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d := by linarith
theorem problem5_ii {a b : F} (h : a < b) : -b < -a := by linarith
theorem problem5_iii {a b c d : F} (h1 : a < b) (h2 : c > d) : a - c < b - d := by linarith
theorem problem5_iv {a b c : F} (h1 : a < b) (h2 : 0 < c) : a * c < b * c :=
  mul_lt_mul_of_pos_right h1 h2
theorem problem5_v {a b c : F} (h1 : a < b) (h2 : c < 0) : a * c > b * c := by nlinarith
theorem problem5_vi {a : F} (h : 1 < a) : a ^ 2 > a := by nlinarith
theorem problem5_vii {a : F} (h1 : 0 < a) (h2 : a < 1) : a ^ 2 < a := by nlinarith
theorem problem5_viii {a b c d : F} (h1 : 0 ≤ a) (h2 : a < b) (h3 : 0 ≤ c) (h4 : c < d) :
    a * c < b * d := by nlinarith
theorem problem5_ix {a b : F} (h1 : 0 ≤ a) (h2 : a < b) : a ^ 2 < b ^ 2 := by nlinarith
theorem problem5_x {a b : F} (h1 : 0 ≤ a) (h2 : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by nlinarith

/-! ## Problem 6 -/

theorem problem6_a {x y : F} (h1 : 0 ≤ x) (h2 : x < y) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n < y ^ n := pow_lt_pow_left₀ h2 h1 (by omega)

theorem problem6_b {x y : F} (h : x < y) {n : ℕ} (hn : Odd n) : x ^ n < y ^ n :=
  hn.strictMono_pow h

theorem problem6_c {x y : F} {n : ℕ} (hn : Odd n) (h : x ^ n = y ^ n) : x = y :=
  hn.strictMono_pow.injective h

theorem problem6_d {x y : F} {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (h : x ^ n = y ^ n) :
    x = y ∨ x = -y := by
  have habs : |x| = |y| := by
    by_contra hc
    rcases lt_or_gt_of_ne hc with hlt | hlt
    · have hp := pow_lt_pow_left₀ hlt (abs_nonneg x) hn0
      rw [← abs_pow, ← abs_pow, h] at hp
      exact lt_irrefl _ hp
    · have hp := pow_lt_pow_left₀ hlt (abs_nonneg y) hn0
      rw [← abs_pow, ← abs_pow, h] at hp
      exact lt_irrefl _ hp
  exact abs_eq_abs.mp habs

/-! ## Problem 7

`0 < a < b → a < √(ab) < (a+b)/2 < b`.  Needs `√`, so it is stated over `ℝ`. -/

theorem problem7 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a < Real.sqrt (a * b) ∧ Real.sqrt (a * b) < (a + b) / 2 ∧ (a + b) / 2 < b := by
  have hb : 0 < b := ha.trans hab
  have hab0 : 0 ≤ a * b := (mul_pos ha hb).le
  refine ⟨?_, ?_, by linarith⟩
  · calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ < Real.sqrt (a * b) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · calc Real.sqrt (a * b) < Real.sqrt (((a + b) / 2) ^ 2) :=
          Real.sqrt_lt_sqrt hab0 (by nlinarith [sq_nonneg (a - b)])
      _ = (a + b) / 2 := Real.sqrt_sq (by linarith)

/-- The non-strict form Spivak notes: `√(ab) ≤ (a+b)/2` for all `a, b ≥ 0`
(the arithmetic–geometric mean inequality for two numbers). -/
theorem problem7_amgm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  calc Real.sqrt (a * b) ≤ Real.sqrt (((a + b) / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
    _ = (a + b) / 2 := Real.sqrt_sq (by linarith)

/-! ## Problem 8

Starting from P'10–P'13 (stated for an abstract relation `lt`), recover
P10–P12 for the set `P = {a | lt 0 a}`. -/

section Problem8

variable {K : Type*} [Field K] (lt : K → K → Prop)
  (P10' : ∀ a b : K, (a = b ∧ ¬ lt a b ∧ ¬ lt b a) ∨ (lt a b ∧ a ≠ b ∧ ¬ lt b a) ∨
    (lt b a ∧ a ≠ b ∧ ¬ lt a b))
  (P11' : ∀ a b c : K, lt a b → lt b c → lt a c)
  (P12' : ∀ a b c : K, lt a b → lt (a + c) (b + c))
  (P13' : ∀ a b c : K, lt a b → lt 0 c → lt (a * c) (b * c))

include P10' P12' in
/-- **P10** (trichotomy): exactly one of `a = 0`, `a ∈ P`, `-a ∈ P`. -/
theorem problem8_P10 (a : K) :
    (a = 0 ∧ ¬ lt 0 a ∧ ¬ lt 0 (-a)) ∨ (lt 0 a ∧ a ≠ 0 ∧ ¬ lt 0 (-a)) ∨
      (lt 0 (-a) ∧ a ≠ 0 ∧ ¬ lt 0 a) := by
  have key : ∀ x y : K, lt x y ↔ lt 0 (y - x) := by
    intro x y
    constructor
    · intro h; have := P12' x y (-x) h; simpa [sub_eq_add_neg] using this
    · intro h; have := P12' 0 (y - x) x h; simpa using this
  rcases P10' 0 a with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨h1.symm, h2, ?_⟩
    intro hc
    rw [key] at hc
    simp only [sub_zero] at hc
    rw [← h1] at hc
    simp at hc
    exact h2 (by rw [← h1]; simpa using hc)
  · exact Or.inr (Or.inl ⟨h1, fun hc => h2 hc.symm, by
      intro hcon
      have e1 : lt 0 (-a) := hcon
      have e2 : lt (0 + a) (-a + a) := P12' 0 (-a) a e1
      simp at e2
      exact h3 e2⟩)
  · refine Or.inr (Or.inr ⟨?_, fun hc => h2 hc.symm, h3⟩)
    have := P12' a 0 (-a) h1
    simpa using this

include P11' P12' in
/-- **P11**: `P` is closed under addition. -/
theorem problem8_P11 {a b : K} (ha : lt 0 a) (hb : lt 0 b) : lt 0 (a + b) := by
  have h1 : lt (0 + b) (a + b) := P12' 0 a b ha
  rw [zero_add] at h1
  exact P11' 0 b (a + b) hb h1

include P13' in
/-- **P12**: `P` is closed under multiplication. -/
theorem problem8_P12 {a b : K} (ha : lt 0 a) (hb : lt 0 b) : lt 0 (a * b) := by
  have := P13' 0 a b ha hb
  rwa [zero_mul] at this

end Problem8

/-! ## Problem 9

Rewrite each expression with fewer absolute value signs. -/

theorem problem9_i :
    |Real.sqrt 2 + Real.sqrt 3 - Real.sqrt 5 + Real.sqrt 7| =
      Real.sqrt 2 + Real.sqrt 3 - Real.sqrt 5 + Real.sqrt 7 := by
  refine abs_of_nonneg ?_
  have h57 : Real.sqrt 5 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  linarith

theorem problem9_ii (a b : F) : |(|a + b| - |a| - |b|)| = |a| + |b| - |a + b| := by
  rw [abs_of_nonpos (by linarith [theorem1 a b])]; ring

theorem problem9_iii (a b c : F) :
    |(|a + b| + |c| - |a + b + c|)| = |a + b| + |c| - |a + b + c| := by
  refine abs_of_nonneg ?_
  have := theorem1 (a + b) c
  linarith

theorem problem9_iv (x y : F) : |x ^ 2 - 2 * x * y + y ^ 2| = (x - y) ^ 2 := by
  rw [show x ^ 2 - 2 * x * y + y ^ 2 = (x - y) ^ 2 by ring]
  exact abs_of_nonneg (sq_nonneg _)

theorem problem9_v :
    |(|Real.sqrt 2 + Real.sqrt 3| - |Real.sqrt 5 - Real.sqrt 7|)| =
      Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5 - Real.sqrt 7 := by
  have h57 : Real.sqrt 5 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h27 : Real.sqrt 7 < Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5 := by
    have e7 : Real.sqrt 7 < 3 := by
      calc Real.sqrt 7 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 := by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq]; norm_num
    have e2 : 1 < Real.sqrt 2 := by
      calc (1:ℝ) = Real.sqrt 1 := by simp
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have e3 : 1 < Real.sqrt 3 := by
      calc (1:ℝ) = Real.sqrt 1 := by simp
        _ < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have e5 : 1 < Real.sqrt 5 := by
      calc (1:ℝ) = Real.sqrt 1 := by simp
        _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [abs_of_nonneg (show (0:ℝ) ≤ Real.sqrt 2 + Real.sqrt 3 by linarith),
    abs_of_nonpos (show Real.sqrt 5 - Real.sqrt 7 ≤ 0 by linarith),
    abs_of_nonneg (show (0:ℝ) ≤ Real.sqrt 2 + Real.sqrt 3 - -(Real.sqrt 5 - Real.sqrt 7) by
      linarith)]
  ring

/-! ## Problem 10

Remove the absolute value signs, treating cases separately. -/

theorem problem10_i (a b : F) :
    |a + b| - |b| = if 0 ≤ a + b then (if 0 ≤ b then a else a + 2 * b)
                    else (if 0 ≤ b then -a - 2 * b else -a) := by
  split_ifs with hab hb hb
  · rw [abs_of_nonneg hab, abs_of_nonneg hb]; ring
  · rw [abs_of_nonneg hab, abs_of_neg (not_le.mp hb)]; ring
  · rw [abs_of_neg (not_le.mp hab), abs_of_nonneg hb]; ring
  · rw [abs_of_neg (not_le.mp hab), abs_of_neg (not_le.mp hb)]; ring

/-- Part (ii), with *no* absolute value signs left: four cases according to the
position of `x` relative to `-1, 0, 1`. -/
theorem problem10_ii (x : F) :
    |(|x| - 1)| = if 1 ≤ x then x - 1 else if 0 ≤ x then 1 - x
      else if -1 < x then 1 + x else -x - 1 := by
  split_ifs with h1 h2 h3
  · rw [abs_of_nonneg (by linarith : (0:F) ≤ x), abs_of_nonneg (by linarith)]
  · rw [abs_of_nonneg h2, abs_of_nonpos (by linarith [not_le.mp h1])]; ring
  · rw [abs_of_neg (not_le.mp h2), abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_neg (not_le.mp h2), abs_of_nonneg (by linarith [not_lt.mp h3])]

/-- Part (iii), with no absolute value signs left. -/
theorem problem10_iii (x : F) : |x| - |x ^ 2| = if 0 ≤ x then x - x ^ 2 else -x - x ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg x)]
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]

theorem problem10_iv (a : F) : a - |(a - |a|)| = if 0 ≤ a then a else 3 * a := by
  split_ifs with h
  · rw [abs_of_nonneg h]; simp
  · have h' := not_le.mp h
    rw [abs_of_neg h', abs_of_nonpos (by linarith)]; ring

/-! ## Problem 11 -/

theorem problem11_i (x : F) : |x - 3| = 8 ↔ x = 11 ∨ x = -5 := by
  rw [abs_eq (by norm_num : (0:F) ≤ 8)]
  constructor
  · rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  · rintro (rfl | rfl) <;> norm_num

theorem problem11_ii (x : F) : |x - 3| < 8 ↔ -5 < x ∧ x < 11 := by
  rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem problem11_iii (x : F) : |x + 4| < 2 ↔ -6 < x ∧ x < -2 := by
  rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem problem11_iv (x : F) : |x - 1| + |x - 2| > 1 ↔ x < 1 ∨ 2 < x := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at h
    linarith
  · rintro (h | h)
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

theorem problem11_v (x : F) : ¬ (|x - 1| + |x + 1| < 2) := by
  intro h
  rcases le_total x (-1) with hx | hx
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h; linarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at h; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h; linarith

theorem problem11_vi (x : F) : ¬ (|x - 1| + |x + 1| < 1) := fun h =>
  problem11_v x (by linarith)

theorem problem11_vii (x : F) : |x - 1| * |x + 1| = 0 ↔ x = 1 ∨ x = -1 := by
  rw [mul_eq_zero, abs_eq_zero, abs_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
  · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (by ring)]

/-- Note: `|x-1|·|x+2| = |x² + x - 2|`, and `x² + x + 1 = 0` is impossible, so the
only solutions come from `x² + x - 5 = 0`. -/
theorem problem11_viii (x : ℝ) :
    |x - 1| * |x + 2| = 3 ↔ x = (-1 + Real.sqrt 21) / 2 ∨ x = (-1 - Real.sqrt 21) / 2 := by
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  rw [← abs_mul, show (x - 1) * (x + 2) = x ^ 2 + x - 2 by ring,
    abs_eq (by norm_num : (0:ℝ) ≤ 3)]
  constructor
  · rintro (h | h)
    · have hfac : (x - (-1 + Real.sqrt 21) / 2) * (x - (-1 - Real.sqrt 21) / 2) = 0 := by
        nlinarith [h21]
      rcases mul_eq_zero.mp hfac with h1 | h1
      · exact Or.inl (by linarith [sub_eq_zero.mp h1])
      · exact Or.inr (by linarith [sub_eq_zero.mp h1])
    · exfalso; nlinarith [sq_nonneg (2 * x + 1)]
  · have hpos : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
    rintro (rfl | rfl) <;> left <;> nlinarith [h21]

/-! ## Problem 12 -/

theorem problem12_i (x y : F) : |x * y| = |x| * |y| := abs_mul x y

theorem problem12_ii (x : F) (hx : x ≠ 0) : |1 / x| = 1 / |x| := by
  rw [abs_div, abs_one]

theorem problem12_iii (x y : F) (hy : y ≠ 0) : |x| / |y| = |x / y| := (abs_div x y).symm

theorem problem12_iv (x y : F) : |x - y| ≤ |x| + |y| := by
  have := theorem1 x (-y); simpa [sub_eq_add_neg] using this

theorem problem12_v (x y : F) : |x| - |y| ≤ |x - y| := by
  have := theorem1 (x - y) y
  simpa using this

theorem problem12_vi (x y : F) : |(|x| - |y|)| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  exact ⟨problem12_v x y, by rw [abs_sub_comm]; exact problem12_v y x⟩

theorem problem12_vii (x y z : F) : |x + y + z| ≤ |x| + |y| + |z| := by
  calc |x + y + z| ≤ |x + y| + |z| := theorem1 _ _
    _ ≤ |x| + |y| + |z| := by linarith [theorem1 x y]

/-- Equality in (vii).  `0 ≤ x*y` says `x` and `y` weakly agree in sign, and
`0 ≤ (x+y)*z` says `x+y` and `z` do; together this is Spivak's "all of the same
sign". -/
theorem problem12_vii_eq (x y z : F) :
    |x + y + z| = |x| + |y| + |z| ↔ (0 ≤ x * y ∧ 0 ≤ (x + y) * z) := by
  have hA : |x + y + z| ≤ |x + y| + |z| := theorem1 _ _
  have hB : |x + y| ≤ |x| + |y| := theorem1 _ _
  constructor
  · intro h
    have e1 : |x + y| = |x| + |y| := by linarith
    have e2 : |x + y + z| = |x + y| + |z| := by linarith
    exact ⟨(theorem1_eq_iff x y).mp e1, (theorem1_eq_iff (x + y) z).mp e2⟩
  · rintro ⟨p1, p2⟩
    have e1 : |x + y| = |x| + |y| := (theorem1_eq_iff x y).mpr p1
    have e2 : |x + y + z| = |x + y| + |z| := (theorem1_eq_iff (x + y) z).mpr p2
    linarith

/-- The sufficient condition Spivak states: all three weakly nonnegative, or all
three weakly nonpositive. -/
theorem problem12_vii_eq_of_same_sign {x y z : F}
    (h : (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) :
    |x + y + z| = |x| + |y| + |z| := by
  rw [problem12_vii_eq]
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · exact ⟨mul_nonneg hx hy, mul_nonneg (by linarith) hz⟩
  · exact ⟨mul_nonneg_of_nonpos_of_nonpos hx hy,
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hz⟩

/-- Equality in (vii), in Spivak's form: `|x + y + z| = |x| + |y| + |z|` exactly
when `x, y, z` are all `≥ 0` or all `≤ 0`. -/
theorem problem12_vii_eq_iff (x y z : F) :
    |x + y + z| = |x| + |y| + |z| ↔ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0) := by
  refine ⟨fun h => ?_, problem12_vii_eq_of_same_sign⟩
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rcases le_total 0 (x + y + z) with hs | hs
  · rw [abs_of_nonneg hs] at h
    have := neg_abs_le x; have := neg_abs_le y; have := neg_abs_le z
    have := le_abs_self x; have := le_abs_self y; have := le_abs_self z
    -- some variable is negative, so the sum is strictly smaller than `|x|+|y|+|z|`
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · have hz : z < 0 := h1 hx hy
        rw [abs_of_neg hz] at h; linarith
      · rw [abs_of_neg (not_le.mp hy)] at h; linarith [not_le.mp hy]
    · rw [abs_of_neg (not_le.mp hx)] at h; linarith [not_le.mp hx]
  · rw [abs_of_nonpos hs] at h
    have := neg_abs_le x; have := neg_abs_le y; have := neg_abs_le z
    have := le_abs_self x; have := le_abs_self y; have := le_abs_self z
    by_cases hx : x ≤ 0
    · by_cases hy : y ≤ 0
      · have hz : 0 < z := h2 hx hy
        rw [abs_of_pos hz] at h; linarith
      · rw [abs_of_pos (not_le.mp hy)] at h; linarith [not_le.mp hy]
    · rw [abs_of_pos (not_le.mp hx)] at h; linarith [not_le.mp hx]

/-! ## Problem 13 -/

theorem problem13_max (x y : F) : max x y = (x + y + |y - x|) / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring

theorem problem13_min (x y : F) : min x y = (x + y - |y - x|) / 2 := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring

theorem problem13_max3 (x y z : F) : max x (max y z) = max (max x y) z := (max_assoc x y z).symm

theorem problem13_max3_formula (x y z : F) :
    max x (max y z) =
      (x + (y + z + |z - y|) / 2 + |(y + z + |z - y|) / 2 - x|) / 2 := by
  rw [← problem13_max y z, ← problem13_max x (max y z)]

theorem problem13_min3_formula (x y z : F) :
    min x (min y z) =
      (x + (y + z - |z - y|) / 2 - |(y + z - |z - y|) / 2 - x|) / 2 := by
  rw [← problem13_min y z, ← problem13_min x (min y z)]

/-! ## Problem 14 -/

theorem problem14_a (a : F) : |a| = |(-a)| := (abs_neg a).symm

theorem problem14_b (a b : F) : (-b ≤ a ∧ a ≤ b) ↔ |a| ≤ b := by
  rw [abs_le]

theorem problem14_b' (a : F) : -|a| ≤ a ∧ a ≤ |a| := ⟨neg_abs_le a, le_abs_self a⟩

/-- Part (c): the triangle inequality again, via `-|a| ≤ a ≤ |a|`. -/
theorem problem14_c (a b : F) : |a + b| ≤ |a| + |b| := by
  rw [← problem14_b]
  exact ⟨by linarith [(problem14_b' a).1, (problem14_b' b).1],
    by linarith [(problem14_b' a).2, (problem14_b' b).2]⟩

/-! ## Problem 15 -/

theorem problem15_i {x y : F} (h : ¬ (x = 0 ∧ y = 0)) : x ^ 2 + x * y + y ^ 2 > 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x ≠ 0 := fun hc => h ⟨hc, rfl⟩
    simpa using sq_pos_of_ne_zero hx
  · nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_pos_of_ne_zero hy]

theorem problem15_ii {x y : F} (h : ¬ (x = 0 ∧ y = 0)) :
    x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 > 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x ≠ 0 := fun hc => h ⟨hc, rfl⟩
    have : 0 < x ^ 4 := by positivity
    simpa using this
  · nlinarith [sq_nonneg (x ^ 2 + x * y), sq_nonneg (x * y + y ^ 2), sq_nonneg (x ^ 2 - y ^ 2),
      sq_nonneg (x ^ 2 + y ^ 2), sq_pos_of_ne_zero hy, sq_nonneg (x + y), sq_nonneg (x - y)]

/-! ## Problem 16 -/

theorem problem16_a_sq (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have : x * y = 0 := by nlinarith
    exact mul_eq_zero.mp this
  · rintro (rfl | rfl) <;> ring

theorem problem16_a_cube (x y : F) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 ↔ x = 0 ∨ y = 0 ∨ x = -y := by
  constructor
  · intro h
    have key : (3:F) * (x * y * (x + y)) = 0 := by linear_combination h
    have h3 : x * y * (x + y) = 0 := by
      rcases mul_eq_zero.mp key with h' | h'
      · exact absurd h' (by norm_num)
      · exact h'
    rcases mul_eq_zero.mp h3 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

theorem problem16_b {x y : F} (h : ¬ (x = 0 ∧ y = 0)) : 4 * x ^ 2 + 6 * x * y + 4 * y ^ 2 > 0 := by
  have := problem15_i h
  nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

theorem problem16_c (x y : F) : (x + y) ^ 4 = x ^ 4 + y ^ 4 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hx, hy⟩ := hc
    have hkey : 4 * x ^ 2 + 6 * x * y + 4 * y ^ 2 > 0 :=
      problem16_b (by simp [hx, hy])
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hsq : 0 < (x * y) ^ 2 := sq_pos_of_ne_zero hxy
    nlinarith
  · rintro (rfl | rfl) <;> ring

theorem problem16_d (x y : F) :
    (x + y) ^ 5 = x ^ 5 + y ^ 5 ↔ x = 0 ∨ y = 0 ∨ x = -y := by
  constructor
  · intro h
    rcases eq_or_ne x 0 with rfl | hx
    · exact Or.inl rfl
    rcases eq_or_ne y 0 with rfl | hy
    · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr ?_)
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hkey : x * y * (x + y) * (x ^ 2 + x * y + y ^ 2) = 0 := by nlinarith
    have hpos : x ^ 2 + x * y + y ^ 2 > 0 := problem15_i (by simp [hx, hy])
    have := mul_eq_zero.mp hkey
    rcases this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hxy
      · linarith
    · exact absurd h1 (ne_of_gt hpos)
  · rintro (rfl | rfl | rfl) <;> ring

/-! ## Problem 17

Smallest values of quadratics, by completing the square. -/

theorem problem17_a_lb (x : F) : 23 / 8 ≤ 2 * x ^ 2 - 3 * x + 4 := by
  nlinarith [sq_nonneg (x - 3 / 4)]

theorem problem17_a_attained : 2 * ((3:F) / 4) ^ 2 - 3 * (3 / 4) + 4 = 23 / 8 := by norm_num

theorem problem17_b_lb (x y : F) : -9 / 4 ≤ x ^ 2 - 3 * x + 2 * y ^ 2 + 4 * y + 2 := by
  nlinarith [sq_nonneg (x - 3 / 2), sq_nonneg (y + 1)]

theorem problem17_b_attained :
    ((3:F) / 2) ^ 2 - 3 * (3 / 2) + 2 * (-1) ^ 2 + 4 * (-1) + 2 = -9 / 4 := by norm_num

theorem problem17_c_lb (x y : F) :
    2 ≤ x ^ 2 + 4 * x * y + 5 * y ^ 2 - 4 * x - 6 * y + 7 := by
  nlinarith [sq_nonneg (x + 2 * y - 2), sq_nonneg (y + 1)]

theorem problem17_c_attained :
    (4:F) ^ 2 + 4 * 4 * (-1) + 5 * (-1) ^ 2 - 4 * 4 - 6 * (-1) + 7 = 2 := by norm_num

/-! ## Problem 18

The quadratic formula and the discriminant.  Parts (a) and (b) need `√`, so
they are over `ℝ`; (c)–(e) hold in any ordered field. -/

theorem problem18_a {b c : ℝ} (h : b ^ 2 - 4 * c ≥ 0) :
    ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) + c = 0
    ∧ ((-b - Real.sqrt (b ^ 2 - 4 * c)) / 2) ^ 2 + b * ((-b - Real.sqrt (b ^ 2 - 4 * c)) / 2) + c
        = 0 := by
  have hs : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt h
  constructor <;> nlinarith [hs]

theorem problem18_b {b c : F} (h : b ^ 2 - 4 * c < 0) (x : F) : x ^ 2 + b * x + c > 0 := by
  nlinarith [sq_nonneg (x + b / 2)]

theorem problem18_b' {b c : F} (h : b ^ 2 - 4 * c < 0) : ¬ ∃ x : F, x ^ 2 + b * x + c = 0 := by
  rintro ⟨x, hx⟩
  have := problem18_b h x
  linarith

theorem problem18_c {x y : F} (h : ¬ (x = 0 ∧ y = 0)) : x ^ 2 + x * y + y ^ 2 > 0 :=
  problem15_i h

theorem problem18_d (α : F) :
    (∀ x y : F, ¬ (x = 0 ∧ y = 0) → x ^ 2 + α * x * y + y ^ 2 > 0) ↔ |α| < 2 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases le_or_gt 0 α with ha | ha
    · have hα : 2 ≤ α := by rwa [abs_of_nonneg ha] at hc
      have := h 1 (-1) (by simp)
      nlinarith
    · have hα : 2 ≤ -α := by rwa [abs_of_neg ha] at hc
      have := h 1 1 (by simp)
      nlinarith
  · intro h x y hxy
    rw [abs_lt] at h
    rcases eq_or_ne y 0 with rfl | hy
    · have hx : x ≠ 0 := fun hc => hxy ⟨hc, rfl⟩
      simpa using sq_pos_of_ne_zero hx
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have hα : 0 < 4 - α ^ 2 := by nlinarith [h.1, h.2]
      nlinarith [sq_nonneg (2 * x + α * y), mul_pos hα hy2]

theorem problem18_e_lb (b c x : F) : c - b ^ 2 / 4 ≤ x ^ 2 + b * x + c := by
  nlinarith [sq_nonneg (x + b / 2)]

theorem problem18_e_attained (b c : F) :
    (-b / 2) ^ 2 + b * (-b / 2) + c = c - b ^ 2 / 4 := by ring

theorem problem18_e_general {a : F} (ha : 0 < a) (b c x : F) :
    c - b ^ 2 / (4 * a) ≤ a * x ^ 2 + b * x + c := by
  have h : (0:F) < 4 * a := by linarith
  have key : a * x ^ 2 + b * x + c - (c - b ^ 2 / (4 * a)) = (2 * a * x + b) ^ 2 / (4 * a) := by
    field_simp; ring
  have hnn : 0 ≤ (2 * a * x + b) ^ 2 / (4 * a) := div_nonneg (sq_nonneg _) h.le
  linarith

/-! ## Problem 19: the Schwarz inequality -/

/-- Part (c): Lagrange's identity, which makes the Schwarz inequality immediate. -/
theorem problem19_c (x₁ x₂ y₁ y₂ : F) :
    (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) = (x₁ * y₁ + x₂ * y₂) ^ 2 + (x₁ * y₂ - x₂ * y₁) ^ 2 := by
  ring

/-- **The Schwarz inequality** for two terms. -/
theorem problem19 (x₁ x₂ y₁ y₂ : ℝ) :
    x₁ * y₁ + x₂ * y₂ ≤ Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  rcases le_or_gt (x₁ * y₁ + x₂ * y₂) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · rw [show x₁ * y₁ + x₂ * y₂ = Real.sqrt ((x₁ * y₁ + x₂ * y₂) ^ 2) by
      rw [Real.sqrt_sq h.le]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)])

/-- Part (a): equality holds when `x = λ y`. -/
theorem problem19_a (lam y₁ y₂ : ℝ) :
    (lam * y₁) * y₁ + (lam * y₂) * y₂ ≤
      Real.sqrt ((lam * y₁) ^ 2 + (lam * y₂) ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) :=
  problem19 _ _ _ _

/-- Part (a): equality when `x = λ y` with `λ ≥ 0`.

**Correction to Spivak:** Spivak says equality holds whenever `x₁ = λy₁`,
`x₂ = λy₂`; this needs `λ ≥ 0` (or `y = 0`) — see `problem19_a_neg`. -/
theorem problem19_a_eq {lam y₁ y₂ : ℝ} (hlam : 0 ≤ lam) :
    (lam * y₁) * y₁ + (lam * y₂) * y₂ =
      Real.sqrt ((lam * y₁) ^ 2 + (lam * y₂) ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  have hss : Real.sqrt (y₁ ^ 2 + y₂ ^ 2) ^ 2 = y₁ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  rw [show (lam * y₁) ^ 2 + (lam * y₂) ^ 2 = lam ^ 2 * (y₁ ^ 2 + y₂ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
  nlinarith [hss]

/-- For negative `λ` equality fails: `λ = -1`, `y = (1, 0)` gives `-1` on the left
and `1` on the right. -/
theorem problem19_a_neg :
    ¬ ∀ lam y₁ y₂ : ℝ, (lam * y₁) * y₁ + (lam * y₂) * y₂ =
      Real.sqrt ((lam * y₁) ^ 2 + (lam * y₂) ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  intro h
  have := h (-1) 1 0
  norm_num at this

/-- Part (a): equality also holds when `y₁ = y₂ = 0`. -/
theorem problem19_a_zero (x₁ x₂ : ℝ) :
    x₁ * 0 + x₂ * 0 = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (0 ^ 2 + 0 ^ 2) := by
  simp

/-- Part (a), the remaining case: if `y ≠ 0` and `x` is not a multiple of `y`,
the inequality is strict. -/
theorem problem19_a_strict {x₁ x₂ y₁ y₂ : ℝ} (hy : ¬ (y₁ = 0 ∧ y₂ = 0))
    (hx : ¬ ∃ lam : ℝ, x₁ = lam * y₁ ∧ x₂ = lam * y₂) :
    x₁ * y₁ + x₂ * y₂ < Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  have hY : 0 < y₁ ^ 2 + y₂ ^ 2 := by
    by_contra hc
    exact hy ⟨by nlinarith [sq_nonneg y₁, sq_nonneg y₂], by nlinarith [sq_nonneg y₁, sq_nonneg y₂]⟩
  have hD : x₁ * y₂ - x₂ * y₁ ≠ 0 := by
    intro hD
    refine hx ⟨(x₁ * y₁ + x₂ * y₂) / (y₁ ^ 2 + y₂ ^ 2), ?_, ?_⟩
    · field_simp; linear_combination y₂ * hD
    · field_simp; linear_combination (-y₁) * hD
  have hsq : (x₁ * y₁ + x₂ * y₂) ^ 2 < (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
    rw [problem19_c]; have := pow_pos (abs_pos.mpr hD) 2; rw [sq_abs] at this; linarith
  rw [← Real.sqrt_mul (by positivity)]
  rcases le_or_gt (x₁ * y₁ + x₂ * y₂) 0 with h | h
  · exact lt_of_le_of_lt h (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x₁ * y₁ + x₂ * y₂)]))
  · calc x₁ * y₁ + x₂ * y₂ = Real.sqrt ((x₁ * y₁ + x₂ * y₂) ^ 2) := (Real.sqrt_sq h.le).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- Part (d), in Spivak's form: equality in the Schwarz inequality holds only when
`y₁ = y₂ = 0` or `x = λ y` for some `λ`. -/
theorem problem19_d' {x₁ x₂ y₁ y₂ : ℝ}
    (h : x₁ * y₁ + x₂ * y₂ = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2)) :
    (y₁ = 0 ∧ y₂ = 0) ∨ ∃ lam : ℝ, x₁ = lam * y₁ ∧ x₂ = lam * y₂ := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have := problem19_a_strict (x₁ := x₁) (x₂ := x₂) (fun h' => by
    rcases h' with ⟨a, b⟩; exact absurd b (h1 a)) (fun ⟨lam, hl1, hl2⟩ => h2 lam hl1 hl2)
  linarith

/-- Part (b), the key step `2xy ≤ x² + y²`. -/
theorem problem19_b (x y : F) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]

/-- Part (d): equality forces proportionality (stated via Lagrange's identity). -/
theorem problem19_d (x₁ x₂ y₁ y₂ : F) :
    (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) = (x₁ * y₁ + x₂ * y₂) ^ 2 ↔ x₁ * y₂ - x₂ * y₁ = 0 := by
  rw [problem19_c]
  constructor
  · intro h
    have : (x₁ * y₂ - x₂ * y₁) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · intro h; rw [h]; ring

/-! ## Problems 20–23: the estimates used throughout the book -/

theorem problem20_add {x x₀ y y₀ ε : F} (hx : |x - x₀| < ε / 2) (hy : |y - y₀| < ε / 2) :
    |(x + y) - (x₀ + y₀)| < ε := by
  calc |(x + y) - (x₀ + y₀)| = |(x - x₀) + (y - y₀)| := by congr 1; ring
    _ ≤ |x - x₀| + |y - y₀| := theorem1 _ _
    _ < ε := by linarith

theorem problem20_sub {x x₀ y y₀ ε : F} (hx : |x - x₀| < ε / 2) (hy : |y - y₀| < ε / 2) :
    |(x - y) - (x₀ - y₀)| < ε := by
  calc |(x - y) - (x₀ - y₀)| = |(x - x₀) + (-(y - y₀))| := by congr 1; ring
    _ ≤ |x - x₀| + |(-(y - y₀))| := theorem1 _ _
    _ = |x - x₀| + |y - y₀| := by rw [abs_neg]
    _ < ε := by linarith

theorem problem21 {x x₀ y y₀ ε : F} (hε : 0 < ε)
    (hx : |x - x₀| < min (ε / (2 * (|y₀| + 1))) 1) (hy : |y - y₀| < ε / (2 * (|x₀| + 1))) :
    |x * y - x₀ * y₀| < ε := by
  have hy₀ : (0:F) < |y₀| + 1 := by positivity
  have hx₀ : (0:F) < |x₀| + 1 := by positivity
  have hx1 : |x - x₀| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hx2 : |x - x₀| < ε / (2 * (|y₀| + 1)) := lt_of_lt_of_le hx (min_le_left _ _)
  have hxb : |x| < |x₀| + 1 := by linarith [problem12_v x x₀]
  have key : |x * y - x₀ * y₀| ≤ |x| * |y - y₀| + |y₀| * |x - x₀| := by
    calc |x * y - x₀ * y₀| = |x * (y - y₀) + y₀ * (x - x₀)| := by congr 1; ring
      _ ≤ |x * (y - y₀)| + |y₀ * (x - x₀)| := theorem1 _ _
      _ = |x| * |y - y₀| + |y₀| * |x - x₀| := by rw [abs_mul, abs_mul]
  have t1 : |x| * |y - y₀| < ε / 2 := by
    have e1 : |x| * |y - y₀| ≤ (|x₀| + 1) * |y - y₀| :=
      mul_le_mul_of_nonneg_right hxb.le (abs_nonneg _)
    have e2 : (|x₀| + 1) * |y - y₀| < (|x₀| + 1) * (ε / (2 * (|x₀| + 1))) :=
      mul_lt_mul_of_pos_left hy hx₀
    have e3 : (|x₀| + 1) * (ε / (2 * (|x₀| + 1))) = ε / 2 := by field_simp
    linarith
  have t2 : |y₀| * |x - x₀| ≤ ε / 2 := by
    have e1 : |y₀| * |x - x₀| ≤ |y₀| * (ε / (2 * (|y₀| + 1))) :=
      mul_le_mul_of_nonneg_left hx2.le (abs_nonneg _)
    have e2 : |y₀| * (ε / (2 * (|y₀| + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg y₀, hε.le]
    linarith
  linarith

theorem problem22 {y y₀ ε : F} (hε : 0 < ε) (hy₀ : y₀ ≠ 0)
    (hy : |y - y₀| < min (|y₀| / 2) (ε * |y₀| ^ 2 / 2)) :
    y ≠ 0 ∧ |1 / y - 1 / y₀| < ε := by
  have hy₀' : (0:F) < |y₀| := abs_pos.mpr hy₀
  have h1 : |y - y₀| < |y₀| / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : |y - y₀| < ε * |y₀| ^ 2 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : |y₀| / 2 < |y| := by
    have := problem12_v y₀ y
    rw [abs_sub_comm] at this
    linarith
  have hyne : y ≠ 0 := by
    intro hc
    rw [hc, abs_zero] at hyb
    linarith
  refine ⟨hyne, ?_⟩
  have key : |1 / y - 1 / y₀| = |y - y₀| / (|y| * |y₀|) := by
    rw [div_sub_div _ _ hyne hy₀, abs_div, abs_mul]
    congr 1
    rw [show (1:F) * y₀ - y * 1 = -(y - y₀) by ring, abs_neg]
  rw [key, div_lt_iff₀ (by positivity)]
  have hprod : |y₀| ^ 2 / 2 < |y| * |y₀| := by nlinarith
  calc |y - y₀| < ε * |y₀| ^ 2 / 2 := h2
    _ = ε * (|y₀| ^ 2 / 2) := by ring
    _ < ε * (|y| * |y₀|) := mul_lt_mul_of_pos_left hprod hε

/-- Problem 23: the quotient estimate, obtained from Problems 21 and 22. -/
theorem problem23 {x x₀ y y₀ ε : F} (hε : 0 < ε) (hy₀ : y₀ ≠ 0)
    (hy : |y - y₀| < min (|y₀| / 2) ((ε / (2 * (|x₀| + 1))) * |y₀| ^ 2 / 2))
    (hx : |x - x₀| < min (ε / (2 * (|1 / y₀| + 1))) 1) :
    y ≠ 0 ∧ |x / y - x₀ / y₀| < ε := by
  have hεq : 0 < ε / (2 * (|x₀| + 1)) := by positivity
  obtain ⟨hyne, hinv⟩ := problem22 hεq hy₀ hy
  refine ⟨hyne, ?_⟩
  have := problem21 (x := x) (x₀ := x₀) (y := 1 / y) (y₀ := 1 / y₀) hε hx hinv
  calc |x / y - x₀ / y₀| = |x * (1 / y) - x₀ * (1 / y₀)| := by
        rw [mul_one_div, mul_one_div]
    _ < ε := this

/-! ## Problem 24: the placement of parentheses is irrelevant

Spivak's `a₁ + ⋯ + aₙ` means the right-nested sum `a₁ + (a₂ + (⋯ + aₙ))`,
which for a list is exactly `List.sum`.  Part (c) asks that *every* way of
parenthesising gives the same answer; we model an arbitrary parenthesisation
by a binary tree. -/

/-- Spivak's `a₁ + ⋯ + aₙ`, the right-nested sum. -/
abbrev spivakSum (l : List F) : F := l.sum

/-- Part (a): `(a₁ + ⋯ + a_k) + a_{k+1} = a₁ + ⋯ + a_{k+1}`. -/
theorem problem24_a (l : List F) (a : F) : spivakSum l + a = spivakSum (l ++ [a]) := by
  simp [spivakSum]

/-- Part (b): `(a₁ + ⋯ + a_k) + (a_{k+1} + ⋯ + aₙ) = a₁ + ⋯ + aₙ`. -/
theorem problem24_b (l₁ l₂ : List F) : spivakSum l₁ + spivakSum l₂ = spivakSum (l₁ ++ l₂) := by
  simp [spivakSum]

/-- An arbitrary parenthesisation of a sum: a binary tree whose leaves carry the
summands. -/
inductive SumTree (F : Type*) where
  | leaf : F → SumTree F
  | node : SumTree F → SumTree F → SumTree F

/-- The value of a parenthesised sum. -/
def SumTree.eval : SumTree F → F
  | .leaf a => a
  | .node l r => l.eval + r.eval

/-- The summands, in order. -/
def SumTree.toList : SumTree F → List F
  | .leaf a => [a]
  | .node l r => l.toList ++ r.toList

/-- Part (c): however the sum `s(a₁, …, a_k)` is parenthesised, it equals
`a₁ + ⋯ + a_k`. -/
theorem problem24_c (t : SumTree F) : t.eval = spivakSum t.toList := by
  induction t with
  | leaf a => simp [SumTree.eval, SumTree.toList, spivakSum]
  | node l r ihl ihr =>
    rw [SumTree.eval, SumTree.toList, ihl, ihr, problem24_b]

/-! ## Problem 25

`{0, 1}` with the given tables is a field in which `1 + 1 = 0`, so P1–P9 cannot
prove `1 + 1 ≠ 0`.  This is `ZMod 2`. -/

example : Field (ZMod 2) := inferInstance

theorem problem25_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem problem25_add_table :
    ((0:ZMod 2) + 0 = 0) ∧ ((0:ZMod 2) + 1 = 1) ∧ ((1:ZMod 2) + 0 = 1) ∧ ((1:ZMod 2) + 1 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem problem25_mul_table :
    ((0:ZMod 2) * 0 = 0) ∧ ((0:ZMod 2) * 1 = 0) ∧ ((1:ZMod 2) * 0 = 0) ∧ ((1:ZMod 2) * 1 = 1) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- P6 also requires `1 ≠ 0`, which still holds in `ZMod 2`. -/
theorem problem25_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

end Chapter01
end Spivak
