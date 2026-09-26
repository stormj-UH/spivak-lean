/-
# Spivak, *Calculus*, Chapter 5: the worked examples of the text

The examples and claims in the running text of Chapter 5 (3rd ed., pp. 90–105)
that were not already formalized in `Chapter05.lean` (which has `const_approaches`,
`id_approaches`, `sq_approaches`, `x_mul_sin_inv_approaches`, `sin_inv_no_limit`,
Theorems 1 and 2, the definitions of one-sided limits and limits at `∞`),
`Chapter05Problems.lean` / `Chapter05ProblemsB.lean` (Problem 9 is the
`lim f(x) = lim f(a+h)` exercise of p. 100, Problem 19 the Dirichlet function,
Problem 29 the one-sided criterion quoted on p. 105) and `Chapter06Problems.lean`
(Thomae's function, `problem16_c`).

Everything is stated with Spivak's `ApproachesLimit` (and `ApproachesAbove`,
`ApproachesBelow`, `ApproachesAtTop`), and wherever the book names a `δ` for a
given `ε`, that exact `δ` is the one used.

* p. 91–92: `x sin 1/x` within `1/10` for `|x| < 1/10`; `δ = ε`.
* p. 92–93: `x² sin 1/x`: `|x| < 1/10`, the sharper `|x| < 1/√10`, `δ = ε` for
  `ε ≤ 1`, `δ = 1` for `ε > 1`.
* p. 93: `√|x| sin 1/x` with `δ = ε²`.
* p. 93–94, 97: `sin 1/x`: the points `1/(90 + 360n)` and `1/(270 + 360m)` (degrees;
  in radians `1/(π/2 + 2πn)` and `1/(3π/2 + 2πm)`), `ε = 1/2`.
* p. 94: the Dirichlet function, `ε = 1/4`; the function `x` on rationals, `0` on
  irrationals (approaches `0` at `0`, no limit at `a ≠ 0`); constants `7`, `1`.
* p. 94, 105: the sign function of Figure 13 (`δ = a`, `δ = −b`, no limit at `0`,
  one-sided limits `1` and `−1` at `0`).
* p. 94–95: `x²` with `δ = min(1, ε/(2|a|+1))`; `x³` with the "weird denominator".
* p. 97: the negation of the definition; Thomae's function on `(0,1)`.
* p. 100: `lim_{x→a} (x + t³) = a + t³`, `lim_{t→a} (x + t³) = x + a³`.
* p. 103: `lim (x³ + 7x⁵)/(x² + 1)`; the `δ` recipe for `x² + x`.
* p. 104: the `δ` recipe for `1/x²`.
* p. 105: `lim_{x→∞} sin 1/x = 0`.
-/
import SpivakCalculus.Chapter05ProblemsB
import SpivakCalculus.Chapter06Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter05

open Real

/-! ## `x sin 1/x` (pp. 91–92) -/

/-- p. 92: if `|x| < 1/10` and `x ≠ 0`, then `|x sin 1/x| < 1/10`. -/
theorem text_x_sin_inv_tenth {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 10) :
    |x * Real.sin (1 / x)| < 1 / 10 := by
  rw [abs_mul]
  nlinarith [Real.abs_sin_le_one (1 / x), abs_nonneg x, abs_nonneg (Real.sin (1 / x))]

/-- p. 92: for any `ε > 0`, `|x sin 1/x − 0| < ε` whenever `0 < |x| < ε` (`δ = ε`). -/
theorem text_x_sin_inv_delta {ε x : ℝ} (hx0 : 0 < |x - 0|) (hx : |x - 0| < ε) :
    |x * Real.sin (1 / x) - 0| < ε := by
  rw [sub_zero] at hx ⊢
  rw [abs_mul]
  nlinarith [Real.abs_sin_le_one (1 / x), abs_nonneg x, abs_nonneg (Real.sin (1 / x))]

/-! ## `x² sin 1/x` (pp. 92–93) -/

theorem text_sq_sin_le (x : ℝ) : |x ^ 2 * Real.sin (1 / x)| ≤ |x ^ 2| := by
  rw [abs_mul]
  nlinarith [Real.abs_sin_le_one (1 / x), abs_nonneg (x ^ 2), abs_nonneg (Real.sin (1 / x))]

/-- p. 92: if `|x| < 1/10` and `x ≠ 0` then `|x² sin 1/x| ≤ |x²| < 1/100 < 1/10`. -/
theorem text_x_sq_sin_inv_tenth {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / 10) :
    |x ^ 2 * Real.sin (1 / x)| < 1 / 10 := by
  have h1 : |x ^ 2| < 1 / 100 := by
    rw [abs_pow]; nlinarith [abs_nonneg x]
  linarith [text_sq_sin_le x]

/-- p. 92: "we could do even better, and allow `|x| < 1/√10`". -/
theorem text_x_sq_sin_inv_sqrt_tenth {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1 / √10) :
    |x ^ 2 * Real.sin (1 / x)| < 1 / 10 := by
  have hs : (√10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < √10 := by positivity
  have h1 : |x ^ 2| < 1 / 10 := by
    rw [abs_pow]
    have h2 : |x| * √10 < 1 := by rwa [lt_div_iff₀ hsp] at hx
    have h3 : (|x| * √10) ^ 2 < 1 := by nlinarith [mul_nonneg (abs_nonneg x) hsp.le]
    rw [mul_pow, hs] at h3
    linarith
  linarith [text_sq_sin_le x]

/-- pp. 92–93: if `ε ≤ 1`, then `0 < |x| < ε` ensures `|x² sin 1/x| < ε`. -/
theorem text_x_sq_sin_inv_small {ε x : ℝ} (hε1 : ε ≤ 1) (hx0 : x ≠ 0) (hx : |x| < ε) :
    |x ^ 2 * Real.sin (1 / x)| < ε := by
  have h1 : |x ^ 2| < ε := by
    rw [abs_pow]; nlinarith [abs_nonneg x]
  linarith [text_sq_sin_le x]

/-- p. 93: if `ε > 1`, then `0 < |x| < 1` ensures `|x² sin 1/x| < ε`. -/
theorem text_x_sq_sin_inv_large {ε x : ℝ} (hε1 : 1 < ε) (hx0 : x ≠ 0) (hx : |x| < 1) :
    |x ^ 2 * Real.sin (1 / x)| < ε := by
  have h1 : |x ^ 2| < 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg x]
  linarith [text_sq_sin_le x]

/-- pp. 92–93: `x² sin 1/x → 0` near `0`, with Spivak's `δ` (`ε` if `ε ≤ 1`, else `1`),
i.e. `δ = min(1, ε)`. -/
theorem text_x_sq_sin_inv_approaches :
    ApproachesLimit (fun x => x ^ 2 * Real.sin (1 / x)) 0 0 := by
  intro ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  show |x ^ 2 * Real.sin (1 / x) - 0| < ε
  rw [sub_zero]
  have hx0' : x ≠ 0 := abs_pos.mp hx0
  rcases le_or_gt ε 1 with h | h
  · exact text_x_sq_sin_inv_small h hx0' (lt_of_lt_of_le hx (min_le_right _ _))
  · exact text_x_sq_sin_inv_large h hx0' (lt_of_lt_of_le hx (min_le_left _ _))

/-! ## `√|x| sin 1/x` (p. 93) -/

/-- p. 93: `0 < |x| < ε²` ensures `|√|x| sin 1/x| < ε` ("the algebra is left to you"). -/
theorem text_sqrt_abs_sin_inv_delta {ε x : ℝ} (hε : 0 < ε) (hx0 : x ≠ 0) (hx : |x| < ε ^ 2) :
    |√|x| * Real.sin (1 / x)| < ε := by
  have hs : √|x| < ε := (Real.sqrt_lt' hε).mpr hx
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [Real.abs_sin_le_one (1 / x), Real.sqrt_nonneg |x|, abs_nonneg (Real.sin (1 / x))]

/-- p. 93 (and p. 96, "for `f(x) = √|x| sin 1/x` it was `ε²`"):
`√|x| sin 1/x → 0` near `0` with `δ = ε²`. -/
theorem text_sqrt_abs_sin_inv_approaches :
    ApproachesLimit (fun x => √|x| * Real.sin (1 / x)) 0 0 := by
  intro ε hε
  refine ⟨ε ^ 2, by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  show |√|x| * Real.sin (1 / x) - 0| < ε
  rw [sub_zero]
  exact text_sqrt_abs_sin_inv_delta hε (abs_pos.mp hx0) hx

/-! ## `sin 1/x` (pp. 93–94, 97) -/

/-- p. 93: at `x = 1/(90 + 360n)` (degrees; `1/(π/2 + 2πn)` in radians), `sin 1/x = 1`. -/
theorem text_sin_inv_one (n : ℕ) :
    Real.sin (1 / (1 / (Real.pi / 2 + 2 * Real.pi * n))) = 1 := by
  rw [one_div_one_div,
    show Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + (n : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- p. 93: at `x = 1/(270 + 360m)` (degrees; `1/(3π/2 + 2πm)` in radians), `sin 1/x = −1`. -/
theorem text_sin_inv_neg_one (m : ℕ) :
    Real.sin (1 / (1 / (3 * Real.pi / 2 + 2 * Real.pi * m))) = -1 := by
  rw [one_div_one_div,
    show 3 * Real.pi / 2 + 2 * Real.pi * (m : ℝ)
      = (Real.pi / 2 + Real.pi) + (m : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

/-- pp. 93, 97: every interval around `0` contains such points: for every `δ > 0` there
are `n, m` with `0 < 1/(π/2 + 2πn) < δ` and `0 < 1/(3π/2 + 2πm) < δ`. -/
theorem text_sin_inv_points_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < 1 / (Real.pi / 2 + 2 * Real.pi * n) ∧ 1 / (Real.pi / 2 + 2 * Real.pi * n) < δ ∧
      0 < 1 / (3 * Real.pi / 2 + 2 * Real.pi * n) ∧ 1 / (3 * Real.pi / 2 + 2 * Real.pi * n) < δ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.pi * δ))
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hnn : 1 < 2 * Real.pi * (n : ℝ) * δ := by
    rw [div_lt_iff₀ (by positivity)] at hn; nlinarith
  refine ⟨n, by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- p. 94: no interval `(l − 1/2, l + 1/2)` contains both `1` and `−1`. -/
theorem text_half_interval (l : ℝ) : ¬ (|1 - l| < 1 / 2 ∧ |-1 - l| < 1 / 2) := by
  rintro ⟨h1, h2⟩
  rw [abs_lt] at h1 h2
  linarith [h1.1, h2.2]

/-- p. 97: `ε = 1/2` shows `sin 1/x` does not approach `0` near `0`: for every `δ > 0`
there is an `x` with `0 < |x − 0| < δ` but not `|sin 1/x − 0| < 1/2`. -/
theorem text_sin_inv_not_zero_witness :
    ∀ δ > 0, ∃ x : ℝ, 0 < |x - 0| ∧ |x - 0| < δ ∧ ¬ |Real.sin (1 / x) - 0| < 1 / 2 := by
  intro δ hδ
  obtain ⟨n, h1, h2, -, -⟩ := text_sin_inv_points_small hδ
  refine ⟨1 / (Real.pi / 2 + 2 * Real.pi * n), ?_, ?_, ?_⟩
  · rw [sub_zero, abs_of_pos h1]; exact h1
  · rw [sub_zero, abs_of_pos h1]; exact h2
  · rw [text_sin_inv_one]; norm_num

/-- pp. 93, 97: `sin 1/x` does not approach `0` near `0`. -/
theorem text_sin_inv_not_zero : ¬ ApproachesLimit (fun x => Real.sin (1 / x)) 0 0 := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h (1 / 2) (by norm_num)
  obtain ⟨x, hx0, hx, hn⟩ := text_sin_inv_not_zero_witness δ hδ
  exact hn (hd x hx0 hx)

/-! ## The negation of the definition (p. 97) -/

/-- p. 97: "`f` does not approach `l` near `a`" means: there is some `ε > 0` such that for
every `δ > 0` there is some `x` with `0 < |x − a| < δ` but not `|f(x) − l| < ε`. -/
theorem text_not_approaches_iff {f : ℝ → ℝ} {a l : ℝ} :
    ¬ ApproachesLimit f a l ↔
      ∃ ε > 0, ∀ δ > 0, ∃ x, 0 < |x - a| ∧ |x - a| < δ ∧ ¬ |f x - l| < ε := by
  constructor
  · intro h
    by_contra hc
    apply h
    intro ε hε
    by_contra hd
    apply hc
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    by_contra hx
    apply hd
    refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
    by_contra hfx
    exact hx ⟨x, hx0, hxδ, hfx⟩
  · rintro ⟨ε, hε, h⟩ hl
    obtain ⟨δ, hδ, hd⟩ := hl ε hε
    obtain ⟨x, hx0, hx, hn⟩ := h δ hδ
    exact hn (hd x hx0 hx)

/-! ## The Dirichlet function and its variant (p. 94) -/

/-- p. 94: we cannot have both `|0 − l| < 1/4` and `|1 − l| < 1/4`. -/
theorem text_quarter_interval (l : ℝ) : ¬ (|0 - l| < 1 / 4 ∧ |1 - l| < 1 / 4) := by
  rintro ⟨h1, h2⟩
  rw [abs_lt] at h1 h2
  linarith [h1.1, h2.2]

/-- p. 94: the Dirichlet function (`1` on rationals, `0` on irrationals) approaches no
number near any `a` (this is Problem 19). -/
theorem text_dirichlet_no_limit (a : ℝ) : ¬ ∃ l : ℝ, ApproachesLimit dirichlet a l :=
  problem19 a

/-- p. 94 (Figure 11): `f(x) = x` for rational `x`, `0` for irrational `x`
(`Chapter06.ratId`) approaches `0` at `0` (with `δ = ε`). -/
theorem text_ratId_zero : ApproachesLimit Chapter06.ratId 0 0 := by
  intro ε hε
  refine ⟨ε, hε, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx ⊢
  exact lt_of_le_of_lt (Chapter06.problem3_b.1 x) hx

/-- p. 94 (Figure 11): … but approaches no number near `a` if `a ≠ 0`. -/
theorem text_ratId_no_limit {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ l : ℝ, ApproachesLimit Chapter06.ratId a l := by
  rintro ⟨l, hl⟩
  have hapos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨δ, hδ, hd⟩ := hl (|a| / 4) (by positivity)
  set δ' := min δ (|a| / 4) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ' by linarith)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ' by linarith)
  have hqv : Chapter06.ratId q = q := by simp only [Chapter06.ratId]; exact if_pos ⟨q, rfl⟩
  have hyv : Chapter06.ratId y = 0 := by
    simp only [Chapter06.ratId]; exact if_neg (by rintro ⟨r, hr⟩; exact hyirr ⟨r, hr⟩)
  have hqa : |(q:ℝ) - a| < δ' := by rw [abs_of_pos (by linarith)]; linarith
  have hya : |y - a| < δ' := by rw [abs_of_pos (by linarith)]; linarith
  have e1 := hd q (abs_pos.mpr (by linarith)) (lt_of_lt_of_le hqa (min_le_left _ _))
  have e2 := hd y (abs_pos.mpr (by linarith)) (lt_of_lt_of_le hya (min_le_left _ _))
  rw [hqv] at e1
  rw [hyv, zero_sub, abs_neg] at e2
  have hqa' : |(q:ℝ) - a| < |a| / 4 := lt_of_lt_of_le hqa (min_le_right _ _)
  have := abs_add_three (a - q) (q - l) l
  rw [show a - q + (q - l) + l = a by ring, abs_sub_comm a] at this
  linarith

/-! ## Constant functions (pp. 94, 103) -/

/-- p. 103: `lim_{x→a} 7 = 7`. -/
theorem text_lim_seven (a : ℝ) : ApproachesLimit (fun _ => (7:ℝ)) a 7 := const_approaches 7 a

/-- p. 103: `lim_{x→a} 1 = 1`. -/
theorem text_lim_one (a : ℝ) : ApproachesLimit (fun _ => (1:ℝ)) a 1 := const_approaches 1 a

/-! ## The sign function of Figure 13 (pp. 94, 105)

`f(x) = −1` for `x < 0`, `f(x) = 1` for `x > 0`; the value at `0` is left undetermined
(it is irrelevant), so we state everything for any such `f`. -/

section Sign

variable {f : ℝ → ℝ} (hpos : ∀ x, 0 < x → f x = 1) (hneg : ∀ x, x < 0 → f x = -1)
include hpos hneg

/-- p. 94: if `a > 0`, `f` approaches `1` near `a`, with `δ = a`
(`|x − a| < a` gives `x > 0`). -/
theorem text_sign_pos {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∀ x, 0 < |x - a| → |x - a| < a → |f x - 1| < ε := by
  intro ε hε x _ hx
  have : 0 < x := by linarith [(abs_lt.mp hx).1]
  rw [hpos x this, sub_self, abs_zero]; exact hε

theorem text_sign_pos_approaches {a : ℝ} (ha : 0 < a) : ApproachesLimit f a 1 :=
  fun ε hε => ⟨a, ha, text_sign_pos hpos hneg ha ε hε⟩

/-- p. 94: if `b < 0`, `f` approaches `−1` near `b`, with `δ = −b`. -/
theorem text_sign_neg {b : ℝ} (hb : b < 0) :
    ∀ ε > 0, ∀ x, 0 < |x - b| → |x - b| < -b → |f x - (-1)| < ε := by
  intro ε hε x _ hx
  have : x < 0 := by linarith [(abs_lt.mp hx).2]
  rw [hneg x this, sub_self, abs_zero]; exact hε

theorem text_sign_neg_approaches {b : ℝ} (hb : b < 0) : ApproachesLimit f b (-1) :=
  fun ε hε => ⟨-b, by linarith, text_sign_neg hpos hneg hb ε hε⟩

/-- p. 94: "`f` does not approach any number near `0`". -/
theorem text_sign_no_limit_zero : ¬ ∃ l, ApproachesLimit f 0 l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, hd⟩ := hl 1 one_pos
  have e1 := hd (δ / 2) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
    (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
  have e2 := hd (-(δ / 2)) (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [hpos _ (by linarith)] at e1
  rw [hneg _ (by linarith)] at e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e2.2]

/-- p. 105: `lim_{x→0⁺} f(x) = 1`. -/
theorem text_sign_above_zero : ApproachesAbove f 0 1 := by
  intro ε hε
  refine ⟨1, one_pos, fun x hx _ => ?_⟩
  rw [hpos x (by linarith), sub_self, abs_zero]; exact hε

/-- p. 105: `lim_{x→0⁻} f(x) = −1`. -/
theorem text_sign_below_zero : ApproachesBelow f 0 (-1) := by
  intro ε hε
  refine ⟨1, one_pos, fun x hx _ => ?_⟩
  rw [hneg x (by linarith), sub_self, abs_zero]; exact hε

end Sign

/-! ## `x²` and `x³` with Spivak's `δ` (pp. 94–95) -/

/-- pp. 94–95: if `|x − a| < min(1, ε/(2|a| + 1))`, then `|x² − a²| < ε`. -/
theorem text_sq_delta {a ε x : ℝ} (hε : 0 < ε) (hx : |x - a| < min 1 (ε / (2 * |a| + 1))) :
    |x ^ 2 - a ^ 2| < ε := by
  have h2 : |x - a| < ε / (2 * |a| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have h1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hxb : |x| < 1 + |a| := by
    have := abs_sub_abs_le_abs_sub x a
    linarith
  have hxa : |x + a| < 2 * |a| + 1 := by
    have := abs_add_le x a
    linarith
  calc |x ^ 2 - a ^ 2| = |x - a| * |x + a| := by rw [← abs_mul]; congr 1; ring
    _ < (ε / (2 * |a| + 1)) * (2 * |a| + 1) :=
        mul_lt_mul'' h2 hxa (abs_nonneg _) (abs_nonneg _)
    _ = ε := by field_simp

/-- p. 95: if `|x − a| < min(1, ε/((1 + |a|)² + |a|(1 + |a|) + |a|²))`, then
`|x³ − a³| < ε`. -/
theorem text_cube_delta {a ε x : ℝ} (hε : 0 < ε)
    (hx : |x - a| < min 1 (ε / ((1 + |a|) ^ 2 + |a| * (1 + |a|) + |a| ^ 2))) :
    |x ^ 3 - a ^ 3| < ε := by
  set D := (1 + |a|) ^ 2 + |a| * (1 + |a|) + |a| ^ 2 with hD
  have hDpos : 0 < D := by positivity
  have h1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - a| < ε / D := lt_of_lt_of_le hx (min_le_right _ _)
  have hxb : |x| < 1 + |a| := by
    have := abs_sub_abs_le_abs_sub x a
    linarith
  have hq : |x ^ 2 + a * x + a ^ 2| ≤ |x| ^ 2 + |a| * |x| + |a| ^ 2 := by
    calc |x ^ 2 + a * x + a ^ 2| ≤ |x ^ 2 + a * x| + |a ^ 2| := abs_add_le _ _
      _ ≤ |x ^ 2| + |a * x| + |a ^ 2| := by gcongr; exact abs_add_le _ _
      _ = |x| ^ 2 + |a| * |x| + |a| ^ 2 := by rw [abs_mul, abs_pow, abs_pow]
  have hlt : |x ^ 2 + a * x + a ^ 2| < D := by
    have : |x| ^ 2 + |a| * |x| + |a| ^ 2 < D := by
      rw [hD]; nlinarith [abs_nonneg x, abs_nonneg a]
    linarith
  calc |x ^ 3 - a ^ 3| = |x - a| * |x ^ 2 + a * x + a ^ 2| := by
        rw [← abs_mul]; congr 1; ring
    _ < (ε / D) * D := mul_lt_mul'' h2 hlt (abs_nonneg _) (abs_nonneg _)
    _ = ε := by field_simp

/-- p. 95: `x³ → a³` near `a`, with Spivak's `δ`. -/
theorem text_cube_approaches (a : ℝ) : ApproachesLimit (fun x => x ^ 3) a (a ^ 3) :=
  fun ε hε => ⟨min 1 (ε / ((1 + |a|) ^ 2 + |a| * (1 + |a|) + |a| ^ 2)), by positivity,
    fun x _ hx => text_cube_delta hε hx⟩

/-! ## Using Theorem 2 (pp. 100, 103) -/

/-- `xⁿ → aⁿ`, by repeated use of Theorem 2(2). -/
theorem text_pow_approaches (a : ℝ) (n : ℕ) : ApproachesLimit (fun x => x ^ n) a (a ^ n) := by
  induction n with
  | zero => simpa using const_approaches 1 a
  | succ n ih =>
    have := theorem2_mul ih (id_approaches a)
    simpa only [pow_succ] using this

/-- p. 100: `lim_{x→a} (x + t³) = a + t³`. -/
theorem text_lim_x_add_t_cube (t a : ℝ) :
    ApproachesLimit (fun x => x + t ^ 3) a (a + t ^ 3) :=
  theorem2_add (id_approaches a) (const_approaches (t ^ 3) a)

/-- p. 100: `lim_{t→a} (x + t³) = x + a³`. -/
theorem text_lim_t_x_add_t_cube (x a : ℝ) :
    ApproachesLimit (fun t => x + t ^ 3) a (x + a ^ 3) :=
  theorem2_add (const_approaches x a) (text_pow_approaches a 3)

/-- p. 103: by Theorem 2, `lim_{x→a} (x³ + 7x⁵)/(x² + 1) = (a³ + 7a⁵)/(a² + 1)`. -/
theorem text_lim_rational (a : ℝ) :
    ApproachesLimit (fun x => (x ^ 3 + 7 * x ^ 5) / (x ^ 2 + 1)) a
      ((a ^ 3 + 7 * a ^ 5) / (a ^ 2 + 1)) :=
  theorem2_div
    (theorem2_add (text_pow_approaches a 3)
      (theorem2_mul (const_approaches 7 a) (text_pow_approaches a 5)))
    (theorem2_add (text_pow_approaches a 2) (const_approaches 1 a))
    (by positivity)

/-- p. 103: the `δ` recipe for `x² + x`: with
`δ = min(min(1, (ε/2)/(2|a| + 1)), ε/2)`, `0 < |x − a| < δ` gives
`|x² + x − (a² + a)| < ε`. -/
theorem text_sq_add_delta {a ε x : ℝ} (hε : 0 < ε)
    (hx : |x - a| < min (min 1 ((ε / 2) / (2 * |a| + 1))) (ε / 2)) :
    |x ^ 2 + x - (a ^ 2 + a)| < ε := by
  have h1 := text_sq_delta (half_pos hε) (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 : |x - a| < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  calc |x ^ 2 + x - (a ^ 2 + a)| = |(x ^ 2 - a ^ 2) + (x - a)| := by ring_nf
    _ ≤ |x ^ 2 - a ^ 2| + |x - a| := abs_add_le _ _
    _ < ε := by linarith

/-- p. 103: hence `x² + x → a² + a` near `a` with that `δ`. -/
theorem text_sq_add_approaches (a : ℝ) :
    ApproachesLimit (fun x => x ^ 2 + x) a (a ^ 2 + a) :=
  fun ε hε => ⟨min (min 1 ((ε / 2) / (2 * |a| + 1))) (ε / 2), by positivity,
    fun x _ hx => text_sq_add_delta hε hx⟩

/-- p. 104: the `δ` recipe for `1/x²` (`a ≠ 0`): with
`δ = min(1, min(|a|²/2, ε|a|⁴/2)/(2|a| + 1))`, `0 < |x − a| < δ` gives `x ≠ 0` and
`|1/x² − 1/a²| < ε`. -/
theorem text_inv_sq_delta {a ε x : ℝ} (ha : a ≠ 0) (hε : 0 < ε)
    (hx : |x - a| < min 1 (min (|a| ^ 2 / 2) (ε * |a| ^ 4 / 2) / (2 * |a| + 1))) :
    x ≠ 0 ∧ |1 / x ^ 2 - 1 / a ^ 2| < ε := by
  have hapos : 0 < |a| := abs_pos.mpr ha
  -- the `x²` recipe, applied with `min(|a|²/2, ε|a|⁴/2)` in place of `ε`
  have hsq := text_sq_delta (show 0 < min (|a| ^ 2 / 2) (ε * |a| ^ 4 / 2) by positivity) hx
  have hy0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hA : |a ^ 2| = |a| ^ 2 := abs_pow a 2
  -- then the estimate of Lemma (3) (p. 101) with `y = x²`, `y₀ = a²`
  have e1 : |x ^ 2 - a ^ 2| < |a ^ 2| / 2 := by
    rw [hA]; exact lt_of_lt_of_le hsq (min_le_left _ _)
  have e2 : |x ^ 2 - a ^ 2| < ε * |a ^ 2| ^ 2 / 2 := by
    rw [hA, ← pow_mul]; exact lt_of_lt_of_le hsq (min_le_right _ _)
  have hm0 : 0 < |a ^ 2| := abs_pos.mpr hy0
  have hgb : |a ^ 2| / 2 < |x ^ 2| := by
    have := abs_sub_abs_le_abs_sub (a ^ 2) (x ^ 2)
    rw [abs_sub_comm] at this
    linarith
  have hgne : x ^ 2 ≠ 0 := by
    intro hc; rw [hc, abs_zero] at hgb; linarith
  refine ⟨fun h => hgne (by rw [h]; ring), ?_⟩
  have key : |1 / x ^ 2 - 1 / a ^ 2| = |x ^ 2 - a ^ 2| / (|x ^ 2| * |a ^ 2|) := by
    rw [div_sub_div _ _ hgne hy0, abs_div, abs_mul]
    congr 1
    rw [show (1:ℝ) * a ^ 2 - x ^ 2 * 1 = -(x ^ 2 - a ^ 2) by ring, abs_neg]
  rw [key, div_lt_iff₀ (by positivity)]
  have hprod : |a ^ 2| ^ 2 / 2 < |x ^ 2| * |a ^ 2| := by nlinarith
  calc |x ^ 2 - a ^ 2| < ε * |a ^ 2| ^ 2 / 2 := e2
    _ = ε * (|a ^ 2| ^ 2 / 2) := by ring
    _ < ε * (|x ^ 2| * |a ^ 2|) := mul_lt_mul_of_pos_left hprod hε

/-- p. 104: hence `1/x² → 1/a²` near `a ≠ 0` with that `δ`. -/
theorem text_inv_sq_approaches {a : ℝ} (ha : a ≠ 0) :
    ApproachesLimit (fun x => 1 / x ^ 2) a (1 / a ^ 2) :=
  fun ε hε => ⟨min 1 (min (|a| ^ 2 / 2) (ε * |a| ^ 4 / 2) / (2 * |a| + 1)),
    by have := abs_pos.mpr ha; positivity,
    fun x _ hx => (text_inv_sq_delta ha hε hx).2⟩

/-! ## Thomae's function on `(0, 1)` (p. 97, Figure 14) -/

/-- Spivak's function of Figure 14, on `(0,1)`: `0` at irrationals, `1/q` at `p/q` in
lowest terms (defined as `0` outside `(0,1)`, where the book leaves it undefined). -/
noncomputable def textThomae (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then Chapter06.thomae x else 0

/-- p. 97: for any `a` with `0 < a < 1`, the function of Figure 14 approaches `0` at `a`.
(It is squeezed by Thomae's function on all of `ℝ`, whose limit is `0` everywhere,
`Chapter06.problem16_c`; the proof there is Spivak's: only finitely many `p/q` with
`1/q ≥ ε` lie near `a`, and the nearest one gives `δ`.) -/
theorem text_thomae_approaches {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ApproachesLimit textThomae a 0 := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Chapter06.problem16_c a ε hε
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have e : |Chapter06.thomae x - 0| < ε := hd x hx0 hx
  show |textThomae x - 0| < ε
  unfold textThomae
  split_ifs
  · exact e
  · simpa using hε

/-! ## A limit at infinity (p. 105) -/

/-- p. 105: `lim_{x→∞} sin 1/x = 0` (the claim of Chapter 4). -/
theorem text_sin_inv_atTop : ApproachesAtTop (fun x => Real.sin (1 / x)) 0 := by
  intro ε hε
  refine ⟨1 / ε, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have hinv : 1 / x < ε := by
    rw [div_lt_iff₀ hx0]; rw [div_lt_iff₀ hε] at hx; linarith
  show |Real.sin (1 / x) - 0| < ε
  rw [sub_zero]
  calc |Real.sin (1 / x)| ≤ |1 / x| := Real.abs_sin_le_abs
    _ = 1 / x := abs_of_pos (by positivity)
    _ < ε := hinv

end Chapter05
end Spivak
