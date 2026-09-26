/-
# Spivak, *Calculus*, 4th edition, Chapter 5: Limits — new and changed material

The 4th edition rewrites the opening examples of Chapter 5 (pp. 92–94) and
adds or changes a few problems.  Everything identical to the 3rd edition is in
`SpivakCalculus/Chapter05*.lean` (namespace `Spivak.Chapter05`); see
`docs/fourth/chapter05.md` for the full concordance.  This file covers:

* **Text (pp. 92–94, new):** `f(x) = 3x` near `5` and near `a`
  (`text_3x_near_five`, `text_3x`), `f(x) = 3,000,000x` (`text_3000000x`, with a
  correction), `x² → 9` near `3` with `δ = min(ε/7, 1)` and the suggested
  exercise with `|x − 3| < 10` (`text_sq_near_three`, `text_sq_near_three_ten`),
  `1/x → 1/3` near `3` with `δ = min(6ε, 1)` (`text_inv_near_three`),
  `1/x → −1/3` near `−3` (`text_inv_near_neg_three`), and `1/x → 1/a` near any
  `a ≠ 0` via the stipulation `|x − a| < |a|/2` (`text_inv_step`, `text_inv`).
* **Text (p. 97, moved):** the sign function example, which the 4th edition
  now uses to conclude the examples (`signFn_*`, and the one-sided limits of
  p. 106).
* **Problems:** 3(i), 3(ii), 3(iii), 3(vi) (new parts of Problem 3), 15(i)
  (`sin 3x / x`), 40(c), 41(a), 41(b).
-/
import SpivakCalculus.Chapter05ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter05

open Spivak.Chapter05 Real

/-- A `δ` that works for every `ε` gives a limit. -/
theorem lim_of_delta {f : ℝ → ℝ} {a l : ℝ} (δ : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < δ ε)
    (h : ∀ ε > 0, ∀ x, 0 < |x - a| → |x - a| < δ ε → |f x - l| < ε) :
    ApproachesLimit f a l :=
  fun ε hε => ⟨δ ε, hδ ε hε, h ε hε⟩

/-! ## Text, p. 92: `f(x) = 3x` -/

/-- p. 92: to get `3x` within `ε` of `15` it suffices that `|x − 5| < ε/3`. -/
theorem text_3x_near_five (ε x : ℝ) (hx : |x - 5| < ε / 3) : |3 * x - 15| < ε := by
  rw [show 3 * x - 15 = 3 * (x - 5) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith

/-- p. 92: the two numerical instances: `|x − 5| < 1/30` gives `|3x − 15| < 1/10`, and
`|x − 5| < 1/300` gives `|3x − 15| < 1/100`. -/
theorem text_3x_near_five_instances (x : ℝ) :
    (|x - 5| < 1 / 30 → |3 * x - 15| < 1 / 10) ∧
      (|x - 5| < 1 / 300 → |3 * x - 15| < 1 / 100) :=
  ⟨fun h => text_3x_near_five _ x (by linarith), fun h => text_3x_near_five _ x (by linarith)⟩

/-- p. 92: `3x` approaches `3a` near any `a`, with `δ = ε/3`. -/
theorem text_3x (a : ℝ) : ApproachesLimit (fun x => 3 * x) a (3 * a) := by
  refine lim_of_delta (fun ε => ε / 3) (fun ε hε => by positivity) fun ε hε x _ hx => ?_
  show |3 * x - 3 * a| < ε
  rw [show 3 * x - 3 * a = 3 * (x - a) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith

/-- p. 92: `f(x) = 3,000,000x`, with `δ = ε/3,000,000`.

**Correction to Spivak (4th ed.):** the text says this choice ensures
`|f(x) − a| < ε`; it ensures `|f(x) − 3,000,000a| < ε` (the limit is `3,000,000a`, not `a`). -/
theorem text_3000000x (a ε x : ℝ) (hx : |x - a| < ε / 3000000) :
    |3000000 * x - 3000000 * a| < ε := by
  rw [show 3000000 * x - 3000000 * a = 3000000 * (x - a) by ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 3000000)]
  linarith

theorem text_3000000x_limit (a : ℝ) :
    ApproachesLimit (fun x => 3000000 * x) a (3000000 * a) :=
  lim_of_delta (fun ε => ε / 3000000) (fun ε hε => by positivity)
    fun ε hε x _ hx => text_3000000x a ε x hx

/-! ## Text, pp. 92–93: `f(x) = x²` near `3` -/

/-- pp. 92–93: `|x − 3| < min(ε/7, 1)` gives `|x² − 9| < ε` (via `|x + 3| < 7`). -/
theorem text_sq_near_three (ε x : ℝ) (hε : 0 < ε) (hx : |x - 3| < min (ε / 7) 1) :
    |x ^ 2 - 9| < ε := by
  have h1 : |x - 3| < ε / 7 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
  have h3 : |x + 3| < 7 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [show x ^ 2 - 9 = (x - 3) * (x + 3) by ring, abs_mul]
  calc |x - 3| * |x + 3| ≤ |x - 3| * 7 := mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
    _ < ε / 7 * 7 := by nlinarith
    _ = ε := by ring

/-- p. 93, the suggested exercise: starting instead from `|x − 3| < 10` (so that
`−7 < x < 13` and `|x + 3| < 16`), `|x − 3| < min(ε/16, 10)` gives `|x² − 9| < ε`. -/
theorem text_sq_near_three_ten (ε x : ℝ) (hε : 0 < ε) (hx : |x - 3| < min (ε / 16) 10) :
    |x ^ 2 - 9| < ε := by
  have h1 : |x - 3| < ε / 16 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
  have h3 : |x + 3| < 16 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [show x ^ 2 - 9 = (x - 3) * (x + 3) by ring, abs_mul]
  calc |x - 3| * |x + 3| ≤ |x - 3| * 16 := mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
    _ < ε / 16 * 16 := by nlinarith
    _ = ε := by ring

theorem text_sq_near_three_limit : ApproachesLimit (fun x => x ^ 2) 3 9 :=
  lim_of_delta (fun ε => min (ε / 7) 1) (fun ε hε => lt_min (by positivity) one_pos)
    fun ε hε x _ hx => text_sq_near_three ε x hε hx

/-- p. 93: for general `a`, `|x − a| < min(ε/(2|a| + 1), 1)` gives `|x² − a²| < ε`
(Spivak's `δ`; this is the 3rd edition's `Spivak.Chapter05.sq_approaches`, whose
`δ` is the same minimum written in the other order). -/
theorem text_sq (a ε x : ℝ) (hε : 0 < ε) (hx : |x - a| < min (ε / (2 * |a| + 1)) 1) :
    |x ^ 2 - a ^ 2| < ε := by
  have h1 : |x - a| < ε / (2 * |a| + 1) := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxb : |x| < 1 + |a| := by linarith [abs_sub_abs_le_abs_sub x a]
  have hxa : |x + a| < 2 * |a| + 1 := by linarith [abs_add_le x a]
  rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, abs_mul]
  calc |x - a| * |x + a| ≤ |x - a| * (2 * |a| + 1) :=
        mul_le_mul_of_nonneg_left hxa.le (abs_nonneg _)
    _ < ε / (2 * |a| + 1) * (2 * |a| + 1) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
    _ = ε := by field_simp

/-! ## Text, pp. 93–94: `f(x) = 1/x` -/

/-- pp. 93–94: `|x − 3| < min(6ε, 1)` gives `|1/x − 1/3| < ε` (via `2 < x < 4`,
`1/|x| < 1/2`, and `|1/x − 1/3| = (1/3)(1/|x|)|x − 3| < (1/6)|x − 3|`). -/
theorem text_inv_near_three (ε x : ℝ) (hε : 0 < ε) (hx : |x - 3| < min (6 * ε) 1) :
    |1 / x - 1 / 3| < ε := by
  have h1 : |x - 3| < 6 * ε := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
  have hxpos : 0 < x := by linarith [h2.1]
  have key : |1 / x - 1 / 3| = 1 / 3 * (1 / |x|) * |x - 3| := by
    rw [abs_of_pos hxpos, show 1 / x - 1 / 3 = -(x - 3) / (3 * x) by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 3 * x)]
    field_simp
  have hinv : 1 / |x| < 1 / 2 := by
    rw [abs_of_pos hxpos]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [h2.1])
  rw [key]
  calc 1 / 3 * (1 / |x|) * |x - 3| ≤ 1 / 3 * (1 / 2) * |x - 3| := by
        gcongr
    _ < 1 / 3 * (1 / 2) * (6 * ε) := by nlinarith
    _ = ε := by ring

/-- p. 94: likewise `1/x` approaches `−1/3` near `−3` (starting from `|x − (−3)| < 1`,
i.e. `−4 < x < −2`). -/
theorem text_inv_near_neg_three (ε x : ℝ) (hε : 0 < ε) (hx : |x - (-3)| < min (6 * ε) 1) :
    |1 / x - (-1 / 3)| < ε := by
  have h := text_inv_near_three ε (-x) hε (by
    rw [show -x - 3 = -(x - (-3)) by ring, abs_neg]; exact hx)
  rw [show 1 / -x - 1 / 3 = -(1 / x - (-1 / 3)) by ring, abs_neg] at h
  exact h

theorem text_inv_near_three_limit : ApproachesLimit (fun x => 1 / x) 3 (1 / 3) :=
  lim_of_delta (fun ε => min (6 * ε) 1) (fun ε hε => lt_min (by positivity) one_pos)
    fun ε hε x _ hx => text_inv_near_three ε x hε hx

theorem text_inv_near_neg_three_limit : ApproachesLimit (fun x => 1 / x) (-3) (-1 / 3) :=
  lim_of_delta (fun ε => min (6 * ε) 1) (fun ε hε => lt_min (by positivity) one_pos)
    fun ε hε x _ hx => text_inv_near_neg_three ε x hε hx

/-- p. 94 (Figure 7): the stipulation `|x − a| < |a|/2` ("`x` less than half as far
from `0` as `a`") ensures `x ≠ 0` and `1/|x| < 2/|a|` — the two checks the reader is
asked to make. -/
theorem text_inv_step {a x : ℝ} (ha : a ≠ 0) (hx : |x - a| < |a| / 2) :
    x ≠ 0 ∧ 1 / |x| < 2 / |a| := by
  have hapos : 0 < |a| := abs_pos.mpr ha
  have hxa : |a| / 2 < |x| := by linarith [abs_sub_abs_le_abs_sub a x, abs_sub_comm a x]
  have hxpos : 0 < |x| := by linarith
  refine ⟨abs_pos.mp hxpos, ?_⟩
  rw [div_lt_div_iff₀ hxpos hapos]
  linarith

/-- p. 94, "work out the rest of the argument": with `δ = min(|a|/2, ε|a|²/2)`,
`0 < |x − a| < δ` gives `|1/x − 1/a| < ε`; so `1/x` approaches `1/a` near every
`a ≠ 0`. -/
theorem text_inv_delta {a ε x : ℝ} (ha : a ≠ 0) (hε : 0 < ε)
    (hx : |x - a| < min (|a| / 2) (ε * |a| ^ 2 / 2)) : |1 / x - 1 / a| < ε := by
  have hapos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨hx0, hinv⟩ := text_inv_step ha (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 : |x - a| < ε * |a| ^ 2 / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have key : |1 / x - 1 / a| = 1 / |x| * (1 / |a|) * |x - a| := by
    rw [show 1 / x - 1 / a = -(x - a) / (x * a) by field_simp; ring, abs_div, abs_neg, abs_mul]
    field_simp
  rw [key]
  calc 1 / |x| * (1 / |a|) * |x - a| ≤ 2 / |a| * (1 / |a|) * |x - a| := by
        gcongr
    _ < 2 / |a| * (1 / |a|) * (ε * |a| ^ 2 / 2) := by
        apply mul_lt_mul_of_pos_left h2; positivity
    _ = ε := by field_simp

theorem text_inv {a : ℝ} (ha : a ≠ 0) : ApproachesLimit (fun x => 1 / x) a (1 / a) := by
  have hapos : 0 < |a| := abs_pos.mpr ha
  exact lim_of_delta (fun ε => min (|a| / 2) (ε * |a| ^ 2 / 2))
    (fun ε hε => lt_min (by positivity) (by positivity))
    fun ε hε x _ hx => text_inv_delta ha hε hx

/-! ## Text, p. 97 (moved from p. 94 of the 3rd edition): the sign function -/

/-- The function of Figure 14 (4th ed.): `−1` for `x < 0`, `1` for `x > 0` (its value
at `0`, where the book leaves it undefined, plays no role). -/
noncomputable def signFn (x : ℝ) : ℝ := if x < 0 then -1 else 1

/-- p. 97: if `a > 0`, `signFn` approaches `1` near `a` (`δ = a`). -/
theorem signFn_pos {a : ℝ} (ha : 0 < a) : ApproachesLimit signFn a 1 := by
  intro ε hε
  refine ⟨a, ha, fun x _ hx => ?_⟩
  have hx0 : 0 < x := by linarith [(abs_lt.mp hx).1]
  simp [signFn, not_lt.mpr hx0.le, hε]

/-- p. 97: if `b < 0`, `signFn` approaches `−1` near `b` (`δ = −b`). -/
theorem signFn_neg {b : ℝ} (hb : b < 0) : ApproachesLimit signFn b (-1) := by
  intro ε hε
  refine ⟨-b, by linarith, fun x _ hx => ?_⟩
  have hx0 : x < 0 := by linarith [(abs_lt.mp hx).2]
  simp [signFn, hx0, hε]

/-- p. 97: `signFn` approaches no number near `0`. -/
theorem signFn_no_limit : ¬ ∃ l, ApproachesLimit signFn 0 l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, h⟩ := hl (1 / 2) (by norm_num)
  have e1 := h (δ / 2) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
    (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
  have e2 := h (-(δ / 2)) (by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; positivity)
    (by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
  have p1 : signFn (δ / 2) = 1 := by simp [signFn, not_lt.mpr (by positivity : (0:ℝ) ≤ δ / 2)]
  have p2 : signFn (-(δ / 2)) = -1 := by simp [signFn, hδ]
  rw [p1] at e1; rw [p2] at e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e2.2]

/-- p. 106: for the function of Figure 14, `lim_{x→0⁺} f(x) = 1` and
`lim_{x→0⁻} f(x) = −1`. -/
theorem signFn_one_sided : ApproachesAbove signFn 0 1 ∧ ApproachesBelow signFn 0 (-1) := by
  refine ⟨fun ε hε => ⟨1, one_pos, fun x hx _ => ?_⟩, fun ε hε => ⟨1, one_pos, fun x hx _ => ?_⟩⟩
  · have : 0 < x := by linarith
    simp [signFn, not_lt.mpr this.le, hε]
  · have : x < 0 := by linarith
    simp [signFn, this, hε]

/-! ## Problem 3 (new parts (i), (ii), (iii), (vi)) -/

/-- Problem 3(i): `f(x) = x[3 − cos(x²)]`, `a = 0`: the limit is `l = 0`, and
`δ = ε/4` works (since `2 ≤ 3 − cos(x²) ≤ 4`). -/
theorem problem3_i (ε : ℝ) (hε : 0 < ε) :
    0 < ε / 4 ∧ ∀ x, 0 < |x - 0| → |x - 0| < ε / 4 →
      |x * (3 - Real.cos (x ^ 2)) - 0| < ε := by
  refine ⟨by positivity, fun x _ hx => ?_⟩
  rw [sub_zero] at hx ⊢
  have hc1 := Real.cos_le_one (x ^ 2)
  have hc2 := Real.neg_one_le_cos (x ^ 2)
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 3 - Real.cos (x ^ 2) by linarith)]
  nlinarith [abs_nonneg x]

theorem problem3_i_limit : ApproachesLimit (fun x => x * (3 - Real.cos (x ^ 2))) 0 0 :=
  lim_of_delta (fun ε => ε / 4) (fun ε hε => by positivity)
    fun ε hε => (problem3_i ε hε).2

/-- Problem 3(ii): `f(x) = x² + 5x − 2`, `a = 2`: the limit is `l = 12`, and
`δ = min(1, ε/10)` works (since `x² + 5x − 14 = (x − 2)(x + 7)` and `|x + 7| < 10`
when `|x − 2| < 1`). -/
theorem problem3_ii (ε : ℝ) (hε : 0 < ε) :
    0 < min 1 (ε / 10) ∧ ∀ x, 0 < |x - 2| → |x - 2| < min 1 (ε / 10) →
      |x ^ 2 + 5 * x - 2 - 12| < ε := by
  refine ⟨lt_min one_pos (by positivity), fun x _ hx => ?_⟩
  have h1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 : |x - 2| < ε / 10 := lt_of_lt_of_le hx (min_le_right _ _)
  have h3 : |x + 7| < 10 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [show x ^ 2 + 5 * x - 2 - 12 = (x - 2) * (x + 7) by ring, abs_mul]
  calc |x - 2| * |x + 7| ≤ |x - 2| * 10 := mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
    _ < ε / 10 * 10 := by nlinarith
    _ = ε := by ring

theorem problem3_ii_limit : ApproachesLimit (fun x => x ^ 2 + 5 * x - 2) 2 12 :=
  lim_of_delta (fun ε => min 1 (ε / 10)) (fun ε hε => lt_min one_pos (by positivity))
    fun ε hε => (problem3_ii ε hε).2

/-- Problem 3(iii): `f(x) = 100/x`, `a = 1`: the limit is `l = 100`, and
`δ = min(1/2, ε/200)` works (for `|x − 1| < 1/2` we have `x > 1/2`, so
`|100/x − 100| = 100|x − 1|/|x| < 200|x − 1|`). -/
theorem problem3_iii (ε : ℝ) (hε : 0 < ε) :
    0 < min (1 / 2) (ε / 200) ∧ ∀ x, 0 < |x - 1| → |x - 1| < min (1 / 2) (ε / 200) →
      |100 / x - 100| < ε := by
  refine ⟨lt_min (by norm_num) (by positivity), fun x _ hx => ?_⟩
  have h1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 : |x - 1| < ε / 200 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxpos : 1 / 2 < x := by linarith [h1.1]
  rw [show 100 / x - 100 = -(100 * (x - 1)) / x by field_simp; ring, abs_div, abs_neg, abs_mul,
    abs_of_pos (show (0:ℝ) < x by linarith), div_lt_iff₀ (show (0:ℝ) < x by linarith)]
  norm_num
  nlinarith [abs_nonneg (x - 1)]

theorem problem3_iii_limit : ApproachesLimit (fun x => 100 / x) 1 100 :=
  lim_of_delta (fun ε => min (1 / 2) (ε / 200)) (fun ε hε => lt_min (by norm_num) (by positivity))
    fun ε hε => (problem3_iii ε hε).2

/-- Problem 3(vi): `f(x) = x/(2 − sin²x)`, `a = 0`: the limit is `l = 0`, and
`δ = ε` works (since `2 − sin²x ≥ 1`). -/
theorem problem3_vi (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 0| → |x - 0| < ε → |x / (2 - Real.sin x ^ 2) - 0| < ε := by
  intro x _ hx
  rw [sub_zero] at hx ⊢
  have hs : Real.sin x ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq x; nlinarith [sq_nonneg (Real.cos x)]
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 - Real.sin x ^ 2 by linarith),
    div_lt_iff₀ (show (0:ℝ) < 2 - Real.sin x ^ 2 by linarith)]
  nlinarith [abs_nonneg x]

theorem problem3_vi_limit : ApproachesLimit (fun x => x / (2 - Real.sin x ^ 2)) 0 0 :=
  lim_of_delta (fun ε => ε) (fun ε hε => hε) fun ε hε => problem3_vi ε hε

/-! ## Problem 15(i) -/

/-- Problem 15(i) (4th ed.): `lim_{x→0} (sin 3x)/x = 3α`, where `α = lim_{x→0} (sin x)/x`. -/
theorem problem15_i {α : ℝ} (hα : ApproachesLimit (fun x => Real.sin x / x) 0 α) :
    ApproachesLimit (fun x => Real.sin (3 * x) / x) 0 (3 * α) := by
  have := theorem2_mul (const_approaches 3 0) (lim_comp_mul hα (by norm_num : (3:ℝ) ≠ 0))
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show 3 * (Real.sin (3 * x) / (3 * x)) = Real.sin (3 * x) / x
  field_simp

/-! ## Problem 40(c) -/

/-- `sin x / x → 1` near `0` (from the continuity of Mathlib's `sinc`). -/
theorem sin_div_limit : ApproachesLimit (fun x => Real.sin x / x) 0 1 := by
  have h := limitOfContinuousAt (f := Real.sinc) (a := 0) (l := 1)
    Real.continuous_sinc.continuousAt Real.sinc_zero
  refine problem11 one_pos (fun x hx0 _ => ?_) h
  rw [sub_zero] at hx0
  exact Real.sinc_of_ne_zero (abs_pos.mp hx0)

/-- Limits at `∞` are unique. -/
theorem atTop_unique {f : ℝ → ℝ} {l m : ℝ} (hl : ApproachesAtTop f l) (hm : ApproachesAtTop f m) :
    l = m := by
  by_contra hne
  have hpos : 0 < |l - m| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
  obtain ⟨N₁, h₁⟩ := hl _ hpos
  obtain ⟨N₂, h₂⟩ := hm _ hpos
  have e1 := h₁ (max N₁ N₂ + 1) (by linarith [le_max_left N₁ N₂])
  have e2 := h₂ (max N₁ N₂ + 1) (by linarith [le_max_right N₁ N₂])
  have := abs_sub_le l (f (max N₁ N₂ + 1)) m
  rw [abs_sub_comm] at e1
  linarith

/-- Problem 40(c): "What limit can you guess from this?"  The perimeter
`2rn sin(π/n)` of the inscribed regular `n`-gon should approach the circumference
`2πr`; by Problem 40(b) it approaches `2πr·α`, so one guesses `α = 1`, i.e.
`lim_{x→0} (sin x)/x = 1`.  We prove: the guess is forced (if the perimeter tends to
`2πr` with `r ≠ 0`, then `α = 1`), the limit really is `1`, and so the perimeter
really does approach `2πr`. -/
theorem problem40_c :
    (∀ {α r : ℝ}, ApproachesLimit (fun x => Real.sin x / x) 0 α → r ≠ 0 →
        ApproachesAtTop (fun n => 2 * r * n * Real.sin (π / n)) (2 * π * r) → α = 1) ∧
      ApproachesLimit (fun x => Real.sin x / x) 0 1 ∧
      ∀ r : ℝ, ApproachesAtTop (fun n => 2 * r * n * Real.sin (π / n)) (2 * π * r) := by
  refine ⟨fun {α r} hα hr hP => ?_, sin_div_limit, fun r => ?_⟩
  · have h := atTop_unique (Spivak.Chapter05.problem40_b hα r) hP
    have h2 : 2 * π * r ≠ 0 := by have := Real.pi_pos; positivity
    have : 2 * π * r * α = 2 * π * r * 1 := by rw [h]; ring
    exact mul_left_cancel₀ h2 this
  · simpa using Spivak.Chapter05.problem40_b sin_div_limit r

/-! ## Problem 41: `c^{1/n} → 1` -/

/-- Problem 41(a), the hint: for `c > 1` and `ε > 0`, we cannot have
`c^{1/n} > 1 + ε` for large `n` — indeed not once `n ≥ c/ε`, since then
`(1 + ε)ⁿ ≥ 1 + nε > c`. -/
theorem problem41_a_hint {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ¬ (1 + ε < c ^ ((n : ℝ)⁻¹)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  refine ⟨N, fun n hn hn0 h => ?_⟩
  have hc0 : (0:ℝ) ≤ c := by linarith
  have hpow : (c ^ ((n : ℝ)⁻¹)) ^ n = c := Real.rpow_inv_natCast_pow hc0 (by omega)
  have hle : (1 + ε) ^ n < c := by
    rw [← hpow]; exact pow_lt_pow_left₀ h (by linarith) (by omega)
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ ε by linarith) n
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have : c < n * ε := by rw [div_lt_iff₀ hε] at hN; nlinarith
  linarith

/-- Problem 41(a): for `c > 1`, `c^{1/n} = ⁿ√c` approaches `1` as `n` becomes large. -/
theorem problem41_a {c : ℝ} (hc : 1 < c) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → |c ^ ((n : ℝ)⁻¹) - 1| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := problem41_a_hint hc (half_pos hε)
  refine ⟨N, fun n hn hn0 => ?_⟩
  have h1 : 1 ≤ c ^ ((n : ℝ)⁻¹) := Real.one_le_rpow hc.le (by positivity)
  have h2 := not_lt.mp (hN n hn hn0)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Problem 41(b): more generally, for any `c > 0`, `c^{1/n}` approaches `1` as `n`
becomes large (for `c < 1` apply (a) to `1/c`). -/
theorem problem41_b {c : ℝ} (hc : 0 < c) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → |c ^ ((n : ℝ)⁻¹) - 1| < ε := by
  intro ε hε
  rcases lt_trichotomy c 1 with h | h | h
  · have hc' : 1 < c⁻¹ := by rw [lt_inv_comm₀ one_pos hc]; simpa using h
    obtain ⟨N, hN⟩ := problem41_a hc' ε hε
    refine ⟨N, fun n hn hn0 => ?_⟩
    have e := hN n hn hn0
    rw [Real.inv_rpow hc.le] at e
    set d := c ^ ((n : ℝ)⁻¹) with hd
    have hd1 : 1 ≤ d⁻¹ := by rw [← Real.inv_rpow hc.le]; exact Real.one_le_rpow hc'.le (by positivity)
    have hdpos : 0 < d := by rw [hd]; positivity
    have hdle : d ≤ 1 := by
      by_contra hcon; rw [not_le] at hcon
      have : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcon
      linarith
    rw [abs_of_nonneg (by linarith)] at e
    rw [abs_of_nonpos (by linarith)]
    -- `1 - d = d (d⁻¹ - 1) ≤ d⁻¹ - 1 < ε`
    have : 1 - d = d * (d⁻¹ - 1) := by field_simp
    rw [neg_sub, this]
    calc d * (d⁻¹ - 1) ≤ 1 * (d⁻¹ - 1) := by gcongr
      _ < ε := by linarith
  · subst h
    exact ⟨0, fun n _ _ => by simpa using hε⟩
  · exact problem41_a h ε hε

end Chapter05
end Fourth
end Spivak
