/-
# Spivak, *Calculus*, Chapter 22: audit additions

Statements re-checked against the printed book (3rd edition, pp. 453–463):

* **Problem 2(v)** `lim (aⁿ - bⁿ)/(aⁿ + bⁿ)` carries no hypothesis on `a, b` in the book;
  `Chapter22Problems.problem2_v` treats `a, b > 0`. Here the general case: the limit is `1` if
  `|b| < |a|`, `-1` if `|a| < |b|`, and `0` if `a = b` (`problem2_v'`). (For `a = -b ≠ 0` the
  denominators vanish for odd `n`, so the expression is not defined.)
* **Problem 15(iii)**: `x³ + x - 1` has exactly one zero on all of `ℝ` (not merely one in the
  interval `(0.682, 0.683)` as in `Chapter22Problems.problem15_iii`): `problem15_iii'`.
-/
import SpivakCalculus.Chapter22ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter22

open Set Filter Topology
open Chapter23 (seqLim_iff_tendsto)

/-- The case `|b| < |a|` of Problem 2(v). -/
theorem problem2_v_gt {a b : ℝ} (h : |b| < |a|) :
    SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) 1 := by
  have ha : a ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; exact absurd h (not_lt.mpr (abs_nonneg b))
  set r := b / a with hr
  have hr1 : |r| < 1 := by
    rw [hr, abs_div, div_lt_one (abs_pos.mpr ha)]; exact h
  have hb : b = a * r := by rw [hr]; field_simp
  have heq : (fun n : ℕ => (a ^ n - b ^ n) / (a ^ n + b ^ n)) =
      fun n : ℕ => (1 - r ^ n) / (1 + r ^ n) := by
    funext n
    rw [hb, mul_pow, show a ^ n - a ^ n * r ^ n = a ^ n * (1 - r ^ n) by ring,
      show a ^ n + a ^ n * r ^ n = a ^ n * (1 + r ^ n) by ring,
      mul_div_mul_left _ _ (pow_ne_zero n ha)]
  rw [heq, seqLim_iff_tendsto]
  have h0 : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr1
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (show (1 : ℝ) + 0 ≠ 0 by norm_num)
  simp only [sub_zero, add_zero, div_one] at this
  exact this

/-- **Problem 2 (v)**, for arbitrary real `a, b`: `(aⁿ - bⁿ)/(aⁿ + bⁿ)` tends to `1` if
`|b| < |a|`, to `-1` if `|a| < |b|`, and to `0` if `a = b`. -/
theorem problem2_v' (a b : ℝ) :
    (|b| < |a| → SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) 1) ∧
    (|a| < |b| → SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) (-1)) ∧
    (a = b → SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) 0) := by
  refine ⟨problem2_v_gt, fun h => ?_, fun h => ?_⟩
  · have h1 := seqLim_iff_tendsto.mp (problem2_v_gt h)
    rw [seqLim_iff_tendsto]
    have := h1.neg
    refine this.congr fun n => ?_
    rw [show a ^ n - b ^ n = -(b ^ n - a ^ n) by ring, add_comm (a ^ n), neg_div]
  · subst h
    rw [seqLim_iff_tendsto]
    simp

/-- **Problem 15 (iii)**, strengthened: `x³ + x - 1` has exactly one zero on `ℝ`, and it lies in
`(0.682, 0.683)`. -/
theorem problem15_iii' : ∃ z ∈ Ioo (0.682 : ℝ) 0.683, z ^ 3 + z - 1 = 0 ∧
    ∀ y : ℝ, y ^ 3 + y - 1 = 0 → y = z := by
  obtain ⟨z, ⟨hz, hzI⟩, -⟩ := problem15_iii
  refine ⟨z, hzI, hz, fun y hy => ?_⟩
  nlinarith [sq_nonneg (y - z), sq_nonneg (y + z), sq_nonneg y, sq_nonneg z]

end Chapter22
end Spivak
