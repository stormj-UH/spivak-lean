/-
# Spivak, *Calculus*, Chapter 7: the worked examples of the text

The unnumbered examples of the running text of Chapter 7 (3rd ed., pp. 120–126),
which show that the hypotheses of Theorems 1, 2, 3 cannot be relaxed, together
with the `n`-th root remark of p. 123 and the function `1/(x² − 2)` of p. 126.
(The numbered theorems are in `Chapter07.lean`; `Chapter07Audit.lean` has them
under Spivak's weaker "continuous on `[a, b]`".)

* p. 121, Figure 4: `f = −1` on `[0, √2)`, `f = 1` on `[√2, 2]` is continuous at
  every point of `[0, 2]` except `√2`, and `f(0) < 0 < f(2)`, yet `f` is never
  `0`: a single discontinuity destroys Theorem 1.
* p. 121, Figure 5: `f = 1/x` (`x ≠ 0`), `f(0) = 0` is continuous at every point
  of `[0, 1]` except `0` but is not bounded above there (`f(1/2N) = 2N > N`);
  the same function shows that `[a, b]` cannot be replaced by `(a, b)` in
  Theorem 2, being continuous but unbounded on `(0, 1)`.
* p. 121, Figure 6: `f = x²` for `x < 1`, `f = 0` for `x ≥ 1` is bounded above on
  `[0, 1]` (so it satisfies the conclusion of Theorem 2) but takes on no maximum
  value there: Theorem 3 is stronger than Theorem 2.
* p. 123: the remark after Theorem 8 — every positive number has an `n`-th root,
  and for odd `n` *every* number has one.
* p. 126: if `√2` did not exist, `f(x) = 1/(x² − 2)` would be continuous on
  `[0, 2]`; it is in fact unbounded there.
-/
import SpivakCalculus.Chapter06Text
import SpivakCalculus.Chapter07ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter07

open Chapter05 Chapter06 Set Real

/-! ## Figure 4 (p. 121): a jump destroys the Intermediate Value Theorem -/

/-- The function of Figure 4: `−1` below `√2`, `1` from `√2` on. -/
noncomputable def fig4 (x : ℝ) : ℝ := if x < √2 then -1 else 1

/-- p. 121: `fig4` is continuous at every point other than `√2` (in particular at
every point of `[0, 2]` except `√2`), satisfies `fig4 0 < 0 < fig4 2`, and yet
takes the value `0` nowhere — one discontinuity destroys Theorem 1. -/
theorem fig4_spec :
    (∀ x, x ≠ √2 → ContinuousAtPoint fig4 x) ∧ ¬ ContinuousAtPoint fig4 √2 ∧
      fig4 0 < 0 ∧ 0 < fig4 2 ∧ ∀ x, fig4 x ≠ 0 := by
  have hs0 : (0:ℝ) < √2 := by positivity
  have hs2 : √2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine cont_of_loc_const (δ := √2 - x) (by linarith) (fun y hy => ?_)
      have := abs_lt.mp hy
      show (if y < √2 then (-1:ℝ) else 1) = if x < √2 then (-1:ℝ) else 1
      rw [if_pos (by linarith), if_pos hlt]
    · refine cont_of_loc_const (δ := x - √2) (by linarith) (fun y hy => ?_)
      have := abs_lt.mp hy
      show (if y < √2 then (-1:ℝ) else 1) = if x < √2 then (-1:ℝ) else 1
      rw [if_neg (by push_neg; linarith), if_neg (by push_neg; linarith)]
  · refine not_cont_left (c := 2) (δ := 1) (by norm_num) one_pos (fun x h1 h2 => ?_)
    show (2:ℝ) ≤ |(if x < √2 then (-1:ℝ) else 1) - (if √2 < √2 then (-1:ℝ) else 1)|
    rw [if_pos h2, if_neg (lt_irrefl _)]
    norm_num
  · show (if (0:ℝ) < √2 then (-1:ℝ) else 1) < 0
    rw [if_pos hs0]; norm_num
  · show (0:ℝ) < if (2:ℝ) < √2 then (-1:ℝ) else 1
    rw [if_neg (by push_neg; linarith)]; norm_num
  · show (if x < √2 then (-1:ℝ) else 1) ≠ 0
    split <;> norm_num

/-! ## Figure 5 (p. 121): a discontinuity destroys boundedness -/

/-- The function of Figure 5: `1/x` off `0`, and `0` at `0`. -/
noncomputable def fig5 (x : ℝ) : ℝ := if x = 0 then 0 else 1 / x

/-- p. 121: `fig5` is continuous at every point except `0`; `fig5(1/2N) = 2N > N`
for `N > 0`, so `fig5` is not bounded above on `[0, 1]`.  Moreover `1/x` is
continuous on the open interval `(0, 1)` and unbounded there, so `[a, b]` cannot
be replaced by `(a, b)` in Theorem 2. -/
theorem fig5_spec :
    (∀ x, x ≠ 0 → ContinuousAtPoint fig5 x) ∧
      (∀ N : ℝ, 0 < N → fig5 (1 / (2 * N)) = 2 * N) ∧
      (¬ ∃ M, ∀ x ∈ Icc (0:ℝ) 1, fig5 x ≤ M) ∧
      (∀ x ∈ Ioo (0:ℝ) 1, ContinuousAtPoint (fun x => 1 / x) x) ∧
      ¬ ∃ M, ∀ x ∈ Ioo (0:ℝ) 1, 1 / x ≤ M := by
  have hcont : ∀ x : ℝ, x ≠ 0 → ContinuousAtPoint fig5 x := by
    intro x hx
    refine cont_of_loc (δ := |x|) (abs_pos.mpr hx)
      (Bridge.of_continuousAt (f := fun y => 1 / y) (by fun_prop (disch := exact hx)))
      (fun y hy => ?_)
    have hy0 : y ≠ 0 := by
      intro h; rw [h, zero_sub, abs_neg] at hy; exact absurd hy (lt_irrefl _)
    show (if y = 0 then (0:ℝ) else 1 / y) = 1 / y
    rw [if_neg hy0]
  have hval : ∀ N : ℝ, 0 < N → fig5 (1 / (2 * N)) = 2 * N := by
    intro N hN
    have hne : 1 / (2 * N) ≠ 0 := by positivity
    show (if 1 / (2 * N) = 0 then (0:ℝ) else 1 / (1 / (2 * N))) = 2 * N
    rw [if_neg hne, one_div_one_div]
  refine ⟨hcont, hval, ?_, fun x hx => Bridge.of_continuousAt
    (by fun_prop (disch := exact ne_of_gt hx.1)), ?_⟩
  · rintro ⟨M, hM⟩
    have hN1 : (1:ℝ) ≤ max M 1 := le_max_right _ _
    have hML : M ≤ max M 1 := le_max_left _ _
    have hNpos : (0:ℝ) < max M 1 := by linarith
    have hmem : 1 / (2 * max M 1) ∈ Icc (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    have h1 := hM _ hmem
    rw [hval _ hNpos] at h1
    linarith
  · rintro ⟨M, hM⟩
    have hN1 : (1:ℝ) ≤ max M 1 := le_max_right _ _
    have hML : M ≤ max M 1 := le_max_left _ _
    have hNpos : (0:ℝ) < max M 1 := by linarith
    have hmem : 1 / (2 * max M 1) ∈ Ioo (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]; linarith
    have h1 := hM _ hmem
    rw [one_div_one_div] at h1
    linarith

/-! ## Figure 6 (p. 121): bounded above, but no maximum -/

/-- The function of Figure 6: `x²` below `1`, `0` from `1` on. -/
noncomputable def fig6 (x : ℝ) : ℝ := if x < 1 then x ^ 2 else 0

/-- p. 121: on `[0, 1]`, `fig6` is bounded above by `1` — it satisfies the
conclusion of Theorem 2 although it is not continuous on `[0, 1]` — but it takes
on no maximum value there: Theorem 3 is strictly stronger than Theorem 2. -/
theorem fig6_spec :
    (∀ x ∈ Icc (0:ℝ) 1, fig6 x ≤ 1) ∧
      ¬ ∃ y ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, fig6 x ≤ fig6 y := by
  have hval : ∀ x : ℝ, x < 1 → fig6 x = x ^ 2 := fun x hx => if_pos hx
  have hval1 : fig6 1 = 0 := if_neg (lt_irrefl _)
  constructor
  · intro x hx
    rcases lt_or_ge x 1 with h | h
    · rw [hval x h]; nlinarith [hx.1]
    · rw [show fig6 x = 0 from if_neg (by push_neg; exact h)]; norm_num
  · rintro ⟨y, hy, hmax⟩
    rcases lt_or_ge y 1 with h | h
    · -- a point between `y` and `1` has a larger value
      set z := (y + 1) / 2 with hz
      have hz1 : z < 1 := by rw [hz]; linarith
      have hyz : y < z := by rw [hz]; linarith
      have hzmem : z ∈ Icc (0:ℝ) 1 := ⟨by rw [hz]; linarith [hy.1], hz1.le⟩
      have := hmax z hzmem
      rw [hval z hz1, hval y h] at this
      nlinarith [hy.1]
    · -- `y = 1`, where the value is `0`, but `f(1/2) = 1/4 > 0`
      have hy1 : y = 1 := le_antisymm hy.2 h
      have := hmax (1/2) ⟨by norm_num, by norm_num⟩
      rw [hval (1/2) (by norm_num), hy1, hval1] at this
      norm_num at this

/-! ## `n`-th roots (p. 123) -/

/-- p. 123: every positive number has a positive `n`-th root (`n ≥ 1`), by the
same argument as Theorem 8: apply Theorem 4 to the continuous function `xⁿ`. -/
theorem exists_nth_root_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x, 0 < x ∧ x ^ n = α := by
  set b := max α 1 + 1 with hb
  have hb1 : (1:ℝ) ≤ b := by rw [hb]; linarith [le_max_right α 1]
  have hbα : α < b := by rw [hb]; linarith [le_max_left α 1]
  have hbn : b ≤ b ^ n := le_self_pow₀ hb1 (by omega)
  have h0 : (0:ℝ) ^ n = 0 := zero_pow (by omega)
  obtain ⟨x, hx, hxe⟩ := theorem4 (f := fun x => x ^ n) (a := 0) (b := b) (c := α)
    (by linarith) (fun x _ => pow_continuous x n)
    ⟨by show (0:ℝ) ^ n < α; rw [h0]; exact hα, by show α < b ^ n; linarith⟩
  exact ⟨x, hx.1, hxe⟩

/-- p. 123: for odd `n`, *every* number has an `n`-th root (if `x` is an `n`-th
root of `α`, then `−x` is one of `−α`). -/
theorem exists_nth_root_odd {n : ℕ} (hn : Odd n) (α : ℝ) : ∃ x, x ^ n = α := by
  have hn1 : 1 ≤ n := hn.pos
  rcases lt_trichotomy α 0 with h | rfl | h
  · obtain ⟨x, _, hx⟩ := exists_nth_root_pos (show (0:ℝ) < -α by linarith) hn1
    exact ⟨-x, by rw [hn.neg_pow, hx]; ring⟩
  · exact ⟨0, zero_pow (by omega)⟩
  · obtain ⟨x, _, hx⟩ := exists_nth_root_pos h hn1
    exact ⟨x, hx⟩

/-! ## `1/(x² − 2)` on `[0, 2]` (p. 126) -/

/-- p. 126: `f(x) = 1/(x² − 2)` is not bounded on `[0, 2]` — `x = √(2 + 1/(N+1))`
lies in `[0, 2]` and gives the value `N + 1`.  (If there were no number with
`x² = 2`, `f` would be continuous on `[0, 2]`, contradicting Theorem 2; so
Theorem 2 depends on the existence of irrational numbers.) -/
theorem inv_sq_sub_two_unbounded : ¬ ∃ M, ∀ x ∈ Icc (0:ℝ) 2, 1 / (x ^ 2 - 2) ≤ M := by
  rintro ⟨M, hM⟩
  have hN0 : (0:ℝ) ≤ max M 0 := le_max_right _ _
  have hMN : M ≤ max M 0 := le_max_left _ _
  set N : ℝ := max M 0 with hN
  set t : ℝ := 2 + 1 / (N + 1) with ht
  have ht0 : (0:ℝ) ≤ t := by rw [ht]; positivity
  have ht4 : t ≤ 4 := by
    rw [ht]
    have : 1 / (N + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hsq : √t ^ 2 = t := Real.sq_sqrt ht0
  have hmem : √t ∈ Icc (0:ℝ) 2 := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    nlinarith [Real.sqrt_nonneg t, hsq]
  have hval : √t ^ 2 - 2 = 1 / (N + 1) := by rw [hsq, ht]; ring
  have := hM _ hmem
  rw [hval, one_div_one_div] at this
  linarith

end Chapter07
end Spivak
