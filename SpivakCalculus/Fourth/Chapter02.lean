/-
# Spivak, *Calculus*, 4th edition, Chapter 2: Numbers of Various Sorts — changed material

The text of Chapter 2 and all but one of its 28 problems are unchanged from the
3rd edition (see `SpivakCalculus/Chapter02*.lean`, namespace `Spivak.Chapter02`,
and `docs/fourth/chapter02.md` for the concordance).  The one mathematical
change is in the definition preceding **Problem 3**: the 4th edition adds

  "and for `k < 0` or `k > n` we just define the binomial coefficient to be 0",

so that the Pascal relation of **Problem 3(a)**,
`C(n+1, k) = C(n, k−1) + C(n, k)`, now holds for *every* integer `k` (in the
3rd edition it only made sense for `1 ≤ k ≤ n`).  This file defines Spivak's
binomial coefficient with that convention (`binom`, via the factorial formula)
and proves 3(a) for all `k : ℤ` (`problem3_a`).
-/
import SpivakCalculus.Chapter02

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter02

open Nat

/-- Spivak's binomial coefficient, 4th edition: `n!/(k!(n−k)!)` for `0 ≤ k ≤ n`
(with `0! = 1`, which covers `C(n,0) = C(n,n) = 1`), and `0` for `k < 0` or
`k > n`. -/
noncomputable def binom (n : ℕ) (k : ℤ) : ℚ :=
  if 0 ≤ k ∧ k ≤ n then (n ! : ℚ) / ((k.toNat)! * (n - k.toNat)!) else 0

/-- For `k ≥ 0` Spivak's `binom` is Mathlib's `Nat.choose` (which is already `0`
for `k > n`). -/
theorem binom_natCast (n m : ℕ) : binom n m = (n.choose m : ℚ) := by
  unfold binom
  split_ifs with h
  · have hm : m ≤ n := by exact_mod_cast h.2
    rw [Int.toNat_natCast, Nat.cast_choose ℚ hm]
  · have hm : n < m := by
      by_contra hc
      exact h ⟨by positivity, by exact_mod_cast (not_lt.mp hc)⟩
    rw [Nat.choose_eq_zero_of_lt hm]; simp

/-- For `k < 0` the binomial coefficient is `0` by definition. -/
theorem binom_neg (n : ℕ) {k : ℤ} (hk : k < 0) : binom n k = 0 := by
  unfold binom
  rw [if_neg (by omega)]

/-- For `k > n` the binomial coefficient is `0` by definition. -/
theorem binom_gt (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) : binom n k = 0 := by
  unfold binom
  rw [if_neg (by omega)]

/-- `C(n, 0) = C(n, n) = 1`. -/
theorem binom_zero_right (n : ℕ) : binom n 0 = 1 ∧ binom n n = 1 := by
  refine ⟨?_, ?_⟩
  · rw [show ((0 : ℤ)) = ((0 : ℕ) : ℤ) by simp, binom_natCast]; simp
  · rw [binom_natCast]; simp

/-- Problem 3(a) (4th ed.): `C(n+1, k) = C(n, k−1) + C(n, k)` for **every**
integer `k`, with the convention that the binomial coefficient is `0` outside
`0 ≤ k ≤ n`. -/
theorem problem3_a (n : ℕ) (k : ℤ) : binom (n + 1) k = binom n (k - 1) + binom n k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [binom_neg _ hk, binom_neg _ (by omega), binom_neg _ hk]; ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases m with _ | m
    · rw [binom_neg n (by norm_num : ((0 : ℕ) : ℤ) - 1 < 0)]
      rw [show (((n + 1 : ℕ)) : ℕ) = n + 1 from rfl]
      have h1 := binom_natCast (n + 1) 0
      have h2 := binom_natCast n 0
      push_cast at h1 h2 ⊢
      rw [h1, h2]; simp
    · rw [show ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℕ) : ℤ) by push_cast; ring]
      rw [binom_natCast, binom_natCast, binom_natCast, Nat.choose_succ_succ]
      push_cast; ring

/-- The extended convention is really needed for 3(a) at the edges: e.g.
`C(1, 0) = C(0, −1) + C(0, 0)` uses `C(0, −1) = 0`, and
`C(1, 2) = C(0, 1) + C(0, 2)` uses `C(0, 1) = C(0, 2) = 0`. -/
theorem problem3_a_edges :
    binom 1 0 = binom 0 (-1) + binom 0 0 ∧ binom 0 (-1) = 0 ∧
      binom 1 2 = binom 0 1 + binom 0 2 ∧ binom 0 1 = 0 ∧ binom 0 2 = 0 := by
  refine ⟨?_, binom_neg 0 (by norm_num), ?_, binom_gt 0 (by norm_num), binom_gt 0 (by norm_num)⟩
  · have := problem3_a 0 0; simpa using this
  · have := problem3_a 0 2; simpa using this

end Chapter02
end Fourth
end Spivak
