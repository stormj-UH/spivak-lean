/-
# Spivak, *Calculus*, Chapter 9: audit additions

Checked against the printed book (pp. 147–165).  Additions:

* Problem 25 asks what can be said about `f⁽ᵏ⁾` when `f` is even *or* odd; the existing
  `problem25` covers even `f`, and `problem25_odd` here covers odd `f`.
-/
import SpivakCalculus.Chapter09Problems

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter09

open Chapter05 Chapter06 Chapter10

/-- Problem 25, the odd case: the `k`-th derivative of an odd function is odd for even
`k` and even for odd `k`: `f⁽ᵏ⁾(-x) = -(-1)ᵏ f⁽ᵏ⁾(x)`. -/
theorem problem25_odd {F : ℕ → ℝ → ℝ} (hF : ∀ k x, HasDerivAtPoint (F k) x (F (k + 1) x))
    (hodd : ∀ y, F 0 (-y) = -F 0 y) : ∀ k x, F k (-x) = -((-1) ^ k * F k x) := by
  intro k
  induction k with
  | zero => simpa using hodd
  | succ k ih =>
    intro x
    rcases neg_one_pow_eq_or ℝ k with hk | hk
    · have h := problem24 (fun y => by rw [ih, hk, one_mul]) (hF k (-x))
      have := deriv_unique h (hF k x)
      rw [pow_succ, hk]; linarith
    · have h := problem23 (fun y => by rw [ih, hk]; ring) (hF k (-x))
      have := deriv_unique h (hF k x)
      rw [pow_succ, hk]; linarith

end Chapter09
end Spivak
