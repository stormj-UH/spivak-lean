/-
# Spivak, *Calculus*, Chapter 10: answers pinned down

A back-matter cross-check against Spivak's "Answers to Selected Problems"
(3rd ed., p. 623) turned up one answered part of Chapter 10 whose *value* was
not actually pinned down by the existing formalization:

* Problem 5(iii): for `f(x) = 17`, Spivak's answer for `f(f'(x))` is `17`.
  `Chapter10Problems.problem5` records `f'(x) = 0` for this `f` but stops
  there, without evaluating `f` at `f'(x)`.  `problem5_iii` states the value.
-/
import SpivakCalculus.Chapter10Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter10

open Chapter09

/-- Problem 5(iii): for the constant function `f(x) = 17` we have `f'(x) = 0`
and hence `f(f'(x)) = f(0) = 17`. -/
theorem problem5_iii {f f' : ℝ → ℝ} (hf : ∀ y, f y = 17)
    (hd : ∀ y, HasDerivAtPoint f y (f' y)) (x : ℝ) :
    f' x = 0 ∧ f (f' x) = 17 := by
  have hconst : f = fun _ => (17:ℝ) := funext hf
  have h0 : HasDerivAtPoint f x 0 := by
    rw [hconst]; exact theorem1 17 x
  exact ⟨(deriv_unique (hd x) h0), hf _⟩

end Chapter10
end Spivak
