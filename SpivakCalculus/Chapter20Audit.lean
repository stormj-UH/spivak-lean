/-
# Spivak, *Calculus*, Chapter 20: audit additions

Statements re-checked against the printed book (3rd edition, pp. 427–434):

* **Problem 19(c)** prints the general estimate as `|b_jᵏ| ≤ 2N^{k+1}`. This is a misprint:
  it contradicts the case `k = 2` printed just above (`|b_j²| ≤ 4N³`) and part (d)
  (`M·2ᵏNᵏ⁺¹`), and it is false (`problem19_c_printed_false`: for `f'' = f' + f`, `N = 1`,
  one gets `b₁² = 3 > 2`). `Chapter20Problems.problem19_c` proves the intended bound
  `|b_jᵏ| ≤ 2ᵏNᵏ⁺¹`.
-/
import SpivakCalculus.Chapter20Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter20

/-- **Problem 19 (c)**, the bound as printed (`|b_jᵏ| ≤ 2Nᵏ⁺¹`) is false: for `n = 2`,
`a₀ = a₁ = 1` (so `N = 1`), the coefficient of `f'` in `f⁽⁴⁾` is `3 > 2`. -/
theorem problem19_c_printed_false :
    ¬ ∀ (n : ℕ) (a : ℕ → ℝ) (N : ℝ), 0 < n → 1 ≤ N → (∀ j < n, |a j| ≤ N) →
      ∀ k, ∀ j < n, |odeB n a k j| ≤ 2 * N ^ (k + 1) := by
  intro h
  have := h 2 (fun _ => 1) 1 (by norm_num) le_rfl (fun j _ => by norm_num) 2 1 (by norm_num)
  norm_num [odeB] at this

end Chapter20
end Spivak
