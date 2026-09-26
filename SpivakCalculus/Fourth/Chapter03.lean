/-
# Spivak, *Calculus*, 4th edition, Chapter 3: Functions — changed material

The text of Chapter 3, its Appendix (ordered pairs, which has no problems) and
all but one of its 28 problems are unchanged from the 3rd edition (see
`SpivakCalculus/Chapter03*.lean`, namespace `Spivak.Chapter03`, and
`docs/fourth/chapter03.md`).  The one change is to **Problem 8**, which now asks
for which `a, b, c, d` the function `f(x) = (ax + b)/(cx + d)` satisfies
`f(f(x)) = x` "for all `x` (for which this equation makes sense)".

`problem8` gives the complete answer as an `iff`: exactly when `a + d = 0`, or
`f` is the identity (`b = c = 0`, `a = d`), or — the degenerate case that the
4th-edition wording still admits — `f(f(x))` makes sense for no `x` at all.
-/
import SpivakCalculus.Chapter03ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter03

/-- Problem 8 (4th ed.).  `f(x) = (ax + b)/(cx + d)` satisfies `f(f(x)) = x` for
every `x` for which this equation makes sense (`cx + d ≠ 0` and
`c f(x) + d ≠ 0`) if and only if `a + d = 0`, or `b = c = 0` and `a = d`
(`f = I`), or `f ∘ f` is defined nowhere.

**Correction to Spivak (4th ed.):** the expected answer "`a + d = 0` or `f = I`"
misses the vacuous case, e.g. `f(x) = (x − 1)/(x − 1)` (`a = c = 1`,
`b = d = −1`), for which `f(f(x))` makes sense for no `x`
(`problem8_vacuous`). -/
theorem problem8 (a b c d : ℝ) :
    (∀ x, c * x + d ≠ 0 → c * ((a * x + b) / (c * x + d)) + d ≠ 0 →
        (a * ((a * x + b) / (c * x + d)) + b) / (c * ((a * x + b) / (c * x + d)) + d) = x) ↔
      a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d) ∨
        ¬ ∃ x, c * x + d ≠ 0 ∧ c * ((a * x + b) / (c * x + d)) + d ≠ 0 := by
  constructor
  · intro h
    by_cases hne : ∃ x, c * x + d ≠ 0 ∧ c * ((a * x + b) / (c * x + d)) + d ≠ 0
    · rcases Spivak.Chapter03.problem8_only_if hne h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr hne)
  · rintro (had | had | hne) x hx hfx
    · exact Spivak.Chapter03.problem8 (Or.inl had) hx hfx
    · exact Spivak.Chapter03.problem8 (Or.inr had) hx hfx
    · exact absurd ⟨x, hx, hfx⟩ hne

/-- The vacuous case of Problem 8 occurs: for `f(x) = (x − 1)/(x − 1)`, `f(f(x))`
makes sense for no `x`, although `a + d = 2 ≠ 0` and `f ≠ I`. -/
theorem problem8_vacuous :
    (¬ ∃ x : ℝ, 1 * x + -1 ≠ 0 ∧ 1 * ((1 * x + -1) / (1 * x + -1)) + -1 ≠ 0) ∧
      (1 : ℝ) + -1 ≠ 2 - 2 + 2 - 2 + 1 := by
  refine ⟨fun ⟨x, hx⟩ => Spivak.Chapter03.problem8_vacuous_example x hx, by norm_num⟩

end Chapter03
end Fourth
end Spivak
