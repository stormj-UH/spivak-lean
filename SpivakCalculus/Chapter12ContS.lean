/-
# Spivak, *Calculus*, Chapter 12 under Spivak's definition of continuity on `[a, b]`

Spivak's "continuous on `[a, b]`" (p. 116) asks only for one-sided limits at the
endpoints, while `Chapter07.ContinuousOnIcc` asks for two-sided continuity there
and so constrains `f` outside `[a, b]`.

Chapter 12 itself (inverse functions) states its results — Theorems 1–5 and
`theorem5'` — for functions continuous at every point of an *interval* `I` that
is only assumed `OrdConnected`, using `ContinuousAtPoint` pointwise; the
appearances of `ContinuousOnIcc` inside `Chapter12.lean`, `Chapter12Problems.lean`
and `Chapter12ProblemsB.lean` are all intermediate `have`s about functions already
known to be continuous everywhere, never hypotheses.  So the only statement of
the chapter whose hypothesis is "continuous on `[a, b]`" is Appendix Problem 9
(the geometric form of the Cauchy Mean Value Theorem), restated here as
`Appendix.problem9_S`.
-/
import SpivakCalculus.Chapter11ContS
import SpivakCalculus.Chapter12AppendixB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter12
namespace Appendix

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Chapter11 Set

/-- Appendix, Problem 9, with Spivak's hypothesis: for a curve `(u, v)` continuous
on `[a, b]` in Spivak's sense and differentiable on `(a, b)`, some tangent vector
`c'(ξ)` is parallel to the chord from `(u(a), v(a))` to `(u(b), v(b))`. -/
theorem problem9_S {u v u' v' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (huc : ContinuousOnIccS u a b) (hvc : ContinuousOnIccS v a b)
    (hud : ∀ x ∈ Ioo a b, HasDerivAtPoint u x (u' x))
    (hvd : ∀ x ∈ Ioo a b, HasDerivAtPoint v x (v' x)) :
    ∃ ξ ∈ Ioo a b, (u b - u a) * v' ξ - (v b - v a) * u' ξ = 0 := by
  obtain ⟨ξ, hξ, h⟩ := Chapter11.theorem8_S hab huc hvc hud hvd
  exact ⟨ξ, hξ, by linarith⟩

end Appendix
end Chapter12
end Spivak
