/-
# Spivak, *Calculus*, 4th edition, Chapter 17: the changed text

Chapter 17 has no problem set in either edition. The 4th-edition text differs from the
3rd's in five places (see `docs/fourth/chapter17.md`); the only one with new mathematical
content is the parenthetical added to **Theorem 2**:

> … then the path of any body in it will be a conic section having the sun at one focus
> **(more precisely, either an ellipse, parabola, or one branch of an hyperbola)**.

That is what this file proves, for the conic `r(1 + ε cos θ) = Λ` produced by
`Chapter17.theorem2`:

* `theorem2_conic` — every point of the orbit lies on the Cartesian conic
  `(1 − ε²)x² + y² = Λ² − 2Λεx` (`conicSet`);
* `theorem2_classify` — that conic is an ellipse for `0 ≤ ε < 1`, a parabola for `ε = 1`
  and a hyperbola for `ε > 1` (Appendix 3 of Chapter 4, Problems 5–7 — the extra reference
  the 4th edition adds a page later);
* `theorem2_one_branch` — when `ε > 1` the orbit lies in the open half-plane `εx < Λ`,
  which contains exactly one of the hyperbola's two vertices; so the orbit lies on *one
  branch* of the hyperbola.

The 4th edition's other changes need nothing new: the corrected lower limit `θ(0)` of the
integral (*) is already what `Chapter17.eq5` uses, and `Chapter17.theorem4` is already
stated for a general conic `r(1 + ε cos θ) = Λ`, which is the generalization the 4th
edition makes to Theorem 4.
-/
import SpivakCalculus.Chapter17
import SpivakCalculus.Chapter04ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter17

open Set Spivak.Chapter04 Spivak.Chapter17 Real

/-- The Cartesian form of the orbit `r(1 + ε cos θ) = Λ` (Problem 4-Appendix-3-7). -/
def conicSet (ε Λ : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | (1 - ε ^ 2) * z.1 ^ 2 + z.2 ^ 2 = Λ ^ 2 - 2 * Λ * ε * z.1}

/-- Every point of the orbit `r(1 + ε cos θ) = Λ` lies on the conic `conicSet ε Λ`. -/
theorem theorem2_conic {ε Λ r θ : ℝ} (h : r * (1 + ε * cos θ) = Λ) :
    (r * cos θ, r * sin θ) ∈ conicSet ε Λ :=
  Chapter04.polar_problem7 h

/-- **Theorem 2 (4th ed.), the added parenthetical:** the conic traced by the orbit is an
ellipse (`0 ≤ ε < 1`), a parabola (`ε = 1`), or a hyperbola (`ε > 1`). -/
theorem theorem2_classify {ε Λ : ℝ} (hΛ : Λ ≠ 0) (hε : 0 ≤ ε) :
    (ε < 1 → IsEllipse (conicSet ε Λ)) ∧ (ε = 1 → IsParabola (conicSet ε Λ)) ∧
      (1 < ε → IsHyperbola (conicSet ε Λ)) :=
  Chapter04.polar_problem7_classify hΛ hε

/-- **Theorem 2 (4th ed.), "one branch of an hyperbola":** when `ε > 1` the whole orbit
(`r > 0`) lies in the open half-plane `εx < Λ`; of the hyperbola's two vertices
`(Λ/(1+ε), 0)` and `(Λ/(ε−1), 0)` exactly the first lies in that half-plane, so the orbit
meets only one of the two branches. -/
theorem theorem2_one_branch {ε Λ : ℝ} (hΛ : 0 < Λ) (hε : 1 < ε) :
    (∀ r θ : ℝ, 0 < r → r * (1 + ε * cos θ) = Λ → ε * (r * cos θ) < Λ) ∧
      ((Λ / (1 + ε), (0 : ℝ)) ∈ conicSet ε Λ ∧ ε * (Λ / (1 + ε)) < Λ) ∧
      ((Λ / (ε - 1), (0 : ℝ)) ∈ conicSet ε Λ ∧ Λ < ε * (Λ / (ε - 1))) := by
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have h2 : (0 : ℝ) < ε - 1 := by linarith
  refine ⟨fun r θ hr h => by nlinarith [h], ⟨?_, ?_⟩, ?_, ?_⟩
  · show (1 - ε ^ 2) * (Λ / (1 + ε)) ^ 2 + (0 : ℝ) ^ 2 = Λ ^ 2 - 2 * Λ * ε * (Λ / (1 + ε))
    field_simp; ring
  · rw [mul_div_assoc', div_lt_iff₀ h1]; nlinarith
  · show (1 - ε ^ 2) * (Λ / (ε - 1)) ^ 2 + (0 : ℝ) ^ 2 = Λ ^ 2 - 2 * Λ * ε * (Λ / (ε - 1))
    field_simp; ring
  · rw [mul_div_assoc', lt_div_iff₀ h2]; nlinarith

end Chapter17
end Fourth
end Spivak
