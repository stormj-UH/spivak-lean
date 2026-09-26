/-
# Spivak, *Calculus*, 4th edition, Chapter 6: what is new

The 4th edition's Chapter 6 (pp. 115–121) differs from the 3rd edition's
(pp. 113–119) in the following mathematical points; everything else is covered by
`SpivakCalculus/Chapter06*.lean` (see `docs/fourth/chapter06.md`).

* **Theorem 3** (p. 119) is restated ("`f(x) > 0` for all `x` in some interval
  containing `a`; more precisely …") and given a new proof, with `ε = ½ f(a)`
  (Figure 5), which actually shows `f(x) > ½ f(a)`; in the negative case
  `ε = −½ f(a)` gives `f(x) < ½ f(a)`.  We formalize this sharper conclusion
  (`theorem3`, `theorem3_neg`), and the "interval containing `a`" phrasing
  (`theorem3_interval`).
* **Problem 15** is new: continuity at `a` gives, for every `ε > 0`, a `δ > 0`
  with `|f(x) − f(y)| < ε` whenever `|x − a| < δ` and `|y − a| < δ`
  (`problem15`).  (3rd-edition Problems 15 and 16 become 16 and 17.)
-/
import SpivakCalculus.Chapter06

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter06

open Spivak.Chapter06 Set

/-! ## Theorem 3 (p. 119), with the 4th edition's proof -/

/-- **Theorem 3 (4th ed.).** If `f` is continuous at `a` and `f(a) > 0`, then there is
`δ > 0` with `f(x) > ½ f(a)` (in particular `f(x) > 0`) for all `|x − a| < δ`.  This is
exactly what the new proof with `ε = ½ f(a)` (Figure 5) shows. -/
theorem theorem3 {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hpos : 0 < f a) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f a / 2 < f x ∧ 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := hc (f a / 2) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := abs_lt.mp (h x hx)
  constructor <;> linarith [this.1]

/-- **Theorem 3 (4th ed.), negative case:** with `ε = −½ f(a)`, `f(x) < ½ f(a) < 0`
near `a`. -/
theorem theorem3_neg {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hneg : f a < 0) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f x < f a / 2 ∧ f x < 0 := by
  obtain ⟨δ, hδ, h⟩ := hc (-(f a / 2)) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := abs_lt.mp (h x hx)
  constructor <;> linarith [this.2]

/-- **Theorem 3 (4th ed.), first formulation:** `f(x) > 0` for all `x` in some open
interval containing `a`. -/
theorem theorem3_interval {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hpos : 0 < f a) :
    ∃ c d, c < a ∧ a < d ∧ ∀ x ∈ Ioo c d, 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := theorem3 hc hpos
  refine ⟨a - δ, a + δ, by linarith, by linarith, fun x hx => (h x ?_).2⟩
  rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]

/-! ## Problem 15 (new) -/

/-- **Problem 15.** If `f` is continuous at `a`, then for every `ε > 0` there is a
`δ > 0` such that `|f(x) − f(y)| < ε` whenever `|x − a| < δ` and `|y − a| < δ`. -/
theorem problem15 {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) :
    ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - a| < δ → |y - a| < δ → |f x - f y| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hc (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  have h1 := abs_lt.mp (h x hx)
  have h2 := abs_lt.mp (h y hy)
  rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Chapter06
end Fourth
end Spivak
