/-
# Spivak, *Calculus*, Chapter 21 under Spivak's definition of continuity on `[a, b]`

Spivak's "continuous on `[a, b]`" (p. 116) asks only for one-sided limits at the
endpoints; `Chapter07.ContinuousOnIcc` asks for two-sided continuity there and so
constrains the function outside `[a, b]`.

The only Chapter 21 statements with that hypothesis are Problem 8(b), (c) and the
auxiliary countability lemma behind them.  Restated here with
`Chapter06.ContinuousOnIccS`: `const_of_countable_S`, `problem8_b_S`,
`problem8_b_min_S`, `problem8_c_S`.  The hypotheses about local maximum and
minimum points are relative to `[a, b]`, so they depend only on the values of `f`
there and transfer unchanged.
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter21Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter21

open Set Chapter05 Chapter06 Chapter09 Chapter11

/-- A function continuous on `[a, b]` in Spivak's sense taking only countably many
values there is constant. -/
theorem const_of_countable_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOnIccS f a b) (hcount : (f '' Icc a b).Countable) :
    ∀ x ∈ Icc a b, f x = f a := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hc
  have himg : g '' Icc a b = f '' Icc a b := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hgf z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hgf z hz⟩
  have h := const_of_countable hg (by rw [himg]; exact hcount)
  intro x hx
  rw [← hgf x hx, ← hgf a ⟨le_rfl, hab⟩]
  exact h x hx

/-- Problem 8(b) with Spivak's hypothesis: continuous on `[a, b]` with every point
a local maximum point implies constant. -/
theorem problem8_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIccS f a b)
    (h : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  const_of_countable_S hab hc ((localMax_values f (Icc a b)).mono
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h x hx, rfl⟩))

/-- Problem 8(b) with Spivak's hypothesis, the local-minimum version. -/
theorem problem8_b_min_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIccS f a b)
    (h : ∀ x ∈ Icc a b, IsLocalMinPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  const_of_countable_S hab hc ((localMin_values f (Icc a b)).mono
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h x hx, rfl⟩))

/-- Problem 8(c) with Spivak's hypothesis: every point a local maximum or minimum
point implies constant. -/
theorem problem8_c_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIccS f a b)
    (h : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x ∨ IsLocalMinPoint f (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a := by
  refine const_of_countable_S hab hc (((localMax_values f (Icc a b)).union
    (localMin_values f (Icc a b))).mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  rcases h x hx with h | h
  · exact Or.inl ⟨x, h, rfl⟩
  · exact Or.inr ⟨x, h, rfl⟩

end Chapter21
end Spivak
