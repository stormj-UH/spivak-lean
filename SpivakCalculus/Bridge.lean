/-
# Bridge to Mathlib's calculus

Spivak's `ε`–`δ` definitions of continuity and derivative (Chapters 6 and 9)
agree with Mathlib's filter-based `ContinuousAt` and `HasDerivAt`.  The
equivalence lets later chapters differentiate concrete functions — polynomials,
`√x`, and the `sin` and `cos` that Spivak himself uses as examples before
defining them in Chapter 15 — with Mathlib's derivative calculus, while every
theorem is still *stated and proved* in Spivak's terms.
-/
import SpivakCalculus.Chapter09

namespace Spivak
namespace Bridge

open Chapter05 Chapter06 Chapter09 Filter Topology

theorem hasDerivAtPoint_iff {f : ℝ → ℝ} {a d : ℝ} :
    HasDerivAtPoint f a d ↔ HasDerivAt f d a := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun {t} ht htδ => ?_⟩
    rw [Real.dist_eq, sub_zero] at htδ
    have ht0 : t ≠ 0 := ht
    have := hd t (by rw [sub_zero]; exact abs_pos.mpr ht0) (by rwa [sub_zero])
    rw [Real.dist_eq, smul_eq_mul, ← div_eq_inv_mul]
    exact this
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
    rw [sub_zero] at ht0 htδ
    have := hd (x := t) (abs_pos.mp ht0) (by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, smul_eq_mul, ← div_eq_inv_mul] at this
    exact this

theorem continuousAtPoint_iff {f : ℝ → ℝ} {a : ℝ} :
    ContinuousAtPoint f a ↔ ContinuousAt f a := by
  rw [Metric.continuousAt_iff]
  simp only [Real.dist_eq]
  rfl

theorem of_hasDerivAt {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) : HasDerivAtPoint f a d :=
  hasDerivAtPoint_iff.mpr h

theorem to_hasDerivAt {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAtPoint f a d) : HasDerivAt f d a :=
  hasDerivAtPoint_iff.mp h

theorem of_continuousAt {f : ℝ → ℝ} {a : ℝ} (h : ContinuousAt f a) : ContinuousAtPoint f a :=
  continuousAtPoint_iff.mpr h

theorem to_continuousAt {f : ℝ → ℝ} {a : ℝ} (h : ContinuousAtPoint f a) : ContinuousAt f a :=
  continuousAtPoint_iff.mp h

/-- The derivatives of `sin` and `cos`, which Spivak uses as examples from
Chapter 9 on. -/
theorem hasDeriv_sin (a : ℝ) : HasDerivAtPoint Real.sin a (Real.cos a) :=
  of_hasDerivAt (Real.hasDerivAt_sin a)

theorem hasDeriv_cos (a : ℝ) : HasDerivAtPoint Real.cos a (-Real.sin a) :=
  of_hasDerivAt (Real.hasDerivAt_cos a)

end Bridge
end Spivak
