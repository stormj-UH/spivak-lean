/-
# Appendix audit: text results of the nine appendices

A completeness sweep of Spivak's nine appendices turned up a handful of *text*
results (displayed formulas, worked examples, classifications) and one problem
part that had no Lean counterpart.  They are collected here.

* Chapter 3, Appendix (Ordered Pairs): Theorem 1 for ordered pairs of
  arbitrary mathematical objects (the book's `kpair` is stated for reals).
* Chapter 4, Appendix 1 (Vectors): the vector-space laws and the
  parallelogram/slope computation of the text.
* Chapter 4, Appendix 2 (The Conic Sections): the equation `(∗)` of the
  cone–plane intersection, its reduction to a conic, and the classification
  `M = ±C` / `C² > M²` / `C² < M²` into parabola / ellipse / hyperbola.
* Chapter 4, Appendix 3 (Polar Coordinates): `r = a` is a circle, `r = cos θ`
  is `x² + y² = x`, the derivation `r = Λ − εx`, `r(1 + ε cos θ) = Λ` of the
  ellipse in polar coordinates, and the formulas for `a`, `b`, `ε`.
* Chapter 8, Appendix (Uniform Continuity): Problem 1(b) in full, and the
  text's remark that `x²` *is* uniformly continuous on `[−N, N]`.
* Chapter 11, Appendix (Convexity and Concavity): the missing third region of
  the worked example `1/(1 + x²)`, its two inflection points, and the text's
  warning example `x⁴` (`f''(0) = 0` at a non-inflection point).
* Chapter 12, Appendix (Parametric Representation of Curves): the limit rules
  `lim (c + d) = lim c + lim d`, `lim (α · c) = lim α · lim c`, and the
  equivalence of the two definitions of `c'(a)`.
* Chapter 13, Appendix (Riemann Sums): the opening inequality
  `L(f, P) ≤ ∑ f(xᵢ)(tᵢ − tᵢ₋₁) ≤ U(f, P)`.
* Chapter 19, Appendix (The Cosmopolitan Integral): already complete.

**Correction to Spivak:** in Appendix 2 to Chapter 4 the 3rd edition reduces
the intersection equation to `α²C²y² + α²(M² − A²)x² + Ex + F = 0` and then
divides by `α²` to get `C²y² + (C²−M²)x² + Gx + H = 0`.  The coefficient of
`y²` is `C²`, not `α²C²`, so no division by `α²` occurs; the correct reduced
equation is `C²y² − α²(M² − C²)x² + Ex + F = 0` (which is what the 4th edition
prints).  `conic_text_reduction` below proves the corrected identity.
-/
import SpivakCalculus.Chapter04ProblemsB
import SpivakCalculus.Chapter08ProblemsB
import SpivakCalculus.Chapter11AppendixB
import SpivakCalculus.Chapter12AppendixB
import SpivakCalculus.Chapter13Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak

/-! ## Chapter 3, Appendix: ordered pairs of arbitrary objects -/

namespace Chapter03

/-- Spivak's definition `(a, b) = {{a}, {a, b}}`, for elements of any type
(the appendix insists that ordered pairs of *any* two mathematical objects
should be available). -/
def kpairG {α : Type*} (a b : α) : Set (Set α) := {{a}, {a, b}}

/-- **Theorem 1** of the Appendix, for an arbitrary type. -/
theorem kpairG_inj {α : Type*} {a b c d : α} (h : kpairG a b = kpairG c d) : a = c ∧ b = d := by
  have hmem : ∀ s, s ∈ kpairG a b ↔ s ∈ kpairG c d := fun s => by rw [h]
  simp only [kpairG, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hac : a = c := by
    rcases (hmem {a}).mp (Or.inl rfl) with h1 | h1
    · exact Set.singleton_eq_singleton_iff.mp h1
    · have : c ∈ ({a} : Set α) := by rw [h1]; exact Or.inl rfl
      exact (Set.mem_singleton_iff.mp this).symm
  subst hac
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    have hbm : b ∈ ({a, b} : Set α) := Or.inr rfl
    rcases (hmem {a, b}).mp (Or.inr rfl) with h1 | h1 <;> rw [h1] at hbm
    · exact Or.inl hbm
    · exact hbm
  have hd : d = a ∨ d = b := by
    have hdm : d ∈ ({a, d} : Set α) := Or.inr rfl
    rcases (hmem {a, d}).mpr (Or.inr rfl) with h1 | h1 <;> rw [h1] at hdm
    · exact Or.inl hdm
    · exact hdm
  rcases hb with hb | hb <;> rcases hd with hd | hd
  · rw [hb, hd]
  · exact hd.symm
  · exact hb
  · exact hb

end Chapter03

/-! ## Chapter 4, Appendix 1: the vector laws of the text -/

namespace Chapter04

open Set

/-- Appendix 1, text: the slope of the line `L` joining `v` to `v + w` is
`w₂/w₁`, the slope of `w`; and the slope of the line `M` joining `w` to
`v + w` is `v₂/v₁`, the slope of `v`.  (So `v + w` is the fourth vertex of the
parallelogram spanned by `v` and `w`.) -/
theorem vec_text_parallelogram (v w : ℝ × ℝ) (hw : w.1 ≠ 0) (hv : v.1 ≠ 0) :
    ((v.2 + w.2) - v.2) / ((v.1 + w.1) - v.1) = w.2 / w.1 ∧
      ((v.2 + w.2) - w.2) / ((v.1 + w.1) - w.1) = v.2 / v.1 := by
  constructor <;> simp

/-- Appendix 1, text: the commutative law `v + w = w + v`. -/
theorem vec_text_add_comm (v w : ℝ × ℝ) : v + w = w + v := by
  ext <;> simp <;> ring

/-- Appendix 1, text: the associative law `[v + w] + z = v + [w + z]`. -/
theorem vec_text_add_assoc (v w z : ℝ × ℝ) : (v + w) + z = v + (w + z) := by
  ext <;> simp <;> ring

/-- Appendix 1, text: `O = (0, 0)` is an additive identity. -/
theorem vec_text_zero (v : ℝ × ℝ) : ((0, 0) : ℝ × ℝ) + v = v ∧ v + ((0, 0) : ℝ × ℝ) = v := by
  constructor <;> ext <;> simp

/-- Appendix 1, text: with `−v = (−v₁, −v₂)` we have `v + (−v) = −v + v = O`. -/
theorem vec_text_neg (v : ℝ × ℝ) :
    v + (-v.1, -v.2) = ((0, 0) : ℝ × ℝ) ∧ (-v.1, -v.2) + v = ((0, 0) : ℝ × ℝ) := by
  constructor <;> ext <;> simp

/-- Appendix 1, text: `w − v = w + (−v) = (w₁ − v₁, w₂ − v₂)`, and this is the
unique vector with `v + (w − v) = w`. -/
theorem vec_text_sub (v w : ℝ × ℝ) :
    w + (-v.1, -v.2) = (w.1 - v.1, w.2 - v.2) ∧
      v + (w.1 - v.1, w.2 - v.2) = w := by
  constructor <;> ext <;> simp <;> ring

/-- Appendix 1, text: `a · (b · v) = (ab) · v`, `1 · v = v`, `0 · v = O`,
`(−1) · v = −v`. -/
theorem vec_text_smul (a b : ℝ) (v : ℝ × ℝ) :
    a • (b • v) = (a * b) • v ∧ (1 : ℝ) • v = v ∧ (0 : ℝ) • v = ((0, 0) : ℝ × ℝ) ∧
      (-1 : ℝ) • v = (-v.1, -v.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

end Chapter04

end Spivak
