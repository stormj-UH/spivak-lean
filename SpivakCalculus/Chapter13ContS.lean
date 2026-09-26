/-
# Spivak, *Calculus*, Chapter 13 under Spivak's definition of continuity on `[a, b]`

Spivak defines (p. 116) "`f` is continuous on `[a, b]`" as continuity at every
`x ∈ (a, b)` together with `lim_{x→a⁺} f = f(a)` and `lim_{x→b⁻} f = f(b)`.  The
formalization's `Chapter07.ContinuousOnIcc` demands *two-sided* continuity at the
endpoints, which constrains `f` outside `[a, b]` and is strictly stronger, so every
Chapter 13 statement with that hypothesis is weaker than the book's.

This file restates the Chapter 13 results whose hypothesis is "continuous on
`[a, b]`" with `Chapter06.ContinuousOnIccS`.  Each transfer is mechanical: by
Problem 6-13(a) (`Chapter06.continuousOnIcc_of_S`) such an `f` agrees on `[a, b]`
with an everywhere-continuous `g`, and integrability, the integral, `infOn`,
`supOn`, lower and upper sums over partitions of `[a, b]` and Riemann sums with
tags in `[a, b]` all depend only on the values on `[a, b]`
(`integral_congr_Icc`, `infOn_congr_Icc`, `supOn_congr_Icc`).

Restated here:

* `bddOn_of_cont_S`, **Theorem 3** (`theorem3_S`: continuity on `[a, b]` in
  Spivak's sense implies integrability);
* `between_extremes_S`, `integral_eq_zero_of_cont_S`, `ftc_interior_S`;
* Problems 11(c), 23(b), 23(c), 23(d), 24, 32(a), 32(b), 39(c);
* Appendix Theorem 1 (`riemann_sums_S`) and Appendix Problems 1, 2, 3, 4.

Theorems 1, 2, 4, 5, 6, 7 and 8 of Chapter 13 have no continuity hypothesis, so
there is nothing to restate for them.

**A note on the two quantified statements.** In Problems 32(a) and 32(b) the
hypothesis quantifies over *all continuous `g`*.  Quantifying over the larger
class `ContinuousOnIccS` would make the hypothesis stronger and the theorem
weaker, so the versions below keep the quantifier over `Chapter07.ContinuousOnIcc`
(a subclass of Spivak's) while weakening the hypothesis on `f`; they are therefore
strictly stronger than both Spivak's statement and the existing `problem32_a`,
`problem32_b`.
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter11ContS
import SpivakCalculus.Chapter13ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set

/-! ## Transfer tools -/

/-- `infOn` and `supOn` over `[x, y]` only see the values of the function there. -/
theorem infOn_congr_Icc {f g : ℝ → ℝ} {x y : ℝ} (h : ∀ z ∈ Icc x y, f z = g z) :
    infOn f x y = infOn g x y ∧ supOn f x y = supOn g x y := by
  have himg : f '' Icc x y = g '' Icc x y := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (h z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, h z hz⟩
  exact ⟨by unfold infOn; rw [himg], by unfold supOn; rw [himg]⟩

/-! ## Boundedness and Theorem 3 -/

/-- A function continuous on `[a, b]` in Spivak's sense is bounded there. -/
theorem bddOn_of_cont_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : Chapter06.ContinuousOnIccS f a b) : BddOn f a b := by
  obtain ⟨M, hM⟩ := Chapter07.theorem2_S hab hc
  obtain ⟨N, hN⟩ := Chapter07.theorem6_S hab hc
  refine ⟨max M (-N), fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hN x hx, le_max_right M (-N)]
  · linarith [hM x hx, le_max_left M (-N)]

/-- **Theorem 3** (p. 292) with Spivak's hypothesis: a function continuous on
`[a, b]` in Spivak's sense is integrable on `[a, b]`. -/
theorem theorem3_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) : Integrable f a b := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  exact integrable_congr_Icc hab.le hgf (theorem3 hab hg)

/-! ## Consequences of the Intermediate Value Theorem -/

/-- A function continuous on `[a, b]` in Spivak's sense takes every value between
its minimum and its maximum. -/
theorem between_extremes_S {f : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hc : Chapter06.ContinuousOnIccS f a b) (hlo : ∃ y ∈ Icc a b, f y ≤ μ)
    (hhi : ∃ y ∈ Icc a b, μ ≤ f y) : ∃ ξ ∈ Icc a b, f ξ = μ := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hc
  obtain ⟨y₁, hy₁, h₁⟩ := hlo
  obtain ⟨y₂, hy₂, h₂⟩ := hhi
  obtain ⟨ξ, hξ, h⟩ := between_extremes (μ := μ) hab hg ⟨y₁, hy₁, by rw [hgf y₁ hy₁]; exact h₁⟩
    ⟨y₂, hy₂, by rw [hgf y₂ hy₂]; exact h₂⟩
  exact ⟨ξ, hξ, by rw [← hgf ξ hξ]; exact h⟩

/-- A nonnegative function continuous on `[a, b]` in Spivak's sense with zero
integral vanishes on `[a, b]`. -/
theorem integral_eq_zero_of_cont_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hI : integral f a b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have := integral_eq_zero_of_cont hab hg (fun x hx => by rw [hgf x hx]; exact h0 x hx)
    (by rw [(integral_congr_Icc hab.le hgf).2]; exact hI)
  intro x hx
  rw [← hgf x hx]; exact this x hx

/-- The Second Fundamental Theorem with `g' = f` only on `(a, b)` and `g`
continuous on `[a, b]` in Spivak's sense. -/
theorem ftc_interior_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hg : Chapter06.ContinuousOnIccS g a b)
    (hd : ∀ x ∈ Ioo a b, Chapter09.HasDerivAtPoint g x (f x)) : integral f a b = g b - g a := by
  obtain ⟨G, hG, hGg, hGd⟩ := Chapter11.extend_S hab.le hg hd
  have := ftc_interior hab hf hG hGd
  rwa [hGg a ⟨le_rfl, hab.le⟩, hGg b ⟨hab.le, le_rfl⟩] at this

/-! ## Problems -/

/-- Problem 11(c) with Spivak's hypothesis: a function continuous on `[a, b]` all
of whose lower sums are equal is constant, and conversely. -/
theorem problem11_c_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) :
    (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) ↔
      ∃ c, ∀ x ∈ Icc a b, f x = c := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have hsum : ∀ P, IsPartition P a b → lowerSum f P = lowerSum g P :=
    fun P hP => (sums_congr (fun x hx => (hgf x hx).symm) hP).1
  rw [show (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) ↔
      (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum g P = lowerSum g Q) from
    ⟨fun h P Q hP hQ => by rw [← hsum P hP, ← hsum Q hQ]; exact h P Q hP hQ,
     fun h P Q hP hQ => by rw [hsum P hP, hsum Q hQ]; exact h P Q hP hQ⟩]
  rw [problem11_c hab hg]
  exact ⟨fun ⟨c, hcx⟩ => ⟨c, fun x hx => by rw [← hgf x hx]; exact hcx x hx⟩,
    fun ⟨c, hcx⟩ => ⟨c, fun x hx => by rw [hgf x hx]; exact hcx x hx⟩⟩

/-- Problem 23(b) with Spivak's hypothesis: `∫ₐᵇ f = (b − a) f(ξ)` for some
`ξ ∈ [a, b]`. -/
theorem problem23_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) :
    ∃ ξ ∈ Icc a b, integral f a b = (b - a) * f ξ := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  obtain ⟨ξ, hξ, h⟩ := problem23_b hab hg
  exact ⟨ξ, hξ, by rw [← (integral_congr_Icc hab.le hgf).2, ← hgf ξ hξ]; exact h⟩

/-- Problem 23(c) with Spivak's hypothesis: the mean value theorem for integrals,
`g ≥ 0`. -/
theorem problem23_c_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) (hg : Integrable g a b)
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ ξ ∈ Icc a b, integral (fun x => f x * g x) a b = f ξ * integral g a b := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  obtain ⟨ξ, hξ, h⟩ := problem23_c hab hF hg hg0
  refine ⟨ξ, hξ, ?_⟩
  rw [← (integral_congr_Icc (f := fun x => F x * g x) (g := fun x => f x * g x) hab.le
    (fun x hx => by rw [hFf x hx])).2, ← hFf ξ hξ]
  exact h

/-- Problem 23(d) with Spivak's hypothesis: the same for `g ≤ 0`. -/
theorem problem23_d_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) (hg : Integrable g a b)
    (hg0 : ∀ x ∈ Icc a b, g x ≤ 0) :
    ∃ ξ ∈ Icc a b, integral (fun x => f x * g x) a b = f ξ * integral g a b := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  obtain ⟨ξ, hξ, h⟩ := problem23_d hab hF hg hg0
  refine ⟨ξ, hξ, ?_⟩
  rw [← (integral_congr_Icc (f := fun x => F x * g x) (g := fun x => f x * g x) hab.le
    (fun x hx => by rw [hFf x hx])).2, ← hFf ξ hξ]
  exact h

/-- Problem 32(a) with Spivak's hypothesis on `f` (and, for extra strength, the
hypothesis quantified over the smaller class of everywhere-continuous test
functions): if `∫ₐᵇ fg = 0` for every such `g`, then `f = 0` on `[a, b]`. -/
theorem problem32_a_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b)
    (h : ∀ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b → integral (fun x => f x * g x) a b = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have hFh : ∀ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b →
      integral (fun x => F x * g x) a b = 0 := by
    intro g hgc
    rw [(integral_congr_Icc (f := fun x => F x * g x) (g := fun x => f x * g x) hab.le
      (fun x hx => by rw [hFf x hx])).2]
    exact h g hgc
  have := problem32_a hab hF hFh
  intro x hx
  rw [← hFf x hx]; exact this x hx

/-- Problem 32(b) with Spivak's hypothesis on `f`: if `∫ₐᵇ fg = 0` for every
continuous `g` vanishing at `a` and `b`, then `f = 0` on `[a, b]`. -/
theorem problem32_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b)
    (h : ∀ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b → g a = 0 → g b = 0 →
      integral (fun x => f x * g x) a b = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have hFh : ∀ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b → g a = 0 → g b = 0 →
      integral (fun x => F x * g x) a b = 0 := by
    intro g hgc ha hb
    rw [(integral_congr_Icc (f := fun x => F x * g x) (g := fun x => f x * g x) hab.le
      (fun x hx => by rw [hFf x hx])).2]
    exact h g hgc ha hb
  have := problem32_b hab hF hFh
  intro x hx
  rw [← hFf x hx]; exact this x hx

/-- Problem 39(c), continuous case, with Spivak's hypothesis.  (The same
**Correction to Spivak** applies as for `problem39_c_cont`: the alternative
`g = 0` on `[a, b]` cannot be dropped.) -/
theorem problem39_c_cont_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : Chapter06.ContinuousOnIccS f a b) (hgc : Chapter06.ContinuousOnIccS g a b)
    (heq : integral (fun x => f x * g x) a b ^ 2 =
      integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b) :
    (∃ l : ℝ, ∀ x ∈ Icc a b, f x = l * g x) ∨ ∀ x ∈ Icc a b, g x = 0 := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hfc
  obtain ⟨G, hG, hGg⟩ := Chapter06.continuousOnIcc_of_S hab.le hgc
  have e1 : integral (fun x => F x * G x) a b = integral (fun x => f x * g x) a b :=
    (integral_congr_Icc hab.le (fun x hx => by rw [hFf x hx, hGg x hx])).2
  have e2 : integral (fun x => F x * F x) a b = integral (fun x => f x * f x) a b :=
    (integral_congr_Icc hab.le (fun x hx => by rw [hFf x hx])).2
  have e3 : integral (fun x => G x * G x) a b = integral (fun x => g x * g x) a b :=
    (integral_congr_Icc hab.le (fun x hx => by rw [hGg x hx])).2
  rcases problem39_c_cont hab hF hG (by rw [e1, e2, e3]; exact heq) with ⟨l, hl⟩ | h0
  · exact Or.inl ⟨l, fun x hx => by rw [← hFf x hx, ← hGg x hx]; exact hl x hx⟩
  · exact Or.inr (fun x hx => by rw [← hGg x hx]; exact h0 x hx)

/-! ## The Appendix: Riemann sums -/

/-- **Theorem 1 of the Appendix** with Spivak's hypothesis: Riemann sums over
partitions of small enough mesh are within `ε` of `∫ₐᵇ f`, however the tags are
chosen. -/
theorem riemann_sums_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter06.ContinuousOnIccS f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) →
        |chainSum (fun x y => f (τ x y) * (y - x)) (pts P) - integral f a b| < ε := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := riemann_sums hab hg ε hε
  refine ⟨δ, hδ, fun P hP hmesh τ hτ => ?_⟩
  have hrw : chainSum (fun x y => f (τ x y) * (y - x)) (pts P) =
      chainSum (fun x y => g (τ x y) * (y - x)) (pts P) := by
    refine chainSum_congr_on (a := a) (b := b) (fun x y hx hxy hy => ?_) _ (pts_pairwise P)
      (pts_sub hP)
    have hmem := hτ x y hxy.le
    rw [hgf (τ x y) ⟨hx.trans hmem.1, hmem.2.trans hy⟩]
  rw [hrw, ← (integral_congr_Icc hab.le hgf).2]
  exact h P hP hmesh τ hτ

/-- Appendix, Problem 1, with Spivak's hypotheses. -/
theorem appendix_problem1_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : Chapter06.ContinuousOnIccS f a b) (hgc : Chapter06.ContinuousOnIccS g a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ σ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) → (∀ x y, x ≤ y → σ x y ∈ Icc x y) →
        |chainSum (fun x y => f (τ x y) * g (σ x y) * (y - x)) (pts P) -
          integral (fun x => f x * g x) a b| < ε := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hfc
  obtain ⟨G, hG, hGg⟩ := Chapter06.continuousOnIcc_of_S hab.le hgc
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := appendix_problem1 hab hF hG ε hε
  refine ⟨δ, hδ, fun P hP hmesh τ σ hτ hσ => ?_⟩
  have hrw : chainSum (fun x y => f (τ x y) * g (σ x y) * (y - x)) (pts P) =
      chainSum (fun x y => F (τ x y) * G (σ x y) * (y - x)) (pts P) := by
    refine chainSum_congr_on (a := a) (b := b) (fun x y hx hxy hy => ?_) _ (pts_pairwise P)
      (pts_sub hP)
    have h1 := hτ x y hxy.le
    have h2 := hσ x y hxy.le
    rw [hFf (τ x y) ⟨hx.trans h1.1, h1.2.trans hy⟩, hGg (σ x y) ⟨hx.trans h2.1, h2.2.trans hy⟩]
  rw [hrw, ← (integral_congr_Icc (f := fun x => F x * G x) (g := fun x => f x * g x) hab.le
    (fun x hx => by rw [hFf x hx, hGg x hx])).2]
  exact h P hP hmesh τ σ hτ hσ

/-- Appendix, Problem 2, with Spivak's hypotheses. -/
theorem appendix_problem2_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : Chapter06.ContinuousOnIccS f a b) (hgc : Chapter06.ContinuousOnIccS g a b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ σ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) → (∀ x y, x ≤ y → σ x y ∈ Icc x y) →
        |chainSum (fun x y => Real.sqrt (f (τ x y) + g (σ x y)) * (y - x)) (pts P) -
          integral (fun x => Real.sqrt (f x + g x)) a b| < ε := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S hab.le hfc
  obtain ⟨G, hG, hGg⟩ := Chapter06.continuousOnIcc_of_S hab.le hgc
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := appendix_problem2 hab hF hG
    (fun x hx => by rw [hFf x hx]; exact hf0 x hx)
    (fun x hx => by rw [hGg x hx]; exact hg0 x hx) ε hε
  refine ⟨δ, hδ, fun P hP hmesh τ σ hτ hσ => ?_⟩
  have hrw : chainSum (fun x y => Real.sqrt (f (τ x y) + g (σ x y)) * (y - x)) (pts P) =
      chainSum (fun x y => Real.sqrt (F (τ x y) + G (σ x y)) * (y - x)) (pts P) := by
    refine chainSum_congr_on (a := a) (b := b) (fun x y hx hxy hy => ?_) _ (pts_pairwise P)
      (pts_sub hP)
    have h1 := hτ x y hxy.le
    have h2 := hσ x y hxy.le
    rw [hFf (τ x y) ⟨hx.trans h1.1, h1.2.trans hy⟩, hGg (σ x y) ⟨hx.trans h2.1, h2.2.trans hy⟩]
  rw [hrw, ← (integral_congr_Icc (f := fun x => Real.sqrt (F x + G x))
    (g := fun x => Real.sqrt (f x + g x)) hab.le (fun x hx => by rw [hFf x hx, hGg x hx])).2]
  exact h P hP hmesh τ σ hτ hσ

/-- Appendix, Problem 3, with Spivak's hypothesis on `u'` and `v'`. -/
theorem appendix_problem3_S {u v u' v' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint u x (u' x))
    (hv : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint v x (v' x))
    (hu' : Chapter06.ContinuousOnIccS u' a b) (hv' : Chapter06.ContinuousOnIccS v' a b) :
    IsLUB {s | ∃ P, IsPartition P a b ∧ s = curveLen u v P}
      (integral (fun t => Real.sqrt (u' t ^ 2 + v' t ^ 2)) a b) := by
  obtain ⟨U, hU, hUu⟩ := Chapter06.continuousOnIcc_of_S hab.le hu'
  obtain ⟨V, hV, hVv⟩ := Chapter06.continuousOnIcc_of_S hab.le hv'
  have h := appendix_problem3 hab (fun x hx => by rw [hUu x hx]; exact hu x hx)
    (fun x hx => by rw [hVv x hx]; exact hv x hx) hU hV
  rwa [(integral_congr_Icc (f := fun t => Real.sqrt (U t ^ 2 + V t ^ 2))
    (g := fun t => Real.sqrt (u' t ^ 2 + v' t ^ 2)) hab.le
    (fun x hx => by rw [hUu x hx, hVv x hx])).2] at h

/-- Appendix, Problem 4, with Spivak's hypothesis on `f'`. -/
theorem appendix_problem4_S {f f' : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁)
    (hd : ∀ θ ∈ Icc θ₀ θ₁, Chapter09.HasDerivAtPoint f θ (f' θ))
    (hc : Chapter06.ContinuousOnIccS f' θ₀ θ₁) :
    IsLUB {s | ∃ P, IsPartition P θ₀ θ₁ ∧
        s = curveLen (fun θ => f θ * Real.cos θ) (fun θ => f θ * Real.sin θ) P}
      (integral (fun θ => Real.sqrt (f θ ^ 2 + f' θ ^ 2)) θ₀ θ₁) := by
  obtain ⟨D, hD, hDf⟩ := Chapter06.continuousOnIcc_of_S hθ.le hc
  have h := appendix_problem4 hθ (fun x hx => by rw [hDf x hx]; exact hd x hx) hD
  rwa [(integral_congr_Icc (f := fun θ => Real.sqrt (f θ ^ 2 + D θ ^ 2))
    (g := fun θ => Real.sqrt (f θ ^ 2 + f' θ ^ 2)) hθ.le
    (fun x hx => by rw [hDf x hx])).2] at h

/-- Problem 24 (area in polar coordinates) with Spivak's hypothesis. -/
theorem problem24_S {f : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁)
    (hc : Chapter06.ContinuousOnIccS f θ₀ θ₁) (h0 : ∀ θ ∈ Icc θ₀ θ₁, 0 ≤ f θ) :
    (∀ P, IsPartition P θ₀ θ₁ →
      chainSum (fun x y => infOn f x y ^ 2 * (y - x) / 2) (pts P) =
        lowerSum (fun θ => f θ ^ 2 / 2) P ∧
      chainSum (fun x y => supOn f x y ^ 2 * (y - x) / 2) (pts P) =
        upperSum (fun θ => f θ ^ 2 / 2) P) ∧
    ∀ A : ℝ, (∀ P, IsPartition P θ₀ θ₁ →
        chainSum (fun x y => infOn f x y ^ 2 * (y - x) / 2) (pts P) ≤ A ∧
        A ≤ chainSum (fun x y => supOn f x y ^ 2 * (y - x) / 2) (pts P)) →
      A = 1 / 2 * integral (fun θ => f θ ^ 2) θ₀ θ₁ := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hθ.le hc
  have hgen : ∀ P, IsPartition P θ₀ θ₁ →
      chainSum (fun x y => infOn f x y ^ 2 * (y - x) / 2) (pts P) =
        chainSum (fun x y => infOn g x y ^ 2 * (y - x) / 2) (pts P) ∧
      chainSum (fun x y => supOn f x y ^ 2 * (y - x) / 2) (pts P) =
        chainSum (fun x y => supOn g x y ^ 2 * (y - x) / 2) (pts P) := by
    intro P hP
    have key : ∀ x y, θ₀ ≤ x → x < y → y ≤ θ₁ →
        infOn f x y = infOn g x y ∧ supOn f x y = supOn g x y := by
      intro x y hx hxy hy
      exact infOn_congr_Icc (fun z hz => (hgf z ⟨hx.trans hz.1, hz.2.trans hy⟩).symm)
    exact ⟨chainSum_congr_on (a := θ₀) (b := θ₁)
        (fun x y hx hxy hy => by rw [(key x y hx hxy hy).1]) _ (pts_pairwise P) (pts_sub hP),
      chainSum_congr_on (a := θ₀) (b := θ₁)
        (fun x y hx hxy hy => by rw [(key x y hx hxy hy).2]) _ (pts_pairwise P) (pts_sub hP)⟩
  have hlow : ∀ P, IsPartition P θ₀ θ₁ →
      lowerSum (fun θ => g θ ^ 2 / 2) P = lowerSum (fun θ => f θ ^ 2 / 2) P ∧
      upperSum (fun θ => g θ ^ 2 / 2) P = upperSum (fun θ => f θ ^ 2 / 2) P :=
    fun P hP => sums_congr (fun x hx => by rw [hgf x hx]) hP
  obtain ⟨hsums, harea⟩ := problem24 hθ hg (fun θ hθ' => by rw [hgf θ hθ']; exact h0 θ hθ')
  refine ⟨fun P hP => ?_, fun A hA => ?_⟩
  · rw [(hgen P hP).1, (hgen P hP).2, (hsums P hP).1, (hsums P hP).2,
      (hlow P hP).1, (hlow P hP).2]
    exact ⟨rfl, rfl⟩
  · rw [← (integral_congr_Icc (f := fun θ => g θ ^ 2) (g := fun θ => f θ ^ 2) hθ.le
      (fun x hx => by rw [hgf x hx])).2]
    exact harea A (fun P hP => by rw [← (hgen P hP).1, ← (hgen P hP).2]; exact hA P hP)

end Chapter13
end Spivak
