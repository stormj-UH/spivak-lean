/-
# Spivak, *Calculus*, Chapter 19 under Spivak's definition of continuity on `[a, b]`

Spivak's "continuous on `[a, b]`" (p. 116) requires continuity at the points of
`(a, b)` and only the one-sided limits at `a` and `b`, while
`Chapter07.ContinuousOnIcc` requires two-sided continuity at the endpoints and so
constrains the function outside `[a, b]`.

Restated here with `Chapter06.ContinuousOnIccS`:

* `integral_of_primitive_S`;
* **Theorem 1** (integration by parts, definite form) as `theorem1_S`;
* **Theorem 2** (the substitution formula) as `theorem2_S`;
* Problem 28(b) (`problem28_b_S`) and Problem 33, the Riemann–Lebesgue lemma
  (`problem33_S`);
* from the Appendix: `Appendix.shell_sums_tendsto_S`, `Appendix.shell_sums_limit_S`,
  `Appendix.surface_sums_tendsto_S` and `Appendix.problem7_S`.

In every case the hypothesis "`f` (or `f'`, `g'`, `h'`) is continuous on `[a, b]`"
is weakened to Spivak's notion; the conclusions involve only integrals over
`[a, b]` and `infOn`/`supOn` over subintervals of `[a, b]`, all of which depend
only on the values on `[a, b]`, so the extension of Problem 6-13(a)
(`Chapter06.continuousOnIcc_of_S`) transports them.  Note that the hypotheses of
the form `∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)` are Spivak's own (he does ask
for two-sided differentiability there) and are left unchanged.
-/
import SpivakCalculus.Chapter14ContS
import SpivakCalculus.Chapter19Appendix
import SpivakCalculus.Chapter19ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter19

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-- The definite integral from a primitive, with Spivak's hypothesis. -/
theorem integral_of_primitive_S {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOnIccS f a b) (hF : Primitive F f (Icc a b)) :
    integral f a b = F b - F a :=
  Chapter14.corollary_S hab hc hF

/-- **Theorem 1** (integration by parts, definite form, p. 361) with Spivak's
hypotheses: `∫ₐᵇ f g' = f(b)g(b) − f(a)g(a) − ∫ₐᵇ f' g`. -/
theorem theorem1_S {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x))
    (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (g' x))
    (hf' : ContinuousOnIccS f' a b) (hg' : ContinuousOnIccS g' a b) :
    integral (fun x => f x * g' x) a b =
      f b * g b - f a * g a - integral (fun x => f' x * g x) a b := by
  obtain ⟨F', hF', hF'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hf'
  obtain ⟨G', hG', hG'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hg'
  have h := Chapter19.theorem1 hab (fun x hx => by rw [hF'e x hx]; exact hf x hx)
    (fun x hx => by rw [hG'e x hx]; exact hg x hx) hF' hG'
  rwa [(Chapter13.integral_congr_Icc (a := a) (b := b) (f := fun x => f x * G' x)
      (g := fun x => f x * g' x) hab.le (fun x hx => by rw [hG'e x hx])).2,
    (Chapter13.integral_congr_Icc (a := a) (b := b) (f := fun x => F' x * g x)
      (g := fun x => f' x * g x) hab.le (fun x hx => by rw [hF'e x hx])).2] at h

/-- **Theorem 2** (the substitution formula, p. 363) with Spivak's hypothesis on
`g'`: `∫_{g(a)}^{g(b)} f = ∫ₐᵇ (f ∘ g)·g'`. -/
theorem theorem2_S {f g g' : ℝ → ℝ} {a b p q : ℝ} (hab : a < b)
    (hf : ∀ u ∈ Ioo p q, ContinuousAtPoint f u) (hgI : ∀ x ∈ Icc a b, g x ∈ Ioo p q)
    (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (g' x)) (hg' : ContinuousOnIccS g' a b) :
    integral f (g a) (g b) = integral (fun x => f (g x) * g' x) a b := by
  obtain ⟨G', hG', hG'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hg'
  have h := Chapter19.theorem2 hab hf hgI (fun x hx => by rw [hG'e x hx]; exact hg x hx) hG'
  rwa [(Chapter13.integral_congr_Icc (a := a) (b := b) (f := fun x => f (g x) * G' x)
    (g := fun x => f (g x) * g' x) hab.le (fun x hx => by rw [hG'e x hx])).2] at h

/-- Problem 28(b) with Spivak's hypothesis on `h'`: reparametrizing a curve by a
nondecreasing `h` does not change the integral formula for its length. -/
theorem problem28_b_S {u v u' v' h h' : ℝ → ℝ} {a' b' : ℝ} (hab : a' < b')
    (hu' : Cont u') (hv' : Cont v') (hh : ∀ s ∈ Icc a' b', HasDerivAtPoint h s (h' s))
    (hh' : ContinuousOnIccS h' a' b') (hmono : MonotoneOn h (Icc a' b')) :
    integral (fun s => √((u' (h s) * h' s) ^ 2 + (v' (h s) * h' s) ^ 2)) a' b' =
      integral (fun t => √(u' t ^ 2 + v' t ^ 2)) (h a') (h b') := by
  obtain ⟨H', hH', hH'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hh'
  have hres := Chapter19.problem28_b (u := u) (v := v) hab hu' hv'
    (fun s hs => by rw [hH'e s hs]; exact hh s hs) hH' hmono
  rwa [(Chapter13.integral_congr_Icc (a := a') (b := b')
    (f := fun s => √((u' (h s) * H' s) ^ 2 + (v' (h s) * H' s) ^ 2))
    (g := fun s => √((u' (h s) * h' s) ^ 2 + (v' (h s) * h' s) ^ 2)) hab.le
    (fun s hs => by rw [hH'e s hs])).2] at hres

/-- Problem 33 (the Riemann–Lebesgue lemma for `C¹` functions) with Spivak's
hypothesis on `f'`: `lim_{λ→∞} ∫ₐᵇ f(t) sin(λt) dt = 0`. -/
theorem problem33_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc : ContinuousOnIccS f' a b) :
    ApproachesAtTop (fun l => integral (fun t => f t * Real.sin (l * t)) a b) 0 := by
  obtain ⟨F', hF', hF'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  exact Chapter19.problem33 hab (fun x hx => by rw [hF'e x hx]; exact hd x hx) hF'

namespace Appendix

open MeasureTheory

/-- Appendix (the shell method), with Spivak's hypothesis: the shell sums with any
tags are as close as desired to `∫ₐᵇ x f(x) dx` once the mesh is small enough. -/
theorem shell_sums_tendsto_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOnIccS f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ s : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → s x y ∈ Icc x y) →
        |chainSum (fun x y => infOn f x y * s x y * (y - x)) (pts P) -
            integral (fun x => x * f x) a b| < ε ∧
        |chainSum (fun x y => supOn f x y * s x y * (y - x)) (pts P) -
            integral (fun x => x * f x) a b| < ε := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have hIeq : integral (fun x => x * g x) a b = integral (fun x => x * f x) a b :=
    (Chapter13.integral_congr_Icc (a := a) (b := b) (f := fun x => x * g x)
      (g := fun x => x * f x) hab.le (fun x hx => by rw [hgf x hx])).2
  intro ε hε
  obtain ⟨δ, hδ, hmain⟩ := Appendix.shell_sums_tendsto hab hg ε hε
  refine ⟨δ, hδ, fun P hP hmesh s hs => ?_⟩
  have key : ∀ x y, a ≤ x → x < y → y ≤ b →
      infOn f x y = infOn g x y ∧ supOn f x y = supOn g x y := fun x y hx hxy hy =>
    Chapter13.infOn_congr_Icc (fun z hz => (hgf z ⟨hx.trans hz.1, hz.2.trans hy⟩).symm)
  have e1 : chainSum (fun x y => infOn f x y * s x y * (y - x)) (pts P) =
      chainSum (fun x y => infOn g x y * s x y * (y - x)) (pts P) :=
    chainSum_congr_on (a := a) (b := b)
      (fun x y hx hxy hy => by rw [(key x y hx hxy hy).1]) _ (pts_pairwise P) (pts_sub hP)
  have e2 : chainSum (fun x y => supOn f x y * s x y * (y - x)) (pts P) =
      chainSum (fun x y => supOn g x y * s x y * (y - x)) (pts P) :=
    chainSum_congr_on (a := a) (b := b)
      (fun x y hx hxy hy => by rw [(key x y hx hxy hy).2]) _ (pts_pairwise P) (pts_sub hP)
  rw [e1, e2, ← hIeq]
  exact hmain P hP hmesh s hs

/-- Appendix (the shell method), with Spivak's hypothesis: the shell sums tend to
`2π ∫ₐᵇ x f(x) dx`. -/
theorem shell_sums_limit_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOnIccS f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      |shellLower f P - 2 * π * integral (fun x => x * f x) a b| < ε ∧
      |shellUpper f P - 2 * π * integral (fun x => x * f x) a b| < ε := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have hIeq : integral (fun x => x * g x) a b = integral (fun x => x * f x) a b :=
    (Chapter13.integral_congr_Icc (a := a) (b := b) (f := fun x => x * g x)
      (g := fun x => x * f x) hab.le (fun x hx => by rw [hgf x hx])).2
  intro ε hε
  obtain ⟨δ, hδ, hmain⟩ := Appendix.shell_sums_limit hab hg ε hε
  refine ⟨δ, hδ, fun P hP hmesh => ?_⟩
  have key : ∀ x y, a ≤ x → x < y → y ≤ b →
      infOn f x y = infOn g x y ∧ supOn f x y = supOn g x y := fun x y hx hxy hy =>
    Chapter13.infOn_congr_Icc (fun z hz => (hgf z ⟨hx.trans hz.1, hz.2.trans hy⟩).symm)
  have e1 : shellLower f P = shellLower g P := by
    unfold shellLower
    rw [chainSum_congr_on (a := a) (b := b)
      (fun x y hx hxy hy => by rw [(key x y hx hxy hy).1]) _ (pts_pairwise P) (pts_sub hP)]
  have e2 : shellUpper f P = shellUpper g P := by
    unfold shellUpper
    rw [chainSum_congr_on (a := a) (b := b)
      (fun x y hx hxy hy => by rw [(key x y hx hxy hy).2]) _ (pts_pairwise P) (pts_sub hP)]
  rw [e1, e2, ← hIeq]
  exact hmain P hP hmesh

/-- The area of a surface of revolution, with Spivak's hypothesis on `f'`. -/
theorem surface_sums_tendsto_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc' : ContinuousOnIccS f' a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      |frustaArea f P - 2 * π * integral (fun x => f x * √(1 + f' x ^ 2)) a b| < ε := by
  obtain ⟨F', hF', hF'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hc'
  have hres := Appendix.surface_sums_tendsto hab
    (fun x hx => by rw [hF'e x hx]; exact hd x hx) hF'
  rwa [(Chapter13.integral_congr_Icc (a := a) (b := b) (f := fun x => f x * √(1 + F' x ^ 2))
    (g := fun x => f x * √(1 + f' x ^ 2)) hab.le (fun x hx => by rw [hF'e x hx])).2] at hres

/-- Appendix, Problem 7, with Spivak's hypothesis on `f'`. -/
theorem problem7_S {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc' : ContinuousOnIccS f' a b)
    (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) :
    π * b * f b ^ 2 - π * a * f a ^ 2 - π * integral (fun x => f x ^ 2) a b =
      2 * π * integral (fun y => y * g y) (f a) (f b) := by
  obtain ⟨F', hF', hF'e⟩ := Chapter06.continuousOnIcc_of_S hab.le hc'
  exact Appendix.problem7 hab (fun x hx => by rw [hF'e x hx]; exact hd x hx) hF' hmono hg

end Appendix

end Chapter19
end Spivak
