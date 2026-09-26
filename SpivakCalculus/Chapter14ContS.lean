/-
# Spivak, *Calculus*, Chapter 14 under Spivak's definition of continuity on `[a, b]`

Spivak's "`f` is continuous on `[a, b]`" (p. 116) asks for continuity at every
`x ∈ (a, b)` plus `lim_{x→a⁺} f = f(a)` and `lim_{x→b⁻} f = f(b)`, whereas
`Chapter07.ContinuousOnIcc` asks for two-sided continuity at the endpoints as
well.  The latter constrains `f` outside `[a, b]`, so it is strictly stronger and
every Chapter 14 statement using it is weaker than the book's.

Restated here with `Chapter06.ContinuousOnIccS`:

* the **Corollary to Theorem 1** (`corollary_S`: `∫ₐᵇ f = g(b) − g(a)` when `f` is
  continuous on `[a, b]` and `g' = f` there) — this is the form of the
  Fundamental Theorem actually used to evaluate integrals;
* `theorem13_3'_S`, the second proof that a continuous function is integrable;
* Problems 20 and 29(a).

**Theorems 1 and 2 need no restatement, but Theorem 1 has an endpoint subtlety.**
`Chapter14.theorem1` assumes only `ContinuousAtPoint f c` at an *interior* point
`c ∈ (a, b)`, which is exactly Spivak's hypothesis, and `Chapter14.theorem2`
assumes integrability plus `g' = f` on `[a, b]`, with no continuity at all.  The
two endpoint refinements `theorem1_left_end` and `theorem1_right_end`, however,
assume *two-sided* continuity at `a` (resp. `b`), while in Spivak's setting only
the one-sided limit is available.  `theorem1_left_end_S` and
`theorem1_right_end_S` prove them from `ApproachesAbove f a (f a)` and
`ApproachesBelow f b (f b)` alone — the genuine content of Spivak's remark that
`F` has one-sided derivatives at the endpoints.  These are obtained by extending
`f` to be constant beyond the relevant endpoint (`fun x => f (max a x)` and
`fun x => f (min x b)`), which changes neither `∫ₐˣ f` for `x ∈ [a, b]` nor the
value at the endpoint but makes the one-sided limit into a two-sided one.
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter13ContS
import SpivakCalculus.Chapter14ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter14

open Set Chapter05 Chapter06 Chapter09 Chapter13

/-! ## The Fundamental Theorem -/

/-- **Corollary to Theorem 1** (p. 285) with Spivak's hypothesis: if `f` is
continuous on `[a, b]` in Spivak's sense and `g' = f` on `[a, b]`, then
`∫ₐᵇ f = g(b) − g(a)`. -/
theorem corollary_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOnIccS f a b) (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (f x)) :
    integral f a b = g b - g a :=
  Chapter14.theorem2 hab (Chapter13.theorem3_S hab hc) hg

/-- **Theorem 13-3, second proof** (p. 289), with Spivak's hypothesis. -/
theorem theorem13_3'_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOnIccS f a b) : Integrable f a b :=
  Chapter13.theorem3_S hab hc

/-! ## Theorem 1 at the endpoints, with only the one-sided hypothesis -/

/-- The extension of `f` to the left of `a` by the constant `f(a)`. -/
theorem clampLeft_cont {f : ℝ → ℝ} {a : ℝ} (h : ApproachesAbove f a (f a)) :
    ContinuousAtPoint (fun x => f (max a x)) a := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  show |f (max a x) - f (max a a)| < ε
  rw [max_self]
  rcases le_or_gt x a with hxa | hxa
  · rw [max_eq_left hxa, sub_self, abs_zero]; exact hε
  · rw [max_eq_right hxa.le]
    exact hd x (by linarith) (by linarith [(abs_lt.mp hx).2])

/-- The extension of `f` to the right of `b` by the constant `f(b)`. -/
theorem clampRight_cont {f : ℝ → ℝ} {b : ℝ} (h : ApproachesBelow f b (f b)) :
    ContinuousAtPoint (fun x => f (min x b)) b := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  show |f (min x b) - f (min b b)| < ε
  rw [min_self]
  rcases le_or_gt b x with hxb | hxb
  · rw [min_eq_right hxb, sub_self, abs_zero]; exact hε
  · rw [min_eq_left hxb.le]
    exact hd x (by linarith) (by linarith [(abs_lt.mp hx).1])

/-- **Theorem 1 at the left endpoint** with Spivak's hypothesis: if `f` is
integrable on `[a, b]` and `lim_{x→a⁺} f(x) = f(a)` (no two-sided continuity),
then `F(x) = ∫ₐˣ f` has right-hand derivative `f(a)` at `a`. -/
theorem theorem1_left_end_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hcont : ApproachesAbove f a (f a)) :
    ApproachesAbove (fun h => (integral f a (a + h) - integral f a a) / h) 0 (f a) := by
  set g : ℝ → ℝ := fun x => f (max a x) with hgdef
  have hga : ∀ x ∈ Icc a b, g x = f x := fun x hx => by
    show f (max a x) = f x; rw [max_eq_right hx.1]
  have hg0 : g a = f a := by show f (max a a) = f a; rw [max_self]
  have hgint : Integrable g a b :=
    Chapter13.integrable_congr_Icc hab.le (fun x hx => (hga x hx).symm) hf
  have hmain := Chapter14.theorem1_left_end hab hgint (clampLeft_cont hcont)
  rw [hg0] at hmain
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hmain ε hε
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun t h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  have hb1 : t < b - a := lt_of_lt_of_le h1 (min_le_right _ _)
  have heq : integral f a (a + t) = integral g a (a + t) :=
    (Chapter13.integral_congr_Icc (a := a) (b := a + t) (f := f) (g := g)
      (by linarith) (fun x hx => (hga x ⟨hx.1, by linarith [hx.2]⟩).symm)).2
  have heq0 : integral f a a = integral g a a := by simp [integral]
  have hres := hd t (by rwa [sub_zero]) (by rw [sub_zero]; exact lt_of_lt_of_le h1 (min_le_left _ _))
  show |(integral f a (a + t) - integral f a a) / t - f a| < ε
  rw [heq, heq0]
  exact hres

/-- **Theorem 1 at the right endpoint** with Spivak's hypothesis: if `f` is
integrable on `[a, b]` and `lim_{x→b⁻} f(x) = f(b)`, then `F(x) = ∫ₐˣ f` has
left-hand derivative `f(b)` at `b`. -/
theorem theorem1_right_end_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hcont : ApproachesBelow f b (f b)) :
    ApproachesBelow (fun h => (integral f a (b + h) - integral f a b) / h) 0 (f b) := by
  set g : ℝ → ℝ := fun x => f (min x b) with hgdef
  have hga : ∀ x ∈ Icc a b, g x = f x := fun x hx => by
    show f (min x b) = f x; rw [min_eq_left hx.2]
  have hg0 : g b = f b := by show f (min b b) = f b; rw [min_self]
  have hgint : Integrable g a b :=
    Chapter13.integrable_congr_Icc hab.le (fun x hx => (hga x hx).symm) hf
  have hmain := Chapter14.theorem1_right_end hab hgint (clampRight_cont hcont)
  rw [hg0] at hmain
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hmain ε hε
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun t h0 h1 => ?_⟩
  rw [zero_sub] at h0 h1
  have hb1 : -t < b - a := lt_of_lt_of_le h1 (min_le_right _ _)
  have heq : integral f a (b + t) = integral g a (b + t) :=
    (Chapter13.integral_congr_Icc (a := a) (b := b + t) (f := f) (g := g)
      (by linarith) (fun x hx => (hga x ⟨hx.1, by linarith [hx.2]⟩).symm)).2
  have heqb : integral f a b = integral g a b :=
    (Chapter13.integral_congr_Icc (a := a) (b := b) (f := f) (g := g) hab.le
      (fun x hx => (hga x hx).symm)).2
  have hres := hd t (by rwa [zero_sub]) (by rw [zero_sub]; exact lt_of_lt_of_le h1 (min_le_left _ _))
  show |(integral f a (b + t) - integral f a b) / t - f b| < ε
  rw [heq, heqb]
  exact hres

/-! ## Problems -/

/-- Problem 20 with Spivak's hypothesis: the Intermediate Value Theorem deduced
from the Fundamental Theorem and Darboux's Theorem. -/
theorem problem20_S {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hf : ContinuousOnIccS f a b)
    (hc : f a < c ∧ c < f b) : ∃ x ∈ Ioo a b, f x = c := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hf
  obtain ⟨x, hx, hxe⟩ := Chapter14.problem20 hab hg
    (by rw [hgf a ⟨le_rfl, hab.le⟩, hgf b ⟨hab.le, le_rfl⟩]; exact hc)
  exact ⟨x, hx, by rw [← hgf x ⟨hx.1.le, hx.2.le⟩]; exact hxe⟩

/-- Problem 29(a) with Spivak's hypothesis: for `f` continuous on `[0, 1]`,
`lim_{x→0⁺} x ∫ₓ¹ f(t)/t dt = 0`. -/
theorem problem29_a_S {f : ℝ → ℝ} (hf : ContinuousOnIccS f 0 1) :
    ApproachesAbove (fun x => x * integral (fun t => f t / t) x 1) 0 0 := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S zero_le_one hf
  have hmain := Chapter14.problem29_a hg
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hmain ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  have hx1 : x < 1 := lt_of_lt_of_le h1 (min_le_right _ _)
  have heq : integral (fun t => f t / t) x 1 = integral (fun t => g t / t) x 1 :=
    (Chapter13.integral_congr_Icc (a := x) (b := 1) (f := fun t => f t / t)
      (g := fun t => g t / t) hx1.le
      (fun t ht => by rw [hgf t ⟨by linarith [ht.1], ht.2⟩])).2
  have hres := hd x (by rwa [sub_zero]) (by rw [sub_zero]; exact lt_of_lt_of_le h1 (min_le_left _ _))
  show |x * integral (fun t => f t / t) x 1 - 0| < ε
  rw [heq]
  exact hres

end Chapter14
end Spivak
