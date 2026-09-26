/-
# Spivak, *Calculus*, Chapter 22 under Spivak's definition of continuity on `[a, b]`

Spivak's "continuous on `[a, b]`" (p. 116) asks only for one-sided limits at the
endpoints, while `Chapter07.ContinuousOnIcc` asks for two-sided continuity there
and so constrains the function outside `[a, b]`.

Restated here with `Chapter06.ContinuousOnIccS`:

* `contOn_of_IccS`, the relative-continuity form of Spivak's hypothesis;
* Problem 21(a), (b) (`problem21_a_S`, `problem21_b_S`): convergence of the
  iterates of an increasing self-map of `[0, 1]`, and a common fixed point of two
  commuting continuous self-maps;
* Problem 31(a), (b) (`problem31_a_S`, `problem31_b_S`): boundedness above and
  uniform continuity on `[a, b]`, proved from Bolzano–Weierstrass.

All the conclusions concern only the values on the interval, so the extension of
Problem 6-13(a) transports them; for Problem 21 the iterates of `f` starting in
`[0, 1]` stay in `[0, 1]`, so they agree with the iterates of the extension
(`iterate_eq_of_maps`).
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter22ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter22

open Set Chapter05 Chapter06

/-- Spivak's continuity on `[a, b]` already gives continuity relative to
`[a, b]`. -/
theorem contOn_of_IccS {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ContinuousOn f (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hf
  exact (continuousOn_of_Icc hg).congr (fun x hx => (hgf x hx).symm)

/-- If `f` maps `A` into `A` and `g` agrees with `f` on `A`, the iterates agree on
`A`. -/
theorem iterate_eq_of_maps {f g : ℝ → ℝ} {A : Set ℝ} (hmaps : ∀ x ∈ A, f x ∈ A)
    (hgf : ∀ x ∈ A, g x = f x) {x : ℝ} (hx : x ∈ A) : ∀ n, g^[n] x = f^[n] x ∧ f^[n] x ∈ A := by
  intro n
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hgf _ ih.2]
    · rw [Function.iterate_succ_apply']; exact hmaps _ ih.2

/-- **Problem 21(a)** with Spivak's hypothesis: for continuous increasing
`f : [0, 1] → [0, 1]` the sequence `x, f(x), f(f(x)), …` converges to a fixed
point of `f`. -/
theorem problem21_a_S {f : ℝ → ℝ} (hc : ContinuousOnIccS f 0 1)
    (hf01 : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) (hmono : MonotoneOn f (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∃ l ∈ Icc (0 : ℝ) 1, SeqLim (fun n => f^[n] x) l ∧ f l = l := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S zero_le_one hc
  have hit := iterate_eq_of_maps hf01 hgf hx
  obtain ⟨l, hl01, hlim, hfix⟩ := problem21_a hg
    (fun y hy => by rw [hgf y hy]; exact hf01 y hy)
    (fun y hy z hz hyz => by rw [hgf y hy, hgf z hz]; exact hmono hy hz hyz) hx
  refine ⟨l, hl01, ?_, by rw [← hgf l hl01]; exact hfix⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn => ?_⟩
  show |f^[n] x - l| < ε
  rw [← (hit n).1]
  exact hN n hn

/-- **Problem 21(b)** with Spivak's hypotheses: commuting continuous self-maps of
`[0, 1]`, one of them increasing, have a common fixed point. -/
theorem problem21_b_S {f g : ℝ → ℝ} (hfc : ContinuousOnIccS f 0 1)
    (hgc : ContinuousOnIccS g 0 1)
    (hf01 : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1)
    (hcomm : ∀ x ∈ Icc (0 : ℝ) 1, f (g x) = g (f x)) (hmono : MonotoneOn f (Icc 0 1)) :
    ∃ l ∈ Icc (0 : ℝ) 1, f l = l ∧ g l = l := by
  obtain ⟨F, hF, hFf⟩ := Chapter06.continuousOnIcc_of_S zero_le_one hfc
  obtain ⟨G, hG, hGg⟩ := Chapter06.continuousOnIcc_of_S zero_le_one hgc
  have hF01 : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Icc (0 : ℝ) 1 :=
    fun x hx => by rw [hFf x hx]; exact hf01 x hx
  have hG01 : ∀ x ∈ Icc (0 : ℝ) 1, G x ∈ Icc (0 : ℝ) 1 :=
    fun x hx => by rw [hGg x hx]; exact hg01 x hx
  obtain ⟨l, hl01, hfl, hgl⟩ := problem21_b hF hG hF01 hG01
    (fun x hx => by
      rw [hGg x hx, hFf x hx, hFf (g x) (hg01 x hx), hGg (f x) (hf01 x hx)]
      exact hcomm x hx)
    (fun y hy z hz hyz => by rw [hFf y hy, hFf z hz]; exact hmono hy hz hyz)
  exact ⟨l, hl01, by rw [← hFf l hl01]; exact hfl, by rw [← hGg l hl01]; exact hgl⟩

/-- **Problem 31(a)** with Spivak's hypothesis: a function continuous on `[a, b]`
is bounded above there. -/
theorem problem31_a_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ M, ∀ x ∈ Icc a b, f x ≤ M := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hf
  obtain ⟨M, hM⟩ := problem31_a hab hg
  exact ⟨M, fun x hx => by rw [← hgf x hx]; exact hM x hx⟩

/-- **Problem 31(b)** with Spivak's hypothesis: a function continuous on `[a, b]`
is uniformly continuous there. -/
theorem problem31_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    Chapter08.UniformlyContinuousOn' f (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hf
  have h := problem31_b hg
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [← hgf x hx, ← hgf y hy]
  exact hd x hx y hy hxy

end Chapter22
end Spivak
