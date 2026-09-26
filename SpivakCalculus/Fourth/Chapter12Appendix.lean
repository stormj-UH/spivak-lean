/-
# Spivak, *Calculus*, 4th edition, Chapter 12 Appendix (Parametric Representation of Curves)

The appendix has the same ten problems as in the 3rd edition, but three of them change
(see `docs/fourth/chapter12.md`):

* **Problem 3** (changed): the hypothesis is now "`u` is one-one on some interval" (the
  3rd edition assumed `u' ≠ 0 there), and the differentiability of `u` is moved into
  part (b).  Part (a) is then exactly the statement that a one-one `u` has an inverse and
  that the curve lies along the graph of `f = v ∘ u⁻¹` (`problem3_a`); part (b) needs
  `u'(t) ≠ 0` only at the one point `t` (`problem3_b`), which is weaker than the
  3rd-edition `Chapter12.Appendix.problem3`.
* **Problem 8(c)** (new part): "the tangent lines of the cycloid at the *vertices* are
  vertical".  At a vertex `t = 0` (mod `2π`) the tangent vector `c'(t) = (a(1 − cos t),
  a sin t)` vanishes, so the assertion is about the limiting direction: the ratio of the
  horizontal to the vertical component tends to `0` (`problem8_c`), equivalently the slope
  `v'(t)/u'(t)` of the graph tends to `+∞` from the right (`problem8_c_slope`) and to
  `−∞` from the left (`problem8_c_slope_left`).
* **Problems 8(d), 8(e), 9** (changed only by corrections the 3rd-edition formalization
  had already made): the `arccos` argument is `(a − y)/a` (3rd ed.: `(a − y)/y`), and
  Problem 9's endpoints are `P = (u(a), v(a))`, `Q = (u(b), v(b))` (3rd ed.:
  `(u(a), u(b))`, `(v(a), v(b))`), with the extra hypothesis that `u'` and `v'` never
  vanish simultaneously.  `Chapter12.Appendix.problem8_c`, `problem8_d` and `problem9`
  already prove the 4th-edition statements.
-/
import SpivakCalculus.Chapter12AppendixB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter12Appendix

open Set Real Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter12
open Spivak.Chapter12.Appendix

/-! ## Problem 3 (changed): `u` one-one instead of `u' ≠ 0` -/

/-- **Problem 3(a)** (4th-edition hypotheses): if `u` is one-one on an interval `I`, it has
an inverse `g` there and the curve `t ↦ (u(t), v(t))` lies along the graph of
`f = v ∘ g`: every point `(u(t), v(t))` of the curve is the point `(x, f(x))` with
`x = u(t)`. -/
theorem problem3_a {u v : ℝ → ℝ} {I : Set ℝ} (hinj : InjOn u I) :
    ∃ g : ℝ → ℝ, (∀ t ∈ I, g (u t) = t) ∧ ∀ t ∈ I, (v ∘ g) (u t) = v t := by
  refine ⟨Function.invFunOn u I, fun t ht => hinj.leftInvOn_invFunOn ht, fun t ht => ?_⟩
  simp only [Function.comp_apply, hinj.leftInvOn_invFunOn ht]

/-- **Problem 3(b)** (4th-edition hypotheses): with `u` one-one and continuous on `I`,
`g` its inverse there, and `t` interior to `I`, if `u'(t) = d ≠ 0` and `v'(t) = e` then
`f = v ∘ g` is differentiable at `x = u(t)` with `f'(x) = v'(t)/u'(t)`.  Unlike the
3rd-edition version, `u'` is only required to be nonzero at the single point `t`. -/
theorem problem3_b {u v g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint u x) (hinj : InjOn u I) (hg : ∀ x ∈ I, g (u x) = x)
    {t η d e : ℝ} (hη : 0 < η) (hball : Icc (t - η) (t + η) ⊆ I)
    (hd : HasDerivAtPoint u t d) (hd0 : d ≠ 0) (he : HasDerivAtPoint v t e) :
    HasDerivAtPoint (fun x => v (g x)) (u t) (e / d) := by
  have hinv : HasDerivAtPoint g (u t) (1 / d) := theorem5' hI hc hinj hg hη hball hd hd0
  have hgt : g (u t) = t := hg t (hball ⟨by linarith, by linarith⟩)
  have hchain : HasDerivAtPoint (v ∘ g) (u t) (e * (1 / d)) := by
    refine Chapter10.theorem9 hinv ?_
    rw [hgt]; exact he
  have : HasDerivAtPoint (fun x => v (g x)) (u t) (e * (1 / d)) := hchain
  convert this using 1
  field_simp

/-! ## Problem 8(c) (new): the tangent lines at the vertices are vertical -/

/-- A two-sided estimate used for both halves of Problem 8(c): for `0 < t ≤ 1`,
`sin t ≥ 5t/6 > 0` and `1 − cos t ≤ t²/2`. -/
theorem cusp_bounds {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    5 * t / 6 ≤ sin t ∧ 1 - cos t ≤ t ^ 2 / 2 ∧ 0 < 1 - cos t := by
  have h1 : t - t ^ 3 / 6 < sin t := Real.sin_gt_sub_cube ht
  have h2 : 1 - t ^ 2 / 2 ≤ cos t := Real.one_sub_sq_div_two_le_cos
  have h3 : t ^ 3 ≤ t := by nlinarith
  refine ⟨by nlinarith, by linarith, ?_⟩
  have hs2 : sin (t / 2) > 0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith [Real.pi_gt_three])
  have e : cos (2 * (t / 2)) = cos (t / 2) ^ 2 - sin (t / 2) ^ 2 := Real.cos_two_mul' _
  rw [show 2 * (t / 2) = t by ring] at e
  nlinarith [Real.sin_sq_add_cos_sq (t / 2)]

/-- **Problem 8(c)** (new in the 4th edition): at a vertex of the cycloid the tangent line
is vertical.  The tangent vector is `c'(t) = (a(1 − cos t), a sin t)`, which vanishes at
the vertex `t = 0`; the *direction* nevertheless becomes vertical, since the ratio of the
horizontal to the vertical component tends to `0`. -/
theorem problem8_c : ApproachesLimit (fun t => (1 - cos t) / sin t) 0 0 := by
  intro ε hε
  refine ⟨min 1 (ε / 2), lt_min one_pos (by linarith), fun t ht0 htδ => ?_⟩
  rw [sub_zero] at ht0 htδ
  have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le htδ (min_le_left _ _))
  have htε : |t| < ε / 2 := lt_of_lt_of_le htδ (min_le_right _ _)
  have habs : 0 < |t| := ht0
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → |(1 - cos s) / sin s| ≤ 3 * s / 5 := by
    intro s hs hs1
    obtain ⟨hsin, hcos, hpos⟩ := cusp_bounds hs hs1
    have hsp : 0 < sin s := by linarith
    rw [abs_div, abs_of_pos hpos, abs_of_pos hsp, div_le_iff₀ hsp]
    nlinarith
  have : |(1 - cos t) / sin t| ≤ 3 * |t| / 5 := by
    rcases lt_or_gt_of_ne (fun h : t = 0 => by simp [h] at habs) with hneg | hpos
    · have h := key (-t) (by linarith) (by rwa [abs_of_neg hneg] at ht1)
      rw [Real.cos_neg, Real.sin_neg, div_neg, abs_neg] at h
      rwa [abs_of_neg hneg]
    · rw [abs_of_pos hpos]
      exact key t hpos (by rwa [abs_of_pos hpos] at ht1)
  rw [sub_zero]
  linarith

/-- The same fact as a statement about the slope of the cycloid seen as a graph: by
Problem 8(b) the slope at the point `u(t)` is `sin t/(1 − cos t)`, and this tends to `+∞`
as `t → 0⁺`. -/
theorem problem8_c_slope : ApproachesInfinityAbove (fun t => sin t / (1 - cos t)) 0 := by
  intro N
  refine ⟨min 1 (5 / (3 * (|N| + 1))), lt_min one_pos (by positivity), fun t ht0 htδ => ?_⟩
  rw [sub_zero] at ht0 htδ
  have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le htδ (min_le_left _ _))
  have htN : t < 5 / (3 * (|N| + 1)) := lt_of_lt_of_le htδ (min_le_right _ _)
  obtain ⟨hsin, hcos, hpos⟩ := cusp_bounds ht0 ht1
  have hN1 : 0 < |N| + 1 := by positivity
  have hbig : (|N| + 1) < 5 / (3 * t) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at htN
    nlinarith
  have : 5 / (3 * t) ≤ sin t / (1 - cos t) := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  calc N ≤ |N| := le_abs_self N
    _ < |N| + 1 := by linarith
    _ < 5 / (3 * t) := hbig
    _ ≤ sin t / (1 - cos t) := this

/-- On the other side of the vertex the slope tends to `−∞`. -/
theorem problem8_c_slope_left : ∀ N : ℝ, ∃ δ > 0, ∀ t : ℝ, 0 < -t → -t < δ →
    sin t / (1 - cos t) < N := by
  intro N
  obtain ⟨δ, hδ, h⟩ := problem8_c_slope (-N)
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  have h2 : -N < sin (-t) / (1 - cos (-t)) := h (-t) (by linarith) (by linarith)
  rw [Real.sin_neg, Real.cos_neg, neg_div] at h2
  linarith

end Chapter12Appendix
end Fourth
end Spivak
