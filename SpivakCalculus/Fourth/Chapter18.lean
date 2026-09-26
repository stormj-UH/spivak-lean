/-
# Spivak, *Calculus*, 4th edition, Chapter 18: the new and changed problems

The Chapter 18 text is unchanged (see `docs/fourth/chapter18.md`). In the problem set the
4th edition

* adds a part **1(xi)**, `f(x) = sin(x^{sin(x^{sin x})})`;
* inserts a **new Problem 6** (three l'Hôpital limits of the form `1^∞`), so that
  3rd-edition Problems 6–24 become 7–25;
* **deletes** 3rd-edition Problem 25 (`∫₀^{f(x)} fg = g(f(x)) − 1`), so that 3rd-edition
  Problems 26–49 keep their numbers;
* corrects the misprint in 3rd-ed. 7(c) (now 8(c)): `sinh(x+y) = sinh x cosh y + cosh x sinh y`;
* **weakens the hypotheses of Problem 28(a)** (Gronwall's inequality): `f` need not be
  nonnegative and `C` need not be positive — only `g ≥ 0` is required — and the 3rd
  edition's parts (b) and (c) are merged into a single part (b).

This file covers 1(xi), 6(i)–(iii) and 28(a)–(b); everything else is already in
`SpivakCalculus/Chapter18Problems.lean`.
-/
import SpivakCalculus.Chapter18Problems
import SpivakCalculus.Chapter15Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter18

open Set Filter Topology Real
open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter13

/-! ## Problem 1(xi) (new) -/

/-- Problem 1(xi) (new in the 4th edition): for `x > 0`,
`(sin(x^{sin(x^{sin x})}))' =
cos(x^{sin(x^{sin x})}) · x^{sin(x^{sin x})} ·
  [cos(x^{sin x}) · x^{sin x} (cos x log x + sin x/x) · log x + sin(x^{sin x})/x]`. -/
theorem problem1_xi {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => Real.sin (x ^ Real.sin (x ^ Real.sin x))) x
      (Real.cos (x ^ Real.sin (x ^ Real.sin x)) *
        (x ^ Real.sin (x ^ Real.sin x) *
          (Real.cos (x ^ Real.sin x) * (x ^ Real.sin x * (Real.cos x * Real.log x +
            Real.sin x * 1 / x)) * Real.log x + Real.sin (x ^ Real.sin x) * 1 / x))) :=
  _root_.Spivak.Chapter18.problem1_v_sin_reading hx

/-! ## Problem 6 (new): three `1^∞` limits -/

/-- `log(1 + y)/y → 1` as `y → 0` (Problem 17(a) = 3rd-ed. 16(a)), as a Mathlib limit. -/
theorem tendsto_log_slope :
    Tendsto (fun y : ℝ => Real.log (1 + y) / y) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
  _root_.Spivak.Chapter18.approachesLimit_iff.mp _root_.Spivak.Chapter18.problem16_a

/-- Problem 6(i): `lim_{x→0} (1 − x)^{1/x} = e⁻¹`. -/
theorem problem6_i : ApproachesLimit (fun x => (1 - x) ^ (1 / x)) 0 (Real.exp (-1)) := by
  rw [_root_.Spivak.Chapter18.approachesLimit_iff]
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun x : ℝ => -x) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
        simpa using (continuous_neg.tendsto (0:ℝ))
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hu : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[≠] (0:ℝ)) (𝓝 (-1)) := by
    have h := (tendsto_log_slope.comp hneg).neg
    refine h.congr fun x => ?_
    simp only [Function.comp_apply]
    rw [show (1 : ℝ) + -x = 1 - x by ring, div_neg, neg_neg]
  have hexp := (Real.continuous_exp.tendsto (-1)).comp hu
  refine hexp.congr' ?_
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] (0:ℝ), x < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [h1] with x hx
  have hpos : (0:ℝ) < 1 - x := by linarith
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_one_div]

/-- Problem 6(iii): `lim_{x→0} (cos x)^{1/x²} = e^{−1/2}`. -/
theorem problem6_iii :
    ApproachesLimit (fun x => Real.cos x ^ (1 / x ^ 2)) 0 (Real.exp (-(1/2))) := by
  rw [_root_.Spivak.Chapter18.approachesLimit_iff]
  have hsmall : ∀ᶠ x : ℝ in 𝓝[≠] (0:ℝ), -(π/2) < x ∧ x < π/2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have h3 : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), x < π/2 := eventually_lt_nhds (by linarith [pi_pos])
    have h4 : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), -(π/2) < x := eventually_gt_nhds (by linarith [pi_pos])
    filter_upwards [h3, h4] with x c d using ⟨d, c⟩
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] (0:ℝ), Real.cos x - 1 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with x hx0 hx
    have hx0' : x ≠ 0 := hx0
    have hs : Real.sin (x/2) ≠ 0 := by
      intro h
      rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos, hx.1]) (by linarith [pi_pos, hx.2])] at h
      exact hx0' (by linarith)
    have e : Real.cos x = 1 - 2 * Real.sin (x/2)^2 := by
      have h := Real.cos_two_mul' (x/2)
      have h2 := Real.sin_sq_add_cos_sq (x/2)
      rw [show 2 * (x/2) = x by ring] at h
      nlinarith
    rw [e]
    intro h
    exact hs (by nlinarith)
  have hcos0 : Tendsto (fun x : ℝ => Real.cos x - 1) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have h : Tendsto (fun x : ℝ => Real.cos x - 1) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa using (Real.continuous_cos.tendsto (0:ℝ)).sub (tendsto_const_nhds (x := (1:ℝ)))
    exact h.mono_left nhdsWithin_le_nhds
  have hcosp : Tendsto (fun x : ℝ => Real.cos x - 1) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcos0 hne
  have hq : Tendsto (fun x : ℝ => (Real.cos x - 1) / x ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 (-(1/2))) := by
    have h := _root_.Spivak.Chapter18.approachesLimit_iff.mp
      _root_.Spivak.Chapter15.problem2_iii
    have h2 := h.add (tendsto_const_nhds (x := (-(1/2) : ℝ)) (f := 𝓝[≠] (0:ℝ)))
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    field_simp; ring
  have hu : Tendsto (fun x : ℝ => Real.log (Real.cos x) / x ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 (-(1/2))) := by
    have h := (tendsto_log_slope.comp hcosp).mul hq
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hne, self_mem_nhdsWithin] with x h0 hx
    have hx' : x ≠ 0 := hx
    simp only [Function.comp_apply]
    rw [show (1:ℝ) + (Real.cos x - 1) = Real.cos x by ring]
    field_simp
  have hexp := (Real.continuous_exp.tendsto (-(1/2))).comp hu
  refine hexp.congr' ?_
  filter_upwards [hsmall] with x hx
  have hpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨hx.1, hx.2⟩
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_one_div]

/-! ### Problem 6(ii) -/

/-- The auxiliary function `g(t) = (log t/(t − 1)) · (−2t/(1 + t))`, which is
`tan(2x) · log(tan x)` written in terms of `t = tan x`. -/
noncomputable def gAux (t : ℝ) : ℝ := Real.log t / (t - 1) * (-(2 * t) / (1 + t))

theorem tendsto_gAux : Tendsto gAux (𝓝[≠] (1:ℝ)) (𝓝 (-1)) := by
  have hslope : Tendsto (fun t : ℝ => Real.log t / (t - 1)) (𝓝[≠] (1:ℝ)) (𝓝 1) := by
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (one_ne_zero)
    have h := hasDerivAt_iff_tendsto_slope.mp hd
    refine h.congr fun t => ?_
    rw [slope_def_field, Real.log_one, sub_zero]
  have hcont : Tendsto (fun t : ℝ => -(2 * t) / (1 + t)) (𝓝[≠] (1:ℝ)) (𝓝 (-1)) := by
    have hca : ContinuousAt (fun t : ℝ => -(2 * t) / (1 + t)) 1 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := hca.tendsto
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := hslope.mul hcont
  rw [one_mul] at h
  exact h

/-- Problem 6(ii): `lim_{x→π/4} (tan x)^{tan 2x} = e⁻¹`. -/
theorem problem6_ii :
    ApproachesLimit (fun x => Real.tan x ^ Real.tan (2 * x)) (π/4) (Real.exp (-1)) := by
  rw [_root_.Spivak.Chapter18.approachesLimit_iff]
  have hpi := pi_pos
  have hmem : π/4 ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have htanC : ContinuousAt Real.tan (π/4) :=
    Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo hmem).ne'
  have htan1 : Tendsto Real.tan (𝓝 (π/4)) (𝓝 (1:ℝ)) := by
    have := htanC.tendsto; rwa [Real.tan_pi_div_four] at this
  -- eventually `x` is in `(-π/2, π/2)` and `tan x > 0`
  have hIoo : ∀ᶠ x : ℝ in 𝓝 (π/4), x ∈ Ioo (-(π/2)) (π/2) := Ioo_mem_nhds hmem.1 hmem.2
  have hpos : ∀ᶠ x : ℝ in 𝓝 (π/4), 0 < Real.tan x :=
    htan1.eventually (eventually_gt_nhds (by norm_num))
  have hbase : ∀ᶠ x : ℝ in 𝓝[≠] (π/4),
      x ∈ Ioo (-(π/2)) (π/2) ∧ 0 < Real.tan x ∧ x ≠ π/4 := by
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hIoo,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x a b c
    exact ⟨a, b, c⟩
  have htanp : Tendsto Real.tan (𝓝[≠] (π/4)) (𝓝[≠] (1:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (htan1.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hbase] with x hx
    intro h
    exact hx.2.2 (Real.injOn_tan hx.1 hmem (by rw [h, Real.tan_pi_div_four]))
  have hF : Tendsto (fun x : ℝ => Real.log (Real.tan x) * Real.tan (2 * x))
      (𝓝[≠] (π/4)) (𝓝 (-1)) := by
    have h := tendsto_gAux.comp htanp
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, gAux]
    rcases eq_or_ne (Real.tan x - 1) 0 with h1 | h1
    · have : Real.tan x = 1 := by linarith
      rw [this]; simp [Real.tan_two_mul, this]
    · rcases eq_or_ne (1 + Real.tan x) 0 with h2 | h2
      · have : Real.tan x = -1 := by linarith
        rw [Real.tan_two_mul, this]; norm_num
      · rw [Real.tan_two_mul]
        have hd : 1 - Real.tan x ^ 2 ≠ 0 := by
          intro h
          have : (Real.tan x - 1) * (1 + Real.tan x) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact h1 h'
          · exact h2 h'
        field_simp
        ring
  have hexp := (Real.continuous_exp.tendsto (-1)).comp hF
  refine hexp.congr' ?_
  filter_upwards [hbase] with x hx
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hx.2.1]

/-! ## Problem 28 (hypotheses weakened) -/

/-- Problem 28(a) (4th edition, **Gronwall's inequality**): if `f` and `g` are continuous on
`[a, b]` with `g` nonnegative, and `f(x) ≤ C + ∫ₐˣ fg` for `a ≤ x ≤ b`, then
`f(x) ≤ C e^{∫ₐˣ g}`.

The 3rd edition also assumed `f ≥ 0` and `C > 0`; the 4th edition drops both, as the proof
(the hint it now gives — differentiate `h(x) = (C + ∫ₐˣ fg)e^{−∫ₐˣ g}`) never uses them. -/
theorem problem28_a {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hle : ∀ x ∈ Icc a b, f x ≤ C + integral (fun t => f t * g t) a x) :
    ∀ x ∈ Icc a b, f x ≤ C * Real.exp (integral g a x) :=
  _root_.Spivak.Chapter18.p28_gen hab hf hg hg0 hle

/-- Problem 28(b) (4th edition; the 3rd edition's 28(c)): if `f` is differentiable with
`f'(x) = g(x)f(x)` for a continuous `g`, and `f(0) = 0`, then `f = 0`. (The 4th edition
additionally assumes `f, g ≥ 0`, which is not needed.) -/
theorem problem28_b {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (g x * f x))
    (hg : ∀ x, ContinuousAtPoint g x) (h0 : f 0 = 0) : ∀ x, f x = 0 :=
  _root_.Spivak.Chapter18.problem28_c hd hg h0

end Chapter18
end Fourth
end Spivak
