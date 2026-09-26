/-
# Spivak, *Calculus*, Chapter 18: problems

All 49 problems of Chapter 18 (The Logarithm and Exponential Functions), every part.

Statements use Spivak's notions — derivatives `HasDerivAtPoint` (Chapter 9), integrals
`integral`/`Integrable` (Chapter 13), limits `ApproachesLimit`, `ApproachesAbove`,
`ApproachesAtTop`, `ApproachesAtBot`, `ApproachesInfinityAtTop`, … (Chapter 5), continuity
`ContinuousAtPoint` (Chapter 6).  The functions `Real.exp`, `Real.log`, real powers `x ^ y`,
`Real.sin`, `Real.cos`, `Real.sinh`, … are used freely: by `Chapter18.logS_eq`, `expS_eq`,
`eS_eq`, `rpowS_eq` (and Chapter 15's `sinS_eq`, `cosS_eq`, `piS_eq`) they *are* Spivak's
`log = ∫₁ˣ 1/t`, `exp = log⁻¹`, `e`, `aˣ`, `sin`, `cos`, `π`.  Proofs go through Mathlib via the
bridge lemmas at the top of the file (`approachesLimit_iff`, …, and
`integral_eq_intervalIntegral`: for integrands continuous on `[a, b]` Spivak's Darboux integral is
Mathlib's interval integral).

Contents: 1–2 derivatives and logarithmic differentiation; 3 `∫ f'/f`; 4, 6 graphs, hyperbolic
functions (and the area `t/2` of Figure 10); 5 limits; 7–9 hyperbolic identities, inverses and
integrals; 10–19 growth of `log`/`exp`, `xˣ`, `(1 + 1/x)ˣ → e`, compound interest, `log |x|`;
20–26 differential and integral equations; 27 `f² = ∫ f t/(1+t²)` (full solution family);
28 Gronwall; 29–31 more limits; 32 the classical approach to `e`; 33 Napier's logarithm;
34 `xʸ = yˣ`; 35–36 convexity, AM–GM and Jensen for integrals; 37–39 functional equations;
40–41 all derivatives of `e^{-1/x²}` and `e^{-1/x²} sin(1/x)` vanish at `0`; 42–46 linear
differential equations and `exp` from `f' = f`; 47–48 orders of growth; 49 `log₁₀ 2 ∉ ℚ`.
Corrections to Spivak are marked **Correction to Spivak** in the docstrings.
-/
import SpivakCalculus.Chapter18
import SpivakCalculus.Chapter11Appendix
import SpivakCalculus.Chapter08Problems
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter18

open Set Filter Topology Chapter05 Chapter06 Chapter09 Chapter13 Chapter14

/-! ## Bridges between Spivak's notions and Mathlib's -/

theorem approachesLimit_iff {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔ Tendsto f (𝓝[≠] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun {x} hx hxd => hd x (abs_pos.mpr (sub_ne_zero.mpr hx)) hxd⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hxd => hd (sub_ne_zero.mp (abs_pos.mp hx)) hxd⟩

theorem approachesAbove_iff {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesAbove f a l ↔ Tendsto f (𝓝[>] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq, mem_Ioi]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun {x} hx hxd => hd x (by linarith) ?_⟩
    rwa [abs_of_pos (by linarith)] at hxd
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hxd => hd (by linarith) (by rwa [abs_of_pos hx])⟩

theorem approachesBelow_iff {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesBelow f a l ↔ Tendsto f (𝓝[<] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq, mem_Iio]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun {x} hx hxd => hd x (by linarith) ?_⟩
    rw [abs_of_neg (by linarith)] at hxd; linarith
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hxd => hd (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)⟩

theorem approachesAtTop_iff {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAtTop f l ↔ Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  simp only [Real.dist_eq]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun x hx => hN x (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => hN x hx.le⟩

theorem approachesAtBot_iff {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAtBot f l ↔ Tendsto f atBot (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, eventually_atBot]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N - 1, fun x hx => hN x (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => hN x hx.le⟩

theorem approachesInfinityAtTop_iff {f : ℝ → ℝ} :
    ApproachesInfinityAtTop f ↔ Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h N
    obtain ⟨M, hM⟩ := h N
    exact ⟨M + 1, fun x hx => (hM x (by linarith)).le⟩
  · intro h N
    obtain ⟨M, hM⟩ := h (N + 1)
    exact ⟨M, fun x hx => by linarith [hM x hx.le]⟩

theorem approachesInfinityAbove_iff {f : ℝ → ℝ} {a : ℝ} :
    ApproachesInfinityAbove f a ↔ Tendsto f (𝓝[>] a) atTop := by
  rw [tendsto_atTop]
  constructor
  · intro h N
    obtain ⟨δ, hδ, hd⟩ := h N
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨Ioo a (a + δ), Ioo_mem_nhdsGT (by linarith), fun x hx => (hd x ?_ ?_).le⟩
    · linarith [hx.1]
    · linarith [hx.2]
  · intro h N
    have := h (N + 1)
    rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at this
    obtain ⟨u, hu, hsub⟩ := this
    refine ⟨u - a, by linarith [mem_Ioi.mp hu], fun x hx1 hx2 => ?_⟩
    have : N + 1 ≤ f x := hsub (a := x) (show x ∈ Ioo a u from ⟨by linarith, by linarith⟩)
    linarith

/-! ### Spivak's integral agrees with Mathlib's for continuous integrands -/

theorem lowerSum_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) {P : Finset ℝ}
    (hP : IsPartition P a b) : lowerSum f P = lowerSum g P ∧ upperSum f P = upperSum g P := by
  have himg : ∀ x y, a ≤ x → y ≤ b → f '' Icc x y = g '' Icc x y := fun x y hx hy => by
    apply Set.image_congr
    intro t ht; exact h t ⟨hx.trans ht.1, ht.2.trans hy⟩
  have hS : ∀ x ∈ pts P, x ∈ Icc a b := fun x hx => hP.sub x (mem_pts.mp hx)
  constructor
  · exact chainSum_congr_on (fun x y hx _ hy => by simp only [infOn, himg x y hx hy]) _
      (pts_pairwise P) hS
  · exact chainSum_congr_on (fun x y hx _ hy => by simp only [supOn, himg x y hx hy]) _
      (pts_pairwise P) hS

theorem sums_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) :
    lowerSums f a b = lowerSums g a b ∧ upperSums f a b = upperSums g a b := by
  constructor
  · ext s; constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (lowerSum_congr h hP).1⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (lowerSum_congr h hP).1.symm⟩
  · ext s; constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (lowerSum_congr h hP).2⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (lowerSum_congr h hP).2.symm⟩

/-- Integrability depends only on the values on `[a, b]`. -/
theorem integrable_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x)
    (hf : Integrable f a b) : Integrable g a b := by
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.1; exact ⟨M, fun x hx => (h x hx) ▸ hM x hx⟩
  · rw [← (sums_congr h).1, ← (sums_congr h).2]; exact hf.2

/-- The integral depends only on the values on the interval between the limits. -/
theorem integral_congr_uIcc {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, f x = g x) :
    integral f a b = integral g a b := by
  unfold integral
  split_ifs with h1 h2
  · rw [(sums_congr (fun x hx => h x (Icc_subset_uIcc hx))).1]
  · rw [(sums_congr (fun x hx => h x (Icc_subset_uIcc' hx))).1]
  · rfl

/-- For a function continuous everywhere, Spivak's integral is Mathlib's interval integral. -/
theorem integral_eq_intervalIntegral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    integral f a b = ∫ x in a..b, f x := by
  have hc : Chapter14.Cont f := fun x => Bridge.of_continuousAt hf.continuousAt
  have hD : ∀ x, HasDerivAtPoint (fun y => integral f a y - ∫ t in a..y, f t) x 0 := fun x => by
    have h1 := ftc_global hc a x
    have h2 : HasDerivAtPoint (fun y => ∫ t in a..y, f t) x (f x) :=
      Bridge.of_hasDerivAt (intervalIntegral.integral_hasDerivAt_right
        (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
        hf.continuousAt)
    have := Chapter10.sub_deriv h1 h2
    rwa [sub_self] at this
  have := Chapter11.const_of_deriv_zero hD b a
  simp only [integral_self, intervalIntegral.integral_same, sub_zero] at this
  linarith

/-- For `f` continuous on the interval between `a` and `b`, Spivak's integral is Mathlib's. -/
theorem integral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b)) :
    integral f a b = ∫ x in a..b, f x := by
  set lo := min a b
  set hi := max a b
  have hlh : lo ≤ hi := min_le_max
  have hI : uIcc a b = Icc lo hi := rfl
  rw [hI] at hf
  set F : ℝ → ℝ := fun x => f (max lo (min hi x))
  have hF : Continuous F := by
    have hp : Continuous fun x => max lo (min hi x) := continuous_const.max (continuous_const.min continuous_id)
    refine hf.comp_continuous hp (fun x => ⟨le_max_left _ _, max_le hlh (min_le_left _ _)⟩)
  have heq : ∀ x ∈ uIcc a b, F x = f x := fun x hx => by
    rw [hI] at hx
    simp only [F, min_eq_right hx.2, max_eq_right hx.1]
  rw [← integral_congr_uIcc heq, integral_eq_intervalIntegral_of_continuous hF,
    intervalIntegral.integral_congr heq]

/-! ## Problem 1 -/

open Real in
/-- The derivative of `f(x)^{g(x)}` for `f(x) > 0`, in the form `f^g · (g' log f + g f'/f)`. -/
theorem p1_rpow {f g : ℝ → ℝ} {x f' g' : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hx : 0 < f x) :
    HasDerivAt (fun x => f x ^ g x) (f x ^ g x * (g' * Real.log (f x) + g x * f' / f x)) x := by
  refine (hf.rpow hg hx).congr_deriv ?_
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  ring

/-- Problem 1(i): `(e^{e^{eˣ}})' = e^{e^{eˣ}} e^{eˣ} eˣ`. -/
theorem problem1_i (x : ℝ) :
    HasDerivAtPoint (fun x => Real.exp (Real.exp (Real.exp x))) x
      (Real.exp (Real.exp (Real.exp x)) * Real.exp (Real.exp x) * Real.exp x) := by
  apply Bridge.of_hasDerivAt
  have := ((Real.hasDerivAt_exp x).exp).exp
  exact this.congr_deriv (by ring)

/-- Problem 1(ii): the derivative of `log(1 + log(1 + log(1 + e^{1 + e^{1+x}})))`. -/
theorem problem1_ii (x : ℝ) :
    HasDerivAtPoint (fun x => Real.log (1 + Real.log (1 + Real.log (1 + Real.exp (1 + Real.exp (1 + x))))))
      x (Real.exp (1 + Real.exp (1 + x)) * Real.exp (1 + x) /
        ((1 + Real.log (1 + Real.log (1 + Real.exp (1 + Real.exp (1 + x))))) *
          (1 + Real.log (1 + Real.exp (1 + Real.exp (1 + x)))) *
          (1 + Real.exp (1 + Real.exp (1 + x))))) := by
  apply Bridge.of_hasDerivAt
  have hA : 0 < Real.exp (1 + Real.exp (1 + x)) := Real.exp_pos _
  have hB : 0 < Real.log (1 + Real.exp (1 + Real.exp (1 + x))) := Real.log_pos (by linarith)
  have hC : 0 < Real.log (1 + Real.log (1 + Real.exp (1 + Real.exp (1 + x)))) :=
    Real.log_pos (by linarith)
  have h1 : HasDerivAt (fun x => 1 + Real.exp (1 + Real.exp (1 + x)))
      (Real.exp (1 + Real.exp (1 + x)) * Real.exp (1 + x)) x := by
    have := (((hasDerivAt_id' x).const_add 1).exp.const_add 1).exp.const_add 1
    exact this.congr_deriv (by ring)
  have h2 := h1.log (by positivity)
  have h3 := (h2.const_add 1).log (by positivity)
  have h4 := (h3.const_add 1).log (by positivity)
  refine h4.congr_deriv ?_
  field_simp

/-- Problem 1(iii): `((sin x)^{sin(sin x)})' = (sin x)^{sin(sin x)} (cos(sin x) cos x log(sin x) +
sin(sin x) cos x / sin x)` wherever `sin x > 0`. -/
theorem problem1_iii {x : ℝ} (hx : 0 < Real.sin x) :
    HasDerivAtPoint (fun x => Real.sin x ^ Real.sin (Real.sin x)) x
      (Real.sin x ^ Real.sin (Real.sin x) *
        (Real.cos (Real.sin x) * Real.cos x * Real.log (Real.sin x) +
          Real.sin (Real.sin x) * Real.cos x / Real.sin x)) :=
  Bridge.of_hasDerivAt (p1_rpow (Real.hasDerivAt_sin x) (Real.hasDerivAt_sin x).sin hx)

/-- Problem 1(iv): `(e^{∫₀ˣ e^{-t²} dt})' = e^{∫₀ˣ e^{-t²} dt} · e^{-x²}` (Chapter 13 integral). -/
theorem problem1_iv (x : ℝ) :
    HasDerivAtPoint (fun x => Real.exp (integral (fun t => Real.exp (-t ^ 2)) 0 x)) x
      (Real.exp (integral (fun t => Real.exp (-t ^ 2)) 0 x) * Real.exp (-x ^ 2)) := by
  have hc : Chapter14.Cont (fun t => Real.exp (-t ^ 2)) := fun t =>
    Bridge.of_continuousAt (by fun_prop)
  have h := Chapter10.theorem9 (ftc_global hc 0 x)
    (Bridge.of_hasDerivAt (Real.hasDerivAt_exp (integral (fun t => Real.exp (-t ^ 2)) 0 x)))
  simp only [Function.comp_def] at h
  convert h using 1

/-- Problem 1(v): `f(x) = sin x^{sin x^{sin x}}`, which (by Spivak's convention `a^{b^c} = a^{(b^c)}`
and his answer on p. 636) means `(sin x)^{((sin x)^{sin x})}`; wherever `sin x > 0`,
`f'(x) = f(x) [(sin x)^{sin x} (cos x log(sin x) + sin x cos x / sin x) log(sin x) +
(sin x)^{sin x} cos x / sin x]`. -/
theorem problem1_v {x : ℝ} (hx : 0 < Real.sin x) :
    HasDerivAtPoint (fun x => Real.sin x ^ (Real.sin x ^ Real.sin x)) x
      (Real.sin x ^ (Real.sin x ^ Real.sin x) *
        (Real.sin x ^ Real.sin x * (Real.cos x * Real.log (Real.sin x) +
            Real.sin x * Real.cos x / Real.sin x) * Real.log (Real.sin x) +
          Real.sin x ^ Real.sin x * Real.cos x / Real.sin x)) := by
  apply Bridge.of_hasDerivAt
  have hu := p1_rpow (Real.hasDerivAt_sin x) (Real.hasDerivAt_sin x) hx
  exact p1_rpow (Real.hasDerivAt_sin x) hu hx

/-- Problem 1(v), an alternative (not Spivak's) reading `sin(x^{sin(x^{sin x})})`, for `x > 0`.
(Kept from an earlier OCR-based reading; Spivak's answer shows the intended function is
`(sin x)^{(sin x)^{sin x}}`, `problem1_v`.) -/
theorem problem1_v_sin_reading {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => Real.sin (x ^ Real.sin (x ^ Real.sin x))) x
      (Real.cos (x ^ Real.sin (x ^ Real.sin x)) *
        (x ^ Real.sin (x ^ Real.sin x) *
          (Real.cos (x ^ Real.sin x) * (x ^ Real.sin x * (Real.cos x * Real.log x +
            Real.sin x * 1 / x)) * Real.log x + Real.sin (x ^ Real.sin x) * 1 / x))) := by
  apply Bridge.of_hasDerivAt
  have hu := p1_rpow (hasDerivAt_id' x) (Real.hasDerivAt_sin x) hx
  have hv := p1_rpow (hasDerivAt_id' x) hu.sin hx
  exact hv.sin

/-- Problem 1(vi): `f(x) = log_{eˣ}(sin x) = log(sin x)/x`, with
`f'(x) = (x cos x / sin x - log(sin x)) / x²` where `sin x > 0`, `x ≠ 0`. -/
theorem problem1_vi {x : ℝ} (hx : 0 < Real.sin x) (hx0 : x ≠ 0) :
    HasDerivAtPoint (fun x => Real.logb (Real.exp x) (Real.sin x)) x
      ((x * Real.cos x / Real.sin x - Real.log (Real.sin x)) / x ^ 2) := by
  have e : (fun x => Real.logb (Real.exp x) (Real.sin x)) = fun x => Real.log (Real.sin x) / x := by
    funext y; simp [Real.logb, Real.log_exp]
  rw [e]
  apply Bridge.of_hasDerivAt
  refine (((Real.hasDerivAt_sin x).log hx.ne').div (hasDerivAt_id' x) hx0).congr_deriv ?_
  field_simp

/-- Problem 1(vii): `f(x) = (arcsin(x / sin x))^{log(sin eˣ)}` is defined nowhere, since
`|x / sin x| > 1` whenever `sin x ≠ 0` (and `x / sin x` is meaningless when `sin x = 0`), so
there is nothing to differentiate.
**Correction to Spivak:** as printed the function has empty domain (`|sin x| < |x|` for `x ≠ 0`).
**Correction to Spivak (answer section):** p. 636 nevertheless prints a derivative formula for
this function (containing `√(1 - (x/sin x)²)`, which is never real); the formula is purely
formal, and there is no point at which it can be asserted. -/
theorem problem1_vii (x : ℝ) (hx : Real.sin x ≠ 0) : 1 < |x / Real.sin x| := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have := Real.abs_sin_lt_abs hx0
  rw [abs_div, one_lt_div (abs_pos.mpr hx)]
  exact this

/-- Problem 1(viii): `f(x) = (log(3 + e⁴)) e^{4x} + (arcsin x)^{log 3}` — the first term is the
constant `log(3 + e⁴)` *times* `e^{4x}` (as printed; not a power). On `(0, 1)`,
`f'(x) = 4 log(3 + e⁴) e^{4x} + log 3 · (arcsin x)^{log 3 - 1}/√(1 - x²)`. -/
theorem problem1_viii {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAtPoint (fun x => Real.log (3 + Real.exp 4) * Real.exp (4 * x) +
        Real.arcsin x ^ Real.log 3) x
      (Real.log (3 + Real.exp 4) * (4 * Real.exp (4 * x)) +
        Real.log 3 * Real.arcsin x ^ (Real.log 3 - 1) / Real.sqrt (1 - x ^ 2)) := by
  apply Bridge.of_hasDerivAt
  have h1 := ((hasDerivAt_id' x).const_mul 4).exp.const_mul (Real.log (3 + Real.exp 4))
  have ha : 0 < Real.arcsin x := Real.arcsin_pos.mpr hx0
  have h2 := (Real.hasDerivAt_arcsin (by linarith) hx1.ne).rpow_const (p := Real.log 3)
    (Or.inl ha.ne')
  refine (h1.add h2).congr_deriv ?_
  ring

/-- Problem 1(ix): `((log x)^{log x})' = (log x)^{log x} (log(log x) + 1)/x` for `x > 1`. -/
theorem problem1_ix {x : ℝ} (hx : 1 < x) :
    HasDerivAtPoint (fun x => Real.log x ^ Real.log x) x
      (Real.log x ^ Real.log x * (Real.log (Real.log x) + 1) / x) := by
  apply Bridge.of_hasDerivAt
  have hl : 0 < Real.log x := Real.log_pos hx
  have hd := Real.hasDerivAt_log (show x ≠ 0 by linarith)
  refine (p1_rpow hd hd hl).congr_deriv ?_
  field_simp

/-- Problem 1(x): `(xˣ)' = xˣ (log x + 1)` for `x > 0`. -/
theorem problem1_x {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => x ^ x) x (x ^ x * (Real.log x + 1)) := by
  apply Bridge.of_hasDerivAt
  refine (p1_rpow (hasDerivAt_id' x) (hasDerivAt_id' x) hx).congr_deriv ?_
  field_simp

/-- Problem 1(x) is printed as `f(x) = xˣ` (`problem1_x`); this is the extra variant `x^{(xˣ)}`:
`(x^{xˣ})' = x^{xˣ} (xˣ (log x + 1) log x + xˣ / x)` for `x > 0`. -/
theorem problem1_x' {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => x ^ (x ^ x)) x
      (x ^ (x ^ x) * (x ^ x * (Real.log x + 1) * Real.log x + x ^ x / x)) := by
  apply Bridge.of_hasDerivAt
  have hu : HasDerivAt (fun x => x ^ x) (x ^ x * (Real.log x + 1)) x := by
    refine (p1_rpow (hasDerivAt_id' x) (hasDerivAt_id' x) hx).congr_deriv ?_
    field_simp
  refine (p1_rpow (hasDerivAt_id' x) hu hx).congr_deriv ?_
  ring


/-! ## Problem 2: logarithmic differentiation -/

/-- Problem 2(a): the derivative of `log f` is `f'/f` (where `f > 0`). -/
theorem problem2_a {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAtPoint f x d) (hx : 0 < f x) :
    HasDerivAtPoint (fun x => Real.log (f x)) x (d / f x) :=
  Bridge.of_hasDerivAt ((Bridge.to_hasDerivAt hf).log hx.ne')

/-- Problem 2(b)(i): `f(x) = (1 + x)(1 + e^{x²})`; `f'(x) = f(x)(1/(1+x) + 2x e^{x²}/(1 + e^{x²}))`
for `x ≠ -1`, i.e. `f'(x) = (1 + e^{x²}) + 2x(1 + x)e^{x²}` (valid for all `x`). -/
theorem problem2_b_i (x : ℝ) :
    HasDerivAtPoint (fun x => (1 + x) * (1 + Real.exp (x ^ 2))) x
      ((1 + Real.exp (x ^ 2)) + 2 * x * (1 + x) * Real.exp (x ^ 2)) ∧
    (x ≠ -1 → (1 + Real.exp (x ^ 2)) + 2 * x * (1 + x) * Real.exp (x ^ 2) =
      (1 + x) * (1 + Real.exp (x ^ 2)) *
        (1 / (1 + x) + 2 * x * Real.exp (x ^ 2) / (1 + Real.exp (x ^ 2)))) := by
  refine ⟨Bridge.of_hasDerivAt ?_, fun hx => ?_⟩
  · have h := ((hasDerivAt_id' x).const_add 1).mul (((hasDerivAt_pow 2 x).exp).const_add 1)
    refine h.congr_deriv ?_
    push_cast; ring
  · have h1 : 1 + x ≠ 0 := fun h => hx (by linarith)
    have h2 : 1 + Real.exp (x ^ 2) ≠ 0 := by positivity
    field_simp

/-- Problem 2(b)(ii): `f(x) = (3 - x)^{1/3} x² / ((1 - x)(3 + x)^{2/3})`; for `-3 < x < 3`,
`x ≠ 0, 1`: `f'(x) = f(x) (-1/(3(3 - x)) + 2/x + 1/(1 - x) - 2/(3(3 + x)))`. -/
theorem problem2_b_ii {x : ℝ} (h3 : -3 < x) (h3' : x < 3) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    HasDerivAtPoint (fun x => (3 - x) ^ ((1:ℝ) / 3) * x ^ 2 / ((1 - x) * (3 + x) ^ ((2:ℝ) / 3))) x
      ((3 - x) ^ ((1:ℝ) / 3) * x ^ 2 / ((1 - x) * (3 + x) ^ ((2:ℝ) / 3)) *
        (-1 / (3 * (3 - x)) + 2 / x + 1 / (1 - x) - 2 / (3 * (3 + x)))) := by
  apply Bridge.of_hasDerivAt
  have ha : 0 < 3 - x := by linarith
  have hb : 0 < 3 + x := by linarith
  have hc : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hA := ((hasDerivAt_id' x).const_sub 3).rpow_const (p := (1:ℝ) / 3) (Or.inl ha.ne')
  have hB := ((hasDerivAt_id' x).const_add 3).rpow_const (p := (2:ℝ) / 3) (Or.inl hb.ne')
  have hnum : HasDerivAt (fun y => (3 - y) ^ ((1:ℝ) / 3) * y ^ 2) _ x :=
    hA.mul (hasDerivAt_pow 2 x)
  have hden : HasDerivAt (fun y => (1 - y) * (3 + y) ^ ((2:ℝ) / 3)) _ x :=
    ((hasDerivAt_id' x).const_sub 1).mul hB
  have hpa : 0 < (3 - x) ^ ((1:ℝ) / 3) := Real.rpow_pos_of_pos ha _
  have hpb : 0 < (3 + x) ^ ((2:ℝ) / 3) := Real.rpow_pos_of_pos hb _
  refine (hnum.div hden (mul_ne_zero hc hpb.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one ha.ne', Real.rpow_sub_one hb.ne']
  field_simp
  ring

/-- Problem 2(b)(iii): `f(x) = (sin x)^{cos x} + (cos x)^{sin x}` where `sin x, cos x > 0`:
`f'(x) = (sin x)^{cos x}(-sin x log sin x + cos² x / sin x) +
(cos x)^{sin x}(cos x log cos x - sin² x / cos x)`. -/
theorem problem2_b_iii {x : ℝ} (hs : 0 < Real.sin x) (hc : 0 < Real.cos x) :
    HasDerivAtPoint (fun x => Real.sin x ^ Real.cos x + Real.cos x ^ Real.sin x) x
      (Real.sin x ^ Real.cos x * (-Real.sin x * Real.log (Real.sin x) +
          Real.cos x ^ 2 / Real.sin x) +
        Real.cos x ^ Real.sin x * (Real.cos x * Real.log (Real.cos x) -
          Real.sin x ^ 2 / Real.cos x)) := by
  apply Bridge.of_hasDerivAt
  refine ((p1_rpow (Real.hasDerivAt_sin x) (Real.hasDerivAt_cos x) hs).add
    (p1_rpow (Real.hasDerivAt_cos x) (Real.hasDerivAt_sin x) hc)).congr_deriv ?_
  ring

/-- Problem 2(b)(iv): `f(x) = (eˣ - e⁻ˣ)/(e^{2x}(1 + x³))`; for `x ≠ 0, -1`:
`f'(x) = f(x) ((eˣ + e⁻ˣ)/(eˣ - e⁻ˣ) - 2 - 3x²/(1 + x³))`. -/
theorem problem2_b_iv {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ -1) :
    HasDerivAtPoint (fun x => (Real.exp x - Real.exp (-x)) / (Real.exp (2 * x) * (1 + x ^ 3))) x
      ((Real.exp x - Real.exp (-x)) / (Real.exp (2 * x) * (1 + x ^ 3)) *
        ((Real.exp x + Real.exp (-x)) / (Real.exp x - Real.exp (-x)) - 2 -
          3 * x ^ 2 / (1 + x ^ 3))) := by
  apply Bridge.of_hasDerivAt
  have hc : 1 + x ^ 3 ≠ 0 := by
    intro h
    have : (x + 1) * (x ^ 2 - x + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linarith)
    · nlinarith [sq_nonneg (x - 1 / 2)]
  have hd : Real.exp x - Real.exp (-x) ≠ 0 := by
    intro h
    have := Real.exp_injective (sub_eq_zero.mp h)
    exact h0 (by linarith)
  have hnum : HasDerivAt (fun y => Real.exp y - Real.exp (-y)) _ x :=
    (Real.hasDerivAt_exp x).sub ((hasDerivAt_neg' x).exp)
  have hden : HasDerivAt (fun y => Real.exp (2 * y) * (1 + y ^ 3)) _ x :=
    (((hasDerivAt_id' x).const_mul 2).exp).mul ((hasDerivAt_pow 3 x).const_add 1)
  refine (hnum.div hden (mul_ne_zero (Real.exp_pos _).ne' hc)).congr_deriv ?_
  field_simp
  ring

/-! ## Problem 3 -/

/-- Problem 3: `∫ₐᵇ f'/f = log f(b) - log f(a)` for `f > 0` on `[a, b]` (with `f'` continuous). -/
theorem problem3 {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x ∈ uIcc a b, HasDerivAtPoint f x (f' x))
    (hc : ContinuousOn f' (uIcc a b)) (hpos : ∀ x ∈ uIcc a b, 0 < f x) :
    integral (fun t => f' t / f t) a b = Real.log (f b) - Real.log (f a) := by
  have hfc : ContinuousOn f (uIcc a b) := fun x hx =>
    (Bridge.to_hasDerivAt (hd x hx)).continuousAt.continuousWithinAt
  have hq : ContinuousOn (fun t => f' t / f t) (uIcc a b) :=
    hc.div hfc (fun x hx => (hpos x hx).ne')
  rw [integral_eq_intervalIntegral hq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (Bridge.to_hasDerivAt (hd x hx)).log (hpos x hx).ne')
    (hq.intervalIntegrable)


/-! ## Problem 4: graphs -/

/-- Problem 4(a): `f(x) = e^{x+1} = e · eˣ` — the graph of `exp` shifted one unit left: positive,
strictly increasing, `f(-1) = 1`, `f → 0` as `x → -∞` and `f → ∞` as `x → ∞`. -/
theorem problem4_a :
    (∀ x, Real.exp (x + 1) = Real.exp 1 * Real.exp x) ∧ StrictMono (fun x => Real.exp (x + 1)) ∧
    (∀ x, 0 < Real.exp (x + 1)) ∧ Real.exp (-1 + 1) = 1 ∧
    ApproachesAtBot (fun x => Real.exp (x + 1)) 0 ∧
    ApproachesInfinityAtTop (fun x => Real.exp (x + 1)) := by
  refine ⟨fun x => by rw [add_comm, Real.exp_add], fun x y h => Real.exp_lt_exp.mpr (by linarith),
    fun x => Real.exp_pos _, by simp, ?_, ?_⟩
  · rw [approachesAtBot_iff]
    exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)
  · rw [approachesInfinityAtTop_iff]
    exact Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)

/-- Problem 4(b): `f(x) = e^{sin x}`: `2π`-periodic, `f' = cos · f`, with values between
`e⁻¹` (attained at `3π/2`) and `e` (attained at `π/2`). -/
theorem problem4_b :
    (∀ x, Real.exp (Real.sin (x + 2 * Real.pi)) = Real.exp (Real.sin x)) ∧
    (∀ x, HasDerivAtPoint (fun x => Real.exp (Real.sin x)) x (Real.cos x * Real.exp (Real.sin x))) ∧
    (∀ x, Real.exp (-1) ≤ Real.exp (Real.sin x) ∧ Real.exp (Real.sin x) ≤ Real.exp 1) ∧
    Real.exp (Real.sin (Real.pi / 2)) = Real.exp 1 ∧
    Real.exp (Real.sin (3 * Real.pi / 2)) = Real.exp (-1) := by
  refine ⟨fun x => by rw [Real.sin_add_two_pi], fun x => ?_, fun x => ⟨?_, ?_⟩, by simp, ?_⟩
  · exact Bridge.of_hasDerivAt (((Real.hasDerivAt_sin x).exp).congr_deriv (by ring))
  · exact Real.exp_le_exp.mpr (Real.neg_one_le_sin x)
  · exact Real.exp_le_exp.mpr (Real.sin_le_one x)
  · congr 1
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-- Problem 4(c): `f(x) = eˣ + e⁻ˣ` (`= 2 cosh x`): even, `f ≥ 2` with equality only at `0`,
strictly decreasing on `(-∞, 0]` and strictly increasing on `[0, ∞)`; its graph lies above those
of `exp` and `1/exp`, and is asymptotic to `exp` as `x → ∞`. -/
theorem problem4_c :
    (∀ x, Real.exp (-x) + Real.exp (-(-x)) = Real.exp x + Real.exp (-x)) ∧
    (∀ x, 2 ≤ Real.exp x + Real.exp (-x)) ∧ (∀ x, Real.exp x + Real.exp (-x) = 2 ↔ x = 0) ∧
    StrictAntiOn (fun x => Real.exp x + Real.exp (-x)) (Iic 0) ∧
    StrictMonoOn (fun x => Real.exp x + Real.exp (-x)) (Ici 0) ∧
    (∀ x, Real.exp x < Real.exp x + Real.exp (-x) ∧ 1 / Real.exp x < Real.exp x + Real.exp (-x)) ∧
    ApproachesAtTop (fun x => (Real.exp x + Real.exp (-x)) - Real.exp x) 0 := by
  have hc : ∀ x, Real.exp x + Real.exp (-x) = 2 * Real.cosh x := fun x => by
    rw [Real.cosh_eq]; ring
  refine ⟨fun x => by rw [neg_neg]; ring, fun x => ?_, fun x => ?_, ?_, ?_, fun x => ⟨?_, ?_⟩, ?_⟩
  · rw [hc]; linarith [Real.one_le_cosh x]
  · rw [hc]; constructor
    · intro h
      by_contra hx
      have := Real.cosh_lt_cosh.mpr (show |(0:ℝ)| < |x| by simpa using hx)
      rw [Real.cosh_zero] at this; linarith
    · rintro rfl; simp
  · intro x hx y hy hxy
    simp only [hc]
    have := Real.cosh_lt_cosh.mpr (show |y| < |x| by
      rw [abs_of_nonpos (show x ≤ 0 from hx), abs_of_nonpos (show y ≤ 0 from hy)]; linarith)
    linarith
  · intro x hx y hy hxy
    simp only [hc]
    have := Real.cosh_lt_cosh.mpr (show |x| < |y| by
      rw [abs_of_nonneg (show (0:ℝ) ≤ x from hx), abs_of_nonneg (show (0:ℝ) ≤ y from hy)]; linarith)
    linarith
  · linarith [Real.exp_pos (-x)]
  · rw [one_div, ← Real.exp_neg]; linarith [Real.exp_pos x]
  · rw [approachesAtTop_iff]
    simp only [add_sub_cancel_left]
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- Problem 4(d): `f(x) = eˣ - e⁻ˣ` (`= 2 sinh x`): odd, strictly increasing (`f' = eˣ + e⁻ˣ > 0`),
`f(0) = 0`, below the graph of `exp` and asymptotic to it as `x → ∞`. -/
theorem problem4_d :
    (∀ x, Real.exp (-x) - Real.exp (-(-x)) = -(Real.exp x - Real.exp (-x))) ∧
    (∀ x, HasDerivAtPoint (fun x => Real.exp x - Real.exp (-x)) x (Real.exp x + Real.exp (-x))) ∧
    StrictMono (fun x => Real.exp x - Real.exp (-x)) ∧ Real.exp 0 - Real.exp (-0) = 0 ∧
    (∀ x, Real.exp x - Real.exp (-x) < Real.exp x) ∧
    ApproachesAtTop (fun x => Real.exp x - (Real.exp x - Real.exp (-x))) 0 := by
  refine ⟨fun x => by rw [neg_neg]; ring, fun x => ?_, fun x y h => ?_, by simp,
    fun x => by linarith [Real.exp_pos (-x)], ?_⟩
  · exact Bridge.of_hasDerivAt
      (((Real.hasDerivAt_exp x).sub ((hasDerivAt_neg' x).exp)).congr_deriv (by ring))
  · have h1 := Real.exp_lt_exp.mpr h
    have h2 := Real.exp_lt_exp.mpr (show -y < -x by linarith)
    show Real.exp x - Real.exp (-x) < Real.exp y - Real.exp (-y)
    linarith
  · rw [approachesAtTop_iff]
    simp only [sub_sub_cancel]
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- Problem 4(e): `f(x) = (eˣ - e⁻ˣ)/(eˣ + e⁻ˣ) = (e^{2x} - 1)/(e^{2x} + 1) = 1 - 2/(e^{2x} + 1)`
(`= tanh x`): odd, strictly increasing, `|f| < 1`, `f → 1` as `x → ∞` and `f → -1` as `x → -∞`. -/
theorem problem4_e :
    (∀ x, (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
        (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) ∧
      (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) = 1 - 2 / (Real.exp (2 * x) + 1)) ∧
    (∀ x, (Real.exp (-x) - Real.exp (-(-x))) / (Real.exp (-x) + Real.exp (-(-x))) =
      -((Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)))) ∧
    StrictMono (fun x => (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) ∧
    (∀ x, |(Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))| < 1) ∧
    ApproachesAtTop (fun x => (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) 1 ∧
    ApproachesAtBot (fun x => (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) (-1) := by
  have key : ∀ x, (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
      1 - 2 / (Real.exp (2 * x) + 1) := fun x => by
    have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
    rw [Real.exp_neg, h2]
    have := Real.exp_pos x
    field_simp
    ring
  have hfun : (fun x => (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) =
      fun x => 1 - 2 / (Real.exp (2 * x) + 1) := funext key
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ?_, ?_, fun x => ?_, ?_, ?_⟩
  · rw [key]; have := Real.exp_pos (2 * x); field_simp; ring
  · have := Real.exp_pos (2 * x); field_simp; ring
  · rw [neg_neg]; ring
  · rw [hfun]
    intro x y h
    have := Real.exp_lt_exp.mpr (show 2 * x < 2 * y by linarith)
    have hx := Real.exp_pos (2 * x)
    show 1 - 2 / (Real.exp (2 * x) + 1) < 1 - 2 / (Real.exp (2 * y) + 1)
    have : 2 / (Real.exp (2 * y) + 1) < 2 / (Real.exp (2 * x) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    linarith
  · rw [key, abs_lt]
    have hx := Real.exp_pos (2 * x)
    have h1 : 0 < 2 / (Real.exp (2 * x) + 1) := by positivity
    have h2 : 2 / (Real.exp (2 * x) + 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    constructor <;> linarith
  · rw [approachesAtTop_iff, hfun]
    have : Tendsto (fun x => Real.exp (2 * x) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
    have h2 := (this.inv_tendsto_atTop).const_mul 2
    simpa [div_eq_mul_inv] using h2.const_sub 1
  · rw [approachesAtBot_iff, hfun]
    have : Tendsto (fun x => Real.exp (2 * x) + 1) atBot (𝓝 (0 + 1)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)).add_const 1
    have h2 := (this.inv₀ (by norm_num)).const_mul 2
    have h3 := h2.const_sub 1
    norm_num at h3
    simpa [div_eq_mul_inv] using h3

/-! ## Problem 5: limits -/

/-- A limit at `0` from a linear error bound. -/
theorem p5_lim {g : ℝ → ℝ} {l δ₀ C : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ x, 0 < |x| → |x| < δ₀ → |g x - l| ≤ C * |x|) : ApproachesLimit g 0 l := by
  intro ε hε
  refine ⟨min δ₀ (ε / (|C| + 1)), by positivity, fun x hx hxd => ?_⟩
  rw [sub_zero] at hx hxd
  have h1 := h x hx (lt_of_lt_of_le hxd (min_le_left _ _))
  have h2 : |x| < ε / (|C| + 1) := lt_of_lt_of_le hxd (min_le_right _ _)
  have h3 : C * |x| ≤ |C| * |x| := mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg x)
  have h4 : |C| * |x| < ε := by
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg C]
  linarith

/-- `|eˣ - (1 + x + x²/2 + x³/6)| ≤ |x|⁴` for `|x| ≤ 1`. -/
theorem p5_exp {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 := by
  have := Real.exp_bound hx (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  calc |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)|
      = |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| := rfl
    _ ≤ |x| ^ 4 * (5 / 96) := by convert this using 3
    _ ≤ |x| ^ 4 := by nlinarith [pow_nonneg (abs_nonneg x) 4]

/-- `|log(1 + x) - (x - x²/2 + x³/3)| ≤ 2|x|⁴` for `|x| ≤ 1/2`. -/
theorem p5_log {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * |x| ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  norm_num at h
  have e : Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      -x + x ^ 2 / 2 + -x ^ 3 / 3 + Real.log (1 + x) := by ring
  rw [e]
  have hd : 1 / 2 ≤ 1 - |x| := by linarith
  calc _ ≤ |x| ^ 4 / (1 - |x|) := by convert h using 3 <;> ring
    _ ≤ |x| ^ 4 / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
    _ = 2 * |x| ^ 4 := by ring

theorem p5_pow_le {x : ℝ} (hx : |x| ≤ 1) {k : ℕ} (hk : 1 ≤ k) : |x| ^ k ≤ |x| := by
  calc |x| ^ k ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg x) hx hk
    _ = |x| := pow_one _

/-- Problem 5(i): `lim_{x→0} (eˣ - 1 - x - x²/2)/x² = 0`. -/
theorem problem5_i :
    ApproachesLimit (fun x => (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 2) 0 0 := by
  refine p5_lim (δ₀ := 1) (C := 2) one_pos fun x hx hx1 => ?_
  have hx0 : x ≠ 0 := abs_pos.mp hx
  have e : (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 2 - 0 =
      x / 6 + (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x ^ 2 := by
    field_simp; ring
  rw [e]
  have hb := p5_exp hx1.le
  have hx2 : 0 < |x| ^ 2 := by positivity
  calc _ ≤ |x / 6| + |(Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x ^ 2| := abs_add_le _ _
    _ ≤ |x| / 6 + |x| ^ 2 := by
        rw [abs_div, abs_div, abs_pow]
        gcongr
        · norm_num
        · rw [div_le_iff₀ hx2]; calc _ ≤ |x| ^ 4 := hb
            _ = |x| ^ 2 * |x| ^ 2 := by ring
    _ ≤ 2 * |x| := by nlinarith [p5_pow_le hx1.le (k := 2) (by norm_num), abs_nonneg x]

/-- Problem 5(ii): `lim_{x→0} (eˣ - 1 - x - x²/2 - x³/6)/x³ = 0`. -/
theorem problem5_ii :
    ApproachesLimit (fun x => (Real.exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6) / x ^ 3) 0 0 := by
  refine p5_lim (δ₀ := 1) (C := 1) one_pos fun x hx hx1 => ?_
  have hx3 : 0 < |x| ^ 3 := by positivity
  have hb := p5_exp hx1.le
  rw [sub_zero, abs_div, abs_pow, div_le_iff₀ hx3]
  calc _ = |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| := by ring_nf
    _ ≤ |x| ^ 4 := hb
    _ = 1 * |x| * |x| ^ 3 := by ring

/-- Problem 5(iii): `lim_{x→0} (eˣ - 1 - x - x²/2)/x³ = 1/6`. -/
theorem problem5_iii :
    ApproachesLimit (fun x => (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3) 0 (1 / 6) := by
  refine p5_lim (δ₀ := 1) (C := 1) one_pos fun x hx hx1 => ?_
  have hx0 : x ≠ 0 := abs_pos.mp hx
  have hx3 : 0 < |x| ^ 3 := by positivity
  have hb := p5_exp hx1.le
  have e : (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 3 - 1 / 6 =
      (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x ^ 3 := by field_simp; ring
  rw [e, abs_div, abs_pow, div_le_iff₀ hx3]
  calc _ ≤ |x| ^ 4 := hb
    _ = 1 * |x| * |x| ^ 3 := by ring

/-- Problem 5(iv): `lim_{x→0} (log(1 + x) - x + x²/2)/x² = 0`. -/
theorem problem5_iv :
    ApproachesLimit (fun x => (Real.log (1 + x) - x + x ^ 2 / 2) / x ^ 2) 0 0 := by
  refine p5_lim (δ₀ := 1 / 2) (C := 2) (by norm_num) fun x hx hx1 => ?_
  have hx0 : x ≠ 0 := abs_pos.mp hx
  have hb := p5_log hx1.le
  have e : (Real.log (1 + x) - x + x ^ 2 / 2) / x ^ 2 - 0 =
      x / 3 + (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) / x ^ 2 := by field_simp; ring
  rw [e]
  have hx2 : 0 < |x| ^ 2 := by positivity
  have hx1' : |x| ≤ 1 := by linarith
  calc _ ≤ |x / 3| + |(Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) / x ^ 2| := abs_add_le _ _
    _ ≤ |x| / 3 + 2 * |x| ^ 2 := by
        rw [abs_div, abs_div, abs_pow]
        gcongr
        · norm_num
        · rw [div_le_iff₀ hx2]; calc _ ≤ 2 * |x| ^ 4 := hb
            _ = 2 * |x| ^ 2 * |x| ^ 2 := by ring
    _ ≤ 2 * |x| := by nlinarith [abs_nonneg x]

/-- Problem 5(v): `lim_{x→0} (log(1 + x) - x + x²/2)/x³ = 1/3`. -/
theorem problem5_v :
    ApproachesLimit (fun x => (Real.log (1 + x) - x + x ^ 2 / 2) / x ^ 3) 0 (1 / 3) := by
  refine p5_lim (δ₀ := 1 / 2) (C := 2) (by norm_num) fun x hx hx1 => ?_
  have hx0 : x ≠ 0 := abs_pos.mp hx
  have hx3 : 0 < |x| ^ 3 := by positivity
  have hb := p5_log hx1.le
  have e : (Real.log (1 + x) - x + x ^ 2 / 2) / x ^ 3 - 1 / 3 =
      (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) / x ^ 3 := by field_simp; ring
  rw [e, abs_div, abs_pow, div_le_iff₀ hx3]
  calc _ ≤ 2 * |x| ^ 4 := hb
    _ = 2 * |x| * |x| ^ 3 := by ring

/-- Problem 5(vi): `lim_{x→0} (log(1 + x) - x + x²/2 - x³/3)/x³ = 0`. -/
theorem problem5_vi :
    ApproachesLimit (fun x => (Real.log (1 + x) - x + x ^ 2 / 2 - x ^ 3 / 3) / x ^ 3) 0 0 := by
  refine p5_lim (δ₀ := 1 / 2) (C := 2) (by norm_num) fun x hx hx1 => ?_
  have hx3 : 0 < |x| ^ 3 := by positivity
  have hb := p5_log hx1.le
  rw [sub_zero, abs_div, abs_pow, div_le_iff₀ hx3]
  calc _ = |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| := by ring_nf
    _ ≤ 2 * |x| ^ 4 := hb
    _ = 2 * |x| * |x| ^ 3 := by ring


/-! ## Problem 6: the hyperbolic functions -/

theorem p6_tanh_formula (x : ℝ) :
    Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have : 0 < Real.exp x + Real.exp (-x) := by positivity
  field_simp

/-- Problem 6 (definitions): Mathlib's `sinh`, `cosh`, `tanh` are Spivak's
`sinh x = (eˣ - e⁻ˣ)/2`, `cosh x = (eˣ + e⁻ˣ)/2`,
`tanh x = (eˣ - e⁻ˣ)/(eˣ + e⁻ˣ) = 1 - 2/(e^{2x} + 1)`. -/
theorem problem6_defs (x : ℝ) :
    Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 ∧
    Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 ∧
    Real.tanh x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) ∧
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  refine ⟨Real.sinh_eq x, Real.cosh_eq x, p6_tanh_formula x, ?_⟩
  rw [p6_tanh_formula, (problem4_e.1 x).1, (problem4_e.1 x).2]

/-- Problem 6 (graphs of `sinh`, `cosh`, `tanh`): `sinh` is odd and strictly increasing with
`sinh 0 = 0`; `cosh` is even, `≥ 1`, with minimum `cosh 0 = 1`, decreasing on `(-∞, 0]` and
increasing on `[0, ∞)`; `tanh` is odd, strictly increasing, `|tanh| < 1`, with horizontal
asymptotes `±1`. -/
theorem problem6_graphs :
    (∀ x, Real.sinh (-x) = -Real.sinh x) ∧ StrictMono Real.sinh ∧ Real.sinh 0 = 0 ∧
    (∀ x, Real.cosh (-x) = Real.cosh x) ∧ (∀ x, 1 ≤ Real.cosh x) ∧ Real.cosh 0 = 1 ∧
    StrictAntiOn Real.cosh (Iic 0) ∧ StrictMonoOn Real.cosh (Ici 0) ∧
    (∀ x, Real.tanh (-x) = -Real.tanh x) ∧ StrictMono Real.tanh ∧ (∀ x, |Real.tanh x| < 1) ∧
    ApproachesAtTop Real.tanh 1 ∧ ApproachesAtBot Real.tanh (-1) := by
  have ht : Real.tanh = fun x => (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext p6_tanh_formula
  have hc : Real.cosh = fun x => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
  obtain ⟨-, -, -, hcA, hcM, -, -⟩ := problem4_c
  obtain ⟨-, -, htM, htB, htT, htB'⟩ := problem4_e
  refine ⟨Real.sinh_neg, Real.sinh_strictMono, Real.sinh_zero, Real.cosh_neg, Real.one_le_cosh,
    Real.cosh_zero, ?_, ?_, Real.tanh_neg, ?_, ?_, ?_, ?_⟩
  · rw [hc]; intro x hx y hy h
    have := hcA hx hy h; simp only at this ⊢; linarith
  · rw [hc]; intro x hx y hy h
    have := hcM hx hy h; simp only at this ⊢; linarith
  · rw [ht]; exact htM
  · rw [ht]; exact htB
  · rw [ht]; exact htT
  · rw [ht]; exact htB'

/-- Problem 6 (Figure 10(b)): the region bounded by the `x`-axis, the ray from the origin to
`(cosh t, sinh t)` and the hyperbola `x² - y² = 1` has area `t/2` (for `t > 0`); sliced
horizontally, it is `∫₀^{sinh t} (√(1 + y²) - y cosh t / sinh t) dy`. -/
theorem problem6_area {t : ℝ} (ht : 0 < t) :
    integral (fun y => Real.sqrt (1 + y ^ 2) - y * (Real.cosh t / Real.sinh t)) 0 (Real.sinh t) =
      t / 2 := by
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  set c := Real.cosh t / Real.sinh t
  have hcont : Continuous (fun y => Real.sqrt (1 + y ^ 2) - y * c) := by fun_prop
  rw [integral_eq_intervalIntegral_of_continuous hcont]
  have hF : ∀ y, HasDerivAt (fun y => (y * Real.sqrt (1 + y ^ 2) + Real.arsinh y) / 2 - c * y ^ 2 / 2)
      (Real.sqrt (1 + y ^ 2) - y * c) y := fun y => by
    have hq : 0 < 1 + y ^ 2 := by positivity
    have hsq : HasDerivAt (fun y => Real.sqrt (1 + y ^ 2)) ((2 * y) / (2 * Real.sqrt (1 + y ^ 2))) y := by
      have := ((hasDerivAt_pow 2 y).const_add 1).sqrt hq.ne'
      refine this.congr_deriv ?_; push_cast; ring
    have h := ((((hasDerivAt_id' y).mul hsq).add (Real.hasDerivAt_arsinh y)).div_const 2).sub
      (((hasDerivAt_pow 2 y).const_mul c).div_const 2)
    refine h.congr_deriv ?_
    have hr : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr hq
    have hr2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt hq.le
    field_simp
    push_cast
    nlinarith [hr2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y) (hcont.intervalIntegrable _ _)]
  have hch : Real.sqrt (1 + Real.sinh t ^ 2) = Real.cosh t := by
    rw [add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos t).le]
  simp only [hch, Real.arsinh_sinh, c]
  field_simp
  simp

/-! ## Problem 7 -/

/-- Problem 7(a): `cosh² - sinh² = 1`. -/
theorem problem7_a (x : ℝ) : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := by
  rw [Real.cosh_sq]; ring

/-- Problem 7(b): `tanh² + 1/cosh² = 1`. -/
theorem problem7_b (x : ℝ) : Real.tanh x ^ 2 + 1 / Real.cosh x ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have := Real.cosh_pos x
  field_simp
  linarith [problem7_a x]

/-- Problem 7(c): `sinh(x + y) = sinh x cosh y + cosh x sinh y`.
**Correction to Spivak:** the printed right side `sinh x cosh x + cosh x sinh y` is a misprint. -/
theorem problem7_c (x y : ℝ) :
    Real.sinh (x + y) = Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y :=
  Real.sinh_add x y

/-- Problem 7(d): `cosh(x + y) = cosh x cosh y + sinh x sinh y`. -/
theorem problem7_d (x y : ℝ) :
    Real.cosh (x + y) = Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y :=
  Real.cosh_add x y

/-- Problem 7(e): `sinh' = cosh`. -/
theorem problem7_e (x : ℝ) : HasDerivAtPoint Real.sinh x (Real.cosh x) :=
  Bridge.of_hasDerivAt (Real.hasDerivAt_sinh x)

/-- Problem 7(f): `cosh' = sinh`. -/
theorem problem7_f (x : ℝ) : HasDerivAtPoint Real.cosh x (Real.sinh x) :=
  Bridge.of_hasDerivAt (Real.hasDerivAt_cosh x)

theorem p7_tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have ht : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [ht]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
  rw [← problem7_a x]; ring

/-- Problem 7(g): `tanh' = 1/cosh²`. -/
theorem problem7_g (x : ℝ) : HasDerivAtPoint Real.tanh x (1 / Real.cosh x ^ 2) :=
  Bridge.of_hasDerivAt (p7_tanh_deriv x)

/-! ## Problems 8 and 9: the inverse hyperbolic functions -/

/-- `sinh⁻¹ x = log(x + √(x² + 1))`. -/
noncomputable def arsinhS (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 + 1))
/-- `cosh⁻¹ x = log(x + √(x² - 1))` (for `x ≥ 1`). -/
noncomputable def arcoshS (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))
/-- `tanh⁻¹ x = ½ log((1 + x)/(1 - x))` (for `|x| < 1`). -/
noncomputable def artanhS (x : ℝ) : ℝ := Real.log ((1 + x) / (1 - x)) / 2

theorem arsinhS_eq : arsinhS = Real.arsinh := by
  funext x; simp only [arsinhS, Real.arsinh, add_comm (x ^ 2) 1]

/-- Problem 9(a), `sinh`: `sinh⁻¹ x = log(x + √(x² + 1))` is the inverse of `sinh`. -/
theorem problem9_a_sinh : (∀ x, Real.sinh (arsinhS x) = x) ∧ ∀ y, arsinhS (Real.sinh y) = y := by
  rw [arsinhS_eq]; exact ⟨Real.sinh_arsinh, Real.arsinh_sinh⟩

theorem p9_cosh_aux {x : ℝ} (hx : 1 ≤ x) :
    0 < x + Real.sqrt (x ^ 2 - 1) ∧ (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
  have h0 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hs := Real.sq_sqrt h0
  have hsn := Real.sqrt_nonneg (x ^ 2 - 1)
  have hp : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
  refine ⟨hp, inv_eq_of_mul_eq_one_right ?_⟩
  nlinarith

/-- Problem 9(a), `cosh`: `cosh⁻¹ x = log(x + √(x² - 1))` is the inverse of `cosh` restricted to
`[0, ∞)` (whose range is `[1, ∞)`). -/
theorem problem9_a_cosh :
    (∀ x, 1 ≤ x → Real.cosh (arcoshS x) = x ∧ 0 ≤ arcoshS x) ∧
    ∀ y, 0 ≤ y → 1 ≤ Real.cosh y ∧ arcoshS (Real.cosh y) = y := by
  constructor
  · intro x hx
    obtain ⟨hp, hinv⟩ := p9_cosh_aux hx
    refine ⟨?_, Real.log_nonneg (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])⟩
    rw [arcoshS, Real.cosh_eq, Real.exp_log hp, Real.exp_neg, Real.exp_log hp, hinv]; ring
  · intro y hy
    refine ⟨Real.one_le_cosh y, ?_⟩
    have hsh : Real.sqrt (Real.cosh y ^ 2 - 1) = Real.sinh y := by
      rw [Real.cosh_sq, add_sub_cancel_right, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hy)]
    rw [arcoshS, hsh, Real.cosh_add_sinh, Real.log_exp]

/-- Problem 9(a), `tanh`: `tanh⁻¹ x = ½ log((1 + x)/(1 - x))` is the inverse of `tanh`
(whose range is `(-1, 1)`). -/
theorem problem9_a_tanh :
    (∀ x, |x| < 1 → Real.tanh (artanhS x) = x) ∧
    ∀ y, |Real.tanh y| < 1 ∧ artanhS (Real.tanh y) = y := by
  constructor
  · intro x hx
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    have hq : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
    rw [(problem6_defs _).2.2.2, artanhS, show 2 * (Real.log ((1 + x) / (1 - x)) / 2) =
      Real.log ((1 + x) / (1 - x)) by ring, Real.exp_log hq]
    have : (1 - x) ≠ 0 := by linarith
    field_simp
    ring
  · intro y
    refine ⟨abs_lt.mpr ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩, ?_⟩
    rw [artanhS, (problem6_defs y).2.2.2]
    have he := Real.exp_pos (2 * y)
    have e : (1 + (1 - 2 / (Real.exp (2 * y) + 1))) / (1 - (1 - 2 / (Real.exp (2 * y) + 1))) =
        Real.exp (2 * y) := by
      field_simp; ring
    rw [e, Real.log_exp]; ring

/-- The three functions `sinh`, `tanh` and `cosh|[0, ∞)` are one-one (Problem 8, preamble). -/
theorem problem8_injective :
    Function.Injective Real.sinh ∧ Function.Injective Real.tanh ∧ InjOn Real.cosh (Ici 0) := by
  refine ⟨Real.sinh_strictMono.injective, problem6_graphs.2.2.2.2.2.2.2.2.2.1.injective, ?_⟩
  intro x hx y hy h
  have h1 := (problem9_a_cosh.2 x hx).2
  have h2 := (problem9_a_cosh.2 y hy).2
  rw [h] at h1; rw [← h1, h2]

/-- Problem 8(a): `sinh(cosh⁻¹ x) = √(x² - 1)`: if `y ≥ 0` and `cosh y = x` then
`sinh y = √(x² - 1)`. -/
theorem problem8_a {x y : ℝ} (hy : 0 ≤ y) (h : Real.cosh y = x) :
    Real.sinh y = Real.sqrt (x ^ 2 - 1) := by
  rw [← h, Real.cosh_sq, add_sub_cancel_right, Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hy)]

/-- Problem 8(b): `cosh(sinh⁻¹ x) = √(1 + x²)`: if `sinh y = x` then `cosh y = √(1 + x²)`. -/
theorem problem8_b {x y : ℝ} (h : Real.sinh y = x) : Real.cosh y = Real.sqrt (1 + x ^ 2) := by
  rw [← h, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos y).le]

/-- Problem 8(c): `(sinh⁻¹)'(x) = 1/√(1 + x²)`, for any inverse `g` of `sinh`. -/
theorem problem8_c {g : ℝ → ℝ} (hg : ∀ y, g (Real.sinh y) = y) (x : ℝ) :
    HasDerivAtPoint g x (1 / Real.sqrt (1 + x ^ 2)) := by
  have e : g = Real.arsinh := funext fun x => by
    rw [← Real.sinh_arsinh x, hg, Real.sinh_arsinh]
  rw [e, one_div]
  exact Bridge.of_hasDerivAt (Real.hasDerivAt_arsinh x)

theorem p8_arcosh_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcoshS (1 / Real.sqrt (x ^ 2 - 1)) x := by
  have h0 : 0 < x ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_pos.mpr h0
  have hs2 := Real.sq_sqrt h0.le
  have hsq : HasDerivAt (fun y => Real.sqrt (y ^ 2 - 1)) ((2 * x) / (2 * Real.sqrt (x ^ 2 - 1))) x := by
    have := ((hasDerivAt_pow 2 x).sub_const 1).sqrt h0.ne'
    refine this.congr_deriv ?_; push_cast; ring
  have hp : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
  have hsum : HasDerivAt (fun y => y + Real.sqrt (y ^ 2 - 1)) _ x := (hasDerivAt_id' x).add hsq
  refine (hsum.log hp.ne').congr_deriv ?_
  field_simp
  nlinarith

/-- Problem 8(d): `(cosh⁻¹)'(x) = 1/√(x² - 1)` for `x > 1`, for any inverse `g` of
`cosh|[0, ∞)`. -/
theorem problem8_d {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ y → g (Real.cosh y) = y) {x : ℝ} (hx : 1 < x) :
    HasDerivAtPoint g x (1 / Real.sqrt (x ^ 2 - 1)) := by
  apply Bridge.of_hasDerivAt
  refine (p8_arcosh_deriv hx).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  obtain ⟨h1, h2⟩ := problem9_a_cosh.1 y (le_of_lt hy)
  rw [← h1, hg _ h2, h1]

theorem p8_artanh_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt artanhS (1 / (1 - x ^ 2)) x := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have ha : 1 - x ≠ 0 := by linarith
  have hq : (1 + x) / (1 - x) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
  have hd : HasDerivAt (fun y => (1 + y) / (1 - y)) _ x :=
    ((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) ha
  have h := (hd.log hq).div_const 2
  refine h.congr_deriv ?_
  have hb : 1 + x ≠ 0 := by linarith
  have hc : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Problem 8(e): `(tanh⁻¹)'(x) = 1/(1 - x²)` for `|x| < 1`, for any inverse `g` of `tanh`. -/
theorem problem8_e {g : ℝ → ℝ} (hg : ∀ y, g (Real.tanh y) = y) {x : ℝ} (hx : |x| < 1) :
    HasDerivAtPoint g x (1 / (1 - x ^ 2)) := by
  apply Bridge.of_hasDerivAt
  refine (p8_artanh_deriv hx).congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : ℝ | |y| < 1} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  have h1 := problem9_a_tanh.1 y hy
  rw [← h1, hg, h1]

/-- Problem 9(b), first integral: `∫ₐᵇ 1/√(1 + x²) dx = sinh⁻¹ b - sinh⁻¹ a`. -/
theorem problem9_b_i (a b : ℝ) :
    integral (fun x => 1 / Real.sqrt (1 + x ^ 2)) a b = arsinhS b - arsinhS a := by
  have hc : Continuous (fun x : ℝ => 1 / Real.sqrt (1 + x ^ 2)) := by
    refine continuous_const.div (by fun_prop) (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [integral_eq_intervalIntegral_of_continuous hc, arsinhS_eq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => by simpa [one_div] using Real.hasDerivAt_arsinh x) (hc.intervalIntegrable _ _)

theorem p9_cont_ii {a b : ℝ} (h : ∀ x ∈ uIcc a b, 1 < |x|) :
    ContinuousOn (fun x : ℝ => 1 / Real.sqrt (x ^ 2 - 1)) (uIcc a b) := by
  refine continuousOn_const.div (by fun_prop) (fun x hx => (Real.sqrt_pos.mpr ?_).ne')
  have := h x hx
  have : 1 < x ^ 2 := by rw [← sq_abs]; nlinarith
  linarith

/-- Problem 9(b), second integral, `a, b > 1`: `∫ₐᵇ 1/√(x² - 1) dx = cosh⁻¹ b - cosh⁻¹ a`. -/
theorem problem9_b_ii {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    integral (fun x => 1 / Real.sqrt (x ^ 2 - 1)) a b = arcoshS b - arcoshS a := by
  have hI : ∀ x ∈ uIcc a b, 1 < x := fun x hx => by
    rcases hx with ⟨h1, _⟩; exact lt_of_lt_of_le (lt_min ha hb) h1
  have hc := p9_cont_ii (fun x hx => by rw [abs_of_pos (by linarith [hI x hx])]; exact hI x hx)
  rw [integral_eq_intervalIntegral hc]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => p8_arcosh_deriv (hI x hx))
    hc.intervalIntegrable

/-- Problem 9(b), second integral, `a, b < -1`:
`∫ₐᵇ 1/√(x² - 1) dx = cosh⁻¹(-a) - cosh⁻¹(-b)` (i.e. `log|x + √(x² - 1)|` evaluated from `a` to `b`).
**Correction to Spivak:** the book's "`a, b < 1`" must be "`a, b < -1`"; the integrand is
undefined on `[-1, 1]`. -/
theorem problem9_b_ii' {a b : ℝ} (ha : a < -1) (hb : b < -1) :
    integral (fun x => 1 / Real.sqrt (x ^ 2 - 1)) a b = arcoshS (-a) - arcoshS (-b) := by
  have hI : ∀ x ∈ uIcc a b, x < -1 := fun x hx => by
    rcases hx with ⟨_, h2⟩; exact lt_of_le_of_lt h2 (max_lt ha hb)
  have hc := p9_cont_ii (fun x hx => by
    rw [abs_of_neg (by linarith [hI x hx])]; linarith [hI x hx])
  rw [integral_eq_intervalIntegral hc]
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => -arcoshS (-x)) (1 / Real.sqrt (x ^ 2 - 1)) x :=
    fun x hx => by
      have h := (p8_arcosh_deriv (x := -x) (by linarith [hI x hx])).comp x (hasDerivAt_neg' x)
      refine h.neg.congr_deriv ?_
      simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- Problem 9(b), third integral, `|a|, |b| < 1`: `∫ₐᵇ 1/(1 - x²) dx = tanh⁻¹ b - tanh⁻¹ a`; and,
comparing with `1/(1 - x²) = ½(1/(1 - x) + 1/(1 + x))`, this is
`½(log(1 + b) - log(1 - b)) - ½(log(1 + a) - log(1 - a))` — the two answers agree. -/
theorem problem9_b_iii {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    integral (fun x => 1 / (1 - x ^ 2)) a b = artanhS b - artanhS a ∧
    integral (fun x => 1 / (1 - x ^ 2)) a b =
      (Real.log (1 + b) - Real.log (1 - b)) / 2 - (Real.log (1 + a) - Real.log (1 - a)) / 2 := by
  have hI : ∀ x ∈ uIcc a b, |x| < 1 := fun x hx => by
    rcases hx with ⟨h1, h2⟩
    obtain ⟨ha1, ha2⟩ := abs_lt.mp ha
    obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
    rw [abs_lt]; constructor
    · exact lt_of_lt_of_le (lt_min ha1 hb1) h1
    · exact lt_of_le_of_lt h2 (max_lt ha2 hb2)
  have hc : ContinuousOn (fun x : ℝ => 1 / (1 - x ^ 2)) (uIcc a b) := by
    refine continuousOn_const.div (by fun_prop) (fun x hx => ?_)
    have := hI x hx
    have : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  have h1 : integral (fun x => 1 / (1 - x ^ 2)) a b = artanhS b - artanhS a := by
    rw [integral_eq_intervalIntegral hc]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => p8_artanh_deriv (hI x hx))
      hc.intervalIntegrable
  refine ⟨h1, ?_⟩
  have hsplit : ∀ x, |x| < 1 → artanhS x = (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    rw [artanhS, Real.log_div (by linarith) (by linarith)]
  rw [h1, hsplit b hb, hsplit a ha]



/-! ## Problem 10 -/

/-- Problem 10: `F(x) = ∫₂ˣ 1/log t dt` is not bounded (above) on `[2, ∞)`. -/
theorem problem10 :
    ∀ M : ℝ, ∃ x ≥ 2, M < integral (fun t => 1 / Real.log t) 2 x := by
  intro M
  set x := 2 * Real.exp (max M 0 + 1) with hxdef
  have he : 1 ≤ Real.exp (max M 0 + 1) := Real.one_le_exp (by positivity)
  have hx2 : 2 ≤ x := by rw [hxdef]; linarith
  refine ⟨x, hx2, ?_⟩
  have hcont : ContinuousOn (fun t => 1 / Real.log t) (uIcc 2 x) := by
    rw [uIcc_of_le hx2]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos ht1).ne').continuousWithinAt
  rw [integral_eq_intervalIntegral hcont]
  have hcont' : ContinuousOn (fun t : ℝ => 1 / t) (uIcc 2 x) := by
    rw [uIcc_of_le hx2]
    exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
  have hmono : ∫ t in (2:ℝ)..x, 1 / t ≤ ∫ t in (2:ℝ)..x, 1 / Real.log t := by
    apply intervalIntegral.integral_mono_on hx2
    · exact hcont'.intervalIntegrable
    · exact hcont.intervalIntegrable
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hl := Real.log_pos ht1
      have hlt : Real.log t < t := (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
      exact one_div_le_one_div_of_le hl hlt.le
  have hval : ∫ t in (2:ℝ)..x, 1 / t = max M 0 + 1 := by
    rw [integral_one_div_of_pos (by norm_num) (by linarith)]
    rw [hxdef, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.log_exp]
  linarith [le_max_left M 0]

/-! ## Problem 11 -/

/-- `∫ₐᵇ c/t dt = c (log b - log a)` for `0 < a < b`. -/
theorem p11_integral_c_div {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℝ) :
    integral (fun t => c / t) a b = c * (Real.log b - Real.log a) := by
  have hc : ContinuousOn (fun t : ℝ => c / t) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.div continuousOn_id (fun t ht => by linarith [ht.1])
  rw [integral_eq_intervalIntegral hc]
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (by linarith),
    Real.log_div (by linarith) ha.ne']

theorem p11_integrable_c_div {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℝ) :
    Integrable (fun t => c / t) a b := by
  have := (Chapter13.theorem6 hab (Chapter13.theorem3 hab (contOn_inv (b := b) ha)) c).1
  exact integrable_congr_Icc (fun t _ => by simp [div_eq_mul_inv]) this

/-- If `h ≤ c/t` on `[a, b]` then `∫ₐᵇ h ≤ c (log b - log a)`. -/
theorem p11_le {h : ℝ → ℝ} {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hh : Integrable h a b)
    (hle : ∀ t ∈ Icc a b, h t ≤ c / t) : integral h a b ≤ c * (Real.log b - Real.log a) := by
  rw [← p11_integral_c_div ha hab c]
  exact problem13_b hab (p11_integrable_c_div ha hab c) hh hle

/-- If `c/t ≤ h` on `[a, b]` then `c (log b - log a) ≤ ∫ₐᵇ h`. -/
theorem p11_ge {h : ℝ → ℝ} {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hh : Integrable h a b)
    (hle : ∀ t ∈ Icc a b, c / t ≤ h t) : c * (Real.log b - Real.log a) ≤ integral h a b := by
  rw [← p11_integral_c_div ha hab c]
  exact problem13_b hab hh (p11_integrable_c_div ha hab c) hle

/-- `t ↦ f(t)/t` is integrable on `[a, b] ⊆ [1, ∞)` when `f` is nondecreasing there. -/
theorem p11_integrable {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 1)) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) : Integrable (fun t => f t / t) a b := by
  have h1 : Integrable f a b := problem20_c (hf.mono (fun t ht => le_trans ha ht.1)) hab
  have h2 : Integrable (fun t => 1 / t) a b := Chapter13.theorem3 hab (contOn_inv (by linarith))
  exact integrable_congr_Icc (fun t _ => by simp [div_eq_mul_inv]) (problem38 hab h1 h2)

/-- Problem 11: for `f` nondecreasing on `[1, ∞)` and `F(x) = ∫₁ˣ f(t)/t dt`, `f` is bounded on
`[1, ∞)` iff `F / log` is bounded on `(1, ∞)`.
(Spivak writes `[1, ∞)`; at `x = 1` the quotient `F(1)/log 1` is `0/0`, so it is stated on
`(1, ∞)`.) -/
theorem problem11 (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 1)) :
    (∃ M, ∀ x ≥ 1, |f x| ≤ M) ↔
      (∃ M, ∀ x > 1, |integral (fun t => f t / t) 1 x / Real.log x| ≤ M) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x hx => ?_⟩
    have hlog : 0 < Real.log x := Real.log_pos hx
    have hint := p11_integrable hf le_rfl hx
    have hup := p11_le (c := M) one_pos hx hint (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [le_div_iff₀ ht0, div_mul_cancel₀ _ ht0.ne']
      exact (le_abs_self _).trans (hM t ht.1))
    have hlo := p11_ge (c := -M) one_pos hx hint (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [div_le_iff₀ ht0, div_mul_cancel₀ _ ht0.ne']
      have := hM t ht.1
      rw [abs_le] at this; linarith)
    rw [Real.log_one, sub_zero] at hup hlo
    rw [abs_div, abs_of_pos hlog, div_le_iff₀ hlog, abs_le]
    constructor <;> linarith
  · rintro ⟨M, hM⟩
    -- lower bound: `f(1) ≤ f(x)`; upper bound: `f(y) ≤ 2M - f(1)`.
    have hup : ∀ y > 1, f y ≤ 2 * M - f 1 := by
      intro y hy
      have hy0 : 0 < y := by linarith
      have hyy : y < y * y := by nlinarith
      have hlogy : 0 < Real.log y := Real.log_pos hy
      have hint := p11_integrable hf le_rfl (hy.trans hyy)
      obtain ⟨h1, h2, hsplit⟩ := theorem4_restrict hy hyy hint
      have hA := p11_ge (c := f 1) one_pos hy h1 (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        exact div_le_div_of_nonneg_right (hf (mem_Ici.2 le_rfl) (mem_Ici.2 ht.1) ht.1) ht0.le)
      have hB := p11_ge (c := f y) hy0 hyy h2 (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        exact div_le_div_of_nonneg_right
          (hf (mem_Ici.2 hy.le) (mem_Ici.2 (by linarith [ht.1])) ht.1) ht0.le)
      have hlog2 : Real.log (y * y) = 2 * Real.log y := by
        rw [Real.log_mul hy0.ne' hy0.ne']; ring
      rw [Real.log_one, sub_zero] at hA
      rw [hlog2] at hB
      have hM' := hM (y * y) (by nlinarith)
      rw [hlog2, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hM'
      have : (f 1 + f y) * Real.log y ≤ 2 * M * Real.log y := by nlinarith
      have := le_of_mul_le_mul_right this hlogy
      linarith
    refine ⟨|f 1| + |2 * M - f 1|, fun x hx => ?_⟩
    have hlo : f 1 ≤ f x := hf (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
    rw [abs_le]
    rcases hx.lt_or_eq with hx1 | hx1
    · have := hup x hx1
      constructor <;> linarith [neg_abs_le (f 1), le_abs_self (2 * M - f 1), abs_nonneg (f 1),
        abs_nonneg (2 * M - f 1)]
    · subst hx1
      constructor <;> linarith [neg_abs_le (f 1), le_abs_self (f 1), abs_nonneg (2 * M - f 1)]

/-! ## Problem 12 -/

/-- Problem 12(a): `lim_{x→∞} aˣ = 0` for `0 < a < 1`. -/
theorem problem12_a {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ApproachesAtTop (fun x => a ^ x) 0 := by
  rw [approachesAtTop_iff]
  exact tendsto_rpow_atTop_of_base_lt_one a (by linarith) ha1

theorem p12_c_tendsto (n : ℕ) :
    Tendsto (fun x => Real.log x ^ n / x) atTop (𝓝 0) := by
  have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  simpa using this

/-- Problem 12(c): `lim_{x→∞} (log x)ⁿ / x = 0`. -/
theorem problem12_c (n : ℕ) : ApproachesAtTop (fun x => Real.log x ^ n / x) 0 :=
  approachesAtTop_iff.2 (p12_c_tendsto n)

/-- Problem 12(b): `lim_{x→∞} x / (log x)ⁿ = ∞`. -/
theorem problem12_b (n : ℕ) : ApproachesInfinityAtTop (fun x => x / Real.log x ^ n) := by
  rw [approachesInfinityAtTop_iff]
  have h : Tendsto (fun x => Real.log x ^ n / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨p12_c_tendsto n, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) n) (by linarith)
  have := h.inv_tendsto_nhdsGT_zero
  refine this.congr (fun x => ?_)
  simp [inv_div]

theorem p12_d_tendsto (n : ℕ) :
    Tendsto (fun x => x * Real.log x ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (p12_c_tendsto n).comp tendsto_inv_nhdsGT_zero
  have h2 := h1.const_mul ((-1 : ℝ) ^ n)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  show (-1:ℝ) ^ n * (Real.log x⁻¹ ^ n / x⁻¹) = x * Real.log x ^ n
  rw [Real.log_inv, neg_pow (Real.log x), div_inv_eq_mul]
  have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ n * ((-1) ^ n * Real.log x ^ n * x)
      = ((-1 : ℝ) ^ n * (-1) ^ n) * (x * Real.log x ^ n) := by ring
    _ = x * Real.log x ^ n := by rw [this, one_mul]

/-- Problem 12(d): `lim_{x→0⁺} x (log x)ⁿ = 0`. -/
theorem problem12_d (n : ℕ) : ApproachesAbove (fun x => x * Real.log x ^ n) 0 0 :=
  approachesAbove_iff.2 (p12_d_tendsto n)

theorem p12_e_tendsto : Tendsto (fun x : ℝ => x ^ x) (𝓝[>] 0) (𝓝 1) := by
  have h := (p12_d_tendsto 1).rexp
  rw [Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.rpow_def_of_pos hx, pow_one, mul_comm]

/-- Problem 12(e): `lim_{x→0⁺} xˣ = 1`. -/
theorem problem12_e : ApproachesAbove (fun x : ℝ => x ^ x) 0 1 :=
  approachesAbove_iff.2 p12_e_tendsto

/-! ## Problem 13 -/

theorem p13_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => x ^ x) (x ^ x * (Real.log x + 1)) x := by
  have := HasDerivAt.rpow (f := fun y => y) (g := fun y => y) (hasDerivAt_id' x)
    (hasDerivAt_id' x) hx
  refine this.congr_deriv ?_
  show 1 * x * x ^ (x - 1) + 1 * x ^ x * Real.log x = x ^ x * (Real.log x + 1)
  rw [Real.rpow_sub_one hx.ne']
  field_simp
  try ring

/-- Problem 13 (derivative): `(xˣ)' = xˣ (log x + 1)` for `x > 0`. -/
theorem problem13_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x : ℝ => x ^ x) x (x ^ x * (Real.log x + 1)) :=
  Bridge.of_hasDerivAt (p13_hasDerivAt hx)

theorem p13_contOn {s : Set ℝ} (hs : s ⊆ Ioi 0) : ContinuousOn (fun x : ℝ => x ^ x) s :=
  fun x hx => (p13_hasDerivAt (hs hx)).continuousAt.continuousWithinAt

/-- Problem 13: `xˣ` is strictly decreasing on `(0, 1/e]`. -/
theorem problem13_anti : StrictAntiOn (fun x : ℝ => x ^ x) (Ioc 0 (Real.exp (-1))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 _)
    (p13_contOn (fun x hx => hx.1))
  intro x hx
  rw [interior_Ioc] at hx
  rw [(p13_hasDerivAt hx.1).deriv]
  have : Real.log x < -1 := by
    rw [Real.log_lt_iff_lt_exp hx.1]; exact hx.2
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (by linarith)

/-- Problem 13: `xˣ` is strictly increasing on `[1/e, ∞)`. -/
theorem problem13_mono : StrictMonoOn (fun x : ℝ => x ^ x) (Ici (Real.exp (-1))) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (p13_contOn (fun x hx => lt_of_lt_of_le (Real.exp_pos _) hx))
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  rw [(p13_hasDerivAt hx0).deriv]
  have : -1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; exact hx
  exact mul_pos (Real.rpow_pos_of_pos hx0 _) (by linarith)

/-- Problem 13: the minimum of `xˣ` on `x > 0` is `(1/e)^(1/e) = e^(-1/e)`, attained at `1/e`. -/
theorem problem13_min :
    (Real.exp (-1)) ^ (Real.exp (-1)) = Real.exp (-Real.exp (-1)) ∧
    ∀ x > 0, (Real.exp (-1)) ^ (Real.exp (-1)) ≤ x ^ x := by
  constructor
  · rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  · intro x hx
    rcases le_total x (Real.exp (-1)) with h | h
    · exact problem13_anti.antitoneOn ⟨hx, h⟩ ⟨Real.exp_pos _, le_rfl⟩ h
    · exact problem13_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h) h

/-- Problem 13: `lim_{x→0⁺} xˣ = 1` (Problem 12(e)). -/
theorem problem13_zero : ApproachesAbove (fun x : ℝ => x ^ x) 0 1 := problem12_e

/-- Problem 13: `lim_{x→∞} xˣ = ∞`. -/
theorem problem13_top : ApproachesInfinityAtTop (fun x : ℝ => x ^ x) := by
  intro N
  refine ⟨max N 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx.le
  have : x ^ (1:ℝ) ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le hx1 hx1
  rw [Real.rpow_one] at this
  linarith [le_max_left N 1]

/-! ## Problem 14 -/

theorem p14_hasDerivAt (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => Real.exp x / x ^ n) (Real.exp x * (x - n) / x ^ (n + 1)) x := by
  have := HasDerivAt.div (c := fun y => Real.exp y) (d := fun y => y ^ n)
    (Real.hasDerivAt_exp x) (hasDerivAt_pow n x) (pow_ne_zero n hx)
  refine this.congr_deriv ?_
  rcases n with _ | m
  · simp only [pow_zero, CharP.cast_eq_zero, zero_mul, sub_zero, mul_one, one_pow, div_one,
      zero_add, pow_one]
    field_simp
    try norm_num
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Problem 14(b), the derivative formula: `f'(x) = eˣ (x - n)/xⁿ⁺¹` for `x ≠ 0`. -/
theorem problem14_deriv (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => Real.exp x / x ^ n) x (Real.exp x * (x - n) / x ^ (n + 1)) :=
  Bridge.of_hasDerivAt (p14_hasDerivAt n hx)

theorem p14_contOn (n : ℕ) {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn (fun x => Real.exp x / x ^ n) s :=
  fun x hx => (p14_hasDerivAt n (hs x hx)).continuousAt.continuousWithinAt

/-- `eˣ/xⁿ` is strictly decreasing on `(0, n]`. -/
theorem p14_anti (n : ℕ) : StrictAntiOn (fun x => Real.exp x / x ^ n) (Ioc 0 (n : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 _) (p14_contOn n (fun x hx => hx.1.ne'))
  intro x hx
  rw [interior_Ioc] at hx
  rw [(p14_hasDerivAt n hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [hx.2]))
    (pow_pos hx.1 _)

/-- `eˣ/xⁿ` is strictly increasing on `[n, ∞)` (for `n ≥ 1`). -/
theorem p14_mono (n : ℕ) (hn : 1 ≤ n) :
    StrictMonoOn (fun x => Real.exp x / x ^ n) (Ici (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (p14_contOn n (fun x hx => (hn0.trans_le hx).ne'))
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hn0.trans hx
  rw [(p14_hasDerivAt n hx0.ne').deriv]
  exact div_pos (mul_pos (Real.exp_pos _) (by linarith [mem_Ioi.1 hx])) (pow_pos hx0 _)

/-- Problem 14(a): for `n ≥ 1` the minimum value of `f(x) = eˣ/xⁿ` on `x > 0` is `eⁿ/nⁿ`,
attained at `x = n`; consequently `f(x) > eⁿ/nⁿ` for `x > n`. -/
theorem problem14_a (n : ℕ) (hn : 1 ≤ n) :
    Real.exp n / (n : ℝ) ^ n = Real.exp (n : ℝ) / (n : ℝ) ^ n ∧
    (∀ x > 0, Real.exp n / (n : ℝ) ^ n ≤ Real.exp x / x ^ n) ∧
    (∀ x > (n : ℝ), Real.exp n / (n : ℝ) ^ n < Real.exp x / x ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨rfl, fun x hx => ?_, fun x hx => ?_⟩
  · rcases le_total x n with h | h
    · exact (p14_anti n).antitoneOn ⟨hx, h⟩ ⟨hn0, le_rfl⟩ h
    · exact (p14_mono n hn).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
  · exact (p14_mono n hn) (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx

/-- Problem 14(b): for `x > n + 1`, `f'(x) = eˣ(x-n)/xⁿ⁺¹ > eⁿ⁺¹/(n+1)ⁿ⁺¹`. -/
theorem problem14_b (n : ℕ) :
    ∀ x > (n : ℝ) + 1, Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (n + 1) <
      Real.exp x * (x - n) / x ^ (n + 1) := by
  intro x hx
  have h := (problem14_a (n + 1) (by omega)).2.2 x (by push_cast; exact hx)
  push_cast at h
  have hx0 : 0 < x := by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith
  have hpos : 0 < Real.exp x / x ^ (n + 1) := div_pos (Real.exp_pos _) (pow_pos hx0 _)
  rw [mul_comm, mul_div_assoc]
  calc Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ (n + 1) < Real.exp x / x ^ (n + 1) := h
    _ = 1 * (Real.exp x / x ^ (n + 1)) := (one_mul _).symm
    _ < (x - n) * (Real.exp x / x ^ (n + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) hpos

/-- Problem 14(b), conclusion: another proof that `lim_{x→∞} eˣ/xⁿ = ∞`, via the lower bound
on `f'` from `problem14_b` and the mean value theorem. -/
theorem problem14_b_limit (n : ℕ) : ApproachesInfinityAtTop (fun x => Real.exp x / x ^ n) := by
  set a : ℝ := (n : ℝ) + 1
  set c : ℝ := Real.exp a / a ^ (n + 1)
  have ha : 0 < a := by have : (0:ℝ) ≤ n := n.cast_nonneg; simp only [a]; linarith
  have hc : 0 < c := div_pos (Real.exp_pos _) (pow_pos ha _)
  -- for `x > a`, `f x ≥ f a + c (x - a)`
  have key : ∀ x > a, Real.exp a / a ^ n + c * (x - a) ≤ Real.exp x / x ^ n := by
    intro x hx
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x => Real.exp x / x ^ n)
      (fun x => Real.exp x * (x - n) / x ^ (n + 1)) hx
      (p14_contOn n (fun y hy => (ha.trans_le hy.1).ne'))
      (fun y hy => p14_hasDerivAt n (ha.trans hy.1).ne')
    have hd := problem14_b n ξ hξ.1
    rw [hξeq, lt_div_iff₀ (by linarith)] at hd
    change c * (x - a) < _ at hd
    linarith
  intro N
  refine ⟨max a (a + (N - Real.exp a / a ^ n) / c), fun x hx => ?_⟩
  have hxa : a < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : a + (N - Real.exp a / a ^ n) / c < x := lt_of_le_of_lt (le_max_right _ _) hx
  have := key x hxa
  have h3 : N - Real.exp a / a ^ n < c * (x - a) := by
    rw [← div_lt_iff₀' hc]; linarith
  linarith

/-! ## Problem 15 -/

/-- Problem 15 (graph of `f(x) = eˣ/xⁿ`, `n ≥ 1`), part 1: derivative, the monotonicity on
`(0, n]` and `[n, ∞)` with minimum `eⁿ/nⁿ` at `n` (on `x > 0`), `f > 0` on `x > 0`. -/
theorem problem15_pos (n : ℕ) (hn : 1 ≤ n) :
    (∀ x ≠ 0, HasDerivAtPoint (fun x => Real.exp x / x ^ n) x
        (Real.exp x * (x - n) / x ^ (n + 1))) ∧
    StrictAntiOn (fun x => Real.exp x / x ^ n) (Ioc 0 (n : ℝ)) ∧
    StrictMonoOn (fun x => Real.exp x / x ^ n) (Ici (n : ℝ)) ∧
    (∀ x > 0, Real.exp n / (n : ℝ) ^ n ≤ Real.exp x / x ^ n) ∧
    (∀ x > 0, 0 < Real.exp x / x ^ n) :=
  ⟨fun x hx => problem14_deriv n hx, p14_anti n, p14_mono n hn, (problem14_a n hn).2.1,
    fun x hx => div_pos (Real.exp_pos _) (pow_pos hx _)⟩

/-- Problem 15, limits: `f → ∞` as `x → ∞` and as `x → 0⁺` (for `n ≥ 1`), `f → 0` as `x → -∞`. -/
theorem problem15_limits (n : ℕ) (hn : 1 ≤ n) :
    ApproachesInfinityAtTop (fun x => Real.exp x / x ^ n) ∧
    ApproachesInfinityAbove (fun x => Real.exp x / x ^ n) 0 ∧
    ApproachesAtBot (fun x => Real.exp x / x ^ n) 0 := by
  refine ⟨problem14_b_limit n, ?_, ?_⟩
  · rw [approachesInfinityAbove_iff]
    refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hx0 := hx.1
    have hpow : x ^ n ≤ x := by
      calc x ^ n ≤ x ^ 1 := pow_le_pow_of_le_one hx0.le hx.2.le hn
        _ = x := pow_one x
    have he : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
    rw [le_div_iff₀ (pow_pos hx0 _)]
    calc x⁻¹ * x ^ n ≤ x⁻¹ * x := mul_le_mul_of_nonneg_left hpow (inv_nonneg.2 hx0.le)
      _ = 1 := inv_mul_cancel₀ hx0.ne'
      _ ≤ Real.exp x := he
  · rw [approachesAtBot_iff]
    refine squeeze_zero_norm' ?_ Real.tendsto_exp_atBot
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos x), abs_pow]
    have h1 : 1 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
    have : 1 ≤ |x| ^ n := one_le_pow₀ h1
    exact div_le_self (Real.exp_pos x).le this

/-- Problem 15, negative `x`: the sign of `f(x)` is `(-1)ⁿ`; `f` is strictly decreasing on
`(-∞, 0)` if `n` is odd and strictly increasing there if `n` is even (`n ≥ 1`). -/
theorem problem15_neg (n : ℕ) :
    (∀ x < 0, 0 < (-1) ^ n * (Real.exp x / x ^ n)) ∧
    (Odd n → StrictAntiOn (fun x => Real.exp x / x ^ n) (Iio 0)) ∧
    (Even n → 1 ≤ n → StrictMonoOn (fun x => Real.exp x / x ^ n) (Iio 0)) := by
  refine ⟨fun x hx => ?_, fun hodd => ?_, fun heven hn => ?_⟩
  · have : (-1) ^ n * (Real.exp x / x ^ n) = Real.exp x / (-x) ^ n := by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [neg_pow x, h] <;> ring
    rw [this]; exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  · apply strictAntiOn_of_deriv_neg (convex_Iio 0) (p14_contOn n (fun x hx => (mem_Iio.1 hx).ne))
    intro x hx
    rw [interior_Iio] at hx
    have hx0 : x < 0 := hx
    rw [(p14_hasDerivAt n hx0.ne).deriv]
    have hev : Even (n + 1) := hodd.add_one
    have hp : 0 < x ^ (n + 1) := hev.pow_pos hx0.ne
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith)) hp
  · apply strictMonoOn_of_deriv_pos (convex_Iio 0) (p14_contOn n (fun x hx => (mem_Iio.1 hx).ne))
    intro x hx
    rw [interior_Iio] at hx
    have hx0 : x < 0 := hx
    rw [(p14_hasDerivAt n hx0.ne).deriv]
    have hod : Odd (n + 1) := heven.add_one
    have hp : x ^ (n + 1) < 0 := hod.pow_neg hx0
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith)) hp

/-- Problem 15, behaviour at `0⁻` (`n ≥ 1`): `f → -∞` if `n` is odd, `f → +∞` if `n` is even.
(Stated with Mathlib filters, as Spivak's Chapter 5 has no one-sided infinite limit from below.) -/
theorem problem15_zero_below (n : ℕ) (hn : 1 ≤ n) :
    (Odd n → Tendsto (fun x => Real.exp x / x ^ n) (𝓝[<] 0) atBot) ∧
    (Even n → Tendsto (fun x => Real.exp x / x ^ n) (𝓝[<] 0) atTop) := by
  -- `|f x| ≥ e^{-1} / |x|` for `-1 < x < 0`
  have key : ∀ᶠ x in 𝓝[<] (0:ℝ), Real.exp (-1) * (-x)⁻¹ ≤ Real.exp x / (-x) ^ n := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with x hx
    have hx0 : 0 < -x := by linarith [hx.2]
    have hpow : (-x) ^ n ≤ -x := by
      calc (-x) ^ n ≤ (-x) ^ 1 := pow_le_pow_of_le_one hx0.le (by linarith [hx.1]) hn
        _ = -x := pow_one _
    have he : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.2 hx.1.le
    rw [le_div_iff₀ (pow_pos hx0 _)]
    calc Real.exp (-1) * (-x)⁻¹ * (-x) ^ n ≤ Real.exp (-1) * (-x)⁻¹ * (-x) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Real.exp (-1) := by
          have hxne : x ≠ 0 := (show x < 0 by linarith).ne
          field_simp
      _ ≤ Real.exp x := he
  have hinv : Tendsto (fun x : ℝ => Real.exp (-1) * (-x)⁻¹) (𝓝[<] 0) atTop := by
    have h1 : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
      have := (continuous_neg (G := ℝ)).continuousWithinAt (s := Iio 0) (x := 0)
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using this.tendsto, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_pos.2 (mem_Iio.1 hx)
    exact (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (Real.exp_pos _)
  have hG : Tendsto (fun x : ℝ => Real.exp x / (-x) ^ n) (𝓝[<] 0) atTop :=
    tendsto_atTop_mono' _ key hinv
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · rw [← tendsto_neg_atTop_iff]
    refine hG.congr (fun x => ?_)
    rw [hodd.neg_pow]; ring
  · refine hG.congr (fun x => ?_)
    rw [heven.neg_pow]

/-! ## Problem 16 -/

/-- If `g` is differentiable at `0` with derivative `d`, then `x (g(1/x) - g(0)) → d` as
`x → ∞`. -/
theorem p16_atTop {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) :
    Tendsto (fun x => x * (g (1 / x) - g 0)) atTop (𝓝 d) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 hg
  have hinv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[≠] 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ (fun y hy => (ne_of_gt hy)))
  refine (h.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [one_div, smul_eq_mul]

/-- Problem 16(a): `lim_{y→0} log(1+y)/y = 1` (it is `log'(1)`). -/
theorem problem16_a : ApproachesLimit (fun y => Real.log (1 + y) / y) 0 1 := by
  rw [approachesLimit_iff]
  have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (one_ne_zero)
  have h := hasDerivAt_iff_tendsto_slope_zero.1 hd
  refine h.congr (fun t => ?_)
  simp [Real.log_one, smul_eq_mul, div_eq_inv_mul]

theorem p16_log_deriv : HasDerivAt (fun y => Real.log (1 + y)) 1 0 := by
  have := ((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num)
  simpa using this

/-- Problem 16(b): `lim_{x→∞} x log(1 + 1/x) = 1`. -/
theorem problem16_b : ApproachesAtTop (fun x => x * Real.log (1 + 1 / x)) 1 := by
  rw [approachesAtTop_iff]
  have := p16_atTop p16_log_deriv
  simpa using this

/-- Problem 16(c): `e = lim_{x→∞} (1 + 1/x)ˣ`. -/
theorem problem16_c : ApproachesAtTop (fun x : ℝ => (1 + 1 / x) ^ x) (Real.exp 1) := by
  rw [approachesAtTop_iff]
  exact Real.tendsto_one_add_div_rpow_exp 1

/-- Problem 16(d): `eᵃ = lim_{x→∞} (1 + a/x)ˣ`. -/
theorem problem16_d (a : ℝ) : ApproachesAtTop (fun x : ℝ => (1 + a / x) ^ x) (Real.exp a) := by
  rw [approachesAtTop_iff]
  exact Real.tendsto_one_add_div_rpow_exp a

/-- Problem 16(e): `log b = lim_{x→∞} x (b^{1/x} - 1)` for `b > 0`. -/
theorem problem16_e {b : ℝ} (hb : 0 < b) :
    ApproachesAtTop (fun x : ℝ => x * (b ^ (1 / x) - 1)) (Real.log b) := by
  rw [approachesAtTop_iff]
  have hd : HasDerivAt (fun y : ℝ => b ^ y) (Real.log b) 0 := by
    simpa using (Real.hasStrictDerivAt_const_rpow hb 0).hasDerivAt
  have := p16_atTop hd
  simpa using this

/-! ## Problem 17 -/

theorem p17_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x * Real.log (1 + 1 / x))
      (Real.log (1 + 1 / x) - 1 / (x + 1)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + 1 / x) (-(x ^ 2)⁻¹) x := by
    have := (hasDerivAt_inv hx.ne').const_add 1
    simpa [one_div] using this
  have hpos : 0 < 1 + 1 / x := by positivity
  have := HasDerivAt.mul (c := fun y => y) (d := fun y => Real.log (1 + 1 / y))
    (hasDerivAt_id' x) (h1.log hpos.ne')
  refine this.congr_deriv ?_
  have key : x * (-(x ^ 2)⁻¹ / (1 + 1 / x)) = -(1 / (x + 1)) := by
    field_simp
    try ring
  show 1 * Real.log (1 + 1 / x) + x * (-(x ^ 2)⁻¹ / (1 + 1 / x)) = _
  rw [key]; ring

theorem p17_eq {x : ℝ} (hx : 0 < x) :
    (1 + 1 / x) ^ x = Real.exp (x * Real.log (1 + 1 / x)) := by
  rw [Real.rpow_def_of_pos (by positivity), mul_comm]

/-- Problem 17: `(1 + 1/x)ˣ` is strictly increasing on `(0, ∞)`. -/
theorem problem17_mono : StrictMonoOn (fun x : ℝ => (1 + 1 / x) ^ x) (Ioi 0) := by
  have hg : StrictMonoOn (fun x => x * Real.log (1 + 1 / x)) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (p17_hasDerivAt hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    rw [(p17_hasDerivAt hx0).deriv]
    -- `log (x/(x+1)) < x/(x+1) - 1 = -1/(x+1)`
    have hq : 0 < x / (x + 1) := by positivity
    have hq1 : x / (x + 1) ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith
    have h := Real.log_lt_sub_one_of_pos hq hq1
    have he : Real.log (x / (x + 1)) = -Real.log (1 + 1 / x) := by
      rw [← Real.log_inv]; congr 1; field_simp; try ring
    have he2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by rw [div_sub_one (by linarith)]; ring
    rw [he, he2] at h
    linarith
  intro x hx y hy hxy
  simp only
  rw [p17_eq hx, p17_eq hy]
  exact Real.exp_lt_exp.2 (hg hx hy hxy)

/-- Problem 17: `(1 + 1/x)ˣ → e` as `x → ∞` (Problem 16(c)). -/
theorem problem17_top : ApproachesAtTop (fun x : ℝ => (1 + 1 / x) ^ x) (Real.exp 1) :=
  problem16_c

/-- Problem 17: `(1 + 1/x)ˣ < e` for all `x > 0`. -/
theorem problem17_lt_e : ∀ x > 0, (1 + 1 / x) ^ x < Real.exp 1 := by
  intro x hx
  have hlim := Real.tendsto_one_add_div_rpow_exp 1
  have hx1 : (0:ℝ) < x + 1 := by linarith
  have hle : (1 + 1 / (x + 1)) ^ (x + 1) ≤ Real.exp 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with z hz
    exact problem17_mono.monotoneOn (mem_Ioi.2 hx1) (mem_Ioi.2 (by linarith)) hz
  exact lt_of_lt_of_le (problem17_mono (mem_Ioi.2 hx) (mem_Ioi.2 hx1) (by linarith)) hle

/-- Problem 17: `(1 + 1/x)ˣ → 1` as `x → 0⁺`. -/
theorem problem17_zero : ApproachesAbove (fun x : ℝ => (1 + 1 / x) ^ x) 0 1 := by
  rw [approachesAbove_iff]
  have h1 : Tendsto (fun x : ℝ => x * Real.log (x + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x * Real.log (x + 1)) 0 :=
      continuousAt_id.mul ((Real.continuousAt_log (by norm_num)).comp
        (continuousAt_id.add continuousAt_const))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h2 := (h1.sub (p12_d_tendsto 1)).rexp
  rw [sub_zero, Real.exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  rw [p17_eq hx0, pow_one, ← mul_sub, ← Real.log_div (by linarith) hx0.ne']
  congr 3
  field_simp

/-! ## Problem 18 -/

/-- Problem 18: compounding `k` times a year at rate `a` percent turns `1` dollar into
`(1 + (a/100)/k)ᵏ`; the least upper bound of these amounts (continuous compounding) is
`e^{a/100}`. -/
theorem problem18 {a : ℝ} (ha : 0 ≤ a) :
    IsLUB {y | ∃ k : ℕ, 1 ≤ k ∧ y = (1 + (a / 100) / k) ^ k} (Real.exp (a / 100)) ∧
    sSup {y | ∃ k : ℕ, 1 ≤ k ∧ y = (1 + (a / 100) / k) ^ k} = Real.exp (a / 100) := by
  set r := a / 100
  have hr : 0 ≤ r := by positivity
  have hlub : IsLUB {y | ∃ k : ℕ, 1 ≤ k ∧ y = (1 + r / k) ^ k} (Real.exp r) := by
    constructor
    · rintro y ⟨k, hk, rfl⟩
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk
      calc (1 + r / k) ^ k ≤ (Real.exp (r / k)) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            linarith [Real.add_one_le_exp (r / k)]
        _ = Real.exp r := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
    · intro b hb
      refine le_of_tendsto (Real.tendsto_one_add_div_pow_exp r) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact hb ⟨k, hk, rfl⟩
  exact ⟨hlub, hlub.csSup_eq ⟨_, 1, le_rfl, rfl⟩⟩

/-! ## Problem 19 -/

/-- Problem 19(a): for `f(x) = log |x|`, `f'(x) = 1/x` for `x ≠ 0`. -/
theorem problem19_a {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => Real.log |x|) x (1 / x) := by
  have : (fun x => Real.log |x|) = Real.log := funext Real.log_abs
  rw [this, one_div]
  exact Bridge.of_hasDerivAt (Real.hasDerivAt_log hx)

/-- Problem 19(b), pointwise form: if `f'(x) = d` and `f(x) ≠ 0`, then
`(log |f|)'(x) = d / f(x)`. -/
theorem p19_b_at {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAtPoint f x d) (hx : f x ≠ 0) :
    HasDerivAtPoint (fun x => Real.log |f x|) x (d / f x) := by
  have : (fun x => Real.log |f x|) = fun x => Real.log (f x) := funext fun y => Real.log_abs _
  rw [this]
  exact Bridge.of_hasDerivAt ((Bridge.to_hasDerivAt hf).log hx)

/-- Problem 19(b): if `f(x) ≠ 0` for all `x` (and `f` is differentiable with derivative `f'`),
then `(log |f|)' = f'/f`. -/
theorem problem19_b {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x)) (h0 : ∀ x, f x ≠ 0) :
    ∀ x, HasDerivAtPoint (fun x => Real.log |f x|) x (f' x / f x) :=
  fun x => p19_b_at (hf x) (h0 x)




/-! ## Problems 20–26 and 33: differential equations `f' = c f` and relatives -/

/-- Zero derivative on an open interval forces a constant (MVT). -/
theorem p20_const {f : ℝ → ℝ} {p q : ℝ} (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x 0) {x y : ℝ}
    (hx : x ∈ Ioo p q) (hy : y ∈ Ioo p q) : f x = f y := by
  have hd : ∀ z ∈ Ioo p q, HasDerivAt f 0 z := fun z hz => Bridge.to_hasDerivAt (hf z hz)
  have key : ∀ a b, a ∈ Ioo p q → b ∈ Ioo p q → a < b → f a = f b := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Ioo p q := fun z hz => ⟨ha.1.trans_le hz.1, hz.2.trans_lt hb.2⟩
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) hab
      (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [eq_div_iff hne, zero_mul] at h
    linarith
  rcases lt_trichotomy x y with h | rfl | h
  · exact key x y hx hy h
  · rfl
  · exact (key y x hy hx h).symm

theorem p20_hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun x => Real.exp (c * x)) (c * Real.exp (c * x)) x := by
  have := ((hasDerivAt_id' x).const_mul c).exp
  exact this.congr_deriv (by ring)

/-- If `f' = c f` at `x`, then `f / e^{cx}` has derivative `0` at `x`. -/
theorem p20_deriv_quot {f : ℝ → ℝ} {c x : ℝ} (h : HasDerivAt f (c * f x) x) :
    HasDerivAt (fun x => f x / Real.exp (c * x)) 0 x := by
  have := h.div (p20_hasDerivAt_exp_mul c x) (Real.exp_pos _).ne'
  exact this.congr_deriv (by ring)

/-- A continuous function that never vanishes on `(p, q)` has constant sign there (IVT). -/
theorem p20_sameSign {f : ℝ → ℝ} {p q : ℝ} (hc : ∀ x ∈ Ioo p q, ContinuousAt f x)
    (h0 : ∀ x ∈ Ioo p q, f x ≠ 0) {x m : ℝ} (hx : x ∈ Ioo p q) (hm : m ∈ Ioo p q) :
    0 < f x * f m := by
  have hsub : uIcc x m ⊆ Ioo p q := (Set.ordConnected_Ioo).uIcc_subset hx hm
  have hco : ContinuousOn f (uIcc x m) := fun z hz => (hc z (hsub hz)).continuousWithinAt
  have hivt := intermediate_value_uIcc hco
  by_contra hneg
  push_neg at hneg
  have h0mem : (0:ℝ) ∈ uIcc (f x) (f m) := by
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne (h0 x hx) with h1 | h1 <;> rcases lt_or_gt_of_ne (h0 m hm) with h2 | h2
    · nlinarith
    · left; exact ⟨h1.le, h2.le⟩
    · right; exact ⟨h2.le, h1.le⟩
    · nlinarith
  obtain ⟨z, hz, hfz⟩ := hivt h0mem
  exact h0 z (hsub hz) hfz

/-- **Problem 20(a).** If `f' = c f` on an open interval `(p, q)` and `f` is never `0` there,
then (using `(log |f|)' = f'/f`, Problem 19(b)) `|f(x)| = l e^{cx}` for some `l > 0`, and
consequently `f(x) = k e^{cx}` for some `k`. -/
theorem problem20_a {f : ℝ → ℝ} {c p q : ℝ} (hpq : p < q)
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (c * f x)) (h0 : ∀ x ∈ Ioo p q, f x ≠ 0) :
    (∃ l > 0, ∀ x ∈ Ioo p q, |f x| = l * Real.exp (c * x)) ∧
      ∃ k, ∀ x ∈ Ioo p q, f x = k * Real.exp (c * x) := by
  set m := (p + q) / 2
  have hm : m ∈ Ioo p q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  -- `H = log |f| - c x` has derivative `f'/f - c = 0`
  have hH : ∀ x ∈ Ioo p q, HasDerivAtPoint (fun y => Real.log |f y| - c * y) x 0 := by
    intro x hx
    have hd := (Bridge.to_hasDerivAt (hf x hx)).log (h0 x hx)
    have h2 := hd.sub ((hasDerivAt_id' x).const_mul c)
    apply Bridge.of_hasDerivAt
    simp only [Real.log_abs]
    exact h2.congr_deriv (by rw [mul_div_assoc, div_self (h0 x hx)]; ring)
  have habs : ∀ x ∈ Ioo p q, |f x| = |f m| / Real.exp (c * m) * Real.exp (c * x) := by
    intro x hx
    have e1 := p20_const hH hx hm
    have hfx : 0 < |f x| := abs_pos.mpr (h0 x hx)
    have hfm : 0 < |f m| := abs_pos.mpr (h0 m hm)
    calc |f x| = Real.exp (Real.log |f x|) := (Real.exp_log hfx).symm
      _ = Real.exp (Real.log |f m| - c * m + c * x) := by congr 1; linarith
      _ = _ := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_log hfm]
  refine ⟨⟨|f m| / Real.exp (c * m), div_pos (abs_pos.mpr (h0 m hm)) (Real.exp_pos _), habs⟩,
    f m / Real.exp (c * m), fun x hx => ?_⟩
  have hc : ∀ x ∈ Ioo p q, ContinuousAt f x :=
    fun x hx => (Bridge.to_hasDerivAt (hf x hx)).continuousAt
  have hs := p20_sameSign hc h0 hx hm
  have hax := habs x hx
  rcases lt_or_gt_of_ne (h0 m hm) with hneg | hpos
  · have hfx : f x < 0 := by nlinarith
    rw [abs_of_neg hfx, abs_of_neg hneg] at hax
    have : f x = -(-f m / Real.exp (c * m) * Real.exp (c * x)) := by linarith
    rw [this]; ring
  · have hfx : 0 < f x := by nlinarith
    rw [abs_of_pos hfx, abs_of_pos hpos] at hax
    exact hax

/-- **Problem 20(c).** If `f' = c f` on `(p, q)`, then `f(x) = k e^{cx}` there: the function
`g(x) = f(x)/e^{cx}` has `g' = 0`, so it is constant. -/
theorem problem20_c {f : ℝ → ℝ} {c p q : ℝ}
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (c * f x)) :
    ∃ k, ∀ x ∈ Ioo p q, f x = k * Real.exp (c * x) := by
  rcases le_or_gt q p with hqp | hpq
  · exact ⟨0, fun x hx => absurd (hx.1.trans hx.2) (not_lt.mpr hqp)⟩
  set m := (p + q) / 2
  have hm : m ∈ Ioo p q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hg : ∀ x ∈ Ioo p q, HasDerivAtPoint (fun x => f x / Real.exp (c * x)) x 0 :=
    fun x hx => Bridge.of_hasDerivAt (p20_deriv_quot (Bridge.to_hasDerivAt (hf x hx)))
  refine ⟨f m / Real.exp (c * m), fun x hx => ?_⟩
  have := p20_const hg hx hm
  rw [← this]
  field_simp [(Real.exp_pos (c * x)).ne']

/-- **Problem 20(b).** The conclusion of 20(a) holds without assuming `f` never vanishes:
if `f' = c f` on `(p, q)` then `f(x) = k e^{cx}` there. (Proved here by the method of part (c);
Spivak's hint is formalized separately as `problem20_b_hint` / `problem20_b_hint_right`.) -/
theorem problem20_b {f : ℝ → ℝ} {c p q : ℝ}
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (c * f x)) :
    ∃ k, ∀ x ∈ Ioo p q, f x = k * Real.exp (c * x) :=
  problem20_c hf

/-- **Problem 20(b), hint (left endpoint).** If `f' = c f` on `(p, q)`, and `f` is nowhere `0` on
an open subinterval `(a, b)` whose endpoint `a` lies in `(p, q)`, then `f(a) ≠ 0`: by 20(a),
`f = k e^{cx}` with `k ≠ 0` on `(a, b)`, and by continuity `f(a) = k e^{ca} ≠ 0`. -/
theorem problem20_b_hint {f : ℝ → ℝ} {c p q a b : ℝ}
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (c * f x)) (ha : a ∈ Ioo p q) (hab : a < b)
    (hbq : b ≤ q) (hnz : ∀ x ∈ Ioo a b, f x ≠ 0) : f a ≠ 0 := by
  have hsub : Ioo a b ⊆ Ioo p q := fun x hx => ⟨ha.1.trans hx.1, hx.2.trans_le hbq⟩
  obtain ⟨_, k, hk⟩ := problem20_a hab (fun x hx => hf x (hsub hx)) hnz
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hk0 : k ≠ 0 := by
    intro h; apply hnz _ hmid; rw [hk _ hmid, h, zero_mul]
  have hfa : ContinuousAt f a := (Bridge.to_hasDerivAt (hf a ha)).continuousAt
  set D := fun y => f y - k * Real.exp (c * y)
  have hD : ContinuousAt D a := by
    simp only [D]; fun_prop
  have h1 : Tendsto D (𝓝[>] a) (𝓝 (D a)) := hD.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : D =ᶠ[𝓝[>] a] fun _ => (0:ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) (fun y hy => by simp [D, hk y hy])
  have h3 : D a = 0 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  simp only [D, sub_eq_zero] at h3
  rw [h3]
  exact mul_ne_zero hk0 (Real.exp_pos _).ne'

/-- **Problem 20(b), hint (right endpoint).** Same as `problem20_b_hint` for the right endpoint:
if `f ≠ 0` on `(a, b)` with `b ∈ (p, q)`, then `f(b) ≠ 0`. -/
theorem problem20_b_hint_right {f : ℝ → ℝ} {c p q a b : ℝ}
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (c * f x)) (hb : b ∈ Ioo p q) (hab : a < b)
    (hpa : p ≤ a) (hnz : ∀ x ∈ Ioo a b, f x ≠ 0) : f b ≠ 0 := by
  have hsub : Ioo a b ⊆ Ioo p q := fun x hx => ⟨hpa.trans_lt hx.1, hx.2.trans hb.2⟩
  obtain ⟨_, k, hk⟩ := problem20_a hab (fun x hx => hf x (hsub hx)) hnz
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hk0 : k ≠ 0 := by
    intro h; apply hnz _ hmid; rw [hk _ hmid, h, zero_mul]
  have hfb : ContinuousAt f b := (Bridge.to_hasDerivAt (hf b hb)).continuousAt
  set D := fun y => f y - k * Real.exp (c * y)
  have hD : ContinuousAt D b := by
    simp only [D]; fun_prop
  have h1 : Tendsto D (𝓝[<] b) (𝓝 (D b)) := hD.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : D =ᶠ[𝓝[<] b] fun _ => (0:ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) (fun y hy => by simp [D, hk y hy])
  have h3 : D b = 0 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  simp only [D, sub_eq_zero] at h3
  rw [h3]
  exact mul_ne_zero hk0 (Real.exp_pos _).ne'

/-- **Problem 20(d).** If `f' = f g'` on `(p, q)` (with `g` differentiable there), then
`f(x) = k e^{g(x)}` for some `k`: `f e^{-g}` has derivative `0`. -/
theorem problem20_d {f g g' : ℝ → ℝ} {p q : ℝ}
    (hg : ∀ x ∈ Ioo p q, HasDerivAtPoint g x (g' x))
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (f x * g' x)) :
    ∃ k, ∀ x ∈ Ioo p q, f x = k * Real.exp (g x) := by
  rcases le_or_gt q p with hqp | hpq
  · exact ⟨0, fun x hx => absurd (hx.1.trans hx.2) (not_lt.mpr hqp)⟩
  set m := (p + q) / 2
  have hm : m ∈ Ioo p q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hK : ∀ x ∈ Ioo p q, HasDerivAtPoint (fun x => f x / Real.exp (g x)) x 0 := by
    intro x hx
    have he := (Bridge.to_hasDerivAt (hg x hx)).exp
    have := (Bridge.to_hasDerivAt (hf x hx)).div he (Real.exp_pos _).ne'
    apply Bridge.of_hasDerivAt
    exact this.congr_deriv (by ring)
  refine ⟨f m / Real.exp (g m), fun x hx => ?_⟩
  have := p20_const hK hx hm
  rw [← this]
  field_simp [(Real.exp_pos (g x)).ne']

/-- **Problem 21(a).** Radioactive decay: if `A' = c A` (for all `t`), then
`A(t) = A₀ e^{ct}` with `A₀ = A(0)`. -/
theorem problem21_a {A : ℝ → ℝ} {c : ℝ} (hA : ∀ t, HasDerivAtPoint A t (c * A t)) (t : ℝ) :
    A t = A 0 * Real.exp (c * t) := by
  have hG : ∀ x, HasDerivAtPoint (fun x => A x / Real.exp (c * x)) x 0 := fun x =>
    Bridge.of_hasDerivAt (p20_deriv_quot (Bridge.to_hasDerivAt (hA x)))
  have := Chapter11.const_of_deriv_zero hG t 0
  simp only [mul_zero, Real.exp_zero, div_one] at this
  rw [div_eq_iff (Real.exp_pos _).ne'] at this
  exact this

/-- **Problem 21(b).** Half-life: if `A' = c A` with `c < 0` (decay), then `τ = -log 2 / c > 0`
satisfies `A(t + τ) = A(t)/2` for all `t`.
**Correction to Spivak:** the problem tacitly needs `c < 0` (a *diminishing* substance); for
`c ≥ 0` and `A(0) ≠ 0` no such `τ > 0` exists (`problem21_b_needs_decay`). -/
theorem problem21_b {A : ℝ → ℝ} {c : ℝ} (hA : ∀ t, HasDerivAtPoint A t (c * A t)) (hc : c < 0) :
    ∃ τ > 0, τ = -Real.log 2 / c ∧ ∀ t, A (t + τ) = A t / 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨-Real.log 2 / c, div_pos_of_neg_of_neg (by linarith) hc, rfl, fun t => ?_⟩
  rw [problem21_a hA (t + _), problem21_a hA t]
  have hc0 : c ≠ 0 := hc.ne
  have hcd : c * (Real.log 2 / c) = Real.log 2 := by field_simp
  have : c * (t + -Real.log 2 / c) = c * t + -Real.log 2 := by linear_combination -hcd
  rw [this, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

/-- **Problem 21(b), necessity of decay.** If `A' = c A` with `c ≥ 0` and `A(0) ≠ 0`, there is no
half-life. -/
theorem problem21_b_needs_decay {A : ℝ → ℝ} {c : ℝ} (hA : ∀ t, HasDerivAtPoint A t (c * A t))
    (hc : 0 ≤ c) (hA0 : A 0 ≠ 0) : ¬ ∃ τ > 0, ∀ t, A (t + τ) = A t / 2 := by
  rintro ⟨τ, hτ, h⟩
  have h0 := h 0
  rw [zero_add, problem21_a hA τ] at h0
  have he : Real.exp (c * τ) = 1 / 2 := by
    have : A 0 * (Real.exp (c * τ) - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hA0
    · linarith
  have := Real.one_le_exp (mul_nonneg hc hτ.le)
  linarith

/-- **Problem 22.** Newton's law of cooling: if `T' = c (T - M)` then
`T(t) = M + (T₀ - M) e^{ct}`, where `T₀ = T(0)`.
**Correction to Spivak (answer section):** p. 640 concludes `T(t) = M + T₀e^{ct}` with
`T₀ = T(0)`, dropping the `- M`: the constant produced by Problem 20 is `k = T(0) - M`, not
`T(0)`.  (As printed the formula fails already at `t = 0`, giving `T(0) = M + T(0)`.) -/
theorem problem22 {T : ℝ → ℝ} {c M : ℝ} (hT : ∀ t, HasDerivAtPoint T t (c * (T t - M)))
    (t : ℝ) : T t = M + (T 0 - M) * Real.exp (c * t) := by
  have hA : ∀ t, HasDerivAtPoint (fun t => T t - M) t (c * (T t - M)) := fun t =>
    Bridge.of_hasDerivAt ((Bridge.to_hasDerivAt (hT t)).sub_const M)
  have := problem21_a hA t
  linarith

/-- `x ↦ ∫₀ˣ f` is continuous when `f` is integrable on every bounded interval. -/
theorem p23_cont {f : ℝ → ℝ} (hint : ∀ a b, a < b → Integrable f a b) (x0 : ℝ) :
    ContinuousAtPoint (fun x => integral f 0 x) x0 := by
  set R := |x0| + 1
  have hR : -R < R := by simp only [R]; linarith [abs_nonneg x0]
  have hI := hint (-R) R hR
  obtain ⟨M, hM⟩ := hI.1
  set M' := |M| + 1
  have hM'pos : 0 < M' := by simp only [M']; linarith [abs_nonneg M]
  have hbd : ∀ t ∈ Icc (-R) R, -M' ≤ f t ∧ f t ≤ M' := fun t ht => by
    have := abs_le.mp ((hM t ht).trans (le_abs_self M))
    constructor <;> linarith
  have hx0 : x0 ∈ Icc (-R) R := by
    simp only [R]; constructor <;> linarith [neg_abs_le x0, le_abs_self x0]
  have h0 : (0:ℝ) ∈ Icc (-R) R := by constructor <;> linarith
  intro ε hε
  refine ⟨min 1 (ε / M'), lt_min one_pos (div_pos hε hM'pos), fun x hx => ?_⟩
  have hx1 : |x - x0| < 1 := hx.trans_le (min_le_left _ _)
  have hx2 : |x - x0| < ε / M' := hx.trans_le (min_le_right _ _)
  have hxI : x ∈ Icc (-R) R := by
    rw [abs_lt] at hx1
    simp only [R]; constructor <;> linarith [neg_abs_le x0, le_abs_self x0]
  have e1 := integral_add_general hI (a := -R) (c := 0) (b := x) ⟨le_rfl, hR.le⟩ hxI h0
  have e2 := integral_add_general hI (a := -R) (c := 0) (b := x0) ⟨le_rfl, hR.le⟩ hx0 h0
  have key : |integral f 0 x - integral f 0 x0| ≤ M' * |x - x0| := by
    rcases lt_trichotomy x0 x with h | rfl | h
    · have := integral_bounds hI x0 x (-M') M' hx0.1 h hxI.2
        (fun t ht => hbd t ⟨hx0.1.trans ht.1, ht.2.trans hxI.2⟩)
      rw [abs_of_pos (sub_pos.mpr h), abs_le]
      constructor <;> nlinarith [this.1, this.2]
    · simp
    · have := integral_bounds hI x x0 (-M') M' hxI.1 h hx0.2
        (fun t ht => hbd t ⟨hxI.1.trans ht.1, ht.2.trans hx0.2⟩)
      rw [abs_of_neg (sub_neg.mpr h), abs_le]
      constructor <;> nlinarith [this.1, this.2]
  have : M' * |x - x0| < ε := by rwa [lt_div_iff₀' hM'pos] at hx2
  exact lt_of_le_of_lt key this

/-- **Problem 23.** If `f` is integrable on every bounded interval and `f(x) = ∫₀ˣ f` for all
`x`, then `f = 0`. (Then `f` is continuous, so `f' = f` by the FTC, `f = c eˣ`, and `f(0) = 0`.) -/
theorem problem23 {f : ℝ → ℝ} (hint : ∀ a b, a < b → Integrable f a b)
    (h : ∀ x, f x = integral f 0 x) : ∀ x, f x = 0 := by
  have hfe : f = fun x => integral f 0 x := funext h
  have hc : Chapter14.Cont f := fun x0 => by
    have := p23_cont hint x0
    rw [← hfe] at this
    exact this
  have hd : ∀ x, HasDerivAtPoint f x (f x) := fun x => by
    have := ftc_global hc 0 x
    rw [← hfe] at this
    exact this
  obtain ⟨C, hC⟩ := theorem5 hd
  have h0 : f 0 = 0 := by rw [h 0, integral_self]
  rw [hC 0, expS_zero, mul_one] at h0
  intro x
  rw [hC x, h0, zero_mul]

/-- FTC (second form) for a continuous integrand with an everywhere antiderivative. -/
theorem p24_ftc2 {f F : ℝ → ℝ} (hf : Continuous f) (hF : ∀ x, HasDerivAt F (f x) x)
    (a b : ℝ) : integral f a b = F b - F a := by
  rw [integral_eq_intervalIntegral_of_continuous hf]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)

theorem p24_continuous {f : ℝ → ℝ} (hf : Chapter14.Cont f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => Bridge.to_continuousAt (hf x)

/-- **Problem 24(i).** There is no function (continuous or not) with `∫₀ˣ f = eˣ` for all `x`:
at `x = 0` the left side is `0` and the right side is `1`. -/
theorem problem24_i (f : ℝ → ℝ) : ¬ ∀ x, integral f 0 x = Real.exp x := by
  intro h
  have := h 0
  rw [integral_self, Real.exp_zero] at this
  norm_num at this

/-- **Problem 24(ii).** For continuous `f`: `∫₀^{x²} f = 1 - e^{2x²}` for all `x` iff
`f(y) = -2 e^{2y}` for all `y ≥ 0` (the values of `f` on `y < 0` are arbitrary). -/
theorem problem24_ii {f : ℝ → ℝ} (hf : Chapter14.Cont f) :
    (∀ x, integral f 0 (x ^ 2) = 1 - Real.exp (2 * x ^ 2)) ↔
      ∀ y ≥ 0, f y = -2 * Real.exp (2 * y) := by
  have hfc := p24_continuous hf
  have hG : ∀ y, HasDerivAt (fun y => 1 - Real.exp (2 * y)) (-2 * Real.exp (2 * y)) y := by
    intro y
    have := (p20_hasDerivAt_exp_mul 2 y).const_sub 1
    exact this.congr_deriv (by ring)
  constructor
  · intro h
    have hy : ∀ y, 0 ≤ y → integral f 0 y = 1 - Real.exp (2 * y) := fun y hy => by
      have := h (Real.sqrt y)
      rwa [Real.sq_sqrt hy] at this
    have hpos : ∀ y, 0 < y → f y = -2 * Real.exp (2 * y) := by
      intro y hy0
      have h1 : HasDerivAt (fun y => integral f 0 y) (f y) y :=
        Bridge.to_hasDerivAt (ftc_global hf 0 y)
      have h2 : HasDerivAt (fun y => integral f 0 y) (-2 * Real.exp (2 * y)) y :=
        (hG y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hy0) (fun z hz => hy z (le_of_lt hz)))
      exact h1.unique h2
    have hclosed : IsClosed {y | f y = -2 * Real.exp (2 * y)} :=
      isClosed_eq hfc (by fun_prop)
    have hsub : closure (Ioi (0:ℝ)) ⊆ {y | f y = -2 * Real.exp (2 * y)} :=
      closure_minimal (fun y hy => hpos y hy) hclosed
    rw [closure_Ioi] at hsub
    exact fun y hy => hsub hy
  · intro h x
    have hx : (0:ℝ) ≤ x ^ 2 := sq_nonneg x
    rw [integral_congr_uIcc (g := fun y => -2 * Real.exp (2 * y)) (fun y hy => by
      rw [uIcc_of_le hx] at hy; exact h y hy.1)]
    rw [p24_ftc2 (by fun_prop) hG]
    simp

/-- **Problem 25**, variant with integrand `g` (the book prints the integrand as the product
`f g`, which is `problem25_printed`): given a differentiable `f`, find all continuous `g` with
`∫₀^{f(x)} g = g(f(x)) - 1` (another variant, `∫₀ˣ f g = g(x) - 1`, is `problem25_alt`).
Answer: if `f` takes the value `0` somewhere, the condition holds iff `g(y) = e^y` for every `y`
in the range of `f` (values of `g` off the range are arbitrary).
Proof: `h(y) = 1 + ∫₀ʸ g` has `h' = g`; on the range, `g = h`, so `x ↦ h(f(x)) e^{-f(x)}`
has derivative `0`, hence is `h(0) = 1`. -/
theorem problem25 {f f' g : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : Chapter14.Cont g) (hz : ∃ x0, f x0 = 0) :
    (∀ x, integral g 0 (f x) = g (f x) - 1) ↔ ∀ x, g (f x) = Real.exp (f x) := by
  obtain ⟨x0, hx0⟩ := hz
  have hfd : ∀ x, HasDerivAt f (f' x) x := fun x => Bridge.to_hasDerivAt (hf x)
  have hH : ∀ y, HasDerivAt (fun y => 1 + integral g 0 y) (g y) y := fun y =>
    (Bridge.to_hasDerivAt (ftc_global hg 0 y)).const_add 1
  constructor
  · intro h
    have hK : ∀ x, HasDerivAtPoint
        (fun x => (1 + integral g 0 (f x)) * Real.exp (-f x)) x 0 := by
      intro x
      have h1 := (hH (f x)).comp x (hfd x)
      have h2 := (hfd x).neg.exp
      have h3 : HasDerivAt (fun x => (1 + integral g 0 (f x)) * Real.exp (-f x)) _ x := h1.mul h2
      apply Bridge.of_hasDerivAt
      refine h3.congr_deriv ?_
      simp only [Function.comp, Pi.neg_apply]
      rw [h x]; ring
    intro x
    have hk := Chapter11.const_of_deriv_zero hK x x0
    simp only [hx0, integral_self, add_zero, neg_zero, Real.exp_zero, mul_one] at hk
    have he : 1 + integral g 0 (f x) = Real.exp (f x) := by
      calc 1 + integral g 0 (f x)
          = ((1 + integral g 0 (f x)) * Real.exp (-f x)) * Real.exp (f x) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (f x) := by rw [hk, one_mul]
    linarith [h x]
  · intro h x
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfd x).continuousAt
    have hon : ∀ y ∈ uIcc 0 (f x), g y = Real.exp y := by
      intro y hy
      rw [← hx0] at hy
      obtain ⟨z, _, rfl⟩ := intermediate_value_uIcc hfc.continuousOn hy
      exact h z
    rw [integral_congr_uIcc hon, p24_ftc2 Real.continuous_exp (fun y => Real.hasDerivAt_exp y),
      Real.exp_zero, h x]

/-- **Problem 25, necessity of `f` taking the value `0`.** Without that hypothesis the answer can
differ: for `f ≡ 1` and `g(y) = 2y`, `∫₀^{f(x)} g = 1 = g(f(x)) - 1`, but `g(1) = 2 ≠ e`. -/
theorem problem25_counterexample :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAtPoint f x 0) ∧ Chapter14.Cont g ∧
      (∀ x, integral g 0 (f x) = g (f x) - 1) ∧ ¬ ∀ x, g (f x) = Real.exp (f x) := by
  refine ⟨fun _ => 1, fun y => 2 * y, fun x => Bridge.of_hasDerivAt (hasDerivAt_const x 1),
    fun x => Bridge.of_continuousAt (by fun_prop), fun x => ?_, fun h => ?_⟩
  · have hF : ∀ y, HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := fun y => by
      simpa using hasDerivAt_pow 2 y
    rw [p24_ftc2 (by fun_prop) hF]
    norm_num
  · have := h 0
    have h2 := Real.add_one_lt_exp (one_ne_zero)
    simp only at this
    linarith

/-- **Problem 25, alternative reading** `∫₀ˣ f g = g(x) - 1` (for continuous `f`): the continuous
solutions are exactly `g(x) = e^{∫₀ˣ f}` (compare Problem 20(d)). -/
theorem problem25_alt {f g : ℝ → ℝ} (hf : Chapter14.Cont f) (hg : Chapter14.Cont g) :
    (∀ x, integral (fun t => f t * g t) 0 x = g x - 1) ↔
      ∀ x, g x = Real.exp (integral f 0 x) := by
  have hfg : Chapter14.Cont (fun t => f t * g t) := fun x =>
    Bridge.of_continuousAt ((Bridge.to_continuousAt (hf x)).mul (Bridge.to_continuousAt (hg x)))
  have hF : ∀ x, HasDerivAt (fun x => integral f 0 x) (f x) x := fun x =>
    Bridge.to_hasDerivAt (ftc_global hf 0 x)
  have hI : ∀ x, HasDerivAt (fun x => integral (fun t => f t * g t) 0 x) (f x * g x) x :=
    fun x => Bridge.to_hasDerivAt (ftc_global hfg 0 x)
  constructor
  · intro h
    have hge : g = fun x => integral (fun t => f t * g t) 0 x + 1 := funext fun x => by
      rw [h x]; ring
    have hgd : ∀ x, HasDerivAt g (f x * g x) x := fun x => by
      exact ((hI x).add_const 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => congrFun hge y)
    have hK : ∀ x, HasDerivAtPoint (fun x => g x * Real.exp (-integral f 0 x)) x 0 := by
      intro x
      have := (hgd x).mul (hF x).neg.exp
      apply Bridge.of_hasDerivAt
      exact this.congr_deriv (by ring)
    intro x
    have hk := Chapter11.const_of_deriv_zero hK x 0
    have hg0 : g 0 = 1 := by have := h 0; rw [integral_self] at this; linarith
    simp only [integral_self, neg_zero, Real.exp_zero, mul_one, hg0] at hk
    calc g x = (g x * Real.exp (-integral f 0 x)) * Real.exp (integral f 0 x) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (integral f 0 x) := by rw [hk, one_mul]
  · intro h
    have hL : ∀ x, HasDerivAtPoint
        (fun x => integral (fun t => f t * g t) 0 x - Real.exp (integral f 0 x)) x 0 := by
      intro x
      have := (hI x).sub (hF x).exp
      apply Bridge.of_hasDerivAt
      exact this.congr_deriv (by rw [h x]; ring)
    intro x
    have := Chapter11.const_of_deriv_zero hL x 0
    simp only [integral_self, Real.exp_zero] at this
    rw [h x]; linarith

/-- **Problem 25, as printed** (p. 353): given a differentiable `f`, find all continuous `g`
with `∫₀^{f(x)} f g = g(f(x)) - 1` (the integrand really is the product `f·g`).
Answer: if `f` takes the value `0` somewhere, the condition holds iff
`g(y) = e^{∫₀ʸ f}` for every `y` in the range of `f` (values of `g` off the range are
arbitrary). Proof: `H(y) = 1 + ∫₀ʸ f g` has `H' = f g`; on the range `g = H`, so
`x ↦ H(f(x)) e^{-∫₀^{f(x)} f}` has derivative `0`, hence is `H(0) = 1`. -/
theorem problem25_printed {f f' g : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : Chapter14.Cont g) (hz : ∃ x0, f x0 = 0) :
    (∀ x, integral (fun t => f t * g t) 0 (f x) = g (f x) - 1) ↔
      ∀ x, g (f x) = Real.exp (integral f 0 (f x)) := by
  obtain ⟨x0, hx0⟩ := hz
  have hfd : ∀ x, HasDerivAt f (f' x) x := fun x => Bridge.to_hasDerivAt (hf x)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfd x).continuousAt
  have hfC : Chapter14.Cont f := fun x => Bridge.of_continuousAt hfc.continuousAt
  have hfg : Chapter14.Cont (fun t => f t * g t) := fun x =>
    Bridge.of_continuousAt (hfc.continuousAt.mul (Bridge.to_continuousAt (hg x)))
  have hF : ∀ y, HasDerivAt (fun y => integral f 0 y) (f y) y := fun y =>
    Bridge.to_hasDerivAt (ftc_global hfC 0 y)
  have hH : ∀ y, HasDerivAt (fun y => 1 + integral (fun t => f t * g t) 0 y) (f y * g y) y :=
    fun y => (Bridge.to_hasDerivAt (ftc_global hfg 0 y)).const_add 1
  constructor
  · intro h
    have hK : ∀ x, HasDerivAtPoint (fun x => (1 + integral (fun t => f t * g t) 0 (f x)) *
        Real.exp (-integral f 0 (f x))) x 0 := by
      intro x
      have h1 := (hH (f x)).comp x (hfd x)
      have h2 := ((hF (f x)).comp x (hfd x)).neg.exp
      have h3 := h1.mul h2
      apply Bridge.of_hasDerivAt
      refine h3.congr_deriv ?_
      simp only [Function.comp, Pi.neg_apply]
      rw [h x]; ring
    intro x
    have hk := Chapter11.const_of_deriv_zero hK x x0
    simp only [hx0, integral_self, add_zero, neg_zero, Real.exp_zero, mul_one] at hk
    have he : 1 + integral (fun t => f t * g t) 0 (f x) = Real.exp (integral f 0 (f x)) := by
      calc 1 + integral (fun t => f t * g t) 0 (f x)
          = ((1 + integral (fun t => f t * g t) 0 (f x)) * Real.exp (-integral f 0 (f x))) *
              Real.exp (integral f 0 (f x)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (integral f 0 (f x)) := by rw [hk, one_mul]
    linarith [h x]
  · intro h x
    have hon : ∀ y ∈ uIcc 0 (f x), f y * g y = f y * Real.exp (integral f 0 y) := by
      intro y hy
      rw [← hx0] at hy
      obtain ⟨z, _, rfl⟩ := intermediate_value_uIcc hfc.continuousOn hy
      rw [h z]
    have hFc : Continuous (fun y => integral f 0 y) :=
      continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt
    rw [integral_congr_uIcc hon,
      p24_ftc2 (f := fun y => f y * Real.exp (integral f 0 y))
        (F := fun y => Real.exp (integral f 0 y))
        (show Continuous (fun y => f y * Real.exp (integral f 0 y)) from
          hfc.mul (Real.continuous_exp.comp hFc))
        (fun y => ((hF y).exp).congr_deriv (by ring)),
      integral_self, Real.exp_zero, h x]

/-- **Problem 26.** The functions with `f'(t) = f(t) + ∫₀¹ f` for all `t` are exactly
`f(t) = C (eᵗ - (e - 1)/2)`. -/
theorem problem26 {f : ℝ → ℝ} :
    (∀ t, HasDerivAtPoint f t (f t + integral f 0 1)) ↔
      ∃ C, ∀ t, f t = C * (Real.exp t - (Real.exp 1 - 1) / 2) := by
  constructor
  · intro h
    set I := integral f 0 1 with hIdef
    have hg : ∀ t, HasDerivAtPoint (fun t => f t + I) t (f t + I) := fun t =>
      Bridge.of_hasDerivAt ((Bridge.to_hasDerivAt (h t)).add_const I)
    obtain ⟨A, hA⟩ := theorem5 hg
    rw [expS_eq] at hA
    have hfe : ∀ t, f t = A * Real.exp t - I := fun t => by have := hA t; linarith
    have h1 : I = integral (fun t => A * Real.exp t - I) 0 1 := by
      rw [hIdef]; exact integral_congr_uIcc (fun x _ => hfe x)
    have hFd : ∀ t, HasDerivAt (fun t => A * Real.exp t - I * t) (A * Real.exp t - I) t := fun t => by
      have := ((Real.hasDerivAt_exp t).const_mul A).sub ((hasDerivAt_id' t).const_mul I)
      exact this.congr_deriv (by ring)
    rw [p24_ftc2 (by fun_prop) hFd] at h1
    simp only [Real.exp_zero, mul_zero, sub_zero, mul_one] at h1
    refine ⟨A, fun t => ?_⟩
    rw [hfe t]
    have : I = A * (Real.exp 1 - 1) / 2 := by linarith
    rw [this]; ring
  · rintro ⟨C, hC⟩ t
    have hfe : f = fun t => C * (Real.exp t - (Real.exp 1 - 1) / 2) := funext hC
    subst hfe
    set k := (Real.exp 1 - 1) / 2 with hk
    have hFd : ∀ t, HasDerivAt (fun t => C * (Real.exp t - k * t)) (C * (Real.exp t - k)) t :=
      fun t => by
        have := ((Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).const_mul k)).const_mul C
        exact this.congr_deriv (by ring)
    rw [p24_ftc2 (by fun_prop) hFd]
    apply Bridge.of_hasDerivAt
    have := ((Real.hasDerivAt_exp t).sub_const k).const_mul C
    refine this.congr_deriv ?_
    rw [Real.exp_zero, hk]
    ring

/-- **Problem 33 (Napier), the motion of `P`.** If `P' = 10⁷ - P` and `P(0) = 0`, then
`P(t) = 10⁷ (1 - e^{-t})` (the trick of Problem 22). -/
theorem problem33_P {P : ℝ → ℝ} (hP : ∀ t, HasDerivAtPoint P t (10 ^ 7 - P t)) (h0 : P 0 = 0)
    (t : ℝ) : P t = 10 ^ 7 * (1 - Real.exp (-t)) := by
  have hT : ∀ t, HasDerivAtPoint P t (-1 * (P t - 10 ^ 7)) := fun t => by
    have : (10:ℝ) ^ 7 - P t = -1 * (P t - 10 ^ 7) := by ring
    rw [← this]; exact hP t
  have := problem22 hT t
  rw [h0, neg_one_mul] at this
  rw [this]; ring

/-- **Problem 33 (Napier's logarithm).** If `P' = 10⁷ - P`, `P(0) = 0`, and
`Nap log (10⁷ - P(t)) = 10⁷ t` for all `t ≥ 0`, then `Nap log x = 10⁷ log (10⁷ / x)` for
`0 < x ≤ 10⁷`. -/
theorem problem33 {P NapLog : ℝ → ℝ} (hP : ∀ t, HasDerivAtPoint P t (10 ^ 7 - P t))
    (h0 : P 0 = 0) (hN : ∀ t ≥ 0, NapLog (10 ^ 7 - P t) = 10 ^ 7 * t) :
    ∀ x ∈ Ioc (0:ℝ) (10 ^ 7), NapLog x = 10 ^ 7 * Real.log (10 ^ 7 / x) := by
  intro x hx
  have hq : 1 ≤ (10:ℝ) ^ 7 / x := by rw [le_div_iff₀ hx.1]; linarith [hx.2]
  have ht : 0 ≤ Real.log (10 ^ 7 / x) := Real.log_nonneg hq
  have hval : (10:ℝ) ^ 7 - P (Real.log (10 ^ 7 / x)) = x := by
    rw [problem33_P hP h0, Real.exp_neg, Real.exp_log (by linarith)]
    field_simp
    ring
  rw [← hN _ ht, hval]




/-! ## Problem 27: `f(x)² = ∫₀ˣ f(t)·t/(1+t²) dt` -/

/-- The weight `w(t) = t/(1+t²)`. -/
noncomputable def p27_w (t : ℝ) : ℝ := t / (1 + t ^ 2)

/-- The nonzero branch `v_a(x) = ¼ log((1+x²)/(1+a²))`. -/
noncomputable def p27_v (a x : ℝ) : ℝ := 1 / 4 * Real.log ((1 + x ^ 2) / (1 + a ^ 2))

theorem p27_w_cont : Continuous p27_w := by
  unfold p27_w
  exact continuous_id.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)

theorem p27_w_neg (t : ℝ) : p27_w (-t) = -p27_w t := by
  unfold p27_w; rw [neg_sq, neg_div]

theorem p27_v_deriv (a x : ℝ) : HasDerivAt (p27_v a) (p27_w x / 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => (1 + y ^ 2) / (1 + a ^ 2)) (2 * x / (1 + a ^ 2)) x :=
    (((hasDerivAt_pow 2 x).const_add 1).div_const (1 + a ^ 2)).congr_deriv
      (by rw [show (2:ℕ) - 1 = 1 from rfl]; push_cast; ring)
  have h2 := (h1.log (by positivity)).const_mul (1 / 4 : ℝ)
  refine h2.congr_deriv ?_
  unfold p27_w
  have h1a : (1 + a ^ 2) ≠ 0 := by positivity
  have h1x : (1 + x ^ 2) ≠ 0 := by positivity
  field_simp
  try ring

theorem p27_v_cont (a : ℝ) : Continuous (p27_v a) :=
  continuous_iff_continuousAt.2 fun x => (p27_v_deriv a x).continuousAt

theorem p27_v_nonpos {a x : ℝ} (h : x ^ 2 ≤ a ^ 2) : p27_v a x ≤ 0 := by
  unfold p27_v
  have : Real.log ((1 + x ^ 2) / (1 + a ^ 2)) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  linarith

theorem p27_v_nonneg {a x : ℝ} (h : a ^ 2 ≤ x ^ 2) : 0 ≤ p27_v a x := by
  unfold p27_v
  have : 0 ≤ Real.log ((1 + x ^ 2) / (1 + a ^ 2)) :=
    Real.log_nonneg ((one_le_div (by positivity)).2 (by linarith))
  linarith

theorem p27_v_self (a : ℝ) : p27_v a a = 0 := by
  unfold p27_v; rw [div_self (by positivity), Real.log_one, mul_zero]

theorem p27_v_neg (a x : ℝ) : p27_v a (-x) = p27_v a x := by
  unfold p27_v; rw [neg_sq]

/-- Forward direction on `[0, ∞)`: a continuous solution is, for `x ≥ 0`, either `0` or
`max 0 (v_a x)` for some `a ≥ 0`. -/
theorem p27_fwd {f : ℝ → ℝ} (hf : Continuous f)
    (hE : ∀ x, 0 ≤ x → f x ^ 2 = ∫ t in (0:ℝ)..x, f t * p27_w t) :
    (∀ x, 0 ≤ x → f x = 0) ∨ ∃ a, 0 ≤ a ∧ ∀ x, 0 ≤ x → f x = max 0 (p27_v a x) := by
  set F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, f t * p27_w t with hFdef
  have hfw : Continuous fun t => f t * p27_w t := hf.mul p27_w_cont
  have hFd : ∀ x, HasDerivAt F (f x * p27_w x) x := fun x =>
    (hfw.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  have hw0 : ∀ t, 0 ≤ t → 0 ≤ p27_w t := fun t ht => by unfold p27_w; positivity
  have hFsub : ∀ c x, F x - F c = ∫ t in c..x, f t * p27_w t := fun c x =>
    intervalIntegral.integral_interval_sub_left (hfw.intervalIntegrable _ _)
      (hfw.intervalIntegrable _ _)
  -- the zero set of `f` in `[0, x₁]`
  have hZ : ∀ x₁, 0 ≤ x₁ → IsClosed (Icc 0 x₁ ∩ f ⁻¹' {0}) ∧ (Icc 0 x₁ ∩ f ⁻¹' {0}).Nonempty ∧
      BddAbove (Icc 0 x₁ ∩ f ⁻¹' {0}) := by
    intro x₁ hx₁
    have hf0 : f 0 = 0 := by
      have := hE 0 le_rfl
      simp only [intervalIntegral.integral_same] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    exact ⟨isClosed_Icc.inter (isClosed_singleton.preimage hf), ⟨0, ⟨le_rfl, hx₁⟩, hf0⟩,
      bddAbove_Icc.mono inter_subset_left⟩
  -- Step 1: `f ≥ 0` on `[0, ∞)`
  have hnn : ∀ x, 0 ≤ x → 0 ≤ f x := by
    intro x₁ hx₁
    by_contra hneg
    push_neg at hneg
    obtain ⟨hSc, hSn, hSb⟩ := hZ x₁ hx₁
    set c := sSup (Icc 0 x₁ ∩ f ⁻¹' {0}) with hc
    have hcS : c ∈ Icc 0 x₁ ∩ f ⁻¹' {0} := hSc.csSup_mem hSn hSb
    have hfc : f c = 0 := hcS.2
    have hle : ∀ t ∈ Icc c x₁, f t ≤ 0 := by
      intro t ht
      by_contra hpos
      push_neg at hpos
      have htc : c < t := lt_of_le_of_ne ht.1 (fun h => by rw [← h, hfc] at hpos; exact lt_irrefl _ hpos)
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.2 hf.continuousOn
        (show (0:ℝ) ∈ Icc (f x₁) (f t) from ⟨hneg.le, hpos.le⟩)
      have : s ≤ c := le_csSup hSb ⟨⟨by linarith [hcS.1.1, hs.1], hs.2⟩, hs0⟩
      linarith [hs.1]
    have hint : ∫ t in c..x₁, f t * p27_w t ≤ 0 := by
      have := intervalIntegral.integral_mono_on hcS.1.2 (hfw.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (0:ℝ)))
        (fun t ht => mul_nonpos_of_nonpos_of_nonneg (hle t ht) (hw0 t (by linarith [hcS.1.1, ht.1])))
      simpa using this
    have h1 := hFsub c x₁
    have h2 := hE x₁ hx₁
    have h3 := hE c hcS.1.1
    rw [hfc] at h3
    have : f x₁ ^ 2 ≤ 0 := by simp only [hFdef] at h1; nlinarith
    nlinarith
  -- Step 2: `F`, hence `f = √F`, is nondecreasing on `[0, ∞)`
  have hFmono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hFc.continuousOn
      (fun x _ => (hFd x).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    exact mul_nonneg (hnn x (le_of_lt hx)) (hw0 x (le_of_lt hx))
  have hfmono : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y := by
    intro x y hx hxy
    have h := hFmono (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hxy)) hxy
    have e1 := hE x hx
    have e2 := hE y (hx.trans hxy)
    have := hnn x hx
    have := hnn y (hx.trans hxy)
    simp only [hFdef] at h
    nlinarith
  by_cases hz : ∀ x, 0 ≤ x → f x = 0
  · exact Or.inl hz
  right
  push_neg at hz
  obtain ⟨x₀, hx₀, hfx₀⟩ := hz
  have hfx₀p : 0 < f x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hfx₀)
  obtain ⟨hSc, hSn, hSb⟩ := hZ x₀ hx₀
  set a := sSup (Icc 0 x₀ ∩ f ⁻¹' {0}) with ha
  have haS : a ∈ Icc 0 x₀ ∩ f ⁻¹' {0} := hSc.csSup_mem hSn hSb
  have hfa : f a = 0 := haS.2
  have ha0 : 0 ≤ a := haS.1.1
  have hpos : ∀ x, a < x → 0 < f x := by
    intro x hx
    rcases le_or_gt x x₀ with hxx | hxx
    · refine lt_of_le_of_ne (hnn x (by linarith)) (fun h => ?_)
      have : x ≤ a := le_csSup hSb ⟨⟨by linarith, hxx⟩, h.symm⟩
      linarith
    · exact lt_of_lt_of_le hfx₀p (hfmono x₀ x hx₀ hxx.le)
  have hzero : ∀ x, 0 ≤ x → x ≤ a → f x = 0 := fun x hx hxa =>
    le_antisymm (hfa ▸ hfmono x a hx hxa) (hnn x hx)
  -- Step 3: on `(a, ∞)`, `f = √F` has derivative `w/2`
  have hfd : ∀ x, a < x → HasDerivAt f (p27_w x / 2) x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hFx : F x = f x ^ 2 := (hE x hx0.le).symm
    have hsq := (hFd x).sqrt (by rw [hFx]; exact (pow_pos (hpos x hx) 2).ne')
    have hsx : Real.sqrt (F x) = f x := by rw [hFx]; exact Real.sqrt_sq (hnn x hx0.le)
    rw [hsx] at hsq
    have heq : (fun y => Real.sqrt (F y)) =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      rw [show F y = f y ^ 2 from (hE y (le_of_lt hy)).symm]
      exact Real.sqrt_sq (hnn y (le_of_lt hy))
    refine (hsq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have := (hpos x hx).ne'
    field_simp
    try ring
  -- Step 4: hence `f = v_a` on `[a, ∞)`
  have hfv : ∀ x, a ≤ x → f x = p27_v a x := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · rw [← h, hfa, p27_v_self]
    have hcont : ContinuousOn (fun y => f y - p27_v a y) (Icc a x) :=
      (hf.sub (p27_v_cont a)).continuousOn
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_slope (fun y => f y - p27_v a y) (fun _ => 0) h
      hcont (fun y hy => by
        have := (hfd y hy.1).sub (p27_v_deriv a y)
        rwa [sub_self] at this)
    rw [eq_div_iff (by linarith), zero_mul, hfa, p27_v_self] at hc0
    linarith
  refine ⟨a, ha0, fun x hx => ?_⟩
  rcases le_or_gt x a with hxa | hxa
  · rw [hzero x hx hxa, max_eq_left (p27_v_nonpos (by nlinarith))]
  · rw [hfv x hxa.le, max_eq_right (p27_v_nonneg (by nlinarith))]

/-- Backward direction on `[0, ∞)`: each member of the family satisfies the equation there. -/
theorem p27_bwd {f : ℝ → ℝ}
    (h : (∀ x, 0 ≤ x → f x = 0) ∨ ∃ a, 0 ≤ a ∧ ∀ x, 0 ≤ x → f x = max 0 (p27_v a x)) :
    ∀ x, 0 ≤ x → f x ^ 2 = ∫ t in (0:ℝ)..x, f t * p27_w t := by
  intro x hx
  have hzero : ∀ y, (∀ t, 0 ≤ t → t ≤ y → f t = 0) → 0 ≤ y →
      ∫ t in (0:ℝ)..y, f t * p27_w t = 0 := by
    intro y hy hy0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
      rw [uIcc_of_le hy0] at ht; simp only; rw [hy t ht.1 ht.2, zero_mul])]
    simp
  rcases h with h | ⟨a, ha, h⟩
  · rw [h x hx, hzero x (fun t ht _ => h t ht) hx]; ring
  have hz : ∀ t, 0 ≤ t → t ≤ a → f t = 0 := fun t ht hta => by
    rw [h t ht]; exact max_eq_left (p27_v_nonpos (by nlinarith))
  rcases le_or_gt x a with hxa | hxa
  · rw [hz x hx hxa, hzero x (fun t ht htx => hz t ht (htx.trans hxa)) hx]; ring
  -- replace `f` by the continuous `g = max 0 v_a` on `[0, x]`
  set g : ℝ → ℝ := fun t => max 0 (p27_v a t) with hg
  have hgc : Continuous fun t => g t * p27_w t :=
    (continuous_const.max (p27_v_cont a)).mul p27_w_cont
  rw [intervalIntegral.integral_congr (g := fun t => g t * p27_w t) (fun t ht => by
      rw [uIcc_of_le hx] at ht; simp only; rw [h t ht.1]),
    ← intervalIntegral.integral_add_adjacent_intervals (b := a) (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)]
  have hI1 : ∫ t in (0:ℝ)..a, g t * p27_w t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => by
      rw [uIcc_of_le ha] at ht; simp only [hg]
      rw [max_eq_left (p27_v_nonpos (by nlinarith [ht.1, ht.2])), zero_mul])]
    simp
  have hI2 : ∫ t in a..x, g t * p27_w t = p27_v a x ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => p27_v a t * p27_w t) (fun t ht => by
      rw [uIcc_of_le hxa.le] at ht; simp only [hg]
      rw [max_eq_right (p27_v_nonneg (by nlinarith [ht.1, ht.2]))])]
    have hd : ∀ t, HasDerivAt (fun t => p27_v a t ^ 2) (p27_v a t * p27_w t) t := fun t => by
      exact ((p27_v_deriv a t).pow 2).congr_deriv
        (by rw [show (2:ℕ) - 1 = 1 from rfl]; push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((p27_v_cont a).mul p27_w_cont).intervalIntegrable _ _), p27_v_self]
    ring
  rw [hI1, hI2, zero_add, h x hx, max_eq_right (p27_v_nonneg (by nlinarith))]

/-- Reflection: `∫₀ˣ f(−t) w(t) dt = ∫₀^{−x} f(t) w(t) dt` (as `w` is odd). -/
theorem p27_reflect (f : ℝ → ℝ) (x : ℝ) :
    ∫ t in (0:ℝ)..x, f (-t) * p27_w t = ∫ t in (0:ℝ)..(-x), f t * p27_w t := by
  calc ∫ t in (0:ℝ)..x, f (-t) * p27_w t
      = ∫ t in (0:ℝ)..x, -((fun s => f s * p27_w s) (-t)) := by
        congr 1; funext t; simp only [p27_w_neg]; ring
    _ = -∫ t in (-x)..(-0), f t * p27_w t := by
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (fun s => f s * p27_w s)]
    _ = ∫ t in (0:ℝ)..(-x), f t * p27_w t := by
        rw [neg_zero, intervalIntegral.integral_symm, neg_neg]

/-- Problem 27: find all continuous `f` with `f(x)² = ∫₀ˣ f(t)·t/(1+t²) dt` for all `x`.

Answer: exactly the functions that, independently on each side of `0`, are either
identically `0` or equal to `max(0, ¼ log((1+x²)/(1+a²)))` for some `a ≥ 0`
(a parameter `a` for `x ≥ 0`, an independent `b` for `x ≤ 0`).

**Correction to Spivak:** the expected answer "`f = 0` or `f(x) = ¼ log(1+x²)`" is
incomplete: the solution may stay `0` on `[−b, a]` and only then follow a shifted logarithm,
and the two half-lines are independent (e.g. `f = 0` for `x ≤ 0`, `f = ¼ log(1+x²)` for
`x ≥ 0`). See `problem27_other_solution`. -/
theorem problem27 {f : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x) :
    (∀ x, f x ^ 2 = integral (fun t => f t * (t / (1 + t ^ 2))) 0 x) ↔
    (((∀ x, 0 ≤ x → f x = 0) ∨
        ∃ a, 0 ≤ a ∧ ∀ x, 0 ≤ x → f x = max 0 (1 / 4 * Real.log ((1 + x ^ 2) / (1 + a ^ 2)))) ∧
     ((∀ x, x ≤ 0 → f x = 0) ∨
        ∃ b, 0 ≤ b ∧ ∀ x, x ≤ 0 → f x = max 0 (1 / 4 * Real.log ((1 + x ^ 2) / (1 + b ^ 2))))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => Bridge.to_continuousAt (hf x)
  have hint : ∀ x, integral (fun t => f t * (t / (1 + t ^ 2))) 0 x =
      ∫ t in (0:ℝ)..x, f t * p27_w t := fun x =>
    integral_eq_intervalIntegral_of_continuous (hfc.mul p27_w_cont) 0 x
  simp only [hint]
  change _ ↔ (((∀ x, 0 ≤ x → f x = 0) ∨ ∃ a, 0 ≤ a ∧ ∀ x, 0 ≤ x → f x = max 0 (p27_v a x)) ∧
     ((∀ x, x ≤ 0 → f x = 0) ∨ ∃ b, 0 ≤ b ∧ ∀ x, x ≤ 0 → f x = max 0 (p27_v b x)))
  set g : ℝ → ℝ := fun x => f (-x) with hg
  have hgE : ∀ x, g x ^ 2 = ∫ t in (0:ℝ)..x, g t * p27_w t ↔
      f (-x) ^ 2 = ∫ t in (0:ℝ)..(-x), f t * p27_w t := fun x => by
    simp only [hg]; rw [p27_reflect]
  -- the left half-line condition for `f` is the right half-line condition for `g`
  have hside : ((∀ x, x ≤ 0 → f x = 0) ∨ ∃ b, 0 ≤ b ∧ ∀ x, x ≤ 0 → f x = max 0 (p27_v b x)) ↔
      ((∀ x, 0 ≤ x → g x = 0) ∨ ∃ b, 0 ≤ b ∧ ∀ x, 0 ≤ x → g x = max 0 (p27_v b x)) := by
    constructor
    · rintro (h | ⟨b, hb, h⟩)
      · exact Or.inl fun x hx => h (-x) (by linarith)
      · exact Or.inr ⟨b, hb, fun x hx => by simp only [hg]; rw [h (-x) (by linarith), p27_v_neg]⟩
    · rintro (h | ⟨b, hb, h⟩)
      · exact Or.inl fun x hx => by simpa [hg] using h (-x) (by linarith)
      · refine Or.inr ⟨b, hb, fun x hx => ?_⟩
        have := h (-x) (by linarith)
        simp only [hg, neg_neg, p27_v_neg] at this
        exact this
  rw [hside]
  constructor
  · intro hE
    refine ⟨p27_fwd hfc (fun x _ => hE x), p27_fwd (hfc.comp continuous_neg) (fun x _ => ?_)⟩
    exact (hgE x).2 (hE (-x))
  · rintro ⟨h1, h2⟩ x
    rcases le_total 0 x with hx | hx
    · exact p27_bwd h1 x hx
    · have := (hgE (-x)).1 (p27_bwd h2 (-x) (by linarith))
      simpa using this

/-- Problem 27, the **Correction to Spivak** made concrete: `f(x) = max(0, ¼ log((1+x²)/2))`
is a continuous solution which is neither `0` nor `¼ log(1+x²)`. -/
theorem problem27_other_solution :
    let f : ℝ → ℝ := fun x => max 0 (1 / 4 * Real.log ((1 + x ^ 2) / (1 + 1 ^ 2)))
    (∀ x, ContinuousAtPoint f x) ∧
    (∀ x, f x ^ 2 = integral (fun t => f t * (t / (1 + t ^ 2))) 0 x) ∧
    f ≠ 0 ∧ f ≠ fun x => 1 / 4 * Real.log (1 + x ^ 2) := by
  intro f
  have hc : ∀ x, ContinuousAtPoint f x := fun x =>
    Bridge.of_continuousAt (continuous_const.max (p27_v_cont 1)).continuousAt
  refine ⟨hc, (problem27 hc).2 ⟨Or.inr ⟨1, zero_le_one, fun x _ => rfl⟩,
    Or.inr ⟨1, zero_le_one, fun x _ => rfl⟩⟩, ?_, ?_⟩
  · intro h
    have h2 := congrFun h 2
    have : 0 < 1 / 4 * Real.log ((1 + (2:ℝ) ^ 2) / (1 + 1 ^ 2)) := by
      have : 0 < Real.log ((1 + (2:ℝ) ^ 2) / (1 + 1 ^ 2)) := Real.log_pos (by norm_num)
      linarith
    simp only [f, Pi.zero_apply] at h2
    rw [max_eq_right this.le] at h2
    linarith
  · intro h
    have h1 := congrFun h 1
    simp only [f] at h1
    rw [div_self (by norm_num), Real.log_one, mul_zero, max_self] at h1
    have h2 : (1:ℝ) + 1 ^ 2 = 2 := by norm_num
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h2] at h1
    linarith

/-! ## Problem 28: Gronwall's inequality -/

/-- Gronwall's argument for globally continuous functions: `φ = (C + ∫ₐˣ fg)·e^{-∫ₐˣ g}` is
nonincreasing. (No sign conditions on `f` or `C` are needed.) -/
theorem p28_core {f g : ℝ → ℝ} {a b C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hle : ∀ x ∈ Icc a b, f x ≤ C + ∫ t in a..x, f t * g t) :
    ∀ x ∈ Icc a b, f x ≤ C * Real.exp (∫ t in a..x, g t) := by
  set H : ℝ → ℝ := fun x => C + ∫ t in a..x, f t * g t with hH
  set G : ℝ → ℝ := fun x => ∫ t in a..x, g t with hG
  have hfg : Continuous fun t => f t * g t := hf.mul hg
  have hHd : ∀ x, HasDerivAt H (f x * g x) x := fun x =>
    (hfg.integral_hasStrictDerivAt a x).hasDerivAt.const_add C
  have hGd : ∀ x, HasDerivAt G (g x) x := fun x => (hg.integral_hasStrictDerivAt a x).hasDerivAt
  set φ : ℝ → ℝ := fun x => H x * Real.exp (-G x) with hφ
  have hφd : ∀ x, HasDerivAt φ ((f x - H x) * g x * Real.exp (-G x)) x := fun x => by
    exact ((hHd x).mul ((hGd x).neg.exp)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hanti : AntitoneOn φ (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun x _ => (hφd x).continuousAt.continuousWithinAt) (fun x _ => (hφd x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have h1 : f x - H x ≤ 0 := by have := hle x hx'; simp only [hH]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 (hg0 x hx'))
      (Real.exp_pos _).le
  intro x hx
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hφa : φ a = C := by simp [hφ, hH, hG]
  have h := hanti ha hx hx.1
  rw [hφa] at h
  have hHx : H x ≤ C * Real.exp (G x) := by
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos (G x)).le
    rwa [hφ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  exact (hle x hx).trans hHx

/-- Gronwall's inequality for functions continuous on `[a, b]`, stated with Spivak's integral,
for an arbitrary constant `C`. -/
theorem p28_gen {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hle : ∀ x ∈ Icc a b, f x ≤ C + integral (fun t => f t * g t) a x) :
    ∀ x ∈ Icc a b, f x ≤ C * Real.exp (integral g a x) := by
  set p : ℝ → ℝ := fun x => max a (min b x) with hp
  have hpc : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hpI : ∀ x, p x ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hpx : ∀ x ∈ Icc a b, p x = x := fun x hx => by
    simp only [hp, min_eq_right hx.2, max_eq_right hx.1]
  have hF : Continuous (fun x => f (p x)) := hf.comp_continuous hpc hpI
  have hG : Continuous (fun x => g (p x)) := hg.comp_continuous hpc hpI
  have hsub : ∀ x ∈ Icc a b, ∀ t ∈ uIcc a x, t ∈ Icc a b := fun x hx t ht => by
    rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩
  have key := p28_core (C := C) hF hG (fun x hx => by rw [hpx x hx]; exact hg0 x hx) ?_
  · intro x hx
    have := key x hx
    rw [hpx x hx] at this
    rw [integral_congr_uIcc (f := g) (g := fun x => g (p x))
      (fun t ht => by rw [hpx t (hsub x hx t ht)]), integral_eq_intervalIntegral_of_continuous hG]
    exact this
  · intro x hx
    have := hle x hx
    rw [integral_congr_uIcc (f := fun t => f t * g t) (g := fun t => f (p t) * g (p t))
      (fun t ht => by rw [hpx t (hsub x hx t ht)]),
      integral_eq_intervalIntegral_of_continuous
        (show Continuous fun t => f (p t) * g (p t) from hF.mul hG)] at this
    rwa [hpx x hx]

/-- Problem 28(a) (**Gronwall's inequality**): if `f, g` are continuous and nonnegative on
`[a, b]`, `C > 0`, and `f(x) ≤ C + ∫ₐˣ fg` for `a ≤ x ≤ b`, then `f(x) ≤ C e^{∫ₐˣ g}`. -/
theorem problem28_a {f g : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) (hC : 0 < C)
    (hle : ∀ x ∈ Icc a b, f x ≤ C + integral (fun t => f t * g t) a x) :
    ∀ x ∈ Icc a b, f x ≤ C * Real.exp (integral g a x) :=
  p28_gen hab.le hf hg hg0 hle

/-- Problem 28(b): Gronwall's inequality also holds for `C = 0`; i.e. if
`f(x) ≤ ∫ₐˣ fg` on `[a, b]` then `f(x) ≤ 0·e^{∫ₐˣ g}`. (Proved directly: the derivative
argument never used `C > 0`; it is also the limit `C → 0⁺` of part (a).) -/
theorem problem28_b {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hle : ∀ x ∈ Icc a b, f x ≤ 0 + integral (fun t => f t * g t) a x) :
    ∀ x ∈ Icc a b, f x ≤ 0 * Real.exp (integral g a x) :=
  p28_gen hab.le hf hg hg0 hle

/-- Problem 28(b), consequence: under the hypotheses with `C = 0`, `f = 0` on `[a, b]`. -/
theorem problem28_b' {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hle : ∀ x ∈ Icc a b, f x ≤ integral (fun t => f t * g t) a x) :
    ∀ x ∈ Icc a b, f x = 0 := fun x hx => by
  have := problem28_b hab hf hg hf0 hg0 (fun y hy => by rw [zero_add]; exact hle y hy) x hx
  rw [zero_mul] at this
  exact le_antisymm this (hf0 x hx)

/-- Problem 28(c), for `x ≥ 0` (Mathlib form). -/
theorem p28_c_right {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x * f x) x) (hg : Continuous g)
    (h0 : f 0 = 0) : ∀ x, 0 ≤ x → f x = 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hint : ∀ x, f x = ∫ t in (0:ℝ)..x, g t * f t := fun x => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hg.mul hfc).intervalIntegrable _ _), h0, sub_zero]
  intro x hx
  have key := p28_core (f := fun t => |f t|) (g := fun t => |g t|) (a := 0) (b := x) (C := 0)
    (continuous_abs.comp hfc) (continuous_abs.comp hg) (fun t _ => abs_nonneg _) ?_ x ⟨hx, le_rfl⟩
  · rw [zero_mul] at key
    exact abs_nonpos_iff.mp key
  · intro t ht
    rw [zero_add, hint t]
    refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans (le_of_eq ?_)
    congr 1; funext s; rw [abs_mul, mul_comm]

/-- Problem 28(c): if `f' = g f` everywhere for a continuous `g`, and `f(0) = 0`, then `f = 0`. -/
theorem problem28_c {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (g x * f x))
    (hg : ∀ x, ContinuousAtPoint g x) (h0 : f 0 = 0) : ∀ x, f x = 0 := by
  have hd' : ∀ x, HasDerivAt f (g x * f x) x := fun x => Bridge.to_hasDerivAt (hd x)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => Bridge.to_continuousAt (hg x)
  intro x
  rcases le_total 0 x with hx | hx
  · exact p28_c_right hd' hgc h0 x hx
  · have hdn : ∀ y, HasDerivAt (fun y => f (-y)) ((-g (-y)) * f (-y)) y := fun y => by
      exact ((hd' (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
    have := p28_c_right hdn (hgc.comp continuous_neg).neg (by simpa using h0) (-x) (by linarith)
    simpa using this

/-! ## Problem 29 -/

/-- Problem 29(a): `1 + x + x²/2! + ⋯ + xⁿ/n! ≤ eˣ` for `x ≥ 0`. -/
theorem problem29_a (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx (n + 1)

/-- Problem 29(b): a new proof that `eˣ/xⁿ → ∞` as `x → ∞`, from `eˣ ≥ x^{n+1}/(n+1)!`. -/
theorem problem29_b (n : ℕ) : ApproachesInfinityAtTop (fun x => Real.exp x / x ^ n) := by
  rw [approachesInfinityAtTop_iff]
  have hlow : ∀ x : ℝ, 0 < x → x / ((n + 1).factorial : ℝ) ≤ Real.exp x / x ^ n := by
    intro x hx
    have h1 := problem29_a (n + 1) hx.le
    have h2 : x ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), x ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.self_mem_range_succ _)
    rw [le_div_iff₀ (by positivity)]
    calc x / ((n + 1).factorial : ℝ) * x ^ n = x ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
      _ ≤ _ := h2.trans h1
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (r := ((n + 1).factorial : ℝ))
    (Nat.cast_pos.2 (Nat.factorial_pos _)))
  filter_upwards [eventually_gt_atTop 0] with x hx using hlow x hx

/-! ## Problem 30 -/

/-- `xⁿ/eˣ → 0`, by induction on `n` using l'Hôpital's Rule for `∞/∞` at `∞`
(Chapter 11, `problem52`, Spivak's Problem 11-53). -/
theorem p30_ratio (n : ℕ) : ApproachesAtTop (fun x => x ^ n / Real.exp x) 0 := by
  induction n with
  | zero =>
    rw [approachesAtTop_iff]
    simpa [Real.exp_neg] using Real.tendsto_exp_neg_atTop_nhds_zero
  | succ n ih =>
    apply Chapter11.problem52 (f' := fun x => ((n + 1 : ℕ) : ℝ) * x ^ n) (g' := Real.exp)
      (N₀ := 0)
    · exact approachesInfinityAtTop_iff.2 (tendsto_pow_atTop (Nat.succ_ne_zero n))
    · exact approachesInfinityAtTop_iff.2 Real.tendsto_exp_atTop
    · intro x _; exact Bridge.of_hasDerivAt (by simpa using hasDerivAt_pow (n + 1) x)
    · intro x _; exact Bridge.of_hasDerivAt (Real.hasDerivAt_exp x)
    · intro x _; exact (Real.exp_pos x).ne'
    · have := (approachesAtTop_iff.1 ih).const_mul ((n + 1 : ℕ) : ℝ)
      rw [approachesAtTop_iff]
      simpa [mul_div_assoc] using this

/-- Problem 30: yet another proof that `eˣ/xⁿ → ∞`, via l'Hôpital's Rule. -/
theorem problem30 : ∀ n : ℕ, ApproachesInfinityAtTop (fun x => Real.exp x / x ^ n) := by
  intro n
  rw [approachesInfinityAtTop_iff]
  have h0 : Tendsto (fun x : ℝ => x ^ n / Real.exp x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨approachesAtTop_iff.1 (p30_ratio n), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_pos (pow_pos hx n) (Real.exp_pos x)
  have := h0.inv_tendsto_nhdsGT_zero
  refine this.congr (fun x => ?_)
  simp [inv_div]

/-! ## Problem 31 -/

theorem p31_int_exp {c : ℝ} (hc : c ≠ 0) (x u v : ℝ) :
    ∫ t in u..v, Real.exp (c * (t - x)) = (Real.exp (c * (v - x)) - Real.exp (c * (u - x))) / c := by
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (c * (t - x)) / c) (Real.exp (c * (t - x))) t :=
    fun t => by
      refine ((((hasDerivAt_id' t).sub_const x).const_mul c).exp).div_const c |>.congr_deriv ?_
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t => Real.exp (c * (t - x))).intervalIntegrable _ _)]
  ring

theorem p31_eq (x u v : ℝ) :
    Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) u v =
      ∫ t in u..v, Real.exp (t ^ 2 - x ^ 2) := by
  rw [integral_eq_intervalIntegral_of_continuous (by fun_prop),
    ← intervalIntegral.integral_const_mul]
  congr 1; funext t; rw [← Real.exp_add]; ring_nf

/-- Problem 31(a): `lim_{x→∞} e^{-x²} ∫₀ˣ e^{t²} dt = 0`. -/
theorem problem31_a :
    ApproachesAtTop (fun x => Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) 0 x) 0 := by
  rw [approachesAtTop_iff]
  have hb : ∀ x : ℝ, 0 < x →
      0 ≤ Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) 0 x ∧
      Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) 0 x ≤ x⁻¹ := by
    intro x hx
    rw [p31_eq]
    refine ⟨intervalIntegral.integral_nonneg hx.le (fun t _ => (Real.exp_pos _).le), ?_⟩
    calc ∫ t in (0:ℝ)..x, Real.exp (t ^ 2 - x ^ 2) ≤ ∫ t in (0:ℝ)..x, Real.exp (x * (t - x)) := by
          refine intervalIntegral.integral_mono_on hx.le
            ((by fun_prop : Continuous fun t => Real.exp (t ^ 2 - x ^ 2)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun t => Real.exp (x * (t - x))).intervalIntegrable _ _)
            (fun t ht => Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2]))
      _ = (1 - Real.exp (-x ^ 2)) / x := by
          rw [p31_int_exp hx.ne']; congr 1; ring_nf; rw [Real.exp_zero]
      _ ≤ x⁻¹ := by
          rw [div_eq_mul_inv]
          have := Real.exp_pos (-x ^ 2)
          have := inv_pos.2 hx
          nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using (hb x hx).1
  · filter_upwards [eventually_gt_atTop 0] with x hx using (hb x hx).2

/-- The bounds of Problem 31(b): for `x > 0`, `h ≥ 0`,
`(e^{2xh} − 1)/(2x) ≤ e^{-x²} ∫ₓ^{x+h} e^{t²} ≤ e^{h²}(e^{2xh} − 1)/(2x)`. -/
theorem p31_bounds {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    (Real.exp (2 * x * h) - 1) / (2 * x) ≤
      Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) x (x + h) ∧
    Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) x (x + h) ≤
      Real.exp (h ^ 2) * ((Real.exp (2 * x * h) - 1) / (2 * x)) := by
  rw [p31_eq]
  have hxh : x ≤ x + h := by linarith
  have h2x : (2 * x) ≠ 0 := by positivity
  have hI : ∫ t in x..x + h, Real.exp (2 * x * (t - x)) = (Real.exp (2 * x * h) - 1) / (2 * x) := by
    rw [p31_int_exp h2x]; congr 2 <;> ring_nf; simp
  constructor
  · rw [← hI]
    refine intervalIntegral.integral_mono_on hxh
      ((by fun_prop : Continuous fun t => Real.exp (2 * x * (t - x))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => Real.exp (t ^ 2 - x ^ 2)).intervalIntegrable _ _)
      (fun t ht => Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - x)]))
  · rw [← hI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hxh
      ((by fun_prop : Continuous fun t => Real.exp (t ^ 2 - x ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => Real.exp (h ^ 2) * Real.exp (2 * x * (t - x))).intervalIntegrable _ _)
      (fun t ht => ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])

/-- Problem 31(b)(i): `lim_{x→∞} e^{-x²} ∫ₓ^{x+1/x} e^{t²} dt = 0`. -/
theorem problem31_b_i :
    ApproachesAtTop
      (fun x => Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) x (x + 1 / x)) 0 := by
  rw [approachesAtTop_iff]
  set K := Real.exp 1 * (Real.exp 2 - 1) / 2 with hK
  have hb : ∀ x : ℝ, 1 ≤ x →
      0 ≤ Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) x (x + 1 / x) ∧
      Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) x (x + 1 / x) ≤ K * x⁻¹ := by
    intro x hx
    have hx0 : 0 < x := by linarith
    obtain ⟨h1, h2⟩ := p31_bounds hx0 (show 0 ≤ 1 / x by positivity)
    have he2 : 2 * x * (1 / x) = 2 := by field_simp
    rw [he2] at h1 h2
    have hlo : 0 ≤ (Real.exp 2 - 1) / (2 * x) := by
      have := Real.add_one_le_exp 2; apply div_nonneg <;> linarith
    refine ⟨hlo.trans h1, h2.trans ?_⟩
    have hsq : (1 / x) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow, div_le_one (by positivity)]; nlinarith
    have := Real.exp_le_exp.2 hsq
    calc Real.exp ((1 / x) ^ 2) * ((Real.exp 2 - 1) / (2 * x))
        ≤ Real.exp 1 * ((Real.exp 2 - 1) / (2 * x)) := mul_le_mul_of_nonneg_right this hlo
      _ = K * x⁻¹ := by rw [hK]; field_simp
  have hlim : Tendsto (fun x : ℝ => K * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx using (hb x hx).1
  · filter_upwards [eventually_ge_atTop 1] with x hx using (hb x hx).2

/-- Problem 31(b)(ii): `e^{-x²} ∫ₓ^{x+(log x)/x} e^{t²} dt → ∞` as `x → ∞`. -/
theorem problem31_b_ii :
    ApproachesInfinityAtTop
      (fun x => Real.exp (-x ^ 2) *
        integral (fun t => Real.exp (t ^ 2)) x (x + Real.log x / x)) := by
  rw [approachesInfinityAtTop_iff]
  have hb : ∀ x : ℝ, 1 ≤ x → x / 2 - 1 / 2 ≤ Real.exp (-x ^ 2) *
      integral (fun t => Real.exp (t ^ 2)) x (x + Real.log x / x) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    obtain ⟨h1, -⟩ := p31_bounds hx0 (show 0 ≤ Real.log x / x from
      div_nonneg (Real.log_nonneg hx) hx0.le)
    have he : Real.exp (2 * x * (Real.log x / x)) = x ^ 2 := by
      rw [show 2 * x * (Real.log x / x) = Real.log (x ^ 2) by
        rw [Real.log_pow]; field_simp; push_cast; ring, Real.exp_log (by positivity)]
    rw [he] at h1
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlim : Tendsto (fun x : ℝ => x / 2 - 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with x hx using hb x hx

/-- Problem 31(b)(iii): `lim_{x→∞} e^{-x²} ∫ₓ^{x+(log x)/(2x)} e^{t²} dt = 1/2`. -/
theorem problem31_b_iii :
    ApproachesAtTop
      (fun x => Real.exp (-x ^ 2) *
        integral (fun t => Real.exp (t ^ 2)) x (x + Real.log x / (2 * x))) (1 / 2) := by
  rw [approachesAtTop_iff]
  have hb : ∀ x : ℝ, 1 ≤ x →
      (x - 1) / (2 * x) ≤ Real.exp (-x ^ 2) *
        integral (fun t => Real.exp (t ^ 2)) x (x + Real.log x / (2 * x)) ∧
      Real.exp (-x ^ 2) * integral (fun t => Real.exp (t ^ 2)) x (x + Real.log x / (2 * x)) ≤
        Real.exp ((Real.log x / (2 * x)) ^ 2) * ((x - 1) / (2 * x)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    obtain ⟨h1, h2⟩ := p31_bounds hx0 (show 0 ≤ Real.log x / (2 * x) from
      div_nonneg (Real.log_nonneg hx) (by positivity))
    have he : Real.exp (2 * x * (Real.log x / (2 * x))) = x := by
      rw [show 2 * x * (Real.log x / (2 * x)) = Real.log x by field_simp, Real.exp_log hx0]
    rw [he] at h1 h2
    exact ⟨h1, h2⟩
  have hq : Tendsto (fun x : ℝ => (x - 1) / (2 * x)) atTop (𝓝 (1 / 2)) := by
    have : Tendsto (fun x : ℝ => 1 / 2 - 1 / 2 * x⁻¹) atTop (𝓝 (1 / 2 - 1 / 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  have hlog : Tendsto (fun x : ℝ => Real.log x / (2 * x)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 2 0 1 two_ne_zero)
    simpa using this
  have hexp : Tendsto (fun x : ℝ => Real.exp ((Real.log x / (2 * x)) ^ 2)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ => (Real.log x / (2 * x)) ^ 2) atTop (𝓝 0) := by
      simpa using hlog.pow 2
    have := (Real.continuous_exp.tendsto 0).comp h2
    simpa [Function.comp_def] using this
  have hup : Tendsto (fun x : ℝ => Real.exp ((Real.log x / (2 * x)) ^ 2) * ((x - 1) / (2 * x)))
      atTop (𝓝 (1 / 2)) := by
    simpa using hexp.mul hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx using (hb x hx).1
  · filter_upwards [eventually_ge_atTop 1] with x hx using (hb x hx).2




/-! ## Problem 32: the classical approach to `log` and `exp` -/

theorem p32_one_lt_exp : 1 < Real.exp 1 := by
  simpa using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 from one_pos)

/-- The sequence `a_n = (1 + 1/n)^n`. -/
noncomputable def p32_a (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ n

/-- Mathlib's limit `(1 + 1/x)^x → e` as `x → ∞`. -/
theorem p32_tendsto_atTop :
    Tendsto (fun x : ℝ => (1 + 1 / x) ^ x) atTop (𝓝 (Real.exp 1)) := by
  simpa using Real.tendsto_one_add_div_rpow_exp 1

theorem p32_tendsto_atBot :
    Tendsto (fun x : ℝ => (1 + 1 / x) ^ x) atBot (𝓝 (Real.exp 1)) := by
  have h1 : Tendsto (fun y : ℝ => ((1 + (-1) / y) ^ y)⁻¹) atTop (𝓝 (Real.exp (-1))⁻¹) :=
    (Real.tendsto_one_add_div_rpow_exp (-1)).inv₀ (Real.exp_ne_zero _)
  rw [Real.exp_neg, inv_inv] at h1
  have h2 : Tendsto (fun y : ℝ => (1 + 1 / (-y)) ^ (-y)) atTop (𝓝 (Real.exp 1)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hb : 0 ≤ 1 + (-1) / y := by
      have : (-1) / y = -(1 / y) := by ring
      rw [this]
      have : 1 / y < 1 := by rw [div_lt_one (by linarith)]; exact hy
      linarith
    rw [show 1 + 1 / -y = 1 + (-1) / y by ring, Real.rpow_neg hb]
  have := h2.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using this

/-- `(1 + h)^(1/h) → e` as `h → 0` (through `h ≠ 0`). -/
theorem p32_tendsto_zero :
    Tendsto (fun h : ℝ => (1 + h) ^ (1 / h)) (𝓝[≠] 0) (𝓝 (Real.exp 1)) := by
  have hfun : (fun h : ℝ => (1 + h) ^ (1 / h)) = (fun x : ℝ => (1 + 1 / x) ^ x) ∘ (fun h => h⁻¹) := by
    ext h; simp [one_div]
  rw [hfun, ← nhdsLT_sup_nhdsGT]
  exact (p32_tendsto_atBot.comp tendsto_inv_nhdsLT_zero).sup
    (p32_tendsto_atTop.comp tendsto_inv_nhdsGT_zero)

/-- If `lim_{k→0} (1+k)^{1/k}` exists, it is `exp 1`. -/
theorem p32_limit_eq {e : ℝ} (hlim : ApproachesLimit (fun k => (1 + k) ^ (1 / k)) 0 e) :
    e = Real.exp 1 := by
  rw [approachesLimit_iff] at hlim
  exact tendsto_nhds_unique hlim p32_tendsto_zero

/-- **Problem 32 (a), the identity.** For `a > 0`, `a ≠ 1`, `x > 0`, `h ≠ 0`, `x + h > 0`:
`(log_a(x+h) − log_a x)/h = log_a((1 + h/x)^{1/h}) = (1/x)·log_a((1 + k)^{1/k})` with `k = h/x`. -/
theorem problem32_a_identity {a x h : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hx : 0 < x) (hh : h ≠ 0)
    (hxh : 0 < x + h) :
    (Real.logb a (x + h) - Real.logb a x) / h = Real.logb a ((1 + h / x) ^ (1 / h)) ∧
      Real.logb a ((1 + h / x) ^ (1 / h)) =
        1 / x * Real.logb a ((1 + h / x) ^ (1 / (h / x))) := by
  have hq : 1 + h / x = (x + h) / x := by field_simp
  have h1 : 0 < 1 + h / x := by rw [hq]; positivity
  constructor
  · rw [Real.logb_rpow_eq_mul_logb_of_pos h1, hq, Real.logb_div hxh.ne' hx.ne']
    ring
  · rw [Real.logb_rpow_eq_mul_logb_of_pos h1, Real.logb_rpow_eq_mul_logb_of_pos h1]
    field_simp

/-- **Problem 32 (a).** If `lim_{k→0} (1+k)^{1/k} = e`, then `log_a` has derivative
`(1/x)·log_a e` at every `x > 0` — proved directly from the identity above. -/
theorem problem32_a {a x e : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hx : 0 < x)
    (hlim : ApproachesLimit (fun k => (1 + k) ^ (1 / k)) 0 e) :
    HasDerivAtPoint (Real.logb a) x (1 / x * Real.logb a e) := by
  have he : e = Real.exp 1 := p32_limit_eq hlim
  have he0 : e ≠ 0 := by rw [he]; exact Real.exp_ne_zero 1
  rw [approachesLimit_iff] at hlim
  unfold HasDerivAtPoint
  rw [approachesLimit_iff]
  have hk : Tendsto (fun h : ℝ => h / x) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun h : ℝ => h / x) (𝓝 0) (𝓝 (0 / x)) :=
        (continuous_id.div_const x).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_ne_zero hh hx.ne'
  have hc := (hlim.comp hk).log he0
  have hc2 : Tendsto (fun h : ℝ => 1 / x * Real.logb a ((1 + h / x) ^ (1 / (h / x))))
      (𝓝[≠] 0) (𝓝 (1 / x * Real.logb a e)) := by
    simp only [Real.logb]
    exact ((hc.div_const (Real.log a)).const_mul (1 / x))
  refine hc2.congr' ?_
  have hpos : ∀ᶠ h in 𝓝[≠] (0 : ℝ), -x < h :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (show -x < 0 by linarith))
  filter_upwards [self_mem_nhdsWithin, hpos] with h hh hxh
  obtain ⟨e1, e2⟩ := problem32_a_identity ha ha1 hx hh (by linarith)
  rw [e1, e2]

/-- **Problem 32 (a), consequence.** With `a = e` this gives `log_e′(x) = 1/x`. -/
theorem problem32_a_loge {x e : ℝ} (hx : 0 < x)
    (hlim : ApproachesLimit (fun k => (1 + k) ^ (1 / k)) 0 e) :
    HasDerivAtPoint (Real.logb e) x (1 / x) := by
  have he : e = Real.exp 1 := p32_limit_eq hlim
  have he1 : 1 < e := by rw [he]; exact p32_one_lt_exp
  have := problem32_a (a := e) (by linarith) he1.ne' hx hlim
  rwa [Real.logb_self_eq_one he1, mul_one] at this

/-- **Problem 32 (a), consequence.** Hence `exp = log_e⁻¹`, i.e. `y ↦ e^y`, satisfies
`exp′ = exp`. -/
theorem problem32_a_exp {e : ℝ} (hlim : ApproachesLimit (fun k => (1 + k) ^ (1 / k)) 0 e)
    (y : ℝ) : HasDerivAtPoint (fun t => e ^ t) y (e ^ y) := by
  have he : e = Real.exp 1 := p32_limit_eq hlim
  subst he
  simp only [Real.exp_one_rpow]
  exact Bridge.of_hasDerivAt (Real.hasDerivAt_exp y)

theorem p32_term (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * (1 / (n : ℝ)) ^ k =
      1 / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn0 : (n : ℝ) ≠ 0 := hn.ne'
    have h1 := Nat.choose_succ_right_eq n k
    have h2 : ((n.choose (k + 1) : ℕ) : ℝ) = (n.choose k : ℝ) * ((n : ℝ) - k) / (k + 1) := by
      rw [eq_div_iff (by positivity)]
      have := congrArg (fun m : ℕ => (m : ℝ)) h1
      push_cast [Nat.cast_sub (by omega : k ≤ n)] at this
      linarith
    have ih' := ih (by omega)
    have hP : ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n) =
        (k.factorial : ℝ) * ((n.choose k : ℝ) * (1 / (n : ℝ)) ^ k) := by
      rw [ih']; field_simp
    simp only [one_div_pow] at hP ⊢
    rw [Finset.prod_range_succ, hP, h2, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The binomial expansion `a_n = Σ_{k=0}^n (1/k!) Π_{j<k} (1 − j/n)`. -/
theorem p32_formula_range (n : ℕ) :
    p32_a n = ∑ k ∈ Finset.range (n + 1),
      1 / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n) := by
  unfold p32_a
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [one_pow, mul_one, mul_comm]
  exact p32_term n k (by simp at hk; omega)

/-- **Problem 32 (b), formula.** For `n ≥ 1`,
`a_n = 2 + Σ_{k=2}^n (1/k!)(1 − 1/n)(1 − 2/n)⋯(1 − (k−1)/n)`. -/
theorem problem32_b_formula (n : ℕ) (hn : 1 ≤ n) :
    p32_a n = 2 + ∑ k ∈ Finset.Icc 2 n,
      1 / (k.factorial : ℝ) * ∏ j ∈ Finset.Ico 1 k, (1 - (j : ℝ) / n) := by
  rw [p32_formula_range, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega),
    show Finset.Icc 2 n = Finset.Ico 2 (n + 1) by
      ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  have : ∀ k ∈ Finset.Ico 2 (n + 1), 1 / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n) =
      1 / (k.factorial : ℝ) * ∏ j ∈ Finset.Ico 1 k, (1 - (j : ℝ) / n) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    simp
  rw [Finset.sum_congr rfl this]
  simp
  ring

/-- **Problem 32 (b), monotonicity** (from the formula): `a_n < a_{n+1}` for `n ≥ 1`. -/
theorem problem32_b (n : ℕ) (hn : 1 ≤ n) : p32_a n < p32_a (n + 1) := by
  rw [p32_formula_range n, p32_formula_range (n + 1), Finset.sum_range_succ _ (n + 1)]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 1 / ((n + 1).factorial : ℝ) *
      ∏ j ∈ Finset.range (n + 1), (1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    apply mul_pos (by positivity)
    apply Finset.prod_pos
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [sub_pos, div_lt_one (by positivity)]
    exact_mod_cast hj
  have hle : ∑ k ∈ Finset.range (n + 1),
        1 / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n) ≤
      ∑ k ∈ Finset.range (n + 1),
        1 / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    simp only [Finset.mem_range] at hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.prod_le_prod
    · intro j hj
      simp only [Finset.mem_range] at hj
      rw [sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast (by omega : j ≤ n)
    · intro j hj
      have hj0 : (0 : ℝ) ≤ j := by positivity
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_left hj0 (by positivity)
      push_cast; linarith
  linarith

/-- **Problem 32 (b)** for all `n` (also `a_0 = 1 < 2 = a_1`): the sequence is strictly
increasing. -/
theorem problem32_b_strictMono : StrictMono p32_a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p32_a]
  · exact problem32_b n hn

theorem p32_two_pow_le (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ (k + 1)]
    nlinarith [Nat.factorial_pos (k + 1)]

/-- **Problem 32 (c), hint.** `1/k! ≤ 1/2^{k−1}` (for `k ≥ 1`, in particular for `k ≥ 2`). -/
theorem problem32_c_fact (k : ℕ) (hk : 1 ≤ k) : 1 / (k.factorial : ℝ) ≤ 1 / 2 ^ (k - 1) := by
  apply one_div_le_one_div_of_le (by positivity)
  have := p32_two_pow_le (k - 1)
  rw [Nat.sub_add_cancel hk] at this
  exact_mod_cast this

theorem p32_sum_fact_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ) ≤ 3 - 2 / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := problem32_c_fact (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    have e : (2 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n := by rw [pow_succ]; field_simp
    rw [e]
    have e2 : (2 : ℝ) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n := by ring
    linarith

/-- **Problem 32 (c).** Every `a_n < 3`. -/
theorem problem32_c_lt_three (n : ℕ) : p32_a n < 3 := by
  rw [p32_formula_range]
  have h1 : ∑ k ∈ Finset.range (n + 1),
        1 / (k.factorial : ℝ) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / n) ≤
      ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    simp only [Finset.mem_range] at hk
    apply mul_le_of_le_one_right (by positivity)
    apply Finset.prod_le_one
    · intro j hj
      simp only [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]
        exact_mod_cast (by omega : j ≤ n)
    · intro j hj
      have : (0 : ℝ) ≤ j / n := by positivity
      linarith
  have h2 := p32_sum_fact_le n
  have h3 : (0 : ℝ) < 2 / 2 ^ n := by positivity
  linarith

/-- Spivak's `e`: the least upper bound of `{a_1, a_2, a_3, …}`. -/
noncomputable def p32_e : ℝ := sSup (Set.range p32_a)

/-- **Problem 32 (c).** The set `{a_n}` is bounded above (by 3), `e = sup a_n` is an upper
bound, and for every `ε > 0` we have `e − a_n < ε` for all large `n`. -/
theorem problem32_c :
    BddAbove (Set.range p32_a) ∧ (∀ n, p32_a n ≤ p32_e) ∧ p32_e ≤ 3 ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, p32_e - p32_a n < ε := by
  have hb : BddAbove (Set.range p32_a) :=
    ⟨3, by rintro _ ⟨n, rfl⟩; exact (problem32_c_lt_three n).le⟩
  refine ⟨hb, fun n => le_csSup hb ⟨n, rfl⟩,
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact (problem32_c_lt_three n).le),
    fun ε hε => ?_⟩
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty p32_a) (show p32_e - ε < p32_e by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have := problem32_b_strictMono.monotone hn
  linarith

/-- **Problem 32 (c).** This `e` is `Real.exp 1`. -/
theorem problem32_c_exp : p32_e = Real.exp 1 := by
  have hb : BddAbove (Set.range p32_a) := problem32_c.1
  have h1 := tendsto_atTop_ciSup problem32_b_strictMono.monotone hb
  have h2 : Tendsto p32_a atTop (𝓝 (Real.exp 1)) := by
    exact Real.tendsto_one_add_div_pow_exp 1
  exact tendsto_nhds_unique h1 h2

/-- **Problem 32 (d), the sandwich.** If `n ≥ 1` and `n ≤ x ≤ n + 1`, then
`(1 + 1/(n+1))^n ≤ (1 + 1/x)^x ≤ (1 + 1/n)^{n+1}`. -/
theorem problem32_d_sandwich (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx1 : (n : ℝ) ≤ x)
    (hx2 : x ≤ n + 1) :
    (1 + 1 / ((n : ℝ) + 1)) ^ n ≤ (1 + 1 / x) ^ x ∧
      (1 + 1 / x) ^ x ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hb : 1 ≤ 1 + 1 / x := by have := one_div_pos.mpr hx0; linarith
  constructor
  · calc (1 + 1 / ((n : ℝ) + 1)) ^ n ≤ (1 + 1 / x) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          have := one_div_le_one_div_of_le hx0 hx2
          linarith
      _ = (1 + 1 / x) ^ ((n : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 + 1 / x) ^ x := Real.rpow_le_rpow_of_exponent_le hb hx1
  · calc (1 + 1 / x) ^ x ≤ (1 + 1 / x) ^ (((n + 1 : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb (by push_cast; linarith)
      _ = (1 + 1 / x) ^ (n + 1) := Real.rpow_natCast _ _
      _ ≤ (1 + 1 / (n : ℝ)) ^ (n + 1) := by
          apply pow_le_pow_left₀ (by positivity)
          have := one_div_le_one_div_of_le (by linarith) hx1
          linarith

/-- **Problem 32 (d), the sandwich exactly as printed** (p. 354): if `n ≥ 1` and
`n ≤ x ≤ n + 1`, then `(1 + 1/(n+1))^n ≤ (1 + 1/x)^x ≤ (1 + 1/(n+1))^{n+1}`. The printed upper
bound is sharper than the classical `(1 + 1/n)^{n+1}` of `problem32_d_sandwich`; it holds
because `(1 + 1/x)^x` is increasing (Problem 17, `problem17_mono`). -/
theorem problem32_d_sandwich_printed (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx1 : (n : ℝ) ≤ x)
    (hx2 : x ≤ n + 1) :
    (1 + 1 / ((n : ℝ) + 1)) ^ n ≤ (1 + 1 / x) ^ x ∧
      (1 + 1 / x) ^ x ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
  refine ⟨(problem32_d_sandwich n hn x hx1 hx2).1, ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hmono : (1 + 1 / x) ^ x ≤ (1 + 1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) :=
    problem17_mono.monotoneOn (show x ∈ Ioi (0:ℝ) from hx0)
      (show (n : ℝ) + 1 ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; positivity) hx2
  calc (1 + 1 / x) ^ x ≤ (1 + 1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1) := hmono
    _ = (1 + 1 / ((n : ℝ) + 1)) ^ (((n + 1 : ℕ)) : ℝ) := by push_cast; ring_nf
    _ = (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) := Real.rpow_natCast _ _

/-- **Problem 32 (d).** `lim_{x→∞} (1 + 1/x)^x = e`. -/
theorem problem32_d_atTop : ApproachesAtTop (fun x : ℝ => (1 + 1 / x) ^ x) p32_e := by
  rw [approachesAtTop_iff, problem32_c_exp]; exact p32_tendsto_atTop

/-- **Problem 32 (d).** `lim_{x→−∞} (1 + 1/x)^x = e`. -/
theorem problem32_d_atBot : ApproachesAtBot (fun x : ℝ => (1 + 1 / x) ^ x) p32_e := by
  rw [approachesAtBot_iff, problem32_c_exp]; exact p32_tendsto_atBot

/-- **Problem 32 (d).** `lim_{h→0} (1 + h)^{1/h} = e`. -/
theorem problem32_d : ApproachesLimit (fun h : ℝ => (1 + h) ^ (1 / h)) 0 p32_e := by
  rw [approachesLimit_iff, problem32_c_exp]; exact p32_tendsto_zero

/-! ## Problem 34: `x^y = y^x` and the function `(log x)/x` -/

/-- `h(x) = (log x)/x`. -/
noncomputable def p34_h (x : ℝ) : ℝ := Real.log x / x

theorem p34_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt p34_h ((1 - Real.log x) / x ^ 2) x := by
  have h : HasDerivAt (fun y => Real.log y / y) _ x :=
    (Real.hasDerivAt_log hx.ne').div (hasDerivAt_id' x) hx.ne'
  refine h.congr_deriv ?_
  rw [inv_mul_cancel₀ hx.ne', mul_one]

theorem p34_continuousOn : ContinuousOn p34_h (Ioi 0) :=
  fun x hx => (p34_hasDerivAt hx).continuousAt.continuousWithinAt

/-- **Problem 34 (a).** `h′(x) = (1 − log x)/x²` for `x > 0`. -/
theorem problem34_a_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint p34_h x ((1 - Real.log x) / x ^ 2) :=
  Bridge.of_hasDerivAt (p34_hasDerivAt hx)

/-- **Problem 34 (a).** `h` is strictly increasing on `(0, e]`. -/
theorem problem34_a_mono : StrictMonoOn p34_h (Ioc 0 (Real.exp 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
    (p34_continuousOn.mono fun x hx => hx.1)
  intro x hx
  rw [interior_Ioc] at hx
  rw [(p34_hasDerivAt hx.1).deriv]
  have : Real.log x < 1 := by
    rw [Real.log_lt_iff_lt_exp hx.1]; exact hx.2
  apply div_pos (by linarith) (by have := hx.1; positivity)

/-- **Problem 34 (a).** `h` is strictly decreasing on `[e, ∞)`. -/
theorem problem34_a_anti : StrictAntiOn p34_h (Ici (Real.exp 1)) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (p34_continuousOn.mono fun x hx => lt_of_lt_of_le he hx)
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := he.trans hx
  rw [(p34_hasDerivAt hx0).deriv]
  have : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]; exact hx
  apply div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem p34_h_e : p34_h (Real.exp 1) = 1 / Real.exp 1 := by
  simp [p34_h]

theorem p34_lt_max {x : ℝ} (hx : 0 < x) (hxe : x ≠ Real.exp 1) :
    p34_h x < p34_h (Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rcases lt_or_gt_of_ne hxe with h | h
  · exact problem34_a_mono ⟨hx, h.le⟩ ⟨he, le_rfl⟩ h
  · exact problem34_a_anti (mem_Ici.mpr le_rfl) (show Real.exp 1 ≤ x from h.le) h

/-- **Problem 34 (a).** The maximum value of `h` on `(0, ∞)` is `1/e`, attained only at `e`. -/
theorem problem34_a_max :
    p34_h (Real.exp 1) = 1 / Real.exp 1 ∧
      ∀ x, 0 < x → x ≠ Real.exp 1 → p34_h x < 1 / Real.exp 1 :=
  ⟨p34_h_e, fun x hx hxe => p34_h_e ▸ p34_lt_max hx hxe⟩

/-- **Problem 34 (a).** `h(1) = 0`, `h < 0` on `(0, 1)` and `h > 0` on `(1, ∞)`. -/
theorem problem34_a_sign :
    p34_h 1 = 0 ∧ (∀ x, 0 < x → x < 1 → p34_h x < 0) ∧ (∀ x, 1 < x → 0 < p34_h x) := by
  refine ⟨by simp [p34_h], fun x hx hx1 => ?_, fun x hx1 => ?_⟩
  · exact div_neg_of_neg_of_pos (Real.log_neg hx hx1) hx
  · exact div_pos (Real.log_pos hx1) (by linarith)

/-- **Problem 34 (a).** `lim_{x→∞} (log x)/x = 0`. -/
theorem problem34_a_atTop : ApproachesAtTop p34_h 0 := by
  rw [approachesAtTop_iff]
  show Tendsto (fun x => Real.log x / x) atTop (𝓝 0)
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- **Problem 34 (a).** `(log x)/x → −∞` as `x → 0⁺`. -/
theorem problem34_a_zero :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < x → x < δ → p34_h x < N := by
  intro N
  refine ⟨min 1 (Real.exp (min N 0)), by positivity, fun x hx hxd => ?_⟩
  have hx1 : x < 1 := lt_of_lt_of_le hxd (min_le_left _ _)
  have hxN : x < Real.exp (min N 0) := lt_of_lt_of_le hxd (min_le_right _ _)
  have hl : Real.log x < min N 0 := by rw [Real.log_lt_iff_lt_exp hx]; exact hxN
  have hl0 : Real.log x < 0 := lt_of_lt_of_le hl (min_le_right _ _)
  have : Real.log x / x ≤ Real.log x := by
    rw [div_le_iff₀ hx]; nlinarith
  unfold p34_h
  linarith [min_le_left N 0]

/-- `x^y < y^x ↔ h(x) < h(y)` for `x, y > 0`. -/
theorem p34_rpow_lt_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ y < y ^ x ↔ p34_h x < p34_h y := by
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hx y) (Real.rpow_pos_of_pos hy x),
    Real.log_rpow hx, Real.log_rpow hy, p34_h, p34_h, div_lt_div_iff₀ hx hy]
  constructor <;> intro h <;> linarith

/-- `x^y = y^x ↔ h(x) = h(y)` for `x, y > 0`. -/
theorem p34_rpow_eq_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ y = y ^ x ↔ p34_h x = p34_h y := by
  constructor
  · intro h
    rcases lt_trichotomy (p34_h x) (p34_h y) with h1 | h1 | h1
    · have := (p34_rpow_lt_iff hx hy).2 h1; linarith
    · exact h1
    · have := (p34_rpow_lt_iff hy hx).2 h1; linarith
  · intro h
    rcases lt_trichotomy (x ^ y) (y ^ x) with h1 | h1 | h1
    · have := (p34_rpow_lt_iff hx hy).1 h1; linarith
    · exact h1
    · have := (p34_rpow_lt_iff hy hx).1 h1; linarith

theorem p34_e_lt_pi : Real.exp 1 < Real.pi := by
  have := Real.exp_one_lt_d9
  have := Real.pi_gt_three
  linarith

/-- **Problem 34 (b).** `π^e < e^π`. -/
theorem problem34_b : Real.pi ^ Real.exp 1 < Real.exp 1 ^ Real.pi := by
  rw [p34_rpow_lt_iff Real.pi_pos (Real.exp_pos 1)]
  exact problem34_a_anti (show Real.exp 1 ≤ Real.exp 1 from le_rfl) p34_e_lt_pi.le p34_e_lt_pi

theorem p34_h_nonpos {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : p34_h x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.le hx1) hx.le

theorem p34_one_lt_exp : 1 < Real.exp 1 := p32_one_lt_exp

/-- **Problem 34 (c), first half.** If `0 < x ≤ 1` or `x = e`, the only `y > 0` with
`x^y = y^x` is `y = x`. -/
theorem problem34_c_i {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxe : x ≤ 1 ∨ x = Real.exp 1)
    (h : x ^ y = y ^ x) : y = x := by
  rw [p34_rpow_eq_iff hx hy] at h
  rcases hxe with hx1 | rfl
  · have hy1 : y ≤ 1 := by
      by_contra hy1
      have := (problem34_a_sign.2.2 y (by linarith))
      linarith [p34_h_nonpos hx hx1]
    have := p34_one_lt_exp
    exact problem34_a_mono.injOn ⟨hy, by linarith⟩ ⟨hx, by linarith⟩ h.symm
  · by_contra hne
    have := p34_lt_max hy hne
    linarith

/-- For `0 < t < 1/e` there is `y > e` with `h(y) = t`. -/
theorem p34_exists_gt {t : ℝ} (ht0 : 0 < t) (ht : t < p34_h (Real.exp 1)) :
    ∃ y, Real.exp 1 < y ∧ p34_h y = t := by
  have hlim : Tendsto p34_h atTop (𝓝 0) := approachesAtTop_iff.mp problem34_a_atTop
  obtain ⟨M, hM1, hM2⟩ :=
    (((tendsto_order.1 hlim).2 t ht0).and (eventually_gt_atTop (Real.exp 1))).exists
  have hsub := intermediate_value_Icc' hM2.le
    (p34_continuousOn.mono fun z hz => lt_of_lt_of_le (Real.exp_pos 1) hz.1)
  obtain ⟨y, hy, hyt⟩ := hsub ⟨hM1.le, ht.le⟩
  refine ⟨y, lt_of_le_of_ne hy.1 ?_, hyt⟩
  rintro rfl; linarith

/-- For `0 < t < 1/e` there is `y ∈ (1, e)` with `h(y) = t`. -/
theorem p34_exists_lt {t : ℝ} (ht0 : 0 < t) (ht : t < p34_h (Real.exp 1)) :
    ∃ y, 1 < y ∧ y < Real.exp 1 ∧ p34_h y = t := by
  have hsub := intermediate_value_Icc p34_one_lt_exp.le
    (p34_continuousOn.mono fun z hz => lt_of_lt_of_le one_pos hz.1)
  have h1 : p34_h 1 = 0 := problem34_a_sign.1
  obtain ⟨y, hy, hyt⟩ := hsub ⟨by linarith, ht.le⟩
  refine ⟨y, lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_, hyt⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- **Problem 34 (c).** If `1 < x < e` and `y ≠ x`, `y > 0`, `x^y = y^x`, then `y > e`. -/
theorem problem34_c_iii {x y : ℝ} (hx1 : 1 < x) (hxe : x < Real.exp 1) (hyx : y ≠ x)
    (hy : 0 < y) (h : x ^ y = y ^ x) : Real.exp 1 < y := by
  rw [p34_rpow_eq_iff (by linarith) hy] at h
  by_contra hye
  push_neg at hye
  exact hyx (problem34_a_mono.injOn ⟨hy, hye⟩ ⟨by linarith, hxe.le⟩ h.symm)

/-- **Problem 34 (c).** If `x > e` and `y ≠ x`, `y > 0`, `x^y = y^x`, then `1 < y < e`. -/
theorem problem34_c_iv {x y : ℝ} (hxe : Real.exp 1 < x) (hyx : y ≠ x)
    (hy : 0 < y) (h : x ^ y = y ^ x) : 1 < y ∧ y < Real.exp 1 := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans hxe
  rw [p34_rpow_eq_iff hx0 hy] at h
  have hpos : 0 < p34_h x := problem34_a_sign.2.2 x (p34_one_lt_exp.trans hxe)
  constructor
  · by_contra hy1
    push_neg at hy1
    linarith [p34_h_nonpos hy hy1]
  · by_contra hye
    push_neg at hye
    exact hyx (problem34_a_anti.injOn hye (show Real.exp 1 ≤ x from hxe.le) h.symm)

/-- **Problem 34 (c), second half.** If `x > 1`, `x ≠ e`, there is exactly one `y ≠ x`
(`y > 0`) with `x^y = y^x`. -/
theorem problem34_c_ii {x : ℝ} (hx1 : 1 < x) (hxe : x ≠ Real.exp 1) :
    ∃! y, y ≠ x ∧ 0 < y ∧ x ^ y = y ^ x := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < p34_h x := problem34_a_sign.2.2 x hx1
  have hmax : p34_h x < p34_h (Real.exp 1) := p34_lt_max hx0 hxe
  rcases lt_or_gt_of_ne hxe with hlt | hgt
  · obtain ⟨y, hy, hyt⟩ := p34_exists_gt hpos hmax
    have hy0 : 0 < y := (Real.exp_pos 1).trans hy
    refine ⟨y, ⟨by intro h; linarith, hy0, (p34_rpow_eq_iff hx0 hy0).2 hyt.symm⟩, ?_⟩
    rintro z ⟨hzx, hz0, hz⟩
    have hze := problem34_c_iii hx1 hlt hzx hz0 hz
    rw [p34_rpow_eq_iff hx0 hz0] at hz
    exact problem34_a_anti.injOn (show Real.exp 1 ≤ z from hze.le)
      (show Real.exp 1 ≤ y from hy.le) (hz.symm.trans hyt.symm)
  · obtain ⟨y, hy1, hye, hyt⟩ := p34_exists_lt hpos hmax
    have hy0 : 0 < y := by linarith
    refine ⟨y, ⟨by intro h; linarith, hy0, (p34_rpow_eq_iff hx0 hy0).2 hyt.symm⟩, ?_⟩
    rintro z ⟨hzx, hz0, hz⟩
    have hze := problem34_c_iv hgt hzx hz0 hz
    rw [p34_rpow_eq_iff hx0 hz0] at hz
    exact problem34_a_mono.injOn ⟨hz0, hze.2.le⟩ ⟨hy0, hye.le⟩ (hz.symm.trans hyt.symm)

theorem p34_d_aux (x y : ℕ) (hxy : x < y) (h : x ^ y = y ^ x) : x = 2 ∧ y = 4 := by
  rcases Nat.lt_or_ge x 2 with hx | hx
  · interval_cases x
    · rw [zero_pow (by omega)] at h; simp at h
    · simp at h; omega
  · have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
    have hr : (x : ℝ) ^ (y : ℝ) = (y : ℝ) ^ (x : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]; exact_mod_cast h
    have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have hx2 : x = 2 := by
      by_contra hne
      have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast (show 3 ≤ x by omega)
      have := problem34_c_iv (x := x) (y := y) (by linarith) (by intro h; linarith)
        (by linarith) hr
      linarith
    subst hx2
    refine ⟨rfl, ?_⟩
    have he2 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h4 : (2 : ℝ) ^ (4 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    push_cast at hr
    obtain ⟨z, _, hz⟩ := problem34_c_ii (x := 2) one_lt_two he2.ne
    have e1 := hz (y : ℝ) ⟨by intro h; linarith, by linarith, hr⟩
    have e2 := hz 4 ⟨by norm_num, by norm_num, h4⟩
    have : (y : ℝ) = 4 := e1.trans e2.symm
    exact_mod_cast this

/-- **Problem 34 (d).** If `x, y` are natural numbers with `x^y = y^x`, then `x = y`, or
`x = 2, y = 4`, or `x = 4, y = 2`. -/
theorem problem34_d (x y : ℕ) (h : x ^ y = y ^ x) :
    x = y ∨ (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact Or.inr (Or.inl (p34_d_aux x y hxy h))
  · exact Or.inl hxy
  · obtain ⟨h1, h2⟩ := p34_d_aux y x hxy h.symm
    exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- The solution set `{(x, y) : x, y > 0, x^y = y^x}`. -/
def p34_S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ p.2 = p.2 ^ p.1}

/-- The straight line `y = x` (`x > 0`). -/
def p34_diag : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = p.1}

/-- The curve `γ(u) = (u^{1/(u−1)}, u^{u/(u−1)})`, `γ(1) = (e, e)`; along it `y = u·x`. -/
noncomputable def p34_γ (u : ℝ) : ℝ × ℝ :=
  if u = 1 then (Real.exp 1, Real.exp 1) else (u ^ (1 / (u - 1)), u ^ (u / (u - 1)))

/-- The first coordinate of `γ`. -/
noncomputable def p34_φ (u : ℝ) : ℝ := if u = 1 then Real.exp 1 else u ^ (1 / (u - 1))

theorem p34_γ_eq {u : ℝ} (hu : 0 < u) : p34_γ u = (p34_φ u, u * p34_φ u) := by
  unfold p34_γ p34_φ
  split_ifs with h1
  · subst h1; simp
  · have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [show u / (u - 1) = 1 + 1 / (u - 1) by field_simp; ring, Real.rpow_add hu,
      Real.rpow_one]

theorem p34_φ_continuousAt {u : ℝ} (hu : 0 < u) : ContinuousAt p34_φ u := by
  by_cases h1 : u = 1
  · subst h1
    rw [continuousAt_iff_punctured_nhds]
    have hk : Tendsto (fun v : ℝ => v - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have : Tendsto (fun v : ℝ => v - 1) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact sub_ne_zero.mpr hv
    have := p32_tendsto_zero.comp hk
    have he : p34_φ 1 = Real.exp 1 := by simp [p34_φ]
    rw [he]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    simp only [Function.comp, p34_φ, if_neg (show v ≠ 1 from hv)]
    ring_nf
  · have hc : ContinuousAt (fun v : ℝ => v ^ (1 / (v - 1))) u :=
      continuousAt_id.rpow (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr h1)) (Or.inl hu.ne')
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h1] with v hv
    simp [p34_φ, if_neg (show v ≠ 1 from hv)]

/-- **Problem 34 (e), the curve is continuous.** `γ` is continuous on `(0, ∞)`; continuity at
`u = 1` is the limit `u^{1/(u−1)} → e` of Problem 32. -/
theorem problem34_e_continuous : ContinuousOn p34_γ (Ioi 0) := by
  have h : ContinuousOn (fun u => (p34_φ u, u * p34_φ u)) (Ioi 0) := by
    intro u hu
    exact ((p34_φ_continuousAt hu).prodMk (continuousAt_id.mul (p34_φ_continuousAt hu)))
      |>.continuousWithinAt
  exact h.congr fun u hu => p34_γ_eq hu

theorem p34_γ_mem {u : ℝ} (hu : 0 < u) : p34_γ u ∈ p34_S := by
  rw [p34_γ_eq hu]
  by_cases h1 : u = 1
  · subst h1
    simp [p34_S, p34_φ, Real.exp_pos]
  · have hφ : p34_φ u = u ^ (1 / (u - 1)) := by simp [p34_φ, h1]
    have hx : 0 < p34_φ u := by rw [hφ]; exact Real.rpow_pos_of_pos hu _
    refine ⟨hx, mul_pos hu hx, ?_⟩
    rw [p34_rpow_eq_iff hx (mul_pos hu hx)]
    have hl : Real.log (p34_φ u) = 1 / (u - 1) * Real.log u := by rw [hφ, Real.log_rpow hu]
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr h1
    simp only [p34_h]
    rw [Real.log_mul hu.ne' hx.ne', hl]
    field_simp
    ring

/-- **Problem 34 (e).** The solution set of `x^y = y^x` (`x, y > 0`) is the union of the line
`y = x` and the curve `γ`. -/
theorem problem34_e_union : p34_S = p34_diag ∪ p34_γ '' Ioi 0 := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy, hxy⟩
    simp only at hx hy hxy
    by_cases hyx : y = x
    · exact Or.inl ⟨hx, hyx⟩
    · right
      set u := y / x with hu_def
      have hu : 0 < u := div_pos hy hx
      have hu1 : u ≠ 1 := by
        intro h; apply hyx; rw [hu_def, div_eq_one_iff_eq hx.ne'] at h; exact h
      have hyu : y = u * x := by rw [hu_def]; field_simp
      refine ⟨u, hu, ?_⟩
      rw [p34_γ_eq hu]
      have hφ : p34_φ u = u ^ (1 / (u - 1)) := by simp [p34_φ, hu1]
      have hφx : p34_φ u = x := by
        rw [hφ, ← Real.exp_log hx, Real.rpow_def_of_pos hu]
        congr 1
        rw [p34_rpow_eq_iff hx hy] at hxy
        simp only [p34_h] at hxy
        rw [hyu, Real.log_mul hu.ne' hx.ne'] at hxy
        have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
        field_simp at hxy ⊢
        linarith
      rw [hφx, ← hyu]
  · rintro (⟨hx, hyx⟩ | ⟨u, hu, hγ⟩)
    · simp only at hx hyx
      subst hyx
      exact ⟨hx, hx, rfl⟩
    · rw [← hγ]; exact p34_γ_mem hu

/-- **Problem 34 (e).** The line and the curve intersect exactly at `(e, e)`. -/
theorem problem34_e_inter : p34_diag ∩ p34_γ '' Ioi 0 = {(Real.exp 1, Real.exp 1)} := by
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_image, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hyx⟩, u, hu, hγ⟩
    simp only at hx hyx
    by_cases h1 : u = 1
    · subst h1; simp [p34_γ] at hγ; exact ⟨hγ.1.symm, hγ.2.symm⟩
    · exfalso
      rw [p34_γ_eq hu, Prod.mk.injEq] at hγ
      obtain ⟨h1', h2'⟩ := hγ
      rw [hyx, ← h1'] at h2'
      have hφ : 0 < p34_φ u := h1' ▸ hx
      apply h1
      have : (u - 1) * p34_φ u = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨Real.exp_pos 1, rfl⟩, 1, mem_Ioi.mpr one_pos, by simp [p34_γ]⟩

/-! ### Problem 34 (f) -/

/-- `f₂⁻¹`: for `0 < t < 1/e`, the unique `y > e` with `(log y)/y = t`. -/
noncomputable def p34_G (t : ℝ) : ℝ :=
  if ht : 0 < t ∧ t < p34_h (Real.exp 1) then Classical.choose (p34_exists_gt ht.1 ht.2) else 0

theorem p34_G_spec {t : ℝ} (ht0 : 0 < t) (ht : t < p34_h (Real.exp 1)) :
    Real.exp 1 < p34_G t ∧ p34_h (p34_G t) = t := by
  have hh : 0 < t ∧ t < p34_h (Real.exp 1) := ⟨ht0, ht⟩
  unfold p34_G
  rw [dif_pos hh]
  exact Classical.choose_spec (p34_exists_gt ht0 ht)

/-- `g = f₂⁻¹ ∘ f₁`: for `1 < x < e`, `g(x)` is the unique number `> e` with
`x^{g(x)} = g(x)^x`. -/
noncomputable def p34_g (x : ℝ) : ℝ := p34_G (p34_h x)

/-- **Problem 34 (f), the definition of `g` is correct.** For `1 < x < e`, `g(x) > e`,
`x^{g(x)} = g(x)^x`, and `g(x)` is the only number `> e` with this property. -/
theorem problem34_f_spec {x : ℝ} (hx1 : 1 < x) (hxe : x < Real.exp 1) :
    Real.exp 1 < p34_g x ∧ x ^ p34_g x = p34_g x ^ x ∧
      ∀ y, Real.exp 1 < y → x ^ y = y ^ x → y = p34_g x := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < p34_h x := problem34_a_sign.2.2 x hx1
  have hmax : p34_h x < p34_h (Real.exp 1) := p34_lt_max hx0 hxe.ne
  obtain ⟨hg1, hg2⟩ := p34_G_spec hpos hmax
  have hg0 : 0 < p34_g x := (Real.exp_pos 1).trans hg1
  refine ⟨hg1, (p34_rpow_eq_iff hx0 hg0).2 hg2.symm, fun y hy hxy => ?_⟩
  have hy0 : 0 < y := (Real.exp_pos 1).trans hy
  rw [p34_rpow_eq_iff hx0 hy0] at hxy
  exact problem34_a_anti.injOn (show Real.exp 1 ≤ y from hy.le)
    (show Real.exp 1 ≤ p34_g x from hg1.le) (hxy.symm.trans hg2.symm)

theorem p34_G_continuousAt {t0 : ℝ} (ht0 : 0 < t0) (ht : t0 < p34_h (Real.exp 1)) :
    ContinuousAt p34_G t0 := by
  obtain ⟨hy0e, hy0t⟩ := p34_G_spec ht0 ht
  set y0 := p34_G t0 with hy0
  rw [Metric.continuousAt_iff]
  intro ε hε
  set ε' := min ε (y0 - Real.exp 1) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by linarith)
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ y0 - Real.exp 1 := min_le_right _ _
  have ha : t0 < p34_h (y0 - ε') := by
    rw [← hy0t]
    exact problem34_a_anti (show Real.exp 1 ≤ y0 - ε' by linarith)
      (show Real.exp 1 ≤ y0 by linarith) (by linarith)
  have hb : p34_h (y0 + ε') < t0 := by
    rw [← hy0t]
    exact problem34_a_anti (show Real.exp 1 ≤ y0 by linarith)
      (show Real.exp 1 ≤ y0 + ε' by linarith) (by linarith)
  refine ⟨min (min (p34_h (y0 - ε') - t0) (t0 - p34_h (y0 + ε'))) (min t0 (p34_h (Real.exp 1) - t0)),
    by apply lt_min <;> apply lt_min <;> linarith, fun {t} htd => ?_⟩
  rw [Real.dist_eq] at htd ⊢
  have h1 := lt_of_lt_of_le htd (min_le_left _ _)
  have h2 := lt_of_lt_of_le htd (min_le_right _ _)
  have h11 := lt_of_lt_of_le h1 (min_le_left _ _)
  have h12 := lt_of_lt_of_le h1 (min_le_right _ _)
  have h21 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h22 := lt_of_lt_of_le h2 (min_le_right _ _)
  rw [abs_lt] at h11 h12 h21 h22
  obtain ⟨hGe, hGt⟩ := p34_G_spec (t := t) (by linarith) (by linarith)
  rw [abs_lt]
  constructor
  · by_contra hc
    push_neg at hc
    have : p34_h (y0 - ε') ≤ p34_h (p34_G t) :=
      problem34_a_anti.antitoneOn (show Real.exp 1 ≤ p34_G t by linarith)
        (show Real.exp 1 ≤ y0 - ε' by linarith) (by linarith)
    linarith
  · by_contra hc
    push_neg at hc
    have : p34_h (p34_G t) ≤ p34_h (y0 + ε') :=
      problem34_a_anti.antitoneOn (show Real.exp 1 ≤ y0 + ε' by linarith)
        (show Real.exp 1 ≤ p34_G t by linarith) (by linarith)
    linarith

/-- **Problem 34 (f).** For `1 < x < e`, `g` is differentiable at `x` and
`g′(x) = g(x)²/(1 − log g(x)) · (1 − log x)/x²`. -/
theorem problem34_f {x : ℝ} (hx1 : 1 < x) (hxe : x < Real.exp 1) :
    HasDerivAtPoint p34_g x
      (p34_g x ^ 2 / (1 - Real.log (p34_g x)) * ((1 - Real.log x) / x ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hpos : 0 < p34_h x := problem34_a_sign.2.2 x hx1
  have hmax : p34_h x < p34_h (Real.exp 1) := p34_lt_max hx0 hxe.ne
  obtain ⟨hg1, hg2⟩ := p34_G_spec hpos hmax
  set t0 := p34_h x
  set y0 := p34_G t0
  have hy0 : 0 < y0 := (Real.exp_pos 1).trans hg1
  have hlog : 1 < Real.log y0 := by rw [Real.lt_log_iff_exp_lt hy0]; exact hg1
  have hne : (1 - Real.log y0) / y0 ^ 2 ≠ 0 := div_ne_zero (by linarith) (by positivity)
  have hG : HasDerivAt p34_G ((1 - Real.log y0) / y0 ^ 2)⁻¹ t0 := by
    apply HasDerivAt.of_local_left_inverse (p34_G_continuousAt hpos hmax)
      (p34_hasDerivAt hy0) hne
    filter_upwards [Ioo_mem_nhds hpos hmax] with t ht
    exact (p34_G_spec ht.1 ht.2).2
  have hc := hG.comp x (p34_hasDerivAt hx0)
  have hc' : HasDerivAt p34_g (((1 - Real.log y0) / y0 ^ 2)⁻¹ * ((1 - Real.log x) / x ^ 2)) x :=
    hc
  refine Bridge.of_hasDerivAt (hc'.congr_deriv ?_)
  rw [inv_div]
  rfl

/-- **Problem 34 (f).** In particular `g` is differentiable on `(1, e)`. -/
theorem problem34_f_differentiable {x : ℝ} (hx1 : 1 < x) (hxe : x < Real.exp 1) :
    DifferentiableAtPoint p34_g x :=
  ⟨_, problem34_f hx1 hxe⟩



/-! ## Problem 35: convexity of `exp`, weighted AM–GM -/

/-- A strictly convex function (in Mathlib's sense) is convex in Spivak's sense. -/
theorem p35_convexOnI_of_strict {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConvexOn ℝ I f) :
    Chapter11.Appendix.ConvexOnI f I := by
  rw [Chapter11.Appendix.problem4 (convex_iff_ordConnected.mp hf.1)]
  intro x hx y hy hxy t ht0 ht1
  have := hf.2 hx hy hxy ht0 (by linarith : (0:ℝ) < 1 - t) (by ring)
  simpa [smul_eq_mul] using this

/-- Problem 35(a): `exp` is convex (on `ℝ`) and `log` is concave (on `(0, ∞)`). -/
theorem problem35_a :
    Chapter11.Appendix.ConvexOnI Real.exp univ ∧ Chapter11.Appendix.ConcaveOnI Real.log (Ioi 0) :=
  ⟨p35_convexOnI_of_strict strictConvexOn_exp,
    Chapter11.Appendix.concave_iff_neg_convex.mpr
      (p35_convexOnI_of_strict strictConcaveOn_log_Ioi.neg)⟩

/-- Problem 35(b): the weighted arithmetic–geometric mean inequality: if `pᵢ > 0`,
`∑ pᵢ = 1` and `zᵢ > 0`, then `z₁^{p₁} ⋯ zₙ^{pₙ} ≤ p₁z₁ + ⋯ + pₙzₙ`.  Proved as Spivak
suggests, from Jensen's inequality (Problem 9 of the Appendix to Chapter 11) for the
convex function `exp`, applied at the points `log zᵢ`.

**Correction to Spivak:** the book prints a strict inequality `<`; that is false when all
the `zᵢ` are equal (see `problem35_b_not_strict`).  The correct statement is `≤`, with
strict inequality exactly when the `zᵢ` are not all equal (`problem35_b_strict`). -/
theorem problem35_b {n : ℕ} (p z : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hz : ∀ i, 0 < z i) : ∏ i, z i ^ p i ≤ ∑ i, p i * z i := by
  cases n with
  | zero => simp at hs
  | succ k =>
    have h : Real.exp (∑ i, p i * Real.log (z i)) ≤ ∑ i, p i * Real.exp (Real.log (z i)) :=
      (Chapter11.Appendix.problem9 ordConnected_univ problem35_a.1 k p
        (fun i => Real.log (z i)) hp hs (fun _ => mem_univ _)).2
    have e1 : Real.exp (∑ i, p i * Real.log (z i)) = ∏ i, z i ^ p i := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.rpow_def_of_pos (hz i), mul_comm]
    have e2 : ∀ i, Real.exp (Real.log (z i)) = z i := fun i => Real.exp_log (hz i)
    simp only [e2] at h
    rw [e1] at h
    exact h

/-- Problem 35(b), the book's strict form, refuted: with one point (`n = 1`, `p₁ = 1`,
`z₁ = 1`) both sides equal `1`. -/
theorem problem35_b_not_strict : ¬ ∀ (n : ℕ) (p z : Fin n → ℝ), (∀ i, 0 < p i) →
    ∑ i, p i = 1 → (∀ i, 0 < z i) → ∏ i, z i ^ p i < ∑ i, p i * z i := by
  intro h
  have := h 1 (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (by simp) (fun _ => one_pos)
  simp at this

/-- Problem 35(b), the correct strict form: the inequality is strict exactly when the
`zᵢ` are not all equal. -/
theorem problem35_b_strict {n : ℕ} (p z : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hz : ∀ i, 0 < z i) : ∏ i, z i ^ p i < ∑ i, p i * z i ↔ ∃ j k, z j ≠ z k := by
  have := Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ p z (fun i _ => hp i) hs
    (fun i _ => (hz i).le)
  simpa using this

/-- Problem 35(c): another proof of `Gₙ ≤ Aₙ` (Problem 2-22), as the case `pᵢ = 1/n` of (b):
`(a₁ ⋯ aₙ)^{1/n} ≤ (a₁ + ⋯ + aₙ)/n` for `aᵢ > 0`. -/
theorem problem35_c {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ i, a i) ^ ((1 : ℝ) / n) ≤ (∑ i, a i) / n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := problem35_b (fun _ => (1:ℝ) / n) a (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp) ha
  rw [← Real.finset_prod_rpow _ _ (fun i _ => (ha i).le)]
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Problem 36: the integral form of Jensen's inequality -/

/-- `inf (log ∘ f) ≤ log (inf f)` on `[x, y]` (in fact they are equal). -/
theorem p36_infOn_log_le {f : ℝ → ℝ} {x y m : ℝ} (hxy : x ≤ y) (hm : 0 < m)
    (hfm : ∀ z ∈ Icc x y, m ≤ f z) :
    infOn (fun t => Real.log (f t)) x y ≤ Real.log (infOn f x y) := by
  have hne : (f '' Icc x y).Nonempty := (nonempty_Icc.mpr hxy).image f
  have hbdd : BddBelow ((fun t => Real.log (f t)) '' Icc x y) := ⟨Real.log m, by
    rintro _ ⟨z, hz, rfl⟩; exact Real.log_le_log hm (hfm z hz)⟩
  have hpos : m ≤ infOn f x y := le_infOn hxy hfm
  rw [Real.le_log_iff_exp_le (by linarith)]
  apply le_csInf hne
  rintro _ ⟨z, hz, rfl⟩
  have h1 : infOn (fun t => Real.log (f t)) x y ≤ Real.log (f z) := csInf_le hbdd ⟨z, hz, rfl⟩
  have hfz : 0 < f z := by linarith [hfm z hz]
  calc Real.exp _ ≤ Real.exp (Real.log (f z)) := Real.exp_le_exp.mpr h1
    _ = f z := Real.exp_log hfz

/-- The tangent line to `log` at `c` lies above the graph. -/
theorem p36_log_le_tangent {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    Real.log y ≤ Real.log c + (y - c) / c := by
  have := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at this
  have e : y / c - 1 = (y - c) / c := by field_simp
  linarith

/-- A lower bound `m` for `f` gives `L(f, P) ≥ m (b - a)`. -/
theorem p36_lowerSum_ge {f : ℝ → ℝ} {a b m : ℝ} (hfm : ∀ x ∈ Icc a b, m ≤ f x) {P : Finset ℝ}
    (hP : IsPartition P a b) : m * (b - a) ≤ lowerSum f P := by
  rw [← chainSum_width hP m]
  unfold lowerSum
  apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
  intro x y hx hxy hy
  exact mul_le_mul_of_nonneg_right
    (le_infOn hxy.le fun z hz => hfm z ⟨hx.trans hz.1, hz.2.trans hy⟩) (by linarith)

/-- Problem 36(c), the discrete step: Jensen's inequality for the concave function `log`,
with weights `(tᵢ - tᵢ₋₁)/(b - a)` and points `mᵢ = inf f` on the `i`-th piece, gives for
*every* partition `P` (not only the equal ones of part (a))
`(1/(b-a)) L(log f, P) ≤ log((1/(b-a)) L(f, P))`.  (The weighted Jensen step is carried
out through the tangent line of `log` at the weighted mean.)  `f` must have a positive
lower bound `m` on `[a, b]` for `L(log f, P)` to make sense. -/
theorem problem36_c_lower {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b) (hm : 0 < m)
    (hfm : ∀ x ∈ Icc a b, m ≤ f x) {P : Finset ℝ} (hP : IsPartition P a b) :
    1 / (b - a) * lowerSum (fun x => Real.log (f x)) P ≤
      Real.log (1 / (b - a) * lowerSum f P) := by
  have hba : 0 < b - a := by linarith
  have hL := p36_lowerSum_ge hfm hP
  set c := 1 / (b - a) * lowerSum f P with hc
  have hcL : c * (b - a) = lowerSum f P := by rw [hc]; field_simp
  have hcm : m ≤ c := le_of_mul_le_mul_right (by linarith) hba
  have hc0 : 0 < c := by linarith
  have hsum : chainSum (fun x y => (Real.log c - 1) * (y - x) + 1 / c * (infOn f x y * (y - x)))
      (pts P) = (Real.log c - 1) * (b - a) + 1 / c * lowerSum f P := by
    rw [chainSum_add, chainSum_width hP, chainSum_mul]
    rfl
  have hle : lowerSum (fun x => Real.log (f x)) P ≤
      chainSum (fun x y => (Real.log c - 1) * (y - x) + 1 / c * (infOn f x y * (y - x)))
        (pts P) := by
    unfold lowerSum
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    have hfm' : ∀ z ∈ Icc x y, m ≤ f z := fun z hz => hfm z ⟨hx.trans hz.1, hz.2.trans hy⟩
    have hI : m ≤ infOn f x y := le_infOn hxy.le hfm'
    have h1 := p36_infOn_log_le hxy.le hm hfm'
    have h2 := p36_log_le_tangent hc0 (show 0 < infOn f x y by linarith)
    have e : (infOn f x y - c) / c = infOn f x y / c - 1 := by field_simp
    have h3 : infOn (fun t => Real.log (f t)) x y ≤ (Real.log c - 1) + infOn f x y / c := by
      linarith
    calc infOn (fun t => Real.log (f t)) x y * (y - x)
        ≤ ((Real.log c - 1) + infOn f x y / c) * (y - x) :=
          mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = _ := by ring
  rw [hsum, ← hcL] at hle
  have e2 : 1 / c * (c * (b - a)) = b - a := by field_simp
  rw [e2] at hle
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hba]
  linarith

/-- Problem 36(a): if `f` is positive on `[a, b]` (with a positive lower bound `m`, needed
for `L(log f, Pₙ)` to be defined) and `Pₙ` is the partition of `[a, b]` into `n` equal
pieces, then `(1/(b-a)) L(log f, Pₙ) ≤ log((1/(b-a)) L(f, Pₙ))`.  (With equal pieces this is
`(1/n) ∑ log mᵢ ≤ log((1/n) ∑ mᵢ)`, i.e. `Gₙ ≤ Aₙ` for the `mᵢ`; it is the special case
`P = Pₙ` of `problem36_c_lower`.) -/
theorem problem36_a {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b) (hm : 0 < m)
    (hfm : ∀ x ∈ Icc a b, m ≤ f x) {n : ℕ} (hn : 0 < n) :
    1 / (b - a) * lowerSum (fun x => Real.log (f x)) (unifPart a b n) ≤
      Real.log (1 / (b - a) * lowerSum f (unifPart a b n)) :=
  problem36_c_lower hab hm hfm (isPartition_unif hab hn)

/-- Problem 36(c), the finite inequality: Jensen's inequality for a *concave* `g`,
`∑ pᵢ g(xᵢ) ≤ g(∑ pᵢ xᵢ)` for `pᵢ > 0`, `∑ pᵢ = 1` (from Problem 9 of the Appendix to
Chapter 11 applied to the convex function `-g`). -/
theorem problem36_c_jensen {g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hg : Chapter11.Appendix.ConcaveOnI g I) (n : ℕ) (p x : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hx : ∀ i, x i ∈ I) :
    ∑ i, p i * g (x i) ≤ g (∑ i, p i * x i) := by
  have h : -g (∑ i, p i * x i) ≤ ∑ i, p i * -g (x i) :=
    (Chapter11.Appendix.problem9 hI (Chapter11.Appendix.concave_iff_neg_convex.mp hg) n p x hp hs
      hx).2
  have e : ∑ i, p i * -g (x i) = -∑ i, p i * g (x i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h
  linarith

/-- A function with `f > 0` and `log f` bounded on `[a, b]` has a positive lower bound. -/
theorem p36_lower_bound {f : ℝ → ℝ} {a b : ℝ} (hpos : ∀ x ∈ Icc a b, 0 < f x)
    (hlog : Integrable (fun x => Real.log (f x)) a b) : ∃ m, 0 < m ∧ ∀ x ∈ Icc a b, m ≤ f x := by
  obtain ⟨K, hK⟩ := hlog.1
  refine ⟨Real.exp (-K), Real.exp_pos _, fun x hx => ?_⟩
  have h1 : -K ≤ Real.log (f x) := (abs_le.mp (hK x hx)).1
  calc Real.exp (-K) ≤ Real.exp (Real.log (f x)) := Real.exp_le_exp.mpr h1
    _ = f x := Real.exp_log (hpos x hx)

/-- Problem 36(c), the application: using the Jensen inequality for `log` on the lower sums
of *every* partition (`problem36_c_lower`) one gets the result of part (b) directly for any
integrable `f > 0` (with `log f` integrable), with no limiting argument:
`(1/(b-a)) ∫ₐᵇ log f ≤ log((1/(b-a)) ∫ₐᵇ f)`. -/
theorem problem36_c {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hpos : ∀ x ∈ Icc a b, 0 < f x)
    (hf : Integrable f a b) (hlog : Integrable (fun x => Real.log (f x)) a b) :
    1 / (b - a) * integral (fun x => Real.log (f x)) a b ≤
      Real.log (1 / (b - a) * integral f a b) := by
  have hba : 0 < b - a := by linarith
  obtain ⟨m, hm, hfm⟩ := p36_lower_bound hpos hlog
  have key : ∀ P, IsPartition P a b → lowerSum (fun x => Real.log (f x)) P ≤
      (b - a) * Real.log (1 / (b - a) * integral f a b) := by
    intro P hP
    have h1 := problem36_c_lower hab hm hfm hP
    have hL := lower_le_integral hf hab hP
    have hLm := p36_lowerSum_ge hfm hP
    have hpos' : 0 < 1 / (b - a) * lowerSum f P := by
      have : 0 < lowerSum f P := by nlinarith
      positivity
    have h2 : Real.log (1 / (b - a) * lowerSum f P) ≤ Real.log (1 / (b - a) * integral f a b) :=
      Real.log_le_log hpos' (mul_le_mul_of_nonneg_left hL (by positivity))
    have h3 := h1.trans h2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hba] at h3
    linarith
  have hsup : integral (fun x => Real.log (f x)) a b ≤
      (b - a) * Real.log (1 / (b - a) * integral f a b) := by
    rw [integral_of_lt hab]
    exact csSup_le (lowerSums_nonempty hab.le) (by rintro _ ⟨P, hP, rfl⟩; exact key P hP)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hba]
  linarith

/-- A convex function in Spivak's sense is convex in Mathlib's (weak) sense. -/
theorem p36_convexOn {g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hg : Chapter11.Appendix.ConvexOnI g I) : ConvexOn ℝ I g := by
  refine ⟨convex_iff_ordConnected.mpr hI, fun x hx y hy t u ht hu htu => ?_⟩
  have := Chapter11.Appendix.convex_weak hI hg hx hy ht (by linarith : t ≤ 1)
  have hu' : u = 1 - t := by linarith
  subst hu'
  simpa [smul_eq_mul] using this

/-- Supporting line: a convex function lies above a line through any interior point. -/
theorem p36_support {g : ℝ → ℝ} {I : Set ℝ} (hg : ConvexOn ℝ I g) {c : ℝ}
    (hc : c ∈ interior I) : ∃ s, ∀ y ∈ I, g c + s * (y - c) ≤ g y := by
  refine ⟨derivWithin g (Ioi c) c, fun y hy => ?_⟩
  rcases lt_trichotomy y c with h | rfl | h
  · have h1 := hg.slope_le_leftDeriv_of_mem_interior hy hc h
    have h2 := hg.leftDeriv_le_rightDeriv_of_mem_interior hc
    rw [slope_def_field] at h1
    have h3 : (g c - g y) / (c - y) ≤ derivWithin g (Ioi c) c := h1.trans h2
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  · simp
  · have h1 := hg.rightDeriv_le_slope_of_mem_interior hc hy h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

/-- Jensen's integral inequality for a (weakly) convex `g` on an open set containing the
values of `f`. -/
theorem p36_jensen_integral {f g : ℝ → ℝ} {a b m M : ℝ} {I : Set ℝ} (hab : a < b)
    (hIo : IsOpen I) (hg : ConvexOn ℝ I g) (hmM : Icc m M ⊆ I)
    (hfI : ∀ x ∈ Icc a b, f x ∈ Icc m M) (hf : Integrable f a b)
    (hgf : Integrable (fun x => g (f x)) a b) :
    g (1 / (b - a) * integral f a b) ≤ 1 / (b - a) * integral (fun x => g (f x)) a b := by
  have hba : 0 < b - a := by linarith
  set c := 1 / (b - a) * integral f a b with hc
  have hI : c * (b - a) = integral f a b := by rw [hc]; field_simp
  have h7 := Chapter13.theorem7 hab hf (fun x hx => (hfI x hx).1) (fun x hx => (hfI x hx).2)
  have hcI : c ∈ Icc m M :=
    ⟨le_of_mul_le_mul_right (by linarith [h7.1]) hba,
      le_of_mul_le_mul_right (by linarith [h7.2]) hba⟩
  obtain ⟨s, hs⟩ := p36_support hg (by rw [hIo.interior_eq]; exact hmM hcI)
  obtain ⟨hi1, hv1⟩ := Chapter13.theorem6 hab hf s
  obtain ⟨hi2, hv2⟩ := integral_const hab (g c - s * c)
  obtain ⟨hi3, hv3⟩ := Chapter13.theorem5 hab hi1 hi2
  have hle := Chapter13.problem13_b hab hgf hi3 (fun x hx => by
    have := hs (f x) (hmM (hfI x hx))
    show s * f x + (g c - s * c) ≤ g (f x)
    linarith)
  rw [hv3, hv1, hv2, ← hI] at hle
  have h' : g c * (b - a) ≤ integral (fun x => g (f x)) a b := by linarith
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hba]
  exact h'

/-- Problem 36(d): the general theorem (Jensen's inequality for integrals).  If `g` is
convex on an open interval `I` and `f` is integrable on `[a, b]` with values in a closed
interval `[m, M] ⊆ I`, and `g ∘ f` is integrable, then
`g((1/(b-a)) ∫ₐᵇ f) ≤ (1/(b-a)) ∫ₐᵇ g ∘ f`.  (Continuity of `g` is automatic for a convex
function on an open interval, and is not needed as a hypothesis.) -/
theorem problem36_d {f g : ℝ → ℝ} {a b m M : ℝ} {I : Set ℝ} (hab : a < b) (hIo : IsOpen I)
    (hI : I.OrdConnected) (hg : Chapter11.Appendix.ConvexOnI g I) (hmM : Icc m M ⊆ I)
    (hfI : ∀ x ∈ Icc a b, f x ∈ Icc m M) (hf : Integrable f a b)
    (hgf : Integrable (fun x => g (f x)) a b) :
    g (1 / (b - a) * integral f a b) ≤ 1 / (b - a) * integral (fun x => g (f x)) a b :=
  p36_jensen_integral hab hIo (p36_convexOn hI hg) hmM hfI hf hgf

/-- Problem 36(d), the case of `g` convex on all of `ℝ`: no condition on the values of `f`. -/
theorem problem36_d_univ {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : Chapter11.Appendix.ConvexOnI g univ) (hf : Integrable f a b)
    (hgf : Integrable (fun x => g (f x)) a b) :
    g (1 / (b - a) * integral f a b) ≤ 1 / (b - a) * integral (fun x => g (f x)) a b := by
  obtain ⟨K, hK⟩ := hf.1
  exact problem36_d hab isOpen_univ ordConnected_univ hg (subset_univ (Icc (-K) K))
    (fun x hx => abs_le.mp (hK x hx)) hf hgf

/-- Problem 36(d), concave form: for `g` concave the inequality reverses,
`(1/(b-a)) ∫ₐᵇ g ∘ f ≤ g((1/(b-a)) ∫ₐᵇ f)`. -/
theorem problem36_d_concave {f g : ℝ → ℝ} {a b m M : ℝ} {I : Set ℝ} (hab : a < b)
    (hIo : IsOpen I) (hI : I.OrdConnected) (hg : Chapter11.Appendix.ConcaveOnI g I)
    (hmM : Icc m M ⊆ I) (hfI : ∀ x ∈ Icc a b, f x ∈ Icc m M) (hf : Integrable f a b)
    (hgf : Integrable (fun x => g (f x)) a b) :
    1 / (b - a) * integral (fun x => g (f x)) a b ≤ g (1 / (b - a) * integral f a b) := by
  have hneg : Integrable (fun x => -g (f x)) a b :=
    integrable_congr_Icc (fun x _ => by ring) (Chapter13.theorem6 hab hgf (-1)).1
  have hval : integral (fun x => -g (f x)) a b = -integral (fun x => g (f x)) a b := by
    rw [integral_congr_uIcc (g := fun x => -1 * g (f x)) (fun x _ => by ring),
      (Chapter13.theorem6 hab hgf (-1)).2]
    ring
  have h := problem36_d (g := fun y => -g y) hab hIo hI
    (Chapter11.Appendix.concave_iff_neg_convex.mp hg) hmM hfI hf hneg
  rw [hval] at h
  linarith

/-- Problem 36(b): for integrable `f > 0` on `[a, b]` (with `log f` integrable),
`(1/(b-a)) ∫ₐᵇ log f ≤ log((1/(b-a)) ∫ₐᵇ f)`.  Proved here as the special case `g = log`
(concave on `(0, ∞)`) of the general theorem of part (d); `problem36_c` gives the direct
proof from the lower sums. -/
theorem problem36_b {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hpos : ∀ x ∈ Icc a b, 0 < f x)
    (hf : Integrable f a b) (hlog : Integrable (fun x => Real.log (f x)) a b) :
    1 / (b - a) * integral (fun x => Real.log (f x)) a b ≤
      Real.log (1 / (b - a) * integral f a b) := by
  obtain ⟨m, hm, hfm⟩ := p36_lower_bound hpos hlog
  obtain ⟨M, hM⟩ := hf.1
  exact problem36_d_concave hab isOpen_Ioi ordConnected_Ioi problem35_a.2
    (fun y hy => lt_of_lt_of_le hm hy.1)
    (fun x hx => ⟨hfm x hx, (le_abs_self _).trans (hM x hx)⟩) hf hlog

/-! ## Problems 37–39: functional equations -/

/-- Problem 37: if `f' = f` and `f(x + y) = f(x) f(y)` for all `x, y`, then `f = exp` or
`f = 0`. -/
theorem problem37 {f : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f x))
    (hm : ∀ x y, f (x + y) = f x * f y) : f = Real.exp ∨ f = 0 := by
  obtain ⟨c, hc⟩ := Chapter18.theorem5 hd
  rw [expS_eq] at hc
  have h0 := hm 0 0
  simp only [add_zero, hc, Real.exp_zero, mul_one] at h0
  have h1 : c * (c - 1) = 0 := by linear_combination -h0
  rcases mul_eq_zero.mp h1 with h | h
  · right; funext x; simp [hc, h]
  · left; funext x; rw [hc, show c = 1 by linarith, one_mul]

/-- Problem 38: if `f` is continuous and `f(x + y) = f(x) f(y)` for all `x, y`, then either
`f = 0` or `f(1) > 0` and `f(x) = f(1)ˣ` for all `x`.  (Via Problem 8-7 applied to the
continuous additive function `log ∘ f`.) -/
theorem problem38 {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x)
    (hm : ∀ x y, f (x + y) = f x * f y) : f = 0 ∨ (0 < f 1 ∧ ∀ x, f x = f 1 ^ x) := by
  by_cases hz : ∃ x0, f x0 = 0
  · left
    obtain ⟨x0, hx0⟩ := hz
    funext x
    have := hm x0 (x - x0)
    rw [hx0, zero_mul, show x0 + (x - x0) = x by ring] at this
    simpa using this
  · push_neg at hz
    right
    have hpos : ∀ x, 0 < f x := fun x => by
      have := hm (x / 2) (x / 2)
      rw [add_halves] at this
      rw [this]
      exact mul_self_pos.mpr (hz _)
    have hgc : ∀ x, ContinuousAtPoint (fun x => Real.log (f x)) x := fun x =>
      Bridge.of_continuousAt ((Bridge.to_continuousAt (hc x)).log (hz x))
    have hga : ∀ x y, Real.log (f (x + y)) = Real.log (f x) + Real.log (f y) := fun x y => by
      rw [hm, Real.log_mul (hz x) (hz y)]
    have hl := Chapter08.problem7 hgc hga
    refine ⟨hpos 1, fun x => ?_⟩
    rw [Real.rpow_def_of_pos (hpos 1)]
    have := hl x
    rw [← this, Real.exp_log (hpos x)]

/-- Problem 39: if `f` is continuous on `(0, ∞)` and `f(xy) = f(x) + f(y)` for all
`x, y > 0`, then `f(x) = f(e) log x` for all `x > 0` (this includes the book's alternative
`f = 0`, the case `f(e) = 0`).  Hint used: `g(x) = f(eˣ)` is continuous and additive. -/
theorem problem39 {f : ℝ → ℝ} (hc : ∀ x, 0 < x → ContinuousAtPoint f x)
    (hm : ∀ x y, 0 < x → 0 < y → f (x * y) = f x + f y) :
    ∀ x, 0 < x → f x = f (Real.exp 1) * Real.log x := by
  have hgc : ∀ x, ContinuousAtPoint (fun x => f (Real.exp x)) x := fun x =>
    Bridge.of_continuousAt
      (ContinuousAt.comp (g := f) (Bridge.to_continuousAt (hc _ (Real.exp_pos x)))
        Real.continuous_exp.continuousAt)
  have hga : ∀ x y, f (Real.exp (x + y)) = f (Real.exp x) + f (Real.exp y) := fun x y => by
    rw [Real.exp_add]; exact hm _ _ (Real.exp_pos x) (Real.exp_pos y)
  have hl := Chapter08.problem7 hgc hga
  intro x hx
  have := hl (Real.log x)
  simp only [Real.exp_log hx] at this
  exact this

/-- Problem 39, in the book's form: `f = 0` on `(0, ∞)` or `f(x) = f(e) log x` there. -/
theorem problem39' {f : ℝ → ℝ} (hc : ∀ x, 0 < x → ContinuousAtPoint f x)
    (hm : ∀ x y, 0 < x → 0 < y → f (x * y) = f x + f y) :
    (∀ x, 0 < x → f x = 0) ∨ ∀ x, 0 < x → f x = f (Real.exp 1) * Real.log x :=
  Or.inr (problem39 hc hm)

/-! ## Problem 49 -/

/-- `log 2 / log 10` is irrational: `2^q = 10^p` is impossible for `p ≥ 1`. -/
theorem p49_irrational : Irrational (Real.log 2 / Real.log 10) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hqpos : (0:ℝ) < q := by rw [hq]; positivity
  have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hqpos)
  have hq' : (q:ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hden : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, q.num = N := ⟨q.num.toNat, (Int.toNat_of_nonneg hnum.le).symm⟩
  have hN0 : 0 < N := by omega
  rw [hq', hN] at hq
  push_cast at hq
  have key : (q.den:ℝ) * Real.log 2 = (N:ℝ) * Real.log 10 := by
    field_simp at hq; linarith
  have hpow : (2:ℝ) ^ q.den = 10 ^ N := by
    have := congrArg Real.exp key
    rwa [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)] at this
  have hnat : 2 ^ q.den = 10 ^ N := by exact_mod_cast hpow
  have h5 : 5 ∣ 2 ^ q.den := hnat ▸ dvd_pow (by norm_num : 5 ∣ 10) hN0.ne'
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h5
  norm_num at this

/-- Problem 49: `log₁₀ 2` is irrational (Spivak's `logbS 10 2 = log 2 / log 10`). -/
theorem problem49 : Irrational (logbS 10 2) := by
  rw [logbS, logS_eq (by norm_num), logS_eq (by norm_num)]
  exact p49_irrational

/-- Problem 49, with Mathlib's `Real.logb`. -/
theorem problem49_logb : Irrational (Real.logb 10 2) := p49_irrational




/-! ## Problem 42: linear differential equations with constant coefficients -/

section Problem42

open Polynomial

/-- `y` solves `(∗∗)`: `aₙ y⁽ⁿ⁾ + ⋯ + a₁ y' + a₀ y = 0`, where `aᵢ` are the coefficients of `p`
(`n = deg p`). `D i` is the `i`-th derivative of `y`. -/
def p42_Solves (p : ℝ[X]) (y : ℝ → ℝ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, D 0 = y ∧ (∀ i x, HasDerivAtPoint (D i) x (D (i + 1) x)) ∧
    ∀ x, ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * D i x = 0

/-- The operator `q ↦ q' + α q`: `(q(x) e^{αx})' = (T q)(x) e^{αx}`. -/
noncomputable def p42_T (α : ℝ) : Module.End ℝ ℝ[X] := Polynomial.derivative + α • 1

theorem p42_deriv (α : ℝ) (q : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x => q.eval x * Real.exp (α * x))
      ((p42_T α q).eval x * Real.exp (α * x)) x := by
  have h2 : HasDerivAt (fun x => Real.exp (α * x)) (Real.exp (α * x) * α) x := by
    simpa using ((hasDerivAt_id x).const_mul α).exp
  have hT : (p42_T α q).eval x = (Polynomial.derivative q).eval x + α * q.eval x := by
    simp only [p42_T, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, eval_add,
      eval_smul, smul_eq_mul]
  rw [hT]
  exact ((q.hasDerivAt x).mul h2).congr_deriv (by ring)

theorem p42_aeval_XC (α : ℝ) : aeval (p42_T α) (X - C α) = Polynomial.derivative := by
  simp [p42_T, Algebra.algebraMap_eq_smul_one]

theorem p42_kill (α : ℝ) (p s : ℝ[X]) (r k : ℕ) (hs : p = (X - C α) ^ r * s) (hk : k < r) :
    aeval (p42_T α) p (X ^ k) = 0 := by
  rw [hs, mul_comm, map_mul, map_pow (aeval (p42_T α)), p42_aeval_XC, Module.End.mul_apply, Module.End.pow_apply,
    iterate_derivative_eq_zero (by rw [natDegree_X_pow]; exact hk), map_zero]

/-- **Problem 42 (c).** If `α` is a root of `(∗)` of order `r` (i.e. `(x − α)ʳ` divides the
polynomial), then `y(x) = xᵏ e^{αx}` solves `(∗∗)` for `0 ≤ k ≤ r − 1`. -/
theorem problem42_c (p : ℝ[X]) (α : ℝ) (r k : ℕ) (hdvd : (X - C α) ^ r ∣ p) (hk : k < r) :
    p42_Solves p (fun x => x ^ k * Real.exp (α * x)) := by
  obtain ⟨s, hs⟩ := hdvd
  refine ⟨fun i x => ((p42_T α ^ i) (X ^ k)).eval x * Real.exp (α * x), ?_, ?_, ?_⟩
  · funext x; simp
  · intro i x
    show HasDerivAtPoint (fun x => ((p42_T α ^ i) (X ^ k)).eval x * Real.exp (α * x)) x
      (((p42_T α ^ (i + 1)) (X ^ k)).eval x * Real.exp (α * x))
    rw [pow_succ', Module.End.mul_apply]
    exact Bridge.of_hasDerivAt (p42_deriv α _ x)
  · intro x
    have h := p42_kill α p s r k hs hk
    rw [aeval_eq_sum_range] at h
    have h2 := congrArg (fun q => q.eval x * Real.exp (α * x)) h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, eval_finset_sum, eval_smul,
      smul_eq_mul, Finset.sum_mul, eval_zero, zero_mul] at h2
    show ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * (((p42_T α ^ i) (X ^ k)).eval x * Real.exp (α * x)) = 0
    simpa only [mul_assoc] using h2

/-- **Problem 42 (a).** If `α` is a root of `(∗)`, then `y(x) = e^{αx}` satisfies `(∗∗)`. -/
theorem problem42_a (p : ℝ[X]) (α : ℝ) (hp : p.IsRoot α) :
    p42_Solves p (fun x => Real.exp (α * x)) := by
  have := problem42_c p α 1 0 (by rw [pow_one]; exact dvd_iff_isRoot.mpr hp) one_pos
  simpa using this

/-- **Problem 42 (b).** If `α` is a double root of `(∗)`, then `y(x) = x e^{αx}` satisfies `(∗∗)`. -/
theorem problem42_b (p : ℝ[X]) (α : ℝ) (hp : (X - C α) ^ 2 ∣ p) :
    p42_Solves p (fun x => x * Real.exp (α * x)) := by
  have := problem42_c p α 2 1 hp one_lt_two
  simpa using this

/-- **Problem 42 (d).** Any linear combination `c₁ y₁ + ⋯ + cₙ yₙ` of solutions of `(∗∗)` is a
solution of `(∗∗)`. -/
theorem problem42_d {ι : Type*} (p : ℝ[X]) (s : Finset ι) (c : ι → ℝ) (y : ι → ℝ → ℝ)
    (hy : ∀ i ∈ s, p42_Solves p (y i)) : p42_Solves p (fun x => ∑ i ∈ s, c i * y i x) := by
  choose! D hD0 hD hDs using hy
  refine ⟨fun j x => ∑ i ∈ s, c i * D i j x, ?_, ?_, ?_⟩
  · funext x
    exact Finset.sum_congr rfl fun i hi => by rw [hD0 i hi]
  · intro j x
    apply Bridge.of_hasDerivAt
    have : HasDerivAt (∑ i ∈ s, fun x => c i * D i j x) (∑ i ∈ s, c i * D i (j + 1) x) x :=
      HasDerivAt.sum fun i hi => (Bridge.to_hasDerivAt (hD i hi j x)).const_mul (c i)
    have e : (fun x => ∑ i ∈ s, c i * D i j x) = ∑ i ∈ s, fun x => c i * D i j x := by
      funext z; simp [Finset.sum_apply]
    show HasDerivAt (fun x => ∑ i ∈ s, c i * D i j x) (∑ i ∈ s, c i * D i (j + 1) x) x
    rw [e]; exact this
  · intro x
    show ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * ∑ i ∈ s, c i * D i j x = 0
    rw [show ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * ∑ i ∈ s, c i * D i j x =
        ∑ i ∈ s, c i * ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * D i j x from by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
    exact Finset.sum_eq_zero fun i hi => by rw [hDs i hi x, mul_zero]

end Problem42

/-! ## Problem 43: `f'' = f`, `f(0) = f'(0) = 0` forces `f = 0` -/

theorem p43_const_Ioo {h h' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hz : ∀ t ∈ Ioo a b, h' t = 0) : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, h x = h y :=
  fun x hx y hy => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by show deriv h t = 0; rw [(hd t).deriv, hz t ht]) hx hy

theorem p43_continuous {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (Bridge.to_hasDerivAt (hf x)).continuousAt

theorem p44_expneg (x : ℝ) : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
  simpa using ((hasDerivAt_id x).neg).exp

/-- **Problem 43 (a).** If `f'' = f` (here `f' = f₁`, `f₁' = f`) and `f(0) = f'(0) = 0`, then
`f² − (f')² = 0`. -/
theorem problem43_a {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f x)) (h0 : f 0 = 0) (h1 : f1 0 = 0) :
    ∀ x, f x ^ 2 - f1 x ^ 2 = 0 := by
  have hD : ∀ x, HasDerivAtPoint (fun x => f x * f x - f1 x * f1 x) x 0 := fun x =>
    Bridge.of_hasDerivAt (by
      have := ((Bridge.to_hasDerivAt (hf x)).mul (Bridge.to_hasDerivAt (hf x))).sub
        ((Bridge.to_hasDerivAt (hf1 x)).mul (Bridge.to_hasDerivAt (hf1 x)))
      exact this.congr_deriv (by ring))
  intro x
  have := Chapter11.const_of_deriv_zero hD x 0
  simp only [h0, h1, mul_zero, sub_zero] at this
  rw [sq, sq]; exact this

/-- **Problem 43 (b).** Under the hypotheses of Problem 43, if `f(x) ≠ 0` for all `x` in an
interval `(a, b)`, then either `f(x) = c eˣ` for all `x ∈ (a, b)` or `f(x) = c e⁻ˣ` for all
`x ∈ (a, b)`, for some constant `c`. -/
theorem problem43_b {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f x)) (h0 : f 0 = 0) (h1 : f1 0 = 0) {a b : ℝ}
    (hab : a < b) (hne : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∃ c, ∀ x ∈ Ioo a b, f x = c * Real.exp x) ∨ (∃ c, ∀ x ∈ Ioo a b, f x = c * Real.exp (-x)) := by
  have hsq := problem43_a hf hf1 h0 h1
  have hpm : ∀ x, f1 x = f x ∨ f1 x = -f x := fun x => by
    have h : (f1 x - f x) * (f1 x + f x) = 0 := by linear_combination -(hsq x)
    rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith
  have hfc := p43_continuous hf
  have hf1c := p43_continuous hf1
  have hcase : (∀ x ∈ Ioo a b, f1 x = f x) ∨ (∀ x ∈ Ioo a b, f1 x = -f x) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hcon
    have hx2 : f1 x = -f x := (hpm x).resolve_left hx1
    have hy2 : f1 y = f y := (hpm y).resolve_right hy1
    have hsub := isPreconnected_Ioo.intermediate_value hx hy
      (f := fun t => f1 t * f t) (hf1c.mul hfc).continuousOn
    have hfx := hne x hx
    have hfy := hne y hy
    have h0mem : (0 : ℝ) ∈ Icc (f1 x * f x) (f1 y * f y) := by
      rw [hx2, hy2]
      exact ⟨by nlinarith [sq_pos_of_ne_zero hfx], by nlinarith [sq_pos_of_ne_zero hfy]⟩
    obtain ⟨z, hz, hz0⟩ := hsub h0mem
    have hfz := hne z hz
    try simp only [] at hz0
    rcases hpm z with h | h
    · rw [h] at hz0; exact hfz (mul_self_eq_zero.mp hz0)
    · rw [h] at hz0; exact hfz (by nlinarith [sq_nonneg (f z)])
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases hcase with hc | hc
  · left
    refine ⟨f ((a + b) / 2) * Real.exp (-((a + b) / 2)), fun x hx => ?_⟩
    have hk := p43_const_Ioo (h := fun t => f t * Real.exp (-t))
      (h' := fun t => f1 t * Real.exp (-t) + f t * -Real.exp (-t))
      (fun t => (Bridge.to_hasDerivAt (hf t)).mul (p44_expneg t))
      (fun t ht => by rw [hc t ht]; ring) x hx _ hm
    rw [← hk, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · right
    refine ⟨f ((a + b) / 2) * Real.exp ((a + b) / 2), fun x hx => ?_⟩
    have hk := p43_const_Ioo (h := fun t => f t * Real.exp t)
      (h' := fun t => f1 t * Real.exp t + f t * Real.exp t)
      (fun t => (Bridge.to_hasDerivAt (hf t)).mul (Real.hasDerivAt_exp t))
      (fun t ht => by rw [hc t ht]; ring) x hx _ hm
    rw [← hk, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Problem 43 (c), the "why?" step.** If `f(0) = 0` and `f(x₀) ≠ 0` for some `x₀ > 0`, then
there is `a` with `0 ≤ a < x₀`, `f(a) = 0`, and `f(x) ≠ 0` for `a < x < x₀`
(take `a = sup {x ∈ [0, x₀] : f(x) = 0}`). -/
theorem problem43_c {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x)) (h0 : f 0 = 0)
    {x0 : ℝ} (hx0 : 0 < x0) (hne : f x0 ≠ 0) :
    ∃ a, 0 ≤ a ∧ a < x0 ∧ f a = 0 ∧ ∀ x ∈ Ioo a x0, f x ≠ 0 := by
  set S := Icc 0 x0 ∩ {x | f x = 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_eq (p43_continuous hf) continuous_const)
  have hSn : S.Nonempty := ⟨0, ⟨le_refl _, hx0.le⟩, h0⟩
  have hSb : BddAbove S := ⟨x0, fun x hx => hx.1.2⟩
  have ha := hSc.csSup_mem hSn hSb
  refine ⟨sSup S, ha.1.1, lt_of_le_of_ne ha.1.2 fun h => hne (h ▸ ha.2), ha.2, fun x hx hfx => ?_⟩
  have : x ≤ sSup S := le_csSup hSb ⟨⟨by linarith [ha.1.1, hx.1], hx.2.le⟩, hfx⟩
  linarith [hx.1]

/-- **Problem 43 (c), the "why?" step for `x₀ < 0`.** If `f(0) = 0` and `f(x₀) ≠ 0` with
`x₀ < 0`, there is `a` with `x₀ < a ≤ 0`, `f(a) = 0`, and `f(x) ≠ 0` for `x₀ < x < a`. -/
theorem problem43_c_neg {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x)) (h0 : f 0 = 0)
    {x0 : ℝ} (hx0 : x0 < 0) (hne : f x0 ≠ 0) :
    ∃ a, x0 < a ∧ a ≤ 0 ∧ f a = 0 ∧ ∀ x ∈ Ioo x0 a, f x ≠ 0 := by
  set S := Icc x0 0 ∩ {x | f x = 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_eq (p43_continuous hf) continuous_const)
  have hSn : S.Nonempty := ⟨0, ⟨hx0.le, le_refl _⟩, h0⟩
  have hSb : BddBelow S := ⟨x0, fun x hx => hx.1.1⟩
  have ha := hSc.csInf_mem hSn hSb
  refine ⟨sInf S, lt_of_le_of_ne ha.1.1 fun h => hne (h ▸ ha.2), ha.1.2, ha.2, fun x hx hfx => ?_⟩
  have : sInf S ≤ x := csInf_le hSb ⟨⟨hx.1.le, by linarith [ha.1.2, hx.2]⟩, hfx⟩
  linarith [hx.2]

theorem p43_vanish {f e : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hfc : Continuous f)
    (he : Continuous e) (he0 : ∀ x, e x ≠ 0) (heq : ∀ x ∈ Ioo a b, f x = c * e x)
    (hfa : f a = 0) : ∀ x ∈ Ioo a b, f x = 0 := by
  have hcl := Set.EqOn.closure (f := f) (g := fun x => c * e x) heq hfc (continuous_const.mul he)
  rw [closure_Ioo hab.ne] at hcl
  have h1 : f a = c * e a := hcl (left_mem_Icc.mpr hab.le)
  have hc : c = 0 := by
    rw [hfa] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (he0 a)
  intro x hx; rw [heq x hx, hc, zero_mul]

theorem p43_pos {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f x)) (h0 : f 0 = 0) (h1 : f1 0 = 0) :
    ∀ x0, 0 < x0 → f x0 = 0 := by
  intro x0 hx0
  by_contra hne
  obtain ⟨a, ha0, hax, hfa, hnz⟩ := problem43_c hf h0 hx0 hne
  have hm : (a + x0) / 2 ∈ Ioo a x0 := ⟨by linarith, by linarith⟩
  rcases problem43_b hf hf1 h0 h1 hax hnz with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact hnz _ hm (p43_vanish hax (p43_continuous hf) Real.continuous_exp
      (fun x => (Real.exp_pos x).ne') hc hfa _ hm)
  · exact hnz _ hm (p43_vanish (e := fun x => Real.exp (-x)) hax (p43_continuous hf)
      (Real.continuous_exp.comp continuous_neg) (fun x => (Real.exp_pos _).ne') hc hfa _ hm)

/-- **Problem 43.** If `f'' − f = 0` and `f(0) = f'(0) = 0`, then `f = 0`. (Here `f₁ = f'`.) -/
theorem problem43 {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f x)) (h0 : f 0 = 0) (h1 : f1 0 = 0) : ∀ x, f x = 0 := by
  intro x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · -- reflect: `g(t) = f(-t)` satisfies the same hypotheses
    have hg : ∀ t, HasDerivAtPoint (fun t => f (-t)) t (-f1 (-t)) := fun t =>
      Bridge.of_hasDerivAt (by
        have h0 : HasDerivAt f (f1 (-t)) (0 - t) := by rw [zero_sub]; exact Bridge.to_hasDerivAt (hf (-t))
        simpa using h0.comp_const_sub 0 t)
    have hg1 : ∀ t, HasDerivAtPoint (fun t => -f1 (-t)) t (f (-t)) := fun t =>
      Bridge.of_hasDerivAt (by
        have h0 : HasDerivAt f1 (f (-t)) (0 - t) := by rw [zero_sub]; exact Bridge.to_hasDerivAt (hf1 (-t))
        have h1 : HasDerivAt (fun x => f1 (-x)) (-f (-t)) t := by simpa using h0.comp_const_sub 0 t
        exact h1.neg.congr_deriv (neg_neg _))
    have := p43_pos hg hg1 (by simpa using h0) (by simpa using h1) (-x) (by linarith)
    simpa using this
  · rw [hx]; exact h0
  · exact p43_pos hf hf1 h0 h1 x hx

/-! ## Problem 44: the general solution of `f'' = f` -/

/-- **Problem 44 (a).** If `f'' − f = 0` (with `f' = f₁`), then `f(x) = a eˣ + b e⁻ˣ`, where
`a = (f(0) + f'(0))/2` and `b = (f(0) − f'(0))/2`. -/
theorem problem44_a {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f x)) :
    ∀ x, f x = (f 0 + f1 0) / 2 * Real.exp x + (f 0 - f1 0) / 2 * Real.exp (-x) := by
  set A := (f 0 + f1 0) / 2
  set B := (f 0 - f1 0) / 2
  have hg : ∀ x, HasDerivAtPoint (fun x => f x - (A * Real.exp x + B * Real.exp (-x))) x
      (f1 x - (A * Real.exp x - B * Real.exp (-x))) := fun x => Bridge.of_hasDerivAt (by
    have := (Bridge.to_hasDerivAt (hf x)).sub
      (((Real.hasDerivAt_exp x).const_mul A).add ((p44_expneg x).const_mul B))
    exact this.congr_deriv (by ring))
  have hg1 : ∀ x, HasDerivAtPoint (fun x => f1 x - (A * Real.exp x - B * Real.exp (-x))) x
      (f x - (A * Real.exp x + B * Real.exp (-x))) := fun x => Bridge.of_hasDerivAt (by
    have := (Bridge.to_hasDerivAt (hf1 x)).sub
      (((Real.hasDerivAt_exp x).const_mul A).sub ((p44_expneg x).const_mul B))
    exact this.congr_deriv (by ring))
  have h := problem43 hg hg1 (by simp only [neg_zero, Real.exp_zero, A, B]; ring)
    (by simp only [neg_zero, Real.exp_zero, A, B]; ring)
  intro x
  have := h x
  linarith

/-- **Problem 44 (b).** If `f'' − f = 0`, then `f = a sinh + b cosh` for some `a` and `b`
(namely `a = f'(0)`, `b = f(0)`). -/
theorem problem44_b {f f1 : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f1 x))
    (hf1 : ∀ x, HasDerivAtPoint f1 x (f x)) :
    ∃ a b : ℝ, ∀ x, f x = a * Real.sinh x + b * Real.cosh x :=
  ⟨f1 0, f 0, fun x => by rw [problem44_a hf hf1 x, Real.sinh_eq, Real.cosh_eq]; ring⟩

/-! ## Problem 45: `f⁽ⁿ⁾ = f⁽ⁿ⁻¹⁾` and `f⁽ⁿ⁾ = f⁽ⁿ⁻²⁾` -/

section Problem45

open Polynomial

/-- If `D 0, D 1, …, D m` are successive derivatives and `D m = 0`, then `D 0` is a polynomial
function of degree `< m`. -/
theorem p45_poly : ∀ (m : ℕ) (D : ℕ → ℝ → ℝ),
    (∀ i < m, ∀ x, HasDerivAtPoint (D i) x (D (i + 1) x)) → (∀ x, D m x = 0) →
    ∃ c : ℕ → ℝ, ∀ x, D 0 x = ∑ i ∈ Finset.range m, c i * x ^ i
  | 0, D, _, hm => ⟨0, fun x => by simpa using hm x⟩
  | m + 1, D, hD, hm => by
    obtain ⟨c, hc⟩ := p45_poly m (fun i => D (i + 1)) (fun i hi x => hD (i + 1) (by omega) x) hm
    have hc' : ∀ x, D 1 x = ∑ i ∈ Finset.range m, c i * x ^ i := hc
    set P : ℝ → ℝ := fun x => ∑ i ∈ Finset.range m, c i / ((i : ℝ) + 1) * x ^ (i + 1) with hPdef
    have hP : ∀ x, HasDerivAt P (∑ i ∈ Finset.range m, c i * x ^ i) x := by
      intro x
      have := HasDerivAt.sum (u := Finset.range m) (A := fun i x => c i / ((i : ℝ) + 1) * x ^ (i + 1))
        (A' := fun i => c i / ((i : ℝ) + 1) * (((i + 1 : ℕ) : ℝ) * x ^ (i + 1 - 1)))
        (fun i _ => (hasDerivAt_pow (i + 1) x).const_mul _)
      have e : P = ∑ i ∈ Finset.range m, fun x => c i / ((i : ℝ) + 1) * x ^ (i + 1) := by
        funext y; simp [P, Finset.sum_apply]
      rw [e]
      refine this.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
      simp only [Nat.add_sub_cancel]; push_cast; field_simp
    have hz : ∀ x, HasDerivAtPoint (fun x => D 0 x - P x) x 0 := fun x =>
      Bridge.of_hasDerivAt (by
        have := (Bridge.to_hasDerivAt (hD 0 (by omega) x)).sub (hP x)
        rwa [hc' x, sub_self] at this)
    refine ⟨fun i => if i = 0 then D 0 0 else c (i - 1) / i, fun x => ?_⟩
    have h1 := Chapter11.const_of_deriv_zero hz x 0
    have hP0 : P 0 = 0 := by simp [P]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_true, pow_zero, mul_one]
    push_cast
    have : P x = ∑ i ∈ Finset.range m, c i / ((i : ℝ) + 1) * x ^ (i + 1) := rfl
    linarith

theorem p45_eval (c : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range m, C (c i) * X ^ i).eval x = ∑ i ∈ Finset.range m, c i * x ^ i := by
  simp [eval_finset_sum]

theorem p45_iter (c : ℕ → ℝ) {m j : ℕ} (hj : m ≤ j) :
    (⇑Polynomial.derivative)^[j] (∑ i ∈ Finset.range m, C (c i) * X ^ i) = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · apply iterate_derivative_eq_zero
    have := natDegree_sum_le_of_forall_le (Finset.range m) (fun i => C (c i) * X ^ i) (n := m - 1)
      (fun i hi => (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega))
    omega

theorem p45_seq (P : ℝ[X]) (i : ℕ) (x : ℝ) :
    HasDerivAt (fun x => ((⇑Polynomial.derivative)^[i] P).eval x)
      (((⇑Polynomial.derivative)^[i + 1] P).eval x) x := by
  rw [Function.iterate_succ_apply']; exact Polynomial.hasDerivAt _ x

theorem p45_Q (A B : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun x => A * Real.exp x + (-1) ^ j * B * Real.exp (-x))
      (A * Real.exp x + (-1) ^ (j + 1) * B * Real.exp (-x)) x := by
  have := ((Real.hasDerivAt_exp x).const_mul A).add ((p44_expneg x).const_mul ((-1) ^ j * B))
  exact this.congr_deriv (by ring)

/-- **Problem 45 (a).** For `n ≥ 1`, the functions with `f⁽ⁿ⁾ = f⁽ⁿ⁻¹⁾` are exactly
`f(x) = c₀ + c₁x + ⋯ + c_{n−2}x^{n−2} + a eˣ` (a polynomial of degree `< n − 1` plus `a eˣ`).
Here `D i` is `f⁽ⁱ⁾`, required to exist for `i ≤ n`. -/
theorem problem45_a (f : ℝ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∃ D : ℕ → ℝ → ℝ, D 0 = f ∧ (∀ i < n, ∀ x, HasDerivAtPoint (D i) x (D (i + 1) x)) ∧
        ∀ x, D n x = D (n - 1) x) ↔
      ∃ (c : ℕ → ℝ) (a : ℝ), ∀ x, f x = ∑ i ∈ Finset.range (n - 1), c i * x ^ i + a * Real.exp x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨D, hD0, hD, hDn⟩
    have hE : ∀ x, HasDerivAtPoint (D k) x (D k x) := fun x => by
      have := hD k (by omega) x; rwa [hDn x] at this
    obtain ⟨K, hK⟩ := theorem5 hE
    rw [expS_eq] at hK
    obtain ⟨c, hc⟩ := p45_poly k (fun i x => D i x - K * Real.exp x)
      (fun i hi x => Bridge.of_hasDerivAt
        ((Bridge.to_hasDerivAt (hD i (by omega) x)).sub ((Real.hasDerivAt_exp x).const_mul K)))
      (fun x => by rw [hK x, sub_self])
    refine ⟨c, K, fun x => ?_⟩
    have := hc x
    rw [← hD0]; linarith
  · rintro ⟨c, a, hf⟩
    set P : ℝ[X] := ∑ i ∈ Finset.range k, C (c i) * X ^ i
    refine ⟨fun i x => ((⇑Polynomial.derivative)^[i] P).eval x + a * Real.exp x, ?_, ?_, ?_⟩
    · funext x; simp only [Function.iterate_zero, id, P, p45_eval, hf x]
    · intro i _ x
      exact Bridge.of_hasDerivAt ((p45_seq P i x).add ((Real.hasDerivAt_exp x).const_mul a))
    · intro x
      simp only [P, p45_iter c (le_refl k), p45_iter c (Nat.le_succ k)]

/-- **Problem 45 (b).** For `n ≥ 2`, the functions with `f⁽ⁿ⁾ = f⁽ⁿ⁻²⁾` are exactly
`f(x) = c₀ + c₁x + ⋯ + c_{n−3}x^{n−3} + a eˣ + b e⁻ˣ` (a polynomial of degree `< n − 2` plus
`a eˣ + b e⁻ˣ`). Here `D i` is `f⁽ⁱ⁾`, required to exist for `i ≤ n`. -/
theorem problem45_b (f : ℝ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (∃ D : ℕ → ℝ → ℝ, D 0 = f ∧ (∀ i < n, ∀ x, HasDerivAtPoint (D i) x (D (i + 1) x)) ∧
        ∀ x, D n x = D (n - 2) x) ↔
      ∃ (c : ℕ → ℝ) (a b : ℝ), ∀ x,
        f x = ∑ i ∈ Finset.range (n - 2), c i * x ^ i + a * Real.exp x + b * Real.exp (-x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨D, hD0, hD, hDn⟩
    have hA := problem44_a (f := D k) (f1 := D (k + 1)) (hD k (by omega))
      (fun x => by have := hD (k + 1) (by omega) x; rwa [hDn x] at this)
    set A := (D k 0 + D (k + 1) 0) / 2
    set B := (D k 0 - D (k + 1) 0) / 2
    obtain ⟨c, hc⟩ := p45_poly k
      (fun i x => D i x - (A * Real.exp x + (-1) ^ (k + i) * B * Real.exp (-x)))
      (fun i hi x => Bridge.of_hasDerivAt (by
        have := (Bridge.to_hasDerivAt (hD i (by omega) x)).sub (p45_Q A B (k + i) x)
        exact this))
      (fun x => by
        rw [hA x, ← two_mul, pow_mul]; norm_num)
    refine ⟨c, A, (-1) ^ k * B, fun x => ?_⟩
    have := hc x
    simp only [add_zero] at this
    rw [← hD0]; linarith
  · rintro ⟨c, a, b, hf⟩
    set P : ℝ[X] := ∑ i ∈ Finset.range k, C (c i) * X ^ i
    refine ⟨fun i x => ((⇑Polynomial.derivative)^[i] P).eval x +
      (a * Real.exp x + (-1) ^ i * b * Real.exp (-x)), ?_, ?_, ?_⟩
    · funext x; simp only [Function.iterate_zero, id, P, p45_eval, hf x, pow_zero, one_mul]; ring
    · intro i _ x
      exact Bridge.of_hasDerivAt ((p45_seq P i x).add (p45_Q a b i x))
    · intro x
      simp only [P, p45_iter c (le_refl k), p45_iter c (show k ≤ k + 2 by omega), pow_add]
      norm_num

end Problem45

/-! ## Problem 46: the exponential function from the equation `f' = f` -/

/-- The function printed in the book, `g(x) = f(x₀ + x) f(x − x₀)`, satisfies `g' = 2g`, not
`g' = 0`; so it does not give the intended argument (see `problem46_a`). -/
theorem p46_printed_g {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f x)) (x0 x : ℝ) :
    HasDerivAtPoint (fun x => f (x0 + x) * f (x - x0)) x (2 * (f (x0 + x) * f (x - x0))) :=
  Bridge.of_hasDerivAt (by
    have := ((Bridge.to_hasDerivAt (hf (x0 + x))).comp_const_add x0 x).mul
      ((Bridge.to_hasDerivAt (hf (x - x0))).comp_sub_const x x0)
    exact this.congr_deriv (by ring))

/-- **Problem 46 (a).** If `f' = f` and `f(x₀) ≠ 0`, then `f(x) ≠ 0` for every `x`: the function
`g(x) = f(x₀ + x) f(x₀ − x)` has `g' = 0`, so `g(x) = g(0) = f(x₀)² ≠ 0`.
**Correction to Spivak:** the book prints the hint `g(x) = f(x₀ + x) f(x − x₀)` (checked on p. 357);
that function satisfies `g' = 2g` (`p46_printed_g`), so the intended function is
`g(x) = f(x₀ + x) f(x₀ − x)`. -/
theorem problem46_a {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f x)) {x0 : ℝ}
    (hx0 : f x0 ≠ 0) : ∀ x, f x ≠ 0 := by
  have hg : ∀ x, HasDerivAtPoint (fun x => f (x0 + x) * f (x0 - x)) x 0 := fun x =>
    Bridge.of_hasDerivAt (by
      have := ((Bridge.to_hasDerivAt (hf (x0 + x))).comp_const_add x0 x).mul
        ((Bridge.to_hasDerivAt (hf (x0 - x))).comp_const_sub x0 x)
      exact this.congr_deriv (by ring))
  intro x hx
  have h := Chapter11.const_of_deriv_zero hg (x - x0) 0
  simp only [add_zero, sub_zero] at h
  rw [show x0 + (x - x0) = x by ring, hx, zero_mul] at h
  exact hx0 (mul_self_eq_zero.mp h.symm)

/-- **Problem 46 (b).** If some `f ≠ 0` satisfies `f' = f`, then there is a function `f` with
`f' = f` and `f(0) = 1`. -/
theorem problem46_b (h : ∃ f : ℝ → ℝ, (∀ x, HasDerivAtPoint f x (f x)) ∧ ∃ x0, f x0 ≠ 0) :
    ∃ f : ℝ → ℝ, (∀ x, HasDerivAtPoint f x (f x)) ∧ f 0 = 1 := by
  obtain ⟨f, hf, x0, hx0⟩ := h
  have h0 : f 0 ≠ 0 := problem46_a hf hx0 0
  refine ⟨fun x => f x / f 0, fun x => Bridge.of_hasDerivAt
    ((Bridge.to_hasDerivAt (hf x)).div_const (f 0)), div_self h0⟩

/-- **Problem 46 (c).** If `f' = f` and `f(0) = 1`, then `f(x + y) = f(x) f(y)`
(consider `g(x) = f(x + y)/f(x)`). -/
theorem problem46_c {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f x)) (h0 : f 0 = 1) (x y : ℝ) :
    f (x + y) = f x * f y := by
  have hne := problem46_a hf (x0 := 0) (by rw [h0]; exact one_ne_zero)
  have hg : ∀ t, HasDerivAtPoint (fun t => f (t + y) / f t) t 0 := fun t =>
    Bridge.of_hasDerivAt (by
      have := ((Bridge.to_hasDerivAt (hf (t + y))).comp_add_const t y).div
        (Bridge.to_hasDerivAt (hf t)) (hne t)
      exact this.congr_deriv (by ring))
  have h := Chapter11.const_of_deriv_zero hg x 0
  simp only [zero_add, h0, div_one] at h
  rw [div_eq_iff (hne x)] at h
  rw [h]; ring

/-- **Problem 46 (d).** If `f' = f` and `f(0) = 1`, then `f > 0`, `f` is one-one, and its inverse
satisfies `(f⁻¹)'(x) = 1/x` at every point `x` of its domain (the range of `f`). -/
theorem problem46_d {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f x)) (h0 : f 0 = 1) :
    (∀ x, 0 < f x) ∧ Function.Injective f ∧
      ∀ g : ℝ → ℝ, (∀ y, g (f y) = y) → ∀ x ∈ Set.range f, HasDerivAtPoint g x (1 / x) := by
  have hne := problem46_a hf (x0 := 0) (by rw [h0]; exact one_ne_zero)
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (Bridge.to_hasDerivAt (hf x)).continuousAt
  have hpos : ∀ x, 0 < f x := fun x => by
    by_contra hx
    push_neg at hx
    obtain ⟨z, hz⟩ := intermediate_value_univ x 0 hc ⟨hx, by rw [h0]; exact zero_le_one⟩
    exact hne z hz
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by
    rw [(Bridge.to_hasDerivAt (hf x)).deriv]; exact hpos x
  refine ⟨hpos, hmono.injective, ?_⟩
  rintro g hg _ ⟨y, rfl⟩
  exact Chapter12.theorem5' (f := f) (g := g) (I := univ) ordConnected_univ
    (fun x _ => Bridge.of_continuousAt hc.continuousAt) hmono.injective.injOn
    (fun x _ => hg x) (a := y) (η := 1) one_pos (subset_univ _) (hf y) (hpos y).ne'



/-! ## Problems 40 and 41: `e^{-1/x²}` and `e^{-1/x²} sin(1/x)` are flat at `0`

Both are handled at once through the family
`g_{A,B,C}(x) = (A(1/x) + B(1/x) sin(1/x) + C(1/x) cos(1/x)) e^{-1/x²}` (`x ≠ 0`), `g(0) = 0`,
with `A B C` polynomials: it is closed under differentiation (`p40_step`), and each member
vanishes at `0` and has derivative `0` there. -/

/-- A triple of polynomials `(A, B, C)`. -/
abbrev p40_Tri := Polynomial ℝ × Polynomial ℝ × Polynomial ℝ

/-- `g_{A,B,C}(x) = (A(1/x) + B(1/x) sin(1/x) + C(1/x) cos(1/x)) e^{-(1/x)²}`, `g(0) = 0`. -/
noncomputable def p40_G (T : p40_Tri) (x : ℝ) : ℝ :=
  if x = 0 then 0 else
    (T.1.eval x⁻¹ + T.2.1.eval x⁻¹ * Real.sin x⁻¹ + T.2.2.eval x⁻¹ * Real.cos x⁻¹) *
      Real.exp (-(x⁻¹) ^ 2)

open Polynomial in
/-- The coefficient map: `(g_{A,B,C})' = g_{p40_step (A,B,C)}`. -/
noncomputable def p40_step (T : p40_Tri) : p40_Tri :=
  (2 * X ^ 3 * T.1 - X ^ 2 * derivative T.1,
   2 * X ^ 3 * T.2.1 - X ^ 2 * (derivative T.2.1 - T.2.2),
   2 * X ^ 3 * T.2.2 - X ^ 2 * (derivative T.2.2 + T.2.1))

open Polynomial in
/-- Multiply all three coefficients by `X` (this is the difference quotient at `0`). -/
noncomputable def p40_mulX (T : p40_Tri) : p40_Tri := (X * T.1, X * T.2.1, X * T.2.2)

theorem p40_G_zero (T : p40_Tri) : p40_G T 0 = 0 := by simp [p40_G]

theorem p40_phi (n : ℕ) : Tendsto (fun t : ℝ => t ^ n * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_pow_atTop (two_ne_zero) : Tendsto (fun t : ℝ => t ^ 2) atTop atTop)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [Function.comp]
    have : t ^ n ≤ (t ^ 2) ^ n := pow_le_pow_left₀ (by linarith) (by nlinarith) n
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

theorem p40_mono (n : ℕ) :
    Tendsto (fun h : ℝ => (h⁻¹) ^ n * Real.exp (-(h⁻¹) ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (p40_phi n).comp (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℝ))
  refine this.congr (fun h => ?_)
  simp [Function.comp, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq_abs]

theorem p40_poly (P : Polynomial ℝ) :
    Tendsto (fun h : ℝ => P.eval h⁻¹ * Real.exp (-(h⁻¹) ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial n a => simpa [mul_assoc] using (p40_mono n).const_mul a

theorem p40_G_tendsto (T : p40_Tri) : Tendsto (p40_G T) (𝓝[≠] 0) (𝓝 0) := by
  have hA := (p40_poly T.1).abs
  have hB := (p40_poly T.2.1).abs
  have hC := (p40_poly T.2.2).abs
  have hS := (hA.add hB).add hC
  simp only [abs_zero, add_zero] at hS
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hS
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  simp only [p40_G, if_neg hh, Real.norm_eq_abs]
  set E := Real.exp (-(h⁻¹) ^ 2)
  set a := T.1.eval h⁻¹
  set b := T.2.1.eval h⁻¹
  set c := T.2.2.eval h⁻¹
  have hs := Real.abs_sin_le_one h⁻¹
  have hc := Real.abs_cos_le_one h⁻¹
  calc |(a + b * Real.sin h⁻¹ + c * Real.cos h⁻¹) * E|
      = |a * E + (b * E) * Real.sin h⁻¹ + (c * E) * Real.cos h⁻¹| := by ring_nf
    _ ≤ |a * E| + |b * E| * |Real.sin h⁻¹| + |c * E| * |Real.cos h⁻¹| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_three _ _ _
    _ ≤ |a * E| + |b * E| + |c * E| := by
        gcongr
        · exact mul_le_of_le_one_right (abs_nonneg _) hs
        · exact mul_le_of_le_one_right (abs_nonneg _) hc

theorem p40_deriv_zero (T : p40_Tri) : HasDerivAt (p40_G T) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (p40_G_tendsto (p40_mulX T)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [slope_def_field, p40_G_zero]
  simp only [p40_G, p40_mulX, if_neg hh, sub_zero, Polynomial.eval_mul,
    Polynomial.eval_X]
  field_simp

theorem p40_deriv_ne (T : p40_Tri) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (p40_G T) (p40_G (p40_step T) x) x := by
  have hu : HasDerivAt (fun x : ℝ => x⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have hA := (T.1.hasDerivAt x⁻¹).comp x hu
  have hB := (T.2.1.hasDerivAt x⁻¹).comp x hu
  have hC := (T.2.2.hasDerivAt x⁻¹).comp x hu
  have hs := (Real.hasDerivAt_sin x⁻¹).comp x hu
  have hc := (Real.hasDerivAt_cos x⁻¹).comp x hu
  have he := (Real.hasDerivAt_exp _).comp x ((hu.pow 2).neg)
  have H := ((hA.add (hB.mul hs)).add (hC.mul hc)).mul he
  refine (H.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds hx] with y hy
    simp [p40_G, hy, Function.comp]
  · simp [p40_G, p40_step, hx, Function.comp]
    ring

theorem p40_hasDeriv (T : p40_Tri) (x : ℝ) : HasDerivAt (p40_G T) (p40_G (p40_step T) x) x := by
  by_cases hx : x = 0
  · subst hx; rw [p40_G_zero]; exact p40_deriv_zero T
  · exact p40_deriv_ne T hx

/-- Every `g_{A,B,C}` has derivatives of all orders, all vanishing at `0`. -/
theorem p40_general (T : p40_Tri) : ∃ D : ℕ → ℝ → ℝ, D 0 = p40_G T ∧
    (∀ k x, HasDerivAtPoint (D k) x (D (k + 1) x)) ∧ ∀ k, D k 0 = 0 :=
  ⟨fun k => p40_G (p40_step^[k] T), rfl, fun k x => by
    simp only [Function.iterate_succ_apply']
    exact Bridge.of_hasDerivAt (p40_hasDeriv _ x), fun k => p40_G_zero _⟩

/-- A derivative sequence computes Mathlib's `iteratedDeriv`. -/
theorem p40_iteratedDeriv_eq {f : ℝ → ℝ} {D : ℕ → ℝ → ℝ} (h0 : D 0 = f)
    (hD : ∀ k x, HasDerivAtPoint (D k) x (D (k + 1) x)) (k : ℕ) : iteratedDeriv k f = D k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (Bridge.to_hasDerivAt (hD k x)).deriv

theorem p40_flat_eq : flat = p40_G (1, 0, 0) := by
  funext x
  by_cases hx : x = 0
  · simp [flat, p40_G, hx]
  · simp only [flat, p40_G, if_neg hx, expS_eq]
    simp only [Polynomial.eval_one, Polynomial.eval_zero, zero_mul, add_zero, one_mul]
    congr 1
    field_simp

/-- **Problem 40.** If `f(x) = e^{-1/x²}` for `x ≠ 0` and `f(0) = 0` (this is `flat`), then
`f⁽ᵏ⁾(0) = 0` for all `k`: `f` has derivatives `D k` of all orders everywhere, and each vanishes
at `0`. -/
theorem problem40 : ∃ D : ℕ → ℝ → ℝ, D 0 = flat ∧
    (∀ k x, HasDerivAtPoint (D k) x (D (k + 1) x)) ∧ ∀ k, D k 0 = 0 := by
  rw [p40_flat_eq]; exact p40_general _

/-- **Problem 40** (with Mathlib's iterated derivative): `flat⁽ᵏ⁾(0) = 0` for all `k`. -/
theorem problem40_iteratedDeriv : ∀ k, iteratedDeriv k flat 0 = 0 := by
  obtain ⟨D, h0, hD, hz⟩ := problem40
  intro k; rw [p40_iteratedDeriv_eq h0 hD k, hz]

/-- The function of Problem 41: `e^{-1/x²} sin(1/x)` for `x ≠ 0`, and `0` at `0`. -/
noncomputable def p41_f (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-1 / x ^ 2) * Real.sin (1 / x)

theorem p41_f_eq : p41_f = p40_G (0, 1, 0) := by
  funext x
  by_cases hx : x = 0
  · simp [p41_f, p40_G, hx]
  · simp only [p41_f, p40_G, if_neg hx]
    simp only [Polynomial.eval_one, Polynomial.eval_zero, zero_mul, zero_add, add_zero, one_mul,
      one_div]
    rw [mul_comm]
    congr 2
    field_simp

/-- **Problem 41.** If `f(x) = e^{-1/x²} sin(1/x)` for `x ≠ 0` and `f(0) = 0`, then
`f⁽ᵏ⁾(0) = 0` for all `k`: `f` has derivatives `D k` of all orders everywhere, and each vanishes
at `0`. -/
theorem problem41 : ∃ D : ℕ → ℝ → ℝ, D 0 = p41_f ∧
    (∀ k x, HasDerivAtPoint (D k) x (D (k + 1) x)) ∧ ∀ k, D k 0 = 0 := by
  rw [p41_f_eq]; exact p40_general _

/-- **Problem 41** (with Mathlib's iterated derivative): `p41_f⁽ᵏ⁾(0) = 0` for all `k`. -/
theorem problem41_iteratedDeriv : ∀ k, iteratedDeriv k p41_f 0 = 0 := by
  obtain ⟨D, h0, hD, hz⟩ := problem41
  intro k; rw [p40_iteratedDeriv_eq h0 hD k, hz]



/-! ## Problems 47–48: orders of growth

Spivak's notions: for continuous `f, g` with `f, g → ∞` as `x → ∞`, `f` *grows faster than*
`g` (`f ≻ g`) if `f(x)/g(x) → ∞`, and `f` and `g` *grow at the same rate* (`f ∼ g`) if
`lim f(x)/g(x)` exists and is neither `0` nor `∞`. -/

/-- `f ≻ g`: `lim_{x→∞} f(x)/g(x) = ∞`. -/
def p47_GrowsFaster (f g : ℝ → ℝ) : Prop := ApproachesInfinityAtTop (fun x => f x / g x)

/-- `f ∼ g`: `lim_{x→∞} f(x)/g(x)` exists (finite) and is `≠ 0`. -/
def p47_SameRate (f g : ℝ → ℝ) : Prop := ∃ l, l ≠ 0 ∧ ApproachesAtTop (fun x => f x / g x) l

theorem p47_growsFaster_iff {f g : ℝ → ℝ} :
    p47_GrowsFaster f g ↔ Tendsto (fun x => f x / g x) atTop atTop :=
  approachesInfinityAtTop_iff

theorem p47_sameRate_of {f g : ℝ → ℝ} {l : ℝ} (hl : l ≠ 0)
    (h : Tendsto (fun x => f x / g x) atTop (𝓝 l)) : p47_SameRate f g :=
  ⟨l, hl, approachesAtTop_iff.mpr h⟩

/-- If `log f - log g` is eventually bounded below by a function tending to `∞`, then `f ≻ g`. -/
theorem p47_of_logDiff {f g h : ℝ → ℝ} (hh : Tendsto h atTop atTop)
    (hev : ∀ᶠ x in atTop, 0 < f x ∧ 0 < g x ∧ h x ≤ Real.log (f x) - Real.log (g x)) :
    p47_GrowsFaster f g := by
  rw [p47_growsFaster_iff]
  have h1 : Tendsto (fun x => Real.log (f x) - Real.log (g x)) atTop atTop :=
    tendsto_atTop_mono' atTop (by filter_upwards [hev] with x hx using hx.2.2) hh
  refine (Real.tendsto_exp_atTop.comp h1).congr' ?_
  filter_upwards [hev] with x hx
  simp only [Function.comp, Real.exp_sub, Real.exp_log hx.1, Real.exp_log hx.2.1]

/-- `u - c log u → ∞`. -/
theorem p47_sub_log (c : ℝ) : Tendsto (fun u => u - c * Real.log u) atTop atTop := by
  set a := |c| with ha_def
  have ha : 0 ≤ a := abs_nonneg c
  have h := Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1 / (2 * (a + 1)) by positivity)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num))
  filter_upwards [h, eventually_ge_atTop 0] with u hu hu0
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hu0] at hu
  have h2 : a * |Real.log u| ≤ a * (1 / (2 * (a + 1)) * u) := mul_le_mul_of_nonneg_left hu ha
  have h3 : a * (1 / (2 * (a + 1)) * u) = u / 2 - u / (2 * (a + 1)) := by
    field_simp; ring
  have h4 : 0 ≤ u / (2 * (a + 1)) := by positivity
  have h5 : |c * Real.log u| = a * |Real.log u| := abs_mul _ _
  have h6 := le_abs_self (c * Real.log u)
  show u / 2 ≤ u - c * Real.log u
  linarith

/-- `x · h(x) → ∞` when `h → ∞`. -/
theorem p47_id_mul {h : ℝ → ℝ} (hh : Tendsto h atTop atTop) :
    Tendsto (fun x => x * h x) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ hh

/-- `log (log x) → ∞`. -/
theorem p47_loglog : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-! ### Problem 47(a) -/

/-- The ratio `(x² + 1)(2 + sin x) / (x² + 1) = 2 + sin x` has no limit at `∞`. -/
theorem p47_sin_no_limit (l : ℝ) : ¬ ApproachesAtTop (fun x => 2 + Real.sin x) l := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (|N| + 2)
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hbig : (n:ℝ) ≤ n * (2 * Real.pi) := by nlinarith
  have hN' := le_abs_self N
  have h1 := hN (Real.pi / 2 + n * (2 * Real.pi)) (by nlinarith)
  have h2 := hN (-(Real.pi / 2) + n * (2 * Real.pi)) (by nlinarith)
  simp only [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two] at h1 h2
  rw [abs_lt] at h1 h2
  linarith [h1.1, h2.2]

/-- **Problem 47(a).** It is *not* true that for all continuous `f, g → ∞` one of
`f ≻ g`, `g ≻ f`, `f ∼ g` holds: take `g(x) = x² + 1`, `f(x) = (x² + 1)(2 + sin x)`,
whose ratio `2 + sin x` stays in `[1, 3]` and has no limit. -/
theorem problem47_a :
    ¬ ∀ f g : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) → (∀ x, ContinuousAtPoint g x) →
      ApproachesInfinityAtTop f → ApproachesInfinityAtTop g →
      (p47_GrowsFaster f g ∨ p47_GrowsFaster g f ∨ p47_SameRate f g) := by
  intro H
  set g : ℝ → ℝ := fun x => x ^ 2 + 1 with hg
  set f : ℝ → ℝ := fun x => (x ^ 2 + 1) * (2 + Real.sin x) with hf
  have gpos : ∀ x, 0 < g x := fun x => by simp only [hg]; positivity
  have sinb : ∀ x, -1 ≤ Real.sin x ∧ Real.sin x ≤ 1 := fun x =>
    ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  have hratio : ∀ x, f x / g x = 2 + Real.sin x := fun x => by
    simp only [hf, hg]; field_simp
  have hcf : ∀ x, ContinuousAtPoint f x := fun x =>
    Bridge.of_continuousAt (by simp only [hf]; fun_prop)
  have hcg : ∀ x, ContinuousAtPoint g x := fun x =>
    Bridge.of_continuousAt (by simp only [hg]; fun_prop)
  have hgi : Tendsto g atTop atTop :=
    tendsto_atTop_mono (fun x => by simp only [hg, id]; nlinarith [sq_nonneg (x - 1 / 2)])
      tendsto_id
  have hfi : Tendsto f atTop atTop :=
    tendsto_atTop_mono (fun x => by
      simp only [hf]; nlinarith [(sinb x).1, (sinb x).2, gpos x, sq_nonneg x]) hgi
  rcases H f g hcf hcg (approachesInfinityAtTop_iff.mpr hfi)
      (approachesInfinityAtTop_iff.mpr hgi) with h | h | h
  · obtain ⟨M, hM⟩ := h 3
    have := hM (M + 1) (by linarith)
    simp only [hratio] at this
    linarith [(sinb (M + 1)).2]
  · obtain ⟨M, hM⟩ := h 1
    have := hM (M + 1) (by linarith)
    have hle : g (M + 1) / f (M + 1) ≤ 1 := by
      rw [div_le_one (by simp only [hf]; nlinarith [(sinb (M + 1)).1, gpos (M + 1)])]
      simp only [hf, hg]; nlinarith [(sinb (M + 1)).1, gpos (M + 1), sq_nonneg (M + 1)]
    linarith
  · obtain ⟨l, -, hl⟩ := h
    simp only [hratio] at hl
    exact p47_sin_no_limit l hl

/-! ### Problem 47(b) -/

/-- **Problem 47(b).** If `f ≻ g` then `f + g ∼ f` (indeed `(f + g)/f → 1`). -/
theorem problem47_b {f g : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x)
    (hg : ∀ x, ContinuousAtPoint g x) (hfi : ApproachesInfinityAtTop f)
    (hgi : ApproachesInfinityAtTop g) (h : p47_GrowsFaster f g) :
    p47_SameRate (fun x => f x + g x) f := by
  rw [p47_growsFaster_iff] at h
  rw [approachesInfinityAtTop_iff] at hfi
  have h0 : Tendsto (fun x => g x / f x) atTop (𝓝 0) := by
    have := h.inv_tendsto_atTop
    refine this.congr (fun x => ?_)
    simp only [Pi.inv_apply, inv_div]
  refine p47_sameRate_of one_ne_zero ?_
  have h1 : Tendsto (fun x => 1 + g x / f x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h0
  refine h1.congr' ?_
  filter_upwards [hfi.eventually_gt_atTop 0] with x hx
  field_simp

/-! ### Problem 47(c) -/

/-- **Problem 47(c).** If `log f(x) / log g(x) ≥ c > 1` for all sufficiently large `x`,
then `f ≻ g`. -/
theorem problem47_c {f g : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x)
    (hg : ∀ x, ContinuousAtPoint g x) (hfi : ApproachesInfinityAtTop f)
    (hgi : ApproachesInfinityAtTop g) {c : ℝ} (hc : 1 < c)
    (h : ∃ N, ∀ x, N < x → c ≤ Real.log (f x) / Real.log (g x)) : p47_GrowsFaster f g := by
  rw [approachesInfinityAtTop_iff] at hfi hgi
  obtain ⟨N, hN⟩ := h
  refine p47_of_logDiff ((Real.tendsto_log_atTop.comp hgi).const_mul_atTop (sub_pos.2 hc)) ?_
  filter_upwards [hfi.eventually_gt_atTop 0, hgi.eventually_gt_atTop 1, eventually_gt_atTop N]
    with x hfx hgx hx
  have hlg : 0 < Real.log (g x) := Real.log_pos hgx
  have := hN x hx
  rw [le_div_iff₀ hlg] at this
  refine ⟨hfx, by linarith, ?_⟩
  simp only [Function.comp]
  nlinarith

/-! ### Problem 47(d) -/

/-- **Problem 47(d).** Yes: if `f ≻ g`, `F(x) = ∫₀ˣ f` and `G(x) = ∫₀ˣ g`, then `F ≻ G`
(and `F, G` are again continuous with `F, G → ∞`). -/
theorem problem47_d {f g : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x)
    (hg : ∀ x, ContinuousAtPoint g x) (hfi : ApproachesInfinityAtTop f)
    (hgi : ApproachesInfinityAtTop g) (h : p47_GrowsFaster f g) :
    p47_GrowsFaster (fun x => integral f 0 x) (fun x => integral g 0 x) := by
  have hf' : Continuous f := continuous_iff_continuousAt.2 fun x => Bridge.to_continuousAt (hf x)
  have hg' : Continuous g := continuous_iff_continuousAt.2 fun x => Bridge.to_continuousAt (hg x)
  have eF : (fun x => integral f 0 x) = fun x => ∫ t in (0:ℝ)..x, f t :=
    funext fun x => integral_eq_intervalIntegral_of_continuous hf' 0 x
  have eG : (fun x => integral g 0 x) = fun x => ∫ t in (0:ℝ)..x, g t :=
    funext fun x => integral_eq_intervalIntegral_of_continuous hg' 0 x
  rw [p47_growsFaster_iff]
  simp only [integral_eq_intervalIntegral_of_continuous hf', integral_eq_intervalIntegral_of_continuous hg']
  rw [p47_growsFaster_iff] at h
  rw [approachesInfinityAtTop_iff] at hgi
  rw [tendsto_atTop]
  intro M
  set K := max M 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKM : M ≤ K := le_max_left _ _
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((h.eventually_ge_atTop (2 * K)).and (hgi.eventually_ge_atTop 1))
  set A' := max A 0
  have hfg : ∀ t, A' ≤ t → 2 * K * g t ≤ f t ∧ 1 ≤ g t := fun t ht => by
    obtain ⟨h1, h2⟩ := hA t (le_trans (le_max_left _ _) ht)
    rw [le_div_iff₀ (by linarith)] at h1
    exact ⟨by linarith, h2⟩
  set F := fun x => ∫ t in (0:ℝ)..x, f t
  set G := fun x => ∫ t in (0:ℝ)..x, g t
  set C := F A' - 2 * K * G A'
  have key : ∀ x, A' ≤ x → 2 * K * G x + C ≤ F x ∧ G A' + (x - A') ≤ G x := fun x hx => by
    have eF' : F x = F A' + ∫ t in A'..x, f t :=
      (intervalIntegral.integral_add_adjacent_intervals (hf'.intervalIntegrable _ _)
        (hf'.intervalIntegrable _ _)).symm
    have eG' : G x = G A' + ∫ t in A'..x, g t :=
      (intervalIntegral.integral_add_adjacent_intervals (hg'.intervalIntegrable _ _)
        (hg'.intervalIntegrable _ _)).symm
    have i1 : ∫ t in A'..x, 2 * K * g t ≤ ∫ t in A'..x, f t :=
      intervalIntegral.integral_mono_on hx ((hg'.intervalIntegrable _ _).const_mul _)
        (hf'.intervalIntegrable _ _) (fun t ht => (hfg t ht.1).1)
    have i2 : ∫ t in A'..x, (1:ℝ) ≤ ∫ t in A'..x, g t :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (hg'.intervalIntegrable _ _) (fun t ht => (hfg t ht.1).2)
    rw [intervalIntegral.integral_const_mul] at i1
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at i2
    constructor
    · simp only [C]; rw [eF', eG']; nlinarith
    · rw [eG']; linarith
  filter_upwards [eventually_ge_atTop A', eventually_ge_atTop (A' + |C| / K + 1 - G A')]
    with x hx1 hx2
  obtain ⟨k1, k2⟩ := key x hx1
  have hG : |C| / K + 1 ≤ G x := by linarith
  have hGpos : 0 < G x := by
    have : 0 ≤ |C| / K := by positivity
    linarith
  have hCK : |C| ≤ K * G x := by
    have h3 : |C| / K ≤ G x := by linarith
    have h4 := (div_le_iff₀ (show (0:ℝ) < K by linarith)).1 h3
    linarith [mul_comm (G x) K]
  have := neg_abs_le C
  show M ≤ F x / G x
  rw [le_div_iff₀ hGpos]
  nlinarith

/-! ### Problem 47(e) -/

/-- (e)(i), step 1: `x + e^{-5x} ≻ (log x)⁴`. -/
theorem p47_e_i_1 :
    p47_GrowsFaster (fun x => x + Real.exp (-5 * x)) (fun x => Real.log x ^ 4) := by
  refine p47_of_logDiff ((p47_sub_log 4).comp Real.tendsto_log_atTop) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have he := Real.exp_pos (-5 * x)
  refine ⟨by linarith, by positivity, ?_⟩
  have : Real.log x ≤ Real.log (x + Real.exp (-5 * x)) :=
    Real.log_le_log (by linarith) (by linarith)
  simp only [Function.comp, Real.log_pow]
  push_cast
  linarith

/-- (e)(i), step 1 as printed: `x + e^{-5x} ≻ log 4x` (the book's `log 4x` is `log(4x)`). -/
theorem p47_e_i_1_printed :
    p47_GrowsFaster (fun x => x + Real.exp (-5 * x)) (fun x => Real.log (4 * x)) := by
  refine p47_of_logDiff (h := fun x => (Real.log x - 1 * Real.log (Real.log x)) + -Real.log 2)
    (tendsto_atTop_add_const_right _ _ ((p47_sub_log 1).comp Real.tendsto_log_atTop)) ?_
  filter_upwards [eventually_gt_atTop 4] with x hx
  have hl4 : Real.log 4 < Real.log x := Real.log_lt_log (by norm_num) hx
  have hl4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log x := by linarith
  have he := Real.exp_pos (-5 * x)
  have h4x : Real.log (4 * x) = Real.log 4 + Real.log x :=
    Real.log_mul (by norm_num) (by linarith)
  have hpos : 0 < Real.log (4 * x) := by rw [h4x]; linarith
  refine ⟨by linarith, hpos, ?_⟩
  have h1 : Real.log x ≤ Real.log (x + Real.exp (-5 * x)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (Real.log (4 * x)) ≤ Real.log (2 * Real.log x) :=
    Real.log_le_log hpos (by rw [h4x]; linarith)
  rw [Real.log_mul (by norm_num) hl.ne'] at h2
  linarith

/-- (e)(i), step 2: `x³ ≻ x + e^{-5x}`. -/
theorem p47_e_i_2 :
    p47_GrowsFaster (fun x => x ^ 3) (fun x => x + Real.exp (-5 * x)) := by
  refine p47_of_logDiff (h := fun x => 2 * Real.log x - Real.log 2)
    (tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.const_mul_atTop two_pos)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have he := Real.exp_pos (-5 * x)
  have he1 : Real.exp (-5 * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨by positivity, by linarith, ?_⟩
  have : Real.log (x + Real.exp (-5 * x)) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at this
  rw [Real.log_pow]; push_cast
  linarith

/-- `log(x³)/x³ → 0`. -/
theorem p47_log_cube_div : Tendsto (fun x => Real.log (x ^ 3) / x ^ 3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => Real.log x / x) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have := (h1.mul h2).const_mul 3
  simp only [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.log_pow]; push_cast
  field_simp

/-- `(x³ + log(x³))/x³ → 1`. -/
theorem p47_cube_ratio :
    Tendsto (fun x => (x ^ 3 + Real.log (x ^ 3)) / x ^ 3) atTop (𝓝 1) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).add p47_log_cube_div
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp

/-- (e)(i), step 3: `x³ ∼ x³ + log(x³)`. -/
theorem p47_e_i_3 :
    p47_SameRate (fun x => x ^ 3 + Real.log (x ^ 3)) (fun x => x ^ 3) :=
  p47_sameRate_of one_ne_zero p47_cube_ratio

/-- (e)(i), step 4: `x³ log x ≻ x³ + log(x³)`. -/
theorem p47_e_i_4 :
    p47_GrowsFaster (fun x => x ^ 3 * Real.log x) (fun x => x ^ 3 + Real.log (x ^ 3)) := by
  rw [p47_growsFaster_iff]
  have h1 := p47_cube_ratio.inv₀ one_ne_zero
  rw [inv_one] at h1
  refine (Real.tendsto_log_atTop.atTop_mul_pos one_pos h1).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have : 0 < x ^ 3 + Real.log (x ^ 3) := by
    rw [Real.log_pow]; positivity
  show Real.log x * ((x ^ 3 + Real.log (x ^ 3)) / x ^ 3)⁻¹ =
    x ^ 3 * Real.log x / (x ^ 3 + Real.log (x ^ 3))
  rw [inv_div]; field_simp

/-- (e)(i), step 5: `eˣ ≻ x³ log x`. -/
theorem p47_e_i_5 :
    p47_GrowsFaster (fun x => Real.exp x) (fun x => x ^ 3 * Real.log x) := by
  rw [p47_growsFaster_iff]
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_div_pow_atTop 4)
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hlx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hx0 : 0 < x := by linarith
  apply div_le_div_of_nonneg_left (Real.exp_pos x).le (by positivity)
  calc x ^ 3 * Real.log x ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hlx (by positivity)
    _ = x ^ 4 := by ring

/-- (e)(i), step 6 (also (e)(ii)): `(log x)ˣ ≻ eˣ`. -/
theorem p47_e_i_6 :
    p47_GrowsFaster (fun x => Real.log x ^ x) (fun x => Real.exp x) := by
  refine p47_of_logDiff (p47_id_mul (tendsto_atTop_add_const_right _ (-1) p47_loglog)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  refine ⟨Real.rpow_pos_of_pos hl x, Real.exp_pos x, ?_⟩
  rw [Real.log_rpow hl, Real.log_exp]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- (e)(i), step 7 (also (e)(ii)): `xˣ ≻ (log x)ˣ`. -/
theorem p47_e_i_7 :
    p47_GrowsFaster (fun x => x ^ x) (fun x => Real.log x ^ x) := by
  refine p47_of_logDiff (p47_id_mul ((p47_sub_log 1).comp Real.tendsto_log_atTop)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  refine ⟨Real.rpow_pos_of_pos hx0 x, Real.rpow_pos_of_pos hl x, ?_⟩
  rw [Real.log_rpow hl, Real.log_rpow hx0]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- **Problem 47(e)(i).** The functions `x³, eˣ, x³ + log(x³), log 4x, (log x)ˣ, xˣ,
x + e^{-5x}, x³ log x` (as printed, p. 358; `log 4x` is `log(4x)`) in increasing order of growth:
`log 4x ≺ x + e^{-5x} ≺ x³ ∼ x³ + log(x³) ≺ x³ log x ≺ eˣ ≺ (log x)ˣ ≺ xˣ`.
Each `a ≺ b` is stated as `b ≻ a`. (An earlier OCR-based reading had `(log x)⁴` in place of
`log 4x`; that comparison is `p47_e_i_1`.) -/
theorem problem47_e_i :
    p47_GrowsFaster (fun x => x + Real.exp (-5 * x)) (fun x => Real.log (4 * x)) ∧
    p47_GrowsFaster (fun x => x ^ 3) (fun x => x + Real.exp (-5 * x)) ∧
    p47_SameRate (fun x => x ^ 3 + Real.log (x ^ 3)) (fun x => x ^ 3) ∧
    p47_GrowsFaster (fun x => x ^ 3 * Real.log x) (fun x => x ^ 3 + Real.log (x ^ 3)) ∧
    p47_GrowsFaster (fun x => Real.exp x) (fun x => x ^ 3 * Real.log x) ∧
    p47_GrowsFaster (fun x => Real.log x ^ x) (fun x => Real.exp x) ∧
    p47_GrowsFaster (fun x => x ^ x) (fun x => Real.log x ^ x) :=
  ⟨p47_e_i_1_printed, p47_e_i_2, p47_e_i_3, p47_e_i_4, p47_e_i_5, p47_e_i_6, p47_e_i_7⟩

/-- (e)(ii), step 1: `log(xˣ) ∼ x log x` (they are equal for `x > 0`). -/
theorem p47_e_ii_1 :
    p47_SameRate (fun x => Real.log (x ^ x)) (fun x => x * Real.log x) := by
  refine p47_sameRate_of one_ne_zero (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  rw [Real.log_rpow (by linarith), div_self (by positivity)]

/-- (e)(ii), step 2: `x (log x)² ≻ x log x`. -/
theorem p47_e_ii_2 :
    p47_GrowsFaster (fun x => x * Real.log x ^ 2) (fun x => x * Real.log x) := by
  rw [p47_growsFaster_iff]
  refine Real.tendsto_log_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp

/-- (e)(ii), step 3: `x^{log x} ≻ x (log x)²`. -/
theorem p47_e_ii_3 :
    p47_GrowsFaster (fun x => x ^ Real.log x) (fun x => x * Real.log x ^ 2) := by
  have hT : Tendsto (fun u : ℝ => u * (u - 3)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-3) tendsto_id)
  refine p47_of_logDiff (hT.comp Real.tendsto_log_atTop) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have hll : Real.log (Real.log x) ≤ Real.log x :=
    (Real.log_le_sub_one_of_pos hl).trans (by linarith)
  refine ⟨Real.rpow_pos_of_pos hx0 _, by positivity, ?_⟩
  rw [Real.log_rpow hx0, Real.log_mul hx0.ne' (by positivity), Real.log_pow]
  simp only [Function.comp]; push_cast
  nlinarith

/-- (e)(ii), step 4: `e^{5x} ≻ x^{log x}`. -/
theorem p47_e_ii_4 :
    p47_GrowsFaster (fun x => Real.exp (5 * x)) (fun x => x ^ Real.log x) := by
  have hb := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound one_pos
  refine p47_of_logDiff (tendsto_id.const_mul_atTop (show (0:ℝ) < 4 by norm_num)) ?_
  filter_upwards [eventually_gt_atTop 1, hb] with x hx hb
  have hx0 : 0 < x := by linarith
  simp only [Real.norm_eq_abs, id, abs_of_pos hx0, one_mul] at hb
  refine ⟨Real.exp_pos _, Real.rpow_pos_of_pos hx0 _, ?_⟩
  rw [Real.log_exp, Real.log_rpow hx0]
  have := le_abs_self (Real.log x ^ 2)
  simp only [id]; nlinarith

/-- (e)(ii), step 5: `(log x)ˣ ≻ e^{5x}`. -/
theorem p47_e_ii_5 :
    p47_GrowsFaster (fun x => Real.log x ^ x) (fun x => Real.exp (5 * x)) := by
  refine p47_of_logDiff (p47_id_mul (tendsto_atTop_add_const_right _ (-5) p47_loglog)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  refine ⟨Real.rpow_pos_of_pos hl x, Real.exp_pos _, ?_⟩
  rw [Real.log_rpow hl, Real.log_exp]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- (e)(ii), step 7 (also (e)(iii)): `e^{x²} ≻ xˣ`. -/
theorem p47_e_ii_7 :
    p47_GrowsFaster (fun x => Real.exp (x ^ 2)) (fun x => x ^ x) := by
  refine p47_of_logDiff (p47_id_mul (p47_sub_log 1)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  refine ⟨Real.exp_pos _, Real.rpow_pos_of_pos hx0 x, ?_⟩
  rw [Real.log_rpow hx0, Real.log_exp]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- **Problem 47(e)(ii).** The functions `x log² x = x (log x)², e^{5x}, log(xˣ), e^{x²}, xˣ,
x^{log x}, (log x)ˣ` (as printed, p. 358; we also include `x log x`, which equals `log(xˣ)`),
in increasing order of growth:
`x log x ∼ log(xˣ) ≺ x (log x)² ≺ x^{log x} ≺ e^{5x} ≺ (log x)ˣ ≺ xˣ ≺ e^{x²}`. -/
theorem problem47_e_ii :
    p47_SameRate (fun x => Real.log (x ^ x)) (fun x => x * Real.log x) ∧
    p47_GrowsFaster (fun x => x * Real.log x ^ 2) (fun x => x * Real.log x) ∧
    p47_GrowsFaster (fun x => x ^ Real.log x) (fun x => x * Real.log x ^ 2) ∧
    p47_GrowsFaster (fun x => Real.exp (5 * x)) (fun x => x ^ Real.log x) ∧
    p47_GrowsFaster (fun x => Real.log x ^ x) (fun x => Real.exp (5 * x)) ∧
    p47_GrowsFaster (fun x => x ^ x) (fun x => Real.log x ^ x) ∧
    p47_GrowsFaster (fun x => Real.exp (x ^ 2)) (fun x => x ^ x) :=
  ⟨p47_e_ii_1, p47_e_ii_2, p47_e_ii_3, p47_e_ii_4, p47_e_ii_5, p47_e_i_7, p47_e_ii_7⟩

/-- (e)(iii), step 1: `e^{x/2} ≻ x^e`. -/
theorem p47_e_iii_1 :
    p47_GrowsFaster (fun x => Real.exp (x / 2)) (fun x => x ^ Real.exp 1) := by
  refine p47_of_logDiff ((p47_sub_log (2 * Real.exp 1)).atTop_div_const
    (show (0:ℝ) < 2 by norm_num)) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx0
  refine ⟨Real.exp_pos _, Real.rpow_pos_of_pos hx0 _, ?_⟩
  rw [Real.log_exp, Real.log_rpow hx0]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- (e)(iii), step 2: `2ˣ ≻ e^{x/2}` (as `log 2 > 1/2`). -/
theorem p47_e_iii_2 :
    p47_GrowsFaster (fun x => (2:ℝ) ^ x) (fun x => Real.exp (x / 2)) := by
  have h2 := Real.log_two_gt_d9
  refine p47_of_logDiff (tendsto_id.atTop_mul_const (show 0 < Real.log 2 - 1 / 2 by
    norm_num at h2; linarith)) ?_
  filter_upwards with x
  refine ⟨Real.rpow_pos_of_pos two_pos x, Real.exp_pos _, ?_⟩
  rw [Real.log_exp, Real.log_rpow two_pos]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- (e)(iii), step 3: `eˣ ≻ 2ˣ` (as `log 2 < 1`). -/
theorem p47_e_iii_3 :
    p47_GrowsFaster (fun x => Real.exp x) (fun x => (2:ℝ) ^ x) := by
  have h2 := Real.log_two_lt_d9
  refine p47_of_logDiff (tendsto_id.atTop_mul_const (show 0 < 1 - Real.log 2 by
    norm_num at h2; linarith)) ?_
  filter_upwards with x
  refine ⟨Real.exp_pos _, Real.rpow_pos_of_pos two_pos x, ?_⟩
  rw [Real.log_exp, Real.log_rpow two_pos]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- (e)(iii), step 4: `(log x)^{2x} ≻ eˣ`. -/
theorem p47_e_iii_4 :
    p47_GrowsFaster (fun x => Real.log x ^ (2 * x)) (fun x => Real.exp x) := by
  refine p47_of_logDiff (p47_id_mul (tendsto_atTop_add_const_right _ (-1)
    (p47_loglog.const_mul_atTop two_pos))) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  refine ⟨Real.rpow_pos_of_pos hl _, Real.exp_pos x, ?_⟩
  rw [Real.log_rpow hl, Real.log_exp]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- (e)(iii), step 5: `xˣ ≻ (log x)^{2x}`. -/
theorem p47_e_iii_5 :
    p47_GrowsFaster (fun x => x ^ x) (fun x => Real.log x ^ (2 * x)) := by
  refine p47_of_logDiff (p47_id_mul ((p47_sub_log 2).comp Real.tendsto_log_atTop)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  refine ⟨Real.rpow_pos_of_pos hx0 x, Real.rpow_pos_of_pos hl _, ?_⟩
  rw [Real.log_rpow hl, Real.log_rpow hx0]
  refine le_of_eq ?_; beta_reduce; (try simp only [Function.comp_apply, id_eq]); ring

/-- **Problem 47(e)(iii).** The functions `eˣ, x^e, xˣ, e^{x²}, 2ˣ, e^{x/2}, (log x)^{2x}`
in increasing order of growth:
`x^e ≺ e^{x/2} ≺ 2ˣ ≺ eˣ ≺ (log x)^{2x} ≺ xˣ ≺ e^{x²}`. -/
theorem problem47_e_iii :
    p47_GrowsFaster (fun x => Real.exp (x / 2)) (fun x => x ^ Real.exp 1) ∧
    p47_GrowsFaster (fun x => (2:ℝ) ^ x) (fun x => Real.exp (x / 2)) ∧
    p47_GrowsFaster (fun x => Real.exp x) (fun x => (2:ℝ) ^ x) ∧
    p47_GrowsFaster (fun x => Real.log x ^ (2 * x)) (fun x => Real.exp x) ∧
    p47_GrowsFaster (fun x => x ^ x) (fun x => Real.log x ^ (2 * x)) ∧
    p47_GrowsFaster (fun x => Real.exp (x ^ 2)) (fun x => x ^ x) :=
  ⟨p47_e_iii_1, p47_e_iii_2, p47_e_iii_3, p47_e_iii_4, p47_e_iii_5, p47_e_ii_7⟩

/-! ### Problem 48 -/

/-- The cut-off `φᵢ(x) = max 0 (min 1 (x - i))`: `0` for `x ≤ i`, `1` for `x ≥ i + 1`. -/
def p48_phi (i : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (x - i))

/-- The `i`-th summand `φᵢ(x) |gᵢ(x)|`. -/
def p48_term (g : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := p48_phi i x * |g i x|

/-- The function `f(x) = x (1 + ∑ᶠ i, φᵢ(x) |gᵢ(x)|)`. -/
noncomputable def p48_f (g : ℕ → ℝ → ℝ) (x : ℝ) : ℝ := x * (1 + ∑ᶠ i, p48_term g i x)

theorem p48_phi_eq_zero {i : ℕ} {x : ℝ} (hx : x ≤ i) : p48_phi i x = 0 := by
  unfold p48_phi
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem p48_phi_eq_one {i : ℕ} {x : ℝ} (hx : (i:ℝ) + 1 ≤ x) : p48_phi i x = 1 := by
  unfold p48_phi
  rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one

theorem p48_term_nonneg (g : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : 0 ≤ p48_term g i x :=
  mul_nonneg (le_max_left _ _) (abs_nonneg _)

theorem p48_support {g : ℕ → ℝ → ℝ} {i : ℕ} {x : ℝ} (h : p48_term g i x ≠ 0) : (i:ℝ) < x := by
  by_contra hc
  exact h (by rw [p48_term, p48_phi_eq_zero (not_lt.1 hc), zero_mul])

theorem p48_finite (g : ℕ → ℝ → ℝ) (y : ℝ) :
    {i : ℕ | ((i:ℝ) < y)}.Finite :=
  (Set.finite_Iio ⌈y⌉₊).subset fun i hi => by
    simp only [Set.mem_setOf_eq] at hi
    exact Set.mem_Iio.2 (Nat.cast_lt.1 (lt_of_lt_of_le hi (Nat.le_ceil y)))

theorem p48_locallyFinite (g : ℕ → ℝ → ℝ) :
    LocallyFinite fun i => Function.support (p48_term g i) := by
  intro x
  refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (p48_finite g (x + 1)).subset ?_⟩
  rintro i ⟨y, hy1, hy2⟩
  exact lt_trans (p48_support hy1) hy2

theorem p48_term_le_sum (g : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) :
    p48_term g i x ≤ ∑ᶠ j, p48_term g j x :=
  single_le_finsum i ((p48_finite g x).subset fun j hj => p48_support hj)
    (fun j => p48_term_nonneg g j x)

/-- **Problem 48.** Given continuous functions `g₁, g₂, g₃, …` (here indexed by `ℕ`) with
`gᵢ → ∞`, there is a continuous `f → ∞` that grows faster than each `gᵢ`:
`f(x) = x (1 + ∑ᶠ i, φᵢ(x) |gᵢ(x)|)` with `φᵢ(x) = max 0 (min 1 (x - i))`, a locally finite
sum, satisfying `f(x) ≥ x |gᵢ(x)|` for `x ≥ i + 1`. -/
theorem problem48 (g : ℕ → ℝ → ℝ) (hg : ∀ i x, ContinuousAtPoint (g i) x)
    (hgi : ∀ i, ApproachesInfinityAtTop (g i)) :
    ∃ f : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) ∧ ApproachesInfinityAtTop f ∧
      ∀ i, p47_GrowsFaster f (g i) := by
  have hgc : ∀ i, Continuous (g i) := fun i =>
    continuous_iff_continuousAt.2 fun x => Bridge.to_continuousAt (hg i x)
  have hsum : Continuous fun x => ∑ᶠ i, p48_term g i x := by
    refine continuous_finsum (fun i => ?_) (p48_locallyFinite g)
    unfold p48_term p48_phi
    exact (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))).mul
      (hgc i).abs
  have hS : ∀ x, 0 ≤ ∑ᶠ i, p48_term g i x := fun x =>
    finsum_nonneg fun i => p48_term_nonneg g i x
  refine ⟨p48_f g, fun x => Bridge.of_continuousAt ?_, ?_, fun i => ?_⟩
  · exact (continuous_id.mul (continuous_const.add hsum)).continuousAt
  · rw [approachesInfinityAtTop_iff]
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [id, p48_f]
    nlinarith [hS x]
  · rw [p47_growsFaster_iff]
    have hgi' := approachesInfinityAtTop_iff.1 (hgi i)
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop ((i:ℝ) + 1), hgi'.eventually_gt_atTop 0]
      with x hx hgx
    have hx0 : 0 ≤ x := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h1 := p48_term_le_sum g i x
    rw [p48_term, p48_phi_eq_one hx, one_mul, abs_of_pos hgx] at h1
    simp only [id]
    rw [le_div_iff₀ hgx, p48_f]
    nlinarith


end Chapter18
end Spivak
