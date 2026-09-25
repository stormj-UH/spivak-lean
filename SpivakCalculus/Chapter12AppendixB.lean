/-
# Spivak, *Calculus*, Appendix to Chapter 12: Problems 2–10

Problem 1 is in `Chapter12Appendix`.  Here:

* Problem 2: `c(t) = (t|t|, t²)` hides the corner of `|x|` (`c'(0) = 0`).
* Problem 3: `dy/dx = (dy/dt)/(dx/dt)` and the second-derivative formula.
* Problem 4: the astroid `x^{2/3} + y^{2/3} = 1`, implicitly and parametrically.
* Problem 5: the closest (or furthest) point: `PQ ⊥ c'(t̄)`.
* Problem 6: tangent lines of graphs in polar coordinates (a)–(d).
* Problem 7: the cardioid `r = 1 − sin θ` — both slope computations agree, and the
  tangents at the origin are vertical.
* Problem 8: the cycloid (a)–(d).
* Problem 9: the Cauchy Mean Value Theorem as a statement about tangent lines.
* Problem 10: `ε`–`δ` limits of curves are componentwise limits.

Not formalized: the drawing requests of Problem 6(b) (adding detail to the graphs of
Appendix 3 of Chapter 4), which have no content beyond 6(b) itself.
-/
import SpivakCalculus.Chapter12Appendix
import SpivakCalculus.Chapter09Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter12
namespace Appendix

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Chapter11 Set Real Filter Topology

/-! ## Problem 2: a reparameterization can hide a corner -/

/-- Problem 2: with `f(t) = t|t|` (`t²` for `t ≥ 0`, `−t²` for `t ≤ 0`), the curve
`c(t) = (f(t), t²)` lies along the graph of `h(x) = |x|`, which is not differentiable at
`0`, yet `c'(0) = (0, 0)`. -/
theorem problem2 :
    (∀ t : ℝ, t ^ 2 = abs (t * abs t)) ∧ HasCurveDeriv ⟨fun t => t * abs t, fun t => t ^ 2⟩ 0 (0, 0) ∧
      ¬ DifferentiableAtPoint (fun x => |x|) 0 := by
  refine ⟨fun t => by rw [abs_mul, abs_abs, ← sq, sq_abs], ⟨?_, ?_⟩, abs_not_differentiable⟩
  · show HasDerivAtPoint (fun t => t * |t|) 0 0
    refine Chapter09.problem15_a (fun x => ?_)
    rw [abs_mul, abs_abs, ← sq, sq_abs]
  · simpa using hasDeriv_sq 0

/-! ## Problem 3: the slope `dy/dx = (dy/dt)/(dx/dt)` -/

/-- Problem 3: if `u' ≠ 0` on an open interval `I` and `g = u⁻¹` there, then
(a) `u` is one-one on `I` and the curve lies along the graph of `f = v ∘ u⁻¹`;
(b) at `x = u(t)`, `f'(x) = v'(t)/u'(t)`. -/
theorem problem3 {u v u' v' g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hopen : ∀ t ∈ I, ∃ η > 0, Icc (t - η) (t + η) ⊆ I)
    (hu : ∀ t ∈ I, HasDerivAtPoint u t (u' t)) (hv : ∀ t ∈ I, HasDerivAtPoint v t (v' t))
    (hu0 : ∀ t ∈ I, u' t ≠ 0) (hg : ∀ t ∈ I, g (u t) = t) :
    InjOn u I ∧ (∀ t ∈ I, v t = v (g (u t))) ∧
      (∀ t ∈ I, HasDerivAtPoint g (u t) (1 / u' t)) ∧
      ∀ t ∈ I, HasDerivAtPoint (fun x => v (g x)) (u t) (v' t / u' t) := by
  have hinj : InjOn u I := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨ξ, hξ, e⟩ := mvt_of_deriv_Icc h fun x hx => hu x (hI.out ha hb hx)
      rw [hab, sub_self] at e
      exact hu0 ξ (hI.out ha hb ⟨hξ.1.le, hξ.2.le⟩)
        ((mul_eq_zero.mp e.symm).resolve_right (by linarith))
    · obtain ⟨ξ, hξ, e⟩ := mvt_of_deriv_Icc h fun x hx => hu x (hI.out hb ha hx)
      rw [hab, sub_self] at e
      exact hu0 ξ (hI.out hb ha ⟨hξ.1.le, hξ.2.le⟩)
        ((mul_eq_zero.mp e.symm).resolve_right (by linarith))
  have hgd : ∀ t ∈ I, HasDerivAtPoint g (u t) (1 / u' t) := by
    intro t ht
    obtain ⟨η, hη, hball⟩ := hopen t ht
    exact theorem5' hI (fun x hx => Chapter09.theorem1 ⟨_, hu x hx⟩) hinj hg hη hball (hu t ht)
      (hu0 t ht)
  refine ⟨hinj, fun t ht => by rw [hg t ht], hgd, fun t ht => ?_⟩
  have := Chapter10.theorem9 (hgd t ht) (by rw [hg t ht]; exact hv t ht)
  simp only [Function.comp_def] at this
  convert this using 1
  field_simp

/-- Problem 3(c): with second derivatives, `f'(x) = F(x) := v'(u⁻¹x)/u'(u⁻¹x)` at every
point `x = u(s)` of the curve, and
`f''(u(t)) = F'(u(t)) = (u'(t)v''(t) − v'(t)u''(t))/u'(t)³`. -/
theorem problem3_c {u v u' v' u'' v'' g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hopen : ∀ t ∈ I, ∃ η > 0, Icc (t - η) (t + η) ⊆ I)
    (hu : ∀ t ∈ I, HasDerivAtPoint u t (u' t)) (hv : ∀ t ∈ I, HasDerivAtPoint v t (v' t))
    (hu2 : ∀ t ∈ I, HasDerivAtPoint u' t (u'' t)) (hv2 : ∀ t ∈ I, HasDerivAtPoint v' t (v'' t))
    (hu0 : ∀ t ∈ I, u' t ≠ 0) (hg : ∀ t ∈ I, g (u t) = t) :
    (∀ s ∈ I, HasDerivAtPoint (fun x => v (g x)) (u s) (v' (g (u s)) / u' (g (u s)))) ∧
      ∀ t ∈ I, HasDerivAtPoint (fun x => v' (g x) / u' (g x)) (u t)
        ((u' t * v'' t - v' t * u'' t) / u' t ^ 3) := by
  obtain ⟨-, -, hgd, hfd⟩ := problem3 hI hopen hu hv hu0 hg
  refine ⟨fun s hs => by rw [hg s hs]; exact hfd s hs, fun t ht => ?_⟩
  have hA := Bridge.to_hasDerivAt (hgd t ht)
  have h1 := (Bridge.to_hasDerivAt (hv2 (g (u t)) (by rw [hg t ht]; exact ht))).comp (u t) hA
  have h2 := (Bridge.to_hasDerivAt (hu2 (g (u t)) (by rw [hg t ht]; exact ht))).comp (u t) hA
  have e := hg t ht
  rw [e] at h1 h2
  have hne : u' (g (u t)) ≠ 0 := by rw [e]; exact hu0 t ht
  refine Bridge.of_hasDerivAt ((h1.fun_div h2 hne).congr_deriv ?_)
  simp only [Function.comp_apply, e]
  have := hu0 t ht
  field_simp

/-! ## Problem 5: the closest point -/

theorem dist_sq_deriv {u v u' v' : ℝ → ℝ} {x₀ y₀ t : ℝ} (hu : HasDerivAtPoint u t (u' t))
    (hv : HasDerivAtPoint v t (v' t)) :
    HasDerivAtPoint (fun s => (u s - x₀) ^ 2 + (v s - y₀) ^ 2) t
      (2 * ((u t - x₀) * u' t + (v t - y₀) * v' t)) :=
  Bridge.of_hasDerivAt (((((Bridge.to_hasDerivAt hu).sub_const x₀).fun_pow 2).fun_add
    (((Bridge.to_hasDerivAt hv).sub_const y₀).fun_pow 2)).congr_deriv (by norm_num; ring))

/-- Problem 5: if `Q = c(t̄)` is (locally) the closest point of the curve to
`P = (x₀, y₀)`, then `PQ` is perpendicular to the tangent vector `c'(t̄)`:
`(Q − P) · c'(t̄) = 0`.  The same holds for a furthest point. -/
theorem problem5 {u v u' v' : ℝ → ℝ} {x₀ y₀ t δ : ℝ} (hδ : 0 < δ)
    (hu : HasDerivAtPoint u t (u' t)) (hv : HasDerivAtPoint v t (v' t)) :
    ((∀ s, |s - t| < δ → (u t - x₀) ^ 2 + (v t - y₀) ^ 2 ≤ (u s - x₀) ^ 2 + (v s - y₀) ^ 2) →
      (u t - x₀) * u' t + (v t - y₀) * v' t = 0) ∧
    ((∀ s, |s - t| < δ → (u s - x₀) ^ 2 + (v s - y₀) ^ 2 ≤ (u t - x₀) ^ 2 + (v t - y₀) ^ 2) →
      (u t - x₀) * u' t + (v t - y₀) * v' t = 0) := by
  have hD := dist_sq_deriv (x₀ := x₀) (y₀ := y₀) hu hv
  have hmem : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hin : ∀ s ∈ Ioo (t - δ) (t + δ), |s - t| < δ := fun s hs =>
    abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · intro hmin
    have := theorem1_min hmem (fun s hs => hmin s (hin s hs)) hD
    linarith
  · intro hmax
    have := theorem1_max hmem (fun s hs => hmax s (hin s hs)) hD
    linarith

/-! ## Problem 9: the Cauchy Mean Value Theorem, geometrically -/

/-- Problem 9: for a curve `(u, v)` continuous on `[a, b]` and differentiable on `(a, b)`,
from `P = (u(a), v(a))` to `Q = (u(b), v(b))`, some tangent vector `c'(ξ)` is parallel to
`PQ`: `det(Q − P, c'(ξ)) = 0`.  This is Theorem 11-8 (Cauchy's Mean Value Theorem).
(Spivak's text misprints `P = (u(a), u(b))`, `Q = (v(a), v(b))`.) -/
theorem problem9 {u v u' v' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (huc : ContinuousOnIcc u a b) (hvc : ContinuousOnIcc v a b)
    (hud : ∀ x ∈ Ioo a b, HasDerivAtPoint u x (u' x))
    (hvd : ∀ x ∈ Ioo a b, HasDerivAtPoint v x (v' x)) :
    ∃ ξ ∈ Ioo a b, (u b - u a) * v' ξ - (v b - v a) * u' ξ = 0 := by
  obtain ⟨ξ, hξ, h⟩ := Chapter11.theorem8 hab huc hvc hud hvd
  exact ⟨ξ, hξ, by linarith⟩

/-! ## Problem 10: limits of vector-valued functions -/

/-- The `ε`–`δ` limit of a curve, with the Euclidean norm `‖(x, y)‖ = √(x² + y²)`. -/
def CurveApproaches (c : Curve) (a : ℝ) (l : ℝ × ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < |t - a| → |t - a| < δ →
    √((c.u t - l.1) ^ 2 + (c.v t - l.2) ^ 2) < ε

/-- Problem 10(a), the inequalities: `|u(t) − l₁| ≤ ‖c(t) − l‖` and
`|v(t) − l₂| ≤ ‖c(t) − l‖`. -/
theorem problem10_ineq (x y : ℝ) : |x| ≤ √(x ^ 2 + y ^ 2) ∧ |y| ≤ √(x ^ 2 + y ^ 2) := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)

/-- Problem 10: the `ε`–`δ` limit of a curve is the same as the componentwise limit:
(a) `⇒`, (b) `⇐`. -/
theorem problem10 (c : Curve) (a : ℝ) (l : ℝ × ℝ) :
    CurveApproaches c a l ↔ ApproachesLimit c.u a l.1 ∧ ApproachesLimit c.v a l.2 := by
  constructor
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨δ, hδ, hd⟩ := h ε hε
      exact ⟨δ, hδ, fun t h0 h1 => lt_of_le_of_lt (problem10_ineq _ _).1 (hd t h0 h1)⟩
    · obtain ⟨δ, hδ, hd⟩ := h ε hε
      exact ⟨δ, hδ, fun t h0 h1 => lt_of_le_of_lt (problem10_ineq _ _).2 (hd t h0 h1)⟩
  · rintro ⟨hu, hv⟩ ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hu (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h2⟩ := hv (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t h0 ht => ?_⟩
    have e1 := h1 t h0 (lt_of_lt_of_le ht (min_le_left _ _))
    have e2 := h2 t h0 (lt_of_lt_of_le ht (min_le_right _ _))
    calc √((c.u t - l.1) ^ 2 + (c.v t - l.2) ^ 2) ≤ √((|c.u t - l.1| + |c.v t - l.2|) ^ 2) :=
          Real.sqrt_le_sqrt (by
            nlinarith [sq_abs (c.u t - l.1), sq_abs (c.v t - l.2), abs_nonneg (c.u t - l.1),
              abs_nonneg (c.v t - l.2)])
      _ = |c.u t - l.1| + |c.v t - l.2| := Real.sqrt_sq (by positivity)
      _ < ε := by linarith

/-! ## Problem 4: the astroid `x^{2/3} + y^{2/3} = 1` -/

/-- Problem 4(i), by implicit differentiation: in the first quadrant, a differentiable `f`
with `x^{2/3} + f(x)^{2/3} = 1` near `x` has `f'(x) = −(f(x)/x)^{1/3}`. -/
theorem problem4_i {f : ℝ → ℝ} {x d η : ℝ} (hη : 0 < η) (hx : 0 < x) (hfx : 0 < f x)
    (hd : HasDerivAtPoint f x d)
    (heq : ∀ y, |y - x| < η → y ^ (2 / 3 : ℝ) + f y ^ (2 / 3 : ℝ) = 1) :
    d = -(f x / x) ^ (1 / 3 : ℝ) := by
  have h1 : HasDerivAtPoint (fun y => y ^ (2 / 3 : ℝ) + f y ^ (2 / 3 : ℝ)) x
      (2 / 3 * x ^ (2 / 3 - 1 : ℝ) + d * (2 / 3) * f x ^ (2 / 3 - 1 : ℝ)) :=
    Bridge.of_hasDerivAt ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).fun_add
      ((Bridge.to_hasDerivAt hd).rpow_const (Or.inl hfx.ne')))
  have e := deriv_unique h1 (Chapter12.deriv_zero_of_eq_near hη heq)
  have hx3 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  have hf3 : 0 < f x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hfx _
  rw [show (2 / 3 - 1 : ℝ) = -(1 / 3) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_neg hfx.le] at e
  rw [Real.div_rpow hfx.le hx.le]
  field_simp at e ⊢
  linarith

/-- Problem 4(ii), via the parametric representation `x = cos³t`, `y = sin³t`
(`0 < t < π/2`): the curve lies on the astroid, `u'(t) ≠ 0`, and by Problem 3 the
function `f = v ∘ u⁻¹` has `f'(cos³ t) = v'(t)/u'(t) = −sin t/cos t = −(y/x)^{1/3}`,
agreeing with (i). -/
theorem problem4_ii {g : ℝ → ℝ} (hg : ∀ s ∈ Ioo 0 (π / 2), g (cos s ^ 3) = s) {t : ℝ}
    (ht : t ∈ Ioo 0 (π / 2)) :
    (cos t ^ 3) ^ (2 / 3 : ℝ) + (sin t ^ 3) ^ (2 / 3 : ℝ) = 1 ∧
      HasDerivAtPoint (fun x => sin (g x) ^ 3) (cos t ^ 3)
        (3 * sin t ^ 2 * cos t / (3 * cos t ^ 2 * -sin t)) ∧
      3 * sin t ^ 2 * cos t / (3 * cos t ^ 2 * -sin t) = -(sin t ^ 3 / cos t ^ 3) ^ (1 / 3 : ℝ) := by
  have hpos : ∀ s ∈ Ioo 0 (π / 2), 0 < cos s ∧ 0 < sin s := fun s hs =>
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩,
      Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])⟩
  obtain ⟨hc, hs⟩ := hpos t ht
  have cube : ∀ y : ℝ, 0 ≤ y → ∀ p : ℝ, (y ^ 3) ^ p = y ^ (3 * p) := fun y hy p => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [cube _ hc.le, cube _ hs.le, show (3 * (2 / 3) : ℝ) = (2:ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, cos_sq_add_sin_sq]
  · have hopen : ∀ s ∈ Ioo 0 (π / 2), ∃ η > 0, Icc (s - η) (s + η) ⊆ Ioo 0 (π / 2) :=
      fun s hs => ⟨min s (π / 2 - s) / 2, by
        have := hs.1; have := hs.2; exact div_pos (lt_min (by linarith) (by linarith)) two_pos,
        fun r hr => ⟨by have := hs.1; have := hr.1; have := min_le_left s (π / 2 - s); linarith,
          by have := hs.2; have := hr.2; have := min_le_right s (π / 2 - s); linarith⟩⟩
    have hu : ∀ s ∈ Ioo 0 (π / 2), HasDerivAtPoint (fun s => cos s ^ 3) s
        (3 * cos s ^ 2 * -sin s) := fun s _ =>
      Bridge.of_hasDerivAt (((hasDerivAt_cos s).fun_pow 3).congr_deriv (by norm_num))
    have hv : ∀ s ∈ Ioo 0 (π / 2), HasDerivAtPoint (fun s => sin s ^ 3) s
        (3 * sin s ^ 2 * cos s) := fun s _ =>
      Bridge.of_hasDerivAt (((hasDerivAt_sin s).fun_pow 3).congr_deriv (by norm_num))
    have hu0 : ∀ s ∈ Ioo 0 (π / 2), 3 * cos s ^ 2 * -sin s ≠ 0 := fun s hs' => by
      obtain ⟨a, b⟩ := hpos s hs'
      have : 0 < 3 * cos s ^ 2 * sin s := by positivity
      linarith
    exact (Appendix.problem3 (u := fun s => cos s ^ 3) (v := fun s => sin s ^ 3) ordConnected_Ioo hopen
      hu hv hu0 hg).2.2.2 t ht
  · rw [← div_pow, show (sin t / cos t) ^ 3 = (sin t / cos t) ^ (3:ℕ) from rfl,
      cube _ (div_pos hs hc).le, show (3 * (1 / 3) : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp

/-! ## Problem 6: graphs in polar coordinates -/

/-- The graph of `f` in polar coordinates: `θ ↦ (f(θ) cos θ, f(θ) sin θ)`. -/
noncomputable def polar (f : ℝ → ℝ) : Curve := ⟨fun θ => f θ * cos θ, fun θ => f θ * sin θ⟩

theorem polar_deriv {f : ℝ → ℝ} {θ d : ℝ} (hf : HasDerivAtPoint f θ d) :
    HasCurveDeriv (polar f) θ (d * cos θ - f θ * sin θ, d * sin θ + f θ * cos θ) := by
  refine ⟨?_, ?_⟩
  · show HasDerivAtPoint (fun θ => f θ * cos θ) θ (d * cos θ - f θ * sin θ)
    have := Chapter10.theorem4 hf (Bridge.hasDeriv_cos θ)
    convert this using 1; ring
  · exact Chapter10.theorem4 hf (Bridge.hasDeriv_sin θ)

/-- Problem 6(a): the tangent line at the point with polar coordinates `(f(θ), θ)` has
slope `(f(θ) cos θ + f'(θ) sin θ)/(−f(θ) sin θ + f'(θ) cos θ)`. -/
theorem problem6_a {f : ℝ → ℝ} {θ d : ℝ} (hf : HasDerivAtPoint f θ d)
    (hden : -f θ * sin θ + d * cos θ ≠ 0) :
    HasCurveDeriv (polar f) θ (d * cos θ - f θ * sin θ, d * sin θ + f θ * cos θ) ∧
      ∀ s : ℝ, ((polar f).v θ + s * (d * sin θ + f θ * cos θ)) - (polar f).v θ =
        (f θ * cos θ + d * sin θ) / (-f θ * sin θ + d * cos θ) *
          (((polar f).u θ + s * (d * cos θ - f θ * sin θ)) - (polar f).u θ) := by
  refine ⟨polar_deriv hf, fun s => ?_⟩
  have hden' : -(f θ * sin θ) + d * cos θ ≠ 0 := by rw [← neg_mul]; exact hden
  simp only [polar]
  rw [show d * cos θ - f θ * sin θ = -f θ * sin θ + d * cos θ by ring]
  field_simp
  ring

/-- Problem 6(b): if `f(θ) = 0` and `f` is differentiable at `θ`, the tangent line at the
origin is the line through `0` at angle `θ`: every point `c(θ) + s c'(θ)` of it is a
multiple of `(cos θ, sin θ)`, and (when `f'(θ) ≠ 0`) every such multiple lies on it. -/
theorem problem6_b {f : ℝ → ℝ} {θ d : ℝ} (hf : HasDerivAtPoint f θ d) (h0 : f θ = 0) :
    (polar f).u θ = 0 ∧ (polar f).v θ = 0 ∧
      HasCurveDeriv (polar f) θ (d * cos θ, d * sin θ) ∧
      (∀ s : ℝ, ∃ r : ℝ, ((polar f).u θ + s * (d * cos θ), (polar f).v θ + s * (d * sin θ)) =
        (r * cos θ, r * sin θ)) ∧
      (d ≠ 0 → ∀ r : ℝ, ∃ s : ℝ,
        ((polar f).u θ + s * (d * cos θ), (polar f).v θ + s * (d * sin θ)) = (r * cos θ, r * sin θ)) := by
  have hu : (polar f).u θ = 0 := by simp [polar, h0]
  have hv : (polar f).v θ = 0 := by simp [polar, h0]
  refine ⟨hu, hv, ?_, fun s => ⟨s * d, by rw [hu, hv]; ext <;> simp <;> ring⟩,
    fun hd r => ⟨r / d, by rw [hu, hv]; ext <;> simp <;> field_simp⟩⟩
  have := polar_deriv hf
  rw [h0] at this
  simpa using this

/-- Problem 6(c): at a point of the graph further from the origin than all nearby points
(`|f|` has a local maximum at `θ`), the tangent line is perpendicular to the ray from `O`:
`c(θ) · c'(θ) = 0`.  (Compare Problem 5, with `P = O`.) -/
theorem problem6_c {f : ℝ → ℝ} {θ d δ : ℝ} (hδ : 0 < δ) (hf : HasDerivAtPoint f θ d)
    (hmax : ∀ s, |s - θ| < δ → f s ^ 2 ≤ f θ ^ 2) :
    (polar f).u θ * (d * cos θ - f θ * sin θ) + (polar f).v θ * (d * sin θ + f θ * cos θ) = 0 := by
  have hc := polar_deriv hf
  have := (Appendix.problem5 (u' := fun _ => d * cos θ - f θ * sin θ) (v' := fun _ => d * sin θ + f θ * cos θ)
    (x₀ := 0) (y₀ := 0) hδ hc.1 hc.2).2 (fun s hs => by
      simp only [polar, sub_zero]
      have h1 : (f s * cos s) ^ 2 + (f s * sin s) ^ 2 = f s ^ 2 := by
        rw [← mul_one (f s ^ 2), ← cos_sq_add_sin_sq s]; ring
      have h2 : (f θ * cos θ) ^ 2 + (f θ * sin θ) ^ 2 = f θ ^ 2 := by
        rw [← mul_one (f θ ^ 2), ← cos_sq_add_sin_sq θ]; ring
      rw [h1, h2]; exact hmax s hs)
  simpa using this

/-- Problem 6(d): if the tangent line has slope `tan α` (Problem 6(a)), then
`tan(α − θ) = (tan α − tan θ)/(1 + tan α tan θ) = f(θ)/f'(θ)`. -/
theorem problem6_d {f : ℝ → ℝ} {θ d : ℝ} (hc : cos θ ≠ 0) (hd : d ≠ 0)
    (hden : -f θ * sin θ + d * cos θ ≠ 0) :
    let m := (f θ * cos θ + d * sin θ) / (-f θ * sin θ + d * cos θ)
    (m - tan θ) / (1 + m * tan θ) = f θ / d := by
  intro m
  have hden' : -(f θ * sin θ) + d * cos θ ≠ 0 := by rw [← neg_mul]; exact hden
  have hden'' : -(f θ * sin θ) + cos θ * d ≠ 0 := by rw [mul_comm (cos θ)]; exact hden'
  have hm1 : 1 + m * tan θ = d * (sin θ ^ 2 + cos θ ^ 2) / ((-f θ * sin θ + d * cos θ) * cos θ) := by
    simp only [m, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  have hm2 : m - tan θ = f θ * (sin θ ^ 2 + cos θ ^ 2) / ((-f θ * sin θ + d * cos θ) * cos θ) := by
    simp only [m, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [hm1, hm2, sin_sq_add_cos_sq, mul_one, mul_one]
  field_simp

/-! ## Problem 7: the cardioid `r = 1 − sin θ` -/

/-- Problem 7(a)(i), implicit differentiation of `(x² + y² + y)² = x² + y²`: with
`S = x² + f(x)² + f(x)`, `f'(x)·(2S(2f(x) + 1) − 2f(x)) = 2x − 4Sx`. -/
theorem problem7_a_i {F : ℝ → ℝ} {x d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint F x d)
    (heq : ∀ y, |y - x| < η → (y ^ 2 + F y ^ 2 + F y) ^ 2 = y ^ 2 + F y ^ 2) :
    d * (2 * (x ^ 2 + F x ^ 2 + F x) * (2 * F x + 1) - 2 * F x) =
      2 * x - 4 * (x ^ 2 + F x ^ 2 + F x) * x := by
  have H := Bridge.to_hasDerivAt hd
  have h1 : HasDerivAtPoint (fun y => (y ^ 2 + F y ^ 2 + F y) ^ 2 - (y ^ 2 + F y ^ 2)) x
      (2 * (x ^ 2 + F x ^ 2 + F x) * (2 * x + 2 * F x * d + d) - (2 * x + 2 * F x * d)) :=
    Bridge.of_hasDerivAt (((((hasDerivAt_pow 2 x).fun_add (H.fun_pow 2)).fun_add H).fun_pow 2
      |>.fun_sub ((hasDerivAt_pow 2 x).fun_add (H.fun_pow 2))).congr_deriv (by norm_num))
  have := deriv_unique h1 (Chapter12.deriv_zero_of_eq_near (c := 0) hη fun y hy => by
    rw [heq y hy]; ring)
  linarith

/-- Problem 7(a)(ii): the cardioid `r = 1 − sin θ` (with `f' = −cos`) satisfies
`(x² + y² + y)² = x² + y²`, and the slope `m` of Problem 6(a) satisfies the relation found
by implicit differentiation in (i), so the two methods agree. -/
theorem problem7_a_ii (θ : ℝ)
    (hD : -(1 - sin θ) * sin θ + -cos θ * cos θ ≠ 0) :
    HasDerivAtPoint (fun θ => 1 - sin θ) θ (-cos θ) ∧
      (((1 - sin θ) * cos θ) ^ 2 + ((1 - sin θ) * sin θ) ^ 2 + (1 - sin θ) * sin θ) ^ 2 =
        ((1 - sin θ) * cos θ) ^ 2 + ((1 - sin θ) * sin θ) ^ 2 ∧
      let x := (1 - sin θ) * cos θ
      let y := (1 - sin θ) * sin θ
      let m := ((1 - sin θ) * cos θ + -cos θ * sin θ) / (-(1 - sin θ) * sin θ + -cos θ * cos θ)
      m * (2 * (x ^ 2 + y ^ 2 + y) * (2 * y + 1) - 2 * y) = 2 * x - 4 * (x ^ 2 + y ^ 2 + y) * x := by
  have hsc := sin_sq_add_cos_sq θ
  have hS : ((1 - sin θ) * cos θ) ^ 2 + ((1 - sin θ) * sin θ) ^ 2 + (1 - sin θ) * sin θ
      = 1 - sin θ := by linear_combination (1 - sin θ) ^ 2 * hsc
  refine ⟨?_, ?_, ?_⟩
  · simpa using Chapter10.sub_deriv (hasDeriv_const 1 θ) (Bridge.hasDeriv_sin θ)
  · rw [hS]; linear_combination (-(1 - sin θ) ^ 2) * hsc
  · intro x y m
    have hDf : -(1 - sin θ) * sin θ + -cos θ * cos θ = (2 * sin θ + 1) * (sin θ - 1) := by
      linear_combination (-1) * hsc
    have hmD : m * ((2 * sin θ + 1) * (sin θ - 1)) = cos θ * (1 - 2 * sin θ) := by
      simp only [m]; rw [← hDf, div_mul_cancel₀ _ hD]; ring
    simp only [x, y]
    rw [hS]
    linear_combination (-2 * (1 - sin θ)) * hmD

/-- Problem 7(b): the cardioid passes through the origin at `θ = π/2`, where `c'(π/2) = 0`;
but `dx/dy = u'(θ)/v'(θ) → 0` as `θ → π/2`, so the tangent lines at the origin are
vertical. -/
theorem problem7_b :
    (polar fun θ => 1 - sin θ).u (π / 2) = 0 ∧ (polar fun θ => 1 - sin θ).v (π / 2) = 0 ∧
      ApproachesLimit (fun θ => (-cos θ * cos θ - (1 - sin θ) * sin θ) /
        (-cos θ * sin θ + (1 - sin θ) * cos θ)) (π / 2) 0 := by
  refine ⟨by simp [polar], by simp [polar], ?_⟩
  set R : ℝ → ℝ := fun θ => -((2 * sin θ + 1) * cos θ) / ((1 + sin θ) * (1 - 2 * sin θ)) with hR
  have hRc : ContinuousAtPoint R (π / 2) := Bridge.of_continuousAt (by
    rw [hR]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [sin_pi_div_two]; norm_num)
  have hR0 : R (π / 2) = 0 := by simp [hR]
  have hlim := (Chapter06.continuousAtPoint_iff R (π / 2)).mp hRc
  rw [hR0] at hlim
  have hπ := Real.pi_pos
  refine Chapter05.problem11 (δ₀ := π / 3) (by positivity) (fun θ h0 h1 => ?_) hlim
  -- near `π/2`: `sin θ > 1/2` and `cos θ ≠ 0`
  have hs : 1 / 2 < sin θ := by
    rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs]
    have : cos (π / 3) < cos |θ - π / 2| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h1
    rwa [Real.cos_pi_div_three] at this
  have hc : cos θ ≠ 0 := by
    rw [← Real.sin_pi_div_two_sub]
    have hh : 0 < |π / 2 - θ| := by rw [abs_sub_comm]; exact h0
    have hh' : |π / 2 - θ| < π := by rw [abs_sub_comm]; linarith
    rcases lt_or_gt_of_ne (abs_pos.mp hh) with hn | hp
    · have := Real.sin_pos_of_pos_of_lt_pi (x := -(π / 2 - θ)) (by linarith)
        (by rw [abs_of_neg hn] at hh'; linarith)
      rw [Real.sin_neg] at this; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hp (by rw [abs_of_pos hp] at hh'; exact hh')).ne'
  have hsc := sin_sq_add_cos_sq θ
  have h1s : 1 + sin θ ≠ 0 := by linarith
  have h2s : 1 - 2 * sin θ ≠ 0 := by linarith
  show R θ = _
  simp only [hR]
  rw [div_eq_div_iff (mul_ne_zero h1s h2s) (by
    rw [show -cos θ * sin θ + (1 - sin θ) * cos θ = cos θ * (1 - 2 * sin θ) by ring]
    exact mul_ne_zero hc h2s)]
  linear_combination (-(1 - 2 * sin θ) * sin θ) * hsc

/-! ## Problem 8: the cycloid -/

/-- The cycloid traced by a point on the rim of a wheel of radius `a`. -/
noncomputable def cycloid (a : ℝ) : Curve := ⟨fun t => a * (t - sin t), fun t => a * (1 - cos t)⟩

/-- Problem 8(a): after the wheel has turned through the angle `t`, its center is at
`(at, a)` (it has rolled the distance `at`), and the point `(u(t), v(t))` is on the rim,
at distance `a` from the center, having started at the origin. -/
theorem problem8_a (a t : ℝ) :
    ((cycloid a).u t - a * t) ^ 2 + ((cycloid a).v t - a) ^ 2 = a ^ 2 ∧
      (cycloid a).u 0 = 0 ∧ (cycloid a).v 0 = 0 := by
  refine ⟨?_, by simp [cycloid], by simp [cycloid]⟩
  simp only [cycloid]
  linear_combination a ^ 2 * sin_sq_add_cos_sq t

theorem t_sub_sin_strictMono : StrictMono fun t : ℝ => t - sin t := by
  intro x y hxy
  show x - sin x < y - sin y
  have h := Real.sin_sub_sin y x
  have hne : (y - x) / 2 ≠ 0 := by intro h0; linarith
  have h1 := Real.abs_sin_lt_abs hne
  rw [abs_of_pos (by linarith : (0:ℝ) < (y - x) / 2)] at h1
  have h2 : 2 * sin ((y - x) / 2) * cos ((y + x) / 2) ≤ 2 * |sin ((y - x) / 2)| := by
    have := Real.abs_cos_le_one ((y + x) / 2)
    have h3 : sin ((y - x) / 2) * cos ((y + x) / 2) ≤ |sin ((y - x) / 2)| := by
      calc sin ((y - x) / 2) * cos ((y + x) / 2) ≤ |sin ((y - x) / 2) * cos ((y + x) / 2)| :=
            le_abs_self _
        _ = |sin ((y - x) / 2)| * |cos ((y + x) / 2)| := abs_mul _ _
        _ ≤ |sin ((y - x) / 2)| * 1 := by gcongr
        _ = _ := mul_one _
    linarith
  linarith

/-- Problem 8(b): `u'(t) = a(1 − cos t) ≥ 0` and `u` is increasing (for `a > 0`), so the
cycloid is the graph of `f = v ∘ u⁻¹`; by Problem 3, on `(0, 2π)`,
`f'(u(t)) = v'(t)/u'(t) = sin t/(1 − cos t)`. -/
theorem problem8_b {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : ∀ s ∈ Ioo 0 (2 * π), g ((cycloid a).u s) = s) :
    (∀ t, HasDerivAtPoint (cycloid a).u t (a * (1 - cos t))) ∧ (∀ t, 0 ≤ a * (1 - cos t)) ∧
      StrictMono (cycloid a).u ∧
      ∀ t ∈ Ioo 0 (2 * π), HasDerivAtPoint (fun x => (cycloid a).v (g x)) ((cycloid a).u t)
        (a * sin t / (a * (1 - cos t))) := by
  have hu : ∀ t, HasDerivAtPoint (cycloid a).u t (a * (1 - cos t)) := fun t =>
    Bridge.of_hasDerivAt ((((hasDerivAt_id' t).fun_sub (hasDerivAt_sin t)).const_mul a))
  have hv : ∀ t, HasDerivAtPoint (cycloid a).v t (a * sin t) := fun t =>
    Bridge.of_hasDerivAt ((((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_cos t)).const_mul a
      ).congr_deriv (by ring))
  refine ⟨hu, fun t => mul_nonneg ha.le (by linarith [Real.cos_le_one t]),
    fun x y h => mul_lt_mul_of_pos_left (t_sub_sin_strictMono h) ha, fun t ht => ?_⟩
  have hπ := Real.pi_pos
  have hcos : ∀ s ∈ Ioo 0 (2 * π), cos s < 1 := by
    intro s hs
    rcases le_or_gt s π with h | h
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h hs.1; rwa [Real.cos_zero] at this
    · rw [← Real.cos_two_pi_sub]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith [hs.2] :
        (0:ℝ) < 2 * π - s)
      rwa [Real.cos_zero] at this
  have hopen : ∀ s ∈ Ioo 0 (2 * π), ∃ η > 0, Icc (s - η) (s + η) ⊆ Ioo 0 (2 * π) :=
    fun s hs => ⟨min s (2 * π - s) / 2, by
      have := hs.1; have := hs.2; exact div_pos (lt_min (by linarith) (by linarith)) two_pos,
      fun r hr => ⟨by have := hs.1; have := hr.1; have := min_le_left s (2 * π - s); linarith,
        by have := hs.2; have := hr.2; have := min_le_right s (2 * π - s); linarith⟩⟩
  exact (Appendix.problem3 ordConnected_Ioo hopen (fun s _ => hu s) (fun s _ => hv s)
    (fun s hs => (mul_pos ha (by linarith [hcos s hs])).ne') hg).2.2.2 t ht

/-- Problem 8(c): `u(t) = a arccos((a − v(t))/a) − √((2a − v(t))v(t))` for `0 ≤ t ≤ π`,
and `u(t) = 2πa − a arccos((a − v(t))/a) + √((2a − v(t))v(t))` for `π ≤ t ≤ 2π`.
(Spivak's `±` formula is the first on `[0, π]`; on `[π, 2π]` the `arccos` term must
be taken as `2π − arccos`.) -/
theorem problem8_c {a : ℝ} (ha : 0 < a) :
    (∀ t ∈ Icc 0 π, (cycloid a).u t =
      a * arccos ((a - (cycloid a).v t) / a) - √((2 * a - (cycloid a).v t) * (cycloid a).v t)) ∧
    (∀ t ∈ Icc π (2 * π), (cycloid a).u t = 2 * π * a -
      a * arccos ((a - (cycloid a).v t) / a) + √((2 * a - (cycloid a).v t) * (cycloid a).v t)) := by
  have hq : ∀ t, (a - (cycloid a).v t) / a = cos t := fun t => by
    simp only [cycloid]; field_simp; ring
  have hr : ∀ t, (2 * a - (cycloid a).v t) * (cycloid a).v t = (a * sin t) ^ 2 := fun t => by
    simp only [cycloid]; linear_combination (-a ^ 2) * sin_sq_add_cos_sq t
  constructor
  · intro t ht
    rw [hq, hr, Real.arccos_cos ht.1 ht.2, Real.sqrt_sq (mul_nonneg ha.le
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))]
    simp only [cycloid]; ring
  · intro t ht
    have hs : sin t ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith [ht.1])
        (by linarith [ht.2])
      rw [Real.sin_sub_pi] at this; linarith
    rw [hq, hr, ← Real.cos_two_pi_sub, Real.arccos_cos (by linarith [ht.2]) (by linarith [ht.1]),
      Real.sqrt_sq_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hs)]
    simp only [cycloid]; ring

/-- Problem 8(d): the first half of the first arch is the graph of `g⁻¹`, where
`g(y) = a arccos((a − y)/a) − √((2a − y)y)`: along it `v` increases and `u = g(v)`.
(The text's `(a − y)/y` is a misprint for `(a − y)/a`.) -/
theorem problem8_d {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (cycloid a).v (Icc 0 π) ∧ StrictMonoOn (cycloid a).u (Icc 0 π) ∧
      ∀ t ∈ Icc 0 π, (fun y => a * arccos ((a - y) / a) - √((2 * a - y) * y)) ((cycloid a).v t) =
        (cycloid a).u t := by
  refine ⟨fun x hx y hy hxy => ?_, fun x _ y _ hxy => mul_lt_mul_of_pos_left
    (t_sub_sin_strictMono hxy) ha, fun t ht => ((problem8_c ha).1 t ht).symm⟩
  show a * (1 - cos x) < a * (1 - cos y)
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
  nlinarith

end Appendix
end Chapter12
end Spivak
