/-
# Spivak, *Calculus*, Chapter 17: the area of the ellipse, from the motion

Theorem 3 of Chapter 17 (`Motion.theorem3`) used the fact that the area swept in one period is
the area `πab` of the ellipse as a hypothesis.  Here we prove it.

* `integral_rho_sq_period`: for the orbit `ρ(θ) = Λ/(1 + ε cos θ)` (`0 ≤ ε < 1`, `Λ > 0`),
  `½ ∫_{α}^{α+2π} ρ² = π · (Λ/(1-ε²)) · (Λ/√(1-ε²))` for every `α`; in particular
  (`integral_rho_sq`) `½ ∫₀^{2π} ρ² = πab` with `a = Λ/(1-ε²)`, `b = Λ/√(1-ε²)`.
  The computation uses the everywhere-smooth primitive
  `H(θ) = (G(θ) - ε sin θ/(1 + ε cos θ))/(1-ε²)` of `1/(1 + ε cos θ)²`, where
  `G(θ) = (θ - 2 arctan(β sin θ/(1 + β cos θ)))/√(1-ε²)`, `β = ε/(1 + √(1-ε²))`,
  is a primitive of `1/(1 + ε cos θ)` (no `tan(θ/2)` singularity).
* `Motion.swept_area_period`: for a motion on the ellipse `r(1 + ε cos θ) = Λ` with
  `r²θ' = M` and period `T` (`θ(T) = θ(0) + 2π`), the swept area
  `A(t) = ½∫_{θ(0)}^{θ(t)} ρ²` satisfies `A(T) = MT/2 = πab`.
* `Motion.theorem3_full`: Kepler's third law, `M²/Λ = 4π²a³/T²`, with hypotheses only
  about the motion (the area hypothesis of `Motion.theorem3` is derived).
-/
import SpivakCalculus.Chapter17
import SpivakCalculus.Chapter18Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter17

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

section Area
variable {ε : ℝ}

/-- `β = ε/(1 + √(1-ε²))`. -/
noncomputable def kβ (ε : ℝ) : ℝ := ε / (1 + √(1 - ε ^ 2))

/-- A primitive of `1/(1 + ε cos θ)`. -/
noncomputable def kG (ε θ : ℝ) : ℝ :=
  (θ - 2 * arctan (kβ ε * sin θ / (1 + kβ ε * cos θ))) / √(1 - ε ^ 2)

/-- A primitive of `1/(1 + ε cos θ)²`. -/
noncomputable def kH (ε θ : ℝ) : ℝ :=
  (kG ε θ - ε * sin θ / (1 + ε * cos θ)) / (1 - ε ^ 2)

theorem one_add_mul_cos_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (θ : ℝ) : 0 < 1 + e * cos θ := by
  nlinarith [neg_one_le_cos θ, cos_le_one θ]

theorem kβ_props (h0 : 0 ≤ ε) (h1 : ε < 1) :
    0 ≤ kβ ε ∧ kβ ε < 1 ∧ kβ ε * (1 + √(1 - ε ^ 2)) = ε ∧
      kβ ε ^ 2 * (1 + √(1 - ε ^ 2)) = 1 - √(1 - ε ^ 2) := by
  have hp : 0 < 1 - ε ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hp.le
  have hs0 := Real.sqrt_nonneg (1 - ε ^ 2)
  have hd : 0 < 1 + √(1 - ε ^ 2) := by linarith
  refine ⟨div_nonneg h0 hd.le, (div_lt_one hd).mpr (by linarith), ?_, ?_⟩
  · unfold kβ; field_simp
  · unfold kβ; field_simp; nlinarith

theorem hasDerivAt_kG (h0 : 0 ≤ ε) (h1 : ε < 1) (θ : ℝ) :
    HasDerivAt (kG ε) (1 / (1 + ε * cos θ)) θ := by
  obtain ⟨hb0, hb1, hβ, hβ2⟩ := kβ_props h0 h1
  set β := kβ ε
  set s := √(1 - ε ^ 2)
  have hp : 0 < 1 - ε ^ 2 := by nlinarith
  have hs0 : 0 < s := Real.sqrt_pos.mpr hp
  have hc := one_add_mul_cos_pos hb0 hb1 θ
  have he := one_add_mul_cos_pos h0 h1 θ
  have hq : HasDerivAt (fun θ => β * sin θ / (1 + β * cos θ))
      ((β * cos θ * (1 + β * cos θ) - β * sin θ * (β * -sin θ)) / (1 + β * cos θ) ^ 2) θ :=
    ((hasDerivAt_sin θ).const_mul β).div ((hasDerivAt_cos θ).const_mul β |>.const_add 1) hc.ne'
  have hA := ((hasDerivAt_id' θ).sub (hq.arctan.const_mul 2)).div_const s
  refine hA.congr_deriv ?_
  have hsc := sin_sq_add_cos_sq θ
  have hden : 0 < (1 + β * cos θ) ^ 2 + (β * sin θ) ^ 2 := by positivity
  have key : (1 - β ^ 2) * (1 + ε * cos θ) = s * (1 + 2 * β * cos θ + β ^ 2) := by
    linear_combination (-1 - cos θ * β) * hβ2 - cos θ * (1 - β ^ 2) * hβ
  have hD : 1 + (β * sin θ / (1 + β * cos θ)) ^ 2 = (1 + 2 * β * cos θ + β ^ 2) / (1 + β * cos θ) ^ 2 := by
    field_simp; linear_combination β ^ 2 * hsc
  have hN : (β * cos θ * (1 + β * cos θ) - β * sin θ * (β * -sin θ)) / (1 + β * cos θ) ^ 2 =
      β * (cos θ + β) / (1 + β * cos θ) ^ 2 := by
    congr 1; linear_combination β ^ 2 * hsc
  have hD' : 1 + 2 * β * cos θ + β ^ 2 ≠ 0 := by nlinarith
  have hc' := hc.ne'
  have he' := he.ne'
  have hs' := hs0.ne'
  rw [hD, hN]
  have e1 : 1 / ((1 + 2 * β * cos θ + β ^ 2) / (1 + β * cos θ) ^ 2) * (β * (cos θ + β) / (1 + β * cos θ) ^ 2)
      = β * (cos θ + β) / (1 + 2 * β * cos θ + β ^ 2) := by field_simp
  have e2 : 1 - 2 * (β * (cos θ + β) / (1 + 2 * β * cos θ + β ^ 2)) =
      (1 - β ^ 2) / (1 + 2 * β * cos θ + β ^ 2) := by field_simp; ring
  rw [e1, e2, div_div, div_eq_div_iff (mul_ne_zero hD' hs') he']
  linear_combination key

theorem hasDerivAt_kH (h0 : 0 ≤ ε) (h1 : ε < 1) (θ : ℝ) :
    HasDerivAt (kH ε) (1 / (1 + ε * cos θ) ^ 2) θ := by
  have he := one_add_mul_cos_pos h0 h1 θ
  have hp : 0 < 1 - ε ^ 2 := by nlinarith
  have hq : HasDerivAt (fun θ => ε * sin θ / (1 + ε * cos θ))
      ((ε * cos θ * (1 + ε * cos θ) - ε * sin θ * (ε * -sin θ)) / (1 + ε * cos θ) ^ 2) θ :=
    ((hasDerivAt_sin θ).const_mul ε).div ((hasDerivAt_cos θ).const_mul ε |>.const_add 1) he.ne'
  have hA := ((hasDerivAt_kG h0 h1 θ).sub hq).div_const (1 - ε ^ 2)
  refine hA.congr_deriv ?_
  have hsc := sin_sq_add_cos_sq θ
  have hN : (ε * cos θ * (1 + ε * cos θ) - ε * sin θ * (ε * -sin θ)) / (1 + ε * cos θ) ^ 2 =
      ε * (cos θ + ε) / (1 + ε * cos θ) ^ 2 := by
    congr 1; linear_combination ε ^ 2 * hsc
  have he' := he.ne'
  have hp' := hp.ne'
  rw [hN]
  field_simp
  ring

/-- `∫_α^{α+2π} dθ/(1 + ε cos θ)² = 2π/(1-ε²)^{3/2}` (Mathlib's interval integral). -/
theorem intervalIntegral_inv_sq (h0 : 0 ≤ ε) (h1 : ε < 1) (α : ℝ) :
    ∫ θ in α..α + 2 * π, 1 / (1 + ε * cos θ) ^ 2 = 2 * π / (√(1 - ε ^ 2) * (1 - ε ^ 2)) := by
  have hcont : Continuous fun θ => 1 / (1 + ε * cos θ) ^ 2 :=
    continuous_const.div ((continuous_const.add (continuous_const.mul continuous_cos)).pow 2)
      fun θ => (pow_pos (one_add_mul_cos_pos h0 h1 θ) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_kH h0 h1 θ)
    (hcont.intervalIntegrable _ _)]
  have hp : 0 < 1 - ε ^ 2 := by nlinarith
  have hs0 : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr hp
  simp only [kH, kG, sin_add_two_pi, cos_add_two_pi]
  field_simp
  ring

/-- The orbit `ρ(θ) = Λ/(1 + ε cos θ)` is continuous. -/
theorem cont_rho (h0 : 0 ≤ ε) (h1 : ε < 1) (Λ : ℝ) : Cont fun θ => Λ / (1 + ε * cos θ) :=
  fun θ => Bridge.of_continuousAt ((continuous_const.div
    (continuous_const.add (continuous_const.mul continuous_cos))
    fun θ => (one_add_mul_cos_pos h0 h1 θ).ne').continuousAt)

/-- **The area of the ellipse.** For `ρ(θ) = Λ/(1 + ε cos θ)` with `0 ≤ ε < 1`, `Λ > 0`, the
area swept over any interval of length `2π` is `½∫_α^{α+2π} ρ² = πab`, with
`a = Λ/(1-ε²)`, `b = Λ/√(1-ε²)` (Spivak's integral). -/
theorem integral_rho_sq_period {Λ : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hΛ : 0 < Λ) (α : ℝ) :
    1 / 2 * integral (fun θ => (Λ / (1 + ε * cos θ)) ^ 2) α (α + 2 * π) =
      π * (Λ / (1 - ε ^ 2)) * (Λ / √(1 - ε ^ 2)) := by
  have hcont : Continuous fun θ => (Λ / (1 + ε * cos θ)) ^ 2 :=
    (continuous_const.div (continuous_const.add (continuous_const.mul continuous_cos))
      fun θ => (one_add_mul_cos_pos h0 h1 θ).ne').pow 2
  rw [Chapter18.integral_eq_intervalIntegral_of_continuous hcont]
  have e : (fun θ => (Λ / (1 + ε * cos θ)) ^ 2) = fun θ => Λ ^ 2 * (1 / (1 + ε * cos θ) ^ 2) := by
    funext θ; rw [div_pow]; ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral_inv_sq h0 h1]
  have hp : 0 < 1 - ε ^ 2 := by nlinarith
  have hs0 : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr hp
  field_simp

/-- In particular `½∫₀^{2π} ρ² = πab`. -/
theorem integral_rho_sq {Λ : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hΛ : 0 < Λ) :
    1 / 2 * integral (fun θ => (Λ / (1 + ε * cos θ)) ^ 2) 0 (2 * π) =
      π * (Λ / (1 - ε ^ 2)) * (Λ / √(1 - ε ^ 2)) := by
  simpa using integral_rho_sq_period h0 h1 hΛ 0

end Area

namespace Motion
variable (m : Motion)

/-- **The area swept in one period.** A motion on the ellipse `r(1 + ε cos θ) = Λ`
(`0 ≤ ε < 1`, `Λ > 0`) obeying Kepler's second law `r²θ' = M`, with period `T`
(`θ(T) = θ(0) + 2π`), sweeps out the area `A(T) = ½∫_{θ(0)}^{θ(T)} ρ² = MT/2`, and this
is the area `πab` of the ellipse. -/
theorem swept_area_period {ε Λ T M : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hΛ : 0 < Λ)
    (hK2 : ∀ t, m.r t ^ 2 * m.θ' t = M) (hA : ∀ t, m.r t * (1 + ε * cos (m.θ t)) = Λ)
    (hper : m.θ T = m.θ 0 + 2 * π) :
    1 / 2 * integral (fun φ => (Λ / (1 + ε * cos φ)) ^ 2) (m.θ 0) (m.θ T) = M * T / 2 ∧
      1 / 2 * integral (fun φ => (Λ / (1 + ε * cos φ)) ^ 2) (m.θ 0) (m.θ T) =
        π * (Λ / (1 - ε ^ 2)) * (Λ / √(1 - ε ^ 2)) := by
  set ρ : ℝ → ℝ := fun θ => Λ / (1 + ε * cos θ) with hρdef
  have hρr : ∀ t, ρ (m.θ t) = m.r t := fun t => by
    simp only [ρ]
    rw [div_eq_iff (one_add_mul_cos_pos hε0 hε1 _).ne', hA t]
  have hderiv : ∀ t, HasDerivAtPoint
      (fun t => 1 / 2 * integral (fun φ => ρ φ ^ 2) (m.θ 0) (m.θ t)) t (M / 2) := fun t => by
    have := m.eq5 (cont_rho hε0 hε1 Λ) hρr t
    rw [m.eq4, hK2 t] at this
    convert this using 1; ring
  have hlin := area_linear hderiv (by simp [integral_self]) T
  refine ⟨hlin, ?_⟩
  rw [hper]
  exact integral_rho_sq_period hε0 hε1 hΛ (m.θ 0)

/-- **Theorem 3 (Kepler's third law), with every hypothesis about the motion.** Suppose the
planet moves on the ellipse `r(1 + ε cos θ) = Λ` (`0 ≤ ε < 1`, `Λ > 0`) with the sun at a focus,
obeys Kepler's second law `r²θ' = M`, and has period `T > 0` (`θ(T) = θ(0) + 2π`).  Then the
force is the inverse-square force `c'' = -(G/r²) e(θ)` with `G = M²/Λ`, and
`G = 4π²a³/T²` where `a = Λ/(1-ε²)` is the major semi-axis.  (The area hypothesis
`πab = MT/2` of `theorem3` is derived in `swept_area_period`.) -/
theorem theorem3_full {ε Λ T M : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hΛ : 0 < Λ) (hT : 0 < T)
    (hK2 : ∀ t, m.r t ^ 2 * m.θ' t = M) (hA : ∀ t, m.r t * (1 + ε * cos (m.θ t)) = Λ)
    (hper : m.θ T = m.θ 0 + 2 * π) :
    (∀ t, m.x'' t = -(M ^ 2 / Λ) / m.r t ^ 2 * cos (m.θ t) ∧
      m.y'' t = -(M ^ 2 / Λ) / m.r t ^ 2 * sin (m.θ t)) ∧
    M ^ 2 / Λ = 4 * π ^ 2 * (Λ / (1 - ε ^ 2)) ^ 3 / T ^ 2 := by
  have hr0 : ∀ t, m.r t ≠ 0 := fun t h => by
    have := hA t; rw [h, zero_mul] at this; linarith
  refine ⟨fun t => m.theorem4 hΛ.ne' hr0 hK2 hA t, ?_⟩
  obtain ⟨h1, h2⟩ := m.swept_area_period hε0 hε1 hΛ hK2 hA hper
  exact Motion.theorem3 hε0 hε1 hΛ hT (by rw [← h2, h1])

end Motion

end Chapter17
end Spivak
