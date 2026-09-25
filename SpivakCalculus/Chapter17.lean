/-
# Spivak, *Calculus*, Chapter 17: Planetary Motion

The planet's path is `c(t) = r(t)·(cos θ(t), sin θ(t))`, written in components
`x = r cos θ`, `y = r sin θ`; derivatives are Spivak's `HasDerivAtPoint`, and
`det(v, w) = v₁w₂ - v₂w₁`.  We prove:

* Newton's parallelogram argument (`newton_parallelogram`);
* `det(c, c') = r²θ'` (equation (4)) and the acceleration formula (6);
* the swept area `A(t) = ½∫_{θ(0)}^{θ(t)} ρ²` has `A' = ½ r²θ'` (equation (5));
* **Theorem 1**: Kepler's second law holds iff the force is central, and then
  `r²θ'` is constant;
* **Theorem 2**: a central inverse-square force gives a conic with the sun at a focus;
* **Theorem 3**: Kepler's third law iff the constant in the inverse-square law is the
  same for all planets;
* **Theorem 4**: conversely, an elliptical orbit under a central force forces the
  inverse-square law.
-/
import SpivakCalculus.Chapter15

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter17

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-- `det(v, w) = v₁w₂ - v₂w₁`. -/
def det (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

/-! ## Newton's argument -/

/-- The area of the triangle with vertices `S`, `P`, `Q` is `|det(P - S, Q - S)|/2`. -/
noncomputable def triArea (S P Q : ℝ × ℝ) : ℝ := |det (P - S) (Q - S)| / 2

/-- Newton's parallelogram argument: a planet moving uniformly from `P₁` to `P₂`
would continue to `P₃ = P₂ + (P₂ - P₁)`; an impulse `w` at `P₂` sends it to
`R = P₃ + w`.  Then triangle `SP₂R` has the same area as `SP₂P₃` when `w` points
along `SP₂`, and `SP₂P₃` has the same area as `SP₁P₂`; conversely, if `SP₂R` has the
same (signed) area as `SP₁P₂`, then `w` points along `SP₂`. -/
theorem newton_parallelogram (S P₁ P₂ w : ℝ × ℝ) :
    triArea S P₂ (P₂ + (P₂ - P₁)) = triArea S P₁ P₂ ∧
      (det (P₂ - S) w = 0 → triArea S P₂ (P₂ + (P₂ - P₁) + w) = triArea S P₁ P₂) ∧
      (det (P₂ - S) (P₂ + (P₂ - P₁) + w - S) = det (P₁ - S) (P₂ - S) → det (P₂ - S) w = 0) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · unfold triArea det
    congr 1
    rw [show (P₂ - S).1 * (P₂ + (P₂ - P₁) - S).2 - (P₂ - S).2 * (P₂ + (P₂ - P₁) - S).1 =
      (P₁ - S).1 * (P₂ - S).2 - (P₁ - S).2 * (P₂ - S).1 by simp; ring]
  · unfold triArea det at *
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
    rw [show (P₂.1 - S.1) * (P₂.2 + (P₂.2 - P₁.2) + w.2 - S.2) -
        (P₂.2 - S.2) * (P₂.1 + (P₂.1 - P₁.1) + w.1 - S.1) =
        (P₁.1 - S.1) * (P₂.2 - S.2) - (P₁.2 - S.2) * (P₂.1 - S.1) by linear_combination h]
  · unfold det at *
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h ⊢
    linear_combination h

/-! ## The motion in polar form -/

/-- Hypotheses: `r` and `θ` twice differentiable, with derivative functions. -/
structure Motion where
  r : ℝ → ℝ
  θ : ℝ → ℝ
  r' : ℝ → ℝ
  θ' : ℝ → ℝ
  r'' : ℝ → ℝ
  θ'' : ℝ → ℝ
  hr : ∀ t, HasDerivAtPoint r t (r' t)
  hθ : ∀ t, HasDerivAtPoint θ t (θ' t)
  hr' : ∀ t, HasDerivAtPoint r' t (r'' t)
  hθ' : ∀ t, HasDerivAtPoint θ' t (θ'' t)

namespace Motion
variable (m : Motion)

/-- `c = (x, y) = r·e(θ)`. -/
noncomputable def x (t : ℝ) : ℝ := m.r t * cos (m.θ t)
noncomputable def y (t : ℝ) : ℝ := m.r t * sin (m.θ t)

/-- Equation (3): `c' = r' e(θ) + rθ' e'(θ)`. -/
noncomputable def x' (t : ℝ) : ℝ := m.r' t * cos (m.θ t) - m.r t * m.θ' t * sin (m.θ t)
noncomputable def y' (t : ℝ) : ℝ := m.r' t * sin (m.θ t) + m.r t * m.θ' t * cos (m.θ t)

/-- Equation (6), before using the second law:
`c'' = (r'' - rθ'²) e(θ) + (2r'θ' + rθ'') e'(θ)`. -/
noncomputable def x'' (t : ℝ) : ℝ :=
  (m.r'' t - m.r t * m.θ' t ^ 2) * cos (m.θ t) - (2 * m.r' t * m.θ' t + m.r t * m.θ'' t) * sin (m.θ t)
noncomputable def y'' (t : ℝ) : ℝ :=
  (m.r'' t - m.r t * m.θ' t ^ 2) * sin (m.θ t) + (2 * m.r' t * m.θ' t + m.r t * m.θ'' t) * cos (m.θ t)

theorem hx (t : ℝ) : HasDerivAtPoint m.x t (m.x' t) := by
  have := Chapter10.theorem4 (m.hr t) (Chapter10.cos_comp (m.hθ t))
  convert this using 1
  · rfl
  · simp only [x']; ring

theorem hy (t : ℝ) : HasDerivAtPoint m.y t (m.y' t) := by
  have := Chapter10.theorem4 (m.hr t) (Chapter10.sin_comp (m.hθ t))
  convert this using 1
  · rfl
  · simp only [y']; ring

theorem hx' (t : ℝ) : HasDerivAtPoint m.x' t (m.x'' t) := by
  have h1 := Chapter10.theorem4 (m.hr' t) (Chapter10.cos_comp (m.hθ t))
  have h2 := Chapter10.theorem4 (Chapter10.theorem4 (m.hr t) (m.hθ' t))
    (Chapter10.sin_comp (m.hθ t))
  have := Chapter10.sub_deriv h1 h2
  convert this using 1
  · rfl
  · simp only [x'']; ring

theorem hy' (t : ℝ) : HasDerivAtPoint m.y' t (m.y'' t) := by
  have h1 := Chapter10.theorem4 (m.hr' t) (Chapter10.sin_comp (m.hθ t))
  have h2 := Chapter10.theorem4 (Chapter10.theorem4 (m.hr t) (m.hθ' t))
    (Chapter10.cos_comp (m.hθ t))
  have := Chapter10.theorem3 h1 h2
  convert this using 1
  · rfl
  · simp only [y'']; ring

/-- Equation (2): `det(e(t), e'(t)) = 1`. -/
theorem det_e (t : ℝ) : det (cos t, sin t) (-sin t, cos t) = 1 := by
  simp [det]; nlinarith [sin_sq_add_cos_sq t]

/-- Equation (4): `det(c, c') = r²θ'`. -/
theorem eq4 (t : ℝ) : det (m.x t, m.y t) (m.x' t, m.y' t) = m.r t ^ 2 * m.θ' t := by
  simp only [det, x, y, x', y']
  have := sin_sq_add_cos_sq (m.θ t)
  linear_combination (m.r t ^ 2 * m.θ' t) * this

/-- `det(c, c')' = det(c, c'')`. -/
theorem deriv_det (t : ℝ) :
    HasDerivAtPoint (fun t => det (m.x t, m.y t) (m.x' t, m.y' t)) t
      (det (m.x t, m.y t) (m.x'' t, m.y'' t)) := by
  have := Chapter10.sub_deriv (Chapter10.theorem4 (m.hx t) (m.hy' t))
    (Chapter10.theorem4 (m.hy t) (m.hx' t))
  simp only [det]
  convert this using 1; ring

/-- Equation (5): if the curve is the polar graph of a continuous `ρ` (`ρ(θ(t)) = r(t)`),
the swept area `A(t) = ½∫_{θ(0)}^{θ(t)} ρ²` (Problem 13-24) has `A' = ½ r²θ' = ½ det(c, c')`. -/
theorem eq5 {ρ : ℝ → ℝ} (hρ : Cont ρ) (hρr : ∀ t, ρ (m.θ t) = m.r t) (t : ℝ) :
    HasDerivAtPoint (fun t => 1 / 2 * integral (fun φ => ρ φ ^ 2) (m.θ 0) (m.θ t)) t
      (1 / 2 * det (m.x t, m.y t) (m.x' t, m.y' t)) := by
  have hρ2 : Cont (fun φ => ρ φ ^ 2) := fun φ => by
    simpa [pow_two] using Chapter06.theorem1_mul (hρ φ) (hρ φ)
  have := Chapter10.theorem5 (1 / 2)
    (Chapter10.theorem9 (m.hθ t) (ftc_global hρ2 (m.θ 0) (m.θ t)))
  rw [eq4, ← hρr t]
  exact this

/-- **Theorem 1.** Kepler's second law — the swept area has constant derivative, i.e.
`det(c, c')` is constant — holds iff the force is central (`c''` along `c`), and in that
case `r²θ' = det(c, c')` is constant. -/
theorem theorem1 :
    ((∃ K, ∀ t, det (m.x t, m.y t) (m.x' t, m.y' t) = K) ↔
      ∀ t, det (m.x t, m.y t) (m.x'' t, m.y'' t) = 0) ∧
    ((∀ t, det (m.x t, m.y t) (m.x'' t, m.y'' t) = 0) → ∃ M, ∀ t, m.r t ^ 2 * m.θ' t = M) := by
  have hiff : (∃ K, ∀ t, det (m.x t, m.y t) (m.x' t, m.y' t) = K) ↔
      ∀ t, det (m.x t, m.y t) (m.x'' t, m.y'' t) = 0 := by
    constructor
    · rintro ⟨K, hK⟩ t
      have h := m.deriv_det t
      have e : (fun t => det (m.x t, m.y t) (m.x' t, m.y' t)) = fun _ => K := funext hK
      rw [e] at h
      exact deriv_unique h (hasDeriv_const K t)
    · intro h
      refine ⟨det (m.x 0, m.y 0) (m.x' 0, m.y' 0), fun t => ?_⟩
      exact Chapter11.const_of_deriv_zero (fun t => by rw [← h t]; exact m.deriv_det t) t 0
  refine ⟨hiff, fun h => ?_⟩
  obtain ⟨K, hK⟩ := hiff.mpr h
  exact ⟨K, fun t => by rw [← m.eq4, hK]⟩

/-- `B cos θ - A sin θ = C cos(θ + D)` (Problem 15-8). -/
theorem amplitude_phase (A B : ℝ) : ∃ C D : ℝ, ∀ φ, B * cos φ - A * sin φ = C * cos (φ + D) := by
  by_cases h : (⟨B, A⟩ : ℂ) = 0
  · have hB : B = 0 := by simpa using congrArg Complex.re h
    have hA : A = 0 := by simpa using congrArg Complex.im h
    exact ⟨0, 0, fun φ => by simp [hA, hB]⟩
  · set z : ℂ := ⟨B, A⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr h
    refine ⟨‖z‖, Complex.arg z, fun φ => ?_⟩
    rw [cos_add, Complex.cos_arg h, Complex.sin_arg]
    field_simp
    simp [z]
    ring

/-- **Theorem 2.** Under a central force (`r²θ' = M ≠ 0`) obeying an inverse square law
(`c'' = -(H/r²) e(θ)`), the path is a conic with the sun at a focus:
`r (H/M² + C cos(θ + D)) = 1`, i.e. `r(1 + ε cos(θ + D)) = M²/H` when `H ≠ 0`. -/
theorem theorem2 {M H : ℝ} (hM : M ≠ 0) (hr0 : ∀ t, m.r t ≠ 0)
    (hK2 : ∀ t, m.r t ^ 2 * m.θ' t = M)
    (hx'' : ∀ t, m.x'' t = -(H / m.r t ^ 2) * cos (m.θ t))
    (hy'' : ∀ t, m.y'' t = -(H / m.r t ^ 2) * sin (m.θ t)) :
    ∃ C D : ℝ, ∀ t, m.r t * (H / M ^ 2 + C * cos (m.θ t + D)) = 1 := by
  -- `c' + (H/M)(sin θ, -cos θ)` is constant
  have hθ' : ∀ t, m.θ' t = M / m.r t ^ 2 := fun t => by
    rw [← hK2 t]; field_simp [hr0 t]
  have hA : ∀ t, HasDerivAtPoint (fun t => m.x' t + H / M * sin (m.θ t)) t 0 := fun t => by
    have := Chapter10.theorem3 (m.hx' t) (Chapter10.theorem5 (H / M) (Chapter10.sin_comp (m.hθ t)))
    convert this using 1
    rw [hx'', hθ']; field_simp [hr0 t]; ring
  have hB : ∀ t, HasDerivAtPoint (fun t => m.y' t - H / M * cos (m.θ t)) t 0 := fun t => by
    have := Chapter10.sub_deriv (m.hy' t) (Chapter10.theorem5 (H / M) (Chapter10.cos_comp (m.hθ t)))
    convert this using 1
    rw [hy'', hθ']; field_simp [hr0 t]; ring
  set A := m.x' 0 + H / M * sin (m.θ 0)
  set B := m.y' 0 - H / M * cos (m.θ 0)
  have hAt : ∀ t, m.x' t = A - H / M * sin (m.θ t) := fun t => by
    have := Chapter11.const_of_deriv_zero hA t 0; linarith
  have hBt : ∀ t, m.y' t = B + H / M * cos (m.θ t) := fun t => by
    have := Chapter11.const_of_deriv_zero hB t 0; linarith
  obtain ⟨C, D, hCD⟩ := amplitude_phase (A / M) (B / M)
  refine ⟨C, D, fun t => ?_⟩
  have h4 := m.eq4 t
  rw [hK2 t] at h4
  simp only [det, x, y] at h4
  rw [hAt t, hBt t] at h4
  rw [← hCD]
  have hs := sin_sq_add_cos_sq (m.θ t)
  have key : m.r t * (B * cos (m.θ t) - A * sin (m.θ t)) + m.r t * (H / M) = M := by
    linear_combination h4 - (m.r t * H / M) * hs
  have e : m.r t * (H / M ^ 2 + (B / M * cos (m.θ t) - A / M * sin (m.θ t))) =
      (m.r t * (B * cos (m.θ t) - A * sin (m.θ t)) + m.r t * (H / M)) / M := by
    field_simp; ring
  rw [e, key, div_self hM]

/-- The acceleration under Kepler's second law (equation (6)): the `e'(θ)` component
`2r'θ' + rθ''` vanishes, since it is `(r²θ')'/r`. -/
theorem eq6 {M : ℝ} (hr0 : ∀ t, m.r t ≠ 0) (hK2 : ∀ t, m.r t ^ 2 * m.θ' t = M) (t : ℝ) :
    2 * m.r' t * m.θ' t + m.r t * m.θ'' t = 0 := by
  have h := Chapter10.theorem4 (Chapter10.pow_comp 2 (m.hr t)) (m.hθ' t)
  have e : (fun t => m.r t ^ 2 * m.θ' t) = fun _ => M := funext hK2
  rw [e] at h
  have := deriv_unique h (hasDeriv_const M t)
  push_cast at this
  have hr := hr0 t
  have : m.r t * (2 * m.r' t * m.θ' t + m.r t * m.θ'' t) = 0 := by linear_combination this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hr
  · exact h

/-- **Theorem 4.** If the orbit is the conic `r(1 + ε cos θ) = Λ` with the sun at a focus
and the force is central (`r²θ' = M`), then the force obeys the inverse square law:
`c'' = -(M²/Λ)(1/r²) e(θ)`. -/
theorem theorem4 {M ε Λ : ℝ} (hΛ : Λ ≠ 0) (hr0 : ∀ t, m.r t ≠ 0)
    (hK2 : ∀ t, m.r t ^ 2 * m.θ' t = M) (hA : ∀ t, m.r t * (1 + ε * cos (m.θ t)) = Λ) (t : ℝ) :
    m.x'' t = -(M ^ 2 / Λ) / m.r t ^ 2 * cos (m.θ t) ∧
      m.y'' t = -(M ^ 2 / Λ) / m.r t ^ 2 * sin (m.θ t) := by
  -- differentiate (A): `r' Λ = ε M sin θ`
  have hr' : ∀ t, m.r' t = ε * M * sin (m.θ t) / Λ := fun t => by
    have h := Chapter10.theorem4 (m.hr t)
      (Chapter10.theorem3 (hasDeriv_const 1 t) (Chapter10.theorem5 ε (Chapter10.cos_comp (m.hθ t))))
    have e : (fun t => m.r t * (1 + ε * cos (m.θ t))) = fun _ => Λ := funext hA
    rw [e] at h
    have := deriv_unique h (hasDeriv_const Λ t)
    have hrt := hr0 t
    have hA' := hA t
    have hK := hK2 t
    field_simp
    have : m.r t * (m.r' t * (1 + ε * cos (m.θ t)) + m.r t * (0 + ε * (-sin (m.θ t) * m.θ' t))) = 0 := by
      rw [this]; ring
    linear_combination this - m.r' t * hA' + ε * sin (m.θ t) * hK
  -- differentiate again: `r'' = ε M θ' cos θ / Λ`
  have hr'' : m.r'' t = ε * M * m.θ' t * cos (m.θ t) / Λ := by
    have h := Chapter10.theorem5 (ε * M / Λ) (Chapter10.sin_comp (m.hθ t))
    have e : (fun t => ε * M / Λ * sin (m.θ t)) = m.r' := by
      funext s; rw [hr' s]; ring
    rw [e] at h
    have := deriv_unique (m.hr' t) h
    rw [this]; ring
  have hrt := hr0 t
  have hθ' : m.θ' t = M / m.r t ^ 2 := by rw [← hK2 t]; field_simp
  have h6 := m.eq6 hr0 hK2 t
  have hradial : m.r'' t - m.r t * m.θ' t ^ 2 = -(M ^ 2 / Λ) / m.r t ^ 2 := by
    have hA' := hA t
    have hc : ε * cos (m.θ t) = Λ / m.r t - 1 := by
      field_simp; linear_combination hA'
    rw [hr'', show ε * M * m.θ' t * cos (m.θ t) = M * m.θ' t * (ε * cos (m.θ t)) by ring, hc, hθ']
    field_simp; ring
  constructor
  · simp only [x'']; rw [hradial, h6]; ring
  · simp only [y'']; rw [hradial, h6]; ring

/-- The swept area grows linearly: `A' = M/2` and `A(0) = 0` give `A(t) = Mt/2`. -/
theorem area_linear {A : ℝ → ℝ} {M : ℝ} (hA : ∀ t, HasDerivAtPoint A t (M / 2)) (hA0 : A 0 = 0)
    (t : ℝ) : A t = M * t / 2 := by
  have := Chapter11.corollary2_global hA (fun t => by simpa using hasDeriv_linear (M / 2) 0 t) t
  simp only [mul_zero, add_zero] at this
  linarith

/-- **Theorem 3.** For an elliptical orbit `r(1 + ε cos θ) = Λ` (`0 ≤ ε < 1`) with major
and minor semi-axes `a = Λ/(1-ε²)`, `b = Λ/√(1-ε²)`, period `T`, and area `πab = MT/2`
swept in one period, the inverse-square constant `G = M²/Λ` equals `4π²a³/T²`. Hence
`a³/T²` is the same for all planets iff `G` is. -/
theorem theorem3 {ε Λ T M : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hΛ : 0 < Λ) (hT : 0 < T)
    (harea : π * (Λ / (1 - ε ^ 2)) * (Λ / √(1 - ε ^ 2)) = M * T / 2) :
    M ^ 2 / Λ = 4 * π ^ 2 * (Λ / (1 - ε ^ 2)) ^ 3 / T ^ 2 := by
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  have hs := Real.sq_sqrt h1.le
  have hs0 := Real.sqrt_pos.mpr h1
  have hM : M = 2 * π * (Λ / (1 - ε ^ 2)) * (Λ / √(1 - ε ^ 2)) / T := by
    rw [eq_div_iff hT.ne']; linarith [harea]
  rw [hM]
  field_simp
  rw [show √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 from hs]
  ring

theorem theorem3_family {a₁ T₁ G₁ a₂ T₂ G₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : G₁ = 4 * π ^ 2 * a₁ ^ 3 / T₁ ^ 2) (h₂ : G₂ = 4 * π ^ 2 * a₂ ^ 3 / T₂ ^ 2) :
    a₁ ^ 3 / T₁ ^ 2 = a₂ ^ 3 / T₂ ^ 2 ↔ G₁ = G₂ := by
  have hπ : 0 < 4 * π ^ 2 := by positivity
  rw [h₁, h₂, mul_div_assoc, mul_div_assoc]
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ hπ.ne' h

end Motion

end Chapter17
end Spivak
