/-
# Spivak, *Calculus*, Chapter 15: The Trigonometric Functions

Spivak's construction, carried out with the Chapter 13 integral:

* `piS = 2 ∫₋₁¹ √(1 - x²)` (**Definition** of `π`);
* `A(x) = x√(1-x²)/2 + ∫ₓ¹ √(1-t²)`, the area of the sector, with
  `A'(x) = -1/(2√(1-x²))` on `(-1, 1)`;
* for `0 ≤ x ≤ π`, `cos x` is the unique `y ∈ [-1, 1]` with `A(y) = x/2`, and
  `sin x = √(1 - cos² x)` (`cos0`, `sin0`);
* **Theorem 1**: `cos' = -sin`, `sin' = cos` on `(0, π)`, proved as Spivak does, since
  `cos` is the inverse of `2A`;
* the extension to `ℝ` by `sin x = -sin(2π - x)`, `cos x = cos(2π - x)` on `[π, 2π]`
  and periodicity (`sinS`, `cosS`).

We then show that Spivak's `π`, `sin` and `cos` *are* Mathlib's `Real.pi`,
`Real.sin`, `Real.cos` (`piS_eq`, `sinS_eq`, `cosS_eq`): `x ↦ A(cos x) - x/2` has
derivative `0` on `(0, π)`.  This justifies using `Real.sin` etc. in later chapters.
Theorems 2–5 (derivatives of `tan`, `sec`, …; of `arcsin`, `arccos`, `arctan`; the
characterization by `f'' + f = 0`; the addition formulas) follow Spivak's proofs.
-/
import SpivakCalculus.Chapter14Problems
import SpivakCalculus.Chapter12

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter15

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-! ## `π` and the area function `A` -/

/-- The upper unit semicircle `√(1 - t²)`. -/
noncomputable def s (t : ℝ) : ℝ := √(1 - t ^ 2)

theorem cont_s : Cont s := fun x => Bridge.of_continuousAt
  (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt

theorem s_sq {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : s x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by nlinarith [hx.1, hx.2])

theorem s_pos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < s x :=
  Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])

/-- **Definition.** `π = 2 ∫₋₁¹ √(1 - x²) dx`. -/
noncomputable def piS : ℝ := 2 * integral s (-1) 1

/-- **Definition.** `A(x) = x√(1-x²)/2 + ∫ₓ¹ √(1-t²) dt`. -/
noncomputable def A (x : ℝ) : ℝ := x * s x / 2 + integral s x 1

theorem hasDeriv_A {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAtPoint A x (-1 / (2 * s x)) := by
  have hs : HasDerivAtPoint s x (-x / s x) := Chapter10.problem13_a (abs_lt.mpr ⟨hx.1, hx.2⟩)
  have h1 := Chapter10.theorem5 (1 / 2) (Chapter10.theorem4 (Chapter10.hasDeriv_id x) hs)
  have h2 := Chapter14.problem1_iv cont_s 1 x
  have h := Chapter10.theorem3 h1 h2
  have e : (fun y => 1 / 2 * (y * s y) + integral s y 1) = A := by
    funext y; simp only [A]; ring
  rw [e] at h
  convert h using 1
  have hs0 := s_pos hx
  have hs2 := s_sq ⟨hx.1.le, hx.2.le⟩
  field_simp
  nlinarith [hs2]

theorem cont_A : Cont A := by
  intro x
  have h1 : ContinuousAtPoint (fun y => y * s y / 2) x := Bridge.of_continuousAt
    ((continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).div_const
      2).continuousAt
  have h2 : ContinuousAtPoint (fun y => integral s y 1) x :=
    Chapter09.theorem1 ⟨_, Chapter14.problem1_iv cont_s 1 x⟩
  exact Chapter06.theorem1_add h1 h2

theorem A_one : A 1 = 0 := by simp [A, s, integral_self]

theorem A_neg_one : A (-1) = piS / 2 := by simp [A, s, piS]

theorem integrable_s {a b : ℝ} (hab : a < b) : Integrable s a b := integrable_of_cont cont_s hab

theorem piS_pos : 0 < piS := by
  have := problem31_b (f := s) (a := -1) (b := 1) (x₀ := 0) (by norm_num) (integrable_s (by norm_num))
    (fun x _ => Real.sqrt_nonneg _) ⟨by norm_num, by norm_num⟩ (cont_s 0) (by simp [s])
  unfold piS; linarith

/-- `A` decreases strictly on `[-1, 1]`. -/
theorem A_strictAnti {u v : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) (huv : u < v) :
    A v < A u :=
  Chapter11.corollary3_decreasing (f' := fun x => -1 / (2 * s x)) (fun y _ => cont_A y)
    (fun y hy => hasDeriv_A hy)
    (fun y hy => div_neg_of_neg_of_pos (by norm_num) (by linarith [s_pos hy])) hu hv huv

theorem A_mem {y : ℝ} (hy : y ∈ Icc (-1:ℝ) 1) : A y ∈ Icc 0 (piS / 2) := by
  constructor
  · rcases hy.2.lt_or_eq with h | h
    · have := A_strictAnti hy ⟨by norm_num, le_rfl⟩ h; rw [A_one] at this; linarith
    · rw [h, A_one]
  · rcases hy.1.lt_or_eq with h | h
    · have := A_strictAnti ⟨le_rfl, by norm_num⟩ hy h; rw [A_neg_one] at this; linarith
    · rw [← h, A_neg_one]

theorem A_injOn {u v : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (-1:ℝ) 1) (h : A u = A v) : u = v := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · linarith [A_strictAnti hu hv huv]
  · rfl
  · linarith [A_strictAnti hv hu huv]

/-! ## `cos` and `sin` on `[0, π]` -/

theorem exists_cos {x : ℝ} (hx : x ∈ Icc 0 piS) : ∃ y ∈ Icc (-1:ℝ) 1, A y = x / 2 :=
  between_extremes (by norm_num) (fun y _ => cont_A y)
    ⟨1, ⟨by norm_num, le_rfl⟩, by rw [A_one]; linarith [hx.1]⟩
    ⟨-1, ⟨le_rfl, by norm_num⟩, by rw [A_neg_one]; linarith [hx.2]⟩

open Classical in
/-- **Definition.** For `0 ≤ x ≤ π`, `cos x` is the unique `y ∈ [-1, 1]` with `A(y) = x/2`. -/
noncomputable def cos0 (x : ℝ) : ℝ :=
  if h : x ∈ Icc 0 piS then Classical.choose (exists_cos h) else 0

/-- **Definition.** `sin x = √(1 - (cos x)²)` for `0 ≤ x ≤ π`. -/
noncomputable def sin0 (x : ℝ) : ℝ := s (cos0 x)

theorem cos0_spec {x : ℝ} (hx : x ∈ Icc 0 piS) : cos0 x ∈ Icc (-1:ℝ) 1 ∧ A (cos0 x) = x / 2 := by
  simp only [cos0, dif_pos hx]
  exact Classical.choose_spec (exists_cos hx)

theorem cos0_eq {x y : ℝ} (hx : x ∈ Icc 0 piS) (hy : y ∈ Icc (-1:ℝ) 1) (h : A y = x / 2) :
    cos0 x = y :=
  A_injOn (cos0_spec hx).1 hy ((cos0_spec hx).2.trans h.symm)

theorem cos0_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 piS) : cos0 x ∈ Ioo (-1:ℝ) 1 := by
  obtain ⟨hm, hA⟩ := cos0_spec ⟨hx.1.le, hx.2.le⟩
  refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, lt_of_le_of_ne hm.2 fun h => ?_⟩
  · rw [← h, A_neg_one] at hA; linarith [hx.2]
  · rw [h, A_one] at hA; linarith [hx.1]

/-- **Theorem 1.** For `0 < x < π`, `cos'(x) = -sin x`. -/
theorem theorem1_cos {x : ℝ} (hx : x ∈ Ioo 0 piS) : HasDerivAtPoint cos0 x (-sin0 x) := by
  set a := cos0 x
  have ha := cos0_mem_Ioo hx
  set B := fun y => 2 * A y
  have hgf : ∀ y ∈ Icc (-1:ℝ) 1, cos0 (B y) = y := fun y hy =>
    cos0_eq ⟨by linarith [(A_mem hy).1], by linarith [(A_mem hy).2]⟩ hy (by simp only [B]; ring)
  have hinj : InjOn B (Icc (-1) 1) := fun u hu v hv h => by
    rw [← hgf u hu, ← hgf v hv, h]
  set η := min (a + 1) (1 - a) / 2
  have hη : 0 < η := half_pos (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
  have hball : Icc (a - η) (a + η) ⊆ Icc (-1) 1 := fun y hy => by
    have h1 : η ≤ (a + 1) / 2 := by simp only [η]; gcongr; exact min_le_left _ _
    have h2 : η ≤ (1 - a) / 2 := by simp only [η]; gcongr; exact min_le_right _ _
    exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
  have hd : HasDerivAtPoint B a (2 * (-1 / (2 * s a))) := Chapter10.theorem5 2 (hasDeriv_A ha)
  have hs := s_pos ha
  have hd0 : 2 * (-1 / (2 * s a)) ≠ 0 := by
    have : 2 * (-1 / (2 * s a)) = -1 / s a := by field_simp
    rw [this]; exact div_ne_zero (by norm_num) hs.ne'
  have h := Chapter12.theorem5' ordConnected_Icc (fun y _ => Chapter06.theorem1_mul
    (Bridge.of_continuousAt continuousAt_const) (cont_A y)) hinj hgf hη hball hd hd0
  have hBa : 2 * A a = x := by rw [(cos0_spec ⟨hx.1.le, hx.2.le⟩).2]; ring
  rw [hBa] at h
  convert h using 1
  simp only [sin0]; field_simp; rfl

/-- **Theorem 1.** For `0 < x < π`, `sin'(x) = cos x`. -/
theorem theorem1_sin {x : ℝ} (hx : x ∈ Ioo 0 piS) : HasDerivAtPoint sin0 x (cos0 x) := by
  have ha := cos0_mem_Ioo hx
  have h := Chapter10.theorem9 (theorem1_cos hx)
    (Chapter10.problem13_a (x := cos0 x) (abs_lt.mpr ⟨ha.1, ha.2⟩))
  have hs := s_pos ha
  show HasDerivAtPoint (s ∘ cos0) x (cos0 x)
  convert h using 1
  · rfl
  · have e : sin0 x = √(1 - cos0 x ^ 2) := rfl
    simp only [s] at hs
    rw [e]; field_simp

/-! ## Spivak's `π`, `cos`, `sin` are Mathlib's -/

theorem s_cos {x : ℝ} (hx : x ∈ Icc 0 π) : s (Real.cos x) = Real.sin x := by
  simp only [s]
  rw [← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]

/-- `A(cos x) = x/2` for Mathlib's `cos`, on `[0, π]`. -/
theorem A_cos {x : ℝ} (hx : x ∈ Icc 0 π) : A (Real.cos x) = x / 2 := by
  set Φ := fun t => A (Real.cos t) - t / 2
  have hΦ : ∀ t ∈ Ioo 0 π, HasDerivAtPoint Φ t 0 := fun t ht => by
    have hc : Real.cos t ∈ Ioo (-1:ℝ) 1 := by
      constructor
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
        rw [Real.cos_pi] at this; exact this
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
        rw [Real.cos_zero] at this; exact this
    have h1 := Chapter10.theorem9 (Bridge.hasDeriv_cos t) (hasDeriv_A hc)
    have h2 := Chapter10.sub_deriv h1 (hasDeriv_linear (1 / 2) 0 t)
    have e : (fun t => (A ∘ Real.cos) t - (1 / 2 * t + 0)) = Φ := by
      funext y; simp only [Φ, Function.comp]; ring
    rw [e, s_cos ⟨ht.1.le, ht.2.le⟩] at h2
    convert h2 using 1
    have := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    field_simp; ring
  have hcont : Chapter07.ContinuousOnIcc Φ 0 x := fun t _ => Chapter06.theorem1_add
    (Chapter06.theorem2 (Bridge.of_continuousAt Real.continuous_cos.continuousAt) (cont_A _))
    (Bridge.of_continuousAt ((continuous_id.div_const 2).neg.continuousAt))
  have := Chapter11.corollary1 hx.1 hcont (fun t ht => hΦ t ⟨ht.1, ht.2.trans_le hx.2⟩)
    (fun _ _ => rfl)
  simp only [Φ, Real.cos_zero, A_one] at this
  linarith

/-- Spivak's `π` is `Real.pi`. -/
theorem piS_eq : piS = π := by
  have := A_cos ⟨Real.pi_pos.le, le_rfl⟩
  rw [Real.cos_pi, A_neg_one] at this
  linarith

theorem cos0_eq_cos {x : ℝ} (hx : x ∈ Icc 0 π) : cos0 x = Real.cos x :=
  cos0_eq (by rw [piS_eq]; exact hx) ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩ (A_cos hx)

theorem sin0_eq_sin {x : ℝ} (hx : x ∈ Icc 0 π) : sin0 x = Real.sin x := by
  rw [sin0, cos0_eq_cos hx, s_cos hx]

/-- `∫₋₁¹ √(1 - x²) dx = π/2`: the area of the unit semicircle. -/
theorem integral_semicircle : integral s (-1) 1 = π / 2 := by
  have := piS_eq; unfold piS at this; linarith

/-! ## Extension to all of `ℝ` -/

/-- On `[0, 2π]`: `sin x = -sin(2π - x)` and `cos x = cos(2π - x)` for `x ≥ π`. -/
noncomputable def sin1 (x : ℝ) : ℝ := if x ≤ piS then sin0 x else -sin0 (2 * piS - x)
noncomputable def cos1 (x : ℝ) : ℝ := if x ≤ piS then cos0 x else cos0 (2 * piS - x)

/-- The reduction `x = 2πk + x'` with `x' ∈ [0, 2π)`. -/
noncomputable def red (x : ℝ) : ℝ := x - 2 * piS * ⌊x / (2 * piS)⌋

/-- Spivak's `sin` and `cos` on all of `ℝ`. -/
noncomputable def sinS (x : ℝ) : ℝ := sin1 (red x)
noncomputable def cosS (x : ℝ) : ℝ := cos1 (red x)

theorem red_mem (x : ℝ) : red x ∈ Ico 0 (2 * π) := by
  have h2 : 0 < 2 * π := by linarith [Real.pi_pos]
  simp only [red, piS_eq]
  have h1 := Int.floor_le (x / (2 * π))
  have h3 := Int.lt_floor_add_one (x / (2 * π))
  have e1 := (le_div_iff₀ h2).mp h1
  have e3 := (div_lt_iff₀ h2).mp h3
  constructor <;> nlinarith

theorem sin1_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * π)) : sin1 y = Real.sin y := by
  simp only [sin1, piS_eq]
  split_ifs with h
  · exact sin0_eq_sin ⟨hy.1, h⟩
  · rw [sin0_eq_sin ⟨by linarith [hy.2], by linarith⟩, Real.sin_two_pi_sub]; ring

theorem cos1_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * π)) : cos1 y = Real.cos y := by
  simp only [cos1, piS_eq]
  split_ifs with h
  · exact cos0_eq_cos ⟨hy.1, h⟩
  · rw [cos0_eq_cos ⟨by linarith [hy.2], by linarith⟩, Real.cos_two_pi_sub]

/-- Spivak's `sin` is `Real.sin`. -/
theorem sinS_eq : sinS = Real.sin := by
  funext x
  have hm := red_mem x
  rw [sinS, sin1_eq ⟨hm.1, hm.2.le⟩, red, piS_eq,
    show x - 2 * π * ⌊x / (2 * π)⌋ = x - (⌊x / (2 * π)⌋ : ℤ) * (2 * π) by ring,
    Real.sin_sub_int_mul_two_pi]

/-- Spivak's `cos` is `Real.cos`. -/
theorem cosS_eq : cosS = Real.cos := by
  funext x
  have hm := red_mem x
  rw [cosS, cos1_eq ⟨hm.1, hm.2.le⟩, red, piS_eq,
    show x - 2 * π * ⌊x / (2 * π)⌋ = x - (⌊x / (2 * π)⌋ : ℤ) * (2 * π) by ring,
    Real.cos_sub_int_mul_two_pi]

theorem sin_sq_add_cos_sq (x : ℝ) : sinS x ^ 2 + cosS x ^ 2 = 1 := by
  rw [sinS_eq, cosS_eq, Real.sin_sq_add_cos_sq]

theorem hasDeriv_sinS (x : ℝ) : HasDerivAtPoint sinS x (cosS x) := by
  rw [sinS_eq, cosS_eq]; exact Bridge.hasDeriv_sin x

theorem hasDeriv_cosS (x : ℝ) : HasDerivAtPoint cosS x (-sinS x) := by
  rw [sinS_eq, cosS_eq]; exact Bridge.hasDeriv_cos x

theorem sinS_zero : sinS 0 = 0 := by rw [sinS_eq, Real.sin_zero]
theorem cosS_zero : cosS 0 = 1 := by rw [cosS_eq, Real.cos_zero]

/-- The degree-sine `sin° x = sin(πx/180)`, and its derivative `(π/180) cos(πx/180)`. -/
noncomputable def sinDeg (x : ℝ) : ℝ := sinS (π * x / 180)

theorem hasDeriv_sinDeg (x : ℝ) : HasDerivAtPoint sinDeg x (π / 180 * cosS (π * x / 180)) := by
  have hl : HasDerivAtPoint (fun x => π * x / 180) x (π / 180) := by
    have := hasDeriv_linear (π / 180) 0 x
    convert this using 1; funext y; ring
  have := Chapter10.theorem9 hl (hasDeriv_sinS (π * x / 180))
  rw [mul_comm] at this
  exact this

/-! ## Theorem 2: `sec`, `tan`, `csc`, `cot` -/

noncomputable def secS (x : ℝ) : ℝ := 1 / cosS x
noncomputable def tanS (x : ℝ) : ℝ := sinS x / cosS x
noncomputable def cscS (x : ℝ) : ℝ := 1 / sinS x
noncomputable def cotS (x : ℝ) : ℝ := cosS x / sinS x

/-- `cos x ≠ 0` exactly when `x ≠ kπ + π/2`. -/
theorem cosS_ne_zero {x : ℝ} (hx : ∀ k : ℤ, x ≠ k * π + π / 2) : cosS x ≠ 0 := by
  rw [cosS_eq]
  intro h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  exact hx k (by rw [hk]; ring)

/-- `sin x ≠ 0` exactly when `x ≠ kπ`. -/
theorem sinS_ne_zero {x : ℝ} (hx : ∀ k : ℤ, x ≠ k * π) : sinS x ≠ 0 := by
  rw [sinS_eq]
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  exact hx k hk.symm

/-- **Theorem 2.** -/
theorem theorem2 {x : ℝ} :
    ((∀ k : ℤ, x ≠ k * π + π / 2) →
      HasDerivAtPoint secS x (secS x * tanS x) ∧ HasDerivAtPoint tanS x (secS x ^ 2)) ∧
    ((∀ k : ℤ, x ≠ k * π) →
      HasDerivAtPoint cscS x (-cscS x * cotS x) ∧ HasDerivAtPoint cotS x (-cscS x ^ 2)) := by
  have hpy := sin_sq_add_cos_sq x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hc := cosS_ne_zero hx
    refine ⟨?_, ?_⟩
    · have := Chapter10.theorem7 (hasDeriv_cosS x) hc
      rw [show secS x * tanS x = -(-sinS x) / cosS x ^ 2 by
        simp only [secS, tanS]; field_simp]
      exact this
    · have := Chapter10.theorem8 (hasDeriv_sinS x) (hasDeriv_cosS x) hc
      rw [show secS x ^ 2 = (cosS x * cosS x - sinS x * -sinS x) / cosS x ^ 2 by
        simp only [secS]; field_simp; linarith]
      exact this
  · have hs := sinS_ne_zero hx
    refine ⟨?_, ?_⟩
    · have := Chapter10.theorem7 (hasDeriv_sinS x) hs
      rw [show -cscS x * cotS x = -cosS x / sinS x ^ 2 by
        simp only [cscS, cotS]; field_simp]
      exact this
    · have := Chapter10.theorem8 (hasDeriv_cosS x) (hasDeriv_sinS x) hs
      rw [show -cscS x ^ 2 = (sinS x * -sinS x - cosS x * cosS x) / sinS x ^ 2 by
        simp only [cscS]; field_simp; linarith]
      exact this

/-! ## Theorem 3: the inverse trigonometric functions -/

/-- **Theorem 3** (`arcsin`), by the inverse-function rule of Chapter 12:
`arcsin' x = 1/cos(arcsin x) = 1/√(1 - x²)`. -/
theorem theorem3_arcsin {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAtPoint Real.arcsin x (1 / √(1 - x ^ 2)) := by
  set a := Real.arcsin x
  have ha : a ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr hx.1, Real.arcsin_lt_pi_div_two.mpr hx.2⟩
  have hgf : ∀ t ∈ Icc (-(π / 2)) (π / 2), Real.arcsin (Real.sin t) = t :=
    fun t ht => Real.arcsin_sin ht.1 ht.2
  have hinj : InjOn Real.sin (Icc (-(π / 2)) (π / 2)) := fun u hu v hv h => by
    rw [← hgf u hu, ← hgf v hv, h]
  set η := min (a + π / 2) (π / 2 - a) / 2
  have hη : 0 < η := half_pos (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
  have hball : Icc (a - η) (a + η) ⊆ Icc (-(π / 2)) (π / 2) := fun y hy => by
    have h1 : η ≤ (a + π / 2) / 2 := by simp only [η]; gcongr; exact min_le_left _ _
    have h2 : η ≤ (π / 2 - a) / 2 := by simp only [η]; gcongr; exact min_le_right _ _
    exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ha
  have h := Chapter12.theorem5' ordConnected_Icc
    (fun y _ => Bridge.of_continuousAt Real.continuous_sin.continuousAt) hinj hgf hη hball
    (Bridge.hasDeriv_sin a) hcos.ne'
  rw [Real.sin_arcsin hx.1.le hx.2.le, Real.cos_arcsin] at h
  exact h

/-- **Theorem 3** (`arccos`): `arccos' x = -1/√(1 - x²)`. -/
theorem theorem3_arccos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAtPoint Real.arccos x (-1 / √(1 - x ^ 2)) := by
  set a := Real.arccos x
  have ha : a ∈ Ioo 0 π := ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  have hgf : ∀ t ∈ Icc 0 π, Real.arccos (Real.cos t) = t := fun t ht => Real.arccos_cos ht.1 ht.2
  have hinj : InjOn Real.cos (Icc 0 π) := fun u hu v hv h => by
    rw [← hgf u hu, ← hgf v hv, h]
  set η := min a (π - a) / 2
  have hη : 0 < η := half_pos (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
  have hball : Icc (a - η) (a + η) ⊆ Icc 0 π := fun y hy => by
    have h1 : η ≤ a / 2 := by simp only [η]; gcongr; exact min_le_left _ _
    have h2 : η ≤ (π - a) / 2 := by simp only [η]; gcongr; exact min_le_right _ _
    exact ⟨by linarith [hy.1, ha.1], by linarith [hy.2, ha.2]⟩
  have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have h := Chapter12.theorem5' ordConnected_Icc
    (fun y _ => Bridge.of_continuousAt Real.continuous_cos.continuousAt) hinj hgf hη hball
    (Bridge.hasDeriv_cos a) (neg_ne_zero.mpr hsin.ne')
  rw [Real.cos_arccos hx.1.le hx.2.le, Real.sin_arccos] at h
  convert h using 1; field_simp

/-- **Theorem 3** (`arctan`): `arctan' x = 1/(1 + x²)` for all `x`. -/
theorem theorem3_arctan (x : ℝ) : HasDerivAtPoint Real.arctan x (1 / (1 + x ^ 2)) := by
  set a := Real.arctan x
  have ha : a ∈ Ioo (-(π / 2)) (π / 2) := ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have hgf : ∀ t ∈ Ioo (-(π / 2)) (π / 2), Real.arctan (Real.tan t) = t :=
    fun t ht => Real.arctan_tan ht.1 ht.2
  have hinj : InjOn Real.tan (Ioo (-(π / 2)) (π / 2)) := fun u hu v hv h => by
    rw [← hgf u hu, ← hgf v hv, h]
  set η := min (a + π / 2) (π / 2 - a) / 2
  have hη : 0 < η := half_pos (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
  have hball : Icc (a - η) (a + η) ⊆ Ioo (-(π / 2)) (π / 2) := fun y hy => by
    have h1 : η ≤ (a + π / 2) / 2 := by simp only [η]; gcongr; exact min_le_left _ _
    have h2 : η ≤ (π / 2 - a) / 2 := by simp only [η]; gcongr; exact min_le_right _ _
    have h3 : 0 < a + π / 2 := by linarith [ha.1]
    have h4 : 0 < π / 2 - a := by linarith [ha.2]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ha
  have hc : ∀ y ∈ Ioo (-(π / 2)) (π / 2), ContinuousAtPoint Real.tan y := fun y hy =>
    Chapter09.theorem1 ⟨_, Bridge.of_hasDerivAt (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo hy).ne')⟩
  have h := Chapter12.theorem5' ordConnected_Ioo hc hinj hgf hη hball
    (Bridge.of_hasDerivAt (Real.hasDerivAt_tan hcos.ne')) (by positivity)
  rw [Real.tan_arctan, Real.cos_arctan] at h
  convert h using 1
  have : 0 < 1 + x ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt this.le]; field_simp

/-! ## The Lemma and Theorems 4, 5 -/

/-- **Lemma.** If `f'' + f = 0`, `f(0) = 0` and `f'(0) = 0`, then `f = 0`. -/
theorem lemma_ode {f f₁ f₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f₁ x))
    (h2 : ∀ x, HasDerivAtPoint f₁ x (f₂ x)) (hode : ∀ x, f₂ x + f x = 0) (h0 : f 0 = 0)
    (h10 : f₁ 0 = 0) (x : ℝ) : f x = 0 := by
  have hE : ∀ y, HasDerivAtPoint (fun y => f₁ y ^ 2 + f y ^ 2) y 0 := fun y => by
    have := Chapter10.theorem3 (Chapter10.pow_comp 2 (h2 y)) (Chapter10.pow_comp 2 (h1 y))
    convert this using 1
    have := hode y
    push_cast
    linear_combination (-2 * f₁ y) * this
  have := Chapter11.const_of_deriv_zero hE x 0
  simp only [h0, h10] at this
  nlinarith [sq_nonneg (f₁ x), sq_nonneg (f x)]

/-- **Theorem 4.** If `f'' + f = 0`, `f(0) = a`, `f'(0) = b`, then `f = b sin + a cos`. -/
theorem theorem4 {f f₁ f₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f₁ x))
    (h2 : ∀ x, HasDerivAtPoint f₁ x (f₂ x)) (hode : ∀ x, f₂ x + f x = 0) (x : ℝ) :
    f x = f₁ 0 * sinS x + f 0 * cosS x := by
  set a := f 0
  set b := f₁ 0
  have hg := lemma_ode (f := fun x => f x - b * sinS x - a * cosS x)
    (f₁ := fun x => f₁ x - b * cosS x + a * sinS x) (f₂ := fun x => f₂ x + b * sinS x + a * cosS x)
    (fun x => by
      have := Chapter10.sub_deriv (Chapter10.sub_deriv (h1 x)
        (Chapter10.theorem5 b (hasDeriv_sinS x))) (Chapter10.theorem5 a (hasDeriv_cosS x))
      convert this using 1; ring)
    (fun x => by
      have := Chapter10.theorem3 (Chapter10.sub_deriv (h2 x)
        (Chapter10.theorem5 b (hasDeriv_cosS x))) (Chapter10.theorem5 a (hasDeriv_sinS x))
      convert this using 1; ring)
    (fun x => by have := hode x; linarith)
    (by simp [sinS_zero, cosS_zero, a])
    (by simp [sinS_zero, cosS_zero, b]) x
  linarith

/-- **Theorem 5.** The addition formulas. -/
theorem theorem5 (x y : ℝ) :
    sinS (x + y) = sinS x * cosS y + cosS x * sinS y ∧
      cosS (x + y) = cosS x * cosS y - sinS x * sinS y := by
  have hs := theorem4 (f := fun x => sinS (x + y)) (f₁ := fun x => cosS (x + y))
    (f₂ := fun x => -sinS (x + y)) (fun x => problem8_a y (hasDeriv_sinS (x + y)))
    (fun x => problem8_a y (hasDeriv_cosS (x + y))) (fun x => by ring) x
  have hc := theorem4 (f := fun x => cosS (x + y)) (f₁ := fun x => -sinS (x + y))
    (f₂ := fun x => -cosS (x + y)) (fun x => problem8_a y (hasDeriv_cosS (x + y)))
    (fun x => by simpa using Chapter10.neg_deriv (problem8_a y (hasDeriv_sinS (x + y))))
    (fun x => by ring) x
  simp only [zero_add] at hs hc
  constructor
  · rw [hs]; ring
  · rw [hc]; ring

/-! ## The alternative definition of `arcsin` -/

/-- `arcsin x = ∫₀ˣ 1/√(1 - t²) dt` for `-1 < x < 1`. -/
theorem arcsin_eq_integral {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    Real.arcsin x = integral (fun t => 1 / √(1 - t ^ 2)) 0 x := by
  have hcont : ∀ t ∈ Ioo (-1:ℝ) 1, ContinuousAtPoint (fun t => 1 / √(1 - t ^ 2)) t := fun t ht =>
    Bridge.of_continuousAt (continuousAt_const.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
      (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne')
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num
  have hD : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAtPoint
      (fun y => Real.arcsin y - integral (fun t => 1 / √(1 - t ^ 2)) 0 y) t 0 := fun t ht => by
    have := Chapter10.sub_deriv (theorem3_arcsin ht) (ftc_open hcont h0 ht)
    rwa [sub_self] at this
  have hc : ∀ u v, u ∈ Ioo (-1:ℝ) 1 → v ∈ Ioo (-1:ℝ) 1 →
      Chapter07.ContinuousOnIcc (fun y => Real.arcsin y - integral (fun t => 1 / √(1 - t ^ 2)) 0 y) u v :=
    fun u v hu hv y hy => Chapter09.theorem1 ⟨_, hD y ⟨by linarith [hu.1, hy.1], by linarith [hv.2, hy.2]⟩⟩
  have key : Real.arcsin x - integral (fun t => 1 / √(1 - t ^ 2)) 0 x =
      Real.arcsin 0 - integral (fun t => 1 / √(1 - t ^ 2)) 0 0 := by
    rcases le_total 0 x with h | h
    · exact Chapter11.corollary1 h (hc 0 x h0 hx)
        (fun t ht => hD t ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩) (fun _ _ => rfl)
    · exact (Chapter11.corollary1 h (hc x 0 hx h0)
        (fun t ht => hD t ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩) (fun _ _ => rfl)).symm
  rw [Real.arcsin_zero, integral_self] at key
  linarith

end Chapter15
end Spivak
