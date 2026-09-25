/-
# Spivak, *Calculus*, Chapter 19: Integration in Elementary Terms (the text)

This file formalizes the worked examples and the remaining claims of the text of
Chapter 19, on top of the core (`Chapter19.lean`: `Primitive`, the table, Theorems 1
and 2).

* **Worked examples.** Every primitive computed in the text, with its domain, and the
  definite integrals the text states: `∫ log`, `∫ arctan`, `∫ x eˣ`, `∫ x sin x`,
  `∫ (log x)/x`, `∫ eˣ sin x`, `∫ (log x)²`, `∫ sin⁵ cos`, `∫ tan`, `∫ 1/(x log x)`,
  `∫ x/(1+x²)`, `∫ sec² tan⁵`, `∫ cos · e^{sin}`, `∫ eˣ/√(1-e²ˣ)`, the `ax + b`
  substitutions, `∫ (1+eˣ)/(1-eˣ)`, `∫ e²ˣ/√(eˣ+1)`, `∫ √(1-x²)`, `∫ sec`, `∫ 1/(x²-1)`.
* **The substitution `x = g⁻¹(u)`.** The integrals (1) `∫ f(u) (g⁻¹)'(u) du` and
  (2) `∫ f(u) / g'(g⁻¹(u)) du` agree, and either one gives `∫ f(g(x)) dx`
  (`inverse_deriv`, `inverse_substitution_primitive`, `inverse_substitution`).
* **Trigonometric integrals.** The double-angle identities, `∫ sin⁴`, `∫ cos²`, the odd
  power reductions for `∫ sinⁿ cosᵐ`, the even-even identity, and `∫ sec`.
* **Reduction formulas** for `∫ sinⁿ`, `∫ cosⁿ`, `∫ 1/(x²+1)ⁿ`, both as relations between
  primitives and as definite-integral identities proved by integration by parts
  (Theorem 1).
* **Rational functions.** The factorization theorem for real monic polynomials into
  linear factors and irreducible quadratics (`factorization`, `factorization_grouped`),
  the partial fraction theorem (`partial_fractions`, which Spivak does not prove), the
  reduction to `deg p < deg q` by division, and Spivak's worked example with all the
  primitives of its pieces (with a **Correction to Spivak** for the misprinted numerator).
-/
import SpivakCalculus.Chapter19

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter19

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-! ## Tools -/

/-- A primitive from Mathlib derivatives. -/
theorem prim {F f : ℝ → ℝ} {S : Set ℝ} (h : ∀ x ∈ S, HasDerivAt F (f x) x) : Primitive F f S :=
  fun x hx => Bridge.of_hasDerivAt (h x hx)

theorem primitive_congr {F f g : ℝ → ℝ} {S : Set ℝ} (hF : Primitive F f S)
    (h : ∀ x ∈ S, f x = g x) : Primitive F g S := fun x hx => by
  rw [← h x hx]; exact hF x hx

theorem primitive_mono {F f : ℝ → ℝ} {S T : Set ℝ} (hF : Primitive F f S) (h : T ⊆ S) :
    Primitive F f T := fun x hx => hF x (h hx)

theorem cont_of {f : ℝ → ℝ} (hf : Continuous f) : Cont f := fun x =>
  Bridge.of_continuousAt hf.continuousAt

/-- `∫ₐᵇ f = F(b) - F(a)` for `a, b` (in either order) in an open interval on which
`F' = f` and `f` is continuous. -/
theorem integral_eq_sub_on {F f : ℝ → ℝ} {p q a b : ℝ} (hc : ∀ x ∈ Ioo p q, ContinuousAt f x)
    (hF : Primitive F f (Ioo p q)) (ha : a ∈ Ioo p q) (hb : b ∈ Ioo p q) :
    integral f a b = F b - F a := by
  have key : ∀ u v, u ∈ Ioo p q → v ∈ Ioo p q → u < v → integral f u v = F v - F u := by
    intro u v hu hv huv
    have sub : Icc u v ⊆ Ioo p q := fun x hx =>
      ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩
    exact integral_of_primitive huv (fun x hx => Bridge.of_continuousAt (hc x (sub hx)))
      (fun x hx => hF x (sub hx))
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a b ha hb h
  · simp [integral_self]
  · rw [integral_swap, key b a hb ha h]; ring

/-- `∫ₐᵇ f = F(b) - F(a)` for every `a, b` when `F' = f` everywhere and `f` is continuous. -/
theorem integral_eq_sub_all {F f : ℝ → ℝ} (hc : Continuous f) (hF : Primitive F f univ)
    (a b : ℝ) : integral f a b = F b - F a :=
  integral_eq_sub_on (p := min a b - 1) (q := max a b + 1) (fun x _ => hc.continuousAt)
    (primitive_mono hF (subset_univ _))
    ⟨by linarith [min_le_left a b], by linarith [le_max_left a b]⟩
    ⟨by linarith [min_le_right a b], by linarith [le_max_right a b]⟩

/-- `∫ₐᵇ (f - g) = ∫ₐᵇ f - ∫ₐᵇ g` for continuous `f, g`. -/
theorem integral_sub_all {f g : ℝ → ℝ} (hf : Cont f) (hg : Cont g) (a b : ℝ) :
    integral (fun x => f x - g x) a b = integral f a b - integral g a b := by
  have hg' : Cont (fun x => -1 * g x) := fun x =>
    Chapter06.theorem1_mul (fun ε hε => ⟨1, one_pos, fun y _ => by simpa using hε⟩) (hg x)
  have := integral_add_all hf hg' a b
  rw [integral_mul_all hg] at this
  have e : (fun x => f x - g x) = fun x => f x + -1 * g x := by funext x; ring
  rw [e, this]; ring

/-! ## The opening examples: `∫ log` and `∫ arctan` -/

/-- `F(x) = x log x - x` satisfies `F' = log` (for `x > 0`). -/
theorem ex_log : Primitive (fun x => x * Real.log x - x) Real.log (Ioi 0) :=
  prim fun x hx => by
    have hx0 : x ≠ 0 := ne_of_gt hx
    have := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0)).fun_sub (hasDerivAt_id' x)
    refine this.congr_deriv ?_; field_simp; ring

/-- `∫ₐᵇ log x dx = b(log b) - b - [a(log a) - a]` for `0 < a, b`. -/
theorem ex_log_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    integral Real.log a b = (b * Real.log b - b) - (a * Real.log a - a) :=
  integral_eq_sub_on (p := 0) (q := max a b + 1)
    (fun x hx => Real.continuousAt_log (ne_of_gt hx.1)) (primitive_mono ex_log Ioo_subset_Ioi_self)
    ⟨ha, by linarith [le_max_left a b]⟩ ⟨hb, by linarith [le_max_right a b]⟩

/-- `F(x) = x arctan x - log(1 + x²)/2` satisfies `F' = arctan`. -/
theorem ex_arctan :
    Primitive (fun x => x * Real.arctan x - Real.log (1 + x ^ 2) / 2) Real.arctan univ :=
  prim fun x _ => by
    have h1 : (1 + x ^ 2) ≠ 0 := by positivity
    have hd : HasDerivAt (fun y => 1 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id' x).fun_pow 2).const_add 1
    have := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_arctan x)).fun_sub ((hd.log h1).div_const 2)
    refine this.congr_deriv ?_; field_simp; ring

/-- `∫ₐᵇ arctan x dx = [x arctan x - log(1+x²)/2]ₐᵇ`. -/
theorem ex_arctan_integral (a b : ℝ) :
    integral Real.arctan a b = (b * Real.arctan b - Real.log (1 + b ^ 2) / 2)
      - (a * Real.arctan a - Real.log (1 + a ^ 2) / 2) :=
  integral_eq_sub_all Real.continuous_arctan ex_arctan a b

/-- The primitives of `x³` are exactly the functions `x⁴/4 + C` (the "`+ C`" remark). -/
theorem ex_primitives_x3 (F : ℝ → ℝ) :
    Primitive F (fun x => x ^ 3) univ ↔ ∃ C, ∀ x, F x = x ^ 4 / 4 + C := by
  have hG : Primitive (fun x : ℝ => x ^ 4 / 4) (fun x => x ^ 3) univ := prim fun x _ => by
    have := ((hasDerivAt_id' x).fun_pow 4).div_const 4
    refine this.congr_deriv ?_; push_cast; ring
  constructor
  · intro hF
    refine ⟨F 0 - 0 ^ 4 / 4, fun x => ?_⟩
    have : F x - x ^ 4 / 4 = F 0 - 0 ^ 4 / 4 :=
      Chapter11.corollary2_global (fun x => hF x trivial) (fun x => hG x trivial) x
    linarith
  · rintro ⟨C, hC⟩
    have : F = fun x => x ^ 4 / 4 + C := funext hC
    subst this
    exact prim fun x _ => by
      have := (((hasDerivAt_id' x).fun_pow 4).div_const 4).add_const C
      refine this.congr_deriv ?_; push_cast; ring

/-- A continuous function always has a primitive, e.g. `F(x) = ∫₀ˣ e^{-t²} dt` for
`e^{-x²}` (although, as Spivak remarks, no *elementary* one exists). -/
theorem ex_exp_neg_sq_primitive :
    Primitive (fun x => integral (fun t => Real.exp (-t ^ 2)) 0 x)
      (fun x => Real.exp (-x ^ 2)) univ :=
  fun x _ => ftc_global (cont_of (by fun_prop)) 0 x

/-- Replacing a primitive by a pointwise-equal function. -/
theorem primitive_eq_fun {F G f : ℝ → ℝ} {S : Set ℝ} (hF : Primitive F f S) (h : ∀ x, F x = G x) :
    Primitive G f S := by
  have : F = G := funext h
  rwa [← this]

/-! ## Integration by parts: the examples -/

/-- `∫ x eˣ dx = x eˣ - eˣ`, by Theorem 1 with `f(x) = x`, `g = exp`. -/
theorem ex_x_exp :
    Primitive (fun x => x * Real.exp x - Real.exp x) (fun x => x * Real.exp x) univ :=
  theorem1_primitive (f := fun x => x) (f' := fun _ => 1) (g := Real.exp) (g' := Real.exp)
    (H := Real.exp) (fun x _ => Bridge.of_hasDerivAt (hasDerivAt_id' x))
    (fun x _ => Bridge.of_hasDerivAt (Real.hasDerivAt_exp x))
    (primitive_congr table_exp (fun x _ => by ring))

/-- `∫ x sin x dx = -x cos x + sin x`, by Theorem 1 with `f(x) = x`, `g = -cos`. -/
theorem ex_x_sin :
    Primitive (fun x => -x * Real.cos x + Real.sin x) (fun x => x * Real.sin x) univ := by
  have := theorem1_primitive (f := fun x => x) (f' := fun _ => 1) (g := fun x => -Real.cos x)
    (g' := Real.sin) (H := fun x => -Real.sin x) (S := univ)
    (fun x _ => Bridge.of_hasDerivAt (hasDerivAt_id' x)) table_sin
    (prim fun x _ => by
      have := (Real.hasDerivAt_sin x).neg
      refine this.congr_deriv ?_; ring)
  exact primitive_eq_fun this (fun x => by ring)

/-- `∫ log x dx = ∫ 1 · log x dx = x log x - ∫ x · (1/x) dx = x(log x) - x`, by Theorem 1
with `g(x) = x` (the "factor 1" trick). -/
theorem ex_log_parts :
    Primitive (fun x => Real.log x * x - x) (fun x => Real.log x * 1) (Ioi 0) :=
  theorem1_primitive (f := Real.log) (f' := fun x => 1 / x) (g := fun x => x) (g' := fun _ => 1)
    (H := fun x => x) (fun x hx => table_log x hx)
    (fun x _ => Bridge.of_hasDerivAt (hasDerivAt_id' x))
    (prim fun x hx => by
      refine (hasDerivAt_id' x).congr_deriv ?_
      field_simp [ne_of_gt (mem_Ioi.mp hx)])

/-- `∫ (1/x) log x dx = (log x)²/2`. -/
theorem ex_log_div_x :
    Primitive (fun x => Real.log x ^ 2 / 2) (fun x => 1 / x * Real.log x) (Ioi 0) :=
  prim fun x hx => by
    have := ((Real.hasDerivAt_log (ne_of_gt (mem_Ioi.mp hx))).fun_pow 2).div_const 2
    refine this.congr_deriv ?_; push_cast; ring

/-- The "solve for `∫ h`" trick: Theorem 1 gives `∫ (1/x) log x = (log x)² - ∫ (1/x) log x`,
so *every* primitive of `(1/x) log x` on `(0, ∞)` is `(log x)²/2 + C`. -/
theorem ex_log_div_x_parts {H : ℝ → ℝ} (hH : Primitive H (fun x => 1 / x * Real.log x) (Ioi 0)) :
    ∃ C, ∀ x > 0, H x = Real.log x ^ 2 / 2 + C := by
  have hp := theorem1_primitive (f := Real.log) (f' := fun x => 1 / x) (g := Real.log)
    (g' := fun x => 1 / x) (H := H) (fun x hx => table_log x hx) (fun x hx => table_log x hx) hH
  refine ⟨-(Real.log 1 * Real.log 1 - H 1 - H 1) / 2, fun x hx => ?_⟩
  have h : (Real.log x * Real.log x - H x) - H x = (Real.log 1 * Real.log 1 - H 1) - H 1 :=
    Chapter18.eq_of_deriv_pos (f' := fun x => 1 / x * Real.log x)
      (f := fun x => Real.log x * Real.log x - H x) (g := H)
      (fun t ht => by
        have h' : HasDerivAtPoint (fun x => Real.log x * Real.log x - H x) t
          (Real.log t * (1 / t)) := hp t ht
        rwa [mul_comm (Real.log t) (1 / t)] at h')
      (fun t ht => hH t ht) hx
  linear_combination (-1 / 2 : ℝ) * h

/-- `∫ eˣ sin x dx = eˣ(sin x - cos x)/2`. -/
theorem ex_exp_sin : Primitive (fun x => Real.exp x * (Real.sin x - Real.cos x) / 2)
    (fun x => Real.exp x * Real.sin x) univ :=
  prim fun x _ => by
    have := ((Real.hasDerivAt_exp x).fun_mul ((Real.hasDerivAt_sin x).fun_sub
      (Real.hasDerivAt_cos x))).div_const 2
    refine this.congr_deriv ?_; ring

/-- Spivak's derivation of `∫ eˣ sin x`: integrating by parts twice gives
`∫ eˣ sin x = -eˣ cos x + [eˣ sin x - ∫ eˣ sin x]`, so every primitive `H` of `eˣ sin x`
satisfies `2H = eˣ(sin x - cos x) + C`. -/
theorem ex_exp_sin_parts {H : ℝ → ℝ} (hH : Primitive H (fun x => Real.exp x * Real.sin x) univ) :
    ∃ C, ∀ x, 2 * H x = Real.exp x * (Real.sin x - Real.cos x) + C := by
  have hexp : ∀ x ∈ (univ : Set ℝ), HasDerivAtPoint Real.exp x (Real.exp x) :=
    fun x _ => Bridge.of_hasDerivAt (Real.hasDerivAt_exp x)
  -- `∫ eˣ cos x = eˣ sin x - ∫ eˣ sin x`
  have hJ := theorem1_primitive (f := Real.exp) (f' := Real.exp) (g := Real.sin)
    (g' := Real.cos) (H := H) hexp (fun x _ => Bridge.hasDeriv_sin x) hH
  -- `∫ eˣ sin x = -eˣ cos x + ∫ eˣ cos x`
  have hK := theorem1_primitive (f := Real.exp) (f' := Real.exp) (g := fun x => -Real.cos x)
    (g' := Real.sin) (H := fun x => -1 * (Real.exp x * Real.sin x - H x)) hexp table_sin
    (primitive_congr (primitive_smul (-1) hJ) (fun x _ => by ring))
  refine ⟨-((Real.exp 0 * -Real.cos 0 - (-1 * (Real.exp 0 * Real.sin 0 - H 0))) - H 0),
    fun x => ?_⟩
  have h : (Real.exp x * -Real.cos x - (-1 * (Real.exp x * Real.sin x - H x))) - H x
      = (Real.exp 0 * -Real.cos 0 - (-1 * (Real.exp 0 * Real.sin 0 - H 0))) - H 0 :=
    Chapter11.corollary2_global (fun x => hK x trivial) (fun x => hH x trivial) x
  linear_combination (-1 : ℝ) * h

/-- `∫ (log x)² dx = x(log x)² - 2x log x + 2x`. -/
theorem ex_log_sq : Primitive (fun x => x * Real.log x ^ 2 - 2 * x * Real.log x + 2 * x)
    (fun x => Real.log x ^ 2) (Ioi 0) :=
  prim fun x hx => by
    have hx0 : x ≠ 0 := ne_of_gt (mem_Ioi.mp hx)
    have hl := Real.hasDerivAt_log hx0
    have := (((hasDerivAt_id' x).fun_mul (hl.fun_pow 2)).fun_sub
      (((hasDerivAt_id' x).const_mul 2).fun_mul hl)).fun_add ((hasDerivAt_id' x).const_mul 2)
    refine this.congr_deriv ?_; field_simp; ring

/-! ## The substitution formula: the examples -/

/-- `∫ₐᵇ sin⁵ x cos x dx = ∫_{sin a}^{sin b} u⁵ du = sin⁶ b/6 - sin⁶ a/6`, by Theorem 2. -/
theorem ex_sin5_cos_integral {a b : ℝ} (hab : a < b) :
    integral (fun x => Real.sin x ^ 5 * Real.cos x) a b = Real.sin b ^ 6 / 6 - Real.sin a ^ 6 / 6 := by
  have h2 := theorem2 (f := fun u => u ^ 5) (g := Real.sin) (g' := Real.cos) (p := -2) (q := 2) hab
    (fun u _ => Bridge.of_continuousAt (by fun_prop))
    (fun x _ => ⟨by linarith [Real.neg_one_le_sin x], by linarith [Real.sin_le_one x]⟩)
    (fun x _ => Bridge.hasDeriv_sin x)
    (fun x _ => Bridge.of_continuousAt Real.continuous_cos.continuousAt)
  rw [← h2]
  exact integral_eq_sub_all (F := fun u => u ^ 6 / 6) (f := fun u => u ^ 5) (by fun_prop)
    (prim fun u _ => by
    have := ((hasDerivAt_id' u).fun_pow 6).div_const 6
    refine this.congr_deriv ?_; push_cast; ring) _ _

/-- `∫ sin⁵ x cos x dx = sin⁶ x / 6`. -/
theorem ex_sin5_cos :
    Primitive (fun x => Real.sin x ^ 6 / 6) (fun x => Real.sin x ^ 5 * Real.cos x) univ :=
  prim fun x _ => by
    have := ((Real.hasDerivAt_sin x).fun_pow 6).div_const 6
    refine this.congr_deriv ?_; push_cast; ring

/-- `∫ₐᵇ tan x dx = -∫_{cos a}^{cos b} du/u = log(cos a) - log(cos b)` (when `cos > 0` on
`[a, b]`), by Theorem 2 with `g = cos`. -/
theorem ex_tan_integral {a b : ℝ} (hab : a < b) (hcos : ∀ x ∈ Icc a b, 0 < Real.cos x) :
    integral Real.tan a b = Real.log (Real.cos a) - Real.log (Real.cos b) := by
  have h2 := theorem2 (f := fun u => 1 / u) (g := Real.cos) (g' := fun x => -Real.sin x)
    (p := 0) (q := 2) hab
    (fun u hu => Bridge.of_continuousAt (continuousAt_const.div continuousAt_id (ne_of_gt hu.1)))
    (fun x hx => ⟨hcos x hx, by linarith [Real.cos_le_one x]⟩)
    (fun x _ => Bridge.hasDeriv_cos x)
    (fun x _ => Bridge.of_continuousAt Real.continuous_sin.neg.continuousAt)
  have hint : Integrable (fun x => 1 / Real.cos x * -Real.sin x) a b :=
    Chapter13.theorem3 hab fun x hx => Bridge.of_continuousAt
      ((continuousAt_const.div Real.continuous_cos.continuousAt (ne_of_gt (hcos x hx))).mul
        Real.continuous_sin.neg.continuousAt)
  have e : Real.tan = fun x => -1 * (1 / Real.cos x * -Real.sin x) := by
    funext x; rw [Real.tan_eq_sin_div_cos]; ring
  rw [e, (Chapter13.theorem6 hab hint (-1)).2, ← h2,
    integral_eq_sub_on (p := 0) (q := 2) (F := Real.log) (f := fun u => 1 / u)
      (fun u hu => continuousAt_const.div continuousAt_id (ne_of_gt hu.1))
      (primitive_mono table_log Ioo_subset_Ioi_self)
      ⟨hcos a ⟨le_rfl, hab.le⟩, by linarith [Real.cos_le_one a]⟩
      ⟨hcos b ⟨hab.le, le_rfl⟩, by linarith [Real.cos_le_one b]⟩]
  ring

/-- `∫ tan x dx = -log cos x` (where `cos x > 0`). -/
theorem ex_tan : Primitive (fun x => -Real.log (Real.cos x)) Real.tan {x | 0 < Real.cos x} :=
  prim fun x hx => by
    have := ((Real.hasDerivAt_cos x).log (ne_of_gt hx)).neg
    refine this.congr_deriv ?_; rw [Real.tan_eq_sin_div_cos]; ring

/-- `∫ₐᵇ dx/(x log x) = ∫_{log a}^{log b} du/u = log(log b) - log(log a)` for `1 < a < b`,
by Theorem 2 with `g = log`. -/
theorem ex_inv_x_log_integral {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    integral (fun x => 1 / (x * Real.log x)) a b = Real.log (Real.log b) - Real.log (Real.log a) := by
  have hpos : ∀ x ∈ Icc a b, 0 < Real.log x := fun x hx => Real.log_pos (by linarith [hx.1])
  have h2 := theorem2 (f := fun u => 1 / u) (g := Real.log) (g' := fun x => 1 / x)
    (p := 0) (q := Real.log b + 1) hab
    (fun u hu => Bridge.of_continuousAt (continuousAt_const.div continuousAt_id (ne_of_gt hu.1)))
    (fun x hx => ⟨hpos x hx, by linarith [Real.log_le_log (by linarith [hx.1]) hx.2]⟩)
    (fun x hx => table_log x (show (0:ℝ) < x by linarith [hx.1]))
    (fun x hx => Bridge.of_continuousAt
      (continuousAt_const.div continuousAt_id (show x ≠ 0 by linarith [hx.1])))
  have e : (fun x => 1 / (x * Real.log x)) = fun x => 1 / Real.log x * (1 / x) := by
    funext x; field_simp
  rw [e, ← h2, integral_eq_sub_on (p := 0) (q := Real.log b + 1) (F := Real.log) (f := fun u => 1 / u)
      (fun u hu => continuousAt_const.div continuousAt_id (ne_of_gt hu.1))
      (primitive_mono table_log Ioo_subset_Ioi_self)
      ⟨hpos a ⟨le_rfl, hab.le⟩, by linarith [Real.log_le_log (by linarith) hab.le]⟩
      ⟨hpos b ⟨hab.le, le_rfl⟩, by linarith⟩]

/-- `∫ dx/(x log x) = log(log x)` (for `x > 1`). -/
theorem ex_inv_x_log :
    Primitive (fun x => Real.log (Real.log x)) (fun x => 1 / (x * Real.log x)) (Ioi 1) :=
  prim fun x hx => by
    have hx0 : x ≠ 0 := by linarith [mem_Ioi.mp hx]
    have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
    have := (Real.hasDerivAt_log hx0).log hl
    refine this.congr_deriv ?_; field_simp

/-- `∫ x/(1+x²) dx = ½ log(1+x²)` (substitution `u = 1 + x²`). -/
theorem ex_x_div_one_add_sq :
    Primitive (fun x => Real.log (1 + x ^ 2) / 2) (fun x => x / (1 + x ^ 2)) univ :=
  prim fun x _ => by
    have h1 : (1 + x ^ 2) ≠ 0 := by positivity
    have hd : HasDerivAt (fun y => 1 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id' x).fun_pow 2).const_add 1
    have := (hd.log h1).div_const 2
    refine this.congr_deriv ?_; field_simp

/-- `∫ 1 · arctan x dx = x arctan x - ∫ x/(1+x²) dx = x arctan x - ½ log(1+x²)`, by
Theorem 1 combined with the previous substitution. -/
theorem ex_arctan_parts : Primitive (fun x => Real.arctan x * x - Real.log (1 + x ^ 2) / 2)
    (fun x => Real.arctan x * 1) univ :=
  theorem1_primitive (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) (g := fun x => x)
    (g' := fun _ => 1) (H := fun x => Real.log (1 + x ^ 2) / 2) table_arctan
    (fun x _ => Bridge.of_hasDerivAt (hasDerivAt_id' x))
    (primitive_congr ex_x_div_one_add_sq (fun x _ => by ring))

/-- `∫ sec² x tan⁵ x dx = tan⁶ x / 6`. -/
theorem ex_sec_sq_tan5 : Primitive (fun x => Real.tan x ^ 6 / 6)
    (fun x => 1 / Real.cos x ^ 2 * Real.tan x ^ 5) {x | Real.cos x ≠ 0} :=
  prim fun x hx => by
    have := ((Real.hasDerivAt_tan hx).fun_pow 6).div_const 6
    refine this.congr_deriv ?_; push_cast; ring

/-- `∫ (cos x) e^{sin x} dx = e^{sin x}`. -/
theorem ex_cos_exp_sin :
    Primitive (fun x => Real.exp (Real.sin x)) (fun x => Real.cos x * Real.exp (Real.sin x)) univ :=
  prim fun x _ => by
    have := (Real.hasDerivAt_sin x).exp
    refine this.congr_deriv ?_; ring

/-- `∫ eˣ/√(1 - e²ˣ) dx = arcsin eˣ` (for `x < 0`). -/
theorem ex_arcsin_exp : Primitive (fun x => Real.arcsin (Real.exp x))
    (fun x => Real.exp x / √(1 - Real.exp (2 * x))) (Iio 0) :=
  prim fun x hx => by
    have h1 : Real.exp x < 1 := (by simpa using Real.exp_lt_exp.mpr hx)
    have h0 : 0 < Real.exp x := Real.exp_pos x
    have := (Real.hasDerivAt_arcsin (by linarith) (ne_of_lt h1)).comp x (Real.hasDerivAt_exp x)
    refine this.congr_deriv ?_
    have e2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [e2]; ring

/-- `∫ dx/(x+3) = log(x+3)` (for `x > -3`). -/
theorem ex_inv_add_three : Primitive (fun x => Real.log (x + 3)) (fun x => 1 / (x + 3)) (Ioi (-3)) :=
  prim fun x hx => by
    have h : x + 3 ≠ 0 := by linarith [mem_Ioi.mp hx]
    have := ((hasDerivAt_id' x).add_const 3).log h
    refine this.congr_deriv ?_; ring

/-- `∫ e^{3x} dx = e^{3x}/3`. -/
theorem ex_exp_three : Primitive (fun x => Real.exp (3 * x) / 3) (fun x => Real.exp (3 * x)) univ :=
  prim fun x _ => by
    have := (((hasDerivAt_id' x).const_mul 3).exp).div_const 3
    refine this.congr_deriv ?_; ring

/-- `∫ cos 4x dx = sin 4x / 4`. -/
theorem ex_cos_four : Primitive (fun x => Real.sin (4 * x) / 4) (fun x => Real.cos (4 * x)) univ :=
  prim fun x _ => by
    have := (((hasDerivAt_id' x).const_mul 4).sin).div_const 4
    refine this.congr_deriv ?_; ring

/-- `∫ sin(2x+1) dx = -cos(2x+1)/2`. -/
theorem ex_sin_two_add_one :
    Primitive (fun x => -Real.cos (2 * x + 1) / 2) (fun x => Real.sin (2 * x + 1)) univ :=
  prim fun x _ => by
    have := ((((hasDerivAt_id' x).const_mul 2).add_const 1).cos.neg).div_const 2
    refine this.congr_deriv ?_; ring

/-- `∫ dx/(1+4x²) = arctan(2x)/2`. -/
theorem ex_inv_one_add_four_sq :
    Primitive (fun x => Real.arctan (2 * x) / 2) (fun x => 1 / (1 + 4 * x ^ 2)) univ :=
  prim fun x _ => by
    have := (((hasDerivAt_id' x).const_mul 2).arctan).div_const 2
    refine this.congr_deriv ?_
    have : (1 + 4 * x ^ 2) ≠ 0 := by positivity
    field_simp; ring

/-! ### `∫ (1+eˣ)/(1-eˣ) dx`: the substitution `u = eˣ`, `x = log u` -/

/-- The algebraic trick `(1+u)/(1-u) · 1/u = 2/(1-u) + 1/u`. -/
theorem ex_exp_frac_alg {u : ℝ} (hu : u ≠ 0) (hu1 : u ≠ 1) :
    (1 + u) / (1 - u) * (1 / u) = 2 / (1 - u) + 1 / u := by
  have : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  field_simp; ring

/-- `∫ (1+u)/(1-u) · (1/u) du = -2 log(1-u) + log u` (for `0 < u < 1`). -/
theorem ex_exp_frac_u : Primitive (fun u => -2 * Real.log (1 - u) + Real.log u)
    (fun u => (1 + u) / (1 - u) * (1 / u)) (Ioo 0 1) :=
  prim fun u hu => by
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    have h0 : u ≠ 0 := ne_of_gt hu.1
    have := ((((hasDerivAt_id' u).const_sub 1).log h1).const_mul (-2)).fun_add
      (Real.hasDerivAt_log h0)
    refine this.congr_deriv ?_; field_simp; ring

/-- `∫ (1+eˣ)/(1-eˣ) dx = -2 log(1-eˣ) + log eˣ = -2 log(1-eˣ) + x` (for `x < 0`). -/
theorem ex_exp_frac : Primitive (fun x => -2 * Real.log (1 - Real.exp x) + x)
    (fun x => (1 + Real.exp x) / (1 - Real.exp x)) (Iio 0) :=
  prim fun x hx => by
    have h1' : Real.exp x < 1 := by simpa using Real.exp_lt_exp.mpr (mem_Iio.mp hx)
    have h1 : 1 - Real.exp x ≠ 0 := by linarith
    have := ((((Real.hasDerivAt_exp x).const_sub 1).log h1).const_mul (-2)).fun_add
      (hasDerivAt_id' x)
    refine this.congr_deriv ?_; field_simp; ring

/-- The back-substitution `log eˣ = x`. -/
theorem ex_exp_frac_back (x : ℝ) :
    -2 * Real.log (1 - Real.exp x) + Real.log (Real.exp x) = -2 * Real.log (1 - Real.exp x) + x := by
  rw [Real.log_exp]

/-! ### `∫ e²ˣ/√(eˣ+1) dx`: the substitution `u = √(eˣ+1)`, `x = log(u²-1)` -/

/-- `x = log(u² - 1)` gives `dx = 2u/(u²-1) du` (for `u > 1`). -/
theorem ex_exp2_sqrt_dx {u : ℝ} (hu : 1 < u) :
    HasDerivAtPoint (fun u => Real.log (u ^ 2 - 1)) u (2 * u / (u ^ 2 - 1)) := by
  have h : u ^ 2 - 1 ≠ 0 := by nlinarith
  refine Bridge.of_hasDerivAt ((((hasDerivAt_id' u).fun_pow 2).sub_const 1).log h |>.congr_deriv ?_)
  push_cast; ring

/-- After the substitution the integrand becomes `(u²-1)²/u · 2u/(u²-1) = 2(u² - 1)`. -/
theorem ex_exp2_sqrt_integrand {x : ℝ} :
    let u := √(Real.exp x + 1)
    Real.exp (2 * x) / u * (2 * u / (u ^ 2 - 1)) = 2 * (u ^ 2 - 1) := by
  intro u
  have hu2 : u ^ 2 = Real.exp x + 1 := Real.sq_sqrt (by positivity)
  have hu0 : u ≠ 0 := by positivity
  have e2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [hu2, e2]; field_simp; ring

/-- `∫ 2(u² - 1) du = 2u³/3 - 2u`. -/
theorem ex_exp2_sqrt_u :
    Primitive (fun u => 2 * u ^ 3 / 3 - 2 * u) (fun u => 2 * (u ^ 2 - 1)) univ :=
  prim fun u _ => by
    have := ((((hasDerivAt_id' u).fun_pow 3).const_mul 2).div_const 3).fun_sub
      ((hasDerivAt_id' u).const_mul 2)
    refine this.congr_deriv ?_; push_cast; ring

/-- `∫ e²ˣ/√(eˣ+1) dx = (2/3)(eˣ+1)^{3/2} - 2(eˣ+1)^{1/2}` (written with `√`). -/
theorem ex_exp2_sqrt : Primitive (fun x => 2 / 3 * √(Real.exp x + 1) ^ 3 - 2 * √(Real.exp x + 1))
    (fun x => Real.exp (2 * x) / √(Real.exp x + 1)) univ :=
  prim fun x _ => by
    have hpos : 0 < Real.exp x + 1 := by positivity
    have hs := ((Real.hasDerivAt_exp x).add_const 1).sqrt (ne_of_gt hpos)
    have := ((hs.fun_pow 3).const_mul (2 / 3)).fun_sub (hs.const_mul 2)
    refine this.congr_deriv ?_
    have hu2 : √(Real.exp x + 1) ^ 2 = Real.exp x + 1 := Real.sq_sqrt hpos.le
    have hu0 : √(Real.exp x + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have e2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [e2]; field_simp; push_cast
    linear_combination (3 : ℝ) * hu2

/-- `y^{3/2} = (√y)³` and `y^{1/2} = √y`, so `ex_exp2_sqrt` is Spivak's formula. -/
theorem rpow_three_halves {y : ℝ} (hy : 0 ≤ y) :
    y ^ (3 / 2 : ℝ) = √y ^ 3 ∧ y ^ (1 / 2 : ℝ) = √y := by
  refine ⟨?_, (Real.sqrt_eq_rpow y).symm⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num

/-- `∫ e²ˣ/√(eˣ+1) dx = (2/3)(eˣ+1)^{3/2} - 2(eˣ+1)^{1/2}`, in Spivak's exact form. -/
theorem ex_exp2_sqrt' : Primitive
    (fun x => 2 / 3 * (Real.exp x + 1) ^ (3 / 2 : ℝ) - 2 * (Real.exp x + 1) ^ (1 / 2 : ℝ))
    (fun x => Real.exp (2 * x) / √(Real.exp x + 1)) univ :=
  primitive_eq_fun ex_exp2_sqrt fun x => by
    obtain ⟨h1, h2⟩ := rpow_three_halves (y := Real.exp x + 1) (by positivity)
    rw [h1, h2]

/-! ### `∫ √(1-x²) dx`: the substitution `x = sin u` -/

/-- With `x = sin u`, `√(1 - sin² u) cos u = cos² u` (for `cos u ≥ 0`). -/
theorem ex_sqrt_sin_subst {u : ℝ} (hu : 0 ≤ Real.cos u) :
    √(1 - Real.sin u ^ 2) * Real.cos u = Real.cos u ^ 2 := by
  rw [show 1 - Real.sin u ^ 2 = Real.cos u ^ 2 by rw [← Real.cos_sq_add_sin_sq u]; ring,
    Real.sqrt_sq hu]; ring

/-- `∫ cos² u du = u/2 + sin 2u / 4` (via `cos² u = (1 + cos 2u)/2`). -/
theorem ex_cos_sq : Primitive (fun u => u / 2 + Real.sin (2 * u) / 4) (fun u => Real.cos u ^ 2) univ :=
  prim fun u _ => by
    have := ((hasDerivAt_id' u).div_const 2).fun_add
      ((((hasDerivAt_id' u).const_mul 2).sin).div_const 4)
    refine this.congr_deriv ?_
    rw [Real.cos_sq u]; ring

/-- `sin(2 arcsin x) = 2 sin(arcsin x) cos(arcsin x) = 2x√(1-x²)`. -/
theorem ex_sin_two_arcsin {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    Real.sin (2 * Real.arcsin x) = 2 * x * √(1 - x ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arcsin hx.1 hx.2, Real.cos_arcsin]

/-- `∫ √(1-x²) dx = arcsin x / 2 + x√(1-x²)/2` (on `(-1, 1)`). -/
theorem ex_sqrt_one_sub_sq : Primitive (fun x => Real.arcsin x / 2 + x * √(1 - x ^ 2) / 2)
    (fun x => √(1 - x ^ 2)) (Ioo (-1) 1) :=
  prim fun x hx => by
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_id' x).fun_pow 2).const_sub 1
    have := ((Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).div_const 2).fun_add
      (((hasDerivAt_id' x).fun_mul (hd.sqrt (ne_of_gt hpos))).div_const 2)
    refine this.congr_deriv ?_
    have hs2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    have hs0 : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    linear_combination (-(1:ℝ)) * hs2

/-- The same primitive obtained from the substitution: `u/2 + sin 2u/4` at `u = arcsin x`. -/
theorem ex_sqrt_one_sub_sq_subst {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    Real.arcsin x / 2 + Real.sin (2 * Real.arcsin x) / 4
      = Real.arcsin x / 2 + x * √(1 - x ^ 2) / 2 := by
  rw [ex_sin_two_arcsin hx]; ring

/-- `∫ dx/(x²-1) = ½ log(x-1) - ½ log(x+1)` (for `x > 1`), via
`1/(x²-1) = (1/2)/(x-1) - (1/2)/(x+1)`. -/
theorem ex_inv_sq_sub_one : Primitive (fun x => Real.log (x - 1) / 2 - Real.log (x + 1) / 2)
    (fun x => 1 / (x ^ 2 - 1)) (Ioi 1) :=
  prim fun x hx => by
    have h1 : x - 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
    have h2 : x + 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
    have := ((((hasDerivAt_id' x).sub_const 1).log h1).div_const 2).fun_sub
      ((((hasDerivAt_id' x).add_const 1).log h2).div_const 2)
    refine this.congr_deriv ?_
    have h3 : x ^ 2 - 1 ≠ 0 := by
      rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; exact mul_ne_zero h1 h2
    field_simp; ring

theorem ex_inv_sq_sub_one_alg {x : ℝ} (h1 : x ≠ 1) (h2 : x ≠ -1) :
    1 / (x ^ 2 - 1) = (1 / 2) / (x - 1) - (1 / 2) / (x + 1) := by
  have a : x - 1 ≠ 0 := sub_ne_zero.mpr h1
  have b : x + 1 ≠ 0 := by intro h; exact h2 (by linarith)
  have h3 : x ^ 2 - 1 ≠ 0 := by
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; exact mul_ne_zero a b
  field_simp; ring

/-! ## Substitution by expressing `x` in terms of `u` -/

/-- `(g⁻¹)'(g(x)) = 1/g'(x)` (Chapter 12, Theorem 5): if `g' ≠ 0` on `(p, q)` and `h` is a
left inverse of `g` there (so `g` is one-one), then `h'(g(x)) = 1/g'(x)`.  Consequently the
integrands (1) `f(u) (g⁻¹)'(u)` and (2) `f(u) · 1/g'(g⁻¹(u))` are identical. -/
theorem inverse_deriv {g g' h : ℝ → ℝ} {p q : ℝ}
    (hg : ∀ x ∈ Ioo p q, HasDerivAtPoint g x (g' x)) (hg0 : ∀ x ∈ Ioo p q, g' x ≠ 0)
    (hhg : ∀ x ∈ Ioo p q, h (g x) = x) {x : ℝ} (hx : x ∈ Ioo p q) :
    HasDerivAtPoint h (g x) (1 / g' x) := by
  set η := min (x - p) (q - x) / 2 with hη_def
  have hm1 := min_le_left (x - p) (q - x)
  have hm2 := min_le_right (x - p) (q - x)
  have hη : 0 < η := by
    have := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2); rw [hη_def]; positivity
  refine Chapter12.theorem5' (I := Ioo p q) ordConnected_Ioo
    (fun y hy => Chapter09.theorem1 ⟨_, hg y hy⟩) ?_ hhg hη ?_ (hg x hx) (hg0 x hx)
  · intro a ha b hb hab; rw [← hhg a ha, ← hhg b hb, hab]
  · intro y hy; constructor <;> linarith [hy.1, hy.2]

/-- The integrands (1) and (2) of the text agree: if `h = g⁻¹` has derivative `h'`, then
`h'(u) = 1/g'(g⁻¹(u))` for `u = g(x)`. -/
theorem inverse_integrands_eq {g g' h h' : ℝ → ℝ} {p q : ℝ}
    (hg : ∀ x ∈ Ioo p q, HasDerivAtPoint g x (g' x)) (hg0 : ∀ x ∈ Ioo p q, g' x ≠ 0)
    (hhg : ∀ x ∈ Ioo p q, h (g x) = x)
    (hh' : ∀ x ∈ Ioo p q, HasDerivAtPoint h (g x) (h' (g x))) {x : ℝ} (hx : x ∈ Ioo p q) :
    h' (g x) = 1 / g' (h (g x)) := by
  rw [hhg x hx]
  exact (Bridge.to_hasDerivAt (hh' x hx)).unique
    (Bridge.to_hasDerivAt (inverse_deriv hg hg0 hhg hx))

/-- **Why "expressing `x` in terms of `u`" works** (primitives): with `u = g(x)`,
`x = g⁻¹(u)`, `dx = (g⁻¹)'(u) du`, if `F` is a primitive of `f(u) (g⁻¹)'(u)` then
`F ∘ g` is a primitive of `f ∘ g`, i.e. `∫ f(g(x)) dx = [∫ f(u)(g⁻¹)'(u) du]_{u = g(x)}`. -/
theorem inverse_substitution_primitive {f g g' h h' F : ℝ → ℝ} {p q : ℝ}
    (hg : ∀ x ∈ Ioo p q, HasDerivAtPoint g x (g' x)) (hg0 : ∀ x ∈ Ioo p q, g' x ≠ 0)
    (hhg : ∀ x ∈ Ioo p q, h (g x) = x)
    (hh' : ∀ x ∈ Ioo p q, HasDerivAtPoint h (g x) (h' (g x)))
    (hF : Primitive F (fun u => f u * h' u) (g '' Ioo p q)) :
    Primitive (fun x => F (g x)) (fun x => f (g x)) (Ioo p q) := fun x hx => by
  have e : h' (g x) = 1 / g' x := by
    have := inverse_integrands_eq hg hg0 hhg hh' hx; rwa [hhg x hx] at this
  have := Chapter10.theorem9 (hg x hx) (hF (g x) ⟨x, hx, rfl⟩)
  simp only [Function.comp_def] at this
  convert this using 1
  rw [e]; field_simp [hg0 x hx]

/-- **Why "expressing `x` in terms of `u`" works** (definite integrals):
`∫ₐᵇ f(g(x)) dx = ∫_{g(a)}^{g(b)} f(u) (g⁻¹)'(u) du`. -/
theorem inverse_substitution {f g g' h h' : ℝ → ℝ} {a b p q P Q : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo p q)
    (hg : ∀ x ∈ Ioo p q, HasDerivAtPoint g x (g' x)) (hg0 : ∀ x ∈ Ioo p q, g' x ≠ 0)
    (hhg : ∀ x ∈ Ioo p q, h (g x) = x)
    (hh' : ∀ x ∈ Ioo p q, HasDerivAtPoint h (g x) (h' (g x)))
    (hgI : ∀ x ∈ Icc a b, g x ∈ Ioo P Q) (hf : ∀ u ∈ Ioo P Q, ContinuousAtPoint f u)
    (hfh : ∀ u ∈ Ioo P Q, ContinuousAtPoint (fun u => f u * h' u) u) :
    integral (fun x => f (g x)) a b = integral (fun u => f u * h' u) (g a) (g b) := by
  have ha : g a ∈ Ioo P Q := hgI a ⟨le_rfl, hab.le⟩
  have hG : ∀ x ∈ Icc a b,
      HasDerivAtPoint (fun x => integral (fun u => f u * h' u) (g a) (g x)) x (f (g x)) := by
    intro x hx
    have e : h' (g x) = 1 / g' x := by
      have := inverse_integrands_eq hg hg0 hhg hh' (hsub hx); rwa [hhg x (hsub hx)] at this
    have := Chapter10.theorem9 (hg x (hsub hx)) (ftc_open hfh ha (hgI x hx))
    simp only [Function.comp_def] at this
    convert this using 1
    rw [e]; field_simp [hg0 x (hsub hx)]
  have hc : Chapter07.ContinuousOnIcc (fun x => f (g x)) a b := fun x hx =>
    Chapter06.theorem2 (Chapter09.theorem1 ⟨_, hg x (hsub hx)⟩) (hf _ (hgI x hx))
  rw [Chapter14.corollary hab hc hG]
  simp [integral_self]

/-- The concrete case `u = eˣ`, `x = log u`: `(log)'(eˣ) = 1/eˣ`, so the integrand
`(1+eˣ)/(1-eˣ)` becomes `(1+u)/(1-u) · 1/u`. -/
theorem ex_exp_inverse (x : ℝ) : HasDerivAtPoint Real.log (Real.exp x) (1 / Real.exp x) :=
  table_log _ (Real.exp_pos x)

/-! ## Trigonometric integrals -/

/-- The double-angle formulas: `cos 2x = cos² x - sin² x = 2cos² x - 1 = 1 - 2 sin² x`,
`sin² x = (1 - cos 2x)/2`, `cos² x = (1 + cos 2x)/2`. -/
theorem double_angle (x : ℝ) :
    Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 ∧
    Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 ∧ Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 ∧
    Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 ∧ Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
  have h1 := Real.cos_two_mul x
  have h2 := Real.sin_sq_add_cos_sq x
  refine ⟨by linarith, h1, by linarith, by linarith, by linarith⟩

/-- `sin⁴ x = 1/4 - (cos 2x)/2 + (cos² 2x)/4` and `cos² 2x = (1 + cos 4x)/2`. -/
theorem sin_four_expand (x : ℝ) :
    Real.sin x ^ 4 = 1 / 4 - Real.cos (2 * x) / 2 + Real.cos (2 * x) ^ 2 / 4 ∧
    Real.cos (2 * x) ^ 2 = (1 + Real.cos (4 * x)) / 2 := by
  obtain ⟨-, -, -, hs, -⟩ := double_angle x
  obtain ⟨-, -, -, -, hc⟩ := double_angle (2 * x)
  refine ⟨?_, by rw [hc]; ring_nf⟩
  rw [show Real.sin x ^ 4 = (Real.sin x ^ 2) ^ 2 by ring, hs]; ring

/-- `∫ sin⁴ x dx = 3x/8 - sin 2x/4 + sin 4x/32`. -/
theorem ex_sin_four : Primitive (fun x => 3 * x / 8 - Real.sin (2 * x) / 4 + Real.sin (4 * x) / 32)
    (fun x => Real.sin x ^ 4) univ :=
  prim fun x _ => by
    have := ((((hasDerivAt_id' x).const_mul 3).div_const 8).fun_sub
      ((((hasDerivAt_id' x).const_mul 2).sin).div_const 4)).fun_add
      ((((hasDerivAt_id' x).const_mul 4).sin).div_const 32)
    refine this.congr_deriv ?_
    obtain ⟨h1, h2⟩ := sin_four_expand x
    rw [h1, h2]; ring

/-- `∫ cos² 2x dx = ∫ (1 + cos 4x)/2 dx = x/2 + sin 4x/8`. -/
theorem ex_cos_sq_two : Primitive (fun x => x / 2 + Real.sin (4 * x) / 8)
    (fun x => Real.cos (2 * x) ^ 2) univ :=
  prim fun x _ => by
    have := ((hasDerivAt_id' x).div_const 2).fun_add
      ((((hasDerivAt_id' x).const_mul 4).sin).div_const 8)
    refine this.congr_deriv ?_
    rw [(sin_four_expand x).2]; ring

/-- **Odd power of `cos`:** `∫ sinⁿ x cos^{2k+1} x dx = ∫ sinⁿ x (1 - sin² x)ᵏ cos x dx
= ∑ⱼ (k choose j)(-1)ʲ sin^{n+2j+1} x/(n+2j+1)`. -/
theorem sin_pow_cos_odd (n k : ℕ) : Primitive
    (fun x => ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1) ^ j * Real.sin x ^ (n + 2 * j + 1) / (n + 2 * j + 1))
    (fun x => Real.sin x ^ n * Real.cos x ^ (2 * k + 1)) univ :=
  prim fun x _ => by
    have hterm : ∀ j ∈ Finset.range (k + 1), HasDerivAt
        (fun y => (k.choose j : ℝ) * (-1) ^ j * Real.sin y ^ (n + 2 * j + 1) / (n + 2 * j + 1))
        ((k.choose j : ℝ) * (-1) ^ j * (Real.sin x ^ (n + 2 * j) * Real.cos x)) x := by
      intro j _
      have := (((Real.hasDerivAt_sin x).fun_pow (n + 2 * j + 1)).const_mul
        ((k.choose j : ℝ) * (-1) ^ j)).div_const ((n : ℝ) + 2 * j + 1)
      refine this.congr_deriv ?_
      have : (n : ℝ) + 2 * j + 1 ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]; push_cast; field_simp
    refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
    have hc : Real.cos x ^ 2 = -Real.sin x ^ 2 + 1 := by linarith [Real.sin_sq_add_cos_sq x]
    rw [pow_succ, pow_mul, hc, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, pow_add, pow_mul]; simp only [one_pow, mul_one]; ring

/-- **Odd power of `sin`:** `∫ sin^{2k+1} x cosᵐ x dx = -∑ⱼ (k choose j)(-1)ʲ cos^{m+2j+1} x/(m+2j+1)`. -/
theorem sin_odd_cos_pow (m k : ℕ) : Primitive
    (fun x => -∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1) ^ j * Real.cos x ^ (m + 2 * j + 1) / (m + 2 * j + 1))
    (fun x => Real.sin x ^ (2 * k + 1) * Real.cos x ^ m) univ :=
  prim fun x _ => by
    have hterm : ∀ j ∈ Finset.range (k + 1), HasDerivAt
        (fun y => (k.choose j : ℝ) * (-1) ^ j * Real.cos y ^ (m + 2 * j + 1) / (m + 2 * j + 1))
        ((k.choose j : ℝ) * (-1) ^ j * (Real.cos x ^ (m + 2 * j) * -Real.sin x)) x := by
      intro j _
      have := (((Real.hasDerivAt_cos x).fun_pow (m + 2 * j + 1)).const_mul
        ((k.choose j : ℝ) * (-1) ^ j)).div_const ((m : ℝ) + 2 * j + 1)
      refine this.congr_deriv ?_
      have : (m : ℝ) + 2 * j + 1 ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]; push_cast; field_simp
    refine (HasDerivAt.fun_sum hterm).neg.congr_deriv ?_
    have hs : Real.sin x ^ 2 = -Real.cos x ^ 2 + 1 := by linarith [Real.sin_sq_add_cos_sq x]
    rw [pow_succ, pow_mul, hs, add_pow, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, pow_add, pow_mul]; simp only [one_pow, mul_one]; ring

/-- `∫ sin^{2k+1} x dx = ∫ sin x (1 - cos² x)ᵏ dx`. -/
theorem sin_odd (k : ℕ) : Primitive
    (fun x => -∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1) ^ j * Real.cos x ^ (2 * j + 1) / (2 * j + 1))
    (fun x => Real.sin x ^ (2 * k + 1)) univ :=
  primitive_eq_fun (primitive_congr (sin_odd_cos_pow 0 k) (g := fun x => Real.sin x ^ (2 * k + 1))
    (fun x _ => by simp)) (fun x => by simp)

/-- `∫ cos^{2k+1} x dx = ∫ cos x (1 - sin² x)ᵏ dx`. -/
theorem cos_odd (k : ℕ) : Primitive
    (fun x => ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1) ^ j * Real.sin x ^ (2 * j + 1) / (2 * j + 1))
    (fun x => Real.cos x ^ (2 * k + 1)) univ :=
  primitive_eq_fun (primitive_congr (sin_pow_cos_odd 0 k) (g := fun x => Real.cos x ^ (2 * k + 1))
    (fun x _ => by simp)) (fun x => by simp)

/-- The identities behind the odd case: `sin^{2k+1} x = sin x (1 - cos² x)ᵏ`. -/
theorem sin_odd_identity (k : ℕ) (x : ℝ) :
    Real.sin x ^ (2 * k + 1) = Real.sin x * (1 - Real.cos x ^ 2) ^ k := by
  rw [show 1 - Real.cos x ^ 2 = Real.sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]; ring

/-- **Both powers even:** `sin^{2a} x cos^{2b} x = ((1 - cos 2x)/2)ᵃ ((1 + cos 2x)/2)ᵇ`, a
polynomial in `cos 2x` of lower degree. -/
theorem sin_even_cos_even (a b : ℕ) (x : ℝ) :
    Real.sin x ^ (2 * a) * Real.cos x ^ (2 * b)
      = ((1 - Real.cos (2 * x)) / 2) ^ a * ((1 + Real.cos (2 * x)) / 2) ^ b := by
  obtain ⟨-, -, -, hs, hc⟩ := double_angle x
  rw [pow_mul, pow_mul, hs, hc]

/-- `∫ sec x dx = log(sec x + tan x)` (where `cos x > 0`). -/
theorem ex_sec : Primitive (fun x => Real.log (1 / Real.cos x + Real.tan x))
    (fun x => 1 / Real.cos x) {x | 0 < Real.cos x} :=
  prim fun x hx => by
    have hc : Real.cos x ≠ 0 := ne_of_gt hx
    have hs : 0 < 1 + Real.sin x := by
      have h1 := Real.neg_one_le_sin x
      rcases h1.lt_or_eq with h | h
      · linarith
      · have := Real.sin_sq_add_cos_sq x
        have hx' : 0 < Real.cos x := hx
        rw [← h] at this; nlinarith [mul_pos hx' hx']
    have hpos : 0 < 1 / Real.cos x + Real.tan x := by
      rw [Real.tan_eq_sin_div_cos, ← add_div]; exact div_pos (by linarith) hx
    have := (((hasDerivAt_const x (1 : ℝ)).fun_div (Real.hasDerivAt_cos x) hc).fun_add
      (Real.hasDerivAt_tan hc)).log (ne_of_gt hpos)
    refine this.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have : (1 + Real.sin x) ≠ 0 := ne_of_gt hs
    field_simp; ring

/-! ## Reduction formulas -/

/-- **Reduction formula for `sinⁿ`** (primitives): if `G` is a primitive of `sinⁿ⁻²`, then
`-(1/n) sinⁿ⁻¹ x cos x + ((n-1)/n) G` is a primitive of `sinⁿ` (here `n = m + 2`). -/
theorem reduction_sin {G : ℝ → ℝ} (m : ℕ) (hG : Primitive G (fun x => Real.sin x ^ m) univ) :
    Primitive (fun x => -(1 / ((m : ℝ) + 2)) * (Real.sin x ^ (m + 1) * Real.cos x)
        + ((m : ℝ) + 1) / ((m : ℝ) + 2) * G x) (fun x => Real.sin x ^ (m + 2)) univ :=
  prim fun x _ => by
    have hGx := Bridge.to_hasDerivAt (hG x trivial)
    have := ((((Real.hasDerivAt_sin x).fun_pow (m + 1)).fun_mul (Real.hasDerivAt_cos x)).const_mul
      (-(1 / ((m : ℝ) + 2)))).fun_add (hGx.const_mul (((m : ℝ) + 1) / ((m : ℝ) + 2)))
    refine this.congr_deriv ?_
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hc := Real.sin_sq_add_cos_sq x
    simp only [Nat.add_sub_cancel]; push_cast; field_simp
    linear_combination (-((m : ℝ) + 1) * Real.sin x ^ m) * hc

/-- **Reduction formula for `cosⁿ`** (primitives): if `G` is a primitive of `cosⁿ⁻²`, then
`(1/n) cosⁿ⁻¹ x sin x + ((n-1)/n) G` is a primitive of `cosⁿ` (here `n = m + 2`). -/
theorem reduction_cos {G : ℝ → ℝ} (m : ℕ) (hG : Primitive G (fun x => Real.cos x ^ m) univ) :
    Primitive (fun x => 1 / ((m : ℝ) + 2) * (Real.cos x ^ (m + 1) * Real.sin x)
        + ((m : ℝ) + 1) / ((m : ℝ) + 2) * G x) (fun x => Real.cos x ^ (m + 2)) univ :=
  prim fun x _ => by
    have hGx := Bridge.to_hasDerivAt (hG x trivial)
    have := ((((Real.hasDerivAt_cos x).fun_pow (m + 1)).fun_mul (Real.hasDerivAt_sin x)).const_mul
      (1 / ((m : ℝ) + 2))).fun_add (hGx.const_mul (((m : ℝ) + 1) / ((m : ℝ) + 2)))
    refine this.congr_deriv ?_
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    have hc := Real.sin_sq_add_cos_sq x
    simp only [Nat.add_sub_cancel]; push_cast; field_simp
    linear_combination (-((m : ℝ) + 1) * Real.cos x ^ m) * hc

/-- **Reduction formula for `1/(x²+1)ⁿ`** (primitives): if `G` is a primitive of
`1/(x²+1)ⁿ⁻¹`, then `(1/(2n-2)) x/(x²+1)ⁿ⁻¹ + ((2n-3)/(2n-2)) G` is a primitive of
`1/(x²+1)ⁿ` (here `n = m + 2`, so `2n - 2 = 2m + 2`, `2n - 3 = 2m + 1`). -/
theorem reduction_inv {G : ℝ → ℝ} (m : ℕ)
    (hG : Primitive G (fun x => 1 / (x ^ 2 + 1) ^ (m + 1)) univ) :
    Primitive (fun x => 1 / (2 * (m : ℝ) + 2) * (x / (x ^ 2 + 1) ^ (m + 1))
        + (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * G x) (fun x => 1 / (x ^ 2 + 1) ^ (m + 2)) univ :=
  prim fun x _ => by
    have hGx := Bridge.to_hasDerivAt (hG x trivial)
    have hQ : HasDerivAt (fun y => y ^ 2 + 1) (2 * x) x := by
      simpa using ((hasDerivAt_id' x).fun_pow 2).add_const 1
    have hQ0 : (x ^ 2 + 1) ≠ 0 := by positivity
    have := (((hasDerivAt_id' x).fun_div (hQ.fun_pow (m + 1)) (pow_ne_zero _ hQ0)).const_mul
      (1 / (2 * (m : ℝ) + 2))).fun_add (hGx.const_mul ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)))
    refine this.congr_deriv ?_
    have hm : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring

/-- **Reduction formula for `sinⁿ`** (definite integrals), proved by integration by parts
(Theorem 1 with `f = sinⁿ⁻¹`, `g = -cos`) and solving for `∫ sinⁿ`:
`∫ₐᵇ sinⁿ = -(1/n)[sinⁿ⁻¹ x cos x]ₐᵇ + ((n-1)/n) ∫ₐᵇ sinⁿ⁻²`. -/
theorem reduction_sin_integral (m : ℕ) {a b : ℝ} (hab : a < b) :
    integral (fun x => Real.sin x ^ (m + 2)) a b
      = -(1 / ((m : ℝ) + 2)) * (Real.sin b ^ (m + 1) * Real.cos b - Real.sin a ^ (m + 1) * Real.cos a)
        + ((m : ℝ) + 1) / ((m : ℝ) + 2) * integral (fun x => Real.sin x ^ m) a b := by
  have hp := theorem1 (f := fun x => Real.sin x ^ (m + 1))
    (f' := fun x => ((m : ℝ) + 1) * Real.sin x ^ m * Real.cos x)
    (g := fun x => -Real.cos x) (g' := Real.sin) hab
    (fun x _ => Bridge.of_hasDerivAt (((Real.hasDerivAt_sin x).fun_pow (m + 1)).congr_deriv
      (by simp only [Nat.add_sub_cancel]; push_cast; ring)))
    (fun x hx => table_sin x trivial)
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
  have e1 : (fun x => Real.sin x ^ (m + 1) * Real.sin x) = fun x => Real.sin x ^ (m + 2) := by
    funext x; ring
  have e2 : (fun x => ((m : ℝ) + 1) * Real.sin x ^ m * Real.cos x * -Real.cos x)
      = fun x => ((m : ℝ) + 1) * Real.sin x ^ (m + 2) - ((m : ℝ) + 1) * Real.sin x ^ m := by
    funext x; linear_combination (-((m : ℝ) + 1) * Real.sin x ^ m) * Real.sin_sq_add_cos_sq x
  rw [e1, e2, integral_sub_all (cont_of (by fun_prop)) (cont_of (by fun_prop)),
    integral_mul_all (cont_of (by fun_prop)), integral_mul_all (cont_of (by fun_prop))] at hp
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  linear_combination hp

/-- **Reduction formula for `cosⁿ`** (definite integrals), by integration by parts with
`f = cosⁿ⁻¹`, `g = sin`: `∫ₐᵇ cosⁿ = (1/n)[cosⁿ⁻¹ x sin x]ₐᵇ + ((n-1)/n) ∫ₐᵇ cosⁿ⁻²`. -/
theorem reduction_cos_integral (m : ℕ) {a b : ℝ} (hab : a < b) :
    integral (fun x => Real.cos x ^ (m + 2)) a b
      = 1 / ((m : ℝ) + 2) * (Real.cos b ^ (m + 1) * Real.sin b - Real.cos a ^ (m + 1) * Real.sin a)
        + ((m : ℝ) + 1) / ((m : ℝ) + 2) * integral (fun x => Real.cos x ^ m) a b := by
  have hp := theorem1 (f := fun x => Real.cos x ^ (m + 1))
    (f' := fun x => ((m : ℝ) + 1) * Real.cos x ^ m * -Real.sin x)
    (g := Real.sin) (g' := Real.cos) hab
    (fun x _ => Bridge.of_hasDerivAt (((Real.hasDerivAt_cos x).fun_pow (m + 1)).congr_deriv
      (by simp only [Nat.add_sub_cancel]; push_cast; ring)))
    (fun x hx => table_cos x trivial)
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
  have e1 : (fun x => Real.cos x ^ (m + 1) * Real.cos x) = fun x => Real.cos x ^ (m + 2) := by
    funext x; ring
  have e2 : (fun x => ((m : ℝ) + 1) * Real.cos x ^ m * -Real.sin x * Real.sin x)
      = fun x => ((m : ℝ) + 1) * Real.cos x ^ (m + 2) - ((m : ℝ) + 1) * Real.cos x ^ m := by
    funext x; linear_combination (-((m : ℝ) + 1) * Real.cos x ^ m) * Real.sin_sq_add_cos_sq x
  rw [e1, e2, integral_sub_all (cont_of (by fun_prop)) (cont_of (by fun_prop)),
    integral_mul_all (cont_of (by fun_prop)), integral_mul_all (cont_of (by fun_prop))] at hp
  have hm : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  linear_combination hp

/-- **Reduction formula for `1/(x²+1)ⁿ`** (definite integrals), by integration by parts with
`f(x) = 1/(x²+1)ⁿ⁻¹`, `g(x) = x`:
`∫ₐᵇ 1/(x²+1)ⁿ = (1/(2n-2)) [x/(x²+1)ⁿ⁻¹]ₐᵇ + ((2n-3)/(2n-2)) ∫ₐᵇ 1/(x²+1)ⁿ⁻¹` (`n = m+2`). -/
theorem reduction_inv_integral (m : ℕ) {a b : ℝ} (hab : a < b) :
    integral (fun x => 1 / (x ^ 2 + 1) ^ (m + 2)) a b
      = 1 / (2 * (m : ℝ) + 2) * (b / (b ^ 2 + 1) ^ (m + 1) - a / (a ^ 2 + 1) ^ (m + 1))
        + (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)
          * integral (fun x => 1 / (x ^ 2 + 1) ^ (m + 1)) a b := by
  have hQ0 : ∀ x : ℝ, x ^ 2 + 1 ≠ 0 := fun x => by positivity
  have hp := theorem1 (f := fun x => 1 / (x ^ 2 + 1) ^ (m + 1))
    (f' := fun x => -(2 * ((m : ℝ) + 1)) * x / (x ^ 2 + 1) ^ (m + 2))
    (g := fun x => x) (g' := fun _ => 1) hab
    (fun x _ => Bridge.of_hasDerivAt (by
      have hQ : HasDerivAt (fun y => y ^ 2 + 1) (2 * x) x := by
        simpa using ((hasDerivAt_id' x).fun_pow 2).add_const 1
      refine ((hasDerivAt_const x (1 : ℝ)).fun_div (hQ.fun_pow (m + 1))
        (pow_ne_zero _ (hQ0 x))).congr_deriv ?_
      have := hQ0 x
      simp only [Nat.add_sub_cancel]; push_cast; field_simp; ring))
    (fun x _ => Bridge.of_hasDerivAt (hasDerivAt_id' x))
    (fun x _ => Bridge.of_continuousAt
      ((Continuous.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (hQ0 x))).continuousAt))
    (fun x _ => Bridge.of_continuousAt continuousAt_const)
  have e1 : (fun x : ℝ => 1 / (x ^ 2 + 1) ^ (m + 1) * 1) = fun x => 1 / (x ^ 2 + 1) ^ (m + 1) := by
    funext x; ring
  have e2 : (fun x : ℝ => -(2 * ((m : ℝ) + 1)) * x / (x ^ 2 + 1) ^ (m + 2) * x)
      = fun x => (2 * ((m : ℝ) + 1)) * (1 / (x ^ 2 + 1) ^ (m + 2))
          - (2 * ((m : ℝ) + 1)) * (1 / (x ^ 2 + 1) ^ (m + 1)) := by
    funext x; have := hQ0 x; field_simp; ring
  have c1 : Cont (fun x : ℝ => 1 / (x ^ 2 + 1) ^ (m + 1)) :=
    cont_of (Continuous.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (hQ0 x)))
  have c2 : Cont (fun x : ℝ => 1 / (x ^ 2 + 1) ^ (m + 2)) :=
    cont_of (Continuous.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (hQ0 x)))
  have c1' : Cont (fun x : ℝ => (2 * ((m : ℝ) + 1)) * (1 / (x ^ 2 + 1) ^ (m + 1))) :=
    cont_of (continuous_const.mul
      (Continuous.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (hQ0 x))))
  have c2' : Cont (fun x : ℝ => (2 * ((m : ℝ) + 1)) * (1 / (x ^ 2 + 1) ^ (m + 2))) :=
    cont_of (continuous_const.mul
      (Continuous.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero _ (hQ0 x))))
  rw [e1, e2, integral_sub_all c2' c1', integral_mul_all c2, integral_mul_all c1] at hp
  have hm : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  have hB : b / (b ^ 2 + 1) ^ (m + 1) - a / (a ^ 2 + 1) ^ (m + 1)
      = 1 / (b ^ 2 + 1) ^ (m + 1) * b - 1 / (a ^ 2 + 1) ^ (m + 1) * a := by ring
  rw [hB]
  generalize integral (fun x => 1 / (x ^ 2 + 1) ^ (m + 2)) a b = I2 at hp ⊢
  generalize integral (fun x => 1 / (x ^ 2 + 1) ^ (m + 1)) a b = I1 at hp ⊢
  generalize 1 / (b ^ 2 + 1) ^ (m + 1) * b - 1 / (a ^ 2 + 1) ^ (m + 1) * a = B at hp ⊢
  have : I2 = (B + (2 * (m : ℝ) + 1) * I1) / (2 * (m : ℝ) + 2) := by
    rw [eq_div_iff hm]; linarith
  rw [this]; ring

/-! ## Rational functions -/

section Rational

open Polynomial

/-- The quadratic `x² + βx + γ`. -/
noncomputable def quad (β γ : ℝ) : ℝ[X] := X ^ 2 + C β * X + C γ

theorem quad_monic (β γ : ℝ) : (quad β γ).Monic := by unfold quad; monicity!

theorem quad_natDegree (β γ : ℝ) : (quad β γ).natDegree = 2 := by unfold quad; compute_degree!

theorem quad_eval (β γ x : ℝ) : (quad β γ).eval x = x ^ 2 + β * x + γ := by simp [quad]

/-- If `β² - 4γ < 0`, then `x² + βx + γ > 0` for all `x` (completing the square). -/
theorem quad_pos {β γ : ℝ} (h : β ^ 2 - 4 * γ < 0) (x : ℝ) : 0 < x ^ 2 + β * x + γ := by
  nlinarith [sq_nonneg (2 * x + β)]

/-- If `β² - 4γ ≥ 0` the quadratic factors into linear factors:
`x² + βx + γ = (x - (-β + √(β²-4γ))/2)(x - (-β - √(β²-4γ))/2)`. -/
theorem quad_factor {β γ : ℝ} (h : 0 ≤ β ^ 2 - 4 * γ) (x : ℝ) :
    x ^ 2 + β * x + γ = (x - (-β + √(β ^ 2 - 4 * γ)) / 2) * (x - (-β - √(β ^ 2 - 4 * γ)) / 2) := by
  have := Real.sq_sqrt h
  linear_combination (1 / 4 : ℝ) * this

theorem quad_irreducible {β γ : ℝ} (h : β ^ 2 - 4 * γ < 0) : Irreducible (quad β γ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quad_natDegree]; decide
  · intro x hx
    rw [IsRoot, quad_eval] at hx
    linarith [quad_pos h x]

/-- A monic irreducible real polynomial is `x - α` or `x² + βx + γ` with `β² - 4γ < 0`. -/
theorem monic_irreducible_cases {f : ℝ[X]} (hm : f.Monic) (hi : Irreducible f) :
    (∃ α, f = X - C α) ∨ (∃ β γ, β ^ 2 - 4 * γ < 0 ∧ f = quad β γ) := by
  have h2 := hi.natDegree_le_two
  have h0 : f.natDegree ≠ 0 := by
    intro h
    have : f = 1 := (Polynomial.Monic.natDegree_eq_zero hm).mp h
    exact hi.not_isUnit (this ▸ isUnit_one)
  have hlc : f.leadingCoeff = 1 := hm
  rcases (show f.natDegree = 1 ∨ f.natDegree = 2 by omega) with h1 | h1
  · left
    have e := eq_X_add_C_of_natDegree_le_one h1.le
    have c1 : f.coeff 1 = 1 := by rw [← h1]; exact hlc
    refine ⟨-f.coeff 0, ?_⟩
    rw [e, c1, C_neg]; simp [sub_eq_add_neg]
  · right
    have e := eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp h2)
    have c2 : f.coeff 2 = 1 := by rw [← h1]; exact hlc
    refine ⟨f.coeff 1, f.coeff 0, ?_, by rw [e, c2]; simp [quad]⟩
    by_contra hneg
    push_neg at hneg
    set β := f.coeff 1; set γ := f.coeff 0
    have hroot : f.IsRoot ((-β + √(β ^ 2 - 4 * γ)) / 2) := by
      rw [IsRoot, e, c2]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_mul]
      rw [quad_factor hneg]; ring
    have := degree_eq_one_of_irreducible_of_root hi hroot
    rw [degree_eq_natDegree hm.ne_zero, h1] at this
    exact absurd this (by decide)

/-- **Theorem (factorization of real polynomials).** Every monic polynomial
`q(x) = xᵐ + bₘ₋₁xᵐ⁻¹ + ⋯ + b₀` is a product of linear factors `x - αᵢ` and quadratic
factors `x² + βⱼx + γⱼ` with `βⱼ² - 4γⱼ < 0`; the number of linear factors plus twice the
number of quadratic factors is `m`.  (From the Fundamental Theorem of Algebra, via
Mathlib's `Irreducible.natDegree_le_two`.) -/
theorem factorization (q : ℝ[X]) (hq : q.Monic) :
    ∃ (A : Multiset ℝ) (B : Multiset (ℝ × ℝ)), (∀ b ∈ B, b.1 ^ 2 - 4 * b.2 < 0) ∧
      q = (A.map fun α => X - C α).prod * (B.map fun b => quad b.1 b.2).prod ∧
      Multiset.card A + 2 * Multiset.card B = q.natDegree := by
  classical
  have key : ∀ N : Multiset ℝ[X], (∀ f ∈ N, f.Monic ∧ Irreducible f) →
      ∃ (A : Multiset ℝ) (B : Multiset (ℝ × ℝ)), (∀ b ∈ B, b.1 ^ 2 - 4 * b.2 < 0) ∧
        N.prod = (A.map fun α => X - C α).prod * (B.map fun b => quad b.1 b.2).prod := by
    intro N
    induction N using Multiset.induction_on with
    | empty => intro _; exact ⟨0, 0, by simp, by simp⟩
    | cons f N ih =>
      intro hN
      obtain ⟨A, B, hB, hprod⟩ := ih fun g hg => hN g (Multiset.mem_cons_of_mem hg)
      obtain ⟨hfm, hfi⟩ := hN f (Multiset.mem_cons_self f N)
      rcases monic_irreducible_cases hfm hfi with ⟨α, rfl⟩ | ⟨β, γ, hd, rfl⟩
      · refine ⟨α ::ₘ A, B, hB, ?_⟩
        rw [Multiset.prod_cons, hprod, Multiset.map_cons, Multiset.prod_cons]; ring
      · refine ⟨A, (β, γ) ::ₘ B, ?_, ?_⟩
        · intro b hb
          rcases Multiset.mem_cons.mp hb with rfl | hb
          · exact hd
          · exact hB b hb
        · rw [Multiset.prod_cons, hprod, Multiset.map_cons, Multiset.prod_cons]; ring
  have hq0 : q ≠ 0 := hq.ne_zero
  obtain ⟨A, B, hB, hprod⟩ := key (UniqueFactorizationMonoid.normalizedFactors q) fun f hf => by
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have hn := UniqueFactorizationMonoid.normalize_normalized_factor f hf
    exact ⟨hn ▸ monic_normalize hi.ne_zero, hi⟩
  have hqe : q = (A.map fun α => X - C α).prod * (B.map fun b => quad b.1 b.2).prod := by
    rw [← hprod, UniqueFactorizationMonoid.prod_normalizedFactors_eq hq0, hq.normalize_eq_self]
  refine ⟨A, B, hB, hqe, ?_⟩
  have m1 : (A.map fun α => X - C α).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun α _ => monic_X_sub_C α
  have m2 : (B.map fun b => quad b.1 b.2).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun b _ => quad_monic b.1 b.2
  rw [hqe, m1.natDegree_mul m2, natDegree_multiset_prod_of_monic _ (fun f hf => by
      obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hf; exact monic_X_sub_C α),
    natDegree_multiset_prod_of_monic _ (fun f hf => by
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hf; exact quad_monic b.1 b.2)]
  simp [Multiset.map_map, quad_natDegree, mul_comm]

/-- **The factorization theorem with identical factors collected**: `q` is
`∏ (x - αᵢ)^{rᵢ} ∏ (x² + βⱼx + γⱼ)^{sⱼ}` with *distinct* `αᵢ`, distinct pairs `(βⱼ, γⱼ)`,
all `βⱼ² - 4γⱼ < 0`, all exponents positive and `∑ rᵢ + 2 ∑ sⱼ = m`. -/
theorem factorization_grouped (q : ℝ[X]) (hq : q.Monic) :
    ∃ (A : Finset ℝ) (r : ℝ → ℕ) (B : Finset (ℝ × ℝ)) (s : ℝ × ℝ → ℕ),
      (∀ α ∈ A, 0 < r α) ∧ (∀ b ∈ B, 0 < s b ∧ b.1 ^ 2 - 4 * b.2 < 0) ∧
      q = (∏ α ∈ A, (X - C α) ^ r α) * ∏ b ∈ B, quad b.1 b.2 ^ s b ∧
      ∑ α ∈ A, r α + 2 * ∑ b ∈ B, s b = q.natDegree := by
  classical
  obtain ⟨A, B, hB, hqe, hdeg⟩ := factorization q hq
  refine ⟨A.toFinset, fun α => A.count α, B.toFinset, fun b => B.count b,
    fun α hα => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hα),
    fun b hb => ⟨Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hb),
      hB b (Multiset.mem_toFinset.mp hb)⟩, ?_, ?_⟩
  · rw [hqe, Finset.prod_multiset_map_count, Finset.prod_multiset_map_count]
  · rw [Multiset.toFinset_sum_count_eq, Multiset.toFinset_sum_count_eq, hdeg]

/-- Distinct monic irreducible polynomials are coprime. -/
theorem coprime_of_monic_irreducible {f g : ℝ[X]} (hf : Irreducible f) (hg : Irreducible g)
    (hfm : f.Monic) (hgm : g.Monic) (hne : f ≠ g) : IsCoprime f g :=
  (hf.coprime_iff_not_dvd).mpr fun hdvd =>
    hne (eq_of_monic_of_associated hfm hgm (hf.associated_of_dvd hg hdvd))

/-- Reindexing `∑_{j<n} cⱼ/yⁿ⁻ʲ = ∑_{j<n} c_{n-1-j}/y^{j+1}`. -/
theorem sum_reflect (n : ℕ) (c : ℕ → ℝ) (y : ℝ) :
    ∑ j ∈ Finset.range n, c j / y ^ (n - j) = ∑ j ∈ Finset.range n, c (n - 1 - j) / y ^ (j + 1) := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [show n - (n - 1 - j) = j + 1 by omega]

theorem term_cancel (R G P : ℝ) (hG : G ≠ 0) (hP : P ≠ 0) {j n : ℕ} (hj : j < n) :
    R * G ^ j * P / (G ^ n * P) = R / G ^ (n - j) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + k := ⟨n - j, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add]; field_simp

/-- **Theorem (partial fraction decomposition)** — stated, but not proved, by Spivak.
If `deg p < deg q` where `q = ∏ (x - αᵢ)^{rᵢ} ∏ (x² + βⱼx + γⱼ)^{sⱼ}` (distinct factors,
`βⱼ² - 4γⱼ < 0`), then
`p(x)/q(x) = ∑ᵢ ∑_{k=1}^{rᵢ} aᵢₖ/(x - αᵢ)ᵏ + ∑ⱼ ∑_{k=1}^{sⱼ} (bⱼₖx + cⱼₖ)/(x² + βⱼx + γⱼ)ᵏ`
wherever `q(x) ≠ 0` (here the index `k` runs as `j + 1`, `j < rᵢ`). -/
theorem partial_fractions (p : ℝ[X]) (A : Finset ℝ) (r : ℝ → ℕ) (B : Finset (ℝ × ℝ))
    (s : ℝ × ℝ → ℕ) (hB : ∀ b ∈ B, b.1 ^ 2 - 4 * b.2 < 0)
    (hdeg : p.degree < ((∏ α ∈ A, (X - C α) ^ r α) * ∏ b ∈ B, quad b.1 b.2 ^ s b).degree) :
    ∃ (a : ℝ → ℕ → ℝ) (bb cc : ℝ × ℝ → ℕ → ℝ), ∀ x : ℝ, (∀ α ∈ A, x ≠ α) →
      p.eval x / ((∏ α ∈ A, (x - α) ^ r α) * ∏ b ∈ B, (x ^ 2 + b.1 * x + b.2) ^ s b)
        = ∑ α ∈ A, ∑ j ∈ Finset.range (r α), a α j / (x - α) ^ (j + 1)
          + ∑ b ∈ B, ∑ j ∈ Finset.range (s b),
              (bb b j * x + cc b j) / (x ^ 2 + b.1 * x + b.2) ^ (j + 1) := by
  classical
  set S : Finset (ℝ ⊕ (ℝ × ℝ)) := A.disjSum B
  set g : ℝ ⊕ (ℝ × ℝ) → ℝ[X] := Sum.elim (fun α => X - C α) (fun b => quad b.1 b.2)
  set n : ℝ ⊕ (ℝ × ℝ) → ℕ := Sum.elim r s
  have hirr : ∀ i ∈ S, Irreducible (g i) ∧ (g i).Monic := by
    intro i hi
    rcases i with α | b
    · exact ⟨irreducible_X_sub_C α, monic_X_sub_C α⟩
    · exact ⟨quad_irreducible (hB b (Finset.inr_mem_disjSum.mp hi)), quad_monic b.1 b.2⟩
  have hinj : ∀ i ∈ S, ∀ j ∈ S, g i = g j → i = j := by
    intro i _ j _ h
    rcases i with α | b <;> rcases j with α' | b'
    · have := congrArg (fun p => p.eval 0) h; simp [g] at this; rw [this]
    · have := congrArg natDegree h
      simp [g, quad_natDegree] at this
    · have := congrArg natDegree h
      simp [g, quad_natDegree] at this
    · have h1 := congrArg (fun p => p.coeff 1) h
      have h0 := congrArg (fun p => p.coeff 0) h
      simp [g, quad, coeff_X, coeff_C] at h1 h0
      rw [Prod.ext h1 h0]
  have hcop : (S : Set (ℝ ⊕ (ℝ × ℝ))).Pairwise fun i j => IsCoprime (g i) (g j) :=
    fun i hi j hj hij => coprime_of_monic_irreducible (hirr i hi).1 (hirr j hj).1 (hirr i hi).2
      (hirr j hj).2 fun h => hij (hinj i hi j hj h)
  obtain ⟨q, rr, hrr, hp⟩ :=
    eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (s := S) p (fun i hi => (hirr i hi).2) hcop n
  set Q := ∏ i ∈ S, g i ^ n i with hQ_def
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun i hi => (hirr i hi).2.pow _
  have hQeq : Q = (∏ α ∈ A, (X - C α) ^ r α) * ∏ b ∈ B, quad b.1 b.2 ^ s b := by
    rw [hQ_def, Finset.prod_disjSum]; rfl
  -- the remainder part has degree `< deg Q`
  set T := ∑ i ∈ S, ∑ j : Fin (n i), rr i j * g i ^ (j : ℕ) * ∏ k ∈ S.erase i, g k ^ n k
  have hQbot : ⊥ < Q.degree := by
    rw [bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hQm.ne_zero
  have hT : T.degree < Q.degree := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hQbot).mpr fun i hi => ?_)
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff hQbot).mpr fun j _ => ?_)
    by_cases hr0 : rr i j = 0
    · rw [hr0]; simpa using hQbot
    have hP : (∏ k ∈ S.erase i, g k ^ n k) ≠ 0 :=
      (monic_prod_of_monic _ _ fun k hk => (hirr k (Finset.mem_of_mem_erase hk)).2.pow _).ne_zero
    have hgi := (hirr i hi).2
    have hQi : Q = g i ^ n i * ∏ k ∈ S.erase i, g k ^ n k := (Finset.mul_prod_erase S _ hi).symm
    apply degree_lt_degree
    rw [hQi, natDegree_mul (pow_ne_zero _ hgi.ne_zero) hP,
      natDegree_mul (mul_ne_zero hr0 (pow_ne_zero _ hgi.ne_zero)) hP,
      natDegree_mul hr0 (pow_ne_zero _ hgi.ne_zero), natDegree_pow, natDegree_pow]
    have h1 := natDegree_lt_natDegree hr0 (hrr i hi j)
    have h2 : ((j : ℕ) + 1) * (g i).natDegree ≤ n i * (g i).natDegree :=
      Nat.mul_le_mul_right _ j.2
    nlinarith
  have hq0 : q = 0 := by
    by_contra hq0
    have h1 : Q.degree ≤ (q * Q).degree := by
      rw [mul_comm]; exact degree_le_mul_left Q hq0
    have h2 : (q * Q + T).degree = (q * Q).degree :=
      degree_add_eq_left_of_degree_lt (lt_of_lt_of_le hT h1)
    have : p.degree = (q * Q).degree := by rw [hp]; exact h2
    rw [← hQeq] at hdeg
    exact absurd (this ▸ hdeg) (not_lt.mpr h1)
  rw [hq0, zero_mul, zero_add] at hp
  -- the remainders
  set R : (ℝ ⊕ (ℝ × ℝ)) → ℕ → ℝ[X] := fun i j => if h : j < n i then rr i ⟨j, h⟩ else 0
  have hRdeg : ∀ i ∈ S, ∀ j, (R i j).degree < (g i).degree := by
    intro i hi j
    simp only [R]
    split_ifs with h
    · exact hrr i hi _
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact (hirr i hi).2.ne_zero
  refine ⟨fun α j => (R (Sum.inl α) (r α - 1 - j)).coeff 0,
    fun b j => (R (Sum.inr b) (s b - 1 - j)).coeff 1,
    fun b j => (R (Sum.inr b) (s b - 1 - j)).coeff 0, fun x hx => ?_⟩
  have hgx : ∀ i ∈ S, (g i).eval x ≠ 0 := by
    intro i hi
    rcases i with α | b
    · simp only [g, Sum.elim_inl, eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (hx α (Finset.inl_mem_disjSum.mp hi))
    · simp only [g, Sum.elim_inr, quad_eval]
      exact ne_of_gt (quad_pos (hB b (Finset.inr_mem_disjSum.mp hi)) x)
  have hden : (∏ α ∈ A, (x - α) ^ r α) * ∏ b ∈ B, (x ^ 2 + b.1 * x + b.2) ^ s b
      = ∏ i ∈ S, (g i).eval x ^ n i := by
    rw [Finset.prod_disjSum]; simp [g, n, quad_eval]
  rw [hden, hp, eval_finset_sum, Finset.sum_div]
  -- each summand
  have hterm : ∀ i ∈ S,
      (∑ j : Fin (n i), rr i j * g i ^ (j : ℕ) * ∏ k ∈ S.erase i, g k ^ n k).eval x
        / ∏ i ∈ S, (g i).eval x ^ n i
      = ∑ j ∈ Finset.range (n i), (R i (n i - 1 - j)).eval x / (g i).eval x ^ (j + 1) := by
    intro i hi
    refine Eq.trans ?_ (sum_reflect (n i) (fun j => (R i j).eval x) ((g i).eval x))
    rw [Finset.sum_range, eval_finset_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hRj : R i j = rr i j := by simp [R, j.2]
    show _ = (R i j).eval x / (g i).eval x ^ (n i - j)
    rw [hRj, ← Finset.mul_prod_erase S _ hi, eval_mul, eval_mul, eval_pow, eval_prod]
    simp only [eval_pow]
    exact term_cancel _ _ _ (hgx i hi)
      (Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero _ (hgx k (Finset.mem_of_mem_erase hk))) j.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_disjSum]
  simp only [n, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun j _ => ?_
    have hd := hRdeg (Sum.inl α) (Finset.inl_mem_disjSum.mpr hα) (r α - 1 - j)
    simp only [g, Sum.elim_inl, degree_X_sub_C] at hd
    have h0 : (R (Sum.inl α) (r α - 1 - j)).natDegree = 0 := by
      by_cases hR : R (Sum.inl α) (r α - 1 - j) = 0
      · rw [hR, natDegree_zero]
      · have := natDegree_lt_natDegree (q := X - C α) hR (by rwa [degree_X_sub_C])
        rw [natDegree_X_sub_C] at this; omega
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp [g, n]
  · refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun j _ => ?_
    have hd := hRdeg (Sum.inr b) (Finset.inr_mem_disjSum.mpr hb) (s b - 1 - j)
    have h1 : (R (Sum.inr b) (s b - 1 - j)).natDegree ≤ 1 := by
      by_cases hR : R (Sum.inr b) (s b - 1 - j) = 0
      · rw [hR, natDegree_zero]; omega
      · have := natDegree_lt_natDegree hR hd
        simp only [g, Sum.elim_inr, quad_natDegree] at this; omega
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
    simp [g, n, quad_eval]

/-- **Partial fractions for an arbitrary rational function** `p/q` with `q` monic and
`deg p < deg q`: combine the two theorems. -/
theorem partial_fractions_general (p q : ℝ[X]) (hq : q.Monic) (hdeg : p.degree < q.degree) :
    ∃ (A : Finset ℝ) (r : ℝ → ℕ) (B : Finset (ℝ × ℝ)) (s : ℝ × ℝ → ℕ)
      (a : ℝ → ℕ → ℝ) (bb cc : ℝ × ℝ → ℕ → ℝ),
      (∀ b ∈ B, b.1 ^ 2 - 4 * b.2 < 0) ∧
      q = (∏ α ∈ A, (X - C α) ^ r α) * ∏ b ∈ B, quad b.1 b.2 ^ s b ∧
      ∀ x : ℝ, q.eval x ≠ 0 →
        p.eval x / q.eval x
          = ∑ α ∈ A, ∑ j ∈ Finset.range (r α), a α j / (x - α) ^ (j + 1)
            + ∑ b ∈ B, ∑ j ∈ Finset.range (s b),
                (bb b j * x + cc b j) / (x ^ 2 + b.1 * x + b.2) ^ (j + 1) := by
  obtain ⟨A, r, B, s, hr, hs, hqe, -⟩ := factorization_grouped q hq
  obtain ⟨a, bb, cc, h⟩ := partial_fractions p A r B s (fun b hb => (hs b hb).2) (hqe ▸ hdeg)
  refine ⟨A, r, B, s, a, bb, cc, fun b hb => (hs b hb).2, hqe, fun x hx => ?_⟩
  have hqx : q.eval x = (∏ α ∈ A, (x - α) ^ r α) * ∏ b ∈ B, (x ^ 2 + b.1 * x + b.2) ^ s b := by
    conv_lhs => rw [hqe]
    simp [eval_prod, quad_eval]
  rw [hqx]
  refine h x fun α hα hxα => hx ?_
  rw [hqx, Finset.prod_eq_zero hα (by rw [hxα, sub_self, zero_pow (hr α hα).ne'])]
  exact zero_mul _

/-- **Reduction to `deg p < deg q`**: dividing, `p/q = (polynomial) + t/q` with
`deg t < deg q`. -/
theorem rational_division (p q : ℝ[X]) (hq : q.Monic) :
    ∃ s t : ℝ[X], t.degree < q.degree ∧
      ∀ x, q.eval x ≠ 0 → p.eval x / q.eval x = s.eval x + t.eval x / q.eval x := by
  refine ⟨p /ₘ q, p %ₘ q, degree_modByMonic_lt p hq, fun x hx => ?_⟩
  conv_lhs => rw [← modByMonic_add_div p q]
  rw [eval_add, eval_mul]; field_simp; ring

/-- Spivak's example of the division: `u²/(u-1) = u + 1 + 1/(u-1)`. -/
theorem ex_division {u : ℝ} (hu : u ≠ 1) : u ^ 2 / (u - 1) = u + 1 + 1 / (u - 1) := by
  have : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  field_simp; ring

end Rational

/-! ### Spivak's worked example of a partial fraction decomposition -/

/-- The numerator of Spivak's example, **as it must be** for the stated decomposition. -/
noncomputable def exNum (x : ℝ) : ℝ :=
  2 * x ^ 7 + 8 * x ^ 6 + 13 * x ^ 5 + 20 * x ^ 4 + 17 * x ^ 3 + 16 * x ^ 2 + 7 * x + 7

/-- The denominator `(x² + x + 1)² (x² + 2x + 2)(x - 1)²`. -/
noncomputable def exDen (x : ℝ) : ℝ := (x ^ 2 + x + 1) ^ 2 * (x ^ 2 + 2 * x + 2) * (x - 1) ^ 2

theorem ex_quad1_pos (x : ℝ) : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (2 * x + 1)]
theorem ex_quad2_pos (x : ℝ) : 0 < x ^ 2 + 2 * x + 2 := by nlinarith [sq_nonneg (x + 1)]

/-- The numerator over the common denominator, with `a = 1, b = 2, c = 1, d = 3,
e = f = g = 0, h = 1`, is exactly `exNum`. -/
theorem ex_numerator_identity (x : ℝ) :
    1 * (x - 1) * (x ^ 2 + 2 * x + 2) * (x ^ 2 + x + 1) ^ 2
      + 2 * (x ^ 2 + 2 * x + 2) * (x ^ 2 + x + 1) ^ 2
      + (1 * x + 3) * (x - 1) ^ 2 * (x ^ 2 + x + 1) ^ 2
      + (0 * x + 0) * (x - 1) ^ 2 * (x ^ 2 + 2 * x + 2) * (x ^ 2 + x + 1)
      + (0 * x + 1) * (x - 1) ^ 2 * (x ^ 2 + 2 * x + 2) = exNum x := by
  unfold exNum; ring

/-- **The "8 equations in 8 unknowns"** have the unique solution
`a = 1, b = 2, c = 1, d = 3, e = f = g = 0, h = 1`. -/
theorem ex_coefficients_unique (a b c d e f g h : ℝ)
    (H : ∀ x : ℝ, a * (x - 1) * (x ^ 2 + 2 * x + 2) * (x ^ 2 + x + 1) ^ 2
      + b * (x ^ 2 + 2 * x + 2) * (x ^ 2 + x + 1) ^ 2
      + (c * x + d) * (x - 1) ^ 2 * (x ^ 2 + x + 1) ^ 2
      + (e * x + f) * (x - 1) ^ 2 * (x ^ 2 + 2 * x + 2) * (x ^ 2 + x + 1)
      + (g * x + h) * (x - 1) ^ 2 * (x ^ 2 + 2 * x + 2) = exNum x) :
    a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 3 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 1 := by
  have h0 := H 0; have h1 := H 1; have h2 := H (-1); have h3 := H 2
  have h4 := H (-2); have h5 := H 3; have h6 := H (-3); have h7 := H 4
  simp only [exNum] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **The decomposition** (for `x ≠ 1`):
`exNum(x)/exDen(x) = 1/(x-1) + 2/(x-1)² + (x+3)/(x²+2x+2) + 1/(x²+x+1)²`.

**Correction to Spivak:** the text prints the numerator inconsistently — first as
`2x⁷ + 8x⁶ + 13x⁵ + 20x⁴ + 15x³ + 16x² + 7x + 10` and then as
`2x⁷ + 5x⁶ + 13x⁵ + 20x⁴ + 17x³ + 16x² + 7x + 7` — and once writes the common denominator
with `x² + 2x + 3` instead of `x² + 2x + 2`.  Multiplying out shows that the numerator
belonging to the stated decomposition (with `a = 1, …, h = 1`) is
`2x⁷ + 8x⁶ + 13x⁵ + 20x⁴ + 17x³ + 16x² + 7x + 7`; neither printed numerator works
(`ex_book_numerator_wrong`, `ex_book_numerator_wrong'`). -/
theorem ex_rational_decomp {x : ℝ} (hx : x ≠ 1) :
    exNum x / exDen x = 1 / (x - 1) + 2 / (x - 1) ^ 2 + (x + 3) / (x ^ 2 + 2 * x + 2)
      + 1 / (x ^ 2 + x + 1) ^ 2 := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h2 := (ex_quad1_pos x).ne'
  have h3 := (ex_quad2_pos x).ne'
  have h1' := pow_ne_zero 2 h1
  have h2' := pow_ne_zero 2 h2
  have hD : exDen x ≠ 0 := mul_ne_zero (mul_ne_zero h2' h3) h1'
  rw [div_add_div _ _ h1 h1', div_add_div _ _ (mul_ne_zero h1 h1') h3,
    div_add_div _ _ (mul_ne_zero (mul_ne_zero h1 h1') h3) h2',
    div_eq_div_iff hD (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h1') h3) h2')]
  unfold exNum exDen; ring

/-- The first numerator printed by Spivak does not give the stated decomposition. -/
theorem ex_book_numerator_wrong : ¬ ∀ x : ℝ, x ≠ 1 →
    (2 * x ^ 7 + 8 * x ^ 6 + 13 * x ^ 5 + 20 * x ^ 4 + 15 * x ^ 3 + 16 * x ^ 2 + 7 * x + 10)
      / exDen x = 1 / (x - 1) + 2 / (x - 1) ^ 2 + (x + 3) / (x ^ 2 + 2 * x + 2)
        + 1 / (x ^ 2 + x + 1) ^ 2 := by
  intro H; have := H 0 (by norm_num); simp only [exDen] at this; norm_num at this

/-- The second numerator printed by Spivak does not give the stated decomposition either. -/
theorem ex_book_numerator_wrong' : ¬ ∀ x : ℝ, x ≠ 1 →
    (2 * x ^ 7 + 5 * x ^ 6 + 13 * x ^ 5 + 20 * x ^ 4 + 17 * x ^ 3 + 16 * x ^ 2 + 7 * x + 7)
      / exDen x = 1 / (x - 1) + 2 / (x - 1) ^ 2 + (x + 3) / (x ^ 2 + 2 * x + 2)
        + 1 / (x ^ 2 + x + 1) ^ 2 := by
  intro H; have := H 2 (by norm_num); simp only [exDen] at this; norm_num at this

/-- `∫ dx/(x-1) = log(x-1)` (for `x > 1`). -/
theorem ex_piece1 : Primitive (fun x => Real.log (x - 1)) (fun x => 1 / (x - 1)) (Ioi 1) :=
  prim fun x hx => by
    have h : x - 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
    refine (((hasDerivAt_id' x).sub_const 1).log h).congr_deriv ?_; ring

/-- `∫ 2/(x-1)² dx = -2/(x-1)` (for `x ≠ 1`). -/
theorem ex_piece2 : Primitive (fun x => -2 / (x - 1)) (fun x => 2 / (x - 1) ^ 2) {x | x ≠ 1} :=
  prim fun x hx => by
    have h : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    refine ((hasDerivAt_const x (-2 : ℝ)).fun_div ((hasDerivAt_id' x).sub_const 1) h).congr_deriv ?_
    field_simp; ring

/-- **Completing the square:** `x² + x + 1 = (x + ½)² + ¾ = ¾[((x + ½)/√(3/4))² + 1]`. -/
theorem ex_complete_square (x : ℝ) :
    x ^ 2 + x + 1 = (x + 1 / 2) ^ 2 + 3 / 4 ∧
    x ^ 2 + x + 1 = 3 / 4 * (((x + 1 / 2) / √(3 / 4)) ^ 2 + 1) := by
  have hc : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hc0 : √(3 / 4 : ℝ) ≠ 0 := by positivity
  refine ⟨by ring, ?_⟩
  rw [div_pow, hc]; ring

/-- Hence `1/(x²+x+1)² = (16/9) · 1/(u² + 1)²` with `u = (x + ½)/√(3/4)`. -/
theorem ex_piece4_rewrite (x : ℝ) :
    1 / (x ^ 2 + x + 1) ^ 2 = 16 / 9 * (1 / (((x + 1 / 2) / √(3 / 4)) ^ 2 + 1) ^ 2) := by
  rw [(ex_complete_square x).2]
  have : ((x + 1 / 2) / √(3 / 4)) ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- The substitution `u = (x + ½)/√(3/4)`, `du = dx/√(3/4)` turns `∫ dx/(x²+x+1)²` into
`(16/9) √(3/4) ∫ du/(u²+1)²`: if `G` is a primitive of `1/(u²+1)²`, then
`(16/9) √(3/4) G((x + ½)/√(3/4))` is a primitive of `1/(x²+x+1)²`. -/
theorem ex_piece4_subst {G : ℝ → ℝ} (hG : Primitive G (fun u => 1 / (u ^ 2 + 1) ^ 2) univ) :
    Primitive (fun x => 16 / 9 * √(3 / 4) * G ((x + 1 / 2) / √(3 / 4)))
      (fun x => 1 / (x ^ 2 + x + 1) ^ 2) univ :=
  prim fun x _ => by
    have hc0 : √(3 / 4 : ℝ) ≠ 0 := by positivity
    have hGx := Bridge.to_hasDerivAt (hG ((x + 1 / 2) / √(3 / 4)) trivial)
    have := (hGx.comp x (((hasDerivAt_id' x).add_const (1 / 2)).div_const √(3 / 4))).const_mul
      (16 / 9 * √(3 / 4))
    refine this.congr_deriv ?_
    rw [ex_piece4_rewrite x]; field_simp

/-- By the third reduction formula (`n = 2`),
`∫ du/(u²+1)² = u/(2(u²+1)) + ½ arctan u`. -/
theorem ex_inv_sq_sq : Primitive (fun u => u / (2 * (u ^ 2 + 1)) + Real.arctan u / 2)
    (fun u => 1 / (u ^ 2 + 1) ^ 2) univ := by
  have := reduction_inv 0 (G := Real.arctan)
    (primitive_congr table_arctan (fun x _ => by ring))
  refine primitive_eq_fun (primitive_congr this (fun x _ => by ring)) (fun u => ?_)
  push_cast
  rw [show u / (2 * (u ^ 2 + 1)) = 1 / 2 * (u / (u ^ 2 + 1)) by rw [← div_div]; ring]; ring

/-- The primitive of the third piece, in closed form:
`∫ dx/(x²+x+1)² = (2x+1)/(3(x²+x+1)) + (8/9)√(3/4) arctan((x + ½)/√(3/4))`. -/
theorem ex_piece4 : Primitive
    (fun x => (2 * x + 1) / (3 * (x ^ 2 + x + 1))
      + 8 / 9 * √(3 / 4) * Real.arctan ((x + 1 / 2) / √(3 / 4)))
    (fun x => 1 / (x ^ 2 + x + 1) ^ 2) univ := by
  refine primitive_eq_fun (ex_piece4_subst ex_inv_sq_sq) (fun x => ?_)
  have hc : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hc0 : √(3 / 4 : ℝ) ≠ 0 := by positivity
  have hq := (ex_quad1_pos x).ne'
  have hu : ((x + 1 / 2) / √(3 / 4)) ^ 2 + 1 = 4 / 3 * (x ^ 2 + x + 1) := by
    rw [div_pow, hc]; ring
  rw [show (x + 1 / 2) / √(3 / 4) / (2 * (((x + 1 / 2) / √(3 / 4)) ^ 2 + 1))
      = (x + 1 / 2) / √(3 / 4) / (2 * (4 / 3 * (x ^ 2 + x + 1))) by rw [hu]]
  field_simp; ring

/-- `(x+3)/(x²+2x+2) = ½ (2x+2)/(x²+2x+2) + 2/((x+1)² + 1)`. -/
theorem ex_piece3_split (x : ℝ) :
    (x + 3) / (x ^ 2 + 2 * x + 2)
      = 1 / 2 * ((2 * x + 2) / (x ^ 2 + 2 * x + 2)) + 2 / ((x + 1) ^ 2 + 1) := by
  rw [show (x + 1) ^ 2 + 1 = x ^ 2 + 2 * x + 2 by ring]; ring

/-- `∫ (x+3)/(x²+2x+2) dx = ½ log(x² + 2x + 2) + 2 arctan(x + 1)`. -/
theorem ex_piece3 : Primitive
    (fun x => Real.log (x ^ 2 + 2 * x + 2) / 2 + 2 * Real.arctan (x + 1))
    (fun x => (x + 3) / (x ^ 2 + 2 * x + 2)) univ :=
  prim fun x _ => by
    have hq := (ex_quad2_pos x).ne'
    have hd : HasDerivAt (fun y => y ^ 2 + 2 * y + 2) (2 * x + 2) x := by
      have := (((hasDerivAt_id' x).fun_pow 2).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2
      refine this.congr_deriv ?_; push_cast; ring
    have := ((hd.log hq).div_const 2).fun_add
      ((((hasDerivAt_id' x).add_const 1).arctan).const_mul 2)
    refine this.congr_deriv ?_
    rw [ex_piece3_split x]
    have h2 : (x + 1) ^ 2 + 1 ≠ 0 := by positivity
    have h3 : 1 + (x + 1) ^ 2 ≠ 0 := by positivity
    field_simp; ring

/-- With the `n`-th power: `(x+3)/(x²+2x+2)ⁿ = ½(2x+2)/(x²+2x+2)ⁿ + 2/((x+1)²+1)ⁿ`; the first
term is integrated by the substitution `u = x² + 2x + 2` (here for `n = m + 2`) ... -/
theorem ex_piece3_pow_first (m : ℕ) : Primitive
    (fun x => -1 / (2 * ((m : ℝ) + 1) * (x ^ 2 + 2 * x + 2) ^ (m + 1)))
    (fun x => 1 / 2 * ((2 * x + 2) / (x ^ 2 + 2 * x + 2) ^ (m + 2))) univ :=
  prim fun x _ => by
    have hq := (ex_quad2_pos x).ne'
    have hd : HasDerivAt (fun y => y ^ 2 + 2 * y + 2) (2 * x + 2) x := by
      have := (((hasDerivAt_id' x).fun_pow 2).fun_add ((hasDerivAt_id' x).const_mul 2)).add_const 2
      refine this.congr_deriv ?_; push_cast; ring
    have := (hasDerivAt_const x (-1 : ℝ)).fun_div ((hd.fun_pow (m + 1)).const_mul
      (2 * ((m : ℝ) + 1))) (by positivity)
    refine this.congr_deriv ?_
    have hm : 2 * ((m : ℝ) + 1) * (x ^ 2 + 2 * x + 2) ^ (m + 1) ≠ 0 := by positivity
    rw [show (1 : ℝ) / 2 * ((2 * x + 2) / (x ^ 2 + 2 * x + 2) ^ (m + 2))
        = (2 * x + 2) / (2 * (x ^ 2 + 2 * x + 2) ^ (m + 2)) by rw [← div_div]; ring,
      div_eq_div_iff (pow_ne_zero 2 hm) (mul_ne_zero two_ne_zero (pow_ne_zero _ hq))]
    simp only [Nat.add_sub_cancel]; push_cast; ring

theorem ex_piece3_pow_split (n : ℕ) (x : ℝ) :
    (x + 3) / (x ^ 2 + 2 * x + 2) ^ n
      = 1 / 2 * ((2 * x + 2) / (x ^ 2 + 2 * x + 2) ^ n) + 2 / ((x + 1) ^ 2 + 1) ^ n := by
  rw [show (x + 1) ^ 2 + 1 = x ^ 2 + 2 * x + 2 by ring]; ring

/-- ... and the second by a reduction formula: if `G` is a primitive of `1/(u²+1)ⁿ` then
`2 G(x + 1)` is a primitive of `2/((x+1)²+1)ⁿ`. -/
theorem ex_piece3_pow_second (n : ℕ) {G : ℝ → ℝ}
    (hG : Primitive G (fun u => 1 / (u ^ 2 + 1) ^ n) univ) :
    Primitive (fun x => 2 * G (x + 1)) (fun x => 2 / ((x + 1) ^ 2 + 1) ^ n) univ :=
  prim fun x _ => by
    have hGx := Bridge.to_hasDerivAt (hG (x + 1) trivial)
    refine ((hGx.comp x ((hasDerivAt_id' x).add_const 1)).const_mul 2).congr_deriv ?_
    ring

/-- **The integral of Spivak's rational function** (on `x > 1`):
`∫ exNum/exDen = log(x-1) - 2/(x-1) + ½ log(x²+2x+2) + 2 arctan(x+1)
  + (2x+1)/(3(x²+x+1)) + (8/9)√(3/4) arctan((x+½)/√(3/4))`. -/
theorem ex_rational_primitive : Primitive
    (fun x => Real.log (x - 1) + -2 / (x - 1)
      + (Real.log (x ^ 2 + 2 * x + 2) / 2 + 2 * Real.arctan (x + 1))
      + ((2 * x + 1) / (3 * (x ^ 2 + x + 1))
        + 8 / 9 * √(3 / 4) * Real.arctan ((x + 1 / 2) / √(3 / 4))))
    (fun x => exNum x / exDen x) (Ioi 1) := by
  have hsub : Ioi (1 : ℝ) ⊆ {x | x ≠ 1} := fun x hx => ne_of_gt (mem_Ioi.mp hx)
  refine primitive_congr (primitive_add (primitive_add (primitive_add ex_piece1
    (primitive_mono ex_piece2 hsub)) (primitive_mono ex_piece3 (subset_univ _)))
    (primitive_mono ex_piece4 (subset_univ _))) (fun x hx => ?_)
  rw [ex_rational_decomp (ne_of_gt (mem_Ioi.mp hx))]


end Chapter19
end Spivak
