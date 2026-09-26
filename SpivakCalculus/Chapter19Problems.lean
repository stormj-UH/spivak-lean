/-
# Spivak, *Calculus*, Chapter 19: Problems 1–31

Problems of Chapter 19 (Integration in Elementary Terms), part 1; Problems 32–48 are in
`Chapter19ProblemsB.lean`.  Primitives are stated with `Primitive F f S` (Spivak's derivative,
`Chapter19.lean`); definite and improper integrals are Chapter 13's integral and Chapter 14's
improper integrals (`ImpTop`, `ImpLeft`, `ImpRight`, `ImpZeroTop`); lengths use the Chapter 13
appendix (`arcLength`, `curveLen`).

* Problems 1–11: the integration drill (algebra, substitutions, parts, trigonometric and
  hyperbolic substitutions, rational functions, potpourri, `t = tan(x/2)`), each answer as a
  primitive on its natural domain.
* Problems 12–24: `∫ sec` two ways, the constant of integration, `f(0)` from an integral,
  `∫ f⁻¹`, `∫ sin⁴` and its identity, reductions to non-elementary integrals, the elementary
  primitive of `eˣ/(e⁵ˣ + eˣ + 1)`, reduction formulas, `∫₁^{cosh x} √(t² - 1)`
  (with a **Correction to Spivak** for `x < 0`), `∫ f(a + b - x)`, the area of a circle.
* Problem 25: approximate identities `φₕ`, and `∫ h/(h² + x²) f(x) → πf(0)`.
* Problems 26–31: areas and lengths in polar and parametric form, reparametrization,
  the cycloid.
* Tools: the bridge between Spivak's integral and Mathlib's interval integral, and between
  Spivak's improper integrals and Mathlib's.
-/
import SpivakCalculus.Chapter19Text
import SpivakCalculus.Chapter14ProblemsB
import SpivakCalculus.Chapter13ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter19

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-- Clean up a derivative side goal: beta-reduce and unfold pointwise operations. -/
macro "pclean" : tactic => `(tactic| (try beta_reduce) <;> (try simp only [Pi.div_apply,
  Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, Pi.inv_apply,
  Pi.smul_apply, smul_eq_mul, id_eq]))

theorem p19_hd {F : ℝ → ℝ} {x d e : ℝ} (h : HasDerivAt F d x) (he : d = e) :
    HasDerivAtPoint F x e := he ▸ Bridge.of_hasDerivAt h

/-- Same, with the target value `e` to be proved equal to `d` (no beta issues). -/
theorem p19_hd' {F : ℝ → ℝ} {x d e : ℝ} (h : HasDerivAt F d x) (he : d = e) :
    HasDerivAtPoint F x e := he ▸ Bridge.of_hasDerivAt h

theorem p19_arcsin {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h1 : f x ≠ -1)
    (h2 : f x ≠ 1) : HasDerivAt (fun y => arcsin (f y)) (1 / √(1 - f x ^ 2) * f') x :=
  (hasDerivAt_arcsin h1 h2).comp x hf

theorem p19_arccos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h1 : f x ≠ -1)
    (h2 : f x ≠ 1) : HasDerivAt (fun y => arccos (f y)) (-(1 / √(1 - f x ^ 2)) * f') x :=
  (hasDerivAt_arccos h1 h2).comp x hf

theorem p19_tan {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h : cos (f x) ≠ 0) :
    HasDerivAt (fun y => tan (f y)) (1 / cos (f x) ^ 2 * f') x :=
  (hasDerivAt_tan h).comp x hf


/-! ## Problem 1 -/

/-- Problem 1(i): `∫ (⁵√x³ + ⁶√x)/√x dx = (10/11) x^{11/10} + (3/2) x^{2/3}` (`x > 0`). -/
theorem problem1_i : Primitive (fun x => 10 / 11 * x ^ ((11:ℝ) / 10) + 3 / 2 * x ^ ((2:ℝ) / 3))
    (fun x => (x ^ ((3:ℝ) / 5) + x ^ ((1:ℝ) / 6)) / √x) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  refine p19_hd (((hasDerivAt_rpow_const (p := (11:ℝ)/10) (Or.inl hx.ne')).const_mul (10/11)).add
    ((hasDerivAt_rpow_const (p := (2:ℝ)/3) (Or.inl hx.ne')).const_mul (3/2))) ?_
  pclean
  rw [Real.sqrt_eq_rpow, add_div, ← Real.rpow_sub hx, ← Real.rpow_sub hx]
  norm_num
  ring

/-- Problem 1(ii): `∫ dx/(√(x-1) + √(x+1)) = ((x+1)^{3/2} - (x-1)^{3/2})/3` (`x > 1`). -/
theorem problem1_ii : Primitive (fun x => ((x + 1) * √(x + 1) - (x - 1) * √(x - 1)) / 3)
    (fun x => 1 / (√(x - 1) + √(x + 1))) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have ha : 0 < √(x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < √(x - 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 := Real.sq_sqrt (show (0:ℝ) ≤ x + 1 by linarith)
  have hb2 := Real.sq_sqrt (show (0:ℝ) ≤ x - 1 by linarith)
  have h1 := ((hasDerivAt_id' x).add_const 1).mul (((hasDerivAt_id' x).add_const 1).sqrt
    (by simp; linarith))
  have h2 := ((hasDerivAt_id' x).sub_const 1).mul (((hasDerivAt_id' x).sub_const 1).sqrt
    (by simp; linarith))
  refine p19_hd ((h1.sub h2).div_const 3) ?_
  pclean
  set a := √(x + 1)
  set b := √(x - 1)
  have e1 : 1 * a + (x + 1) * (1 / (2 * a)) = 3 / 2 * a := by rw [← ha2]; field_simp; ring
  have e2 : 1 * b + (x - 1) * (1 / (2 * b)) = 3 / 2 * b := by rw [← hb2]; field_simp; ring
  have key : (a - b) * (b + a) = 2 := by linear_combination ha2 - hb2
  rw [e1, e2, eq_div_iff (by positivity)]
  linear_combination (1 / 2) * key

/-- Problem 1(iii): `∫ (eˣ + e²ˣ + e³ˣ)/e⁴ˣ dx = -e⁻³ˣ/3 - e⁻²ˣ/2 - e⁻ˣ`. -/
theorem problem1_iii : Primitive (fun x => -exp (-3 * x) / 3 - exp (-2 * x) / 2 - exp (-x))
    (fun x => (exp x + exp (2 * x) + exp (3 * x)) / exp (4 * x)) univ := fun x _ => by
  have h1 := (((hasDerivAt_id' x).const_mul (-3)).exp.neg).div_const 3
  have h2 := (((hasDerivAt_id' x).const_mul (-2)).exp).div_const 2
  have h3 := ((hasDerivAt_id' x).neg).exp
  refine p19_hd ((h1.sub h2).sub h3) ?_
  pclean
  have e1 : exp (-3 * x) * exp (4 * x) = exp x := by rw [← Real.exp_add]; ring_nf
  have e2 : exp (-2 * x) * exp (4 * x) = exp (2 * x) := by rw [← Real.exp_add]; ring_nf
  have e3 : exp (-x) * exp (4 * x) = exp (3 * x) := by rw [← Real.exp_add]; ring_nf
  rw [eq_div_iff (Real.exp_pos _).ne']
  linear_combination e1 + e2 + e3

/-- Problem 1(iv): `∫ aˣ/bˣ dx = (a/b)ˣ / log(a/b)` (`a, b > 0`, `a ≠ b`). -/
theorem problem1_iv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Primitive (fun x => (a / b) ^ x / Real.log (a / b)) (fun x => a ^ x / b ^ x) univ :=
  fun x _ => by
  have hl : Real.log (a / b) ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · exact absurd h (div_pos ha hb).ne'
    · exact hab (by field_simp at h; linarith)
    · linarith [div_pos ha hb]
  refine p19_hd ((Real.hasStrictDerivAt_const_rpow (div_pos ha hb) x).hasDerivAt.div_const _) ?_
  pclean
  rw [Real.div_rpow ha.le hb.le]
  field_simp

/-- Problem 1(v): `∫ tan² x dx = tan x - x` (where `cos x ≠ 0`). -/
theorem problem1_v : Primitive (fun x => tan x - x) (fun x => tan x ^ 2) {x | cos x ≠ 0} :=
  fun x hx => by
  have hx : cos x ≠ 0 := hx
  refine p19_hd ((hasDerivAt_tan hx).sub (hasDerivAt_id' x)) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq x

/-- Problem 1(vi): `∫ dx/(a² + x²) = (1/a) arctan(x/a)` (`a ≠ 0`). -/
theorem problem1_vi {a : ℝ} (ha : a ≠ 0) :
    Primitive (fun x => arctan (x / a) / a) (fun x => 1 / (a ^ 2 + x ^ 2)) univ := fun x _ => by
  refine p19_hd (((hasDerivAt_id' x).div_const a).arctan.div_const a) ?_
  pclean
  have : a ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp

/-- Problem 1(vi), read with a radical: `∫ dx/√(a² + x²) = log(x + √(a² + x²))` (`a ≠ 0`). -/
theorem problem1_vi' {a : ℝ} (ha : a ≠ 0) :
    Primitive (fun x => Real.log (x + √(a ^ 2 + x ^ 2))) (fun x => 1 / √(a ^ 2 + x ^ 2)) univ :=
  fun x _ => by
  have hp : 0 < a ^ 2 + x ^ 2 := by positivity
  have hs : 0 < √(a ^ 2 + x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hlt : |x| < √(a ^ 2 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := pow_pos (abs_pos.mpr ha) 2; simp at this; linarith)
  have hpos : 0 < x + √(a ^ 2 + x ^ 2) := by linarith [neg_abs_le x]
  have hd := ((hasDerivAt_id' x).add ((((hasDerivAt_pow 2 x).const_add (a ^ 2)).sqrt
    hp.ne'))).log hpos.ne'
  refine p19_hd hd ?_
  pclean
  set s := √(a ^ 2 + x ^ 2)
  have hxs : x + s ≠ 0 := by simp only [s]; linarith
  norm_num
  field_simp
  ring

/-- Problem 1(vii): `∫ dx/√(a² - x²) = arcsin(x/a)` (`a > 0`, `|x| < a`). -/
theorem problem1_vii {a : ℝ} (ha : 0 < a) :
    Primitive (fun x => arcsin (x / a)) (fun x => 1 / √(a ^ 2 - x ^ 2)) (Ioo (-a) a) :=
  fun x hx => by
  have h1 : x / a ≠ -1 := by
    intro h; field_simp at h; linarith [hx.1]
  have h2 : x / a ≠ 1 := by
    intro h; field_simp at h; linarith [hx.2]
  refine p19_hd (p19_arcsin ((hasDerivAt_id' x).div_const a) h1 h2) ?_
  pclean
  have hp : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have : 1 - (x / a) ^ 2 = (a ^ 2 - x ^ 2) / a ^ 2 := by field_simp
  rw [this, Real.sqrt_div hp.le, Real.sqrt_sq ha.le]
  have := Real.sqrt_pos.mpr hp
  field_simp

/-- Problem 1(vii), read without a radical: `∫ dx/(a² - x²) = (1/2a) log|(a+x)/(a-x)|`. -/
theorem problem1_vii' {a : ℝ} (ha : a ≠ 0) :
    Primitive (fun x => Real.log |(a + x) / (a - x)| / (2 * a)) (fun x => 1 / (a ^ 2 - x ^ 2))
      {x | x ≠ a ∧ x ≠ -a} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : a + x ≠ 0 := fun h => hx.2 (by linarith)
  have h2 : a - x ≠ 0 := fun h => hx.1 (by linarith)
  have hd := (((hasDerivAt_id' x).const_add a).div ((hasDerivAt_id' x).const_sub a) h2).log
    (div_ne_zero h1 h2)
  refine p19_hd (hd.div_const (2 * a)) ?_
  pclean
  have : a ^ 2 - x ^ 2 = (a + x) * (a - x) := by ring
  rw [this]
  field_simp
  ring

/-- Problem 1(viii): `∫ dx/(1 + sin x) = tan x - sec x` (where `cos x ≠ 0`). -/
theorem problem1_viii : Primitive (fun x => tan x - 1 / cos x) (fun x => 1 / (1 + sin x))
    {x | cos x ≠ 0} := fun x hx => by
  have hx : cos x ≠ 0 := hx
  have hs : 1 + sin x ≠ 0 := by
    intro h
    have : sin x = -1 := by linarith
    have := Real.sin_sq_add_cos_sq x
    rw [‹sin x = -1›] at this
    exact hx (by nlinarith)
  have hsec : HasDerivAt (fun y => 1 / cos y) (sin x / cos x ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cos x) hx
    exact this.congr_deriv (by ring)
  refine p19_hd ((hasDerivAt_tan hx).sub hsec) ?_
  pclean
  field_simp
  linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq x

/-- Problem 1(ix): `∫ (8x² + 6x + 4)/(x + 1) dx = 4x² - 2x + 6 log|x + 1|`. -/
theorem problem1_ix : Primitive (fun x => 4 * x ^ 2 - 2 * x + 6 * Real.log |x + 1|)
    (fun x => (8 * x ^ 2 + 6 * x + 4) / (x + 1)) {x | x ≠ -1} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : x + 1 ≠ 0 := fun h => hx (by linarith)
  have hd := (((hasDerivAt_pow 2 x).const_mul 4).sub ((hasDerivAt_id' x).const_mul 2)).add
    (((hasDerivAt_id' x).add_const 1).log h1 |>.const_mul 6)
  refine p19_hd hd ?_
  pclean
  push_cast
  field_simp
  ring

/-- Problem 1(x): `∫ dx/√(2x - x²) = arcsin(x - 1)` (`0 < x < 2`). -/
theorem problem1_x : Primitive (fun x => arcsin (x - 1)) (fun x => 1 / √(2 * x - x ^ 2))
    (Ioo 0 2) := fun x hx => by
  refine p19_hd (p19_arcsin ((hasDerivAt_id' x).sub_const 1) (by linarith [hx.1])
    (by linarith [hx.2])) ?_
  pclean
  have : 1 - (x - 1) ^ 2 = 2 * x - x ^ 2 := by ring
  rw [this, mul_one]

/-- Problem 1(x), read without a radical: `∫ dx/(2x - x²) = (1/2) log|x/(2 - x)|`. -/
theorem problem1_x' : Primitive (fun x => Real.log |x / (2 - x)| / 2) (fun x => 1 / (2 * x - x ^ 2))
    {x | x ≠ 0 ∧ x ≠ 2} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : x ≠ 0 := hx.1
  have h2 : 2 - x ≠ 0 := fun h => hx.2 (by linarith)
  have hd := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 2) h2).log (div_ne_zero h1 h2)
  refine p19_hd (hd.div_const 2) ?_
  pclean
  have : 2 * x - x ^ 2 = x * (2 - x) := by ring
  rw [this]
  field_simp
  ring

/-! ## Problem 2 -/

/-- Problem 2(i): `∫ eˣ sin eˣ dx = -cos eˣ`. -/
theorem problem2_i : Primitive (fun x => -cos (exp x)) (fun x => exp x * sin (exp x)) univ :=
  fun x _ => p19_hd ((hasDerivAt_exp x).cos.neg) (by pclean; ring)

/-- Problem 2(ii): `∫ x e^{-x²} dx = -e^{-x²}/2`. -/
theorem problem2_ii : Primitive (fun x => -exp (-x ^ 2) / 2) (fun x => x * exp (-x ^ 2)) univ :=
  fun x _ => p19_hd (((hasDerivAt_pow 2 x)).neg.exp.neg.div_const 2) (by pclean; push_cast; ring)

/-- Problem 2(iii): `∫ (log x)/x dx = (log x)²/2` (`x > 0`). -/
theorem problem2_iii : Primitive (fun x => Real.log x ^ 2 / 2) (fun x => Real.log x / x) (Ioi 0) :=
  fun x hx => p19_hd (((Real.hasDerivAt_log (ne_of_gt hx)).pow 2).div_const 2)
    (by pclean; push_cast; field_simp)

/-- Problem 2(iv): `∫ eˣ dx/(e²ˣ + 2eˣ + 1) = -1/(eˣ + 1)`. -/
theorem problem2_iv : Primitive (fun x => -1 / (exp x + 1))
    (fun x => exp x / (exp (2 * x) + 2 * exp x + 1)) univ := fun x _ => by
  have hp : exp x + 1 ≠ 0 := by positivity
  refine p19_hd ((hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_exp x).add_const 1) hp) ?_
  pclean
  have : exp (2 * x) = exp x ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [this]
  have : exp x ^ 2 + 2 * exp x + 1 = (exp x + 1) ^ 2 := by ring
  rw [this]
  field_simp
  ring

/-- Problem 2(v): `∫ e^{eˣ} eˣ dx = e^{eˣ}`. -/
theorem problem2_v : Primitive (fun x => exp (exp x)) (fun x => exp (exp x) * exp x) univ :=
  fun x _ => p19_hd (hasDerivAt_exp x).exp rfl

/-- Problem 2(vi): `∫ x dx/√(1 - x⁴) = (1/2) arcsin x²` (`|x| < 1`). -/
theorem problem2_vi : Primitive (fun x => arcsin (x ^ 2) / 2) (fun x => x / √(1 - x ^ 4))
    (Ioo (-1) 1) := fun x hx => by
  have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  refine p19_hd ((p19_arcsin ((hasDerivAt_pow 2 x)) (by nlinarith [sq_nonneg x])
    hx2.ne).div_const 2) ?_
  pclean
  have : 1 - (x ^ 2) ^ 2 = 1 - x ^ 4 := by ring
  rw [this]
  push_cast
  ring

/-- Problem 2(vii): `∫ e^{√x}/√x dx = 2e^{√x}` (`x > 0`). -/
theorem problem2_vii : Primitive (fun x => 2 * exp (√x)) (fun x => exp (√x) / √x) (Ioi 0) :=
  fun x hx => by
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  refine p19_hd (((hasDerivAt_id' x).sqrt (ne_of_gt hx)).exp.const_mul 2) ?_
  pclean
  field_simp

/-- Problem 2(viii): `∫ x√(1 - x²) dx = -(1 - x²)^{3/2}/3` (`|x| < 1`). -/
theorem problem2_viii : Primitive (fun x => -((1 - x ^ 2) * √(1 - x ^ 2)) / 3)
    (fun x => x * √(1 - x ^ 2)) (Ioo (-1) 1) := fun x hx => by
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have h := (((hasDerivAt_pow 2 x)).const_sub 1)
  refine p19_hd ((h.mul (h.sqrt hp.ne')).neg.div_const 3) ?_
  pclean
  field_simp
  push_cast
  linear_combination (-(2:ℝ) * x) * hs2

/-- Problem 2(ix): `∫ log(cos x) tan x dx = -(log cos x)²/2` (where `cos x ≠ 0`; `log` is
`log |·|`). -/
theorem problem2_ix : Primitive (fun x => -(Real.log (cos x)) ^ 2 / 2)
    (fun x => Real.log (cos x) * tan x) {x | cos x ≠ 0} := fun x hx => by
  have hx : cos x ≠ 0 := hx
  refine p19_hd ((((hasDerivAt_cos x).log hx).pow 2).neg.div_const 2) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  push_cast
  field_simp

/-- Problem 2(x): `∫ log(log x)/(x log x) dx = (log log x)²/2` (`x > 1`). -/
theorem problem2_x : Primitive (fun x => Real.log (Real.log x) ^ 2 / 2)
    (fun x => Real.log (Real.log x) / (x * Real.log x)) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hl : 0 < Real.log x := Real.log_pos hx
  refine p19_hd ((((Real.hasDerivAt_log (by linarith)).log hl.ne').pow 2).div_const 2) ?_
  pclean
  push_cast
  field_simp

/-! ## Problem 3 -/

/-- Problem 3(i): `∫ x² eˣ dx = eˣ(x² - 2x + 2)`. -/
theorem problem3_i : Primitive (fun x => exp x * (x ^ 2 - 2 * x + 2)) (fun x => x ^ 2 * exp x)
    univ := fun x _ =>
  p19_hd ((hasDerivAt_exp x).mul ((((hasDerivAt_pow 2 x)).sub
    ((hasDerivAt_id' x).const_mul 2)).add_const 2)) (by pclean; push_cast; ring)

/-- Problem 3(ii): `∫ x³ e^{x²} dx = e^{x²}(x² - 1)/2`. -/
theorem problem3_ii : Primitive (fun x => exp (x ^ 2) * (x ^ 2 - 1) / 2)
    (fun x => x ^ 3 * exp (x ^ 2)) univ := fun x _ =>
  p19_hd ((((hasDerivAt_pow 2 x)).exp.mul (((hasDerivAt_pow 2 x)).sub_const 1)).div_const 2)
    (by pclean; push_cast; ring)

/-- Problem 3(iii): `∫ e^{ax} sin bx dx = e^{ax}(a sin bx - b cos bx)/(a² + b²)`
(`a² + b² ≠ 0`). -/
theorem problem3_iii {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    Primitive (fun x => exp (a * x) * (a * sin (b * x) - b * cos (b * x)) / (a ^ 2 + b ^ 2))
      (fun x => exp (a * x) * sin (b * x)) univ := fun x _ => by
  have h1 := ((hasDerivAt_id' x).const_mul a).exp
  have h2 := (((hasDerivAt_id' x).const_mul b).sin.const_mul a).sub
    (((hasDerivAt_id' x).const_mul b).cos.const_mul b)
  refine p19_hd ((h1.mul h2).div_const _) ?_
  pclean
  field_simp
  ring

/-- Problem 3(iv): `∫ x² sin x dx = -x² cos x + 2x sin x + 2 cos x`. -/
theorem problem3_iv : Primitive (fun x => -x ^ 2 * cos x + 2 * x * sin x + 2 * cos x)
    (fun x => x ^ 2 * sin x) univ := fun x _ => by
  have h1 := (((hasDerivAt_pow 2 x)).neg).mul (hasDerivAt_cos x)
  have h2 := ((hasDerivAt_id' x).const_mul 2).mul (hasDerivAt_sin x)
  have h3 := (hasDerivAt_cos x).const_mul 2
  exact p19_hd ((h1.add h2).add h3) (by pclean; push_cast; ring)

/-- Problem 3(v): `∫ (log x)³ dx = x((log x)³ - 3(log x)² + 6 log x - 6)` (`x > 0`). -/
theorem problem3_v : Primitive
    (fun x => x * (Real.log x ^ 3 - 3 * Real.log x ^ 2 + 6 * Real.log x - 6))
    (fun x => Real.log x ^ 3) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hl := Real.hasDerivAt_log hx.ne'
  refine p19_hd ((hasDerivAt_id' x).mul ((((hl.pow 3).sub ((hl.pow 2).const_mul 3)).add
    (hl.const_mul 6)).sub_const 6)) ?_
  pclean
  push_cast
  field_simp
  ring

/-- Problem 3(vi): `∫ log(log x)/x dx = log x · log(log x) - log x` (`x > 1`). -/
theorem problem3_vi : Primitive (fun x => Real.log x * Real.log (Real.log x) - Real.log x)
    (fun x => Real.log (Real.log x) / x) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hlp : 0 < Real.log x := Real.log_pos hx
  have hl := Real.hasDerivAt_log (show x ≠ 0 by linarith)
  refine p19_hd ((hl.mul (hl.log hlp.ne')).sub hl) ?_
  pclean
  field_simp
  ring

/-- Problem 3(vii): `∫ sec³ x dx = (sec x tan x + log|sec x + tan x|)/2` (where `cos x ≠ 0`). -/
theorem problem3_vii : Primitive
    (fun x => (1 / cos x * tan x + Real.log |1 / cos x + tan x|) / 2)
    (fun x => (1 / cos x) ^ 3) {x | cos x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hx : cos x ≠ 0 := hx
  have hsc := Real.sin_sq_add_cos_sq x
  have hsec : HasDerivAt (fun y => 1 / cos y) (sin x / cos x ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cos x) hx
    exact this.congr_deriv (by ring)
  have hs1 : 1 + sin x ≠ 0 := by
    intro h
    have : sin x = -1 := by linarith
    rw [this] at hsc; exact hx (by nlinarith)
  have hne : 1 / cos x + tan x ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos, ← add_div]; exact div_ne_zero hs1 hx
  have hd := ((hsec.mul (hasDerivAt_tan hx)).add ((hsec.add (hasDerivAt_tan hx)).log hne)).div_const 2
  refine p19_hd hd ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination (sin x + 1) * hsc

/-- Problem 3(viii): `∫ cos(log x) dx = x(cos(log x) + sin(log x))/2` (`x > 0`). -/
theorem problem3_viii : Primitive (fun x => x * (cos (Real.log x) + sin (Real.log x)) / 2)
    (fun x => cos (Real.log x)) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hl := Real.hasDerivAt_log hx.ne'
  refine p19_hd (((hasDerivAt_id' x).mul (hl.cos.add hl.sin)).div_const 2) ?_
  pclean
  field_simp
  ring

/-- Problem 3(ix): `∫ √x log x dx = (2/3)x^{3/2} log x - (4/9)x^{3/2}` (`x > 0`). -/
theorem problem3_ix : Primitive (fun x => 2 / 3 * (x * √x) * Real.log x - 4 / 9 * (x * √x))
    (fun x => √x * Real.log x) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hs2 := Real.sq_sqrt hx.le
  have h32 := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sqrt hx.ne')
  refine p19_hd (((h32.const_mul (2/3)).mul (Real.hasDerivAt_log hx.ne')).sub (h32.const_mul (4/9))) ?_
  pclean
  field_simp
  linear_combination (12 - 18 * Real.log x) * hs2

/-- Problem 3(x): `∫ x (log x)² dx = (x²/2)((log x)² - log x + 1/2)` (`x > 0`). -/
theorem problem3_x : Primitive (fun x => x ^ 2 / 2 * (Real.log x ^ 2 - Real.log x + 1 / 2))
    (fun x => x * Real.log x ^ 2) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hl := Real.hasDerivAt_log hx.ne'
  refine p19_hd ((((hasDerivAt_pow 2 x)).div_const 2).mul (((hl.pow 2).sub hl).add_const _)) ?_
  pclean
  push_cast
  field_simp
  ring

/-! ## Problem 4: trigonometric substitutions -/

/-- Problem 4(i): `∫ dx/√(1 - x²) = arcsin x` (`|x| < 1`). -/
theorem problem4_i : Primitive arcsin (fun x => 1 / √(1 - x ^ 2)) (Ioo (-1) 1) := table_arcsin

/-- Problem 4(i), the substitution `x = sin u`: for `|u| < π/2` the new integrand
`(1/√(1 - sin² u)) · cos u` is `1`, so the integral is `u = arcsin x`. -/
theorem problem4_i_subst {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    1 / √(1 - sin u ^ 2) * cos u = 1 := by
  have hc : 0 < cos u := Real.cos_pos_of_mem_Ioo hu
  rw [show 1 - sin u ^ 2 = cos u ^ 2 by linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq u,
    Real.sqrt_sq hc.le]
  field_simp

/-- Problem 4(ii): `∫ dx/√(1 + x²) = log(x + √(1 + x²))`. -/
theorem problem4_ii : Primitive (fun x => Real.log (x + √(1 + x ^ 2))) (fun x => 1 / √(1 + x ^ 2))
    univ := by
  simpa using problem1_vi' (a := 1) one_ne_zero

/-- Problem 4(ii), the substitution `x = tan u`: for `|u| < π/2`,
`(1/√(1 + tan² u)) · sec² u = sec u`. -/
theorem problem4_ii_subst {u : ℝ} (hu : u ∈ Ioo (-(π / 2)) (π / 2)) :
    1 / √(1 + tan u ^ 2) * (1 / cos u ^ 2) = 1 / cos u := by
  have hc : 0 < cos u := Real.cos_pos_of_mem_Ioo hu
  rw [show 1 + tan u ^ 2 = (1 / cos u) ^ 2 by
    rw [Real.tan_eq_sin_div_cos]; field_simp; linear_combination Real.sin_sq_add_cos_sq u,
    Real.sqrt_sq (by positivity)]
  field_simp

/-- Problem 4(iii): `∫ dx/√(x² - 1) = log(x + √(x² - 1))` (`x > 1`). -/
theorem problem4_iii : Primitive (fun x => Real.log (x + √(x ^ 2 - 1)))
    (fun x => 1 / √(x ^ 2 - 1)) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have hs : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr hp
  have hpos : 0 < x + √(x ^ 2 - 1) := by linarith
  refine p19_hd ((hasDerivAt_id' x).add (((hasDerivAt_pow 2 x).sub_const 1).sqrt hp.ne')
    |>.log hpos.ne') ?_
  pclean
  set s := √(x ^ 2 - 1)
  norm_num
  field_simp
  ring

/-- Problem 4(iv): `∫ dx/(x√(x² - 1)) = arcsec x = arccos(1/x)` (`x > 1`). -/
theorem problem4_iv : Primitive (fun x => arccos (1 / x)) (fun x => 1 / (x * √(x ^ 2 - 1)))
    (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have h1 : 1 / x < 1 := by rw [div_lt_one hx0]; exact hx
  have h0 : 0 < 1 / x := by positivity
  have hinv : HasDerivAt (fun y => 1 / y) (-1 / x ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx0.ne'
    exact this.congr_deriv (by ring)
  refine p19_hd (p19_arccos hinv (by linarith) h1.ne) ?_
  pclean
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have : 1 - (1 / x) ^ 2 = (x ^ 2 - 1) / x ^ 2 := by field_simp
  rw [this, Real.sqrt_div hp.le, Real.sqrt_sq hx0.le]
  have := Real.sqrt_pos.mpr hp
  field_simp

/-- Problem 4(v): `∫ dx/(x√(1 - x²)) = log|x| - log(1 + √(1 - x²))` (`0 < |x| < 1`),
i.e. `-log((1 + √(1 - x²))/|x|)`. -/
theorem problem4_v : Primitive (fun x => Real.log |x| - Real.log (1 + √(1 - x ^ 2)))
    (fun x => 1 / (x * √(1 - x ^ 2))) {x | x ≠ 0 ∧ x ∈ Ioo (-1) 1} := by
  simp only [Real.log_abs]
  intro x hx
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.2.1, hx.2.2]
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  refine p19_hd ((Real.hasDerivAt_log hx.1).sub
    (((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne' |>.const_add 1 |>.log (by positivity))) ?_
  pclean
  have hx0 : x ≠ 0 := hx.1
  set s := √(1 - x ^ 2)
  norm_num
  field_simp
  linear_combination (1:ℝ) * hs2

/-- Problem 4(vi): `∫ dx/(x√(1 + x²)) = log|x| - log(1 + √(1 + x²))` (`x ≠ 0`). -/
theorem problem4_vi : Primitive (fun x => Real.log |x| - Real.log (1 + √(1 + x ^ 2)))
    (fun x => 1 / (x * √(1 + x ^ 2))) {x | x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  refine p19_hd ((Real.hasDerivAt_log hx0).sub
    (((hasDerivAt_pow 2 x).const_add 1).sqrt hp.ne' |>.const_add 1 |>.log (by positivity))) ?_
  pclean
  set s := √(1 + x ^ 2)
  norm_num
  field_simp
  linear_combination (1:ℝ) * hs2

/-- Problem 4(vii): `∫ x³√(1 - x²) dx = -(1 - x²)^{3/2}/3 + (1 - x²)^{5/2}/5` (`|x| < 1`). -/
theorem problem4_vii : Primitive
    (fun x => -((1 - x ^ 2) * √(1 - x ^ 2)) / 3 + (1 - x ^ 2) ^ 2 * √(1 - x ^ 2) / 5)
    (fun x => x ^ 3 * √(1 - x ^ 2)) (Ioo (-1) 1) := fun x hx => by
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have h := (hasDerivAt_pow 2 x).const_sub 1
  refine p19_hd (((h.mul (h.sqrt hp.ne')).neg.div_const 3).add
    (((h.pow 2).mul (h.sqrt hp.ne')).div_const 5)) ?_
  pclean
  set s := √(1 - x ^ 2)
  norm_num
  field_simp
  linear_combination (-2 * x - 3 * x ^ 3) * hs2

/-- Problem 4(viii): `∫ √(1 - x²) dx = (arcsin x + x√(1 - x²))/2` (`|x| < 1`). -/
theorem problem4_viii : Primitive (fun x => (arcsin x + x * √(1 - x ^ 2)) / 2)
    (fun x => √(1 - x ^ 2)) (Ioo (-1) 1) := fun x hx => by
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  refine p19_hd (((hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).add
    ((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne'))).div_const 2) ?_
  pclean
  set s := √(1 - x ^ 2)
  norm_num
  field_simp
  linear_combination (-1:ℝ) * hs2

/-- Problem 4(ix): `∫ √(1 + x²) dx = (x√(1 + x²) + log(x + √(1 + x²)))/2`. -/
theorem problem4_ix : Primitive (fun x => (x * √(1 + x ^ 2) + Real.log (x + √(1 + x ^ 2))) / 2)
    (fun x => √(1 + x ^ 2)) univ := fun x _ => by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hlt : |x| < √(1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpos : 0 < x + √(1 + x ^ 2) := by linarith [neg_abs_le x]
  have hq := ((hasDerivAt_pow 2 x).const_add 1).sqrt hp.ne'
  refine p19_hd ((((hasDerivAt_id' x).mul hq).add (((hasDerivAt_id' x).add hq).log
    hpos.ne')).div_const 2) ?_
  pclean
  set s := √(1 + x ^ 2)
  norm_num
  field_simp
  linear_combination (-x - s) * hs2

/-- Problem 4(x): `∫ √(x² - 1) dx = (x√(x² - 1) - log(x + √(x² - 1)))/2` (`x > 1`). -/
theorem problem4_x : Primitive (fun x => (x * √(x ^ 2 - 1) - Real.log (x + √(x ^ 2 - 1))) / 2)
    (fun x => √(x ^ 2 - 1)) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have hs : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hpos : 0 < x + √(x ^ 2 - 1) := by linarith
  have hq := ((hasDerivAt_pow 2 x).sub_const 1).sqrt hp.ne'
  refine p19_hd ((((hasDerivAt_id' x).mul hq).sub (((hasDerivAt_id' x).add hq).log
    hpos.ne')).div_const 2) ?_
  pclean
  set s := √(x ^ 2 - 1)
  norm_num
  field_simp
  linear_combination (-x - s) * hs2

/-! ## Problem 5: substitutions -/

/-- Problem 5(i): `∫ dx/(1 + √(x + 1)) = 2√(x + 1) - 2 log(1 + √(x + 1))` (`x > -1`);
substitute `u = √(x + 1)`. -/
theorem problem5_i : Primitive (fun x => 2 * √(x + 1) - 2 * Real.log (1 + √(x + 1)))
    (fun x => 1 / (1 + √(x + 1))) (Ioi (-1)) := fun x hx => by
  have hx : -1 < x := hx
  have hp : 0 < x + 1 := by linarith
  have hs : 0 < √(x + 1) := Real.sqrt_pos.mpr hp
  have hq := ((hasDerivAt_id' x).add_const 1).sqrt hp.ne'
  refine p19_hd ((hq.const_mul 2).sub ((hq.const_add 1).log (by positivity) |>.const_mul 2)) ?_
  pclean
  set s := √(x + 1)
  field_simp
  ring

/-- Problem 5(ii): `∫ dx/(1 + eˣ) = x - log(1 + eˣ)`. -/
theorem problem5_ii : Primitive (fun x => x - Real.log (1 + exp x)) (fun x => 1 / (1 + exp x))
    univ := fun x _ => by
  refine p19_hd ((hasDerivAt_id' x).sub (((hasDerivAt_exp x).const_add 1).log (by positivity))) ?_
  pclean
  field_simp
  ring

/-- Problem 5(iii): `∫ dx/(√x + ∛x) = 2u³ - 3u² + 6u - 6 log(1 + u)` with `u = x^{1/6}`
(`x > 0`). -/
theorem problem5_iii : Primitive
    (fun x => 2 * (x ^ ((1:ℝ) / 6)) ^ 3 - 3 * (x ^ ((1:ℝ) / 6)) ^ 2 + 6 * x ^ ((1:ℝ) / 6)
      - 6 * Real.log (1 + x ^ ((1:ℝ) / 6)))
    (fun x => 1 / (√x + x ^ ((1:ℝ) / 3))) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hu : HasDerivAt (fun y => y ^ ((1:ℝ) / 6)) ((1 / 6) * x ^ ((1:ℝ) / 6 - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx.ne')
  have hu0' : 0 < x ^ ((1:ℝ) / 6) := Real.rpow_pos_of_pos hx _
  refine p19_hd ((((hu.pow 3).const_mul 2).sub ((hu.pow 2).const_mul 3)).add (hu.const_mul 6)
    |>.sub ((hu.const_add 1).log (by positivity) |>.const_mul 6)) ?_
  pclean
  set u := x ^ ((1:ℝ) / 6) with hudef
  have hu0 : 0 < u := hu0'
  -- express everything through `u`
  have h6 : x = u ^ 6 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hsq : √x = u ^ 3 := by
    rw [h6, show u ^ 6 = (u ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h3 : x ^ ((1:ℝ) / 3) = u ^ 2 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hm : x ^ ((1:ℝ) / 6 - 1) = u / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hsq, h3, hm, h6]
  push_cast
  field_simp
  ring

/-- Problem 5(iv): `∫ dx/√(1 + eˣ) = log((√(1 + eˣ) - 1)/(√(1 + eˣ) + 1))`. -/
theorem problem5_iv : Primitive
    (fun x => Real.log ((√(1 + exp x) - 1) / (√(1 + exp x) + 1)))
    (fun x => 1 / √(1 + exp x)) univ := fun x _ => by
  have hp : 0 < 1 + exp x := by positivity
  have hs2 := Real.sq_sqrt hp.le
  have hs1 : 1 < √(1 + exp x) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith [exp_pos x])
  have hq := ((hasDerivAt_exp x).const_add 1).sqrt hp.ne'
  have hne1 : √(1 + exp x) - 1 ≠ 0 := by linarith
  have hne2 : √(1 + exp x) + 1 ≠ 0 := by linarith
  refine p19_hd (((hq.sub_const 1).div (hq.add_const 1) hne2).log (div_ne_zero hne1 hne2)) ?_
  pclean
  set s := √(1 + exp x)
  have hs0 : s ≠ 0 := by linarith
  field_simp
  linear_combination (-2:ℝ) * hs2

/-- Problem 5(v): `∫ dx/(2 + tan x) = (2/5)x + (1/5) log|2 cos x + sin x|`
(where `cos x ≠ 0` and `tan x ≠ -2`). -/
theorem problem5_v : Primitive (fun x => 2 / 5 * x + Real.log |2 * cos x + sin x| / 5)
    (fun x => 1 / (2 + tan x)) {x | cos x ≠ 0 ∧ 2 + tan x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hc : cos x ≠ 0 := hx.1
  have hne : 2 * cos x + sin x ≠ 0 := by
    intro h; apply hx.2; rw [Real.tan_eq_sin_div_cos]; field_simp; linarith
  refine p19_hd (((hasDerivAt_id' x).const_mul (2/5)).add
    ((((hasDerivAt_cos x).const_mul 2).add (hasDerivAt_sin x)).log hne |>.div_const 5)) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  have : 2 + sin x / cos x = (2 * cos x + sin x) / cos x := by field_simp
  rw [this]
  field_simp
  ring

/-- Problem 5(vi): `∫ dx/√(√x + 1) = (4/3)(√x + 1)^{3/2} - 4(√x + 1)^{1/2}` (`x > 0`). -/
theorem problem5_vi : Primitive
    (fun x => 4 / 3 * (√(√x + 1)) ^ 3 - 4 * √(√x + 1)) (fun x => 1 / √(√x + 1)) (Ioi 0) :=
  fun x hx => by
  have hx : 0 < x := hx
  have hr : 0 < √x := Real.sqrt_pos.mpr hx
  have hr2 := Real.sq_sqrt hx.le
  have hp : 0 < √x + 1 := by linarith
  have hw := (((hasDerivAt_id' x).sqrt hx.ne').add_const 1).sqrt hp.ne'
  refine p19_hd (((hw.pow 3).const_mul (4/3)).sub (hw.const_mul 4)) ?_
  pclean
  have hw2 := Real.sq_sqrt hp.le
  set r := √x
  set w := √(r + 1)
  have hw0 : 0 < w := Real.sqrt_pos.mpr hp
  push_cast
  field_simp
  linear_combination (4:ℝ) * hw2

/-- Problem 5(vii): `∫ (4ˣ + 1)/(2ˣ + 1) dx = 2ˣ/log 2 + x - (2/log 2) log(2ˣ + 1)`. -/
theorem problem5_vii : Primitive
    (fun x => (2:ℝ) ^ x / Real.log 2 + x - 2 / Real.log 2 * Real.log ((2:ℝ) ^ x + 1))
    (fun x => ((4:ℝ) ^ x + 1) / ((2:ℝ) ^ x + 1)) univ := fun x _ => by
  have h2 := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0:ℝ) < 2) x).hasDerivAt
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (2:ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  refine p19_hd (((h2.div_const (Real.log 2)).add (hasDerivAt_id' x)).sub
    ((h2.add_const 1).log (by positivity) |>.const_mul (2 / Real.log 2))) ?_
  pclean
  have h4 : (4:ℝ) ^ x = ((2:ℝ) ^ x) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (4:ℝ) = 2 ^ (2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [h4]
  field_simp
  ring

/-- Problem 5(viii): `∫ e^{√x} dx = 2e^{√x}(√x - 1)` (`x > 0`). -/
theorem problem5_viii : Primitive (fun x => 2 * exp (√x) * (√x - 1)) (fun x => exp (√x)) (Ioi 0) :=
  fun x hx => by
  have hx : 0 < x := hx
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hq := (hasDerivAt_id' x).sqrt hx.ne'
  refine p19_hd ((hq.exp.const_mul 2).mul (hq.sub_const 1)) ?_
  pclean
  field_simp
  ring

/-- Problem 5(ix): `∫ √(1 - x)/(1 - √x) dx = arcsin √x - (2 + √x)√(1 - x)` (`0 < x < 1`). -/
theorem problem5_ix : Primitive (fun x => arcsin (√x) - (2 + √x) * √(1 - x))
    (fun x => √(1 - x) / (1 - √x)) (Ioo 0 1) := fun x hx => by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hr : 0 < √x := Real.sqrt_pos.mpr hx0
  have hr2 := Real.sq_sqrt hx0.le
  have hr1 : √x < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hp : 0 < 1 - x := by linarith
  have ht : 0 < √(1 - x) := Real.sqrt_pos.mpr hp
  have ht2 := Real.sq_sqrt hp.le
  have hq := (hasDerivAt_id' x).sqrt hx0.ne'
  refine p19_hd ((p19_arcsin hq (by linarith) hr1.ne).sub ((hq.const_add 2).mul
    (((hasDerivAt_id' x).const_sub 1).sqrt hp.ne'))) ?_
  pclean
  have e1 : 1 - √x ^ 2 = √(1 - x) ^ 2 := by rw [hr2, ht2]
  rw [e1, Real.sqrt_sq ht.le]
  set r := √x
  set t := √(1 - x)
  have hr1' : 1 - r ≠ 0 := by linarith
  field_simp
  linear_combination (-1 - r) * ht2 + (-1 - r) * hr2

/-- Problem 5(x): `∫ √((x - 1)/(x + 1)) · (1/x²) dx = arccos(1/x) - √(x² - 1)/x` (`x > 1`). -/
theorem problem5_x : Primitive (fun x => arccos (1 / x) - √(x ^ 2 - 1) / x)
    (fun x => √((x - 1) / (x + 1)) * (1 / x ^ 2)) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have hs : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hacc := problem4_iv x hx
  have hq := ((hasDerivAt_pow 2 x).sub_const 1).sqrt hp.ne'
  refine p19_hd' ((Bridge.to_hasDerivAt hacc).sub (hq.div (hasDerivAt_id' x) hx0.ne')) ?_
  pclean
  have : (x - 1) / (x + 1) = (x ^ 2 - 1) / (x + 1) ^ 2 := by
    field_simp; ring
  rw [this, Real.sqrt_div hp.le, Real.sqrt_sq (by linarith)]
  set s := √(x ^ 2 - 1)
  norm_num
  field_simp
  linear_combination x * hs2

/-- Problem 5(x), read without the radical: `∫ ((x - 1)/(x + 1)) · (1/x²) dx =
2 log|x| + 1/x - 2 log|x + 1|`. -/
theorem problem5_x' : Primitive (fun x => 2 * Real.log |x| + 1 / x - 2 * Real.log |x + 1|)
    (fun x => (x - 1) / (x + 1) * (1 / x ^ 2)) {x | x ≠ 0 ∧ x ≠ -1} := by
  simp only [Real.log_abs]
  intro x hx
  have h0 : x ≠ 0 := hx.1
  have h1 : x + 1 ≠ 0 := fun h => hx.2 (by linarith)
  have hinv : HasDerivAt (fun y => 1 / y) (-1 / x ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) h0
    exact this.congr_deriv (by ring)
  refine p19_hd ((((Real.hasDerivAt_log h0).const_mul 2).add hinv).sub
    (((hasDerivAt_id' x).add_const 1).log h1 |>.const_mul 2)) ?_
  pclean
  field_simp
  ring

/-! ## Problem 6: rational functions -/

theorem p19_inv_lin {c x : ℝ} (h : x + c ≠ 0) :
    HasDerivAt (fun y => 1 / (y + c)) (-1 / (x + c) ^ 2) x := by
  have := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).add_const c) h
  exact this.congr_deriv (by ring)

theorem p19_inv_lin_pow {c x : ℝ} (n : ℕ) (h : x + c ≠ 0) :
    HasDerivAt (fun y => 1 / (y + c) ^ (n + 1)) (-(n + 1) / (x + c) ^ (n + 2)) x := by
  have := (hasDerivAt_const x (1:ℝ)).div (((hasDerivAt_id' x).add_const c).pow (n + 1))
    (pow_ne_zero _ h)
  refine this.congr_deriv ?_
  pclean
  rw [Nat.add_sub_cancel, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ h)) (pow_ne_zero _ h)]
  push_cast
  ring

/-- `(c/√3) arctan((2x + 1)/√3)` has derivative `(c/2)/(x² + x + 1)`. -/
theorem p19_atan3 (c x : ℝ) : HasDerivAt (fun y => c / √3 * arctan ((2 * y + 1) / √3))
    (c / 2 / (x ^ 2 + x + 1)) x := by
  have h3 : (0:ℝ) < √3 := by positivity
  have h3' : √3 ≠ 0 := h3.ne'
  have h32 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : x ^ 2 + x + 1 ≠ 0 := by nlinarith [sq_nonneg (x + 1 / 2)]
  refine (((((hasDerivAt_id' x).const_mul 2).add_const 1).div_const √3).arctan.const_mul
    (c / √3)).congr_deriv ?_
  pclean
  have : 1 + ((2 * x + 1) / √3) ^ 2 = 4 * (x ^ 2 + x + 1) / 3 := by
    rw [div_pow, h32]; ring
  rw [this]
  field_simp
  linear_combination (-4 * c / (x ^ 2 + x + 1)) * h32

/-- Problem 6(i): `∫ (2x² + 7x - 1)/(x³ + x² - x - 1) dx = 2 log|x - 1| - 3/(x + 1)`. -/
theorem problem6_i : Primitive (fun x => 2 * Real.log |x - 1| - 3 * (1 / (x + 1)))
    (fun x => (2 * x ^ 2 + 7 * x - 1) / (x ^ 3 + x ^ 2 - x - 1)) {x | x ≠ 1 ∧ x ≠ -1} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.1
  have h2 : x + 1 ≠ 0 := fun h => hx.2 (by linarith)
  refine p19_hd ((((hasDerivAt_id' x).sub_const 1).log h1 |>.const_mul 2).sub
    ((p19_inv_lin h2).const_mul 3)) ?_
  pclean
  rw [show x ^ 3 + x ^ 2 - x - 1 = (x - 1) * (x + 1) ^ 2 by ring]
  field_simp
  ring

/-- Problem 6(ii): `∫ (2x + 1)/(x³ - 3x² + 3x - 1) dx = -2/(x - 1) - 3/(2(x - 1)²)`. -/
theorem problem6_ii : Primitive (fun x => -2 * (1 / (x + -1)) - 3 / 2 * (1 / (x + -1) ^ 2))
    (fun x => (2 * x + 1) / (x ^ 3 - 3 * x ^ 2 + 3 * x - 1)) {x | x ≠ 1} := fun x hx => by
  have h1 : x + -1 ≠ 0 := fun h => hx (by linarith)
  refine p19_hd (((p19_inv_lin h1).const_mul (-2)).sub ((p19_inv_lin_pow 1 h1).const_mul (3/2))) ?_
  pclean
  rw [show x ^ 3 - 3 * x ^ 2 + 3 * x - 1 = (x + -1) ^ 3 by ring]
  field_simp
  ring

/-- Problem 6(iii): `∫ (x³ + 7x² - 5x + 5)/((x - 1)²(x + 1)³) dx = -1/(x - 1) - 2/(x + 1)²`. -/
theorem problem6_iii : Primitive (fun x => -(1 / (x + -1)) - 2 * (1 / (x + 1) ^ 2))
    (fun x => (x ^ 3 + 7 * x ^ 2 - 5 * x + 5) / ((x - 1) ^ 2 * (x + 1) ^ 3))
    {x | x ≠ 1 ∧ x ≠ -1} := fun x hx => by
  have h1 : x + -1 ≠ 0 := fun h => hx.1 (by linarith)
  have h2 : x + 1 ≠ 0 := fun h => hx.2 (by linarith)
  refine p19_hd ((p19_inv_lin h1).neg.sub ((p19_inv_lin_pow 1 h2).const_mul 2)) ?_
  pclean
  rw [show x - 1 = x + -1 by ring]
  field_simp
  ring

/-- Problem 6(iv): `∫ (2x² + x + 1)/((x + 3)(x - 1)²) dx = log|x + 3| + log|x - 1| - 1/(x - 1)`. -/
theorem problem6_iv : Primitive
    (fun x => Real.log |x + 3| + Real.log |x - 1| - 1 / (x + -1))
    (fun x => (2 * x ^ 2 + x + 1) / ((x + 3) * (x - 1) ^ 2)) {x | x ≠ 1 ∧ x ≠ -3} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.1
  have h1' : x + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
  have h3 : x + 3 ≠ 0 := fun h => hx.2 (by linarith)
  refine p19_hd (((((hasDerivAt_id' x).add_const 3).log h3).add
    (((hasDerivAt_id' x).sub_const 1).log h1)).sub (p19_inv_lin h1')) ?_
  pclean
  rw [show x + -1 = x - 1 by ring]
  field_simp
  ring

/-- Problem 6(v): `∫ (x + 4)/(x² + 1) dx = (1/2) log(x² + 1) + 4 arctan x`. -/
theorem problem6_v : Primitive (fun x => Real.log (x ^ 2 + 1) / 2 + 4 * arctan x)
    (fun x => (x + 4) / (x ^ 2 + 1)) univ := fun x _ => by
  refine p19_hd (((((hasDerivAt_pow 2 x).add_const 1).log (by positivity)).div_const 2).add
    ((Real.hasDerivAt_arctan x).const_mul 4)) ?_
  pclean
  have : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  have : x ^ 2 + (1:ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `∫ 2/(1 + x²)² dx = x/(1 + x²) + arctan x`. -/
theorem p19_two_div_sq : Primitive (fun x => x / (1 + x ^ 2) + arctan x)
    (fun x => 2 / (1 + x ^ 2) ^ 2) univ := fun x _ => by
  refine p19_hd (((hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).const_add 1) (by positivity)).add
    (Real.hasDerivAt_arctan x)) ?_
  pclean
  have : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Problem 6(vi): `∫ (x³ + x + 2)/(x⁴ + 2x² + 1) dx = (1/2) log(x² + 1) + x/(1 + x²) + arctan x`. -/
theorem problem6_vi : Primitive (fun x => Real.log (x ^ 2 + 1) / 2 + (x / (1 + x ^ 2) + arctan x))
    (fun x => (x ^ 3 + x + 2) / (x ^ 4 + 2 * x ^ 2 + 1)) univ := fun x _ => by
  refine p19_hd (((((hasDerivAt_pow 2 x).add_const 1).log (by positivity)).div_const 2).add
    (Bridge.to_hasDerivAt (p19_two_div_sq x trivial))) ?_
  pclean
  have : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  have : x ^ 2 + (1:ℝ) ≠ 0 := by positivity
  rw [show x ^ 4 + 2 * x ^ 2 + 1 = (1 + x ^ 2) ^ 2 by ring]
  push_cast
  field_simp
  ring

/-- Problem 6(vii): `∫ (3x² + 3x + 1)/(x³ + 2x² + 2x + 1) dx =
log|x + 1| + log(x² + x + 1) - (2/√3) arctan((2x + 1)/√3)`. -/
theorem problem6_vii : Primitive
    (fun x => Real.log |x + 1| + Real.log (x ^ 2 + x + 1) - 2 / √3 * arctan ((2 * x + 1) / √3))
    (fun x => (3 * x ^ 2 + 3 * x + 1) / (x ^ 3 + 2 * x ^ 2 + 2 * x + 1)) {x | x ≠ -1} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : x + 1 ≠ 0 := fun h => hx (by linarith)
  have hq : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have hq' := hq.ne'
  refine p19_hd (((((hasDerivAt_id' x).add_const 1).log h1).add
    ((((hasDerivAt_pow 2 x).add (hasDerivAt_id' x)).add_const 1).log hq')).sub
    (p19_atan3 2 x)) ?_
  pclean
  rw [show x ^ 3 + 2 * x ^ 2 + 2 * x + 1 = (x + 1) * (x ^ 2 + x + 1) by ring]
  push_cast
  field_simp
  linear_combination (-1:ℝ) * mul_inv_cancel₀ hq'

theorem p19_sqrt2_facts (x : ℝ) : 0 < x ^ 2 + √2 * x + 1 ∧ 0 < x ^ 2 - √2 * x + 1 ∧
    x ^ 4 + 1 = (x ^ 2 + √2 * x + 1) * (x ^ 2 - √2 * x + 1) := by
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by nlinarith [sq_nonneg (x + √2 / 2)], by nlinarith [sq_nonneg (x - √2 / 2)], ?_⟩
  linear_combination (x ^ 2) * h22

theorem p19_atan2 (x : ℝ) : HasDerivAt
    (fun y => (arctan (√2 * y + 1) + arctan (√2 * y - 1)) / (2 * √2))
    ((x ^ 2 + 1) / (2 * ((x ^ 2 + √2 * x + 1) * (x ^ 2 - √2 * x + 1)))) x := by
  have h2 : √2 ≠ 0 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp, hm, e3⟩ := p19_sqrt2_facts x
  have hp' := hp.ne'
  have hm' := hm.ne'
  refine ((((((hasDerivAt_id' x).const_mul √2).add_const 1).arctan).add
    ((((hasDerivAt_id' x).const_mul √2).sub_const 1).arctan)).div_const (2 * √2)).congr_deriv ?_
  pclean
  have e1 : 1 + (√2 * x + 1) ^ 2 = 2 * (x ^ 2 + √2 * x + 1) := by linear_combination (x ^ 2) * h22
  have e2 : 1 + (√2 * x - 1) ^ 2 = 2 * (x ^ 2 - √2 * x + 1) := by linear_combination (x ^ 2) * h22
  rw [e1, e2]
  set P := x ^ 2 + √2 * x + 1 with hP
  set M := x ^ 2 - √2 * x + 1 with hM
  field_simp
  linear_combination (0:ℝ) * hP

theorem p19_log2 (x : ℝ) : HasDerivAt
    (fun y => Real.log ((y ^ 2 + √2 * y + 1) / (y ^ 2 - √2 * y + 1)) / (4 * √2))
    ((1 - x ^ 2) / (2 * ((x ^ 2 + √2 * x + 1) * (x ^ 2 - √2 * x + 1)))) x := by
  have h2 : √2 ≠ 0 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp, hm, e3⟩ := p19_sqrt2_facts x
  have hp' := hp.ne'
  have hm' := hm.ne'
  have hl := (((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul √2)).add_const 1).div
    (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul √2)).add_const 1) hm'
  refine ((hl.log (div_pos hp hm).ne').div_const (4 * √2)).congr_deriv ?_
  pclean
  push_cast
  set P := x ^ 2 + √2 * x + 1 with hP
  set M := x ^ 2 - √2 * x + 1 with hM
  field_simp
  linear_combination (0:ℝ) * h22

/-- Problem 6(viii): `∫ dx/(x⁴ + 1) = (1/(2√2))(arctan(√2x + 1) + arctan(√2x - 1))
+ (1/(4√2)) log((x² + √2x + 1)/(x² - √2x + 1))`. -/
theorem problem6_viii : Primitive
    (fun x => (arctan (√2 * x + 1) + arctan (√2 * x - 1)) / (2 * √2)
      + Real.log ((x ^ 2 + √2 * x + 1) / (x ^ 2 - √2 * x + 1)) / (4 * √2))
    (fun x => 1 / (x ^ 4 + 1)) univ := fun x _ => by
  refine p19_hd ((p19_atan2 x).add (p19_log2 x)) ?_
  obtain ⟨hp, hm, e3⟩ := p19_sqrt2_facts x
  pclean
  rw [e3]
  set P := x ^ 2 + √2 * x + 1 with hP
  set M := x ^ 2 - √2 * x + 1 with hM
  have := hp.ne'
  have := hm.ne'
  field_simp
  ring

/-- `q(x) = x² + x + 1 > 0`. -/
theorem p19_q_pos (x : ℝ) : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (x + 1 / 2)]

/-- Problem 6(ix): `∫ 2x/(x² + x + 1)² dx = -(2x + 4)/(3(x² + x + 1)) - (4/(3√3)) arctan((2x+1)/√3)`.
**Correction to Spivak (answer section):** p. 645 prints
`-1/(x² + x + 1) - (2√3/9) log((4/3)(x² + x + 1)) - (4√3/9) arctan((2/√3)(x + ½))`.  The arctan
term is right (`4√3/9 = 4/(3√3)`), but the first two terms are not: in applying the reduction
formula for `∫du/(u² + 1)²` the term `u/(2(u² + 1))` was replaced by `log(u² + 1)/4`.  The
correct primitive has no logarithm at all — differentiating the printed answer does not give
`2x/(x² + x + 1)²`. -/
theorem problem6_ix : Primitive
    (fun x => -(2 * x + 4) / (3 * (x ^ 2 + x + 1)) - 4 / 3 / √3 * arctan ((2 * x + 1) / √3))
    (fun x => 2 * x / (x ^ 2 + x + 1) ^ 2) univ := fun x _ => by
  have hq := p19_q_pos x
  have hq' := hq.ne'
  refine p19_hd (((((hasDerivAt_id' x).const_mul 2).add_const 4).neg.div
    ((((hasDerivAt_pow 2 x).add (hasDerivAt_id' x)).add_const 1).const_mul 3)
    (mul_ne_zero three_ne_zero hq')).sub
    (p19_atan3 (4 / 3) x)) ?_
  pclean
  push_cast
  field_simp
  linear_combination (0:ℝ) * mul_inv_cancel₀ hq'

/-- Problem 6(x): `∫ 3x/(x² + x + 1)³ dx = -(x + 2)/(2q²) - (2x + 1)/(2q) - (2/√3) arctan((2x+1)/√3)`
where `q = x² + x + 1`. -/
theorem problem6_x : Primitive
    (fun x => -(x + 2) / (2 * (x ^ 2 + x + 1) ^ 2) - (2 * x + 1) / (2 * (x ^ 2 + x + 1))
      - 2 / √3 * arctan ((2 * x + 1) / √3))
    (fun x => 3 * x / (x ^ 2 + x + 1) ^ 3) univ := fun x _ => by
  have hq := p19_q_pos x
  have hq' := hq.ne'
  have hQ := ((hasDerivAt_pow 2 x).add (hasDerivAt_id' x)).add_const 1
  refine p19_hd (((((hasDerivAt_id' x).add_const 2).neg.div ((hQ.pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hq'))).sub ((((hasDerivAt_id' x).const_mul 2).add_const
    1).div (hQ.const_mul 2) (mul_ne_zero two_ne_zero hq'))).sub (p19_atan3 2 x)) ?_
  pclean
  push_cast
  field_simp
  linear_combination (0:ℝ) * mul_inv_cancel₀ hq'

/-! ## Problem 7: potpourri -/

/-- Problem 7(i): `∫ arctan x/(1 + x²) dx = (arctan x)²/2`. -/
theorem problem7_i : Primitive (fun x => arctan x ^ 2 / 2) (fun x => arctan x / (1 + x ^ 2)) univ :=
  fun x _ => by
  refine p19_hd (((Real.hasDerivAt_arctan x).pow 2).div_const 2) ?_
  pclean
  have : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp

/-- Problem 7(ii): `∫ x arctan x/(1 + x²)³ dx = -arctan x/(4(1 + x²)²) + x/(16(1 + x²)²)
+ 3x/(32(1 + x²)) + (3/32) arctan x`. -/
theorem problem7_ii : Primitive
    (fun x => -arctan x / (4 * (1 + x ^ 2) ^ 2) + x / (16 * (1 + x ^ 2) ^ 2)
      + 3 * x / (32 * (1 + x ^ 2)) + 3 / 32 * arctan x)
    (fun x => x * arctan x / (1 + x ^ 2) ^ 3) univ := fun x _ => by
  have hq : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  have hQ := (hasDerivAt_pow 2 x).const_add 1
  have ha := Real.hasDerivAt_arctan x
  refine p19_hd ((((ha.neg.div ((hQ.pow 2).const_mul 4) (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 hq))).add ((hasDerivAt_id' x).div ((hQ.pow 2).const_mul 16)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq)))).add
    (((hasDerivAt_id' x).const_mul 3).div (hQ.const_mul 32) (mul_ne_zero (by norm_num) hq))).add
    (ha.const_mul (3 / 32))) ?_
  pclean
  push_cast
  field_simp
  ring

/-- Problem 7(iii): `∫ log √(1 + x²) dx = (x/2) log(1 + x²) - x + arctan x`. -/
theorem problem7_iii : Primitive (fun x => x / 2 * Real.log (1 + x ^ 2) - x + arctan x)
    (fun x => Real.log √(1 + x ^ 2)) univ := fun x _ => by
  have hq : (0:ℝ) < 1 + x ^ 2 := by positivity
  refine p19_hd (((((hasDerivAt_id' x).div_const 2).mul
    (((hasDerivAt_pow 2 x).const_add 1).log hq.ne')).sub (hasDerivAt_id' x)).add
    (Real.hasDerivAt_arctan x)) ?_
  pclean
  rw [Real.log_sqrt hq.le]
  have := hq.ne'
  push_cast
  field_simp
  ring

/-- Problem 7(iv): `∫ x log √(1 + x²) dx = ((1 + x²) log(1 + x²) - x²)/4`. -/
theorem problem7_iv : Primitive (fun x => ((1 + x ^ 2) * Real.log (1 + x ^ 2) - x ^ 2) / 4)
    (fun x => x * Real.log √(1 + x ^ 2)) univ := fun x _ => by
  have hq : (0:ℝ) < 1 + x ^ 2 := by positivity
  have hQ := (hasDerivAt_pow 2 x).const_add 1
  refine p19_hd (((hQ.mul (hQ.log hq.ne')).sub (hasDerivAt_pow 2 x)).div_const 4) ?_
  pclean
  rw [Real.log_sqrt hq.le]
  have := hq.ne'
  push_cast
  field_simp
  ring

/-- Problem 7(v): `∫ (x² - 1)/(x² + 1) · dx/√(1 + x⁴) = (1/√2) arccos(√2 x/(x² + 1))`
(the substitution `u = x + 1/x`). -/
theorem problem7_v : Primitive (fun x => arccos (√2 * x / (x ^ 2 + 1)) / √2)
    (fun x => (x ^ 2 - 1) / (x ^ 2 + 1) * (1 / √(1 + x ^ 4))) univ := fun x _ => by
  have h2 : (0:ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (0:ℝ) < x ^ 2 + 1 := by positivity
  have hv : (√2 * x / (x ^ 2 + 1)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity), mul_pow, h22]; nlinarith [sq_nonneg x]
  have hv1 : √2 * x / (x ^ 2 + 1) ≠ 1 := fun h => by rw [h] at hv; norm_num at hv
  have hv2 : √2 * x / (x ^ 2 + 1) ≠ -1 := fun h => by rw [h] at hv; norm_num at hv
  refine p19_hd ((p19_arccos (((hasDerivAt_id' x).const_mul √2).div
    ((hasDerivAt_pow 2 x).add_const 1) hq.ne') hv2 hv1).div_const √2) ?_
  pclean
  have e : 1 - (√2 * x / (x ^ 2 + 1)) ^ 2 = (1 + x ^ 4) / (x ^ 2 + 1) ^ 2 := by
    rw [div_pow, mul_pow, h22]; field_simp; ring
  have hp : (0:ℝ) < 1 + x ^ 4 := by positivity
  rw [e, Real.sqrt_div hp.le, Real.sqrt_sq hq.le]
  have hs : 0 < √(1 + x ^ 4) := Real.sqrt_pos.mpr hp
  set s := √(1 + x ^ 4)
  push_cast
  field_simp
  linear_combination (0:ℝ) * h22

/-- Problem 7(vi): `∫ arcsin √x dx = (x - 1/2) arcsin √x + √(x - x²)/2` (`0 < x < 1`). -/
theorem problem7_vi : Primitive (fun x => (x - 1 / 2) * arcsin √x + √(x - x ^ 2) / 2)
    (fun x => arcsin √x) (Ioo 0 1) := fun x hx => by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hr : 0 < √x := Real.sqrt_pos.mpr hx0
  have hr2 := Real.sq_sqrt hx0.le
  have hr1 : √x < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hp : 0 < 1 - x := by linarith
  have ht : 0 < √(1 - x) := Real.sqrt_pos.mpr hp
  have ht2 := Real.sq_sqrt hp.le
  have hc : 0 < x - x ^ 2 := by nlinarith
  have hq := (hasDerivAt_id' x).sqrt hx0.ne'
  refine p19_hd ((((hasDerivAt_id' x).sub_const (1 / 2)).mul (p19_arcsin hq (by linarith)
    hr1.ne)).add ((((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).sqrt hc.ne').div_const 2)) ?_
  pclean
  have e1 : 1 - √x ^ 2 = 1 - x := by rw [hr2]
  have e2 : √(x - x ^ 2) = √x * √(1 - x) := by
    rw [← Real.sqrt_mul hx0.le]; ring_nf
  rw [e1, e2]
  set r := √x
  set t := √(1 - x)
  push_cast
  field_simp
  linear_combination (0:ℝ) * hr2

/-- Problem 7(vii): `∫ x/(1 + sin x) dx = x(tan x - sec x) + log|1 + sin x|` (`cos x ≠ 0`). -/
theorem problem7_vii : Primitive (fun x => x * (tan x - 1 / cos x) + Real.log |1 + sin x|)
    (fun x => x / (1 + sin x)) {x | cos x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hc : cos x ≠ 0 := hx
  have hsc := Real.sin_sq_add_cos_sq x
  have hs : 1 + sin x ≠ 0 := by
    intro h
    have : sin x = -1 := by linarith
    rw [this] at hsc; exact hc (by nlinarith)
  have hsec : HasDerivAt (fun y => 1 / cos y) (sin x / cos x ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cos x) hc
    exact this.congr_deriv (by ring)
  refine p19_hd (((hasDerivAt_id' x).mul ((hasDerivAt_tan hc).sub hsec)).add
    (((hasDerivAt_sin x).const_add 1).log hs)) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination (cos x - x) * hsc

/-- Problem 7(viii): `∫ e^{sin x}(x cos³ x - sin x)/cos² x dx = e^{sin x}(x - sec x)`. -/
theorem problem7_viii : Primitive (fun x => exp (sin x) * (x - 1 / cos x))
    (fun x => exp (sin x) * ((x * cos x ^ 3 - sin x) / cos x ^ 2)) {x | cos x ≠ 0} :=
  fun x hx => by
  have hc : cos x ≠ 0 := hx
  have hsec : HasDerivAt (fun y => 1 / cos y) (sin x / cos x ^ 2) x := by
    have := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cos x) hc
    exact this.congr_deriv (by ring)
  refine p19_hd ((hasDerivAt_sin x).exp.mul ((hasDerivAt_id' x).sub hsec)) ?_
  pclean
  field_simp
  ring

/-- The primitive of `2u²/(1 + u⁴)` used in Problem 7(ix). -/
noncomputable def p19_G7 (u : ℝ) : ℝ :=
  (arctan (√2 * u + 1) + arctan (√2 * u - 1)) / √2
    - Real.log ((u ^ 2 + √2 * u + 1) / (u ^ 2 - √2 * u + 1)) / (2 * √2)

theorem p19_G7_deriv (u : ℝ) : HasDerivAt p19_G7 (2 * u ^ 2 / (u ^ 4 + 1)) u := by
  have h2 : √2 ≠ 0 := by positivity
  have hfun : p19_G7 = fun y => 2 * ((arctan (√2 * y + 1) + arctan (√2 * y - 1)) / (2 * √2))
      - 2 * (Real.log ((y ^ 2 + √2 * y + 1) / (y ^ 2 - √2 * y + 1)) / (4 * √2)) := by
    funext y; unfold p19_G7; field_simp; ring
  rw [hfun]
  refine (((p19_atan2 u).const_mul 2).sub ((p19_log2 u).const_mul 2)).congr_deriv ?_
  obtain ⟨hp, hm, e3⟩ := p19_sqrt2_facts u
  rw [e3]
  have := hp.ne'
  have := hm.ne'
  field_simp
  ring

/-- Problem 7(ix): `∫ √(tan x) dx = G(√(tan x))` where `u = √(tan x)` and
`G(u) = (1/√2)(arctan(√2u + 1) + arctan(√2u - 1)) - (1/(2√2)) log((u² + √2u + 1)/(u² - √2u + 1))`
is a primitive of `2u²/(1 + u⁴)` (on the set where `tan x > 0`). -/
theorem problem7_ix : Primitive (fun x => p19_G7 (√(tan x))) (fun x => √(tan x))
    {x | 0 < tan x} := fun x hx => by
  have ht : 0 < tan x := hx
  have hc : cos x ≠ 0 := by
    intro h; rw [Real.tan_eq_sin_div_cos, h, div_zero] at ht; exact lt_irrefl 0 ht
  have hu := (hasDerivAt_tan hc).sqrt ht.ne'
  refine p19_hd ((p19_G7_deriv _).comp x hu) ?_
  have hs : 0 < √(tan x) := Real.sqrt_pos.mpr ht
  have hs2 := Real.sq_sqrt ht.le
  have hsec : 1 / cos x ^ 2 = 1 + tan x ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp; linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq x
  rw [hsec]
  set s := √(tan x)
  have h4 : s ^ 4 + 1 = 1 + tan x ^ 2 := by rw [← hs2]; ring
  rw [h4]
  have : (1:ℝ) + tan x ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination (0:ℝ) * hs2

theorem p19_sqrt3_facts (x : ℝ) : 0 < x ^ 2 + √3 * x + 1 ∧ 0 < x ^ 2 - √3 * x + 1 ∧
    x ^ 4 - x ^ 2 + 1 = (x ^ 2 + √3 * x + 1) * (x ^ 2 - √3 * x + 1) := by
  have h32 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by nlinarith [sq_nonneg (x + √3 / 2)], by nlinarith [sq_nonneg (x - √3 / 2)], ?_⟩
  linear_combination (x ^ 2) * h32

theorem p19_atan6 (x : ℝ) : HasDerivAt (fun y => arctan (2 * y + √3) + arctan (2 * y - √3))
    ((x ^ 2 + 1) / ((x ^ 2 + √3 * x + 1) * (x ^ 2 - √3 * x + 1))) x := by
  have h32 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp, hm, e3⟩ := p19_sqrt3_facts x
  refine (((((hasDerivAt_id' x).const_mul 2).add_const √3).arctan).add
    ((((hasDerivAt_id' x).const_mul 2).sub_const √3).arctan)).congr_deriv ?_
  pclean
  have e1 : 1 + (2 * x + √3) ^ 2 = 4 * (x ^ 2 + √3 * x + 1) := by linear_combination h32
  have e2 : 1 + (2 * x - √3) ^ 2 = 4 * (x ^ 2 - √3 * x + 1) := by linear_combination h32
  rw [e1, e2]
  set P := x ^ 2 + √3 * x + 1 with hP
  set M := x ^ 2 - √3 * x + 1 with hM
  have := hp.ne'
  have := hm.ne'
  field_simp
  linear_combination (0:ℝ) * hP

theorem p19_log6 (x : ℝ) : HasDerivAt
    (fun y => Real.log ((y ^ 2 + √3 * y + 1) / (y ^ 2 - √3 * y + 1)))
    (2 * √3 * (1 - x ^ 2) / ((x ^ 2 + √3 * x + 1) * (x ^ 2 - √3 * x + 1))) x := by
  have h32 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hp, hm, e3⟩ := p19_sqrt3_facts x
  have hl := (((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul √3)).add_const 1).div
    (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul √3)).add_const 1) hm.ne'
  refine (hl.log (div_pos hp hm).ne').congr_deriv ?_
  pclean
  push_cast
  set P := x ^ 2 + √3 * x + 1 with hP
  set M := x ^ 2 - √3 * x + 1 with hM
  have := hp.ne'
  have := hm.ne'
  field_simp
  linear_combination (0:ℝ) * h32

/-- Problem 7(x): `∫ dx/(x⁶ + 1) = (1/3) arctan x + (1/6)(arctan(2x + √3) + arctan(2x - √3))
+ (1/(4√3)) log((x² + √3x + 1)/(x² - √3x + 1))`, using
`x⁶ + 1 = (x² + 1)(x⁴ - x² + 1)`. -/
theorem problem7_x : Primitive
    (fun x => arctan x / 3 + (arctan (2 * x + √3) + arctan (2 * x - √3)) / 6
      + Real.log ((x ^ 2 + √3 * x + 1) / (x ^ 2 - √3 * x + 1)) / (4 * √3))
    (fun x => 1 / (x ^ 6 + 1)) univ := fun x _ => by
  have h3 : √3 ≠ 0 := by positivity
  refine p19_hd ((((Real.hasDerivAt_arctan x).div_const 3).add ((p19_atan6 x).div_const 6)).add
    ((p19_log6 x).div_const (4 * √3))) ?_
  obtain ⟨hp, hm, e3⟩ := p19_sqrt3_facts x
  pclean
  rw [show x ^ 6 + 1 = (1 + x ^ 2) * (x ^ 4 - x ^ 2 + 1) by ring, e3]
  set P := x ^ 2 + √3 * x + 1 with hP
  set M := x ^ 2 - √3 * x + 1 with hM
  have := hp.ne'
  have := hm.ne'
  have : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination (-24:ℝ) * e3

/-! ## Problem 8 -/

/-- Problem 8(i): `∫ log(a² + x²) dx = x log(a² + x²) - 2x + 2a arctan(x/a)` (`a ≠ 0`). -/
theorem problem8_i {a : ℝ} (ha : a ≠ 0) : Primitive
    (fun x => x * Real.log (a ^ 2 + x ^ 2) - 2 * x + 2 * a * arctan (x / a))
    (fun x => Real.log (a ^ 2 + x ^ 2)) univ := fun x _ => by
  have hq : 0 < a ^ 2 + x ^ 2 := by positivity
  refine p19_hd ((((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_add (a ^ 2)).log hq.ne')).sub
    ((hasDerivAt_id' x).const_mul 2)).add
    (((hasDerivAt_id' x).div_const a).arctan.const_mul (2 * a))) ?_
  pclean
  have := hq.ne'
  have : 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 := by field_simp
  rw [this]
  push_cast
  field_simp
  ring

/-- Problem 8(i) with `a = 0`: `∫ log x² dx = x log x² - 2x` (`x ≠ 0`). -/
theorem problem8_i_zero : Primitive (fun x => x * Real.log (x ^ 2) - 2 * x)
    (fun x => Real.log (x ^ 2)) {x | x ≠ 0} := fun x hx => by
  have hx : x ≠ 0 := hx
  refine p19_hd (((hasDerivAt_id' x).mul ((hasDerivAt_pow 2 x).log (pow_ne_zero 2 hx))).sub
    ((hasDerivAt_id' x).const_mul 2)) ?_
  pclean
  push_cast
  field_simp
  ring

/-- Problem 8(ii): `∫ (1 + cos x)/sin² x dx = -(1 + cos x)/sin x = -csc x - cot x`
(`sin x ≠ 0`). -/
theorem problem8_ii : Primitive (fun x => -(1 + cos x) / sin x)
    (fun x => (1 + cos x) / sin x ^ 2) {x | sin x ≠ 0} := fun x hx => by
  have hs : sin x ≠ 0 := hx
  refine p19_hd ((((hasDerivAt_cos x).const_add 1).neg).div (hasDerivAt_sin x) hs) ?_
  pclean
  field_simp
  linear_combination (1:ℝ) * Real.sin_sq_add_cos_sq x

/-- Problem 8(iii): `∫ (x + 1)/√(4 - x²) dx = -√(4 - x²) + arcsin(x/2)` (`|x| < 2`). -/
theorem problem8_iii : Primitive (fun x => -√(4 - x ^ 2) + arcsin (x / 2))
    (fun x => (x + 1) / √(4 - x ^ 2)) (Ioo (-2) 2) := fun x hx => by
  have hp : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(4 - x ^ 2) := Real.sqrt_pos.mpr hp
  refine p19_hd ((((hasDerivAt_pow 2 x).const_sub 4).sqrt hp.ne').neg.add
    (p19_arcsin ((hasDerivAt_id' x).div_const 2) (by linarith [hx.1]) (by linarith [hx.2]))) ?_
  pclean
  have : 1 - (x / 2) ^ 2 = (4 - x ^ 2) / 2 ^ 2 := by ring
  rw [this, Real.sqrt_div hp.le, Real.sqrt_sq (by norm_num)]
  set s := √(4 - x ^ 2)
  push_cast
  field_simp

/-- Problem 8(iii), read without the radical:
`∫ (x + 1)/(4 - x²) dx = -(3/4) log|2 - x| - (1/4) log|2 + x|`. -/
theorem problem8_iii' : Primitive (fun x => -(3 / 4) * Real.log |2 - x| - 1 / 4 * Real.log |2 + x|)
    (fun x => (x + 1) / (4 - x ^ 2)) {x | x ≠ 2 ∧ x ≠ -2} := by
  simp only [Real.log_abs]
  intro x hx
  have h1 : 2 - x ≠ 0 := fun h => hx.1 (by linarith)
  have h2 : 2 + x ≠ 0 := fun h => hx.2 (by linarith)
  refine p19_hd (((((hasDerivAt_id' x).const_sub 2).log h1).const_mul (-(3 / 4))).sub
    ((((hasDerivAt_id' x).const_add 2).log h2).const_mul (1 / 4))) ?_
  pclean
  rw [show 4 - x ^ 2 = (2 - x) * (2 + x) by ring]
  field_simp
  ring

/-- Problem 8(iv): `∫ x arctan x dx = ((x² + 1) arctan x - x)/2`. -/
theorem problem8_iv : Primitive (fun x => ((x ^ 2 + 1) * arctan x - x) / 2)
    (fun x => x * arctan x) univ := fun x _ => by
  refine p19_hd (((((hasDerivAt_pow 2 x).add_const 1).mul (Real.hasDerivAt_arctan x)).sub
    (hasDerivAt_id' x)).div_const 2) ?_
  pclean
  have : (1:ℝ) + x ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Problem 8(v): `∫ sin³ x dx = -cos x + cos³ x/3`. -/
theorem problem8_v : Primitive (fun x => -cos x + cos x ^ 3 / 3) (fun x => sin x ^ 3) univ :=
  fun x _ => by
  refine p19_hd ((hasDerivAt_cos x).neg.add (((hasDerivAt_cos x).pow 3).div_const 3)) ?_
  pclean
  push_cast
  linear_combination (-sin x) * Real.sin_sq_add_cos_sq x

/-- Problem 8(vi): `∫ sin³ x/cos² x dx = sec x + cos x` (`cos x ≠ 0`). -/
theorem problem8_vi : Primitive (fun x => 1 / cos x + cos x) (fun x => sin x ^ 3 / cos x ^ 2)
    {x | cos x ≠ 0} := fun x hx => by
  have hc : cos x ≠ 0 := hx
  refine p19_hd (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cos x) hc).add (hasDerivAt_cos x)) ?_
  pclean
  field_simp
  linear_combination (-sin x) * Real.sin_sq_add_cos_sq x

/-- Problem 8(vii): `∫ x² arctan x dx = (x³/3) arctan x - x²/6 + (1/6) log(1 + x²)`. -/
theorem problem8_vii : Primitive
    (fun x => x ^ 3 / 3 * arctan x - x ^ 2 / 6 + Real.log (1 + x ^ 2) / 6)
    (fun x => x ^ 2 * arctan x) univ := fun x _ => by
  have hq : (0:ℝ) < 1 + x ^ 2 := by positivity
  refine p19_hd (((((hasDerivAt_pow 3 x).div_const 3).mul (Real.hasDerivAt_arctan x)).sub
    ((hasDerivAt_pow 2 x).div_const 6)).add
    ((((hasDerivAt_pow 2 x).const_add 1).log hq.ne').div_const 6)) ?_
  pclean
  have := hq.ne'
  push_cast
  field_simp
  ring

/-- Problem 8(viii): `∫ x dx/√(x² - 2x + 2) = √(x² - 2x + 2) + log(x - 1 + √(x² - 2x + 2))`. -/
theorem problem8_viii : Primitive
    (fun x => √(x ^ 2 - 2 * x + 2) + Real.log (x - 1 + √(x ^ 2 - 2 * x + 2)))
    (fun x => x / √(x ^ 2 - 2 * x + 2)) univ := fun x _ => by
  have hp : 0 < x ^ 2 - 2 * x + 2 := by nlinarith [sq_nonneg (x - 1)]
  have hs : 0 < √(x ^ 2 - 2 * x + 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hlt : |x - 1| < √(x ^ 2 - 2 * x + 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hpos : 0 < x - 1 + √(x ^ 2 - 2 * x + 2) := by linarith [neg_abs_le (x - 1)]
  have hq := (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2).sqrt hp.ne'
  refine p19_hd (hq.add ((((hasDerivAt_id' x).sub_const 1).add hq).log hpos.ne')) ?_
  pclean
  set s := √(x ^ 2 - 2 * x + 2)
  have := hpos.ne'
  norm_num
  field_simp
  linear_combination (0:ℝ) * hs2

/-- Problem 8(viii), read without the radical:
`∫ x dx/(x² - 2x + 2) = (1/2) log(x² - 2x + 2) + arctan(x - 1)`. -/
theorem problem8_viii' : Primitive
    (fun x => Real.log (x ^ 2 - 2 * x + 2) / 2 + arctan (x - 1))
    (fun x => x / (x ^ 2 - 2 * x + 2)) univ := fun x _ => by
  have hp : 0 < x ^ 2 - 2 * x + 2 := by nlinarith [sq_nonneg (x - 1)]
  refine p19_hd ((((((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2).log
    hp.ne').div_const 2).add ((hasDerivAt_id' x).sub_const 1).arctan) ?_
  pclean
  have e : 1 + (x - 1) ^ 2 = x ^ 2 - 2 * x + 2 := by ring
  rw [e]
  have := hp.ne'
  push_cast
  field_simp
  ring

/-- Problem 8(ix): `∫ sec³ x tan x dx = sec³ x/3` (`cos x ≠ 0`). -/
theorem problem8_ix : Primitive (fun x => (1 / cos x) ^ 3 / 3) (fun x => (1 / cos x) ^ 3 * tan x)
    {x | cos x ≠ 0} := fun x hx => by
  have hc : cos x ≠ 0 := hx
  refine p19_hd ((((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_cos x) hc).pow 3).div_const 3) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  push_cast
  field_simp
  ring

/-- Problem 8(x): `∫ x tan² x dx = x tan x - x²/2 + log|cos x|` (`cos x ≠ 0`). -/
theorem problem8_x : Primitive (fun x => x * tan x - x ^ 2 / 2 + Real.log |cos x|)
    (fun x => x * tan x ^ 2) {x | cos x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hc : cos x ≠ 0 := hx
  refine p19_hd ((((hasDerivAt_id' x).mul (hasDerivAt_tan hc)).sub
    ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_cos x).log hc)) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  push_cast
  field_simp
  linear_combination (-x:ℝ) * Real.sin_sq_add_cos_sq x

/-! ## Problem 9 -/

/-- Problem 9(i): `∫ dx/(a² + x²)² = x/(2a²(a² + x²)) + arctan(x/a)/(2a³)` (`a ≠ 0`). -/
theorem problem9_i {a : ℝ} (ha : a ≠ 0) : Primitive
    (fun x => x / (2 * a ^ 2 * (a ^ 2 + x ^ 2)) + arctan (x / a) / (2 * a ^ 3))
    (fun x => 1 / (a ^ 2 + x ^ 2) ^ 2) univ := fun x _ => by
  have hq : 0 < a ^ 2 + x ^ 2 := by positivity
  refine p19_hd (((hasDerivAt_id' x).div (((hasDerivAt_pow 2 x).const_add (a ^ 2)).const_mul
    (2 * a ^ 2)) (by positivity)).add (((hasDerivAt_id' x).div_const a).arctan.div_const
    (2 * a ^ 3))) ?_
  pclean
  have := hq.ne'
  have : 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 := by field_simp
  rw [this]
  push_cast
  field_simp
  ring

/-- Problem 9(ii): `∫ √(1 - sin x) dx = 2√(1 + sin x)` where `cos x > 0`. -/
theorem problem9_ii : Primitive (fun x => 2 * √(1 + sin x)) (fun x => √(1 - sin x))
    {x | 0 < cos x} := fun x hx => by
  have hc : 0 < cos x := hx
  have hsc := Real.sin_sq_add_cos_sq x
  have hp : 0 < 1 + sin x := by nlinarith [Real.sin_le_one x, Real.neg_one_le_sin x]
  have hm : 0 ≤ 1 - sin x := by linarith [Real.sin_le_one x]
  refine p19_hd ((((hasDerivAt_sin x).const_add 1).sqrt hp.ne').const_mul 2) ?_
  pclean
  have hs : 0 < √(1 + sin x) := Real.sqrt_pos.mpr hp
  have key : √(1 + sin x) * √(1 - sin x) = cos x := by
    rw [← Real.sqrt_mul hp.le, show (1 + sin x) * (1 - sin x) = cos x ^ 2 by
      linear_combination (-1:ℝ) * hsc, Real.sqrt_sq hc.le]
  field_simp
  linarith

/-- Problem 9(ii), the other half: `∫ √(1 - sin x) dx = -2√(1 + sin x)` where `cos x < 0`. -/
theorem problem9_ii' : Primitive (fun x => -(2 * √(1 + sin x))) (fun x => √(1 - sin x))
    {x | cos x < 0} := fun x hx => by
  have hc : cos x < 0 := hx
  have hsc := Real.sin_sq_add_cos_sq x
  have hp : 0 < 1 + sin x := by nlinarith [Real.sin_le_one x, Real.neg_one_le_sin x]
  refine p19_hd ((((hasDerivAt_sin x).const_add 1).sqrt hp.ne').const_mul 2).neg ?_
  pclean
  have hs : 0 < √(1 + sin x) := Real.sqrt_pos.mpr hp
  have key : √(1 + sin x) * √(1 - sin x) = -cos x := by
    rw [← Real.sqrt_mul hp.le, show (1 + sin x) * (1 - sin x) = (-cos x) ^ 2 by
      linear_combination (-1:ℝ) * hsc, Real.sqrt_sq (by linarith)]
  field_simp
  linarith

/-- Problem 9(iii): `∫ arctan √x dx = (x + 1) arctan √x - √x` (`x > 0`). -/
theorem problem9_iii : Primitive (fun x => (x + 1) * arctan √x - √x) (fun x => arctan √x)
    (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hq := (hasDerivAt_id' x).sqrt hx.ne'
  refine p19_hd ((((hasDerivAt_id' x).add_const 1).mul hq.arctan).sub hq) ?_
  pclean
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  rw [Real.sq_sqrt hx.le]
  have : (1:ℝ) + x ≠ 0 := by positivity
  field_simp
  ring

/-- Problem 9(iv): `∫ sin √(x + 1) dx = 2 sin √(x + 1) - 2√(x + 1) cos √(x + 1)` (`x > -1`). -/
theorem problem9_iv : Primitive (fun x => 2 * sin √(x + 1) - 2 * √(x + 1) * cos √(x + 1))
    (fun x => sin √(x + 1)) (Ioi (-1)) := fun x hx => by
  have hx : -1 < x := hx
  have hp : 0 < x + 1 := by linarith
  have hq := ((hasDerivAt_id' x).add_const 1).sqrt hp.ne'
  refine p19_hd ((hq.sin.const_mul 2).sub ((hq.const_mul 2).mul hq.cos)) ?_
  pclean
  have hs : 0 < √(x + 1) := Real.sqrt_pos.mpr hp
  field_simp
  ring

/-- Problem 9(v): `∫ √(x³ - 2)/x dx = (2/3)√(x³ - 2) - (2√2/3) arctan(√(x³ - 2)/√2)`
(`x³ > 2`). -/
theorem problem9_v : Primitive
    (fun x => 2 / 3 * √(x ^ 3 - 2) - 2 * √2 / 3 * arctan (√(x ^ 3 - 2) / √2))
    (fun x => √(x ^ 3 - 2) / x) {x | 2 < x ^ 3} := fun x hx => by
  have hx3 : 2 < x ^ 3 := hx
  have hx0 : 0 < x := by
    by_contra h; push_neg at h; nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (neg_nonneg.mpr h)]
  have hp : 0 < x ^ 3 - 2 := by linarith
  have h2 : (0:ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq := ((hasDerivAt_pow 3 x).sub_const 2).sqrt hp.ne'
  refine p19_hd ((hq.const_mul (2 / 3)).sub ((hq.div_const √2).arctan.const_mul (2 * √2 / 3))) ?_
  pclean
  have hs : 0 < √(x ^ 3 - 2) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have e : 1 + (√(x ^ 3 - 2) / √2) ^ 2 = x ^ 3 / 2 := by
    rw [div_pow, hs2, h22]; ring
  rw [e]
  set s := √(x ^ 3 - 2)
  push_cast
  field_simp
  linear_combination (-1:ℝ) * hs2

/-- Problem 9(vi): `∫ log(x + √(x² - 1)) dx = x log(x + √(x² - 1)) - √(x² - 1)` (`x > 1`). -/
theorem problem9_vi : Primitive (fun x => x * Real.log (x + √(x ^ 2 - 1)) - √(x ^ 2 - 1))
    (fun x => Real.log (x + √(x ^ 2 - 1))) (Ioi 1) := fun x hx => by
  have hx : 1 < x := hx
  have hp : 0 < x ^ 2 - 1 := by nlinarith
  have hs : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hpos : 0 < x + √(x ^ 2 - 1) := by linarith
  have hq := ((hasDerivAt_pow 2 x).sub_const 1).sqrt hp.ne'
  refine p19_hd (((hasDerivAt_id' x).mul (((hasDerivAt_id' x).add hq).log hpos.ne')).sub hq) ?_
  pclean
  set s := √(x ^ 2 - 1)
  have := hpos.ne'
  norm_num
  field_simp
  linear_combination (0:ℝ) * hs2

/-- Problem 9(vii): `∫ log(x + √x) dx = x log(x + √x) - x + √x - log(1 + √x)` (`x > 0`). -/
theorem problem9_vii : Primitive (fun x => x * Real.log (x + √x) - x + √x - Real.log (1 + √x))
    (fun x => Real.log (x + √x)) (Ioi 0) := fun x hx => by
  have hx : 0 < x := hx
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hs2 := Real.sq_sqrt hx.le
  have hq := (hasDerivAt_id' x).sqrt hx.ne'
  refine p19_hd (((((hasDerivAt_id' x).mul (((hasDerivAt_id' x).add hq).log (show x + √x ≠ 0 by positivity))).sub
    (hasDerivAt_id' x)).add hq).sub ((hq.const_add 1).log (show 1 + √x ≠ 0 by positivity))) ?_
  pclean
  set s := √x
  have : x + s ≠ 0 := by positivity
  have : 1 + s ≠ 0 := by positivity
  field_simp
  linear_combination (-1 - 2 * s) * hs2

/-- Problem 9(viii): `∫ dx/(x - x^{3/5}) = (5/2) log|x^{2/5} - 1|` (`x > 0`, `x ≠ 1`);
substitute `u = x^{1/5}`. -/
theorem problem9_viii : Primitive (fun x => 5 / 2 * Real.log |x ^ ((2:ℝ) / 5) - 1|)
    (fun x => 1 / (x - x ^ ((3:ℝ) / 5))) {x | 0 < x ∧ x ≠ 1} := by
  simp only [Real.log_abs]
  intro x hx
  have hx0 : 0 < x := hx.1
  have hne : x ^ ((2:ℝ) / 5) - 1 ≠ 0 := by
    intro h
    have h1 : x ^ ((2:ℝ) / 5) = 1 := by linarith
    have := congrArg (fun t => t ^ ((5:ℝ) / 2)) h1
    rw [← Real.rpow_mul hx0.le, Real.one_rpow] at this
    norm_num at this
    exact hx.2 this
  have hd : HasDerivAt (fun y => y ^ ((2:ℝ) / 5)) (2 / 5 * x ^ ((2:ℝ) / 5 - 1)) x :=
    hasDerivAt_rpow_const (Or.inl hx0.ne')
  refine p19_hd (((hd.sub_const 1).log hne).const_mul (5 / 2)) ?_
  pclean
  -- write everything through `u = x^{1/5}`
  set u := x ^ ((1:ℝ) / 5) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
  have hx5 : x = u ^ 5 := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h2 : x ^ ((2:ℝ) / 5) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h3 : x ^ ((3:ℝ) / 5) = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hm : x ^ ((2:ℝ) / 5 - 1) = u ^ 2 / x := by rw [Real.rpow_sub hx0, Real.rpow_one, h2]
  rw [hm, h2, h3]
  rw [h2] at hne
  have hne2 : x - u ^ 3 ≠ 0 := by
    rw [hx5, show u ^ 5 - u ^ 3 = u ^ 3 * (u ^ 2 - 1) by ring]
    exact mul_ne_zero (by positivity) hne
  rw [hx5] at hne2 ⊢
  field_simp

/-- Problem 9(ix): `∫ (arcsin x)² dx = x (arcsin x)² + 2√(1 - x²) arcsin x - 2x` (`|x| < 1`). -/
theorem problem9_ix : Primitive
    (fun x => x * arcsin x ^ 2 + 2 * √(1 - x ^ 2) * arcsin x - 2 * x)
    (fun x => arcsin x ^ 2) (Ioo (-1) 1) := fun x hx => by
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hp
  have ha := hasDerivAt_arcsin (by linarith [hx.1] : x ≠ -1) (by linarith [hx.2])
  have hq := ((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne'
  refine p19_hd ((((hasDerivAt_id' x).mul (ha.pow 2)).add ((hq.const_mul 2).mul ha)).sub
    ((hasDerivAt_id' x).const_mul 2)) ?_
  pclean
  set s := √(1 - x ^ 2)
  push_cast
  field_simp
  ring

/-- Problem 9(x): `∫ x⁵ arctan(x²) dx = (x⁶/6) arctan(x²) - x⁴/12 + (1/12) log(1 + x⁴)`. -/
theorem problem9_x : Primitive
    (fun x => x ^ 6 / 6 * arctan (x ^ 2) - x ^ 4 / 12 + Real.log (1 + x ^ 4) / 12)
    (fun x => x ^ 5 * arctan (x ^ 2)) univ := fun x _ => by
  have hq : (0:ℝ) < 1 + x ^ 4 := by positivity
  refine p19_hd (((((hasDerivAt_pow 6 x).div_const 6).mul (hasDerivAt_pow 2 x).arctan).sub
    ((hasDerivAt_pow 4 x).div_const 12)).add
    ((((hasDerivAt_pow 4 x).const_add 1).log hq.ne').div_const 12)) ?_
  pclean
  have : (1:ℝ) + (x ^ 2) ^ 2 ≠ 0 := by positivity
  have := hq.ne'
  push_cast
  field_simp
  ring

/-! ## Problem 10: the substitutions `x = sinh u`, `x = cosh u` -/

theorem p19_sqrt_one_add_sinh_sq (u : ℝ) : √(1 + sinh u ^ 2) = cosh u := by
  rw [show 1 + sinh u ^ 2 = cosh u ^ 2 by rw [Real.cosh_sq]; ring,
    Real.sqrt_sq (Real.cosh_pos u).le]

theorem p19_sqrt_cosh_sq_sub_one {u : ℝ} (hu : 0 ≤ u) : √(cosh u ^ 2 - 1) = sinh u := by
  rw [show cosh u ^ 2 - 1 = sinh u ^ 2 by rw [Real.cosh_sq]; ring,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hu)]

/-- Problem 10 / 4(ii): `∫ dx/√(1 + x²) = arsinh x`; the substitution `x = sinh u` turns the
integrand into `1`. -/
theorem problem10_ii : Primitive arsinh (fun x => 1 / √(1 + x ^ 2)) univ ∧
    (∀ x, arsinh x = Real.log (x + √(1 + x ^ 2))) ∧
    ∀ u, 1 / √(1 + sinh u ^ 2) * cosh u = 1 := by
  refine ⟨fun x _ => p19_hd (Real.hasDerivAt_arsinh x) (by pclean; rw [one_div]), fun x => rfl,
    fun u => ?_⟩
  rw [p19_sqrt_one_add_sinh_sq]
  field_simp [(Real.cosh_pos u).ne']

/-- Problem 10 / 4(iii): with `x = cosh u` (`u > 0`) the integrand of `∫ dx/√(x² - 1)` becomes
`1`, and indeed `log(x + √(x² - 1)) = u`. -/
theorem problem10_iii {u : ℝ} (hu : 0 < u) :
    1 / √(cosh u ^ 2 - 1) * sinh u = 1 ∧ Real.log (cosh u + √(cosh u ^ 2 - 1)) = u := by
  rw [p19_sqrt_cosh_sq_sub_one hu.le]
  refine ⟨?_, ?_⟩
  · have := Real.sinh_pos_iff.mpr hu
    field_simp
  · rw [Real.cosh_add_sinh, Real.log_exp]

/-- Problem 10 / 4(iv): with `x = cosh u` the integral `∫ dx/(x√(x² - 1))` becomes
`∫ du/cosh u = arctan(sinh u)`; in terms of `x`, `∫ dx/(x√(x² - 1)) = arctan √(x² - 1)`. -/
theorem problem10_iv :
    (∀ u, 0 < u → 1 / (cosh u * √(cosh u ^ 2 - 1)) * sinh u = 1 / cosh u) ∧
    Primitive (fun u => arctan (sinh u)) (fun u => 1 / cosh u) univ ∧
    Primitive (fun x => arctan √(x ^ 2 - 1)) (fun x => 1 / (x * √(x ^ 2 - 1))) (Ioi 1) := by
  refine ⟨fun u hu => ?_, fun u _ => ?_, fun x hx => ?_⟩
  · rw [p19_sqrt_cosh_sq_sub_one hu.le]
    have := Real.sinh_pos_iff.mpr hu
    have := Real.cosh_pos u
    field_simp
  · refine p19_hd (Real.hasDerivAt_sinh u).arctan ?_
    pclean
    have hc := Real.cosh_pos u
    rw [show 1 + sinh u ^ 2 = cosh u ^ 2 by rw [Real.cosh_sq]; ring]
    field_simp
  · have hx : 1 < x := hx
    have hp : 0 < x ^ 2 - 1 := by nlinarith
    have hs : 0 < √(x ^ 2 - 1) := Real.sqrt_pos.mpr hp
    refine p19_hd (((hasDerivAt_pow 2 x).sub_const 1).sqrt hp.ne').arctan ?_
    pclean
    rw [Real.sq_sqrt hp.le]
    have : (0:ℝ) < x := by linarith
    norm_num
    field_simp

/-- Problem 10 / 4(vi): with `x = sinh u` the integral `∫ dx/(x√(1 + x²))` becomes
`∫ du/sinh u = log|sinh u/(1 + cosh u)| = log|tanh(u/2)|`, and back in terms of `x` this is
`log|x/(1 + √(1 + x²))|`, the answer of Problem 4(vi). -/
theorem problem10_vi :
    (∀ u, u ≠ 0 → 1 / (sinh u * √(1 + sinh u ^ 2)) * cosh u = 1 / sinh u) ∧
    Primitive (fun u => Real.log |sinh u / (1 + cosh u)|) (fun u => 1 / sinh u) {u | u ≠ 0} ∧
    ∀ x, sinh (arsinh x) / (1 + cosh (arsinh x)) = x / (1 + √(1 + x ^ 2)) := by
  refine ⟨fun u hu => ?_, ?_, fun x => ?_⟩
  · rw [p19_sqrt_one_add_sinh_sq]
    have := Real.cosh_pos u
    have : sinh u ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
    field_simp
  · simp only [Real.log_abs]
    intro u hu
    have hu : u ≠ 0 := hu
    have hs : sinh u ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
    have hc : 0 < 1 + cosh u := by linarith [Real.cosh_pos u]
    refine p19_hd (((Real.hasDerivAt_sinh u).div ((Real.hasDerivAt_cosh u).const_add 1)
      hc.ne').log (div_ne_zero hs hc.ne')) ?_
    pclean
    field_simp
    have := Real.cosh_sq u
    linear_combination (1:ℝ) * this
  · rw [Real.sinh_arsinh, Real.cosh_arsinh]

/-- Problem 10 / 4(ix): with `x = sinh u`, `∫ √(1 + x²) dx = ∫ cosh² u du = (u + sinh u cosh u)/2`,
i.e. `(arsinh x + x√(1 + x²))/2`. -/
theorem problem10_ix :
    (∀ u, √(1 + sinh u ^ 2) * cosh u = cosh u ^ 2) ∧
    Primitive (fun u => (u + sinh u * cosh u) / 2) (fun u => cosh u ^ 2) univ ∧
    Primitive (fun x => (arsinh x + x * √(1 + x ^ 2)) / 2) (fun x => √(1 + x ^ 2)) univ := by
  refine ⟨fun u => by rw [p19_sqrt_one_add_sinh_sq]; ring, fun u _ => ?_, fun x _ => ?_⟩
  · refine p19_hd (((hasDerivAt_id' u).add ((Real.hasDerivAt_sinh u).mul
      (Real.hasDerivAt_cosh u))).div_const 2) ?_
    pclean
    have := Real.cosh_sq u
    linear_combination (-1/2:ℝ) * this
  · have hp : 0 < 1 + x ^ 2 := by positivity
    have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr hp
    have hs2 := Real.sq_sqrt hp.le
    refine p19_hd (((Real.hasDerivAt_arsinh x).add ((hasDerivAt_id' x).mul
      (((hasDerivAt_pow 2 x).const_add 1).sqrt hp.ne'))).div_const 2) ?_
    pclean
    set s := √(1 + x ^ 2)
    norm_num
    field_simp
    linear_combination (-1:ℝ) * hs2

/-- Problem 10 / 4(x): with `x = cosh u` (`u ≥ 0`), `∫ √(x² - 1) dx = ∫ sinh² u du
= (sinh u cosh u - u)/2`. -/
theorem problem10_x :
    (∀ u, 0 ≤ u → √(cosh u ^ 2 - 1) * sinh u = sinh u ^ 2) ∧
    Primitive (fun u => (sinh u * cosh u - u) / 2) (fun u => sinh u ^ 2) univ := by
  refine ⟨fun u hu => by rw [p19_sqrt_cosh_sq_sub_one hu]; ring, fun u _ => ?_⟩
  refine p19_hd ((((Real.hasDerivAt_sinh u).mul (Real.hasDerivAt_cosh u)).sub
    (hasDerivAt_id' u)).div_const 2) ?_
  pclean
  have := Real.cosh_sq u
  linear_combination (1/2:ℝ) * this

/-! ## Problem 11: the substitution `t = tan(x/2)` -/

/-- The half-angle formulas: with `t = tan(x/2)`, `sin x = 2t/(1 + t²)` and
`cos x = (1 - t²)/(1 + t²)` (Problem 15-17). -/
theorem p19_half_angle {x : ℝ} (hc : cos (x / 2) ≠ 0) :
    sin x = 2 * tan (x / 2) / (1 + tan (x / 2) ^ 2) ∧
      cos x = (1 - tan (x / 2) ^ 2) / (1 + tan (x / 2) ^ 2) := by
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h1 := Real.sin_sq_add_cos_sq (x / 2)
  have hcx : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    have : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
    rw [this]; linear_combination h1
  rw [Real.tan_eq_sin_div_cos, hs, hcx]
  constructor
  · field_simp; linear_combination (sin (x / 2)) * h1
  · field_simp; linear_combination (cos (x / 2) ^ 2 - sin (x / 2) ^ 2) * h1

/-- The substitution: `x = 2 arctan t` on `(-π, π)`, and `d/dx tan(x/2) = (1 + t²)/2`. -/
theorem p19_half_subst {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    2 * arctan (tan (x / 2)) = x ∧
      HasDerivAtPoint (fun y => tan (y / 2)) x ((1 + tan (x / 2) ^ 2) / 2) := by
  have hx2 : x / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc : cos (x / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hx2).ne'
  refine ⟨by rw [Real.arctan_tan hx2.1 hx2.2]; ring, ?_⟩
  refine p19_hd (p19_tan ((hasDerivAt_id' x).div_const 2) hc) ?_
  pclean
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq (x / 2)

/-- Problem 11(i): `∫ dx/(1 + sin x) = -2/(1 + tan(x/2))`. -/
theorem problem11_i : Primitive (fun x => -2 / (1 + tan (x / 2))) (fun x => 1 / (1 + sin x))
    {x | cos (x / 2) ≠ 0 ∧ 1 + tan (x / 2) ≠ 0} := fun x hx => by
  have hc := hx.1
  refine p19_hd ((hasDerivAt_const x (-2:ℝ)).div ((p19_tan ((hasDerivAt_id' x).div_const 2)
    hc).const_add 1) hx.2) ?_
  pclean
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h1 := Real.sin_sq_add_cos_sq (x / 2)
  have hne : cos (x / 2) + sin (x / 2) ≠ 0 := by
    intro h; apply hx.2; rw [Real.tan_eq_sin_div_cos]; field_simp; linarith
  have hsx : 1 + sin x = (cos (x / 2) + sin (x / 2)) ^ 2 := by
    rw [hs]; linear_combination (-1:ℝ) * h1
  rw [hsx, Real.tan_eq_sin_div_cos]
  field_simp
  ring

/-- Problem 11(i), comparison with Problem 1(viii): where both are defined,
`tan x - sec x = -2/(1 + tan(x/2)) + 1`, so the two primitives differ by a constant. -/
theorem problem11_i_compare {x : ℝ} (hc : cos x ≠ 0) (hc2 : cos (x / 2) ≠ 0)
    (ht : 1 + tan (x / 2) ≠ 0) : tan x - 1 / cos x = -2 / (1 + tan (x / 2)) + 1 := by
  have hs : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have h1 := Real.sin_sq_add_cos_sq (x / 2)
  have hcx : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    have : cos x = 2 * cos (x / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
    rw [this]; linear_combination h1
  have hne : cos (x / 2) + sin (x / 2) ≠ 0 := by
    intro h; apply ht; rw [Real.tan_eq_sin_div_cos]; field_simp; linarith
  have hne2 : cos (x / 2) - sin (x / 2) ≠ 0 := by
    intro h; apply hc; rw [hcx]
    have : cos (x / 2) = sin (x / 2) := by linarith
    rw [this]; ring
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hs, hcx]
  rw [show cos (x / 2) ^ 2 - sin (x / 2) ^ 2 = (cos (x / 2) - sin (x / 2)) *
    (cos (x / 2) + sin (x / 2)) by ring]
  field_simp
  linear_combination (1:ℝ) * h1

/-- Problem 11(ii): `∫ dx/(1 - sin² x) = tan x` (`cos x ≠ 0`). -/
theorem problem11_ii : Primitive tan (fun x => 1 / (1 - sin x ^ 2)) {x | cos x ≠ 0} :=
  fun x hx => by
  have hc : cos x ≠ 0 := hx
  refine p19_hd (hasDerivAt_tan hc) ?_
  pclean
  rw [show 1 - sin x ^ 2 = cos x ^ 2 by linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq x]

/-- Problem 11(ii), why `t = tan x` is better: the integrand depends only on `sin² x`, and with
`t = tan x`, `sin² x = t²/(1 + t²)`, `dx = dt/(1 + t²)`, so `dx/(1 - sin² x) = dt`. -/
theorem problem11_ii_why {x : ℝ} (hc : cos x ≠ 0) :
    sin x ^ 2 = tan x ^ 2 / (1 + tan x ^ 2) ∧
      1 / (1 - sin x ^ 2) * (1 / (1 + tan x ^ 2)) = 1 := by
  have h1 := Real.sin_sq_add_cos_sq x
  rw [Real.tan_eq_sin_div_cos]
  constructor
  · field_simp; linear_combination (sin x ^ 2) * h1
  · rw [show 1 - sin x ^ 2 = cos x ^ 2 by linear_combination (-1:ℝ) * h1]
    field_simp
    linear_combination (-1:ℝ) * h1

/-- Problem 11(iii): with `r = √(a² + b²) > 0`,
`∫ dx/(a sin x + b cos x) = (1/r) log|(r - a cos x + b sin x)/(a sin x + b cos x)|`
(which is `(1/r) log|tan((x + θ)/2)|` with `cos θ = a/r`, `sin θ = b/r`, Problem 15-8). -/
theorem problem11_iii {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) : Primitive
    (fun x => Real.log |(√(a ^ 2 + b ^ 2) - a * cos x + b * sin x) / (a * sin x + b * cos x)|
      / √(a ^ 2 + b ^ 2))
    (fun x => 1 / (a * sin x + b * cos x)) {x | a * sin x + b * cos x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hD : a * sin x + b * cos x ≠ 0 := hx
  have hp : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  set r := √(a ^ 2 + b ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hp.le
  have h1 := Real.sin_sq_add_cos_sq x
  -- `N = r - (a cos x - b sin x) > 0` since `(a cos x - b sin x)² + D² = r²` and `D ≠ 0`
  have hsum : (a * cos x - b * sin x) ^ 2 + (a * sin x + b * cos x) ^ 2 = r ^ 2 := by
    rw [hr2]; linear_combination (a ^ 2 + b ^ 2) * h1
  have hN : 0 < r - a * cos x + b * sin x := by
    have hlt : (a * cos x - b * sin x) ^ 2 < r ^ 2 := by
      have := pow_pos (abs_pos.mpr hD) 2; rw [sq_abs] at this; linarith
    have := abs_lt_of_sq_lt_sq' hlt hr0.le
    linarith [this.2]
  have hNd : HasDerivAt (fun y => r - a * cos y + b * sin y) (a * sin x + b * cos x) x := by
    refine ((((hasDerivAt_cos x).const_mul a).const_sub r).add
      ((hasDerivAt_sin x).const_mul b)).congr_deriv ?_
    ring
  have hDd : HasDerivAt (fun y => a * sin y + b * cos y) (a * cos x - b * sin x) x := by
    refine (((hasDerivAt_sin x).const_mul a).add ((hasDerivAt_cos x).const_mul b)).congr_deriv ?_
    ring
  refine p19_hd (((hNd.div hDd hD).log (div_ne_zero hN.ne' hD)).div_const r) ?_
  have hN' := hN.ne'
  pclean
  field_simp
  rw [div_eq_iff (show 0 < r - a * cos x + sin x * b by linarith).ne']
  linear_combination hsum

/-- Problem 11(iv): `∫ sin² x dx = (x - sin x cos x)/2`. -/
theorem problem11_iv : Primitive (fun x => (x - sin x * cos x) / 2) (fun x => sin x ^ 2) univ :=
  fun x _ => by
  refine p19_hd (((hasDerivAt_id' x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).div_const 2) ?_
  pclean
  linear_combination (-1/2:ℝ) * Real.sin_sq_add_cos_sq x

/-- Problem 11(iv) via `t = tan(x/2)`: the integral becomes `∫ 8t²/(1 + t²)³ dt
= arctan t + t(t² - 1)/(1 + t²)²`, which agrees with `(x - sin x cos x)/2` for `|x| < π`. -/
theorem problem11_iv_t :
    Primitive (fun t => arctan t + t * (t ^ 2 - 1) / (1 + t ^ 2) ^ 2)
      (fun t => 8 * t ^ 2 / (1 + t ^ 2) ^ 3) univ ∧
    ∀ x ∈ Ioo (-π) π, arctan (tan (x / 2)) + tan (x / 2) * (tan (x / 2) ^ 2 - 1)
      / (1 + tan (x / 2) ^ 2) ^ 2 = (x - sin x * cos x) / 2 := by
  refine ⟨fun t _ => ?_, fun x hx => ?_⟩
  · have hq : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
    refine p19_hd ((Real.hasDerivAt_arctan t).add (((hasDerivAt_id' t).mul
      ((hasDerivAt_pow 2 t).sub_const 1)).div (((hasDerivAt_pow 2 t).const_add 1).pow 2)
      (pow_ne_zero 2 hq))) ?_
    pclean
    push_cast
    field_simp
    ring
  · obtain ⟨h2, _⟩ := p19_half_subst hx
    have hx2 : x / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hc : cos (x / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hx2).ne'
    obtain ⟨hs, hcx⟩ := p19_half_angle hc
    have : arctan (tan (x / 2)) = x / 2 := by linarith
    rw [this, hs, hcx]
    have : (1:ℝ) + tan (x / 2) ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Problem 11(v): `∫ dx/(3 + 5 sin x) = (1/4) log|(3 tan(x/2) + 1)/(tan(x/2) + 3)|`. -/
theorem problem11_v : Primitive
    (fun x => Real.log |(3 * tan (x / 2) + 1) / (tan (x / 2) + 3)| / 4)
    (fun x => 1 / (3 + 5 * sin x)) {x | cos (x / 2) ≠ 0 ∧ 3 + 5 * sin x ≠ 0} := by
  simp only [Real.log_abs]
  intro x hx
  have hc := hx.1
  obtain ⟨hs, _⟩ := p19_half_angle hc
  set t := tan (x / 2) with ht
  have hq : (1:ℝ) + t ^ 2 ≠ 0 := by positivity
  have hprod : (3 * t + 1) * (t + 3) = (1 + t ^ 2) * (3 + 5 * sin x) := by
    rw [hs]; field_simp; ring
  have hne : (3 * t + 1) * (t + 3) ≠ 0 := by rw [hprod]; exact mul_ne_zero hq hx.2
  have h1 : 3 * t + 1 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : t + 3 ≠ 0 := right_ne_zero_of_mul hne
  have hT := p19_tan ((hasDerivAt_id' x).div_const 2) hc
  refine p19_hd ((((hT.const_mul 3).add_const 1).div (hT.add_const 3) h2).log
    (div_ne_zero h1 h2) |>.div_const 4) ?_
  pclean
  rw [← ht]
  have hsec : 1 / cos (x / 2) ^ 2 = 1 + t ^ 2 := by
    rw [ht, Real.tan_eq_sin_div_cos]; field_simp
    linear_combination (-1:ℝ) * Real.sin_sq_add_cos_sq (x / 2)
  rw [hsec, hs]
  have hden : 3 + 5 * (2 * t / (1 + t ^ 2)) = (3 * t + 1) * (t + 3) / (1 + t ^ 2) := by
    field_simp; ring
  rw [hden]
  field_simp
  ring


/-! ## Problem 12: two derivations of `∫ sec` -/

/-- Problem 12(a), the algebra: `1/cos x = ½ (cos x/(1 + sin x) + cos x/(1 - sin x))`. -/
theorem problem12_a_alg {x : ℝ} (hc : cos x ≠ 0) :
    1 / cos x = 1 / 2 * (cos x / (1 + sin x) + cos x / (1 - sin x)) := by
  have h1 := Real.sin_sq_add_cos_sq x
  have hs1 : 1 + sin x ≠ 0 := by
    intro h; apply hc; nlinarith [sq_nonneg (cos x)]
  have hs2 : 1 - sin x ≠ 0 := by
    intro h; apply hc; nlinarith [sq_nonneg (cos x)]
  field_simp
  linear_combination (-2:ℝ) * h1

/-- Problem 12(a), the sign: `∫ cos x/(1 - sin x) dx = -log(1 - sin x)`. -/
theorem problem12_a_minus : Primitive (fun x => -Real.log (1 - sin x))
    (fun x => cos x / (1 - sin x)) {x | sin x < 1} := fun x hx => by
  have hx' : (1:ℝ) - sin x ≠ 0 := by simp only [mem_setOf_eq] at hx; linarith
  refine p19_hd ((((hasDerivAt_sin x).const_sub 1).log hx').neg) ?_
  pclean; field_simp

/-- Problem 12(a): `½ log(1 + sin x) - ½ log(1 - sin x)` is a primitive of `sec` wherever
`cos x ≠ 0`, and it equals `log(sec x + tan x)` where `cos x > 0`. -/
theorem problem12_a :
    Primitive (fun x => 1 / 2 * (Real.log (1 + sin x) - Real.log (1 - sin x)))
      (fun x => 1 / cos x) {x | cos x ≠ 0} ∧
    ∀ x, 0 < cos x →
      1 / 2 * (Real.log (1 + sin x) - Real.log (1 - sin x)) = Real.log (1 / cos x + tan x) := by
  have hbd : ∀ x, cos x ≠ 0 → 0 < 1 + sin x ∧ 0 < 1 - sin x := by
    intro x hc
    have h1 := Real.sin_sq_add_cos_sq x
    have hc2 : 0 < cos x ^ 2 := by positivity
    constructor <;> nlinarith [Real.neg_one_le_sin x, Real.sin_le_one x]
  refine ⟨fun x hx => ?_, fun x hc => ?_⟩
  · have hc : cos x ≠ 0 := hx
    obtain ⟨hp, hm⟩ := hbd x hc
    refine p19_hd (((((hasDerivAt_sin x).const_add 1).log hp.ne').sub
      (((hasDerivAt_sin x).const_sub 1).log hm.ne')).const_mul (1 / 2)) ?_
    pclean
    rw [problem12_a_alg hc]
    field_simp
    ring
  · obtain ⟨hp, hm⟩ := hbd x hc.ne'
    have h1 := Real.sin_sq_add_cos_sq x
    have key : 1 / cos x + tan x = (1 + sin x) / cos x := by
      rw [Real.tan_eq_sin_div_cos]; field_simp
    have hsq : (1 + sin x) / (1 - sin x) = ((1 + sin x) / cos x) ^ 2 := by
      field_simp
      linear_combination h1
    rw [key, ← Real.log_div hp.ne' hm.ne', hsq, Real.log_pow]
    push_cast; ring

/-- Problem 12(b): with `t = tan(x/2)` and `|x| < π/2`,
`sec x + tan x = (1 + t)/(1 - t) = tan(x/2 + π/4)`; so `∫ sec x dx = log((1 + t)/(1 - t))
= log tan(x/2 + π/4)`. -/
theorem problem12_b_identity {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    1 / cos x + tan x = (1 + tan (x / 2)) / (1 - tan (x / 2)) ∧
      (1 + tan (x / 2)) / (1 - tan (x / 2)) = tan (x / 2 + π / 4) := by
  have hcx : 0 < cos x := Real.cos_pos_of_mem_Ioo hx
  have hx2 : x / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, Real.pi_pos],
    by linarith [hx.2, Real.pi_pos]⟩
  have hc2 : 0 < cos (x / 2) := Real.cos_pos_of_mem_Ioo hx2
  obtain ⟨hs, hc⟩ := p19_half_angle hc2.ne'
  set t := tan (x / 2) with ht
  have hq : (0:ℝ) < 1 + t ^ 2 := by positivity
  have ht1 : t ^ 2 < 1 := by
    rw [hc] at hcx
    have := (div_pos_iff_of_pos_right hq).mp hcx
    linarith
  have hp : 0 < 1 + t := by nlinarith
  have hm : 0 < 1 - t := by nlinarith
  constructor
  · rw [Real.tan_eq_sin_div_cos, hs, hc]
    have : (1:ℝ) - t ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  · have hsin : sin (x / 2 + π / 4) = (sin (x / 2) + cos (x / 2)) * (√2 / 2) := by
      rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have hcos : cos (x / 2 + π / 4) = (cos (x / 2) - sin (x / 2)) * (√2 / 2) := by
      rw [Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have hs2 : (0:ℝ) < √2 / 2 := by positivity
    have htd : t = sin (x / 2) / cos (x / 2) := by rw [ht, Real.tan_eq_sin_div_cos]
    have hne : cos (x / 2) - sin (x / 2) ≠ 0 := by
      intro h
      have : t = 1 := by rw [htd, show sin (x / 2) = cos (x / 2) by linarith, div_self hc2.ne']
      linarith
    rw [Real.tan_eq_sin_div_cos, hsin, hcos, htd]
    field_simp
    ring

/-- Problem 12(b): `log((1 + tan(x/2))/(1 - tan(x/2)))` and `log tan(x/2 + π/4)` are
primitives of `sec` on `(-π/2, π/2)`. -/
theorem problem12_b :
    Primitive (fun x => Real.log ((1 + tan (x / 2)) / (1 - tan (x / 2)))) (fun x => 1 / cos x)
      (Ioo (-(π / 2)) (π / 2)) ∧
    Primitive (fun x => Real.log (tan (x / 2 + π / 4))) (fun x => 1 / cos x)
      (Ioo (-(π / 2)) (π / 2)) := by
  have base : ∀ G : ℝ → ℝ, (∀ y ∈ Ioo (-(π / 2)) (π / 2), G y = Real.log (1 / cos y + tan y)) →
      Primitive G (fun x => 1 / cos x) (Ioo (-(π / 2)) (π / 2)) := by
    intro G hG x hx
    have h0 := Bridge.to_hasDerivAt (ex_sec x (Real.cos_pos_of_mem_Ioo hx))
    refine Bridge.of_hasDerivAt (h0.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hG y hy
  refine ⟨base _ fun y hy => by rw [(problem12_b_identity hy).1],
    base _ fun y hy => by rw [(problem12_b_identity hy).1, (problem12_b_identity hy).2]⟩

/-! ## Problem 13: where does the constant come from? -/

/-- Problem 13.  The equation `∫ eˣ sin x dx = eˣ sin x - eˣ cos x - ∫ eˣ sin x dx` means:
for any primitive `H₂` of `eˣ sin x`, the function `eˣ sin x - eˣ cos x - H₂` is again a
primitive `H₁` — *not necessarily the same one*.  Solving `H₁ = eˣ sin x - eˣ cos x - H₂`
gives `H₁ = F + C`, `H₂ = F - C` with `F = eˣ(sin x - cos x)/2`: the constant is the
difference between the two primitives; and every `F + C` is a primitive. -/
theorem problem13 :
    (∀ H, Primitive H (fun x => exp x * sin x) univ →
      Primitive (fun x => exp x * sin x - exp x * cos x - H x) (fun x => exp x * sin x) univ) ∧
    (∀ H₁ H₂, Primitive H₁ (fun x => exp x * sin x) univ →
      Primitive H₂ (fun x => exp x * sin x) univ →
      (∀ x, H₁ x = exp x * sin x - exp x * cos x - H₂ x) →
      ∃ C, ∀ x, H₁ x = exp x * (sin x - cos x) / 2 + C ∧
        H₂ x = exp x * (sin x - cos x) / 2 - C) ∧
    (∀ C, Primitive (fun x => exp x * (sin x - cos x) / 2 + C) (fun x => exp x * sin x) univ) := by
  refine ⟨fun H hH x _ => ?_, fun H₁ H₂ h1 h2 heq => ?_, fun C x _ => ?_⟩
  · have hd := Bridge.to_hasDerivAt (hH x trivial)
    refine p19_hd ((((hasDerivAt_exp x).mul (hasDerivAt_sin x)).sub
      ((hasDerivAt_exp x).mul (hasDerivAt_cos x))).sub hd) ?_
    pclean; ring
  · obtain ⟨C, hC⟩ := ex_exp_sin_parts h2
    refine ⟨-C / 2, fun x => ⟨?_, ?_⟩⟩
    · rw [heq x]; linarith [hC x]
    · linarith [hC x]
  · refine p19_hd ((((hasDerivAt_exp x).mul ((hasDerivAt_sin x).sub (hasDerivAt_cos x))).div_const
      2).add_const C) ?_
    pclean; ring

/-! ## Problem 14 -/

/-- Problem 14: if `f''` is continuous, `∫₀^π (f + f'') sin = 2` and `f(π) = 1`, then
`f(0) = 1` (because `(f' sin - f cos)' = (f + f'') sin`, so the integral is `f(π) + f(0)`). -/
theorem problem14 {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hc : Cont f'')
    (h : integral (fun x => (f x + f'' x) * sin x) 0 π = 2) (hπ : f π = 1) : f 0 = 1 := by
  have hd : ∀ x, HasDerivAt f (f' x) x := fun x => Bridge.to_hasDerivAt (hf x)
  have hd' : ∀ x, HasDerivAt f' (f'' x) x := fun x => Bridge.to_hasDerivAt (hf' x)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hf''c : Continuous f'' := continuous_iff_continuousAt.mpr fun x =>
    Bridge.to_continuousAt (hc x)
  have hP : Primitive (fun x => f' x * sin x - f x * cos x) (fun x => (f x + f'' x) * sin x)
      univ := prim fun x _ => by
    refine (((hd' x).mul (hasDerivAt_sin x)).sub ((hd x).mul (hasDerivAt_cos x))).congr_deriv ?_
    ring
  rw [integral_eq_sub_all (by fun_prop) hP] at h
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero] at h
  linarith

/-! ## Problem 15: `∫ f⁻¹` -/

/-- Problem 15(a): `∫ arcsin x dx = x arcsin x + √(1 - x²)` (by parts, as for `log`, `arctan`). -/
theorem problem15_a : Primitive (fun x => x * arcsin x + √(1 - x ^ 2)) arcsin (Ioo (-1) 1) :=
  fun x hx => by
  have h1 : x ≠ -1 := by linarith [hx.1]
  have h2 : x ≠ 1 := by linarith [hx.2]
  have hp : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  refine p19_hd (((hasDerivAt_id' x).mul (Real.hasDerivAt_arcsin h1 h2)).add
    (((hasDerivAt_pow 2 x).const_sub 1).sqrt hp.ne')) ?_
  pclean
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hp
  field_simp
  ring

/-- Problem 15(b): if `g = f⁻¹` (`f(g(x)) = x`), `g' ` exists and `F' = f`, then
`∫ g(x) dx = x g(x) - F(g(x))`. -/
theorem problem15_b {f g g' F : ℝ → ℝ} {S : Set ℝ} (hg : ∀ x ∈ S, HasDerivAtPoint g x (g' x))
    (hinv : ∀ x ∈ S, f (g x) = x) (hF : ∀ x ∈ S, HasDerivAtPoint F (g x) (f (g x))) :
    Primitive (fun x => x * g x - F (g x)) g S := fun x hx => by
  have h1 := Bridge.to_hasDerivAt (hg x hx)
  have h2 := Bridge.to_hasDerivAt (hF x hx)
  refine p19_hd (((hasDerivAt_id' x).mul h1).sub (h2.comp x h1)) ?_
  rw [hinv x hx]; ring

/-- Problem 15(b), definite form (compare Problems 12-18 and 14-17):
`∫ₐᵇ f⁻¹ = b f⁻¹(b) - a f⁻¹(a) - ∫_{f⁻¹(a)}^{f⁻¹(b)} f`, here with `F(g(b)) - F(g(a))` for the
last integral. -/
theorem problem15_b_definite {f g g' F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (g' x))
    (hinv : ∀ x ∈ Icc a b, f (g x) = x) (hF : ∀ x ∈ Icc a b, HasDerivAtPoint F (g x) (f (g x))) :
    integral g a b = b * g b - a * g a - (F (g b) - F (g a)) := by
  rw [integral_of_primitive hab (fun x hx => Chapter09.theorem1 ⟨_, hg x hx⟩)
    (problem15_b hg hinv hF)]
  ring

/-! ## Problem 16: `∫ sin⁴` two ways -/

/-- Problem 16(a): `∫ sin⁴ x dx` by the reduction formula,
`-¼ sin³x cos x + ¾ (x - sin x cos x)/2`, and by `sin² x = (1 - cos 2x)/2`,
`3x/8 - sin 2x/4 + sin 4x/32`. -/
theorem problem16_a :
    Primitive (fun x => -(1 / 4) * (sin x ^ 3 * cos x) + 3 / 4 * ((x - sin x * cos x) / 2))
      (fun x => sin x ^ 4) univ ∧
    Primitive (fun x => 3 * x / 8 - sin (2 * x) / 4 + sin (4 * x) / 32) (fun x => sin x ^ 4) univ := by
  refine ⟨?_, ex_sin_four⟩
  have := reduction_sin 2 problem11_iv
  refine primitive_eq_fun this fun x => ?_
  push_cast; ring

/-- Problem 16(b): the impressive identity
`-¼ sin³x cos x - ⅜ sin x cos x = -¼ sin 2x + (1/32) sin 4x`. -/
theorem problem16_b (x : ℝ) :
    -(1 / 4) * (sin x ^ 3 * cos x) - 3 / 8 * (sin x * cos x) = -(sin (2 * x) / 4) + sin (4 * x) / 32 := by
  have h4 : sin (4 * x) = 2 * sin (2 * x) * cos (2 * x) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [h4, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-(1 / 4) * sin x * cos x) * Real.sin_sq_add_cos_sq x

/-! ## Problems 17, 18: reduction to non-elementary integrals -/

/-- Problem 17: `∫ log(log x) dx = x log(log x) - ∫ dx/log x`. -/
theorem problem17 {H : ℝ → ℝ} (hH : Primitive H (fun x => 1 / Real.log x) (Ioi 1)) :
    Primitive (fun x => x * Real.log (Real.log x) - H x) (fun x => Real.log (Real.log x)) (Ioi 1) :=
  fun x hx => by
  have hx1 : (1:ℝ) < x := hx
  have hx0 : x ≠ 0 := by positivity
  have hl : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  refine p19_hd (((hasDerivAt_id' x).mul ((Real.hasDerivAt_log hx0).log hl)).sub
    (Bridge.to_hasDerivAt (hH x hx))) ?_
  pclean; field_simp; ring

/-- Problem 18: `∫ x² e^{-x²} dx = -x e^{-x²}/2 + ½ ∫ e^{-x²} dx`. -/
theorem problem18 {H : ℝ → ℝ} (hH : Primitive H (fun x => exp (-x ^ 2)) univ) :
    Primitive (fun x => -x * exp (-x ^ 2) / 2 + H x / 2) (fun x => x ^ 2 * exp (-x ^ 2)) univ :=
  fun x hx => by
  refine p19_hd ((((hasDerivAt_id' x).neg.mul ((hasDerivAt_pow 2 x).neg.exp)).div_const 2).add
    ((Bridge.to_hasDerivAt (hH x hx)).div_const 2)) ?_
  pclean; push_cast; ring

/-! ## Tools: Spivak's integral versus Mathlib's interval integral, improper integrals -/

open Filter Topology

/-- Functions agreeing on `[a, b]` have the same lower sums there. -/
theorem p19_infOn_congr {f g : ℝ → ℝ} {a b x y : ℝ} (h : ∀ z ∈ Icc a b, f z = g z)
    (hx : a ≤ x) (hy : y ≤ b) : infOn f x y = infOn g x y ∧ supOn f x y = supOn g x y := by
  have : f '' Icc x y = g '' Icc x y := Set.image_congr fun z hz =>
    h z ⟨le_trans hx hz.1, le_trans hz.2 hy⟩
  simp only [infOn, supOn, this, and_self]

theorem p19_sums_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ z ∈ Icc a b, f z = g z) :
    lowerSums f a b = lowerSums g a b ∧ upperSums f a b = upperSums g a b := by
  have key : ∀ P, IsPartition P a b → lowerSum f P = lowerSum g P ∧ upperSum f P = upperSum g P :=
    fun P hP => ⟨chainSum_congr_on (a := a) (b := b) (fun x y hx _ hy => by
        rw [(p19_infOn_congr h hx hy).1]) _ (pts_pairwise P) (pts_sub hP),
      chainSum_congr_on (a := a) (b := b) (fun x y hx _ hy => by
        rw [(p19_infOn_congr h hx hy).2]) _ (pts_pairwise P) (pts_sub hP)⟩
  constructor
  · ext s; constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).1⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).1.symm⟩
  · ext s; constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).2⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).2.symm⟩

/-- Spivak's integral only sees the values on `[a, b]`. -/
theorem p19_integral_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ z ∈ Icc a b, f z = g z) :
    (Integrable f a b ↔ Integrable g a b) ∧ integral f a b = integral g a b := by
  obtain ⟨h1, h2⟩ := p19_sums_congr h
  have hb : BddOn f a b ↔ BddOn g a b := by
    constructor
    · rintro ⟨M, hM⟩; exact ⟨M, fun z hz => h z hz ▸ hM z hz⟩
    · rintro ⟨M, hM⟩; exact ⟨M, fun z hz => (h z hz).symm ▸ hM z hz⟩
  refine ⟨by simp only [Integrable, hb, h1, h2], ?_⟩
  simp only [integral]
  split_ifs with h3 h4
  · rw [h1]
  · exact absurd h4 (not_lt.mpr hab)
  · rfl

/-- A function continuous on `[a, b]` (in Mathlib's sense) is Spivak-integrable there. -/
theorem p19_integrable_of_contOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) : Integrable f a b := by
  set g : ℝ → ℝ := fun x => f (max a (min b x))
  have hg : Continuous g := hc.comp_continuous (by fun_prop)
    (fun x => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩)
  have heq : ∀ z ∈ Icc a b, f z = g z := fun z hz => by
    simp only [g, min_eq_right hz.2, max_eq_right hz.1]
  exact (p19_integral_congr hab.le heq).1.mpr
    (Chapter13.theorem3 hab fun x _ => Bridge.of_continuousAt hg.continuousAt)

/-- **Bridge**: Spivak's integral agrees with Mathlib's interval integral for functions
integrable in both senses. -/
theorem p19_integral_eq_mathlib {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hm : IntervalIntegrable f MeasureTheory.volume a b) : integral f a b = ∫ x in a..b, f x := by
  symm
  apply integral_unique hf hab
  intro P hP
  set G : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have htel := chainSum_telescope G (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
    (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  have hGab : G b - G a = ∫ x in a..b, f x := by simp [G]
  have hI : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f MeasureTheory.volume x y :=
    fun x y hx hxy hy => hm.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hsub : ∀ x y, a ≤ x → x < y → y ≤ b → G y - G x = ∫ t in x..y, f t := by
    intro x y hx hxy hy
    exact intervalIntegral.integral_interval_sub_left (hI a y le_rfl (by linarith) hy)
      (hI a x le_rfl hx (by linarith))
  have hint : ∀ x y, a ≤ x → x < y → y ≤ b → IntervalIntegrable f MeasureTheory.volume x y :=
    fun x y hx hxy hy => hI x y hx hxy.le hy
  constructor
  · rw [← hGab, ← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    rw [hsub x y hx hxy hy]
    have := intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const (hint x y hx hxy hy)
      (fun z hz => infOn_le hf.1 hx hy hz)
    simpa [mul_comm] using this
  · rw [← hGab, ← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    rw [hsub x y hx hxy hy]
    have := intervalIntegral.integral_mono_on hxy.le (hint x y hx hxy hy) intervalIntegrable_const
      (fun z hz => le_supOn hf.1 hx hy hz)
    simpa [mul_comm] using this

/-- The bridge for functions continuous on `[a, b]`, in either order of the endpoints. -/
theorem p19_integral_eq_mathlib' {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (uIcc a b)) :
    integral f a b = ∫ x in a..b, f x := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [uIcc_of_le h.le] at hc
    exact p19_integral_eq_mathlib h (p19_integrable_of_contOn h hc)
      (hc.intervalIntegrable_of_Icc h.le)
  · simp [integral_self]
  · rw [uIcc_of_ge h.le] at hc
    rw [integral_swap, intervalIntegral.integral_symm,
      p19_integral_eq_mathlib h (p19_integrable_of_contOn h hc) (hc.intervalIntegrable_of_Icc h.le)]

/-- The Fundamental Theorem when the derivative is only known inside: if `F` is continuous on
`[a, b]`, `F' = f` on `(a, b)` and `f` is continuous on `[a, b]`, then `∫ₐᵇ f = F(b) - F(a)`. -/
theorem p19_ftc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAtPoint F x (f x)) (hf : ContinuousOn f (Icc a b)) :
    integral f a b = F b - F a := by
  rw [p19_integral_eq_mathlib' (by rwa [uIcc_of_le hab])]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF
    (fun x hx => Bridge.to_hasDerivAt (hd x hx)) (hf.intervalIntegrable_of_Icc hab)

/-! ### Spivak's limits versus filters -/

theorem p19_atTop_iff {g : ℝ → ℝ} {L : ℝ} : ApproachesAtTop g L ↔ Tendsto g atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun x hx => by rw [Real.dist_eq]; exact hN x (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

theorem p19_above_iff {g : ℝ → ℝ} {a L : ℝ} :
    ApproachesAbove g a L ↔ Tendsto g (𝓝[>] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hN⟩ := h ε hε
    refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
    rw [Real.dist_eq] at hxd ⊢
    have hx' : a < x := hx
    exact hN x (by linarith) (by rw [abs_of_pos (by linarith)] at hxd; linarith)
  · intro h ε hε
    obtain ⟨δ, hδ, hN⟩ := h ε hε
    refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
    have := hN (x := x) (show a < x by linarith)
      (by rw [Real.dist_eq, abs_of_pos (by linarith)]; exact h2)
    rwa [Real.dist_eq] at this

theorem p19_below_iff {g : ℝ → ℝ} {a L : ℝ} :
    ApproachesBelow g a L ↔ Tendsto g (𝓝[<] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hN⟩ := h ε hε
    refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
    rw [Real.dist_eq] at hxd ⊢
    have hx' : x < a := hx
    exact hN x (by linarith) (by rw [abs_of_neg (by linarith)] at hxd; linarith)
  · intro h ε hε
    obtain ⟨δ, hδ, hN⟩ := h ε hε
    refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
    have := hN (x := x) (show x < a by linarith)
      (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    rwa [Real.dist_eq] at this

/-! ### Improper integrals (Spivak's, from Problems 14-25ff: `Chapter14.ImpTop`, `ImpLeft`,
`ImpRight`, `ImpZeroTop`) versus Mathlib's integrals -/

/-- If `f` is Mathlib-integrable on `[a, b]` and continuous on `(a, b]`, the improper integral
`∫_{a⁺}^b f` converges to Mathlib's `∫ₐᵇ f`. -/
theorem p19_impLeft_of_mathlib {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm : IntervalIntegrable f MeasureTheory.volume a b) (hc : ContinuousOn f (Ioc a b)) :
    ImpLeft f a b (∫ x in a..b, f x) := by
  refine ⟨fun ε h1 h2 => p19_integrable_of_contOn h2 (hc.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩),
    ?_⟩
  rw [p19_above_iff]
  have hI : MeasureTheory.IntegrableOn f (uIcc a b) MeasureTheory.volume := by
    rw [uIcc_of_le hab.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hm
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hI
  have h1 : Tendsto (fun ε => ∫ x in ε..b, f x) (𝓝[>] a) (𝓝 (∫ x in a..b, f x)) := by
    refine (hcont a left_mem_uIcc).tendsto.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact nhdsWithin_mono _ (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self)
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with ε hε
  exact (p19_integral_eq_mathlib' (hc.mono (by
    rw [uIcc_of_le hε.2.le]; exact fun z hz => ⟨lt_of_lt_of_le hε.1 hz.1, hz.2⟩))).symm

/-- The same at the right end: `∫_a^{b⁻} f` converges to Mathlib's `∫ₐᵇ f`. -/
theorem p19_impRight_of_mathlib {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm : IntervalIntegrable f MeasureTheory.volume a b) (hc : ContinuousOn f (Ico a b)) :
    ImpRight f a b (∫ x in a..b, f x) := by
  refine ⟨fun ε h1 h2 => p19_integrable_of_contOn h1 (hc.mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩),
    ?_⟩
  rw [p19_below_iff]
  have hcont := intervalIntegral.continuousOn_primitive_interval' hm left_mem_uIcc
  have h1 : Tendsto (fun ε => ∫ x in a..ε, f x) (𝓝[<] b) (𝓝 (∫ x in a..b, f x)) := by
    refine (hcont b right_mem_uIcc).tendsto.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
    exact nhdsWithin_mono _ (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self)
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with ε hε
  exact (p19_integral_eq_mathlib' (hc.mono (by
    rw [uIcc_of_le hε.1.le]; exact fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hε.2⟩))).symm

/-- If `f` is Mathlib-integrable on `(a, ∞)` and continuous on `[a, ∞)`, then `∫ₐ^∞ f`
converges (in Spivak's sense) to Mathlib's `∫_{(a,∞)} f`. -/
theorem p19_impTop_of_mathlib {f : ℝ → ℝ} {a : ℝ} (hi : MeasureTheory.IntegrableOn f (Ioi a))
    (hc : ContinuousOn f (Ici a)) : ImpTop f a (∫ x in Ioi a, f x) := by
  refine ⟨fun N hN => p19_integrable_of_contOn hN (hc.mono fun z hz => hz.1), ?_⟩
  rw [p19_atTop_iff]
  refine (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hi tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop a] with N hN
  have hN' : a ≤ N := hN.le
  exact (p19_integral_eq_mathlib' (hc.mono (fun z hz => by
    simp only [id] at hz ⊢; rw [uIcc_of_le hN'] at hz; exact hz.1))).symm


/-! ## Problem 19: `eˣ/(e⁵ˣ + eˣ + 1)` has an elementary primitive -/

/-- Problem 19.  With `u = eˣ` the integral becomes `∫ du/(u⁵ + u + 1)`, the integral of a
rational function: (1) `u⁵ + u + 1 = (u² + u + 1)(u³ - u² + 1)`; (2) any primitive `G` of
`1/(u⁵ + u + 1)` on `(0, ∞)` gives the primitive `G(eˣ)`; (3) by the partial fraction theorem
`1/(u⁵ + u + 1)` is a finite sum of terms `a/(u - α)ʲ` and `(bu + c)/(u² + βu + γ)ʲ`
(irreducible quadratics), each of which has an elementary primitive (see the text). -/
theorem problem19 :
    (∀ u : ℝ, u ^ 5 + u + 1 = (u ^ 2 + u + 1) * (u ^ 3 - u ^ 2 + 1)) ∧
    (∀ G : ℝ → ℝ, Primitive G (fun u => 1 / (u ^ 5 + u + 1)) (Ioi 0) →
      Primitive (fun x => G (exp x)) (fun x => exp x / (exp (5 * x) + exp x + 1)) univ) ∧
    ∃ (A : Finset ℝ) (r : ℝ → ℕ) (B : Finset (ℝ × ℝ)) (s : ℝ × ℝ → ℕ)
      (a : ℝ → ℕ → ℝ) (bb cc : ℝ × ℝ → ℕ → ℝ),
      (∀ b ∈ B, b.1 ^ 2 - 4 * b.2 < 0) ∧
      ∀ x : ℝ, exp x / (exp (5 * x) + exp x + 1) =
        (∑ α ∈ A, ∑ j ∈ Finset.range (r α), a α j / (exp x - α) ^ (j + 1)
          + ∑ b ∈ B, ∑ j ∈ Finset.range (s b),
              (bb b j * exp x + cc b j) / (exp x ^ 2 + b.1 * exp x + b.2) ^ (j + 1)) * exp x := by
  have h5 : ∀ x, exp (5 * x) = exp x ^ 5 := fun x => by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨fun u => by ring, fun G hG x _ => ?_, ?_⟩
  · have hu : (0:ℝ) < exp x := exp_pos x
    have h := (Bridge.to_hasDerivAt (hG (exp x) hu)).comp x (hasDerivAt_exp x)
    refine p19_hd h ?_
    beta_reduce
    rw [h5]; ring
  · obtain ⟨A, r, B, s, a, bb, cc, hB, -, hpf⟩ := partial_fractions_general (1 : Polynomial ℝ)
      (Polynomial.X ^ 5 + Polynomial.X + 1) (by monicity!) (by
        rw [Polynomial.degree_one]
        have : (Polynomial.X ^ 5 + Polynomial.X + 1 : Polynomial ℝ).natDegree = 5 := by
          compute_degree!
        rw [Polynomial.degree_eq_natDegree (by intro h; rw [h] at this; simp at this), this]
        norm_num)
    refine ⟨A, r, B, s, a, bb, cc, hB, fun x => ?_⟩
    have hu : (0:ℝ) < exp x := exp_pos x
    have hq : (Polynomial.X ^ 5 + Polynomial.X + 1 : Polynomial ℝ).eval (exp x) ≠ 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      positivity
    have := hpf (exp x) hq
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at this
    rw [← this, h5]
    field_simp

/-! ## Problem 20: the reduction formulas of the text -/

/-- Problem 20: the reduction formulas for `∫ sinⁿ`, `∫ cosⁿ` and `∫ 1/(x² + 1)ⁿ` (proved in
`Chapter19Text` by integration by parts), restated.
**Correction to Spivak (answer section):** p. 646 prints the third formula as
`∫dx/(1+x²)ⁿ = 1/(2(n-1)) · x/(x²+1)ⁿ⁻¹ - (2n-3)/(2(n-1)) ∫dx/(x²+1)ⁿ⁻¹`; the second sign must
be `+` (already for `n = 2` the printed version gives `x/(2(1+x²)) - ½ arctan x`, whose
derivative is not `1/(1+x²)²`).  Spivak's own second derivation of the same formula, on
p. 647, has the `+`. -/
theorem problem20 (m : ℕ) :
    (∀ G, Primitive G (fun x => sin x ^ m) univ →
      Primitive (fun x => -(1 / ((m : ℝ) + 2)) * (sin x ^ (m + 1) * cos x)
        + ((m : ℝ) + 1) / ((m : ℝ) + 2) * G x) (fun x => sin x ^ (m + 2)) univ) ∧
    (∀ G, Primitive G (fun x => cos x ^ m) univ →
      Primitive (fun x => 1 / ((m : ℝ) + 2) * (cos x ^ (m + 1) * sin x)
        + ((m : ℝ) + 1) / ((m : ℝ) + 2) * G x) (fun x => cos x ^ (m + 2)) univ) ∧
    (∀ G, Primitive G (fun x => 1 / (x ^ 2 + 1) ^ (m + 1)) univ →
      Primitive (fun x => 1 / (2 * (m : ℝ) + 2) * (x / (x ^ 2 + 1) ^ (m + 1))
        + (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * G x) (fun x => 1 / (x ^ 2 + 1) ^ (m + 2)) univ) :=
  ⟨fun G hG => reduction_sin m hG, fun G hG => reduction_cos m hG, fun G hG => reduction_inv m hG⟩

/-- Problem 20, the hint for the third formula: `1/(1+x²)ⁿ = 1/(1+x²)ⁿ⁻¹ - x²/(1+x²)ⁿ`, and
by parts (`x · x/(1+x²)ⁿ`, with `∫ x/(1+x²)ⁿ = -1/(2(n-1)(1+x²)ⁿ⁻¹)`)
`∫ x²/(1+x²)ⁿ = -x/(2(n-1)(1+x²)ⁿ⁻¹) + 1/(2(n-1)) ∫ 1/(1+x²)ⁿ⁻¹` (here `n = m + 2`). -/
theorem problem20_hint (m : ℕ) :
    (∀ x : ℝ, 1 / (1 + x ^ 2) ^ (m + 2) = 1 / (1 + x ^ 2) ^ (m + 1) - x ^ 2 / (1 + x ^ 2) ^ (m + 2)) ∧
    Primitive (fun x => -1 / (2 * ((m : ℝ) + 1) * (1 + x ^ 2) ^ (m + 1)))
      (fun x => x / (1 + x ^ 2) ^ (m + 2)) univ ∧
    ∀ G, Primitive G (fun x => 1 / (1 + x ^ 2) ^ (m + 1)) univ →
      Primitive (fun x => -x / (2 * ((m : ℝ) + 1) * (1 + x ^ 2) ^ (m + 1)) + G x / (2 * ((m : ℝ) + 1)))
        (fun x => x ^ 2 / (1 + x ^ 2) ^ (m + 2)) univ := by
  have hq : ∀ x : ℝ, (1 + x ^ 2) ≠ 0 := fun x => by positivity
  have hm : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
  refine ⟨fun x => ?_, fun x _ => ?_, fun G hG x _ => ?_⟩
  · have := hq x
    field_simp
    ring
  · refine p19_hd ((hasDerivAt_const x (-1:ℝ)).div ((((hasDerivAt_pow 2 x).const_add 1).pow
      (m + 1)).const_mul (2 * ((m : ℝ) + 1))) (mul_ne_zero hm (pow_ne_zero _ (hq x)))) ?_
    have := hq x
    pclean
    push_cast
    field_simp
    ring
  · refine p19_hd (((hasDerivAt_id' x).neg.div ((((hasDerivAt_pow 2 x).const_add 1).pow
      (m + 1)).const_mul (2 * ((m : ℝ) + 1))) (mul_ne_zero hm (pow_ne_zero _ (hq x)))).add
      ((Bridge.to_hasDerivAt (hG x trivial)).div_const _)) ?_
    have := hq x
    pclean
    push_cast
    field_simp
    ring

/-! ## Problem 21: more reduction formulas -/

/-- Problem 21(a): `∫ xⁿ⁺¹ eˣ dx = xⁿ⁺¹ eˣ - (n + 1) ∫ xⁿ eˣ dx`. -/
theorem problem21_a (n : ℕ) {G : ℝ → ℝ} (hG : Primitive G (fun x => x ^ n * exp x) univ) :
    Primitive (fun x => x ^ (n + 1) * exp x - (n + 1) * G x) (fun x => x ^ (n + 1) * exp x) univ :=
  fun x hx => by
  refine p19_hd (((hasDerivAt_pow (n + 1) x).mul (hasDerivAt_exp x)).sub
    ((Bridge.to_hasDerivAt (hG x hx)).const_mul ((n : ℝ) + 1))) ?_
  pclean; push_cast; ring

/-- Problem 21(b): `∫ (log x)ⁿ⁺¹ dx = x (log x)ⁿ⁺¹ - (n + 1) ∫ (log x)ⁿ dx`. -/
theorem problem21_b (n : ℕ) {G : ℝ → ℝ} (hG : Primitive G (fun x => Real.log x ^ n) (Ioi 0)) :
    Primitive (fun x => x * Real.log x ^ (n + 1) - (n + 1) * G x) (fun x => Real.log x ^ (n + 1))
      (Ioi 0) := fun x hx => by
  have hx0 : x ≠ 0 := ne_of_gt hx
  refine p19_hd (((hasDerivAt_id' x).mul ((Real.hasDerivAt_log hx0).pow (n + 1))).sub
    ((Bridge.to_hasDerivAt (hG x hx)).const_mul ((n : ℝ) + 1))) ?_
  pclean; push_cast; field_simp; ring

/-! ## Problem 22 -/

/-- Problem 22: `∫₁^{cosh x} √(t² - 1) dt = cosh x sinh x/2 - x/2` for `x ≥ 0` (the area
computation of Problem 18-6).
**Correction to Spivak:** the formula needs `x ≥ 0`; for `x < 0` the integral is
`x/2 - cosh x sinh x/2` (`problem22_neg`), since `cosh` is even. -/
theorem problem22 {x : ℝ} (hx : 0 ≤ x) :
    integral (fun t => √(t ^ 2 - 1)) 1 (cosh x) = cosh x * sinh x / 2 - x / 2 := by
  set P : ℝ → ℝ := fun t => t * √(t ^ 2 - 1) / 2 - Real.log (t + √(t ^ 2 - 1)) / 2 with hP
  have hpos : ∀ t, 1 ≤ t → 0 < t + √(t ^ 2 - 1) := fun t ht => by
    have := Real.sqrt_nonneg (t ^ 2 - 1); linarith
  have h1 : 1 ≤ cosh x := Real.one_le_cosh x
  rw [p19_ftc h1 (f := fun t => √(t ^ 2 - 1)) (F := P)]
  · have hs : √(cosh x ^ 2 - 1) = sinh x := p19_sqrt_cosh_sq_sub_one hx
    simp only [hP, hs]
    rw [Real.cosh_add_sinh, Real.log_exp]
    norm_num
  · refine ContinuousOn.sub ?_ ?_
    · fun_prop
    · refine ContinuousOn.div_const (ContinuousOn.log (by fun_prop) fun t ht => (hpos t ht.1).ne') _
  · intro t ht
    have ht1 : 1 < t := ht.1
    have hp : 0 < t ^ 2 - 1 := by nlinarith
    have hs : 0 < √(t ^ 2 - 1) := Real.sqrt_pos.mpr hp
    have hs2 : √(t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt hp.le
    have hsd := ((hasDerivAt_pow 2 t).sub_const 1).sqrt hp.ne'
    refine p19_hd ((((hasDerivAt_id' t).mul hsd).div_const 2).sub
      ((((hasDerivAt_id' t).add hsd).log (hpos t ht1.le).ne').div_const 2)) ?_
    have := (hpos t ht1.le).ne'
    pclean
    push_cast
    field_simp
    linear_combination (-(t + √(t ^ 2 - 1))) * hs2
  · fun_prop

/-- Problem 22 for `x < 0`: the integral is `x/2 - cosh x sinh x/2`. -/
theorem problem22_neg {x : ℝ} (hx : x < 0) :
    integral (fun t => √(t ^ 2 - 1)) 1 (cosh x) = x / 2 - cosh x * sinh x / 2 := by
  have := problem22 (x := -x) (by linarith)
  rw [Real.cosh_neg, Real.sinh_neg] at this
  rw [this]; ring

/-! ## Problem 23 -/

/-- Problem 23: `∫ₐᵇ f(x) dx = ∫ₐᵇ f(a + b - x) dx` (substitution `u = a + b - x`), for `f`
continuous on `[a, b]`. -/
theorem problem23 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) :
    integral f a b = integral (fun x => f (a + b - x)) a b := by
  have hc' : ContinuousOn (fun x => f (a + b - x)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hc.comp (by fun_prop) fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [p19_integral_eq_mathlib' (by rwa [uIcc_of_le hab]), p19_integral_eq_mathlib' hc',
    intervalIntegral.integral_comp_sub_left]
  congr 1 <;> ring

/-- Problem 23 via the book's substitution theorem (`Theorem 2`) for `f` continuous
everywhere. -/
theorem problem23' {f : ℝ → ℝ} (hf : Cont f) {a b : ℝ} (hab : a < b) :
    integral f a b = integral (fun x => f (a + b - x)) a b := by
  have h := theorem2 (f := f) (g := fun x => a + b - x) (g' := fun _ => -1) (p := a - 1 - |b|)
    (q := b + 1 + |a|) hab (fun u _ => hf u)
    (fun x hx => ⟨by linarith [hx.2, abs_nonneg b], by linarith [hx.1, abs_nonneg a]⟩)
    (fun x _ => p19_hd ((hasDerivAt_id' x).const_sub (a + b)) (by ring))
    (fun x _ => fun ε hε => ⟨1, one_pos, fun y _ => by simpa using hε⟩)
  simp only [show a + b - a = b by ring, show a + b - b = a by ring] at h
  have hc : Cont (fun x => f (a + b - x)) := fun x =>
    Chapter06.theorem2 (Bridge.of_continuousAt (by fun_prop)) (hf _)
  have e : (fun x => f (a + b - x) * -1) = fun x => -1 * f (a + b - x) := by funext x; ring
  rw [e, integral_mul_all hc] at h
  rw [integral_swap f a b, h]; ring

/-! ## Problem 24: the area of a circle -/

/-- Problem 24: the area `2∫_{-r}^r √(r² - x²) dx` of a circle of radius `r > 0` is `r²` times
the area `2∫_{-1}^1 √(1 - x²) dx` of the unit circle, i.e. `πr²`. -/
theorem problem24 {r : ℝ} (hr : 0 < r) :
    2 * integral (fun x => √(r ^ 2 - x ^ 2)) (-r) r =
        r ^ 2 * (2 * integral (fun x => √(1 - x ^ 2)) (-1) 1) ∧
      2 * integral (fun x => √(1 - x ^ 2)) (-1) 1 = π ∧
      2 * integral (fun x => √(r ^ 2 - x ^ 2)) (-r) r = π * r ^ 2 := by
  have hu : 2 * integral (fun x => √(1 - x ^ 2)) (-1) 1 = π := by
    rw [p19_integral_eq_mathlib' (by fun_prop), integral_sqrt_one_sub_sq]; ring
  have hsc : ∀ x, √(r ^ 2 - x ^ 2) = r * √(1 - (x / r) ^ 2) := fun x => by
    rw [show r ^ 2 - x ^ 2 = r ^ 2 * (1 - (x / r) ^ 2) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hr.le]
  have hr' : 2 * integral (fun x => √(r ^ 2 - x ^ 2)) (-r) r = r ^ 2 * π := by
    rw [p19_integral_eq_mathlib' (by fun_prop)]
    simp_rw [hsc]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun x => √(1 - x ^ 2)) hr.ne', neg_div, div_self hr.ne',
      integral_sqrt_one_sub_sq, smul_eq_mul]
    ring
  refine ⟨by rw [hr', hu], hu, by rw [hr']; ring⟩


/-! ## Problem 25: approximate identities -/

/-- `|∫ₐᵇ g| ≤ ∫ₐᵇ G` when `|g| ≤ G`. -/
theorem p19_abs_integral_le {g G : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : Integrable g a b)
    (hG : Integrable G a b) (h : ∀ x ∈ Icc a b, |g x| ≤ G x) : |integral g a b| ≤ integral G a b := by
  have h1 := problem13_b hab hG hg (fun x hx => (le_abs_self _).trans (h x hx))
  obtain ⟨hi, hv⟩ := theorem6 hab hg (-1)
  have h2 := problem13_b hab hG hi (fun x hx => by
    have := neg_abs_le (g x); have := h x hx; linarith)
  rw [hv] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- A function vanishing on `[a, b]` has integral `0` there. -/
theorem p19_integral_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Icc a b, g x = 0) :
    Integrable g a b ∧ integral g a b = 0 := by
  obtain ⟨h1, h2⟩ := p19_integral_congr hab.le h
  obtain ⟨h3, h4⟩ := integral_const hab 0
  exact ⟨h1.mpr h3, by rw [h2, h4]; ring⟩

/-- `φₕ(x) = (1/h) φ(x/h)`. -/
noncomputable def mollify (φ : ℝ → ℝ) (h : ℝ) : ℝ → ℝ := fun x => 1 / h * φ (x / h)

/-- Problem 25(a): `φₕ(x) = 0` for `|x| ≥ h`, and `∫_{-h}^h φₕ = 1`. -/
theorem problem25_a {φ : ℝ → ℝ} (hφ : Integrable φ (-1) 1) (hz : ∀ x, 1 ≤ |x| → φ x = 0)
    (h1 : integral φ (-1) 1 = 1) {h : ℝ} (hh : 0 < h) :
    (∀ x, h ≤ |x| → mollify φ h x = 0) ∧ Integrable (mollify φ h) (-h) h ∧
      integral (mollify φ h) (-h) h = 1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [mollify]
    rw [hz (x / h) (by rw [abs_div, abs_of_pos hh, le_div_iff₀ hh]; linarith)]; ring
  · have e : (fun t => mollify φ h (h * t)) = fun t => 1 / h * φ t := by
      funext t; simp only [mollify]; congr 2; field_simp
    have hi : Integrable (fun t => mollify φ h (h * t + 0)) (-1) 1 := by
      simp only [add_zero]; rw [e]; exact (theorem6 (by norm_num) hφ _).1
    obtain ⟨hI, hV⟩ := integral_affine (α := h) (β := 0) hh (by norm_num) hi
    simp only [mul_neg, mul_one, add_zero] at hI hV
    refine ⟨hI, ?_⟩
    rw [hV, e, (theorem6 (by norm_num) hφ _).2, h1]; field_simp

/-- For `0 < h < 1`, `φₕ` is integrable on `[-1, 1]` with `∫_{-1}^1 φₕ = 1`. -/
theorem p19_mollify_whole {φ : ℝ → ℝ} (hφ : Integrable φ (-1) 1) (hz : ∀ x, 1 ≤ |x| → φ x = 0)
    (h1 : integral φ (-1) 1 = 1) {h : ℝ} (hh : 0 < h) (hh1 : h < 1) :
    Integrable (mollify φ h) (-1) 1 ∧ integral (mollify φ h) (-1) 1 = 1 := by
  obtain ⟨hzero, hI, hV⟩ := problem25_a hφ hz h1 hh
  obtain ⟨hL, hLv⟩ := p19_integral_zero (g := mollify φ h) (a := -1) (b := -h) (by linarith)
    fun x hx => hzero x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])
  obtain ⟨hR, hRv⟩ := p19_integral_zero (g := mollify φ h) (a := h) (b := 1) hh1
    fun x hx => hzero x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
  have hLI : Integrable (mollify φ h) (-1) h := theorem4_combine (by linarith) (by linarith) hL hI
  have hW : Integrable (mollify φ h) (-1) 1 := theorem4_combine (by linarith) hh1 hLI hR
  refine ⟨hW, ?_⟩
  obtain ⟨-, -, e1⟩ := theorem4_restrict (show (-1:ℝ) < h by linarith) hh1 hW
  obtain ⟨-, -, e2⟩ := theorem4_restrict (show (-1:ℝ) < -h by linarith) (show -h < h by linarith) hLI
  rw [e1, e2, hLv, hRv, hV]; ring

/-- The estimate behind Problem 25(b): if `K ≥ 0` has integral `1` on `[c, d]` and `|f - f(0)|`
is `≤ η` wherever `K ≠ 0`, then `|∫ K f - f(0)| ≤ η`. -/
theorem p19_kernel_est {K f : ℝ → ℝ} {c d η : ℝ} (hcd : c < d) (hK : Integrable K c d)
    (hf : Integrable f c d) (hK0 : ∀ x ∈ Icc c d, 0 ≤ K x) (hK1 : integral K c d = 1)
    (hη : ∀ x ∈ Icc c d, K x ≠ 0 → |f x - f 0| ≤ η) :
    |integral (fun x => K x * f x) c d - f 0| ≤ η := by
  have hKf := problem38 hcd hK hf
  have hK' := (theorem6 hcd hK (f 0)).1
  have e : integral (fun x => K x * f x) c d - f 0
      = integral (fun x => K x * f x - f 0 * K x) c d := by
    rw [integral_sub_fun hcd hKf hK', (theorem6 hcd hK (f 0)).2, hK1]; ring
  rw [e]
  have hηK := (theorem6 hcd hK η).1
  have := p19_abs_integral_le hcd (integrable_sub_fun hcd hKf hK') hηK (fun x hx => by
    show |K x * f x - f 0 * K x| ≤ η * K x
    rw [show K x * f x - f 0 * K x = K x * (f x - f 0) by ring, abs_mul, abs_of_nonneg (hK0 x hx)]
    rcases eq_or_ne (K x) 0 with h0 | h0
    · rw [h0]; simp
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hη x hx h0) (hK0 x hx))
  rwa [(theorem6 hcd hK η).2, hK1, mul_one] at this

/-- Problem 25(b): for `f` integrable on `[-1, 1]` and continuous at `0`,
`lim_{h→0⁺} ∫_{-1}^1 φₕ f = lim_{h→0⁺} ∫_{-h}^h φₕ f = f(0)`. -/
theorem problem25_b {φ f : ℝ → ℝ} (hφ : Integrable φ (-1) 1) (hφ0 : ∀ x, 0 ≤ φ x)
    (hz : ∀ x, 1 ≤ |x| → φ x = 0) (h1 : integral φ (-1) 1 = 1) (hf : Integrable f (-1) 1)
    (hc : ContinuousAtPoint f 0) :
    ApproachesAbove (fun h => integral (fun x => mollify φ h x * f x) (-1) 1) 0 (f 0) ∧
    ApproachesAbove (fun h => integral (fun x => mollify φ h x * f x) (-h) h) 0 (f 0) := by
  have main : ∀ ε > 0, ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ h, 0 < h → h < δ → ∀ x, |x| < h → |f x - f 0| ≤ ε / 2 := by
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := hc (ε / 2) (by linarith)
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun h hh hhδ x hx => ?_⟩
    have := hδf x (by rw [sub_zero]; linarith [min_le_left δ (1 / 2)])
    exact this.le
  have hK0 : ∀ h, 0 < h → ∀ x, 0 ≤ mollify φ h x := fun h hh x => by
    simp only [mollify]; exact mul_nonneg (by positivity) (hφ0 _)
  have hsupp : ∀ h, 0 < h → ∀ x, mollify φ h x ≠ 0 → |x| < h := fun h hh x hx => by
    by_contra hc'; exact hx ((problem25_a hφ hz h1 hh).1 x (not_lt.mp hc'))
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hδ2, hδf⟩ := main ε hε
    refine ⟨δ, hδ, fun h hh0 hhδ => ?_⟩
    rw [sub_zero] at hh0 hhδ
    obtain ⟨hW, hWv⟩ := p19_mollify_whole hφ hz h1 hh0 (by linarith)
    have := p19_kernel_est (by norm_num) hW hf (fun x _ => hK0 h hh0 x) hWv
      (fun x _ hx => hδf h hh0 hhδ x (hsupp h hh0 x hx))
    show |integral (fun x => mollify φ h x * f x) (-1) 1 - f 0| < ε
    linarith
  · intro ε hε
    obtain ⟨δ, hδ, hδ2, hδf⟩ := main ε hε
    refine ⟨δ, hδ, fun h hh0 hhδ => ?_⟩
    rw [sub_zero] at hh0 hhδ
    obtain ⟨-, hI, hV⟩ := problem25_a hφ hz h1 hh0
    have := p19_kernel_est (by linarith) hI
      (integrable_sub hf (by linarith) (by linarith) (by linarith))
      (fun x _ => hK0 h hh0 x) hV (fun x _ hx => hδf h hh0 hhδ x (hsupp h hh0 x hx))
    show |integral (fun x => mollify φ h x * f x) (-h) h - f 0| < ε
    linarith

/-- `∫_{-1}^1 h/(h² + x²) dx = 2 arctan(1/h)` for `h > 0`. -/
theorem p19_poisson_integral {h : ℝ} (hh : 0 < h) :
    integral (fun x => h / (h ^ 2 + x ^ 2)) (-1) 1 = 2 * arctan (1 / h) := by
  have hP : Primitive (fun x => arctan (x / h)) (fun x => h / (h ^ 2 + x ^ 2)) univ := prim fun x _ => by
    refine ((hasDerivAt_id' x).div_const h).arctan.congr_deriv ?_
    have : h ^ 2 + x ^ 2 ≠ 0 := by positivity
    field_simp
  rw [integral_eq_sub_all (by
    exact continuous_const.div (by fun_prop) fun x => by positivity) hP]
  rw [neg_div, Real.arctan_neg]; ring

/-- Problem 25(c): `lim_{h→0⁺} ∫_{-1}^1 h/(h² + x²) dx = π`. -/
theorem problem25_c :
    ApproachesAbove (fun h => integral (fun x => h / (h ^ 2 + x ^ 2)) (-1) 1) 0 π := by
  rw [p19_above_iff]
  have h1 : Tendsto (fun h : ℝ => 2 * arctan (1 / h)) (𝓝[>] 0) (𝓝 (2 * (π / 2))) := by
    simp only [one_div]
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      tendsto_inv_nhdsGT_zero).const_mul 2
  rw [show 2 * (π / 2) = π by ring] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (p19_poisson_integral hh).symm

/-- Problem 25(d): for `f` integrable on `[-1, 1]` and continuous at `0`,
`lim_{h→0⁺} ∫_{-1}^1 h/(h² + x²) f(x) dx = π f(0)`. -/
theorem problem25_d {f : ℝ → ℝ} (hf : Integrable f (-1) 1) (hc : ContinuousAtPoint f 0) :
    ApproachesAbove (fun h => integral (fun x => h / (h ^ 2 + x ^ 2) * f x) (-1) 1) 0 (π * f 0) := by
  intro ε hε
  obtain ⟨M, hM⟩ := hf.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hpi := Real.pi_pos
  -- the continuity radius
  obtain ⟨δ₀, hδ₀, hδ₀f⟩ := hc (ε / (4 * π)) (by positivity)
  set d := min δ₀ (1 / 2) with hd
  have hd0 : 0 < d := lt_min hδ₀ (by norm_num)
  have hdle : d ≤ δ₀ := min_le_left _ _
  -- the limit of Problem 25(c)
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := problem25_c (ε / (4 * (|f 0| + 1))) (by positivity)
  refine ⟨min δ₁ (ε * d ^ 2 / (16 * (M + 1))), lt_min hδ₁ (by positivity), fun h hh0 hhδ => ?_⟩
  rw [sub_zero] at hh0 hhδ
  have hh1 : h < δ₁ := hhδ.trans_le (min_le_left _ _)
  have hh2 : h < ε * d ^ 2 / (16 * (M + 1)) := hhδ.trans_le (min_le_right _ _)
  set K : ℝ → ℝ := fun x => h / (h ^ 2 + x ^ 2) with hK
  have hKc : Continuous K := continuous_const.div (by fun_prop) fun x => by positivity
  have hKi : Integrable K (-1) 1 := integrable_of_continuous hKc (by norm_num)
  have hKv : integral K (-1) 1 = 2 * arctan (1 / h) := p19_poisson_integral hh0
  have hKpi : integral K (-1) 1 ≤ π := by
    rw [hKv]; linarith [Real.arctan_lt_pi_div_two (1 / h)]
  have hKc' : |integral K (-1) 1 - π| < ε / (4 * (|f 0| + 1)) := by
    have := hδ₁c h (by linarith) (by linarith); exact this
  have hKf := problem38 (by norm_num) hKi hf
  have hK' := (theorem6 (by norm_num) hKi (f 0)).1
  have hKnn : ∀ x, 0 ≤ K x := fun x => by simp only [hK]; positivity
  -- pointwise: `|K (f - f 0)| ≤ ε/(4π) K + 2M h/d²`
  have hpt : ∀ x ∈ Icc (-1:ℝ) 1, |K x * f x - f 0 * K x| ≤
      ε / (4 * π) * K x + 2 * M * h / d ^ 2 := by
    intro x hx
    rw [show K x * f x - f 0 * K x = K x * (f x - f 0) by ring, abs_mul, abs_of_nonneg (hKnn x)]
    have hfb : |f x - f 0| ≤ 2 * M := by
      have := hM x hx; have := hM 0 ⟨by norm_num, by norm_num⟩
      calc |f x - f 0| ≤ |f x| + |f 0| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    rcases lt_or_ge |x| d with hx' | hx'
    · have := hδ₀f x (by rw [sub_zero]; linarith)
      have h2 : 0 ≤ 2 * M * h / d ^ 2 := by positivity
      nlinarith [hKnn x, abs_nonneg (f x - f 0)]
    · have hKx : K x ≤ h / d ^ 2 := by
        simp only [hK]
        apply div_le_div_of_nonneg_left hh0.le (by positivity)
        have : d ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hd0.le hx' 2
        nlinarith [sq_nonneg h]
      have h3 : 0 ≤ ε / (4 * π) * K x := mul_nonneg (by positivity) (hKnn x)
      calc K x * |f x - f 0| ≤ h / d ^ 2 * (2 * M) :=
            mul_le_mul hKx hfb (abs_nonneg _) (by positivity)
        _ = 2 * M * h / d ^ 2 := by ring
        _ ≤ _ := by linarith
  have hB := (theorem5 (by norm_num) (theorem6 (by norm_num) hKi (ε / (4 * π))).1
    (integral_const (show (-1:ℝ) < 1 by norm_num) (2 * M * h / d ^ 2)).1)
  have hest := p19_abs_integral_le (by norm_num) (integrable_sub_fun (by norm_num) hKf hK') hB.1 hpt
  rw [hB.2, (theorem6 (by norm_num) hKi _).2, (integral_const (show (-1:ℝ) < 1 by norm_num) _).2,
    integral_sub_fun (by norm_num) hKf hK', (theorem6 (by norm_num) hKi (f 0)).2] at hest
  show |integral (fun x => K x * f x) (-1) 1 - π * f 0| < ε
  have e : integral (fun x => K x * f x) (-1) 1 - π * f 0 =
      (integral (fun x => K x * f x) (-1) 1 - f 0 * integral K (-1) 1) +
        f 0 * (integral K (-1) 1 - π) := by ring
  rw [e]
  have t1 : ε / (4 * π) * integral K (-1) 1 ≤ ε / 4 := by
    have := mul_le_mul_of_nonneg_left hKpi (show 0 ≤ ε / (4 * π) by positivity)
    rw [show ε / (4 * π) * π = ε / 4 by field_simp] at this; exact this
  have t2 : 2 * M * h / d ^ 2 * (1 - -1) < ε / 4 := by
    rw [show 2 * M * h / d ^ 2 * (1 - -1) = 4 * M * h / d ^ 2 by ring, div_lt_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hh2
    nlinarith
  have t3 : |f 0 * (integral K (-1) 1 - π)| ≤ ε / 4 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hKc'.le (abs_nonneg (f 0))
    calc |f 0| * |integral K (-1) 1 - π| ≤ |f 0| * (ε / (4 * (|f 0| + 1))) := this
      _ ≤ ε / 4 := by
        rw [mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (f 0)]
  calc _ ≤ |integral (fun x => K x * f x) (-1) 1 - f 0 * integral K (-1) 1| +
        |f 0 * (integral K (-1) 1 - π)| := abs_add_le _ _
    _ < ε := by linarith


/-! ## Problem 26: areas in polar coordinates, `½ ∫ f(θ)² dθ` -/

/-- Problem 26(i): `f(θ) = a sin θ` traces its circle once for `θ ∈ [0, π]`; the area is
`πa²/4`. -/
theorem problem26_i (a : ℝ) : 1 / 2 * integral (fun θ => (a * sin θ) ^ 2) 0 π = π * a ^ 2 / 4 := by
  have hP : Primitive (fun θ => a ^ 2 * ((θ - sin θ * cos θ) / 2)) (fun θ => (a * sin θ) ^ 2) univ :=
    primitive_eq_fun (primitive_congr (primitive_smul (a ^ 2) problem11_iv) fun θ _ => by ring)
      fun θ => rfl
  rw [integral_eq_sub_all (by fun_prop) hP]
  simp only [Real.sin_pi, Real.sin_zero]; ring

/-- Problem 26(ii): `f(θ) = 2 + cos θ`, `θ ∈ [0, 2π]`: the area is `9π/2`. -/
theorem problem26_ii : 1 / 2 * integral (fun θ => (2 + cos θ) ^ 2) 0 (2 * π) = 9 * π / 2 := by
  have hP : Primitive (fun θ => 4 * θ + 4 * sin θ + (θ + sin θ * cos θ) / 2)
      (fun θ => (2 + cos θ) ^ 2) univ := prim fun θ _ => by
    refine (((((hasDerivAt_id' θ).const_mul 4).add ((hasDerivAt_sin θ).const_mul 4)).add
      (((hasDerivAt_id' θ).add ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ))).div_const 2))).congr_deriv ?_
    linear_combination (-1 / 2:ℝ) * Real.sin_sq_add_cos_sq θ
  rw [integral_eq_sub_all (by fun_prop) hP]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]; ring

/-- Problem 26(iii): the lemniscate `f(θ)² = 2a² cos 2θ` exists for `cos 2θ ≥ 0`, i.e. on
`[-π/4, π/4]` and `[3π/4, 5π/4]`; each loop has area `a²`, the total is `2a²`. -/
theorem problem26_iii (a : ℝ) :
    (∀ θ ∈ Icc (-(π / 4)) (π / 4), 0 ≤ 2 * a ^ 2 * cos (2 * θ)) ∧
    (∀ θ ∈ Icc (3 * π / 4) (5 * π / 4), 0 ≤ 2 * a ^ 2 * cos (2 * θ)) ∧
    1 / 2 * integral (fun θ => 2 * a ^ 2 * cos (2 * θ)) (-(π / 4)) (π / 4) = a ^ 2 ∧
    1 / 2 * integral (fun θ => 2 * a ^ 2 * cos (2 * θ)) (3 * π / 4) (5 * π / 4) = a ^ 2 ∧
    1 / 2 * integral (fun θ => 2 * a ^ 2 * cos (2 * θ)) (-(π / 4)) (π / 4) +
      1 / 2 * integral (fun θ => 2 * a ^ 2 * cos (2 * θ)) (3 * π / 4) (5 * π / 4) = 2 * a ^ 2 := by
  have hP : Primitive (fun θ => a ^ 2 * sin (2 * θ)) (fun θ => 2 * a ^ 2 * cos (2 * θ)) univ :=
    prim fun θ _ => by
      refine (((hasDerivAt_id' θ).const_mul 2).sin.const_mul (a ^ 2)).congr_deriv ?_; ring
  have hc : ∀ θ, 0 ≤ cos (2 * θ) → 0 ≤ 2 * a ^ 2 * cos (2 * θ) := fun θ h => by positivity
  have hpi := Real.pi_pos
  have e1 : 1 / 2 * integral (fun θ => 2 * a ^ 2 * cos (2 * θ)) (-(π / 4)) (π / 4) = a ^ 2 := by
    rw [integral_eq_sub_all (by fun_prop) hP]
    rw [show 2 * (π / 4) = π / 2 by ring, show 2 * -(π / 4) = -(π / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]; ring
  have e2 : 1 / 2 * integral (fun θ => 2 * a ^ 2 * cos (2 * θ)) (3 * π / 4) (5 * π / 4) = a ^ 2 := by
    rw [integral_eq_sub_all (by fun_prop) hP]
    rw [show 2 * (5 * π / 4) = π / 2 + 2 * π by ring, show 2 * (3 * π / 4) = π / 2 + π by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]; ring
  refine ⟨fun θ hθ => hc θ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩),
    fun θ hθ => hc θ ?_, e1, e2, by rw [e1, e2]; ring⟩
  rw [show 2 * θ = (2 * θ - 2 * π) + 2 * π by ring, Real.cos_add_two_pi]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Problem 26(iv): the four-leaved rose `f(θ) = a cos 2θ`, `θ ∈ [0, 2π]`: area `πa²/2`. -/
theorem problem26_iv (a : ℝ) : 1 / 2 * integral (fun θ => (a * cos (2 * θ)) ^ 2) 0 (2 * π) =
    π * a ^ 2 / 2 := by
  have hP : Primitive (fun θ => a ^ 2 * (θ / 2 + sin (4 * θ) / 8)) (fun θ => (a * cos (2 * θ)) ^ 2)
      univ := primitive_congr (primitive_smul (a ^ 2) ex_cos_sq_two) fun θ _ => by ring
  rw [integral_eq_sub_all (by fun_prop) hP]
  rw [show 4 * (2 * π) = 2 * π + 2 * π + 2 * π + 2 * π by ring]
  simp only [Real.sin_add_two_pi, Real.sin_two_pi, mul_zero, Real.sin_zero]; ring

/-! ## Problem 27: polar area versus ordinary area -/

/-- Problem 27: if the polar graph `θ ↦ f(θ)` (`θ₀ ≤ θ ≤ θ₁`) is also the ordinary graph of
`g` (`g(f(θ) cos θ) = f(θ) sin θ`), then with `xᵢ = f(θᵢ) cos θᵢ`,
`½ ∫_{θ₀}^{θ₁} f² = ½ x₁ g(x₁) + ∫_{x₁}^{x₀} g - ½ x₀ g(x₀)`
(area `OAB` = area `Ox₁B` + `∫_{x₁}^{x₀} g` - area `Ox₀A`).  We assume `f'` and `g` are
continuous. -/
theorem problem27 {f f' g : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁) (hf : ∀ θ, HasDerivAtPoint f θ (f' θ))
    (hf' : Cont f') (hg : Cont g) (hgr : ∀ θ ∈ Icc θ₀ θ₁, g (f θ * cos θ) = f θ * sin θ) :
    1 / 2 * integral (fun θ => f θ ^ 2) θ₀ θ₁ =
      1 / 2 * (f θ₁ * cos θ₁) * g (f θ₁ * cos θ₁) + integral g (f θ₁ * cos θ₁) (f θ₀ * cos θ₀)
        - 1 / 2 * (f θ₀ * cos θ₀) * g (f θ₀ * cos θ₀) := by
  have hd : ∀ θ, HasDerivAt f (f' θ) θ := fun θ => Bridge.to_hasDerivAt (hf θ)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun θ => (hd θ).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun θ => Bridge.to_continuousAt (hf' θ)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ => Bridge.to_continuousAt (hg θ)
  set X : ℝ → ℝ := fun θ => f θ * cos θ with hX
  set Y : ℝ → ℝ := fun θ => f θ * sin θ with hY
  set X' : ℝ → ℝ := fun θ => f' θ * cos θ - f θ * sin θ with hX'
  set Y' : ℝ → ℝ := fun θ => f' θ * sin θ + f θ * cos θ with hY'
  have hXd : ∀ θ, HasDerivAt X (X' θ) θ := fun θ =>
    ((hd θ).mul (hasDerivAt_cos θ)).congr_deriv (by simp only [hX'] <;> ring)
  have hYd : ∀ θ, HasDerivAt Y (Y' θ) θ := fun θ =>
    ((hd θ).mul (hasDerivAt_sin θ)).congr_deriv (by simp only [hY'] <;> ring)
  have hX'c : Continuous X' := by simp only [hX']; fun_prop
  have hY'c : Continuous Y' := by simp only [hY']; fun_prop
  have hXc : Continuous X := by simp only [hX]; fun_prop
  -- the substitution `x = X(θ)`
  have hsub : ∫ θ in θ₀..θ₁, Y θ * X' θ = ∫ x in X θ₀..X θ₁, g x := by
    rw [← intervalIntegral.integral_comp_mul_deriv (fun θ _ => hXd θ) hX'c.continuousOn hgc]
    refine intervalIntegral.integral_congr fun θ hm => ?_
    have hm' : θ ∈ Icc θ₀ θ₁ := by rw [← uIcc_of_le hθ.le]; exact hm
    simp only [Function.comp]
    rw [show g (X θ) = Y θ from hgr θ hm']
  -- `f² = X Y' - Y X' = (XY)' - 2 Y X'`
  have hsq : ∀ θ, f θ ^ 2 = (X' θ * Y θ + X θ * Y' θ) - 2 * (Y θ * X' θ) := fun θ => by
    simp only [hX, hY, hX', hY']
    linear_combination (-f θ ^ 2) * Real.sin_sq_add_cos_sq θ
  have hXY : ∫ θ in θ₀..θ₁, (X' θ * Y θ + X θ * Y' θ) = X θ₁ * Y θ₁ - X θ₀ * Y θ₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => (hXd θ).mul (hYd θ))
      (by apply Continuous.intervalIntegrable; fun_prop)
  have hmain : ∫ θ in θ₀..θ₁, f θ ^ 2 = X θ₁ * Y θ₁ - X θ₀ * Y θ₀ - 2 * ∫ x in X θ₀..X θ₁, g x := by
    simp_rw [hsq]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, hXY,
      hsub]
  rw [p19_integral_eq_mathlib' (by fun_prop), p19_integral_eq_mathlib' hgc.continuousOn, hmain,
    intervalIntegral.integral_symm]
  have h0 := hgr θ₀ ⟨le_rfl, hθ.le⟩
  have h1 := hgr θ₁ ⟨hθ.le, le_rfl⟩
  simp only [hX, hY] at h0 h1 ⊢
  rw [h0, h1]; ring

/-! ## Problem 28: reparametrization does not change length -/

/-- `h` strictly increasing on `[a', b']` carries partitions of `[a', b']` to partitions of
`[h a', h b']`, and `ℓ(c, h(P)) = ℓ(c ∘ h, P)`. -/
theorem p19_curveLen_image {u v h : ℝ → ℝ} {a' b' : ℝ} (hmono : StrictMonoOn h (Icc a' b'))
    {P : Finset ℝ} (hP : IsPartition P a' b') :
    IsPartition (P.image h) (h a') (h b') ∧
      curveLen u v (P.image h) = curveLen (fun s => u (h s)) (fun s => v (h s)) P := by
  have hab : a' ≤ b' := (hP.sub a' hP.left).2
  have hpts : pts (P.image h) = (pts P).map h := by
    apply pts_eq_of
    · refine List.pairwise_map.mpr ((pts_pairwise P).imp_of_mem fun hx hy hxy => ?_)
      exact hmono (pts_sub hP _ hx) (pts_sub hP _ hy) hxy
    · rw [Finset.image_val, Multiset.dedup_eq_self.mpr, ← Multiset.map_coe]
      · unfold pts; rw [Finset.sort_eq]
      · exact Multiset.Nodup.map_on (fun x hx y hy hxy => hmono.injOn (hP.sub x hx) (hP.sub y hy) hxy)
          P.nodup
  refine ⟨⟨Finset.mem_image_of_mem _ hP.left, Finset.mem_image_of_mem _ hP.right, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hx' := hP.sub x hx
    exact ⟨hmono.monotoneOn ⟨le_rfl, hab⟩ hx' hx'.1, hmono.monotoneOn hx' ⟨hab, le_rfl⟩ hx'.2⟩
  · unfold curveLen; rw [hpts, chainSum_map]

/-- Problem 28(a): if `h` is increasing on `[a', b']` with `h(a') = a`, `h(b') = b` (and onto
`[a, b]`), then the curves `c = (u, v)` on `[a, b]` and `c̄ = (u ∘ h, v ∘ h)` on `[a', b']` have
exactly the same inscribed polygonal lengths; hence the same length (their supremum). -/
theorem problem28_a {u v h : ℝ → ℝ} {a b a' b' : ℝ} (hmono : StrictMonoOn h (Icc a' b'))
    (ha : h a' = a) (hb : h b' = b) (honto : ∀ t ∈ Icc a b, ∃ s ∈ Icc a' b', h s = t) :
    {s | ∃ P, IsPartition P a' b' ∧ s = curveLen (fun s => u (h s)) (fun s => v (h s)) P} =
      {s | ∃ P, IsPartition P a b ∧ s = curveLen u v P} ∧
    sSup {s | ∃ P, IsPartition P a' b' ∧ s = curveLen (fun s => u (h s)) (fun s => v (h s)) P} =
      sSup {s | ∃ P, IsPartition P a b ∧ s = curveLen u v P} := by
  classical
  have hset : {s | ∃ P, IsPartition P a' b' ∧ s = curveLen (fun s => u (h s)) (fun s => v (h s)) P} =
      {s | ∃ P, IsPartition P a b ∧ s = curveLen u v P} := by
    ext s; constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨h1, h2⟩ := p19_curveLen_image (u := u) (v := v) hmono hP
      exact ⟨P.image h, ha ▸ hb ▸ h1, h2.symm⟩
    · rintro ⟨P, hP, rfl⟩
      -- pull `P` back along `h`
      let k : ℝ → ℝ := fun t => if ht : t ∈ Icc a b then (honto t ht).choose else a'
      have hk : ∀ t ∈ Icc a b, k t ∈ Icc a' b' ∧ h (k t) = t := fun t ht => by
        simp only [k, dif_pos ht]; exact (honto t ht).choose_spec
      have hab : a ≤ b := (hP.sub a hP.left).2
      obtain ⟨ha'', -⟩ := honto a ⟨le_rfl, hab⟩
      have hinj : ∀ x ∈ Icc a' b', ∀ y ∈ Icc a' b', h x = h y → x = y := fun x hx y hy e =>
        hmono.injOn hx hy e
      have hab' : a' ≤ b' := by
        obtain ⟨s, hs, -⟩ := honto a ⟨le_rfl, hab⟩; exact hs.1.trans hs.2
      have hka : k a = a' := hinj _ (hk a ⟨le_rfl, hab⟩).1 _ ⟨le_rfl, hab'⟩
        (by rw [(hk a ⟨le_rfl, hab⟩).2, ha])
      have hkb : k b = b' := hinj _ (hk b ⟨hab, le_rfl⟩).1 _ ⟨hab', le_rfl⟩
        (by rw [(hk b ⟨hab, le_rfl⟩).2, hb])
      have hQ : IsPartition (P.image k) a' b' :=
        ⟨Finset.mem_image.mpr ⟨a, hP.left, hka⟩, Finset.mem_image.mpr ⟨b, hP.right, hkb⟩,
          fun z hz => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
            exact (hk t (hP.sub t ht)).1⟩
      have hback : (P.image k).image h = P := by
        rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := P)]
        exact Finset.image_congr fun t ht => (hk t (hP.sub t ht)).2
      refine ⟨P.image k, hQ, ?_⟩
      rw [← (p19_curveLen_image (u := u) (v := v) hmono hQ).2, hback]
  exact ⟨hset, by rw [hset]⟩

/-- A nondecreasing function has nonnegative derivative (Spivak's derivative, at a point of
`[a, b]`, `a < b`). -/
theorem p19_deriv_nonneg_of_mono {h h' : ℝ → ℝ} {a b s : ℝ} (hab : a < b)
    (hmono : MonotoneOn h (Icc a b)) (hs : s ∈ Icc a b) (hd : HasDerivAtPoint h s (h' s)) :
    0 ≤ h' s := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hδh⟩ := hd (-h' s) (by linarith)
  -- a small step inside `[a, b]`
  rcases lt_or_ge s b with hsb | hsb
  · obtain ⟨t, ht0, htδ, htb⟩ : ∃ t, 0 < t ∧ t < δ ∧ s + t ≤ b :=
      ⟨min (δ / 2) ((b - s) / 2), lt_min (by linarith) (by linarith),
        by linarith [min_le_left (δ / 2) ((b - s) / 2)],
        by linarith [min_le_right (δ / 2) ((b - s) / 2)]⟩
    have hq : 0 ≤ (h (s + t) - h s) / t := by
      apply div_nonneg _ ht0.le
      have := hmono hs ⟨by linarith [hs.1], htb⟩ (by linarith)
      linarith
    have := hδh t (by rw [sub_zero, abs_of_pos ht0]; exact ht0)
      (by rw [sub_zero, abs_of_pos ht0]; exact htδ)
    have := (abs_lt.mp this).2
    linarith
  · have hsb' : a < s := by linarith [hs.2]
    obtain ⟨t, ht0, htδ, hta⟩ : ∃ t, 0 < t ∧ t < δ ∧ a ≤ s - t :=
      ⟨min (δ / 2) ((s - a) / 2), lt_min (by linarith) (by linarith),
        by linarith [min_le_left (δ / 2) ((s - a) / 2)],
        by linarith [min_le_right (δ / 2) ((s - a) / 2)]⟩
    have hq : 0 ≤ (h (s + -t) - h s) / -t := by
      apply div_nonneg_of_nonpos _ (by linarith)
      have hmem : s + -t ∈ Icc a b := ⟨by linarith, by linarith [hs.2]⟩
      have := hmono hmem hs (by linarith)
      linarith
    have : |(h (s + -t) - h s) / -t - h' s| < -h' s := hδh (-t) (by rw [sub_zero, abs_neg, abs_of_pos ht0]; exact ht0)
      (by rw [sub_zero, abs_neg, abs_of_pos ht0]; exact htδ)
    have := (abs_lt.mp this).2
    linarith

/-- Problem 28(b): with everything differentiable (`u'`, `v'`, `h'` continuous) and `h`
nondecreasing, the integral formula gives the same length for `c̄ = c ∘ h`:
`∫_{a'}^{b'} √((u∘h)'² + (v∘h)'²) = ∫_{h(a')}^{h(b')} √(u'² + v'²)` (substitution `t = h(s)`). -/
theorem problem28_b {u v u' v' h h' : ℝ → ℝ} {a' b' : ℝ} (hab : a' < b')
    (hu' : Cont u') (hv' : Cont v') (hh : ∀ s ∈ Icc a' b', HasDerivAtPoint h s (h' s))
    (hh' : Chapter07.ContinuousOnIcc h' a' b') (hmono : MonotoneOn h (Icc a' b')) :
    integral (fun s => √((u' (h s) * h' s) ^ 2 + (v' (h s) * h' s) ^ 2)) a' b' =
      integral (fun t => √(u' t ^ 2 + v' t ^ 2)) (h a') (h b') := by
  have hF : Cont (fun t => √(u' t ^ 2 + v' t ^ 2)) := fun t => Bridge.of_continuousAt (by
    have := Bridge.to_continuousAt (hu' t); have := Bridge.to_continuousAt (hv' t)
    fun_prop)
  have hbd : ∀ s ∈ Icc a' b', h s ∈ Ioo (h a' - 1) (h b' + 1) := fun s hs =>
    ⟨by linarith [hmono ⟨le_rfl, hab.le⟩ hs hs.1], by linarith [hmono hs ⟨hab.le, le_rfl⟩ hs.2]⟩
  rw [theorem2 (f := fun t => √(u' t ^ 2 + v' t ^ 2)) hab (fun t _ => hF t) hbd hh hh']
  refine (p19_integral_congr hab.le fun s hs => ?_).2
  have h0 := p19_deriv_nonneg_of_mono hab hmono hs (hh s hs)
  rw [show (u' (h s) * h' s) ^ 2 + (v' (h s) * h' s) ^ 2 = (u' (h s) ^ 2 + v' (h s) ^ 2) * h' s ^ 2
    by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq h0]


/-! ## Problems 29–31: lengths of curves -/

/-- Length of a graph from a simplified integrand: if `√(1 + f'²) = G` on `[a, b]` and `G` is
continuous there, the length of `f` on `[a, b]` is `∫ₐᵇ G`. -/
theorem p19_length_of {f f' G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hG : ∀ x ∈ Icc a b, √(1 + f' x ^ 2) = G x)
    (hGc : ContinuousOn G (Icc a b)) : arcLength f a b = integral G a b := by
  obtain ⟨hi, he⟩ := p19_integral_congr (f := fun x => √(1 + f' x ^ 2)) hab.le hG
  rw [Chapter13.problem25_f hab hd (hi.mpr (p19_integrable_of_contOn hab hGc)), he]

/-- Length of a parametrized curve from a simplified integrand (Appendix to Chapter 13,
Problem 3). -/
theorem p19_curve_length {u v u' v' G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, HasDerivAtPoint u x (u' x)) (hv : ∀ x ∈ Icc a b, HasDerivAtPoint v x (v' x))
    (hu' : Continuous u') (hv' : Continuous v')
    (hG : ∀ x ∈ Icc a b, √(u' x ^ 2 + v' x ^ 2) = G x) :
    IsLUB {s | ∃ P, IsPartition P a b ∧ s = curveLen u v P} (integral G a b) := by
  have := appendix_problem3 hab hu hv (fun x _ => Bridge.of_continuousAt hu'.continuousAt)
    (fun x _ => Bridge.of_continuousAt hv'.continuousAt)
  rwa [(p19_integral_congr hab.le hG).2] at this

/-- Length of a polar graph from a simplified integrand (Appendix to Chapter 13, Problem 4). -/
theorem p19_polar_length {f f' G : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc : ∀ x ∈ Icc a b, ContinuousAt f' x)
    (hG : ∀ x ∈ Icc a b, √(f x ^ 2 + f' x ^ 2) = G x) :
    IsLUB {s | ∃ P, IsPartition P a b ∧ s = curveLen (fun θ => f θ * cos θ) (fun θ => f θ * sin θ) P}
      (integral G a b) := by
  have := appendix_problem4 hab hd (fun x hx => Bridge.of_continuousAt (hc x hx))
  rwa [(p19_integral_congr hab.le hG).2] at this

/-- Problem 29(i): `f(x) = ⅓(x² + 2)^{3/2}` on `[0, 1]` has length `4/3`
(`1 + f'² = (x² + 1)²`). -/
theorem problem29_i : arcLength (fun x => 1 / 3 * (x ^ 2 + 2) ^ ((3:ℝ) / 2)) 0 1 = 4 / 3 := by
  rw [p19_length_of (f' := fun x => x * √(x ^ 2 + 2)) (G := fun x => x ^ 2 + 1) (by norm_num)
    (fun x _ => ?_) (fun x _ => ?_) (by fun_prop)]
  · have hP : Primitive (fun x => x ^ 3 / 3 + x) (fun x => x ^ 2 + 1) univ := prim fun x _ => by
      refine (((hasDerivAt_pow 3 x).div_const 3).add (hasDerivAt_id' x)).congr_deriv ?_
      push_cast; ring
    rw [integral_eq_sub_all (by fun_prop) hP]; norm_num
  · have hp : (0:ℝ) < x ^ 2 + 2 := by positivity
    refine p19_hd ((((hasDerivAt_pow 2 x).add_const 2).rpow_const (Or.inl hp.ne')).const_mul
      (1 / 3)) ?_
    rw [show (3:ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    push_cast; ring
  · have hp : (0:ℝ) ≤ x ^ 2 + 2 := by positivity
    rw [mul_pow, Real.sq_sqrt hp, show 1 + x ^ 2 * (x ^ 2 + 2) = (x ^ 2 + 1) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]

/-- Problem 29(ii): `f(x) = x³ + 1/(12x)` on `[1, 2]` has length `169/24`
(`√(1 + f'²) = 3x² + 1/(12x²)`). -/
theorem problem29_ii : arcLength (fun x => x ^ 3 + 1 / (12 * x)) 1 2 = 169 / 24 := by
  rw [p19_length_of (f' := fun x => 3 * x ^ 2 - 1 / (12 * x ^ 2))
    (G := fun x => 3 * x ^ 2 + 1 / (12 * x ^ 2)) (by norm_num) (fun x hx => ?_) (fun x hx => ?_)
    (ContinuousOn.add (by fun_prop) (continuousOn_const.div (by fun_prop) fun x hx => by
      have : 0 < x := by linarith [hx.1]
      positivity))]
  · have hP : Primitive (fun x => x ^ 3 - 1 / (12 * x)) (fun x => 3 * x ^ 2 + 1 / (12 * x ^ 2))
        (Ioo (1 / 2) 3) := prim fun x hx => by
      have : x ≠ 0 := by linarith [hx.1]
      refine ((hasDerivAt_pow 3 x).sub ((hasDerivAt_const x (1:ℝ)).div
        ((hasDerivAt_id' x).const_mul 12) (by positivity))).congr_deriv ?_
      field_simp; ring
    rw [integral_eq_sub_on (fun x hx => by
        have : x ≠ 0 := by linarith [hx.1]
        exact ContinuousAt.add (by fun_prop) (continuousAt_const.div (by fun_prop) (by positivity)))
      hP ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩]
    norm_num
  · have : x ≠ 0 := by linarith [hx.1]
    refine p19_hd ((hasDerivAt_pow 3 x).add ((hasDerivAt_const x (1:ℝ)).div
      ((hasDerivAt_id' x).const_mul 12) (by positivity))) ?_
    field_simp; ring
  · have hx0 : 0 < x := by linarith [hx.1]
    rw [show 1 + (3 * x ^ 2 - 1 / (12 * x ^ 2)) ^ 2 = (3 * x ^ 2 + 1 / (12 * x ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]

/-- `∫₀^{2π} |sin t cos t| dt = 2`. -/
theorem p19_integral_abs_sin_cos : ∫ t in (0:ℝ)..2 * π, |sin t * cos t| = 2 := by
  have hper : Function.Periodic (fun t => |sin t * cos t|) (π / 2) := fun t => by
    simp only [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    rw [show cos t * -sin t = -(sin t * cos t) by ring, abs_neg]
  have hc : Continuous (fun t => |sin t * cos t|) := by fun_prop
  have hI : ∀ x y : ℝ, IntervalIntegrable (fun t => |sin t * cos t|) MeasureTheory.volume x y :=
    fun x y => hc.intervalIntegrable x y
  have hq : ∫ t in (0:ℝ)..0 + π / 2, |sin t * cos t| = 1 / 2 := by
    rw [zero_add]
    have hpi := Real.pi_pos
    rw [intervalIntegral.integral_congr (g := fun t => sin t * cos t) fun t ht => by
      rw [uIcc_of_le (by linarith)] at ht
      simp only
      rw [abs_of_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩))]]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => sin t ^ 2 / 2)
      (fun t _ => by
        refine ((hasDerivAt_sin t).pow 2).div_const 2 |>.congr_deriv ?_
        push_cast; ring) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [Real.sin_pi_div_two]
  have hk : ∀ k : ℝ, ∫ t in k..k + π / 2, |sin t * cos t| = 1 / 2 := fun k => by
    rw [hper.intervalIntegral_add_eq k 0, hq]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (π / 2)) (hI (π / 2) (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (π / 2) π) (hI π (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hI π (3 * π / 2)) (hI (3 * π / 2) (2 * π))]
  have e1 := hk 0; have e2 := hk (π / 2); have e3 := hk π; have e4 := hk (3 * π / 2)
  rw [zero_add] at e1
  rw [show π / 2 + π / 2 = π by ring] at e2
  rw [show π + π / 2 = 3 * π / 2 by ring] at e3
  rw [show 3 * π / 2 + π / 2 = 2 * π by ring] at e4
  rw [e1, e2, e3, e4]; norm_num

/-- Problem 29(iii): the astroid `x = c cos³ t`, `y = c sin³ t` (`0 ≤ t ≤ 2π`, `c ≥ 0`) has
length `6c`; Spivak's curve has `c = a³`, so its length is `6a³`. -/
theorem problem29_iii {c : ℝ} (hc : 0 ≤ c) :
    IsLUB {s | ∃ P, IsPartition P 0 (2 * π) ∧
      s = curveLen (fun t => c * cos t ^ 3) (fun t => c * sin t ^ 3) P} (6 * c) := by
  have hpi := Real.pi_pos
  have h := p19_curve_length (a := 0) (b := 2 * π) (u' := fun t => -(3 * c * cos t ^ 2 * sin t))
    (v' := fun t => 3 * c * sin t ^ 2 * cos t) (G := fun t => 3 * c * |sin t * cos t|)
    (by linarith) (fun t _ => p19_hd (((hasDerivAt_cos t).pow 3).const_mul c) (by push_cast; ring))
    (fun t _ => p19_hd (((hasDerivAt_sin t).pow 3).const_mul c) (by push_cast; ring))
    (by fun_prop) (by fun_prop) (fun t _ => by
      rw [show (-(3 * c * cos t ^ 2 * sin t)) ^ 2 + (3 * c * sin t ^ 2 * cos t) ^ 2 =
        (3 * c * (sin t * cos t)) ^ 2 * (sin t ^ 2 + cos t ^ 2) by ring, Real.sin_sq_add_cos_sq,
        mul_one, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3 * c)])
  rwa [p19_integral_eq_mathlib' (by fun_prop), intervalIntegral.integral_const_mul,
    p19_integral_abs_sin_cos, show 3 * c * 2 = 6 * c by ring] at h

/-- Problem 29(iii) with Spivak's parametrization `x = a³ cos³ t`, `y = a³ sin³ t`. -/
theorem problem29_iii' {a : ℝ} (ha : 0 ≤ a) :
    IsLUB {s | ∃ P, IsPartition P 0 (2 * π) ∧
      s = curveLen (fun t => a ^ 3 * cos t ^ 3) (fun t => a ^ 3 * sin t ^ 3) P} (6 * a ^ 3) :=
  problem29_iii (by positivity)

/-- Problem 29(iv): `f(x) = log(cos x)` on `[0, π/6]` has length `½ log 3`
(`√(1 + tan² x) = sec x`). -/
theorem problem29_iv : arcLength (fun x => Real.log (cos x)) 0 (π / 6) = Real.log 3 / 2 := by
  have hpi := Real.pi_pos
  have hcpos : ∀ x ∈ Icc 0 (π / 6), 0 < cos x := fun x hx =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [p19_length_of (f' := fun x => -sin x / cos x) (G := fun x => 1 / cos x) (by positivity)
    (fun x hx => ?_) (fun x hx => ?_) (continuousOn_const.div (by fun_prop) fun x hx =>
      (hcpos x hx).ne')]
  · rw [integral_eq_sub_on (p := -(π / 2)) (q := π / 2) (a := 0) (b := π / 6) (f := fun x => 1 / cos x) (fun x hx =>
        continuousAt_const.div (by fun_prop) (Real.cos_pos_of_mem_Ioo hx).ne')
      (primitive_mono ex_sec fun x hx => Real.cos_pos_of_mem_Ioo hx)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    simp only [Real.cos_pi_div_six, Real.tan_pi_div_six, Real.cos_zero, Real.tan_zero]
    have h3 : (0:ℝ) < √3 := by positivity
    rw [show 1 / (√3 / 2) + 1 / √3 = √3 by
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring, Real.log_sqrt (by norm_num)]
    norm_num
  · exact p19_hd ((hasDerivAt_cos x).log (hcpos x hx).ne') (by ring)
  · have hc := (hcpos x hx).ne'
    rw [show 1 + (-sin x / cos x) ^ 2 = (1 / cos x) ^ 2 by
      field_simp; linear_combination Real.sin_sq_add_cos_sq x,
      Real.sqrt_sq (by have := hcpos x hx; positivity)]

/-- Problem 29(v): `f(x) = log x` on `[1, e]` has length
`√(1 + e²) - √2 + 1 - log(1 + √(1 + e²)) + log(1 + √2)`
(a primitive of `√(1 + x²)/x` is `√(1 + x²) + log x - log(1 + √(1 + x²))`). -/
theorem problem29_v : arcLength Real.log 1 (exp 1) =
    √(1 + exp 1 ^ 2) - √2 + 1 - Real.log (1 + √(1 + exp 1 ^ 2)) + Real.log (1 + √2) := by
  have he : (1:ℝ) < exp 1 := by
    have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num); linarith
  rw [p19_length_of (f' := fun x => 1 / x) (G := fun x => √(1 + x ^ 2) / x) he
    (fun x hx => ?_) (fun x hx => ?_) (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
      have := hx.1; positivity)]
  · have hP : Primitive (fun x => √(1 + x ^ 2) + Real.log x - Real.log (1 + √(1 + x ^ 2)))
        (fun x => √(1 + x ^ 2) / x) (Ioo (1 / 2) (exp 1 + 1)) := prim fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      have hq : (0:ℝ) < 1 + x ^ 2 := by positivity
      have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr hq
      have hs2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hq.le
      have hsd := ((hasDerivAt_pow 2 x).const_add 1).sqrt hq.ne'
      have h1 : (0:ℝ) < 1 + √(1 + x ^ 2) := by linarith
      refine ((hsd.add (Real.hasDerivAt_log hx0.ne')).sub ((hsd.const_add 1).log h1.ne')).congr_deriv ?_
      field_simp
      linear_combination (-2 * √(1 + x ^ 2)) * hs2
    rw [integral_eq_sub_on (fun x hx => by
        have : 0 < x := by linarith [hx.1]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) this.ne')
      hP ⟨by norm_num, by linarith⟩ ⟨by linarith, by linarith⟩]
    simp only [Real.log_one, Real.log_exp, one_pow]
    norm_num; ring
  · exact p19_hd (Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)) (by ring)
  · have hx0 : 0 < x := by linarith [hx.1]
    rw [show 1 + (1 / x) ^ 2 = (1 + x ^ 2) / x ^ 2 by field_simp; ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hx0.le]

/-- Problem 29(vi): `f(x) = arcsin(eˣ)` on `[-log 2, 0]`.  Here `f'(x) = eˣ/√(1 - e²ˣ)` blows
up at `0`, so the length is an improper integral: for `ε < 0` the length on `[-log 2, ε]` is
`∫ √(1 + f'²)`, and `∫_{-log 2}^{0⁻} √(1 + f'²) = log(2 + √3)`. -/
theorem problem29_vi :
    (∀ x < 0, HasDerivAtPoint (fun x => arcsin (exp x)) x (exp x / √(1 - exp x ^ 2))) ∧
    (∀ ε ∈ Ioo (-Real.log 2) 0, arcLength (fun x => arcsin (exp x)) (-Real.log 2) ε =
      integral (fun x => √(1 + (exp x / √(1 - exp x ^ 2)) ^ 2)) (-Real.log 2) ε) ∧
    ImpRight (fun x => √(1 + (exp x / √(1 - exp x ^ 2)) ^ 2)) (-Real.log 2) 0
      (Real.log (2 + √3)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : ∀ x : ℝ, x < 0 → exp x ^ 2 < 1 := fun x hx => by
    have : exp x < 1 := by simpa using Real.exp_lt_exp.mpr hx
    have := exp_pos x; nlinarith
  have hder : ∀ x < 0, HasDerivAtPoint (fun x => arcsin (exp x)) x (exp x / √(1 - exp x ^ 2)) :=
    fun x hx => by
    have h1 : exp x ≠ -1 := by have := exp_pos x; linarith
    have h2 : exp x ≠ 1 := (show exp x < 1 by simpa using Real.exp_lt_exp.mpr hx).ne
    exact p19_hd (p19_arcsin (hasDerivAt_exp x) h1 h2) (by ring)
  -- the integrand is `1/√(1 - e²ˣ)` for `x < 0`
  have hG : ∀ x < 0, √(1 + (exp x / √(1 - exp x ^ 2)) ^ 2) = 1 / √(1 - exp x ^ 2) := fun x hx => by
    have hp : 0 < 1 - exp x ^ 2 := by linarith [hlt x hx]
    have hw : 0 < √(1 - exp x ^ 2) := Real.sqrt_pos.mpr hp
    rw [show 1 + (exp x / √(1 - exp x ^ 2)) ^ 2 = (1 / √(1 - exp x ^ 2)) ^ 2 by
      field_simp; rw [Real.sq_sqrt hp.le]; ring, Real.sqrt_sq (by positivity)]
  have hGc : ∀ ε < 0, ContinuousOn (fun x => 1 / √(1 - exp x ^ 2)) (Icc (-Real.log 2 - 1) ε) :=
    fun ε hε => continuousOn_const.div (by fun_prop) fun x hx =>
      (Real.sqrt_pos.mpr (by linarith [hlt x (by linarith [hx.2])])).ne'
  set P : ℝ → ℝ := fun x => x - Real.log (1 + √(1 - exp x ^ 2)) with hP
  have hPc : Continuous P := by
    simp only [hP]
    exact continuous_id.sub (Continuous.log (by fun_prop) fun x => by
      have := Real.sqrt_nonneg (1 - exp x ^ 2); linarith)
  have hPd : Primitive P (fun x => 1 / √(1 - exp x ^ 2)) (Ioo (-Real.log 2 - 1) 0) :=
    prim fun x hx => by
    have hp : 0 < 1 - exp x ^ 2 := by linarith [hlt x hx.2]
    have hw : 0 < √(1 - exp x ^ 2) := Real.sqrt_pos.mpr hp
    have hw2 : √(1 - exp x ^ 2) ^ 2 = 1 - exp x ^ 2 := Real.sq_sqrt hp.le
    have h1 : (0:ℝ) < 1 + √(1 - exp x ^ 2) := by linarith
    refine ((hasDerivAt_id' x).sub (((((hasDerivAt_exp x).pow 2).const_sub 1).sqrt hp.ne').const_add
      1 |>.log h1.ne')).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    linear_combination 2 * hw2
  have hint : ∀ ε ∈ Ioo (-Real.log 2) 0,
      integral (fun x => √(1 + (exp x / √(1 - exp x ^ 2)) ^ 2)) (-Real.log 2) ε = P ε - P (-Real.log 2) := by
    intro ε hε
    rw [(p19_integral_congr (g := fun x => 1 / √(1 - exp x ^ 2)) hε.1.le fun x hx =>
      hG x (by linarith [hx.2, hε.2])).2]
    exact integral_eq_sub_on (fun x hx => (hGc (x / 2) (by linarith [hx.2])).continuousAt
        (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])))
      hPd ⟨by linarith, by linarith⟩ ⟨by linarith [hε.1], hε.2⟩
  refine ⟨hder, fun ε hε => ?_, ⟨fun ε h1 h2 => ?_, ?_⟩⟩
  · exact p19_length_of hε.1 (fun x hx => hder x (by linarith [hx.2, hε.2]))
      (fun x hx => rfl) (((hGc ε hε.2).mono (Icc_subset_Icc (by linarith) le_rfl)).congr
        fun x hx => hG x (by linarith [hx.2, hε.2]))
  · exact (p19_integral_congr h1.le fun x hx => hG x (by linarith [hx.2])).1.mpr
      (p19_integrable_of_contOn h1 ((hGc ε h2).mono (Icc_subset_Icc (by linarith) le_rfl)))
  · rw [p19_below_iff]
    have hlim : Tendsto (fun ε => P ε - P (-Real.log 2)) (𝓝[<] 0) (𝓝 (P 0 - P (-Real.log 2))) :=
      ((hPc.tendsto 0).sub_const _).mono_left nhdsWithin_le_nhds
    have hval : P 0 - P (-Real.log 2) = Real.log (2 + √3) := by
      have e1 : √((1:ℝ) - 1 ^ 2) = 0 := by norm_num
      have e2 : √((1:ℝ) - (2⁻¹) ^ 2) = √3 / 2 := by
        rw [show (1:ℝ) - (2⁻¹) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
          Real.sqrt_sq (by norm_num)]
      simp only [hP, Real.exp_zero, Real.exp_neg, Real.exp_log (show (0:ℝ) < 2 by norm_num), e1, e2]
      rw [add_zero, Real.log_one, show (2:ℝ) + √3 = 2 * (1 + √3 / 2) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show -Real.log 2 < 0 by linarith)] with ε hε
    exact (hint ε hε).symm

/-- `√((a(1 - cos θ))² + (a sin θ)²) = 2|a| sin(θ/2)` on `[0, 2π]`. -/
theorem p19_one_sub_cos {a θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    √((a * (1 - cos θ)) ^ 2 + (a * sin θ) ^ 2) = 2 * |a| * sin (θ / 2) := by
  have hc : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linear_combination h + 2 * Real.sin_sq_add_cos_sq (θ / 2)
  have hs : 0 ≤ sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2])
  rw [show (a * (1 - cos θ)) ^ 2 + (a * sin θ) ^ 2 = (2 * a * sin (θ / 2)) ^ 2 by
    rw [show (a * (1 - cos θ)) ^ 2 + (a * sin θ) ^ 2
      = a ^ 2 * (1 - 2 * cos θ + (sin θ ^ 2 + cos θ ^ 2)) by ring, Real.sin_sq_add_cos_sq, hc]
    ring, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs]
  norm_num

/-- `∫₀^{2π} 2|a| sin(θ/2) dθ = 8|a|`. -/
theorem p19_integral_half_sin (a : ℝ) : integral (fun θ => 2 * |a| * sin (θ / 2)) 0 (2 * π) = 8 * |a| := by
  have hP : Primitive (fun θ => -(4 * |a|) * cos (θ / 2)) (fun θ => 2 * |a| * sin (θ / 2)) univ :=
    prim fun θ _ => by
    refine (((hasDerivAt_id' θ).div_const 2).cos.const_mul _).congr_deriv ?_; ring
  rw [integral_eq_sub_all (by fun_prop) hP]
  rw [show 2 * π / 2 = π by ring, Real.cos_pi, zero_div, Real.cos_zero]; ring

/-- Problem 30(i): the polar graph `f(θ) = a cos θ`, `0 ≤ θ ≤ π` (a circle), has length `π|a|`. -/
theorem problem30_i (a : ℝ) :
    IsLUB {s | ∃ P, IsPartition P 0 π ∧
      s = curveLen (fun θ => a * cos θ * cos θ) (fun θ => a * cos θ * sin θ) P} (π * |a|) := by
  have h := p19_polar_length (a := 0) (b := π) (f := fun θ => a * cos θ) (f' := fun θ => -(a * sin θ))
    (G := fun _ => |a|) Real.pi_pos (fun θ _ => p19_hd ((hasDerivAt_cos θ).const_mul a) (by ring))
    (fun θ _ => by fun_prop) (fun θ _ => by
      rw [show (a * cos θ) ^ 2 + (-(a * sin θ)) ^ 2 = a ^ 2 * (sin θ ^ 2 + cos θ ^ 2) by ring,
        Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq_eq_abs])
  rwa [(integral_const Real.pi_pos |a|).2, sub_zero, mul_comm] at h

/-- Problem 30(ii): the cardioid `f(θ) = a(1 - cos θ)`, `0 ≤ θ ≤ 2π`, has length `8|a|`. -/
theorem problem30_ii (a : ℝ) :
    IsLUB {s | ∃ P, IsPartition P 0 (2 * π) ∧
      s = curveLen (fun θ => a * (1 - cos θ) * cos θ) (fun θ => a * (1 - cos θ) * sin θ) P}
      (8 * |a|) := by
  have h := p19_polar_length (a := 0) (b := 2 * π) (f := fun θ => a * (1 - cos θ)) (f' := fun θ => a * sin θ)
    (G := fun θ => 2 * |a| * sin (θ / 2)) (by positivity)
    (fun θ _ => p19_hd (((hasDerivAt_cos θ).const_sub 1).const_mul a) (by ring))
    (fun θ _ => by fun_prop) (fun θ hθ => p19_one_sub_cos hθ)
  rwa [p19_integral_half_sin] at h

/-- Problem 30(iii): `f(θ) = a sin²(θ/2) = (a/2)(1 - cos θ)`, `0 ≤ θ ≤ 2π`, has length `4|a|`. -/
theorem problem30_iii (a : ℝ) :
    IsLUB {s | ∃ P, IsPartition P 0 (2 * π) ∧
      s = curveLen (fun θ => a * sin (θ / 2) ^ 2 * cos θ) (fun θ => a * sin (θ / 2) ^ 2 * sin θ) P}
      (4 * |a|) := by
  have e : (fun θ => a * sin (θ / 2) ^ 2) = fun θ => a / 2 * (1 - cos θ) := by
    funext θ
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [h]; linear_combination a * Real.sin_sq_add_cos_sq (θ / 2)
  have h := problem30_ii (a / 2)
  rw [abs_div, abs_two, show 8 * (|a| / 2) = 4 * |a| by ring] at h
  have e' : ∀ θ, a * sin (θ / 2) ^ 2 = a / 2 * (1 - cos θ) := fun θ => congrFun e θ
  simp only [e']
  exact h

/-- Problem 30(iv): the spiral `f(θ) = θ`, `0 ≤ θ ≤ 2π`, has length
`π√(1 + 4π²) + ½ arsinh(2π)` (`∫ √(1 + θ²) = θ√(1 + θ²)/2 + arsinh(θ)/2`). -/
theorem problem30_iv :
    IsLUB {s | ∃ P, IsPartition P 0 (2 * π) ∧ s = curveLen (fun θ => θ * cos θ) (fun θ => θ * sin θ) P}
      (π * √(1 + 4 * π ^ 2) + arsinh (2 * π) / 2) := by
  have h := p19_polar_length (a := 0) (b := 2 * π) (f := fun θ => θ) (f' := fun _ => 1) (G := fun θ => √(1 + θ ^ 2))
    (by positivity) (fun θ _ => p19_hd (hasDerivAt_id' θ) rfl) (fun θ _ => by fun_prop)
    (fun θ _ => by rw [one_pow, add_comm])
  have hP : Primitive (fun θ => θ * √(1 + θ ^ 2) / 2 + arsinh θ / 2) (fun θ => √(1 + θ ^ 2)) univ :=
    prim fun θ _ => by
    have hq : (0:ℝ) < 1 + θ ^ 2 := by positivity
    have hs : 0 < √(1 + θ ^ 2) := Real.sqrt_pos.mpr hq
    have hs2 : √(1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt hq.le
    refine ((((hasDerivAt_id' θ).mul (((hasDerivAt_pow 2 θ).const_add 1).sqrt hq.ne')).div_const 2).add
      ((Real.hasDerivAt_arsinh θ).div_const 2)).congr_deriv ?_
    field_simp
    linear_combination (-2:ℝ) * hs2
  rw [integral_eq_sub_all (by fun_prop) hP] at h
  convert h using 1
  simp only [Real.arsinh_zero]
  ring_nf

/-- Problem 30(v): `f(θ) = 3 sec θ`, `0 ≤ θ ≤ π/3` (a segment of the line `x = 3`), has length
`3√3`. -/
theorem problem30_v :
    IsLUB {s | ∃ P, IsPartition P 0 (π / 3) ∧
      s = curveLen (fun θ => 3 / cos θ * cos θ) (fun θ => 3 / cos θ * sin θ) P} (3 * √3) := by
  have hpi := Real.pi_pos
  have hcpos : ∀ θ ∈ Icc 0 (π / 3), 0 < cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h := p19_polar_length (a := 0) (b := π / 3) (f := fun θ => 3 / cos θ) (f' := fun θ => 3 * sin θ / cos θ ^ 2)
    (G := fun θ => 3 / cos θ ^ 2) (by positivity)
    (fun θ hθ => p19_hd ((hasDerivAt_const θ (3:ℝ)).div (hasDerivAt_cos θ) (hcpos θ hθ).ne')
      (by ring))
    (fun θ hθ => ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (hcpos θ hθ).ne'))
    (fun θ hθ => by
      have hc := (hcpos θ hθ).ne'
      rw [show (3 / cos θ) ^ 2 + (3 * sin θ / cos θ ^ 2) ^ 2 = (3 / cos θ ^ 2) ^ 2 by
        field_simp; linear_combination Real.sin_sq_add_cos_sq θ,
        Real.sqrt_sq (by have := hcpos θ hθ; positivity)])
  have hP : Primitive (fun θ => 3 * tan θ) (fun θ => 3 / cos θ ^ 2) (Ioo (-(π / 2)) (π / 2)) :=
    fun θ hθ => by
      have := primitive_smul 3 table_sec_sq θ (Real.cos_pos_of_mem_Ioo hθ).ne'
      convert this using 1; ring
  rw [integral_eq_sub_on (a := 0) (b := π / 3) (f := fun θ => 3 / cos θ ^ 2) (fun θ hθ => ContinuousAt.div (by fun_prop) (by fun_prop)
      (pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo hθ).ne')) hP ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩, Real.tan_pi_div_three, Real.tan_zero] at h
  convert h using 1; ring

/-- Problem 31(a): one arch of the cycloid `x = a(t - sin t)`, `y = a(1 - cos t)`,
`0 ≤ t ≤ 2π`, has length `8a` (`8|a|`). -/
theorem problem31_a (a : ℝ) :
    IsLUB {s | ∃ P, IsPartition P 0 (2 * π) ∧
      s = curveLen (fun t => a * (t - sin t)) (fun t => a * (1 - cos t)) P} (8 * |a|) := by
  have h := p19_curve_length (a := 0) (b := 2 * π) (u' := fun t => a * (1 - cos t)) (v' := fun t => a * sin t)
    (G := fun t => 2 * |a| * sin (t / 2)) (by positivity)
    (fun t _ => p19_hd (((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul a) (by ring))
    (fun t _ => p19_hd (((hasDerivAt_cos t).const_sub 1).const_mul a) (by ring))
    (by fun_prop) (by fun_prop) (fun t ht => p19_one_sub_cos ht)
  rwa [p19_integral_half_sin] at h

/-- Problem 31(b): the area under one arch of the cycloid.  If `g` (continuous on `[0, 2πa]`)
has the cycloid as its graph, `g(a(t - sin t)) = a(1 - cos t)`, then `∫₀^{2πa} g = 3πa²`
(substitution `x = u(t)`). -/
theorem problem31_b {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 (2 * π * a)))
    (hgv : ∀ t ∈ Icc 0 (2 * π), g (a * (t - sin t)) = a * (1 - cos t)) :
    integral g 0 (2 * π * a) = 3 * π * a ^ 2 := by
  have hpi := Real.pi_pos
  have hu : ∀ t ∈ Icc 0 (2 * π), a * (t - sin t) ∈ Icc 0 (2 * π * a) := fun t ht => by
    have h1 := Real.sin_le ht.1
    have h2 : sin (2 * π - t) ≤ 2 * π - t := Real.sin_le (by linarith [ht.2])
    rw [Real.sin_two_pi_sub] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  rw [p19_integral_eq_mathlib' (by rwa [uIcc_of_le (by positivity)])]
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 2 * π)
    (f := fun t => a * (t - sin t)) (f' := fun t => a * (1 - cos t)) (g := g)
    (fun t _ => ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul a) (by fun_prop)
    (hg.mono (by
      rintro _ ⟨t, ht, rfl⟩
      rw [uIcc_of_le (by positivity)] at ht
      exact hu t ht))
  simp only [Real.sin_zero, sub_zero, mul_zero, Real.sin_two_pi] at hsub
  rw [show a * (2 * π) = 2 * π * a by ring] at hsub
  rw [← hsub, intervalIntegral.integral_congr (g := fun t => a ^ 2 * (1 - cos t) ^ 2) fun t ht => by
    rw [uIcc_of_le (by positivity)] at ht
    simp only [Function.comp, hgv t ht]; ring]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => a ^ 2 * (t - 2 * sin t + (t + sin t * cos t) / 2))
    (fun t _ => by
      refine ((((hasDerivAt_id' t).sub ((hasDerivAt_sin t).const_mul 2)).add
        (((hasDerivAt_id' t).add ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).div_const 2)).const_mul
        (a ^ 2)).congr_deriv ?_
      linear_combination (-(a ^ 2) / 2) * Real.sin_sq_add_cos_sq t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]; ring

end Chapter19
end Spivak
