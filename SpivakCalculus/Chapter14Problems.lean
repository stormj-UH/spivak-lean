/-
# Spivak, *Calculus*, Chapter 14: Problems

Most problems integrate from a fixed point to a variable one on either side of
it, so we first establish Spivak's conventions in full — `∫ₐᶜ f + ∫ᶜᵇ f = ∫ₐᵇ f`
for *all* `a, b, c` in an interval where `f` is integrable — and the First
Fundamental Theorem on any open interval where `f` is continuous.
-/
import SpivakCalculus.Chapter14

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter14

open Set Chapter05 Chapter06 Chapter09 Chapter13

/-! ## Spivak's conventions: `∫ₐᵇ f = -∫ᵦᵃ f` and additivity in any order -/

theorem integral_swap (f : ℝ → ℝ) (a b : ℝ) : integral f a b = -integral f b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [integral, h, not_lt.mpr h.le]
  · simp [integral]
  · simp [integral, h, not_lt.mpr h.le]

theorem integral_self (f : ℝ → ℝ) (a : ℝ) : integral f a a = 0 := by simp [integral]

/-- Additivity for `a ≤ c ≤ b` inside `[p, q]`. -/
theorem add_sorted {f : ℝ → ℝ} {p q a b c : ℝ} (hf : Integrable f p q) (hpa : p ≤ a) (hac : a ≤ c)
    (hcb : c ≤ b) (hbq : b ≤ q) : integral f a c + integral f c b = integral f a b := by
  rcases hac.lt_or_eq with hac | rfl
  · rcases hcb.lt_or_eq with hcb | rfl
    · exact (theorem4_restrict hac hcb (integrable_sub hf hpa (hac.trans hcb) hbq)).2.2.symm
    · simp [integral_self]
  · simp [integral_self]

/-- `∫ₐᶜ f + ∫ᶜᵇ f = ∫ₐᵇ f` for all `a, b, c` in `[p, q]`. -/
theorem integral_add_general {f : ℝ → ℝ} {p q a b c : ℝ} (hf : Integrable f p q)
    (ha : a ∈ Icc p q) (hb : b ∈ Icc p q) (hc : c ∈ Icc p q) :
    integral f a c + integral f c b = integral f a b := by
  have s1 := integral_swap f a b
  have s2 := integral_swap f a c
  have s3 := integral_swap f c b
  rcases le_total a c with hac | hca <;> rcases le_total c b with hcb | hbc <;>
    rcases le_total a b with hab | hba
  · exact add_sorted hf ha.1 hac hcb hb.2
  · exact add_sorted hf ha.1 hac hcb hb.2
  · have := add_sorted hf ha.1 hab hbc hc.2; linarith
  · have := add_sorted hf hb.1 hba hac hc.2; linarith
  · have := add_sorted hf hc.1 hca hab hb.2; linarith
  · have := add_sorted hf hc.1 hcb hba ha.2; linarith
  · have := add_sorted hf hb.1 hbc hca ha.2; linarith
  · have := add_sorted hf hb.1 hbc hca ha.2; linarith

/-- The First Fundamental Theorem on an open interval: if `f` is continuous on
`(p, q)` and `a ∈ (p, q)`, then `x ↦ ∫ₐˣ f` has derivative `f(x)` at each
`x ∈ (p, q)`. -/
theorem ftc_open {f : ℝ → ℝ} {p q a x : ℝ} (hcont : ∀ y ∈ Ioo p q, ContinuousAtPoint f y)
    (ha : a ∈ Ioo p q) (hx : x ∈ Ioo p q) :
    HasDerivAtPoint (fun y => integral f a y) x (f x) := by
  set r := min (min a x - p) (q - max a x) / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min a x - p := by rcases le_total a x with h | h <;> simp [h] <;> linarith [ha.1, hx.1]
    have : 0 < q - max a x := by rcases le_total a x with h | h <;> simp [h] <;> linarith [ha.2, hx.2]
    positivity
  have hr1 : r ≤ (min a x - p) / 2 := by rw [hr]; gcongr; exact min_le_left _ _
  have hr2 : r ≤ (q - max a x) / 2 := by rw [hr]; gcongr; exact min_le_right _ _
  set p' := min a x - r
  set q' := max a x + r
  have hp'q : p < p' := by simp only [p']; linarith [min_le_left a x]
  have hq'q : q' < q := by simp only [q']; linarith [le_max_left a x]
  have hpq' : p' < q' := by simp only [p', q']; linarith [min_le_max (a := a) (b := x)]
  have hint : Integrable f p' q' := Chapter13.theorem3 hpq' fun y hy =>
    hcont y ⟨hp'q.trans_le hy.1, hy.2.trans_lt hq'q⟩
  have hxI : x ∈ Ioo p' q' := ⟨by simp only [p']; linarith [min_le_right a x],
    by simp only [q']; linarith [le_max_right a x]⟩
  have haI : a ∈ Icc p' q' := ⟨by simp only [p']; linarith [min_le_left a x],
    by simp only [q']; linarith [le_max_left a x]⟩
  have hF := theorem1 hint hxI (hcont x ⟨hp'q.trans hxI.1, hxI.2.trans hq'q⟩)
  have h := Chapter10.sub_deriv hF (Chapter10.theorem1 (integral f p' a) x)
  rw [sub_zero] at h
  refine problem21_b (δ := min (x - p') (q' - x)) (lt_min (by linarith [hxI.1]) (by linarith [hxI.2]))
    (fun y hy => ?_) h
  have h1 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [abs_lt] at h1 h2
  have := integral_add_general hint ⟨le_rfl, hpq'.le⟩ ⟨by linarith, by linarith⟩ haI
    (a := p') (b := y) (c := a)
  show integral f p' y - integral f p' a = integral f a y
  linarith

/-- `f` is continuous everywhere. -/
def Cont (f : ℝ → ℝ) : Prop := ∀ x, ContinuousAtPoint f x

/-- The First Fundamental Theorem for a function continuous everywhere. -/
theorem ftc_global {f : ℝ → ℝ} (hf : Cont f) (a x : ℝ) :
    HasDerivAtPoint (fun y => integral f a y) x (f x) :=
  ftc_open (p := min a x - 1) (q := max a x + 1) (fun y _ => hf y)
    ⟨by linarith [min_le_left a x], by linarith [le_max_left a x]⟩
    ⟨by linarith [min_le_right a x], by linarith [le_max_right a x]⟩

theorem cont_of_deriv {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAtPoint g x (g' x)) : Cont g :=
  fun x => Chapter09.theorem1 ⟨_, hg x⟩

theorem integrable_of_cont {f : ℝ → ℝ} (hf : Cont f) {a b : ℝ} (hab : a < b) : Integrable f a b :=
  Chapter13.theorem3 hab fun x _ => hf x

/-- Linearity of `∫ₐᵇ` in either order, for functions continuous everywhere. -/
theorem integral_add_all {f g : ℝ → ℝ} (hf : Cont f) (hg : Cont g) (a b : ℝ) :
    integral (fun x => f x + g x) a b = integral f a b + integral g a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact (theorem5 h (integrable_of_cont hf h) (integrable_of_cont hg h)).2
  · simp [integral_self]
  · rw [integral_swap, integral_swap f, integral_swap g,
      (theorem5 h (integrable_of_cont hf h) (integrable_of_cont hg h)).2]; ring

theorem integral_mul_all {f : ℝ → ℝ} (hf : Cont f) (c a b : ℝ) :
    integral (fun x => c * f x) a b = c * integral f a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact (theorem6 h (integrable_of_cont hf h) c).2
  · simp [integral_self]
  · rw [integral_swap, integral_swap f, (theorem6 h (integrable_of_cont hf h) c).2]; ring

theorem cont_mul {f g : ℝ → ℝ} (hf : Cont f) (hg : Cont g) : Cont (fun x => f x * g x) :=
  fun x => Chapter06.theorem1_mul (hf x) (hg x)

theorem cont_id : Cont (fun x => x) := fun x => Bridge.of_continuousAt continuousAt_id

/-! ## Problem 1 -/

/-- Problem 1(iii): `d/dx ∫_c^x (∫_d^y f) dy = ∫_d^x f`. -/
theorem problem1_iii {f : ℝ → ℝ} (hf : Cont f) (c d x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun y => integral f d y) c x) x (integral f d x) :=
  ftc_global (cont_of_deriv (ftc_global hf d)) c x

/-- Problem 1(iv): `d/dx ∫ₓᵇ g = -g(x)`. -/
theorem problem1_iv {g : ℝ → ℝ} (hg : Cont g) (b x : ℝ) :
    HasDerivAtPoint (fun x => integral g x b) x (-g x) := by
  have h := Chapter10.neg_deriv (ftc_global hg b x)
  have e : (fun x => -integral g b x) = fun x => integral g x b := by
    funext y; rw [integral_swap g b y]; ring
  rwa [e] at h

/-- Problem 1(v): `d/dx ∫ₐᵇ x g(t) dt = ∫ₐᵇ g`. -/
theorem problem1_v {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg : Integrable g a b) (x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun t => x * g t) a b) x (integral g a b) := by
  have e : (fun x => integral (fun t => x * g t) a b) = fun x => integral g a b * x := by
    funext y; rw [(theorem6 hab hg y).2, mul_comm]
  rw [e]
  simpa using hasDeriv_linear (integral g a b) 0 x

/-! ## Problem 3(a) -/

/-- If `f` is differentiable at `c ∈ (a, b)`, then `F(x) = ∫ₐˣ f` is differentiable at `c`. -/
theorem problem3_a {f : ℝ → ℝ} {a b c : ℝ} (hf : Integrable f a b) (hc : c ∈ Ioo a b)
    (hd : DifferentiableAtPoint f c) : DifferentiableAtPoint (fun x => integral f a x) c :=
  ⟨_, theorem1 hf hc (Chapter09.theorem1 hd)⟩

/-! ## Problem 8 -/

/-- Problem 8: if `f(0) = 0` and `0 < f' ≤ 1`, then `∫₀ˣ f³ ≤ (∫₀ˣ f)²` for `x ≥ 0`. -/
theorem problem8 {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < f' x) (hle : ∀ x, f' x ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    integral (fun t => f t ^ 3) 0 x ≤ integral f 0 x ^ 2 := by
  have hf : Cont f := cont_of_deriv hd
  have hf3 : Cont (fun t => f t ^ 3) := fun t => by
    have := Chapter06.theorem1_mul (Chapter06.theorem1_mul (hf t) (hf t)) (hf t)
    simpa [pow_succ, pow_two, mul_assoc] using this
  -- `f ≥ 0` on `[0, ∞)`
  have hfnn : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · obtain ⟨ξ, _, h⟩ := Chapter11.mvt_global hd ht
      rw [h0] at h; nlinarith [hpos ξ]
    · rw [h0]
  set I := fun y => integral f 0 y
  have hI : ∀ y, HasDerivAtPoint I y (f y) := ftc_global hf 0
  -- `H = 2∫f - f²` has `H' = 2f(1 - f') ≥ 0` and `H(0) = 0`
  set H := fun y => 2 * I y - f y ^ 2
  have hH : ∀ y, HasDerivAtPoint H y (2 * f y - 2 * f y * f' y) := fun y => by
    have := Chapter10.sub_deriv (Chapter10.theorem5 2 (hI y)) (Chapter10.pow_comp 2 (hd y))
    convert this using 1; push_cast; ring
  have hH0 : H 0 = 0 := by simp [H, I, integral_self, h0]
  have hHnn : ∀ t, 0 ≤ t → 0 ≤ H t := fun t ht => by
    rcases ht.lt_or_eq with ht | rfl
    · obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_global hH ht
      have := hfnn ξ hξ.1.le
      have : 0 ≤ 2 * f ξ - 2 * f ξ * f' ξ := by nlinarith [hle ξ]
      rw [hH0] at h; nlinarith
    · rw [hH0]
  -- `G = (∫f)² - ∫f³` has `G' = f·H ≥ 0` and `G(0) = 0`
  set G := fun y => I y ^ 2 - integral (fun t => f t ^ 3) 0 y
  have hG : ∀ y, HasDerivAtPoint G y (f y * H y) := fun y => by
    have := Chapter10.sub_deriv (Chapter10.pow_comp 2 (hI y)) (ftc_global hf3 0 y)
    convert this using 1; simp only [H]; push_cast; ring
  have hG0 : G 0 = 0 := by simp [G, I, integral_self]
  have : 0 ≤ G x := by
    rcases hx.lt_or_eq with hx | rfl
    · obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_global hG hx
      have := mul_nonneg (hfnn ξ hξ.1.le) (hHnn ξ hξ.1.le)
      rw [hG0] at h; nlinarith
    · rw [hG0]
  simp only [G, I] at this
  linarith

/-! ## Problems 11 and 12 -/

/-- Problem 11: `d/dx ∫₀ˣ x f(t) dt = ∫₀ˣ f + x f(x)`. -/
theorem problem11 {f : ℝ → ℝ} (hf : Cont f) (x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun t => x * f t) 0 x) x (integral f 0 x + x * f x) := by
  have e : (fun x => integral (fun t => x * f t) 0 x) = fun x => x * integral f 0 x := by
    funext y; exact integral_mul_all hf y 0 y
  rw [e]
  have := Chapter10.theorem4 (Chapter10.hasDeriv_id x) (ftc_global hf 0 x)
  convert this using 1; ring

/-- Problem 12: `∫₀ˣ f(u)(x - u) du = ∫₀ˣ (∫₀ᵘ f) du`. -/
theorem problem12 {f : ℝ → ℝ} (hf : Cont f) (x : ℝ) :
    integral (fun u => f u * (x - u)) 0 x = integral (fun u => integral f 0 u) 0 x := by
  have huf : Cont (fun u => u * f u) := cont_mul cont_id hf
  have hl : ∀ y, integral (fun u => f u * (y - u)) 0 y =
      y * integral f 0 y + (-1) * integral (fun u => u * f u) 0 y := by
    intro y
    have e : (fun u => f u * (y - u)) = fun u => y * f u + (-1) * (u * f u) := by
      funext u; ring
    rw [e, integral_add_all (fun t => Chapter06.theorem1_mul (Bridge.of_continuousAt continuousAt_const) (hf t))
      (fun t => Chapter06.theorem1_mul (Bridge.of_continuousAt continuousAt_const) (huf t)),
      integral_mul_all hf, integral_mul_all huf]
  have hL : ∀ y, HasDerivAtPoint (fun y => integral (fun u => f u * (y - u)) 0 y) y (integral f 0 y) := by
    intro y
    have e : (fun y => integral (fun u => f u * (y - u)) 0 y) =
        fun y => y * integral f 0 y + (-1) * integral (fun u => u * f u) 0 y := funext hl
    rw [e]
    have := Chapter10.theorem3 (Chapter10.theorem4 (Chapter10.hasDeriv_id y) (ftc_global hf 0 y))
      (Chapter10.theorem5 (-1) (ftc_global huf 0 y))
    convert this using 1; ring
  have hR : ∀ y, HasDerivAtPoint (fun y => integral (fun u => integral f 0 u) 0 y) y (integral f 0 y) :=
    ftc_global (cont_of_deriv (ftc_global hf 0)) 0
  have := Chapter11.corollary2_global hL hR x
  simp only [integral_self] at this
  linarith

/-! ## Problem 15: periodic functions -/

/-- Problem 15(a): for continuous `f` of period `a`, `∫_b^{b+a} f = ∫₀ᵃ f`. -/
theorem problem15_a {f : ℝ → ℝ} (hf : Cont f) {a : ℝ} (hper : ∀ x, f (x + a) = f x) (b : ℝ) :
    integral f b (b + a) = integral f 0 a := by
  set G := fun y => integral f 0 (y + a) - integral f 0 y
  have hsplit : ∀ y, integral f y (y + a) = G y := fun y => by
    have := integral_add_general (p := min 0 (min y (y + a)) - 1) (q := max 0 (max y (y + a)) + 1)
      (a := 0) (b := y + a) (c := y)
      (integrable_of_cont hf (by linarith [min_le_left 0 (min y (y + a)), le_max_left 0 (max y (y + a))]))
      ⟨by linarith [min_le_left 0 (min y (y + a))], by linarith [le_max_left 0 (max y (y + a))]⟩
      ⟨by linarith [min_le_right 0 (min y (y + a)), min_le_right y (y + a)],
        by linarith [le_max_right 0 (max y (y + a)), le_max_right y (y + a)]⟩
      ⟨by linarith [min_le_right 0 (min y (y + a)), min_le_left y (y + a)],
        by linarith [le_max_right 0 (max y (y + a)), le_max_left y (y + a)]⟩
    simp only [G]; linarith
  have hG : ∀ y, HasDerivAtPoint G y 0 := fun y => by
    have h1 := problem8_a a (ftc_global hf 0 (y + a))
    have := Chapter10.sub_deriv h1 (ftc_global hf 0 y)
    rwa [hper, sub_self] at this
  have := Chapter11.const_of_deriv_zero hG b 0
  rw [hsplit b, this]
  simp [G, integral_self]

/-- Problem 15(c): if `f'` has period `a`, then `f` has period `a` iff `f(a) = f(0)`. -/
theorem problem15_c {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) {a : ℝ}
    (hper : ∀ x, f' (x + a) = f' x) : (∀ x, f (x + a) = f x) ↔ f a = f 0 := by
  constructor
  · intro h; simpa using h 0
  · intro h x
    have hD : ∀ y, HasDerivAtPoint (fun y => f (y + a) - f y) y 0 := fun y => by
      have := Chapter10.sub_deriv (problem8_a a (hd (y + a))) (hd y)
      rwa [hper, sub_self] at this
    have := Chapter11.const_of_deriv_zero hD x 0
    simp only [zero_add] at this
    linarith

/-! ## Problem 19: `∫ 1/t` -/

/-- Problem 19(a): `F(x) = ∫₁ˣ 1/t` has `F'(x) = 1/x` for `x > 0`. -/
theorem problem19_F {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => integral (fun t => 1 / t) 1 x) x (1 / x) :=
  ftc_open (p := 0) (q := max 1 x + 1)
    (fun y hy => Bridge.of_continuousAt (continuousAt_const.div continuousAt_id hy.1.ne'))
    ⟨one_pos, by linarith [le_max_left 1 x]⟩ ⟨hx, by linarith [le_max_right 1 x]⟩

/-- `∫ₐᶜ 1/t + ∫ᶜᵇ 1/t = ∫ₐᵇ 1/t` for positive `a, b, c`. -/
theorem inv_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    integral (fun t => 1 / t) a c + integral (fun t => 1 / t) c b = integral (fun t => 1 / t) a b := by
  set p := min a (min b c) / 2
  set q := max a (max b c) + 1
  have hp : 0 < p := by positivity
  have hpa : p < a := by simp only [p]; linarith [min_le_left a (min b c), lt_min ha (lt_min hb hc)]
  have hpb : p < b := by
    simp only [p]; linarith [min_le_right a (min b c), min_le_left b c, lt_min ha (lt_min hb hc)]
  have hpc : p < c := by
    simp only [p]; linarith [min_le_right a (min b c), min_le_right b c, lt_min ha (lt_min hb hc)]
  have hqa : a < q := by simp only [q]; linarith [le_max_left a (max b c)]
  have hqb : b < q := by simp only [q]; linarith [le_max_right a (max b c), le_max_left b c]
  have hqc : c < q := by simp only [q]; linarith [le_max_right a (max b c), le_max_right b c]
  exact integral_add_general (theorem3 (hpa.trans hqa) (contOn_inv hp))
    ⟨hpa.le, hqa.le⟩ ⟨hpb.le, hqb.le⟩ ⟨hpc.le, hqc.le⟩

/-- Problem 19(a): `G(x) = ∫_b^{bx} 1/t` also has `G'(x) = 1/x`. -/
theorem problem19_G {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAtPoint (fun x => integral (fun t => 1 / t) b (b * x)) x (1 / x) := by
  have hbx : 0 < b * x := mul_pos hb hx
  have h := Chapter10.theorem9 (by simpa using hasDeriv_linear b 0 x) (problem19_F hbx)
  have h2 := Chapter10.sub_deriv h (Chapter10.theorem1 (integral (fun t => 1 / t) 1 b) x)
  have e : 1 / (b * x) * b - 0 = 1 / x := by rw [sub_zero]; field_simp
  rw [e] at h2
  refine problem21_b (δ := x / 2) (by linarith) (fun y hy => ?_) h2
  rw [abs_lt] at hy
  have := inv_add (a := 1) (b := b * y) (c := b) one_pos (mul_pos hb (by linarith)) hb
  show integral (fun t => 1 / t) 1 (b * y) - integral (fun t => 1 / t) 1 b =
    integral (fun t => 1 / t) b (b * y)
  linarith

/-- Problem 19(b): `∫₁ᵃ 1/t + ∫₁ᵇ 1/t = ∫₁ᵃᵇ 1/t` for all `a, b > 0`. -/
theorem problem19_b {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    integral (fun t => 1 / t) 1 a + integral (fun t => 1 / t) 1 b =
      integral (fun t => 1 / t) 1 (a * b) := by
  -- `G(x) - F(x)` has derivative `0` on `(0, ∞)` and vanishes at `1`
  set D := fun x => integral (fun t => 1 / t) b (b * x) - integral (fun t => 1 / t) 1 x
  have hD : ∀ x, 0 < x → HasDerivAtPoint D x 0 := fun x hx => by
    have := Chapter10.sub_deriv (problem19_G hb hx) (problem19_F hx)
    rwa [sub_self] at this
  have hD1 : D 1 = 0 := by simp [D, integral_self]
  have hDa : D a = D 1 := by
    have hcont : ∀ u v, 0 < u → Chapter07.ContinuousOnIcc D u v := fun u v hu y hy =>
      Chapter09.theorem1 ⟨_, hD y (hu.trans_le hy.1)⟩
    rcases le_total 1 a with h | h
    · exact Chapter11.corollary1 h (hcont 1 a one_pos) (fun y hy => hD y (by linarith [hy.1]))
        (fun _ _ => rfl)
    · exact (Chapter11.corollary1 h (hcont a 1 ha) (fun y hy => hD y (by linarith [hy.1]))
        (fun _ _ => rfl)).symm
  rw [hD1] at hDa
  have := inv_add (a := 1) (b := a * b) (c := b) one_pos (mul_pos ha hb) hb
  simp only [D] at hDa
  rw [mul_comm b a] at hDa
  linarith

/-! ## Problem 21 -/

/-- Problem 21: `d/dx ∫_{f(x)}^{g(x)} h = h(g(x)) g'(x) - h(f(x)) f'(x)`. -/
theorem problem21 {h f g : ℝ → ℝ} {x df dg : ℝ} (hh : Cont h) (hf : HasDerivAtPoint f x df)
    (hg : HasDerivAtPoint g x dg) :
    HasDerivAtPoint (fun x => integral h (f x) (g x)) x (h (g x) * dg - h (f x) * df) := by
  have e : (fun x => integral h (f x) (g x)) = fun x => integral h 0 (g x) - integral h 0 (f x) := by
    funext y
    have := integral_add_general (p := min 0 (min (f y) (g y)) - 1) (q := max 0 (max (f y) (g y)) + 1)
      (a := 0) (b := g y) (c := f y)
      (integrable_of_cont hh (by linarith [min_le_left 0 (min (f y) (g y)), le_max_left 0 (max (f y) (g y))]))
      ⟨by linarith [min_le_left 0 (min (f y) (g y))], by linarith [le_max_left 0 (max (f y) (g y))]⟩
      ⟨by linarith [min_le_right 0 (min (f y) (g y)), min_le_right (f y) (g y)],
        by linarith [le_max_right 0 (max (f y) (g y)), le_max_right (f y) (g y)]⟩
      ⟨by linarith [min_le_right 0 (min (f y) (g y)), min_le_left (f y) (g y)],
        by linarith [le_max_right 0 (max (f y) (g y)), le_max_left (f y) (g y)]⟩
    linarith
  rw [e]
  exact Chapter10.sub_deriv (Chapter10.theorem9 hg (ftc_global hh 0 (g x)))
    (Chapter10.theorem9 hf (ftc_global hh 0 (f x)))

/-! ## Problem 22 -/

/-- Problem 22: if `f(0) = 0` and `f'` is integrable on `[0, 1]`, then
`|f(x)| ≤ √(∫₀¹ f'²)` on `[0, 1]`; the hypothesis `f(0) = 0` is needed (`f = 1`). -/
theorem problem22 {f f' : ℝ → ℝ} (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAtPoint f x (f' x))
    (hint : Integrable f' 0 1) (h0 : f 0 = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ Real.sqrt (integral (fun t => f' t * f' t) 0 1) := by
  intro x hx
  apply Real.abs_le_sqrt
  rcases hx.1.lt_or_eq with hx0 | rfl
  · have hsub := integrable_sub hint le_rfl hx0 hx.2
    have hfx : f x = integral f' 0 x := by
      rw [theorem2 hx0 hsub (fun t ht => hd t ⟨ht.1, ht.2.trans hx.2⟩), h0, sub_zero]
    have hcs := problem39_d hx0 hsub
    have hsq := problem38 one_pos hint hint
    have hmono := integral_le_of_sub hsq (fun t _ => mul_self_nonneg (f' t)) le_rfl hx0 hx.2
    have hnn := problem13_a hx0 (problem38 hx0 hsub hsub) (fun t _ => mul_self_nonneg (f' t))
    rw [hfx]
    nlinarith [hx.2]
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact problem13_a one_pos (problem38 one_pos hint hint) (fun t _ => mul_self_nonneg (f' t))

theorem problem22_needed :
    (∀ x : ℝ, HasDerivAtPoint (fun _ => (1:ℝ)) x 0) ∧
      integral (fun t => (0:ℝ) * 0) 0 1 = 0 ∧ ¬ (|(1:ℝ)| ≤ Real.sqrt 0) := by
  refine ⟨fun x => hasDeriv_const 1 x, ?_, by norm_num⟩
  simpa using (integral_const one_pos 0).2

/-! ## Problem 23: separable differential equations -/

/-- Problem 23(a),(b): with `G' = g` and `F' = f`, a function `y` satisfies
`g(y(x)) y'(x) = f(x)` everywhere iff `G(y(x)) = F(x) + c` for a constant `c`
(for differentiable `y`). -/
theorem problem23 {g G f F y y' : ℝ → ℝ} (hG : ∀ t, HasDerivAtPoint G t (g t))
    (hF : ∀ t, HasDerivAtPoint F t (f t)) (hy : ∀ x, HasDerivAtPoint y x (y' x)) :
    (∀ x, g (y x) * y' x = f x) ↔ ∃ c, ∀ x, G (y x) = F x + c := by
  have hGy : ∀ x, HasDerivAtPoint (fun x => G (y x)) x (g (y x) * y' x) :=
    fun x => Chapter10.theorem9 (hy x) (hG (y x))
  constructor
  · intro h
    refine ⟨G (y 0) - F 0, fun x => ?_⟩
    have := Chapter11.corollary2_global (d := f) (fun x => by rw [← h]; exact hGy x) hF x
    linarith
  · rintro ⟨c, hc⟩ x
    have e : (fun x => G (y x)) = fun x => F x + c := funext hc
    have h1 := hGy x
    rw [e] at h1
    have h2 := Chapter10.theorem3 (hF x) (Chapter10.theorem1 c x)
    rw [add_zero] at h2
    exact deriv_unique h1 h2

/-! ## Problem 25(a): an improper integral -/

/-- Problem 25(a), for `r = -n` with `n ≥ 2`: `∫₁^∞ x⁻ⁿ dx = 1/(n - 1)`. -/
theorem problem25_a {n : ℕ} (hn : 2 ≤ n) :
    ApproachesAtTop (fun N => integral (fun x => x ^ (-(n : ℤ))) 1 N) (1 / ((n : ℝ) - 1)) := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  intro ε hε
  refine ⟨max 1 (1 / (ε * ((n : ℝ) - 1))), fun N hN => ?_⟩
  have hN1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : 0 < N := by linarith
  show |integral (fun x : ℝ => x ^ (-(n : ℤ))) 1 N - 1 / ((n : ℝ) - 1)| < ε
  rw [integral_zpow (show n ≠ 1 by omega) hN1 (fun h => by linarith [h.1])]
  have hz : N ^ (-(n : ℤ) + 1) = 1 / N ^ (n - 1) := by
    rw [show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by push_cast [show 1 ≤ n by omega]; ring,
      zpow_neg, zpow_natCast, one_div]
  rw [hz, one_zpow]
  have hpow : N ≤ N ^ (n - 1) := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (n - 1) := pow_le_pow_right₀ hN1.le (by omega)
  have hNpow : 0 < N ^ (n - 1) := by positivity
  have hn2 : (n : ℝ) - 1 ≠ 0 := (show (0:ℝ) < n - 1 by linarith).ne'
  have hn3 : -(n : ℝ) + 1 ≠ 0 := (show -(n:ℝ) + 1 < 0 by linarith).ne
  have e : 1 / N ^ (n - 1) / (-(n : ℝ) + 1) - 1 / (-(n : ℝ) + 1) - 1 / ((n : ℝ) - 1) =
      -(1 / N ^ (n - 1)) / ((n : ℝ) - 1) := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by linarith),
    div_lt_iff₀ (by linarith), div_lt_iff₀ hNpow]
  have hbig : 1 / (ε * ((n : ℝ) - 1)) < N := lt_of_le_of_lt (le_max_right _ _) hN
  rw [div_lt_iff₀ (by nlinarith)] at hbig
  nlinarith

end Chapter14
end Spivak
