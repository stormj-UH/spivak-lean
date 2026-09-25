/-
# Spivak, *Calculus*, Chapter 18: The Logarithm and Exponential Functions

* **Definition.** `log x = ∫₁ˣ 1/t` for `x > 0` (`logS`), with the Chapter 13 integral;
* **Theorem 1** `log(xy) = log x + log y`, by Spivak's derivative argument, and its
  corollaries; `log` is unbounded in both directions;
* **Definition.** `exp = log⁻¹` (`expS`, the unique `y > 0` with `log y = x`, which
  exists by the Intermediate Value Theorem);
* **Theorem 2** `exp' = exp` (inverse-function rule), **Theorem 3**
  `exp(x+y) = exp x exp y`; `e = exp 1` with `2 < e < 4`;
* `aˣ = e^{x log a}` and **Theorem 4**; `logₐ`; the derivatives of `aˣ`, `logₐ`, `g^h`, `xᵃ`;
* **Theorem 5** (`f' = f ⇒ f = c eˣ`) and **Theorem 6** (`eˣ/xⁿ → ∞`);
* the function `e^{-1/x²}` (continuous, `f'(0) = f''(0) = 0`).

Spivak's `log` and `exp` are then identified with Mathlib's (`logS_eq`, `expS_eq`).
-/
import SpivakCalculus.Chapter15
import SpivakCalculus.Chapter05Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter18

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14

/-! ## The logarithm -/

/-- **Definition.** `log x = ∫₁ˣ 1/t dt`. -/
noncomputable def logS (x : ℝ) : ℝ := integral (fun t => 1 / t) 1 x

theorem hasDeriv_logS {x : ℝ} (hx : 0 < x) : HasDerivAtPoint logS x (1 / x) := problem19_F hx

theorem logS_one : logS 1 = 0 := integral_self _ 1

theorem cont_logS {x : ℝ} (hx : 0 < x) : ContinuousAtPoint logS x :=
  Chapter09.theorem1 ⟨_, hasDeriv_logS hx⟩

/-- Two functions on `(0, ∞)` with the same derivative differ by a constant. -/
theorem eq_of_deriv_pos {f g f' : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAtPoint f x (f' x))
    (hg : ∀ x, 0 < x → HasDerivAtPoint g x (f' x)) {x : ℝ} (hx : 0 < x) :
    f x - g x = f 1 - g 1 := by
  have hD : ∀ t, 0 < t → HasDerivAtPoint (fun t => f t - g t) t 0 := fun t ht => by
    have := Chapter10.sub_deriv (hf t ht) (hg t ht); rwa [sub_self] at this
  have hc : ∀ u v, 0 < u → Chapter07.ContinuousOnIcc (fun t => f t - g t) u v :=
    fun u v hu t ht => Chapter09.theorem1 ⟨_, hD t (hu.trans_le ht.1)⟩
  rcases le_total 1 x with h | h
  · exact Chapter11.corollary1 h (hc 1 x one_pos) (fun t ht => hD t (by linarith [ht.1]))
      (fun _ _ => rfl)
  · exact (Chapter11.corollary1 h (hc x 1 hx) (fun t ht => hD t (by linarith [ht.1]))
      (fun _ _ => rfl)).symm

/-- **Theorem 1.** `log(xy) = log x + log y`. -/
theorem theorem1 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : logS (x * y) = logS x + logS y := by
  have hf : ∀ t, 0 < t → HasDerivAtPoint (fun t => logS (t * y)) t (1 / t) := fun t ht => by
    have hl : HasDerivAtPoint (fun t => t * y) t y := by
      have := hasDeriv_linear y 0 t; convert this using 1; funext s; ring
    have h := Chapter10.theorem9 hl (hasDeriv_logS (mul_pos ht hy))
    show HasDerivAtPoint (logS ∘ fun t => t * y) t (1 / t)
    convert h using 1; field_simp
  have := eq_of_deriv_pos hf (fun t ht => hasDeriv_logS ht) hx
  simp only [one_mul, logS_one, sub_zero] at this
  linarith

/-- **Corollary 1.** `log(xⁿ) = n log x`. -/
theorem corollary1 {x : ℝ} (hx : 0 < x) (n : ℕ) : logS (x ^ n) = n * logS x := by
  induction n with
  | zero => simp [logS_one]
  | succ n ih => rw [pow_succ, theorem1 (pow_pos hx n) hx, ih]; push_cast; ring

/-- **Corollary 2.** `log(x/y) = log x - log y`. -/
theorem corollary2 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : logS (x / y) = logS x - logS y := by
  have := theorem1 (div_pos hx hy) hy
  rw [div_mul_cancel₀ _ hy.ne'] at this
  linarith

theorem logS_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) : logS x < logS y :=
  Chapter11.corollary3_increasing (f' := fun t => 1 / t) (a := x) (b := y)
    (fun t ht => cont_logS (hx.trans_le ht.1)) (fun t ht => hasDeriv_logS (hx.trans ht.1))
    (fun t ht => one_div_pos.mpr (hx.trans ht.1)) ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy

theorem logS_pos {x : ℝ} (hx : 1 < x) : 0 < logS x := by
  have := logS_strictMono one_pos hx; rwa [logS_one] at this

theorem integrable_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) : Integrable (fun t => 1 / t) a b :=
  Chapter13.theorem3 hab (contOn_inv ha)

/-- `1/2 < log 2 < 1`: `1/t` lies strictly between `1/2` and `1` on `(1, 2)`. -/
theorem logS_two_bounds : 1 / 2 < logS 2 ∧ logS 2 < 1 := by
  have hI := integrable_inv (a := 1) (b := 2) one_pos (by norm_num)
  have hc2 := integral_const (show (1:ℝ) < 2 by norm_num) (1 / 2)
  have hc1 := integral_const (show (1:ℝ) < 2 by norm_num) 1
  have hcont : ∀ c : ℝ, ContinuousAtPoint (fun t : ℝ => 1 / t - c) 2 := fun c =>
    Bridge.of_continuousAt ((continuousAt_const.div continuousAt_id (by norm_num)).sub continuousAt_const)
  have hcont' : ∀ c : ℝ, ContinuousAtPoint (fun t : ℝ => c - 1 / t) 2 := fun c =>
    Bridge.of_continuousAt (continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num)))
  constructor
  · have hpos := problem31_b (a := 1) (b := 2) (x₀ := 1) (by norm_num)
      (integrable_sub_fun (by norm_num) hI hc2.1)
      (fun t ht => by
        have : 1 / 2 ≤ 1 / t := one_div_le_one_div_of_le (by linarith [ht.1]) ht.2
        show 0 ≤ 1 / t - 1 / 2; linarith)
      ⟨le_rfl, by norm_num⟩
      (Bridge.of_continuousAt ((continuousAt_const.div continuousAt_id (by norm_num)).sub continuousAt_const))
      (by norm_num)
    rw [integral_sub_fun (by norm_num) hI hc2.1, hc2.2] at hpos
    unfold logS; linarith
  · have hpos := problem31_b (a := 1) (b := 2) (x₀ := 2) (by norm_num)
      (integrable_sub_fun (by norm_num) hc1.1 hI)
      (fun t ht => by
        have : 1 / t ≤ 1 := by rw [div_le_one (by linarith [ht.1])]; exact ht.1
        show 0 ≤ 1 - 1 / t; linarith)
      ⟨by norm_num, le_rfl⟩ (hcont' 1) (by norm_num)
    rw [integral_sub_fun (by norm_num) hc1.1 hI, hc1.2] at hpos
    unfold logS; linarith

/-- `log` is unbounded above and below: `log 2ⁿ = n log 2`, `log 2⁻ⁿ = -n log 2`. -/
theorem logS_unbounded (x : ℝ) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ logS a < x ∧ x < logS b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |x|)
  have h2 := logS_two_bounds.1
  have hb : logS (2 ^ n) = n * logS 2 := corollary1 (by norm_num) n
  have ha : logS (1 / 2 ^ n) = -(n * logS 2) := by
    rw [corollary2 one_pos (by positivity), logS_one, hb]; ring
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : |x| < n * logS 2 := by nlinarith [abs_nonneg x]
  refine ⟨1 / 2 ^ n, 2 ^ n, by positivity, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hn; linarith [abs_nonneg x]
    · rw [div_lt_iff₀ (by positivity)]
      have : (1:ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hpos.ne'
      nlinarith
  · rw [ha]; linarith [neg_abs_le x]
  · rw [hb]; linarith [le_abs_self x]

/-! ## The exponential function -/

theorem exists_exp (x : ℝ) : ∃ y, 0 < y ∧ logS y = x := by
  obtain ⟨a, b, ha, hab, hax, hxb⟩ := logS_unbounded x
  obtain ⟨y, hy, h⟩ := Chapter07.theorem4 hab (fun t ht => cont_logS (ha.trans_le ht.1)) ⟨hax, hxb⟩
  exact ⟨y, ha.trans hy.1, h⟩

open Classical in
/-- **Definition.** `exp = log⁻¹`. -/
noncomputable def expS (x : ℝ) : ℝ := Classical.choose (exists_exp x)

theorem expS_pos (x : ℝ) : 0 < expS x := (Classical.choose_spec (exists_exp x)).1
theorem logS_expS (x : ℝ) : logS (expS x) = x := (Classical.choose_spec (exists_exp x)).2

theorem logS_injective {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : logS x = logS y) : x = y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · linarith [logS_strictMono hx hxy]
  · rfl
  · linarith [logS_strictMono hy hxy]

theorem expS_logS {y : ℝ} (hy : 0 < y) : expS (logS y) = y :=
  logS_injective (expS_pos _) hy (logS_expS _)

/-- **Theorem 2.** `exp' = exp`. -/
theorem theorem2 (x : ℝ) : HasDerivAtPoint expS x (expS x) := by
  set a := expS x
  have ha : 0 < a := expS_pos x
  have hball : Icc (a - a / 2) (a + a / 2) ⊆ Ioi 0 := fun y hy => by
    simp only [mem_Ioi]; linarith [hy.1]
  have hinj : InjOn logS (Ioi 0) := fun u hu v hv h => logS_injective hu hv h
  have h := Chapter12.theorem5' ordConnected_Ioi (fun y hy => cont_logS hy) hinj
    (fun y hy => expS_logS hy) (half_pos ha) hball (hasDeriv_logS ha) (one_div_pos.mpr ha).ne'
  rw [logS_expS, one_div_one_div] at h
  exact h

/-- **Theorem 3.** `exp(x + y) = exp x · exp y`. -/
theorem theorem3 (x y : ℝ) : expS (x + y) = expS x * expS y := by
  apply logS_injective (expS_pos _) (mul_pos (expS_pos x) (expS_pos y))
  rw [theorem1 (expS_pos x) (expS_pos y), logS_expS, logS_expS, logS_expS]

theorem expS_zero : expS 0 = 1 := by rw [← logS_one, expS_logS one_pos]

theorem expS_neg (x : ℝ) : expS (-x) = 1 / expS x := by
  have := theorem3 x (-x)
  rw [add_neg_cancel, expS_zero] at this
  field_simp [(expS_pos x).ne']; linarith

theorem expS_nat_mul (n : ℕ) (x : ℝ) : expS (n * x) = expS x ^ n := by
  induction n with
  | zero => simp [expS_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, theorem3, ih, pow_succ]

theorem expS_strictMono {x y : ℝ} (hxy : x < y) : expS x < expS y := by
  by_contra h
  push_neg at h
  rcases h.lt_or_eq with h | h
  · have := logS_strictMono (expS_pos y) h; rw [logS_expS, logS_expS] at this; linarith
  · have := congrArg logS h; rw [logS_expS, logS_expS] at this; linarith

/-- **Definition.** `e = exp(1)`. -/
noncomputable def eS : ℝ := expS 1

/-- `2 < e < 4`. -/
theorem two_lt_e_lt_four : 2 < eS ∧ eS < 4 := by
  obtain ⟨h1, h2⟩ := logS_two_bounds
  have h4 : logS 4 = 2 * logS 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, corollary1 (by norm_num)]; norm_num
  have he : logS eS = 1 := logS_expS 1
  constructor
  · by_contra h; push_neg at h
    rcases h.lt_or_eq with h | h
    · have := logS_strictMono (x := eS) (expS_pos 1) h; rw [he] at this; linarith
    · rw [h] at he; linarith
  · by_contra h; push_neg at h
    rcases h.lt_or_eq with h | h
    · have := logS_strictMono (by norm_num) h; rw [he, h4] at this; linarith
    · rw [← h, h4] at he; linarith

/-- `exp x = eˣ` for rational `x = m/n`: `exp(m/n)ⁿ = eᵐ`. -/
theorem expS_rat (m : ℤ) (n : ℕ) (hn : 0 < n) : expS (m / n) ^ n = eS ^ m := by
  rw [← expS_nat_mul, show (n:ℝ) * (m / n) = m by field_simp]
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · push_cast; rw [show (k:ℝ) = k * 1 by ring, expS_nat_mul]; simp [eS]
  · push_cast
    rw [show -(k:ℝ) = -(k * 1) by ring, expS_neg, expS_nat_mul, zpow_neg, zpow_natCast]
    simp [eS]

/-! ## `aˣ` and `logₐ` -/

/-- **Definition.** `aˣ = e^{x log a}` for `a > 0`. -/
noncomputable def rpowS (a x : ℝ) : ℝ := expS (x * logS a)

/-- **Theorem 4.** `(aᵇ)ᶜ = a^{bc}`, `a¹ = a`, `a^{x+y} = aˣ aʸ`. -/
theorem theorem4 {a : ℝ} (ha : 0 < a) (b c x y : ℝ) :
    rpowS (rpowS a b) c = rpowS a (b * c) ∧ rpowS a 1 = a ∧
      rpowS a (x + y) = rpowS a x * rpowS a y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rpowS, logS_expS]; ring_nf
  · simp only [rpowS, one_mul, expS_logS ha]
  · simp only [rpowS, add_mul, theorem3]

theorem rpowS_increasing {a : ℝ} (ha : 1 < a) {x y : ℝ} (hxy : x < y) : rpowS a x < rpowS a y :=
  expS_strictMono (mul_lt_mul_of_pos_right hxy (logS_pos ha))

theorem rpowS_decreasing {a : ℝ} (ha0 : 0 < a) (ha : a < 1) {x y : ℝ} (hxy : x < y) :
    rpowS a y < rpowS a x := by
  have : logS a < 0 := by have := logS_strictMono ha0 ha; rwa [logS_one] at this
  exact expS_strictMono (mul_lt_mul_of_neg_right hxy this)

/-- `logₐ x = log x / log a` inverts `aˣ`. -/
noncomputable def logbS (a x : ℝ) : ℝ := logS x / logS a

theorem logbS_spec {a x : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hx : 0 < x) :
    rpowS a (logbS a x) = x ∧ ∀ y, logbS a (rpowS a y) = y := by
  have hl : logS a ≠ 0 := fun h => ha1 (logS_injective ha one_pos (h.trans logS_one.symm))
  refine ⟨?_, fun y => ?_⟩
  · simp only [rpowS, logbS, div_mul_cancel₀ _ hl, expS_logS hx]
  · simp only [rpowS, logbS, logS_expS]; field_simp

theorem hasDeriv_rpowS {a : ℝ} (x : ℝ) : HasDerivAtPoint (rpowS a) x (logS a * rpowS a x) := by
  have hl : HasDerivAtPoint (fun x => x * logS a) x (logS a) := by
    have := hasDeriv_linear (logS a) 0 x; convert this using 1; funext s; ring
  have := Chapter10.theorem9 hl (theorem2 (x * logS a))
  show HasDerivAtPoint (expS ∘ fun x => x * logS a) x _
  convert this using 1
  simp only [rpowS]; ring

theorem hasDeriv_logbS {a x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (logbS a) x (1 / (x * logS a)) := by
  have := Chapter10.theorem5 (1 / logS a) (hasDeriv_logS hx)
  convert this using 1
  · funext y; simp only [logbS]; ring
  · field_simp

/-- The derivative of `g(x)^{h(x)} = e^{h log g}`. -/
theorem hasDeriv_rpow_general {g h : ℝ → ℝ} {x dg dh : ℝ} (hg0 : 0 < g x)
    (hg : HasDerivAtPoint g x dg) (hh : HasDerivAtPoint h x dh) :
    HasDerivAtPoint (fun x => rpowS (g x) (h x)) x
      (rpowS (g x) (h x) * (dh * logS (g x) + h x * (dg / g x))) := by
  have hlog := Chapter10.theorem9 hg (hasDeriv_logS hg0)
  have hprod := Chapter10.theorem4 hh hlog
  have := Chapter10.theorem9 hprod (theorem2 (h x * logS (g x)))
  simp only [Function.comp_def] at this hlog
  convert this using 1
  · rfl
  · simp only [rpowS]; field_simp

/-- `(xᵃ)' = a x^{a-1}` for `x > 0`. -/
theorem hasDeriv_rpow_const (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => rpowS x a) x (a * rpowS x (a - 1)) := by
  have := hasDeriv_rpow_general (g := fun x => x) (h := fun _ => a) hx
    (Chapter10.hasDeriv_id x) (hasDeriv_const a x)
  convert this using 1
  have e : rpowS x (a - 1) = rpowS x a / x := by
    simp only [rpowS, sub_mul, one_mul]
    rw [sub_eq_add_neg, theorem3, expS_neg, expS_logS hx]; ring
  rw [e]; ring

/-! ## Theorems 5 and 6 -/

/-- **Theorem 5.** If `f' = f`, then `f = c eˣ`. -/
theorem theorem5 {f : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f x)) :
    ∃ c, ∀ x, f x = c * expS x := by
  have hg : ∀ x, HasDerivAtPoint (fun x => f x / expS x) x 0 := fun x => by
    have := Chapter10.theorem8 (hf x) (theorem2 x) (expS_pos x).ne'
    convert this using 1; ring
  refine ⟨f 0 / expS 0, fun x => ?_⟩
  have := Chapter11.const_of_deriv_zero hg x 0
  rw [← this]; field_simp [(expS_pos x).ne']

/-- Step 1 of Theorem 6: `eˣ > x`, because `log x < x` for `x > 0`. -/
theorem expS_gt (x : ℝ) : x < expS x := by
  have hlog : ∀ y, 0 < y → logS y < y := fun y hy => by
    rcases le_or_gt y 1 with h | h
    · rcases h.lt_or_eq with h | rfl
      · have := logS_strictMono hy h; rw [logS_one] at this; linarith
      · rw [logS_one]; exact one_pos
    · obtain ⟨ξ, hξ, hm⟩ := Chapter11.mvt_of_deriv_Icc h (fun t ht => hasDeriv_logS (by linarith [ht.1]))
      rw [logS_one] at hm
      have : 1 / ξ < 1 := by rw [div_lt_one (by linarith [hξ.1])]; exact hξ.1
      nlinarith [hξ.1]
  have := hlog (expS x) (expS_pos x)
  rwa [logS_expS] at this

/-- `eᵘ > (u/k)ᵏ` for `u > 0`. -/
theorem expS_gt_pow {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 0 < k) : (u / k) ^ k < expS u := by
  have := expS_gt (u / k)
  rw [show u = k * (u / k) by field_simp, expS_nat_mul]
  have hk' : (0:ℝ) < u / k := by positivity
  simp only [show (k:ℝ) * (u / k) / k = u / k by field_simp]
  exact pow_lt_pow_left₀ this hk'.le hk.ne'

/-- **Theorem 6.** `eˣ/xⁿ → ∞` as `x → ∞`. -/
theorem theorem6 (n : ℕ) : ApproachesInfinityAtTop (fun x => expS x / x ^ n) := by
  intro N
  -- `eˣ > (x/(n+1))^{n+1}`, so `eˣ/xⁿ > x/(n+1)^{n+1}`
  refine ⟨max 1 (N * (n + 1 : ℝ) ^ (n + 1)), fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxN : N * (n + 1 : ℝ) ^ (n + 1) < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hb := expS_gt_pow hxpos (k := n + 1) (by omega)
  have hn1 : (0:ℝ) < (n + 1 : ℕ) := by positivity
  have hxn : 0 < x ^ n := by positivity
  show N < expS x / x ^ n
  rw [lt_div_iff₀ hxn]
  have hpow : (0:ℝ) < ((n:ℝ) + 1) ^ (n + 1) := by positivity
  have hb' : x ^ (n + 1) / ((n:ℝ) + 1) ^ (n + 1) < expS x := by
    rw [← div_pow]; push_cast at hb; exact hb
  have : N * x ^ n < x ^ (n + 1) / ((n:ℝ) + 1) ^ (n + 1) := by
    rw [lt_div_iff₀ hpow, pow_succ]
    have := mul_lt_mul_of_pos_left hxN hxn
    calc N * x ^ n * (((n:ℝ) + 1) ^ n * ((n:ℝ) + 1)) = x ^ n * (N * ((n:ℝ) + 1) ^ (n + 1)) := by ring
      _ < x ^ n * x := this
  linarith

/-! ## The function `e^{-1/x²}` -/

open Classical in
noncomputable def flat (x : ℝ) : ℝ := if x = 0 then 0 else expS (-1 / x ^ 2)

/-- `e^{-1/h²} < k^k h^{2k}` for `h ≠ 0`. -/
theorem flat_small {h : ℝ} (hh : h ≠ 0) {k : ℕ} (hk : 0 < k) :
    expS (-1 / h ^ 2) < (k : ℝ) ^ k * h ^ (2 * k) := by
  have hh2 : 0 < h ^ 2 := lt_of_le_of_ne (sq_nonneg h) (Ne.symm (pow_ne_zero 2 hh))
  have hu : 0 < 1 / h ^ 2 := one_div_pos.mpr hh2
  have hb := expS_gt_pow hu hk
  rw [show -1 / h ^ 2 = -(1 / h ^ 2) by ring, expS_neg]
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_lt_iff₀ (expS_pos _)]
  calc 1 = (k : ℝ) ^ k * h ^ (2 * k) * ((1 / h ^ 2) / k) ^ k := by
        rw [div_pow, div_pow, one_pow, pow_mul]; field_simp
    _ < (k : ℝ) ^ k * h ^ (2 * k) * expS (1 / h ^ 2) := by
        have : 0 < (k : ℝ) ^ k * h ^ (2 * k) := by
          rw [pow_mul]; exact mul_pos (by positivity) (pow_pos hh2 k)
        gcongr

/-- `f(x) = e^{-1/x²}` (with `f(0) = 0`) is continuous at `0`. -/
theorem flat_continuous : ContinuousAtPoint flat 0 := by
  intro ε hε
  refine ⟨min 1 (Real.sqrt (ε / 2)), by positivity, fun x hx => ?_⟩
  rw [sub_zero] at hx
  simp only [flat, if_pos rfl, sub_zero]
  split_ifs with h0
  · simpa using hε
  · have := flat_small h0 (k := 1) one_pos
    have hx2 : x ^ 2 < ε / 2 := by
      have h1 := lt_of_lt_of_le hx (min_le_right _ _)
      have := Real.sqrt_nonneg (ε / 2)
      rw [← sq_abs]
      calc |x| ^ 2 < Real.sqrt (ε / 2) ^ 2 := by gcongr
        _ = ε / 2 := Real.sq_sqrt (by linarith)
    rw [sub_zero, abs_of_pos (expS_pos _)]
    simp at this
    linarith

/-- `f'(0) = 0`. -/
theorem flat_deriv_zero : HasDerivAtPoint flat 0 0 := by
  intro ε hε
  refine ⟨min 1 (ε / 4), by positivity, fun h hh0 hh => ?_⟩
  rw [sub_zero] at hh0 hh
  have hne : h ≠ 0 := abs_pos.mp hh0
  have hs := flat_small hne (k := 2) (by norm_num)
  have e : flat (0 + h) = expS (-1 / h ^ 2) := by simp [flat, hne]
  have e0 : flat 0 = 0 := by simp [flat]
  show |(flat (0 + h) - flat 0) / h - 0| < ε
  rw [e, e0, sub_zero, sub_zero, abs_div, abs_of_pos (expS_pos _), div_lt_iff₀ hh0]
  have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h| < ε / 4 := lt_of_lt_of_le hh (min_le_right _ _)
  have : h ^ 4 = |h| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  have hh3 : |h| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg h) h1.le
  have hh3' : |h| ^ 3 ≤ |h| := by nlinarith [abs_nonneg h, sq_nonneg (|h|)]
  calc expS (-1 / h ^ 2) < (2:ℝ) ^ 2 * h ^ (2 * 2) := by exact_mod_cast hs
    _ = 4 * |h| ^ 3 * |h| := by rw [show 2 * 2 = 4 by rfl, this]; ring
    _ ≤ 4 * |h| * |h| := by gcongr
    _ < ε * |h| := by nlinarith

/-- `f'(x) = e^{-1/x²}·2/x³` for `x ≠ 0`. -/
theorem flat_deriv_ne {x : ℝ} (hx : x ≠ 0) : HasDerivAtPoint flat x (expS (-1 / x ^ 2) * (2 / x ^ 3)) := by
  have hinner : HasDerivAtPoint (fun x => -1 / x ^ 2) x (2 / x ^ 3) := by
    have := Chapter10.theorem7 (Chapter10.theorem6 x 2) (pow_ne_zero 2 hx)
    have := Chapter10.theorem5 (-1) this
    convert this using 1
    · funext y; ring
    · push_cast; field_simp
  have h := Chapter10.theorem9 hinner (theorem2 (-1 / x ^ 2))
  refine problem21_b (f := expS ∘ fun x => -1 / x ^ 2) (δ := |x|) (abs_pos.mpr hx)
    (fun y hy => ?_) h
  have : y ≠ 0 := by
    intro h0; rw [h0, zero_sub, abs_neg] at hy; exact lt_irrefl _ hy
  simp [flat, this, Function.comp]

/-- `f''(0) = 0`. -/
theorem flat_second_deriv_zero :
    HasDerivAtPoint (fun x => if x = 0 then 0 else expS (-1 / x ^ 2) * (2 / x ^ 3)) 0 0 := by
  intro ε hε
  refine ⟨min 1 (ε / 54), by positivity, fun h hh0 hh => ?_⟩
  rw [sub_zero] at hh0 hh
  have hne : h ≠ 0 := abs_pos.mp hh0
  have hs := flat_small hne (k := 3) (by norm_num)
  show |((if 0 + h = 0 then 0 else expS (-1 / (0 + h) ^ 2) * (2 / (0 + h) ^ 3)) -
    (if (0:ℝ) = 0 then 0 else expS (-1 / 0 ^ 2) * (2 / 0 ^ 3))) / h - 0| < ε
  rw [zero_add, if_neg hne, if_pos rfl, sub_zero, sub_zero]
  have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h| < ε / 54 := lt_of_lt_of_le hh (min_le_right _ _)
  have habs : |expS (-1 / h ^ 2) * (2 / h ^ 3) / h| = 2 * expS (-1 / h ^ 2) / |h| ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (expS_pos _), abs_div, abs_pow]; norm_num; ring
  rw [habs, div_lt_iff₀ (by positivity)]
  have : h ^ 6 = |h| ^ 6 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  have hs' : expS (-1 / h ^ 2) < 27 * |h| ^ 6 := by
    have h6 : h ^ 6 = |h| ^ 6 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
    norm_num at hs; rw [← h6]; exact hs
  have hh2 : |h| ^ 2 ≤ |h| := by nlinarith [abs_nonneg h]
  calc 2 * expS (-1 / h ^ 2) < 2 * (27 * |h| ^ 6) := by linarith
    _ = 54 * |h| ^ 2 * |h| ^ 4 := by ring
    _ ≤ 54 * |h| * |h| ^ 4 := by gcongr
    _ < ε * |h| ^ 4 := by
        have : 0 < |h| ^ 4 := by positivity
        nlinarith

/-! ## Spivak's `log` and `exp` are Mathlib's -/

theorem logS_eq {x : ℝ} (hx : 0 < x) : logS x = Real.log x := by
  have := eq_of_deriv_pos (f := logS) (g := Real.log) (f' := fun t => 1 / t)
    (fun t ht => hasDeriv_logS ht)
    (fun t ht => by simpa using Bridge.of_hasDerivAt (Real.hasDerivAt_log ht.ne')) hx
  rw [logS_one, Real.log_one] at this
  linarith

theorem expS_eq : expS = Real.exp := by
  funext x
  apply logS_injective (expS_pos x) (Real.exp_pos x)
  rw [logS_expS, logS_eq (Real.exp_pos x), Real.log_exp]

theorem eS_eq : eS = Real.exp 1 := by rw [eS, expS_eq]

theorem rpowS_eq {a : ℝ} (ha : 0 < a) (x : ℝ) : rpowS a x = a ^ x := by
  rw [rpowS, expS_eq, logS_eq ha, Real.rpow_def_of_pos ha, mul_comm]

end Chapter18
end Spivak
