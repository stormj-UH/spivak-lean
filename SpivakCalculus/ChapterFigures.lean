/-
# Spivak, *Calculus*: the problems that refer to figures

* **Problem 13-7(vii)** (Figure 15): the "sawtooth of tents" `f` on `[0, 2]` — `f = 0` at `2`
  and at every `1/2ⁿ`, `f(0) = 0`, and on each `[1/2ⁿ⁺¹, 1/2ⁿ]` (and on `[1, 2]`) a tent rising
  linearly to height `1` at the midpoint.  It is integrable on `[0, 2]` and `∫₀² f = 1`
  (`Chapter13.problem7_vii`).
* **Problem 14-2(vii)** (Figure 6): the same tents on `[0, 1]`, `f = 0` outside `(0, 1)`.
  For `F(x) = ∫₀ˣ f`, `F'(x) = f(x)` exactly for `x ≠ 0`; at `0`, `F` is not differentiable
  (`F = 0` on the left but `F(1/2ⁿ) = 1/2ⁿ⁺¹`) (`Chapter14.problem2_vii`).

The functions are defined explicitly: with `φ(v) = 1 - |2·2ᵛ - 3|` (the tent on `[1, 2]` in
the variable `2ᵛ`), the log-periodic sawtooth is `saw x = φ(fract(log₂ x))`, and
`fig15 x = saw (min x 2)`, `fig6 x = saw (min x 1)` for `x > 0` (and `0` for `x ≤ 0`).
Lemmas `fig15_tent`, `fig15_pow`, `fig15_mid`, `fig15_continuousAt`, … check that these are the
pictured functions.
-/
import SpivakCalculus.Chapter18Problems
import SpivakCalculus.Chapter13ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set Chapter05 Chapter06 Chapter09 Chapter14 Real

/-! ## The log-periodic sawtooth -/

/-- The tent on `[1, 2]`, in the variable `y = 2ᵛ`: `φ(v) = 1 - |2y - 3|`. -/
noncomputable def tentLog (v : ℝ) : ℝ := 1 - |2 * (2 : ℝ) ^ v - 3|

/-- `saw x = φ(fract(log₂ x))`: the tent of height `1` on each `[2ᵏ, 2ᵏ⁺¹]`, `k ∈ ℤ`. -/
noncomputable def saw (x : ℝ) : ℝ := tentLog (Int.fract (logb 2 x))

theorem tentLog_continuous : Continuous tentLog :=
  continuous_const.sub ((continuous_const.mul (continuous_const.rpow continuous_id
    fun _ => Or.inl two_ne_zero)).sub continuous_const).abs

theorem tentLog_zero : tentLog 0 = 0 := by norm_num [tentLog]
theorem tentLog_one : tentLog 1 = 0 := by norm_num [tentLog]

theorem tentLog_bounds {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : 0 ≤ tentLog v ∧ tentLog v ≤ 1 := by
  have a := Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) h0
  have b := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h1
  rw [Real.rpow_one] at b
  unfold tentLog
  constructor
  · have : |2 * (2 : ℝ) ^ v - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · linarith [abs_nonneg (2 * (2 : ℝ) ^ v - 3)]

/-- `u ↦ φ(fract u)` is continuous, since `φ(0) = φ(1)`. -/
theorem tentLog_fract_continuous : Continuous fun u => tentLog (Int.fract u) := by
  have := ContinuousOn.comp_fract (s := fun u : ℝ => u) (f := fun (_ : ℝ) v => tentLog v)
    ((tentLog_continuous.comp continuous_snd).continuousOn) continuous_id
    (fun _ => by rw [tentLog_zero, tentLog_one])
  exact this

theorem saw_bounds (x : ℝ) : 0 ≤ saw x ∧ saw x ≤ 1 :=
  tentLog_bounds (Int.fract_nonneg _) (Int.fract_lt_one _).le

/-- `saw` is continuous at every `x ≠ 0`. -/
theorem saw_continuousAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt saw x :=
  tentLog_fract_continuous.continuousAt.comp
    (Real.continuousOn_logb.continuousAt (isOpen_compl_singleton.mem_nhds hx))

theorem saw_continuousOn : ContinuousOn saw (Ioi 0) := fun x hx =>
  (saw_continuousAt (ne_of_gt hx)).continuousWithinAt

/-- Self-similarity: `saw (2x) = saw x`. -/
theorem saw_two_mul {x : ℝ} (hx : x ≠ 0) : saw (2 * x) = saw x := by
  unfold saw
  rw [Real.logb_mul two_ne_zero hx, Real.logb_self_eq_one one_lt_two, add_comm, Int.fract_add_one]

/-- On `[2ᵏ, 2ᵏ⁺¹]`, `saw` is the tent `1 - |2x/2ᵏ - 3|` (zero at the ends, `1` at the
midpoint `3·2ᵏ/2`). -/
theorem saw_tent (k : ℤ) {x : ℝ} (h1 : (2 : ℝ) ^ k ≤ x) (h2 : x ≤ 2 ^ (k + 1)) :
    saw x = 1 - |2 * x / 2 ^ k - 3| := by
  have hk : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hx : 0 < x := hk.trans_le h1
  rcases h2.lt_or_eq with h2 | h2
  · have hf : Int.fract (logb 2 x) = logb 2 x - k := by
      rw [Int.fract_eq_iff]
      refine ⟨?_, ?_, k, by ring⟩
      · have : (k : ℝ) ≤ logb 2 x := (Real.le_logb_iff_rpow_le one_lt_two hx).mpr
          (by rw [Real.rpow_intCast]; exact h1)
        linarith
      · have : logb 2 x < ((k + 1 : ℤ) : ℝ) := (Real.logb_lt_iff_lt_rpow one_lt_two hx).mpr
          (by rw [Real.rpow_intCast]; exact h2)
        push_cast at this; linarith
    unfold saw tentLog
    rw [hf, Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hx, Real.rpow_intCast]
    ring_nf
  · have hl : logb 2 x = ((k + 1 : ℤ) : ℝ) := by
      rw [h2, ← Real.rpow_intCast, Real.logb_rpow two_pos (by norm_num)]
    unfold saw
    rw [hl, Int.fract_intCast, tentLog_zero, h2, zpow_add₀ two_ne_zero, zpow_one]
    field_simp
    norm_num

theorem saw_two : saw 2 = 0 := by
  unfold saw; rw [Real.logb_self_eq_one one_lt_two, Int.fract_one, tentLog_zero]

theorem saw_one : saw 1 = 0 := by
  unfold saw; rw [Real.logb_one, Int.fract_zero, tentLog_zero]

theorem saw_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable saw MeasureTheory.volume a b :=
  (saw_continuousOn.mono fun x hx => lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) hx.1).intervalIntegrable

/-- The tent on `[1, 2]` has area `1/2`. -/
theorem saw_integral_one_two : ∫ x in (1 : ℝ)..2, saw x = 1 / 2 := by
  have e : ∀ x ∈ Icc (1 : ℝ) 2, saw x = 1 - |2 * x - 3| := fun x hx => by
    have := saw_tent 0 (x := x) (by simpa using hx.1) (by simpa using hx.2)
    simpa using this
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 2)
    (saw_intervalIntegrable one_pos (by norm_num)) (saw_intervalIntegrable (by norm_num) two_pos)]
  have h1 : ∫ x in (1 : ℝ)..3 / 2, saw x = ∫ x in (1 : ℝ)..3 / 2, (2 * x - 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [e x ⟨hx.1, by linarith [hx.2]⟩, abs_of_nonpos (by linarith [hx.2])]; ring
  have h2 : ∫ x in (3 / 2 : ℝ)..2, saw x = ∫ x in (3 / 2 : ℝ)..2, (4 - 2 * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [e x ⟨by linarith [hx.1], hx.2⟩, abs_of_nonneg (by linarith [hx.1])]; ring
  rw [h1, h2]
  have d1 : ∀ x ∈ uIcc (1 : ℝ) (3 / 2), HasDerivAt (fun x => x * x - 2 * x) (2 * x - 2) x :=
    fun x _ => (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).sub
      ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
  have d2 : ∀ x ∈ uIcc (3 / 2 : ℝ) 2, HasDerivAt (fun x => 4 * x - x * x) (4 - 2 * x) x :=
    fun x _ => (((hasDerivAt_id' x).const_mul 4).sub
      ((hasDerivAt_id' x).mul (hasDerivAt_id' x))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1
      ((by fun_prop : Continuous fun x : ℝ => 2 * x - 2).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt d2
      ((by fun_prop : Continuous fun x : ℝ => 4 - 2 * x).intervalIntegrable _ _)]
  norm_num

/-- `∫_{1/2ᴺ}^2 saw = 1/2 + 1/4 + ⋯ + 1/2ᴺ⁺¹ = 1 - 1/2ᴺ⁺¹`, by self-similarity. -/
theorem saw_integral_pow (N : ℕ) : ∫ x in (1 / 2 ^ N : ℝ)..2, saw x = 1 - 1 / 2 ^ (N + 1) := by
  induction N with
  | zero => simp only [pow_zero, div_one, zero_add, pow_one]; rw [saw_integral_one_two]; norm_num
  | succ N ih =>
    have hp : (0 : ℝ) < 1 / 2 ^ (N + 1) := by positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
      (saw_intervalIntegrable hp one_pos) (saw_intervalIntegrable one_pos two_pos),
      saw_integral_one_two]
    have h : ∫ x in (1 / 2 ^ (N + 1) : ℝ)..1, saw x = ∫ x in (1 / 2 ^ (N + 1) : ℝ)..1, saw (2 * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two)] at hx
      exact (saw_two_mul (ne_of_gt (hp.trans_le hx.1))).symm
    rw [h, intervalIntegral.integral_comp_mul_left saw two_ne_zero,
      show (2 : ℝ) * (1 / 2 ^ (N + 1)) = 1 / 2 ^ N by rw [pow_succ]; field_simp,
      mul_one, ih, smul_eq_mul]
    rw [pow_succ _ (N + 1)]
    field_simp
    ring

/-! ## Figure 15 -/

/-- **Figure 15**: `f = 0` for `x ≤ 0` and `x ≥ 2`, and on `(0, 2]` the tents of height `1` on
`[1, 2]`, `[1/2, 1]`, `[1/4, 1/2]`, …. -/
noncomputable def fig15 (x : ℝ) : ℝ := if 0 < x then saw (min x 2) else 0

theorem fig15_eq_saw {x : ℝ} (h0 : 0 < x) (h2 : x ≤ 2) : fig15 x = saw x := by
  simp [fig15, h0, min_eq_left h2]

theorem fig15_nonpos {x : ℝ} (h : x ≤ 0) : fig15 x = 0 := by simp [fig15, not_lt.mpr h]

theorem fig15_zero : fig15 0 = 0 := fig15_nonpos le_rfl

theorem fig15_of_two_le {x : ℝ} (h : 2 ≤ x) : fig15 x = 0 := by
  simp [fig15, show 0 < x by linarith, min_eq_right h, saw_two]

theorem fig15_bounds (x : ℝ) : 0 ≤ fig15 x ∧ fig15 x ≤ 1 := by
  unfold fig15; split_ifs
  · exact saw_bounds _
  · norm_num

/-- On `[1, 2]`, `f(x) = 1 - |2x - 3|`. -/
theorem fig15_tent_top {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : fig15 x = 1 - |2 * x - 3| := by
  rw [fig15_eq_saw (by linarith) h2, saw_tent 0 (by simpa using h1) (by simpa using h2)]
  simp

theorem two_zpow_neg (n : ℕ) : (2 : ℝ) ^ (-((n : ℤ) + 1)) = 1 / 2 ^ (n + 1) := by
  rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, one_div]

/-- On `[1/2ⁿ⁺¹, 1/2ⁿ]`, `f(x) = 1 - |2ⁿ⁺²x - 3|`: a tent of height `1`. -/
theorem fig15_tent (n : ℕ) {x : ℝ} (h1 : 1 / 2 ^ (n + 1) ≤ x) (h2 : x ≤ 1 / 2 ^ n) :
    fig15 x = 1 - |2 ^ (n + 2) * x - 3| := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  have hn1 : (1 : ℝ) / 2 ^ n ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := n)]
  rw [fig15_eq_saw hx (h2.trans hn1)]
  have e2 : (2 : ℝ) ^ (-((n : ℤ) + 1) + 1) = 1 / 2 ^ n := by
    rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast, one_div]
  rw [saw_tent (-((n : ℤ) + 1)) (by rw [two_zpow_neg]; exact h1) (by rw [e2]; exact h2),
    two_zpow_neg]
  congr 2
  field_simp
  ring

/-- `f(1/2ⁿ) = 0` (and `f(2) = 0`). -/
theorem fig15_pow (n : ℕ) : fig15 (1 / 2 ^ n) = 0 := by
  rw [fig15_tent n (by rw [pow_succ]; gcongr; norm_num) le_rfl]
  rw [show (2 : ℝ) ^ (n + 2) * (1 / 2 ^ n) = 4 by rw [pow_add]; field_simp; norm_num]
  norm_num

theorem fig15_two : fig15 2 = 0 := fig15_of_two_le le_rfl

/-- `f = 1` at the midpoints `3/2`, `3/4`, `3/8`, … (`3/2ⁿ⁺¹`). -/
theorem fig15_mid (n : ℕ) : fig15 (3 / 2 ^ (n + 1)) = 1 := by
  rcases n with _ | n
  · rw [fig15_tent_top (by norm_num) (by norm_num)]; norm_num
  · have hp : (0 : ℝ) < 2 ^ (n + 2) := by positivity
    have hq : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    rw [fig15_tent n (by rw [div_le_div_iff₀ hq hp, pow_succ _ (n + 1)]; nlinarith)
      (by rw [div_le_div_iff₀ hp (by positivity), show n + 2 = n + 1 + 1 by ring, pow_succ,
        pow_succ]; nlinarith [show (0 : ℝ) < 2 ^ n by positivity]),
      show (2 : ℝ) ^ (n + 2) * (3 / 2 ^ (n + 1 + 1)) = 3 by field_simp]
    norm_num

/-- `f` is continuous at every `x ≠ 0`. -/
theorem fig15_continuousAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt fig15 x := by
  rcases hx.lt_or_gt with h | h
  · have : (fun _ => (0 : ℝ)) =ᶠ[nhds x] fig15 :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => (fig15_nonpos (le_of_lt hy)).symm
    exact continuousAt_const.congr this
  · have : (fun y => saw (min y 2)) =ᶠ[nhds x] fig15 :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => by simp [fig15, show 0 < y from hy]
    refine ContinuousAt.congr ?_ this
    have hm : ContinuousAt (fun y : ℝ => min y 2) x := (continuous_id.min continuous_const).continuousAt
    exact ContinuousAt.comp (f := fun y : ℝ => min y 2) (g := saw)
      (saw_continuousAt (ne_of_gt (lt_min h two_pos))) hm

/-- … but not at `0`, where the tents accumulate. -/
theorem fig15_not_continuousAt_zero : ¬ ContinuousAtPoint fig15 0 := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  have hx : |3 / 2 ^ (N + 2) - 0| < δ := by
    rw [sub_zero, abs_of_pos (by positivity)]
    refine lt_of_le_of_lt ?_ hN
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
    nlinarith [show (0 : ℝ) < 2 ^ N by positivity]
  have := hd _ hx
  rw [fig15_mid, fig15_zero] at this
  norm_num at this

/-! ## Problem 13-7(vii) -/

theorem saw_integrable {δ b : ℝ} (hδ : 0 < δ) (hb : δ < b) :
    Integrable saw δ b ∧ integral saw δ b = ∫ x in δ..b, saw x := by
  have hc : Continuous fun x => saw (max x δ) :=
    saw_continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun x => lt_of_lt_of_le hδ (le_max_right _ _)
  refine ⟨integrable_congr_Icc hb.le (fun x hx => by simp [max_eq_left hx.1])
    (integrable_of_continuous hc hb), ?_⟩
  exact Chapter18.integral_eq_intervalIntegral
    (saw_continuousOn.mono fun x hx => lt_of_lt_of_le (lt_inf_iff.mpr ⟨hδ, hδ.trans hb⟩) hx.1)

theorem fig15_integrable_tail {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2) :
    Integrable fig15 δ 2 ∧ integral fig15 δ 2 = ∫ x in δ..2, saw x := by
  have e : ∀ x ∈ Icc δ 2, saw x = fig15 x := fun x hx =>
    (fig15_eq_saw (hδ.trans_le hx.1) hx.2).symm
  obtain ⟨h1, h2⟩ := saw_integrable hδ hδ2
  exact ⟨integrable_congr_Icc hδ2.le e h1, by rw [← (integral_congr_Icc hδ2.le e).2, h2]⟩

theorem eq_of_abs_le_pow {x y : ℝ} (h : ∀ N : ℕ, |x - y| ≤ 1 / 2 ^ N) : x = y := by
  by_contra hne
  have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [div_pow, one_pow] at hN
  linarith [h N]

/-- **Problem 13-7(vii)** (Figure 15). The sawtooth of tents `f` is integrable on `[0, 2]`
(though discontinuous at `0`), and `∫₀² f = 1/2 + 1/4 + 1/8 + ⋯ = 1`. -/
theorem problem7_vii : Integrable fig15 0 2 ∧ integral fig15 0 2 = 1 := by
  have hM : ∀ x ∈ Icc (0 : ℝ) 2, |fig15 x| ≤ 1 := fun x _ => by
    rw [abs_of_nonneg (fig15_bounds x).1]; exact (fig15_bounds x).2
  have hlt : ∀ N : ℕ, (1 : ℝ) / 2 ^ N < 2 := fun N => by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := N)]
  have hint : Integrable fig15 0 2 := by
    refine integrable_of_shrink two_pos hM fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [div_pow, one_pow] at hN
    exact ⟨1 / 2 ^ N, 2, by positivity, hlt N, le_rfl, by linarith,
      (fig15_integrable_tail (by positivity) (hlt N)).1⟩
  refine ⟨hint, eq_of_abs_le_pow fun N => ?_⟩
  have hδ : (0 : ℝ) < 1 / 2 ^ N := by positivity
  have hsplit := integral_add_general hint (a := 0) (b := 2) (c := 1 / 2 ^ N)
    ⟨le_rfl, zero_le_two⟩ ⟨zero_le_two, le_rfl⟩ ⟨hδ.le, (hlt N).le⟩
  rw [(fig15_integrable_tail hδ (hlt N)).2, saw_integral_pow] at hsplit
  have hb := theorem7 hδ (integrable_sub hint le_rfl hδ (hlt N).le)
    (m := 0) (M := 1) (fun x _ => (fig15_bounds x).1) (fun x _ => (fig15_bounds x).2)
  rw [← hsplit, abs_le, pow_succ]
  have : (0 : ℝ) < 2 ^ N := by positivity
  constructor
  · have : (1 : ℝ) / (2 ^ N * 2) ≤ 1 / 2 ^ N := by
      rw [div_le_div_iff₀ (by positivity) this]; linarith
    nlinarith
  · have : (0 : ℝ) ≤ 1 / (2 ^ N * 2) := by positivity
    nlinarith

end Chapter13

namespace Chapter14

open Set Chapter05 Chapter06 Chapter09 Chapter13 Real

/-! ## Figure 6 and Problem 14-2(vii) -/

/-- **Figure 6**: the tents of height `1` on `[1/2, 1]`, `[1/4, 1/2]`, …, and `f = 0` for
`x ≤ 0` and `x ≥ 1`. -/
noncomputable def fig6 (x : ℝ) : ℝ := if 0 < x then saw (min x 1) else 0

/-- On `(-∞, 1]`, Figure 6 agrees with Figure 15. -/
theorem fig6_eq_fig15 {x : ℝ} (h : x ≤ 1) : fig6 x = fig15 x := by
  unfold fig6 fig15
  split_ifs with h0
  · rw [min_eq_left h, min_eq_left (by linarith)]
  · rfl

theorem fig6_nonpos {x : ℝ} (h : x ≤ 0) : fig6 x = 0 := by simp [fig6, not_lt.mpr h]

theorem fig6_of_one_le {x : ℝ} (h : 1 ≤ x) : fig6 x = 0 := by
  simp [fig6, show 0 < x by linarith, min_eq_right h, saw_one]

theorem fig6_zero : fig6 0 = 0 := fig6_nonpos le_rfl

/-- On `[1/2ⁿ⁺¹, 1/2ⁿ]`, `f(x) = 1 - |2ⁿ⁺²x - 3|`. -/
theorem fig6_tent (n : ℕ) {x : ℝ} (h1 : 1 / 2 ^ (n + 1) ≤ x) (h2 : x ≤ 1 / 2 ^ n) :
    fig6 x = 1 - |2 ^ (n + 2) * x - 3| := by
  rw [fig6_eq_fig15 (h2.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two)),
    fig15_tent n h1 h2]

/-- `f(1/2ⁿ) = 0`. -/
theorem fig6_pow (n : ℕ) : fig6 (1 / 2 ^ n) = 0 := by
  rw [fig6_eq_fig15 (by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two), fig15_pow]

/-- `f = 1` at the midpoints `3/4, 3/8, …` (`3/2ⁿ⁺²`). -/
theorem fig6_mid (n : ℕ) : fig6 (3 / 2 ^ (n + 2)) = 1 := by
  have hle : (3 : ℝ) / 2 ^ (n + 2) ≤ 1 := by
    rw [div_le_one (by positivity), pow_add]
    nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := n)]
  rw [fig6_eq_fig15 hle, fig15_mid]

theorem fig6_bounds (x : ℝ) : 0 ≤ fig6 x ∧ fig6 x ≤ 1 := by
  unfold fig6; split_ifs
  · exact saw_bounds _
  · norm_num

/-- `f` is continuous at every `x ≠ 0` (including `x = 1`). -/
theorem fig6_continuousAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt fig6 x := by
  rcases hx.lt_or_gt with h | h
  · have : (fun _ => (0 : ℝ)) =ᶠ[nhds x] fig6 :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy => (fig6_nonpos (le_of_lt hy)).symm
    exact continuousAt_const.congr this
  · have : (fun y => saw (min y 1)) =ᶠ[nhds x] fig6 :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy => by simp [fig6, show 0 < y from hy]
    refine ContinuousAt.congr ?_ this
    have hm : ContinuousAt (fun y : ℝ => min y 1) x := (continuous_id.min continuous_const).continuousAt
    exact ContinuousAt.comp (f := fun y : ℝ => min y 1) (g := saw)
      (saw_continuousAt (ne_of_gt (lt_min h one_pos))) hm

theorem fig6_integrable_sym {R : ℝ} (hR : 1 < R) : Integrable fig6 (-R) R := by
  have hR0 : (0 : ℝ) < R := by linarith
  have I1 : Integrable fig6 (-R) 0 :=
    integrable_congr_Icc (by linarith) (fun x hx => (fig6_nonpos hx.2).symm)
      (integral_const (show -R < 0 by linarith) 0).1
  have I2 : Integrable fig6 0 1 :=
    integrable_congr_Icc zero_le_one (fun x hx => (fig6_eq_fig15 hx.2).symm)
      (integrable_sub problem7_vii.1 le_rfl zero_lt_one one_le_two)
  have I3 : Integrable fig6 1 R :=
    integrable_congr_Icc hR.le (fun x hx => (fig6_of_one_le hx.1).symm) (integral_const hR 0).1
  exact theorem4_combine (by linarith) hR0 I1 (theorem4_combine zero_lt_one hR I2 I3)

/-- `f` is integrable on every interval. -/
theorem fig6_add (a b c : ℝ) : integral fig6 a c + integral fig6 c b = integral fig6 a b := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hR : 1 < |a| + |b| + |c| + 2 := by linarith
  have mem : ∀ y, |y| ≤ |a| + |b| + |c| → y ∈ Icc (-(|a| + |b| + |c| + 2)) (|a| + |b| + |c| + 2) :=
    fun y hy => by
      have := abs_le.mp (show |y| ≤ |a| + |b| + |c| + 2 by linarith); exact ⟨this.1, this.2⟩
  have ma := mem a (by linarith)
  have mb := mem b (by linarith)
  have mc := mem c (by linarith)
  exact integral_add_general (fig6_integrable_sym hR) ma mb mc

/-- `F(x) = ∫₀ˣ f` vanishes for `x ≤ 0`. -/
theorem fig6_F_nonpos {x : ℝ} (hx : x ≤ 0) : integral fig6 0 x = 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · rw [integral_swap, (integral_congr_Icc hx.le (fun y hy => fig6_nonpos hy.2)).2,
      (integral_const hx 0).2]
    ring
  · exact integral_self _ _

/-- `F(1/2ⁿ) = 1/2ⁿ⁺¹`. -/
theorem fig6_F_pow (n : ℕ) : integral fig6 0 (1 / 2 ^ n) = 1 / 2 ^ (n + 1) := by
  have hp : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have h1 : (1 : ℝ) / 2 ^ n ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  have h2 : (1 : ℝ) / 2 ^ n < 2 := by linarith
  rw [(integral_congr_Icc hp.le (fun x hx => fig6_eq_fig15 (hx.2.trans h1))).2]
  have hsplit := integral_add_general problem7_vii.1 (a := 0) (b := 2) (c := 1 / 2 ^ n)
    ⟨le_rfl, zero_le_two⟩ ⟨zero_le_two, le_rfl⟩ ⟨hp.le, h2.le⟩
  rw [(fig15_integrable_tail hp h2).2, saw_integral_pow, problem7_vii.2] at hsplit
  linarith

/-- `F` is not differentiable at `0`: its difference quotients are `0` on the left and
`1/2` at every `1/2ⁿ`. -/
theorem fig6_F_not_diff : ¬ DifferentiableAtPoint (fun x => integral fig6 0 x) 0 := by
  rintro ⟨d, hd⟩
  obtain ⟨δ, hδ, h⟩ := hd (1 / 4) (by norm_num)
  have hl : |(integral fig6 0 (0 + -(δ / 2)) - integral fig6 0 0) / -(δ / 2) - d| < 1 / 4 :=
    h (-(δ / 2)) (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
      (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [fig6_F_nonpos (by linarith), fig6_F_nonpos le_rfl] at hl
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [div_pow, one_pow] at hN
  have hp : (0 : ℝ) < 1 / 2 ^ N := by positivity
  have hr : |(integral fig6 0 (0 + 1 / 2 ^ N) - integral fig6 0 0) / (1 / 2 ^ N) - d| < 1 / 4 :=
    h (1 / 2 ^ N) (by rw [sub_zero, abs_of_pos hp]; exact hp)
      (by rw [sub_zero, abs_of_pos hp]; exact hN)
  rw [zero_add, fig6_F_pow, fig6_F_nonpos le_rfl,
    show (1 : ℝ) / 2 ^ (N + 1) - 0 = 1 / 2 * (1 / 2 ^ N) by rw [sub_zero, pow_succ]; field_simp,
    mul_div_assoc, div_self hp.ne', mul_one] at hr
  simp only [sub_self, zero_div, zero_sub, abs_neg] at hl
  have := abs_lt.mp hr
  have := abs_lt.mp hl
  linarith

/-- **Problem 14-2(vii)** (Figure 6). For `F(x) = ∫₀ˣ f`, `F'(x) = f(x)` holds exactly at the
points `x ≠ 0` (including the corner `x = 1`, where `f` is continuous); at `x = 0`, `F` is not
differentiable at all, so `F'(0) = f(0)` fails. -/
theorem problem2_vii :
    (∀ x, HasDerivAtPoint (fun x => integral fig6 0 x) x (fig6 x) ↔ x ≠ 0) ∧
      ¬ DifferentiableAtPoint (fun x => integral fig6 0 x) 0 := by
  refine ⟨fun x => ⟨fun h hx => fig6_F_not_diff ⟨_, hx ▸ h⟩, fun hx => ?_⟩, fig6_F_not_diff⟩
  set R := |x| + 2 with hRdef
  have hR : 1 < R := by rw [hRdef]; linarith [abs_nonneg x]
  have hxR : x ∈ Ioo (-R) R := by
    have := abs_lt.mp (show |x| < R by rw [hRdef]; linarith)
    exact ⟨this.1, this.2⟩
  have hd := Chapter10.sub_deriv
    (theorem1 (fig6_integrable_sym hR) hxR (Bridge.of_continuousAt (fig6_continuousAt hx)))
    (hasDeriv_const (integral fig6 (-R) 0) x)
  rw [sub_zero] at hd
  convert hd using 1
  funext y
  linarith [fig6_add (-R) y 0]

end Chapter14
end Spivak
