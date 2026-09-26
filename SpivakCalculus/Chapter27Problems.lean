/-
# Spivak, *Calculus*, Chapter 27: problems 1–9

* 1: convergence and absolute convergence of five complex series.
* 2: the ratio test — four power series of radius `1`, and `∑ 2ⁿz^{n!}`.
* 3: the root test — five radii of convergence.
* 4: the Cauchy–Hadamard formula (`problem4_a/b/c`, and the unbounded case).
* 5: behaviour on the circle of convergence of `∑ zⁿ/n²`, `∑ zⁿ/n`, `∑ zⁿ`.
* 6: `eᶻe^w = e^{z+w}` from the Cauchy product, and the addition formulas for `sin`, `cos`.
* 7: every number of absolute value `1` is `e^{iy}`; `|e^{x+iy}| = eˣ`.
* 8: `exp` omits only `0`; `sin` takes every complex value.
* 9: the first terms of eight Taylor series, obtained by manipulating power series.  An
  expansion `f(z) = c₁z^{k₁} + ⋯` is formalized as `f(z) − (c₁z^{k₁} + ⋯) = O(zᵐ)` near `0`
  (`taylor_of_bigO` turns such an expansion into a statement about `f⁽ᵏ⁾(0)/k!`, see
  `problem9_taylor`).
-/

import SpivakCalculus.Chapter27

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace Spivak
namespace Chapter27

open Filter Topology Set Chapter22 Chapter23 Asymptotics
open Chapter26 (CSeqLim Lim ContAt CHasDeriv CDifferentiableAt cHasDeriv_iff contAt_iff_continuousAt)

noncomputable section

/-! ## Tools -/

/-- The terms of a convergent complex series tend to `0`. -/
theorem cvanishing {a : ℕ → ℂ} (h : CSummable a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := h
  have ht := cSumsTo_iff_tendsto.mp hl
  have h2 := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  simp only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] at h2
  exact (tendsto_add_atTop_iff_nat 1).mp h2

/-- The terms of a convergent power series tend to `0`. -/
theorem ps_terms_tendsto {a : ℕ → ℂ} {z : ℂ} (h : PSConv a z) :
    Tendsto (fun n => a n * z ^ n) atTop (𝓝 0) := by
  have := cvanishing h
  have h2 := (tendsto_add_atTop_iff_nat 1).mpr this
  simpa using h2

/-- A series whose terms have eventually non-decreasing, nonzero absolute values diverges. -/
theorem not_tendsto_zero_of_mono {f : ℕ → ℂ} {N : ℕ} (h0 : f N ≠ 0)
    (hmono : ∀ n ≥ N, ‖f n‖ ≤ ‖f (n + 1)‖) : ¬ Tendsto f atTop (𝓝 0) := by
  intro ht
  have hge : ∀ n ≥ N, ‖f N‖ ≤ ‖f n‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hmono n hn)
  have hpos : 0 < ‖f N‖ := norm_pos_iff.mpr h0
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht) _ hpos
  have := hM (max M N) (le_max_left _ _)
  rw [dist_zero_right] at this
  linarith [hge (max M N) (le_max_right _ _)]

/-- **The ratio test for power series.** If `aₙ ≠ 0` for `n ≥ 1` and `|aₙ₊₁|/|aₙ| → L > 0`, then
the radius of convergence is `1/L`: the ratios of successive terms tend to `L|z|`. -/
theorem radius_of_ratio {a : ℕ → ℂ} {L : ℝ} (hL : 0 < L) (hne : ∀ n ≥ 1, a n ≠ 0)
    (hlim : Tendsto (fun n => ‖a (n + 1)‖ / ‖a n‖) atTop (𝓝 L)) :
    IsRadius a (ENNReal.ofReal (1 / L)) := by
  have hratio : ∀ z : ℂ, z ≠ 0 → Tendsto (fun n => ‖a (n + 1) * z ^ (n + 1)‖ / ‖a n * z ^ n‖)
      atTop (𝓝 (L * ‖z‖)) := by
    intro z hz
    refine (hlim.mul_const ‖z‖).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : ‖a n‖ ≠ 0 := norm_ne_zero_iff.mpr (hne n hn)
    have h2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ]
    field_simp
  constructor
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact psAbs_zero a
    have hz' : L * ‖z‖ < 1 := by
      have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hz
      rwa [lt_div_iff₀ hL, mul_comm] at this
    apply psAbs_of_summable
    refine summable_of_ratio_test_tendsto_lt_one hz' ?_ (hratio z hz0)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_ne_zero (hne n hn) (pow_ne_zero _ hz0)
  · intro z hz hc
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hz' : 1 < L * ‖z‖ := by
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hz
      rwa [div_lt_iff₀ hL, mul_comm] at this
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hratio z hz0).eventually (lt_mem_nhds hz'))
    refine not_tendsto_zero_of_mono (f := fun n => a n * z ^ n) (N := N + 1)
      (mul_ne_zero (hne _ (by omega)) (pow_ne_zero _ hz0)) (fun n hn => ?_) (ps_terms_tendsto hc)
    have h := hN n (by omega)
    have hpos : 0 < ‖a n * z ^ n‖ := norm_pos_iff.mpr (mul_ne_zero (hne n (by omega)) (pow_ne_zero _ hz0))
    rw [lt_div_iff₀ hpos, one_mul] at h
    exact h.le

/-- Summability of `∑_{n ≥ 1} zⁿ/n` on the unit circle away from `1` (Dirichlet's test: the
partial sums of `zⁿ` are bounded). -/
theorem summable_pow_div_of_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n, z ^ (i + 1) / ((i + 1 : ℕ) : ℂ)) atTop (𝓝 l) := by
  have hb : ∀ n, ‖∑ i ∈ Finset.range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    intro n
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have e : ∑ i ∈ Finset.range n, z ^ (i + 1) = z * ((z ^ n - 1) / (z - 1)) := by
      rw [← geom_sum_eq hz1, Finset.mul_sum]; congr 1; funext i; ring
    rw [e, norm_mul, hz, one_mul, norm_div]
    gcongr
    calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have hf : Antitone (fun i : ℕ => 1 / ((i : ℝ) + 1)) := fun i j hij => by
    apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hij 1
  have hf0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc := hf.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf0 hb
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, hl.congr fun n => Finset.sum_congr rfl fun i _ => ?_⟩
  rw [Complex.real_smul]; push_cast; ring

/-! ## Problem 1 -/

/-- **Problem 1 (i).** `∑ (1 + i)ⁿ/n!` converges absolutely (hence converges). -/
theorem problem1_i : CAbsSummable (fun n => (1 + Complex.I) ^ n / n.factorial) ∧
    CSummable (fun n => (1 + Complex.I) ^ n / n.factorial) := by
  have h : CAbsSummable (fun n => (1 + Complex.I) ^ n / n.factorial) := by
    rw [cAbsSummable_iff]
    have := (expC_hasSum (1 + Complex.I)).summable.norm
    refine ((summable_nat_add_iff 1).mpr this).congr fun n => ?_
    simp [expC, div_eq_inv_mul]
  exact ⟨h, abs_conv_conv h⟩

/-- **Problem 1 (ii)**, the reading `∑ (1 + 2i)/(2n)`: it diverges (its real part is `∑ 1/(2n)`),
so it does not converge absolutely either.  (**Audit:** the printed series is
`∑ (1 + 2i)/2ⁿ`, with `n` in the exponent — that is `problem1_ii'` below, completed in
`Chapter27Audit.problem1_ii_printed`.) -/
theorem problem1_ii : ¬ CSummable (fun n => (1 + 2 * Complex.I) / (2 * n)) ∧
    ¬ CAbsSummable (fun n => (1 + 2 * Complex.I) / (2 * n)) := by
  have hre : ¬ CSummable (fun n => (1 + 2 * Complex.I) / (2 * n)) := by
    intro h
    have h1 := ((theorem2 _).1.mp h).1
    have e : (fun n : ℕ => ((1 + 2 * Complex.I) / (2 * (n : ℂ))).re) = fun n : ℕ => (1 / 2) * (1 / (n : ℝ)) := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (2 * (n : ℂ)) = ((2 * n : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.div_ofReal_re]; simp; field_simp
    rw [e] at h1
    exact harmonic_not_summable (by simpa using h1.const_mul 2)
  exact ⟨hre, fun h => hre (abs_conv_conv h)⟩

/-- **Problem 1 (ii)**, as printed: `∑ (1 + 2i)/2ⁿ` converges absolutely. -/
theorem problem1_ii' : CAbsSummable (fun n => (1 + 2 * Complex.I) / 2 ^ n) := by
  rw [cAbsSummable_iff]
  have : Summable (fun n : ℕ => ‖1 + 2 * Complex.I‖ * (1 / 2 : ℝ) ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_two)).mul_left _
  refine this.congr fun n => ?_
  rw [norm_div, norm_pow, Complex.norm_ofNat, one_div, inv_pow, div_eq_mul_inv]

/-- **Problem 1 (iii).** `∑ iⁿ/n` converges, but not absolutely. -/
theorem problem1_iii : CSummable (fun n => Complex.I ^ n / n) ∧
    ¬ CAbsSummable (fun n => Complex.I ^ n / n) := by
  constructor
  · obtain ⟨l, hl⟩ := summable_pow_div_of_ne_one Complex.norm_I (by intro h; have := congrArg Complex.im h; simp at this)
    exact ⟨l, cSumsTo_iff_tendsto.mpr (by simpa using hl)⟩
  · intro h
    apply harmonic_not_summable
    refine (isSummable_congr fun n hn => ?_).mp h
    rw [norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]

/-- **Problem 1 (iv).** `∑ (1/2 + i/2)ⁿ` converges absolutely (`|1/2 + i/2| = 1/√2 < 1`). -/
theorem problem1_iv : CAbsSummable (fun n => (1 / 2 + Complex.I / 2) ^ n) ∧
    CSummable (fun n => (1 / 2 + Complex.I / 2) ^ n) := by
  have hn : ‖(1 / 2 + Complex.I / 2 : ℂ)‖ < 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.I_re, Complex.add_im,
      Complex.div_ofNat_im, Complex.one_im, Complex.I_im]
    rw [Real.sqrt_lt' one_pos]; norm_num
  have h : CAbsSummable (fun n => (1 / 2 + Complex.I / 2) ^ n) := by
    rw [cAbsSummable_iff]
    have := summable_geometric_of_lt_one (norm_nonneg _) hn
    refine ((summable_nat_add_iff 1).mpr this).congr fun n => ?_
    rw [norm_pow]
  exact ⟨h, abs_conv_conv h⟩

/-- The terms `log n/n + iⁿ log n/n` of Problem 1 (v). -/
def p1v (n : ℕ) : ℂ := (Real.log n / n : ℝ) + Complex.I ^ n * (Real.log n / n : ℝ)

theorem p1v_re (n : ℕ) : (p1v n).re = (1 + (Complex.I ^ n).re) * (Real.log n / n) := by
  simp only [p1v, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]; ring

theorem p1v_re_odd (m : ℕ) : (p1v (2 * m + 1)).re = Real.log (2 * m + 1 : ℕ) / (2 * m + 1 : ℕ) := by
  rw [p1v_re, I_pow_odd, show ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, one_mul]

theorem p1v_re_nonneg (n : ℕ) : 0 ≤ (p1v n).re := by
  rw [p1v_re]
  have h1 : -1 ≤ (Complex.I ^ n).re := by
    have := Complex.abs_re_le_norm (Complex.I ^ n)
    rw [norm_pow, Complex.norm_I, one_pow] at this
    linarith [neg_abs_le (Complex.I ^ n).re]
  have h2 : 0 ≤ Real.log n / n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  exact mul_nonneg (by linarith) h2

/-- **Problem 1 (v).** `∑_{n≥2} (log n/n + iⁿ log n/n)` diverges (its real part has terms
`≥ 0`, equal to `log n/n` for odd `n`), so it does not converge absolutely.  (The `n = 1` term is
`0`, so we may sum from `n = 1`.) -/
theorem problem1_v : ¬ CSummable p1v ∧ ¬ CAbsSummable p1v := by
  have hdiv : ¬ CSummable p1v := by
    intro h
    have h1 : IsSummable (fun n => (p1v n).re) := ((theorem2 p1v).1.mp h).1
    have habs : AbsSummable (fun n => (p1v n).re) := by
      unfold AbsSummable
      have e : (fun n => |(p1v n).re|) = fun n => (p1v n).re :=
        funext fun n => abs_of_nonneg (p1v_re_nonneg n)
      rw [e]; exact h1
    have hs : Summable (fun n => (p1v (n + 1)).re) := t8_summable_of_abs habs
    have hs0 : Summable (fun n => (p1v n).re) := (summable_nat_add_iff 1).mp hs
    have hs2 : Summable (fun m : ℕ => Real.log (2 * m + 1 : ℕ) / (2 * m + 1 : ℕ)) := by
      have h4 := hs0.comp_injective (i := fun m : ℕ => 2 * m + 1) (fun a b h => by simp at h; omega)
      exact h4.congr fun m => p1v_re_odd m
    have hharm : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
      have hs3 := (summable_nat_add_iff 1).mpr hs2
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hs3.mul_left 3)
      have hpos : (0 : ℝ) < ((2 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
      have hm : (1 : ℝ) ≤ Real.log ((2 * (m + 1) + 1 : ℕ) : ℝ) := by
        rw [Real.le_log_iff_exp_le hpos]
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) := by
          push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        linarith
      calc 1 / ((m : ℝ) + 1) ≤ 3 * (1 / ((2 * (m + 1) + 1 : ℕ) : ℝ)) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hpos]; push_cast; linarith
        _ ≤ 3 * (Real.log ((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ)) := by
            gcongr
    have h5 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := hharm.congr fun m => by push_cast; ring
    have h6 : Summable (fun n : ℕ => 1 / (n : ℝ)) := (summable_nat_add_iff 1).mp h5
    exact Real.not_summable_one_div_natCast h6
  exact ⟨hdiv, fun h => hdiv (abs_conv_conv h)⟩

/-! ## Problem 2 -/

/-- Coefficients of `∑_{n≥1} zⁿ/n²`, `∑_{n≥1} zⁿ/n` (with `a₀ = 0`: in Lean `1/0 = 0`). -/
def invSqCoeff (n : ℕ) : ℂ := 1 / (n : ℂ) ^ 2
def invCoeff (n : ℕ) : ℂ := 1 / (n : ℂ)
/-- Coefficients of `∑_{n≥1} zⁿ`. -/
def oneCoeff (n : ℕ) : ℂ := if n = 0 then 0 else 1
/-- Coefficients of `∑_{n≥1} (n + 2⁻ⁿ) zⁿ`. -/
def p2Coeff (n : ℕ) : ℂ := if n = 0 then 0 else (n : ℂ) + (1 / 2) ^ n

theorem ratio_tendsto_one_of_squeeze {u : ℕ → ℝ}
    (hlo : ∀ᶠ n in atTop, 1 ≤ u n) (hhi : ∀ᶠ n in atTop, u n ≤ ((n : ℝ) + 2) / n) :
    Tendsto u atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / n) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h hlo hhi

/-- **Problem 2.** Each of the power series `∑ zⁿ/n²`, `∑ zⁿ/n`, `∑ zⁿ`, `∑ (n + 2⁻ⁿ) zⁿ` has
radius of convergence `1`: the ratios `|aₙ₊₁|/|aₙ|` of the coefficients tend to `1`, so the ratios
of successive terms tend to `|z|` (ratio test). -/
theorem problem2_i : Tendsto (fun n => ‖invSqCoeff (n + 1)‖ / ‖invSqCoeff n‖) atTop (𝓝 1) ∧
    IsRadius invSqCoeff 1 := by
  have hne : ∀ n ≥ 1, invSqCoeff n ≠ 0 := fun n hn => by
    simp [invSqCoeff]; omega
  have hlim : Tendsto (fun n => ‖invSqCoeff (n + 1)‖ / ‖invSqCoeff n‖) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [invSqCoeff, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    push_cast
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨hlim, ?_⟩
  simpa using radius_of_ratio one_pos hne hlim

theorem problem2_ii : Tendsto (fun n => ‖invCoeff (n + 1)‖ / ‖invCoeff n‖) atTop (𝓝 1) ∧
    IsRadius invCoeff 1 := by
  have hne : ∀ n ≥ 1, invCoeff n ≠ 0 := fun n hn => by
    simp [invCoeff]; omega
  have hlim : Tendsto (fun n => ‖invCoeff (n + 1)‖ / ‖invCoeff n‖) atTop (𝓝 1) := by
    refine (tendsto_natCast_div_add_atTop (1 : ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [invCoeff, norm_div, norm_one, Complex.norm_natCast]
    push_cast
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨hlim, ?_⟩
  simpa using radius_of_ratio one_pos hne hlim

theorem problem2_iii : Tendsto (fun n => ‖oneCoeff (n + 1)‖ / ‖oneCoeff n‖) atTop (𝓝 1) ∧
    IsRadius oneCoeff 1 := by
  have hne : ∀ n ≥ 1, oneCoeff n ≠ 0 := fun n hn => by simp [oneCoeff]; omega
  have hlim : Tendsto (fun n => ‖oneCoeff (n + 1)‖ / ‖oneCoeff n‖) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [oneCoeff, show n ≠ 0 by omega]
  refine ⟨hlim, ?_⟩
  simpa using radius_of_ratio one_pos hne hlim

theorem problem2_iv : Tendsto (fun n => ‖p2Coeff (n + 1)‖ / ‖p2Coeff n‖) atTop (𝓝 1) ∧
    IsRadius p2Coeff 1 := by
  have hval : ∀ n ≥ 1, ‖p2Coeff n‖ = (n : ℝ) + (1 / 2) ^ n := fun n hn => by
    rw [p2Coeff, if_neg (by omega)]
    rw [show (n : ℂ) + (1 / 2) ^ n = (((n : ℝ) + (1 / 2) ^ n : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hne : ∀ n ≥ 1, p2Coeff n ≠ 0 := fun n hn => by
    rw [← norm_ne_zero_iff, hval n hn]; positivity
  have hlim : Tendsto (fun n => ‖p2Coeff (n + 1)‖ / ‖p2Coeff n‖) atTop (𝓝 1) := by
    apply ratio_tendsto_one_of_squeeze
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hval n hn, hval (n + 1) (by omega), one_le_div (by positivity)]
      push_cast
      have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [pow_pos (show (0:ℝ) < 1 / 2 by norm_num) (n + 1)]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hval n hn, hval (n + 1) (by omega)]
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [pow_pos (show (0:ℝ) < 1 / 2 by norm_num) n]
  refine ⟨hlim, ?_⟩
  simpa using radius_of_ratio one_pos hne hlim

/-- **Problem 2 (v).** `∑ 2ⁿ z^{n!}` has "radius of convergence 1": it converges absolutely for
`|z| < 1` (the ratios `2|z|^{n·n!}` of successive terms tend to `0`) and diverges for `|z| > 1`
(the terms `2ⁿ|z|^{n!}` are unbounded). -/
theorem problem2_v :
    (∀ z : ℂ, ‖z‖ < 1 → CAbsSummable (fun n => 2 ^ n * z ^ n.factorial)) ∧
    (∀ z : ℂ, 1 < ‖z‖ → ¬ CSummable (fun n => 2 ^ n * z ^ n.factorial)) := by
  constructor
  · intro z hz
    rw [cAbsSummable_iff]
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := ∅) fun n _ => ?_
      simp [zero_pow (Nat.factorial_ne_zero _)]
    apply Summable.norm
    apply summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun n => mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hz0))
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hk : Tendsto (fun n : ℕ => (n + 1).factorial * (n + 1)) atTop atTop :=
      tendsto_atTop_mono (fun n => by nlinarith [Nat.self_le_factorial (n + 1)])
        (tendsto_add_atTop_nat 1)
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp hk).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, norm_mul, norm_pow, Complex.norm_ofNat]
    have hz1 : 0 < ‖z‖ ^ (n + 1).factorial := by positivity
    rw [eq_div_iff (by positivity), show (n + 1 + 1).factorial = (n + 1).factorial * (n + 1) +
      (n + 1).factorial by rw [Nat.factorial_succ]; ring, pow_add, pow_succ]
    ring
  · intro z hz h
    have ht := cvanishing h
    apply not_tendsto_zero_of_mono (N := 1) (by simp; rintro rfl; norm_num at hz) (fun n hn => ?_) ht
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have h1 : ‖z‖ ^ n.factorial ≤ ‖z‖ ^ (n + 1).factorial :=
      pow_le_pow_right₀ hz.le (Nat.factorial_le (by omega))
    rw [pow_succ]
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) n, pow_pos (lt_trans one_pos hz) n.factorial]

/-! ## Problem 3 -/

/-- Coefficients of `z/2 + z²/3 + z³/2² + z⁴/3² + z⁵/2³ + z⁶/3³ + ⋯`. -/
def p3Coeff (n : ℕ) : ℂ :=
  if n = 0 then 0 else if n % 2 = 1 then 1 / 2 ^ ((n + 1) / 2) else 1 / 3 ^ (n / 2)

/-- **Problem 3 (i).** `z/2 + z²/3 + z³/2² + z⁴/3² + ⋯` has radius of convergence `√2`
(`ⁿ√|aₙ|` has `lim sup 1/√2`). -/
theorem problem3_i : IsRadius p3Coeff (ENNReal.ofReal √2) := by
  have hodd : ∀ k : ℕ, p3Coeff (2 * k + 1) = 1 / 2 ^ (k + 1) := fun k => by
    rw [p3Coeff, if_neg (by omega), if_pos (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have heven : ∀ k : ℕ, p3Coeff (2 * k + 2) = 1 / 3 ^ (k + 1) := fun k => by
    rw [p3Coeff, if_neg (by omega), if_neg (by omega), show (2 * k + 2) / 2 = k + 1 by omega]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro z hz
    have hz' : ‖z‖ < √2 := (ENNReal.ofReal_lt_ofReal_iff h2).mp hz
    have hq2 : ‖z‖ ^ 2 / 2 < 1 := by
      rw [div_lt_one (by norm_num)]; nlinarith [norm_nonneg z]
    have hq3 : ‖z‖ ^ 2 / 3 < 1 := by
      rw [div_lt_one (by norm_num)]; nlinarith [norm_nonneg z]
    rw [psAbs_iff]
    have hs := Summable.even_add_odd (f := fun n => ‖p3Coeff n * z ^ n‖)
      (?_ : Summable fun k => ‖p3Coeff (2 * k) * z ^ (2 * k)‖)
      (?_ : Summable fun k => ‖p3Coeff (2 * k + 1) * z ^ (2 * k + 1)‖)
    · exact hs
    · rw [← summable_nat_add_iff 1]
      refine ((summable_geometric_of_lt_one (by positivity) hq3).mul_left (‖z‖ ^ 2 / 3)).congr
        fun k => ?_
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, heven, norm_mul, norm_div, norm_one, norm_pow,
        norm_pow, Complex.norm_ofNat, ← pow_succ', div_pow, ← pow_mul]
      ring
    · refine ((summable_geometric_of_lt_one (by positivity) hq2).mul_left (‖z‖ / 2)).congr
        fun k => ?_
      rw [hodd, norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_ofNat, div_pow,
        ← pow_mul]
      ring
  · intro z hz hc
    have hz' : √2 < ‖z‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2.le).mp hz
    have hq : 1 < ‖z‖ ^ 2 / 2 := by
      rw [one_lt_div (by norm_num)]; nlinarith
    obtain ⟨M, hM⟩ := terms_bdd_of_conv hc
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop
      (2 * M / ‖z‖)).exists
    have := hM (2 * k + 1)
    rw [hodd, norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_ofNat] at this
    have hz0 : 0 < ‖z‖ := h2.trans hz'
    rw [div_lt_iff₀ hz0] at hk
    have e : 1 / 2 ^ (k + 1) * ‖z‖ ^ (2 * k + 1) = (‖z‖ ^ 2 / 2) ^ k * ‖z‖ / 2 := by
      rw [div_pow, ← pow_mul]; ring
    rw [e] at this
    linarith

/-- **Problem 3 (ii).** `∑ n! zⁿ/nⁿ` has radius of convergence `e` (`ⁿ√(n!/nⁿ) → 1/e`; the ratios
of successive coefficients are `(n/(n+1))ⁿ → 1/e`). -/
theorem problem3_ii : IsRadius (fun n : ℕ => (n.factorial : ℂ) / (n : ℂ) ^ n) (ENNReal.ofReal (Real.exp 1)) := by
  have hne : ∀ n : ℕ, n ≥ 1 → (n.factorial : ℂ) / (n : ℂ) ^ n ≠ 0 := fun n hn => by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact div_ne_zero (by exact_mod_cast n.factorial_ne_zero) (pow_ne_zero _ this)
  have hlim : Tendsto (fun n => ‖((n + 1).factorial : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (n + 1)‖ /
      ‖(n.factorial : ℂ) / (n : ℂ) ^ n‖) atTop (𝓝 (Real.exp (-1))) := by
    have h := Real.tendsto_one_add_div_pow_exp (-1 : ℝ)
    -- `(n/(n+1))ⁿ = (1 - 1/(n+1))ⁿ`
    have h2 : Tendsto (fun n : ℕ => (1 + (-1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) /
        (1 + (-1 : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (Real.exp (-1) / 1)) := by
      refine ((tendsto_add_atTop_iff_nat 1).mpr h).div ?_ one_ne_zero
      have := (tendsto_const_div_atTop_nhds_zero_nat (-1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      have := this.const_add 1
      simpa using this
    rw [div_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [norm_div, Complex.norm_natCast, norm_pow]
    rw [Nat.factorial_succ]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have e : 1 + (-1 : ℝ) / ((n : ℝ) + 1) = n / (n + 1) := by field_simp; ring
    rw [e, pow_succ, div_pow]
    field_simp
    ring
  have := radius_of_ratio (a := fun n : ℕ => (n.factorial : ℂ) / (n : ℂ) ^ n) (Real.exp_pos (-1))
    hne hlim
  rwa [one_div, ← Real.exp_neg, neg_neg] at this

/-- **Problem 3 (iii).** `∑ n zⁿ/2ⁿ` has radius of convergence `2` (`ⁿ√(n/2ⁿ) → 1/2`). -/
theorem problem3_iii : IsRadius (fun n : ℕ => (n : ℂ) / 2 ^ n) (ENNReal.ofReal 2) := by
  have hne : ∀ n : ℕ, n ≥ 1 → (n : ℂ) / 2 ^ n ≠ 0 := fun n hn =>
    div_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (pow_ne_zero _ two_ne_zero)
  have hlim : Tendsto (fun n => ‖((n + 1 : ℕ) : ℂ) / 2 ^ (n + 1)‖ / ‖(n : ℂ) / 2 ^ n‖) atTop
      (𝓝 (1 / 2)) := by
    have h : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).div_const 2
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [pow_succ]; field_simp
  have := radius_of_ratio (a := fun n : ℕ => (n : ℂ) / 2 ^ n) (by norm_num : (0:ℝ) < 1 / 2) hne hlim
  simpa using this

/-- **Problem 3 (iv).** `∑ n² zⁿ/2ⁿ` has radius of convergence `2` (`ⁿ√(n²/2ⁿ) → 1/2`). -/
theorem problem3_iv : IsRadius (fun n : ℕ => (n : ℂ) ^ 2 / 2 ^ n) (ENNReal.ofReal 2) := by
  have hne : ∀ n : ℕ, n ≥ 1 → (n : ℂ) ^ 2 / 2 ^ n ≠ 0 := fun n hn =>
    div_ne_zero (pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))) (pow_ne_zero _ two_ne_zero)
  have hlim : Tendsto (fun n => ‖((n + 1 : ℕ) : ℂ) ^ 2 / 2 ^ (n + 1)‖ / ‖(n : ℂ) ^ 2 / 2 ^ n‖) atTop
      (𝓝 (1 / 2)) := by
    have h : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2 / 2) atTop (𝓝 ((1 + 0) ^ 2 / 2)) :=
      (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).pow 2).div_const 2
    rw [add_zero, one_pow] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [pow_succ (2 : ℝ)]; field_simp
  have := radius_of_ratio (a := fun n : ℕ => (n : ℂ) ^ 2 / 2 ^ n) (by norm_num : (0:ℝ) < 1 / 2)
    hne hlim
  simpa using this

/-- **Problem 3 (iv)**, other reading `∑ 2^{n²} zⁿ` (the printed series is `∑ n²zⁿ/2ⁿ`,
`problem3_iv` above): radius of convergence `0`
(`ⁿ√(2^{n²}) = 2ⁿ → ∞`): it diverges for every `z ≠ 0`. -/
theorem problem3_iv' : IsRadius (fun n : ℕ => (2 : ℂ) ^ (n ^ 2)) 0 := by
  refine ⟨fun z hz => absurd hz (not_lt_zero'), fun z hz hc => ?_⟩
  have hz0 : 0 < ‖z‖ := by
    by_contra h; push_neg at h; simp [norm_le_zero_iff.mp h] at hz
  obtain ⟨M, hM⟩ := terms_bdd_of_conv hc
  -- `2^{n²}|z|ⁿ = (2ⁿ|z|)ⁿ`, and `2ⁿ|z| ≥ 2` eventually
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
    (max 2 (max M 0 + 1) / ‖z‖)).exists_forall_of_atTop
  set n := N + 1
  have h1 := hN n (by omega)
  have h2 := hM n
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, sq, pow_mul, ← mul_pow] at h2
  rw [div_le_iff₀ hz0] at h1
  have h3 : 1 ≤ 2 ^ n * ‖z‖ := le_trans (by linarith [le_max_left (2:ℝ) (max M 0 + 1)]) h1
  have h4 : 2 ^ n * ‖z‖ ≤ (2 ^ n * ‖z‖) ^ n := le_self_pow₀ h3 (by omega)
  linarith [le_max_right (2:ℝ) (max M 0 + 1), le_max_left M 0]

/-- **Problem 3 (v).** `∑ 2ⁿ z^{n!}` has radius of convergence `1` (see Problem 2 (v)). -/
theorem problem3_v :
    (∀ z : ℂ, ‖z‖ < 1 → CAbsSummable (fun n => 2 ^ n * z ^ n.factorial)) ∧
    (∀ z : ℂ, 1 < ‖z‖ → ¬ CSummable (fun n => 2 ^ n * z ^ n.factorial)) := problem2_v

/-! ## Problem 4: the Cauchy–Hadamard formula -/

/-- `ⁿ√|aₙ|`. -/
def rootC (a : ℕ → ℂ) (n : ℕ) : ℝ := ‖a n‖ ^ (1 / (n : ℝ))

/-- When `{ⁿ√|aₙ|}` is bounded, `lim sup ⁿ√|aₙ| = lim_{N→∞} sup {ⁿ√|aₙ| : n ≥ N}` exists. -/
theorem limsup_exists {a : ℕ → ℂ} (hb : BddAbove (range (rootC a))) :
    ∃ L, SeqLim (q7_tailSup (rootC a)) L ∧ 0 ≤ L := by
  have hanti : Antitone (q7_tailSup (rootC a)) := fun M N hMN => by
    apply csSup_le_csSup (q7_tail_bdd hb M) (q7_tail_nonempty _ N)
    rintro _ ⟨n, hn, rfl⟩; exact ⟨n, hMN.trans hn, rfl⟩
  have hnn : ∀ N, 0 ≤ q7_tailSup (rootC a) N := fun N =>
    le_trans (Real.rpow_nonneg (norm_nonneg _) _) (le_csSup (q7_tail_bdd hb N) ⟨N, le_rfl, rfl⟩)
  obtain ⟨L, hL⟩ := Chapter22.theorem2' hanti ⟨0, hnn⟩
  exact ⟨L, hL, Chapter23.seqLim_ge_of_ge hL hnn⟩

theorem root_term {a : ℕ → ℂ} {z : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    ‖a n * z ^ n‖ ^ (1 / (n : ℝ)) = rootC a n * ‖z‖ := by
  rw [norm_mul, norm_pow, Real.mul_rpow (norm_nonneg _) (by positivity), rootC]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have : (n : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel this, Real.rpow_one]

/-- **Problem 4 (a).** If `{ⁿ√|aₙ|}` is bounded and `(lim sup ⁿ√|aₙ|)|z| < 1`, then `∑ aₙ zⁿ`
converges (indeed absolutely, by Problem 23-7). -/
theorem problem4_a {a : ℕ → ℂ} (hb : BddAbove (range (rootC a))) {L : ℝ}
    (hL : SeqLim (q7_tailSup (rootC a)) L) {z : ℂ} (hz : L * ‖z‖ < 1) : PSAbs a z := by
  by_cases hz0 : z = 0
  · subst hz0; exact psAbs_zero a
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set s := (1 + L * ‖z‖) / 2
  obtain ⟨N, hN⟩ := hL ((1 - L * ‖z‖) / (2 * ‖z‖)) (by
    apply div_pos (by linarith) (by positivity))
  have hsum : IsSummable (fun n => ‖a n * z ^ n‖) := by
    refine problem7_delicate_converges (fun n _ => norm_nonneg _) (s := s) (by simp only [s]; linarith)
      N fun n hn => ?_
    rw [root_term (by omega)]
    have h1 : rootC a n ≤ q7_tailSup (rootC a) (N + 1) :=
      le_csSup (q7_tail_bdd hb _) ⟨n, by omega, rfl⟩
    have h2 := hN (N + 1) (by omega)
    rw [abs_lt] at h2
    have h3 : rootC a n ≤ L + (1 - L * ‖z‖) / (2 * ‖z‖) := by linarith [h2.2]
    calc rootC a n * ‖z‖ ≤ (L + (1 - L * ‖z‖) / (2 * ‖z‖)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right h3 hzp.le
      _ = s := by simp only [s]; field_simp; ring
  rw [psAbs_iff]
  have := t8_summable_of_abs (a := fun n => ‖a n * z ^ n‖) (by
    unfold AbsSummable; simpa only [abs_norm] using hsum)
  exact (summable_nat_add_iff 1).mp this

/-- **Problem 4 (b).** If `(lim sup ⁿ√|aₙ|)|z| > 1`, then `∑ aₙ zⁿ` has unbounded terms. -/
theorem problem4_b {a : ℕ → ℂ} (hb : BddAbove (range (rootC a))) {L : ℝ}
    (hL : SeqLim (q7_tailSup (rootC a)) L) {z : ℂ} (hz : 1 < L * ‖z‖) :
    ¬ ∃ M, ∀ n, ‖a n * z ^ n‖ ≤ M := by
  rintro ⟨M, hM⟩
  have hzp : 0 < ‖z‖ := by
    by_contra h; push_neg at h
    have : ‖z‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hz; linarith
  have hL0 : 0 < L := by
    by_contra h; push_neg at h; nlinarith
  -- choose `q` with `1/L < q < |z|`; then infinitely many `ⁿ√|aₙ| q > 1`
  set q := (1 / L + ‖z‖) / 2
  have h1L : 1 / L < ‖z‖ := by rw [div_lt_iff₀ hL0]; linarith
  have hq1 : 1 / L < q := by simp only [q]; linarith
  have hqz : q < ‖z‖ := by simp only [q]; linarith
  have hq0 : 0 < q := lt_trans (by positivity) hq1
  have hLq : 1 < L * q := by rwa [div_lt_iff₀ hL0, mul_comm] at hq1
  clear_value q
  -- the terms at `q` are `≥ 1` infinitely often
  have hinf : ∀ K : ℕ, ∃ n, K < n ∧ 1 ≤ ‖a n‖ * q ^ n := by
    intro K
    obtain ⟨N, hN⟩ := hL ((L * q - 1) / (2 * q)) (by apply div_pos (by linarith) (by positivity))
    set T := max K N + 1
    have h1 := hN T (by omega)
    rw [abs_lt] at h1
    have hsup : L - (L * q - 1) / (2 * q) < q7_tailSup (rootC a) T := by linarith [h1.1]
    obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (q7_tail_nonempty _ T) hsup
    refine ⟨n, by omega, ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hroot : 1 ≤ rootC a n * q := by
      have : (L - (L * q - 1) / (2 * q)) * q = (L * q + 1) / 2 := by field_simp; ring
      nlinarith
    have hrt := root_term (a := a) (z := (q : ℂ)) hn1
    rw [norm_ofReal_nonneg hq0.le] at hrt
    rw [← hrt] at hroot
    have hnorm : ‖a n * (q : ℂ) ^ n‖ = ‖a n‖ * q ^ n := by
      rw [norm_mul, norm_pow, norm_ofReal_nonneg hq0.le]
    have := q7_root_pow (norm_nonneg (a n * (q : ℂ) ^ n)) hn1
    rw [← hnorm, ← this]
    exact one_le_pow₀ hroot
  -- so the terms at `z` are unbounded
  have hr : 1 < ‖z‖ / q := by rw [one_lt_div hq0]; exact hqz
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop M).exists_forall_of_atTop
  obtain ⟨n, hn, h1⟩ := hinf K
  have := hM n
  rw [norm_mul, norm_pow] at this
  have e : ‖a n‖ * ‖z‖ ^ n = (‖a n‖ * q ^ n) * (‖z‖ / q) ^ n := by
    rw [mul_assoc, ← mul_pow, mul_div_assoc', mul_div_cancel_left₀ _ hq0.ne']
  rw [e] at this
  have h2 := hK n hn.le
  nlinarith [pow_pos (div_pos (hq0.trans hqz) hq0) n]

/-- **Problem 4 (c).** Hence the radius of convergence of `∑ aₙ zⁿ` is `1/lim sup ⁿ√|aₙ|`
(`1/0 = ∞`). -/
theorem problem4_c {a : ℕ → ℂ} (hb : BddAbove (range (rootC a))) {L : ℝ}
    (hL : SeqLim (q7_tailSup (rootC a)) L) (hL0 : 0 ≤ L) :
    IsRadius a (if L = 0 then ⊤ else ENNReal.ofReal (1 / L)) := by
  constructor
  · intro z hz
    apply problem4_a hb hL
    split_ifs at hz with h
    · rw [h, zero_mul]; exact one_pos
    · have hLp : 0 < L := lt_of_le_of_ne hL0 (Ne.symm h)
      have := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hz
      rwa [lt_div_iff₀ hLp, mul_comm] at this
  · intro z hz hc
    split_ifs at hz with h
    · exact absurd hz (not_lt.mpr le_top)
    · have hLp : 0 < L := lt_of_le_of_ne hL0 (Ne.symm h)
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hz
      rw [div_lt_iff₀ hLp, mul_comm] at this
      exact problem4_b hb hL this (terms_bdd_of_conv hc)

/-- **Problem 4 (c), second half.** If `{ⁿ√|aₙ|}` is unbounded ("`lim sup = ∞`"), then
`∑ aₙ zⁿ` diverges for every `z ≠ 0`: the radius of convergence is `0` ("`1/∞`"). -/
theorem problem4_c_unbounded {a : ℕ → ℂ} (hb : ¬ BddAbove (range (rootC a))) :
    (∀ z : ℂ, z ≠ 0 → ¬ PSConv a z) ∧ IsRadius a 0 := by
  have key : ∀ z : ℂ, z ≠ 0 → ¬ PSConv a z := by
    intro z hz hc
    obtain ⟨M, hM⟩ := terms_bdd_of_conv hc
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set K := max 1 ((|M| + 2) / ‖z‖)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp hb K
    have hK1 : 1 ≤ K := le_max_left _ _
    have hn1 : 1 ≤ n := by
      by_contra h; push_neg at h
      have : n = 0 := by omega
      subst this; simp [rootC] at hn; linarith
    have hpow : K ^ n < ‖a n‖ := by
      have := q7_root_pow (norm_nonneg (a n)) hn1
      rw [← this]
      exact pow_lt_pow_left₀ hn (by positivity) (by omega)
    have h2 := hM n
    rw [norm_mul, norm_pow] at h2
    have hKz : |M| + 2 ≤ K * ‖z‖ := by
      have := le_max_right 1 ((|M| + 2) / ‖z‖)
      rwa [div_le_iff₀ hzp] at this
    have hKz1 : 1 ≤ K * ‖z‖ := by linarith [abs_nonneg M]
    have : K * ‖z‖ ≤ (K * ‖z‖) ^ n := le_self_pow₀ hKz1 (by omega)
    have : (K * ‖z‖) ^ n ≤ ‖a n‖ * ‖z‖ ^ n := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpow.le (by positivity)
    linarith [le_abs_self M]
  refine ⟨key, fun z hz => absurd hz (not_lt_zero'), fun z hz => key z ?_⟩
  rintro rfl; simp at hz

/-! ## Problem 5 -/

/-- **Problem 5.** `∑ zⁿ/n²` converges (absolutely) at every point of the unit circle. -/
theorem problem5_a (z : ℂ) (hz : ‖z‖ = 1) : PSAbs invSqCoeff z := by
  rw [psAbs_iff]
  refine (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun n => ?_
  simp [invSqCoeff, hz]

/-- **Problem 5.** `∑ zⁿ` converges nowhere on the unit circle (the terms have absolute value 1). -/
theorem problem5_c (z : ℂ) (hz : ‖z‖ = 1) : ¬ PSConv oneCoeff z := by
  intro h
  refine not_tendsto_zero_of_mono (f := fun n => oneCoeff n * z ^ n) (N := 1) ?_ (fun n hn => ?_)
    (ps_terms_tendsto h)
  · simp [oneCoeff]; rintro rfl; simp at hz
  · simp [oneCoeff, show n ≠ 0 by omega, hz]

/-- **Problem 5.** `∑ zⁿ/n` converges at the point `−1` of the unit circle (the alternating
harmonic series) and diverges at the point `1` (the harmonic series). -/
theorem problem5_b : PSConv invCoeff (-1) ∧ ¬ PSConv invCoeff 1 := by
  constructor
  · obtain ⟨l, hl⟩ := summable_pow_div_of_ne_one (z := -1) (by simp) (by norm_num)
    have e : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), cpst invCoeff (i + 1) (-1) =
        ∑ i ∈ Finset.range n, (-1 : ℂ) ^ (i + 1) / ((i + 1 : ℕ) : ℂ) := by
      intro n
      rw [Finset.sum_range_succ']
      simp [invCoeff, div_eq_mul_inv, mul_comm]
    exact ⟨l, cSumsTo_iff_tendsto.mpr ((tendsto_add_atTop_iff_nat 1).mp
      (hl.congr fun n => (e n).symm))⟩
  · intro h
    apply harmonic_not_summable
    have h1 := ((theorem2 _).1.mp h).1
    have h2 := (isSummable_shift_iff (a := fun n => (cpst invCoeff n 1).re) 1).mpr h1
    refine (isSummable_congr fun n hn => ?_).mp h2
    simp [invCoeff]

/-! ## Problem 6 -/

/-- **Problem 6 (a).** The series for `e^{z+w}` is the Cauchy product of the series for `eᶻ` and
`eʷ` (binomial theorem), hence `eᶻ eʷ = e^{z+w}`. -/
theorem problem6_a (z w : ℂ) :
    (∀ n, ∑ k ∈ Finset.range (n + 1), (expC k * z ^ k) * (expC (n - k) * w ^ (n - k)) =
      expC n * (z + w) ^ n) ∧ cexpS z * cexpS w = cexpS (z + w) := by
  have hterm : ∀ n, ∑ k ∈ Finset.range (n + 1), (expC k * z ^ k) * (expC (n - k) * w ^ (n - k)) =
      expC n * (z + w) ^ n := by
    intro n
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [expC]
    rw [Nat.cast_choose ℂ hk]
    have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  refine ⟨hterm, ?_⟩
  have hz : Summable (fun n => ‖expC n * z ^ n‖) := (expC_hasSum z).summable.norm
  have hw : Summable (fun n => ‖expC n * w ^ n‖) := (expC_hasSum w).summable.norm
  rw [cexpS_eq, ← (expC_hasSum z).tsum_eq, ← (expC_hasSum w).tsum_eq,
    ← (expC_hasSum (z + w)).tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hz hw]
  simp only [hterm]

/-- **Problem 6 (b).** `sin(z + w) = sin z cos w + cos z sin w` and
`cos(z + w) = cos z cos w − sin z sin w` for all complex `z`, `w` (from `sin z = (e^{iz} − e^{−iz})/2i`,
`cos z = (e^{iz} + e^{−iz})/2` and part (a)). -/
theorem problem6_b (z w : ℂ) :
    csinS (z + w) = csinS z * ccosS w + ccosS z * csinS w ∧
    ccosS (z + w) = ccosS z * ccosS w - csinS z * csinS w := by
  rw [csinS_eq, ccosS_eq]
  exact ⟨Complex.sin_add z w, Complex.cos_add z w⟩

/-! ## Problem 7 -/

/-- **Problem 7 (a).** Every complex number of absolute value `1` can be written `e^{iy}`, `y` real. -/
theorem problem7_a (z : ℂ) (hz : ‖z‖ = 1) : ∃ y : ℝ, z = cexpS (Complex.I * y) := by
  refine ⟨z.arg, ?_⟩
  rw [cexpS_eq, mul_comm]
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at this
  exact this.symm

/-- **Problem 7 (b).** `|e^{x+iy}| = eˣ` for real `x`, `y`. -/
theorem problem7_b (x y : ℝ) : ‖cexpS (x + Complex.I * y)‖ = Real.exp x := by
  rw [cexpS_eq, Complex.norm_exp]
  simp

/-! ## Problem 8 -/

/-- **Problem 8 (a).** `exp` takes on every complex value except `0`. -/
theorem problem8_a : (∀ z, cexpS z ≠ 0) ∧ ∀ w : ℂ, w ≠ 0 → ∃ z, cexpS z = w := by
  refine ⟨fun z => by rw [cexpS_eq]; exact Complex.exp_ne_zero z, fun w hw => ⟨Complex.log w, ?_⟩⟩
  rw [cexpS_eq, Complex.exp_log hw]

/-- **Problem 8 (b).** `sin` takes on every complex value: to solve `sin z = w`, solve
`u² − 2iwu − 1 = 0` (a root `u ≠ 0` exists) and take `z` with `e^{iz} = u`. -/
theorem problem8_b (w : ℂ) : ∃ z, csinS z = w := by
  -- a root of `u² − 2iwu − 1 = 0`: `u = iw + √(1 − w²)`
  obtain ⟨r, hr⟩ := Chapter26.problem6 2 (by norm_num) (1 - w ^ 2)
  set u := Complex.I * w + r
  have hu : u ^ 2 - 2 * Complex.I * w * u - 1 = 0 := by
    simp only [u]; ring_nf; rw [Complex.I_sq, hr]; ring
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu
  obtain ⟨v, hv⟩ := problem8_a.2 u hu0
  refine ⟨-Complex.I * v, ?_⟩
  rw [(sin_cos_exp _).1]
  have e1 : Complex.I * (-Complex.I * v) = v := by ring_nf; rw [Complex.I_sq]; ring
  have e2 : cexpS (-v) = u⁻¹ := by
    rw [cexpS_eq, Complex.exp_neg, ← cexpS_eq, hv]
  rw [e1, e2, hv]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  linear_combination hu

end

noncomputable section

/-! ## Problem 9: Taylor series by manipulating power series

"`f(z) = c₁ z^{k₁} + c₂ z^{k₂} + c₃ z^{k₃} + ⋯`" is formalized as the statement that
`f(z) − (c₁ z^{k₁} + c₂ z^{k₂} + c₃ z^{k₃})` is `O(z^m)` as `z → 0` (with `m` the next
exponent); by `taylor_of_bigO` this determines the Taylor coefficients `f⁽ᵏ⁾(0)/k!`, `k < m`.
For the functions with a removable singularity at `0` the statement is made on punctured
neighbourhoods `𝓝[≠] 0`. -/

theorem O_poly {m : ℕ} {Q : ℂ → ℂ} {c : ℂ} (hQ : Tendsto Q (𝓝 0) (𝓝 c)) :
    (fun z => z ^ m * Q z) =O[𝓝 0] (fun z : ℂ => z ^ m) := by
  have := (isBigO_refl (fun z : ℂ => z ^ m) (𝓝 0)).mul (hQ.isBigO_one ℂ)
  simpa using this

theorem O_mul_bdd {f g : ℂ → ℂ} {m : ℕ} {c : ℂ} {l : Filter ℂ}
    (hf : f =O[l] (fun z : ℂ => z ^ m)) (hg : Tendsto g l (𝓝 c)) :
    (fun z => f z * g z) =O[l] (fun z : ℂ => z ^ m) := by
  have := hf.mul (hg.isBigO_one ℂ)
  simpa using this

theorem O_mul {f g : ℂ → ℂ} {m k : ℕ} {l : Filter ℂ} (hf : f =O[l] (fun z : ℂ => z ^ m))
    (hg : g =O[l] (fun z : ℂ => z ^ k)) : (fun z => f z * g z) =O[l] (fun z : ℂ => z ^ (m + k)) := by
  have := hf.mul hg
  simpa [pow_add] using this

theorem O_mono {f : ℂ → ℂ} {m k : ℕ} (hkm : k ≤ m) (hf : f =O[𝓝 0] (fun z : ℂ => z ^ m)) :
    f =O[𝓝 0] (fun z : ℂ => z ^ k) := by
  refine hf.trans ?_
  have e : (fun z : ℂ => z ^ m) = fun z => z ^ k * z ^ (m - k) := by
    funext z; rw [← pow_add, Nat.add_sub_cancel' hkm]
  rw [e]
  exact O_poly ((continuous_pow (m - k)).tendsto 0)

theorem O_div_pow {F : ℂ → ℂ} {m k : ℕ} (hF : F =O[𝓝 0] (fun z : ℂ => z ^ (m + k))) :
    (fun z => F z / z ^ k) =O[𝓝 0] (fun z : ℂ => z ^ m) := by
  obtain ⟨C, hC, hw⟩ := hF.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hw.bound] with z hz
  rcases eq_or_ne z 0 with rfl | h0
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hz
    · rw [zero_pow hk.ne', div_zero, norm_zero]; positivity
  · rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    rw [norm_pow, pow_add] at hz
    rw [norm_pow]; linarith

theorem O_comp {h g : ℂ → ℂ} {m k : ℕ} (hh : h =O[𝓝 0] (fun z : ℂ => z ^ m))
    (hg0 : Tendsto g (𝓝 0) (𝓝 0)) (hg : g =O[𝓝 0] (fun z : ℂ => z ^ k)) :
    (fun z => h (g z)) =O[𝓝 0] (fun z : ℂ => z ^ (k * m)) := by
  have h1 := hh.comp_tendsto hg0
  have h2 := hg.pow m
  refine h1.trans (h2.trans ?_)
  simp only [← pow_mul]
  exact isBigO_refl _ _

/-- The remainder of a power series: if `f(z) = ∑ cₙ zⁿ` for `|z| < ρ` (with `∑ |cₙ| ρⁿ < ∞`),
then `f(z) − ∑_{k<m} cₖ zᵏ = O(zᵐ)`. -/
theorem O_of_hasSum {c : ℕ → ℂ} {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : Summable (fun n => ‖c n‖ * ρ ^ n))
    (hf : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => c n * z ^ n) (f z)) (m : ℕ) :
    (fun z => f z - ∑ k ∈ Finset.range m, c k * z ^ k) =O[𝓝 0] (fun z : ℂ => z ^ m) := by
  have hsK : Summable (fun j => ‖c (j + m)‖ * ρ ^ j) := by
    have := ((summable_nat_add_iff m).mpr hs).mul_left (1 / ρ ^ m)
    refine this.congr fun j => ?_
    rw [pow_add]; field_simp
  refine IsBigO.of_bound (∑' j, ‖c (j + m)‖ * ρ ^ j) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
  rw [mem_ball_zero_iff] at hz
  have h1 := (hasSum_nat_add_iff' m).mpr (hf z hz)
  have hle : ∀ j, ‖c (j + m) * z ^ (j + m)‖ ≤ ‖z‖ ^ m * (‖c (j + m)‖ * ρ ^ j) := fun j => by
    rw [norm_mul, norm_pow, pow_add]
    have : ‖z‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) hz.le j
    calc ‖c (j + m)‖ * (‖z‖ ^ j * ‖z‖ ^ m) = ‖z‖ ^ m * (‖c (j + m)‖ * ‖z‖ ^ j) := by ring
      _ ≤ ‖z‖ ^ m * (‖c (j + m)‖ * ρ ^ j) := by gcongr
  have hsn : Summable (fun j => ‖c (j + m) * z ^ (j + m)‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hle (hsK.mul_left _)
  rw [← h1.tsum_eq]
  calc ‖∑' j, c (j + m) * z ^ (j + m)‖ ≤ ∑' j, ‖c (j + m) * z ^ (j + m)‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j, ‖z‖ ^ m * (‖c (j + m)‖ * ρ ^ j) := hsn.tsum_le_tsum hle (hsK.mul_left _)
    _ = (∑' j, ‖c (j + m)‖ * ρ ^ j) * ‖z ^ m‖ := by rw [tsum_mul_left, norm_pow]; ring

theorem O_exp (m : ℕ) : (fun z => Complex.exp z - ∑ k ∈ Finset.range m, expC k * z ^ k)
    =O[𝓝 0] (fun z : ℂ => z ^ m) :=
  O_of_hasSum one_pos (by simpa using (expC_hasSum 1).summable.norm) (fun z _ => expC_hasSum z) m

theorem O_sin (m : ℕ) : (fun z => Complex.sin z - ∑ k ∈ Finset.range m, sinC k * z ^ k)
    =O[𝓝 0] (fun z : ℂ => z ^ m) :=
  O_of_hasSum one_pos (by simpa using (sinC_hasSum 1).summable.norm) (fun z _ => sinC_hasSum z) m

theorem O_cos (m : ℕ) : (fun z => Complex.cos z - ∑ k ∈ Finset.range m, cosC k * z ^ k)
    =O[𝓝 0] (fun z : ℂ => z ^ m) :=
  O_of_hasSum one_pos (by simpa using (cosC_hasSum 1).summable.norm) (fun z _ => cosC_hasSum z) m

theorem sin7 (z : ℂ) : ∑ k ∈ Finset.range 7, sinC k * z ^ k = z - z ^ 3 / 6 + z ^ 5 / 120 := by
  simp [Finset.sum_range_succ, sinC, Nat.factorial]; ring
theorem sin5 (z : ℂ) : ∑ k ∈ Finset.range 5, sinC k * z ^ k = z - z ^ 3 / 6 := by
  simp [Finset.sum_range_succ, sinC, Nat.factorial]; ring
theorem sin1 (z : ℂ) : ∑ k ∈ Finset.range 1, sinC k * z ^ k = 0 := by
  simp [sinC]
theorem cos8 (z : ℂ) :
    ∑ k ∈ Finset.range 8, cosC k * z ^ k = 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720 := by
  simp [Finset.sum_range_succ, cosC, Nat.factorial]; ring
theorem exp5 (w : ℂ) :
    ∑ k ∈ Finset.range 5, expC k * w ^ k = 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 := by
  simp [Finset.sum_range_succ, expC, Nat.factorial]; ring
theorem exp1 (w : ℂ) : ∑ k ∈ Finset.range 1, expC k * w ^ k = 1 := by simp [expC]

theorem sin_O1 : Complex.sin =O[𝓝 0] (fun z : ℂ => z ^ 1) := by
  have := O_sin 1; simpa [sinC] using this

theorem tendsto_zero_of_O {f : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m) (hf : f =O[𝓝 0] (fun z : ℂ => z ^ m)) :
    Tendsto f (𝓝 0) (𝓝 0) := by
  refine hf.trans_tendsto ?_
  have : Tendsto (fun z : ℂ => z ^ m) (𝓝 0) (𝓝 (0 ^ m)) := (continuous_pow m).tendsto 0
  rwa [zero_pow (by omega)] at this

theorem cos_ne_near : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos z ≠ 0 :=
  Complex.continuous_cos.continuousAt.eventually_ne (by simp)

/-- **Problem 9 (i).** `tan z = z + z³/3 + 2z⁵/15 + ⋯` (from `tan z · cos z = sin z`). -/
theorem problem9_i :
    (fun z => csinS z / ccosS z - (z + z ^ 3 / 3 + 2 * z ^ 5 / 15)) =O[𝓝 0] (fun z : ℂ => z ^ 7) := by
  simp only [csinS_eq, ccosS_eq]
  set T : ℂ → ℂ := fun z => z + z ^ 3 / 3 + 2 * z ^ 5 / 15
  have hs := O_sin 7
  have hc := O_mono (show 7 ≤ 8 by norm_num) (O_cos 8)
  simp only [sin7, cos8] at hs hc
  set G : ℂ → ℂ := fun z => z ^ 7 * (13 / 240 - 11 / 2160 * z ^ 2 + 1 / 5400 * z ^ 4) +
    (Complex.sin z - (z - z ^ 3 / 6 + z ^ 5 / 120)) -
    T z * (Complex.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
  have hG : G =O[𝓝 0] (fun z : ℂ => z ^ 7) := by
    refine ((O_poly (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 4))).tendsto 0)).add hs).sub ?_
    have := O_mul_bdd hc ((show Continuous T by fun_prop).tendsto 0)
    simpa [mul_comm] using this
  have hinv : Tendsto (fun z => (Complex.cos z)⁻¹) (𝓝 0) (𝓝 (Complex.cos 0)⁻¹) :=
    (Complex.continuous_cos.tendsto 0).inv₀ (by simp)
  refine (O_mul_bdd hG hinv).congr' ?_ EventuallyEq.rfl
  filter_upwards [cos_ne_near] with z hz
  simp only [G, T]
  field_simp
  ring

/-- **Problem 9 (ii).** `z(1 − z)^{−1/2} = z + z²/2 + 3z³/8 + ⋯` (from `g² (1 − z) = 1` for
`g = (1 − z)^{−1/2}`). -/
theorem problem9_ii :
    (fun z : ℂ => z * (1 - z) ^ (-(1 / 2 : ℂ)) - (z + z ^ 2 / 2 + 3 * z ^ 3 / 8))
      =O[𝓝 0] (fun z : ℂ => z ^ 4) := by
  set g : ℂ → ℂ := fun z => (1 - z) ^ (-(1 / 2 : ℂ))
  set P : ℂ → ℂ := fun z => 1 + z / 2 + 3 * z ^ 2 / 8
  have hsq : ∀ z : ℂ, z ≠ 1 → g z ^ 2 * (1 - z) = 1 := by
    intro z hz
    have h1 : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    simp only [g]
    rw [← Complex.cpow_nat_mul]
    norm_num
    rw [Complex.cpow_neg_one]
    field_simp
  have hgc : ContinuousAt g 0 :=
    (continuousAt_cpow_const (by simp [Complex.slitPlane])).comp (f := fun z : ℂ => 1 - z)
      (continuousAt_const.sub continuousAt_id)
  have hg0 : g 0 = 1 := by simp [g]
  have hden : Tendsto (fun z => (1 - z) * (g z + P z)) (𝓝 0) (𝓝 ((1 - 0) * (g 0 + P 0))) :=
    ((continuous_const.sub continuous_id).tendsto 0).mul (hgc.tendsto.add
      ((show Continuous P by fun_prop).tendsto 0))
  have hden0 : (1 - 0) * (g 0 + P 0) ≠ 0 := by rw [hg0]; norm_num [P]
  have hQ : Tendsto (fun z => (5 / 8 + 15 / 64 * z + 9 / 64 * z ^ 2) / ((1 - z) * (g z + P z)))
      (𝓝 0) (𝓝 ((5 / 8 + 15 / 64 * 0 + 9 / 64 * 0 ^ 2) / ((1 - 0) * (g 0 + P 0)))) :=
    ((show Continuous fun z : ℂ => 5 / 8 + 15 / 64 * z + 9 / 64 * z ^ 2 by fun_prop).tendsto 0).div
      hden hden0
  refine (O_poly (m := 4) hQ).congr' ?_ EventuallyEq.rfl
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), (1 - z) * (g z + P z) ≠ 0 := hden.eventually_ne hden0
  have hne1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 1 := eventually_ne_nhds (by norm_num)
  filter_upwards [hne, hne1] with z hz hz1
  have h2 := hsq z hz1
  simp only [g, P] at hz h2 ⊢
  simp only [mul_div_assoc']
  rw [div_eq_iff hz]
  linear_combination (-z) * h2

/-- **Problem 9 (iii).** `(e^{sin z} − 1)/z = 1 + z/2 − z³/8 + ⋯`. -/
theorem problem9_iii :
    (fun z => (cexpS (csinS z) - 1) / z - (1 + z / 2 - z ^ 3 / 8)) =O[𝓝[≠] 0] (fun z : ℂ => z ^ 4) := by
  simp only [cexpS_eq, csinS_eq]
  set S : ℂ → ℂ := fun z => z - z ^ 3 / 6 + z ^ 5 / 120
  set E4 : ℂ → ℂ := fun w => 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24
  set H : ℂ → ℂ → ℂ := fun a b => 1 + (a + b) / 2 + (a ^ 2 + a * b + b ^ 2) / 6 +
    (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) / 24
  have hre : (fun z => Complex.exp (Complex.sin z) - E4 (Complex.sin z)) =O[𝓝 0] (fun z : ℂ => z ^ 5) := by
    have h := O_comp (O_exp 5) (tendsto_zero_of_O le_rfl sin_O1) sin_O1
    simpa [exp5, E4] using h
  have hrs : (fun z => Complex.sin z - S z) =O[𝓝 0] (fun z : ℂ => z ^ 5) := by
    have := O_mono (show 5 ≤ 7 by norm_num) (O_sin 7); simpa [sin7, S] using this
  have hH : Tendsto (fun z => H (Complex.sin z) (S z)) (𝓝 0) (𝓝 (H (Complex.sin 0) (S 0))) :=
    ((show Continuous fun z => H (Complex.sin z) (S z) by fun_prop).tendsto 0)
  have hN : (fun z => Complex.exp (Complex.sin z) - 1 - z * (1 + z / 2 - z ^ 3 / 8))
      =O[𝓝 0] (fun z : ℂ => z ^ (4 + 1)) := by
    have hpoly := O_poly (m := 5) (c := -3 / 40) ((show Continuous fun z : ℂ =>
      (-3/40) + (-1/180) * z + (13/720) * z ^ 2 + (1/144) * z ^ 3 + (-7/3240) * z ^ 4 +
      (-371/259200) * z ^ 5 + (13/86400) * z ^ 6 + (257/1555200) * z ^ 7 + (-1/172800) * z ^ 8 +
      (-19/1555200) * z ^ 9 + (1/10368000) * z ^ 10 + (1/1728000) * z ^ 11 +
      (-1/62208000) * z ^ 13 + (1/4976640000) * z ^ 15 by fun_prop).tendsto 0 |>.trans (by simp))
    refine ((hre.add (O_mul_bdd hrs hH)).add hpoly).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    simp only [E4, H, S]
    ring
  refine (O_div_pow (k := 1) hN).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  field_simp

/-- **Problem 9 (iv).** `log(1 − z²) = −z² − z⁴/2 − z⁶/3 − ⋯`. -/
theorem problem9_iv :
    (fun z : ℂ => Complex.log (1 - z ^ 2) - (-z ^ 2 - z ^ 4 / 2 - z ^ 6 / 3)) =O[𝓝 0]
      (fun z : ℂ => z ^ 8) := by
  have hL : (fun w : ℂ => -Complex.log (1 - w) - ∑ k ∈ Finset.range 4, (1 / (k : ℂ)) * w ^ k)
      =O[𝓝 0] (fun z : ℂ => z ^ 4) := by
    refine O_of_hasSum (ρ := 1 / 2) (by norm_num) ?_ (fun w hw => ?_) 4
    · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
      rw [norm_div, norm_one, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        calc 1 / (n : ℝ) * (1 / 2) ^ n ≤ 1 * (1 / 2) ^ n := by gcongr; exact div_le_one_of_le₀ this (by positivity)
          _ = (1 / 2) ^ n := one_mul _
    · have := Complex.hasSum_taylorSeries_neg_log (z := w) (by linarith)
      refine this.congr_fun fun n => ?_
      ring
  have hz2 : (fun z : ℂ => z ^ 2) =O[𝓝 0] (fun z : ℂ => z ^ 2) := isBigO_refl _ _
  have h := O_comp hL (tendsto_zero_of_O (by norm_num) hz2) hz2
  refine h.neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards with z
  simp [Finset.sum_range_succ]
  ring

/-- **Problem 9 (v).** `sin² z/z² = 1 − z²/3 + 2z⁴/45 − ⋯`. -/
theorem problem9_v :
    (fun z => csinS z ^ 2 / z ^ 2 - (1 - z ^ 2 / 3 + 2 * z ^ 4 / 45)) =O[𝓝[≠] 0] (fun z : ℂ => z ^ 6) := by
  simp only [csinS_eq]
  set S : ℂ → ℂ := fun z => z - z ^ 3 / 6 + z ^ 5 / 120
  have hrs : (fun z => Complex.sin z - S z) =O[𝓝 0] (fun z : ℂ => z ^ 7) := by
    have := O_sin 7; simpa [sin7, S] using this
  have hS : (fun z => 2 * S z + (Complex.sin z - S z)) =O[𝓝 0] (fun z : ℂ => z ^ 1) := by
    have h1 := O_poly (m := 1) (c := 2) ((show Continuous fun z : ℂ =>
      2 * (1 - z ^ 2 / 6 + z ^ 4 / 120) by fun_prop).tendsto 0 |>.trans (by simp))
    refine (h1.add (O_mono (by norm_num) hrs)).congr' ?_ EventuallyEq.rfl
    filter_upwards with z; simp only [S]; ring
  have hN : (fun z => Complex.sin z ^ 2 - (1 - z ^ 2 / 3 + 2 * z ^ 4 / 45) * z ^ 2)
      =O[𝓝 0] (fun z : ℂ => z ^ (6 + 2)) := by
    have hpoly := O_poly (m := 8) (c := -1 / 360) ((show Continuous fun z : ℂ =>
      (-1/360) + (1/14400) * z ^ 2 by fun_prop).tendsto 0 |>.trans (by simp))
    refine ((O_mul hrs hS).add hpoly).congr' ?_ EventuallyEq.rfl
    filter_upwards with z; simp only [S]; ring
  refine (O_div_pow hN).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  field_simp

/-- **Problem 9 (vi).** `sin(z²)/(z cos² z) = z + z³ + z⁵/2 + ⋯`. -/
theorem problem9_vi :
    (fun z => csinS (z ^ 2) / (z * ccosS z ^ 2) - (z + z ^ 3 + z ^ 5 / 2)) =O[𝓝[≠] 0]
      (fun z : ℂ => z ^ 7) := by
  simp only [csinS_eq, ccosS_eq]
  set K : ℂ → ℂ := fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720
  set P : ℂ → ℂ := fun z => z + z ^ 3 + z ^ 5 / 2
  have hc : (fun z => Complex.cos z - K z) =O[𝓝 0] (fun z : ℂ => z ^ 8) := by
    have := O_cos 8; simpa [cos8, K] using this
  have hr2 : (fun z : ℂ => Complex.sin (z ^ 2) - (z ^ 2 - (z ^ 2) ^ 3 / 6)) =O[𝓝 0]
      (fun z : ℂ => z ^ 8) := by
    have hz2 : (fun z : ℂ => z ^ 2) =O[𝓝 0] (fun z : ℂ => z ^ 2) := isBigO_refl _ _
    have := O_comp (O_sin 5) (tendsto_zero_of_O (by norm_num) hz2) hz2
    simpa [sin5] using O_mono (by norm_num) this
  have hB : Tendsto (fun z => P z * z * (2 * K z + (Complex.cos z - K z))) (𝓝 0)
      (𝓝 (P 0 * 0 * (2 * K 0 + (Complex.cos 0 - K 0)))) :=
    ((show Continuous fun z => P z * z * (2 * K z + (Complex.cos z - K z)) by fun_prop).tendsto 0)
  have hN : (fun z => Complex.sin (z ^ 2) - P z * z * Complex.cos z ^ 2) =O[𝓝 0]
      (fun z : ℂ => z ^ (7 + 1)) := by
    have hpoly := O_poly (m := 8) (c := 19 / 90) ((show Continuous fun z : ℂ =>
      (19/90) + (-361/2880) * z ^ 2 + (83/4320) * z ^ 4 + (-751/518400) * z ^ 6 +
      (29/518400) * z ^ 8 + (-1/1036800) * z ^ 10 by fun_prop).tendsto 0 |>.trans (by simp))
    refine ((hpoly.add hr2).sub (O_mul_bdd hc hB)).congr' ?_ EventuallyEq.rfl
    filter_upwards with z; simp only [K, P]; ring
  have hinv : Tendsto (fun z => (Complex.cos z ^ 2)⁻¹) (𝓝 0) (𝓝 (Complex.cos 0 ^ 2)⁻¹) :=
    ((Complex.continuous_cos.pow 2).tendsto 0).inv₀ (by simp)
  refine (O_mul_bdd (O_div_pow hN) hinv).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds cos_ne_near] with z (hz : z ≠ 0) hcz
  simp only [P]
  field_simp

/-- **Problem 9 (vii).** `1/(z⁴ − 2z² + 3) = 1/3 + 2z²/9 + z⁴/27 + ⋯`. -/
theorem problem9_vii :
    (fun z : ℂ => 1 / (z ^ 4 - 2 * z ^ 2 + 3) - (1 / 3 + 2 * z ^ 2 / 9 + z ^ 4 / 27)) =O[𝓝 0]
      (fun z : ℂ => z ^ 6) := by
  have hD : Tendsto (fun z : ℂ => z ^ 4 - 2 * z ^ 2 + 3) (𝓝 0) (𝓝 ((0:ℂ) ^ 4 - 2 * 0 ^ 2 + 3)) :=
    (show Continuous fun z : ℂ => z ^ 4 - 2 * z ^ 2 + 3 by fun_prop).tendsto 0
  have hD0 : ((0:ℂ) ^ 4 - 2 * 0 ^ 2 + 3) ≠ 0 := by norm_num
  have hQ := ((show Continuous fun z : ℂ => (-4/27 - 1/27 * z ^ 2) by fun_prop).tendsto 0).div hD hD0
  refine (O_poly (m := 6) hQ).congr' ?_ EventuallyEq.rfl
  filter_upwards [hD.eventually_ne hD0] with z hz
  simp only [Pi.div_apply]
  rw [div_sub' hz, mul_div_assoc']
  congr 1
  ring

/-- **Problem 9 (viii).** `(1/z)[e^{√(1+z) − 1} − 1] = 1/2 + z²/48 − 5z³/384 + ⋯`. -/
theorem problem9_viii :
    (fun z : ℂ => 1 / z * (cexpS ((1 + z) ^ (1 / 2 : ℂ) - 1) - 1) - (1 / 2 + z ^ 2 / 48 - 5 * z ^ 3 / 384))
      =O[𝓝[≠] 0] (fun z : ℂ => z ^ 4) := by
  simp only [cexpS_eq]
  set r : ℂ → ℂ := fun z => (1 + z) ^ (1 / 2 : ℂ)
  set R : ℂ → ℂ := fun z => 1 + z / 2 - z ^ 2 / 8 + z ^ 3 / 16 - 5 * z ^ 4 / 128
  have hsq : ∀ z, r z ^ 2 = 1 + z := by
    intro z; simp only [r]; rw [← Complex.cpow_nat_mul]; norm_num
  have hrc : ContinuousAt r 0 :=
    (continuousAt_cpow_const (by simp [Complex.slitPlane])).comp (f := fun z : ℂ => 1 + z)
      (continuousAt_const.add continuousAt_id)
  have hr0 : r 0 = 1 := by simp [r]
  have hden : Tendsto (fun z => r z + R z) (𝓝 0) (𝓝 (r 0 + R 0)) :=
    hrc.tendsto.add ((show Continuous R by fun_prop).tendsto 0)
  have hden0 : r 0 + R 0 ≠ 0 := by rw [hr0]; norm_num [R]
  -- `ρ = r − R = z⁵ Qa/(r + R)`
  have hρ : (fun z => r z - R z) =O[𝓝 0] (fun z : ℂ => z ^ 5) := by
    have hQ := ((show Continuous fun z : ℂ => (7/128) + (-7/512) * z + (5/1024) * z ^ 2 +
      (-25/16384) * z ^ 3 by fun_prop).tendsto 0).div hden hden0
    refine (O_poly (m := 5) hQ).congr' ?_ EventuallyEq.rfl
    filter_upwards [hden.eventually_ne hden0] with z hz
    have h2 := hsq z
    simp only [Pi.div_apply, mul_div_assoc']
    rw [div_eq_iff hz]
    simp only [R] at hz ⊢
    linear_combination (-1 : ℂ) * h2
  have hR1 : (fun z => R z - 1) =O[𝓝 0] (fun z : ℂ => z ^ 1) := by
    have := O_poly (m := 1) (c := 1 / 2) ((show Continuous fun z : ℂ =>
      1 / 2 - z / 8 + z ^ 2 / 16 - 5 * z ^ 3 / 128 by fun_prop).tendsto 0 |>.trans (by simp))
    refine this.congr' ?_ EventuallyEq.rfl
    filter_upwards with z; simp only [R]; ring
  have he1 : (fun z => Complex.exp (r z - R z) - 1) =O[𝓝 0] (fun z : ℂ => z ^ 5) := by
    have := O_comp (O_exp 1) (tendsto_zero_of_O (by norm_num) hρ) hρ
    simpa [exp1, expC] using this
  have he5 : (fun z => Complex.exp (R z - 1) - ((1 + (R z - 1) + (R z - 1) ^ 2 / 2 +
      (R z - 1) ^ 3 / 6 + (R z - 1) ^ 4 / 24))) =O[𝓝 0] (fun z : ℂ => z ^ 5) := by
    have := O_comp (O_exp 5) (tendsto_zero_of_O le_rfl hR1) hR1
    simpa [exp5] using this
  have hE : Tendsto (fun z => Complex.exp (R z - 1)) (𝓝 0) (𝓝 (Complex.exp (R 0 - 1))) :=
    (show Continuous fun z => Complex.exp (R z - 1) by fun_prop).tendsto 0
  have hN : (fun z => Complex.exp (r z - 1) - 1 - z * (1 / 2 + z ^ 2 / 48 - 5 * z ^ 3 / 384))
      =O[𝓝 0] (fun z : ℂ => z ^ (4 + 1)) := by
    have hpoly := O_poly (m := 5) (c := -7 / 384) ((show Continuous fun z : ℂ =>
      (-7/384) + (-1/2048) * z ^ 2 + (5/49152) * z ^ 3 + (25/196608) * z ^ 4 +
      (49/393216) * z ^ 5 + (-49/786432) * z ^ 6 + (63/2097152) * z ^ 7 +
      (-105/8388608) * z ^ 8 + (275/100663296) * z ^ 9 + (-125/201326592) * z ^ 10 +
      (625/6442450944) * z ^ 11 by fun_prop).tendsto 0 |>.trans (by simp))
    have h1 := O_mul_bdd he1 hE
    refine ((h1.add he5).add hpoly).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    have e : Complex.exp (r z - 1) = Complex.exp (R z - 1) * Complex.exp (r z - R z) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e]
    simp only [R]
    ring
  refine (O_div_pow (k := 1) hN).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  field_simp
  ring

/-! ### From `O(zᵐ)` expansions to Taylor coefficients -/

/-- A polynomial `∑_{k<m} eₖ zᵏ` which is `O(zᵐ)` at `0` is zero. -/
theorem poly_O_zero {e : ℕ → ℂ} {m : ℕ}
    (h : (fun z => ∑ k ∈ Finset.range m, e k * z ^ k) =O[𝓝 0] (fun z : ℂ => z ^ m)) :
    ∀ k < m, e k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    set q : ℂ → ℂ := fun z => ∑ j ∈ Finset.range m, e j * z ^ (j - k)
    have hpq : ∀ z, ∑ j ∈ Finset.range m, e j * z ^ j = z ^ k * q z := by
      intro z
      simp only [q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases lt_or_ge j k with hjk | hjk
      · rw [ih j hjk (by omega)]; ring
      · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hjk]
    have hq0 : q 0 = e k := by
      simp only [q]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rcases lt_or_gt_of_ne hjk with h1 | h1
        · rw [ih j h1 (by omega)]; ring
        · rw [zero_pow (by omega)]; ring
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    have hqc : Tendsto q (𝓝[≠] 0) (𝓝 (e k)) := by
      rw [← hq0]; exact ((show Continuous q by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
    have hqO : q =O[𝓝[≠] 0] (fun z : ℂ => z ^ (m - k)) := by
      have h2 : (fun z => z ^ k * q z) =O[𝓝 0] (fun z : ℂ => z ^ ((m - k) + k)) := by
        rw [Nat.sub_add_cancel hk.le]
        exact h.congr' (Eventually.of_forall fun z => hpq z) EventuallyEq.rfl
      refine (O_div_pow h2).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      field_simp
    have hq0' : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
      refine hqO.trans_tendsto ?_
      have : Tendsto (fun z : ℂ => z ^ (m - k)) (𝓝 0) (𝓝 (0 ^ (m - k))) := (continuous_pow _).tendsto 0
      rw [zero_pow (by omega)] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hqc hq0'

/-- **Taylor coefficients from an `O(zᵐ)` expansion.** If `f` is differentiable near `0` and
`f(z) − ∑_{k<m} pₖ zᵏ = O(zᵐ)`, then `f⁽ᵏ⁾(0)/k! = pₖ` for `k < m`: the expansion gives the
beginning of the Taylor series. -/
theorem taylor_of_bigO {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) r, CDifferentiableAt f z) {p : ℕ → ℂ} {m : ℕ}
    (h : (fun z => f z - ∑ k ∈ Finset.range m, p k * z ^ k) =O[𝓝 0] (fun z : ℂ => z ^ m)) :
    ∀ k < m, iteratedDeriv k f 0 / k.factorial = p k := by
  set d : ℕ → ℂ := fun n => iteratedDeriv n f 0 / n.factorial
  have hsum : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n => d n * z ^ n) (f z) := fun z hz => by
    have := complex_analysis_taylor hf (c := 0) (z := z) (by simpa using hz)
    simpa [d] using this
  have hs : Summable (fun n => ‖d n‖ * (r / 2) ^ n) := by
    have := (hsum (r / 2 : ℝ) (by rw [norm_ofReal_nonneg (by positivity)]; linarith)).summable.norm
    refine this.congr fun n => ?_
    rw [norm_mul, norm_pow, norm_ofReal_nonneg (by positivity)]
  have hd := O_of_hasSum (by positivity) hs (fun z hz => hsum z (by linarith)) m
  have hdiff := h.sub hd
  have h0 := poly_O_zero (e := fun k => d k - p k) (m := m) (by
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    simp only [sub_mul, Finset.sum_sub_distrib]; ring)
  intro k hk
  exact sub_eq_zero.mp (h0 k hk)

/-- **Problem 9 (i), (iv), (vii) as Taylor coefficients.** The Taylor coefficients `f⁽ᵏ⁾(0)/k!`
of `tan z`, `log(1 − z²)` and `1/(z⁴ − 2z² + 3)` begin `0, 1, 0, 1/3, 0, 2/15, 0`;
`0, 0, −1, 0, −1/2, 0, −1/3, 0`; `1/3, 0, 2/9, 0, 1/27, 0`. -/
theorem problem9_taylor :
    (∀ k < 7, iteratedDeriv k (fun z => csinS z / ccosS z) 0 / (k.factorial : ℂ) =
      ([0, 1, 0, 1 / 3, 0, 2 / 15, 0] : List ℂ).getD k 0) ∧
    (∀ k < 8, iteratedDeriv k (fun z : ℂ => Complex.log (1 - z ^ 2)) 0 / (k.factorial : ℂ) =
      ([0, 0, -1, 0, -1 / 2, 0, -1 / 3, 0] : List ℂ).getD k 0) ∧
    (∀ k < 6, iteratedDeriv k (fun z : ℂ => 1 / (z ^ 4 - 2 * z ^ 2 + 3)) 0 / (k.factorial : ℂ) =
      ([1 / 3, 0, 2 / 9, 0, 1 / 27, 0] : List ℂ).getD k 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `cos ≠ 0` near `0`
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp cos_ne_near
    intro k hk
    refine taylor_of_bigO (f := fun z => csinS z / ccosS z) (p := fun k => ([0, 1, 0, 1 / 3, 0, 2 / 15, 0] : List ℂ).getD k 0) (m := 7) hr (fun z hz => ?_) ?_ k hk
    · have hd := (Complex.hasDerivAt_sin z).div (Complex.hasDerivAt_cos z) (hball z hz)
      rw [← csinS_eq, ← ccosS_eq] at hd
      exact ⟨_, cHasDeriv_iff.mpr hd⟩
    · refine problem9_i.congr' ?_ EventuallyEq.rfl
      filter_upwards with z
      simp [Finset.sum_range_succ]; ring
  · intro k hk
    refine taylor_of_bigO (f := fun z : ℂ => Complex.log (1 - z ^ 2)) (p := fun k => ([0, 0, -1, 0, -1 / 2, 0, -1 / 3, 0] : List ℂ).getD k 0) (m := 8) one_pos (fun z hz => ?_) ?_ k hk
    · rw [mem_ball_zero_iff] at hz
      refine ⟨_, cHasDeriv_iff.mpr (((hasDerivAt_id z).pow 2).const_sub 1 |>.clog ?_)⟩
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have : (z ^ 2).re ≤ ‖z‖ ^ 2 := by rw [← norm_pow]; exact Complex.re_le_norm _
      simp only [Pi.pow_apply, id_eq, Complex.sub_re, Complex.one_re]
      nlinarith [norm_nonneg z]
    · refine problem9_iv.congr' ?_ EventuallyEq.rfl
      filter_upwards with z
      simp [Finset.sum_range_succ]; ring
  · intro k hk
    refine taylor_of_bigO (f := fun z : ℂ => 1 / (z ^ 4 - 2 * z ^ 2 + 3)) (p := fun k => ([1 / 3, 0, 2 / 9, 0, 1 / 27, 0] : List ℂ).getD k 0) (m := 6) one_pos (fun z hz => ?_) ?_ k hk
    · rw [mem_ball_zero_iff] at hz
      have hne : z ^ 4 - 2 * z ^ 2 + 3 ≠ 0 := by
        intro h0
        have h1 : ‖(3 : ℂ)‖ ≤ ‖z ^ 4‖ + ‖2 * z ^ 2‖ := by
          rw [show (3 : ℂ) = -(z ^ 4 - 2 * z ^ 2) by linear_combination h0]
          rw [norm_neg]; exact (norm_sub_le _ _)
        rw [norm_pow, norm_mul, norm_pow, Complex.norm_ofNat] at h1
        norm_num at h1
        nlinarith [norm_nonneg z, pow_le_one₀ (norm_nonneg z) hz.le (n := 4),
          pow_le_one₀ (norm_nonneg z) hz.le (n := 2)]
      exact ⟨_, cHasDeriv_iff.mpr ((hasDerivAt_const z (1 : ℂ)).div ((show Differentiable ℂ
        (fun z : ℂ => z ^ 4 - 2 * z ^ 2 + 3) by fun_prop) z).hasDerivAt hne)⟩
    · refine problem9_vii.congr' ?_ EventuallyEq.rfl
      filter_upwards with z
      simp [Finset.sum_range_succ]; ring

end

end Chapter27
end Spivak
