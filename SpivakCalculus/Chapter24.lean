/-
# Spivak, *Calculus*, Chapter 24: Uniform Convergence and Power Series

**Conventions.** A sequence of functions is `f : ℕ → ℝ → ℝ` (`fₙ = f n`).  As in Chapter 23,
series are indexed from `1`: `∑_{n=1}^∞ fₙ` has partial sums `psum (fun i => f i x) n`.  A power
series `∑_{n=0}^∞ aₙ xⁿ` is the Chapter-23 series with `n`-th term `pst a x n = a_{n-1} x^{n-1}`
(`n ≥ 1`), and its sum is `psSum a x`.

* **Definitions.** `UnifLimOn f g A` (Spivak's ε–N definition of "`f` is the uniform limit of
  `{fₙ}` on `A`"), `PtwiseLimOn` (pointwise convergence), `UnifSumsTo` (uniform summability),
  `ContOn f A` (continuity on a set, relative to the set, so that "continuous on `[a, b]`" has
  Spivak's one-sided meaning at the end points) and `HasDerivOnIccAt` (derivative relative to
  `[a, b]`, one-sided at the end points).
* **The counterexamples** `xⁿ` (Figures 1, 6), the ramp `-1, nx, 1` (Figure 2), its smoothed
  version with `sin (nπx/2)` (Figure 3), the triangles of Figure 4 (`∫₀¹ fₙ = 1/2` but
  `∫₀¹ lim fₙ = 0`), `√(x² + 1/n²) → |x|` uniformly (Figure 8) and `sin(n²x)/n → 0` uniformly
  with `fₙ'(0) = n` (Figure 9).
* **Theorems 1, 2, 3** (integrals, continuity and derivatives of uniform limits), the
  **Corollary** for uniformly convergent series, **Theorem 4** (the Weierstrass M-test), the
  continuous function `∑ {10ⁿx}/10ⁿ` and **Theorem 5** (it is nowhere differentiable).
* **Power series.** Taylor series and remainders; the examples of convergence sets (`arctan`,
  `log (1 + x)`, `∑ n! xⁿ`); **Theorem 6** (uniform convergence on `[-a, a]` and term-by-term
  differentiation); sums and Cauchy products of power series; the recursion for `1/f`; the
  derivatives of `sin`, `cos`, `exp`, `arctan`, `log (1 + x)` via their series; higher derivatives
  `f⁽ᵏ⁾(0) = k! aₖ` (a convergent power series is the Taylor series of its sum); the remarks on
  the series of `log (1 + x)`, `arctan` and `1/(1 + x²)`.
-/
import SpivakCalculus.Chapter23ProblemsB
import SpivakCalculus.Chapter20Text
import SpivakCalculus.Chapter20Problems
import SpivakCalculus.Chapter14Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter24

open Set Filter Topology Chapter05 Chapter06 Chapter09 Chapter22 Chapter23

/-! ## Pointwise and uniform convergence -/

/-- **Definition.** `g` is the *uniform limit* of `{fₙ}` on `A`: for every `ε > 0` there is some
`N` such that for all `x` in `A`, if `n > N` then `|g(x) - fₙ(x)| < ε`. -/
def UnifLimOn (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n, N < n → |g x - f n x| < ε

/-- `{fₙ}` converges *pointwise* to `g` on `A`: `g(x) = lim fₙ(x)` for each `x` in `A`. -/
def PtwiseLimOn (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ x ∈ A, SeqLim (fun n => f n x) (g x)

/-- Continuity of `f` on the set `A` (relative to `A`); on `A = [a, b]` this is Spivak's
"continuous on `[a, b]`" (one-sided continuity at the end points). -/
def ContOn (f : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ x ∈ A, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ A, |y - x| < δ → |f y - f x| < ε

/-- `f` has derivative `d` at `x` relative to `[a, b]` (one-sided at the end points). -/
def HasDerivOnIccAt (f : ℝ → ℝ) (a b x d : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ → x + h ∈ Icc a b → |(f (x + h) - f x) / h - d| < ε

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : Set ℝ}

/-- Uniform convergence implies pointwise convergence. -/
theorem UnifLimOn.ptwise (h : UnifLimOn f g A) : PtwiseLimOn f g A := by
  intro x hx ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [abs_sub_comm]; exact hN x hx n hn⟩

/-- Spivak's uniform convergence is Mathlib's `TendstoUniformlyOn … atTop`. -/
theorem unifLimOn_iff : UnifLimOn f g A ↔ TendstoUniformlyOn f g atTop A := by
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [Real.dist_eq, eventually_atTop]
  constructor
  · rintro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun n hn x hx => hN x hx n (by omega)⟩
  · rintro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx n hn => hN n hn.le x hx⟩

/-- Pointwise convergence in Mathlib's language. -/
theorem ptwiseLimOn_iff : PtwiseLimOn f g A ↔ ∀ x ∈ A, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  simp only [PtwiseLimOn, seqLim_iff_tendsto]

/-- `ContOn` is Mathlib's `ContinuousOn`. -/
theorem contOn_iff {F : ℝ → ℝ} : ContOn F A ↔ ContinuousOn F A := by
  rw [Metric.continuousOn_iff]
  simp only [ContOn, Real.dist_eq]

/-- Spivak's (two-sided) `ContinuousOnIcc` implies continuity on `[a, b]` in the relative sense. -/
theorem contOn_of_continuousOnIcc {F : ℝ → ℝ} {a b : ℝ} (h : Chapter07.ContinuousOnIcc F a b) :
    ContOn F (Icc a b) := by
  rw [contOn_iff]
  exact fun x hx => (Bridge.to_continuousAt (h x hx)).continuousWithinAt

/-- At interior points, continuity relative to `[a, b]` is ordinary continuity. -/
theorem continuousAtPoint_of_contOn {F : ℝ → ℝ} {a b x : ℝ} (h : ContOn F (Icc a b))
    (hx : x ∈ Ioo a b) : ContinuousAtPoint F x := by
  rw [contOn_iff] at h
  exact Bridge.of_continuousAt ((h x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Continuity everywhere gives continuity on every set. -/
theorem contOn_of_continuous {F : ℝ → ℝ} (h : Continuous F) (A : Set ℝ) : ContOn F A :=
  contOn_iff.mpr h.continuousOn

/-- At interior points, the derivative relative to `[a, b]` is the ordinary derivative. -/
theorem hasDerivAtPoint_of_onIcc {F : ℝ → ℝ} {a b x d : ℝ} (h : HasDerivOnIccAt F a b x d)
    (hx : x ∈ Ioo a b) : HasDerivAtPoint F x d := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨min δ (min (x - a) (b - x)), lt_min hδ (lt_min (by linarith [hx.1]) (by linarith [hx.2])),
    fun h hh1 hh2 => ?_⟩
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have h1 := lt_of_lt_of_le hh2 (min_le_left _ _)
  have h2 := lt_of_lt_of_le hh2 ((min_le_right _ _).trans (min_le_left _ _))
  have h3 := lt_of_lt_of_le hh2 ((min_le_right _ _).trans (min_le_right _ _))
  simp only [sub_zero] at h1 h2 h3
  have := hd h hh0 h1 ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
  simpa using this

/-! ## The counterexamples -/

/-- Figure 1: `fₙ(x) = xⁿ` for `0 ≤ x ≤ 1`, `fₙ(x) = 1` for `x ≥ 1`. -/
noncomputable def powSeq (n : ℕ) (x : ℝ) : ℝ := if x ≤ 1 then x ^ n else 1

/-- The pointwise limit of `powSeq`: `0` on `[0, 1)`, `1` for `x ≥ 1`. -/
noncomputable def powLim (x : ℝ) : ℝ := if x < 1 then 0 else 1

/-- Each `fₙ = powSeq n` is continuous. -/
theorem powSeq_continuous (n : ℕ) : Continuous (powSeq n) := by
  unfold powSeq
  apply Continuous.if_le (continuous_pow n) continuous_const continuous_id continuous_const
  intro x hx; simp only [id] at hx; simp [hx]

/-- `lim xⁿ = 0` for `0 ≤ x < 1` and `= 1` for `x ≥ 1`. -/
theorem powSeq_ptwise : PtwiseLimOn powSeq powLim (Ici 0) := by
  intro x hx
  rcases lt_or_ge x 1 with h | h
  · have : SeqLim (fun n => x ^ n) 0 := lim_pow_small (by rw [abs_of_nonneg hx]; exact h)
    simpa [powSeq, powLim, h.le, h] using this
  · by_cases h1 : x = 1
    · subst h1; simpa [powSeq, powLim] using seqLim_const 1
    · have : 1 < x := lt_of_le_of_ne h (Ne.symm h1)
      simpa [powSeq, powLim, not_le.mpr this, not_lt.mpr h] using seqLim_const 1

/-- The limit function of Figure 1 is not continuous (at `1`). -/
theorem powLim_not_continuous : ¬ ContinuousAtPoint powLim 1 := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h (1 / 2) (by norm_num)
  have := hd (1 - δ / 2) (by rw [abs_of_neg (by linarith)]; linarith)
  simp [powLim, show 1 - δ / 2 < 1 by linarith] at this
  norm_num at this

/-- Figure 6: the convergence `xⁿ → powLim` is not uniform on `[0, ∞)`: every `fₙ` takes the value
`1/2`, while no value of `powLim` is within `1/4` of `1/2`. -/
theorem powSeq_not_unif : ¬ UnifLimOn powSeq powLim (Ici 0) := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 4) (by norm_num)
  set n := N + 1
  set x : ℝ := (1 / 2) ^ (1 / (n : ℝ)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxn : x ^ n = 1 / 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hx1 : x < 1 := by
    rw [hx]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have := hN x hx0 n (by omega)
  simp only [powSeq, powLim, hx1, hx1.le, if_true, hxn] at this
  norm_num [abs_of_neg] at this

/-- Figure 2: `fₙ(x) = -1` for `x ≤ -1/n`, `nx` for `|x| ≤ 1/n`, `1` for `x ≥ 1/n`. -/
noncomputable def rampSeq (n : ℕ) (x : ℝ) : ℝ := max (-1) (min 1 (n * x))

/-- The sign function, the pointwise limit of Figures 2 and 3. -/
noncomputable def sgn (x : ℝ) : ℝ := if x < 0 then -1 else if x = 0 then 0 else 1

/-- The formula for `rampSeq` agrees with Spivak's three cases. -/
theorem rampSeq_eq (n : ℕ) (hn : 0 < n) (x : ℝ) :
    rampSeq n x = if x ≤ -1 / n then -1 else if x ≤ 1 / n then n * x else 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rampSeq
  split_ifs with h1 h2
  · have : (n : ℝ) * x ≤ -1 := by rwa [le_div_iff₀ hn', mul_comm] at h1
    rw [min_eq_right (by linarith), max_eq_left this]
  · have h1' : -1 < (n : ℝ) * x := by
      push_neg at h1; rwa [div_lt_iff₀ hn', mul_comm] at h1
    have h2' : (n : ℝ) * x ≤ 1 := by rwa [le_div_iff₀ hn', mul_comm] at h2
    rw [min_eq_right h2', max_eq_right h1'.le]
  · have : 1 < (n : ℝ) * x := by push_neg at h2; rwa [div_lt_iff₀ hn', mul_comm] at h2
    rw [min_eq_left this.le]; norm_num

/-- Each `rampSeq n` is continuous. -/
theorem rampSeq_continuous (n : ℕ) : Continuous (rampSeq n) := by
  unfold rampSeq; fun_prop

/-- `lim fₙ(x) = -1, 0, 1` for `x < 0`, `x = 0`, `x > 0` (Figure 2). -/
theorem rampSeq_ptwise : PtwiseLimOn rampSeq sgn univ := by
  intro x _
  rcases lt_trichotomy x 0 with h | rfl | h
  · obtain ⟨N, hN⟩ := exists_nat_gt (-1 / x)
    rw [show sgn x = -1 by simp [sgn, h]]
    refine seqLim_congr N (fun n hn => ?_) (seqLim_const (-1))
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) * x ≤ -1 := by
      have := (div_lt_iff_of_neg h).mp (hN.trans hn'); linarith
    simp [rampSeq, sgn, h, min_eq_right (show (n:ℝ) * x ≤ 1 by linarith), max_eq_left this]
  · simpa [rampSeq, sgn] using seqLim_const 0
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    rw [show sgn x = 1 by simp [sgn, not_lt.mpr h.le, h.ne']]
    refine seqLim_congr N (fun n hn => ?_) (seqLim_const 1)
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have : 1 ≤ (n : ℝ) * x := by
      have := (div_lt_iff₀ h).mp (hN.trans hn'); linarith
    simp [rampSeq, sgn, not_lt.mpr h.le, h.ne', min_eq_left this]

/-- The sign function is not continuous at `0`. -/
theorem sgn_not_continuous : ¬ ContinuousAtPoint sgn 0 := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h (1 / 2) (by norm_num)
  have := hd (δ / 2) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
  simp [sgn, show ¬ δ / 2 < 0 by linarith, show δ / 2 ≠ 0 by positivity] at this
  norm_num at this

/-- The convergence of Figure 2 is not uniform on `ℝ`. -/
theorem rampSeq_not_unif : ¬ UnifLimOn rampSeq sgn univ := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 4) (by norm_num)
  set n := N + 1
  have hn : (0 : ℝ) < n := by positivity
  have := hN (1 / (2 * n)) trivial n (by omega)
  have e : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp
  simp only [rampSeq, sgn, e] at this
  rw [if_neg (by rw [not_lt]; positivity), if_neg (ne_of_gt (by positivity))] at this
  norm_num at this

/-- Figure 3: the smoothed ramp `-1`, `sin (nπx/2)`, `1`. -/
noncomputable def sinRamp (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ -1 / n then -1 else if x ≤ 1 / n then Real.sin (n * Real.pi * x / 2) else 1

/-- The pointwise limit of Figure 3 is again the sign function. -/
theorem sinRamp_ptwise : PtwiseLimOn sinRamp sgn univ := by
  intro x _
  rcases lt_trichotomy x 0 with h | rfl | h
  · obtain ⟨N, hN⟩ := exists_nat_gt (-1 / x)
    rw [show sgn x = -1 by simp [sgn, h]]
    refine seqLim_congr N (fun n hn => ?_) (seqLim_const (-1))
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith [(show (0:ℝ) ≤ N by positivity)]
    have : x ≤ -1 / n := by
      rw [le_div_iff₀ hn0]; have := (div_lt_iff_of_neg h).mp (hN.trans hn'); linarith
    simp [sinRamp, sgn, h, this]
  · rw [show sgn 0 = 0 by simp [sgn]]
    simp only [sinRamp]
    refine seqLim_congr 0 (fun n hn => ?_) (seqLim_const 0)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [if_neg (by rw [not_le]; exact div_neg_of_neg_of_pos (by norm_num) hn0),
      if_pos (by positivity)]
    simp
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    rw [show sgn x = 1 by simp [sgn, not_lt.mpr h.le, h.ne']]
    refine seqLim_congr N (fun n hn => ?_) (seqLim_const 1)
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith [(show (0:ℝ) ≤ N by positivity)]
    have h1 : 1 / n < x := by
      rw [div_lt_iff₀ hn0]; have := (div_lt_iff₀ h).mp (hN.trans hn'); linarith
    have h2 : ¬ x ≤ -1 / n := by
      rw [not_le]; exact lt_trans (div_neg_of_neg_of_pos (by norm_num) hn0) (by positivity)
    simp only [sinRamp, h2, not_le.mpr h1, if_false]

/-- Each function of Figure 3 is differentiable (`n ≥ 1`): at `±1/n` the one-sided derivatives
are `0 = (nπ/2) cos(±π/2)`. -/
theorem sinRamp_differentiable (n : ℕ) (hn : 1 ≤ n) (x : ℝ) : DifferentiableAtPoint (sinRamp n) x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `sinRamp n = s ∘ clamp` with `s(y) = sin (nπ y/2)` and `clamp` into `[-1/n, 1/n]`
  set c : ℝ := 1 / n with hc
  have hc0 : 0 < c := by positivity
  have hsc : Real.sin (n * Real.pi * c / 2) = 1 := by
    rw [hc, show (n : ℝ) * Real.pi * (1 / n) / 2 = Real.pi / 2 by field_simp]; simp
  have hsc' : Real.sin (n * Real.pi * (-c) / 2) = -1 := by
    rw [show (n : ℝ) * Real.pi * (-c) / 2 = -(n * Real.pi * c / 2) by ring, Real.sin_neg, hsc]
  have hsc'' : Real.sin (-(n * Real.pi * c) / 2) = -1 := by rw [← hsc']; ring_nf
  have hcos : Real.cos (n * Real.pi * c / 2) = 0 := by
    rw [hc, show (n : ℝ) * Real.pi * (1 / n) / 2 = Real.pi / 2 by field_simp]; simp
  have hcos' : Real.cos (n * Real.pi * (-c) / 2) = 0 := by
    rw [show (n : ℝ) * Real.pi * (-c) / 2 = -(n * Real.pi * c / 2) by ring, Real.cos_neg, hcos]
  have heq : sinRamp n = fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1 := by
    funext y; simp [sinRamp, hc, neg_div]
  rw [heq]
  -- the derivative of the middle piece
  have hmid : ∀ y, HasDerivAt (fun y => Real.sin (n * Real.pi * y / 2))
      (Real.cos (n * Real.pi * y / 2) * (n * Real.pi / 2)) y := fun y => by
    have := ((hasDerivAt_id y).const_mul (n * Real.pi / 2)).sin
    convert this using 1
    · funext z; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  rcases lt_trichotomy x (-c) with h1 | h1 | h1
  · refine ⟨0, Bridge.of_hasDerivAt ?_⟩
    apply (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h1] with y hy
    simp [le_of_lt (show y < -c from hy)]
  · subst h1
    refine ⟨0, Bridge.of_hasDerivAt ?_⟩
    have hL : HasDerivWithinAt (fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1)
        0 (Iic (-c)) (-c) := by
      apply (hasDerivWithinAt_const (-c) _ (-1 : ℝ)).congr (fun y hy => by simp [show y ≤ -c from hy])
      simp
    have hR : HasDerivWithinAt (fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1)
        0 (Ici (-c)) (-c) := by
      have h0 := (hmid (-c)).hasDerivWithinAt (s := Icc (-c) c)
      rw [hcos', zero_mul] at h0
      have h0' : HasDerivWithinAt (fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1)
          0 (Icc (-c) c) (-c) := by
        apply h0.congr (fun y hy => ?_) (by simp [hsc', hsc''])
        by_cases hy' : y ≤ -c
        · have : y = -c := le_antisymm hy' hy.1
          subst this; simp [hsc', hsc'']
        · simp [hy', hy.2]
      exact h0'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rcases lt_trichotomy x c with h2 | h2 | h2
    · refine ⟨_, Bridge.of_hasDerivAt ((hmid x).congr_of_eventuallyEq ?_)⟩
      filter_upwards [Ioo_mem_nhds h1 h2] with y hy
      simp [not_le.mpr hy.1, hy.2.le]
    · subst h2
      refine ⟨0, Bridge.of_hasDerivAt ?_⟩
      have hR : HasDerivWithinAt (fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1)
          0 (Ici c) c := by
        apply (hasDerivWithinAt_const c _ (1 : ℝ)).congr (fun y hy => ?_) (by simp [hsc]; intro; linarith)
        by_cases hy' : y ≤ c
        · have : y = c := le_antisymm hy' hy
          subst this; simp [hsc]; intro; linarith
        · simp [hy', show ¬ y ≤ -c by intro h; linarith [show c ≤ y from hy]]
      have hL : HasDerivWithinAt (fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1)
          0 (Iic c) c := by
        have h0 := (hmid c).hasDerivWithinAt (s := Icc (-c) c)
        rw [hcos, zero_mul] at h0
        have h0' : HasDerivWithinAt (fun y => if y ≤ -c then -1 else if y ≤ c then Real.sin (n * Real.pi * y / 2) else 1)
            0 (Icc (-c) c) c := by
          apply h0.congr (fun y hy => ?_) (by simp [show ¬ c ≤ -c by linarith])
          by_cases hy' : y ≤ -c
          · have : y = -c := le_antisymm hy' hy.1
            subst this; simp [hsc', hsc'']
          · simp [hy', hy.2]
        exact h0'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
      have := hL.union hR
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · refine ⟨0, Bridge.of_hasDerivAt ?_⟩
      apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h2] with y hy
      simp [not_le.mpr (show c < y from hy), show ¬ y ≤ -c by intro h; linarith [show c < y from hy]]

/-- The convergence of Figure 3 is not uniform on `ℝ` (`fₙ(1/(3n)) = sin(π/6) = 1/2`). -/
theorem sinRamp_not_unif : ¬ UnifLimOn sinRamp sgn univ := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 4) (by norm_num)
  set n := N + 1
  have hn : (0 : ℝ) < n := by positivity
  have := hN (1 / (3 * n)) trivial n (by omega)
  have e : (n : ℝ) * Real.pi * (1 / (3 * n)) / 2 = Real.pi / 6 := by field_simp; ring
  have h1 : ¬ (1 / (3 * (n : ℝ)) ≤ -1 / n) := by
    rw [not_le]; exact lt_trans (div_neg_of_neg_of_pos (by norm_num) hn) (by positivity)
  have h2 : 1 / (3 * (n : ℝ)) ≤ 1 / n := by
    apply one_div_le_one_div_of_le hn; linarith
  simp only [sinRamp, sgn, h1, h2, if_false, if_true, e, Real.sin_pi_div_six] at this
  rw [if_neg (by rw [not_lt]; positivity), if_neg (ne_of_gt (by positivity))] at this
  norm_num at this

/-- Figure 4: the triangle of altitude `n` over `[0, 1/n]` (for `x ≤ 0` and `x ≥ 1/n` it is `0`). -/
noncomputable def tri (n : ℕ) (x : ℝ) : ℝ := max 0 (min (2 * n ^ 2 * x) (2 * n - 2 * n ^ 2 * x))

/-- `tri` agrees with Spivak's three formulas on `[0, 1]` (for `n ≥ 1`). -/
theorem tri_eq (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    tri n x = if x ≤ 1 / (2 * n) then 2 * n ^ 2 * x
      else if x ≤ 1 / n then 2 * n - 2 * n ^ 2 * x else 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold tri
  split_ifs with h1 h2
  · have : 2 * (n : ℝ) ^ 2 * x ≤ 2 * n - 2 * n ^ 2 * x := by
      rw [le_div_iff₀ (by positivity)] at h1; nlinarith
    rw [min_eq_left this, max_eq_right (by have := hx.1; positivity)]
  · have h1' : 2 * (n : ℝ) - 2 * n ^ 2 * x ≤ 2 * n ^ 2 * x := by
      push_neg at h1; rw [div_lt_iff₀ (by positivity)] at h1; nlinarith
    have h2' : 0 ≤ 2 * (n : ℝ) - 2 * n ^ 2 * x := by
      rw [le_div_iff₀ hn0] at h2; nlinarith
    rw [min_eq_right h1', max_eq_right h2']
  · push_neg at h1 h2
    rw [div_lt_iff₀ hn0] at h2
    apply max_eq_left
    apply (min_le_right _ _).trans; nlinarith

theorem tri_continuous (n : ℕ) : Continuous (tri n) := by unfold tri; fun_prop

/-- `lim fₙ(x) = 0` for every `x` in `[0, 1]` (Figure 4). -/
theorem tri_ptwise : PtwiseLimOn tri (fun _ => 0) (Icc 0 1) := by
  intro x hx
  rcases hx.1.lt_or_eq with h | h
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    refine seqLim_congr N (fun n hn => ?_) (seqLim_const 0)
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have : 1 ≤ (n : ℝ) * x := by have := (div_lt_iff₀ h).mp (hN.trans hn'); linarith
    unfold tri
    rw [max_eq_left]
    apply (min_le_right _ _).trans; nlinarith
  · subst h; simpa [tri] using seqLim_const 0

open MeasureTheory in
/-- `∫₀¹ fₙ = 1/2` for the triangles of Figure 4 (`n ≥ 1`). -/
theorem tri_integral (n : ℕ) (hn : 1 ≤ n) : Chapter13.integral (tri n) 0 1 = 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_eq_of_continuous (tri_continuous n)]
  have hc := (tri_continuous n)
  have ii : ∀ a b : ℝ, IntervalIntegrable (tri n) volume a b := fun a b => hc.intervalIntegrable a b
  have hA : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  have hB : 1 / (2 * (n : ℝ)) ≤ 1 / n := one_div_le_one_div_of_le hn0 (by linarith)
  have hC : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 (1 / (2 * n))) (ii _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (1 / (2 * n)) (1 / n)) (ii _ 1)]
  have e1 : ∫ x in (0:ℝ)..1 / (2 * n), tri n x = ∫ x in (0:ℝ)..1 / (2 * n), 2 * n ^ 2 * x := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hA] at hx
    rw [tri_eq n hn x ⟨hx.1, hx.2.trans (hB.trans hC)⟩, if_pos hx.2]
  have e2 : ∫ x in 1 / (2 * (n:ℝ))..1 / n, tri n x = ∫ x in 1 / (2 * (n:ℝ))..1 / n, (2 * n - 2 * n ^ 2 * x) := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hB] at hx
    rw [tri_eq n hn x ⟨hA.trans hx.1, hx.2.trans hC⟩]
    by_cases h : x ≤ 1 / (2 * n)
    · have : x = 1 / (2 * n) := le_antisymm h hx.1
      rw [if_pos h, this]; field_simp; ring
    · rw [if_neg h, if_pos hx.2]
  have e3 : ∫ x in 1 / (n:ℝ)..1, tri n x = ∫ x in 1 / (n:ℝ)..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le hC] at hx
    rw [tri_eq n hn x ⟨hA.trans (hB.trans hx.1), hx.2⟩]
    by_cases h : x ≤ 1 / n
    · have : x = 1 / n := le_antisymm h hx.1
      rw [this, if_neg (not_le.mpr (by rw [one_div_lt_one_div (by positivity) hn0]; linarith)),
        if_pos le_rfl]; field_simp; ring
    · rw [if_neg (fun h' => h (h'.trans hB)), if_neg h]
  rw [e1, e2, e3, intervalIntegral.integral_sub (f := fun _ => 2 * (n:ℝ)) (g := fun x => 2 * (n:ℝ) ^ 2 * x)
    intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
  have k : ∀ a b : ℝ, ∫ x in a..b, 2 * (n:ℝ) ^ 2 * x = 2 * n ^ 2 * ((b ^ 2 - a ^ 2) / 2) :=
    fun a b => by rw [intervalIntegral.integral_const_mul, integral_id]
  rw [k, k]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero]
  field_simp
  ring

/-- `∫₀¹ lim fₙ = ∫₀¹ 0 = 0 ≠ 1/2 = lim ∫₀¹ fₙ`: the integral of the limit is not the limit of the
integrals (Figure 4). -/
theorem tri_integral_lim :
    Chapter13.integral (fun _ => (0 : ℝ)) 0 1 = 0 ∧
      SeqLim (fun n => Chapter13.integral (tri n) 0 1) (1 / 2) ∧
      Chapter13.integral (fun _ => (0 : ℝ)) 0 1 ≠ 1 / 2 := by
  have h0 : Chapter13.integral (fun _ => (0 : ℝ)) 0 1 = 0 := by
    rw [(Chapter13.integral_const (by norm_num : (0:ℝ) < 1) 0).2]; ring
  refine ⟨h0, seqLim_congr 0 (fun n hn => (tri_integral n hn).symm) (seqLim_const _), by
    rw [h0]; norm_num⟩

/-- The triangles do not converge uniformly on `[0, 1]`: `fₙ(1/(2n)) = n`. -/
theorem tri_not_unif : ¬ UnifLimOn tri (fun _ => 0) (Icc 0 1) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  set n := N + 1
  have hn : (1 : ℝ) ≤ n := by simp [n]
  have hx : 1 / (2 * (n : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have := hN _ hx n (by omega)
  rw [tri_eq n (by omega) _ hx, if_pos le_rfl] at this
  have e : 2 * (n : ℝ) ^ 2 * (1 / (2 * n)) = n := by field_simp
  rw [e, zero_sub, abs_neg, abs_of_pos (by linarith)] at this
  linarith

/-- Figure 8: the differentiable functions `√(x² + 1/n²)` converge uniformly (on `ℝ`) to `|x|`,
which is not differentiable at `0`. -/
theorem sqrt_to_abs :
    (∀ n : ℕ, 1 ≤ n → ∀ x, DifferentiableAtPoint (fun x => Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2)) x) ∧
      UnifLimOn (fun n x => Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2)) (fun x => |x|) univ ∧
      ¬ DifferentiableAtPoint (fun x => |x|) 0 := by
  refine ⟨fun n hn x => ?_, fun ε hε => ?_, abs_not_differentiable⟩
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos : 0 < x ^ 2 + 1 / (n : ℝ) ^ 2 := by positivity
    have := (((hasDerivAt_pow 2 x).add_const (1 / (n : ℝ) ^ 2)).sqrt hpos.ne')
    exact ⟨_, Bridge.of_hasDerivAt this⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun x _ n hn => ?_⟩
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hn0 : (0 : ℝ) < n := lt_trans hN0 hn'
    have hle : |x| ≤ Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by have : (0:ℝ) ≤ 1 / (n:ℝ) ^ 2 := by positivity
                                  linarith)
    have hup : Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2) ≤ |x| + 1 / n := by
      have e : (|x| + 1 / (n : ℝ)) ^ 2 = x ^ 2 + 1 / (n : ℝ) ^ 2 + 2 * |x| * (1 / n) := by
        rw [add_sq, sq_abs, one_div_pow]; ring
      have : x ^ 2 + 1 / (n : ℝ) ^ 2 ≤ (|x| + 1 / n) ^ 2 := by
        rw [e]; have : 0 ≤ 2 * |x| * (1 / (n : ℝ)) := by positivity
        linarith
      calc Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2) ≤ Real.sqrt ((|x| + 1 / n) ^ 2) := Real.sqrt_le_sqrt this
        _ = |x| + 1 / n := Real.sqrt_sq (by positivity)
    have h1n : 1 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hε] at hN; nlinarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

/-- Figure 9: `fₙ(x) = sin(n²x)/n` converges uniformly to `0`, `fₙ'(x) = n cos(n²x)`, and
`lim fₙ'(0) = lim n` does not exist. -/
theorem sin_n2x :
    UnifLimOn (fun n x => Real.sin ((n : ℝ) ^ 2 * x) / n) (fun _ => 0) univ ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x, HasDerivAtPoint (fun x => Real.sin ((n : ℝ) ^ 2 * x) / n) x
        (n * Real.cos ((n : ℝ) ^ 2 * x))) ∧
      ¬ Converges (fun n : ℕ => (n : ℝ) * Real.cos ((n : ℝ) ^ 2 * 0)) := by
  refine ⟨fun ε hε => ?_, fun n hn x => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun x _ n hn => ?_⟩
    have hn' : (N : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := lt_trans (lt_trans (by positivity) hN) hn'
    rw [zero_sub, abs_neg, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith [Real.abs_sin_le_one ((n : ℝ) ^ 2 * x)]
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    apply Bridge.of_hasDerivAt
    have := (((hasDerivAt_id' x).const_mul ((n : ℝ) ^ 2)).sin).div_const (n : ℝ)
    exact this.congr_deriv (by field_simp)
  · rintro ⟨l, hl⟩
    obtain ⟨M, hM⟩ := seqLim_bdd hl
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have := hM k
    simp only [mul_zero, Real.cos_zero, mul_one, Nat.abs_cast] at this
    linarith

/-! ## Theorems 1–3 -/

/-- **Theorem 1.** If each `fₙ` is integrable on `[a, b]` and `{fₙ}` converges uniformly on
`[a, b]` to an integrable `f`, then `∫ₐᵇ f = lim ∫ₐᵇ fₙ`. -/
theorem theorem1 {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ n, Chapter13.Integrable (f n) a b) (hF : Chapter13.Integrable F a b)
    (hu : UnifLimOn f F (Icc a b)) :
    SeqLim (fun n => Chapter13.integral (f n) a b) (Chapter13.integral F a b) := by
  intro ε hε
  have hba : 0 < b - a := by linarith
  obtain ⟨N, hN⟩ := hu (ε / (2 * (b - a))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hd := Chapter13.integrable_sub_fun hab hF (hf n)
  have he := Chapter13.integral_sub_fun hab hF (hf n)
  have hb := Chapter13.theorem7 (m := -(ε / (2 * (b - a)))) (M := ε / (2 * (b - a))) hab hd
    (fun x hx => by have := hN x hx n hn; rw [abs_lt] at this; linarith)
    (fun x hx => by have := hN x hx n hn; rw [abs_lt] at this; linarith)
  have e : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
  have e' : -(ε / (2 * (b - a))) * (b - a) = -(ε / 2) := by rw [neg_mul, e]
  rw [he, e, e'] at hb
  rw [abs_lt]; constructor <;> linarith [hb.1, hb.2]

/-- **Theorem 2** (on any set `A`, in particular on `[a, b]`): a uniform limit of continuous
functions is continuous (the `ε/3`-argument). -/
theorem theorem2 {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {A : Set ℝ} (hc : ∀ n, ContOn (f n) A)
    (hu : UnifLimOn f F A) : ContOn F A := by
  intro x hx ε hε
  obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := hc (N + 1) x hx (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  have h1 := hN x hx (N + 1) (by omega)
  have h2 := hN y hy (N + 1) (by omega)
  have h3 := hd y hy hyx
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Theorem 2** for `[a, b]` with Spivak's (two-sided) `ContinuousOnIcc` hypothesis: the limit is
continuous on `[a, b]` (one-sided at the end points) and continuous at every interior point. -/
theorem theorem2_Icc {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hc : ∀ n, Chapter07.ContinuousOnIcc (f n) a b) (hu : UnifLimOn f F (Icc a b)) :
    ContOn F (Icc a b) ∧ ∀ x ∈ Ioo a b, ContinuousAtPoint F x := by
  have h := theorem2 (fun n => contOn_of_continuousOnIcc (hc n)) hu
  exact ⟨h, fun x hx => continuousAtPoint_of_contOn h hx⟩

/-- **Theorem 3.** Suppose each `fₙ` is differentiable on `[a, b]` with derivative `fₙ'`, that
`{fₙ}` converges pointwise to `f` on `[a, b]`, and that `{fₙ'}` converges uniformly on `[a, b]` to a
continuous function `g`.  Then `f' = g` on `[a, b]` (one-sided at the end points).  (Spivak's
extra hypothesis that the `fₙ'` are integrable is not needed for this proof, which uses the Mean
Value Theorem in place of the Fundamental Theorem of Calculus.) -/
theorem theorem3 {f f' : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAtPoint (f n) x (f' n x))
    (hf : PtwiseLimOn f F (Icc a b)) (hu : UnifLimOn f' G (Icc a b)) (hG : ContOn G (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivOnIccAt F a b x (G x) := by
  intro x hx ε hε
  obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hGd⟩ := hG x hx (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun h hh0 hhδ hxh => ?_⟩
  have hcont : ∀ n, ∀ y ∈ Icc a b, ContinuousAt (f n) y := fun n y hy =>
    (Bridge.to_hasDerivAt (hd n y hy)).continuousAt
  have key : ∀ n, N < n → |(f n (x + h) - f n x) / h - G x| ≤ 2 * ε / 3 := by
    intro n hn
    obtain ⟨ξ, hξ, hξx, hξeq⟩ : ∃ ξ ∈ Icc a b, |ξ - x| < δ ∧ (f n (x + h) - f n x) / h = f' n ξ := by
      rcases lt_or_gt_of_ne hh0 with hneg | hpos
      · have hlt : x + h < x := by linarith
        have hsub : Icc (x + h) x ⊆ Icc a b := Icc_subset_Icc hxh.1 hx.2
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (f n) (f' n) hlt
          (fun y hy => (hcont n y (hsub hy)).continuousWithinAt)
          (fun y hy => Bridge.to_hasDerivAt (hd n y (hsub (Ioo_subset_Icc_self hy))))
        refine ⟨c, hsub (Ioo_subset_Icc_self hc), ?_, ?_⟩
        · rw [abs_lt]; rw [abs_of_neg hneg] at hhδ; constructor <;> linarith [hc.1, hc.2]
        · rw [hceq, show x - (x + h) = -h by ring]; field_simp; ring
      · have hlt : x < x + h := by linarith
        have hsub : Icc x (x + h) ⊆ Icc a b := Icc_subset_Icc hx.1 hxh.2
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (f n) (f' n) hlt
          (fun y hy => (hcont n y (hsub hy)).continuousWithinAt)
          (fun y hy => Bridge.to_hasDerivAt (hd n y (hsub (Ioo_subset_Icc_self hy))))
        refine ⟨c, hsub (Ioo_subset_Icc_self hc), ?_, ?_⟩
        · rw [abs_lt]; rw [abs_of_pos hpos] at hhδ; constructor <;> linarith [hc.1, hc.2]
        · rw [hceq, show x + h - x = h by ring]
    rw [hξeq]
    have h1 := hN ξ hξ n hn
    have h2 := hGd ξ hξ hξx
    rw [abs_lt] at h1 h2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hq : Tendsto (fun n => (f n (x + h) - f n x) / h) atTop (𝓝 ((F (x + h) - F x) / h)) :=
    ((seqLim_iff_tendsto.mp (hf _ hxh)).sub (seqLim_iff_tendsto.mp (hf x hx))).div_const h
  have := le_of_tendsto ((hq.sub_const (G x)).abs)
    (eventually_atTop.mpr ⟨N + 1, fun n hn => key n (by omega)⟩)
  linarith

/-- **Theorem 3** at interior points: `f'(x) = g(x) = lim fₙ'(x)` for `x ∈ (a, b)`. -/
theorem theorem3' {f f' : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAtPoint (f n) x (f' n x))
    (hf : PtwiseLimOn f F (Icc a b)) (hu : UnifLimOn f' G (Icc a b)) (hG : ContOn G (Icc a b)) :
    ∀ x ∈ Ioo a b, HasDerivAtPoint F x (G x) ∧ SeqLim (fun n => f' n x) (G x) :=
  fun x hx => ⟨hasDerivAtPoint_of_onIcc (theorem3 hd hf hu hG x (Ioo_subset_Icc_self hx)) hx,
    hu.ptwise x (Ioo_subset_Icc_self hx)⟩

/-! ## Uniformly convergent series -/

/-- **Definition.** `∑ fₙ` *converges uniformly* (`{fₙ}` is uniformly summable) to `F` on `A`:
the partial sums `f₁ + ⋯ + fₙ` converge uniformly to `F` on `A`. -/
def UnifSumsTo (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (A : Set ℝ) : Prop :=
  UnifLimOn (fun n x => psum (fun i => f i x) n) F A

theorem contOn_psum {f : ℕ → ℝ → ℝ} {A : Set ℝ} (hc : ∀ n, ContOn (f n) A) (n : ℕ) :
    ContOn (fun x => psum (fun i => f i x) n) A := by
  rw [contOn_iff]
  simp only [psum]
  exact continuousOn_finset_sum _ fun i _ => contOn_iff.mp (hc i)

theorem integrable_psum {f : ℕ → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ n, Chapter13.Integrable (f n) a b) (n : ℕ) :
    Chapter13.Integrable (fun x => psum (fun i => f i x) n) a b ∧
      Chapter13.integral (fun x => psum (fun i => f i x) n) a b =
        psum (fun i => Chapter13.integral (f i) a b) n := by
  induction n with
  | zero =>
    have := Chapter13.integral_const hab 0
    simp only [psum, Finset.Icc_self, Finset.sum_empty, show Finset.Icc 1 0 = ∅ from rfl]
    exact ⟨this.1, by rw [this.2]; ring⟩
  | succ k ih =>
    have e : (fun x => psum (fun i => f i x) (k + 1)) =
        fun x => psum (fun i => f i x) k + f (k + 1) x := by
      funext x; rw [psum_succ]
    rw [e, psum_succ]
    have := Chapter13.theorem5 hab ih.1 (hf (k + 1))
    exact ⟨this.1, by rw [this.2, ih.2]⟩

theorem hasDeriv_psum {f f' : ℕ → ℝ → ℝ} {x : ℝ}
    (hd : ∀ n, HasDerivAtPoint (f n) x (f' n x)) (n : ℕ) :
    HasDerivAtPoint (fun x => psum (fun i => f i x) n) x (psum (fun i => f' i x) n) := by
  apply Bridge.of_hasDerivAt
  simp only [psum]
  exact HasDerivAt.fun_sum fun i _ => Bridge.to_hasDerivAt (hd i)

/-- **Corollary (1).** If `∑ fₙ` converges uniformly to `f` on `A` (e.g. `[a, b]`) and each `fₙ`
is continuous on `A`, then `f` is continuous on `A`. -/
theorem corollary_1 {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {A : Set ℝ} (hc : ∀ n, ContOn (f n) A)
    (hu : UnifSumsTo f F A) : ContOn F A :=
  theorem2 (contOn_psum hc) hu

/-- **Corollary (2).** If `∑ fₙ` converges uniformly to `f` on `[a, b]` and `f` and each `fₙ` are
integrable on `[a, b]`, then `∫ₐᵇ f = ∑ ∫ₐᵇ fₙ`. -/
theorem corollary_2 {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ n, Chapter13.Integrable (f n) a b) (hF : Chapter13.Integrable F a b)
    (hu : UnifSumsTo f F (Icc a b)) :
    SumsTo (fun n => Chapter13.integral (f n) a b) (Chapter13.integral F a b) := by
  have := theorem1 hab (fun n => (integrable_psum hab hf n).1) hF hu
  unfold SumsTo
  simpa only [(integrable_psum hab hf _).2] using this

/-- **Corollary (3).** If `∑ fₙ` converges pointwise to `f` on `[a, b]`, each `fₙ` has derivative
`fₙ'` on `[a, b]`, and `∑ fₙ'` converges uniformly on `[a, b]` to a continuous function `g`, then
`f'(x) = ∑ fₙ'(x) = g(x)` on `[a, b]` (one-sided at the end points). -/
theorem corollary_3 {f f' : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAtPoint (f n) x (f' n x))
    (hf : ∀ x ∈ Icc a b, SumsTo (fun n => f n x) (F x))
    (hu : UnifSumsTo f' G (Icc a b)) (hG : ContOn G (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivOnIccAt F a b x (G x) ∧ SumsTo (fun n => f' n x) (G x) := by
  intro x hx
  refine ⟨theorem3 (f := fun n x => psum (fun i => f i x) n)
    (f' := fun n x => psum (fun i => f' i x) n)
    (fun n y hy => hasDeriv_psum (fun i => hd i y hy) n) hf hu hG x hx, hu.ptwise x hx⟩

/-! ## Theorem 4: the Weierstrass M-test -/

/-- **Theorem 4 (the Weierstrass M-test).** If `|fₙ(x)| ≤ Mₙ` for all `x` in `A` and `∑ Mₙ`
converges, then for each `x` in `A` the series `∑ fₙ(x)` converges absolutely, and `∑ fₙ`
converges uniformly on `A` to `f(x) = ∑ fₙ(x)`. -/
theorem theorem4 {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {A : Set ℝ} (hM : ∀ n ≥ 1, ∀ x ∈ A, |f n x| ≤ M n)
    (hs : IsSummable M) :
    (∀ x ∈ A, AbsSummable (fun n => f n x)) ∧ UnifSumsTo f (fun x => ssum (fun n => f n x)) A := by
  have habs : ∀ x ∈ A, AbsSummable (fun n => f n x) := fun x hx =>
    Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun n hn => hM n hn x hx) hs
  refine ⟨habs, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := sumsTo_ssum hs ε hε
  refine ⟨N, fun x hx n hn => ?_⟩
  have hS := seqLim_iff_tendsto.mp (sumsTo_ssum (theorem5 (habs x hx)))
  have hMS := seqLim_iff_tendsto.mp (sumsTo_ssum hs)
  have tail : ∀ m, n ≤ m → |psum (fun i => f i x) m - psum (fun i => f i x) n| ≤
      psum M m - psum M n := by
    intro m hm
    rw [psum_sub hm, psum_sub hm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
      hM i (by simp at hi; omega) x hx)
  have := le_of_tendsto_of_tendsto ((hS.sub_const _).abs) (hMS.sub_const _)
    (eventually_atTop.mpr ⟨n, tail⟩)
  have h2 := hN n hn
  rw [abs_lt] at h2
  show |ssum (fun n => f n x) - psum (fun i => f i x) n| < ε
  linarith

/-! ## The function `∑ {10ⁿx}/10ⁿ` and Theorem 5 -/

/-- `{x}`, the distance from `x` to the nearest integer (Figure 10). -/
noncomputable def dnear (x : ℝ) : ℝ := |x - round x|

theorem dnear_nonneg (x : ℝ) : 0 ≤ dnear x := abs_nonneg _

theorem dnear_le (x : ℝ) (z : ℤ) : dnear x ≤ |x - z| := round_le x z

theorem dnear_le_half (x : ℝ) : dnear x ≤ 1 / 2 := abs_sub_round x

/-- `{x + z} = {x}` for an integer `z`. -/
theorem dnear_add_int (x : ℝ) (z : ℤ) : dnear (x + z) = dnear x := by
  simp only [dnear, round_add_intCast, Int.cast_add]; ring_nf

theorem int_one_le_abs {a : ℤ} (h : a ≠ 0) : (1 : ℝ) ≤ |(a : ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h

/-- If `|x - z| ≤ 1/2` for an integer `z`, then `{x} = |x - z|`. -/
theorem dnear_eq (x : ℝ) (z : ℤ) (h : |x - z| ≤ 1 / 2) : dnear x = |x - z| := by
  refine le_antisymm (dnear_le x z) ?_
  by_cases hz : round x = z
  · simp [dnear, hz]
  · have h1 : (1 : ℝ) ≤ |((round x - z : ℤ) : ℝ)| := int_one_le_abs (sub_ne_zero.mpr hz)
    have tri : |((round x - z : ℤ) : ℝ)| ≤ |x - z| + |x - round x| := by
      calc |((round x - z : ℤ) : ℝ)| = |(x - z) - (x - round x)| := by push_cast; ring_nf
        _ ≤ |x - z| + |x - round x| := abs_sub _ _
    unfold dnear; linarith

/-- `{·}` is `1`-Lipschitz. -/
theorem dnear_lipschitz (x y : ℝ) : |dnear x - dnear y| ≤ |x - y| := by
  have h1 : dnear x ≤ |x - y| + dnear y := by
    calc dnear x ≤ |x - round y| := dnear_le x (round y)
      _ = |(x - y) + (y - round y)| := by ring_nf
      _ ≤ |x - y| + dnear y := abs_add_le _ _
  have h2 : dnear y ≤ |x - y| + dnear x := by
    calc dnear y ≤ |y - round x| := dnear_le y (round x)
      _ = |(y - x) + (x - round x)| := by ring_nf
      _ ≤ |y - x| + dnear x := abs_add_le _ _
      _ = |x - y| + dnear x := by rw [abs_sub_comm]
  rw [abs_le]; constructor <;> linarith

theorem dnear_continuous : Continuous dnear :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact dnear_lipschitz x y).continuous

/-- On each half-integer cell `[j/2, (j+1)/2]`, `{·}` has slope `±1`. -/
theorem dnear_cell (j : ℤ) {x y : ℝ} (hx : x ∈ Icc ((j : ℝ) / 2) ((j + 1) / 2))
    (hy : y ∈ Icc ((j : ℝ) / 2) ((j + 1) / 2)) : |dnear x - dnear y| = |x - y| := by
  rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
  · push_cast at hx hy
    have ex : dnear x = x - i := by
      rw [dnear_eq x i (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]),
        abs_of_nonneg (by linarith [hx.1])]
    have ey : dnear y = y - i := by
      rw [dnear_eq y i (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]),
        abs_of_nonneg (by linarith [hy.1])]
    rw [ex, ey]; ring_nf
  · push_cast at hx hy
    have ex : dnear x = (i + 1) - x := by
      rw [dnear_eq x (i + 1) (by push_cast; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]),
        abs_of_nonpos (by push_cast; linarith [hx.2])]; push_cast; ring
    have ey : dnear y = (i + 1) - y := by
      rw [dnear_eq y (i + 1) (by push_cast; rw [abs_le]; constructor <;> linarith [hy.1, hy.2]),
        abs_of_nonpos (by push_cast; linarith [hy.2])]; push_cast; ring
    rw [ex, ey, abs_sub_comm x y]; ring_nf

/-- The terms `fₙ(x) = {10ⁿx}/10ⁿ`. -/
noncomputable def wTerm (n : ℕ) (x : ℝ) : ℝ := dnear (10 ^ n * x) / 10 ^ n

/-- The function `f(x) = ∑_{n=1}^∞ {10ⁿx}/10ⁿ` of Theorem 5. -/
noncomputable def fW (x : ℝ) : ℝ := ssum (fun n => wTerm n x)

theorem wTerm_bound (n : ℕ) (x : ℝ) : |wTerm n x| ≤ (1 / 10) ^ n := by
  unfold wTerm
  rw [abs_div, abs_of_nonneg (dnear_nonneg _), abs_of_pos (by positivity), one_div_pow,
    div_le_div_iff_of_pos_right (by positivity)]
  linarith [dnear_le_half (10 ^ n * x)]

theorem geom_tenth : IsSummable (fun n : ℕ => (1 / 10 : ℝ) ^ n) :=
  (geometric' (by rw [abs_of_pos (by norm_num)]; norm_num)).isSummable

/-- By the M-test (`|fₙ| ≤ 1/10ⁿ`), `∑ {10ⁿx}/10ⁿ` converges uniformly on `ℝ`. -/
theorem fW_unif : (∀ x, AbsSummable (fun n => wTerm n x)) ∧ UnifSumsTo wTerm fW univ := by
  have := theorem4 (A := univ) (fun n _ x _ => wTerm_bound n x) geom_tenth
  exact ⟨fun x => this.1 x trivial, this.2⟩

/-- The function `f(x) = ∑ {10ⁿx}/10ⁿ` is continuous everywhere (by the Corollary). -/
theorem fW_continuous : ∀ x, ContinuousAtPoint fW x := by
  have h := corollary_1 (fun n => contOn_of_continuous (by
    unfold wTerm; exact (dnear_continuous.comp (continuous_const.mul continuous_id)).div_const _) univ)
    fW_unif.2
  rw [contOn_iff, continuousOn_univ] at h
  exact fun x => Bridge.of_continuousAt h.continuousAt

/-- The sign chosen by Spivak's rule: `-1` if the `m`-th decimal digit of `a` is `4` or `9`
(i.e. `⌊10ᵐa⌋ + 1 ≡ 0 (mod 5)`), else `+1`. -/
noncomputable def wSign (a : ℝ) (m : ℕ) : ℝ := if (⌊(10 : ℝ) ^ m * a⌋ + 1) % 5 = 0 then -1 else 1

/-- Spivak's `hₘ = ±10⁻ᵐ`. -/
noncomputable def wStep (a : ℝ) (m : ℕ) : ℝ := wSign a m / 10 ^ m

theorem wSign_cases (a : ℝ) (m : ℕ) : wSign a m = 1 ∨ wSign a m = -1 := by
  unfold wSign; split_ifs <;> simp

theorem wStep_ne (a : ℝ) (m : ℕ) : wStep a m ≠ 0 := by
  unfold wStep; rcases wSign_cases a m with h | h <;> rw [h] <;> positivity

theorem wStep_abs (a : ℝ) (m : ℕ) : |wStep a m| = (1 / 10) ^ m := by
  unfold wStep; rcases wSign_cases a m with h | h <;> rw [h] <;> simp [abs_div, one_div_pow]

theorem wStep_lim (a : ℝ) : SeqLim (wStep a) 0 := by
  have h := lim_pow_small (a := 1 / 10) (by rw [abs_of_pos (by norm_num)]; norm_num)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by have := hN n hn; rw [sub_zero] at this ⊢; rwa [wStep_abs,
    ← abs_of_pos (show (0:ℝ) < (1/10) ^ n by positivity)]⟩

/-- The key integer fact: with the chosen sign `s`, the numbers `T = 10ᵐa` and `T + s` lie in one
cell `[jc, (j+1)c]` for any `c` divisible by `5`. -/
theorem w_int_cell (k c : ℤ) (hc : 0 < c) (h5 : 5 ∣ c) :
    ∃ j : ℤ, j * c ≤ k ∧ k + 1 ≤ (j + 1) * c ∧
      (¬ (k + 1) % 5 = 0 → k + 2 ≤ (j + 1) * c) ∧ ((k + 1) % 5 = 0 → j * c ≤ k - 1) := by
  refine ⟨k / c, Int.ediv_mul_le k hc.ne', ?_, ?_, ?_⟩
  · have := Int.lt_ediv_add_one_mul_self k hc; omega
  · intro h
    have h1 := Int.lt_ediv_add_one_mul_self k hc
    have h2 : 5 ∣ (k / c + 1) * c := Dvd.dvd.mul_left h5 _
    omega
  · intro h
    have h1 := Int.ediv_mul_le k hc.ne'
    have h2 : 5 ∣ k / c * c := Dvd.dvd.mul_left h5 _
    omega

/-- For `n < m`, the points `10ⁿa` and `10ⁿ(a + hₘ)` lie in a common half-integer cell. -/
theorem w_cell (a : ℝ) (n d : ℕ) :
    ∃ j : ℤ, 10 ^ n * a ∈ Icc ((j : ℝ) / 2) ((j + 1) / 2) ∧
      10 ^ n * (a + wStep a (n + d + 1)) ∈ Icc ((j : ℝ) / 2) ((j + 1) / 2) := by
  set m := n + d + 1
  set T : ℝ := 10 ^ m * a with hT
  set k : ℤ := ⌊T⌋
  have hk1 : (k : ℝ) ≤ T := Int.floor_le T
  have hk2 : T < k + 1 := Int.lt_floor_add_one T
  set c : ℤ := 5 * 10 ^ d with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨j, h1, h2, h3, h4⟩ := w_int_cell k c hc0 (dvd_mul_right 5 _)
  have hcR : (c : ℝ) = 5 * 10 ^ d := by simp [hc]
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
  have hp : (10 : ℝ) ^ m = 10 ^ n * (2 * c) := by
    rw [hcR, show m = n + (d + 1) from rfl, pow_add, pow_succ]; ring
  have eu : 10 ^ n * a = T / (2 * c) := by
    rw [hT, hp]; field_simp
  have ev : 10 ^ n * (a + wStep a m) = (T + wSign a m) / (2 * c) := by
    rw [wStep, hT, hp]; field_simp
  have hj1 : ((j * c : ℤ) : ℝ) ≤ k := by exact_mod_cast h1
  have hj2 : (k : ℝ) + 1 ≤ (((j + 1) * c : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at hj1 hj2
  have key : ∀ y : ℝ, (j : ℝ) * c ≤ y → y ≤ (j + 1) * c →
      y / (2 * c) ∈ Icc ((j : ℝ) / 2) ((j + 1) / 2) := by
    intro y hy1 hy2
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨j, ?_, ?_⟩
  · rw [eu]; exact key T (by linarith) (by linarith)
  · rw [ev]
    unfold wSign
    split_ifs with h
    · have := h4 h
      have h' : ((j * c : ℤ) : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact key _ (by linarith) (by linarith)
    · have := h3 h
      have h' : ((k + 2 : ℤ) : ℝ) ≤ (((j + 1) * c : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact key _ (by linarith) (by linarith)

/-- For `n ≥ m`, `10ⁿhₘ` is an integer, so the `n`-th term does not change. -/
theorem w_term_zero (a : ℝ) (m n : ℕ) (h : m ≤ n) :
    wTerm n (a + wStep a m) = wTerm n a := by
  unfold wTerm
  obtain ⟨e, rfl⟩ : ∃ e, n = m + e := ⟨n - m, by omega⟩
  have hz : ∃ z : ℤ, (10 : ℝ) ^ (m + e) * wStep a m = z := by
    unfold wStep wSign
    split_ifs
    · exact ⟨-(10 ^ e), by rw [pow_add]; push_cast; field_simp⟩
    · exact ⟨10 ^ e, by rw [pow_add]; push_cast; field_simp⟩
  obtain ⟨z, hz⟩ := hz
  rw [mul_add, hz, dnear_add_int]

/-- For `1 ≤ n < m`, the `n`-th term changes by exactly `±hₘ`. -/
theorem w_term_pm (a : ℝ) (n d : ℕ) :
    |wTerm n (a + wStep a (n + d + 1)) - wTerm n a| = |wStep a (n + d + 1)| := by
  obtain ⟨j, hu, hv⟩ := w_cell a n d
  unfold wTerm
  rw [← sub_div, abs_div, dnear_cell j hv hu, abs_of_pos (show (0:ℝ) < 10 ^ n by positivity),
    show 10 ^ n * (a + wStep a (n + d + 1)) - 10 ^ n * a = 10 ^ n * wStep a (n + d + 1) by ring,
    abs_mul, abs_of_pos (show (0:ℝ) < 10 ^ n by positivity)]
  field_simp

/-- A sum of `c` numbers each `±1` is `c - 2z` for an integer `z`. -/
theorem sum_pm_one (S : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ i ∈ S, r i = 1 ∨ r i = -1) :
    ∃ z : ℤ, ∑ i ∈ S, r i = (S.card : ℝ) - 2 * z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i S hi ih =>
    obtain ⟨z, hz⟩ := ih fun k hk => hr k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, hz]
    rcases hr i (Finset.mem_insert_self i S) with h | h
    · exact ⟨z, by rw [h]; push_cast; ring⟩
    · exact ⟨z + 1, by rw [h]; push_cast; ring⟩

/-- An eventually-zero series sums to its partial sum. -/
theorem sumsTo_of_eventually_zero {b : ℕ → ℝ} {K : ℕ} (h : ∀ n, K < n → b n = 0) :
    SumsTo b (psum b K) := by
  refine seqLim_congr K (fun n hn => ?_) (seqLim_const (psum b K))
  have := psum_sub (a := b) hn.le
  rw [Finset.sum_eq_zero (fun i hi => h i (by simp at hi; omega))] at this
  linarith

/-- The difference quotients `(f(a + hₘ) - f(a))/hₘ` are integers `≡ m - 1 (mod 2)`. -/
theorem w_quot (a : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ z : ℤ, (fW (a + wStep a m) - fW a) / wStep a m = ((m : ℝ) - 1) - 2 * z := by
  set h := wStep a m
  have hs1 := sumsTo_ssum (theorem5 (fW_unif.1 (a + h)))
  have hs2 := sumsTo_ssum (theorem5 (fW_unif.1 a))
  have hD := sumsTo_sub hs1 hs2
  have hz : SumsTo (fun n => wTerm n (a + h) - wTerm n a)
      (psum (fun n => wTerm n (a + h) - wTerm n a) (m - 1)) :=
    sumsTo_of_eventually_zero fun n hn => by rw [w_term_zero a m n (by omega)]; ring
  have heq := sumsTo_unique hD hz
  unfold fW
  rw [heq, psum, Finset.sum_div]
  have hpm : ∀ i ∈ Finset.Icc 1 (m - 1),
      (wTerm i (a + h) - wTerm i a) / h = 1 ∨ (wTerm i (a + h) - wTerm i a) / h = -1 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    obtain ⟨d, hd⟩ : ∃ d, m = i + d + 1 := ⟨m - i - 1, by omega⟩
    have := w_term_pm a i d
    rw [← hd] at this
    have hh : h ≠ 0 := wStep_ne a m
    have : |(wTerm i (a + h) - wTerm i a) / h| = 1 := by
      rw [abs_div, this, div_self (abs_ne_zero.mpr hh)]
    rcases abs_eq (zero_le_one) |>.mp this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  obtain ⟨z, hz⟩ := sum_pm_one _ _ hpm
  refine ⟨z, ?_⟩
  rw [hz, Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega, Nat.cast_sub hm]
  simp

/-- **Theorem 5.** The function `f(x) = ∑_{n=1}^∞ {10ⁿx}/10ⁿ` is continuous everywhere and
differentiable nowhere. -/
theorem theorem5 : (∀ x, ContinuousAtPoint fW x) ∧ ∀ a, ¬ DifferentiableAtPoint fW a := by
  refine ⟨fW_continuous, fun a ⟨d, hd⟩ => ?_⟩
  have hq := (Chapter22.theorem1.mp hd) (wStep a) (wStep_ne a) (wStep_lim a)
  obtain ⟨N, hN⟩ := hq (1 / 2) (by norm_num)
  obtain ⟨z1, hz1⟩ := w_quot a (N + 1) (by omega)
  obtain ⟨z2, hz2⟩ := w_quot a (N + 2) (by omega)
  have h1 := hN (N + 1) (by omega)
  have h2 := hN (N + 2) (by omega)
  simp only [zero_add] at h1 h2
  rw [hz1] at h1; rw [hz2] at h2
  push_cast at h1 h2
  have hodd : (1 : ℝ) ≤ |((1 - 2 * (z2 - z1) : ℤ) : ℝ)| := int_one_le_abs (by omega)
  push_cast at hodd
  rw [abs_lt] at h1 h2
  rcases le_or_gt 0 (1 - 2 * ((z2 : ℝ) - z1)) with h | h
  · rw [abs_of_nonneg h] at hodd; linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_of_neg h] at hodd; linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Power series -/

/-- The `n`-th term (`n ≥ 1`) `a_{n-1} x^{n-1}` of the power series `∑_{n=0}^∞ aₙ xⁿ`; so
`∑_{n=0}^∞ aₙ xⁿ` is the Chapter-23 series `∑_{n=1}^∞ pst a n x`. -/
def pst (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ := a (n - 1) * x ^ (n - 1)

/-- The sum `∑_{n=0}^∞ aₙ xⁿ` of a power series. -/
noncomputable def psSum (a : ℕ → ℝ) (x : ℝ) : ℝ := ssum (fun n => pst a n x)

/-- The coefficients `(n+1) a_{n+1}` of the differentiated series `∑_{n=1}^∞ n aₙ x^{n-1}`. -/
def dco (a : ℕ → ℝ) (n : ℕ) : ℝ := (n + 1) * a (n + 1)

/-- The power series converges on `(-R, R)`. -/
def ConvOn (a : ℕ → ℝ) (R : ℝ) : Prop := ∀ x, |x| < R → IsSummable (fun n => pst a n x)

theorem psum_pst (a : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    psum (fun n => pst a n x) N = ∑ i ∈ Finset.range N, a i * x ^ i := by
  rw [psum_eq_range]; simp [pst]

theorem pst_of_hasSum {c : ℕ → ℝ} {x L : ℝ} (h : HasSum (fun n => c n * x ^ n) L) :
    SumsTo (fun n => pst c n x) L :=
  sumsTo_of_hasSum (by simpa [pst] using h)

/-- The `n`-th term of `∑ n aₙ x^{n-1}` is the `n`-th term of the power series with coefficients
`dco a`. -/
theorem pst_dco (a : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    pst (dco a) n x = n * a n * x ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [pst, dco]

theorem ssum_congr' {a b : ℕ → ℝ} (h : ∀ n ≥ 1, a n = b n) : ssum a = ssum b := by
  by_cases ha : IsSummable a
  · exact (ssum_eq (sumsTo_congr h (sumsTo_ssum ha))).symm
  · have hb : ¬ IsSummable b := fun hb => ha ((isSummable_congr h).mpr hb)
    simp [ssum, ha, hb]

theorem psSum_dco (a : ℕ → ℝ) (x : ℝ) :
    psSum (dco a) x = ssum (fun n => n * a n * x ^ (n - 1)) :=
  ssum_congr' fun n hn => pst_dco a n hn x

/-- At `x = 0` a power series sums to `a₀`. -/
theorem sumsTo_pst_zero (a : ℕ → ℝ) : SumsTo (fun n => pst a n 0) (a 0) := by
  have := sumsTo_of_eventually_zero (b := fun n => pst a n 0) (K := 1) fun n hn => by
    simp [pst, show n - 1 ≠ 0 by omega]
  simpa [psum, pst] using this

theorem psSum_zero (a : ℕ → ℝ) : psSum a 0 = a 0 := ssum_eq (sumsTo_pst_zero a)

/-! ### Taylor series -/

/-- The Taylor series of `f` at `a` (for a derivative sequence `F`, `F 0 = f`): the power series in
`x - a` with coefficients `f⁽ⁿ⁾(a)/n!`. -/
noncomputable def taylorCoeff (F : ℕ → ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ := F n a / n.factorial

theorem psum_taylor (F : ℕ → ℝ → ℝ) (a x : ℝ) (n : ℕ) :
    psum (fun k => pst (taylorCoeff F a) k (x - a)) (n + 1) = Chapter20.taylor F n a x := by
  rw [psum_pst, Chapter20.taylor]; rfl

/-- The Taylor series of `f` at `a` sums to `f(x)` exactly when the remainders `R_{n,a}(x) → 0`. -/
theorem taylor_series_iff (F : ℕ → ℝ → ℝ) (a x : ℝ) :
    SumsTo (fun k => pst (taylorCoeff F a) k (x - a)) (F 0 x) ↔
      SeqLim (fun n => Chapter20.remainder F n a x) 0 := by
  unfold SumsTo
  rw [← seqLim_shift 1]
  simp only [psum_taylor, Chapter20.remainder]
  rw [seqLim_iff_tendsto, seqLim_iff_tendsto]
  constructor
  · intro h; simpa using (tendsto_const_nhds (x := F 0 x)).sub h
  · intro h; simpa using (tendsto_const_nhds (x := F 0 x)).sub h

/-- `x - x³/3 + x⁵/5 - ⋯` converges only for `|x| ≤ 1`. -/
theorem arctan_series_conv_iff (x : ℝ) :
    IsSummable (fun n => (-1) ^ (n + 1) * x ^ (2 * n - 1) / (2 * (n : ℝ) - 1)) ↔ |x| ≤ 1 :=
  ⟨fun h => not_lt.mp fun hx => series_arctan_diverges hx h, fun h => (series_arctan h).isSummable⟩

/-- `x - x²/2 + x³/3 - ⋯` converges only for `-1 < x ≤ 1`. -/
theorem log_series_conv_iff (x : ℝ) :
    IsSummable (fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)) ↔ -1 < x ∧ x ≤ 1 := by
  constructor
  · intro h
    by_contra hx
    rcases (show x = -1 ∨ 1 < |x| by
      rcases le_or_gt x (-1) with h1 | h1
      · rcases h1.lt_or_eq with h1 | h1
        · right; rw [abs_of_neg (by linarith)]; linarith
        · left; exact h1
      · right; have : 1 < x := by by_contra h2; exact hx ⟨h1, not_lt.mp h2⟩
        rw [abs_of_pos (by linarith)]; exact this) with h1 | h1
    · subst h1; exact series_log_neg_one_diverges h
    · exact series_log_diverges h1 h
  · rintro ⟨h1, h2⟩; exact (series_log h1 h2).isSummable

/-- `∑ n! xⁿ` converges only for `x = 0` (the ratios `(n+1)x` are unbounded). -/
theorem factorial_series_conv_iff (x : ℝ) :
    IsSummable (fun n => pst (fun n => (n.factorial : ℝ)) n x) ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hx0 : 0 < |x| := abs_pos.mpr hx
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / |x|)
    have hK' : 1 ≤ (K + 1 : ℝ) * |x| := by
      rw [div_lt_iff₀ hx0] at hK; nlinarith
    -- the terms `|n! xⁿ|` are nondecreasing from `K` on
    have hmono : ∀ j, |(K.factorial : ℝ) * x ^ K| ≤ |((K + j).factorial : ℝ) * x ^ (K + j)| := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        refine ih.trans ?_
        rw [show K + (j + 1) = (K + j) + 1 by ring, Nat.factorial_succ, pow_succ]
        push_cast
        set A := ((K + j).factorial : ℝ) * x ^ (K + j)
        rw [show ((K + j : ℝ) + 1) * ((K + j).factorial : ℝ) * (x ^ (K + j) * x) =
          A * (((K + j : ℝ) + 1) * x) by simp only [A]; ring, abs_mul A]
        have : 1 ≤ |((K + j : ℝ) + 1) * x| := by
          rw [abs_mul, abs_of_pos (by positivity)]
          nlinarith [show (0:ℝ) ≤ j by positivity]
        nlinarith [abs_nonneg A]
    have hpos : 0 < |(K.factorial : ℝ) * x ^ K| := by
      rw [abs_pos]; exact mul_ne_zero (by positivity) (pow_ne_zero _ hx)
    obtain ⟨N, hN⟩ := vanishing h _ hpos
    have := hN (K + N + 1) (by omega)
    simp only [pst, sub_zero, show K + N + 1 - 1 = K + N by omega] at this
    linarith [hmono N]
  · rintro rfl; exact (sumsTo_pst_zero _).isSummable

/-! ### Theorem 6 -/

/-- The derivative of a partial sum of a power series. -/
theorem hasDerivAt_psum_pst (a : ℕ → ℝ) (N : ℕ) (y : ℝ) :
    HasDerivAt (fun x => psum (fun n => pst a n x) N) (psum (fun n => n * a n * y ^ (n - 1)) (N - 1)) y := by
  simp only [psum_pst]
  have h := HasDerivAt.fun_sum (u := Finset.range N) (A := fun i x => a i * x ^ i)
    (A' := fun i => a i * (i * y ^ (i - 1))) (x := y) fun i _ => (hasDerivAt_pow i y).const_mul (a i)
  refine h.congr_deriv ?_
  rw [psum_eq_range]
  rcases N with _ | M
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring

theorem unifLimOn_pred {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : Set ℝ} (h : UnifLimOn f g A) :
    UnifLimOn (fun n => f (n - 1)) g A := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N + 1, fun x hx n hn => hN x hx (n - 1) (by omega)⟩

/-- **Theorem 6.** Suppose `∑ aₙ x₀ⁿ` converges and `0 < r < |x₀|`.  Then on `[-r, r]` the series
`f(x) = ∑ aₙ xⁿ` converges uniformly and absolutely, and so does `g(x) = ∑ n aₙ x^{n-1}`.
Finally `f` is differentiable and `f'(x) = ∑ n aₙ x^{n-1}` for all `|x| < |x₀|`. -/
theorem theorem6 {a : ℕ → ℝ} {x₀ r : ℝ} (hconv : IsSummable (fun n => pst a n x₀))
    (hr : 0 < r) (hrx : r < |x₀|) :
    (UnifSumsTo (pst a) (psSum a) (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, AbsSummable (fun n => pst a n x)) ∧
    (UnifSumsTo (fun n x => n * a n * x ^ (n - 1))
        (fun x => ssum (fun n => n * a n * x ^ (n - 1))) (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, AbsSummable (fun n => n * a n * x ^ (n - 1))) ∧
    ∀ x, |x| < |x₀| → HasDerivAtPoint (psSum a) x (ssum (fun n => n * a n * x ^ (n - 1))) := by
  -- the general statement for any `0 < r < |x₀|`
  have main : ∀ r, 0 < r → r < |x₀| →
      (UnifSumsTo (pst a) (psSum a) (Icc (-r) r) ∧
        ∀ x ∈ Icc (-r) r, AbsSummable (fun n => pst a n x)) ∧
      (UnifSumsTo (fun n x => n * a n * x ^ (n - 1))
          (fun x => ssum (fun n => n * a n * x ^ (n - 1))) (Icc (-r) r) ∧
        ∀ x ∈ Icc (-r) r, AbsSummable (fun n => n * a n * x ^ (n - 1))) := by
    intro r hr hrx
    have hx0 : 0 < |x₀| := hr.trans hrx
    obtain ⟨M, hM⟩ := seqLim_bdd (vanishing hconv)
    have hM' : ∀ k, |a k| * |x₀| ^ k ≤ M := fun k => by
      have := hM (k + 1); simpa [pst, abs_mul, abs_pow] using this
    set q := r / |x₀| with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by rw [hq, div_lt_one hx0]; exact hrx
    have hrq : ∀ k : ℕ, r ^ k = |x₀| ^ k * q ^ k := fun k => by
      rw [hq, div_pow]; field_simp
    have hxle : ∀ x ∈ Icc (-r) r, ∀ k : ℕ, |x| ^ k ≤ r ^ k := fun x hx k =>
      pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k
    have t1 := theorem4 (A := Icc (-r) r) (f := pst a) (M := fun n => M * q ^ (n - 1))
      (fun n hn x hx => by
        simp only [pst, abs_mul, abs_pow]
        calc |a (n - 1)| * |x| ^ (n - 1) ≤ |a (n - 1)| * r ^ (n - 1) :=
              mul_le_mul_of_nonneg_left (hxle x hx _) (abs_nonneg _)
          _ = (|a (n - 1)| * |x₀| ^ (n - 1)) * q ^ (n - 1) := by rw [hrq]; ring
          _ ≤ M * q ^ (n - 1) := mul_le_mul_of_nonneg_right (hM' _) (by positivity))
      ((geometric (r := q) (by rw [abs_of_nonneg hq0]; exact hq1)).isSummable.const_mul M)
    have t2 := theorem4 (A := Icc (-r) r) (f := fun n x => n * a n * x ^ (n - 1))
      (M := fun n => M / r * (n * q ^ n))
      (fun n hn x hx => by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, abs_mul, abs_pow, Nat.abs_cast]
        have hr' : r ^ k = r ^ (k + 1) / r := by rw [pow_succ]; field_simp
        calc ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * |x| ^ k ≤ ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * r ^ k :=
              mul_le_mul_of_nonneg_left (hxle x hx _) (by positivity)
          _ = (|a (k + 1)| * |x₀| ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) / r := by
              rw [hr', hrq]; ring
          _ ≤ M * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) / r := by
              gcongr; exact hM' _
          _ = M / r * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) := by ring)
      ((example_n_pow hq0 hq1).const_mul (M / r))
    exact ⟨⟨t1.2, t1.1⟩, ⟨t2.2, t2.1⟩⟩
  refine ⟨main r hr hrx |>.1, main r hr hrx |>.2, fun x hx => ?_⟩
  -- differentiability: work on `[-r', r']` with `|x| < r' < |x₀|`
  set r' := (|x| + |x₀|) / 2
  have hr'0 : 0 < r' := by simp only [r']; linarith [abs_nonneg x]
  have hr'1 : r' < |x₀| := by simp only [r']; linarith
  have hxr : x ∈ Ioo (-r') r' := by
    simp only [r']; constructor <;> linarith [neg_abs_le x, le_abs_self x]
  obtain ⟨⟨hu1, habs1⟩, hu2, habs2⟩ := main r' hr'0 hr'1
  have hcontG : ContOn (fun x => ssum (fun n => n * a n * x ^ (n - 1))) (Icc (-r') r') :=
    corollary_1 (fun n => contOn_of_continuous (by fun_prop) _) hu2
  have := theorem3' (f := fun N x => psum (fun n => pst a n x) N)
    (f' := fun N x => psum (fun n => n * a n * x ^ (n - 1)) (N - 1))
    (fun N y _ => Bridge.of_hasDerivAt (hasDerivAt_psum_pst a N y))
    (fun y hy => sumsTo_ssum (Chapter23.theorem5 (habs1 y hy)))
    (unifLimOn_pred hu2) hcontG x hxr
  exact this.1

/-- **Theorem 6**, in the form used later: if the power series converges on `(-R, R)`, so does the
differentiated series, and `f'(x) = ∑ (n+1) a_{n+1} xⁿ` there. -/
theorem theorem6_R {a : ℕ → ℝ} {R : ℝ} (h : ConvOn a R) :
    ConvOn (dco a) R ∧ ∀ x, |x| < R → HasDerivAtPoint (psSum a) x (psSum (dco a) x) := by
  have key : ∀ x, |x| < R → (∃ x₀ r, IsSummable (fun n => pst a n x₀) ∧ 0 < r ∧ r < |x₀| ∧
      |x| < |x₀| ∧ x ∈ Icc (-r) r) := by
    intro x hx
    set x₀ := (|x| + R) / 2
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have h1 : |x₀| = x₀ := abs_of_pos (by simp only [x₀]; linarith)
    refine ⟨x₀, (|x| + x₀) / 2, h (x₀) (by rw [h1]; simp only [x₀]; linarith), by simp only [x₀]; linarith,
      by rw [h1]; simp only [x₀]; linarith, by rw [h1]; simp only [x₀]; linarith, ?_⟩
    constructor <;> simp only [x₀] <;> linarith [neg_abs_le x, le_abs_self x]
  constructor
  · intro x hx
    obtain ⟨x₀, r, hs, hr, hrx, _, hxr⟩ := key x hx
    have := Chapter23.theorem5 ((theorem6 hs hr hrx).2.1.2 x hxr)
    exact (isSummable_congr fun n hn => pst_dco a n hn x).mpr this
  · intro x hx
    obtain ⟨x₀, r, hs, hr, hrx, hxx, _⟩ := key x hx
    rw [psSum_dco]
    exact (theorem6 hs hr hrx).2.2 x hxx

/-- A power series converging at `x₀` converges absolutely at every `x` with `|x| < |x₀|`. -/
theorem ps_abs_of_lt {a : ℕ → ℝ} {x₀ x : ℝ} (hconv : IsSummable (fun n => pst a n x₀))
    (hx : |x| < |x₀|) : AbsSummable (fun n => pst a n x) := by
  have h0 := abs_nonneg x
  exact (theorem6 hconv (r := (|x| + |x₀|) / 2) (by linarith) (by linarith)).1.2 x
    ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-! ### Algebra of power series -/

/-- Sums: `∑ aₙxⁿ + ∑ bₙxⁿ = ∑ (aₙ + bₙ)xⁿ` wherever both converge. -/
theorem ps_add {a b : ℕ → ℝ} {x : ℝ} (ha : IsSummable (fun n => pst a n x))
    (hb : IsSummable (fun n => pst b n x)) :
    SumsTo (fun n => pst (fun k => a k + b k) n x) (psSum a x + psSum b x) := by
  have := sumsTo_add (sumsTo_ssum ha) (sumsTo_ssum hb)
  refine sumsTo_congr (fun n _ => ?_) this
  simp only [pst]; ring

/-- The coefficients `cₙ = ∑_{k=0}^n a_k b_{n-k}` of the Cauchy product. -/
def cauchyCoeff (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

theorem cauchyProduct_pst (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    cauchyProduct (fun n => pst a n x) (fun n => pst b n x) n = pst (cauchyCoeff a b) n x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [t8_cauchy_eq]
  simp only [pst, Nat.add_sub_cancel, cauchyCoeff]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun kl => a kl.1 * b kl.2), Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]; ring

/-- Products: for `|x| < |x₀|` (both series converging at `x₀`), the Cauchy product
`∑ cₙ xⁿ` converges to `f(x) g(x)`. -/
theorem ps_mul {a b : ℕ → ℝ} {x₀ x : ℝ} (ha : IsSummable (fun n => pst a n x₀))
    (hb : IsSummable (fun n => pst b n x₀)) (hx : |x| < |x₀|) :
    SumsTo (fun n => pst (cauchyCoeff a b) n x) (psSum a x * psSum b x) := by
  have := (cauchyProduct_sumsTo (ps_abs_of_lt ha hx) (ps_abs_of_lt hb hx)).2
  exact sumsTo_congr (fun n hn => cauchyProduct_pst a b x n hn) this

/-- The recursively defined coefficients `bₙ` of `1/f` (for `a₀ ≠ 0`):
`b₀ = 1/a₀`, `a₀bₙ + a₁bₙ₋₁ + ⋯ + aₙb₀ = 0`. -/
noncomputable def recipC (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / a 0
  | n + 1 => -(1 / a 0) * ∑ k : Fin (n + 1), recipC a k * a (n + 1 - k)
decreasing_by all_goals (have := k.isLt; omega)

/-- The coefficients `recipC a` solve `a₀b₀ = 1`, `a₀b₁ + a₁b₀ = 0`, …: the Cauchy product of
`∑ aₙxⁿ` and `∑ bₙxⁿ` is `1 + 0·x + 0·x² + ⋯`.  (That `∑ bₙxⁿ` converges for some `x ≠ 0` is
Problem 17.) -/
theorem recipC_spec {a : ℕ → ℝ} (h0 : a 0 ≠ 0) :
    cauchyCoeff a (recipC a) 0 = 1 ∧ ∀ n, 1 ≤ n → cauchyCoeff a (recipC a) n = 0 := by
  constructor
  · simp [cauchyCoeff, recipC, h0]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold cauchyCoeff
    rw [← Finset.sum_range_reflect, Finset.sum_range_succ]
    simp only [show m + 1 + 1 - 1 - (m + 1) = 0 by omega, Nat.sub_zero]
    have e : ∑ j ∈ Finset.range (m + 1), a (m + 1 + 1 - 1 - j) * recipC a (m + 1 - (m + 1 + 1 - 1 - j)) =
        ∑ j ∈ Finset.range (m + 1), recipC a j * a (m + 1 - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show m + 1 - (m + 1 + 1 - 1 - j) = j by omega, show m + 1 + 1 - 1 - j = m + 1 - j by omega]
      ring
    rw [e, recipC, Fin.sum_univ_eq_sum_range (fun j => recipC a j * a (m + 1 - j))]
    field_simp
    ring

/-! ### The derivatives of `sin`, `cos`, `exp`, `arctan`, `log (1 + x)` from their series -/

/-- Coefficients of `sin x = x - x³/3! + x⁵/5! - ⋯`. -/
noncomputable def sinC (n : ℕ) : ℝ := if n % 2 = 1 then (-1) ^ (n / 2) / n.factorial else 0
/-- Coefficients of `cos x = 1 - x²/2! + x⁴/4! - ⋯`. -/
noncomputable def cosC (n : ℕ) : ℝ := if n % 2 = 0 then (-1) ^ (n / 2) / n.factorial else 0
/-- Coefficients of `eˣ = 1 + x/1! + x²/2! + ⋯`. -/
noncomputable def expC (n : ℕ) : ℝ := 1 / n.factorial

theorem sinC_sum (x : ℝ) : SumsTo (fun n => pst sinC n x) (Real.sin x) := by
  apply pst_of_hasSum
  have he : HasSum (fun k => sinC (2 * k) * x ^ (2 * k)) 0 := by
    have : (fun k => sinC (2 * k) * x ^ (2 * k)) = fun _ => 0 := by
      funext k; simp [sinC, show (2 * k) % 2 = 0 by omega]
    rw [this]; exact hasSum_zero
  have ho : HasSum (fun k => sinC (2 * k + 1) * x ^ (2 * k + 1)) (Real.sin x) :=
    t8_hasSum_congr (Real.hasSum_sin x) fun k => by
      simp only [sinC, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, if_true]
      ring
  have := HasSum.even_add_odd (f := fun n => sinC n * x ^ n) he ho
  rwa [zero_add] at this

theorem cosC_sum (x : ℝ) : SumsTo (fun n => pst cosC n x) (Real.cos x) := by
  apply pst_of_hasSum
  have ho : HasSum (fun k => cosC (2 * k + 1) * x ^ (2 * k + 1)) 0 := by
    have : (fun k => cosC (2 * k + 1) * x ^ (2 * k + 1)) = fun _ => 0 := by
      funext k; simp [cosC, show (2 * k + 1) % 2 = 1 by omega]
    rw [this]; exact hasSum_zero
  have he : HasSum (fun k => cosC (2 * k) * x ^ (2 * k)) (Real.cos x) :=
    t8_hasSum_congr (Real.hasSum_cos x) fun k => by
      simp only [cosC, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega, if_true]
      ring
  have := HasSum.even_add_odd (f := fun n => cosC n * x ^ n) he ho
  rwa [add_zero] at this

theorem expC_sum (x : ℝ) : SumsTo (fun n => pst expC n x) (Real.exp x) := by
  apply pst_of_hasSum
  rw [Real.exp_eq_exp_ℝ]
  exact t8_hasSum_congr (NormedSpace.expSeries_div_hasSum_exp x) fun n => by simp [expC]; ring

theorem dco_sinC : dco sinC = cosC := by
  funext n
  simp only [dco, sinC, cosC]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1) / 2 = 2 * k / 2 by omega,
      Nat.factorial_succ]
    push_cast; field_simp
  · rw [if_neg (by omega), if_neg (by omega), mul_zero]

theorem dco_cosC : dco cosC = fun n => -sinC n := by
  funext n
  simp only [dco, sinC, cosC]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_neg (by omega), if_neg (by omega), mul_zero, neg_zero]
  · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega, Nat.factorial_succ (2 * k + 1)]
    push_cast; field_simp; ring

theorem dco_expC : dco expC = expC := by
  funext n
  simp only [dco, expC, Nat.factorial_succ]
  push_cast; field_simp

theorem convOn_of_all {a : ℕ → ℝ} (h : ∀ x, IsSummable (fun n => pst a n x)) (R : ℝ) :
    ConvOn a R := fun x _ => h x

/-- Theorem 6 applied to the sine series: `sin'(x) = 1 - 3x²/3! + 5x⁴/5! - ⋯ = cos x`. -/
theorem sin_deriv_series (x : ℝ) :
    HasDerivAtPoint (psSum sinC) x (psSum (dco sinC) x) ∧ psSum sinC = Real.sin ∧
      psSum (dco sinC) = Real.cos ∧ HasDerivAtPoint Real.sin x (Real.cos x) := by
  have h1 := (theorem6_R (convOn_of_all (fun x => (sinC_sum x).isSummable) (|x| + 1))).2 x (by linarith)
  have e1 : psSum sinC = Real.sin := funext fun y => ssum_eq (sinC_sum y)
  have e2 : psSum (dco sinC) = Real.cos := by rw [dco_sinC]; exact funext fun y => ssum_eq (cosC_sum y)
  refine ⟨h1, e1, e2, ?_⟩
  rw [e1, e2] at h1; exact h1

/-- Theorem 6 applied to the cosine series: `cos'(x) = -2x/2! + 4x³/4! - ⋯ = -sin x`. -/
theorem cos_deriv_series (x : ℝ) :
    HasDerivAtPoint (psSum cosC) x (psSum (dco cosC) x) ∧ psSum cosC = Real.cos ∧
      psSum (dco cosC) = (fun x => -Real.sin x) ∧ HasDerivAtPoint Real.cos x (-Real.sin x) := by
  have h1 := (theorem6_R (convOn_of_all (fun x => (cosC_sum x).isSummable) (|x| + 1))).2 x (by linarith)
  have e1 : psSum cosC = Real.cos := funext fun y => ssum_eq (cosC_sum y)
  have e2 : psSum (dco cosC) = fun x => -Real.sin x := by
    rw [dco_cosC]
    exact funext fun y => ssum_eq (sumsTo_congr (fun n _ => by simp [pst]) (sumsTo_neg (sinC_sum y)))
  refine ⟨h1, e1, e2, ?_⟩
  rw [e1, e2] at h1; exact h1

/-- Theorem 6 applied to the exponential series: `exp'(x) = 1 + 2x/2! + 3x²/3! + ⋯ = exp x`. -/
theorem exp_deriv_series (x : ℝ) :
    HasDerivAtPoint (psSum expC) x (psSum (dco expC) x) ∧ psSum expC = Real.exp ∧
      psSum (dco expC) = Real.exp ∧ HasDerivAtPoint Real.exp x (Real.exp x) := by
  have h1 := (theorem6_R (convOn_of_all (fun x => (expC_sum x).isSummable) (|x| + 1))).2 x (by linarith)
  have e1 : psSum expC = Real.exp := funext fun y => ssum_eq (expC_sum y)
  have e2 : psSum (dco expC) = Real.exp := by rw [dco_expC]; exact e1
  refine ⟨h1, e1, e2, ?_⟩
  rw [e1, e2] at h1; exact h1

/-- If the even-indexed coefficients vanish, the power series is the series of its odd terms. -/
theorem sumsTo_interleave_odd {c : ℕ → ℝ} {x L : ℝ} (hc : ∀ k, c (2 * k) = 0)
    (h : SumsTo (fun k => c (2 * k - 1) * x ^ (2 * k - 1)) L) : SumsTo (fun n => pst c n x) L := by
  have heven : ∀ k, psum (fun n => pst c n x) (2 * k) = psum (fun k => c (2 * k - 1) * x ^ (2 * k - 1)) k := by
    intro k
    induction k with
    | zero => simp [psum]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, psum_succ, psum_succ, ih, psum_succ]
      simp only [pst, show 2 * k + 1 - 1 = 2 * k by omega, hc, zero_mul, add_zero,
        show 2 * k + 1 + 1 - 1 = 2 * (k + 1) - 1 by omega]
  have hodd : ∀ k, psum (fun n => pst c n x) (2 * k + 1) = psum (fun k => c (2 * k - 1) * x ^ (2 * k - 1)) k := by
    intro k
    rw [psum_succ, heven]
    simp [pst, hc]
  apply seqLim_of_even_odd
  · show SeqLim (fun k => psum (fun n => pst c n x) (2 * k)) L
    simp only [heven]; exact h
  · show SeqLim (fun k => psum (fun n => pst c n x) (2 * k + 1)) L
    simp only [hodd]; exact h

open Chapter20 in
/-- `arctan x = x - x³/3 + x⁵/5 - ⋯` for `|x| ≤ 1` (in particular at `x = -1`, as Spivak remarks). -/
theorem arctan_ps (x : ℝ) (hx : |x| ≤ 1) : SumsTo (fun n => pst arctanCoeff n x) (Real.arctan x) := by
  apply sumsTo_interleave_odd (fun k => by simp [arctanCoeff, show (2 * k) % 2 = 0 by omega])
  refine sumsTo_congr (fun k hk => ?_) (series_arctan hx)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  simp only [arctanCoeff, show (2 * j + 1) % 2 = 1 by omega,
    show (2 * j + 1) / 2 = j by omega, if_true]
  push_cast
  rw [pow_add (-1 : ℝ) j 2]
  ring

open Chapter20 in
theorem dco_arctanCoeff : dco arctanCoeff = invSqCoeff := by
  funext n
  simp only [dco, arctanCoeff, invSqCoeff]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1) / 2 = 2 * k / 2 by omega]
    push_cast; field_simp
  · rw [if_neg (by omega), if_neg (by omega), mul_zero]

open Chapter20 in
/-- `1 - x² + x⁴ - ⋯ = 1/(1 + x²)` for `|x| < 1`. -/
theorem invSq_ps {x : ℝ} (hx : |x| < 1) : SumsTo (fun n => pst invSqCoeff n x) (1 / (1 + x ^ 2)) := by
  apply pst_of_hasSum
  have hx2 : |-x ^ 2| < 1 := by
    rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx two_ne_zero
  have he : HasSum (fun k => invSqCoeff (2 * k) * x ^ (2 * k)) (1 - -x ^ 2)⁻¹ :=
    t8_hasSum_congr (hasSum_geometric_of_abs_lt_one hx2) fun k => by
      simp only [invSqCoeff, show (2 * k) % 2 = 0 by omega, if_true, show 2 * k / 2 = k by omega]
      rw [pow_mul, neg_pow (x ^ 2)]
  have ho : HasSum (fun k => invSqCoeff (2 * k + 1) * x ^ (2 * k + 1)) 0 := by
    have : (fun k => invSqCoeff (2 * k + 1) * x ^ (2 * k + 1)) = fun _ => 0 := by
      funext k; simp [invSqCoeff, show (2 * k + 1) % 2 = 1 by omega]
    rw [this]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n => invSqCoeff n * x ^ n) he ho
  rwa [add_zero, show (1 - -x ^ 2)⁻¹ = 1 / (1 + x ^ 2) by ring] at this

open Chapter20 in
/-- The series `1 - x² + x⁴ - ⋯` does not converge for `|x| ≥ 1` (in particular it diverges at
`x = ±1`, where the formula for `arctan'` breaks down). -/
theorem invSq_ps_diverges {x : ℝ} (hx : 1 ≤ |x|) : ¬ IsSummable (fun n => pst invSqCoeff n x) := by
  apply t8_not_summable_of_frequently
  intro N
  refine ⟨2 * N + 1, by omega, ?_⟩
  simp only [pst, invSqCoeff, show 2 * N + 1 - 1 = 2 * N by omega, show (2 * N) % 2 = 0 by omega,
    if_true, show 2 * N / 2 = N by omega, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact one_le_pow₀ hx

open Chapter20 in
/-- Theorem 6 applied to the arctangent series (which converges at `x₀ = 1`):
`arctan'(x) = 1 - x² + x⁴ - ⋯ = 1/(1 + x²)` for `|x| < 1`. -/
theorem arctan_deriv_series {x : ℝ} (hx : |x| < 1) :
    HasDerivAtPoint (psSum arctanCoeff) x (1 / (1 + x ^ 2)) ∧ psSum arctanCoeff x = Real.arctan x := by
  have hc : ConvOn arctanCoeff 1 := fun y hy => (arctan_ps y hy.le).isSummable
  have h := (theorem6_R hc).2 x hx
  rw [dco_arctanCoeff, show psSum invSqCoeff x = 1 / (1 + x ^ 2) from ssum_eq (invSq_ps hx)] at h
  exact ⟨h, ssum_eq (arctan_ps x hx.le)⟩

/-- Coefficients of `log (1 + x) = x - x²/2 + x³/3 - ⋯`. -/
noncomputable def logC (n : ℕ) : ℝ := if n = 0 then 0 else (-1) ^ (n + 1) / n

/-- The power series with coefficients `logC` is the Chapter-23 series `∑ (-1)^{n+1} xⁿ/n`. -/
theorem logC_sumsTo_iff (x L : ℝ) :
    SumsTo (fun n => pst logC n x) L ↔ SumsTo (fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)) L := by
  rw [← sumsTo_shift_iff 1]
  have e0 : psum (fun n => pst logC n x) 1 = 0 := by simp [psum, pst, logC]
  rw [e0, sub_zero]
  constructor
  · exact sumsTo_congr fun n hn => by
      simp [pst, logC, show n ≠ 0 by omega]; ring
  · exact sumsTo_congr fun n hn => by
      simp [pst, logC, show n ≠ 0 by omega]; ring

theorem logC_isSummable_iff (x : ℝ) :
    IsSummable (fun n => pst logC n x) ↔ IsSummable (fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)) :=
  ⟨fun ⟨L, h⟩ => ⟨L, (logC_sumsTo_iff x L).mp h⟩, fun ⟨L, h⟩ => ⟨L, (logC_sumsTo_iff x L).mpr h⟩⟩

theorem logC_ps {x : ℝ} (h1 : -1 < x) (h2 : x ≤ 1) :
    SumsTo (fun n => pst logC n x) (Real.log (1 + x)) :=
  (logC_sumsTo_iff x _).mpr (series_log h1 h2)

theorem dco_logC : dco logC = fun n => (-1) ^ n := by
  funext n
  simp only [dco, logC, Nat.add_one_ne_zero, if_false]
  push_cast
  field_simp
  ring

/-- `1 - x + x² - ⋯ = 1/(1 + x)` for `|x| < 1`. -/
theorem geom_alt_ps {x : ℝ} (hx : |x| < 1) :
    SumsTo (fun n => pst (fun n => (-1 : ℝ) ^ n) n x) (1 / (1 + x)) := by
  apply pst_of_hasSum
  have := hasSum_geometric_of_abs_lt_one (r := -x) (by rwa [abs_neg])
  rw [show (1 - -x)⁻¹ = 1 / (1 + x) by ring] at this
  exact t8_hasSum_congr this fun n => by rw [neg_pow x]

/-- Theorem 6 applied to the series for `log (1 + x)` (which converges at `x₀ = 1`):
`log'(1 + x) = 1 - x + x² - ⋯ = 1/(1 + x)` for `|x| < 1`. -/
theorem log_deriv_series {x : ℝ} (hx : |x| < 1) :
    HasDerivAtPoint (psSum logC) x (1 / (1 + x)) ∧ psSum logC x = Real.log (1 + x) := by
  have hc : ConvOn logC 1 := fun y hy =>
    (logC_ps (by linarith [neg_abs_le y]) (by linarith [le_abs_self y])).isSummable
  have h := (theorem6_R hc).2 x hx
  rw [dco_logC, show psSum (fun n => (-1 : ℝ) ^ n) x = 1 / (1 + x) from ssum_eq (geom_alt_ps hx)] at h
  exact ⟨h, ssum_eq (logC_ps (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))⟩

/-- The series for `log (1 + x)` does not converge at `x = -1`, and the differentiated series
`1 - x + x² - ⋯` does not converge at `x = 1`. -/
theorem log_series_endpoints :
    ¬ IsSummable (fun n => pst logC n (-1)) ∧ ¬ IsSummable (fun n => pst (dco logC) n 1) := by
  refine ⟨fun h => series_log_neg_one_diverges ((logC_isSummable_iff _).mp h), ?_⟩
  rw [dco_logC]
  apply t8_not_summable_of_frequently
  exact fun N => ⟨N, le_rfl, by simp [pst]⟩

/-- The Taylor series of `log (1 + x)` converges for no `x₀` with `|x₀| > 1` (Spivak explains this
by the unboundedness of `log (1 + x)` on `(-1, 1)`). -/
theorem log_series_radius {x₀ : ℝ} (h : 1 < |x₀|) : ¬ IsSummable (fun n => pst logC n x₀) :=
  fun hs => series_log_diverges h ((logC_isSummable_iff _).mp hs)

/-- `log (1 + x)` is unbounded (below) on `(-1, 1)`, which is why its series cannot converge on an
interval `(-|x₀|, |x₀|)` with `|x₀| > 1`. -/
theorem log_unbounded : ∀ M : ℝ, ∃ x ∈ Ioo (-1 : ℝ) 1, Real.log (1 + x) < M := by
  intro M
  refine ⟨Real.exp (min M 0 - 1) - 1, ⟨by linarith [Real.exp_pos (min M 0 - 1)], ?_⟩, ?_⟩
  · have : Real.exp (min M 0 - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith [min_le_right M 0])
    linarith
  · rw [show 1 + (Real.exp (min M 0 - 1) - 1) = Real.exp (min M 0 - 1) by ring, Real.log_exp]
    linarith [min_le_left M 0]

open Chapter20 in
/-- The Taylor series `1 - x² + x⁴ - ⋯` of `1/(1 + x²)` converges exactly for `|x| < 1`. -/
theorem invSq_series_conv_iff (x : ℝ) : IsSummable (fun n => pst invSqCoeff n x) ↔ |x| < 1 :=
  ⟨fun h => not_le.mp fun hx => invSq_ps_diverges hx h, fun h => (invSq_ps h).isSummable⟩

/-! ### Higher derivatives: a convergent power series is its own Taylor series -/

/-- The coefficients of `f⁽ᵏ⁾(x) = ∑_{n=k}^∞ n(n-1)⋯(n-k+1) aₙ x^{n-k}`. -/
theorem dco_iter (a : ℕ → ℝ) (k n : ℕ) :
    (dco^[k] a) n = ((n + k).descFactorial k : ℝ) * a (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dco, ih]
    rw [show n + 1 + k = n + (k + 1) by ring, Nat.descFactorial_succ,
      show n + (k + 1) - k = n + 1 by omega]
    push_cast; ring

/-- A function defined by a power series converging on `(-R, R)` is infinitely differentiable
there: `(f⁽ᵏ⁾)' = f⁽ᵏ⁺¹⁾` with `f⁽ᵏ⁾(x) = ∑_{n ≥ k} n(n-1)⋯(n-k+1) aₙ x^{n-k}`. -/
theorem ps_smooth {a : ℕ → ℝ} {R : ℝ} (h : ConvOn a R) (k : ℕ) :
    ConvOn (dco^[k] a) R ∧
      ∀ x, |x| < R → HasDerivAtPoint (psSum (dco^[k] a)) x (psSum (dco^[k + 1] a) x) := by
  have hc : ∀ k, ConvOn (dco^[k] a) R := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact (theorem6_R ih).1
  refine ⟨hc k, fun x hx => ?_⟩
  rw [Function.iterate_succ_apply']
  exact (theorem6_R (hc k)).2 x hx

/-- `f⁽ᵏ⁾(0) = k! aₖ`. -/
theorem ps_deriv_zero (a : ℕ → ℝ) (k : ℕ) : psSum (dco^[k] a) 0 = k.factorial * a k := by
  rw [psSum_zero, dco_iter, zero_add, Nat.descFactorial_self]

/-- `aₖ = f⁽ᵏ⁾(0)/k!`, and the Taylor polynomials of `f` at `0` are the partial sums of the power
series: a convergent power series centered at `0` is the Taylor series at `0` of the function it
defines. -/
theorem ps_is_taylor (a : ℕ → ℝ) :
    (∀ k, a k = psSum (dco^[k] a) 0 / k.factorial) ∧
      ∀ n x, Chapter20.taylor (fun k => psSum (dco^[k] a)) n 0 x =
        psum (fun m => pst a m x) (n + 1) := by
  refine ⟨fun k => by rw [ps_deriv_zero]; field_simp, fun n x => ?_⟩
  rw [psum_pst, Chapter20.taylor]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ps_deriv_zero, sub_zero]; field_simp

end Chapter24
end Spivak
