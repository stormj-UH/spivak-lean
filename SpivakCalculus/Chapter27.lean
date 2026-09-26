/-
# Spivak, *Calculus*, Chapter 27: Complex Power Series

Complex sequences and series, complex power series, and the definition of `exp`, `sin`, `cos`
by power series.  Everything is stated with Chapter 26's ε–δ notions (`Chapter26.Lim`,
`ContAt`, `CHasDeriv`) on Mathlib's `ℂ`.

* Complex sequences: `CSeqLim` (Chapter 26) and **Theorem 1** (`theorem1`: convergence via real
  and imaginary parts); complex series `cpsum`, `CSumsTo`, `CSummable`, `csum`, absolute
  convergence `CAbsSummable`; **Theorem 2** (`theorem2`, `theorem2_sums`), **Theorem 3**
  (`theorem3`), absolute convergence implies convergence (`abs_conv_conv`) and invariance of the
  sum under rearrangement (`rearrangement`).
* Complex power series `cpst`, `PSConv`, `PSAbs`, `psf`; **Theorem 4** (`theorem4`: convergence at
  `z₀` gives absolute convergence of `∑ aₙzⁿ` and `∑ naₙzⁿ⁻¹` for `|z| < |z₀|`), **Theorem 5**
  (`theorem5`: the trichotomy) and the radius of convergence `IsRadius` (`exists_radius`,
  `isRadius_unique`, `outside_unbounded`, `isRadius_dco`).
* Algebraic manipulations: sums (`ps_add`), Cauchy products (`ps_mul`, `cauchyC`) and reciprocals
  (`ps_recip`, `recipC`).
* **Theorem 6** (`theorem6`, `theorem6_R`): term-by-term differentiation inside the circle of
  convergence; the corollaries that `f` is infinitely differentiable (`corollary_smooth`,
  `iteratedDeriv_psf`), that the series is its Taylor series (`taylor_coeff`), continuity
  (`psf_contAt`), and uniqueness of power series expansions (`ps_unique`).
* `exp`, `sin`, `cos` defined by their power series (`cexpS`, `csinS`, `ccosS`), proved equal to
  Mathlib's (`cexpS_eq`, `csinS_eq`, `ccosS_eq`) and hence to Chapters 15/18's real functions
  (`real_agree`); `sin' = cos`, `cos' = −sin`, `exp' = exp` (`derivs`); `e^{iz} = cos z + i sin z`
  (`exp_I_mul`), `e^{−iz} = cos z − i sin z`, `sin z = (e^{iz} − e^{−iz})/2i`, `cos z = …`
  (`sin_cos_exp`), `e^{iπ} = −1` (`exp_I_pi`) and `e^{2πi/n}` an `n`-th root of `1`.
* Why real Taylor series have the radii they do: the series of `1/(1 + z²)` has radius exactly `1`
  (`invSq_radius`) because `1/(1 + z²)` blows up at `±i` (`invSq_no_extension_I`,
  `invSq_radius_explained`); the function `e^{−1/z²}` is not even continuous at `0` in the complex
  sense (`flat_not_contAt`).
* Power series centered at `a` (`psfAt`, `centered`), re-expansion about another point
  (`reexpand`), the preview of complex analysis (`complex_analysis_smooth`,
  `complex_analysis_taylor`, `comp_ps`, the expansion of `1/(1+z²)` about `1/2` with radius
  `√5/2`: `invSq_half`), `sin` unbounded on `ℂ` (`sin_unbounded`), **Liouville's Theorem**
  (`liouville`) and the Fundamental Theorem of Algebra from it (`fta_liouville`).
-/

import SpivakCalculus.Chapter26Problems
import SpivakCalculus.Chapter24ProblemsC
import SpivakCalculus.Chapter23Problems
import SpivakCalculus.Chapter20Text

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace Spivak
namespace Chapter27

open Filter Topology Set Chapter22 Chapter23
open Chapter26 (CSeqLim Lim ContAt CHasDeriv CDifferentiableAt cHasDeriv_iff contAt_iff_continuousAt)

noncomputable section

/-! ## Complex sequences -/

/-- Spivak's convergence of a complex sequence (Chapter 26's `CSeqLim`) is Mathlib's
`Tendsto s atTop (𝓝 l)`. -/
theorem cSeqLim_iff_tendsto {s : ℕ → ℂ} {l : ℂ} : CSeqLim s l ↔ Tendsto s atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun n hn => by rw [dist_eq_norm]; exact hN n (by omega)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by have := hN n hn.le; rwa [dist_eq_norm] at this⟩

/-- **Theorem 1.** If `aₙ = bₙ + i cₙ` and `l = β + i γ` (`bₙ, cₙ, β, γ` real), then
`lim aₙ = l` if and only if `lim bₙ = β` and `lim cₙ = γ`. -/
theorem theorem1 (a : ℕ → ℂ) (l : ℂ) :
    CSeqLim a l ↔ SeqLim (fun n => (a n).re) l.re ∧ SeqLim (fun n => (a n).im) l.im := by
  constructor
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩ <;> obtain ⟨N, hN⟩ := h ε hε <;>
      refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
    · rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    · rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  · rintro ⟨h1, h2⟩
    exact Chapter26.cSeqLim_of_re_im h1 h2

theorem cSeqLim_unique {s : ℕ → ℂ} {l m : ℂ} (hl : CSeqLim s l) (hm : CSeqLim s m) : l = m :=
  tendsto_nhds_unique (cSeqLim_iff_tendsto.mp hl) (cSeqLim_iff_tendsto.mp hm)

/-! ## Complex series -/

/-- The partial sums `sₙ = a₁ + ⋯ + aₙ` of a complex sequence (Spivak's convention, as in
Chapter 23's `psum`). -/
def cpsum (a : ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.Icc 1 n, a i

/-- `∑_{n=1}^∞ aₙ = l`: `lim sₙ = l`. -/
def CSumsTo (a : ℕ → ℂ) (l : ℂ) : Prop := CSeqLim (cpsum a) l

/-- **Definition.** `{aₙ}` is *summable* (the series `∑ aₙ` converges) if `lim sₙ` exists. -/
def CSummable (a : ℕ → ℂ) : Prop := ∃ l, CSumsTo a l

/-- **Definition.** `∑ aₙ` *converges absolutely* if the real series `∑ |aₙ|` converges. -/
def CAbsSummable (a : ℕ → ℂ) : Prop := IsSummable (fun n => ‖a n‖)

/-- The sum of a summable complex sequence (`0` if it is not summable). -/
def csum (a : ℕ → ℂ) : ℂ := by
  classical exact if h : CSummable a then Classical.choose h else 0

theorem cpsum_eq_range (a : ℕ → ℂ) (n : ℕ) : cpsum a n = ∑ i ∈ Finset.range n, a (i + 1) := by
  induction n with
  | zero => simp [cpsum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, cpsum, cpsum, Finset.sum_Icc_succ_top (by omega)]

theorem re_cpsum (a : ℕ → ℂ) (n : ℕ) : (cpsum a n).re = psum (fun i => (a i).re) n := by
  simp [cpsum, psum, Complex.re_sum]

theorem im_cpsum (a : ℕ → ℂ) (n : ℕ) : (cpsum a n).im = psum (fun i => (a i).im) n := by
  simp [cpsum, psum, Complex.im_sum]

theorem cSumsTo_iff_tendsto {a : ℕ → ℂ} {l : ℂ} :
    CSumsTo a l ↔ Tendsto (fun n => ∑ i ∈ Finset.range n, a (i + 1)) atTop (𝓝 l) := by
  rw [CSumsTo, cSeqLim_iff_tendsto, show cpsum a = fun n => ∑ i ∈ Finset.range n, a (i + 1) from
    funext (cpsum_eq_range a)]

theorem cSumsTo_of_hasSum {a : ℕ → ℂ} {l : ℂ} (h : HasSum (fun i => a (i + 1)) l) :
    CSumsTo a l :=
  cSumsTo_iff_tendsto.mpr h.tendsto_sum_nat

theorem cSumsTo_unique {a : ℕ → ℂ} {l m : ℂ} (hl : CSumsTo a l) (hm : CSumsTo a m) : l = m :=
  cSeqLim_unique hl hm

theorem cSumsTo_csum {a : ℕ → ℂ} (h : CSummable a) : CSumsTo a (csum a) := by
  unfold csum; rw [dif_pos h]; exact Classical.choose_spec h

theorem csum_eq {a : ℕ → ℂ} {l : ℂ} (h : CSumsTo a l) : csum a = l :=
  cSumsTo_unique (cSumsTo_csum ⟨l, h⟩) h

/-- **Theorem 2** (sum form).  With `aₙ = bₙ + i cₙ`, `∑ aₙ = β + i γ` if and only if
`∑ bₙ = β` and `∑ cₙ = γ`. -/
theorem theorem2_sums (a : ℕ → ℂ) (l : ℂ) :
    CSumsTo a l ↔ SumsTo (fun n => (a n).re) l.re ∧ SumsTo (fun n => (a n).im) l.im := by
  rw [CSumsTo, theorem1]
  simp only [re_cpsum, im_cpsum]
  rfl

/-- **Theorem 2.** `∑ aₙ` converges if and only if `∑ bₙ` and `∑ cₙ` both converge, and in
this case `∑ aₙ = ∑ bₙ + i ∑ cₙ`. -/
theorem theorem2 (a : ℕ → ℂ) :
    (CSummable a ↔ IsSummable (fun n => (a n).re) ∧ IsSummable (fun n => (a n).im)) ∧
    (CSummable a → csum a = ssum (fun n => (a n).re) + ssum (fun n => (a n).im) * Complex.I) := by
  have key : CSummable a ↔ IsSummable (fun n => (a n).re) ∧ IsSummable (fun n => (a n).im) := by
    constructor
    · rintro ⟨l, hl⟩
      obtain ⟨h1, h2⟩ := (theorem2_sums a l).mp hl
      exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · rintro ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
      refine ⟨β + γ * Complex.I, (theorem2_sums a _).mpr ?_⟩
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      exact ⟨hβ, hγ⟩
  refine ⟨key, fun h => csum_eq ((theorem2_sums a _).mpr ?_)⟩
  obtain ⟨h1, h2⟩ := key.mp h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  exact ⟨sumsTo_ssum h1, sumsTo_ssum h2⟩

/-- **Theorem 3.** `∑ aₙ` converges absolutely if and only if `∑ bₙ` and `∑ cₙ` both converge
absolutely (`|bₙ|, |cₙ| ≤ |aₙ| ≤ |bₙ| + |cₙ|` and the comparison test). -/
theorem theorem3 (a : ℕ → ℂ) :
    CAbsSummable a ↔ AbsSummable (fun n => (a n).re) ∧ AbsSummable (fun n => (a n).im) := by
  constructor
  · intro h
    exact ⟨Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun n _ => Complex.abs_re_le_norm _) h,
      Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun n _ => Complex.abs_im_le_norm _) h⟩
  · rintro ⟨h1, h2⟩
    exact Chapter23.theorem1 (fun n _ => norm_nonneg _) (fun n _ => Complex.norm_le_abs_re_add_abs_im _)
      (h1.add h2)

/-- Absolute summability in Spivak's sense is Mathlib's summability of `a₁, a₂, …`. -/
theorem cAbsSummable_iff {a : ℕ → ℂ} : CAbsSummable a ↔ Summable (fun i => ‖a (i + 1)‖) := by
  constructor
  · intro h
    have : AbsSummable (fun n => ‖a n‖) := by
      unfold AbsSummable; simpa only [abs_norm, CAbsSummable] using h
    simpa using t8_summable_of_abs this
  · intro h
    have := t8_abs_of_summable (a := fun n => ‖a n‖) h
    unfold AbsSummable at this; simpa only [abs_norm, CAbsSummable] using this

theorem cAbsSummable_hasSum {a : ℕ → ℂ} (h : CAbsSummable a) :
    HasSum (fun i => a (i + 1)) (∑' i, a (i + 1)) :=
  (Summable.of_norm (cAbsSummable_iff.mp h)).hasSum

/-- **Absolute convergence implies convergence** (from Theorems 2, 3 and Theorem 23-5). -/
theorem abs_conv_conv {a : ℕ → ℂ} (h : CAbsSummable a) : CSummable a := by
  obtain ⟨h1, h2⟩ := (theorem3 a).mp h
  exact (theorem2 a).1.mpr ⟨Chapter23.theorem5 h1, Chapter23.theorem5 h2⟩

/-- A complex *rearrangement*: `bₙ = a_{f(n)}` for a bijection `f` of `ℕ` fixing `0`. -/
def CIsRearrangement (a b : ℕ → ℂ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = 0 ∧ Function.Bijective f ∧ ∀ n ≥ 1, b n = a (f n)

/-- **Rearrangements of absolutely convergent series** have the same sum ("similar reasoning",
via Theorem 23-8 on real and imaginary parts). -/
theorem rearrangement {a b : ℕ → ℂ} (ha : CAbsSummable a) (hr : CIsRearrangement a b) :
    CAbsSummable b ∧ CSumsTo b (csum a) := by
  obtain ⟨f, hf0, hfb, hfab⟩ := hr
  obtain ⟨h1, h2⟩ := (theorem3 a).mp ha
  have r1 : IsRearrangement (fun n => (a n).re) (fun n => (b n).re) :=
    ⟨f, hf0, hfb, fun n hn => by show (b n).re = (a (f n)).re; rw [hfab n hn]⟩
  have r2 : IsRearrangement (fun n => (a n).im) (fun n => (b n).im) :=
    ⟨f, hf0, hfb, fun n hn => by show (b n).im = (a (f n)).im; rw [hfab n hn]⟩
  obtain ⟨hb1, hs1, -⟩ := Chapter23.theorem8 h1 r1
  obtain ⟨hb2, hs2, -⟩ := Chapter23.theorem8 h2 r2
  refine ⟨(theorem3 b).mpr ⟨hb1, hb2⟩, (theorem2_sums b _).mpr ?_⟩
  have hs := cSumsTo_csum (abs_conv_conv ha)
  obtain ⟨e1, e2⟩ := (theorem2_sums a _).mp hs
  rw [← ssum_eq e1, ← ssum_eq e2]
  exact ⟨hs1, hs2⟩

end

noncomputable section

/-! ## Complex power series -/

/-- The `n`-th term (series indexed from `1`, as in Chapter 23) of the power series
`∑_{k=0}^∞ aₖ zᵏ`, namely `a_{n-1} z^{n-1}` (compare Chapter 24's `pst`). -/
def cpst (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ := a (n - 1) * z ^ (n - 1)

@[simp] theorem cpst_succ (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : cpst a (n + 1) z = a n * z ^ n := by
  simp [cpst]

/-- The power series `∑ aₙ zⁿ` converges at `z`. -/
def PSConv (a : ℕ → ℂ) (z : ℂ) : Prop := CSummable (fun n => cpst a n z)

/-- The power series `∑ aₙ zⁿ` converges absolutely at `z`. -/
def PSAbs (a : ℕ → ℂ) (z : ℂ) : Prop := CAbsSummable (fun n => cpst a n z)

/-- The function `f(z) = ∑_{n=0}^∞ aₙ zⁿ` defined by the power series. -/
def psf (a : ℕ → ℂ) (z : ℂ) : ℂ := csum (fun n => cpst a n z)

variable {a b : ℕ → ℂ} {z w : ℂ}

theorem psAbs_iff : PSAbs a z ↔ Summable (fun n => ‖a n * z ^ n‖) := by
  unfold PSAbs; rw [cAbsSummable_iff]; simp

theorem PSAbs.conv (h : PSAbs a z) : PSConv a z := abs_conv_conv h

theorem psf_of_hasSum {l : ℂ} (h : HasSum (fun n => a n * z ^ n) l) : psf a z = l :=
  csum_eq (cSumsTo_of_hasSum (by simpa using h))

theorem psf_hasSum (h : PSAbs a z) : HasSum (fun n => a n * z ^ n) (psf a z) := by
  have hs : Summable (fun n => a n * z ^ n) := (psAbs_iff.mp h).of_norm
  rw [psf_of_hasSum hs.hasSum]; exact hs.hasSum

theorem psf_eq_tsum (h : PSAbs a z) : psf a z = ∑' n, a n * z ^ n := (psf_hasSum h).tsum_eq.symm

theorem psAbs_of_summable (h : Summable (fun n => a n * z ^ n)) : PSAbs a z :=
  psAbs_iff.mpr h.norm

theorem psAbs_zero (a : ℕ → ℂ) : PSAbs a 0 := by
  rw [psAbs_iff]
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [zero_pow hn]

theorem psf_zero (a : ℕ → ℂ) : psf a 0 = a 0 := by
  apply psf_of_hasSum
  convert hasSum_single (f := fun n => a n * (0 : ℂ) ^ n) 0 (fun n hn => by simp [zero_pow hn])
  simp

/-- A convergent series has bounded terms. -/
theorem terms_bdd_of_conv (h : PSConv a w) : ∃ M, ∀ n, ‖a n * w ^ n‖ ≤ M := by
  obtain ⟨l, hl⟩ := h
  have ht := cSumsTo_iff_tendsto.mp hl
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), cpst a (i + 1) w -
      ∑ i ∈ Finset.range n, cpst a (i + 1) w) atTop (𝓝 (l - l)) :=
    (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  simp only [Finset.sum_range_succ, add_sub_cancel_left, sub_self, cpst_succ] at h2
  obtain ⟨M, hM⟩ := h2.norm.bddAbove_range
  exact ⟨M, fun n => hM ⟨n, by simp⟩⟩

/-- The heart of **Theorem 4**: if the terms `aₙ w₀ⁿ` are bounded (`≤ M`) and `|z| < |w₀|`, then
`∑ nᵏ |aₙ zⁿ|` converges (compare with `M nᵏ |z/w₀|ⁿ`). -/
theorem abs_of_bdd {M : ℝ} (hM : ∀ n, ‖a n * w ^ n‖ ≤ M) (hz : ‖z‖ < ‖w‖) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * ‖a n * z ^ n‖) := by
  have hw : 0 < ‖w‖ := (norm_nonneg z).trans_lt hz
  set r := ‖z‖ / ‖w‖
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hw).mpr hz
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k (r := r)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)).mul_left M
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
  have e : ‖a n * z ^ n‖ = ‖a n * w ^ n‖ * r ^ n := by
    simp only [norm_mul, norm_pow, r, div_pow]
    field_simp
  rw [e]
  have : ‖a n * w ^ n‖ * r ^ n ≤ M * r ^ n := mul_le_mul_of_nonneg_right (hM n) (by positivity)
  calc (n : ℝ) ^ k * (‖a n * w ^ n‖ * r ^ n) ≤ (n : ℝ) ^ k * (M * r ^ n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = M * ((n : ℝ) ^ k * r ^ n) := by ring

/-- The coefficients `(n+1) a_{n+1}` of the differentiated series `∑ n aₙ zⁿ⁻¹`. -/
def dco (a : ℕ → ℂ) (n : ℕ) : ℂ := (n + 1) * a (n + 1)

/-- The differentiated series, as a function: `∑_{n=1}^∞ n aₙ zⁿ⁻¹`. -/
theorem dco_term (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    dco a n * z ^ n = ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ (n + 1 - 1) := by
  simp [dco]

/-- Absolute convergence of the differentiated series when the terms `aₙ wⁿ` are bounded and
`|z| < |w|`. -/
theorem dco_abs_of_bdd {M : ℝ} (hM : ∀ n, ‖a n * w ^ n‖ ≤ M) (hz : ‖z‖ < ‖w‖) :
    PSAbs (dco a) z := by
  obtain ⟨r, hzr, hrw⟩ := exists_between hz
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  have hs := abs_of_bdd hM (z := (r : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact hrw) 1
  have hs' := ((summable_nat_add_iff 1).mpr hs).mul_left (1 / r)
  rw [psAbs_iff]
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs'
  simp only [dco, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    pow_one, Nat.cast_add, Nat.cast_one]
  have h1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [h1, pow_succ]
  have hzn : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hzr.le n
  have : ((n : ℝ) + 1) * ‖a (n + 1)‖ * ‖z‖ ^ n ≤ ((n : ℝ) + 1) * ‖a (n + 1)‖ * r ^ n :=
    mul_le_mul_of_nonneg_left hzn (by positivity)
  calc ((n : ℝ) + 1) * ‖a (n + 1)‖ * ‖z‖ ^ n ≤ ((n : ℝ) + 1) * ‖a (n + 1)‖ * r ^ n := this
    _ = 1 / r * (((n : ℝ) + 1) * (‖a (n + 1)‖ * (r ^ n * r))) := by field_simp

/-- **Theorem 4.** If `∑ aₙ z₀ⁿ` converges (for some `z₀ ≠ 0`) and `|z| < |z₀|`, then
`∑ aₙ zⁿ` and `∑ n aₙ zⁿ⁻¹` both converge absolutely. -/
theorem theorem4 {z₀ : ℂ} (h : PSConv a z₀) (hz : ‖z‖ < ‖z₀‖) : PSAbs a z ∧ PSAbs (dco a) z := by
  obtain ⟨M, hM⟩ := terms_bdd_of_conv h
  refine ⟨psAbs_iff.mpr ?_, dco_abs_of_bdd hM hz⟩
  simpa using abs_of_bdd hM hz 0

theorem psConv_zero (a : ℕ → ℂ) : PSConv a 0 := (psAbs_zero a).conv

/-- **Theorem 5.** For any power series `∑ aₙ zⁿ` exactly one of the following holds (we prove
that one of them holds): (1) it converges only for `z = 0`; (2) it converges absolutely for all
`z`; (3) there is `R > 0` such that it converges absolutely for `|z| < R` and diverges for
`|z| > R`. -/
theorem theorem5 (a : ℕ → ℂ) :
    (∀ z, PSConv a z → z = 0) ∨ (∀ z, PSAbs a z) ∨
    ∃ R > 0, (∀ z, ‖z‖ < R → PSAbs a z) ∧ (∀ z, R < ‖z‖ → ¬ PSConv a z) := by
  set S : Set ℝ := {x | ∃ w, ‖w‖ = x ∧ PSConv a w}
  have h0 : (0 : ℝ) ∈ S := ⟨0, by simp, psConv_zero a⟩
  by_cases hb : BddAbove S
  · set R := sSup S
    have hR0 : 0 ≤ R := le_csSup hb h0
    have hout : ∀ z, R < ‖z‖ → ¬ PSConv a z := fun z hz hc =>
      absurd (le_csSup hb ⟨z, rfl, hc⟩) (not_le.mpr hz)
    rcases hR0.eq_or_lt with h | h
    · left
      intro z hz
      have : ‖z‖ ≤ R := le_csSup hb ⟨z, rfl, hz⟩
      rw [← h] at this
      exact norm_le_zero_iff.mp this
    · right; right
      refine ⟨R, h, fun z hz => ?_, hout⟩
      obtain ⟨x, ⟨w, rfl, hw⟩, hzx⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hz
      exact (theorem4 hw hzx).1
  · right; left
    intro z
    obtain ⟨x, ⟨w, rfl, hw⟩, hzx⟩ := not_bddAbove_iff.mp hb ‖z‖
    exact (theorem4 hw hzx).1

/-- `R` (possibly `0` or `∞`) is *the radius of convergence* of `∑ aₙ zⁿ`: the series converges
absolutely for `|z| < R` and diverges for `|z| > R`. -/
def IsRadius (a : ℕ → ℂ) (R : ENNReal) : Prop :=
  (∀ z : ℂ, ENNReal.ofReal ‖z‖ < R → PSAbs a z) ∧
  (∀ z : ℂ, R < ENNReal.ofReal ‖z‖ → ¬ PSConv a z)

theorem norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

/-- Every power series has a radius of convergence (Theorem 5), and it is unique. -/
theorem exists_radius (a : ℕ → ℂ) : ∃ R, IsRadius a R := by
  rcases theorem5 a with h | h | ⟨R, hR, h1, h2⟩
  · refine ⟨0, fun z hz => absurd hz (not_lt_zero'), fun z hz hc => ?_⟩
    have := h z hc
    subst this
    simp at hz
  · exact ⟨⊤, fun z _ => h z, fun z hz => absurd hz (not_lt.mpr le_top)⟩
  · refine ⟨ENNReal.ofReal R, fun z hz => h1 z ?_, fun z hz => h2 z ?_⟩
    · exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hz
    · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le).mp hz

theorem isRadius_unique {R R' : ENNReal} (h : IsRadius a R) (h' : IsRadius a R') : R = R' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨x, hx0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    exact h.2 (x : ℂ) (by rwa [norm_ofReal_nonneg hx0]) (h'.1 x (by rwa [norm_ofReal_nonneg hx0])).conv
  · obtain ⟨x, hx0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    exact h'.2 (x : ℂ) (by rwa [norm_ofReal_nonneg hx0]) (h.1 x (by rwa [norm_ofReal_nonneg hx0])).conv

/-- Outside the circle of convergence the terms `aₙ zⁿ` are not even bounded. -/
theorem outside_unbounded {R : ENNReal} (hR : IsRadius a R) (hz : R < ENNReal.ofReal ‖z‖) :
    ¬ ∃ M, ∀ n, ‖a n * z ^ n‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨x, hx0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  have hxz : x < ‖z‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0).mp h2
  have habs : PSAbs a (x : ℂ) :=
    psAbs_iff.mpr (by simpa using abs_of_bdd hM (z := (x : ℂ)) (by rwa [norm_ofReal_nonneg hx0]) 0)
  exact hR.2 x (by rwa [norm_ofReal_nonneg hx0]) habs.conv

/-- If `|z| > R` the terms `n aₙ zⁿ⁻¹` are unbounded too, so the radius of convergence of
`∑ n aₙ zⁿ⁻¹` is also exactly `R`. -/
theorem isRadius_dco {R : ENNReal} (hR : IsRadius a R) : IsRadius (dco a) R := by
  constructor
  · intro z hz
    obtain ⟨x, hx0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
    have hzx : ‖z‖ < x := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp h1 |>.trans_le
      le_rfl
    exact (theorem4 (hR.1 (x : ℂ) (by rwa [norm_ofReal_nonneg hx0])).conv
      (by rwa [norm_ofReal_nonneg hx0])).2
  · intro z hz hc
    obtain ⟨M, hM⟩ := terms_bdd_of_conv hc
    apply outside_unbounded hR hz
    refine ⟨max ‖a 0‖ (M * ‖z‖), fun n => ?_⟩
    rcases n with _ | n
    · simp
    · refine le_max_of_le_right ?_
      have h := hM n
      simp only [dco, norm_mul, norm_pow] at h ⊢
      have h1 : 1 ≤ ‖((n : ℂ) + 1)‖ := by
        rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      calc ‖a (n + 1)‖ * ‖z‖ ^ (n + 1) = (‖a (n + 1)‖ * ‖z‖ ^ n) * ‖z‖ := by ring
        _ ≤ (‖((n : ℂ) + 1)‖ * ‖a (n + 1)‖ * ‖z‖ ^ n) * ‖z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          nlinarith [norm_nonneg (a (n + 1)), pow_nonneg (norm_nonneg z) n,
            mul_nonneg (norm_nonneg (a (n + 1))) (pow_nonneg (norm_nonneg z) n)]
        _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-! ### Algebraic manipulations -/

/-- Sums: if both series converge absolutely at `z`, so does `∑ (aₙ + bₙ) zⁿ`, and
`h(z) = f(z) + g(z)`. -/
theorem ps_add (ha : PSAbs a z) (hb : PSAbs b z) :
    PSAbs (fun n => a n + b n) z ∧ psf (fun n => a n + b n) z = psf a z + psf b z := by
  have h := (psf_hasSum ha).add (psf_hasSum hb)
  simp only [← add_mul] at h
  exact ⟨psAbs_of_summable h.summable, psf_of_hasSum h⟩

/-- The Cauchy product coefficients `cₙ = ∑_{k=0}^n aₖ bₙ₋ₖ`. -/
def cauchyC (a b : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

theorem cauchyC_term (a b : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    cauchyC a b n * z ^ n = ∑ k ∈ Finset.range (n + 1), (a k * z ^ k) * (b (n - k) * z ^ (n - k)) := by
  rw [cauchyC, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' this]]
  ring

/-- Products: the Cauchy product `∑ cₙ zⁿ` converges absolutely and `h(z) = f(z) g(z)`. -/
theorem ps_mul (ha : PSAbs a z) (hb : PSAbs b z) :
    PSAbs (cauchyC a b) z ∧ psf (cauchyC a b) z = psf a z * psf b z := by
  have h1 := psAbs_iff.mp ha
  have h2 := psAbs_iff.mp hb
  have hs := summable_norm_sum_mul_range_of_summable_norm h1 h2
  simp only [← cauchyC_term] at hs
  have hab : PSAbs (cauchyC a b) z := psAbs_iff.mpr hs
  refine ⟨hab, ?_⟩
  rw [psf_eq_tsum hab, psf_eq_tsum ha, psf_eq_tsum hb,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2]
  simp only [cauchyC_term]

/-- Radius form of the sum and product rules: if both radii are `≥ R`, then inside the circle of
radius `R` the series `∑ (aₙ + bₙ) zⁿ` and the Cauchy product converge (absolutely) to `f + g`
and `f g`. -/
theorem ps_add_mul_radius {R R₁ R₂ : ENNReal} (ha : IsRadius a R₁) (hb : IsRadius b R₂)
    (h₁ : R ≤ R₁) (h₂ : R ≤ R₂) (z : ℂ) (hz : ENNReal.ofReal ‖z‖ < R) :
    (PSAbs (fun n => a n + b n) z ∧ psf (fun n => a n + b n) z = psf a z + psf b z) ∧
    (PSAbs (cauchyC a b) z ∧ psf (cauchyC a b) z = psf a z * psf b z) :=
  ⟨ps_add (ha.1 z (hz.trans_le h₁)) (hb.1 z (hz.trans_le h₂)),
    ps_mul (ha.1 z (hz.trans_le h₁)) (hb.1 z (hz.trans_le h₂))⟩

/-- The coefficients of `1/f` (for `a₀ ≠ 0`): `b₀ = 1/a₀`, `a₀bₙ + a₁bₙ₋₁ + ⋯ + aₙb₀ = 0`. -/
def recipC (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1 / a 0
  | n + 1 => -(1 / a 0) * ∑ k : Fin (n + 1), recipC a k * a (n + 1 - k)
decreasing_by all_goals (have := k.isLt; omega)

theorem recipC_succ (a : ℕ → ℂ) (n : ℕ) :
    recipC a (n + 1) = -(1 / a 0) * ∑ k ∈ Finset.range (n + 1), recipC a k * a (n + 1 - k) := by
  rw [recipC, Fin.sum_univ_eq_sum_range (fun k => recipC a k * a (n + 1 - k))]

theorem recipC_spec (h0 : a 0 ≠ 0) (n : ℕ) : cauchyC a (recipC a) n = if n = 0 then 1 else 0 := by
  rcases n with _ | m
  · simp [cauchyC, recipC, h0]
  · simp only [Nat.add_one_ne_zero, if_false]
    unfold cauchyC
    rw [← Finset.sum_range_reflect, Finset.sum_range_succ]
    simp only [show m + 1 + 1 - 1 - (m + 1) = 0 by omega, Nat.sub_zero]
    have e : ∑ j ∈ Finset.range (m + 1), a (m + 1 + 1 - 1 - j) * recipC a (m + 1 - (m + 1 + 1 - 1 - j)) =
        ∑ j ∈ Finset.range (m + 1), recipC a j * a (m + 1 - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show m + 1 - (m + 1 + 1 - 1 - j) = j by omega, show m + 1 + 1 - 1 - j = m + 1 - j by omega]
      ring
    rw [e, recipC_succ]
    field_simp
    ring

/-- The geometric bound `|bₙ| ≤ (1/|a₀|) (K/ρ)ⁿ`, `K = 1 + M/|a₀|`, for the coefficients of `1/f`
when `|aₙ| ρⁿ ≤ M`. -/
theorem recipC_bound (h0 : a 0 ≠ 0) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (ha : ∀ n, ‖a n‖ * ρ ^ n ≤ M) (n : ℕ) :
    ‖recipC a n‖ ≤ (1 / ‖a 0‖) * ((1 + M / ‖a 0‖) / ρ) ^ n := by
  have hA : 0 < ‖a 0‖ := norm_pos_iff.mpr h0
  set K := 1 + M / ‖a 0‖ with hK
  have hK1 : 0 < K - 1 := by rw [hK]; simp; positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [recipC]
    · rw [recipC_succ, norm_mul, norm_neg, norm_div, norm_one]
      have hsum : ‖∑ k ∈ Finset.range (n + 1), recipC a k * a (n + 1 - k)‖ ≤
          ∑ k ∈ Finset.range (n + 1), (1 / ‖a 0‖) * (K / ρ) ^ k * (M / ρ ^ (n + 1 - k)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        have hk := Finset.mem_range.mp hk
        refine mul_le_mul (ih k (by omega)) ?_ (norm_nonneg _) (by positivity)
        rw [le_div_iff₀ (by positivity)]; exact ha _
      have hgeom : ∑ k ∈ Finset.range (n + 1), (1 / ‖a 0‖) * (K / ρ) ^ k * (M / ρ ^ (n + 1 - k)) =
          (1 / ‖a 0‖) * M / ρ ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), K ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_range.mp hk
        have : ρ ^ (n + 1) = ρ ^ k * ρ ^ (n + 1 - k) := by rw [← pow_add]; congr 1; omega
        rw [div_pow, this]
        field_simp
      have hg : (∑ k ∈ Finset.range (n + 1), K ^ k) * (K - 1) = K ^ (n + 1) - 1 := geom_sum_mul K _
      have hg' : (∑ k ∈ Finset.range (n + 1), K ^ k) ≤ K ^ (n + 1) / (K - 1) := by
        rw [le_div_iff₀ hK1, hg]; linarith
      calc 1 / ‖a 0‖ * ‖∑ k ∈ Finset.range (n + 1), recipC a k * a (n + 1 - k)‖
          ≤ 1 / ‖a 0‖ * ((1 / ‖a 0‖) * M / ρ ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), K ^ k) := by
            rw [← hgeom]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ‖a 0‖ * ((1 / ‖a 0‖) * M / ρ ^ (n + 1) * (K ^ (n + 1) / (K - 1))) := by
            gcongr
        _ = (1 / ‖a 0‖) * (K / ρ) ^ (n + 1) := by
            have : K - 1 = M / ‖a 0‖ := by rw [hK]; ring
            rw [this, div_pow]
            field_simp

/-- **Reciprocals.** If `∑ aₙ zⁿ` has radius of convergence `> 0` (it converges at some `w ≠ 0`)
and `a₀ ≠ 0`, then there is a power series `∑ bₙ zⁿ` with radius of convergence `> 0` which
represents `1/f` near `0`. -/
theorem ps_recip (h0 : a 0 ≠ 0) (hw : w ≠ 0) (hc : PSConv a w) :
    ∃ r > 0, ∀ z, ‖z‖ < r → PSAbs a z ∧ PSAbs (recipC a) z ∧ psf a z * psf (recipC a) z = 1 := by
  obtain ⟨M₀, hM₀⟩ := terms_bdd_of_conv hc
  set M := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ρ := ‖w‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hw
  have hA : 0 < ‖a 0‖ := norm_pos_iff.mpr h0
  set K := 1 + M / ‖a 0‖
  have hK : 1 ≤ K := by simp only [K]; linarith [div_pos hM hA]
  have hbd : ∀ n, ‖a n‖ * ρ ^ n ≤ M := fun n => by
    have := hM₀ n; rw [norm_mul, norm_pow] at this; exact this.trans (le_max_left _ _)
  refine ⟨ρ / K, div_pos hρ (by linarith), fun z hz => ?_⟩
  have hzρ : ‖z‖ < ρ := hz.trans_le (div_le_self hρ.le hK)
  have haz : PSAbs a z := (theorem4 hc hzρ).1
  have hq : ‖z‖ * K / ρ < 1 := by
    rw [div_lt_one hρ]; rwa [lt_div_iff₀ (by linarith)] at hz
  have hbz : PSAbs (recipC a) z := by
    rw [psAbs_iff]
    have hg := (summable_geometric_of_lt_one (by positivity) hq).mul_left (1 / ‖a 0‖)
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg
    rw [norm_mul, norm_pow]
    calc ‖recipC a n‖ * ‖z‖ ^ n ≤ (1 / ‖a 0‖) * (K / ρ) ^ n * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (recipC_bound h0 hρ hM hbd n) (by positivity)
      _ = 1 / ‖a 0‖ * (‖z‖ * K / ρ) ^ n := by rw [div_pow, div_pow, mul_pow]; ring
  refine ⟨haz, hbz, ?_⟩
  rw [← (ps_mul haz hbz).2]
  apply psf_of_hasSum
  convert hasSum_single (f := fun n => cauchyC a (recipC a) n * z ^ n) 0 (fun n hn => by
    simp [recipC_spec h0, hn]) using 1
  simp [recipC_spec h0]

end

noncomputable section

variable {a b : ℕ → ℂ} {z w : ℂ}

/-! ### Theorem 6: term-by-term differentiation -/

/-- The difference quotient of `zⁿ` (the identity used in Spivak's proof):
`((z + h)ⁿ − zⁿ)/h = (z + h)ⁿ⁻¹ + z(z + h)ⁿ⁻² + ⋯ + zⁿ⁻¹`, and hence, if `|z|, |z + h| ≤ |z₀|`,
`|((z + h)ⁿ − zⁿ)/h| ≤ n|z₀|ⁿ⁻¹`. -/
theorem diff_quot_pow (n : ℕ) {h z₀ : ℂ} (hh : h ≠ 0) (hz : ‖z‖ ≤ ‖z₀‖) (hzh : ‖z + h‖ ≤ ‖z₀‖) :
    ((z + h) ^ n - z ^ n) / h = ∑ k ∈ Finset.range n, (z + h) ^ k * z ^ (n - 1 - k) ∧
    ‖((z + h) ^ n - z ^ n) / h‖ ≤ n * ‖z₀‖ ^ (n - 1) := by
  have e : ((z + h) ^ n - z ^ n) / h = ∑ k ∈ Finset.range n, (z + h) ^ k * z ^ (n - 1 - k) := by
    rw [div_eq_iff hh]
    have := Commute.geom_sum₂_mul (Commute.all (z + h) z) n
    rw [add_sub_cancel_left] at this
    rw [← this]
  refine ⟨e, ?_⟩
  rw [e]
  calc ‖∑ k ∈ Finset.range n, (z + h) ^ k * z ^ (n - 1 - k)‖
      ≤ ∑ k ∈ Finset.range n, ‖(z + h) ^ k * z ^ (n - 1 - k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ‖z₀‖ ^ (n - 1) := Finset.sum_le_sum fun k hk => by
        have hk := Finset.mem_range.mp hk
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖z + h‖ ^ k * ‖z‖ ^ (n - 1 - k) ≤ ‖z₀‖ ^ k * ‖z₀‖ ^ (n - 1 - k) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzh _)
                (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
          _ = ‖z₀‖ ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    _ = n * ‖z₀‖ ^ (n - 1) := by simp

/-- **Theorem 6** (Mathlib form): if `∑ aₙ z₀ⁿ` converges and `|z| < |z₀|`, then `f = ∑ aₙ zⁿ`
is differentiable at `z` with `f'(z) = ∑ n aₙ zⁿ⁻¹`. -/
theorem hasDerivAt_psf {z₀ : ℂ} (h : PSConv a z₀) (hz : ‖z‖ < ‖z₀‖) :
    HasDerivAt (psf a) (psf (dco a) z) z := by
  obtain ⟨r, hzr, hrz0⟩ := exists_between hz
  have hr : 0 < r := (norm_nonneg z).trans_lt hzr
  obtain ⟨M, hM⟩ := terms_bdd_of_conv h
  have hu : Summable (fun n : ℕ => (n : ℝ) * ‖a n‖ * r ^ (n - 1)) := by
    have hs := abs_of_bdd hM (z := (r : ℂ)) (by rwa [norm_ofReal_nonneg hr.le]) 1
    refine (hs.mul_left (1 / r)).congr (fun n => ?_)
    rcases n with _ | n
    · simp
    · simp only [norm_mul, norm_pow, norm_ofReal_nonneg hr.le, pow_one, Nat.add_sub_cancel,
        pow_succ]
      field_simp
  have hbound : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖a n * ((n : ℂ) * y ^ (n - 1))‖ ≤ (n : ℝ) * ‖a n‖ * r ^ (n - 1) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have : ‖y‖ ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (norm_nonneg _) hy.le _
    calc ‖a n‖ * ((n : ℝ) * ‖y‖ ^ (n - 1)) ≤ ‖a n‖ * ((n : ℝ) * r ^ (n - 1)) := by gcongr
      _ = (n : ℝ) * ‖a n‖ * r ^ (n - 1) := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n (y : ℂ) => a n * y ^ n)
    (g' := fun n y => a n * ((n : ℂ) * y ^ (n - 1))) hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul (a n)) hbound
    (Metric.mem_ball_self hr) (psAbs_iff.mp (psAbs_zero a)).of_norm (y := z) (by simpa using hzr)
  have hev : psf a =ᶠ[𝓝 z] fun y => ∑' n, a n * y ^ n := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) ‖z₀‖ by simpa using hz)]
      with y hy
    exact psf_eq_tsum (theorem4 h (by simpa using hy)).1
  have hval : ∑' n, a n * ((n : ℂ) * z ^ (n - 1)) = psf (dco a) z := by
    have hs : Summable (fun n => a n * ((n : ℂ) * z ^ (n - 1))) :=
      Summable.of_norm_bounded hu (fun n => hbound n z (by simpa using hzr))
    rw [hs.tsum_eq_zero_add, psf_eq_tsum (theorem4 h hz).2]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, dco, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    congr 1; funext n; ring
  rw [← hval]
  exact hd.congr_of_eventuallyEq hev

/-- **Theorem 6.** If `∑ aₙ zⁿ` converges at `z₀` and `|z| < |z₀|` — in particular for all `z`
inside the circle of convergence — then `f(z) = ∑ aₙ zⁿ` is differentiable at `z` (in the sense of
Chapter 26) and `f'(z) = ∑_{n=1}^∞ n aₙ zⁿ⁻¹`. -/
theorem theorem6 {z₀ : ℂ} (h : PSConv a z₀) (hz : ‖z‖ < ‖z₀‖) :
    CHasDeriv (psf a) z (psf (dco a) z) :=
  cHasDeriv_iff.mpr (hasDerivAt_psf h hz)

/-- A point strictly inside the circle of convergence lies inside a smaller circle through a
point where the series converges. -/
theorem exists_conv_between {R : ENNReal} (hR : IsRadius a R) (hz : ENNReal.ofReal ‖z‖ < R) :
    ∃ z₀ : ℂ, PSAbs a z₀ ∧ ‖z‖ < ‖z₀‖ ∧ ENNReal.ofReal ‖z₀‖ < R := by
  obtain ⟨x, hx0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hz
  refine ⟨x, hR.1 _ (by rwa [norm_ofReal_nonneg hx0]), ?_, by rwa [norm_ofReal_nonneg hx0]⟩
  rw [norm_ofReal_nonneg hx0]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mp h1

/-- **Theorem 6** (radius form): with radius of convergence `R > 0`, `f` is differentiable at
every `z` with `|z| < R`, and `f'(z) = ∑ n aₙ zⁿ⁻¹`. -/
theorem theorem6_R {R : ENNReal} (hR : IsRadius a R) (hz : ENNReal.ofReal ‖z‖ < R) :
    CHasDeriv (psf a) z (psf (dco a) z) := by
  obtain ⟨z₀, h₀, hzz, -⟩ := exists_conv_between hR hz
  exact theorem6 h₀.conv hzz

/-- The open disc `{z : |z| < R}` is open. -/
theorem isOpen_disc (R : ENNReal) : IsOpen {z : ℂ | ENNReal.ofReal ‖z‖ < R} :=
  isOpen_lt (ENNReal.continuous_ofReal.comp continuous_norm) continuous_const

/-- `f` is continuous inside its circle of convergence (a differentiable function is
continuous, Problem 26-8). -/
theorem psf_contAt {R : ENNReal} (hR : IsRadius a R) (hz : ENNReal.ofReal ‖z‖ < R) :
    ContAt (psf a) z :=
  Chapter26.contAt_of_hasDeriv (theorem6_R hR hz)

/-- The iterated differentiated coefficients: `(dcoᵏ a)ₙ = (n+k)(n+k-1)⋯(n+1) a_{n+k}`. -/
theorem dco_iter (a : ℕ → ℂ) (k n : ℕ) :
    (dco^[k] a) n = ((n + k).descFactorial k : ℂ) * a (n + k) := by
  induction k generalizing a n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [dco]
    rw [show n + (k + 1) = n + k + 1 by ring, Nat.succ_descFactorial_succ]
    push_cast; ring

theorem isRadius_dco_iter {R : ENNReal} (hR : IsRadius a R) (k : ℕ) : IsRadius (dco^[k] a) R := by
  induction k with
  | zero => exact hR
  | succ k ih => rw [Function.iterate_succ_apply']; exact isRadius_dco ih

/-- **Corollary** (infinite differentiability): inside the circle of convergence the functions
`f⁽ᵏ⁾ = ∑ (dcoᵏ a)ₙ zⁿ` form a sequence of successive derivatives. -/
theorem corollary_smooth {R : ENNReal} (hR : IsRadius a R) (k : ℕ) (hz : ENNReal.ofReal ‖z‖ < R) :
    CHasDeriv (psf (dco^[k] a)) z (psf (dco^[k + 1] a) z) := by
  rw [Function.iterate_succ_apply']
  exact theorem6_R (isRadius_dco_iter hR k) hz

/-- Mathlib's iterated derivatives of `f = ∑ aₙ zⁿ` inside the circle of convergence are the
functions `∑ (dcoᵏ a)ₙ zⁿ`. -/
theorem iteratedDeriv_psf {R : ENNReal} (hR : IsRadius a R) (k : ℕ) :
    ∀ z : ℂ, ENNReal.ofReal ‖z‖ < R → iteratedDeriv k (psf a) z = psf (dco^[k] a) z := by
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (psf a) =ᶠ[𝓝 z] psf (dco^[k] a) := by
      filter_upwards [(isOpen_disc R).mem_nhds hz] with y hy using ih y hy
    rw [hev.deriv_eq]
    exact (cHasDeriv_iff.mp (corollary_smooth hR k hz)).deriv

/-- **Corollary** (the power series is the Taylor series at `0`): `aₖ = f⁽ᵏ⁾(0)/k!`. -/
theorem taylor_coeff {R : ENNReal} (hR : IsRadius a R) (hR0 : 0 < R) (k : ℕ) :
    a k = psf (dco^[k] a) 0 / k.factorial ∧ a k = iteratedDeriv k (psf a) 0 / k.factorial := by
  have h1 : psf (dco^[k] a) 0 = k.factorial * a k := by
    rw [psf_zero, dco_iter, zero_add, Nat.descFactorial_self]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine ⟨by rw [h1]; field_simp, ?_⟩
  rw [iteratedDeriv_psf hR k 0 (by simpa using hR0), h1]; field_simp

/-- The radius of convergence dominates any disc on which the series converges. -/
theorem le_radius {R : ENNReal} (hR : IsRadius a R) {r : ℝ} (hr : ∀ z : ℂ, ‖z‖ < r → PSConv a z) :
    ENNReal.ofReal r ≤ R := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hx0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hxr : x < r := by
    by_contra hh; push_neg at hh
    exact absurd h2 (not_lt.mpr (ENNReal.ofReal_le_ofReal hh))
  exact hR.2 (x : ℂ) (by rwa [norm_ofReal_nonneg hx0]) (hr _ (by rwa [norm_ofReal_nonneg hx0]))

/-- **Uniqueness of power series expansions.** If `∑ aₙ zⁿ` and `∑ bₙ zⁿ` converge and agree for
`|z| < r` (`r > 0`), then `aₙ = bₙ` for all `n` (both are `f⁽ⁿ⁾(0)/n!`). -/
theorem ps_unique {r : ℝ} (hr : 0 < r) (ha : ∀ z : ℂ, ‖z‖ < r → PSConv a z)
    (hb : ∀ z : ℂ, ‖z‖ < r → PSConv b z) (heq : ∀ z : ℂ, ‖z‖ < r → psf a z = psf b z) : a = b := by
  obtain ⟨Ra, hRa⟩ := exists_radius a
  obtain ⟨Rb, hRb⟩ := exists_radius b
  have hra := le_radius hRa ha
  have hrb := le_radius hRb hb
  have hr' : (0 : ENNReal) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  funext k
  rw [(taylor_coeff hRa (hr'.trans_le hra) k).2, (taylor_coeff hRb (hr'.trans_le hrb) k).2]
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with y hy
  exact heq y (by simpa using hy)

/-! ## `exp`, `sin` and `cos` for complex arguments -/

/-- Coefficients of `eᶻ = 1 + z/1! + z²/2! + ⋯`. -/
def expC (n : ℕ) : ℂ := 1 / n.factorial
/-- Coefficients of `sin z = z − z³/3! + z⁵/5! − ⋯`. -/
def sinC (n : ℕ) : ℂ := if n % 2 = 1 then (-1) ^ (n / 2) / n.factorial else 0
/-- Coefficients of `cos z = 1 − z²/2! + z⁴/4! − ⋯`. -/
def cosC (n : ℕ) : ℂ := if n % 2 = 0 then (-1) ^ (n / 2) / n.factorial else 0

/-- **Definition.** `exp(z) = eᶻ = ∑ zⁿ/n!` for complex `z`. -/
def cexpS (z : ℂ) : ℂ := psf expC z
/-- **Definition.** `sin z = ∑ (-1)ⁿ z²ⁿ⁺¹/(2n+1)!` for complex `z`. -/
def csinS (z : ℂ) : ℂ := psf sinC z
/-- **Definition.** `cos z = ∑ (-1)ⁿ z²ⁿ/(2n)!` for complex `z`. -/
def ccosS (z : ℂ) : ℂ := psf cosC z

theorem sinC_even (m : ℕ) : sinC (2 * m) = 0 := by rw [sinC, if_neg (by omega)]
theorem sinC_odd (m : ℕ) : sinC (2 * m + 1) = (-1) ^ m / (2 * m + 1).factorial := by
  rw [sinC, if_pos (by omega), show (2 * m + 1) / 2 = m by omega]
theorem cosC_even (m : ℕ) : cosC (2 * m) = (-1) ^ m / (2 * m).factorial := by
  rw [cosC, if_pos (by omega), show (2 * m) / 2 = m by omega]
theorem cosC_odd (m : ℕ) : cosC (2 * m + 1) = 0 := by rw [cosC, if_neg (by omega)]

theorem succ_div_fact (k : ℕ) : ((k : ℂ) + 1) / ((k + 1).factorial : ℂ) = 1 / k.factorial := by
  rw [Nat.factorial_succ]; push_cast
  have : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

theorem expC_hasSum (z : ℂ) : HasSum (fun n => expC n * z ^ n) (Complex.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at h
  have e : (fun n => expC n * z ^ n) = fun n => z ^ n / n.factorial := by
    funext n; simp [expC, div_eq_inv_mul]
  rw [e]; exact h

theorem sinC_hasSum (z : ℂ) : HasSum (fun n => sinC n * z ^ n) (Complex.sin z) := by
  have he : HasSum (fun k => sinC (2 * k) * z ^ (2 * k)) 0 := by
    have : (fun k => sinC (2 * k) * z ^ (2 * k)) = fun _ => 0 := by
      funext k; simp [sinC_even]
    rw [this]; exact hasSum_zero
  have ho : HasSum (fun k => sinC (2 * k + 1) * z ^ (2 * k + 1)) (Complex.sin z) := by
    have e : (fun k => sinC (2 * k + 1) * z ^ (2 * k + 1)) =
        fun k => (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) := by
      funext k; rw [sinC_odd]; ring
    rw [e]; exact Complex.hasSum_sin z
  have := HasSum.even_add_odd (f := fun n => sinC n * z ^ n) he ho
  rwa [zero_add] at this

theorem cosC_hasSum (z : ℂ) : HasSum (fun n => cosC n * z ^ n) (Complex.cos z) := by
  have ho : HasSum (fun k => cosC (2 * k + 1) * z ^ (2 * k + 1)) 0 := by
    have : (fun k => cosC (2 * k + 1) * z ^ (2 * k + 1)) = fun _ => 0 := by
      funext k; simp [cosC_odd]
    rw [this]; exact hasSum_zero
  have he : HasSum (fun k => cosC (2 * k) * z ^ (2 * k)) (Complex.cos z) := by
    have e : (fun k => cosC (2 * k) * z ^ (2 * k)) =
        fun k => (-1) ^ k * z ^ (2 * k) / ((2 * k).factorial : ℂ) := by
      funext k; rw [cosC_even]; ring
    rw [e]; exact Complex.hasSum_cos z
  have := HasSum.even_add_odd (f := fun n => cosC n * z ^ n) he ho
  rwa [add_zero] at this

/-- Spivak's `exp`, defined by its power series, is Mathlib's `Complex.exp`. -/
theorem cexpS_eq : cexpS = Complex.exp := funext fun z => psf_of_hasSum (expC_hasSum z)
/-- Spivak's complex `sin` is Mathlib's `Complex.sin`. -/
theorem csinS_eq : csinS = Complex.sin := funext fun z => psf_of_hasSum (sinC_hasSum z)
/-- Spivak's complex `cos` is Mathlib's `Complex.cos`. -/
theorem ccosS_eq : ccosS = Complex.cos := funext fun z => psf_of_hasSum (cosC_hasSum z)

/-- The series converge absolutely for all `z` (radius of convergence `∞`). -/
theorem exp_sin_cos_radius : IsRadius expC ⊤ ∧ IsRadius sinC ⊤ ∧ IsRadius cosC ⊤ := by
  refine ⟨⟨fun z _ => psAbs_of_summable (expC_hasSum z).summable, fun z hz => absurd hz (by simp)⟩,
    ⟨fun z _ => psAbs_of_summable (sinC_hasSum z).summable, fun z hz => absurd hz (by simp)⟩,
    ⟨fun z _ => psAbs_of_summable (cosC_hasSum z).summable, fun z hz => absurd hz (by simp)⟩⟩

/-- For real `x` these are the real functions `eˣ`, `sin x`, `cos x` (which by `Chapter18.expS_eq`,
`Chapter15.sinS_eq`, `Chapter15.cosS_eq` are Spivak's functions of Chapters 15 and 18). -/
theorem real_agree (x : ℝ) :
    cexpS x = (Chapter18.expS x : ℂ) ∧ csinS x = (Chapter15.sinS x : ℂ) ∧
    ccosS x = (Chapter15.cosS x : ℂ) := by
  rw [cexpS_eq, csinS_eq, ccosS_eq, Chapter18.expS_eq, Chapter15.sinS_eq, Chapter15.cosS_eq]
  exact ⟨(Complex.ofReal_exp x).symm, (Complex.ofReal_sin x).symm, (Complex.ofReal_cos x).symm⟩

theorem dco_expC : dco expC = expC := by
  funext n
  simp only [dco, expC]
  rw [← mul_div_assoc, mul_one]
  exact_mod_cast succ_div_fact n

theorem dco_sinC : dco sinC = cosC := by
  funext n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp only [dco]
    rw [sinC_odd, cosC_even]
    calc ((2 * m : ℕ) + 1 : ℂ) * ((-1) ^ m / ((2 * m + 1).factorial : ℂ))
        = (-1) ^ m * (((2 * m : ℕ) + 1 : ℂ) / ((2 * m + 1).factorial : ℂ)) := by ring
      _ = _ := by rw [succ_div_fact]; ring
  · simp only [dco]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sinC_even, cosC_odd, mul_zero]

theorem dco_cosC : dco cosC = fun n => -sinC n := by
  funext n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp only [dco]
    rw [cosC_odd, sinC_even, mul_zero, neg_zero]
  · simp only [dco]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, cosC_even, sinC_odd,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    calc ((2 * m + 1 : ℕ) + 1 : ℂ) * ((-1) ^ (m + 1) / ((2 * m + 1 + 1).factorial : ℂ))
        = -(-1) ^ m * (((2 * m + 1 : ℕ) + 1 : ℂ) / ((2 * m + 1 + 1).factorial : ℂ)) := by ring
      _ = _ := by rw [succ_div_fact]; ring

/-- `sin' = cos`, `cos' = −sin`, `exp' = exp`, by Theorem 6. -/
theorem derivs (z : ℂ) :
    CHasDeriv csinS z (ccosS z) ∧ CHasDeriv ccosS z (-csinS z) ∧ CHasDeriv cexpS z (cexpS z) := by
  obtain ⟨he, hs, hc⟩ := exp_sin_cos_radius
  have t := fun (c : ℕ → ℂ) (hc : IsRadius c ⊤) => theorem6_R hc (z := z) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have := t sinC hs; rwa [dco_sinC] at this
  · have := t cosC hc
    rw [dco_cosC] at this
    have e : psf (fun n => -sinC n) z = -csinS z := by
      apply psf_of_hasSum
      have := (psf_hasSum (hs.1 z (by simp))).neg
      simp only [← neg_mul] at this
      exact this
    rwa [e] at this
  · have := t expC he; rwa [dco_expC] at this

theorem I_pow_even (m : ℕ) : Complex.I ^ (2 * m) = (-1) ^ m := by rw [pow_mul, Complex.I_sq]
theorem I_pow_odd (m : ℕ) : Complex.I ^ (2 * m + 1) = (-1) ^ m * Complex.I := by
  rw [pow_succ, I_pow_even]

/-- The termwise identity behind Spivak's rearrangement: the `n`-th term of the series for
`e^{iz}` is the `n`-th term of `cos z` plus `i` times that of `sin z`. -/
theorem exp_I_term (n : ℕ) (z : ℂ) :
    expC n * (Complex.I * z) ^ n = cosC n * z ^ n + Complex.I * (sinC n * z ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [cosC_even, sinC_even, expC, mul_pow, I_pow_even]; ring
  · rw [cosC_odd, sinC_odd, expC, mul_pow, I_pow_odd]; ring

/-- **`e^{iz} = cos z + i sin z`** (replace `z` by `iz` in the series for `eᶻ` and rearrange). -/
theorem exp_I_mul (z : ℂ) : cexpS (Complex.I * z) = ccosS z + Complex.I * csinS z := by
  obtain ⟨he, hs, hc⟩ := exp_sin_cos_radius
  show psf expC (Complex.I * z) = psf cosC z + Complex.I * psf sinC z
  apply psf_of_hasSum
  simp only [exp_I_term]
  exact (psf_hasSum (hc.1 z (by simp))).add ((psf_hasSum (hs.1 z (by simp))).mul_left _)

/-- From the series: `sin(−z) = −sin z` and `cos(−z) = cos z`. -/
theorem sin_cos_neg (z : ℂ) : csinS (-z) = -csinS z ∧ ccosS (-z) = ccosS z := by
  obtain ⟨he, hs, hc⟩ := exp_sin_cos_radius
  constructor
  · show psf sinC (-z) = -psf sinC z
    apply psf_of_hasSum
    have e : (fun n => sinC n * (-z) ^ n) = fun n => -(sinC n * z ^ n) := by
      funext n
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · simp [sinC_even]
      · rw [Odd.neg_pow ⟨m, rfl⟩]; ring
    rw [e]; exact (psf_hasSum (hs.1 z (by simp))).neg
  · show psf cosC (-z) = psf cosC z
    apply psf_of_hasSum
    have e : (fun n => cosC n * (-z) ^ n) = fun n => cosC n * z ^ n := by
      funext n
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [Even.neg_pow ⟨m, by ring⟩]
      · simp [cosC_odd]
    rw [e]; exact psf_hasSum (hc.1 z (by simp))

/-- `e^{−iz} = cos z − i sin z`. -/
theorem exp_neg_I_mul (z : ℂ) : cexpS (-(Complex.I * z)) = ccosS z - Complex.I * csinS z := by
  have := exp_I_mul (-z)
  rw [(sin_cos_neg z).1, (sin_cos_neg z).2, mul_neg] at this
  rw [this]; ring

/-- `sin z = (e^{iz} − e^{−iz})/(2i)` and `cos z = (e^{iz} + e^{−iz})/2`. -/
theorem sin_cos_exp (z : ℂ) :
    csinS z = (cexpS (Complex.I * z) - cexpS (-(Complex.I * z))) / (2 * Complex.I) ∧
    ccosS z = (cexpS (Complex.I * z) + cexpS (-(Complex.I * z))) / 2 := by
  rw [exp_I_mul, exp_neg_I_mul]
  constructor
  · field_simp; ring
  · ring

/-- **`e^{iπ} = −1`.** -/
theorem exp_I_pi : cexpS (Complex.I * Real.pi) = -1 := by
  rw [exp_I_mul, ccosS_eq, csinS_eq, Complex.cos_pi, Complex.sin_pi]; ring

/-- `e^{2πi/n}` is an `n`-th root of `1`. -/
theorem exp_two_pi_I_div (n : ℕ) (hn : n ≠ 0) : cexpS (2 * Real.pi * Complex.I / n) ^ n = 1 := by
  rw [cexpS_eq, ← Complex.exp_nat_mul]
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

end

noncomputable section

variable {a b : ℕ → ℂ} {z w : ℂ}

/-! ## Why real Taylor series have the radii they do -/

/-- A function which blows up like `1/(D s)` at points within `C s` of `p` is not continuous
at `p`. -/
theorem not_continuousAt_of_blowup {g : ℂ → ℂ} {p : ℂ} {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (h : ∀ s : ℝ, 0 < s → s < 1 → ∃ z, ‖z - p‖ ≤ C * s ∧ 1 / (D * s) ≤ ‖g z‖) :
    ¬ ContinuousAt g p := by
  intro hc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  set B := ‖g p‖ + 1
  have hB : 0 < B := by positivity
  set s := min (1 / 2) (min (δ / (2 * C)) (1 / (D * (B + 1))))
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨z, hz1, hz2⟩ := h s hs0 hs1
  have hzp : ‖z - p‖ < δ := by
    have : s ≤ δ / (2 * C) := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖z - p‖ ≤ C * s := hz1
      _ ≤ C * (δ / (2 * C)) := by gcongr
      _ < δ := by field_simp; linarith
  have h1 := hδ' (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at h1
  have h2 : ‖g z‖ < B := by
    have := norm_sub_norm_le (g z) (g p); simp only [B]; linarith
  have h3 : B + 1 ≤ 1 / (D * s) := by
    have : s ≤ 1 / (D * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  linarith

/-- The coefficients of `1/(1 + z²) = 1 − z² + z⁴ − z⁶ + ⋯`: `a₂ₙ = (−1)ⁿ`, `aₖ = 0` for odd `k`. -/
def invSqC (n : ℕ) : ℂ := if n % 2 = 0 then (-1) ^ (n / 2) else 0

theorem invSqC_even (m : ℕ) : invSqC (2 * m) = (-1) ^ m := by
  rw [invSqC, if_pos (by omega), show 2 * m / 2 = m by omega]
theorem invSqC_odd (m : ℕ) : invSqC (2 * m + 1) = 0 := by rw [invSqC, if_neg (by omega)]

theorem invSq_hasSum (hz : ‖z‖ < 1) : HasSum (fun n => invSqC n * z ^ n) (1 / (1 + z ^ 2)) := by
  have hq : ‖-z ^ 2‖ < 1 := by
    rw [norm_neg, norm_pow]; nlinarith [norm_nonneg z]
  have he : HasSum (fun k => invSqC (2 * k) * z ^ (2 * k)) (1 / (1 + z ^ 2)) := by
    have e : (fun k => invSqC (2 * k) * z ^ (2 * k)) = fun k => (-z ^ 2) ^ k := by
      funext k; rw [invSqC_even]; ring
    rw [e, one_div, show 1 + z ^ 2 = 1 - -z ^ 2 by ring]
    exact hasSum_geometric_of_norm_lt_one hq
  have ho : HasSum (fun k => invSqC (2 * k + 1) * z ^ (2 * k + 1)) 0 := by
    have : (fun k => invSqC (2 * k + 1) * z ^ (2 * k + 1)) = fun _ => 0 := by
      funext k; simp [invSqC_odd]
    rw [this]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n => invSqC n * z ^ n) he ho
  rwa [add_zero] at this

/-- The Taylor series `1 − z² + z⁴ − ⋯` of `1/(1 + z²)` has radius of convergence exactly `1`
(for real `z` it converges only when `|z| < 1`). -/
theorem invSq_radius : IsRadius invSqC 1 := by
  constructor
  · intro z hz
    exact psAbs_of_summable (invSq_hasSum (ENNReal.ofReal_lt_one.mp hz)).summable
  · intro z hz hc
    have hz1 : 1 < ‖z‖ := by
      by_contra h; push_neg at h
      exact absurd hz (not_lt.mpr (by simpa using ENNReal.ofReal_le_ofReal h))
    obtain ⟨M, hM⟩ := terms_bdd_of_conv hc
    have ht := tendsto_pow_atTop_atTop_of_one_lt (show 1 < ‖z‖ ^ 2 by nlinarith)
    obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop M).exists
    have := hM (2 * k)
    rw [invSqC_even, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, pow_mul] at this
    simp only [norm_pow] at this
    linarith

/-- `1/(1 + z²)` does not approach a limit as `z → i` from inside the unit circle: no function
continuous at `i` agrees with `1/(1 + z²)` on the unit disc. -/
theorem invSq_no_extension_I :
    ¬ ∃ g : ℂ → ℂ, ContAt g Complex.I ∧ ∀ z, ‖z‖ < 1 → g z = 1 / (1 + z ^ 2) := by
  rintro ⟨g, hg, hgz⟩
  refine not_continuousAt_of_blowup (C := 1) (D := 2) one_pos two_pos (fun s hs0 hs1 => ?_)
    (contAt_iff_continuousAt.mp hg)
  refine ⟨(1 - s : ℝ) * Complex.I, ?_, ?_⟩
  · rw [show ((1 - s : ℝ) : ℂ) * Complex.I - Complex.I = (-s : ℝ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hs0, one_mul]
  · rw [hgz _ (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith)]
    have e : 1 + ((1 - s : ℝ) * Complex.I) ^ 2 = ((s * (2 - s) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by nlinarith)]
    apply one_div_le_one_div_of_le (by nlinarith)
    nlinarith

/-- The same at `−i`. -/
theorem invSq_no_extension_negI :
    ¬ ∃ g : ℂ → ℂ, ContAt g (-Complex.I) ∧ ∀ z, ‖z‖ < 1 → g z = 1 / (1 + z ^ 2) := by
  rintro ⟨g, hg, hgz⟩
  refine invSq_no_extension_I ⟨fun z => g (-z), ?_, fun z hz => ?_⟩
  · rw [contAt_iff_continuousAt] at hg ⊢
    exact ContinuousAt.comp (g := g) (by simpa using hg) continuous_neg.continuousAt
  · simp only
    rw [hgz _ (by rwa [norm_neg]), neg_sq]

/-- **Why the radius is `1`.**  No power series converging in a circle of radius `> 1` can equal
`1/(1 + z²)` inside the unit circle: it would be continuous at `i`. -/
theorem invSq_radius_explained :
    ¬ ∃ (c : ℕ → ℂ) (r : ℝ), 1 < r ∧ (∀ z : ℂ, ‖z‖ < r → PSConv c z) ∧
      ∀ z : ℂ, ‖z‖ < 1 → psf c z = 1 / (1 + z ^ 2) := by
  rintro ⟨c, r, hr, hconv, heq⟩
  obtain ⟨x, h1x, hxr⟩ := exists_between hr
  have hx : PSConv c (x : ℂ) := hconv _ (by rw [norm_ofReal_nonneg (by linarith)]; exact hxr)
  refine invSq_no_extension_I ⟨psf c, Chapter26.contAt_of_hasDeriv (theorem6 hx ?_), heq⟩
  rw [Complex.norm_I, norm_ofReal_nonneg (by linarith)]; exact h1x

/-- The function `f(z) = e^{−1/z²}` (`z ≠ 0`), `f(0) = 0`, extended to complex arguments. -/
def flat (z : ℂ) : ℂ := if z = 0 then 0 else cexpS (-1 / z ^ 2)

/-- On the real axis this is the function `e^{−1/x²}` of Chapter 20. -/
theorem flat_real (x : ℝ) (hx : x ≠ 0) : flat x = (Real.exp (-1 / x ^ 2) : ℂ) := by
  rw [flat, if_neg (by exact_mod_cast hx), cexpS_eq]; push_cast; rfl

/-- `f(iy) = e^{−1/(iy)²} = e^{1/y²}`, which is large for small `y`. -/
theorem flat_iy (y : ℝ) (hy : y ≠ 0) : flat (y * Complex.I) = (Real.exp (1 / y ^ 2) : ℂ) := by
  have hy' : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hy) Complex.I_ne_zero
  rw [flat, if_neg hy', cexpS_eq]
  push_cast
  congr 1
  rw [mul_pow, Complex.I_sq]
  field_simp

/-- So `f` is not even continuous at `0` when defined for complex numbers. -/
theorem flat_not_contAt : ¬ ContAt flat 0 := by
  intro h
  obtain ⟨δ, hδ, hδ'⟩ := h 1 one_pos
  have hy : (δ / 2 : ℝ) ≠ 0 := by positivity
  have := hδ' ((δ / 2 : ℝ) * Complex.I) (by
      rw [sub_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; positivity)
    (by rw [sub_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]; linarith)
  rw [flat_iy _ hy, show flat 0 = 0 by simp [flat], sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at this
  have : 1 ≤ Real.exp (1 / (δ / 2) ^ 2) := Real.one_le_exp (by positivity)
  linarith

/-! ## Power series centered at `c` -/

/-- `f(z) = ∑ aₙ (z − c)ⁿ`. -/
def psfAt (a : ℕ → ℂ) (c z : ℂ) : ℂ := psf a (z - c)

/-- The "obvious versions" for series centered at `c`: with radius `R`, `∑ aₙ (z − c)ⁿ` converges
absolutely for `|z − c| < R`, has unbounded terms for `|z − c| > R`, and for `|z − c| < R`
`f'(z) = ∑ n aₙ (z − c)ⁿ⁻¹`. -/
theorem centered {R : ENNReal} (hR : IsRadius a R) (c : ℂ) :
    (∀ z, ENNReal.ofReal ‖z - c‖ < R → PSAbs a (z - c)) ∧
    (∀ z, R < ENNReal.ofReal ‖z - c‖ → ¬ ∃ M, ∀ n, ‖a n * (z - c) ^ n‖ ≤ M) ∧
    (∀ z, ENNReal.ofReal ‖z - c‖ < R → CHasDeriv (psfAt a c) z (psfAt (dco a) c z)) := by
  refine ⟨fun z hz => hR.1 _ hz, fun z hz => outside_unbounded hR hz, fun z hz => ?_⟩
  obtain ⟨z₀, h₀, hzz, -⟩ := exists_conv_between hR hz
  exact cHasDeriv_iff.mpr ((hasDerivAt_psf h₀.conv hzz).comp_sub_const z c)

/-- **Re-expansion about another point** (stated without proof by Spivak, proved here with
Mathlib's Cauchy theory): if `f(z) = ∑ aₙ zⁿ` has radius `R` and the disc of radius `ρ` about `b`
lies inside the circle of convergence (`|b| + ρ ≤ R`), then for `|z − b| < ρ`,
`f(z) = ∑ bₙ (z − b)ⁿ` with `bₙ = f⁽ⁿ⁾(b)/n!`; so the new radius is at least `R − |b|`. -/
theorem reexpand {R : ENNReal} (hR : IsRadius a R) (c : ℂ) {ρ : ℝ}
    (hρ : ENNReal.ofReal (‖c‖ + ρ) ≤ R) {z : ℂ} (hz : ‖z - c‖ < ρ) :
    HasSum (fun n => psf (dco^[n] a) c / n.factorial * (z - c) ^ n) (psf a z) := by
  have hsub : ∀ y ∈ Metric.ball c ρ, ENNReal.ofReal ‖y‖ < R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    refine lt_of_lt_of_le ?_ hρ
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg c, norm_nonneg (y - c)])]
    calc ‖y‖ = ‖(y - c) + c‖ := by ring_nf
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ < ‖c‖ + ρ := by linarith
  have hd : DifferentiableOn ℂ (psf a) (Metric.ball c ρ) := fun y hy =>
    (cHasDeriv_iff.mp (theorem6_R hR (hsub y hy))).differentiableAt.differentiableWithinAt
  have hc : ENNReal.ofReal ‖c‖ < R := by
    refine lt_of_lt_of_le ?_ hρ
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg c, norm_nonneg (z - c)])]
    linarith [norm_nonneg (z - c)]
  have h := Complex.hasSum_taylorSeries_on_ball hd (by rwa [Metric.mem_ball, dist_eq_norm])
  refine h.congr_fun ?_
  intro n
  simp only [smul_eq_mul, iteratedDeriv_psf hR n c hc]
  ring

/-! ## A preview of complex analysis -/

/-- *If a complex function is differentiable in an open region `A`, it is automatically infinitely
differentiable in `A`* (proved in Mathlib by Cauchy's integral formula). -/
theorem complex_analysis_smooth {f : ℂ → ℂ} {A : Set ℂ} (hA : IsOpen A)
    (hf : ∀ z ∈ A, CDifferentiableAt f z) (n : ℕ) : ContDiffOn ℂ n f A := by
  apply DifferentiableOn.contDiffOn _ hA
  intro z hz
  obtain ⟨d, hd⟩ := hf z hz
  exact (cHasDeriv_iff.mp hd).differentiableAt.differentiableWithinAt

/-- *For each point `c` of `A`, the Taylor series of `f` at `c` converges to `f` in any circle
contained in `A`.* -/
theorem complex_analysis_taylor {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ z ∈ Metric.ball c r, CDifferentiableAt f z) {z : ℂ} (hz : ‖z - c‖ < r) :
    HasSum (fun n => iteratedDeriv n f c / n.factorial * (z - c) ^ n) (f z) := by
  have hd : DifferentiableOn ℂ f (Metric.ball c r) := fun y hy => by
    obtain ⟨d, hd⟩ := hf y hy
    exact (cHasDeriv_iff.mp hd).differentiableAt.differentiableWithinAt
  refine (Complex.hasSum_taylorSeries_on_ball hd (by rwa [Metric.mem_ball, dist_eq_norm])).congr_fun
    fun n => ?_
  simp only [smul_eq_mul]; ring

/-- **Composition.** If `f(w) = ∑ aₙ (w − α)ⁿ` (radius `> 0`) and `g(z) = ∑ cₖ (z − β)ᵏ`
(radius `> 0`) with `g(β) = c₀ = α`, then `f ∘ g` can be written as a power series centered at
`β` (via the results of complex analysis: `f ∘ g` is differentiable near `β`). -/
theorem comp_ps {c : ℕ → ℂ} {Ra Rc : ENNReal} (ha : IsRadius a Ra) (hc : IsRadius c Rc)
    (hRa : 0 < Ra) (hRc : 0 < Rc) (α β : ℂ) (hα : c 0 = α) :
    ∃ r > 0, ∃ d : ℕ → ℂ, ∀ z, ‖z - β‖ < r →
      HasSum (fun n => d n * (z - β) ^ n) (psfAt a α (psfAt c β z)) := by
  -- `g` is continuous at `β`, so `g(z)` stays inside the circle of convergence of `f` near `β`
  obtain ⟨ea, hea0, hea⟩ := ENNReal.lt_iff_exists_real_btwn.mp hRa
  obtain ⟨ec, hec0, hec⟩ := ENNReal.lt_iff_exists_real_btwn.mp hRc
  have hea' : 0 < ea := ENNReal.ofReal_pos.mp hea.1
  have hec' : 0 < ec := ENNReal.ofReal_pos.mp hec.1
  have hcont : ContinuousAt (psfAt c β) β :=
    contAt_iff_continuousAt.mp (Chapter26.contAt_of_hasDeriv ((centered hc β).2.2 β (by simpa using hRc)))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont ea hea'
  have hβ : psfAt c β β = α := by rw [psfAt, sub_self, psf_zero, hα]
  set r := min δ ec
  have hr : 0 < r := lt_min hδ hec'
  have hdiff : ∀ z ∈ Metric.ball β r, CDifferentiableAt (fun z => psfAt a α (psfAt c β z)) z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz1 : ENNReal.ofReal ‖z - β‖ < Rc :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hz.le.trans (min_le_right _ _))) hec.2
    have hgz : ‖psfAt c β z - α‖ < ea := by
      have := hδ' (by rw [dist_eq_norm]; exact hz.trans_le (min_le_left _ _))
      rwa [dist_eq_norm, hβ] at this
    have hz2 : ENNReal.ofReal ‖psfAt c β z - α‖ < Ra :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hgz.le) hea.2
    exact ⟨_, Chapter26.cHasDeriv_comp ((centered ha α).2.2 _ hz2) ((centered hc β).2.2 z hz1)⟩
  exact ⟨r, hr, fun n => iteratedDeriv n (fun z => psfAt a α (psfAt c β z)) β / n.factorial,
    fun z hz => complex_analysis_taylor hdiff hz⟩

/-- For formal power series: if `g − a = ∑_{k ≥ 1} bₖ (z − b)ᵏ` has no constant term, then
`(g − a)ˡ` begins with `(z − b)ˡ`: its coefficients of `(z − b)ᵐ`, `m < l`, vanish. -/
theorem pow_begins (g : PowerSeries ℂ) (hg : PowerSeries.constantCoeff g = 0) {l m : ℕ}
    (hm : m < l) : PowerSeries.coeff m (g ^ l) = 0 := by
  have h1 : PowerSeries.X ∣ g := PowerSeries.X_dvd_iff.mpr hg
  have h2 : PowerSeries.X ^ l ∣ g ^ l := pow_dvd_pow_of_dvd h1 l
  exact PowerSeries.X_pow_dvd_iff.mp h2 m hm

/-- Consequently the coefficient of `(z − b)ⁿ` in `∑ aₗ (g − a)ˡ` involves only the first `n`
powers: `coeff n (∑_{l ≤ L} aₗ (g − a)ˡ) = ∑_{l ≤ n} aₗ coeff n ((g − a)ˡ)` for every `L ≥ n`. -/
theorem comp_coeff_finite (c : ℕ → ℂ) (g : PowerSeries ℂ) (hg : PowerSeries.constantCoeff g = 0)
    (n L : ℕ) (hL : n ≤ L) :
    PowerSeries.coeff n (∑ l ∈ Finset.range (L + 1), PowerSeries.C (c l) * g ^ l) =
    ∑ l ∈ Finset.range (n + 1), c l * PowerSeries.coeff n (g ^ l) := by
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (show n + 1 ≤ L + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (n + 1) (L + 1)) (fun l hl => by
    rw [pow_begins g hg (by simp at hl; omega), mul_zero]), add_zero]

/-- The function `1/(1 + z²)`. -/
def invSqF (z : ℂ) : ℂ := 1 / (1 + z ^ 2)

/-- The Taylor coefficients `bₙ = f⁽ⁿ⁾(1/2)/n!` of `1/(1 + z²)` at `1/2`. -/
def halfC (n : ℕ) : ℂ := iteratedDeriv n invSqF (1 / 2) / n.factorial

theorem invSqF_ne {z : ℂ} (hz : 1 + z ^ 2 = 0) : z = Complex.I ∨ z = -Complex.I := by
  have : (z - Complex.I) * (z + Complex.I) = 0 := by
    rw [show (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 by ring, Complex.I_sq]
    linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem norm_I_sub_half : ‖Complex.I - 1 / 2‖ = √5 / 2 := by
  rw [show Complex.I - 1 / 2 = ⟨-1 / 2, 1⟩ by apply Complex.ext <;> simp <;> norm_num]
  rw [Complex.norm_def, Complex.normSq_mk]
  rw [show -1 / 2 * (-1 / 2) + 1 * 1 = (5 : ℝ) / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem norm_negI_sub_half : ‖-Complex.I - 1 / 2‖ = √5 / 2 := by
  rw [show -Complex.I - 1 / 2 = ⟨-1 / 2, -1⟩ by apply Complex.ext <;> simp <;> norm_num]
  rw [Complex.norm_def, Complex.normSq_mk]
  rw [show -1 / 2 * (-1 / 2) + -1 * -1 = (5 : ℝ) / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem invSqF_differentiable {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) : CDifferentiableAt invSqF z :=
  ⟨_, Chapter26.cHasDeriv_div (Chapter26.cHasDeriv_const 1 z)
    (Chapter26.cHasDeriv_add (Chapter26.cHasDeriv_const 1 z) (Chapter26.cHasDeriv_pow 2 z)) hz⟩

/-- **The series of `1/(1 + z²)` about `1/2` has radius `√(1 + (1/2)²) = √5/2`**, the distance
from `1/2` to `±i` (as predicted by the results of complex analysis): it converges to
`1/(1 + z²)` for `|z − 1/2| < √5/2`, and has unbounded terms for `|z − 1/2| > √5/2`. -/
theorem invSq_half :
    (∀ z : ℂ, ‖z - 1 / 2‖ < √5 / 2 → HasSum (fun n => halfC n * (z - 1 / 2) ^ n) (invSqF z)) ∧
    IsRadius halfC (ENNReal.ofReal (√5 / 2)) := by
  have hdiff : ∀ z ∈ Metric.ball (1 / 2 : ℂ) (√5 / 2), CDifferentiableAt invSqF z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    apply invSqF_differentiable
    intro h
    rcases invSqF_ne h with rfl | rfl
    · rw [norm_I_sub_half] at hz; exact lt_irrefl _ hz
    · rw [norm_negI_sub_half] at hz; exact lt_irrefl _ hz
  have hin : ∀ z : ℂ, ‖z - 1 / 2‖ < √5 / 2 →
      HasSum (fun n => halfC n * (z - 1 / 2) ^ n) (invSqF z) := fun z hz =>
    (complex_analysis_taylor hdiff hz).congr_fun fun n => by simp only [halfC]
  have h5 : 0 < √5 / 2 := by positivity
  refine ⟨hin, ?_, ?_⟩
  · intro w hw
    have hw' : ‖w‖ < √5 / 2 := (ENNReal.ofReal_lt_ofReal_iff h5).mp hw
    have := hin (w + 1 / 2) (by simpa using hw')
    simp only [add_sub_cancel_right] at this
    exact psAbs_of_summable this.summable
  · intro w hw hconv
    have hw' : √5 / 2 < ‖w‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h5.le).mp hw
    -- the series would define a function continuous at `i` equal to `1/(1 + z²)` near `i`
    have hcont : ContinuousAt (fun z => psf halfC (z - 1 / 2)) Complex.I := by
      have := (hasDerivAt_psf hconv (z := Complex.I - 1 / 2) (by rwa [norm_I_sub_half])).comp_sub_const
        Complex.I (1 / 2 : ℂ)
      exact this.continuousAt
    refine not_continuousAt_of_blowup (C := √5 / 2) (D := 3 * (√5 / 2)) h5 (by positivity)
      (fun s hs0 hs1 => ?_) hcont
    set z : ℂ := 1 / 2 + ((1 - s : ℝ) : ℂ) * (Complex.I - 1 / 2)
    have hz1 : z - Complex.I = ((-s : ℝ) : ℂ) * (Complex.I - 1 / 2) := by
      simp only [z]; push_cast; ring
    have hz2 : ‖z - 1 / 2‖ = (1 - s) * (√5 / 2) := by
      simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0:ℝ) < 1 - s), norm_I_sub_half]
    have hzI : ‖z - Complex.I‖ = s * (√5 / 2) := by
      rw [hz1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hs0,
        norm_I_sub_half]
    refine ⟨z, by rw [hzI, mul_comm], ?_⟩
    have hin' := hin z (by rw [hz2]; nlinarith)
    rw [show psf halfC (z - 1 / 2) = invSqF z from psf_of_hasSum hin']
    have hs5 : √5 < 3 := by
      rw [show (3 : ℝ) = √9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hzn : ‖z + Complex.I‖ ≤ 3 := by
      calc ‖z + Complex.I‖ = ‖(z - 1 / 2) + (1 / 2 + Complex.I)‖ := by ring_nf
        _ ≤ ‖z - 1 / 2‖ + ‖(1 / 2 : ℂ) + Complex.I‖ := norm_add_le _ _
        _ ≤ ‖z - 1 / 2‖ + (‖(1 / 2 : ℂ)‖ + ‖Complex.I‖) := by gcongr; exact norm_add_le _ _
        _ ≤ 3 := by
          rw [hz2, Complex.norm_I, norm_div, norm_one, Complex.norm_ofNat]; nlinarith
    have hfac : 1 + z ^ 2 = (z - Complex.I) * (z + Complex.I) := by
      rw [show (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 by ring, Complex.I_sq]; ring
    rw [invSqF, hfac, norm_div, norm_one, norm_mul, hzI]
    have hpos : 0 < s * (√5 / 2) := by positivity
    rcases (norm_nonneg (z + Complex.I)).eq_or_lt with h0 | h0
    · -- `z = −i` is impossible
      exfalso
      have : z + Complex.I = 0 := norm_eq_zero.mp h0.symm
      have hz' : z = -Complex.I := by linear_combination this
      rw [hz', norm_negI_sub_half] at hz2
      nlinarith
    · apply one_div_le_one_div_of_le (by positivity)
      calc s * (√5 / 2) * ‖z + Complex.I‖ ≤ s * (√5 / 2) * 3 := by gcongr
        _ = 3 * (√5 / 2) * s := by ring

/-- For real `z` the values of `sin z` lie in `[−1, 1]`, but `sin(iy) = (e^{−y} − e^{y})/(2i)`. -/
theorem sin_I_mul (y : ℝ) :
    csinS (Complex.I * y) = ((Real.exp (-y) - Real.exp y : ℝ) : ℂ) / (2 * Complex.I) := by
  rw [(sin_cos_exp _).1, cexpS_eq]
  push_cast
  congr 2
  · congr 1; ring_nf; rw [Complex.I_sq]; ring
  · congr 1; ring_nf; rw [Complex.I_sq]; ring

/-- … so `sin iy` is large in absolute value for large `y`: `sin` is an unbounded entire
function. -/
theorem sin_unbounded : ¬ ∃ M, ∀ z, ‖csinS z‖ ≤ M := by
  rintro ⟨M, hM⟩
  set y := 2 * |M| + 2
  have h := hM (Complex.I * y)
  rw [sin_I_mul, norm_div, Complex.norm_real, norm_mul, Complex.norm_I, Complex.norm_ofNat,
    mul_one, Real.norm_eq_abs] at h
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by simp only [y]; linarith [abs_nonneg M])
  have h2 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have h3 : Real.exp y - Real.exp (-y) ≤ |Real.exp (-y) - Real.exp y| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have : (Real.exp y - Real.exp (-y)) / 2 ≤ M := le_trans (by gcongr) h
  simp only [y] at this
  linarith [le_abs_self M]

/-- **Definition.** A function is *entire* if it is differentiable on the whole complex plane. -/
def Entire (f : ℂ → ℂ) : Prop := ∀ z, CDifferentiableAt f z

theorem Entire.differentiable {f : ℂ → ℂ} (hf : Entire f) : Differentiable ℂ f := fun z => by
  obtain ⟨d, hd⟩ := hf z; exact (cHasDeriv_iff.mp hd).differentiableAt

theorem entire_of_differentiable {f : ℂ → ℂ} (h : Differentiable ℂ f) : Entire f :=
  fun z => ⟨deriv f z, cHasDeriv_iff.mpr (h z).hasDerivAt⟩

/-- `sin` is entire. -/
theorem sin_entire : Entire csinS := fun z => ⟨_, (derivs z).1⟩

/-- **Liouville's Theorem:** the only bounded entire functions are the constant functions. -/
theorem liouville {f : ℂ → ℂ} (hf : Entire f) (hb : ∃ M, ∀ z, ‖f z‖ ≤ M) : ∀ z w, f z = f w := by
  obtain ⟨M, hM⟩ := hb
  refine hf.differentiable.apply_eq_apply_of_bounded ?_
  rw [isBounded_iff_forall_norm_le]
  exact ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩

/-- **The Fundamental Theorem of Algebra from Liouville's Theorem:** if `f(z) = zⁿ + ⋯ + a₀`
(`n ≥ 1`) were never `0`, then `g = 1/f` would be a bounded entire function, hence constant. -/
theorem fta_liouville {n : ℕ} (hn : 0 < n) (c : ℕ → ℂ) : ∃ z, Chapter26.monicPoly n c z = 0 := by
  by_contra hne
  push_neg at hne
  set f := Chapter26.monicPoly n c
  set g : ℂ → ℂ := fun z => 1 / f z
  have hfd : Differentiable ℂ f := by
    show Differentiable ℂ (fun z => z ^ n + ∑ k ∈ Finset.range n, c k * z ^ k)
    fun_prop
  have hg : Entire g := entire_of_differentiable ((differentiable_const 1).div hfd hne)
  set M₀ := max 1 (2 * n * ∑ k ∈ Finset.range n, ‖c k‖)
  have hlarge : ∀ z : ℂ, M₀ ≤ ‖z‖ → ‖g z‖ ≤ 2 / ‖z‖ ^ n := by
    intro z hz
    have h1 := Chapter26.fta_large hn c hz
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hzn : 0 < ‖z‖ ^ n := by positivity
    simp only [g, norm_div, norm_one]
    rw [div_le_div_iff₀ (norm_pos_iff.mpr (hne z)) hzn]
    linarith
  have hgc : Continuous g := hg.differentiable.continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) M₀).exists_bound_of_continuousOn hgc.continuousOn
  have hbdd : ∀ z, ‖g z‖ ≤ max C 2 := by
    intro z
    by_cases hz : ‖z‖ ≤ M₀
    · exact (hC z (by simpa using hz)).trans (le_max_left _ _)
    · push_neg at hz
      have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz.le
      refine (hlarge z hz.le).trans ((div_le_self (by norm_num) (one_le_pow₀ hz1)).trans (le_max_right _ _))
  have hconst := liouville hg ⟨_, hbdd⟩
  -- but `g(z) → 0` as `|z| → ∞`, so `g ≡ 0`, i.e. `1/f(0) = 0`
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr h0
    set t : ℝ := max M₀ (4 / ‖g 0‖)
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have h := hlarge (t : ℂ) (by rw [norm_ofReal_nonneg (by linarith)]; exact le_max_left _ _)
    rw [hconst (t : ℂ) 0, norm_ofReal_nonneg (by linarith)] at h
    have htn : t ≤ t ^ n := le_self_pow₀ ht1 hn.ne'
    have ht4 : 4 / ‖g 0‖ ≤ t := le_max_right _ _
    have htpos : 0 < t ^ n := by positivity
    have h' : ‖g 0‖ * t ^ n ≤ 2 := by rwa [le_div_iff₀ htpos] at h
    have h'' : ‖g 0‖ * t ≤ ‖g 0‖ * t ^ n := mul_le_mul_of_nonneg_left htn hpos.le
    rw [div_le_iff₀ hpos] at ht4
    linarith
  simp only [g, one_div, inv_eq_zero] at hg0
  exact hne 0 hg0

end

end Chapter27
end Spivak
