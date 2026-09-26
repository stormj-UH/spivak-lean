/-
# Spivak, *Calculus*, Chapter 24: Problems 1–15

Problems 1 and 2 (pointwise limits and uniform convergence of explicit sequences), 3 (Taylor series
of `1/(x - a)`, `log (x - a)`, `(1 - x)^{-1/2}`, `(1 - x²)^{-1/2}`, `arcsin`), 4 and 5 (sums of
series), 6 (`f⁽ᵏ⁾(0)` for `sin x / x`), 7 (the binomial series by a differential equation),
8, 9, 10, 11 (uniform convergence of particular series and its failure), 12 (uniqueness of power
series, and the consequences for `e^{-1/x²} sin (1/x)`), 13 (even and odd functions), 14
(`log (1 - x)`, `log ((1 + x)/(1 - x))`), 15 (the Fibonacci numbers).

**Taylor series.**  "The Taylor series of `f` at `0` is `∑ cₙxⁿ`" is formalized by
`IsTaylorAt0 f c`: for every derivative sequence `F` of `f` near `0` (`F 0 = f` and
`(F k)' = F (k+1)` on some `(-δ, δ)`), `F k (0)/k! = c k`; such `F` exist whenever `f` is given
by a power series (`ps_smooth`).
-/
import SpivakCalculus.Chapter24

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter24

open Set Filter Topology Chapter05 Chapter06 Chapter09 Chapter22 Chapter23

/-! ## General tools -/

theorem unifLimOn_mono {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A B : Set ℝ} (h : UnifLimOn f g A)
    (hB : B ⊆ A) : UnifLimOn f g B := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun x hx n hn => hN x (hB hx) n hn⟩

theorem unifLimOn_congr {f : ℕ → ℝ → ℝ} {g g' : ℝ → ℝ} {A : Set ℝ} (h : UnifLimOn f g A)
    (hg : ∀ x ∈ A, g x = g' x) : UnifLimOn f g' A := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun x hx n hn => by rw [← hg x hx]; exact hN x hx n hn⟩

/-- To refute uniform convergence it suffices to find, for arbitrarily large `n`, a point where
`fₙ` is `ε`-far from the limit. -/
theorem not_unif_of_far {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : Set ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ N : ℕ, ∃ n, N < n ∧ ∃ x ∈ A, ε ≤ |g x - f n x|) : ¬ UnifLimOn f g A := by
  intro hu
  obtain ⟨N, hN⟩ := hu ε hε
  obtain ⟨n, hn, x, hx, hfar⟩ := h N
  linarith [hN x hx n hn]

/-- By Theorem 2, uniform limits of continuous functions are continuous. -/
theorem not_unif_of_not_cont {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : Set ℝ}
    (hc : ∀ n, ContOn (f n) A) (hg : ¬ ContOn g A) : ¬ UnifLimOn f g A :=
  fun h => hg (theorem2 hc h)

/-- `∑_{n=0}^∞ aₙ = L`: the Chapter-23 series `∑_{n=1}^∞ a_{n-1}` sums to `L`. -/
def Sum0 (a : ℕ → ℝ) (L : ℝ) : Prop := SumsTo (fun n => a (n - 1)) L

/-- `∑_{n=0}^∞ aₙ` in Chapter-23 form from Mathlib's `HasSum`. -/
theorem sumsTo0_of_hasSum {a : ℕ → ℝ} {L : ℝ} (h : HasSum a L) : Sum0 a L :=
  sumsTo_of_hasSum (by simpa using h)

/-- An absolutely convergent power series gives Mathlib's `HasSum`. -/
theorem ps_hasSum {c : ℕ → ℝ} {x : ℝ} (h : AbsSummable (fun n => pst c n x)) :
    HasSum (fun n => c n * x ^ n) (psSum c x) := by
  show HasSum _ (ssum fun n => pst c n x)
  convert t8_hasSum h using 1
  funext n; simp [pst]

/-- A power series converging at `x₀` defines the same `psSum` as a `HasSum` for `|x| < |x₀|`. -/
theorem ps_hasSum_of_lt {c : ℕ → ℝ} {x₀ x : ℝ} (hc : IsSummable (fun n => pst c n x₀))
    (hx : |x| < |x₀|) : HasSum (fun n => c n * x ^ n) (psSum c x) :=
  ps_hasSum (ps_abs_of_lt hc hx)

/-- A local derivative sequence of `f` on `(-δ, δ)`. -/
def LocDerivSeq (F : ℕ → ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ k x, |x| < δ → HasDerivAtPoint (F k) x (F (k + 1) x)

/-- **Taylor series at `0`.** `∑ cₙ xⁿ` is the Taylor series of `f` at `0`: for every derivative
sequence `F` of `f` near `0`, `f⁽ᵏ⁾(0)/k! = F k 0 / k! = c k`. -/
def IsTaylorAt0 (f : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ (F : ℕ → ℝ → ℝ) (δ : ℝ), 0 < δ → (∀ x, |x| < δ → F 0 x = f x) → LocDerivSeq F δ →
    ∀ k, F k 0 / k.factorial = c k

/-- Two local derivative sequences agreeing at order `0` agree at all orders. -/
theorem locDerivSeq_unique {F G : ℕ → ℝ → ℝ} {δ : ℝ} (hF : LocDerivSeq F δ) (hG : LocDerivSeq G δ)
    (h0 : ∀ x, |x| < δ → F 0 x = G 0 x) : ∀ k x, |x| < δ → F k x = G k x := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro x hx
    have hnhds : ∀ᶠ y in 𝓝 x, F k y = G k y := by
      have : Ioo (-δ) δ ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
      filter_upwards [this] with y hy
      exact ih y (abs_lt.mpr hy)
    have h1 := Bridge.to_hasDerivAt (hF k x hx)
    have h2 := (Bridge.to_hasDerivAt (hG k x hx)).congr_of_eventuallyEq hnhds
    exact h1.unique h2

/-- The derivative sequence `F k = ∑ n(n-1)⋯(n-k+1) aₙ x^{n-k}` of a power series. -/
theorem ps_locDerivSeq {a : ℕ → ℝ} {R : ℝ} (h : ConvOn a R) :
    LocDerivSeq (fun k => psSum (dco^[k] a)) R :=
  fun k x hx => (ps_smooth h k).2 x hx

/-- A function represented by a power series near `0` has that series as its Taylor series. -/
theorem isTaylorAt0_of_ps {a : ℕ → ℝ} {R : ℝ} {f : ℝ → ℝ} (hR : 0 < R) (h : ConvOn a R)
    (hf : ∀ x, |x| < R → psSum a x = f x) : IsTaylorAt0 f a := by
  intro F δ hδ hF0 hF k
  set ρ := min δ R
  have hρ : 0 < ρ := lt_min hδ hR
  have hF' : LocDerivSeq F ρ := fun k x hx => hF k x (lt_of_lt_of_le hx (min_le_left _ _))
  have hG : LocDerivSeq (fun k => psSum (dco^[k] a)) ρ := fun k x hx =>
    ps_locDerivSeq h k x (lt_of_lt_of_le hx (min_le_right _ _))
  have := locDerivSeq_unique hF' hG (fun x hx => by
    rw [hF0 x (lt_of_lt_of_le hx (min_le_left _ _)), ← hf x (lt_of_lt_of_le hx (min_le_right _ _))];
    simp) k 0 (by simpa using hρ)
  rw [this, ps_deriv_zero]; field_simp

/-- Two functions with equal derivatives on `(-R, R)` and equal values at `0` agree there. -/
theorem eq_of_deriv_eq {f g : ℝ → ℝ} {R : ℝ} (hf : ∀ x, |x| < R → ∃ d, HasDerivAtPoint f x d ∧
    HasDerivAtPoint g x d) (h0 : f 0 = g 0) : ∀ x, |x| < R → f x = g x := by
  intro x hx
  set h : ℝ → ℝ := fun y => f y - g y
  have hd : ∀ y, |y| < R → HasDerivAt h 0 y := fun y hy => by
    obtain ⟨d, h1, h2⟩ := hf y hy
    have := (Bridge.to_hasDerivAt h1).sub (Bridge.to_hasDerivAt h2)
    rw [sub_self] at this; exact this
  have key : ∀ u v, u < v → |u| < R → |v| < R → h u = h v := by
    intro u v huv hu hv
    have hsub : ∀ y ∈ Icc u v, |y| < R := fun y hy => abs_lt.mpr
      ⟨by linarith [hy.1, neg_abs_le u, abs_lt.mp hu], by linarith [hy.2, le_abs_self v, abs_lt.mp hv]⟩
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) huv
      (fun y hy => (hd y (hsub y hy)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (hsub y (Ioo_subset_Icc_self hy)))
    have : h v - h u = 0 := by
      have hne : v - u ≠ 0 := by linarith
      field_simp at hceq; linarith
    linarith
  have h00 : h 0 = 0 := by simp [h, h0]
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg x) hx
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have := key x 0 hx0 hx (by simpa using hR); simp only [h] at this h00; linarith
  · exact h0
  · have := key 0 x hx0 (by simpa using hR) hx; simp only [h] at this h00; linarith

/-! ## Problem 1 -/

/-- **Problem 1 (i).** `fₙ(x) = x^{1/n}` on `[0, 1]` converges pointwise to the function which is
`0` at `0` and `1` elsewhere, not uniformly. -/
theorem problem1_i :
    PtwiseLimOn (fun n x => x ^ (1 / (n : ℝ))) (fun x => if x = 0 then 0 else 1) (Icc 0 1) ∧
      ¬ UnifLimOn (fun n x => x ^ (1 / (n : ℝ))) (fun x => if x = 0 then 0 else 1) (Icc 0 1) := by
  constructor
  · intro x hx
    by_cases h0 : x = 0
    · subst h0
      simp only [if_true]
      refine seqLim_congr 0 (fun n hn => ?_) (seqLim_const 0)
      rw [Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
    · simp only [h0, if_false]
      rw [seqLim_iff_tendsto]
      have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have h2 := ((Real.continuousAt_const_rpow h0 (b := 0)).tendsto.comp h1)
      simpa [Function.comp_def] using h2
  · refine not_unif_of_far (ε := 1 / 2) (by norm_num) fun N => ⟨N + 1, by omega, (1 / 2) ^ (N + 1),
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩, ?_⟩
    have hne : ((1:ℝ) / 2) ^ (N + 1) ≠ 0 := by positivity
    simp only [hne, if_false]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel (by positivity), Real.rpow_one]
    norm_num [abs_of_pos]

/-- The sequence of Problem 1 (ii): `0` for `x ≤ n`, `x - n` for `x ≥ n`. -/
noncomputable def ramp1 (n : ℕ) (x : ℝ) : ℝ := max 0 (x - n)

/-- **Problem 1 (ii).** `fₙ → 0` uniformly on every `[a, b]`; on `ℝ` it converges to `0` pointwise
but not uniformly. -/
theorem problem1_ii (a b : ℝ) :
    UnifLimOn ramp1 (fun _ => 0) (Icc a b) ∧ PtwiseLimOn ramp1 (fun _ => 0) univ ∧
      ¬ UnifLimOn ramp1 (fun _ => 0) univ := by
  refine ⟨fun ε hε => ?_, fun x _ => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun x hx n hn => ?_⟩
    have : (N : ℝ) < n := by exact_mod_cast hn
    simp [ramp1, max_eq_left (show x - n ≤ 0 by linarith [hx.2]), hε]
  · obtain ⟨N, hN⟩ := exists_nat_gt x
    refine seqLim_congr N (fun n hn => ?_) (seqLim_const 0)
    have : (N : ℝ) < n := by exact_mod_cast hn
    simp [ramp1, max_eq_left (show x - n ≤ 0 by linarith)]
  · refine not_unif_of_far (ε := 1) one_pos fun N => ⟨N + 1, by omega, (N + 1 : ℕ) + 1, trivial, ?_⟩
    simp [ramp1]

/-- **Problem 1 (iii).** `fₙ(x) = eˣ/xⁿ` on `(1, ∞)` converges pointwise to `0`, not uniformly
(`fₙ(1 + 1/n) ≥ 1`). -/
theorem problem1_iii :
    PtwiseLimOn (fun n x => Real.exp x / x ^ n) (fun _ => 0) (Ioi 1) ∧
      ¬ UnifLimOn (fun n x => Real.exp x / x ^ n) (fun _ => 0) (Ioi 1) := by
  constructor
  · intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have h := seqLim_const_mul (Real.exp x) (lim_pow_small (a := 1 / x)
      (by rw [abs_of_pos (by positivity), div_lt_one (by linarith)]; exact hx1))
    simp only [mul_zero] at h
    refine seqLim_congr 0 (fun n _ => ?_) h
    rw [one_div_pow, mul_one_div]
  · refine not_unif_of_far (ε := 1) one_pos fun N => ⟨N + 1, by omega, 1 + 1 / ((N + 1 : ℕ) : ℝ),
      ?_, ?_⟩
    · show (1:ℝ) < _
      have : (0:ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    set n : ℕ := N + 1
    have hn : (0 : ℝ) < n := by positivity
    have hpow : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / n) := by linarith [Real.add_one_le_exp (1 / (n : ℝ))]
      calc (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
    have hexp : Real.exp 1 ≤ Real.exp (1 + 1 / n) := Real.exp_le_exp.mpr (by
      have : (0:ℝ) < 1 / n := by positivity
      linarith)
    have hpos : 0 < (1 + 1 / (n : ℝ)) ^ n := by positivity
    rw [zero_sub, abs_neg, abs_of_pos (by positivity), le_div_iff₀ hpos, one_mul]
    linarith

/-- The limit function of Problem 1 (iv): `1` at `0`, `0` elsewhere. -/
noncomputable def delta0 (x : ℝ) : ℝ := if x = 0 then 1 else 0

/-- `delta0` is not continuous on `[-1, 1]`. -/
theorem delta0_not_cont : ¬ ContOn delta0 (Icc (-1) 1) := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h 0 ⟨by norm_num, by norm_num⟩ (1 / 2) (by norm_num)
  set y := min (δ / 2) 1
  have hy0 : 0 < y := lt_min (by linarith) one_pos
  have := hd y ⟨by linarith, min_le_right _ _⟩
    (by rw [sub_zero, abs_of_pos hy0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simp [delta0, hy0.ne'] at this
  norm_num at this

/-- **Problem 1 (iv).** `fₙ(x) = e^{-nx²}` on `[-1, 1]` converges pointwise to `delta0`, not
uniformly (the limit is discontinuous). -/
theorem problem1_iv :
    PtwiseLimOn (fun n x => Real.exp (-(n * x ^ 2))) delta0 (Icc (-1) 1) ∧
      ¬ UnifLimOn (fun n x => Real.exp (-(n * x ^ 2))) delta0 (Icc (-1) 1) := by
  constructor
  · intro x _
    by_cases h0 : x = 0
    · subst h0; simpa [delta0] using seqLim_const 1
    · simp only [delta0, h0, if_false]
      have hq : |Real.exp (-x ^ 2)| < 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        have : 0 < x ^ 2 := by positivity
        linarith
      refine seqLim_congr 0 (fun n _ => ?_) (lim_pow_small hq)
      rw [← Real.exp_nat_mul]; ring_nf
  · exact not_unif_of_not_cont (fun n => contOn_of_continuous (by fun_prop) _) delta0_not_cont

/-- **Problem 1 (v)**, read as `fₙ(x) = e^{-x²/n}` on `ℝ`: converges pointwise to `1`, not
uniformly (`fₙ(√n) = e⁻¹`).  The book prints `fₙ(x) = e^{-x²}/n`, which converges to `0`
uniformly; that is `Chapter24Audit.problem1_v'`. -/
theorem problem1_v :
    PtwiseLimOn (fun n x => Real.exp (-(x ^ 2 / n))) (fun _ => 1) univ ∧
      ¬ UnifLimOn (fun n x => Real.exp (-(x ^ 2 / n))) (fun _ => 1) univ := by
  constructor
  · intro x _
    rw [seqLim_iff_tendsto]
    have h1 : Tendsto (fun n : ℕ => x ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => -(x ^ 2 / (n : ℝ))) atTop (𝓝 0) := by simpa using h1.neg
    have := (Real.continuous_exp.tendsto 0).comp h2
    simpa [Function.comp_def] using this
  · refine not_unif_of_far (ε := 1 / 2) (by norm_num) fun N => ⟨N + 1, by omega,
      Real.sqrt ((N + 1 : ℕ) : ℝ), trivial, ?_⟩
    rw [Real.sq_sqrt (by positivity), div_self (by positivity)]
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
    rw [abs_of_pos (by linarith [Real.exp_pos (-1)])]
    linarith

/-! ## Problem 2 -/

/-- **Problem 2 (i).** `fₙ(x) = xⁿ - x²ⁿ` on `[0, 1]` converges pointwise to `0`; the maximum of
`|fₙ|` on `[0, 1]` is `1/4`, so the convergence is not uniform. -/
theorem problem2_i :
    PtwiseLimOn (fun n x => x ^ n - x ^ (2 * n)) (fun _ => 0) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n → (∀ x ∈ Icc (0:ℝ) 1, |x ^ n - x ^ (2 * n)| ≤ 1 / 4) ∧
        ∃ x ∈ Icc (0:ℝ) 1, x ^ n - x ^ (2 * n) = 1 / 4) ∧
      ¬ UnifLimOn (fun n x => x ^ n - x ^ (2 * n)) (fun _ => 0) (Icc 0 1) := by
  have hmax : ∀ n : ℕ, 1 ≤ n → (∀ x ∈ Icc (0:ℝ) 1, |x ^ n - x ^ (2 * n)| ≤ 1 / 4) ∧
      ∃ x ∈ Icc (0:ℝ) 1, x ^ n - x ^ (2 * n) = 1 / 4 := by
    intro n hn
    constructor
    · intro x hx
      have ht0 : 0 ≤ x ^ n := pow_nonneg hx.1 n
      have ht1 : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2
      rw [pow_mul', abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (x ^ n - 1 / 2)]
    · refine ⟨(1 / 2) ^ (1 / (n : ℝ)), ⟨by positivity,
        Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)⟩, ?_⟩
      have h : ((1 / 2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          one_div_mul_cancel (by have : (0:ℝ) < n := by exact_mod_cast hn
                                 exact this.ne'), Real.rpow_one]
      rw [pow_mul', h]; norm_num
  refine ⟨fun x hx => ?_, hmax, not_unif_of_far (ε := 1 / 4) (by norm_num) fun N => ?_⟩
  · rcases hx.2.lt_or_eq with h | h
    · have h1 : SeqLim (fun n => x ^ n) 0 := lim_pow_small (by rw [abs_of_nonneg hx.1]; exact h)
      have h2 := seqLim_sub h1 (seqLim_mul h1 h1)
      simp only [sub_zero, mul_zero] at h2
      refine seqLim_congr 0 (fun n _ => ?_) h2
      simp only; rw [pow_mul']; ring
    · subst h; simpa using seqLim_const 0
  · obtain ⟨x, hx, hfx⟩ := (hmax (N + 1) (by omega)).2
    exact ⟨N + 1, by omega, x, hx, by rw [hfx]; norm_num⟩

/-- **Problem 2 (ii).** `fₙ(x) = nx/(1 + n + x)` on `[0, ∞)` converges pointwise to `x`, not
uniformly (`x - fₙ(x) = x(1 + x)/(1 + n + x)` is large for `x = n`). -/
theorem problem2_ii :
    PtwiseLimOn (fun n x => n * x / (1 + n + x)) (fun x => x) (Ici 0) ∧
      ¬ UnifLimOn (fun n x => n * x / (1 + n + x)) (fun x => x) (Ici 0) := by
  constructor
  · intro x hx
    rw [seqLim_iff_tendsto]
    have := (tendsto_natCast_div_add_atTop (1 + x : ℝ)).const_mul x
    rw [mul_one] at this
    refine this.congr fun n => ?_
    show x * ((n : ℝ) / (n + (1 + x))) = n * x / (1 + n + x)
    rw [show (1 + (n : ℝ) + x) = n + (1 + x) by ring]; ring
  · refine not_unif_of_far (ε := 1 / 2) (by norm_num) fun N => ⟨N + 1, by omega, ((N + 1 : ℕ) : ℝ),
      by show (0:ℝ) ≤ _; positivity, ?_⟩
    set n : ℝ := ((N + 1 : ℕ) : ℝ)
    have hn : 1 ≤ n := by simp [n]
    have e : n - n * n / (1 + n + n) = n * (1 + n) / (1 + 2 * n) := by field_simp; ring
    rw [e, abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
    nlinarith

/-- **Problem 2 (iv).** `√(x² + 1/n²) → |x|` uniformly on `ℝ` (this is the example of Figure 8). -/
theorem problem2_iv : UnifLimOn (fun n x => Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2)) (fun x => |x|) univ :=
  sqrt_to_abs.2.1

/-- **Problem 2 (iii).** On `[a, ∞)`, `a > 0`, `√(x² + 1/n²) → x` uniformly. -/
theorem problem2_iii {a : ℝ} (ha : 0 < a) :
    UnifLimOn (fun n x => Real.sqrt (x ^ 2 + 1 / (n : ℝ) ^ 2)) (fun x => x) (Ici a) :=
  unifLimOn_congr (unifLimOn_mono problem2_iv (subset_univ _))
    fun x hx => abs_of_pos (lt_of_lt_of_le ha hx)

/-- `0 ≤ √(x + h) - √x ≤ √h` for all `x` and `h ≥ 0` (with `√y = 0` for `y < 0`). -/
theorem sqrt_diff_bound (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ Real.sqrt (x + h) - Real.sqrt x ∧ Real.sqrt (x + h) - Real.sqrt x ≤ Real.sqrt h := by
  constructor
  · linarith [Real.sqrt_le_sqrt (show x ≤ x + h by linarith)]
  · rcases le_or_gt x 0 with hx | hx
    · rw [Real.sqrt_eq_zero'.mpr hx, sub_zero]; exact Real.sqrt_le_sqrt (by linarith)
    · have h1 : x + h ≤ (Real.sqrt x + Real.sqrt h) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hh]
        nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg h, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg h)]
      have := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at this
      linarith

/-- **Problem 2 (vi).** `√(x + 1/n) - √x → 0` uniformly (on `ℝ`, with the convention `√y = 0` for
`y < 0`; in particular on `[0, ∞)` where the functions are defined), since
`0 ≤ √(x + 1/n) - √x ≤ √(1/n)`. -/
theorem problem2_vi :
    UnifLimOn (fun n x => Real.sqrt (x + 1 / n) - Real.sqrt x) (fun _ => 0) univ := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨N, fun x _ n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_trans (lt_trans (by positivity) hN) hn'
  obtain ⟨h1, h2⟩ := sqrt_diff_bound x (show (0:ℝ) ≤ 1 / n by positivity)
  have h3 : Real.sqrt (1 / n) < ε := by
    rw [Real.sqrt_lt' hε, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ (by positivity)] at hN; nlinarith
  rw [zero_sub, abs_neg, abs_of_nonneg h1]; linarith

/-- **Problem 2 (v).** On `[a, ∞)`, `a > 0`, `√(x + 1/n) - √x → 0` uniformly. -/
theorem problem2_v {a : ℝ} (ha : 0 < a) :
    UnifLimOn (fun n x => Real.sqrt (x + 1 / n) - Real.sqrt x) (fun _ => 0) (Ici a) :=
  unifLimOn_mono problem2_vi (subset_univ _)

/-- **Problem 2 (vii).** On `[a, ∞)`, `a > 0`, `n(√(x + 1/n) - √x) → 1/(2√x)` uniformly (using (v)). -/
theorem problem2_vii {a : ℝ} (ha : 0 < a) :
    UnifLimOn (fun n x => n * (Real.sqrt (x + 1 / n) - Real.sqrt x))
      (fun x => 1 / (2 * Real.sqrt x)) (Ici a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := problem2_v ha (4 * a * ε) (by positivity)
  refine ⟨N, fun x hx n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxa : a ≤ x := hx
  have hx0 : 0 < x := lt_of_lt_of_le ha hxa
  set u := Real.sqrt (x + 1 / n)
  set v := Real.sqrt x
  have hv : 0 < v := Real.sqrt_pos.mpr hx0
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have huv2 : u ^ 2 - v ^ 2 = 1 / n := by
    simp only [u, v]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hx0.le]; ring
  have hvu : v ≤ u := Real.sqrt_le_sqrt (by have : (0:ℝ) ≤ 1 / n := by positivity
                                            linarith)
  have hv2 : v ^ 2 = x := Real.sq_sqrt hx0.le
  have hsum : 0 < u + v := by linarith
  have hfn : (n : ℝ) * (u - v) = 1 / (u + v) := by
    field_simp
    have : (u - v) * (u + v) = 1 / n := by rw [← huv2]; ring
    field_simp at this ⊢; linarith
  have hdiff : 1 / (2 * v) - n * (u - v) = (u - v) / (2 * v * (u + v)) := by
    rw [hfn]; field_simp; ring
  have hbound := hN x hx n hn
  rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hbound
  show |1 / (2 * v) - n * (u - v)| < ε
  rw [hdiff, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  have : 4 * a ≤ 2 * v * (u + v) := by nlinarith
  nlinarith

/-- **Problem 2 (viii).** On `[0, ∞)` the sequence `n(√(x + 1/n) - √x)` has no pointwise limit: at
`x = 0` it is `√n`, which is unbounded. -/
theorem problem2_viii :
    ¬ ∃ g : ℝ → ℝ, PtwiseLimOn (fun n x => n * (Real.sqrt (x + 1 / n) - Real.sqrt x)) g (Ici 0) := by
  rintro ⟨g, hg⟩
  obtain ⟨M, hM⟩ := seqLim_bdd (hg 0 (Set.mem_Ici.mpr le_rfl))
  obtain ⟨k, hk⟩ := exists_nat_gt (M ^ 2)
  have := hM (k + 1)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have e : ((k + 1 : ℕ) : ℝ) * (Real.sqrt (0 + 1 / ((k + 1 : ℕ) : ℝ)) - Real.sqrt 0) =
      Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [zero_add, Real.sqrt_zero, sub_zero, Real.sqrt_div' _ hk1.le, Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt hk1.le]
  simp only at this
  rw [e, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have h2 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 ≤ M ^ 2 := by
    have := Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)
    nlinarith
  rw [Real.sq_sqrt hk1.le] at h2
  push_cast at h2
  linarith

/-! ## Problem 3: Taylor series -/

/-- `HasSum` form of a power series converging on `(-R, R)`. -/
theorem ps_hasSum_conv {c : ℕ → ℝ} {R y : ℝ} (h : ConvOn c R) (hy : |y| < R) :
    HasSum (fun n => c n * y ^ n) (psSum c y) := by
  have hy0 := abs_nonneg y
  have hx₀ : |(|y| + R) / 2| = (|y| + R) / 2 := abs_of_pos (by linarith)
  exact ps_hasSum_of_lt (h _ (by rw [hx₀]; linarith)) (by rw [hx₀]; linarith)

/-- A `HasSum` on `(-R, R)` gives convergence there and identifies `psSum`. -/
theorem convOn_of_hasSum {c : ℕ → ℝ} {R : ℝ} {f : ℝ → ℝ}
    (h : ∀ x, |x| < R → HasSum (fun n => c n * x ^ n) (f x)) :
    ConvOn c R ∧ ∀ x, |x| < R → psSum c x = f x :=
  ⟨fun x hx => (pst_of_hasSum (h x hx)).isSummable, fun x hx => ssum_eq (pst_of_hasSum (h x hx))⟩

/-- Coefficients `-1/a^{n+1}` of `1/(x - a)`. -/
noncomputable def invLinC (a : ℝ) (n : ℕ) : ℝ := -1 / a ^ (n + 1)

theorem invLin_hasSum {a x : ℝ} (ha : a ≠ 0) (hx : |x| < |a|) :
    HasSum (fun n => invLinC a n * x ^ n) (1 / (x - a)) := by
  have hr : |x / a| < 1 := by rw [abs_div, div_lt_one (abs_pos.mpr ha)]; exact hx
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (-1 / a)
  have hxa : x - a ≠ 0 := by
    intro h0; have : x = a := by linarith
    rw [this] at hx; exact lt_irrefl _ hx
  have e : -1 / a * (1 - x / a)⁻¹ = 1 / (x - a) := by
    have : a - x ≠ 0 := fun h' => hxa (by linarith)
    field_simp; ring
  rw [e] at h
  exact t8_hasSum_congr h fun n => by simp only [invLinC, div_pow, pow_succ]; field_simp

/-- **Problem 3 (i).** For `a ≠ 0` the Taylor series of `1/(x - a)` at `0` is
`-∑ xⁿ/aⁿ⁺¹`, and it converges to `1/(x - a)` for `|x| < |a|`. -/
theorem problem3_i {a : ℝ} (ha : a ≠ 0) :
    IsTaylorAt0 (fun x => 1 / (x - a)) (invLinC a) ∧
      ∀ x, |x| < |a| → SumsTo (fun n => pst (invLinC a) n x) (1 / (x - a)) := by
  obtain ⟨hc, he⟩ := convOn_of_hasSum (R := |a|) fun x hx => invLin_hasSum ha hx
  exact ⟨isTaylorAt0_of_ps (abs_pos.mpr ha) hc he, fun x hx => pst_of_hasSum (invLin_hasSum ha hx)⟩

/-- Coefficients of `log (x - a)`: `log (-a)` and then `-1/(n aⁿ)`. -/
noncomputable def logLinC (a : ℝ) (n : ℕ) : ℝ := if n = 0 then Real.log (-a) else -1 / (n * a ^ n)

theorem logLin_hasSum {a x : ℝ} (ha : a ≠ 0) (hx : |x| < |a|) :
    HasSum (fun n => logLinC a n * x ^ n) (Real.log (x - a)) := by
  have hr : |x / a| < 1 := by rw [abs_div, div_lt_one (abs_pos.mpr ha)]; exact hx
  have hpos : 0 < 1 - x / a := by linarith [le_abs_self (x / a)]
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hr).neg
  rw [neg_neg] at h
  rw [← hasSum_nat_add_iff' 1]
  have e : Real.log (x - a) = Real.log (-a) + Real.log (1 - x / a) := by
    rw [← Real.log_mul (neg_ne_zero.mpr ha) hpos.ne']; congr 1; field_simp; ring
  simp only [Finset.range_one, Finset.sum_singleton, logLinC, if_true, pow_zero, mul_one]
  rw [e, add_sub_cancel_left]
  exact t8_hasSum_congr h fun n => by
    simp only [Nat.add_one_ne_zero, if_false, div_pow]; push_cast; field_simp

/-- **Problem 3 (ii).** For `a ≠ 0` the Taylor series of `log (x - a)` at `0` is
`log (-a) - ∑_{n ≥ 1} xⁿ/(n aⁿ)`, converging for `|x| < |a|`.  (Lean's `Real.log y` is `log |y|`,
so for `a > 0` this is the Taylor series of `log |x - a| = log (a - x)`; in Spivak's sense
`log (x - a)` is defined near `0` only for `a < 0`.) -/
theorem problem3_ii {a : ℝ} (ha : a ≠ 0) :
    IsTaylorAt0 (fun x => Real.log (x - a)) (logLinC a) ∧
      ∀ x, |x| < |a| → SumsTo (fun n => pst (logLinC a) n x) (Real.log (x - a)) := by
  obtain ⟨hc, he⟩ := convOn_of_hasSum (R := |a|) fun x hx => logLin_hasSum ha hx
  exact ⟨isTaylorAt0_of_ps (abs_pos.mpr ha) hc he, fun x hx => pst_of_hasSum (logLin_hasSum ha hx)⟩

/-- Coefficients `(2n choose n)/4ⁿ = 1·3⋯(2n-1)/(2·4⋯2n)` of `(1 - x)^{-1/2}`. -/
noncomputable def cbC (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4 ^ n

theorem cbC_eq (n : ℕ) : Ring.choose (-1 / 2 : ℝ) n * (-1) ^ n = cbC n := by
  induction n with
  | zero => simp [cbC]
  | succ n ih =>
    rw [p18_choose_succ, pow_succ]
    have h := Nat.succ_mul_centralBinom_succ n
    have h' : ((n + 1 : ℕ) : ℝ) * ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast h
    have hcb : ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) / (n + 1) := by
      rw [← h']; push_cast; field_simp
    rw [cbC, hcb, pow_succ]
    rw [cbC] at ih
    have : Ring.choose (-1 / 2 : ℝ) n * (-1 / 2 - n) / (n + 1) * ((-1) ^ n * -1) =
        (Ring.choose (-1 / 2 : ℝ) n * (-1) ^ n) * ((1 / 2 + n) / (n + 1)) := by ring
    rw [this, ih]; field_simp; ring

theorem cb_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => cbC n * x ^ n) (1 / Real.sqrt (1 - x)) := by
  have h := p18_hasSum (-1 / 2) (-x) (by rwa [abs_neg])
  have hpos : 0 ≤ 1 - x := by linarith [le_abs_self x]
  have e : (1 + -x) ^ (-1 / 2 : ℝ) = 1 / Real.sqrt (1 - x) := by
    rw [← sub_eq_add_neg, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hpos]; norm_num
  rw [e] at h
  refine t8_hasSum_congr h fun n => ?_
  rw [← cbC_eq, neg_pow]; ring

/-- **Problem 3 (iii).** The Taylor series of `1/√(1 - x) = (1 - x)^{-1/2}` at `0` is
`∑ (2n choose n)/4ⁿ · xⁿ = 1 + x/2 + (1·3)/(2·4) x² + ⋯` (via the binomial series of Problem 23-18),
converging for `|x| < 1`. -/
theorem problem3_iii :
    IsTaylorAt0 (fun x => 1 / Real.sqrt (1 - x)) cbC ∧
      ∀ x, |x| < 1 → SumsTo (fun n => pst cbC n x) (1 / Real.sqrt (1 - x)) := by
  obtain ⟨hc, he⟩ := convOn_of_hasSum (R := 1) fun x hx => cb_hasSum hx
  exact ⟨isTaylorAt0_of_ps one_pos hc he, fun x hx => pst_of_hasSum (cb_hasSum hx)⟩

/-- Coefficients of `1/√(1 - x²)`: `(2k choose k)/4ᵏ` at `x²ᵏ`. -/
noncomputable def cb2C (n : ℕ) : ℝ := if n % 2 = 0 then cbC (n / 2) else 0

theorem cb2_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => cb2C n * x ^ n) (1 / Real.sqrt (1 - x ^ 2)) := by
  have hx2 : |x ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx two_ne_zero
  have he : HasSum (fun k => cb2C (2 * k) * x ^ (2 * k)) (1 / Real.sqrt (1 - x ^ 2)) :=
    t8_hasSum_congr (cb_hasSum hx2) fun k => by
      simp only [cb2C, show (2 * k) % 2 = 0 by omega, if_true, show 2 * k / 2 = k by omega, pow_mul]
  have ho : HasSum (fun k => cb2C (2 * k + 1) * x ^ (2 * k + 1)) 0 := by
    have : (fun k => cb2C (2 * k + 1) * x ^ (2 * k + 1)) = fun _ => 0 := by
      funext k; simp [cb2C, show (2 * k + 1) % 2 = 1 by omega]
    rw [this]; exact hasSum_zero
  have := HasSum.even_add_odd (f := fun n => cb2C n * x ^ n) he ho
  rwa [add_zero] at this

/-- **Problem 3 (iv).** The Taylor series of `1/√(1 - x²)` at `0` is
`∑ (2k choose k)/4ᵏ · x²ᵏ = 1 + x²/2 + (1·3)/(2·4) x⁴ + ⋯`, converging for `|x| < 1`. -/
theorem problem3_iv :
    IsTaylorAt0 (fun x => 1 / Real.sqrt (1 - x ^ 2)) cb2C ∧
      ∀ x, |x| < 1 → SumsTo (fun n => pst cb2C n x) (1 / Real.sqrt (1 - x ^ 2)) := by
  obtain ⟨hc, he⟩ := convOn_of_hasSum (R := 1) fun x hx => cb2_hasSum hx
  exact ⟨isTaylorAt0_of_ps one_pos hc he, fun x hx => pst_of_hasSum (cb2_hasSum hx)⟩

/-- Coefficients of `arcsin x = x + (1/2) x³/3 + (1·3)/(2·4) x⁵/5 + ⋯`. -/
noncomputable def asinC (n : ℕ) : ℝ := if n % 2 = 1 then cbC (n / 2) / n else 0

theorem dco_asinC : dco asinC = cb2C := by
  funext n
  simp only [dco, asinC, cb2C]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1) / 2 = 2 * k / 2 by omega]
    push_cast; field_simp
  · rw [if_neg (by omega), if_neg (by omega), mul_zero]

theorem asinC_conv : ConvOn asinC 1 := by
  intro x hx
  have hcb : ConvOn cb2C 1 := (convOn_of_hasSum (R := 1) fun x hx => cb2_hasSum hx).1
  have habs : AbsSummable (fun n => pst cb2C n x) := by
    have hy0 := abs_nonneg x
    have hx₀ : |(|x| + 1) / 2| = (|x| + 1) / 2 := abs_of_pos (by linarith)
    exact ps_abs_of_lt (hcb _ (by rw [hx₀]; linarith)) (by rw [hx₀]; linarith)
  rw [← isSummable_shift_iff 1]
  apply Chapter23.theorem5
  refine Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun m hm => ?_) habs
  simp only [pst, Nat.add_sub_cancel, abs_mul, abs_pow]
  have hm' : asinC m = cb2C (m - 1) / m := by
    simp only [asinC, cb2C]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [if_neg (by omega), if_neg (by omega)]; simp
    · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1 - 1) / 2 = (2 * k + 1) / 2 by omega]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx1 : |x| ^ m ≤ |x| ^ (m - 1) := pow_le_pow_of_le_one (abs_nonneg x) hx.le (by omega)
  rw [hm', abs_div, Nat.abs_cast]
  calc |cb2C (m - 1)| / m * |x| ^ m ≤ |cb2C (m - 1)| * |x| ^ m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_self (abs_nonneg _) hm1
    _ ≤ |cb2C (m - 1)| * |x| ^ (m - 1) := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)

/-- **Problem 3 (v).** The Taylor series of `arcsin` at `0` is
`∑ (2k choose k)/4ᵏ · x²ᵏ⁺¹/(2k+1) = x + (1/2) x³/3 + (1·3)/(2·4) x⁵/5 + ⋯`; it converges to
`arcsin x` for `|x| < 1` (differentiate term by term and compare with (iv)). -/
theorem problem3_v :
    IsTaylorAt0 Real.arcsin asinC ∧
      ∀ x, |x| < 1 → SumsTo (fun n => pst asinC n x) (Real.arcsin x) := by
  have hd : ∀ x, |x| < 1 → HasDerivAtPoint (psSum asinC) x (1 / Real.sqrt (1 - x ^ 2)) := by
    intro x hx
    have h := (theorem6_R asinC_conv).2 x hx
    rwa [dco_asinC, (convOn_of_hasSum (R := 1) fun x hx => cb2_hasSum hx).2 x hx] at h
  have heq : ∀ x, |x| < 1 → psSum asinC x = Real.arcsin x := by
    refine eq_of_deriv_eq (fun x hx => ⟨_, hd x hx, Bridge.of_hasDerivAt
      (Real.hasDerivAt_arcsin (by intro h; rw [h] at hx; norm_num at hx)
        (by intro h; rw [h] at hx; norm_num at hx))⟩) ?_
    rw [psSum_zero, Real.arcsin_zero]; simp [asinC]
  refine ⟨isTaylorAt0_of_ps one_pos asinC_conv heq, fun x hx => ?_⟩
  rw [← heq x hx]; exact sumsTo_ssum (asinC_conv x hx)

/-! ## Problem 4 -/

/-- **Problem 4 (i).** `1 - x + x²/2! - x³/3! + ⋯ = e^{-x}`. -/
theorem problem4_i (x : ℝ) :
    SumsTo (fun n => pst (fun n => (-1) ^ n / (n.factorial : ℝ)) n x) (Real.exp (-x)) := by
  refine sumsTo_congr (fun n _ => ?_) (expC_sum (-x))
  simp only [pst, expC]; rw [neg_pow x]; ring

/-- **Problem 4 (ii).** `1 - x³ + x⁶ - x⁹ + ⋯ = 1/(1 + x³)` for `|x| < 1` (the series
`1 - y + y² - ⋯ = 1/(1 + y)` with `y = x³`). -/
theorem problem4_ii {x : ℝ} (hx : |x| < 1) :
    SumsTo (fun n => (-1) ^ (n - 1) * x ^ (3 * (n - 1))) (1 / (1 + x ^ 3)) := by
  have hr : |-x ^ 3| < 1 := by rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have := geometric hr
  rw [sub_neg_eq_add] at this
  refine sumsTo_congr (fun n _ => ?_) this
  rw [neg_pow (x ^ 3), ← pow_mul]

/-- **Problem 4 (iii).** `x²/2 - x³/(3·2) + x⁴/(4·3) - ⋯ = (1 + x) log (1 + x) - x` for
`|x| < 1` (its derivative is the series of `log (1 + x)`). -/
theorem problem4_iii {x : ℝ} (hx : |x| < 1) :
    SumsTo (fun n => (-1) ^ (n + 1) * x ^ (n + 1) / ((n + 1) * n))
      ((1 + x) * Real.log (1 + x) - x) := by
  set b : ℕ → ℝ := fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)
  have hb : SumsTo b (Real.log (1 + x)) := t8_series_log_lt hx
  have h1 := sumsTo_const_mul x hb
  have h2 := (sumsTo_shift_iff 1).mpr hb
  have hb1 : psum b 1 = x := by simp [psum, b]
  rw [hb1] at h2
  have := sumsTo_add h1 h2
  rw [show x * Real.log (1 + x) + (Real.log (1 + x) - x) = (1 + x) * Real.log (1 + x) - x by ring]
    at this
  refine sumsTo_congr (fun n hn => ?_) this
  have hn0 : (n : ℝ) ≠ 0 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  simp only [b]
  push_cast
  field_simp
  ring

/-! ## Problem 5 -/

/-- **Problem 5 (i).** `∑_{n≥0} (-1)ⁿ 2²ⁿ π²ⁿ/(2n)! = cos 2π = 1`. -/
theorem problem5_i :
    Sum0 (fun n : ℕ => (-1) ^ n * 2 ^ (2 * n) * Real.pi ^ (2 * n) / ((2 * n).factorial : ℝ)) 1 := by
  apply sumsTo0_of_hasSum
  have := Real.hasSum_cos (2 * Real.pi)
  rw [Real.cos_two_pi] at this
  exact t8_hasSum_congr this fun n => by rw [mul_pow]; ring

/-- **Problem 5 (ii).** `∑_{n≥0} 1/(2n)! = cosh 1 = (e + 1/e)/2`. -/
theorem problem5_ii :
    Sum0 (fun n : ℕ => 1 / ((2 * n).factorial : ℝ))
      ((Real.exp 1 + 1 / Real.exp 1) / 2) := by
  apply sumsTo0_of_hasSum
  have := Real.hasSum_cosh 1
  rw [Real.cosh_eq, Real.exp_neg, ← one_div] at this
  exact t8_hasSum_congr this fun n => by simp

/-- **Problem 5 (iii).** `∑_{n≥0} (1/(2n+1)) (1/2)²ⁿ⁺¹ = (1/2) log 3` (the series of
`(1/2) log ((1 + x)/(1 - x))` at `x = 1/2`). -/
theorem problem5_iii :
    Sum0 (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) * (1 / 2) ^ (2 * n + 1))
      (Real.log 3 / 2) := by
  apply sumsTo0_of_hasSum
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := 1 / 2) (by norm_num)).mul_left (1 / 2)
  have e : 1 / 2 * (Real.log (1 + 1 / 2) - Real.log (1 - 1 / 2)) = Real.log 3 / 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num), show (1 + 1 / 2 : ℝ) / (1 - 1 / 2) = 3 by norm_num]
    ring
  rw [e] at h
  exact t8_hasSum_congr h fun n => by ring

/-- **Problem 5 (iv).** `∑_{n≥0} n/2ⁿ = 2`. -/
theorem problem5_iv : Sum0 (fun n : ℕ => (n : ℝ) / 2 ^ n) 2 := by
  apply sumsTo0_of_hasSum
  have := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  norm_num at this
  exact t8_hasSum_congr this fun n => by rw [div_eq_mul_inv, one_div, inv_pow]

/-- **Problem 5 (v).** `∑_{n≥0} 1/(3ⁿ(n+1)) = 3 log (3/2)` (`3 · ∑ yⁿ⁺¹/(n+1)` with `y = 1/3`). -/
theorem problem5_v :
    Sum0 (fun n : ℕ => 1 / (3 ^ n * ((n : ℝ) + 1))) (3 * Real.log (3 / 2)) := by
  apply sumsTo0_of_hasSum
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / 3) (by norm_num)).mul_left 3
  have e : 3 * -Real.log (1 - 1 / 3) = 3 * Real.log (3 / 2) := by
    rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [e] at h
  exact t8_hasSum_congr h fun n => by rw [div_pow, one_pow, pow_succ]; field_simp

/-- **Problem 5 (vi).** `∑_{n≥0} (2n+1)/(2ⁿ n!) = 2√e` (use `∑ n xⁿ/n! = x eˣ` and
`∑ xⁿ/n! = eˣ` at `x = 1/2`). -/
theorem problem5_vi :
    Sum0 (fun n : ℕ => (2 * (n : ℝ) + 1) / (2 ^ n * (n.factorial : ℝ)))
      (2 * Real.exp (1 / 2)) := by
  apply sumsTo0_of_hasSum
  set x : ℝ := 1 / 2
  have hE : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hN : HasSum (fun n : ℕ => (n : ℝ) * x ^ n / (n.factorial : ℝ)) (x * Real.exp x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, zero_div,
      sub_zero]
    refine t8_hasSum_congr (hE.mul_left x) fun n => ?_
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have := (hN.mul_left 2).add hE
  rw [show 2 * (x * Real.exp x) + Real.exp x = 2 * Real.exp (1 / 2) by simp only [x]; ring] at this
  refine t8_hasSum_congr this fun n => ?_
  simp only [x, div_pow, one_pow]
  field_simp

/-! ## Problem 6 -/

/-- Coefficients of `sin x / x = 1 - x²/3! + x⁴/5! - ⋯`. -/
noncomputable def sincC (n : ℕ) : ℝ := if n % 2 = 0 then (-1) ^ (n / 2) / ((n + 1).factorial : ℝ) else 0

/-- `sin x / x` extended by `1` at `0`. -/
noncomputable def sinc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x

theorem sinc_hasSum (x : ℝ) : HasSum (fun n => sincC n * x ^ n) (sinc x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [sinc, if_true]
    convert hasSum_single (f := fun n => sincC n * (0:ℝ) ^ n) 0 (fun n hn => by simp [hn]) using 1
    simp [sincC]
  · simp only [sinc, hx, if_false]
    have he : HasSum (fun k => sincC (2 * k) * x ^ (2 * k)) (Real.sin x / x) :=
      t8_hasSum_congr ((Real.hasSum_sin x).div_const x) fun k => by
        simp only [sincC, show (2 * k) % 2 = 0 by omega, if_true, show 2 * k / 2 = k by omega]
        rw [pow_succ]; field_simp
    have ho : HasSum (fun k => sincC (2 * k + 1) * x ^ (2 * k + 1)) 0 := by
      have : (fun k => sincC (2 * k + 1) * x ^ (2 * k + 1)) = fun _ => 0 := by
        funext k; simp [sincC, show (2 * k + 1) % 2 = 1 by omega]
      rw [this]; exact hasSum_zero
    have := HasSum.even_add_odd (f := fun n => sincC n * x ^ n) he ho
    rwa [add_zero] at this

/-- **Problem 6.** For `f(x) = sin x / x` (`f(0) = 1`): `f⁽ᵏ⁾(0) = 0` for odd `k` and
`f⁽ᵏ⁾(0) = (-1)^{k/2}/(k+1)` for even `k` — for every derivative sequence of `f` near `0` (and one
exists, given by the power series).
**Correction to Spivak (answer section):** p. 650 prints `f⁽ᵏ⁾(0) = (-1)ⁿ/(2n+1)!` for `k = 2n`.
That is the Taylor *coefficient* `aₖ`, not the derivative: `f⁽ᵏ⁾(0) = k!·aₖ =
(2n)!·(-1)ⁿ/(2n+1)! = (-1)ⁿ/(2n+1)`. -/
theorem problem6 :
    (∃ F : ℕ → ℝ → ℝ, (∀ x, F 0 x = sinc x) ∧ LocDerivSeq F 1) ∧
      ∀ (F : ℕ → ℝ → ℝ) (δ : ℝ), 0 < δ → (∀ x, |x| < δ → F 0 x = sinc x) → LocDerivSeq F δ →
        ∀ k, F k 0 = if k % 2 = 0 then (-1) ^ (k / 2) / ((k : ℝ) + 1) else 0 := by
  obtain ⟨hc, he⟩ := convOn_of_hasSum (R := 1) fun x _ => sinc_hasSum x
  have hc' : ConvOn sincC 2 := fun x _ => (pst_of_hasSum (sinc_hasSum x)).isSummable
  refine ⟨⟨fun k => psSum (dco^[k] sincC), fun x => ssum_eq (pst_of_hasSum (sinc_hasSum x)),
    ps_locDerivSeq hc⟩, fun F δ hδ hF0 hF k => ?_⟩
  have := isTaylorAt0_of_ps one_pos hc he F δ hδ hF0 hF k
  rw [div_eq_iff (by positivity)] at this
  rw [this, sincC]
  split_ifs
  · rw [Nat.factorial_succ]; push_cast; field_simp
  · simp

/-! ## Problem 7: the binomial series -/

/-- The binomial series `∑ (α choose n) xⁿ` converges for `|x| < 1` (Problem 23-18 (a)). -/
theorem binom_conv (α : ℝ) : ConvOn (fun n => Ring.choose α n) 1 := fun r hr => problem18_a α r hr

/-- **Problem 7 (a).** For `f(x) = ∑ (α choose n) xⁿ`, `(1 + x) f'(x) = α f(x)` for `|x| < 1`. -/
theorem problem7_a (α : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAtPoint (psSum (fun n => Ring.choose α n)) x (psSum (dco fun n => Ring.choose α n) x) ∧
      (1 + x) * psSum (dco fun n => Ring.choose α n) x = α * psSum (fun n => Ring.choose α n) x := by
  set c : ℕ → ℝ := fun n => Ring.choose α n
  obtain ⟨hdc, hder⟩ := theorem6_R (binom_conv α)
  refine ⟨hder x hx, ?_⟩
  have hD := ps_hasSum_conv hdc hx
  have hF := ps_hasSum_conv (binom_conv α) hx
  have hxD : HasSum (fun n : ℕ => (n : ℝ) * c n * x ^ n) (x * psSum (dco c) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
    exact t8_hasSum_congr (hD.mul_left x) fun n => by simp only [dco]; push_cast; ring
  have hsum := hD.add hxD
  have hα : HasSum (fun n : ℕ => dco c n * x ^ n + (n : ℝ) * c n * x ^ n) (α * psSum c x) :=
    t8_hasSum_congr (hF.mul_left α) fun n => by
      simp only [dco, c]
      rw [p18_choose_succ]
      field_simp
      ring
  have := hsum.unique hα
  linarith

/-- **Problem 7 (b).** Any `f` with `(1 + x) f'(x) = α f(x)` on `(-1, 1)` is `c(1 + x)^α` (consider
`f(x)/(1 + x)^α`); hence the binomial series: `(1 + x)^α = ∑ (α choose n) xⁿ` for `|x| < 1`. -/
theorem problem7_b (α : ℝ) :
    (∀ (f f' : ℝ → ℝ), (∀ x, |x| < 1 → HasDerivAtPoint f x (f' x) ∧ (1 + x) * f' x = α * f x) →
      ∃ c, ∀ x, |x| < 1 → f x = c * (1 + x) ^ α) ∧
    ∀ x, |x| < 1 → SumsTo (fun n => pst (fun n => Ring.choose α n) n x) ((1 + x) ^ α) := by
  have hgen : ∀ (f f' : ℝ → ℝ), (∀ x, |x| < 1 → HasDerivAtPoint f x (f' x) ∧ (1 + x) * f' x = α * f x) →
      ∀ x, |x| < 1 → f x = f 0 * (1 + x) ^ α := by
    intro f f' hf
    have hpos : ∀ x : ℝ, |x| < 1 → 0 < 1 + x := fun x hx => by linarith [neg_abs_le x]
    have hg := eq_of_deriv_eq (R := 1) (f := fun x => f x / (1 + x) ^ α) (g := fun _ => f 0)
      (fun x hx => ?_) (by simp)
    · intro x hx
      have := hg x hx
      have hp : 0 < (1 + x) ^ α := Real.rpow_pos_of_pos (hpos x hx) α
      field_simp at this; linarith
    · refine ⟨0, Bridge.of_hasDerivAt ?_, Bridge.of_hasDerivAt (hasDerivAt_const x _)⟩
      have h1 := hpos x hx
      have hr : HasDerivAt (fun x => (1 + x) ^ α) (α * (1 + x) ^ (α - 1)) x := by
        have := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := α) (Or.inl h1.ne')).comp x
          ((hasDerivAt_id x).const_add 1)
        simpa [Function.comp_def] using this
      have hq := (Bridge.to_hasDerivAt (hf x hx).1).div hr (Real.rpow_pos_of_pos h1 α).ne'
      refine hq.congr_deriv ?_
      have hrel := (hf x hx).2
      have e : (1 + x) ^ α = (1 + x) * (1 + x) ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring]
        rw [Real.rpow_add h1, Real.rpow_one]
      rw [e]
      have : f' x * ((1 + x) * (1 + x) ^ (α - 1)) - f x * (α * (1 + x) ^ (α - 1)) = 0 := by
        rw [show f' x * ((1 + x) * (1 + x) ^ (α - 1)) = ((1 + x) * f' x) * (1 + x) ^ (α - 1) by ring,
          hrel]; ring
      rw [this, zero_div]
  refine ⟨fun f f' hf => ⟨f 0, hgen f f' hf⟩, fun x hx => ?_⟩
  have h := hgen (psSum fun n => Ring.choose α n) (psSum (dco fun n => Ring.choose α n))
    (fun x hx => problem7_a α hx) x hx
  rw [psSum_zero] at h
  simp only [Ring.choose_zero_right, one_mul] at h
  rw [← h]; exact sumsTo_ssum (binom_conv α x hx)

/-! ## Problem 8 -/

/-- `2√c |t| ≤ 1 + c t²`, i.e. `|t|/(1 + c t²) ≤ 1/(2√c)`. -/
theorem amgm_bound {c : ℝ} (hc : 0 < c) (t : ℝ) : |t| / (1 + c * t ^ 2) ≤ 1 / (2 * Real.sqrt c) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt c * |t| - 1), sq_abs t]

/-- `∑ 1/(2 n√n)` converges (`p = 3/2`). -/
theorem summable_three_halves : IsSummable (fun n : ℕ => 1 / (2 * (n * Real.sqrt n))) := by
  have h := ((p_series (3 / 2)).mpr (by norm_num)).const_mul (1 / 2)
  refine (isSummable_congr fun n hn => ?_).mp h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp

/-- **Problem 8.** `∑ x/(n(1 + nx²))` converges uniformly on `ℝ` (M-test with
`|x/(n(1 + nx²))| ≤ 1/(2n^{3/2})`). -/
theorem problem8 :
    UnifSumsTo (fun n x => x / (n * (1 + n * x ^ 2)))
      (fun x => ssum (fun n => x / (n * (1 + n * x ^ 2)))) univ := by
  refine (theorem4 (M := fun n : ℕ => 1 / (2 * (n * Real.sqrt n))) (fun n hn x _ => ?_)
    summable_three_halves).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := amgm_bound hn0 x
  rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (show (0:ℝ) < 1 + n * x ^ 2 by positivity),
    show |x| / (n * (1 + n * x ^ 2)) = (1 / n) * (|x| / (1 + n * x ^ 2)) by field_simp]
  calc (1 / (n : ℝ)) * (|x| / (1 + n * x ^ 2)) ≤ (1 / n) * (1 / (2 * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 / (2 * (n * Real.sqrt n)) := by field_simp

/-! ## Problem 9 -/

/-- The terms `2ⁿ sin (1/(3ⁿx))` (`n ≥ 0`, indexed from `1`). -/
noncomputable def p9f (n : ℕ) (x : ℝ) : ℝ := 2 ^ (n - 1) * Real.sin (1 / (3 ^ (n - 1) * x))

/-- **Problem 9 (a).** `∑ 2ⁿ sin (1/(3ⁿx))` converges uniformly on `[a, ∞)`, `a > 0`
(`|sin y| ≤ |y|` gives the bound `(2/3)ⁿ/a`). -/
theorem problem9_a {a : ℝ} (ha : 0 < a) :
    UnifSumsTo p9f (fun x => ssum (fun n => p9f n x)) (Ici a) ∧
      ∀ x ∈ Ici a, AbsSummable (fun n => p9f n x) := by
  have h := theorem4 (A := Ici a) (f := p9f) (M := fun n => 1 / a * (2 / 3 : ℝ) ^ (n - 1))
    (fun n hn x hx => ?_) ((geometric (r := (2 / 3 : ℝ)) (by norm_num [abs_of_pos])).isSummable.const_mul _)
  · exact ⟨h.2, h.1⟩
  · have hx0 : 0 < x := lt_of_lt_of_le ha hx
    have hxa : a ≤ x := hx
    unfold p9f
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ (n - 1) * |Real.sin (1 / (3 ^ (n - 1) * x))| ≤ 2 ^ (n - 1) * |1 / (3 ^ (n - 1) * x)| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
      _ = 2 ^ (n - 1) / (3 ^ (n - 1) * x) := by rw [abs_of_pos (by positivity)]; ring
      _ ≤ 2 ^ (n - 1) / (3 ^ (n - 1) * a) := by gcongr
      _ = 1 / a * (2 / 3) ^ (n - 1) := by rw [div_pow]; field_simp

/-- If the terms after the `n`-th are `≥ 0`, the remainder `∑ - sₙ` is at least the next term. -/
theorem tail_ge {g : ℕ → ℝ} {L : ℝ} {n : ℕ} (h : SumsTo g L) (hg : ∀ k, n < k → 0 ≤ g k) :
    g (n + 1) ≤ L - psum g n := by
  have hle : ∀ m, n + 1 ≤ m → psum g (n + 1) ≤ psum g m := fun m hm => by
    have := psum_sub (a := g) hm
    have : 0 ≤ ∑ i ∈ Finset.Ioc (n + 1) m, g i :=
      Finset.sum_nonneg fun i hi => hg i (by simp at hi; omega)
    linarith
  have := ge_of_tendsto (seqLim_iff_tendsto.mp h) (eventually_atTop.mpr ⟨n + 1, hle⟩)
  rw [psum_succ] at this; linarith

/-- **Problem 9 (b).** The series does not converge uniformly on `(0, ∞)`: for `x = 2/(π 3ᴺ)` the
remainder from the `N`-th term on is at least `2ᴺ sin (π/2) = 2ᴺ ≥ 1`. -/
theorem problem9_b : ¬ UnifSumsTo p9f (fun x => ssum (fun n => p9f n x)) (Ioi 0) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  set M := N + 1
  set x : ℝ := 2 / (Real.pi * 3 ^ M)
  have hx : 0 < x := by positivity
  have hs : SumsTo (fun n => p9f n x) (ssum fun n => p9f n x) :=
    sumsTo_ssum (Chapter23.theorem5 ((problem9_a hx).2 x (le_refl x)))
  have hang : ∀ j : ℕ, 1 / (3 ^ (M + j) * x) = Real.pi / 2 / 3 ^ j := fun j => by
    simp only [x, pow_add]; field_simp
  have hnn : ∀ k, M < k → 0 ≤ p9f k x := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = M + j + 1 := ⟨k - M - 1, by omega⟩
    unfold p9f
    rw [show M + j + 1 - 1 = M + j by omega, hang]
    apply mul_nonneg (by positivity)
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    calc Real.pi / 2 / 3 ^ j ≤ Real.pi / 2 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have ht := tail_ge hs hnn
  have hterm : p9f (M + 1) x = 2 ^ M := by
    unfold p9f
    rw [Nat.add_sub_cancel, show 1 / (3 ^ M * x) = Real.pi / 2 by simpa using hang 0, Real.sin_pi_div_two,
      mul_one]
  have := hN x hx M (by omega)
  simp only at this
  rw [hterm] at ht
  have h1 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  rw [abs_lt] at this
  linarith [this.2]

/-! ## Problem 10 -/

/-- The terms `nx/(1 + n⁴x²)`. -/
noncomputable def p10f (n : ℕ) (x : ℝ) : ℝ := n * x / (1 + n ^ 4 * x ^ 2)

/-- The sum `f(x) = ∑ nx/(1 + n⁴x²)`. -/
noncomputable def p10F (x : ℝ) : ℝ := ssum (fun n => p10f n x)

theorem sqrt_n4 (n : ℕ) : Real.sqrt ((n : ℝ) ^ 4) = (n : ℝ) ^ 2 := by
  rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **Problem 10 (a), hint.** On `[0, ∞)` the maximum of `nx/(1 + n⁴x²)` is `1/(2n)`, at
`x = 1/n²`. -/
theorem problem10_a_max (n : ℕ) (hn : 1 ≤ n) :
    (∀ x, 0 ≤ x → p10f n x ≤ 1 / (2 * n)) ∧ p10f n (1 / (n : ℝ) ^ 2) = 1 / (2 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro x hx
    have := amgm_bound (c := (n : ℝ) ^ 4) (by positivity) x
    rw [sqrt_n4, abs_of_nonneg hx] at this
    unfold p10f
    rw [mul_div_assoc]
    calc (n : ℝ) * (x / (1 + n ^ 4 * x ^ 2)) ≤ n * (1 / (2 * n ^ 2)) :=
          mul_le_mul_of_nonneg_left this hn0.le
      _ = 1 / (2 * n) := by field_simp
  · unfold p10f; field_simp; ring

/-- **Problem 10 (a).** `∑ nx/(1 + n⁴x²)` converges uniformly on `[a, ∞)`, `a > 0`
(`nx/(1 + n⁴x²) ≤ 1/(n³x) ≤ 1/(n³a)`). -/
theorem problem10_a {a : ℝ} (ha : 0 < a) :
    UnifSumsTo p10f p10F (Ici a) ∧ ∀ x ∈ Ici a, AbsSummable (fun n => p10f n x) := by
  have hs : IsSummable (fun n : ℕ => 1 / a * (1 / (n : ℝ) ^ (3 : ℝ))) :=
    ((p_series 3).mpr (by norm_num)).const_mul _
  have h := theorem4 (A := Ici a) (f := p10f) (M := fun n : ℕ => 1 / a * (1 / (n : ℝ) ^ (3 : ℝ)))
    (fun n hn x hx => ?_) hs
  · exact ⟨h.2, h.1⟩
  · have hx0 : 0 < x := lt_of_lt_of_le ha hx
    have hxa : a ≤ x := hx
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold p10f
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    have : (n : ℝ) * x * (n ^ 3 * a) ≤ 1 / a * (1 / n ^ 3) * (1 + n ^ 4 * x ^ 2) * (n ^ 3 * a) := by
      rw [show 1 / a * (1 / (n : ℝ) ^ 3) * (1 + n ^ 4 * x ^ 2) * (n ^ 3 * a) = 1 + n ^ 4 * x ^ 2 by
        field_simp]
      nlinarith [mul_le_mul_of_nonneg_left hxa (show (0:ℝ) ≤ n ^ 4 * x by positivity)]
    exact le_of_mul_le_mul_right this (by positivity)

theorem p10_summable {x : ℝ} (hx : 0 < x) : IsSummable (fun n => p10f n x) :=
  Chapter23.theorem5 ((problem10_a hx).2 x (le_refl x))

/-- **Problem 10 (b), first inequality.** `f(1/N) ≥ (N/2) ∑_{n ≥ √N} 1/n³` (every finite part of
the sum on the right). -/
theorem problem10_b_ineq (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    (N : ℝ) / 2 * ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => Real.sqrt N ≤ n), 1 / (n : ℝ) ^ 3 ≤
      p10F (1 / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : ∀ n ≥ 1, 0 ≤ p10f n (1 / N) := fun n _ => by unfold p10f; positivity
  have hps := psum_le_ssum hnn (sumsTo_ssum (p10_summable (by positivity))) M
  refine le_trans ?_ hps
  unfold psum
  rw [Finset.mul_sum]
  calc ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => Real.sqrt N ≤ n), (N : ℝ) / 2 * (1 / (n : ℝ) ^ 3)
      ≤ ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => Real.sqrt N ≤ n), p10f n (1 / N) := by
        refine Finset.sum_le_sum fun n hn => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
        have h4 : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
          have h1 : Real.sqrt N ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn.2 4
          rwa [show Real.sqrt (N : ℝ) ^ 4 = (Real.sqrt N ^ 2) ^ 2 by ring, Real.sq_sqrt hN0.le] at h1
        unfold p10f
        rw [show (n : ℝ) * (1 / N) / (1 + n ^ 4 * (1 / N) ^ 2) = n * N / (N ^ 2 + n ^ 4) by
          field_simp]
        rw [show (N : ℝ) / 2 * (1 / (n : ℝ) ^ 3) = N / (2 * n ^ 3) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (n : ℝ) * N := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ n * N by positivity)]
    _ ≤ ∑ n ∈ Finset.Icc 1 M, p10f n (1 / N) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun n hn _ => hnn n (Finset.mem_Icc.mp hn).1

/-- The integral estimate `∑_{n=K}^{M} 1/n³ ≥ ∫_K^{M+1} dx/x³ = (1/K² - 1/(M+1)²)/2` (in its
telescoped form `1/n³ ≥ (1/n² - 1/(n+1)²)/2`). -/
theorem p10_tail (K : ℕ) (hK : 1 ≤ K) (M : ℕ) (hM : K ≤ M) :
    (1 / (K : ℝ) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2 ≤ ∑ n ∈ Finset.Icc K M, 1 / (n : ℝ) ^ 3 := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    rw [Finset.Icc_self, Finset.sum_singleton]
    rw [div_le_iff₀ (by norm_num), div_sub_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg (K : ℝ)]
  | succ M hKM ih =>
    have hM0 : (0 : ℝ) < M + 1 := by positivity
    rw [Finset.sum_Icc_succ_top (by omega)]
    have step : (1 / ((M : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + 1 + 1) ^ 2) / 2 ≤ 1 / ((M + 1 : ℕ) : ℝ) ^ 3 := by
      push_cast
      rw [div_le_iff₀ (by norm_num), div_sub_div _ _ (by positivity) (by positivity),
        div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg ((M : ℝ) + 1)]
    push_cast at ih step ⊢
    linarith

/-- **Problem 10 (b).** `f(1/K²) ≥ 1/4` for every `K ≥ 1` (using the estimate above with
`N = K²`), so the series does not converge uniformly on `ℝ` (the terms are continuous and
`f(0) = 0`).  Spivak's bound `f(1/N) ≥ 1/4` holds for every `N ≥ 1`, as printed; that is
`Chapter24Audit.problem10_b'` (the terms with `n < √N` must be counted as well). -/
theorem problem10_b :
    (∀ K : ℕ, 1 ≤ K → 1 / 4 ≤ p10F (1 / (K : ℝ) ^ 2)) ∧ ¬ UnifSumsTo p10f p10F univ := by
  have hK4 : ∀ K : ℕ, 1 ≤ K → 1 / 4 ≤ p10F (1 / (K : ℝ) ^ 2) := by
    intro K hK
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    by_contra hlt
    push_neg at hlt
    set F := p10F (1 / (K : ℝ) ^ 2)
    -- choose `M` with `K²/(4(M+1)²) < 1/4 - F`
    obtain ⟨M, hM⟩ := exists_nat_gt ((K : ℝ) ^ 2 / (1 / 4 - F) + K)
    have hMK : K ≤ M := by
      have : (K : ℝ) < M := lt_of_le_of_lt (le_add_of_nonneg_left (by
        have : 0 < 1 / 4 - F := by linarith
        positivity)) hM
      exact_mod_cast this.le
    have h1 := problem10_b_ineq (K ^ 2) (by nlinarith) M
    have h2 := p10_tail K hK M hMK
    have hsub : ((Finset.Icc 1 M).filter (fun n : ℕ => Real.sqrt ((K ^ 2 : ℕ) : ℝ) ≤ n)) = Finset.Icc K M := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      push_cast
      rw [Real.sqrt_sq hK0.le]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨by exact_mod_cast h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨by omega, h'⟩, by exact_mod_cast h⟩
    rw [hsub] at h1
    push_cast at h1
    have hM1 : (K : ℝ) ^ 2 / (1 / 4 - F) < (M : ℝ) + 1 := by linarith
    have hpos : 0 < 1 / 4 - F := by linarith
    have hkey : (K : ℝ) ^ 2 / (4 * ((M : ℝ) + 1) ^ 2) < 1 / 4 - F := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hM1
      have : (1:ℝ) ≤ (M : ℝ) + 1 := by linarith [(show (0:ℝ) ≤ M by positivity)]
      nlinarith
    have : (K : ℝ) ^ 2 / 2 * ((1 / (K : ℝ) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2) =
        1 / 4 - (K : ℝ) ^ 2 / (4 * ((M : ℝ) + 1) ^ 2) := by field_simp; ring
    have h3 : (K : ℝ) ^ 2 / 2 * ((1 / (K : ℝ) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2) ≤
        (K : ℝ) ^ 2 / 2 * ∑ n ∈ Finset.Icc K M, 1 / (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  refine ⟨hK4, fun hu => ?_⟩
  have hc := corollary_1 (fun n => contOn_of_continuous (by
    unfold p10f; exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)) _) hu
  have hF0 : p10F 0 = 0 := by simp [p10F, p10f, ssum_eq (sumsTo_of_eventually_zero (b := fun _ => (0:ℝ)) (K := 0) (fun _ _ => rfl))]
  obtain ⟨δ, hδ, hd⟩ := hc 0 trivial (1 / 8) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hK1 : 1 ≤ K := by
    have : (0:ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hsmall : 1 / (K : ℝ) ^ 2 < δ := by
    have h1 : 1 / (K : ℝ) < δ := by rw [div_lt_iff₀ hK0]; rw [div_lt_iff₀ hδ] at hK; linarith
    have h2 : 1 / (K : ℝ) ^ 2 ≤ 1 / K := by
      rw [div_le_div_iff₀ (by positivity) hK0]; have : (1:ℝ) ≤ K := by exact_mod_cast hK1
      nlinarith
    linarith
  have := hd (1 / (K : ℝ) ^ 2) trivial (by rw [sub_zero, abs_of_pos (by positivity)]; exact hsmall)
  rw [hF0, sub_zero, abs_lt] at this
  linarith [hK4 K hK1, this.2]

/-- **Problem 10 (c).** `∑ nx/(1 + n⁵x²)` converges uniformly on `ℝ`
(`|nx/(1 + n⁵x²)| ≤ n/(2√(n⁵)) = 1/(2n^{3/2})`). -/
theorem problem10_c :
    UnifSumsTo (fun n x => n * x / (1 + n ^ 5 * x ^ 2))
      (fun x => ssum (fun n => n * x / (1 + n ^ 5 * x ^ 2))) univ := by
  refine (theorem4 (M := fun n : ℕ => 1 / (2 * (n * Real.sqrt n))) (fun n hn x _ => ?_)
    summable_three_halves).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := amgm_bound (c := (n : ℝ) ^ 5) (by positivity) x
  have hs : Real.sqrt ((n : ℝ) ^ 5) = n ^ 2 * Real.sqrt n := by
    rw [show (n : ℝ) ^ 5 = ((n : ℝ) ^ 2) ^ 2 * n by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [hs] at this
  rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (show (0:ℝ) < 1 + n ^ 5 * x ^ 2 by positivity),
    mul_div_assoc]
  calc (n : ℝ) * (|x| / (1 + n ^ 5 * x ^ 2)) ≤ n * (1 / (2 * (n ^ 2 * Real.sqrt n))) :=
        mul_le_mul_of_nonneg_left this hn0.le
    _ = 1 / (2 * (n * Real.sqrt n)) := by
        have := Real.sqrt_pos.mpr hn0
        field_simp

/-! ## Problem 11 -/

/-- A uniform Cauchy condition gives uniform convergence of a series. -/
theorem unifSumsTo_of_cauchy {f : ℕ → ℝ → ℝ} {A : Set ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n m, N < n → n < m → |∑ i ∈ Finset.Ioc n m, f i x| < ε) :
    (∀ x ∈ A, IsSummable (fun n => f n x)) ∧ UnifSumsTo f (fun x => ssum (fun n => f n x)) A := by
  have hs : ∀ x ∈ A, IsSummable (fun n => f n x) := fun x hx =>
    (cauchy_criterion _).mpr fun ε hε => by
      obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun m n hn hnm => hN x hx n m hn hnm⟩
  refine ⟨hs, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, fun x hx n hn => ?_⟩
  have hS := seqLim_iff_tendsto.mp (sumsTo_ssum (hs x hx))
  have := le_of_tendsto ((hS.sub_const (psum (fun i => f i x) n)).abs)
    (eventually_atTop.mpr ⟨n + 1, fun m hm => by
      rw [psum_sub (by omega)]; exact (hN x hx n m hn (by omega)).le⟩)
  show |ssum (fun n => f n x) - psum (fun i => f i x) n| < ε
  linarith

/-- Uniform convergence of a series implies the uniform Cauchy condition. -/
theorem cauchy_of_unifSumsTo {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {A : Set ℝ} (h : UnifSumsTo f F A) :
    ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n m, N < n → n ≤ m → |∑ i ∈ Finset.Ioc n m, f i x| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, fun x hx n m hn hnm => ?_⟩
  rw [← psum_sub hnm]
  have h1 := hN x hx n hn
  have h2 := hN x hx m (by omega)
  simp only at h1 h2
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `2 sin(x/2) (sin x + ⋯ + sin nx) = cos(x/2) - cos((n + 1/2)x)` (cf. Problem 15-33). -/
theorem sin_sum_identity (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * psum (fun k => Real.sin (k * x)) n =
      Real.cos (x / 2) - Real.cos ((n + 1 / 2) * x) := by
  induction n with
  | zero => simp [psum]; ring_nf
  | succ n ih =>
    rw [psum_succ, mul_add, ih]
    have h := Real.cos_sub_cos (((n : ℝ) + 1 / 2) * x) (((n : ℝ) + 1 + 1 / 2) * x)
    rw [show (((n : ℝ) + 1 / 2) * x + ((n : ℝ) + 1 + 1 / 2) * x) / 2 = ((n : ℝ) + 1) * x by ring,
      show (((n : ℝ) + 1 / 2) * x - ((n : ℝ) + 1 + 1 / 2) * x) / 2 = -(x / 2) by ring,
      Real.sin_neg] at h
    push_cast
    linarith

/-- The partial sums `sin x + ⋯ + sin nx` are bounded by `1/|sin(x/2)|`. -/
theorem sin_sum_bound {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) (n : ℕ) :
    |psum (fun k => Real.sin (k * x)) n| ≤ 1 / |Real.sin (x / 2)| := by
  have h := sin_sum_identity x n
  have hb : |2 * Real.sin (x / 2) * psum (fun k => Real.sin (k * x)) n| ≤ 2 := by
    rw [h]
    calc |Real.cos (x / 2) - Real.cos ((n + 1 / 2) * x)| ≤ |Real.cos (x / 2)| + |Real.cos ((n + 1 / 2) * x)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  rw [abs_mul, abs_mul, abs_two] at hb
  have hpos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hx
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **Problem 11 (a).** `∑ sin(nx)/n` satisfies a uniform Cauchy condition on `[ε, 2π - ε]`
(`0 < ε < π`), by the partial-sum bound and Abel's summation (the method of Dirichlet's test,
Problem 23-19), hence converges uniformly there. -/
theorem problem11_a {ε : ℝ} (hε : 0 < ε) (hεπ : ε < Real.pi) :
    (∀ δ > 0, ∃ N : ℕ, ∀ x ∈ Icc ε (2 * Real.pi - ε), ∀ n m, N < n → n < m →
      |∑ i ∈ Finset.Ioc n m, Real.sin (i * x) / i| < δ) ∧
    UnifSumsTo (fun n x => Real.sin (n * x) / n) (fun x => ssum (fun n => Real.sin (n * x) / n))
      (Icc ε (2 * Real.pi - ε)) := by
  have hs0 : 0 < Real.sin (ε / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin : ∀ x ∈ Icc ε (2 * Real.pi - ε), Real.sin (ε / 2) ≤ Real.sin (x / 2) := by
    intro x hx
    rcases le_or_gt (x / 2) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith [hx.1])
    · rw [← Real.sin_pi_sub (x / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith [hx.2])
  set B := 1 / Real.sin (ε / 2)
  have hB : ∀ x ∈ Icc ε (2 * Real.pi - ε), ∀ k, |psum (fun k => Real.sin (k * x)) k| ≤ B := by
    intro x hx k
    have h1 := hsin x hx
    have hpos : 0 < Real.sin (x / 2) := lt_of_lt_of_le hs0 h1
    have := sin_sum_bound hpos.ne' k
    rw [abs_of_pos hpos] at this
    exact this.trans (one_div_le_one_div_of_le hs0 h1)
  have hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ x ∈ Icc ε (2 * Real.pi - ε), ∀ n m, N < n → n < m →
      |∑ i ∈ Finset.Ioc n m, Real.sin (i * x) / i| < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / δ)
    refine ⟨N, fun x hx n m hn hnm => ?_⟩
    have hab := p18_abel (fun i => Real.sin (i * x)) (fun i => 1 / (i : ℝ)) n m (2 * B) hnm
      (fun i hi => by
        have : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
        exact one_div_le_one_div_of_le this (by push_cast; linarith))
      (fun i hi => by positivity)
      (fun k hk hkm => by
        rw [← psum_sub hk.le]
        have := hB x hx k; have := hB x hx n
        calc |psum (fun k => Real.sin (k * x)) k - psum (fun k => Real.sin (k * x)) n|
            ≤ |psum (fun k => Real.sin (k * x)) k| + |psum (fun k => Real.sin (k * x)) n| := abs_sub _ _
          _ ≤ 2 * B := by linarith)
    have e : (∑ i ∈ Finset.Ioc n m, Real.sin (i * x) / i) =
        ∑ i ∈ Finset.Ioc n m, Real.sin (i * x) * (1 / (i : ℝ)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine lt_of_le_of_lt hab ?_
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hNn : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show N < n + 1 by omega)
    rw [div_lt_iff₀ hδ] at hN
    have : 2 * B < δ * ((n + 1 : ℕ) : ℝ) := by nlinarith [mul_lt_mul_of_pos_right hNn hδ]
    rw [mul_one_div, div_lt_iff₀ hn1]; linarith
  exact ⟨hcauchy, (unifSumsTo_of_cauchy (by simpa only [Nat.cast_id] using hcauchy)).2⟩

/-- `∑_{k=0}^{N} sin(kπ/N) = cot(π/(2N)) ≥ N/π` for `N ≥ 2`. -/
theorem sin_sum_lower (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) / Real.pi ≤ psum (fun k => Real.sin (k * (Real.pi / N))) N := by
  have hN0 : (0 : ℝ) < N := by positivity
  set y := Real.pi / (2 * N)
  have hy0 : 0 < y := by positivity
  have hy : y ≤ Real.pi / 4 := by
    simp only [y]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have h := sin_sum_identity (Real.pi / N) N
  have e1 : Real.pi / N / 2 = y := by simp only [y]; field_simp
  have e2 : ((N : ℝ) + 1 / 2) * (Real.pi / N) = y + Real.pi := by simp only [y]; field_simp; ring
  rw [e1, e2, Real.cos_add_pi] at h
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hcos : 1 / 2 ≤ Real.cos y := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsle : Real.sin y ≤ y := Real.sin_le hy0.le
  have hS : psum (fun k => Real.sin (k * (Real.pi / N))) N = Real.cos y / Real.sin y := by
    rw [eq_div_iff hsy.ne']; linear_combination h / 2
  rw [hS, le_div_iff₀ hsy]
  have : (N : ℝ) / Real.pi * y = 1 / 2 := by simp only [y]; field_simp
  nlinarith

/-- **Problem 11 (b).** For `x = π/N` (`N ≥ 2`): `|∑_{k=N}^{2N} sin kx| = |∑_{k=0}^{N} sin kx| ≥ N/π`,
hence `|∑_{k=N}^{2N} sin(kx)/k| ≥ 1/(2π)`, and the series does not converge uniformly on
`[0, 2π]`. -/
theorem problem11_b :
    (∀ N : ℕ, 2 ≤ N →
      |∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N))| =
        |∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N))| ∧
      (N : ℝ) / Real.pi ≤ |∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N))| ∧
      1 / (2 * Real.pi) ≤ |∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N)) / k|) ∧
    ¬ UnifSumsTo (fun n x => Real.sin (n * x) / n) (fun x => ssum (fun n => Real.sin (n * x) / n))
      (Icc 0 (2 * Real.pi)) := by
  have hshift : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N)) =
      -∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N)) := by
    intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [show Finset.Icc N (2 * N) = Finset.Ico N (2 * N + 1) by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range, show 2 * N + 1 - N = N + 1 by omega, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [show ((N : ℝ) + j) * (Real.pi / N) = j * (Real.pi / N) + Real.pi by field_simp; ring,
      Real.sin_add_pi]
  have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N)) =
      psum (fun k => Real.sin (k * (Real.pi / N))) N := by
    intro N
    rw [Finset.sum_range_succ', psum_eq_range]; simp
  have hmain : ∀ N : ℕ, 2 ≤ N →
      |∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N))| =
        |∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N))| ∧
      (N : ℝ) / Real.pi ≤ |∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N))| ∧
      1 / (2 * Real.pi) ≤ |∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N)) / k| := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hlow := sin_sum_lower N hN
    rw [← hrange] at hlow
    have hpos : 0 ≤ ∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N)) :=
      le_trans (by positivity) hlow
    refine ⟨by rw [hshift N (by omega), abs_neg], by rw [abs_of_nonneg hpos]; exact hlow, ?_⟩
    have hnp : ∀ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N)) ≤ 0 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have h1 : (N : ℝ) ≤ k := by exact_mod_cast hk.1
      have h2 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk.2
      rw [show (k : ℝ) * (Real.pi / N) = (k * (Real.pi / N) - Real.pi) + Real.pi by ring,
        Real.sin_add_pi, neg_nonpos]
      have eN : (N : ℝ) * (Real.pi / N) = Real.pi := by field_simp
      have hq : (0 : ℝ) ≤ Real.pi / N := by positivity
      have i1 := mul_le_mul_of_nonneg_right h1 hq
      have i2 := mul_le_mul_of_nonneg_right h2 hq
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · linarith
      · nlinarith
    have hle : ∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N)) / k ≤
        ∑ k ∈ Finset.Icc N (2 * N), Real.sin (k * (Real.pi / N)) / (2 * N) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hk2 : (k : ℝ) ≤ 2 * N := by exact_mod_cast hk'.2
      rw [div_le_div_iff₀ hk0 (by positivity)]
      nlinarith [hnp k hk]
    rw [← Finset.sum_div, hshift N (by omega)] at hle
    have : (-∑ k ∈ Finset.range (N + 1), Real.sin (k * (Real.pi / N))) / (2 * N) ≤ -(1 / (2 * Real.pi)) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      calc 1 / (2 * Real.pi) * (2 * N) = N / Real.pi := by field_simp
        _ ≤ _ := hlow
    rw [abs_of_neg (by linarith [show 0 < 1 / (2 * Real.pi) by positivity])]
    linarith
  refine ⟨hmain, fun hu => ?_⟩
  obtain ⟨N0, hN0⟩ := cauchy_of_unifSumsTo hu (1 / (2 * Real.pi)) (by positivity)
  set N := N0 + 2
  have hx : Real.pi / N ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, by
    rw [div_le_iff₀ (by positivity)]
    have : (2:ℝ) ≤ N := by simp [N]
    nlinarith [Real.pi_pos]⟩
  have h1 := hN0 (Real.pi / N) hx (N - 1) (2 * N) (by omega) (by omega)
  rw [show Finset.Ioc (N - 1) (2 * N) = Finset.Icc N (2 * N) by ext; simp; omega] at h1
  have h2 := (hmain N (by omega)).2.2
  linarith

/-! ## Problem 12: uniqueness of power series -/

/-- Linear combinations of power series converging on `(-R, R)`. -/
theorem ps_lin {a b : ℕ → ℝ} {R : ℝ} (ha : ConvOn a R) (hb : ConvOn b R) (u v : ℝ) :
    ConvOn (fun n => u * a n + v * b n) R ∧
      ∀ x, |x| < R → psSum (fun n => u * a n + v * b n) x = u * psSum a x + v * psSum b x := by
  have h : ∀ x, |x| < R → HasSum (fun n => (u * a n + v * b n) * x ^ n) (u * psSum a x + v * psSum b x) :=
    fun x hx => t8_hasSum_congr (((ps_hasSum_conv ha hx).mul_left u).add ((ps_hasSum_conv hb hx).mul_left v))
      fun n => by ring
  exact convOn_of_hasSum h

theorem psSum_zero_coeff (x : ℝ) : psSum (fun _ => 0) x = 0 := by
  have := sumsTo_of_eventually_zero (b := fun n => pst (fun _ => (0:ℝ)) n x) (K := 0)
    (fun n _ => by simp [pst])
  rw [show psum (fun n => pst (fun _ => (0:ℝ)) n x) 0 = 0 by simp [psum]] at this
  exact ssum_eq this

/-- **Problem 12 (a).** If `∑ aₙxⁿ = 0` for all `x` in `(-R, R)`, then every `aₙ = 0`
(`aₙ = f⁽ⁿ⁾(0)/n!`). -/
theorem problem12_a {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (h : ConvOn a R)
    (h0 : ∀ x, |x| < R → psSum a x = 0) : ∀ n, a n = 0 := by
  have hT := isTaylorAt0_of_ps hR h h0
  intro n
  have := hT (fun _ _ => 0) R hR (fun _ _ => rfl)
    (fun k x _ => Bridge.of_hasDerivAt (hasDerivAt_const x (0:ℝ))) n
  rw [← this]; simp

/-- A power series is continuous at `0`: `f(xₙ) → a₀` whenever `xₙ → 0`. -/
theorem ps_seq_zero {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (h : ConvOn a R) {x : ℕ → ℝ}
    (hx : SeqLim x 0) : SeqLim (fun n => psSum a (x n)) (a 0) := by
  have hd := (theorem6_R h).2 0 (by simpa using hR)
  have hc := (Bridge.to_hasDerivAt hd).continuousAt
  rw [seqLim_iff_tendsto] at hx ⊢
  have := hc.tendsto.comp hx
  rwa [psSum_zero] at this

/-- `f(x) = a₀ + x ∑ aₙ₊₁ xⁿ`, and the shifted series converges on the same interval. -/
theorem ps_shift {a : ℕ → ℝ} {R : ℝ} (h : ConvOn a R) :
    ConvOn (fun n => a (n + 1)) R ∧
      ∀ y, |y| < R → y ≠ 0 → psSum (fun n => a (n + 1)) y = (psSum a y - a 0) / y := by
  have hh : ∀ y, |y| < R → y ≠ 0 → HasSum (fun n => a (n + 1) * y ^ n) ((psSum a y - a 0) / y) := by
    intro y hy hy0
    have h1 := (hasSum_nat_add_iff' 1).mpr (ps_hasSum_conv h hy)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h1
    refine t8_hasSum_congr (h1.div_const y) fun n => ?_
    rw [pow_succ]; field_simp
  refine ⟨fun y hy => ?_, fun y hy hy0 => ssum_eq (pst_of_hasSum (hh y hy hy0))⟩
  by_cases hy0 : y = 0
  · subst hy0; exact (sumsTo_pst_zero _).isSummable
  · exact (pst_of_hasSum (hh y hy hy0)).isSummable

/-- **Problem 12 (b).** If `f(xₙ) = 0` for a sequence `xₙ → 0` with `xₙ ≠ 0`, then every
`aₙ = 0` (first `f(0) = a₀ = 0`, then apply the same argument to `(f(x) - a₀)/x`, etc.). -/
theorem problem12_b {R : ℝ} (hR : 0 < R) {x : ℕ → ℝ} (hx0 : ∀ n, x n ≠ 0) (hx : SeqLim x 0) :
    ∀ k (a : ℕ → ℝ), ConvOn a R → (∀ n, |x n| < R → psSum a (x n) = 0) → a k = 0 := by
  have hev : ∃ N, ∀ n, N < n → |x n| < R := by
    obtain ⟨N, hN⟩ := hx R hR; exact ⟨N, fun n hn => by simpa using hN n hn⟩
  obtain ⟨N, hN⟩ := hev
  have base : ∀ a : ℕ → ℝ, ConvOn a R → (∀ n, |x n| < R → psSum a (x n) = 0) → a 0 = 0 := by
    intro a ha hz
    have h1 := ps_seq_zero hR ha hx
    have h2 : SeqLim (fun n => psSum a (x n)) 0 :=
      seqLim_congr N (fun n hn => (hz n (hN n hn)).symm) (seqLim_const 0)
    exact seqLim_unique h1 h2
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    intro a ha hz
    have ha0 := base a ha hz
    obtain ⟨hsc, hse⟩ := ps_shift ha
    exact ih (fun n => a (n + 1)) hsc fun n hn => by rw [hse _ hn (hx0 n), hz n hn, ha0]; simp

/-- `e^{-1/x²} sin (1/x)` (and `0` at `0`). -/
noncomputable def flatSin (x : ℝ) : ℝ := if x = 0 then 0 else Real.exp (-1 / x ^ 2) * Real.sin (1 / x)

/-- **Problem 12, remark.** `f(x) = e^{-1/x²} sin(1/x)` cannot be written as a power series on any
interval around `0` (it vanishes at `1/(nπ) → 0` without being identically `0`). -/
theorem problem12_flatSin :
    ¬ ∃ (a : ℕ → ℝ) (R : ℝ), 0 < R ∧ ConvOn a R ∧ ∀ x, |x| < R → psSum a x = flatSin x := by
  rintro ⟨a, R, hR, ha, hf⟩
  set z : ℕ → ℝ := fun n => 1 / ((n + 1) * Real.pi)
  have hz0 : ∀ n, z n ≠ 0 := fun n => by simp only [z]; positivity
  have hzlim : SeqLim z 0 := by
    have := seqLim_const_mul (1 / Real.pi) ((seqLim_shift 1).mpr lim_inv_nat)
    simp only [mul_zero] at this
    refine seqLim_congr 0 (fun n _ => ?_) this
    simp only [z]; push_cast; field_simp
  have hall := fun k => problem12_b hR hz0 hzlim k a ha fun n hn => by
    rw [hf _ hn]; simp only [flatSin, hz0 n, if_false, z, one_div_one_div]
    rw [show ((n : ℝ) + 1) * Real.pi = ((n + 1 : ℕ) : ℤ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi,
      mul_zero]
  have hzero : ∀ x, |x| < R → flatSin x = 0 := fun x hx => by
    rw [← hf x hx, show a = fun _ => 0 from funext hall, psSum_zero_coeff]
  -- a point where `flatSin` is positive
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / R)
  set y : ℝ := 1 / (Real.pi / 2 + 2 * m * Real.pi)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hy0 : 0 < y := by positivity
  have hyR : |y| < R := by
    rw [abs_of_pos hy0, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hR] at hm
    nlinarith [Real.pi_gt_three]
  have := hzero y hyR
  simp only [flatSin, hy0.ne', if_false, y, one_div_one_div] at this
  rw [show Real.pi / 2 + 2 * m * Real.pi = Real.pi / 2 + (m : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two, mul_one] at this
  exact (Real.exp_pos _).ne' this

/-- **Problem 12, remark.** A function given by a power series on `(-R, R)` which is `0` for
`x ≤ 0` is `0` on all of `(-R, R)` (a power series cannot describe a particle at rest until time `0`
which then starts to move). -/
theorem problem12_rest {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ha : ConvOn a R)
    (h0 : ∀ x, -R < x → x ≤ 0 → psSum a x = 0) : ∀ x, |x| < R → psSum a x = 0 := by
  set z : ℕ → ℝ := fun n => -R / (n + 2)
  have hz0 : ∀ n, z n ≠ 0 := fun n => div_ne_zero (neg_ne_zero.mpr hR.ne') (by positivity)
  have hzlim : SeqLim z 0 := by
    rw [seqLim_iff_tendsto]
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hzneg : ∀ n, z n ≤ 0 := fun n => div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hall := fun k => problem12_b hR hz0 hzlim k a ha fun n hn =>
    h0 _ (by rw [abs_lt] at hn; exact hn.1) (hzneg n)
  intro x hx
  rw [show a = fun _ => 0 from funext hall, psSum_zero_coeff]

/-- **Problem 12 (c).** If `∑ aₙxⁿ` and `∑ bₙxⁿ` converge near `0` and agree on a sequence
`tₘ → 0` (`tₘ ≠ 0`), then `aₙ = bₙ` for all `n`. -/
theorem problem12_c {a b : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ha : ConvOn a R) (hb : ConvOn b R)
    {t : ℕ → ℝ} (ht0 : ∀ m, t m ≠ 0) (ht : SeqLim t 0)
    (heq : ∀ m, |t m| < R → psSum a (t m) = psSum b (t m)) : ∀ n, a n = b n := by
  obtain ⟨hc, hce⟩ := ps_lin ha hb 1 (-1)
  intro n
  have := problem12_b hR ht0 ht n _ hc fun m hm => by rw [hce _ hm, heq m hm]; ring
  linarith

/-- **Problem 12 (c), consequence.** A function has only one representation as a power series
centered at `0`. -/
theorem problem12_unique {a b : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ha : ConvOn a R) (hb : ConvOn b R)
    (heq : ∀ x, |x| < R → psSum a x = psSum b x) : a = b := by
  obtain ⟨hc, hce⟩ := ps_lin ha hb 1 (-1)
  funext n
  have := problem12_a hR hc (fun x hx => by rw [hce x hx, heq x hx]; ring) n
  linarith

/-! ## Problem 13 -/

theorem ps_neg {a : ℕ → ℝ} {R : ℝ} (ha : ConvOn a R) :
    ConvOn (fun n => (-1) ^ n * a n) R ∧ ∀ x, |x| < R → psSum (fun n => (-1) ^ n * a n) x = psSum a (-x) := by
  refine convOn_of_hasSum fun x hx => t8_hasSum_congr (ps_hasSum_conv ha (by rwa [abs_neg])) fun n => ?_
  rw [neg_pow x]; ring

/-- **Problem 13.** If `f(x) = ∑ aₙxⁿ` is even then `aₙ = 0` for odd `n`; if it is odd then
`aₙ = 0` for even `n`. -/
theorem problem13 {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ha : ConvOn a R) :
    ((∀ x, |x| < R → psSum a (-x) = psSum a x) → ∀ n, n % 2 = 1 → a n = 0) ∧
    ((∀ x, |x| < R → psSum a (-x) = -psSum a x) → ∀ n, n % 2 = 0 → a n = 0) := by
  obtain ⟨hn, hne⟩ := ps_neg ha
  constructor
  · intro heven n hodd
    obtain ⟨hc, hce⟩ := ps_lin hn ha 1 (-1)
    have := problem12_a hR hc (fun x hx => by rw [hce x hx, hne x hx, heven x hx]; ring) n
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [pow_succ, pow_mul] at this; norm_num at this; linarith
  · intro hodd n heven
    obtain ⟨hc, hce⟩ := ps_lin hn ha 1 1
    have := problem12_a hR hc (fun x hx => by rw [hce x hx, hne x hx, hodd x hx]; ring) n
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [pow_mul] at this; norm_num at this; linarith

/-! ## Problem 14 -/

/-- Coefficients of `log (1 - x) = -x - x²/2 - x³/3 - ⋯`. -/
noncomputable def logmC (n : ℕ) : ℝ := if n = 0 then 0 else -1 / n

theorem pst_logmC (n : ℕ) (x : ℝ) : pst logmC n x = pst logC n (-x) := by
  simp only [pst, logmC, logC]
  rcases Nat.eq_zero_or_pos (n - 1) with h | h
  · rw [if_pos h, if_pos h]; simp
  · rw [if_neg h.ne', if_neg h.ne', neg_pow x]
    have e : ((-1:ℝ)) ^ (n - 1 + 1) * (-1) ^ (n - 1) = -1 := by
      rw [← pow_add, show n - 1 + 1 + (n - 1) = 2 * (n - 1) + 1 by ring, pow_succ, pow_mul]; norm_num
    rw [show (-1:ℝ) ^ (n - 1 + 1) / ((n - 1 : ℕ) : ℝ) * ((-1) ^ (n - 1) * x ^ (n - 1)) =
      ((-1) ^ (n - 1 + 1) * (-1) ^ (n - 1)) * x ^ (n - 1) / ((n - 1 : ℕ) : ℝ) by ring, e]
    ring

/-- **Problem 14 (first part).** The power series of `log (1 - x)` converges exactly for
`-1 ≤ x < 1` (and sums to `log (1 - x)` there). -/
theorem problem14_log1m (x : ℝ) :
    (IsSummable (fun n => pst logmC n x) ↔ -1 ≤ x ∧ x < 1) ∧
      (-1 ≤ x → x < 1 → SumsTo (fun n => pst logmC n x) (Real.log (1 - x))) := by
  have e : (fun n => pst logmC n x) = fun n => pst logC n (-x) := funext fun n => pst_logmC n x
  rw [e, logC_isSummable_iff, log_series_conv_iff]
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩,
    fun h1 h2 => ?_⟩
  rw [sub_eq_add_neg]; exact logC_ps (by linarith) (by linarith)

/-- Coefficients of `log ((1 + x)/(1 - x)) = 2(x + x³/3 + x⁵/5 + ⋯)`. -/
noncomputable def logRatioC (n : ℕ) : ℝ := if n % 2 = 1 then 2 / n else 0

theorem logRatioC_eq (n : ℕ) : logRatioC n = logC n - logmC n := by
  simp only [logRatioC, logC, logmC]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_succ, pow_mul]; norm_num
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
    norm_num; ring

/-- **Problem 14 (second part).** The power series of `log ((1 + x)/(1 - x))` converges exactly for
`x` in `(-1, 1)` (and sums to `log ((1 + x)/(1 - x))` there). -/
theorem problem14_logRatio (x : ℝ) :
    (IsSummable (fun n => pst logRatioC n x) ↔ |x| < 1) ∧
      (|x| < 1 → SumsTo (fun n => pst logRatioC n x) (Real.log ((1 + x) / (1 - x)))) := by
  have hsplit : ∀ n, pst logRatioC n x = pst logC n x - pst logmC n x := fun n => by
    simp only [pst, logRatioC_eq]; ring
  have hsum : |x| < 1 → SumsTo (fun n => pst logRatioC n x) (Real.log ((1 + x) / (1 - x))) := by
    intro hx
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    have := sumsTo_sub (logC_ps h1 h2.le) ((problem14_log1m x).2 h1.le h2)
    rw [← Real.log_div (by linarith) (by linarith)] at this
    exact sumsTo_congr (fun n _ => (hsplit n).symm) this
  refine ⟨⟨fun hs => ?_, fun hx => (hsum hx).isSummable⟩, hsum⟩
  by_contra hx
  push_neg at hx
  rcases (show x = 1 ∨ x = -1 ∨ 1 < |x| by
      rcases hx.lt_or_eq with h | h
      · exact Or.inr (Or.inr h)
      · rcases abs_eq (zero_le_one) |>.mp h.symm with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')) with h | h | h
  · -- at `1`: `logmC = logC - logRatioC` would converge
    subst h
    have hl := (logC_ps (by norm_num) le_rfl).isSummable
    apply (problem14_log1m 1).1.not.mpr (by norm_num)
    refine (isSummable_congr fun n _ => ?_).mp (hl.sub hs)
    rw [hsplit]; ring
  · subst h
    have hm := ((problem14_log1m (-1)).1.mpr ⟨le_rfl, by norm_num⟩)
    apply log_series_endpoints.1
    refine (isSummable_congr fun n _ => ?_).mp (hs.add hm)
    rw [hsplit]; ring
  · obtain ⟨M, hM⟩ := t8_nat_le_pow h
    apply t8_not_summable_of_frequently (a := fun n => pst logRatioC n x) _ hs
    intro N
    refine ⟨2 * (N + M) + 2, by omega, ?_⟩
    simp only [pst, logRatioC, show 2 * (N + M) + 2 - 1 = 2 * (N + M) + 1 by omega,
      show (2 * (N + M) + 1) % 2 = 1 by omega, if_true, abs_mul, abs_pow]
    have hk := hM (2 * (N + M) + 1) (by omega)
    have hk0 : (0 : ℝ) < ((2 * (N + M) + 1 : ℕ) : ℝ) := by positivity
    rw [abs_div, Nat.abs_cast, abs_two, div_mul_eq_mul_div, le_div_iff₀ hk0]
    push_cast at hk ⊢
    linarith

/-! ## Problem 15: the Fibonacci numbers -/

/-- **Problem 15 (a).** `aₙ₊₁/aₙ ≤ 2` for the Fibonacci numbers `aₙ = fib n` (`a₁ = a₂ = 1`). -/
theorem problem15_a (n : ℕ) (hn : 1 ≤ n) : (Nat.fib (n + 1) : ℝ) / Nat.fib n ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : (0 : ℝ) < Nat.fib (m + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [div_le_iff₀ hpos]
  have h := Nat.fib_add_two (n := m)
  have hmono : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
  have : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by exact_mod_cast h
  have : (Nat.fib m : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast hmono
  linarith

/-- The coefficients `aₙ₊₁` of `f(x) = ∑_{n ≥ 1} aₙ x^{n-1} = 1 + x + 2x² + 3x³ + ⋯`. -/
noncomputable def fibC (n : ℕ) : ℝ := Nat.fib (n + 1)

theorem fib_le_pow (n : ℕ) : (Nat.fib (n + 1) : ℝ) ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Nat.fib_add_two]; push_cast
      have h1 := ih n (by omega); have h2 := ih (n + 1) (by omega)
      rw [pow_succ] at h2
      rw [pow_succ, pow_succ]
      have : (2:ℝ) ^ n ≤ 2 ^ n * 2 := by linarith [show (0:ℝ) < 2 ^ n by positivity]
      linarith

/-- **Problem 15 (b).** `f(x) = ∑ aₙ x^{n-1}` converges for `|x| < 1/2` (the ratios of successive
terms are at most `2|x| < 1`; we compare with the geometric series `∑ (2|x|)^{n-1}`). -/
theorem problem15_b : ConvOn fibC (1 / 2) := by
  intro x hx
  have hr : abs (2 * abs x) < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  apply Chapter23.theorem5
  refine Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun n _ => ?_) (geometric hr).isSummable
  simp only [pst, fibC, abs_mul, abs_pow, Nat.abs_cast]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (fib_le_pow _) (by positivity)

/-- **Problem 15 (c).** For `|x| < 1/2`, `f(x) = -1/(x² + x - 1)` (as `f - xf - x²f = 1`). -/
theorem problem15_c {x : ℝ} (hx : |x| < 1 / 2) : psSum fibC x = -1 / (x ^ 2 + x - 1) := by
  have hS := ps_hasSum_conv problem15_b hx
  set S := psSum fibC x
  have hT : HasSum (fun n => (Nat.fib n : ℝ) * x ^ n) (x * S) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.fib_zero, CharP.cast_eq_zero, zero_mul,
      sub_zero]
    exact t8_hasSum_congr (hS.mul_left x) fun n => by simp only [fibC]; ring
  have hU := (hasSum_nat_add_iff' 1).mpr hS
  simp only [Finset.range_one, Finset.sum_singleton, fibC, zero_add, Nat.fib_one, Nat.cast_one,
    pow_zero, mul_one] at hU
  have hV : HasSum (fun n => (Nat.fib (n + 1 + 1) : ℝ) * x ^ (n + 1)) (x * (S + x * S)) :=
    t8_hasSum_congr ((hS.add hT).mul_left x) fun n => by
      simp only [fibC]; rw [Nat.fib_add_two]; push_cast; ring
  have heq := hU.unique hV
  have hne : x ^ 2 + x - 1 ≠ 0 := by
    have h1 := abs_lt.mp hx
    nlinarith [sq_nonneg x]
  rw [eq_div_iff hne]; linarith

/-- The roots `r₁ = (-1 + √5)/2`, `r₂ = (-1 - √5)/2` of `x² + x - 1`. -/
noncomputable def fr1 : ℝ := (-1 + Real.sqrt 5) / 2
noncomputable def fr2 : ℝ := (-1 - Real.sqrt 5) / 2

/-- **Problem 15 (d).** Partial fractions: `-1/(x² + x - 1) = (1/(x - r₂) - 1/(x - r₁))/(r₁ - r₂)`,
so for `|x| < r₁` it is `∑ dₙ xⁿ` with `dₙ = (1/r₁ⁿ⁺¹ - 1/r₂ⁿ⁺¹)/(r₁ - r₂)`. -/
theorem problem15_d :
    ∀ x, |x| < fr1 → HasSum (fun n => (1 / fr1 ^ (n + 1) - 1 / fr2 ^ (n + 1)) / (fr1 - fr2) * x ^ n)
      (-1 / (x ^ 2 + x - 1)) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5p : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : 0 < fr1 := by unfold fr1; linarith
  have hr2 : fr2 < 0 := by unfold fr2; linarith
  have h12 : fr1 - fr2 = Real.sqrt 5 := by unfold fr1 fr2; ring
  intro x hx
  have hx1 : |x| < |fr1| := by rwa [abs_of_pos hr1]
  have hx2 : |x| < |fr2| := by rw [abs_of_neg hr2]; unfold fr1 at hx; unfold fr2; linarith
  have h1 := invLin_hasSum hr1.ne' hx1
  have h2 := invLin_hasSum hr2.ne hx2
  have := (h2.sub h1).div_const (fr1 - fr2)
  have hfac : x ^ 2 + x - 1 = (x - fr1) * (x - fr2) := by unfold fr1 fr2; ring_nf; rw [s5]; ring
  have hxr1 : x - fr1 ≠ 0 := by intro h; rw [abs_lt] at hx; linarith
  have hxr2 : x - fr2 ≠ 0 := by intro h; rw [abs_lt] at hx; unfold fr1 at hx; unfold fr2 at h; linarith
  have hd : fr1 - fr2 ≠ 0 := by rw [h12]; positivity
  rw [show (1 / (x - fr2) - 1 / (x - fr1)) / (fr1 - fr2) = -1 / (x ^ 2 + x - 1) by
    rw [hfac]; field_simp; ring] at this
  exact t8_hasSum_congr this fun n => by simp only [invLinC]; ring

/-- **Problem 15 (e).** By uniqueness of power series (Problem 12) the two series for `f` agree,
giving Binet's formula `aₙ = (((1 + √5)/2)ⁿ - ((1 - √5)/2)ⁿ)/√5`. -/
theorem problem15_e (n : ℕ) :
    (Nat.fib n : ℝ) = (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5p : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : 1 / 2 < fr1 := by unfold fr1; linarith
  set d : ℕ → ℝ := fun n => (1 / fr1 ^ (n + 1) - 1 / fr2 ^ (n + 1)) / (fr1 - fr2)
  have hd : ConvOn d (1 / 2) ∧ ∀ x, |x| < 1 / 2 → psSum d x = -1 / (x ^ 2 + x - 1) :=
    convOn_of_hasSum fun x hx => problem15_d x (by linarith)
  have heq := problem12_unique (by norm_num) problem15_b hd.1
    (fun x hx => by rw [problem15_c hx, hd.2 x hx])
  have hφ : 1 / fr1 = (1 + Real.sqrt 5) / 2 := by
    unfold fr1; rw [div_div_eq_mul_div, one_mul, div_eq_iff (by linarith)]; ring_nf; rw [s5]; ring
  have hψ : 1 / fr2 = (1 - Real.sqrt 5) / 2 := by
    unfold fr2; rw [div_div_eq_mul_div, one_mul, div_eq_iff (by linarith)]; ring_nf; rw [s5]; ring
  have h12 : fr1 - fr2 = Real.sqrt 5 := by unfold fr1 fr2; ring
  rcases n with _ | m
  · simp
  · have := congrFun heq m
    simp only [fibC, d, h12, ← one_div_pow, hφ, hψ] at this
    exact this

end Chapter24
end Spivak
