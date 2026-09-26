/-
# Spivak, *Calculus*, Chapter 24: Problems 16–30

Problems 16 (products of power series via Leibniz's formula), 17 (the power series of `1/f`), 18
(a series converging to `½ log (1 + x)` on `[-a, a]` but to `log 2` at `1`), 19 (Abel's theorem),
20 (Abel summability), 21 (sums by Abel's theorem; Cauchy products), 22 (bounded and unbounded
limits), 23 (derivatives are limits of continuous functions), 24 (a limit of integrable functions
which is not integrable), 25 (uniform limits of integrable functions; Theorem 3 revisited;
`∑ (-1)ⁿ/(x + n)`), 26 (`∫₀^{1-1/n} fₙ → ∫₀¹ f`), 27 (Dini's theorem), 28 (`fₙ(xₙ) → f(x)`),
29 (regulated functions and the integral of step functions), 30 (lengths do not pass to uniform
limits).
-/
import SpivakCalculus.Chapter24Problems
import SpivakCalculus.Chapter05ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter24

open Set Filter Topology Chapter05 Chapter06 Chapter09 Chapter22 Chapter23

/-! ## Problem 16 -/

open Chapter20 in
/-- Leibniz's formula for local derivative sequences. -/
theorem locLeibniz {F G : ℕ → ℝ → ℝ} {δ : ℝ} (hF : LocDerivSeq F δ) (hG : LocDerivSeq G δ) :
    LocDerivSeq (leibnizD F G) δ := by
  intro k x hx
  apply Bridge.of_hasDerivAt
  have h := HasDerivAt.fun_sum (u := Finset.range (k + 1)) (x := x)
    (A := fun j y => (k.choose j : ℝ) * (F j y * G (k - j) y))
    (A' := fun j => (k.choose j : ℝ) * (F (j + 1) x * G (k - j) x + F j x * G (k - j + 1) x))
    (fun j _ => ((Bridge.to_hasDerivAt (hF j x hx)).mul (Bridge.to_hasDerivAt (hG (k - j) x hx))).const_mul _)
  refine h.congr_deriv ?_
  have hs := Finset.sum_choose_succ_mul (fun i j => F i x * G j x) k
  simp only [leibnizD]
  rw [show k + 1 + 1 = k + 2 by ring, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k - j + 1 = k + 1 - j by omega]
  ring

open Chapter20 in
/-- **Problem 16.** If `f(x) = ∑ aₙxⁿ`, `g(x) = ∑ bₙxⁿ` and `f(x)g(x) = ∑ cₙxⁿ` near `0`, then
`cₙ = ∑_{k ≤ n} a_k b_{n-k}` (by Leibniz's formula for `(fg)⁽ⁿ⁾(0)`). -/
theorem problem16 {a b c : ℕ → ℝ} {R : ℝ} (hR : 0 < R) (ha : ConvOn a R) (hb : ConvOn b R)
    (hc : ConvOn c R) (h : ∀ x, |x| < R → psSum a x * psSum b x = psSum c x) :
    ∀ n, c n = cauchyCoeff a b n := by
  set F : ℕ → ℝ → ℝ := fun k => psSum (dco^[k] a)
  set G : ℕ → ℝ → ℝ := fun k => psSum (dco^[k] b)
  have hH := locLeibniz (ps_locDerivSeq ha) (ps_locDerivSeq hb)
  have hT := isTaylorAt0_of_ps (f := fun x => psSum a x * psSum b x) hR hc (fun x hx => (h x hx).symm)
  intro n
  have := hT (leibnizD F G) R hR (fun x _ => by simp [leibnizD, F, G]) hH n
  rw [← this, leibnizD, Finset.sum_div, cauchyCoeff]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [F, G, ps_deriv_zero]
  have hc' : (n.factorial : ℝ) = (n.choose j : ℝ) * j.factorial * (n - j).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjn).symm
  have hpos : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjn
  rw [hc']
  field_simp

/-! ## Problem 17: the power series of `1/f` -/

theorem recipC_succ (a : ℕ → ℝ) (n : ℕ) :
    recipC a (n + 1) = -(1 / a 0) * ∑ k ∈ Finset.range (n + 1), recipC a k * a (n + 1 - k) := by
  rw [recipC, Fin.sum_univ_eq_sum_range (fun k => recipC a k * a (n + 1 - k))]

/-- **Problem 17 (a).** With `a₀ = 1`, `b₀ = 1`, `bₙ = -∑_{k<n} b_k a_{n-k}`: if all
`|aₙx₀ⁿ| ≤ M` then `|bₙx₀ⁿ| ≤ M ∑_{k<n} |b_k x₀ᵏ|`. -/
theorem problem17_a {a : ℕ → ℝ} (ha0 : a 0 = 1) {x₀ M : ℝ} (hM : ∀ n, |a n * x₀ ^ n| ≤ M)
    (n : ℕ) (hn : 1 ≤ n) :
    |recipC a n * x₀ ^ n| ≤ M * ∑ k ∈ Finset.range n, |recipC a k * x₀ ^ k| := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [recipC_succ, ha0, div_one, neg_one_mul, neg_mul, abs_neg, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk : k ≤ m + 1 := by simp at hk; omega
  rw [show recipC a k * a (m + 1 - k) * x₀ ^ (m + 1) =
      (recipC a k * x₀ ^ k) * (a (m + 1 - k) * x₀ ^ (m + 1 - k)) by
    rw [show x₀ ^ (m + 1) = x₀ ^ k * x₀ ^ (m + 1 - k) by rw [← pow_add]; congr 1; omega]; ring,
    abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

theorem p17_geom {M : ℝ} (hM : 2 ≤ M) (n : ℕ) (hn : 1 ≤ n) :
    M * ∑ k ∈ Finset.range n, M ^ (2 * k) ≤ M ^ (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => simp; nlinarith
  | succ n hn ih =>
    rw [Finset.sum_range_succ, mul_add, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    have h1 : 0 ≤ M ^ (2 * n) := by positivity
    have h2 : 1 + M ≤ M ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-- **Problem 17 (b)** (corrected). If `M ≥ 2` and all `|aₙx₀ⁿ| ≤ M`, then `|bₙx₀ⁿ| ≤ M²ⁿ`.
**Correction to Spivak:** Spivak asks for `M ≥ √2`; the induction needs `M + 1 ≤ M²`
(i.e. `M ≥ (1 + √5)/2`), and for `M = √2` the claim is false (`problem17_b_counterexample`). -/
theorem problem17_b {a : ℕ → ℝ} (ha0 : a 0 = 1) {x₀ M : ℝ} (hM2 : 2 ≤ M)
    (hM : ∀ n, |a n * x₀ ^ n| ≤ M) : ∀ n, |recipC a n * x₀ ^ n| ≤ M ^ (2 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [recipC, ha0]
    · refine (problem17_a ha0 hM n hn).trans ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k hk => ih k (Finset.mem_range.mp hk)) (by linarith)).trans ?_)
      exact p17_geom hM2 n hn

/-- The counterexample for `M = √2`: `a = (1, -√2, -√2, …)`, `x₀ = 1`; then `|aₙ| ≤ √2` but
`b₃ = 4 + 3√2 > 8 = (√2)⁶`. -/
theorem problem17_b_counterexample :
    let a : ℕ → ℝ := fun n => if n = 0 then 1 else -Real.sqrt 2
    a 0 = 1 ∧ (∀ n, |a n * 1 ^ n| ≤ Real.sqrt 2) ∧ Real.sqrt 2 ^ (2 * 3) < |recipC a 3 * 1 ^ 3| := by
  intro a
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by simp [a], fun n => ?_, ?_⟩
  · simp only [a, one_pow, mul_one]
    split_ifs
    · rw [abs_one]; linarith
    · rw [abs_neg, abs_of_pos (by positivity)]
  · have h0 : recipC a 0 = 1 := by simp [recipC, a]
    have h1 : recipC a 1 = Real.sqrt 2 := by
      rw [recipC_succ]; simp [a, h0]
    have h2 : recipC a 2 = Real.sqrt 2 + 2 := by
      rw [recipC_succ]; simp [Finset.sum_range_succ, a, h0, h1]; nlinarith
    have h3 : recipC a 3 = 4 + 3 * Real.sqrt 2 := by
      rw [recipC_succ]; simp [Finset.sum_range_succ, a, h0, h1, h2]; nlinarith
    rw [h3, one_pow, mul_one, abs_of_pos (by positivity),
      show Real.sqrt 2 ^ (2 * 3) = (Real.sqrt 2 ^ 2) ^ 3 by ring, s2]
    have : (4:ℝ) / 3 < Real.sqrt 2 := by
      rw [show (4:ℝ) / 3 = Real.sqrt ((4 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-- **Problem 17 (c).** If `∑ aₙx₀ⁿ` converges (`x₀ ≠ 0`, `a₀ = 1`), then `∑ bₙxⁿ` converges for
`|x|` small enough, and there it represents `1/f`: `f(x) · ∑ bₙxⁿ = 1`. -/
theorem problem17_c {a : ℕ → ℝ} (ha0 : a 0 = 1) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hconv : IsSummable (fun n => pst a n x₀)) :
    ∃ ρ > 0, ∀ x, |x| < ρ → IsSummable (fun n => pst (recipC a) n x) ∧
      psSum a x * psSum (recipC a) x = 1 := by
  obtain ⟨M₀, hM₀⟩ := seqLim_bdd (vanishing hconv)
  set M := max M₀ 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hM : ∀ n, |a n * x₀ ^ n| ≤ M := fun n => by
    have := hM₀ (n + 1); simp only [pst, Nat.add_sub_cancel] at this
    exact this.trans (le_max_left _ _)
  have hb := problem17_b ha0 hM2 hM
  have hx0 : 0 < |x₀| := abs_pos.mpr hx₀
  refine ⟨|x₀| / M ^ 2, by positivity, fun x hx => ?_⟩
  -- convergence at any `y` with `|y| < |x₀|/M²` by comparison with a geometric series
  have hconvb : ∀ y, |y| < |x₀| / M ^ 2 → AbsSummable (fun n => pst (recipC a) n y) := by
    intro y hy
    have hq' : abs (M ^ 2 * |y| / |x₀|) < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one hx0]
      rw [lt_div_iff₀ (by positivity)] at hy; linarith
    refine Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun n _ => ?_) (geometric hq').isSummable
    simp only [pst, abs_mul, abs_pow]
    have hbn := hb (n - 1)
    rw [abs_mul, abs_pow] at hbn
    have e : (M ^ 2 * |y| / |x₀|) ^ (n - 1) = M ^ (2 * (n - 1)) * (|y| ^ (n - 1) / |x₀| ^ (n - 1)) := by
      rw [div_pow, mul_pow, pow_mul]; ring
    rw [e]
    have hx0n : 0 < |x₀| ^ (n - 1) := by positivity
    calc |recipC a (n - 1)| * |y| ^ (n - 1)
        = (|recipC a (n - 1)| * |x₀| ^ (n - 1)) * (|y| ^ (n - 1) / |x₀| ^ (n - 1)) := by field_simp
      _ ≤ M ^ (2 * (n - 1)) * (|y| ^ (n - 1) / |x₀| ^ (n - 1)) :=
        mul_le_mul_of_nonneg_right hbn (by positivity)
  refine ⟨Chapter23.theorem5 (hconvb x hx), ?_⟩
  -- the product via the Cauchy product at a point `x₁` with `|x| < |x₁|`
  set x₁ := (|x| + |x₀| / M ^ 2) / 2
  have hx1 : |x₁| = x₁ := abs_of_pos (by have := abs_nonneg x; positivity)
  have hxx1 : |x| < |x₁| := by rw [hx1]; simp only [x₁]; linarith
  have hx1ρ : |x₁| < |x₀| / M ^ 2 := by rw [hx1]; simp only [x₁]; linarith
  have hρ : |x₀| / M ^ 2 ≤ |x₀| := div_le_self hx0.le (by nlinarith)
  have haconv : IsSummable (fun n => pst a n x₁) :=
    Chapter23.theorem5 (ps_abs_of_lt hconv (by linarith))
  have hbconv : IsSummable (fun n => pst (recipC a) n x₁) := Chapter23.theorem5 (hconvb x₁ hx1ρ)
  have hmul := ps_mul haconv hbconv hxx1
  obtain ⟨hc0, hcn⟩ := recipC_spec (a := a) (by rw [ha0]; norm_num)
  have hone : SumsTo (fun n => pst (cauchyCoeff a (recipC a)) n x) 1 := by
    have := sumsTo_of_eventually_zero (b := fun n => pst (cauchyCoeff a (recipC a)) n x) (K := 1)
      fun n hn => by simp [pst, hcn (n - 1) (by omega)]
    simpa [psum, pst, hc0] using this
  exact sumsTo_unique hmul hone

/-! ## Problem 18 -/

/-- The terms `x^{2n+1}/(2n+1) - x^{n+1}/(2n+2)` (`n ≥ 0`, indexed from `1`). -/
noncomputable def p18t (n : ℕ) (x : ℝ) : ℝ := x ^ (2 * n - 1) / (2 * n - 1) - x ^ n / (2 * n)

theorem p18_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i => p18t (i + 1) x) (Real.log (1 + x) / 2) := by
  have h1 := (Real.hasSum_log_sub_log_of_abs_lt_one hx).div_const 2
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one hx).div_const 2
  have := h1.sub h2
  rw [show (Real.log (1 + x) - Real.log (1 - x)) / 2 - -Real.log (1 - x) / 2 = Real.log (1 + x) / 2 by
    ring] at this
  refine t8_hasSum_congr this fun i => ?_
  simp only [p18t, show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  push_cast
  rw [show (2:ℝ) * ((i:ℝ) + 1) - 1 = 2 * i + 1 by ring]
  field_simp

/-- **Problem 18.** `∑_{n≥0} (x^{2n+1}/(2n+1) - x^{n+1}/(2n+2))` converges uniformly to
`½ log (x + 1)` on `[-a, a]` (`0 < a < 1`), but at `x = 1` it converges to `log 2`. -/
theorem problem18 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    UnifSumsTo p18t (fun x => Real.log (x + 1) / 2) (Icc (-a) a) ∧ SumsTo (fun n => p18t n 1) (Real.log 2) := by
  constructor
  · have h := theorem4 (A := Icc (-a) a) (f := p18t) (M := fun n => 2 * a ^ (n - 1)) (fun n hn x hx => ?_)
      ((geometric (r := a) (by rw [abs_of_pos ha]; exact ha1)).isSummable.const_mul 2)
    · refine unifLimOn_congr h.2 fun x hx => ?_
      have hx' : |x| < 1 := lt_of_le_of_lt (abs_le.mpr hx) ha1
      rw [add_comm]; exact ssum_eq (sumsTo_of_hasSum (p18_hasSum hx'))
    · have hxa : |x| ≤ a := abs_le.mpr hx
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [p18t, Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      push_cast
      have e1 : |x ^ (2 * k + 1) / (2 * ((k : ℝ) + 1) - 1)| ≤ a ^ k := by
        have hk0 : (0:ℝ) < 2 * ((k:ℝ) + 1) - 1 := by linarith [(show (0:ℝ) ≤ k by positivity)]
        rw [abs_div, abs_pow, abs_of_pos hk0, div_le_iff₀ hk0]
        have h1 : |x| ^ (2 * k + 1) ≤ a ^ (2 * k + 1) := pow_le_pow_left₀ (abs_nonneg x) hxa _
        have h2 : a ^ (2 * k + 1) ≤ a ^ k := pow_le_pow_of_le_one ha.le ha1.le (by omega)
        have h3 : a ^ k ≤ a ^ k * (2 * ((k : ℝ) + 1) - 1) := by
          have : (1:ℝ) ≤ 2 * ((k : ℝ) + 1) - 1 := by linarith [(show (0:ℝ) ≤ k by positivity)]
          nlinarith [pow_pos ha k]
        linarith
      have e2 : |x ^ (k + 1) / (2 * ((k : ℝ) + 1))| ≤ a ^ k := by
        have hk0 : (0:ℝ) < 2 * ((k:ℝ) + 1) := by positivity
        rw [abs_div, abs_pow, abs_of_pos hk0, div_le_iff₀ hk0]
        have h1 : |x| ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg x) hxa _
        have h2 : a ^ (k + 1) ≤ a ^ k := pow_le_pow_of_le_one ha.le ha1.le (by omega)
        have h3 : a ^ k ≤ a ^ k * (2 * ((k : ℝ) + 1)) := by
          have : (1:ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [(show (0:ℝ) ≤ k by positivity)]
          nlinarith [pow_pos ha k]
        linarith
      calc |x ^ (2 * k + 1) / (2 * ((k : ℝ) + 1) - 1) - x ^ (k + 1) / (2 * ((k : ℝ) + 1))|
          ≤ |x ^ (2 * k + 1) / (2 * ((k : ℝ) + 1) - 1)| + |x ^ (k + 1) / (2 * ((k : ℝ) + 1))| := abs_sub _ _
        _ ≤ 2 * a ^ k := by linarith
  · have hL := series_log_two
    have heq : ∀ n, psum (fun n => p18t n 1) n = psum (fun n => (-1) ^ (n + 1) / (n : ℝ)) (2 * n) := by
      intro n
      induction n with
      | zero => simp [psum]
      | succ n ih =>
        rw [psum_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, psum_succ, psum_succ]
        simp only [p18t, one_pow, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
        push_cast
        simp only [pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
    intro ε hε
    obtain ⟨N, hN⟩ := hL ε hε
    exact ⟨N, fun n hn => by rw [heq]; exact hN _ (by omega)⟩

/-! ## Problem 19: Abel's theorem -/

/-- **Problem 19 (Abel's theorem).** If `∑ aₙ` converges, then `∑ aₙxⁿ` converges uniformly on
`[0, 1]` (by Abel's lemma); hence `f` is continuous on `[0, 1]` and
`∑ aₙ = lim_{x→1⁻} ∑ aₙxⁿ`. -/
theorem problem19 {a : ℕ → ℝ} (hs : IsSummable (fun n => pst a n 1)) :
    (∀ x ∈ Icc (0:ℝ) 1, IsSummable (fun n => pst a n x)) ∧
    UnifSumsTo (pst a) (psSum a) (Icc 0 1) ∧ ContOn (psSum a) (Icc 0 1) ∧
    ApproachesBelow (psSum a) 1 (ssum (fun n => pst a n 1)) := by
  have hcau := (cauchy_criterion _).mp hs
  have huc : ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ Icc (0:ℝ) 1, ∀ n m, N < n → n < m →
      |∑ i ∈ Finset.Ioc n m, pst a i x| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hcau (ε / 2) (by positivity)
    refine ⟨N, fun x hx n m hn hnm => ?_⟩
    have hab := p18_abel (fun i => a (i - 1)) (fun i => x ^ (i - 1)) n m (ε / 2) hnm
      (fun i hi => by
        rw [show i + 1 - 1 = (i - 1) + 1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hx.1 _) hx.2)
      (fun i hi => pow_nonneg hx.1 _)
      (fun k hk hkm => (hN k n hn hk).le |>.trans_eq' (by simp [pst]))
    have e : ∑ i ∈ Finset.Ioc n m, pst a i x = ∑ i ∈ Finset.Ioc n m, a (i - 1) * x ^ (i - 1) := rfl
    rw [e]
    refine lt_of_le_of_lt hab ?_
    have : x ^ (n + 1 - 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    nlinarith
  obtain ⟨hsum, hu⟩ := unifSumsTo_of_cauchy huc
  have hc : ContOn (psSum a) (Icc 0 1) :=
    corollary_1 (fun n => contOn_of_continuous (by unfold pst; fun_prop) _) hu
  refine ⟨hsum, hu, hc, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := hc 1 ⟨zero_le_one, le_rfl⟩ ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x h1 h2 => ?_⟩
  have := hd x ⟨by linarith [min_le_right δ 1], by linarith⟩
    (by rw [abs_sub_comm, abs_of_pos h1]; exact lt_of_lt_of_le h2 (min_le_left _ _))
  exact this

/-! ## Problem 20: Abel summability -/

/-- `{aₙ}` is *Abel summable* with Abel sum `L`: `∑ aₙxⁿ` converges for `0 ≤ x < 1` and
`lim_{x→1⁻} ∑ aₙxⁿ = L`. -/
def AbelSumTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  (∀ x, 0 ≤ x → x < 1 → IsSummable (fun n => pst a n x)) ∧ ApproachesBelow (psSum a) 1 L

/-- A summable sequence is Abel summable, with the same sum (Problem 19). -/
theorem abelSumTo_of_summable {a : ℕ → ℝ} (hs : IsSummable (fun n => pst a n 1)) :
    AbelSumTo a (ssum (fun n => pst a n 1)) :=
  ⟨fun x h0 h1 => (problem19 hs).1 x ⟨h0, h1.le⟩, (problem19 hs).2.2.2⟩

/-- **Problem 20.** `aₙ = (-1)ⁿ` is Abel summable (to `1/2`, since `∑ (-1)ⁿxⁿ = 1/(1 + x)`), but
not summable. -/
theorem problem20 :
    AbelSumTo (fun n => (-1) ^ n) (1 / 2) ∧ ¬ IsSummable (fun n => pst (fun n => (-1 : ℝ) ^ n) n 1) := by
  constructor
  · refine ⟨fun x h0 h1 => (geom_alt_ps (by rw [abs_of_nonneg h0]; exact h1)).isSummable, fun ε hε => ?_⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun x h1 h2 => ?_⟩
    have hx0 : 0 < x := by linarith [min_le_right ε 1]
    have hx1 : |x| < 1 := by rw [abs_of_pos hx0]; linarith
    rw [show psSum (fun n => (-1:ℝ) ^ n) x = 1 / (1 + x) from ssum_eq (geom_alt_ps hx1)]
    rw [show 1 / (1 + x) - 1 / 2 = (1 - x) / (2 * (1 + x)) by field_simp; ring,
      abs_of_pos (by apply div_pos <;> linarith), div_lt_iff₀ (by linarith)]
    nlinarith [min_le_left ε 1]
  · apply t8_not_summable_of_frequently
    exact fun N => ⟨N, le_rfl, by simp [pst]⟩

/-! ## Problem 21 -/

theorem approachesBelow_of_continuousAt {g : ℝ → ℝ} {a : ℝ} (h : ContinuousAt g a) :
    ApproachesBelow g a (g a) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  have := hd (x := x) (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1]; exact h2)
  rwa [Real.dist_eq] at this

theorem approachesBelow_congr {f g : ℝ → ℝ} {a L δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ x, a - δ₀ < x → x < a → f x = g x) (hg : ApproachesBelow g a L) : ApproachesBelow f a L := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hg ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun x h1 h2 => ?_⟩
  rw [h x (by linarith [min_le_right δ δ₀]) (by linarith)]
  exact hd x h1 (lt_of_lt_of_le h2 (min_le_left _ _))

/-- Coefficients of `x²/2 - x³/(3·2) + x⁴/(4·3) - ⋯`: `(-1)ᵐ/(m(m-1))` (`0` for `m = 0, 1`). -/
noncomputable def c21 (m : ℕ) : ℝ := (-1) ^ m / ((m : ℝ) * ((m : ℝ) - 1))

theorem c21_shift (x : ℝ) (L : ℝ) :
    SumsTo (fun n => pst c21 n x) L ↔
      SumsTo (fun n => (-1) ^ (n + 1) * x ^ (n + 1) / ((n + 1) * n)) L := by
  rw [← sumsTo_shift_iff 2]
  have e : psum (fun n => pst c21 n x) 2 = 0 := by simp [psum, Finset.sum_Icc_succ_top, pst, c21]
  rw [e, sub_zero]
  have hc : ∀ n ≥ 1, pst c21 (n + 2) x = (-1) ^ (n + 1) * x ^ (n + 1) / ((n + 1) * n) := fun n _ => by
    simp only [pst, c21, show n + 2 - 1 = n + 1 by omega]; push_cast; ring
  exact ⟨sumsTo_congr hc, sumsTo_congr fun n hn => (hc n hn).symm⟩

/-- **Problem 21 (a)(i).** `1/(2·1) - 1/(3·2) + 1/(4·3) - ⋯ = 2 log 2 - 1` (Problem 4 (iii) and
Abel's theorem). -/
theorem problem21_a_i :
    SumsTo (fun n => (-1) ^ (n + 1) / (((n : ℝ) + 1) * n)) (2 * Real.log 2 - 1) := by
  -- the series converges at `1` (absolutely)
  have hs : IsSummable (fun n => pst c21 n 1) := by
    have hp2 : IsSummable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ)) := (p_series 2).mpr (by norm_num)
    have habs : AbsSummable (fun n => (-1) ^ (n + 1) * (1:ℝ) ^ (n + 1) / (((n : ℝ) + 1) * n)) :=
      Chapter23.theorem1 (fun n _ => abs_nonneg _) (fun n hn => by
        beta_reduce
        have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_pow, mul_one, abs_div,
          abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith) hp2
    exact ((c21_shift 1 _).mpr (sumsTo_ssum (Chapter23.theorem5 habs))).isSummable
  have hab := (problem19 hs).2.2.2
  have hval : ApproachesBelow (psSum c21) 1 (2 * Real.log 2 - 1) := by
    have hg : ContinuousAt (fun x : ℝ => (1 + x) * Real.log (1 + x) - x) 1 :=
      ((continuousAt_const.add continuousAt_id).mul
        ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id))).sub
        continuousAt_id
    have := approachesBelow_of_continuousAt hg
    norm_num at this
    rw [show (2 : ℝ) * Real.log 2 - 1 = 2 * Real.log 2 - 1 from rfl]
    refine approachesBelow_congr one_pos (fun x h1 h2 => ?_) this
    have hx : |x| < 1 := abs_lt.mpr ⟨by linarith, h2⟩
    exact ssum_eq ((c21_shift x _).mpr (problem4_iii hx))
  have heq := below_unique hab hval
  have := (c21_shift 1 _).mp (heq ▸ sumsTo_ssum hs)
  simpa using this

/-- Coefficients of `x - x⁴/4 + x⁷/7 - ⋯`. -/
noncomputable def c3 (m : ℕ) : ℝ := if m % 3 = 1 then (-1) ^ (m / 3) / m else 0

theorem dco_c3 : dco c3 = fun n => if n % 3 = 0 then (-1) ^ (n / 3) else 0 := by
  funext n
  simp only [dco, c3]
  by_cases h : n % 3 = 0
  · rw [if_pos (by omega), if_pos h, show (n + 1) / 3 = n / 3 by omega]; push_cast; field_simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

theorem c3d_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => (if n % 3 = 0 then (-1 : ℝ) ^ (n / 3) else 0) * x ^ n) (1 / (1 + x ^ 3)) := by
  have hr : |-x ^ 3| < 1 := by rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have hg := hasSum_geometric_of_abs_lt_one hr
  rw [show (1 - -x ^ 3)⁻¹ = 1 / (1 + x ^ 3) by ring] at hg
  rw [← (show Function.Injective (fun k : ℕ => 3 * k) from fun a b h => by simpa using h).hasSum_iff
    (fun n hn => by
      have : n % 3 ≠ 0 := fun h => hn ⟨n / 3, by simp only; omega⟩
      simp [this])]
  refine t8_hasSum_congr hg fun k => ?_
  simp only [Function.comp, show (3 * k) % 3 = 0 by omega, show 3 * k / 3 = k by omega, if_true]
  rw [neg_pow (x ^ 3), ← pow_mul]

/-- The antiderivative `F(x) = ⅓ log(1+x) - ⅙ log(x²-x+1) + (1/√3) arctan((2x-1)/√3) + π/(6√3)` of
`1/(1 + x³)` with `F(0) = 0`. -/
noncomputable def F21 (x : ℝ) : ℝ :=
  Real.log (1 + x) / 3 - Real.log (x ^ 2 - x + 1) / 6 +
    Real.arctan ((2 * x - 1) / Real.sqrt 3) / Real.sqrt 3 + Real.pi / (6 * Real.sqrt 3)

theorem F21_deriv {x : ℝ} (hx : -1 < x) : HasDerivAt F21 (1 / (1 + x ^ 3)) x := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3p : 0 < Real.sqrt 3 := by positivity
  have h1 : 0 < 1 + x := by linarith
  have hq : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have d1 := ((hasDerivAt_id x).const_add 1).log h1.ne'
  have d2 := (((hasDerivAt_pow 2 x).sub (hasDerivAt_id x)).add_const 1).log hq.ne'
  have d3 := (((hasDerivAt_id x).const_mul 2).sub_const 1).div_const (Real.sqrt 3) |>.arctan
  have := (((d1.div_const 3).sub (d2.div_const 6)).add (d3.div_const (Real.sqrt 3))).add_const
    (Real.pi / (6 * Real.sqrt 3))
  unfold F21
  refine this.congr_deriv ?_
  simp only [Pi.sub_apply, id, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one]
  have hden : 1 + ((2 * x - 1) / Real.sqrt 3) ^ 2 = 4 * (x ^ 2 - x + 1) / 3 := by
    rw [div_pow, s3]; ring
  rw [hden]
  have h3 : 1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) := by ring
  rw [h3]
  field_simp
  ring_nf
  rw [s3]
  have hq' : 1 - x + x ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

theorem F21_zero : F21 0 = 0 := by
  unfold F21
  rw [show (2 * (0:ℝ) - 1) / Real.sqrt 3 = -(Real.sqrt 3)⁻¹ by ring, Real.arctan_neg,
    Real.arctan_inv_sqrt_three]
  norm_num; ring

theorem F21_one : F21 1 = Real.log 2 / 3 + Real.pi / (3 * Real.sqrt 3) := by
  unfold F21
  rw [show (2 * (1:ℝ) - 1) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ by ring, Real.arctan_inv_sqrt_three]
  norm_num; ring

/-- **Problem 21 (a)(ii).** `1 - 1/4 + 1/7 - 1/10 + ⋯ = (log 2)/3 + π/(3√3)` (the series of
`∫₀ˣ dt/(1 + t³)` at `x = 1`, by Abel's theorem). -/
theorem problem21_a_ii :
    SumsTo (fun n => (-1) ^ (n + 1) / (3 * (n : ℝ) - 2)) (Real.log 2 / 3 + Real.pi / (3 * Real.sqrt 3)) := by
  set b : ℕ → ℝ := fun n => 1 / (3 * (n : ℝ) - 2)
  have hbpos : ∀ n : ℕ, n ≥ 1 → 0 < 3 * (n : ℝ) - 2 := fun n hn => by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- Leibniz: the series converges
  have hL : IsSummable (alt b) := theorem6' (a := b)
    (fun n hn => by
      simp only [b]; push_cast
      exact one_div_le_one_div_of_le (hbpos n hn) (by linarith))
    (fun n hn => by simp only [b]; exact (one_div_pos.mpr (hbpos n hn)).le)
    (by
      rw [seqLim_iff_tendsto]
      have : Tendsto (fun n : ℕ => 3 * (n : ℝ) - 2) atTop atTop :=
        tendsto_atTop_add_const_right _ (-2) (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      exact this.inv_tendsto_atTop.congr fun n => by simp [b])
  obtain ⟨L, hLs⟩ := hL
  -- the power series with coefficients `c3` converges at `1` to the same sum
  have hps : SumsTo (fun n => pst c3 n 1) L := by
    have e0 : ∀ k, psum (fun n => pst c3 n 1) (3 * k) = psum (alt b) k := by
      intro k
      induction k with
      | zero => simp [psum]
      | succ k ih =>
        rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, psum_succ, psum_succ, psum_succ, ih, psum_succ]
        simp only [pst, c3, alt, b, one_pow, mul_one,
          show 3 * k + 1 - 1 = 3 * k by omega, show 3 * k + 1 + 1 - 1 = 3 * k + 1 by omega,
          show 3 * k + 1 + 1 + 1 - 1 = 3 * k + 2 by omega,
          show (3 * k) % 3 = 0 by omega, show (3 * k + 1) % 3 = 1 by omega,
          show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 1) / 3 = k by omega]
        simp
        push_cast; ring_nf
    have e1 : ∀ k, psum (fun n => pst c3 n 1) (3 * k + 1) = psum (alt b) k := by
      intro k; rw [psum_succ, e0]; simp [pst, c3, show (3 * k) % 3 = 0 by omega]
    have e2 : ∀ k, psum (fun n => pst c3 n 1) (3 * k + 2) = psum (alt b) (k + 1) := by
      intro k
      rw [show 3 * k + 2 = 3 * k + 1 + 1 by ring, psum_succ, e1, psum_succ]
      simp only [pst, c3, alt, b, one_pow, mul_one, show 3 * k + 1 + 1 - 1 = 3 * k + 1 by omega,
        show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega, if_true]
      push_cast; ring_nf
    have hLs' := (seqLim_shift 1).mpr hLs
    unfold SumsTo
    refine t8_seqLim_mod3 ?_ ?_ ?_
    · simpa only [e0] using hLs
    · simpa only [e1] using hLs
    · simpa only [e2] using hLs'
  -- identify the sum by Abel's theorem
  have hab := (problem19 hps.isSummable).2.2.2
  have hconv : ConvOn c3 1 := fun x hx => Chapter23.theorem5 (ps_abs_of_lt hps.isSummable (by simpa using hx))
  have hderiv : ∀ x, |x| < 1 → HasDerivAtPoint (psSum c3) x (1 / (1 + x ^ 3)) := fun x hx => by
    have h := (theorem6_R hconv).2 x hx
    rwa [dco_c3, show psSum (fun n => if n % 3 = 0 then (-1 : ℝ) ^ (n / 3) else 0) x = 1 / (1 + x ^ 3)
      from ssum_eq (pst_of_hasSum (c3d_hasSum hx))] at h
  have heqF : ∀ x, |x| < 1 → psSum c3 x = F21 x :=
    eq_of_deriv_eq (fun x hx => ⟨_, hderiv x hx, Bridge.of_hasDerivAt (F21_deriv (by
      linarith [neg_abs_le x]))⟩) (by rw [psSum_zero, F21_zero]; simp [c3])
  have hval : ApproachesBelow (psSum c3) 1 (Real.log 2 / 3 + Real.pi / (3 * Real.sqrt 3)) := by
    rw [← F21_one]
    exact approachesBelow_congr one_pos (fun x h1 h2 => heqF x (abs_lt.mpr ⟨by linarith, h2⟩))
      (approachesBelow_of_continuousAt (F21_deriv (by norm_num)).continuousAt)
  have := below_unique hab hval
  rw [ssum_eq hps] at this
  rw [← this]
  exact sumsTo_congr (fun n hn => by simp [alt, b]; ring) hLs

/-- **Problem 21 (b).** If `∑ aₙ`, `∑ bₙ` and their Cauchy product `∑ cₙ` all converge, then
`∑ cₙ = ∑ aₙ · ∑ bₙ` (Abel's theorem applied to `∑ cₙxⁿ = (∑ aₙxⁿ)(∑ bₙxⁿ)` for `0 ≤ x < 1`). -/
theorem problem21_b {a b : ℕ → ℝ} (ha : IsSummable (fun n => pst a n 1))
    (hb : IsSummable (fun n => pst b n 1)) (hc : IsSummable (fun n => pst (cauchyCoeff a b) n 1)) :
    ssum (fun n => pst (cauchyCoeff a b) n 1) = ssum (fun n => pst a n 1) * ssum (fun n => pst b n 1) := by
  have hA := (problem19 ha).2.2.2
  have hB := (problem19 hb).2.2.2
  have hC := (problem19 hc).2.2.2
  have hAB : ApproachesBelow (fun x => psSum a x * psSum b x) 1
      (ssum (fun n => pst a n 1) * ssum (fun n => pst b n 1)) := by
    have h1 : Tendsto (psSum a) (𝓝[<] 1) (𝓝 (ssum (fun n => pst a n 1))) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := hA ε hε
      refine ⟨δ, hδ, fun x hx hxd => ?_⟩
      rw [Real.dist_eq] at hxd ⊢
      have hx1 : x < 1 := hx
      have hpos : 0 < 1 - x := by linarith
      rw [abs_sub_comm, abs_of_pos hpos] at hxd
      exact hd x hpos hxd
    have h2 : Tendsto (psSum b) (𝓝[<] 1) (𝓝 (ssum (fun n => pst b n 1))) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := hB ε hε
      refine ⟨δ, hδ, fun x hx hxd => ?_⟩
      rw [Real.dist_eq] at hxd ⊢
      have hx1 : x < 1 := hx
      have hpos : 0 < 1 - x := by linarith
      rw [abs_sub_comm, abs_of_pos hpos] at hxd
      exact hd x hpos hxd
    have h3 := h1.mul h2
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp h3 ε hε
    refine ⟨δ, hδ, fun x hx1 hx2 => ?_⟩
    have := hd (x := x) (show x < 1 by linarith) (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos hx1]; exact hx2)
    rwa [Real.dist_eq] at this
  have hCAB : ApproachesBelow (psSum (cauchyCoeff a b)) 1
      (ssum (fun n => pst a n 1) * ssum (fun n => pst b n 1)) :=
    approachesBelow_congr one_pos (fun x h1 h2 => by
      have hx : |x| < |(1:ℝ)| := by rw [abs_one]; exact abs_lt.mpr ⟨by linarith, h2⟩
      exact ssum_eq (ps_mul ha hb hx)) hAB
  exact below_unique hC hCAB

/-! ## Problem 22 -/

/-- **Problem 22 (a).** A uniform limit of bounded functions on `[a, b]` is bounded. -/
theorem problem22_a {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hb : ∀ n, ∃ M, ∀ x ∈ Icc a b, |f n x| ≤ M) (hu : UnifLimOn f F (Icc a b)) :
    ∃ M, ∀ x ∈ Icc a b, |F x| ≤ M := by
  obtain ⟨N, hN⟩ := hu 1 one_pos
  obtain ⟨M, hM⟩ := hb (N + 1)
  refine ⟨M + 1, fun x hx => ?_⟩
  have h1 := hN x hx (N + 1) (by omega)
  have h2 := hM x hx
  calc |F x| = |(F x - f (N + 1) x) + f (N + 1) x| := by ring_nf
    _ ≤ |F x - f (N + 1) x| + |f (N + 1) x| := abs_add_le _ _
    _ ≤ M + 1 := by linarith

/-- **Problem 22 (b).** The continuous functions `n²x/(1 + n²x²)` converge pointwise on `[0, 1]`
to the unbounded function `1/x` (`0` at `0`). -/
theorem problem22_b :
    (∀ n : ℕ, Continuous (fun x : ℝ => (n : ℝ) ^ 2 * x / (1 + (n : ℝ) ^ 2 * x ^ 2))) ∧
      PtwiseLimOn (fun n x => (n : ℝ) ^ 2 * x / (1 + (n : ℝ) ^ 2 * x ^ 2)) (fun x => x⁻¹) (Icc 0 1) ∧
      ¬ ∃ M, ∀ x ∈ Icc (0:ℝ) 1, |x⁻¹| ≤ M := by
  refine ⟨fun n => Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity), fun x hx => ?_, ?_⟩
  · rcases hx.1.lt_or_eq with h | h
    · have hsq : SeqLim (fun n : ℕ => 1 / (n : ℝ) * (1 / n) + x ^ 2) (0 * 0 + x ^ 2) :=
        seqLim_add (seqLim_mul lim_inv_nat lim_inv_nat) (seqLim_const _)
      have := seqLim_div (seqLim_const x) hsq (by positivity)
      rw [show x / (0 * 0 + x ^ 2) = x⁻¹ by rw [mul_zero, zero_add, pow_two]; field_simp] at this
      refine seqLim_congr 0 (fun n hn => ?_) this
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
    · subst h; simpa using seqLim_const 0
  · rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have := hM (1 / ((k : ℝ) + 1)) ⟨by positivity, by rw [div_le_one hk0]; linarith [(show (0:ℝ) ≤ k by positivity)]⟩
    rw [one_div, inv_inv, abs_of_pos hk0] at this
    linarith

/-! ## Problem 23 -/

/-- **Problem 23.** If `f` is differentiable, `f'` is the pointwise limit of the continuous
functions `(f(x + 1/(n+1)) - f(x))·(n+1)`. -/
theorem problem23 {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n x, ContinuousAtPoint (g n) x) ∧ PtwiseLimOn g f' univ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (Bridge.to_hasDerivAt (hd x)).continuousAt
  refine ⟨fun n x => (f (x + 1 / ((n : ℝ) + 1)) - f x) / (1 / ((n : ℝ) + 1)), fun n x => ?_, fun x _ => ?_⟩
  · apply Bridge.of_continuousAt
    exact (((hc.comp (continuous_id.add continuous_const)).sub hc).div_const _).continuousAt
  · have hlim : SeqLim (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 := by
      have := (seqLim_shift 1).mpr lim_inv_nat
      simpa using this
    have := (Chapter22.theorem1.mp (hd x)) (fun n => 1 / ((n : ℝ) + 1)) (fun n => by positivity) hlim
    exact this

/-! ## Problem 24 -/

/-- An enumeration of the rationals. -/
noncomputable def qEnum (k : ℕ) : ℝ := (((Denumerable.eqv ℚ).symm k : ℚ) : ℝ)

/-- `fₙ = 1` at the first `n` rationals `q₀, …, q_{n-1}` and `0` elsewhere. -/
noncomputable def p24f (n : ℕ) (x : ℝ) : ℝ := if ∃ k < n, qEnum k = x then 1 else 0

theorem lowerSum_nonneg {g : ℝ → ℝ} {a b : ℝ} {P : Finset ℝ} (hP : Chapter13.IsPartition P a b)
    (hg : ∀ x ∈ Icc a b, 0 ≤ g x) : 0 ≤ Chapter13.lowerSum g P := by
  unfold Chapter13.lowerSum
  have := Chapter13.chainSum_width hP 0
  rw [zero_mul] at this
  rw [← this]
  apply Chapter13.chainSum_le _ _ (Chapter13.pts_pairwise P) (Chapter13.pts_sub hP)
  intro x y hx hxy hy
  have := Chapter13.le_infOn (f := g) hxy.le fun z hz => hg z ⟨hx.trans hz.1, hz.2.trans hy⟩
  nlinarith

/-- **Problem 24.** Each `fₙ` (nonzero at only finitely many points) is integrable, and `{fₙ}`
converges pointwise to the nonintegrable function which is `1` on the rationals and `0` on the
irrationals. -/
theorem problem24 :
    (∀ n (a b : ℝ), a < b → Chapter13.Integrable (p24f n) a b) ∧
      PtwiseLimOn p24f Chapter13.dirichlet univ ∧
      ∀ a b : ℝ, a < b → ¬ Chapter13.Integrable Chapter13.dirichlet a b := by
  refine ⟨fun n a b hab => ?_, fun x _ => ?_, fun a b hab => Chapter13.dirichlet_not_integrable hab⟩
  · have hbdd : Chapter13.BddOn (p24f n) a b := ⟨1, fun x _ => by unfold p24f; split_ifs <;> simp⟩
    rw [Chapter13.theorem2 hbdd hab.le]
    intro ε hε
    set F := (Finset.range n).image qEnum
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * F.card * (b - a) / ε)
    have hm0 : 0 < m := by
      have : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
      exact_mod_cast this
    refine ⟨_, Chapter13.isPartition_unif hab hm0, ?_⟩
    have hU := Chapter13.upper_finite_exceptions (f := p24f n) hab le_rfl zero_le_one
      (fun x _ => by unfold p24f; split_ifs <;> norm_num) F (fun x _ hxF => by
        unfold p24f
        rw [if_neg]
        rintro ⟨k, hk, rfl⟩
        exact hxF (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)) hm0
    have hL := lowerSum_nonneg (Chapter13.isPartition_unif hab hm0) (g := p24f n)
      (fun x _ => by unfold p24f; split_ifs <;> norm_num)
    have hm' : (0:ℝ) < m := by exact_mod_cast hm0
    have : 2 * 1 * (F.card : ℝ) * ((b - a) / m) < ε := by
      rw [div_lt_iff₀ hε] at hm
      rw [mul_div_assoc', div_lt_iff₀ hm']; nlinarith
    linarith
  · by_cases hq : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := hq
      rw [show Chapter13.dirichlet (q : ℝ) = 1 from if_pos ⟨q, rfl⟩]
      refine seqLim_congr (Denumerable.eqv ℚ q) (fun n hn => ?_) (seqLim_const 1)
      simp only [p24f]
      rw [if_pos ⟨Denumerable.eqv ℚ q, hn, by rw [qEnum, Equiv.symm_apply_apply]⟩]
    · rw [show Chapter13.dirichlet x = 0 from if_neg hq]
      refine seqLim_congr 0 (fun n _ => ?_) (seqLim_const 0)
      simp only [p24f]
      rw [if_neg]
      rintro ⟨k, _, hk⟩
      exact hq ⟨_, hk⟩

/-! ## Problem 25 -/

theorem upper_shift {F g : ℝ → ℝ} {a b c : ℝ} (hg : Chapter13.BddOn g a b) {P : Finset ℝ}
    (hP : Chapter13.IsPartition P a b) (h : ∀ x ∈ Icc a b, F x ≤ g x + c) :
    Chapter13.upperSum F P ≤ Chapter13.upperSum g P + c * (b - a) := by
  unfold Chapter13.upperSum
  rw [← Chapter13.chainSum_width hP c, ← Chapter13.chainSum_add]
  apply Chapter13.chainSum_le _ _ (Chapter13.pts_pairwise P) (Chapter13.pts_sub hP)
  intro x y hx hxy hy
  have : Chapter13.supOn F x y ≤ Chapter13.supOn g x y + c :=
    Chapter13.supOn_le hxy.le fun z hz => (h z ⟨hx.trans hz.1, hz.2.trans hy⟩).trans
      (by linarith [Chapter13.le_supOn hg hx hy hz])
  nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hxy.le)]

theorem lower_shift {F g : ℝ → ℝ} {a b c : ℝ} (hg : Chapter13.BddOn g a b) {P : Finset ℝ}
    (hP : Chapter13.IsPartition P a b) (h : ∀ x ∈ Icc a b, g x - c ≤ F x) :
    Chapter13.lowerSum g P - c * (b - a) ≤ Chapter13.lowerSum F P := by
  unfold Chapter13.lowerSum
  rw [show c * (b - a) = -((-c) * (b - a)) by ring, sub_neg_eq_add, ← Chapter13.chainSum_width hP (-c),
    ← Chapter13.chainSum_add]
  apply Chapter13.chainSum_le _ _ (Chapter13.pts_pairwise P) (Chapter13.pts_sub hP)
  intro x y hx hxy hy
  have : Chapter13.infOn g x y - c ≤ Chapter13.infOn F x y :=
    Chapter13.le_infOn hxy.le fun z hz => le_trans
      (by linarith [Chapter13.infOn_le hg hx hy hz]) (h z ⟨hx.trans hz.1, hz.2.trans hy⟩)
  nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hxy.le)]

/-- **Problem 25 (a).** A uniform limit on `[a, b]` of integrable functions is integrable (so the
hypothesis "`f` integrable" in Theorem 1 is unnecessary). -/
theorem problem25_a {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ n, Chapter13.Integrable (f n) a b) (hu : UnifLimOn f F (Icc a b)) :
    Chapter13.Integrable F a b := by
  have hbdd : Chapter13.BddOn F a b := by
    obtain ⟨M, hM⟩ := problem22_a (fun n => (hf n).1) hu
    exact ⟨M, hM⟩
  rw [Chapter13.theorem2 hbdd hab.le]
  intro ε hε
  have hba : 0 < b - a := by linarith
  set η := ε / (4 * (b - a))
  have hη : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hu η hη
  obtain ⟨P, hP, hPε⟩ := (Chapter13.theorem2 (hf (N + 1)).1 hab.le).mp (hf (N + 1)) (ε / 2) (by positivity)
  refine ⟨P, hP, ?_⟩
  have hU := upper_shift (F := F) (hf (N + 1)).1 hP (c := η) fun x hx => by
    have := hN x hx (N + 1) (by omega); rw [abs_lt] at this; linarith
  have hL := lower_shift (F := F) (hf (N + 1)).1 hP (c := η) fun x hx => by
    have := hN x hx (N + 1) (by omega); rw [abs_lt] at this; linarith
  have e : η * (b - a) = ε / 4 := by simp only [η]; field_simp
  rw [e] at hU hL
  linarith

/-- A uniform Cauchy condition gives a uniform limit. -/
theorem unifLim_of_cauchy {f : ℕ → ℝ → ℝ} {A : Set ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n m, N < n → N < m → |f n x - f m x| < ε) :
    ∃ F : ℝ → ℝ, UnifLimOn f F A := by
  have hconv : ∀ x ∈ A, Converges (fun n => f n x) := fun x hx =>
    (Chapter22.theorem3 _).mpr fun ε hε => by
      obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun m n hm hn => hN x hx n m hn hm⟩
  classical
  refine ⟨fun x => if hx : x ∈ A then Classical.choose (hconv x hx) else 0, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, fun x hx n hn => ?_⟩
  simp only [dif_pos hx]
  have hlim := seqLim_iff_tendsto.mp (Classical.choose_spec (hconv x hx))
  have := le_of_tendsto (((tendsto_const_nhds (x := f n x)).sub hlim).abs)
    (eventually_atTop.mpr ⟨N + 1, fun m hm => (hN x hx n m hn (by omega)).le⟩)
  rw [abs_sub_comm]; linarith

/-- The mean value estimate `|h(y) - h(x)| ≤ K |y - x|` on `[a, b]` when `|h'| ≤ K` there. -/
theorem mvt_bound {h h' : ℝ → ℝ} {a b K x y : ℝ} (hd : ∀ z ∈ Icc a b, HasDerivAtPoint h z (h' z))
    (hK : ∀ z ∈ Icc a b, |h' z| ≤ K) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |h y - h x| ≤ K * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := h) (f' := h') (s := Icc a b)
    (fun z hz => (Bridge.to_hasDerivAt (hd z hz)).hasDerivWithinAt) (fun z hz => by
      rw [Real.norm_eq_abs]; exact hK z hz) (convex_Icc a b) hx hy
  simpa [Real.norm_eq_abs] using this

/-- If `fₙ(x₀)` converges and `{fₙ'}` converges uniformly on `[a, b]`, then `{fₙ}` converges
uniformly on `[a, b]`. -/
theorem unif_of_deriv {f f' : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAtPoint (f n) x (f' n x))
    (hc : Converges (fun n => f n x₀)) (hu : UnifLimOn f' G (Icc a b)) :
    ∃ F : ℝ → ℝ, UnifLimOn f F (Icc a b) := by
  apply unifLim_of_cauchy
  intro ε hε
  have hab : 0 ≤ b - a := by linarith [hx₀.1, hx₀.2]
  obtain ⟨N₁, hN₁⟩ := (Chapter22.theorem3 _).mp hc (ε / 2) (by positivity)
  set η := ε / (8 * (b - a + 1))
  have hη : 0 < η := by positivity
  obtain ⟨N₂, hN₂⟩ := hu η hη
  refine ⟨max N₁ N₂, fun x hx n m hn hm => ?_⟩
  have h1 := hN₁ n m (by omega) (by omega)
  have hmv := mvt_bound (h := fun z => f n z - f m z) (h' := fun z => f' n z - f' m z) (K := 2 * η)
    (fun z hz => Chapter10.sub_deriv (hd n z hz) (hd m z hz))
    (fun z hz => by
      have a1 := hN₂ z hz n (by omega); have a2 := hN₂ z hz m (by omega)
      rw [abs_lt] at a1 a2; rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) hx₀ hx
  have hxx : |x - x₀| ≤ b - a := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
  have e : 2 * η * (b - a) ≤ ε / 4 := by
    have : η * (b - a) ≤ ε / 8 := by
      simp only [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  calc |f n x - f m x| = |(f n x - f m x - (f n x₀ - f m x₀)) + (f n x₀ - f m x₀)| := by ring_nf
    _ ≤ |f n x - f m x - (f n x₀ - f m x₀)| + |f n x₀ - f m x₀| := abs_add_le _ _
    _ < ε := by
      have : |f n x - f m x - (f n x₀ - f m x₀)| ≤ 2 * η * (b - a) :=
        hmv.trans (mul_le_mul_of_nonneg_left hxx (by positivity))
      rw [abs_sub_comm] at h1
      linarith

/-- **Problem 25 (b).** Under the hypotheses of Theorem 3, `{fₙ}` actually converges uniformly to
`f` on `[a, b]`. -/
theorem problem25_b {f f' : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAtPoint (f n) x (f' n x))
    (hf : PtwiseLimOn f F (Icc a b)) (hu : UnifLimOn f' G (Icc a b)) :
    UnifLimOn f F (Icc a b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  obtain ⟨F', hF'⟩ := unif_of_deriv ha hd ⟨F a, hf a ha⟩ hu
  exact unifLimOn_congr hF' fun x hx => seqLim_unique (hF'.ptwise x hx) (hf x hx)

/-- **Problem 25 (c).** If in Theorem 3 we only know that `fₙ(x₀)` converges for one `x₀` in
`[a, b]`, then `{fₙ}` converges uniformly to some `f`, and `f' = g`. -/
theorem problem25_c {f f' : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hd : ∀ n, ∀ x ∈ Icc a b, HasDerivAtPoint (f n) x (f' n x))
    (hc : Converges (fun n => f n x₀)) (hu : UnifLimOn f' G (Icc a b)) (hG : ContOn G (Icc a b)) :
    ∃ F : ℝ → ℝ, UnifLimOn f F (Icc a b) ∧ ∀ x ∈ Icc a b, HasDerivOnIccAt F a b x (G x) := by
  obtain ⟨F, hF⟩ := unif_of_deriv hx₀ hd hc hu
  exact ⟨F, hF, theorem3 hd hF.ptwise hu hG⟩

theorem psum_neg_one_pow (m : ℕ) : psum (fun i => (-1 : ℝ) ^ i) m = ((-1) ^ m - 1) / 2 := by
  induction m with
  | zero => simp [psum]
  | succ m ih => rw [psum_succ, ih, pow_succ]; ring

/-- **Problem 25 (d).** `∑_{n≥1} (-1)ⁿ/(x + n)` converges uniformly on `[0, ∞)` (Abel's lemma:
the remainders after the `n`-th term are at most `1/(x + n + 1) ≤ 1/(n + 1)`). -/
theorem problem25_d :
    UnifSumsTo (fun n x => (-1) ^ n / (x + n)) (fun x => ssum (fun n => (-1) ^ n / (x + n))) (Ici 0) := by
  refine (unifSumsTo_of_cauchy fun ε hε => ?_).2
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun x hx n m hn hnm => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := hx
  have hab := p18_abel (fun i => (-1 : ℝ) ^ i) (fun i => 1 / (x + i)) n m 1 hnm
    (fun i hi => by
      have : (0:ℝ) < x + i := by have : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
                                 linarith
      exact one_div_le_one_div_of_le this (by push_cast; linarith))
    (fun i hi => by positivity)
    (fun k hk hkm => by
      rw [← psum_sub hk.le, psum_neg_one_pow, psum_neg_one_pow]
      rw [show ((-1:ℝ) ^ k - 1) / 2 - ((-1) ^ n - 1) / 2 = ((-1) ^ k - (-1) ^ n) / 2 by ring, abs_div,
        abs_two, div_le_one (by norm_num)]
      calc |(-1:ℝ) ^ k - (-1) ^ n| ≤ |(-1:ℝ) ^ k| + |(-1) ^ n| := abs_sub _ _
        _ = 2 := by simp; norm_num)
  have e : (∑ i ∈ Finset.Ioc n m, (-1:ℝ) ^ i / (x + i)) = ∑ i ∈ Finset.Ioc n m, (-1:ℝ) ^ i * (1 / (x + i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine lt_of_le_of_lt hab ?_
  have hn1 : (N : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast (show N + 1 ≤ n + 1 by omega)
  rw [one_mul, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  push_cast at hn1 ⊢
  nlinarith

end Chapter24
end Spivak
