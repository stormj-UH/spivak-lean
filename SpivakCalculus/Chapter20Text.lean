/-
# Spivak, *Calculus*, Chapter 20: Approximation by Polynomial Functions (the text)

The remaining claims and worked examples of the text of Chapter 20, on top of the core
(`Chapter20.lean`: `taylor`, Theorems 1–5, the Corollary).  Higher derivatives are
*derivative sequences* `F : ℕ → ℝ → ℝ` (`F 0 = f`, `(F k)' = F (k+1)` in Spivak's sense);
for a smooth function we may take Mathlib's `iteratedDeriv` (`derivSeq_iteratedDeriv`).

* **Tools.** Spivak's integral of a continuous function is Mathlib's interval integral
  (`integral_eq_mathlib`, `sint_eq_on`); Taylor's Theorem for `x < a` (`theorem4'`) and
  in either order (`lagrange_uIcc`, `cauchy_uIcc`, `integral_form`), with the resulting
  remainder estimate (`remainder_bound`); a bound `|f - g| ≤ C|x-a|ⁿ⁺¹` gives equality up
  to order `n` (`equalUpTo_of_bound`).
* **Coefficients.** The coefficients of a polynomial in `(x - a)` are `p⁽ᵏ⁾(a)/k!`
  (`polyA_coeff`); `P_{n,a}⁽ᵏ⁾(a) = f⁽ᵏ⁾(a)` and uniqueness (`taylor_iteratedDeriv`,
  `taylor_unique`).
* **The standard Taylor polynomials** of `sin`, `cos`, `exp` at `0`, `log` at `1` and
  `log(1+x)` at `0`, with their derivative sequences (`sinD`, `cosD`, `expD`, `logD`,
  `log1pD`); `P_{2n+1} = P_{2n+2}` for `sin`.
* **The limits** `(eˣ-1-x)/x → 0`, `(eˣ-1-x)/x² → 1/2`, `(eˣ-1-x-x²/2)/x² → 0`.
* **Flat functions.** `f(x) = e^{-1/x²}` has all derivatives `0` at `0` (so Theorem 2 says
  nothing), a minimum at `0`; `-f` has a maximum; the odd version has neither
  (`flat_iteratedDeriv_zero`, `flat_min`, `negflat_max`, `sflat_not_extremum`), and the
  Taylor polynomials of `f` at `0` are `0`.
* **arctan.** The division identity, the integral remainder and its estimate
  `|∫₀ˣ t²ⁿ⁺²/(1+t²)| ≤ |x|²ⁿ⁺³/(2n+3)`, the Taylor polynomial via the Corollary, the values
  `arctan⁽ᵏ⁾(0)`, the series for `π/4`, and the lower bound `≥ |x|²ⁿ⁺¹/(4n+6)` for `|x| ≥ 1`.
* **log(1+x).** The division identity, the integral remainder, the estimate for `x ≥ 0` and
  the lower bound `≥ xⁿ/(2n+2)` for `x ≥ 1`.
* **Estimates** of the remainders of `sin`, `cos`, `exp` (integral form), `sin 2` to
  `10⁻⁴` with `n = 5`, `sin(1/10)` with `n = 4` (and `3`), `eˣ` on `[0, 1]`, `2 < e < 3`,
  `e = 2.718…`.
* **`f'' + f = 0`, `f(0) = f'(0) = 0 ⇒ f = 0`** by Taylor's Theorem.
-/
import SpivakCalculus.Chapter20
import SpivakCalculus.Chapter16

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter20

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real MeasureTheory Finset

/-! ## Tools -/

/-- `F` is a derivative sequence on all of `ℝ`: `(F k)' = F (k + 1)` everywhere. -/
def DerivSeq (F : ℕ → ℝ → ℝ) : Prop := ∀ k x, HasDerivAtPoint (F k) x (F (k + 1) x)

/-- `f` has derivatives of all orders (Mathlib's `Cⁿ` for every `n`). -/
def Smooth (f : ℝ → ℝ) : Prop := ∀ n : ℕ, ContDiff ℝ n f

/-- The iterated derivatives of a smooth function form a derivative sequence. -/
theorem derivSeq_iteratedDeriv {f : ℝ → ℝ} (hf : Smooth f) :
    DerivSeq (fun k => iteratedDeriv k f) := by
  intro k x
  apply Bridge.of_hasDerivAt
  have hd := (hf (k + 1)).differentiable_iteratedDeriv k (by norm_cast; omega)
  show HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x
  rw [iteratedDeriv_succ]
  exact (hd x).hasDerivAt

theorem taylor_succ (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    taylor F (n + 1) a x = taylor F n a x + F (n + 1) a / (n + 1).factorial * (x - a) ^ (n + 1) := by
  rw [taylor, taylor, Finset.sum_range_succ]

theorem taylor_eq_polyA (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) :
    taylor F n a = polyA (fun k => F k a / k.factorial) n a := rfl

/-- For `f` integrable in Spivak's sense and in Mathlib's, the two integrals agree
(the argument of `Chapter19Appendix.integral_eq_intervalIntegral`). -/
theorem integral_eq_mathlib {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hi : IntervalIntegrable f volume a b) : integral f a b = ∫ x in a..b, f x := by
  symm
  apply integral_unique hf hab
  intro P hP
  have htel := chainSum_telescope (fun t => ∫ x in a..t, f x) (pts P) a b (pts_pairwise P)
    (mem_pts.mpr hP.left) (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  simp only [intervalIntegral.integral_same, sub_zero] at htel
  have hsub : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y := fun x y hx hxy hy =>
    hi.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hdiff : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      (∫ t in a..y, f t) - (∫ t in a..x, f t) = ∫ t in x..y, f t := fun x y hx hxy hy =>
    intervalIntegral.integral_interval_sub_left (hsub a y le_rfl (hx.trans hxy) hy)
      (hsub a x le_rfl hx (hxy.trans hy))
  constructor
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    show infOn f x y * (y - x) ≤ (∫ t in a..y, f t) - ∫ t in a..x, f t
    rw [hdiff x y hx hxy.le hy]
    have := intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const
      (hsub x y hx hxy.le hy) (fun z hz => infOn_le hf.1 hx hy hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    show (∫ t in a..y, f t) - (∫ t in a..x, f t) ≤ supOn f x y * (y - x)
    rw [hdiff x y hx hxy.le hy]
    have := intervalIntegral.integral_mono_on hxy.le (hsub x y hx hxy.le hy)
      intervalIntegrable_const (fun z hz => le_supOn hf.1 hx hy hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- Spivak's `∫ₐᵇ f` (either order) of a function continuous on `[a, b]` is Mathlib's. -/
theorem sint_eq_on {f : ℝ → ℝ} {a b : ℝ} (hc : ∀ x ∈ uIcc a b, ContinuousAt f x) :
    integral f a b = ∫ x in a..b, f x := by
  have hii : IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable (fun x hx => (hc x hx).continuousWithinAt)
  rcases lt_trichotomy a b with h | rfl | h
  · have hint : Integrable f a b := Chapter13.theorem3 h
      (fun x hx => Bridge.of_continuousAt (hc x (by rw [uIcc_of_le h.le]; exact hx)))
    exact integral_eq_mathlib h hint hii
  · simp [integral_self]
  · have hint : Integrable f b a := Chapter13.theorem3 h
      (fun x hx => Bridge.of_continuousAt (hc x (by rw [uIcc_of_ge h.le]; exact hx)))
    rw [integral_swap, integral_eq_mathlib h hint hii.symm, intervalIntegral.integral_symm, neg_neg]

theorem sint_eq {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : integral f a b = ∫ x in a..b, f x :=
  sint_eq_on (fun x _ => hf.continuousAt)

/-- The Second Fundamental Theorem, in either order. -/
theorem sint_ftc {g g' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hc : ∀ x ∈ uIcc a b, ContinuousAt g' x) : integral g' a b = g b - g a := by
  rw [sint_eq_on hc]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable fun x hx => (hc x hx).continuousWithinAt)

/-- A bound `|f(x) - g(x)| ≤ C|x - a|ⁿ⁺¹` near `a` shows that `f` and `g` are equal up to
order `n` at `a`. -/
theorem equalUpTo_of_bound {f g : ℝ → ℝ} {n : ℕ} {a C δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ x, |x - a| < δ₀ → |f x - g x| ≤ C * |x - a| ^ (n + 1)) : EqualUpTo f g n a := by
  intro ε hε
  refine ⟨min δ₀ (ε / (|C| + 1)), by positivity, fun x h0 h1 => ?_⟩
  have hx1 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hx2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have hb := h x hx1
  show |(f x - g x) / (x - a) ^ n - 0| < ε
  rw [sub_zero, abs_div, abs_pow, div_lt_iff₀ (pow_pos h0 n)]
  have hC : (|C| + 1) * |x - a| < ε := by
    rw [lt_div_iff₀ (by positivity)] at hx2; linarith
  have hlt : |C| * |x - a| < ε := by nlinarith [abs_nonneg C, abs_nonneg (x - a)]
  calc |f x - g x| ≤ C * |x - a| ^ (n + 1) := hb
    _ ≤ |C| * |x - a| ^ (n + 1) := by gcongr; exact le_abs_self C
    _ = (|C| * |x - a|) * |x - a| ^ n := by ring
    _ < ε * |x - a| ^ n := mul_lt_mul_of_pos_right hlt (pow_pos h0 n)

/-! ## Taylor's Theorem for `x < a`, and in either order -/

/-- **Theorem 4 for `x < a`** (Spivak's parenthetical remark): if `f', …, f⁽ⁿ⁺¹⁾` exist on
`[x, a]`, then the Cauchy and Lagrange forms hold for some `t ∈ (x, a)`, and the integral
form `R_{n,a}(x) = ∫ₐˣ f⁽ⁿ⁺¹⁾(t)/n! (x-t)ⁿ dt` holds when `f⁽ⁿ⁺¹⁾` is integrable on `[x, a]`. -/
theorem theorem4' {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hxa : x < a)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc x a, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    (∃ t ∈ Ioo x a, remainder F n a x = F (n + 1) t / n.factorial * (x - t) ^ n * (x - a)) ∧
    (∃ t ∈ Ioo x a, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1)) ∧
    (Integrable (F (n + 1)) x a →
      remainder F n a x = integral (fun t => F (n + 1) t / n.factorial * (x - t) ^ n) a x) := by
  set S := fun t => F 0 x - taylor F n t x
  have hS : ∀ t ∈ Icc x a, HasDerivAtPoint S t (-(F (n + 1) t / n.factorial * (x - t) ^ n)) :=
    fun t ht => by
      have := Chapter10.sub_deriv (hasDeriv_const (F 0 x) t)
        (hasDeriv_taylor_t F x n t (fun k hk => hF k hk t ht))
      simpa using this
  have hSx : S x = 0 := by simp [S, taylor_at]
  have hSa : S a = remainder F n a x := rfl
  have hSc : Chapter07.ContinuousOnIcc S x a := fun t ht => Chapter09.theorem1 ⟨_, hS t ht⟩
  refine ⟨?_, ?_, fun hint => ?_⟩
  · obtain ⟨t, ht, h⟩ := Chapter11.mvt_of_deriv_Icc hxa hS
    exact ⟨t, ht, by rw [hSx, hSa] at h; linear_combination h⟩
  · set g := fun t => (x - t) ^ (n + 1)
    have hg : ∀ t, HasDerivAtPoint g t (-((n + 1 : ℕ) * (x - t) ^ n)) := fun t => by
      have := Chapter10.pow_comp (n + 1) (show HasDerivAtPoint (fun t => x - t) t (-1) by
        simpa using Chapter10.sub_deriv (hasDeriv_const x t) (Chapter10.hasDeriv_id t))
      convert this using 1; rw [show n + 1 - 1 = n by omega]; ring
    obtain ⟨t, ht, h⟩ := Chapter11.theorem8 hxa hSc (fun t _ => Chapter09.theorem1 ⟨_, hg t⟩)
      (fun t ht => hS t ⟨ht.1.le, ht.2.le⟩) (fun t _ => hg t)
    refine ⟨t, ht, ?_⟩
    rw [hSx, hSa] at h
    have hxt : (x - t) ^ n ≠ 0 := pow_ne_zero _ (by linarith [ht.1])
    simp only [g, sub_self, zero_pow (Nat.succ_ne_zero n)] at h
    push_cast at h
    have h' : (remainder F n a x * (n + 1)) * (x - t) ^ n =
        ((x - a) ^ (n + 1) * (F (n + 1) t / n.factorial)) * (x - t) ^ n := by
      linear_combination -h
    have h'' := mul_right_cancel₀ hxt h'
    rw [Nat.factorial_succ]; push_cast
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp at h'' ⊢
    linear_combination h''
  · have hcont : Chapter07.ContinuousOnIcc (fun t => (x - t) ^ n / n.factorial) x a := fun t _ =>
      Bridge.of_continuousAt (((continuousAt_const.sub continuousAt_id).pow n).div_const _)
    have hG : Integrable (fun t => F (n + 1) t * ((x - t) ^ n / n.factorial)) x a :=
      problem38 hxa hint (Chapter13.theorem3 hxa hcont)
    have hG' : (fun t => F (n + 1) t * ((x - t) ^ n / n.factorial)) =
        fun t => F (n + 1) t / n.factorial * (x - t) ^ n := by funext t; ring
    rw [hG'] at hG
    have hN := theorem6 hxa hG (-1)
    have hS' : ∀ t ∈ Icc x a, HasDerivAtPoint S t
        ((fun t => -1 * (F (n + 1) t / n.factorial * (x - t) ^ n)) t) := fun t ht => by
      simpa using hS t ht
    have h := Chapter14.theorem2 hxa hN.1 hS'
    rw [hN.2, hSx, hSa] at h
    rw [integral_swap]
    linarith

/-- The remainder vanishes at `x = a`. -/
theorem remainder_self (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) : remainder F n a a = 0 := by
  simp [remainder, taylor_at]

/-- The Lagrange form of the remainder, for `x` on either side of `a`. -/
theorem lagrange_uIcc {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ}
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∃ t ∈ uIcc a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1) := by
  rcases lt_trichotomy a x with h | rfl | h
  · obtain ⟨t, ht, e⟩ := (theorem4 h (fun k hk t ht => hF k hk t (by rw [uIcc_of_le h.le]; exact ht))).2.1
    exact ⟨t, by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self ht, e⟩
  · exact ⟨a, by simp, by simp [remainder_self]⟩
  · obtain ⟨t, ht, e⟩ := (theorem4' h (fun k hk t ht => hF k hk t (by rw [uIcc_of_ge h.le]; exact ht))).2.1
    exact ⟨t, by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self ht, e⟩

/-- The Cauchy form of the remainder, for `x` on either side of `a`. -/
theorem cauchy_uIcc {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ}
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∃ t ∈ uIcc a x, remainder F n a x = F (n + 1) t / n.factorial * (x - t) ^ n * (x - a) := by
  rcases lt_trichotomy a x with h | rfl | h
  · obtain ⟨t, ht, e⟩ := (theorem4 h (fun k hk t ht => hF k hk t (by rw [uIcc_of_le h.le]; exact ht))).1
    exact ⟨t, by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self ht, e⟩
  · exact ⟨a, by simp, by simp [remainder_self]⟩
  · obtain ⟨t, ht, e⟩ := (theorem4' h (fun k hk t ht => hF k hk t (by rw [uIcc_of_ge h.le]; exact ht))).1
    exact ⟨t, by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self ht, e⟩

/-- The integral form of the remainder, for `x` on either side of `a`, when `f⁽ⁿ⁺¹⁾` is
continuous between `a` and `x`. -/
theorem integral_form {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ}
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t))
    (hc : ∀ t ∈ uIcc a x, ContinuousAtPoint (F (n + 1)) t) :
    remainder F n a x = integral (fun t => F (n + 1) t / n.factorial * (x - t) ^ n) a x := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact (theorem4 h (fun k hk t ht => hF k hk t (by rw [uIcc_of_le h.le]; exact ht))).2.2
      (Chapter13.theorem3 h fun t ht => hc t (by rw [uIcc_of_le h.le]; exact ht))
  · simp [remainder_self, integral_self]
  · exact (theorem4' h (fun k hk t ht => hF k hk t (by rw [uIcc_of_ge h.le]; exact ht))).2.2
      (Chapter13.theorem3 h fun t ht => hc t (by rw [uIcc_of_ge h.le]; exact ht))

/-- The estimate of the remainder from a bound `|f⁽ⁿ⁺¹⁾| ≤ M` between `a` and `x`. -/
theorem remainder_bound {F : ℕ → ℝ → ℝ} {n : ℕ} {a x M : ℝ}
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t))
    (hM : ∀ t ∈ uIcc a x, |F (n + 1) t| ≤ M) :
    |remainder F n a x| ≤ M * |x - a| ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨t, ht, h⟩ := lagrange_uIcc hF
  rw [h, abs_mul, abs_div, abs_pow, Nat.abs_cast, div_mul_eq_mul_div]
  gcongr
  exact hM t ht

/-- A derivative sequence on all of `ℝ` satisfies the hypotheses on any interval. -/
theorem DerivSeq.on {F : ℕ → ℝ → ℝ} (hF : DerivSeq F) {n : ℕ} {a x : ℝ} :
    ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t) :=
  fun k _ t _ => hF k t

/-! ## The coefficients of a polynomial -/

theorem smooth_polyA (b : ℕ → ℝ) (n : ℕ) (a : ℝ) : Smooth (polyA b n a) := fun m => by
  unfold polyA
  exact ContDiff.sum fun i _ => by fun_prop

/-- The **Corollary** for a smooth `f`, with Mathlib's iterated derivatives. -/
theorem corollary_smooth {f : ℝ → ℝ} (hf : Smooth f) {a : ℝ} {m : ℕ} (b : ℕ → ℝ)
    (hP : EqualUpTo f (polyA b (m + 1) a) (m + 1) a) :
    ∀ k ≤ m + 1, b k = iteratedDeriv k f a / k.factorial :=
  corollary (F := fun k => iteratedDeriv k f) one_pos
    (fun k _ x _ => derivSeq_iteratedDeriv hf k x) (derivSeq_iteratedDeriv hf m a) b
    (by simpa using hP)

/-- The coefficients of a polynomial `p(x) = a₀ + a₁(x - a) + ⋯ + aₙ(x - a)ⁿ` are
`aₖ = p⁽ᵏ⁾(a)/k!`. -/
theorem polyA_coeff (b : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    ∀ k ≤ n, b k = iteratedDeriv k (polyA b n a) a / k.factorial := by
  cases n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [polyA]
  | succ m =>
    exact corollary_smooth (smooth_polyA b _ a) b
      (fun ε hε => ⟨1, one_pos, fun x _ _ => by simp [hε]⟩)

/-- In particular, for `p(x) = a₀ + a₁x + ⋯ + aₙxⁿ`, `p⁽ᵏ⁾(0) = k! aₖ`. -/
theorem poly_coeff_zero (b : ℕ → ℝ) (n : ℕ) :
    ∀ k ≤ n, iteratedDeriv k (fun x => ∑ i ∈ range (n + 1), b i * x ^ i) 0 = k.factorial * b k := by
  intro k hk
  have h := polyA_coeff b n 0 k hk
  have e : polyA b n 0 = fun x => ∑ i ∈ range (n + 1), b i * x ^ i := by
    funext x; simp [polyA]
  rw [e] at h
  rw [h]; field_simp

/-- `P_{n,a}⁽ᵏ⁾(a) = f⁽ᵏ⁾(a)` for `0 ≤ k ≤ n`. -/
theorem taylor_iteratedDeriv (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) :
    ∀ k ≤ n, iteratedDeriv k (taylor F n a) a = F k a := by
  intro k hk
  have h := polyA_coeff (fun k => F k a / k.factorial) n a k hk
  rw [← taylor_eq_polyA] at h
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp at h
  linarith

/-- The Taylor polynomial is the only polynomial of degree `≤ n` in `(x - a)` whose
derivatives at `a` of orders `0, …, n` are those of `f`. -/
theorem taylor_unique (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) (b : ℕ → ℝ)
    (h : ∀ k ≤ n, iteratedDeriv k (polyA b n a) a = F k a) : polyA b n a = taylor F n a := by
  funext x
  simp only [taylor, polyA]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [polyA_coeff b n a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-! ## Taylor polynomials with alternating zero coefficients -/

theorem taylor_odd {F : ℕ → ℝ → ℝ} {a : ℝ} {c : ℕ → ℝ} (he : ∀ i, F (2 * i) a = 0)
    (ho : ∀ i, F (2 * i + 1) a = c i) (n : ℕ) (x : ℝ) :
    taylor F (2 * n + 1) a x =
      ∑ i ∈ range (n + 1), c i * (x - a) ^ (2 * i + 1) / (2 * i + 1).factorial := by
  induction n with
  | zero =>
    rw [show 2 * 0 + 1 = 0 + 1 from rfl, taylor_succ, taylor_zero]
    have h0 := he 0; have h1 := ho 0
    simp only [mul_zero, zero_add] at h0 h1
    rw [h0, h1]; simp
  | succ n ih =>
    have e1 : F (2 * n + 1 + 1) a = 0 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]; exact he _
    have e2 : F (2 * n + 1 + 1 + 1) a = c (n + 1) := by
      rw [show 2 * n + 1 + 1 + 1 = 2 * (n + 1) + 1 by ring]; exact ho _
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, taylor_succ, taylor_succ, ih, e1, e2,
      Finset.sum_range_succ _ (n + 1)]
    simp only [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
    ring

theorem taylor_even {F : ℕ → ℝ → ℝ} {a : ℝ} {c : ℕ → ℝ} (he : ∀ i, F (2 * i) a = c i)
    (ho : ∀ i, F (2 * i + 1) a = 0) (n : ℕ) (x : ℝ) :
    taylor F (2 * n) a x = ∑ i ∈ range (n + 1), c i * (x - a) ^ (2 * i) / (2 * i).factorial := by
  induction n with
  | zero =>
    have h0 := he 0
    simp only [mul_zero] at h0
    simp [taylor_zero, h0]
  | succ n ih =>
    have e1 : F (2 * n + 1) a = 0 := ho n
    have e2 : F (2 * n + 1 + 1) a = c (n + 1) := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]; exact he _
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, taylor_succ, taylor_succ, ih, e1, e2,
      Finset.sum_range_succ _ (n + 1)]
    simp only [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    ring

/-! ## The Taylor polynomials of `sin`, `cos`, `exp`, `log` -/

/-- `sin⁽ᵏ⁾(x) = sin(x + kπ/2)`. -/
noncomputable def sinD (k : ℕ) (x : ℝ) : ℝ := Real.sin (x + k * (π / 2))

/-- `cos⁽ᵏ⁾(x) = cos(x + kπ/2)`. -/
noncomputable def cosD (k : ℕ) (x : ℝ) : ℝ := Real.cos (x + k * (π / 2))

/-- `exp⁽ᵏ⁾ = exp`. -/
noncomputable def expD (_k : ℕ) (x : ℝ) : ℝ := Real.exp x

theorem sinD_zero : sinD 0 = Real.sin := by funext x; simp [sinD]
theorem cosD_zero : cosD 0 = Real.cos := by funext x; simp [cosD]

theorem sinD_deriv : DerivSeq sinD := by
  intro k x
  apply Bridge.of_hasDerivAt
  have h := ((hasDerivAt_id' x).add_const ((k : ℝ) * (π / 2))).sin
  have e : sinD (k + 1) x = Real.cos (x + k * (π / 2)) * 1 := by
    show Real.sin (x + ((k + 1 : ℕ) : ℝ) * (π / 2)) = _
    push_cast
    rw [show x + ((k : ℝ) + 1) * (π / 2) = (x + k * (π / 2)) + π / 2 by ring,
      Real.sin_add_pi_div_two, mul_one]
  rw [e]; exact h

theorem cosD_deriv : DerivSeq cosD := by
  intro k x
  apply Bridge.of_hasDerivAt
  have h := ((hasDerivAt_id' x).add_const ((k : ℝ) * (π / 2))).cos
  have e : cosD (k + 1) x = -Real.sin (x + k * (π / 2)) * 1 := by
    show Real.cos (x + ((k + 1 : ℕ) : ℝ) * (π / 2)) = _
    push_cast
    rw [show x + ((k : ℝ) + 1) * (π / 2) = (x + k * (π / 2)) + π / 2 by ring,
      Real.cos_add_pi_div_two, mul_one]
  rw [e]; exact h

theorem expD_deriv : DerivSeq expD := fun k x => Bridge.of_hasDerivAt (Real.hasDerivAt_exp x)

theorem sinD_even (i : ℕ) : sinD (2 * i) 0 = 0 := by
  simp only [sinD, zero_add]; push_cast
  rw [show (2 * (i : ℝ)) * (π / 2) = i * π by ring, Real.sin_nat_mul_pi]

theorem sinD_odd (i : ℕ) : sinD (2 * i + 1) 0 = (-1) ^ i := by
  simp only [sinD, zero_add]; push_cast
  rw [show (2 * (i : ℝ) + 1) * (π / 2) = i * π + π / 2 by ring, Real.sin_add_pi_div_two,
    Real.cos_nat_mul_pi]

theorem cosD_even (i : ℕ) : cosD (2 * i) 0 = (-1) ^ i := by
  simp only [cosD, zero_add]; push_cast
  rw [show (2 * (i : ℝ)) * (π / 2) = i * π by ring, Real.cos_nat_mul_pi]

theorem cosD_odd (i : ℕ) : cosD (2 * i + 1) 0 = 0 := by
  simp only [cosD, zero_add]; push_cast
  rw [show (2 * (i : ℝ) + 1) * (π / 2) = i * π + π / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_nat_mul_pi, neg_zero]

/-- The derivatives of `sin` at `0` are `0, 1, 0, -1, …`, and
`P_{2n+1,0}(x) = x - x³/3! + x⁵/5! - ⋯ + (-1)ⁿ x²ⁿ⁺¹/(2n+1)!`. -/
theorem taylor_sin (n : ℕ) (x : ℝ) :
    taylor sinD (2 * n + 1) 0 x =
      ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial := by
  (rw [taylor_odd sinD_even sinD_odd]) <;> simp

/-- For `sin`, `P_{2n+1,0} = P_{2n+2,0}`. -/
theorem taylor_sin_even (n : ℕ) (x : ℝ) : taylor sinD (2 * n + 2) 0 x = taylor sinD (2 * n + 1) 0 x := by
  rw [show 2 * n + 2 = 2 * n + 1 + 1 by ring, taylor_succ,
    show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sinD_even]
  simp

/-- `P_{2n,0}(x) = 1 - x²/2! + x⁴/4! - ⋯ + (-1)ⁿ x²ⁿ/(2n)!` for `cos`. -/
theorem taylor_cos (n : ℕ) (x : ℝ) :
    taylor cosD (2 * n) 0 x = ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i).factorial := by
  (rw [taylor_even cosD_even cosD_odd]) <;> simp

theorem taylor_cos_odd (n : ℕ) (x : ℝ) : taylor cosD (2 * n + 1) 0 x = taylor cosD (2 * n) 0 x := by
  rw [taylor_succ, cosD_odd]; simp

/-- `P_{n,0}(x) = 1 + x + x²/2! + ⋯ + xⁿ/n!` for `exp`. -/
theorem taylor_exp (n : ℕ) (x : ℝ) :
    taylor expD n 0 x = ∑ k ∈ range (n + 1), x ^ k / k.factorial := by
  simp only [taylor, expD, Real.exp_zero, sub_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The derivative sequence of `log`: `log⁽ᵏ⁾(x) = (-1)ᵏ⁻¹(k-1)!/xᵏ` for `k ≥ 1`. -/
noncomputable def logD : ℕ → ℝ → ℝ
  | 0 => Real.log
  | k + 1 => fun x => (-1) ^ k * k.factorial / x ^ (k + 1)

theorem logD_deriv (k : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAtPoint (logD k) x (logD (k + 1) x) := by
  apply Bridge.of_hasDerivAt
  cases k with
  | zero => simpa [logD] using Real.hasDerivAt_log hx
  | succ k =>
    have e : logD (k + 1) = fun y => (-1) ^ k * (k.factorial : ℝ) * (y ^ (k + 1))⁻¹ := by
      funext y; simp only [logD, div_eq_mul_inv]
    rw [e]
    have h := ((hasDerivAt_pow (k + 1) x).inv (pow_ne_zero _ hx)).const_mul
      ((-1) ^ k * (k.factorial : ℝ))
    have e2 : logD (k + 1 + 1) x = (-1) ^ k * (k.factorial : ℝ) *
        (-(((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1)) / (x ^ (k + 1)) ^ 2) := by
      show (-1) ^ (k + 1) * ((k + 1).factorial : ℝ) / x ^ (k + 1 + 1) = _
      rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
      first | (field_simp; ring) | field_simp
    rw [e2]; exact h

theorem logD_one (k : ℕ) : logD (k + 1) 1 = (-1) ^ k * k.factorial := by simp [logD]

/-- `P_{n,1}(x) = (x-1) - (x-1)²/2 + ⋯ + (-1)ⁿ⁻¹(x-1)ⁿ/n` for `log`. -/
theorem taylor_log (n : ℕ) (x : ℝ) :
    taylor logD n 1 x = ∑ k ∈ range n, (-1) ^ k * (x - 1) ^ (k + 1) / (k + 1) := by
  rw [taylor, Finset.sum_range_succ']
  have h0 : logD 0 1 = 0 := by simp [logD]
  rw [h0, zero_div, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [logD_one, Nat.factorial_succ]; push_cast
  first | (field_simp; ring) | field_simp

/-- The derivative sequence of `f(x) = log(1 + x)`: `f⁽ᵏ⁾(x) = log⁽ᵏ⁾(1 + x)`. -/
noncomputable def log1pD (k : ℕ) (x : ℝ) : ℝ := logD k (1 + x)

theorem log1pD_deriv (k : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAtPoint (log1pD k) x (log1pD (k + 1) x) := by
  apply Bridge.of_hasDerivAt
  have h1 := Bridge.to_hasDerivAt (logD_deriv k (x := 1 + x) (by linarith))
  have h := h1.comp x ((hasDerivAt_id' x).const_add 1)
  show HasDerivAt (fun y => logD k (1 + y)) (logD (k + 1) (1 + x)) x
  simpa [Function.comp_def] using h

/-- `P_{n,0}(x) = x - x²/2 + x³/3 - ⋯ + (-1)ⁿ⁻¹xⁿ/n` for `log(1 + x)`. -/
theorem taylor_log1p (n : ℕ) (x : ℝ) :
    taylor log1pD n 0 x = ∑ k ∈ range n, (-1) ^ k * x ^ (k + 1) / (k + 1) := by
  have : taylor log1pD n 0 x = taylor logD n 1 (1 + x) := by
    simp [taylor, log1pD]
  rw [this, taylor_log]
  simp

/-! ## The limits for `eˣ` -/

/-- `lim_{x→0} (eˣ - 1 - x)/x = 0`. -/
theorem exp_limit1 : ApproachesLimit (fun x => (Real.exp x - 1 - x) / x) 0 0 := by
  have h := Chapter20.theorem1 0 expD 0 1 one_pos (fun k hk => absurd hk (by omega)) (expD_deriv 0 0)
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => ?_) h
  simp only [taylor_succ, taylor_zero, expD]
  simp
  ring

/-- `lim_{x→0} (eˣ - 1 - x - x²/2)/x² = 0`. -/
theorem exp_limit3 : ApproachesLimit (fun x => (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 2) 0 0 := by
  have h := Chapter20.theorem1 1 expD 0 1 one_pos (fun k hk x _ => expD_deriv k x) (expD_deriv 1 0)
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => ?_) h
  simp only [taylor_succ, taylor_zero, expD]
  simp
  ring

/-- `lim_{x→0} (eˣ - 1 - x)/x² = 1/2`: `f - P_{1,0}` does not become small compared to `x²`. -/
theorem exp_limit2 : ApproachesLimit (fun x => (Real.exp x - 1 - x) / x ^ 2) 0 (1 / 2) := by
  have h2 := Chapter05.theorem2_add exp_limit3 (Chapter05.const_approaches (1 / 2) 0)
  rw [zero_add] at h2
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x hx _ => ?_) h2
  have hx0 : x ≠ 0 := by rw [sub_zero] at hx; exact abs_pos.mp hx
  show (Real.exp x - 1 - x - x ^ 2 / 2) / x ^ 2 + 1 / 2 = (Real.exp x - 1 - x) / x ^ 2
  field_simp
  ring

/-! ## Functions all of whose derivatives vanish at `0` -/

open Chapter18 in
theorem flat_eq_glue : flat = fun x => expNegInvGlue (x ^ 2) := by
  funext x
  simp only [flat, expNegInvGlue, expS_eq]
  by_cases hx : x = 0
  · simp [hx]
  · have hx2 : ¬ x ^ 2 ≤ 0 := not_le.mpr (by positivity)
    rw [if_neg hx, if_neg hx2]
    congr 1; field_simp

open Chapter18 in
/-- `f(x) = e^{-1/x²}` (`f(0) = 0`) has derivatives of all orders. -/
theorem flat_smooth : Smooth flat := by
  intro n
  rw [flat_eq_glue]
  exact (contDiff_infty.mp expNegInvGlue.contDiff n).comp (contDiff_id.pow 2)

open Chapter18 in
/-- `f(x)/xᵐ → 0` as `x → 0`, for every `m`. -/
theorem flat_div_pow (m : ℕ) : ApproachesLimit (fun x => flat x / x ^ m) 0 0 := by
  intro ε hε
  set C : ℝ := ((m + 1 : ℕ) : ℝ) ^ (m + 1)
  have hC : 0 < C := by positivity
  refine ⟨min 1 (ε / C), by positivity, fun x h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  have hx : x ≠ 0 := abs_pos.mp h0
  have hs := flat_small hx (k := m + 1) (Nat.succ_pos m)
  have hf : flat x = expS (-1 / x ^ 2) := by simp [flat, hx]
  show |flat x / x ^ m - 0| < ε
  rw [sub_zero, hf, abs_div, abs_of_pos (expS_pos _), abs_pow]
  have hxm : 0 < |x| ^ m := pow_pos h0 m
  rw [div_lt_iff₀ hxm]
  have hx1 : |x| < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hxe : |x| < ε / C := lt_of_lt_of_le h1 (min_le_right _ _)
  have e : x ^ (2 * (m + 1)) = |x| ^ m * |x| ^ (m + 2) := by
    rw [← pow_add, show m + (m + 2) = 2 * (m + 1) by ring, pow_mul, pow_mul, sq_abs]
  have hk : |x| ^ (m + 2) ≤ |x| := pow_le_of_le_one (abs_nonneg x) hx1.le (by omega)
  have hCx : C * |x| < ε := by rw [lt_div_iff₀ hC] at hxe; linarith
  calc expS (-1 / x ^ 2) < C * x ^ (2 * (m + 1)) := hs
    _ = C * |x| ^ m * |x| ^ (m + 2) := by rw [e]; ring
    _ ≤ C * |x| ^ m * |x| := by gcongr
    _ = (C * |x|) * |x| ^ m := by ring
    _ < ε * |x| ^ m := mul_lt_mul_of_pos_right hCx hxm

open Chapter18 in
/-- **`f⁽ᵏ⁾(0) = 0` for all `k`**, for `f(x) = e^{-1/x²}`: the polynomial `0` equals `f` up
to every order at `0`, so by the Corollary all Taylor coefficients vanish. -/
theorem flat_iteratedDeriv_zero (k : ℕ) : iteratedDeriv k flat 0 = 0 := by
  have h := corollary_smooth flat_smooth (a := 0) (m := k) (fun _ => 0)
    (Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => by simp [polyA]) (flat_div_pow (k + 1)))
    k (by omega)
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  exact (div_eq_zero_iff.mp h.symm).resolve_right hf

open Chapter18 in
theorem flat_pos {x : ℝ} (hx : x ≠ 0) : 0 < flat x := by simp [flat, hx, expS_pos]

open Chapter18 in
theorem flat_zero : flat 0 = 0 := by simp [flat]

open Chapter18 in
/-- `f` has a minimum at `0`. -/
theorem flat_min : Chapter11.IsLocalMinPoint flat univ 0 := by
  refine ⟨1, one_pos, ⟨trivial, by norm_num, by norm_num⟩, fun y _ => ?_⟩
  rw [flat_zero]
  by_cases hy : y = 0
  · rw [hy, flat_zero]
  · exact (flat_pos hy).le

open Chapter18 in
/-- Theorem 2 gives no information about `f` at `0`: no derivative is nonzero there. -/
theorem flat_theorem2_inapplicable : ¬ ∃ k, iteratedDeriv k flat 0 ≠ 0 :=
  fun ⟨k, hk⟩ => hk (flat_iteratedDeriv_zero k)

open Chapter18 in
/-- `-f` has all derivatives `0` at `0` and a maximum there. -/
theorem negflat_max :
    DerivSeq (fun k x => -iteratedDeriv k flat x) ∧ (∀ k, -iteratedDeriv k flat 0 = 0) ∧
      Chapter11.IsLocalMaxPoint (fun x => -flat x) univ 0 := by
  refine ⟨fun k x => Chapter10.neg_deriv (derivSeq_iteratedDeriv flat_smooth k x),
    fun k => by simp [flat_iteratedDeriv_zero], 1, one_pos,
    ⟨trivial, by norm_num, by norm_num⟩, fun y _ => ?_⟩
  simp only [flat_zero, neg_zero, Left.neg_nonpos_iff]
  by_cases hy : y = 0
  · rw [hy, flat_zero]
  · exact (flat_pos hy).le

open Chapter18 in
/-- The function `e^{-1/x²}` for `x > 0`, `0` at `0`, `-e^{-1/x²}` for `x < 0`. -/
noncomputable def sflat (x : ℝ) : ℝ := if 0 < x then flat x else -flat x

open Chapter18 in
/-- Its derivative sequence. -/
noncomputable def sflatD (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then iteratedDeriv k flat x else -iteratedDeriv k flat x

theorem sflatD_zero_fn : sflatD 0 = sflat := by funext x; simp [sflatD, sflat]

theorem sflatD_at_zero (k : ℕ) : sflatD k 0 = 0 := by simp [sflatD, flat_iteratedDeriv_zero]

open Chapter18 in
theorem sflatD_deriv : DerivSeq sflatD := by
  intro k x
  have hF := derivSeq_iteratedDeriv flat_smooth
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply Bridge.of_hasDerivAt
    have h := (Bridge.to_hasDerivAt (hF k x)).neg
    have hev : sflatD k =ᶠ[nhds x] fun y => -iteratedDeriv k flat y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [sflatD, not_lt.mpr (le_of_lt (show y < 0 from hy))]
    rw [show sflatD (k + 1) x = -iteratedDeriv (k + 1) flat x by simp [sflatD, not_lt.mpr hx.le]]
    exact h.congr_of_eventuallyEq hev
  · rw [sflatD_at_zero]
    have h0 := hF k 0
    intro ε hε
    obtain ⟨δ, hδ, hh⟩ := h0 ε hε
    refine ⟨δ, hδ, fun h h1 h2 => ?_⟩
    have := hh h h1 h2
    simp only [zero_add, flat_iteratedDeriv_zero, sub_zero] at this
    show |(sflatD k (0 + h) - sflatD k 0) / h - 0| < ε
    rw [zero_add, sflatD_at_zero, sub_zero, sub_zero]
    simp only [sflatD]
    split_ifs
    · exact this
    · rw [neg_div, abs_neg]; exact this
  · apply Bridge.of_hasDerivAt
    have h := Bridge.to_hasDerivAt (hF k x)
    have hev : sflatD k =ᶠ[nhds x] fun y => iteratedDeriv k flat y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [sflatD, show (0:ℝ) < y from hy]
    rw [show sflatD (k + 1) x = iteratedDeriv (k + 1) flat x by simp [sflatD, hx]]
    exact h.congr_of_eventuallyEq hev

open Chapter18 in
/-- All derivatives of this function vanish at `0`, but it has neither a local minimum nor
a local maximum there. -/
theorem sflat_not_extremum : (∀ k, sflatD k 0 = 0) ∧
    ¬ Chapter11.IsLocalMinPoint sflat univ 0 ∧ ¬ Chapter11.IsLocalMaxPoint sflat univ 0 := by
  have h0 : sflat 0 = 0 := by simp [sflat, flat_zero]
  refine ⟨sflatD_at_zero, ?_, ?_⟩
  · rintro ⟨δ, hδ, _, hmin⟩
    have := hmin (-(δ / 2)) ⟨trivial, by linarith, by linarith⟩
    rw [h0] at this
    have hn : sflat (-(δ / 2)) = -flat (-(δ / 2)) := by
      simp [sflat, show ¬ (0:ℝ) < -(δ / 2) by linarith]
    rw [hn] at this
    have := flat_pos (show -(δ / 2) ≠ 0 by linarith)
    linarith
  · rintro ⟨δ, hδ, _, hmax⟩
    have := hmax (δ / 2) ⟨trivial, by linarith, by linarith⟩
    rw [h0] at this
    have hn : sflat (δ / 2) = flat (δ / 2) := by simp [sflat, show (0:ℝ) < δ / 2 by linarith]
    rw [hn] at this
    have := flat_pos (show δ / 2 ≠ 0 by linarith)
    linarith

open Chapter18 in
/-- The Taylor polynomials of `e^{-1/x²}` at `0` are all `0`, so `R_{n,0} = f`. -/
theorem flat_taylor (n : ℕ) (x : ℝ) :
    taylor (fun k => iteratedDeriv k flat) n 0 x = 0 ∧
      remainder (fun k => iteratedDeriv k flat) n 0 x = flat x := by
  have h : taylor (fun k => iteratedDeriv k flat) n 0 x = 0 := by
    simp [taylor, flat_iteratedDeriv_zero]
  refine ⟨h, ?_⟩
  simp [remainder, h]

/-! ## arctan -/

theorem geom_alt (n : ℕ) (t : ℝ) :
    (1 + t ^ 2) * ∑ i ∈ range (n + 1), (-1) ^ i * t ^ (2 * i) = 1 - (-1) ^ (n + 1) * t ^ (2 * n + 2) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- `1/(1+t²) = 1 - t² + t⁴ - ⋯ + (-1)ⁿt²ⁿ + (-1)ⁿ⁺¹t²ⁿ⁺²/(1+t²)`. -/
theorem arctan_div_identity (n : ℕ) (t : ℝ) :
    1 / (1 + t ^ 2) = ∑ i ∈ range (n + 1), (-1) ^ i * t ^ (2 * i) +
      (-1) ^ (n + 1) * t ^ (2 * n + 2) / (1 + t ^ 2) := by
  have hne : (1 + t ^ 2) ≠ 0 := by positivity
  have hS : ∑ i ∈ range (n + 1), (-1) ^ i * t ^ (2 * i) =
      (1 - (-1) ^ (n + 1) * t ^ (2 * n + 2)) / (1 + t ^ 2) := by
    rw [eq_div_iff hne, mul_comm]; exact geom_alt n t
  rw [hS, ← add_div, sub_add_cancel]

theorem cont_arctan_rem (n : ℕ) : Continuous (fun t : ℝ => t ^ (2 * n + 2) / (1 + t ^ 2)) :=
  (continuous_pow _).div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)

/-- `∫₀ˣ ∑ cᵢ tᵏⁱ` of a polynomial, by Mathlib. -/
theorem integral_poly_sum (n : ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) (x : ℝ) :
    ∫ t in (0:ℝ)..x, ∑ i ∈ range n, c i * t ^ e i =
      ∑ i ∈ range n, c i * x ^ (e i + 1) / (e i + 1) := by
  rw [intervalIntegral.integral_finset_sum (fun i _ => by
    exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, _root_.integral_pow]
  simp [mul_div_assoc]

/-- `arctan x = x - x³/3 + ⋯ + (-1)ⁿx²ⁿ⁺¹/(2n+1) + (-1)ⁿ⁺¹∫₀ˣ t²ⁿ⁺²/(1+t²) dt`. -/
theorem arctan_integral (n : ℕ) (x : ℝ) :
    Real.arctan x = ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1) +
      (-1) ^ (n + 1) * integral (fun t => t ^ (2 * n + 2) / (1 + t ^ 2)) 0 x := by
  rw [sint_eq (cont_arctan_rem n)]
  have h1 : ∫ t in (0:ℝ)..x, 1 / (1 + t ^ 2) = Real.arctan x := by
    rw [integral_one_div_one_add_sq]; simp
  have h2 : ∫ t in (0:ℝ)..x, 1 / (1 + t ^ 2) = ∫ t in (0:ℝ)..x,
      (∑ i ∈ range (n + 1), (-1) ^ i * t ^ (2 * i) +
        (-1) ^ (n + 1) * (t ^ (2 * n + 2) / (1 + t ^ 2))) := by
    congr 1; funext t; rw [arctan_div_identity n t]; ring
  have hA : IntervalIntegrable (fun t : ℝ => ∑ i ∈ range (n + 1), (-1:ℝ) ^ i * t ^ (2 * i)) volume 0 x :=
    (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t : ℝ => (-1:ℝ) ^ (n + 1) * (t ^ (2 * n + 2) / (1 + t ^ 2))) volume 0 x :=
    (continuous_const.mul (cont_arctan_rem n)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul,
    integral_poly_sum (n + 1) (fun i => (-1) ^ i) (fun i => 2 * i) x] at h2
  rw [← h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  try dsimp only
  push_cast; ring

theorem integral_arctan_rem_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ t in (0:ℝ)..x, t ^ (2 * n + 2) / (1 + t ^ 2) :=
  intervalIntegral.integral_nonneg hx
    (fun t _ => div_nonneg (Even.pow_nonneg ⟨n + 1, by ring⟩ t) (by positivity))

/-- For an even integrand, `|∫₀ˣ g| = |∫₀^{|x|} g|`. -/
theorem abs_integral_even {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ t, g (-t) = g t) (x : ℝ) :
    |∫ t in (0:ℝ)..x, g t| = |∫ t in (0:ℝ)..|x|, g t| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]
    have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := x) g
    simp only [he, neg_zero] at h
    rw [h, intervalIntegral.integral_symm, abs_neg]

/-- `|∫₀ˣ t²ⁿ⁺²/(1+t²) dt| ≤ |∫₀ˣ t²ⁿ⁺² dt| = |x|²ⁿ⁺³/(2n+3)`. -/
theorem arctan_rem_bound (n : ℕ) (x : ℝ) :
    |integral (fun t => t ^ (2 * n + 2) / (1 + t ^ 2)) 0 x| ≤ |x| ^ (2 * n + 3) / (2 * n + 3) := by
  rw [sint_eq (cont_arctan_rem n), abs_integral_even (cont_arctan_rem n) (fun t => by
    rw [show (-t) ^ (2 * n + 2) = t ^ (2 * n + 2) from Even.neg_pow ⟨n + 1, by ring⟩ t, neg_sq])]
  have hx : 0 ≤ |x| := abs_nonneg x
  rw [abs_of_nonneg (integral_arctan_rem_nonneg n hx)]
  have hle := intervalIntegral.integral_mono_on (μ := volume) hx ((cont_arctan_rem n).intervalIntegrable _ _)
    ((continuous_pow (2 * n + 2)).intervalIntegrable _ _)
    (fun t ht => div_le_self (Even.pow_nonneg ⟨n + 1, by ring⟩ t) (by nlinarith [sq_nonneg t]))
  rw [_root_.integral_pow] at hle
  refine hle.trans (le_of_eq ?_)
  simp; push_cast; ring

/-- `|arctan x - P_{2n+1,0}(x)| ≤ |x|²ⁿ⁺³/(2n+3)`. -/
theorem arctan_error (n : ℕ) (x : ℝ) :
    |Real.arctan x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)| ≤
      |x| ^ (2 * n + 3) / (2 * n + 3) := by
  rw [arctan_integral n x, add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact arctan_rem_bound n x

/-- `π/4 = arctan 1 = 1 - 1/3 + 1/5 - ⋯ + (-1)ⁿ/(2n+1) + R` with `|R| ≤ 1/(2n+3)`. -/
theorem pi_div_four_series (n : ℕ) :
    |π / 4 - ∑ i ∈ range (n + 1), (-1) ^ i / (2 * i + 1 : ℝ)| ≤ 1 / (2 * n + 3) := by
  have h := arctan_error n 1
  simp only [Real.arctan_one, one_pow, mul_one, abs_one] at h
  exact h

/-- To make this bound `< 10⁻⁴` one needs `n > (10⁴ - 3)/2`. -/
theorem pi_div_four_bound_needs (n : ℕ) :
    1 / (2 * n + 3 : ℝ) < 1 / 10 ^ 4 ↔ ((10 : ℝ) ^ 4 - 3) / 2 < n := by
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- The coefficients `x - x³/3 + x⁵/5 - ⋯` as a sequence indexed by the power. -/
noncomputable def arctanCoeff (k : ℕ) : ℝ := if k % 2 = 1 then (-1) ^ (k / 2) / k else 0

theorem sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (2 * n), g k = ∑ i ∈ range n, (g (2 * i) + g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem polyA_arctan (n : ℕ) (x : ℝ) :
    polyA arctanCoeff (2 * n + 1) 0 x =
      ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1) := by
  rw [polyA, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sum_range_two_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [arctanCoeff, show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega,
    show (2 * i + 1) / 2 = i by omega, sub_zero]
  simp; push_cast; ring

theorem arctan_smooth : Smooth Real.arctan := fun n => Real.contDiff_arctan

/-- By the Corollary, `x - x³/3 + ⋯` is the Taylor polynomial of `arctan`: its
coefficients are `arctan⁽ᵏ⁾(0)/k!`. -/
theorem arctan_coeff (n : ℕ) :
    ∀ k ≤ 2 * n + 1, arctanCoeff k = iteratedDeriv k Real.arctan 0 / k.factorial := by
  refine corollary_smooth arctan_smooth arctanCoeff (equalUpTo_of_bound (C := 1) one_pos fun x hx => ?_)
  rw [sub_zero] at hx ⊢
  rw [polyA_arctan]
  refine (arctan_error n x).trans ?_
  rw [one_mul, show 2 * n + 1 + 1 = 2 * n + 2 by ring]
  have h1 : |x| ^ (2 * n + 3) ≤ |x| ^ (2 * n + 2) :=
    pow_le_pow_of_le_one (abs_nonneg x) hx.le (by omega)
  have h3 : (1 : ℝ) ≤ 2 * n + 3 := by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith
  calc |x| ^ (2 * n + 3) / (2 * n + 3) ≤ |x| ^ (2 * n + 3) := div_le_self (by positivity) h3
    _ ≤ |x| ^ (2 * n + 2) := h1

/-- The Taylor polynomial of degree `2n+1` for `arctan` at `0` is
`x - x³/3 + x⁵/5 - ⋯ + (-1)ⁿx²ⁿ⁺¹/(2n+1)`. -/
theorem taylor_arctan (n : ℕ) (x : ℝ) :
    taylor (fun k => iteratedDeriv k Real.arctan) (2 * n + 1) 0 x =
      ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1) := by
  rw [← polyA_arctan, taylor_eq_polyA, polyA, polyA]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [arctan_coeff n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- `arctan⁽²ˡ⁾(0) = 0`. -/
theorem arctan_deriv_even (l : ℕ) : iteratedDeriv (2 * l) Real.arctan 0 = 0 := by
  have h := arctan_coeff l (2 * l) (by omega)
  simp only [arctanCoeff, show 2 * l % 2 = 0 by omega] at h
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  simp at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right hf

/-- `arctan⁽²ˡ⁺¹⁾(0) = (-1)ˡ(2l)!`. -/
theorem arctan_deriv_odd (l : ℕ) :
    iteratedDeriv (2 * l + 1) Real.arctan 0 = (-1) ^ l * (2 * l).factorial := by
  have h := arctan_coeff l (2 * l + 1) le_rfl
  simp only [arctanCoeff, show (2 * l + 1) % 2 = 1 by omega, show (2 * l + 1) / 2 = l by omega,
    if_true] at h
  rw [Nat.factorial_succ] at h
  push_cast at h
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  field_simp at h
  linarith

/-- For `|x| ≥ 1` the remainder for `arctan` is large:
`|∫₀ˣ t²ⁿ⁺²/(1+t²) dt| ≥ |x|²ⁿ⁺¹/(4n+6)`. -/
theorem arctan_rem_lower (n : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |x| ^ (2 * n + 1) / (4 * n + 6) ≤ |integral (fun t => t ^ (2 * n + 2) / (1 + t ^ 2)) 0 x| := by
  rw [sint_eq (cont_arctan_rem n), abs_integral_even (cont_arctan_rem n) (fun t => by
    rw [show (-t) ^ (2 * n + 2) = t ^ (2 * n + 2) from Even.neg_pow ⟨n + 1, by ring⟩ t, neg_sq])]
  set y := |x|
  have hy : 0 ≤ y := by positivity
  rw [abs_of_nonneg (integral_arctan_rem_nonneg n hy)]
  have hy2 : 0 < 2 * y ^ 2 := by positivity
  have hle := intervalIntegral.integral_mono_on (μ := volume) hy
    (((continuous_pow (2 * n + 2)).div_const (2 * y ^ 2)).intervalIntegrable _ _)
    ((cont_arctan_rem n).intervalIntegrable _ _)
    (fun t ht => by
      have hp : 0 ≤ t ^ (2 * n + 2) := Even.pow_nonneg ⟨n + 1, by ring⟩ t
      apply div_le_div_of_nonneg_left hp (by positivity)
      nlinarith [ht.1, ht.2])
  rw [intervalIntegral.integral_div, _root_.integral_pow] at hle
  refine le_trans (le_of_eq ?_) hle
  have hy0 : y ≠ 0 := by positivity
  simp
  field_simp
  push_cast
  ring

/-! ## log(1 + x) -/

theorem geom_alt' (n : ℕ) (t : ℝ) :
    (1 + t) * ∑ k ∈ range n, (-1) ^ k * t ^ k = 1 - (-1) ^ n * t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- `1/(1+t) = 1 - t + t² - ⋯ + (-1)ⁿ⁻¹tⁿ⁻¹ + (-1)ⁿtⁿ/(1+t)`. -/
theorem log_div_identity (n : ℕ) {t : ℝ} (ht : 1 + t ≠ 0) :
    1 / (1 + t) = ∑ k ∈ range n, (-1) ^ k * t ^ k + (-1) ^ n * t ^ n / (1 + t) := by
  have hS : ∑ k ∈ range n, (-1) ^ k * t ^ k = (1 - (-1) ^ n * t ^ n) / (1 + t) := by
    rw [eq_div_iff ht, mul_comm]; exact geom_alt' n t
  rw [hS, ← add_div, sub_add_cancel]

theorem cont_log_rem (n : ℕ) {x : ℝ} (hx : -1 < x) :
    ∀ t ∈ uIcc 0 x, ContinuousAt (fun t : ℝ => t ^ n / (1 + t)) t := by
  intro t ht
  have : -1 < t := by
    rcases le_total 0 x with h | h
    · rw [uIcc_of_le h] at ht; linarith [ht.1]
    · rw [uIcc_of_ge h] at ht; linarith [ht.1]
  exact ((continuous_pow n).continuousAt).div (continuousAt_const.add continuousAt_id) (by linarith)

theorem mem_uIcc_gt {x t : ℝ} (hx : -1 < x) (ht : t ∈ uIcc 0 x) : -1 < t := by
  rcases le_total 0 x with h | h
  · rw [uIcc_of_le h] at ht; linarith [ht.1]
  · rw [uIcc_of_ge h] at ht; linarith [ht.1]

/-- `log(1+x) = x - x²/2 + ⋯ + (-1)ⁿ⁻¹xⁿ/n + (-1)ⁿ∫₀ˣ tⁿ/(1+t) dt` for `x > -1`. -/
theorem log_integral (n : ℕ) {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) = ∑ k ∈ range n, (-1) ^ k * x ^ (k + 1) / (k + 1) +
      (-1) ^ n * integral (fun t => t ^ n / (1 + t)) 0 x := by
  rw [sint_eq_on (cont_log_rem n hx)]
  have hc1 : ∀ t ∈ uIcc 0 x, ContinuousAt (fun t : ℝ => 1 / (1 + t)) t := fun t ht =>
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith [mem_uIcc_gt hx ht])
  have h1 : ∫ t in (0:ℝ)..x, 1 / (1 + t) = Real.log (1 + x) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (1 + t))
      (fun t ht => by
        have h := ((hasDerivAt_id' t).const_add 1).log (by linarith [mem_uIcc_gt hx ht])
        simpa [one_div] using h)
      (ContinuousOn.intervalIntegrable fun t ht => (hc1 t ht).continuousWithinAt)]
    simp
  have h2 : ∫ t in (0:ℝ)..x, 1 / (1 + t) = ∫ t in (0:ℝ)..x,
      (∑ k ∈ range n, (-1) ^ k * t ^ k + (-1) ^ n * (t ^ n / (1 + t))) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [log_div_identity n (by linarith [mem_uIcc_gt hx ht])]; ring
  have hA : IntervalIntegrable (fun t : ℝ => ∑ k ∈ range n, (-1:ℝ) ^ k * t ^ k) volume 0 x :=
    (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t : ℝ => (-1:ℝ) ^ n * (t ^ n / (1 + t))) volume 0 x :=
    ContinuousOn.intervalIntegrable fun t ht =>
      (continuousAt_const.mul (cont_log_rem n hx t ht)).continuousWithinAt
  rw [intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_const_mul,
    integral_poly_sum n (fun k => (-1) ^ k) (fun k => k) x] at h2
  rw [← h1, h2]

/-- For `x ≥ 0`: `0 ≤ ∫₀ˣ tⁿ/(1+t) dt ≤ ∫₀ˣ tⁿ dt = xⁿ⁺¹/(n+1)`. -/
theorem log_rem_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ integral (fun t => t ^ n / (1 + t)) 0 x ∧
      integral (fun t => t ^ n / (1 + t)) 0 x ≤ x ^ (n + 1) / (n + 1) := by
  rw [sint_eq_on (cont_log_rem n (by linarith))]
  have hint := ContinuousOn.intervalIntegrable (μ := volume)
    fun t ht => (cont_log_rem n (x := x) (by linarith) t ht).continuousWithinAt
  refine ⟨intervalIntegral.integral_nonneg hx fun t ht => div_nonneg (pow_nonneg ht.1 n) (by linarith [ht.1]), ?_⟩
  have hle := intervalIntegral.integral_mono_on (μ := volume) hx hint
    ((continuous_pow n).intervalIntegrable _ _)
    (fun t ht => div_le_self (pow_nonneg ht.1 n) (by linarith [ht.1]))
  rw [_root_.integral_pow] at hle
  refine hle.trans (le_of_eq ?_)
  simp

/-- The remainder estimate for `log(1+x)`, `x ≥ 0`: `|R_{n,0}(x)| ≤ xⁿ⁺¹/(n+1)`. -/
theorem log_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - ∑ k ∈ range n, (-1) ^ k * x ^ (k + 1) / (k + 1)| ≤ x ^ (n + 1) / (n + 1) := by
  rw [log_integral n (by linarith), add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (log_rem_bound n hx).1]
  exact (log_rem_bound n hx).2

/-- For `x ≥ 1` the remainder for `log(1+x)` is large: `∫₀ˣ tⁿ/(1+t) dt ≥ xⁿ/(2n+2)`. -/
theorem log_rem_lower (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ n / (2 * n + 2) ≤ integral (fun t => t ^ n / (1 + t)) 0 x := by
  have hx0 : (0:ℝ) ≤ x := by linarith
  rw [sint_eq_on (cont_log_rem n (by linarith))]
  have hint := ContinuousOn.intervalIntegrable (μ := volume)
    fun t ht => (cont_log_rem n (x := x) (by linarith) t ht).continuousWithinAt
  have hle := intervalIntegral.integral_mono_on (μ := volume) hx0
    (((continuous_pow n).div_const (2 * x)).intervalIntegrable _ _) hint
    (fun t ht => by
      apply div_le_div_of_nonneg_left (pow_nonneg ht.1 n) (by linarith [ht.1])
      linarith [ht.2])
  rw [intervalIntegral.integral_div, _root_.integral_pow] at hle
  refine le_trans (le_of_eq ?_) hle
  have : x ≠ 0 := by linarith
  simp
  field_simp
  ring

/-! ## Estimates for `sin`, `cos`, `exp` -/

theorem sinD_bound (k : ℕ) (t : ℝ) : |sinD k t| ≤ 1 := Real.abs_sin_le_one _
theorem cosD_bound (k : ℕ) (t : ℝ) : |cosD k t| ≤ 1 := Real.abs_cos_le_one _

/-- `|sin x - P_{2n+1,0}(x)| ≤ |x|²ⁿ⁺²/(2n+2)!`. -/
theorem sin_error (n : ℕ) (x : ℝ) :
    |Real.sin x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial| ≤
      |x| ^ (2 * n + 2) / (2 * n + 2).factorial := by
  have h := remainder_bound (F := sinD) (n := 2 * n + 1) (a := 0) (x := x) (M := 1) sinD_deriv.on
    (fun t _ => sinD_bound _ t)
  rw [remainder, taylor_sin, sinD_zero, sub_zero, one_mul] at h
  exact h

/-- Using `P_{2n+1,0} = P_{2n+2,0}`: `|sin x - P_{2n+1,0}(x)| ≤ |x|²ⁿ⁺³/(2n+3)!`. -/
theorem sin_error' (n : ℕ) (x : ℝ) :
    |Real.sin x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial| ≤
      |x| ^ (2 * n + 3) / (2 * n + 3).factorial := by
  have h := remainder_bound (F := sinD) (n := 2 * n + 2) (a := 0) (x := x) (M := 1) sinD_deriv.on
    (fun t _ => sinD_bound _ t)
  rw [remainder, taylor_sin_even, taylor_sin, sinD_zero, sub_zero, one_mul] at h
  exact h

/-- `|cos x - P_{2n,0}(x)| ≤ |x|²ⁿ⁺¹/(2n+1)!`. -/
theorem cos_error (n : ℕ) (x : ℝ) :
    |Real.cos x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i).factorial| ≤
      |x| ^ (2 * n + 1) / (2 * n + 1).factorial := by
  have h := remainder_bound (F := cosD) (n := 2 * n) (a := 0) (x := x) (M := 1) cosD_deriv.on
    (fun t _ => cosD_bound _ t)
  rw [remainder, taylor_cos, cosD_zero, sub_zero, one_mul] at h
  exact h

/-- `|cos x - P_{2n+1,0}(x)| ≤ |x|²ⁿ⁺²/(2n+2)!`. -/
theorem cos_error' (n : ℕ) (x : ℝ) :
    |Real.cos x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i).factorial| ≤
      |x| ^ (2 * n + 2) / (2 * n + 2).factorial := by
  have h := remainder_bound (F := cosD) (n := 2 * n + 1) (a := 0) (x := x) (M := 1) cosD_deriv.on
    (fun t _ => cosD_bound _ t)
  rw [remainder, taylor_cos_odd, taylor_cos, cosD_zero, sub_zero, one_mul] at h
  exact h

/-- The integral form of the remainder for `sin`, and its estimate. -/
theorem sin_integral_remainder (n : ℕ) (x : ℝ) :
    Real.sin x = ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial +
      integral (fun t => sinD (2 * n + 2) t / (2 * n + 1).factorial * (x - t) ^ (2 * n + 1)) 0 x ∧
    |integral (fun t => sinD (2 * n + 2) t / (2 * n + 1).factorial * (x - t) ^ (2 * n + 1)) 0 x| ≤
      |x| ^ (2 * n + 2) / (2 * n + 2).factorial := by
  have h := integral_form (F := sinD) (n := 2 * n + 1) (a := 0) (x := x) sinD_deriv.on
    (fun t _ => Chapter09.theorem1 ⟨_, sinD_deriv _ t⟩)
  have hr : remainder sinD (2 * n + 1) 0 x =
      Real.sin x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial := by
    rw [remainder, taylor_sin, sinD_zero]
  rw [hr] at h
  refine ⟨by rw [← h]; ring, ?_⟩
  rw [← h]; exact sin_error n x

/-- The integral form of the remainder for `cos`, and its estimate. -/
theorem cos_integral_remainder (n : ℕ) (x : ℝ) :
    Real.cos x = ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i).factorial +
      integral (fun t => cosD (2 * n + 1) t / (2 * n).factorial * (x - t) ^ (2 * n)) 0 x ∧
    |integral (fun t => cosD (2 * n + 1) t / (2 * n).factorial * (x - t) ^ (2 * n)) 0 x| ≤
      |x| ^ (2 * n + 1) / (2 * n + 1).factorial := by
  have h := integral_form (F := cosD) (n := 2 * n) (a := 0) (x := x) cosD_deriv.on
    (fun t _ => Chapter09.theorem1 ⟨_, cosD_deriv _ t⟩)
  have hr : remainder cosD (2 * n) 0 x =
      Real.cos x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i).factorial := by
    rw [remainder, taylor_cos, cosD_zero]
  rw [hr] at h
  refine ⟨by rw [← h]; ring, ?_⟩
  rw [← h]; exact cos_error n x

/-- The integral form of the remainder for `exp`, and for `x ≥ 0` the estimate
`0 ≤ ∫₀ˣ eᵗ/n! (x-t)ⁿ dt ≤ eˣxⁿ⁺¹/(n+1)!`. -/
theorem exp_integral_remainder (n : ℕ) (x : ℝ) :
    Real.exp x = ∑ k ∈ range (n + 1), x ^ k / k.factorial +
      integral (fun t => Real.exp t / n.factorial * (x - t) ^ n) 0 x ∧
    (0 ≤ x → 0 ≤ integral (fun t => Real.exp t / n.factorial * (x - t) ^ n) 0 x ∧
      integral (fun t => Real.exp t / n.factorial * (x - t) ^ n) 0 x ≤
        Real.exp x * x ^ (n + 1) / (n + 1).factorial) := by
  have h := integral_form (F := expD) (n := n) (a := 0) (x := x) expD_deriv.on
    (fun t _ => Chapter09.theorem1 ⟨_, expD_deriv _ t⟩)
  have hr : remainder expD n 0 x = Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial := by
    rw [remainder, taylor_exp]; rfl
  rw [hr] at h
  simp only [expD] at h
  refine ⟨by rw [← h]; ring, fun hx => ?_⟩
  rw [← h]
  obtain ⟨t, ht, e⟩ := lagrange_uIcc (F := expD) (n := n) (a := 0) (x := x) expD_deriv.on
  rw [hr] at e
  rw [uIcc_of_le hx] at ht
  simp only [expD, sub_zero] at e
  rw [e]
  refine ⟨by positivity, ?_⟩
  have : Real.exp t ≤ Real.exp x := Real.exp_le_exp.mpr ht.2
  rw [div_mul_eq_mul_div]
  gcongr

/-- Since `e < 4` (Chapter 18), `eˣxⁿ⁺¹/(n+1)! < 4ˣxⁿ⁺¹/(n+1)!` for `x > 0`. -/
theorem exp_lt_four_rpow {x : ℝ} (hx : 0 < x) : Real.exp x < (4 : ℝ) ^ x := by
  rw [← Real.exp_one_rpow]
  have h4 : Real.exp 1 < 4 := by
    have := Chapter18.two_lt_e_lt_four; rw [Chapter18.eS_eq] at this; exact this.2
  exact Real.rpow_lt_rpow (Real.exp_pos 1).le h4 hx

/-- For `0 < x ≤ 1`: `eˣ = 1 + x + ⋯ + xⁿ/n! + R` with `0 < R < 4/(n+1)!`.
(**Correction to Spivak:** `0 < R` needs `x > 0`; at `x = 0`, `R = 0`.) -/
theorem exp_unit_remainder (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 < Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial ∧
      Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial < 4 / (n + 1).factorial := by
  obtain ⟨t, ht, e⟩ := (theorem4 (F := expD) (n := n) hx0 fun k _ t _ => expD_deriv k t).2.1
  have hr : remainder expD n 0 x = Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial := by
    rw [remainder, taylor_exp]; rfl
  rw [← hr, e]
  simp only [expD, sub_zero]
  have h4 : Real.exp 1 < 4 := by
    have := Chapter18.two_lt_e_lt_four; rw [Chapter18.eS_eq] at this; exact this.2
  have het : Real.exp t < 4 := lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [ht.2])) h4
  have hxn : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0.le hx1
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_lt_div_of_pos_right _ (by positivity)
  calc Real.exp t * x ^ (n + 1) ≤ Real.exp t * 1 := by gcongr
    _ < 4 := by linarith

/-- With `n = 4`: `e = 65/24 + R`, `0 < R < 1/10`, so `2 < e < 3`. -/
theorem e_65_24 : ∃ R, Real.exp 1 = 65 / 24 + R ∧ 0 < R ∧ R < 1 / 10 := by
  obtain ⟨h0, h1⟩ := exp_unit_remainder 4 one_pos le_rfl
  refine ⟨Real.exp 1 - ∑ k ∈ range 5, (1:ℝ) ^ k / k.factorial, ?_, h0, ?_⟩
  · simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  · refine lt_of_lt_of_le h1 ?_; simp [Nat.factorial]; norm_num

theorem two_lt_e_lt_three : 2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  obtain ⟨R, he, h0, h1⟩ := e_65_24
  constructor <;> linarith

/-- The improved estimate `0 < R < 3ˣxⁿ⁺¹/(n+1)!` for `x > 0`. -/
theorem exp_remainder_three (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial ∧
      Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial < (3 : ℝ) ^ x * x ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨t, ht, e⟩ := (theorem4 (F := expD) (n := n) hx fun k _ t _ => expD_deriv k t).2.1
  have hr : remainder expD n 0 x = Real.exp x - ∑ k ∈ range (n + 1), x ^ k / k.factorial := by
    rw [remainder, taylor_exp]; rfl
  rw [← hr, e]
  simp only [expD, sub_zero]
  have het : Real.exp t < (3 : ℝ) ^ x := by
    rw [← Real.exp_one_rpow]
    calc Real.exp 1 ^ t < (3 : ℝ) ^ t :=
          Real.rpow_lt_rpow (Real.exp_pos 1).le two_lt_e_lt_three.2 ht.1
      _ ≤ (3 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2.le
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact mul_lt_mul_of_pos_right het (by positivity)

/-- `n = 7` gives the first three decimals: `e = 2.718…`. -/
theorem e_three_decimals : 2.718 < Real.exp 1 ∧ Real.exp 1 < 2.719 := by
  obtain ⟨h0, h1⟩ := exp_remainder_three 7 one_pos
  simp [Finset.sum_range_succ, Nat.factorial] at h0 h1
  norm_num at h0 h1
  constructor <;> linarith

/-- `sin 2 = P_{11,0}(2) + R` with `|R| < 10⁻⁴` (`n = 5`). -/
theorem sin_two_estimate :
    |Real.sin 2 - ∑ i ∈ range 6, (-1) ^ i * (2:ℝ) ^ (2 * i + 1) / (2 * i + 1).factorial| < 1 / 10 ^ 4 := by
  refine lt_of_le_of_lt (sin_error 5 2) ?_
  simp [Nat.factorial]; norm_num

/-- `sin 1 = P_{2n+1,0}(1) + R` with `|R| ≤ 1/(2n+2)!`. -/
theorem sin_one_estimate (n : ℕ) :
    |Real.sin 1 - ∑ i ∈ range (n + 1), (-1) ^ i / ((2 * i + 1).factorial : ℝ)| ≤
      1 / (2 * n + 2).factorial := by
  have h := sin_error n 1
  simp only [one_pow, mul_one, abs_one] at h
  exact h

/-- `sin(1/10) = P_{2n+1,0}(1/10) + R`, `|R| ≤ 1/(10²ⁿ⁺²(2n+2)!)`; `n = 4` (and even `n = 3`)
gives `|R| < 10⁻¹⁰`. -/
theorem sin_tenth_estimate :
    |Real.sin (1 / 10) - ∑ i ∈ range 5, (-1) ^ i * (1 / 10 : ℝ) ^ (2 * i + 1) / (2 * i + 1).factorial| < 1 / 10 ^ 10 ∧
    |Real.sin (1 / 10) - ∑ i ∈ range 4, (-1) ^ i * (1 / 10 : ℝ) ^ (2 * i + 1) / (2 * i + 1).factorial| < 1 / 10 ^ 10 := by
  constructor
  · refine lt_of_le_of_lt (sin_error 4 (1 / 10)) ?_
    simp [Nat.factorial]; norm_num
  · refine lt_of_le_of_lt (sin_error 3 (1 / 10)) ?_
    simp [Nat.factorial]; norm_num

/-! ## `f'' + f = 0`, `f(0) = f'(0) = 0` implies `f = 0` -/

/-- If a derivative sequence has `F k 0 = 0` for all `k` and `|F k| ≤ M` between `0` and `x`
for all `k`, then `F 0 x = 0`: the remainder `≤ M|x|ⁿ⁺¹/(n+1)!` can be made small. -/
theorem zero_of_derivSeq {F : ℕ → ℝ → ℝ} (hF : DerivSeq F) (h0 : ∀ k, F k 0 = 0) (x M : ℝ)
    (hM : ∀ k, ∀ t ∈ uIcc 0 x, |F k t| ≤ M) : F 0 x = 0 := by
  have hbound : ∀ n, |F 0 x| ≤ M * (|x| ^ n / n.factorial) := by
    intro n
    cases n with
    | zero => simpa using hM 0 x (by simp)
    | succ n =>
      have h := remainder_bound (F := F) (n := n) (a := 0) (x := x) (M := M) hF.on (fun t ht => hM _ t ht)
      have ht : taylor F n 0 x = 0 := by simp [taylor, h0]
      rw [remainder, ht, sub_zero, sub_zero] at h
      rw [mul_div_assoc] at h; exact h
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 x (by simp))
  by_contra hne
  have hpos : 0 < |F 0 x| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := Chapter16.pow_div_factorial_small (abs_nonneg x)
    (show 0 < |F 0 x| / (M + 1) by positivity)
  have := hbound n
  have h2 : M * (|x| ^ n / n.factorial) ≤ M * (|F 0 x| / (M + 1)) := by gcongr
  have h3 : M * (|F 0 x| / (M + 1)) < |F 0 x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- The derivative sequence `f, f', -f, -f', f, …` of a solution of `f'' + f = 0`. -/
noncomputable def cycleD (f f' : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (-1) ^ (k / 2) * (if k % 2 = 0 then f x else f' x)

theorem cycleD_deriv {f f' : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f' x))
    (h2 : ∀ x, HasDerivAtPoint f' x (-f x)) : DerivSeq (cycleD f f') := by
  intro k x
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e1 : cycleD f f' (2 * j) = fun y => (-1) ^ j * f y := by
      funext y; simp [cycleD, show 2 * j / 2 = j by omega]
    have e2 : cycleD f f' (2 * j + 1) x = (-1) ^ j * f' x := by
      simp [cycleD, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
    rw [e1, e2]; exact Chapter10.theorem5 _ (h1 x)
  · have e1 : cycleD f f' (2 * j + 1) = fun y => (-1) ^ j * f' y := by
      funext y; simp [cycleD, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
    have e2 : cycleD f f' (2 * j + 1 + 1) x = (-1) ^ j * (-f x) := by
      simp [cycleD, show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1) % 2 = 0 by omega,
        pow_succ]
    rw [e1, e2]; exact Chapter10.theorem5 _ (h2 x)

/-- Bounds on `[min 0 x, max 0 x]` for two functions continuous everywhere. -/
theorem bound_two {f g : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x) (hg : ∀ x, ContinuousAtPoint g x)
    (x : ℝ) : ∃ M, ∀ t ∈ uIcc 0 x, |f t| ≤ M ∧ |g t| ≤ M := by
  obtain ⟨A, hA⟩ := Chapter07.abs_bounded (f := f) (a := min 0 x) (b := max 0 x) min_le_max
    (fun t _ => hf t)
  obtain ⟨B, hB⟩ := Chapter07.abs_bounded (f := g) (a := min 0 x) (b := max 0 x) min_le_max
    (fun t _ => hg t)
  exact ⟨max A B, fun t ht => ⟨(hA t ht).trans (le_max_left _ _), (hB t ht).trans (le_max_right _ _)⟩⟩

/-- **The text's second illustration**: if `f'' + f = 0` and `f(0) = f'(0) = 0`, then `f = 0`,
by Taylor's Theorem. -/
theorem sin_ode_zero {f f' : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f' x))
    (h2 : ∀ x, HasDerivAtPoint f' x (-f x)) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) : ∀ x, f x = 0 := by
  intro x
  have hD := cycleD_deriv h1 h2
  have h0 : ∀ k, cycleD f f' k 0 = 0 := by
    intro k; simp only [cycleD]; split_ifs <;> simp [hf0, hf'0]
  obtain ⟨M, hM⟩ := bound_two (fun y => Chapter09.theorem1 ⟨_, h1 y⟩)
    (fun y => Chapter09.theorem1 ⟨_, h2 y⟩) x
  have := zero_of_derivSeq hD h0 x M (fun k t ht => by
    simp only [cycleD, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    split_ifs
    · exact (hM t ht).1
    · exact (hM t ht).2)
  simpa [cycleD] using this

end Chapter20
end Spivak
