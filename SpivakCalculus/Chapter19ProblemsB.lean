/-
# Spivak, *Calculus*, Chapter 19: Problems 32–48

Problems of Chapter 19, part 2 (Problems 1–31 are in `Chapter19Problems.lean`).

* Problem 32: iterated integrals `∫₀ˣ f(u)(x - u)ⁿ/n! du`.
* Problem 33: the Riemann–Lebesgue lemma for `C¹` functions.
* Problems 34, 35: the Second Mean Value Theorem for Integrals, by parts and via Abel's
  summation by parts (for merely integrable `f`), with the counterexample for non-monotone `φ`.
* Problems 36–39, 44: improper integrals: `sin(x + 1/x)`, `sin(1/x)`, `log`, `log sin`,
  improper integration by parts, the Gamma function (`Γ(x+1) = xΓ(x)`, `Γ(n) = (n-1)!`,
  `Γ(½) = √π`).
* Problems 40, 41: Wallis' product and `∫₀^∞ e^{-x²} = √π/2` (by the squeeze of Problem 41).
* Problems 42, 43: `∫₀^∞ sin x/x = π/2` (Dirichlet kernel and Riemann–Lebesgue) and
  `∫₀^∞ sin²x/x² = π/2`.
* Problem 45: Frullani integrals.
* Problems 46–48: the trapezoid rule and Simpson's rule with their error terms.
-/
import SpivakCalculus.Chapter19Problems
import SpivakCalculus.Chapter15Problems
import SpivakCalculus.Chapter19Appendix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter19

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real Filter Topology


/-! ## Problem 32: iterated integrals -/

/-- The iterated integral: `iterInt 0 f = f`, `iterInt (n+1) f x = ∫₀ˣ iterInt n f`. -/
noncomputable def iterInt : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n + 1, f => fun x => integral (iterInt n f) 0 x

theorem p19_iterInt_succ' (f : ℝ → ℝ) : ∀ k, iterInt (k + 1) f = iterInt k (iterInt 1 f)
  | 0 => rfl
  | k + 1 => by
    show (fun x => integral (iterInt (k + 1) f) 0 x) = fun x => integral (iterInt k (iterInt 1 f)) 0 x
    rw [p19_iterInt_succ' f k]

/-- For continuous `g`, `x ↦ ∫₀ˣ g` (Spivak's integral) is Mathlib's primitive, with derivative
`g`. -/
theorem p19_prim_cont {g : ℝ → ℝ} (hg : Continuous g) :
    (fun x => integral g 0 x) = (fun x => ∫ t in (0:ℝ)..x, g t) ∧
      ∀ x, HasDerivAt (fun x => integral g 0 x) (g x) x := by
  have e : (fun x => integral g 0 x) = (fun x => ∫ t in (0:ℝ)..x, g t) :=
    funext fun x => p19_integral_eq_mathlib' hg.continuousOn
  refine ⟨e, fun x => ?_⟩
  rw [e]; exact (hg.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem p19_iterInt_cont {g : ℝ → ℝ} (hg : Continuous g) : ∀ k, Continuous (iterInt k g)
  | 0 => hg
  | k + 1 => continuous_iff_continuousAt.mpr fun x =>
      ((p19_prim_cont (p19_iterInt_cont hg k)).2 x).continuousAt

/-- Problem 32: for continuous `f`,
`∫₀ˣ f(u)(x - u)ⁿ/n! du = ∫₀ˣ(∫₀^{uₙ}(⋯(∫₀^{u₁} f(t) dt)⋯)du₁)duₙ` (`n + 1` integrals). -/
theorem problem32 {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (x : ℝ) :
    integral (fun u => f u * (x - u) ^ n / n.factorial) 0 x = iterInt (n + 1) f x := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rfl
  | succ n ih =>
    set G := iterInt 1 f with hG
    have hGc : Continuous G := p19_iterInt_cont hf 1
    have hGd : ∀ u, HasDerivAt G (f u) u := (p19_prim_cont hf).2
    have hG0 : G 0 = 0 := by simp [hG, iterInt, integral_self]
    rw [p19_iterInt_succ' f (n + 1), ← hG, ← ih hGc]
    rw [p19_integral_eq_mathlib' (by fun_prop), p19_integral_eq_mathlib' (by fun_prop)]
    -- integration by parts with `H(u) = G(u) (x - u)^(n+1)/(n+1)!`
    have hfact : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hH : ∀ u ∈ uIcc 0 x, HasDerivAt (fun u => G u * ((x - u) ^ (n + 1) / (n + 1).factorial))
        (f u * (x - u) ^ (n + 1) / (n + 1).factorial - G u * (x - u) ^ n / n.factorial) u := by
      intro u _
      refine ((hGd u).mul ((((hasDerivAt_id' u).const_sub x).pow (n + 1)).div_const _)).congr_deriv ?_
      simp only [Pi.pow_apply]; rw [hfact]; field_simp; push_cast; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hH
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)] at hint
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero, hG0, zero_mul,
      sub_zero] at hint
    linarith

/-! ## Problem 33: the Riemann–Lebesgue lemma for `C¹` functions -/

/-- Problem 33: if `f'` is continuous on `[a, b]`, `lim_{λ→∞} ∫ₐᵇ f(t) sin(λt) dt = 0`
(integrate by parts: the integral is `O(1/λ)`). -/
theorem problem33 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc : Chapter07.ContinuousOnIcc f' a b) :
    ApproachesAtTop (fun l => integral (fun t => f t * sin (l * t)) a b) 0 := by
  obtain ⟨M, hM⟩ := bddOn_of_cont hab.le hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  set C := |f a| + |f b| + M * (b - a) with hC
  have hC0 : 0 ≤ C := by have := hab; positivity
  have key : ∀ l, 0 < l → |integral (fun t => f t * sin (l * t)) a b| ≤ C / l := by
    intro l hl
    have h1 := theorem1 (f := f) (f' := f') (g := fun t => -cos (l * t) / l) (g' := fun t => sin (l * t))
      hab hd (fun x _ => p19_hd (((hasDerivAt_id' x).const_mul l).cos.neg.div_const l)
        (by field_simp))
      hc (fun x _ => Bridge.of_continuousAt (by fun_prop))
    beta_reduce at h1
    rw [h1]
    have hgi : Integrable (fun x => f' x * (-cos (l * x) / l)) a b :=
      theorem3 hab fun x hx => Chapter06.theorem1_mul (hc x hx)
        (Bridge.of_continuousAt (by fun_prop))
    have hbd := p19_abs_integral_le hab hgi (integral_const hab (M / l)).1 (fun x hx => by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hl]
      have := Real.abs_cos_le_one (l * x)
      calc |f' x| * (|cos (l * x)| / l) ≤ M * (1 / l) := by
            apply mul_le_mul (hM x hx) (div_le_div_of_nonneg_right this hl.le) (by positivity) hM0
        _ = M / l := by ring)
    rw [(integral_const hab (M / l)).2] at hbd
    have hb1 : |f b * (-cos (l * b) / l)| ≤ |f b| / l := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hl, mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)) hl.le
    have ha1 : |f a * (-cos (l * a) / l)| ≤ |f a| / l := by
      rw [abs_mul, abs_div, abs_neg, abs_of_pos hl, mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)) hl.le
    calc _ ≤ |f b * (-cos (l * b) / l) - f a * (-cos (l * a) / l)| +
          |integral (fun x => f' x * (-cos (l * x) / l)) a b| := abs_sub _ _
      _ ≤ |f b * (-cos (l * b) / l)| + |f a * (-cos (l * a) / l)| +
          |integral (fun x => f' x * (-cos (l * x) / l)) a b| := by
            linarith [abs_sub (f b * (-cos (l * b) / l)) (f a * (-cos (l * a) / l))]
      _ ≤ |f b| / l + |f a| / l + M / l * (b - a) := by linarith
      _ = C / l := by rw [hC]; field_simp; ring
  intro ε hε
  refine ⟨C / ε, fun l hl => ?_⟩
  have hl0 : 0 < l := lt_of_le_of_lt (by positivity) hl
  rw [sub_zero]
  calc _ ≤ C / l := key l hl0
    _ < ε := by
      rw [div_lt_iff₀ hl0]
      rw [div_lt_iff₀ hε] at hl
      linarith


/-! ## Problem 34: the Second Mean Value Theorem for Integrals -/

/-- The conclusion of the Second Mean Value Theorem for Integrals on `[a, b]`:
`∫ₐᵇ fφ = φ(a) ∫ₐ^ξ f + φ(b) ∫_ξ^b f` for some `ξ ∈ [a, b]`. -/
def SecondMVT (f φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ ξ ∈ Icc a b, integral (fun x => f x * φ x) a b = φ a * integral f a ξ + φ b * integral f ξ b

/-- The standing hypotheses of Problem 34: `f` continuous, `φ` differentiable with `φ'`
continuous. -/
def SMHyp (f φ φ' : ℝ → ℝ) : Prop := Cont f ∧ Cont φ' ∧ ∀ x, HasDerivAtPoint φ x (φ' x)

theorem p19_cont_of_deriv {φ φ' : ℝ → ℝ} (h : ∀ x, HasDerivAtPoint φ x (φ' x)) : Cont φ :=
  fun x => Chapter09.theorem1 ⟨_, h x⟩

theorem p19_cont_mul {f g : ℝ → ℝ} (hf : Cont f) (hg : Cont g) : Cont (fun x => f x * g x) :=
  fun x => Chapter06.theorem1_mul (hf x) (hg x)

theorem p19_cont_neg {f : ℝ → ℝ} (hf : Cont f) : Cont (fun x => -f x) :=
  fun x => Bridge.of_continuousAt (Bridge.to_continuousAt (hf x)).neg

/-- Problem 34(a): the result for nonincreasing `φ` implies it for nondecreasing `φ`
(apply it to `-φ`). -/
theorem problem34_a {a b : ℝ}
    (H : ∀ f φ φ', SMHyp f φ φ' → AntitoneOn φ (Icc a b) → SecondMVT f φ a b)
    {f φ φ' : ℝ → ℝ} (h : SMHyp f φ φ') (hm : MonotoneOn φ (Icc a b)) : SecondMVT f φ a b := by
  obtain ⟨hf, hφ', hφ⟩ := h
  obtain ⟨ξ, hξ, e⟩ := H f (fun x => -φ x) (fun x => -φ' x)
    ⟨hf, p19_cont_neg hφ', fun x => Chapter10.neg_deriv (hφ x)⟩ hm.neg
  refine ⟨ξ, hξ, ?_⟩
  have hc := p19_cont_mul hf (p19_cont_of_deriv hφ)
  have e2 : (fun x => f x * -φ x) = fun x => -1 * (f x * φ x) := by funext x; ring
  rw [e2, integral_mul_all hc] at e
  linarith

/-- Problem 34(b): the result for nonincreasing `φ` with `φ(b) = 0` implies it for all
nonincreasing `φ` (apply it to `φ - φ(b)`). -/
theorem problem34_b {a b : ℝ} (hab : a < b)
    (H : ∀ f φ φ', SMHyp f φ φ' → AntitoneOn φ (Icc a b) → φ b = 0 → SecondMVT f φ a b)
    {f φ φ' : ℝ → ℝ} (h : SMHyp f φ φ') (hm : AntitoneOn φ (Icc a b)) : SecondMVT f φ a b := by
  obtain ⟨hf, hφ', hφ⟩ := h
  obtain ⟨ξ, hξ, e⟩ := H f (fun x => φ x - φ b) φ' ⟨hf, hφ', fun x => by
      simpa using Chapter10.sub_deriv (hφ x) (hasDeriv_const (φ b) x)⟩
    (fun x hx y hy hxy => by simp only; linarith [hm hx hy hxy]) (by ring)
  refine ⟨ξ, hξ, ?_⟩
  have hc := p19_cont_mul hf (p19_cont_of_deriv hφ)
  have hcb : Cont (fun x => φ b * f x) := fun x =>
    Chapter06.theorem1_mul (fun ε hε => ⟨1, one_pos, fun y _ => by simpa using hε⟩) (hf x)
  have e2 : (fun x => f x * (φ x - φ b)) = fun x => f x * φ x - φ b * f x := by funext x; ring
  rw [e2, integral_sub_all hc hcb, integral_mul_all hf] at e
  have hadd := integral_add_general (p := a) (q := b) (integrable_of_cont hf hab)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hξ
  simp only [sub_self, zero_mul, add_zero] at e
  rw [← hadd] at e
  linarith

/-- Problem 34(c): for `φ` nonincreasing with `φ(b) = 0`, `∫ₐᵇ fφ = φ(a) ∫ₐ^ξ f` for some
`ξ ∈ [a, b]` (by parts, `∫ fφ = ∫ F·(-φ')` with `F(x) = ∫ₐˣ f` and `-φ' ≥ 0`). -/
theorem problem34_c {a b : ℝ} (hab : a < b) {f φ φ' : ℝ → ℝ} (h : SMHyp f φ φ')
    (hm : AntitoneOn φ (Icc a b)) (hb : φ b = 0) :
    ∃ ξ ∈ Icc a b, integral (fun x => f x * φ x) a b = φ a * integral f a ξ := by
  obtain ⟨hf, hφ', hφ⟩ := h
  set F : ℝ → ℝ := fun x => integral f a x with hF
  have hFd : ∀ x, HasDerivAtPoint F x (f x) := ftc_global hf a
  have hFc : Cont F := p19_cont_of_deriv hFd
  have hFa : F a = 0 := integral_self f a
  have hparts := theorem1 (f := F) (f' := f) (g := φ) (g' := φ') hab (fun x _ => hFd x)
    (fun x _ => hφ x) (fun x _ => hf x) (fun x _ => hφ' x)
  rw [hFa, hb] at hparts
  -- `J = ∫ F·(-φ')`
  have hJ : integral (fun x => f x * φ x) a b = integral (fun x => F x * -φ' x) a b := by
    have e : (fun x => F x * -φ' x) = fun x => -1 * (F x * φ' x) := by funext x; ring
    rw [e, integral_mul_all (p19_cont_mul hFc hφ')]
    linarith
  have hneg : ∀ x ∈ Icc a b, 0 ≤ -φ' x := fun x hx =>
    p19_deriv_nonneg_of_mono (h := fun x => -φ x) (h' := fun x => -φ' x) (s := x) hab hm.neg hx
      (Chapter10.neg_deriv (hφ x))
  have hint : integral (fun x => -φ' x) a b = φ a := by
    rw [integral_of_primitive hab (fun x _ => p19_cont_neg hφ' x)
      (fun x _ => Chapter10.neg_deriv (hφ x)), hb]; ring
  have hφa : 0 ≤ φ a := hb ▸ hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  -- extreme values of `F` on `[a, b]`
  have hFcon : ContinuousOn F (Icc a b) := fun x _ => (Bridge.to_continuousAt (hFc x)).continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hFcon
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hFcon
  have hi1 : Integrable (fun x => F x * -φ' x) a b := integrable_of_cont (p19_cont_mul hFc (p19_cont_neg hφ')) hab
  have hi2 : Integrable (fun x => -φ' x) a b := integrable_of_cont (p19_cont_neg hφ') hab
  have lo := problem13_b hab hi1 (theorem6 hab hi2 (F xm)).1 (fun x hx =>
    mul_le_mul_of_nonneg_right (hmin hx) (hneg x hx))
  have hi := problem13_b hab (theorem6 hab hi2 (F xM)).1 hi1 (fun x hx =>
    mul_le_mul_of_nonneg_right (hmax hx) (hneg x hx))
  rw [(theorem6 hab hi2 _).2, hint] at lo hi
  rcases hφa.lt_or_eq with hpos | hzero
  · obtain ⟨ξ, hξ, hFξ⟩ := between_extremes (μ := integral (fun x => F x * -φ' x) a b / φ a) hab.le
      (fun x _ => hFc x) ⟨xm, hxm, by rw [le_div_iff₀ hpos]; linarith⟩
      ⟨xM, hxM, by rw [div_le_iff₀ hpos]; linarith⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [hJ]
    change _ = φ a * F ξ
    rw [hFξ]; field_simp
  · refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    rw [← hzero] at lo hi ⊢
    rw [hJ]; linarith

/-- The Second Mean Value Theorem for Integrals (for continuous `f` and `C¹` monotone `φ`),
assembled from Problem 34(a), (b), (c). -/
theorem problem34 {a b : ℝ} (hab : a < b) {f φ φ' : ℝ → ℝ} (h : SMHyp f φ φ')
    (hm : MonotoneOn φ (Icc a b) ∨ AntitoneOn φ (Icc a b)) : SecondMVT f φ a b := by
  have hanti : ∀ f φ φ', SMHyp f φ φ' → AntitoneOn φ (Icc a b) → SecondMVT f φ a b :=
    fun f φ φ' h hm => problem34_b hab (fun f φ φ' h hm hb => by
      obtain ⟨ξ, hξ, e⟩ := problem34_c hab h hm hb
      exact ⟨ξ, hξ, by rw [e, hb]; ring⟩) h hm
  rcases hm with hm | hm
  · exact problem34_a hanti h hm
  · exact hanti f φ φ' h hm

/-- Problem 34(d): monotonicity of `φ` is needed: for `f = 1` and `φ(x) = x(1 - x)` on `[0, 1]`
(neither nondecreasing nor nonincreasing) the conclusion fails, since `∫₀¹ φ = 1/6` while
`φ(0) = φ(1) = 0`. -/
theorem problem34_d :
    ¬ MonotoneOn (fun x : ℝ => x * (1 - x)) (Icc 0 1) ∧
    ¬ AntitoneOn (fun x : ℝ => x * (1 - x)) (Icc 0 1) ∧
    ¬ SecondMVT (fun _ => 1) (fun x => x * (1 - x)) 0 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨ξ, _, e⟩ => ?_⟩
  · have := h (show (1/2:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
    norm_num at this
  · have := h (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1/2:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
    norm_num at this
  · have hP : Primitive (fun x => x ^ 2 / 2 - x ^ 3 / 3) (fun x => 1 * (x * (1 - x))) univ :=
      prim fun x _ => by
        refine (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv ?_
        push_cast; ring
    rw [integral_eq_sub_all (by fun_prop) hP] at e
    norm_num at e


/-! ## Problem 35: Abel's summation by parts and the Second Mean Value Theorem -/

/-- Problem 35(a), Abel's formula (indices shifted to start at `0`): with `sₖ = a₀ + ⋯ + aₖ`,
`∑_{i ≤ n} aᵢbᵢ = ∑_{k < n} sₖ(bₖ - bₖ₊₁) + sₙbₙ`. -/
theorem problem35_a (a b : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a i * b i =
      ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), a i) * (b k - b (k + 1)) +
        (∑ i ∈ Finset.range (n + 1), a i) * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => (∑ i ∈ Finset.range (k + 1), a i) *
      (b k - b (k + 1))), Finset.sum_range_succ a (n + 1)]
    ring

/-- Problem 35(b), Abel's Lemma: if `b` is nonincreasing and `≥ 0` and every partial sum
`a₀ + ⋯ + aₖ` lies in `[m, M]`, then `b₀m ≤ ∑ aᵢbᵢ ≤ b₀M`. -/
theorem problem35_b {a b : ℕ → ℝ} {n : ℕ} {m M : ℝ} (hb : ∀ i, i < n → b (i + 1) ≤ b i)
    (hb0 : ∀ i, i ≤ n → 0 ≤ b i)
    (hs : ∀ k, k ≤ n → m ≤ ∑ i ∈ Finset.range (k + 1), a i ∧ ∑ i ∈ Finset.range (k + 1), a i ≤ M) :
    b 0 * m ≤ ∑ i ∈ Finset.range (n + 1), a i * b i ∧
      ∑ i ∈ Finset.range (n + 1), a i * b i ≤ b 0 * M := by
  rw [problem35_a]
  have tel : ∀ c : ℝ, ∑ k ∈ Finset.range n, c * (b k - b (k + 1)) = c * (b 0 - b n) := fun c => by
    rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hbn := hb0 n le_rfl
  have hsn := hs n le_rfl
  constructor
  · have h1 : ∑ k ∈ Finset.range n, m * (b k - b (k + 1)) ≤
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), a i) * (b k - b (k + 1)) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (hs k (Finset.mem_range.mp hk).le).1 (by linarith [hb k (Finset.mem_range.mp hk)])
    rw [tel] at h1
    nlinarith
  · have h1 : ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), a i) * (b k - b (k + 1)) ≤
        ∑ k ∈ Finset.range n, M * (b k - b (k + 1)) :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (hs k (Finset.mem_range.mp hk).le).2 (by linarith [hb k (Finset.mem_range.mp hk)])
    rw [tel] at h1
    nlinarith

/-- Problem 35(b), "moreover": `bₖm ≤ aₖbₖ + ⋯ + aₙbₙ ≤ bₖM` when the partial sums
`aₖ + ⋯ + aⱼ` lie in `[m, M]` — Abel's Lemma for the shifted sequences. -/
theorem problem35_b' {a b : ℕ → ℝ} {k l : ℕ} {m M : ℝ} (hb : ∀ i, i < l → b (k + (i + 1)) ≤ b (k + i))
    (hb0 : ∀ i, i ≤ l → 0 ≤ b (k + i))
    (hs : ∀ j, j ≤ l → m ≤ ∑ i ∈ Finset.range (j + 1), a (k + i) ∧
      ∑ i ∈ Finset.range (j + 1), a (k + i) ≤ M) :
    b k * m ≤ ∑ i ∈ Finset.range (l + 1), a (k + i) * b (k + i) ∧
      ∑ i ∈ Finset.range (l + 1), a (k + i) * b (k + i) ≤ b k * M :=
  problem35_b (a := fun i => a (k + i)) (b := fun i => b (k + i)) hb hb0 hs

/-- Problem 35(c), the finite statement: for points `t₀, t₁, …` and `φ` nonincreasing and
`≥ 0` along them, the sum `∑ f(tᵢ)φ(tᵢ)(tᵢ₊₁ - tᵢ)` lies between the smallest and the largest
of the sums `φ(t₀) ∑_{i ≤ k} f(tᵢ)(tᵢ₊₁ - tᵢ)`. -/
theorem problem35_c_sums (f φ : ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ)
    (hb : ∀ i, i < n → φ (t (i + 1)) ≤ φ (t i)) (hb0 : ∀ i, i ≤ n → 0 ≤ φ (t i)) :
    ∃ k₁ ≤ n, ∃ k₂ ≤ n,
      φ (t 0) * ∑ i ∈ Finset.range (k₁ + 1), f (t i) * (t (i + 1) - t i) ≤
        ∑ i ∈ Finset.range (n + 1), f (t i) * φ (t i) * (t (i + 1) - t i) ∧
      ∑ i ∈ Finset.range (n + 1), f (t i) * φ (t i) * (t (i + 1) - t i) ≤
        φ (t 0) * ∑ i ∈ Finset.range (k₂ + 1), f (t i) * (t (i + 1) - t i) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), f (t i) * (t (i + 1) - t i)
  obtain ⟨k₁, hk₁, h₁⟩ := (Finset.range (n + 1)).exists_min_image S ⟨0, by simp⟩
  obtain ⟨k₂, hk₂, h₂⟩ := (Finset.range (n + 1)).exists_max_image S ⟨0, by simp⟩
  have := problem35_b (a := fun i => f (t i) * (t (i + 1) - t i)) (b := fun i => φ (t i))
    (m := S k₁) (M := S k₂) hb hb0 (fun k hk =>
      ⟨h₁ k (Finset.mem_range.mpr (by omega)), h₂ k (Finset.mem_range.mpr (by omega))⟩)
  have e : ∑ i ∈ Finset.range (n + 1), f (t i) * (t (i + 1) - t i) * φ (t i) =
      ∑ i ∈ Finset.range (n + 1), f (t i) * φ (t i) * (t (i + 1) - t i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e] at this
  exact ⟨k₁, by have := Finset.mem_range.mp hk₁; omega, k₂, by have := Finset.mem_range.mp hk₂; omega,
    this.1, this.2⟩

/-- Uniform partitions have small mesh. -/
theorem p19_mesh_range {δ : ℝ} {t : ℕ → ℝ} (ht : ∀ i, t (i + 1) - t i < δ) :
    ∀ m k, MeshLT δ ((List.range' k (m + 1)).map t)
  | 0, k => by simp [MeshLT]
  | m + 1, k => by
    have ih := p19_mesh_range ht m (k + 1)
    rw [List.range'_succ] at ih ⊢
    rw [List.range'_succ]
    simp only [List.map_cons] at ih ⊢
    exact ⟨ht k, ih⟩

theorem p19_mesh_unif {a b δ : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (hδ : (b - a) / n < δ) :
    MeshLT δ (pts (unifPart a b n)) := by
  rw [pts_unifPart hab hn, List.range_eq_range']
  exact p19_mesh_range (fun i => by push_cast; nlinarith) n 0

/-- For integrable `f`, `U(f, P) - L(f, P)` is small for every partition of small mesh
(from the convergence of Riemann sums, choosing points near the sup and the inf). -/
theorem p19_UL_small {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      upperSum f P - lowerSum f P < ε := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hR⟩ := riemann_sums_integrable hab hf (ε / 4) (by linarith)
  refine ⟨δ, hδ, fun P hP hm => ?_⟩
  have hba : 0 < b - a := by linarith
  set η := ε / (4 * (b - a)) with hη
  have hη0 : 0 < η := by positivity
  have hηba : η * (b - a) = ε / 4 := by rw [hη]; field_simp
  obtain ⟨B, hB⟩ := hf.1
  have hs : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∃ z ∈ Icc x y, supOn f x y - η < f z := by
    intro x y hx hxy hy
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_lt_csSup (img_nonempty (f := f) hxy)
      (show supOn f x y - η < sSup (f '' Icc x y) by unfold supOn; linarith)
    exact ⟨z, hz, h⟩
  have hi : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∃ z ∈ Icc x y, f z < infOn f x y + η := by
    intro x y hx hxy hy
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt (img_nonempty (f := f) hxy)
      (show sInf (f '' Icc x y) < infOn f x y + η by unfold infOn; linarith)
    exact ⟨z, hz, h⟩
  let τs : ℝ → ℝ → ℝ := fun x y =>
    if h : a ≤ x ∧ x ≤ y ∧ y ≤ b then (hs x y h.1 h.2.1 h.2.2).choose else x
  let τi : ℝ → ℝ → ℝ := fun x y =>
    if h : a ≤ x ∧ x ≤ y ∧ y ≤ b then (hi x y h.1 h.2.1 h.2.2).choose else x
  have τs_mem : ∀ x y, x ≤ y → τs x y ∈ Icc x y := fun x y hxy => by
    simp only [τs]; split_ifs with h
    · exact (hs x y h.1 h.2.1 h.2.2).choose_spec.1
    · exact ⟨le_rfl, hxy⟩
  have τi_mem : ∀ x y, x ≤ y → τi x y ∈ Icc x y := fun x y hxy => by
    simp only [τi]; split_ifs with h
    · exact (hi x y h.1 h.2.1 h.2.2).choose_spec.1
    · exact ⟨le_rfl, hxy⟩
  have τs_big : ∀ x y, a ≤ x → x ≤ y → y ≤ b → supOn f x y - η < f (τs x y) := fun x y hx hxy hy => by
    simp only [τs, dif_pos (show a ≤ x ∧ x ≤ y ∧ y ≤ b from ⟨hx, hxy, hy⟩)]
    exact (hs x y hx hxy hy).choose_spec.2
  have τi_small : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f (τi x y) < infOn f x y + η := fun x y hx hxy hy => by
    simp only [τi, dif_pos (show a ≤ x ∧ x ≤ y ∧ y ≤ b from ⟨hx, hxy, hy⟩)]
    exact (hi x y hx hxy hy).choose_spec.2
  have h1 := hR P hP hm τs τs_mem
  have h2 := hR P hP hm τi τi_mem
  have hU : upperSum f P - η * (b - a) ≤ chainSum (fun x y => f (τs x y) * (y - x)) (pts P) := by
    have := chainSum_le (a := a) (b := b) (φ := fun x y => (supOn f x y - η) * (y - x))
      (ψ := fun x y => f (τs x y) * (y - x))
      (fun x y hx hxy hy => mul_le_mul_of_nonneg_right (τs_big x y hx hxy.le hy).le (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
    have e : chainSum (fun x y => (supOn f x y - η) * (y - x)) (pts P) = upperSum f P - η * (b - a) := by
      rw [show (fun x y => (supOn f x y - η) * (y - x)) =
        fun x y => supOn f x y * (y - x) + -(η * (y - x)) from by funext x y; ring, chainSum_add,
        chainSum_neg, chainSum_width hP]; rfl
    linarith
  have hL : chainSum (fun x y => f (τi x y) * (y - x)) (pts P) ≤ lowerSum f P + η * (b - a) := by
    have := chainSum_le (a := a) (b := b) (φ := fun x y => f (τi x y) * (y - x))
      (ψ := fun x y => (infOn f x y + η) * (y - x))
      (fun x y hx hxy hy => mul_le_mul_of_nonneg_right (τi_small x y hx hxy.le hy).le (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
    have e : chainSum (fun x y => (infOn f x y + η) * (y - x)) (pts P) = lowerSum f P + η * (b - a) := by
      rw [show (fun x y => (infOn f x y + η) * (y - x)) =
        fun x y => infOn f x y * (y - x) + η * (y - x) from by funext x y; ring, chainSum_add,
        chainSum_width hP]; rfl
    linarith
  have a1 := abs_lt.mp h1
  have a2 := abs_lt.mp h2
  linarith

/-- Problem 35(c): let `f` be integrable on `[a, b]` and `φ` nonincreasing with `φ(b) = 0`.
Then `∫ₐᵇ fφ` lies between the minimum and the maximum of `φ(a) ∫ₐˣ f` (`x ∈ [a, b]`), and so
equals `φ(a) ∫ₐ^ξ f` for some `ξ ∈ [a, b]` (the Second Mean Value Theorem without
differentiability; proved with Abel's Lemma applied to Riemann sums). -/
theorem problem35_c {f φ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hφ : AntitoneOn φ (Icc a b)) (hφb : φ b = 0) :
    Integrable (fun x => f x * φ x) a b ∧
    (∃ x₁ ∈ Icc a b, ∃ x₂ ∈ Icc a b,
      (∀ x ∈ Icc a b, integral f a x₁ ≤ integral f a x ∧ integral f a x ≤ integral f a x₂) ∧
      φ a * integral f a x₁ ≤ integral (fun x => f x * φ x) a b ∧
      integral (fun x => f x * φ x) a b ≤ φ a * integral f a x₂) ∧
    ∃ ξ ∈ Icc a b, integral (fun x => f x * φ x) a b = φ a * integral f a ξ := by
  have hφ0 : ∀ x ∈ Icc a b, 0 ≤ φ x := fun x hx => hφb ▸ hφ hx ⟨hab.le, le_rfl⟩ hx.2
  have hφa : 0 ≤ φ a := hφ0 a ⟨le_rfl, hab.le⟩
  -- integrability of `φ` and `fφ`
  have hφi : Integrable φ a b := by
    have h1 := (theorem6 hab (problem20_c (f := fun x => -φ x) hφ.neg hab) (-1)).1
    have e : (fun x => -1 * -φ x) = φ := by funext x; ring
    rwa [e] at h1
  have hfφ := problem38 hab hf hφi
  set I := integral (fun x => f x * φ x) a b with hI
  set F : ℝ → ℝ := fun x => integral f a x with hF
  obtain ⟨B, hB⟩ := hf.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, hab.le⟩)
  -- `F` is Lipschitz on `[a, b]`
  have hdiff : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F y - F x = integral f x y := by
    intro x hx y hy hxy
    have := integral_add_general (p := a) (q := b) hf ⟨le_rfl, hab.le⟩ hy hx
    show integral f a y - integral f a x = integral f x y; linarith
  have hloc : ∀ x y, a ≤ x → x < y → y ≤ b →
      infOn f x y * (y - x) ≤ integral f x y ∧ integral f x y ≤ supOn f x y * (y - x) := by
    intro x y hx hxy hy
    have hi := integrable_sub hf hx hxy hy
    exact theorem7 hxy hi (fun z hz => infOn_le hf.1 hx hy hz) (fun z hz => le_supOn hf.1 hx hy hz)
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F y - F x| ≤ B * |y - x| := by
    have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |F y - F x| ≤ B * |y - x| := by
      intro x hx y hy hxy
      rw [hdiff x hx y hy hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
      rcases hxy.lt_or_eq with hlt | rfl
      · have hi := integrable_sub hf hx.1 hlt hy.2
        have := theorem7 hlt hi (m := -B) (M := B) (fun z hz => (abs_le.mp (hB z
          ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)).1) (fun z hz => (abs_le.mp (hB z
          ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)).2)
        rw [abs_le]; constructor <;> linarith
      · simp [integral_self]
    intro x hx y hy
    rcases le_total x y with h | h
    · exact key x hx y hy h
    · rw [abs_sub_comm, abs_sub_comm y]; exact key y hy x hx h
  have hFc : ContinuousOn F (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (B + 1), by positivity, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    calc |F y - F x| ≤ B * |y - x| := hlip x hx y hy
      _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hd.le hB0
      _ < ε := by rw [mul_div_assoc']; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hFc
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hFc
  -- the estimate for a uniform partition with `n` pieces
  have hest : ∀ η > 0, φ a * F x₁ - η < I ∧ I < φ a * F x₂ + η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, hR⟩ := riemann_sums_integrable hab hfφ (η / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hUL⟩ := p19_UL_small hab hf (η / (2 * (φ a + 1))) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min δ₁ δ₂)
    have hmin0 : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hn0 : 0 < n := by
      have : (0:ℝ) < n := lt_of_le_of_lt (by have : 0 < b - a := (by linarith); positivity) hn
      exact_mod_cast this
    have hnr : (0:ℝ) < n := by exact_mod_cast hn0
    have hmesh : (b - a) / n < min δ₁ δ₂ := by
      rw [div_lt_iff₀ hnr]; rw [div_lt_iff₀ hmin0] at hn; linarith
    have hP := isPartition_unif hab hn0
    set h := (b - a) / n with hh
    have hh0 : 0 < h := by rw [hh]; have : 0 < b - a := (by linarith); positivity
    set t : ℕ → ℝ := fun i => a + i * h with ht
    have htn : t n = b := by simp only [ht, hh]; field_simp; ring
    have ht_mem : ∀ i, i ≤ n → t i ∈ Icc a b := fun i hi => by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      constructor
      · simp only [ht]; have : 0 ≤ (i:ℝ) * h := by positivity
        linarith
      · rw [← htn]; simp only [ht]; nlinarith
    have hstep : ∀ i : ℕ, a + ((i + 1 : ℕ) : ℝ) * h = t (i + 1) := fun i => rfl
    -- the Riemann sum of `fφ`
    have hR' := hR _ hP (p19_mesh_unif hab hn0 (hmesh.trans_le (min_le_left _ _)))
      (fun x _ => x) (fun x y hxy => ⟨le_rfl, hxy⟩)
    rw [chainSum_unif _ hab hn0] at hR'
    try simp only at hR'
    -- `U - L` for `f`
    have hD := hUL _ hP (p19_mesh_unif hab hn0 (hmesh.trans_le (min_le_right _ _)))
    have hDe : upperSum f (unifPart a b n) - lowerSum f (unifPart a b n) =
        ∑ i ∈ Finset.range n, (supOn f (t i) (t (i + 1)) - infOn f (t i) (t (i + 1))) * h := by
      unfold upperSum lowerSum
      rw [chainSum_unif _ hab hn0, chainSum_unif _ hab hn0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ht]; push_cast; ring
    rw [hDe] at hD
    have hterm : ∀ i, i < n → 0 ≤ (supOn f (t i) (t (i + 1)) - infOn f (t i) (t (i + 1))) * h := by
      intro i hi
      have hti := ht_mem i hi.le
      have hti1 := ht_mem (i + 1) hi
      have hlt : t i < t (i + 1) := by simp only [ht]; push_cast; linarith
      exact mul_nonneg (sub_nonneg.mpr (infOn_le_supOn hf.1 hti.1 hlt.le hti1.2)) hh0.le
    -- partial sums versus `F`
    have hpart : ∀ k, k ≤ n → |∑ i ∈ Finset.range k, f (t i) * h - F (t k)| ≤
        ∑ i ∈ Finset.range k, (supOn f (t i) (t (i + 1)) - infOn f (t i) (t (i + 1))) * h := by
      intro k
      induction k with
      | zero => intro _; simp [hF, ht, integral_self]
      | succ k ih =>
        intro hk
        have hti := ht_mem k (by omega)
        have hti1 := ht_mem (k + 1) hk
        have hlt : t k < t (k + 1) := by simp only [ht]; push_cast; linarith
        have hFs := hdiff _ hti _ hti1 hlt.le
        obtain ⟨l1, l2⟩ := hloc _ _ hti.1 hlt hti1.2
        have hfk1 := infOn_le hf.1 hti.1 hti1.2 (show t k ∈ Icc (t k) (t (k + 1)) from ⟨le_rfl, hlt.le⟩)
        have hfk2 := le_supOn hf.1 hti.1 hti1.2 (show t k ∈ Icc (t k) (t (k + 1)) from ⟨le_rfl, hlt.le⟩)
        have hdt : t (k + 1) - t k = h := by simp only [ht]; push_cast; ring
        rw [hdt] at l1 l2
        have ih' := abs_le.mp (ih (by omega))
        rw [Finset.sum_range_succ, Finset.sum_range_succ, abs_le]
        have := mul_le_mul_of_nonneg_right hfk1 hh0.le
        have := mul_le_mul_of_nonneg_right hfk2 hh0.le
        constructor <;> nlinarith
    -- Abel's Lemma
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    set D := ∑ i ∈ Finset.range (N + 1), (supOn f (t i) (t (i + 1)) - infOn f (t i) (t (i + 1))) * h
    have hDk : ∀ k, k ≤ N + 1 →
        ∑ i ∈ Finset.range k, (supOn f (t i) (t (i + 1)) - infOn f (t i) (t (i + 1))) * h ≤ D :=
      fun k hk => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        fun i hi _ => hterm i (Finset.mem_range.mp hi)
    have hab' := problem35_b (a := fun i => f (t i) * h) (b := fun i => φ (t i)) (n := N)
      (m := F x₁ - D) (M := F x₂ + D)
      (fun i hi => hφ (ht_mem i (by omega)) (ht_mem (i + 1) (by omega))
        (by simp only [ht]; push_cast; linarith))
      (fun i hi => hφ0 _ (ht_mem i (by omega)))
      (fun k hk => by
        have h1 := abs_le.mp (hpart (k + 1) (by omega))
        have h2 := hDk (k + 1) (by omega)
        have h3 := hmin (ht_mem (k + 1) (by omega))
        have h4 := hmax (ht_mem (k + 1) (by omega))
        simp only [mem_setOf_eq] at h3 h4
        constructor <;> linarith)
    have ht0 : t 0 = a := by simp [ht]
    simp only [ht0] at hab'
    have hsum : ∑ i ∈ Finset.range (N + 1), f (t i) * h * φ (t i) =
        ∑ i ∈ Finset.range (N + 1), f (a + i * h) * φ (a + i * h) * (a + ((i + 1 : ℕ) : ℝ) * h - (a + i * h)) :=
      Finset.sum_congr rfl fun i _ => by simp only [ht]; push_cast; ring
    rw [hsum] at hab'
    have hR2 := abs_lt.mp hR'
    have hDs : φ a * D ≤ η / 2 := by
      have : φ a * D ≤ φ a * (η / (2 * (φ a + 1))) := mul_le_mul_of_nonneg_left hD.le hφa
      calc φ a * D ≤ φ a * (η / (2 * (φ a + 1))) := this
        _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    constructor <;> nlinarith
  have lo : φ a * F x₁ ≤ I := le_of_forall_pos_lt_add fun η hη => by linarith [(hest η hη).1]
  have hi : I ≤ φ a * F x₂ := le_of_forall_pos_lt_add fun η hη => (hest η hη).2
  refine ⟨hfφ, ⟨x₁, hx₁, x₂, hx₂, fun x hx => ⟨hmin hx, hmax hx⟩, lo, hi⟩, ?_⟩
  rcases hφa.lt_or_eq with hpos | hzero
  · have hμ1 : F x₁ ≤ I / φ a := by rw [le_div_iff₀ hpos]; linarith
    have hμ2 : I / φ a ≤ F x₂ := by rw [div_le_iff₀ hpos]; linarith
    rcases le_total x₁ x₂ with h12 | h12
    · obtain ⟨ξ, hξ, e⟩ := intermediate_value_Icc h12 (hFc.mono (Icc_subset_Icc hx₁.1 hx₂.2))
        ⟨hμ1, hμ2⟩
      exact ⟨ξ, ⟨hx₁.1.trans hξ.1, hξ.2.trans hx₂.2⟩, by
        change I = φ a * F ξ; rw [e]; field_simp⟩
    · obtain ⟨ξ, hξ, e⟩ := intermediate_value_Icc' h12 (hFc.mono (Icc_subset_Icc hx₂.1 hx₁.2))
        ⟨hμ1, hμ2⟩
      exact ⟨ξ, ⟨hx₂.1.trans hξ.1, hξ.2.trans hx₁.2⟩, by
        change I = φ a * F ξ; rw [e]; field_simp⟩
  · refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    rw [← hzero] at lo hi ⊢
    linarith


/-! ## Problem 36: convergence of improper integrals -/

/-- A bounded measurable function is integrable (Mathlib) on every interval. -/
theorem p19_bdd_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hb x)

/-- Problem 36(a): `∫₀¹ sin(x + 1/x) dx` and `∫₀¹ sin²(x + 1/x) dx` converge (improper at `0`;
the integrands are bounded and continuous on `(0, 1]`). -/
theorem problem36_a :
    (∃ l, ImpLeft (fun x => sin (x + 1 / x)) 0 1 l) ∧
    (∃ l, ImpLeft (fun x => sin (x + 1 / x) ^ 2) 0 1 l) := by
  have hc : ContinuousOn (fun x : ℝ => x + 1 / x) (Ioc 0 1) :=
    continuousOn_id.add (continuousOn_const.div continuousOn_id fun x hx => hx.1.ne')
  refine ⟨⟨_, p19_impLeft_of_mathlib one_pos (p19_bdd_intervalIntegrable (by fun_prop)
    (fun x => Real.abs_sin_le_one _) 0 1) (Real.continuous_sin.comp_continuousOn hc)⟩,
    ⟨_, p19_impLeft_of_mathlib one_pos (p19_bdd_intervalIntegrable (by fun_prop)
    (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := Real.abs_sin_le_one (x + 1 / x)
      nlinarith [abs_nonneg (sin (x + 1 / x)), sq_abs (sin (x + 1 / x))]) 0 1)
      ((Real.continuous_sin.comp_continuousOn hc).pow 2)⟩⟩

/-- Problem 36(b)(i): `∫₁^∞ sin(1/x) dx` diverges (`sin(1/x) ≥ (2/π)/x`). -/
theorem problem36_b_i : ¬ ∃ l, ImpTop (fun x => sin (1 / x)) 1 l := by
  rintro ⟨l, -, hl⟩
  have hpi := Real.pi_pos
  refine not_atTop_of_ge (N₀ := 1) (h := fun N => 2 / π * Real.log N) (fun N hN => ?_)
    (Real.tendsto_log_atTop.const_mul_atTop (by positivity)) ⟨l, hl⟩
  have hi1 : Integrable (fun x => sin (1 / x)) 1 N :=
    theorem3 hN fun x hx => Bridge.of_continuousAt (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_id (by linarith [hx.1] : (0:ℝ) < x).ne'))
  have hi2 := (theorem6 hN (integrable_inv one_pos hN) (2 / π))
  have := problem13_b hN hi1 hi2.1 fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : 1 / x ≤ π / 2 := by
      rw [div_le_iff₀ hx0]; nlinarith [Real.pi_gt_three, hx.1]
    have := Real.mul_le_sin (by positivity) h1
    linarith
  rw [hi2.2, integral_inv one_pos hN, Real.log_one, sub_zero] at this
  exact this

/-- Problem 36(b)(ii): `∫₁^∞ sin²(1/x) dx` converges (`0 ≤ sin²(1/x) ≤ 1/x²`). -/
theorem problem36_b_ii : ∃ l, ImpTop (fun x => sin (1 / x) ^ 2) 1 l := by
  refine comparison (problem25_a' (show (-2:ℝ) < -1 by norm_num)) (fun x _ => sq_nonneg _)
    (fun x hx => ?_) (fun N hN => theorem3 hN fun x hx => Bridge.of_continuousAt
      ((Real.continuous_sin.continuousAt.comp
        (continuousAt_const.div continuousAt_id (by linarith [hx.1] : (0:ℝ) < x).ne')).pow 2))
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_neg hx0.le, Real.rpow_two, ← one_div, show 1 / x ^ 2 = (1 / x) ^ 2 by ring]
  have h1 := Real.abs_sin_le_abs (x := 1 / x)
  rw [← sq_abs, ← sq_abs (1 / x)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-! ## Problem 37: `∫ log` and `∫ log sin` -/

/-- Problem 37(a): `∫₀¹ log x dx = -1` (improper at `0`). -/
theorem problem37_a : ImpLeft Real.log 0 1 (-1) := by
  refine ⟨fun ε h1 h2 => theorem3 h2 fun x hx => Bridge.of_continuousAt
    (Real.continuousAt_log (by linarith [hx.1])), ?_⟩
  rw [p19_above_iff]
  have hc : Continuous (fun ε : ℝ => (1 * Real.log 1 - 1) - (ε * Real.log ε - ε)) := by
    have := Real.continuous_mul_log; fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [Real.log_one, mul_zero, zero_sub, sub_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [ex_log_integral hε one_pos, Real.log_one]; ring

theorem p19_logsin_cont : ContinuousOn (fun x => Real.log (sin x)) (Ioo 0 π) :=
  ContinuousOn.log (by fun_prop) fun x hx => (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'

/-- Problem 37(b): `∫₀^π log(sin x) dx` converges (improper at both ends; split at `π/2`),
with the two halves equal to the Mathlib integrals. -/
theorem problem37_b :
    ImpLeft (fun x => Real.log (sin x)) 0 (π / 2) (∫ x in (0:ℝ)..π / 2, Real.log (sin x)) ∧
    ImpRight (fun x => Real.log (sin x)) (π / 2) π (∫ x in π / 2..π, Real.log (sin x)) := by
  have hpi := Real.pi_pos
  refine ⟨p19_impLeft_of_mathlib (by positivity) intervalIntegrable_log_sin
    (p19_logsin_cont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩),
    p19_impRight_of_mathlib (by linarith) intervalIntegrable_log_sin
    (p19_logsin_cont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)⟩

/-- `log(sin 2u) = log 2 + log(sin u) + log(cos u)` for `0 < u < π/2`. -/
theorem p19_log_sin_two {u : ℝ} (hu : u ∈ Ioo 0 (π / 2)) :
    Real.log (sin (2 * u)) = Real.log 2 + Real.log (sin u) + Real.log (cos u) := by
  have hs : 0 < sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hc : 0 < cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  rw [Real.sin_two_mul, Real.log_mul (by positivity) hc.ne', Real.log_mul (by norm_num) hs.ne']

/-- Problem 37(c): the substitution `x = 2u` gives
`∫₀^π log sin = 2∫₀^{π/2} log sin + 2∫₀^{π/2} log cos + π log 2`. -/
theorem problem37_c :
    ∫ x in (0:ℝ)..π, Real.log (sin x) = 2 * (∫ x in (0:ℝ)..π / 2, Real.log (sin x)) +
      2 * (∫ x in (0:ℝ)..π / 2, Real.log (cos x)) + π * Real.log 2 := by
  have hpi := Real.pi_pos
  have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := π / 2)
    (fun x => Real.log (sin x)) (show (2:ℝ) ≠ 0 by norm_num)
  rw [mul_zero, show 2 * (π / 2) = π by ring, smul_eq_mul] at h1
  have h2 : ∫ x in (0:ℝ)..π / 2, Real.log (sin (2 * x)) =
      ∫ x in (0:ℝ)..π / 2, (Real.log 2 + Real.log (sin x) + Real.log (cos x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (π / 2)).ae_notMem MeasureTheory.volume] with x hx hx'
    rw [uIoc_of_le (by positivity)] at hx'
    exact p19_log_sin_two ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  have i1 : IntervalIntegrable (fun x => Real.log (sin x)) MeasureTheory.volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  have i2 : IntervalIntegrable (fun x => Real.log (cos x)) MeasureTheory.volume 0 (π / 2) :=
    intervalIntegrable_log_cos
  have i0 : IntervalIntegrable (fun _ => Real.log 2) MeasureTheory.volume 0 (π / 2) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  rw [h2] at h1
  linarith

/-- `∫₀^{π/2} log cos = ∫₀^{π/2} log sin` and `∫₀^π log sin = 2∫₀^{π/2} log sin`
(from `cos x = sin(π/2 - x)` and `sin(π - x) = sin x`). -/
theorem p19_logsin_symm :
    ∫ x in (0:ℝ)..π / 2, Real.log (cos x) = ∫ x in (0:ℝ)..π / 2, Real.log (sin x) ∧
    ∫ x in (0:ℝ)..π, Real.log (sin x) = 2 * ∫ x in (0:ℝ)..π / 2, Real.log (sin x) := by
  constructor
  · have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun x => Real.log (sin x)) (π / 2)
    simp only [Real.sin_pi_div_two_sub, sub_self, sub_zero] at this
    exact this
  · have h := intervalIntegral.integral_comp_sub_left (a := π / 2) (b := π)
      (fun x => Real.log (sin x)) π
    simp only [Real.sin_pi_sub, sub_self, show π - π / 2 = π / 2 by ring] at h
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 2) (c := π)
      (f := fun x => Real.log (sin x)) intervalIntegrable_log_sin intervalIntegrable_log_sin
    linarith

/-- Problem 37(d): `∫₀^{π/2} log(cos x) dx = -(π/2) log 2` (also as an improper integral,
improper at `π/2`). -/
theorem problem37_d :
    ∫ x in (0:ℝ)..π / 2, Real.log (cos x) = -(π / 2) * Real.log 2 ∧
    ImpRight (fun x => Real.log (cos x)) 0 (π / 2) (-(π / 2) * Real.log 2) := by
  have hpi := Real.pi_pos
  obtain ⟨hc, hs⟩ := p19_logsin_symm
  have h := problem37_c
  rw [hs, hc] at h
  have hval : ∫ x in (0:ℝ)..π / 2, Real.log (cos x) = -(π / 2) * Real.log 2 := by
    rw [hc]; linarith
  refine ⟨hval, hval ▸ p19_impRight_of_mathlib (by positivity) intervalIntegrable_log_cos
    (ContinuousOn.log (by fun_prop) fun x hx =>
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩).ne')⟩

/-- Problem 37(e): `∫₀^π log(sin x) dx = -π log 2`; as an improper integral (split at `π/2`)
both halves equal `-(π/2) log 2`. -/
theorem problem37_e :
    ∫ x in (0:ℝ)..π, Real.log (sin x) = -π * Real.log 2 ∧
    ImpLeft (fun x => Real.log (sin x)) 0 (π / 2) (-(π / 2) * Real.log 2) ∧
    ImpRight (fun x => Real.log (sin x)) (π / 2) π (-(π / 2) * Real.log 2) := by
  obtain ⟨hc, hs⟩ := p19_logsin_symm
  obtain ⟨hd, -⟩ := problem37_d
  obtain ⟨h1, h2⟩ := problem37_b
  have hhalf : ∫ x in (0:ℝ)..π / 2, Real.log (sin x) = -(π / 2) * Real.log 2 := by rw [← hc, hd]
  have hsecond : ∫ x in π / 2..π, Real.log (sin x) = -(π / 2) * Real.log 2 := by
    have := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 2) (c := π)
      (f := fun x => Real.log (sin x)) intervalIntegrable_log_sin intervalIntegrable_log_sin
    rw [hs, hhalf] at this; linarith
  refine ⟨by rw [hs, hhalf]; ring, hhalf ▸ h1, hsecond ▸ h2⟩

/-! ## Problem 38: integration by parts for improper integrals -/

/-- Problem 38: `∫ₐ^∞ u'v = lim_{x→∞} u(x)v(x) - u(a)v(a) - ∫ₐ^∞ uv'` (the left side converging
when the right side does). -/
theorem problem38 {u u' v v' : ℝ → ℝ} {a L M : ℝ} (hu : ∀ x, HasDerivAtPoint u x (u' x))
    (hv : ∀ x, HasDerivAtPoint v x (v' x)) (hu' : Cont u') (hv' : Cont v')
    (huv : ApproachesAtTop (fun x => u x * v x) L) (h : ImpTop (fun x => u x * v' x) a M) :
    ImpTop (fun x => u' x * v x) a (L - u a * v a - M) := by
  have hvc : Cont v := fun x => Chapter09.theorem1 ⟨_, hv x⟩
  refine ⟨fun N hN => theorem3 hN fun x _ => Chapter06.theorem1_mul (hu' x) (hvc x), ?_⟩
  rw [p19_atTop_iff] at huv ⊢
  have h2 := p19_atTop_iff.mp h.2
  refine ((huv.sub_const (u a * v a)).sub h2).congr' ?_
  filter_upwards [eventually_gt_atTop a] with N hN
  have := theorem1 (f := u) (g := v) hN (fun x _ => hu x) (fun x _ => hv x) (fun x _ => hu' x)
    (fun x _ => hv' x)
  linarith


/-! ## Problem 39: the Gamma function -/

/-- Spivak's improper integrals over `(0, ∞)` have unique values. -/
theorem p19_impZeroTop_unique {f : ℝ → ℝ} {l l' : ℝ} (h : ImpZeroTop f l) (h' : ImpZeroTop f l') :
    l = l' := by
  obtain ⟨l₁, l₂, h1, h2, rfl⟩ := h
  obtain ⟨l₁', l₂', h1', h2', rfl⟩ := h'
  have e1 : l₁ = l₁' := tendsto_nhds_unique (p19_above_iff.mp h1.2) (p19_above_iff.mp h1'.2)
  have e2 : l₂ = l₂' := tendsto_nhds_unique (p19_atTop_iff.mp h2.2) (p19_atTop_iff.mp h2'.2)
  rw [e1, e2]

/-- A Mathlib-integrable function on `(0, ∞)`, continuous there, has Spivak's improper integral
`∫₀^∞` (split at `1`) equal to Mathlib's. -/
theorem p19_impZeroTop_of_mathlib {f : ℝ → ℝ} (hi : MeasureTheory.IntegrableOn f (Ioi 0))
    (hc : ContinuousOn f (Ioi 0)) : ImpZeroTop f (∫ x in Ioi 0, f x) := by
  refine ⟨∫ x in (0:ℝ)..1, f x, ∫ x in Ioi 1, f x,
    p19_impLeft_of_mathlib one_pos ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hi.mono_set Ioc_subset_Ioi_self)) (hc.mono Ioc_subset_Ioi_self),
    p19_impTop_of_mathlib (hi.mono_set (Ioi_subset_Ioi zero_le_one))
      (hc.mono fun x hx => mem_Ioi.mpr (lt_of_lt_of_le one_pos hx)), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.setIntegral_union
    Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi zero_le_one)), Ioc_union_Ioi_eq_Ioi zero_le_one]

theorem p19_gamma_cont (x : ℝ) : ContinuousOn (fun t => exp (-t) * t ^ (x - 1)) (Ioi 0) :=
  ContinuousOn.mul (by fun_prop) fun t ht =>
    (Real.continuousAt_rpow_const t (x - 1) (Or.inl (ne_of_gt ht))).continuousWithinAt

/-- Problem 39(a): for `x > 0` the improper integral `Γ(x) = ∫₀^∞ e^{-t} t^{x-1} dt` converges
(its value is Mathlib's `Real.Gamma x`), and its value is unique. -/
theorem problem39_a {x : ℝ} (hx : 0 < x) :
    ImpZeroTop (fun t => exp (-t) * t ^ (x - 1)) (Real.Gamma x) ∧
    ∀ l, ImpZeroTop (fun t => exp (-t) * t ^ (x - 1)) l → l = Real.Gamma x := by
  have h : ImpZeroTop (fun t => exp (-t) * t ^ (x - 1)) (Real.Gamma x) := by
    rw [Real.Gamma_eq_integral hx]
    exact p19_impZeroTop_of_mathlib (Real.GammaIntegral_convergent hx) (p19_gamma_cont x)
  exact ⟨h, fun l hl => p19_impZeroTop_unique hl h⟩

/-- Integration by parts for the Gamma integrand on `[ε, N]`:
`∫_ε^N e^{-t} t^x dt = ε^x e^{-ε} - N^x e^{-N} + x ∫_ε^N e^{-t} t^{x-1} dt`. -/
theorem p19_gamma_parts {x ε N : ℝ} (hε : 0 < ε) (hεN : ε < N) :
    integral (fun t => exp (-t) * t ^ (x + 1 - 1)) ε N =
      ε ^ x * exp (-ε) - N ^ x * exp (-N) + x * integral (fun t => exp (-t) * t ^ (x - 1)) ε N := by
  have hpos : ∀ t ∈ Icc ε N, t ≠ 0 := fun t ht => (lt_of_lt_of_le hε ht.1).ne'
  have h := theorem1 (f := fun t => t ^ x) (f' := fun t => x * t ^ (x - 1))
    (g := fun t => -exp (-t)) (g' := fun t => exp (-t)) hεN
    (fun t ht => Bridge.of_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl (hpos t ht))))
    (fun t _ => p19_hd ((hasDerivAt_neg t).exp.neg) (by ring))
    (fun t ht => Bridge.of_continuousAt (continuousAt_const.mul
      (Real.continuousAt_rpow_const t (x - 1) (Or.inl (hpos t ht)))))
    (fun t _ => Bridge.of_continuousAt (by fun_prop))
  beta_reduce at h
  have hint : Integrable (fun t => exp (-t) * t ^ (x - 1)) ε N :=
    p19_integrable_of_contOn hεN ((p19_gamma_cont x).mono fun t ht => lt_of_lt_of_le hε ht.1)
  have e1 : (fun t => exp (-t) * t ^ (x + 1 - 1)) = fun t => t ^ x * exp (-t) := by
    funext t; rw [add_sub_cancel_right, mul_comm]
  have e2 : (fun t => x * t ^ (x - 1) * -exp (-t)) = fun t => -x * (exp (-t) * t ^ (x - 1)) := by
    funext t; ring
  rw [e1, h, e2, (theorem6 hεN hint (-x)).2]
  ring

/-- Problem 39(b): `Γ(x + 1) = xΓ(x)`, via integration by parts on `[ε, 1]` and `[1, N]`
(the improper version, Problem 38): if `∫₀^∞ e^{-t}t^{x-1} = l` then `∫₀^∞ e^{-t}t^x = xl`. -/
theorem problem39_b {x : ℝ} (hx : 0 < x) {l : ℝ} (h : ImpZeroTop (fun t => exp (-t) * t ^ (x - 1)) l) :
    ImpZeroTop (fun t => exp (-t) * t ^ (x + 1 - 1)) (x * l) := by
  obtain ⟨l₁, l₂, h1, h2, rfl⟩ := h
  refine ⟨-exp (-1) + x * l₁, exp (-1) + x * l₂, ⟨fun ε hε1 hε2 => p19_integrable_of_contOn hε2
      ((p19_gamma_cont (x + 1)).mono fun t ht => lt_of_lt_of_le hε1 ht.1), ?_⟩,
    ⟨fun N hN => p19_integrable_of_contOn hN
      ((p19_gamma_cont (x + 1)).mono fun t ht => lt_of_lt_of_le one_pos ht.1), ?_⟩, by ring⟩
  · rw [p19_above_iff]
    have hlim : Tendsto (fun ε : ℝ => ε ^ x * exp (-ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => ε ^ x * exp (-ε)) 0 :=
        (Real.continuousAt_rpow_const 0 x (Or.inr hx.le)).mul (by fun_prop)
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow hx.ne'] using this
    have h1' := p19_above_iff.mp h1.2
    have := (hlim.sub_const (1 ^ x * exp (-1))).add (h1'.const_mul x)
    rw [Real.one_rpow, one_mul, zero_sub] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    rw [p19_gamma_parts hε.1 hε.2, Real.one_rpow, one_mul]
  · rw [p19_atTop_iff]
    have hlim : Tendsto (fun N : ℝ => N ^ x * exp (-N)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero x 1 one_pos
      simpa using this
    have h2' := p19_atTop_iff.mp h2.2
    have := ((tendsto_const_nhds (x := 1 ^ x * exp (-1))).sub hlim).add (h2'.const_mul x)
    rw [Real.one_rpow, one_mul, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    rw [p19_gamma_parts one_pos hN, Real.one_rpow, one_mul]

/-- Problem 39(b) for the values: `Γ(x + 1) = xΓ(x)` for `x > 0`. -/
theorem problem39_b' {x : ℝ} (hx : 0 < x) : Real.Gamma (x + 1) = x * Real.Gamma x :=
  ((problem39_a (by linarith : 0 < x + 1)).2 _ (problem39_b hx (problem39_a hx).1)).symm

/-- Problem 39(c): `Γ(1) = 1` (`∫₀^∞ e^{-t} dt = 1`), hence `Γ(n + 1) = n!` for every natural
number `n`, i.e. `Γ(n) = (n - 1)!`. -/
theorem problem39_c :
    ImpZeroTop (fun t => exp (-t) * t ^ ((1:ℝ) - 1)) 1 ∧
    ∀ n : ℕ, ImpZeroTop (fun t => exp (-t) * t ^ ((n : ℝ) + 1 - 1)) n.factorial := by
  have h1 : ImpZeroTop (fun t => exp (-t) * t ^ ((1:ℝ) - 1)) 1 := by
    have e : (fun t : ℝ => exp (-t) * t ^ ((1:ℝ) - 1)) = fun t => exp (-t) := by
      funext t; rw [sub_self, Real.rpow_zero, mul_one]
    have hP : Primitive (fun t => -exp (-t)) (fun t => exp (-t)) univ := prim fun t _ => by
      refine (hasDerivAt_neg t).exp.neg.congr_deriv ?_; ring
    have hI : ∀ p q, integral (fun t => exp (-t)) p q = exp (-p) - exp (-q) := fun p q => by
      rw [integral_eq_sub_all (by fun_prop) hP]; ring
    rw [e]
    refine ⟨1 - exp (-1), exp (-1), ⟨fun ε _ h => theorem3 h fun x _ =>
      Bridge.of_continuousAt (by fun_prop), ?_⟩, ⟨fun N h => theorem3 h fun x _ =>
      Bridge.of_continuousAt (by fun_prop), ?_⟩, by ring⟩
    · rw [p19_above_iff]
      simp only [hI]
      have := ((continuous_exp.comp continuous_neg).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this.sub_const (exp (-1))
    · rw [p19_atTop_iff]
      simp only [hI]
      have := (tendsto_const_nhds (x := exp (-1))).sub
        (Real.tendsto_exp_neg_atTop_nhds_zero)
      simpa using this
  refine ⟨h1, fun n => ?_⟩
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    have := problem39_b (x := (n : ℝ) + 1) (by positivity) ih
    rw [Nat.factorial_succ]
    push_cast
    convert this using 1

/-! ## Problem 44 -/

/-- Problem 44(a): the substitution `u = tˣ` gives `Γ(x) = (1/x) ∫₀^∞ e^{-u^{1/x}} du`
(`x > 0`), as an improper integral in Spivak's sense. -/
theorem problem44_a {x : ℝ} (hx : 0 < x) :
    ImpZeroTop (fun u => exp (-u ^ (1 / x))) (x * Real.Gamma x) := by
  have hval : ∫ u in Ioi (0:ℝ), exp (-u ^ (1 / x)) = x * Real.Gamma x := by
    have := integral_rpow_mul_exp_neg_rpow (p := 1 / x) (q := 0) (by positivity) (by norm_num)
    simp only [Real.rpow_zero, one_mul, zero_add, one_div_one_div] at this
    rw [this]
  have hint : MeasureTheory.IntegrableOn (fun u => exp (-u ^ (1 / x))) (Ioi 0) := by
    by_contra hne
    rw [MeasureTheory.integral_undef hne] at hval
    have := Real.Gamma_pos_of_pos hx
    nlinarith
  rw [← hval]
  exact p19_impZeroTop_of_mathlib hint (ContinuousOn.rexp (ContinuousOn.neg fun u hu =>
    (Real.continuousAt_rpow_const u (1 / x) (Or.inl (ne_of_gt hu))).continuousWithinAt))

/-- Problem 44(b): `Γ(½) = √π`; by (a), `Γ(½) = 2 ∫₀^∞ e^{-u²} du` (the integral of
Problem 41). -/
theorem problem44_b :
    ImpZeroTop (fun t => exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) (√π) ∧
    ImpZeroTop (fun u => exp (-u ^ 2)) (1 / 2 * Real.Gamma (1 / 2)) ∧ Real.Gamma (1 / 2) = √π := by
  refine ⟨Real.Gamma_one_half_eq ▸ (problem39_a (by norm_num)).1, ?_, Real.Gamma_one_half_eq⟩
  have := problem44_a (x := 1 / 2) (by norm_num)
  have e : (fun u : ℝ => exp (-u ^ (1 / (1 / 2 : ℝ)))) = fun u => exp (-u ^ 2) := by
    funext u; rw [show (1:ℝ) / (1 / 2) = (2:ℕ) by norm_num, Real.rpow_natCast]
  rwa [e] at this


/-! ## Problem 40: Wallis' product -/

/-- `Sₙ = ∫₀^{π/2} sinⁿ x dx`. -/
noncomputable def wallisS (n : ℕ) : ℝ := integral (fun x => sin x ^ n) 0 (π / 2)

/-- Problem 40(a): `∫₀^{π/2} sinⁿ⁺² = (n+1)/(n+2) ∫₀^{π/2} sinⁿ` (the reduction formula). -/
theorem problem40_a (n : ℕ) : wallisS (n + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * wallisS n := by
  unfold wallisS
  rw [reduction_sin_integral n (by positivity : (0:ℝ) < π / 2)]
  simp [Real.cos_pi_div_two, Real.sin_zero]

theorem p19_wallisS0 : wallisS 0 = π / 2 := by
  unfold wallisS
  simp only [pow_zero]
  rw [(integral_const (by positivity : (0:ℝ) < π / 2) 1).2]; ring

theorem p19_wallisS1 : wallisS 1 = 1 := by
  unfold wallisS
  simp only [pow_one]
  rw [integral_eq_sub_all Real.continuous_sin table_sin]
  simp [Real.cos_pi_div_two]

/-- Problem 40(b): `∫₀^{π/2} sin²ⁿ⁺¹ = (2/3)(4/5)⋯(2n/(2n+1))` and
`∫₀^{π/2} sin²ⁿ = (π/2)(1/2)(3/4)⋯((2n-1)/2n)`. -/
theorem problem40_b (n : ℕ) :
    wallisS (2 * n + 1) = ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 2) / (2 * i + 3)) ∧
    wallisS (2 * n) = π / 2 * ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 1) / (2 * i + 2)) := by
  induction n with
  | zero => simp [p19_wallisS0, p19_wallisS1]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring,
      problem40_a, problem40_a, ih.1, ih.2, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    constructor <;> ring

/-- The Wallis products `W n = (2/1)(2/3)(4/3)(4/5)⋯(2n/(2n-1))(2n/(2n+1))`. -/
noncomputable def wallisW (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)))

/-- Problem 40(b), conclusion: `π/2 = W n · ∫₀^{π/2} sin²ⁿ / ∫₀^{π/2} sin²ⁿ⁺¹`. -/
theorem problem40_b' (n : ℕ) : π / 2 = wallisW n * (wallisS (2 * n) / wallisS (2 * n + 1)) := by
  have key : wallisW n * wallisS (2 * n) = π / 2 * wallisS (2 * n + 1) := by
    induction n with
    | zero => simp [wallisW, p19_wallisS0, p19_wallisS1]
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring,
        problem40_a, problem40_a, wallisW, Finset.prod_range_succ, ← wallisW]
      push_cast
      rw [show (2 * (n : ℝ) + 1 + 2) = 2 * n + 3 by ring]
      have e : ∀ W S : ℝ, W * ((2 * (n : ℝ) + 2) / (2 * n + 1) * ((2 * n + 2) / (2 * n + 3))) *
          ((2 * n + 1) / (2 * n + 2) * S) = (W * S) * ((2 * n + 2) / (2 * n + 3)) := by
        intro W S
        have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
        have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
        field_simp
      rw [e, ih]; ring
  have hpos : 0 < wallisS (2 * n + 1) := by
    rw [(problem40_b n).1]; exact Finset.prod_pos fun i _ => by positivity
  rw [← mul_div_assoc, key]; field_simp

theorem p19_sin_pow_integrable (n : ℕ) : Integrable (fun x => sin x ^ n) 0 (π / 2) :=
  integrable_of_continuous (by fun_prop) (by positivity)

/-- `S_{m+1} ≤ S_m` (from `0 ≤ sin x ≤ 1` on `[0, π/2]`). -/
theorem p19_wallisS_anti (m : ℕ) : wallisS (m + 1) ≤ wallisS m :=
  problem13_b (by positivity) (p19_sin_pow_integrable m) (p19_sin_pow_integrable (m + 1))
    fun x hx => by
      have h0 : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg h0 m) (Real.sin_le_one x)

/-- Problem 40(c): for `n ≥ 1`, `1 ≤ ∫₀^{π/2} sin²ⁿ / ∫₀^{π/2} sin²ⁿ⁺¹ ≤ 1 + 1/(2n)`. -/
theorem problem40_c {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ wallisS (2 * n) / wallisS (2 * n + 1) ∧
      wallisS (2 * n) / wallisS (2 * n + 1) ≤ 1 + 1 / (2 * n) := by
  have hpos : 0 < wallisS (2 * n + 1) := by
    rw [(problem40_b n).1]; exact Finset.prod_pos fun i _ => by positivity
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := p19_wallisS_anti (2 * (m + 1))
  have h2 := p19_wallisS_anti (2 * m + 1)
  have hrec := problem40_a (2 * m + 1)
  rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at *
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    push_cast at hrec ⊢
    have : wallisS (2 * m + 1) = (2 * (m : ℝ) + 3) / (2 * m + 2) * wallisS (2 * (m + 1) + 1) := by
      rw [hrec]; field_simp; ring
    rw [this] at h2
    have e : (1 + 1 / (2 * ((m : ℝ) + 1))) = (2 * (m : ℝ) + 3) / (2 * m + 2) := by field_simp; ring
    rw [e]; linarith

/-- Problem 40(c), Wallis' product: `W n → π/2`. -/
theorem problem40_wallis : Tendsto wallisW atTop (𝓝 (π / 2)) := by
  have hq : Tendsto (fun n : ℕ => wallisS (2 * n) / wallisS (2 * n + 1)) atTop (𝓝 1) := by
    have hup : Tendsto (fun n : ℕ => 1 + 1 / (2 * (n : ℝ))) atTop (𝓝 1) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).const_add 1
      simp only [add_zero] at this
      refine this.congr fun n => ?_
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn using (problem40_c hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (problem40_c hn).2
  have := (tendsto_const_nhds (x := π / 2)).div hq one_ne_zero
  rw [div_one] at this
  refine this.congr fun n => ?_
  have hpos : 0 < wallisS (2 * n) := by
    rw [(problem40_b n).2]
    exact mul_pos (by positivity) (Finset.prod_pos fun i _ => by positivity)
  have hpos' : 0 < wallisS (2 * n + 1) := by
    rw [(problem40_b n).1]; exact Finset.prod_pos fun i _ => by positivity
  show π / 2 / (wallisS (2 * n) / wallisS (2 * n + 1)) = wallisW n
  rw [problem40_b' n]; field_simp

/-- `P n = (2·4⋯2n)/(1·3⋯(2n-1))`. -/
noncomputable def wallisP (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 2) / (2 * i + 1))

theorem p19_wallisW_P (n : ℕ) : wallisW n = wallisP n ^ 2 / (2 * n + 1) := by
  induction n with
  | zero => simp [wallisW, wallisP]
  | succ n ih =>
    rw [wallisW, Finset.prod_range_succ, ← wallisW, ih]
    simp only [wallisP, Finset.prod_range_succ]
    push_cast
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    field_simp
    ring

/-- Problem 40(d): `(1/√n) · (2·4⋯2n)/(1·3⋯(2n-1)) → √π`. -/
theorem problem40_d : Tendsto (fun n : ℕ => 1 / √n * wallisP n) atTop (𝓝 (√π)) := by
  have h2 : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / n) atTop (𝓝 2) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 2
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hsq : Tendsto (fun n : ℕ => wallisP n ^ 2 / n) atTop (𝓝 π) := by
    have := problem40_wallis.mul h2
    rw [show π / 2 * 2 = π by ring] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [p19_wallisW_P]
    have : (n : ℝ) ≠ 0 := by positivity
    have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have := (Real.continuous_sqrt.tendsto π).comp hsq
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hP : 0 ≤ wallisP n := Finset.prod_nonneg fun i _ => by positivity
  simp only [Function.comp]
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hP]
  ring


/-! ## Problem 41: `∫₀^∞ e^{-x²} dx = √π/2` -/

/-- `Iₙ = ∫₀¹ (1 - x²)ⁿ dx`. -/
noncomputable def gaussI (n : ℕ) : ℝ := integral (fun x => (1 - x ^ 2) ^ n) 0 1

/-- The value `(π/2)(1/2)(3/4)⋯((2n-1)/(2n))` of `∫₀^∞ dx/(1 + x²)ⁿ⁺¹`. -/
noncomputable def gaussK (n : ℕ) : ℝ := π / 2 * ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 1) / (2 * i + 2))

/-- A nonnegative function with `∫₀^∞ g = l` has `∫₀ᴺ g ≤ l`. -/
theorem p19_le_of_impTop {g : ℝ → ℝ} {l : ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) (h : ImpTop g 0 l) {N : ℝ}
    (hN : 0 < N) : integral g 0 N ≤ l := by
  have hlim := p19_atTop_iff.mp h.2
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact int_mono_right (h.1 M (by linarith)) (fun t ht => hg0 t ht.1) hN.le hM

theorem p19_tendsto_div_pow {m : ℕ} :
    Tendsto (fun N : ℝ => N / (N ^ 2 + 1) ^ (m + 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with N hN; positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : N ^ 2 ≤ (N ^ 2 + 1) ^ (m + 1) := by
      calc N ^ 2 ≤ N ^ 2 + 1 := by linarith
        _ ≤ (N ^ 2 + 1) ^ (m + 1) := le_self_pow₀ (by nlinarith) (by omega)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- Problem 41(a): `∫₀¹ (1 - x²)ⁿ dx = (2/3)(4/5)⋯(2n/(2n+1))` and
`∫₀^∞ dx/(1 + x²)ⁿ⁺¹ = (π/2)(1/2)(3/4)⋯((2n-1)/(2n))` (by reduction formulas). -/
theorem problem41_a (n : ℕ) :
    gaussI n = ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 2) / (2 * i + 3)) ∧
    ImpTop (fun x => 1 / (1 + x ^ 2) ^ (n + 1)) 0 (gaussK n) := by
  constructor
  · induction n with
    | zero =>
      simp only [gaussI, pow_zero, Finset.range_zero, Finset.prod_empty]
      rw [(integral_const one_pos 1).2]; ring
    | succ n ih =>
      rw [Finset.prod_range_succ, ← ih]
      -- `(x(1 - x²)ⁿ⁺¹)' = (2n+3)(1 - x²)ⁿ⁺¹ - (2n+2)(1 - x²)ⁿ`
      have hP : Primitive (fun x => x * (1 - x ^ 2) ^ (n + 1))
          (fun x => (2 * (n : ℝ) + 3) * (1 - x ^ 2) ^ (n + 1) - (2 * n + 2) * (1 - x ^ 2) ^ n) univ :=
        prim fun x _ => by
          refine ((hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x).const_sub 1).pow (n + 1))).congr_deriv ?_
          simp only [Pi.pow_apply]
          push_cast
          rw [pow_succ (1 - x ^ 2) n]
          ring
      have h0 := integral_eq_sub_all (by fun_prop) hP 0 1
      rw [integral_sub_all (cont_of (by fun_prop)) (cont_of (by fun_prop)),
        integral_mul_all (cont_of (by fun_prop)), integral_mul_all (cont_of (by fun_prop))] at h0
      simp only [gaussI]
      have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      norm_num at h0
      field_simp
      linarith
  · induction n with
    | zero =>
      simp only [gaussK, Finset.range_zero, Finset.prod_empty, mul_one, zero_add, pow_one]
      exact Chapter14.problem25_d
    | succ m ih =>
      refine ⟨fun N hN => theorem3 hN fun x _ => Bridge.of_continuousAt (by
        exact continuousAt_const.div (by fun_prop) (by positivity)), ?_⟩
      rw [p19_atTop_iff]
      have h2 := p19_atTop_iff.mp ih.2
      have hlim := ((p19_tendsto_div_pow (m := m)).const_mul (1 / (2 * (m : ℝ) + 2))).add
        (h2.const_mul ((2 * (m : ℝ) + 1) / (2 * m + 2)))
      rw [mul_zero, zero_add] at hlim
      have hK : (2 * (m : ℝ) + 1) / (2 * m + 2) * gaussK m = gaussK (m + 1) := by
        simp only [gaussK, Finset.prod_range_succ]; ring
      rw [hK] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have e1 : (fun x : ℝ => 1 / (1 + x ^ 2) ^ (m + 1 + 1)) = fun x => 1 / (x ^ 2 + 1) ^ (m + 2) := by
        funext x; rw [add_comm (1:ℝ)]
      have e2 : (fun x : ℝ => 1 / (1 + x ^ 2) ^ (m + 1)) = fun x => 1 / (x ^ 2 + 1) ^ (m + 1) := by
        funext x; rw [add_comm (1:ℝ)]
      rw [e1, reduction_inv_integral m hN, ← e2]
      simp

/-- Problem 41(b): `1 - x² ≤ e^{-x²}` and `e^{-x²} ≤ 1/(1 + x²)` (both for all `x`, in
particular on `[0, 1]` and `[0, ∞)`). -/
theorem problem41_b (x : ℝ) : 1 - x ^ 2 ≤ exp (-x ^ 2) ∧ exp (-x ^ 2) ≤ 1 / (1 + x ^ 2) := by
  constructor
  · linarith [Real.add_one_le_exp (-x ^ 2)]
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (x ^ 2)])

theorem p19_gauss_cont : Continuous (fun y : ℝ => exp (-y ^ 2)) := by fun_prop

/-- `∫₀^∞ e^{-y²} dy` converges (comparison with `1/(1 + y²)`). -/
theorem p19_gauss_conv : ∃ G, ImpTop (fun y => exp (-y ^ 2)) 0 G :=
  comparison Chapter14.problem25_d (fun x _ => (exp_pos _).le) (fun x _ => (problem41_b x).2)
    (fun N hN => integrable_of_continuous p19_gauss_cont hN)

/-- `∫₀^{√n·b} e^{-y²} dy = √n ∫₀^b e^{-nt²} dt` (substitution `y = √n t`). -/
theorem p19_gauss_scale {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    integral (fun y => exp (-y ^ 2)) 0 (√n * b) = √n * integral (fun t => exp (-t ^ 2) ^ n) 0 b := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have e : (fun t => exp (-(√(n : ℝ) * t + 0) ^ 2)) = fun t => exp (-t ^ 2) ^ n := by
    funext t
    rw [← Real.exp_nat_mul, add_zero, mul_pow, Real.sq_sqrt (by positivity)]; ring_nf
  have hi : Integrable (fun t => exp (-(√(n : ℝ) * t + 0) ^ 2)) 0 b := by
    rw [e]; exact integrable_of_continuous (by fun_prop) hb
  obtain ⟨-, hv⟩ := integral_affine (α := √(n : ℝ)) (β := 0) (f := fun y => exp (-y ^ 2)) hs hb hi
  simp only [mul_zero, add_zero] at hv
  rw [hv]
  congr 1
  simp only [add_zero] at e
  rw [e]

/-- Problem 41(c): with `G = ∫₀^∞ e^{-y²} dy`,
`√n Iₙ ≤ ∫₀^{√n} e^{-y²} dy ≤ G ≤ √n ∫₀^∞ dx/(1 + x²)ⁿ` (here `n ≥ 1`). -/
theorem problem41_c {G : ℝ} (hG : ImpTop (fun y => exp (-y ^ 2)) 0 G) (n : ℕ) :
    √((n + 1 : ℕ) : ℝ) * gaussI (n + 1) ≤ integral (fun y => exp (-y ^ 2)) 0 √((n + 1 : ℕ) : ℝ) ∧
    integral (fun y => exp (-y ^ 2)) 0 √((n + 1 : ℕ) : ℝ) ≤ G ∧
    G ≤ √((n + 1 : ℕ) : ℝ) * gaussK n := by
  have hn : 0 < n + 1 := by omega
  have hs : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hnn : ∀ x, 0 ≤ x → 0 ≤ exp (-x ^ 2) := fun x _ => (exp_pos _).le
  refine ⟨?_, p19_le_of_impTop hnn hG hs, ?_⟩
  · have := p19_gauss_scale hn one_pos
    rw [mul_one] at this
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    exact problem13_b one_pos (integrable_of_continuous (by fun_prop) one_pos)
      (integrable_of_continuous (by fun_prop) one_pos) fun x hx =>
      pow_le_pow_left₀ (by nlinarith [hx.1, hx.2]) (problem41_b x).1 _
  · -- every `∫₀ᴺ e^{-y²}` is at most `√n Kₙ`
    have hK := (problem41_a n).2
    have hbound : ∀ N, 0 < N → integral (fun y => exp (-y ^ 2)) 0 N ≤ √((n + 1 : ℕ) : ℝ) * gaussK n := by
      intro N hN
      have hb : 0 < N / √((n + 1 : ℕ) : ℝ) := by positivity
      have := p19_gauss_scale hn hb
      rw [mul_div_cancel₀ _ hs.ne'] at this
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      refine le_trans (problem13_b hb (integrable_of_continuous
        (continuous_const.div (by fun_prop) (fun x => by positivity)) hb)
        (integrable_of_continuous (by fun_prop) hb) fun x hx => ?_)
        (p19_le_of_impTop (fun x _ => by positivity) hK hb)
      show exp (-x ^ 2) ^ (n + 1) ≤ 1 / (1 + x ^ 2) ^ (n + 1)
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (exp_pos _).le (problem41_b x).2 _
    exact le_of_tendsto (p19_atTop_iff.mp hG.2)
      (by filter_upwards [eventually_gt_atTop 0] with N hN using hbound N hN)

/-- Problem 41(d): `∫₀^∞ e^{-y²} dy = √π/2` (squeeze (c) using Problem 40(d)). -/
theorem problem41_d : ImpTop (fun y => exp (-y ^ 2)) 0 (√π / 2) := by
  obtain ⟨G, hG⟩ := p19_gauss_conv
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  -- `Iₙ = Pₙ/(2n+1)` and `Kₙ = (π/2)/Pₙ` with `Pₙ` Wallis' product of Problem 40(d)
  have hI : ∀ n, gaussI n = wallisP n / (2 * n + 1) := by
    intro n
    rw [(problem41_a n).1]
    induction n with
    | zero => simp [wallisP]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [wallisP, Finset.prod_range_succ]
      push_cast
      have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      field_simp; ring
  have hP : ∀ n, 0 < wallisP n := fun n => Finset.prod_pos fun i _ => by positivity
  have hK : ∀ n, gaussK n = π / 2 / wallisP n := by
    intro n
    rw [eq_div_iff (hP n).ne']
    simp only [gaussK, wallisP]
    rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => by field_simp), mul_one]
  have hW := problem40_d
  -- lower bounds `√(n+1) I_{n+1} → √π/2`
  have hlow : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ) * gaussI (n + 1)) atTop (𝓝 (√π / 2)) := by
    have h1 := (hW.comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      have h3 := (this.const_add 2).inv₀ (by norm_num)
      simp only [add_zero] at h3
      rw [inv_eq_one_div] at h3
      refine h3.congr fun n => ?_
      simp only [Function.comp]
      have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have := h1.mul h2
    rw [show √π * (1 / 2) = √π / 2 by ring] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [hI]
    have hs : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hm : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    generalize √((n + 1 : ℕ) : ℝ) = s at *
    rw [← hsq]
    field_simp
  -- upper bounds `√(n+1) Kₙ → √π/2`
  have hup : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ) * gaussK n) atTop (𝓝 (√π / 2)) := by
    have hr : Tendsto (fun n : ℕ => √((n + 1 : ℕ) : ℝ) / √(n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
        simp only [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have : (n : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      have := (Real.continuous_sqrt.tendsto 1).comp h0
      rw [Real.sqrt_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp]
      rw [Real.sqrt_div' _ (by positivity)]
    have := (tendsto_const_nhds (x := π / 2)).mul (hr.div hW hpi.ne')
    have e : π / 2 * (1 / √π) = √π / 2 := by
      have h2 := Real.sq_sqrt Real.pi_pos.le
      have h0 := hpi
      generalize √π = r at *
      rw [← h2]; field_simp
    rw [e] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    show π / 2 * ((√((n + 1 : ℕ) : ℝ) / √(n : ℝ)) / (1 / √(n : ℝ) * wallisP n)) =
      √((n + 1 : ℕ) : ℝ) * gaussK n
    rw [hK]
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have := hP n
    field_simp
  have hGval : G = √π / 2 := by
    apply le_antisymm
    · exact ge_of_tendsto hup (Filter.Eventually.of_forall fun n => (problem41_c hG n).2.2)
    · exact le_of_tendsto hlow (Filter.Eventually.of_forall fun n =>
        (problem41_c hG n).1.trans (problem41_c hG n).2.1)
  rwa [← hGval]


/-! ## Problem 42: `∫₀^∞ sin x/x dx = π/2` -/

/-- The Riemann–Lebesgue lemma for a function continuous on `[a, b]` (Mathlib's version for
Fourier integrals, imaginary part): `∫ₐᵇ g(t) sin(μt) dt → 0` as `μ → ∞`. -/
theorem p19_riemann_lebesgue {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun μ => ∫ t in a..b, g t * sin (μ * t)) atTop (𝓝 0) := by
  set F : ℝ → ℂ := (Ioc a b).indicator (fun t => (g t : ℂ)) with hF
  have hgi : MeasureTheory.IntegrableOn g (Ioc a b) :=
    (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hFi : MeasureTheory.Integrable F := by
    rw [hF, MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact hgi.ofReal
  have hRL := Real.tendsto_integral_exp_smul_cocompact F
  have hmu : Tendsto (fun μ : ℝ => μ / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  have h2 := (Complex.continuous_im.tendsto 0).comp (hRL.comp hmu)
  simp only [Complex.zero_im] at h2
  have h3 := h2.neg
  rw [neg_zero] at h3
  refine h3.congr fun μ => ?_
  simp only [Function.comp]
  have hint : MeasureTheory.Integrable (fun v : ℝ => fourierChar (-(v * (μ / (2 * π)))) • F v) := by
    refine MeasureTheory.Integrable.mono' hFi.norm
      ((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
        hFi.aestronglyMeasurable) (Filter.Eventually.of_forall fun v => ?_)
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  have e := integral_im hint
  simp only [RCLike.im_to_complex] at e
  rw [← e, intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_neg]
  congr 1; funext t
  simp only [hF, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  by_cases ht : t ∈ Ioc a b
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    rw [show 2 * π * -(t * (μ / (2 * π))) = -(μ * t) by field_simp, Real.sin_neg]
    ring
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp

theorem p19_sx_bdd (u : ℝ) : |sin u / u| ≤ 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [abs_div, div_le_one (abs_pos.mpr hu)]; exact Real.abs_sin_le_abs

theorem p19_sx_int (a b : ℝ) : IntervalIntegrable (fun u => sin u / u) MeasureTheory.volume a b :=
  p19_bdd_intervalIntegrable (by fun_prop) p19_sx_bdd a b

theorem p19_sx_contOn {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) : ContinuousOn (fun u => sin u / u) s :=
  ContinuousOn.div (by fun_prop) continuousOn_id hs

/-- Problem 42(a): integration by parts,
`∫ₐᵇ sin x/x dx = cos a/a - cos b/b - ∫ₐᵇ cos x/x² dx` (`0 < a < b`). -/
theorem problem42_a_parts {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    integral (fun x => sin x / x) a b = cos a / a - cos b / b - integral (fun x => cos x / x ^ 2) a b := by
  have hpos : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (lt_of_lt_of_le ha hx.1).ne'
  have h := theorem1 (f := fun x => 1 / x) (f' := fun x => -1 / x ^ 2) (g := fun x => -cos x)
    (g' := sin) hab (fun x hx => p19_hd ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) (hpos x hx))
      (by ring)) (fun x _ => p19_hd (hasDerivAt_cos x).neg (by ring))
    (fun x hx => Bridge.of_continuousAt (continuousAt_const.div (by fun_prop) (pow_ne_zero 2 (hpos x hx))))
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
  have e1 : (fun x => 1 / x * sin x) = fun x => sin x / x := by funext x; ring
  have e2 : (fun x => -1 / x ^ 2 * -cos x) = fun x => cos x / x ^ 2 := by funext x; ring
  beta_reduce at h
  rw [e1, e2] at h
  rw [h]; ring

/-- Problem 42(a): `∫₀^∞ sin x/x dx` exists (near `0` the integrand is bounded; near `∞` use the
integration by parts, `cos b/b → 0` and `∫₁^∞ cos x/x²` converges absolutely). -/
theorem problem42_a : ∃ L, ImpZeroTop (fun x => sin x / x) L := by
  have hl1 := p19_impLeft_of_mathlib one_pos (p19_sx_int 0 1)
    (p19_sx_contOn fun x hx => hx.1.ne')
  -- `∫₁^∞ cos x/x²` converges
  have hcI : MeasureTheory.IntegrableOn (fun x => cos x / x ^ 2) (Ioi 1) := by
    refine MeasureTheory.Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num)
      one_pos) ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
        pow_ne_zero 2 (lt_trans one_pos hx).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans one_pos hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < x ^ 2), Real.rpow_neg hx0.le,
      Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) (by positivity)
  have hM := p19_impTop_of_mathlib hcI (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
    pow_ne_zero 2 (lt_of_lt_of_le one_pos hx).ne')
  have hcN : Tendsto (fun N : ℝ => cos N / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℝ => -N⁻¹) (h := fun N : ℝ => N⁻¹)
      ?_ tendsto_inv_atTop_zero ?_ ?_
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    · filter_upwards [eventually_gt_atTop 0] with N hN
      rw [le_div_iff₀ hN]; simp only [neg_mul, inv_mul_cancel₀ hN.ne']
      linarith [Real.neg_one_le_cos N]
    · filter_upwards [eventually_gt_atTop 0] with N hN
      rw [div_le_iff₀ hN, inv_mul_cancel₀ hN.ne']; exact Real.cos_le_one N
  have htop : ImpTop (fun x => sin x / x) 1 (cos 1 / 1 - 0 - ∫ x in Ioi 1, cos x / x ^ 2) := by
    refine ⟨fun N hN => p19_integrable_of_contOn hN
      (p19_sx_contOn fun x hx => (lt_of_lt_of_le one_pos hx.1).ne'), ?_⟩
    rw [p19_atTop_iff]
    have := ((hcN.const_sub (cos 1 / 1)).sub (p19_atTop_iff.mp hM.2))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    rw [problem42_a_parts one_pos hN]
  exact ⟨_, _, _, hl1, htop, rfl⟩


/-- The Dirichlet kernel `1 + 2 ∑_{k=1}^n cos kt`. -/
noncomputable def dirK (n : ℕ) (t : ℝ) : ℝ := 1 + 2 * ∑ k ∈ Finset.range n, cos (((k + 1 : ℕ) : ℝ) * t)

theorem p19_dirK_cont (n : ℕ) : Continuous (dirK n) := by unfold dirK; fun_prop

/-- `sin((n + ½)t)/sin(t/2) = 1 + 2 ∑_{k=1}^n cos kt` where `sin(t/2) ≠ 0` (Problem 15-33). -/
theorem p19_dirK_eq (n : ℕ) {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    sin ((n + 1 / 2) * t) / sin (t / 2) = dirK n t := by
  have := Chapter15.problem33_b n ht
  unfold dirK
  rw [div_eq_iff ht]
  rw [eq_div_iff (mul_ne_zero two_ne_zero ht)] at this
  linarith

theorem p19_dirK_integral (n : ℕ) : ∫ t in (0:ℝ)..π, dirK n t = π := by
  unfold dirK
  have hc : ∀ k : ℕ, ∫ t in (0:ℝ)..π, cos (((k + 1 : ℕ) : ℝ) * t) = 0 := fun k => by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) hk, integral_cos, mul_zero,
      Real.sin_zero, Real.sin_nat_mul_pi]; simp
  rw [intervalIntegral.integral_add intervalIntegrable_const (by
      apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum (fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop), Finset.sum_eq_zero (fun k _ => hc k)]
  simp

theorem p19_sin_half_pos {t : ℝ} (ht : t ∈ Ioc 0 π) : 0 < sin (t / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])

/-- Problem 42(b): `∫₀^π sin((n + ½)t)/sin(t/2) dt = π` (Problem 15-33). -/
theorem problem42_b (n : ℕ) : integral (fun t => sin ((n + 1 / 2) * t) / sin (t / 2)) 0 π = π := by
  rw [(Appendix.integral_congr_Ioo Real.pi_pos (integrable_of_continuous (p19_dirK_cont n) Real.pi_pos)
    fun t ht => p19_dirK_eq n (p19_sin_half_pos ⟨ht.1, ht.2.le⟩).ne').2,
    p19_integral_eq_mathlib' (p19_dirK_cont n).continuousOn, p19_dirK_integral]

/-- `g(t) = 2/t - 1/sin(t/2)` (`= 0` at `0`) is continuous on `[0, π]` (Problem 15-2(vi)). -/
theorem p19_dirG_cont : ContinuousOn (fun t => 2 / t - 1 / sin (t / 2)) (Icc 0 π) := by
  intro t ht
  rcases ht.1.lt_or_eq with h0 | rfl
  · have hs := p19_sin_half_pos ⟨h0, ht.2⟩
    exact (ContinuousAt.sub (continuousAt_const.div continuousAt_id h0.ne')
      (continuousAt_const.div (by fun_prop) hs.ne')).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := Chapter15.problem2_vi ε hε
    refine ⟨2 * δ, by positivity, fun {t} ht hd => ?_⟩
    rw [Real.dist_eq, sub_zero] at hd
    simp only [div_zero, zero_div, Real.sin_zero, sub_self, Real.dist_eq, sub_zero]
    rcases ht.1.lt_or_eq with h0 | rfl
    · rw [abs_of_pos h0] at hd
      have := hδf (t / 2) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
        (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
      rw [show 2 / t = 1 / (t / 2) by field_simp]
      simpa using this
    · simpa using hε

/-- Problem 42(c): `lim_{λ→∞} ∫₀^π sin((λ + ½)t) (2/t - 1/sin(t/2)) dt = 0` (the Riemann–Lebesgue
lemma; the bracket is continuous, hence bounded, by Problem 15-2(vi)).

**Correction to Spivak:** the book (p. 392) prints the limit as `λ → π`; the hint (the
Riemann–Lebesgue Lemma) and part (d) show that `λ → ∞` is meant. -/
theorem problem42_c :
    ApproachesAtTop (fun l => integral (fun t => sin ((l + 1 / 2) * t) * (2 / t - 1 / sin (t / 2))) 0 π) 0 := by
  rw [p19_atTop_iff]
  have h := (p19_riemann_lebesgue Real.pi_pos.le p19_dirG_cont).comp
    (tendsto_atTop_add_const_right atTop (1 / 2 : ℝ) tendsto_id)
  refine h.congr fun l => ?_
  simp only [Function.comp, id]
  rw [p19_integral_eq_mathlib' (by
    rw [uIcc_of_le Real.pi_pos.le]; exact (Continuous.continuousOn (by fun_prop)).mul p19_dirG_cont)]
  congr 1; funext t; ring

/-- `S(X) = ∫₀ˣ sin u/u du` tends to the improper integral. -/
theorem p19_S_tendsto {L : ℝ} (hL : ImpZeroTop (fun x => sin x / x) L) :
    Tendsto (fun X => ∫ u in (0:ℝ)..X, sin u / u) atTop (𝓝 L) := by
  obtain ⟨l₁, l₂, h1, h2, rfl⟩ := hL
  have e1 : l₁ = ∫ u in (0:ℝ)..1, sin u / u :=
    tendsto_nhds_unique (p19_above_iff.mp h1.2) (p19_above_iff.mp
      (p19_impLeft_of_mathlib one_pos (p19_sx_int 0 1) (p19_sx_contOn fun x hx => hx.1.ne')).2)
  have := (p19_atTop_iff.mp h2.2).const_add l₁
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  rw [e1, p19_integral_eq_mathlib' (p19_sx_contOn fun x hx => by
      rw [uIcc_of_le hX.le] at hx; exact (lt_of_lt_of_le one_pos hx.1).ne'),
    intervalIntegral.integral_add_adjacent_intervals (p19_sx_int 0 1) (p19_sx_int 1 X)]

/-- `∫₀^π sin(ct)·(2/t) dt = 2 ∫₀^{cπ} sin u/u du` (`c > 0`, substitution `u = ct`). -/
theorem p19_sub_ct {c : ℝ} (hc : 0 < c) :
    ∫ t in (0:ℝ)..π, sin (c * t) * (2 / t) = 2 * ∫ u in (0:ℝ)..c * π, sin u / u := by
  have e : (fun t => sin (c * t) * (2 / t)) = fun t => (2 * c) * (fun u => sin u / u) (c * t) := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · simp only; field_simp
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => sin u / u) hc.ne',
    mul_zero, smul_eq_mul]
  field_simp

/-- Problem 42(d): `∫₀^∞ sin x/x dx = π/2` (substitute `u = (n + ½)t` and use (b), (c)). -/
theorem problem42_d : ImpZeroTop (fun x => sin x / x) (π / 2) := by
  obtain ⟨L, hL⟩ := problem42_a
  have hS := p19_S_tendsto hL
  -- along `λ = n`: `2 S((n + ½)π) = π + ∫₀^π sin((n + ½)t) g(t) dt`
  have hkey : ∀ n : ℕ, 2 * ∫ u in (0:ℝ)..(n + 1 / 2) * π, sin u / u =
      π + ∫ t in (0:ℝ)..π, sin ((n + 1 / 2) * t) * (2 / t - 1 / sin (t / 2)) := by
    intro n
    have hc : ContinuousOn (fun t => sin (((n : ℝ) + 1 / 2) * t) * (2 / t - 1 / sin (t / 2)))
        (uIcc 0 π) := by
      rw [uIcc_of_le Real.pi_pos.le]
      exact (Continuous.continuousOn (f := fun t => sin (((n : ℝ) + 1 / 2) * t)) (by fun_prop)).mul
        p19_dirG_cont
    have h1 := p19_sub_ct (c := (n : ℝ) + 1 / 2) (by positivity)
    have h2 : ∫ t in (0:ℝ)..π, sin (((n : ℝ) + 1 / 2) * t) * (2 / t) =
        ∫ t in (0:ℝ)..π, (dirK n t + sin (((n : ℝ) + 1 / 2) * t) * (2 / t - 1 / sin (t / 2))) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le Real.pi_pos.le] at ht
      have hs := p19_sin_half_pos ht
      rw [← p19_dirK_eq n hs.ne']
      field_simp
      ring
    have h3 := intervalIntegral.integral_add ((p19_dirK_cont n).intervalIntegrable 0 π)
      (hc.intervalIntegrable (μ := MeasureTheory.volume))
    rw [← h1, h2, h3, p19_dirK_integral]
  have hR := p19_atTop_iff.mp problem42_c
  have hR' : Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..π, sin ((n + 1 / 2) * t) * (2 / t - 1 / sin (t / 2)))
      atTop (𝓝 0) := by
    refine (hR.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp]
    rw [p19_integral_eq_mathlib' (by
      rw [uIcc_of_le Real.pi_pos.le]; exact (Continuous.continuousOn (by fun_prop)).mul p19_dirG_cont)]
  have hlim1 : Tendsto (fun n : ℕ => 2 * ∫ u in (0:ℝ)..(n + 1 / 2) * π, sin u / u) atTop (𝓝 (2 * L)) := by
    refine (hS.comp ?_).const_mul 2
    exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos)
  have hlim2 := hR'.const_add π
  rw [add_zero] at hlim2
  have : 2 * L = π := tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hkey n).symm)
  rwa [show π / 2 = L by linarith]

/-! ## Problem 43: `∫₀^∞ sin²x/x² dx = π/2` -/

/-- By parts: `∫_ε^N sin²x/x² = sin²ε/ε - sin²N/N + ∫_{2ε}^{2N} sin u/u du`. -/
theorem p19_sinsq_parts {ε N : ℝ} (hε : 0 < ε) (hεN : ε < N) :
    integral (fun x => sin x ^ 2 / x ^ 2) ε N =
      sin ε ^ 2 / ε - sin N ^ 2 / N + ((∫ u in (0:ℝ)..2 * N, sin u / u) - ∫ u in (0:ℝ)..2 * ε, sin u / u) := by
  have hpos : ∀ x ∈ uIcc ε N, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hεN.le] at hx; exact (lt_of_lt_of_le hε hx.1).ne'
  rw [p19_integral_eq_mathlib' (f := fun x => sin x ^ 2 / x ^ 2) (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun x hx => pow_ne_zero 2 (hpos x hx))]
  have hd : ∀ x ∈ uIcc ε N, HasDerivAt (fun x => -(sin x ^ 2 / x))
      (sin x ^ 2 / x ^ 2 - 2 * (fun u => sin u / u) (2 * x)) x := fun x hx => by
    have hx := hpos x hx
    refine (((hasDerivAt_sin x).pow 2).div (hasDerivAt_id' x) hx).neg.congr_deriv ?_
    simp only [Real.sin_two_mul, Pi.pow_apply]
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => sin x ^ 2 / x ^ 2 - 2 * (fun u => sin u / u) (2 * x))
      MeasureTheory.volume ε N :=
    (ContinuousOn.intervalIntegrable (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => pow_ne_zero 2 (hpos x hx)) (continuousOn_const.mul (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun x hx => mul_ne_zero two_ne_zero (hpos x hx)))))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hsx : IntervalIntegrable (fun x => 2 * (fun u => sin u / u) (2 * x)) MeasureTheory.volume ε N :=
    (ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun x hx => mul_ne_zero two_ne_zero (hpos x hx))))
  have hA : IntervalIntegrable (fun x => sin x ^ 2 / x ^ 2) MeasureTheory.volume ε N :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => pow_ne_zero 2 (hpos x hx))
  rw [intervalIntegral.integral_sub hA hsx] at h1
  have h2 : ∫ x in ε..N, 2 * (fun u => sin u / u) (2 * x) =
      (∫ u in (0:ℝ)..2 * N, sin u / u) - ∫ u in (0:ℝ)..2 * ε, sin u / u := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => sin u / u) two_ne_zero,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
      intervalIntegral.integral_interval_sub_left (p19_sx_int 0 (2 * N)) (p19_sx_int 0 (2 * ε))]
  show ∫ x in ε..N, sin x ^ 2 / x ^ 2 = _
  rw [h2] at h1
  linarith

/-- Problem 43: `∫₀^∞ sin²x/x² dx = π/2` (by parts, reducing to Problem 42 via `sin 2x`). -/
theorem problem43 : ImpZeroTop (fun x => sin x ^ 2 / x ^ 2) (π / 2) := by
  have hS := p19_S_tendsto problem42_d
  set S := fun X => ∫ u in (0:ℝ)..X, sin u / u with hSdef
  have hSc : Continuous S := intervalIntegral.continuous_primitive p19_sx_int 0
  have hS0 : S 0 = 0 := by simp [hSdef]
  have hcont : ∀ a b : ℝ, 0 < a → a < b → Integrable (fun x => sin x ^ 2 / x ^ 2) a b := fun a b ha hab =>
    p19_integrable_of_contOn hab (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne')
  -- `sin² ε/ε → 0` at `0⁺` and `sin² N/N → 0` at `∞`
  have hq0 : Tendsto (fun ε : ℝ => sin ε ^ 2 / ε) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0) (h := fun ε : ℝ => ε)
      tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); positivity
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [div_le_iff₀ hε]
      have h1 := Real.abs_sin_le_abs (x := ε)
      rw [abs_of_pos hε] at h1
      nlinarith [abs_nonneg (sin ε), sq_abs (sin ε)]
  have hqN : Tendsto (fun N : ℝ => sin N ^ 2 / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN; positivity
    · filter_upwards [eventually_gt_atTop 0] with N hN
      rw [div_le_iff₀ hN, inv_mul_cancel₀ hN.ne']
      nlinarith [Real.sin_sq_add_cos_sq N, sq_nonneg (cos N)]
  refine ⟨-(sin 1 ^ 2) + S 2, sin 1 ^ 2 + (π / 2 - S 2), ⟨fun ε h1 h2 => hcont ε 1 h1 h2, ?_⟩,
    ⟨fun N hN => hcont 1 N one_pos hN, ?_⟩, by ring⟩
  · rw [p19_above_iff]
    have h2e : Tendsto (fun ε : ℝ => S (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have := ((hSc.comp (continuous_mul_left (2:ℝ))).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hS0, Function.comp_def] using this
    have := (hq0.sub_const (sin 1 ^ 2 / 1)).add ((tendsto_const_nhds (x := S (2 * 1))).sub h2e)
    simp only [zero_sub, div_one, mul_one, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    rw [p19_sinsq_parts hε.1 hε.2]; simp [hSdef]
  · rw [p19_atTop_iff]
    have h2N : Tendsto (fun N : ℝ => S (2 * N)) atTop (𝓝 (π / 2)) :=
      hS.comp (tendsto_id.const_mul_atTop two_pos)
    have := ((tendsto_const_nhds (x := sin 1 ^ 2 / 1)).sub hqN).add (h2N.sub_const (S (2 * 1)))
    simp only [div_one, sub_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    rw [p19_sinsq_parts one_pos hN]; simp [hSdef]


/-! ## Problem 45: Frullani integrals -/

section Frullani
variable {f : ℝ → ℝ}

/-- `∫ₐᵇ f(αx)/x dx = ∫_{αa}^{αb} f(u)/u du` (`α > 0`, `0 < a < b`): substitution `u = αx`
for the (merely integrable) function `f(u)/u`. -/
theorem p19_frul_scale (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b)
    {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) :
    Integrable (fun x => f (α * x) / x) a b ∧
      integral (fun x => f (α * x) / x) a b = integral (fun x => f x / x) (α * a) (α * b) := by
  have hαab : α * a < α * b := by nlinarith
  have e : (fun s => (fun x => f (α * x) / x) (α⁻¹ * s + 0)) = fun s => α * (f s / s) := by
    funext s
    simp only [add_zero]
    rw [show α * (α⁻¹ * s) = s by field_simp]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · field_simp
  have hi : Integrable (fun s => (fun x => f (α * x) / x) (α⁻¹ * s + 0)) (α * a) (α * b) := by
    rw [e]; exact (theorem6 hαab (hint _ _ (by positivity) hαab) α).1
  obtain ⟨h1, h2⟩ := integral_affine (α := α⁻¹) (β := 0) (f := fun x => f (α * x) / x)
    (inv_pos.mpr hα) hαab hi
  have ea : α⁻¹ * (α * a) + 0 = a := by rw [add_zero]; field_simp
  have eb : α⁻¹ * (α * b) + 0 = b := by rw [add_zero]; field_simp
  rw [ea, eb] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, e, (theorem6 hαab (hint _ _ (by positivity) hαab) α).2]
  field_simp

/-- The estimate: if `|f - K| ≤ η` between `p` and `q` (`p, q > 0`), then
`|∫_p^q f(u)/u du - K(log q - log p)| ≤ η |log q - log p|`. -/
theorem p19_frul_est (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b)
    {K η p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hη : ∀ u ∈ uIcc p q, |f u - K| ≤ η) :
    |integral (fun u => f u / u) p q - K * (Real.log q - Real.log p)| ≤
      η * |Real.log q - Real.log p| := by
  have key : ∀ p q, 0 < p → p < q → (∀ u ∈ Icc p q, |f u - K| ≤ η) →
      |integral (fun u => f u / u) p q - K * (Real.log q - Real.log p)| ≤
        η * |Real.log q - Real.log p| := by
    intro p q hp hpq hη
    have hG := hint p q hp hpq
    have hK := (theorem6 hpq (integrable_inv hp hpq) K).1
    have hlog : 0 ≤ Real.log q - Real.log p := by
      have := Real.log_le_log hp hpq.le; linarith
    rw [abs_of_nonneg hlog, ← integral_inv hp hpq, ← (theorem6 hpq (integrable_inv hp hpq) K).2,
      ← integral_sub_fun hpq hG hK, ← (theorem6 hpq (integrable_inv hp hpq) η).2]
    exact p19_abs_integral_le hpq (integrable_sub_fun hpq hG hK)
      (theorem6 hpq (integrable_inv hp hpq) η).1 fun u hu => by
        have hu0 : 0 < u := lt_of_lt_of_le hp hu.1
        rw [show f u / u - K * (1 / u) = (f u - K) / u by field_simp, abs_div, abs_of_pos hu0]
        rw [show η * (1 / u) = η / u by ring]
        exact div_le_div_of_nonneg_right (hη u hu) hu0.le
  rcases lt_trichotomy p q with h | rfl | h
  · exact key p q hp h fun u hu => hη u (by rw [uIcc_of_le h.le]; exact hu)
  · simp [integral_self]
  · have := key q p hq h fun u hu => hη u (by rw [uIcc_of_ge h.le]; exact hu)
    rw [integral_swap, abs_sub_comm (Real.log q), ← abs_neg]
    convert this using 2; ring

/-- The four-point rearrangement:
`∫_{αs}^{αt} G - ∫_{βs}^{βt} G = ∫_{αs}^{βs} G - ∫_{αt}^{βt} G`. -/
theorem p19_frul_rearr (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b)
    {α β s t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (ht : 0 < t) :
    integral (fun x => f x / x) (α * s) (α * t) - integral (fun x => f x / x) (β * s) (β * t) =
      integral (fun x => f x / x) (α * s) (β * s) - integral (fun x => f x / x) (α * t) (β * t) := by
  set m := min (min (α * s) (α * t)) (min (β * s) (β * t))
  set M := max (max (α * s) (α * t)) (max (β * s) (β * t))
  have hm : 0 < m := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hmM : m < M + 1 := by
    have : m ≤ α * s := (min_le_left _ _).trans (min_le_left _ _)
    have : α * s ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hI := hint m (M + 1) hm hmM
  have mem : ∀ x, x = α * s ∨ x = α * t ∨ x = β * s ∨ x = β * t → x ∈ Icc m (M + 1) := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨(min_le_left _ _).trans (min_le_left _ _), by linarith [(le_max_left (α * s) (α * t)).trans (le_max_left _ (max (β * s) (β * t)))]⟩
    · exact ⟨(min_le_left _ _).trans (min_le_right _ _), by linarith [(le_max_right (α * s) (α * t)).trans (le_max_left _ (max (β * s) (β * t)))]⟩
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _), by linarith [(le_max_left (β * s) (β * t)).trans (le_max_right (max (α * s) (α * t)) _)]⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _), by linarith [(le_max_right (β * s) (β * t)).trans (le_max_right (max (α * s) (α * t)) _)]⟩
  have h1 := integral_add_general hI (mem _ (Or.inl rfl)) (mem _ (Or.inr (Or.inr (Or.inr rfl))))
    (mem _ (Or.inr (Or.inr (Or.inl rfl))))
  have h2 := integral_add_general hI (mem _ (Or.inl rfl)) (mem _ (Or.inr (Or.inr (Or.inr rfl))))
    (mem _ (Or.inr (Or.inl rfl)))
  linarith

/-- The inner piece at `0`: `∫_{αε}^{βε} f(u)/u du → A log(β/α)` as `ε → 0⁺`. -/
theorem p19_frul_zero (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b) {A α β : ℝ}
    (hA : ApproachesAbove f 0 A) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun ε => integral (fun x => f x / x) (α * ε) (β * ε)) (𝓝[>] 0)
      (𝓝 (A * Real.log (β / α))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro e he
  set c := |Real.log (β / α)| + 1 with hc
  obtain ⟨δ, hδ, hδf⟩ := hA (e / (2 * c)) (by positivity)
  refine ⟨δ / (α + β), by positivity, fun {x} hx hd => ?_⟩
  have hx0 : 0 < x := hx
  rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hd
  rw [Real.dist_eq]
  have hlog : Real.log (β * x) - Real.log (α * x) = Real.log (β / α) := by
    rw [Real.log_mul hβ.ne' hx0.ne', Real.log_mul hα.ne' hx0.ne', Real.log_div hβ.ne' hα.ne']; ring
  have hest := p19_frul_est (K := A) (η := e / (2 * c)) hint (by positivity : 0 < α * x)
    (by positivity : 0 < β * x) fun u hu => by
      have hu0 : 0 < u := lt_of_lt_of_le (lt_min (by positivity) (by positivity)) hu.1
      have hu1 : u ≤ max (α * x) (β * x) := hu.2
      have : u < δ := by
        have : max (α * x) (β * x) < δ := by
          rw [max_lt_iff]; constructor
          · rw [lt_div_iff₀ (by positivity)] at hd; nlinarith
          · rw [lt_div_iff₀ (by positivity)] at hd; nlinarith
        linarith
      exact (hδf u (by linarith) (by linarith)).le
  rw [hlog] at hest
  calc _ ≤ e / (2 * c) * |Real.log (β / α)| := hest
    _ < e := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : |Real.log (β / α)| < c := by rw [hc]; linarith
      have hc0 : 0 < c := by rw [hc]; positivity
      have h1 := mul_lt_mul_of_pos_left this he
      nlinarith

/-- The outer piece: `∫_{αN}^{βN} f(u)/u du → B log(β/α)` as `N → ∞`. -/
theorem p19_frul_top (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b) {B α β : ℝ}
    (hB : ApproachesAtTop f B) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun N => integral (fun x => f x / x) (α * N) (β * N)) atTop
      (𝓝 (B * Real.log (β / α))) := by
  rw [Metric.tendsto_atTop]
  intro e he
  set c := |Real.log (β / α)| + 1 with hc
  obtain ⟨M, hM⟩ := hB (e / (2 * c)) (by positivity)
  refine ⟨(|M| + 1) / min α β + 1, fun N hN => ?_⟩
  have hmin : 0 < min α β := lt_min hα hβ
  have hN0 : (|M| + 1) / min α β < N := by linarith
  have hN0' : 0 < N := lt_trans (by positivity) hN0
  have hbig : |M| + 1 < min α β * N := by rwa [div_lt_iff₀ hmin, mul_comm] at hN0
  rw [Real.dist_eq]
  have hlog : Real.log (β * N) - Real.log (α * N) = Real.log (β / α) := by
    rw [Real.log_mul hβ.ne' hN0'.ne', Real.log_mul hα.ne' hN0'.ne', Real.log_div hβ.ne' hα.ne']; ring
  have hest := p19_frul_est (K := B) (η := e / (2 * c)) hint (by positivity : 0 < α * N)
    (by positivity : 0 < β * N) fun u hu => by
      have h1 : min (α * N) (β * N) ≤ u := hu.1
      have h2 : min α β * N ≤ min (α * N) (β * N) := by
        rw [min_mul_of_nonneg _ _ hN0'.le]
      have : M < u := by linarith [le_abs_self M]
      exact (hM u this).le
  rw [hlog] at hest
  calc _ ≤ e / (2 * c) * |Real.log (β / α)| := hest
    _ < e := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : |Real.log (β / α)| < c := by rw [hc]; linarith
      have hc0 : 0 < c := by rw [hc]; positivity
      have h1 := mul_lt_mul_of_pos_left this he
      nlinarith

/-- `∫_s^t (f(αx) - f(βx))/x dx = ∫_{αs}^{βs} f(u)/u du - ∫_{αt}^{βt} f(u)/u du`. -/
theorem p19_frul_split (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b)
    {α β s t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) (hst : s < t) :
    Integrable (fun x => (f (α * x) - f (β * x)) / x) s t ∧
    integral (fun x => (f (α * x) - f (β * x)) / x) s t =
      integral (fun x => f x / x) (α * s) (β * s) - integral (fun x => f x / x) (α * t) (β * t) := by
  obtain ⟨i1, e1⟩ := p19_frul_scale hint hα hs hst
  obtain ⟨i2, e2⟩ := p19_frul_scale hint hβ hs hst
  have e : (fun x => (f (α * x) - f (β * x)) / x) = fun x => f (α * x) / x - f (β * x) / x := by
    funext x; ring
  rw [e]
  refine ⟨integrable_sub_fun hst i1 i2, ?_⟩
  rw [integral_sub_fun hst i1 i2, e1, e2]
  exact p19_frul_rearr hint hα hβ hs (by linarith)

/-- Problem 45(a) (Frullani): if `f(x)/x` is integrable on every `[a, b] ⊂ (0, ∞)`,
`f(x) → A` as `x → 0⁺` and `f(x) → B` as `x → ∞`, then for `α, β > 0`
`∫₀^∞ (f(αx) - f(βx))/x dx = (A - B) log(β/α)`. -/
theorem problem45_a (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b) {A B α β : ℝ}
    (hA : ApproachesAbove f 0 A) (hB : ApproachesAtTop f B) (hα : 0 < α) (hβ : 0 < β) :
    ImpZeroTop (fun x => (f (α * x) - f (β * x)) / x) ((A - B) * Real.log (β / α)) := by
  set I := integral (fun x => f x / x) (α * 1) (β * 1)
  refine ⟨A * Real.log (β / α) - I, I - B * Real.log (β / α),
    ⟨fun ε h1 h2 => (p19_frul_split hint hα hβ h1 h2).1, ?_⟩,
    ⟨fun N hN => (p19_frul_split hint hα hβ one_pos hN).1, ?_⟩, by ring⟩
  · rw [p19_above_iff]
    refine ((p19_frul_zero hint hA hα hβ).sub_const I).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    rw [(p19_frul_split hint hα hβ hε.1 hε.2).2]
  · rw [p19_atTop_iff]
    refine ((p19_frul_top hint hB hα hβ).const_sub I).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    rw [(p19_frul_split hint hα hβ one_pos hN).2]

/-- Problem 45(b): if instead `∫₁^∞ f(x)/x dx` converges (so every `∫ₐ^∞`, `a > 0`, does) and
`f(x) → A` as `x → 0⁺`, then `∫₀^∞ (f(αx) - f(βx))/x dx = A log(β/α)`. -/
theorem problem45_b (hint : ∀ a b, 0 < a → a < b → Integrable (fun x => f x / x) a b) {A T α β : ℝ}
    (hA : ApproachesAbove f 0 A) (hT : ImpTop (fun x => f x / x) 1 T) (hα : 0 < α) (hβ : 0 < β) :
    ImpZeroTop (fun x => (f (α * x) - f (β * x)) / x) (A * Real.log (β / α)) := by
  set I := integral (fun x => f x / x) (α * 1) (β * 1)
  have hF := p19_atTop_iff.mp hT.2
  -- `∫_{αN}^{βN} G = F(βN) - F(αN) → T - T = 0`, with `F(x) = ∫₁ˣ G`
  have htop : Tendsto (fun N => integral (fun x => f x / x) (α * N) (β * N)) atTop (𝓝 0) := by
    have h1 := hF.comp (tendsto_id.const_mul_atTop hβ)
    have h2 := hF.comp (tendsto_id.const_mul_atTop hα)
    have := h1.sub h2
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / min α β + 1)] with N hN
    have hmin : 0 < min α β := lt_min hα hβ
    have hN0 : 0 < N := lt_trans (by positivity) hN
    have hbig : 1 < min α β * N := by
      have : 1 / min α β < N := by linarith
      rwa [div_lt_iff₀ hmin, mul_comm] at this
    have ha1 : 1 < α * N := lt_of_lt_of_le hbig (by
      apply mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le)
    have hb1 : 1 < β * N := lt_of_lt_of_le hbig (by
      apply mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le)
    simp only [Function.comp, id]
    have hI := hint 1 (α * N + β * N) one_pos (by linarith)
    have := integral_add_general (a := 1) (b := β * N) (c := α * N) hI ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨ha1.le, by linarith⟩
    linarith
  refine ⟨A * Real.log (β / α) - I, I,
    ⟨fun ε h1 h2 => (p19_frul_split hint hα hβ h1 h2).1, ?_⟩,
    ⟨fun N hN => (p19_frul_split hint hα hβ one_pos hN).1, ?_⟩, by ring⟩
  · rw [p19_above_iff]
    refine ((p19_frul_zero hint hA hα hβ).sub_const I).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    rw [(p19_frul_split hint hα hβ hε.1 hε.2).2]
  · rw [p19_atTop_iff]
    have := htop.const_sub I
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    rw [(p19_frul_split hint hα hβ one_pos hN).2]

end Frullani

/-- Problem 45(c)(i): `∫₀^∞ (e^{-αx} - e^{-βx})/x dx = log(β/α)` (`α, β > 0`). -/
theorem problem45_c_i {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ImpZeroTop (fun x => (exp (-(α * x)) - exp (-(β * x))) / x) (Real.log (β / α)) := by
  have := problem45_a (f := fun x => exp (-x)) (A := 1) (B := 0)
    (fun a b ha hab => p19_integrable_of_contOn hab (ContinuousOn.div (by fun_prop) continuousOn_id
      fun x hx => (lt_of_lt_of_le ha hx.1).ne'))
    (p19_above_iff.mpr (by
      have := ((continuous_exp.comp continuous_neg).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Function.comp_def] using this))
    (p19_atTop_iff.mpr Real.tendsto_exp_neg_atTop_nhds_zero) hα hβ
  simpa using this

/-- `∫₁^∞ cos x/x dx` converges (by parts: `∫₁ᴺ cos x/x = sin N/N - sin 1 + ∫₁ᴺ sin x/x²`). -/
theorem p19_cos_div_conv : ∃ T, ImpTop (fun x => cos x / x) 1 T := by
  have hsI : MeasureTheory.IntegrableOn (fun x => sin x / x ^ 2) (Ioi 1) := by
    refine MeasureTheory.Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num)
      one_pos) ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
        pow_ne_zero 2 (lt_trans one_pos hx).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans one_pos hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < x ^ 2), Real.rpow_neg hx0.le,
      Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (by positivity)
  have hM := p19_impTop_of_mathlib hsI (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
    pow_ne_zero 2 (lt_of_lt_of_le one_pos hx).ne')
  have hsN : Tendsto (fun N : ℝ => sin N / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℝ => -N⁻¹) (h := fun N : ℝ => N⁻¹)
      ?_ tendsto_inv_atTop_zero ?_ ?_
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    · filter_upwards [eventually_gt_atTop 0] with N hN
      rw [le_div_iff₀ hN]; simp only [neg_mul, inv_mul_cancel₀ hN.ne']
      linarith [Real.neg_one_le_sin N]
    · filter_upwards [eventually_gt_atTop 0] with N hN
      rw [div_le_iff₀ hN, inv_mul_cancel₀ hN.ne']; exact Real.sin_le_one N
  refine ⟨0 - sin 1 / 1 + ∫ x in Ioi 1, sin x / x ^ 2, fun N hN => p19_integrable_of_contOn hN
    (ContinuousOn.div (by fun_prop) continuousOn_id fun x hx => (lt_of_lt_of_le one_pos hx.1).ne'), ?_⟩
  rw [p19_atTop_iff]
  refine ((hsN.sub_const (sin 1 / 1)).add (p19_atTop_iff.mp hM.2)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hpos : ∀ x ∈ Icc 1 N, x ≠ 0 := fun x hx => (lt_of_lt_of_le one_pos hx.1).ne'
  have h := theorem1 (f := fun x => 1 / x) (f' := fun x => -1 / x ^ 2) (g := sin) (g' := cos) hN
    (fun x hx => p19_hd ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) (hpos x hx)) (by ring))
    (fun x _ => Bridge.hasDeriv_sin x)
    (fun x hx => Bridge.of_continuousAt (continuousAt_const.div (by fun_prop) (pow_ne_zero 2 (hpos x hx))))
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
  have e1 : (fun x => 1 / x * cos x) = fun x => cos x / x := by funext x; ring
  have e2 : (fun x => -1 / x ^ 2 * sin x) = fun x => -1 * (sin x / x ^ 2) := by funext x; ring
  beta_reduce at h
  rw [e1, e2, (theorem6 hN (p19_integrable_of_contOn (f := fun x => sin x / x ^ 2) hN (ContinuousOn.div (by fun_prop) (by fun_prop)
    fun x hx => pow_ne_zero 2 (hpos x hx))) (-1)).2] at h
  rw [h]; ring

/-- Problem 45(c)(ii): `∫₀^∞ (cos αx - cos βx)/x dx = log(β/α)` (`α, β > 0`), from (b). -/
theorem problem45_c_ii {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ImpZeroTop (fun x => (cos (α * x) - cos (β * x)) / x) (Real.log (β / α)) := by
  obtain ⟨T, hT⟩ := p19_cos_div_conv
  have := problem45_b (f := cos) (A := 1)
    (fun a b ha hab => p19_integrable_of_contOn hab (ContinuousOn.div (by fun_prop) continuousOn_id
      fun x hx => (lt_of_lt_of_le ha hx.1).ne'))
    (p19_above_iff.mpr (by
      have := (Real.continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this)) hT hα hβ
  simpa using this


/-! ## Problem 46: the trapezoid rule -/

/-- Rolle's theorem in the form used below (Mathlib derivatives). -/
theorem p19_rolle {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {p q : ℝ} (hpq : p < q)
    (hp : g p = 0) (hq : g q = 0) : ∃ y ∈ Ioo p q, g' y = 0 :=
  exists_hasDerivAt_eq_zero hpq (fun x _ => (hg x).continuousAt.continuousWithinAt) (by rw [hp, hq])
    fun x _ => hg x

/-- The interpolation error for the chord (Problem 11-43 with two points): if `P` is the linear
function agreeing with `f` at `p < q`, then for `x ∈ [p, q]`,
`f(x) - P(x) = (x - p)(x - q) f''(ξ)/2` for some `ξ ∈ [p, q]`. -/
theorem p19_chord_error {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) {p q : ℝ} (hpq : p < q) {x : ℝ} (hx : x ∈ Icc p q) :
    ∃ ξ ∈ Icc p q, f x - (f p + (f q - f p) / (q - p) * (x - p)) = (x - p) * (x - q) * f'' ξ / 2 := by
  have hqp : q - p ≠ 0 := by linarith
  rcases hx.1.eq_or_lt with hpx | h1
  · exact ⟨p, ⟨le_rfl, hpq.le⟩, by rw [← hpx]; ring⟩
  rcases hx.2.eq_or_lt with hxq | h2
  · exact ⟨p, ⟨le_rfl, hpq.le⟩, by rw [hxq]; field_simp; ring⟩
  set s := (f q - f p) / (q - p) with hs
  have hw : (x - p) * (x - q) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  set K := (f x - (f p + s * (x - p))) / ((x - p) * (x - q)) with hK
  set φ : ℝ → ℝ := fun t => f t - (f p + s * (t - p)) - K * ((t - p) * (t - q)) with hφ
  have hφd : ∀ t, HasDerivAt φ (f' t - s - K * (2 * t - p - q)) t := fun t => by
    refine ((((hf t).sub (((hasDerivAt_id' t).sub_const p).const_mul s |>.const_add (f p))).sub
      ((((hasDerivAt_id' t).sub_const p).mul ((hasDerivAt_id' t).sub_const q)).const_mul K))).congr_deriv ?_
    ring
  have hφ'd : ∀ t, HasDerivAt (fun t => f' t - s - K * (2 * t - p - q)) (f'' t - 2 * K) t := fun t => by
    refine (((hf' t).sub_const s).sub (((((hasDerivAt_id' t).const_mul 2).sub_const p).sub_const q).const_mul
      K)).congr_deriv ?_
    ring
  have hp0 : φ p = 0 := by simp [hφ]
  have hq0 : φ q = 0 := by
    show f q - (f p + s * (q - p)) - K * ((q - p) * (q - q)) = 0
    rw [sub_self, mul_zero, mul_zero, sub_zero, hs]; field_simp; ring
  have hx0 : φ x = 0 := by
    show f x - (f p + s * (x - p)) - K * ((x - p) * (x - q)) = 0
    rw [hK, div_mul_cancel₀ _ hw]; ring
  obtain ⟨y1, hy1, e1⟩ := p19_rolle hφd h1 hp0 hx0
  obtain ⟨y2, hy2, e2⟩ := p19_rolle hφd h2 hx0 hq0
  obtain ⟨ξ, hξ, e3⟩ := p19_rolle hφ'd (hy1.2.trans hy2.1) e1 e2
  refine ⟨ξ, ⟨by linarith [hξ.1, hy1.1], by linarith [hξ.2, hy2.2]⟩, ?_⟩
  have hKξ : K = f'' ξ / 2 := by linarith
  have : f x - (f p + s * (x - p)) = K * ((x - p) * (x - q)) := by
    rw [hK, div_mul_cancel₀ _ hw]
  rw [this, hKξ]; ring

/-- `∫_p^q (x - p)(x - q) dx = -(q - p)³/6`. -/
theorem p19_integral_quad (p q : ℝ) : integral (fun x => (x - p) * (x - q)) p q = -(q - p) ^ 3 / 6 := by
  have hP : Primitive (fun x => (x - p) ^ 3 / 3 - (q - p) * (x - p) ^ 2 / 2)
      (fun x => (x - p) * (x - q)) univ := prim fun x _ => by
    refine ((((hasDerivAt_id' x).sub_const p).pow 3).div_const 3 |>.sub
      ((((hasDerivAt_id' x).sub_const p).pow 2).const_mul (q - p) |>.div_const 2)).congr_deriv ?_
    push_cast; ring
  rw [integral_eq_sub_all (by fun_prop) hP]; ring

/-- Problem 46(a), (b): with `P` the chord of `f` over `[p, q]` (`h = q - p`), and `m ≤ f'' ≤ M`
on `[p, q]`: `M I/2 ≤ ∫_p^q (f - P) ≤ m I/2` with `I = ∫_p^q (x - p)(x - q) = -h³/6`, i.e.
`m h³/12 ≤ ∫_p^q (P - f) ≤ M h³/12`, where `∫_p^q P = h (f(p) + f(q))/2`.
**Correction to Spivak:** in (b) the integrand must be `P - f` (equivalently the bounds are
`-Nᵢh³/12 ≤ ∫(f - Pᵢ) ≤ -nᵢh³/12`). -/
theorem problem46_ab {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) {p q m M : ℝ} (hpq : p < q)
    (hm : ∀ x ∈ Icc p q, m ≤ f'' x) (hM : ∀ x ∈ Icc p q, f'' x ≤ M) :
    M * integral (fun x => (x - p) * (x - q)) p q / 2 ≤
        integral (fun x => f x - (f p + (f q - f p) / (q - p) * (x - p))) p q ∧
      integral (fun x => f x - (f p + (f q - f p) / (q - p) * (x - p))) p q ≤
        m * integral (fun x => (x - p) * (x - q)) p q / 2 ∧
      integral (fun x => f p + (f q - f p) / (q - p) * (x - p)) p q = (q - p) * (f p + f q) / 2 ∧
      m * (q - p) ^ 3 / 12 ≤ (q - p) * (f p + f q) / 2 - integral f p q ∧
      (q - p) * (f p + f q) / 2 - integral f p q ≤ M * (q - p) ^ 3 / 12 := by
  have hd : ∀ x, HasDerivAt f (f' x) x := fun x => Bridge.to_hasDerivAt (hf x)
  have hd' : ∀ x, HasDerivAt f' (f'' x) x := fun x => Bridge.to_hasDerivAt (hf' x)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hqp : q - p ≠ 0 := by linarith
  set P : ℝ → ℝ := fun x => f p + (f q - f p) / (q - p) * (x - p) with hP
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hi1 : Integrable (fun x => f x - P x) p q := integrable_of_continuous (by fun_prop) hpq
  have hiw : Integrable (fun x => (x - p) * (x - q)) p q := integrable_of_continuous (by fun_prop) hpq
  have hlo := problem13_b hpq hi1 (theorem6 hpq hiw (M / 2)).1 fun x hx => by
    obtain ⟨ξ, hξ, e⟩ := p19_chord_error hd hd' hpq hx
    show M / 2 * ((x - p) * (x - q)) ≤ f x - P x
    rw [e]
    have : (x - p) * (x - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith [hM ξ hξ]
  have hhi := problem13_b hpq (theorem6 hpq hiw (m / 2)).1 hi1 fun x hx => by
    obtain ⟨ξ, hξ, e⟩ := p19_chord_error hd hd' hpq hx
    show f x - P x ≤ m / 2 * ((x - p) * (x - q))
    rw [e]
    have : (x - p) * (x - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith [hm ξ hξ]
  rw [(theorem6 hpq hiw _).2] at hlo hhi
  have hPint : integral P p q = (q - p) * (f p + f q) / 2 := by
    have hPr : Primitive (fun x => f p * x + (f q - f p) / (q - p) * ((x - p) ^ 2 / 2)) P univ :=
      prim fun x _ => by
        refine (((hasDerivAt_id' x).const_mul (f p)).add
          ((((hasDerivAt_id' x).sub_const p).pow 2).div_const 2 |>.const_mul _)).congr_deriv ?_
        simp only [hP]; push_cast; ring
    rw [integral_eq_sub_all hPc hPr]; field_simp; ring
  have hsplit : integral (fun x => f x - P x) p q = integral f p q - integral P p q :=
    integral_sub_fun hpq (integrable_of_continuous hfc hpq) (integrable_of_continuous hPc hpq)
  rw [p19_integral_quad] at hlo hhi
  refine ⟨by rw [p19_integral_quad]; linarith, by rw [p19_integral_quad]; linarith, hPint, ?_, ?_⟩
  · rw [hsplit, hPint] at hhi; linarith
  · rw [hsplit, hPint] at hlo; linarith

/-- The trapezoid sum `Tₙ = (h/2)[f(a) + 2∑_{i=1}^{n-1} f(a + ih) + f(b)]`, `h = (b - a)/n`. -/
noncomputable def trapezoid (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n / 2 * (f a + 2 * ∑ i ∈ Finset.range (n - 1), f (a + (i + 1 : ℕ) * ((b - a) / n)) + f b)

/-- `∑_{i<n} ∫_{tᵢ}^{tᵢ₊₁} f = ∫_{t₀}^{tₙ} f` for points `tᵢ = a + ih` in `[a, b]`. -/
theorem p19_sum_panels {f : ℝ → ℝ} {a b : ℝ} (hf : Integrable f a b) (t : ℕ → ℝ) (n : ℕ)
    (ht : ∀ i, i ≤ n → t i ∈ Icc a b) :
    ∑ i ∈ Finset.range n, integral f (t i) (t (i + 1)) = integral f (t 0) (t n) := by
  induction n with
  | zero => simp [integral_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih fun i hi => ht i (by omega),
      integral_add_general hf (ht 0 (by omega)) (ht (n + 1) le_rfl) (ht n (by omega))]

/-- Problem 46(c): if `f''` is continuous, `∫ₐᵇ f = Tₙ - (b - a)³ f''(c)/(12n²)` for some
`c ∈ [a, b]`. -/
theorem problem46_c {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hc : Cont f'') {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 0 < n) :
    ∃ c ∈ Icc a b, integral f a b = trapezoid f a b n - (b - a) ^ 3 * f'' c / (12 * n ^ 2) := by
  have hd : ∀ x, HasDerivAt f (f' x) x := fun x => Bridge.to_hasDerivAt (hf x)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hc'' : ContinuousOn f'' (Icc a b) := fun x _ => (Bridge.to_continuousAt (hc x)).continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc''
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc''
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  set h := (b - a) / n with hh
  have hh0 : 0 < h := by rw [hh]; have : 0 < b - a := (by linarith); positivity
  set t : ℕ → ℝ := fun i => a + i * h with ht
  have htn : t n = b := by simp only [ht, hh]; field_simp; ring
  have ht_mem : ∀ i, i ≤ n → t i ∈ Icc a b := fun i hi => by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    constructor
    · simp only [ht]; have : 0 ≤ (i : ℝ) * h := by positivity
      linarith
    · rw [← htn]; simp only [ht]; nlinarith
  have hstep : ∀ i, t (i + 1) - t i = h := fun i => by simp only [ht]; push_cast; ring
  -- panel estimates
  have hpanel : ∀ i, i < n →
      f'' xm * h ^ 3 / 12 ≤ h * (f (t i) + f (t (i + 1))) / 2 - integral f (t i) (t (i + 1)) ∧
      h * (f (t i) + f (t (i + 1))) / 2 - integral f (t i) (t (i + 1)) ≤ f'' xM * h ^ 3 / 12 := by
    intro i hi
    have hi1 := ht_mem i hi.le
    have hi2 := ht_mem (i + 1) hi
    have hlt : t i < t (i + 1) := by linarith [hstep i]
    have := problem46_ab hf hf' hlt (m := f'' xm) (M := f'' xM)
      (fun x hx => hmin ⟨hi1.1.trans hx.1, hx.2.trans hi2.2⟩)
      (fun x hx => hmax ⟨hi1.1.trans hx.1, hx.2.trans hi2.2⟩)
    rw [hstep i] at this
    exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  have hsum := p19_sum_panels (integrable_of_continuous hfc hab) t n ht_mem
  rw [show t 0 = a by simp [ht], htn] at hsum
  have hT : ∑ i ∈ Finset.range n, h * (f (t i) + f (t (i + 1))) / 2 = trapezoid f a b n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [trapezoid, Nat.add_sub_cancel, ← hh]
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_succ',
      Finset.sum_range_succ (fun i => f (t (i + 1)))]
    have h0 : t 0 = a := by simp [ht]
    rw [h0, ← htn]
    simp only [ht]
    ring
  have hlow : n * (f'' xm * h ^ 3 / 12) ≤ trapezoid f a b n - integral f a b := by
    rw [← hT, ← hsum, ← Finset.sum_sub_distrib]
    have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range n) => (hpanel i (Finset.mem_range.mp hi)).1
    simpa [Finset.sum_const] using this
  have hup : trapezoid f a b n - integral f a b ≤ n * (f'' xM * h ^ 3 / 12) := by
    rw [← hT, ← hsum, ← Finset.sum_sub_distrib]
    have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range n) => (hpanel i (Finset.mem_range.mp hi)).2
    simpa [Finset.sum_const] using this
  have hk : 0 < n * h ^ 3 / 12 := by positivity
  set μ := (trapezoid f a b n - integral f a b) / (n * h ^ 3 / 12) with hμ
  have hμ1 : f'' xm ≤ μ := by rw [hμ, le_div_iff₀ hk]; linarith
  have hμ2 : μ ≤ f'' xM := by rw [hμ, div_le_iff₀ hk]; linarith
  have hcont : ContinuousOn f'' (uIcc xm xM) := hc''.mono (uIcc_subset_Icc hxm hxM)
  obtain ⟨c, hcI, hcv⟩ := intermediate_value_uIcc hcont (show μ ∈ uIcc (f'' xm) (f'' xM) from
      Set.mem_uIcc.mpr (Or.inl ⟨hμ1, hμ2⟩))
  refine ⟨c, uIcc_subset_Icc hxm hxM hcI, ?_⟩
  have hba : b - a ≠ 0 := by linarith
  rw [hcv, hμ, hh]
  field_simp
  ring

/-! ## Problem 47: Simpson's rule for quadratics and cubics -/

/-- Problem 47(a), (b), (c): for every cubic (in particular every quadratic)
`Q(x) = αx³ + βx² + γx + δ`, `∫ₐᵇ Q = (b - a)/6 · [Q(a) + 4Q((a + b)/2) + Q(b)]`. -/
theorem problem47_bc (α β γ δ a b : ℝ) :
    integral (fun x => α * x ^ 3 + β * x ^ 2 + γ * x + δ) a b =
      (b - a) / 6 * ((α * a ^ 3 + β * a ^ 2 + γ * a + δ) +
        4 * (α * ((a + b) / 2) ^ 3 + β * ((a + b) / 2) ^ 2 + γ * ((a + b) / 2) + δ) +
        (α * b ^ 3 + β * b ^ 2 + γ * b + δ)) := by
  have hP : Primitive (fun x => α * x ^ 4 / 4 + β * x ^ 3 / 3 + γ * x ^ 2 / 2 + δ * x)
      (fun x => α * x ^ 3 + β * x ^ 2 + γ * x + δ) univ := prim fun x _ => by
    refine ((((hasDerivAt_pow 4 x).const_mul α |>.div_const 4).add
      ((hasDerivAt_pow 3 x).const_mul β |>.div_const 3)).add
      ((hasDerivAt_pow 2 x).const_mul γ |>.div_const 2) |>.add
      ((hasDerivAt_id' x).const_mul δ)).congr_deriv ?_
    push_cast; ring
  rw [integral_eq_sub_all (by fun_prop) hP]; ring

/-- Problem 47(a): if `P` is a quadratic agreeing with `f` at `0, 1, 2`, then
`∫₀² P = (f(0) + 4f(1) + f(2))/3`. -/
theorem problem47_a {f : ℝ → ℝ} {β γ δ : ℝ}
    (h0 : β * 0 ^ 2 + γ * 0 + δ = f 0) (h1 : β * 1 ^ 2 + γ * 1 + δ = f 1)
    (h2 : β * 2 ^ 2 + γ * 2 + δ = f 2) :
    integral (fun x => β * x ^ 2 + γ * x + δ) 0 2 = (f 0 + 4 * f 1 + f 2) / 3 := by
  have := problem47_bc 0 β γ δ 0 2
  simp only [zero_mul, zero_add] at this
  rw [this, ← h0, ← h1, ← h2]; ring

/-- Problem 47(b): the same for a quadratic agreeing with `f` at `a`, `(a + b)/2`, `b`. -/
theorem problem47_b {f : ℝ → ℝ} {β γ δ a b : ℝ}
    (ha : β * a ^ 2 + γ * a + δ = f a) (hm : β * ((a + b) / 2) ^ 2 + γ * ((a + b) / 2) + δ = f ((a + b) / 2))
    (hb : β * b ^ 2 + γ * b + δ = f b) :
    integral (fun x => β * x ^ 2 + γ * x + δ) a b = (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
  have := problem47_bc 0 β γ δ a b
  simp only [zero_mul, zero_add] at this
  rw [this, ← ha, ← hm, ← hb]


/-! ## Problem 48: Simpson's rule -/

/-- Problem 48(a): there is a cubic `Q(x) = c₀ + c₁x + c₂x² + c₃x³` with `Q(a) = f(a)`,
`Q(b) = f(b)`, `Q(m) = f(m)` and `Q'(m) = f'(m)`, `m = (a + b)/2` (Newton's form
`Q = P + A(x - a)(x - m)(x - b)`, `P` the quadratic interpolant). -/
theorem problem48_a (f f' : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c₀ c₁ c₂ c₃ : ℝ,
      c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3 = f a ∧
      c₀ + c₁ * b + c₂ * b ^ 2 + c₃ * b ^ 3 = f b ∧
      c₀ + c₁ * ((a + b) / 2) + c₂ * ((a + b) / 2) ^ 2 + c₃ * ((a + b) / 2) ^ 3 = f ((a + b) / 2) ∧
      c₁ + 2 * c₂ * ((a + b) / 2) + 3 * c₃ * ((a + b) / 2) ^ 2 = f' ((a + b) / 2) := by
  set m := (a + b) / 2 with hm
  have hma : m - a ≠ 0 := by rw [hm]; intro h; linarith
  have hbm : b - m ≠ 0 := by rw [hm]; intro h; linarith
  have hba : b - a ≠ 0 := by intro h; linarith
  have hmb : m - b ≠ 0 := by rw [hm]; intro h; linarith
  obtain ⟨d₁, hd₁⟩ : ∃ d, d * (m - a) = f m - f a := ⟨(f m - f a) / (m - a), by field_simp⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d, d * ((b - a) * (b - m)) = f b - f a - d₁ * (b - a) :=
    ⟨(f b - f a - d₁ * (b - a)) / ((b - a) * (b - m)), by field_simp⟩
  obtain ⟨d₃, hd₃⟩ : ∃ d, d * ((m - a) * (m - b)) = f' m - d₁ - d₂ * (m - a) :=
    ⟨(f' m - d₁ - d₂ * (m - a)) / ((m - a) * (m - b)), by field_simp⟩
  refine ⟨f a - d₁ * a + d₂ * a * m - d₃ * a * m * b, d₁ - d₂ * (a + m) + d₃ * (a * m + a * b + m * b),
    d₂ - d₃ * (a + m + b), d₃, by ring, by linear_combination hd₂, by linear_combination hd₁,
    by linear_combination hd₃⟩

/-- Rolle's theorem three times: four zeros of `g₀` give a zero of `g₃`. -/
theorem p19_rolle_chain {g₀ g₁ g₂ g₃ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt g₀ (g₁ x) x)
    (h₁ : ∀ x, HasDerivAt g₁ (g₂ x) x) (h₂ : ∀ x, HasDerivAt g₂ (g₃ x) x) {z₁ z₂ z₃ z₄ : ℝ}
    (h12 : z₁ < z₂) (h23 : z₂ < z₃) (h34 : z₃ < z₄) (e₁ : g₀ z₁ = 0) (e₂ : g₀ z₂ = 0)
    (e₃ : g₀ z₃ = 0) (e₄ : g₀ z₄ = 0) : ∃ ξ ∈ Ioo z₁ z₄, g₃ ξ = 0 := by
  obtain ⟨u₁, hu₁, f₁⟩ := p19_rolle h₀ h12 e₁ e₂
  obtain ⟨u₂, hu₂, f₂⟩ := p19_rolle h₀ h23 e₂ e₃
  obtain ⟨u₃, hu₃, f₃⟩ := p19_rolle h₀ h34 e₃ e₄
  obtain ⟨v₁, hv₁, k₁⟩ := p19_rolle h₁ (hu₁.2.trans hu₂.1) f₁ f₂
  obtain ⟨v₂, hv₂, k₂⟩ := p19_rolle h₁ (hu₂.2.trans hu₃.1) f₂ f₃
  obtain ⟨ξ, hξ, l⟩ := p19_rolle h₂ (hv₁.2.trans hv₂.1) k₁ k₂
  exact ⟨ξ, ⟨by linarith [hξ.1, hv₁.1, hu₁.1], by linarith [hξ.2, hv₂.2, hu₃.2]⟩, l⟩

/-- Derivatives of a quartic `r₀ + r₁t + r₂t² + r₃t³ + r₄t⁴`. -/
theorem p19_quartic_derivs (r₀ r₁ r₂ r₃ r₄ : ℝ) (t : ℝ) :
    HasDerivAt (fun t => r₀ + r₁ * t + r₂ * t ^ 2 + r₃ * t ^ 3 + r₄ * t ^ 4)
      (r₁ + 2 * r₂ * t + 3 * r₃ * t ^ 2 + 4 * r₄ * t ^ 3) t ∧
    HasDerivAt (fun t => r₁ + 2 * r₂ * t + 3 * r₃ * t ^ 2 + 4 * r₄ * t ^ 3)
      (2 * r₂ + 6 * r₃ * t + 12 * r₄ * t ^ 2) t ∧
    HasDerivAt (fun t => 2 * r₂ + 6 * r₃ * t + 12 * r₄ * t ^ 2) (6 * r₃ + 24 * r₄ * t) t ∧
    HasDerivAt (fun t => 6 * r₃ + 24 * r₄ * t) (24 * r₄) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((((hasDerivAt_id' t).const_mul r₁).const_add r₀).add ((hasDerivAt_pow 2 t).const_mul r₂)).add
      ((hasDerivAt_pow 3 t).const_mul r₃) |>.add ((hasDerivAt_pow 4 t).const_mul r₄)).congr_deriv ?_
    push_cast; ring
  · refine (((((hasDerivAt_id' t).const_mul (2 * r₂)).const_add r₁).add
      ((hasDerivAt_pow 2 t).const_mul (3 * r₃))).add ((hasDerivAt_pow 3 t).const_mul (4 * r₄))).congr_deriv ?_
    push_cast; ring
  · refine ((((hasDerivAt_id' t).const_mul (6 * r₃)).const_add (2 * r₂)).add
      ((hasDerivAt_pow 2 t).const_mul (12 * r₄))).congr_deriv ?_
    push_cast; ring
  · exact (((hasDerivAt_id' t).const_mul (24 * r₄)).const_add (6 * r₃)).congr_deriv (by ring)

/-- Problem 48(b): with `Q` the cubic of (a), for every `x ∈ [a, b]`,
`f(x) - Q(x) = (x - a)(x - m)²(x - b) f⁽⁴⁾(ξ)/4!` for some `ξ ∈ [a, b]` (as in Problem 11-43,
by Rolle's theorem; `m` counts as a double zero). -/
theorem problem48_b {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (hd₀ : ∀ x, HasDerivAtPoint f x (f₁ x))
    (hd₁ : ∀ x, HasDerivAtPoint f₁ x (f₂ x)) (hd₂ : ∀ x, HasDerivAtPoint f₂ x (f₃ x))
    (hd₃ : ∀ x, HasDerivAtPoint f₃ x (f₄ x)) {a b c₀ c₁ c₂ c₃ : ℝ} (hab : a < b)
    (hQa : c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3 = f a)
    (hQb : c₀ + c₁ * b + c₂ * b ^ 2 + c₃ * b ^ 3 = f b)
    (hQm : c₀ + c₁ * ((a + b) / 2) + c₂ * ((a + b) / 2) ^ 2 + c₃ * ((a + b) / 2) ^ 3 = f ((a + b) / 2))
    (hQ'm : c₁ + 2 * c₂ * ((a + b) / 2) + 3 * c₃ * ((a + b) / 2) ^ 2 = f₁ ((a + b) / 2))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, f x - (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) =
      (x - a) * (x - (a + b) / 2) ^ 2 * (x - b) * (f₄ ξ / 24) := by
  set m := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  set w : ℝ → ℝ := fun t => (t - a) * (t - m) ^ 2 * (t - b) with hw
  by_cases hxs : x = a ∨ x = m ∨ x = b
  · refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    rcases hxs with rfl | rfl | rfl
    · rw [hQa]; ring
    · rw [hQm]; ring
    · rw [hQb]; ring
  push_neg at hxs
  obtain ⟨hxa, hxm, hxb⟩ := hxs
  have hx1 : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
  have hx2 : x < b := lt_of_le_of_ne hx.2 hxb
  have hwx : w x ≠ 0 := by
    simp only [hw]
    exact mul_ne_zero (mul_ne_zero (by intro h; apply hxa; linarith)
      (pow_ne_zero 2 (by intro h; apply hxm; linarith))) (by intro h; apply hxb; linarith)
  set K := (f x - (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)) / w x with hK
  -- `R = Q + K w`, expanded
  set e₃ := -(a + b + 2 * m)
  set e₂ := a * b + 2 * m * (a + b) + m ^ 2
  set e₁ := -(2 * a * b * m + (a + b) * m ^ 2)
  set e₀ := a * b * m ^ 2
  have hR : ∀ t, c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + K * w t =
      (c₀ + K * e₀) + (c₁ + K * e₁) * t + (c₂ + K * e₂) * t ^ 2 + (c₃ + K * e₃) * t ^ 3 + K * t ^ 4 := by
    intro t; simp only [hw]; ring
  have D := fun t => p19_quartic_derivs (c₀ + K * e₀) (c₁ + K * e₁) (c₂ + K * e₂)
    (c₃ + K * e₃) K t
  have hf0 : ∀ t, HasDerivAt f (f₁ t) t := fun t => Bridge.to_hasDerivAt (hd₀ t)
  have hf1 : ∀ t, HasDerivAt f₁ (f₂ t) t := fun t => Bridge.to_hasDerivAt (hd₁ t)
  have hf2 : ∀ t, HasDerivAt f₂ (f₃ t) t := fun t => Bridge.to_hasDerivAt (hd₂ t)
  have hf3 : ∀ t, HasDerivAt f₃ (f₄ t) t := fun t => Bridge.to_hasDerivAt (hd₃ t)
  set φ : ℝ → ℝ := fun t => f t - ((c₀ + K * e₀) + (c₁ + K * e₁) * t + (c₂ + K * e₂) * t ^ 2 +
    (c₃ + K * e₃) * t ^ 3 + K * t ^ 4) with hφ
  set φ₁ : ℝ → ℝ := fun t => f₁ t - ((c₁ + K * e₁) + 2 * (c₂ + K * e₂) * t + 3 * (c₃ + K * e₃) * t ^ 2 +
    4 * K * t ^ 3) with hφ₁
  set φ₂ : ℝ → ℝ := fun t => f₂ t - (2 * (c₂ + K * e₂) + 6 * (c₃ + K * e₃) * t + 12 * K * t ^ 2) with hφ₂
  set φ₃ : ℝ → ℝ := fun t => f₃ t - (6 * (c₃ + K * e₃) + 24 * K * t) with hφ₃
  have dφ : ∀ t, HasDerivAt φ (φ₁ t) t := fun t => (hf0 t).sub (D t).1
  have dφ₁ : ∀ t, HasDerivAt φ₁ (φ₂ t) t := fun t => (hf1 t).sub (D t).2.1
  have dφ₂ : ∀ t, HasDerivAt φ₂ (φ₃ t) t := fun t => (hf2 t).sub (D t).2.2.1
  have dφ₃ : ∀ t, HasDerivAt φ₃ (f₄ t - 24 * K) t := fun t => (hf3 t).sub (D t).2.2.2
  have hφeq : ∀ t, φ t = f t - (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) - K * w t := fun t => by
    simp only [hφ]; rw [← hR t]; ring
  have zA : φ a = 0 := by rw [hφeq, hQa]; simp [hw]
  have zB : φ b = 0 := by rw [hφeq, hQb]; simp [hw]
  have zM : φ m = 0 := by rw [hφeq, hQm]; simp [hw]
  have zX : φ x = 0 := by rw [hφeq, hK, div_mul_cancel₀ _ hwx]; ring
  have zM' : φ₁ m = 0 := by
    simp only [hφ₁]
    rw [← hQ'm]
    simp only [e₃, e₂, e₁]
    ring
  -- the zeros of `φ'`
  rcases lt_or_gt_of_ne hxm with hxm' | hxm'
  · obtain ⟨y₁, hy₁, k₁⟩ := p19_rolle dφ hx1 zA zX
    obtain ⟨y₂, hy₂, k₂⟩ := p19_rolle dφ hxm' zX zM
    obtain ⟨y₃, hy₃, k₃⟩ := p19_rolle dφ hmb zM zB
    obtain ⟨ξ, hξ, e⟩ := p19_rolle_chain dφ₁ dφ₂ dφ₃ (hy₁.2.trans hy₂.1) hy₂.2 hy₃.1 k₁ k₂ zM' k₃
    refine ⟨ξ, ⟨by linarith [hξ.1, hy₁.1], by linarith [hξ.2, hy₃.2]⟩, ?_⟩
    have hKv : K = f₄ ξ / 24 := by linarith
    rw [← hKv]
    have : f x - (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) = K * w x := by rw [hK, div_mul_cancel₀ _ hwx]
    rw [this]; simp only [hw]; ring
  · obtain ⟨y₁, hy₁, k₁⟩ := p19_rolle dφ ham zA zM
    obtain ⟨y₂, hy₂, k₂⟩ := p19_rolle dφ hxm' zM zX
    obtain ⟨y₃, hy₃, k₃⟩ := p19_rolle dφ hx2 zX zB
    obtain ⟨ξ, hξ, e⟩ := p19_rolle_chain dφ₁ dφ₂ dφ₃ hy₁.2 hy₂.1 (hy₂.2.trans hy₃.1) k₁ zM' k₂ k₃
    refine ⟨ξ, ⟨by linarith [hξ.1, hy₁.1], by linarith [hξ.2, hy₃.2]⟩, ?_⟩
    have hKv : K = f₄ ξ / 24 := by linarith
    rw [← hKv]
    have : f x - (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) = K * w x := by rw [hK, div_mul_cancel₀ _ hwx]
    rw [this]; simp only [hw]; ring

/-- `∫ₐᵇ (x - a)(x - m)²(x - b) dx = -(b - a)⁵/120` (`m = (a + b)/2`). -/
theorem p19_integral_w (a b : ℝ) :
    integral (fun x => (x - a) * (x - (a + b) / 2) ^ 2 * (x - b)) a b = -(b - a) ^ 5 / 120 := by
  set m := (a + b) / 2 with hm
  have hP : Primitive (fun t => t ^ 5 / 5 - (a + b + 2 * m) * t ^ 4 / 4 +
      (a * b + 2 * m * (a + b) + m ^ 2) * t ^ 3 / 3 - (2 * a * b * m + (a + b) * m ^ 2) * t ^ 2 / 2 +
      a * b * m ^ 2 * t) (fun x => (x - a) * (x - m) ^ 2 * (x - b)) univ := prim fun t _ => by
    refine ((((((hasDerivAt_pow 5 t).div_const 5).sub (((hasDerivAt_pow 4 t).const_mul _).div_const 4)).add
      (((hasDerivAt_pow 3 t).const_mul _).div_const 3)).sub (((hasDerivAt_pow 2 t).const_mul _).div_const 2)).add
      ((hasDerivAt_id' t).const_mul _)).congr_deriv ?_
    push_cast; ring
  rw [integral_eq_sub_all (by fun_prop) hP, hm]; ring

/-- Problem 48(c): if `f⁽⁴⁾` is continuous,
`∫ₐᵇ f = (b - a)/6 [f(a) + 4f((a + b)/2) + f(b)] - (b - a)⁵ f⁽⁴⁾(c)/2880` for some `c ∈ [a, b]`. -/
theorem problem48_c {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (hd₀ : ∀ x, HasDerivAtPoint f x (f₁ x))
    (hd₁ : ∀ x, HasDerivAtPoint f₁ x (f₂ x)) (hd₂ : ∀ x, HasDerivAtPoint f₂ x (f₃ x))
    (hd₃ : ∀ x, HasDerivAtPoint f₃ x (f₄ x)) (hc : Cont f₄) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Icc a b, integral f a b =
      (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) - (b - a) ^ 5 * f₄ c / 2880 := by
  obtain ⟨c₀, c₁, c₂, c₃, hQa, hQb, hQm, hQ'm⟩ := problem48_a f f₁ hab
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (Bridge.to_hasDerivAt (hd₀ x)).continuousAt
  have hc4 : ContinuousOn f₄ (Icc a b) := fun x _ => (Bridge.to_continuousAt (hc x)).continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc4
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc4
  set Q : ℝ → ℝ := fun x => c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 with hQ
  set w : ℝ → ℝ := fun x => (x - a) * (x - (a + b) / 2) ^ 2 * (x - b) with hw
  have hQint : integral Q a b = (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
    have := problem47_bc c₃ c₂ c₁ c₀ a b
    have e : (fun x => c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) = Q := by funext x; simp only [hQ]; ring
    rw [e] at this
    rw [this, ← hQa, ← hQb, ← hQm]; ring
  have hiF : Integrable (fun x => f x - Q x) a b := integrable_of_continuous (by simp only [hQ]; fun_prop) hab
  have hiw : Integrable w a b := integrable_of_continuous (by simp only [hw]; fun_prop) hab
  have hwle : ∀ x ∈ Icc a b, w x ≤ 0 := fun x hx => by
    simp only [hw]
    have : 0 ≤ (x - (a + b) / 2) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ x - a := by linarith [hx.1]
    have h2 : x - b ≤ 0 := by linarith [hx.2]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 this) h2
  have hlo := problem13_b hab hiF (theorem6 hab hiw (f₄ xM / 24)).1 fun x hx => by
    obtain ⟨ξ, hξ, e⟩ := problem48_b hd₀ hd₁ hd₂ hd₃ hab hQa hQb hQm hQ'm hx
    show f₄ xM / 24 * w x ≤ f x - Q x
    simp only [hQ, hw]; rw [e]
    have := hwle x hx; simp only [hw] at this
    have hξm : f₄ ξ ≤ f₄ xM := hmax hξ
    have := mul_le_mul_of_nonpos_left hξm this
    linarith
  have hhi := problem13_b hab (theorem6 hab hiw (f₄ xm / 24)).1 hiF fun x hx => by
    obtain ⟨ξ, hξ, e⟩ := problem48_b hd₀ hd₁ hd₂ hd₃ hab hQa hQb hQm hQ'm hx
    show f x - Q x ≤ f₄ xm / 24 * w x
    simp only [hQ, hw]; rw [e]
    have := hwle x hx; simp only [hw] at this
    have hξm : f₄ xm ≤ f₄ ξ := hmin hξ
    have := mul_le_mul_of_nonpos_left hξm this
    linarith
  rw [(theorem6 hab hiw _).2, p19_integral_w,
    integral_sub_fun hab (integrable_of_continuous hfc hab)
      (integrable_of_continuous (by simp only [hQ]; fun_prop) hab), hQint] at hlo hhi
  have hk : 0 < (b - a) ^ 5 / 2880 := by have : 0 < b - a := (by linarith); positivity
  set μ := ((b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) - integral f a b) / ((b - a) ^ 5 / 2880) with hμ
  have hμ1 : f₄ xm ≤ μ := by rw [hμ, le_div_iff₀ hk]; nlinarith
  have hμ2 : μ ≤ f₄ xM := by rw [hμ, div_le_iff₀ hk]; nlinarith
  obtain ⟨c, hcI, hcv⟩ := intermediate_value_uIcc (hc4.mono (uIcc_subset_Icc hxm hxM))
    (show μ ∈ uIcc (f₄ xm) (f₄ xM) from Set.mem_uIcc.mpr (Or.inl ⟨hμ1, hμ2⟩))
  refine ⟨c, uIcc_subset_Icc hxm hxM hcI, ?_⟩
  rw [hcv, hμ]
  have : (b - a) ≠ 0 := by linarith
  field_simp
  ring

/-- Simpson's sum `(b - a)/(6n) [f(a) + 4∑_{i=1}^n f(t_{2i-1}) + 2∑_{i=1}^{n-1} f(t_{2i}) + f(b)]`,
`tᵢ = a + i(b - a)/(2n)`. -/
noncomputable def simpson (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / (6 * n) * (f a + 4 * ∑ i ∈ Finset.range n, f (a + (2 * i + 1 : ℕ) * ((b - a) / (2 * n))) +
    2 * ∑ i ∈ Finset.range (n - 1), f (a + (2 * i + 2 : ℕ) * ((b - a) / (2 * n))) + f b)

/-- Problem 48(d), Simpson's rule: dividing `[a, b]` into `2n` equal intervals,
`∫ₐᵇ f = Sₙ - (b - a)⁵ f⁽⁴⁾(c̄)/(2880 n⁴)` for some `c̄ ∈ [a, b]`, where `Sₙ` is Simpson's sum
(with the factor `(b - a)/(6n)`).

**Correction to Spivak:** the book (p. 396) prints the factor in front of Simpson's sum as
`(b - a)/n`; it must be `(b - a)/(6n)` (`= h/3`), as in Problem 48(c) — with `(b - a)/n` the
rule already fails for `f = 1` on `[0, 1]`, `n = 1` (`problem48_d_printed_wrong`). -/
theorem problem48_d {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (hd₀ : ∀ x, HasDerivAtPoint f x (f₁ x))
    (hd₁ : ∀ x, HasDerivAtPoint f₁ x (f₂ x)) (hd₂ : ∀ x, HasDerivAtPoint f₂ x (f₃ x))
    (hd₃ : ∀ x, HasDerivAtPoint f₃ x (f₄ x)) (hc : Cont f₄) {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 0 < n) :
    ∃ c ∈ Icc a b, integral f a b = simpson f a b n - (b - a) ^ 5 * f₄ c / (2880 * n ^ 4) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (Bridge.to_hasDerivAt (hd₀ x)).continuousAt
  have hc4 : ContinuousOn f₄ (Icc a b) := fun x _ => (Bridge.to_continuousAt (hc x)).continuousWithinAt
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc4
  obtain ⟨xM, hxM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc4
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  set h := (b - a) / (2 * n) with hh
  have hh0 : 0 < h := by rw [hh]; have : 0 < b - a := (by linarith); positivity
  set t : ℕ → ℝ := fun i => a + i * h with ht
  have ht2n : t (2 * n) = b := by simp only [ht, hh]; push_cast; field_simp; ring
  have ht_mem : ∀ i, i ≤ 2 * n → t i ∈ Icc a b := fun i hi => by
    have : (i : ℝ) ≤ 2 * n := by exact_mod_cast hi
    constructor
    · simp only [ht]; have : 0 ≤ (i : ℝ) * h := by positivity
      linarith
    · rw [← ht2n]; simp only [ht]; push_cast; nlinarith
  -- the panels `[t_{2i}, t_{2i+2}]`
  have hpan : ∀ i : ℕ, ∃ c : ℝ, i < n → c ∈ Icc a b ∧
      integral f (t (2 * i)) (t (2 * i + 2)) = (2 * h) / 6 * (f (t (2 * i)) + 4 * f (t (2 * i + 1)) +
        f (t (2 * i + 2))) - (2 * h) ^ 5 * f₄ c / 2880 := by
    intro i
    by_cases hi : i < n
    · have hlt : t (2 * i) < t (2 * i + 2) := by simp only [ht]; push_cast; nlinarith
      obtain ⟨c, hcI, e⟩ := problem48_c hd₀ hd₁ hd₂ hd₃ hc hlt
      have hm : (t (2 * i) + t (2 * i + 2)) / 2 = t (2 * i + 1) := by simp only [ht]; push_cast; ring
      have hw : t (2 * i + 2) - t (2 * i) = 2 * h := by simp only [ht]; push_cast; ring
      rw [hm, hw] at e
      have h1 := ht_mem (2 * i) (by omega)
      have h2 := ht_mem (2 * i + 2) (by omega)
      exact ⟨c, fun _ => ⟨⟨h1.1.trans hcI.1, hcI.2.trans h2.2⟩, e⟩⟩
    · exact ⟨a, fun h' => absurd h' hi⟩
  choose C hC using hpan
  have hsum : ∑ i ∈ Finset.range n, integral f (t (2 * i)) (t (2 * i + 2)) = integral f a b := by
    have := p19_sum_panels (integrable_of_continuous hfc hab) (fun i => t (2 * i)) n
      (fun i hi => ht_mem (2 * i) (by omega))
    simp only [mul_zero] at this
    rw [show t 0 = a by simp [ht], ht2n] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => by rw [show 2 * (i + 1) = 2 * i + 2 by ring]
  have hS : ∑ i ∈ Finset.range n, (2 * h) / 6 * (f (t (2 * i)) + 4 * f (t (2 * i + 1)) + f (t (2 * i + 2)))
      = simpson f a b n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [simpson, Nat.add_sub_cancel, ← hh, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun i => f (t (2 * i))), Finset.sum_range_succ (fun i => f (t (2 * i + 2))),
      ← Finset.mul_sum]
    have h0 : t (2 * 0) = a := by simp [ht]
    rw [h0, show 2 * k + 2 = 2 * (k + 1) by ring, ht2n]
    simp only [ht]
    have e1 : ∀ i : ℕ, ((2 * (i + 1) : ℕ) : ℝ) = ((2 * i + 2 : ℕ) : ℝ) := fun i => by push_cast; ring
    simp only [e1]
    rw [show (b - a) / (6 * ((k + 1 : ℕ) : ℝ)) = 2 * h / 6 by rw [hh]; field_simp]
    ring
  -- the error term
  have hE1 : ∑ i ∈ Finset.range n, f₄ (C i) ≥ n * f₄ xm := by
    have := Finset.sum_le_sum (s := Finset.range n) (f := fun _ => f₄ xm) (g := fun i => f₄ (C i))
      fun i hi => show f₄ xm ≤ f₄ (C i) from hmin (hC i (Finset.mem_range.mp hi)).1
    simpa [Finset.sum_const] using this
  have hE2 : ∑ i ∈ Finset.range n, f₄ (C i) ≤ n * f₄ xM := by
    have := Finset.sum_le_sum (s := Finset.range n) (f := fun i => f₄ (C i)) (g := fun _ => f₄ xM)
      fun i hi => show f₄ (C i) ≤ f₄ xM from hmax (hC i (Finset.mem_range.mp hi)).1
    simpa [Finset.sum_const] using this
  set μ := (∑ i ∈ Finset.range n, f₄ (C i)) / n with hμ
  have hμ1 : f₄ xm ≤ μ := by rw [hμ, le_div_iff₀ hnr]; linarith
  have hμ2 : μ ≤ f₄ xM := by rw [hμ, div_le_iff₀ hnr]; linarith
  obtain ⟨c, hcI, hcv⟩ := intermediate_value_uIcc (hc4.mono (uIcc_subset_Icc hxm hxM))
    (show μ ∈ uIcc (f₄ xm) (f₄ xM) from Set.mem_uIcc.mpr (Or.inl ⟨hμ1, hμ2⟩))
  refine ⟨c, uIcc_subset_Icc hxm hxM hcI, ?_⟩
  have htot : integral f a b = simpson f a b n - (2 * h) ^ 5 / 2880 * ∑ i ∈ Finset.range n, f₄ (C i) := by
    rw [← hsum, ← hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hC i (Finset.mem_range.mp hi)).2]; ring
  rw [htot, hcv, hμ, hh]
  field_simp

/-- Problem 48(d) with the factor `(b - a)/n` exactly as printed is false: for `f = 1` on
`[0, 1]` and `n = 1` (so `f⁽⁴⁾ = 0`), `∫₀¹ 1 = 1`, but the printed right side is
`(1/1)(1 + 4 + 1) - 0 = 6`. -/
theorem problem48_d_printed_wrong :
    integral (fun _ => (1:ℝ)) 0 1 ≠
      (1 - 0) / ((1:ℕ):ℝ) * (1 + 4 * ∑ _i ∈ Finset.range 1, (1:ℝ) +
        2 * ∑ _i ∈ Finset.range (1 - 1), (1:ℝ) + 1) - (1 - 0) ^ 5 * 0 / (2880 * ((1:ℕ):ℝ) ^ 4) := by
  rw [(integral_const (show (0:ℝ) < 1 by norm_num) 1).2]
  norm_num

end Chapter19
end Spivak
