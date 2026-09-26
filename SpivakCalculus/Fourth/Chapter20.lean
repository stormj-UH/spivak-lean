/-
# Spivak, *Calculus*, 4th edition, Chapter 20: the changed text and the new problems

Chapter 20 is one of the two chapters whose *text* the preface says was changed.  The
4th edition reorganises the treatment of the remainder (see `docs/fourth/chapter20.md`):

* A new **Lemma** (p. 423) replaces Spivak's function `S(t) = R_{n,t}(x)` as the route to
  Taylor's Theorem: if `R⁽ᵏ⁾(a) = 0` for `k ≤ n`, then `R(x)/(x-a)ⁿ⁺¹ = R⁽ⁿ⁺¹⁾(t)/(n+1)!`
  for some `t ∈ (a, x)` (`lemma_ratio`), proved by induction with the Cauchy Mean Value
  Theorem.  **Theorem 4** (p. 424) now states *only* the Lagrange form and is deduced from
  the Lemma (`theorem4`, `theorem4_uIcc`).
* The Lagrange form is also obtained from the integral form on p. 423, by bounding
  `f⁽ⁿ⁺¹⁾/n!` between its minimum and maximum (`lagrange_of_integral`,
  `lagrange_of_integral_cont`).
* The estimate for `eˣ` (p. 426) is now stated for the remainder itself
  (`exp_remainder_le`), and the expansion of `log(1+x)` (p. 427) is now read off from the
  Lagrange form (`log1p_lagrange`, `log1p_lagrange_le`).

New problems: **12**, **13**, **14** (integrals of `sin x/x`, `(eˣ-1)/x`, `exp(x²)`),
**19** (Lagrange's device, i.e. the 3rd edition's own proof of Theorem 4, turned into a
problem).  Changed problems: **5(a)** (the 4th edition asks in addition for the fifth
degree Taylor polynomial), **15** and **16** (= 3rd ed. 10 and 11, restated for the
remainder `R_{n,0}` instead of the integral).

Problems 9, 10 and 11 (Taylor polynomials of sums, products, quotients and composites)
are in `SpivakCalculus/Fourth/Chapter20B.lean`.
-/
import SpivakCalculus.Chapter20Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter20

open Set Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter13 Spivak.Chapter14
open Spivak.Chapter20 Real Finset

/-! ## The new Lemma (p. 423) -/

/-- **Lemma** (4th ed., p. 423).  If `R` is `(n+1)`-times differentiable on `[a, b]` and
`R⁽ᵏ⁾(a) = 0` for `k = 0, 1, …, n`, then for any `x ∈ (a, b]`,
`R(x)/(x-a)ⁿ⁺¹ = R⁽ⁿ⁺¹⁾(t)/(n+1)!` for some `t ∈ (a, x)`.

Here `G` is the derivative sequence `R, R', …`; Spivak's induction on `n` uses the Cauchy
Mean Value Theorem, and the case `n = 0` is the Mean Value Theorem. -/
theorem lemma_ratio : ∀ (n : ℕ) (G : ℕ → ℝ → ℝ) (a b : ℝ), a < b →
    (∀ k ≤ n, ∀ t ∈ Icc a b, HasDerivAtPoint (G k) t (G (k + 1) t)) →
    (∀ k ≤ n, G k a = 0) →
    ∀ x ∈ Ioc a b, ∃ t ∈ Ioo a x,
      G 0 x / (x - a) ^ (n + 1) = G (n + 1) t / (n + 1).factorial := by
  intro n
  induction n with
  | zero =>
    intro G a b hab hG h0 x hx
    have hxa : a < x := hx.1
    obtain ⟨t, ht, h⟩ := Chapter11.mvt_of_deriv_Icc hxa
      (fun y hy => hG 0 le_rfl y ⟨hy.1, le_trans hy.2 hx.2⟩)
    refine ⟨t, ht, ?_⟩
    rw [h0 0 le_rfl, sub_zero] at h
    rw [show ((0:ℕ) + 1).factorial = 1 from rfl]
    push_cast
    rw [pow_one, h, mul_div_assoc, div_self (sub_ne_zero.mpr hxa.ne'), mul_one, div_one]
  | succ n ih =>
    intro G a b hab hG h0 x hx
    have hxa : a < x := hx.1
    have hgd : ∀ t : ℝ, HasDerivAtPoint (fun s : ℝ => (s - a) ^ (n + 2)) t
        ((n + 2 : ℕ) * (t - a) ^ (n + 1)) := fun t => by
      have := Chapter10.pow_comp (n + 2) (show HasDerivAtPoint (fun s : ℝ => s - a) t 1 by
        simpa using Chapter10.sub_deriv (Chapter10.hasDeriv_id t) (hasDeriv_const a t))
      simpa using this
    have hGc : Chapter07.ContinuousOnIcc (G 0) a x := fun t ht =>
      Chapter09.theorem1 ⟨_, hG 0 (by omega) t ⟨ht.1, le_trans ht.2 hx.2⟩⟩
    obtain ⟨z, hz, hcm⟩ := Chapter11.theorem8 (f := G 0) (g := fun s : ℝ => (s - a) ^ (n + 2))
      (f' := G 1) (g' := fun t => (n + 2 : ℕ) * (t - a) ^ (n + 1)) hxa hGc
      (fun t _ => Chapter09.theorem1 ⟨_, hgd t⟩)
      (fun t ht => hG 0 (by omega) t ⟨ht.1.le, le_trans ht.2.le hx.2⟩)
      (fun t _ => hgd t)
    rw [h0 0 (by omega), sub_zero] at hcm
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero] at hcm
    have hzb : z ∈ Ioc a b := ⟨hz.1, le_trans hz.2.le hx.2⟩
    obtain ⟨t, ht, hIH⟩ := ih (fun k => G (k + 1)) a b hab
      (fun k hk s hs => hG (k + 1) (by omega) s hs) (fun k hk => h0 (k + 1) (by omega)) z hzb
    refine ⟨t, ⟨ht.1, lt_trans ht.2 hz.2⟩, ?_⟩
    have hza : (0:ℝ) < z - a := sub_pos.mpr hz.1
    have hxa' : (0:ℝ) < x - a := sub_pos.mpr hxa
    have hfac : (0:ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hn2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hn2] at hcm
    have key : G 0 x / (x - a) ^ (n + 1 + 1) = G 1 z / (((n : ℝ) + 2) * (z - a) ^ (n + 1)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      rw [show n + 1 + 1 = n + 2 from rfl]
      linear_combination hcm
    rw [key]
    have hIH' : G 1 z = G (n + 1 + 1) t / ((n + 1).factorial : ℝ) * (z - a) ^ (n + 1) := by
      rw [← hIH]; field_simp
    rw [hIH']
    have hf2 : ((n + 1 + 1).factorial : ℝ) = ((n:ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf2]
    field_simp

/-! ## Theorem 4 (4th ed., p. 424): the Lagrange form, from the Lemma -/

/-- The derivative sequence of the remainder `R_{n,a}`: `R⁽ᵏ⁾(y) = f⁽ᵏ⁾(y) - P_{n-k,a,f⁽ᵏ⁾}(y)`
for `k ≤ n`, and `R⁽ᵏ⁾ = f⁽ᵏ⁾` for `k > n`. -/
noncomputable def remSeq (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  F k y - ∑ i ∈ range (n + 1 - k), F (i + k) a / i.factorial * (y - a) ^ i

theorem remSeq_zero (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) : remSeq F n a 0 = remainder F n a := by
  funext y
  simp only [remSeq, remainder, taylor, Nat.sub_zero, Nat.add_zero]

theorem remSeq_gt {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℝ} {k : ℕ} (hk : n < k) :
    remSeq F n a k = F k := by
  funext y
  simp [remSeq, Nat.sub_eq_zero_of_le (by omega : n + 1 ≤ k)]

theorem remSeq_at (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) {k : ℕ} (hk : k ≤ n) :
    remSeq F n a k a = 0 := by
  have hpos : 0 < n + 1 - k := by omega
  simp only [remSeq, sub_self]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    rw [zero_pow hi0]; ring
  · intro h; exact absurd (Finset.mem_range.mpr hpos) h

theorem remSeq_deriv {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℝ} {s : Set ℝ}
    (hF : ∀ k ≤ n, ∀ t ∈ s, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∀ k ≤ n, ∀ t ∈ s, HasDerivAtPoint (remSeq F n a k) t (remSeq F n a (k + 1) t) := by
  intro k hk t ht
  have hpoly : HasDerivAtPoint
      (fun y => ∑ i ∈ range (n + 1 - k), F (i + k) a / i.factorial * (y - a) ^ i) t
      (∑ i ∈ range (n - k), F (i + (k + 1)) a / i.factorial * (t - a) ^ i) := by
    apply Bridge.of_hasDerivAt
    have h := HasDerivAt.fun_sum (u := range (n + 1 - k)) (x := t)
      (A := fun i y => F (i + k) a / (i.factorial : ℝ) * (y - a) ^ i)
      (A' := fun i => F (i + k) a / (i.factorial : ℝ) * (i * (t - a) ^ (i - 1)))
      (fun i _ => by
        simpa using (((hasDerivAt_id t).sub_const a).pow i).const_mul
          (F (i + k) a / (i.factorial : ℝ)))
    refine h.congr_deriv ?_
    rw [show n + 1 - k = (n - k) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.factorial_succ]
    push_cast
    rw [show i + 1 + k = i + (k + 1) by omega]
    field_simp
  have hd := Chapter10.sub_deriv (hF k hk t ht) hpoly
  have e : remSeq F n a (k + 1) t =
      F (k + 1) t - ∑ i ∈ range (n - k), F (i + (k + 1)) a / i.factorial * (t - a) ^ i := by
    simp only [remSeq]
    rw [show n + 1 - (k + 1) = n - k by omega]
  rw [e]
  exact hd

/-- **Theorem 4 (Taylor's Theorem, 4th ed.)**, for `a < x`: if `f', …, f⁽ⁿ⁺¹⁾` are defined
on `[a, x]`, then `R_{n,a}(x) = f⁽ⁿ⁺¹⁾(t)/(n+1)! · (x - a)ⁿ⁺¹` for some `t ∈ (a, x)`.

The 4th edition states *only* this (Lagrange) form, and deduces it from `lemma_ratio`. -/
theorem theorem4 {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∃ t ∈ Ioo a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1) := by
  obtain ⟨t, ht, h⟩ := lemma_ratio n (remSeq F n a) a x hax (remSeq_deriv hF)
    (fun k hk => remSeq_at F n a hk) x ⟨hax, le_rfl⟩
  refine ⟨t, ht, ?_⟩
  rw [remSeq_zero] at h
  rw [remSeq_gt (by omega)] at h
  have hxa : (x - a) ^ (n + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hax.ne')
  field_simp at h
  field_simp
  linear_combination h

/-- The Lagrange form for `x` on either side of `a` (4th ed.): a restatement of
`Chapter20.lagrange_uIcc`, now with the 4th edition's proof on `a < x`. -/
theorem theorem4_uIcc {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ}
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∃ t ∈ uIcc a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1) :=
  Chapter20.lagrange_uIcc hF

/-! ## The Lagrange form from the integral form (p. 423) -/

/-- `∫ₐˣ (x - t)ⁿ dt = (x-a)ⁿ⁺¹/(n+1)`. -/
theorem integral_sub_pow (n : ℕ) (a x : ℝ) :
    ∫ t in a..x, (x - t) ^ n = (x - a) ^ (n + 1) / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ n) x, sub_self,
    _root_.integral_pow]
  simp

/-- **The Lagrange form from the integral form** (4th ed., p. 423).  If `m` and `M` bound
`f⁽ⁿ⁺¹⁾/n!` on `[a, x]`, then `R_{n,a}(x) = α·(x-a)ⁿ⁺¹/(n+1)` for some `α ∈ [m, M]`. -/
theorem lagrange_of_integral {F : ℕ → ℝ → ℝ} {n : ℕ} {a x m M : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t))
    (hc : ∀ t ∈ uIcc a x, ContinuousAtPoint (F (n + 1)) t)
    (hm : ∀ t ∈ Icc a x, m ≤ F (n + 1) t / n.factorial)
    (hM : ∀ t ∈ Icc a x, F (n + 1) t / n.factorial ≤ M) :
    ∃ α ∈ Icc m M, remainder F n a x = α * (x - a) ^ (n + 1) / (n + 1) := by
  have huIcc : uIcc a x = Icc a x := uIcc_of_le hax.le
  have hint := Chapter20.integral_form hF hc
  have hcm : ∀ t ∈ uIcc a x, ContinuousAt (fun t => F (n + 1) t / n.factorial * (x - t) ^ n) t :=
    fun t ht => (Bridge.to_continuousAt (hc t ht)).div_const _ |>.mul
      ((continuousAt_const.sub continuousAt_id).pow n)
  rw [Chapter20.sint_eq_on hcm] at hint
  have hintg : IntervalIntegrable (fun t => F (n + 1) t / (n.factorial : ℝ) * (x - t) ^ n)
      MeasureTheory.volume a x :=
    ContinuousOn.intervalIntegrable fun t ht => (hcm t ht).continuousWithinAt
  have hpow : IntervalIntegrable (fun t : ℝ => (x - t) ^ n) MeasureTheory.volume a x :=
    ((continuous_const.sub continuous_id).pow n).intervalIntegrable _ _
  have hlow : m * ((x - a) ^ (n + 1) / (n + 1)) ≤ remainder F n a x := by
    rw [hint, ← integral_sub_pow n a x, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax.le (hpow.const_mul m) hintg fun t ht => ?_
    have hxt : (0:ℝ) ≤ (x - t) ^ n := pow_nonneg (by linarith [ht.2]) n
    have := hm t ht
    nlinarith
  have hhigh : remainder F n a x ≤ M * ((x - a) ^ (n + 1) / (n + 1)) := by
    rw [hint, ← integral_sub_pow n a x, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax.le hintg (hpow.const_mul M) fun t ht => ?_
    have hxt : (0:ℝ) ≤ (x - t) ^ n := pow_nonneg (by linarith [ht.2]) n
    have := hM t ht
    nlinarith
  have hq : (0:ℝ) < (x - a) ^ (n + 1) / (n + 1) := by
    have : (0:ℝ) < x - a := by linarith
    positivity
  refine ⟨remainder F n a x / ((x - a) ^ (n + 1) / (n + 1)), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hq]; exact hlow
  · rw [div_le_iff₀ hq]; exact hhigh
  · rw [mul_div_assoc]
    exact (div_mul_cancel₀ _ (ne_of_gt hq)).symm

/-- Spivak's next step (p. 423): with `f⁽ⁿ⁺¹⁾` continuous the number `α` is a value
`f⁽ⁿ⁺¹⁾(t)/n!`, which gives the Lagrange form. -/
theorem lagrange_of_integral_cont {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ uIcc a x, HasDerivAtPoint (F k) t (F (k + 1) t))
    (hc : ∀ t ∈ uIcc a x, ContinuousAtPoint (F (n + 1)) t) :
    ∃ t ∈ Icc a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1) := by
  have huIcc : uIcc a x = Icc a x := uIcc_of_le hax.le
  have hcon : ContinuousOn (fun t => F (n + 1) t / (n.factorial : ℝ)) (Icc a x) := fun t ht =>
    ((Bridge.to_continuousAt (hc t (by rw [huIcc]; exact ht))).div_const _).continuousWithinAt
  have hne : (Icc a x).Nonempty := ⟨a, ⟨le_rfl, hax.le⟩⟩
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcon
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcon
  obtain ⟨α, hα, hR⟩ := lagrange_of_integral hax hF hc (fun t ht => hmin ht) (fun t ht => hmax ht)
  have hsub : uIcc t₁ t₂ ⊆ Icc a x := uIcc_subset_Icc ht₁ ht₂
  have hmem : α ∈ uIcc (F (n + 1) t₁ / (n.factorial : ℝ)) (F (n + 1) t₂ / (n.factorial : ℝ)) := by
    rw [uIcc_of_le (le_trans hα.1 hα.2)]; exact hα
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc (a := t₁) (b := t₂)
    (f := fun t => F (n + 1) t / (n.factorial : ℝ)) (hcon.mono hsub) hmem
  refine ⟨t, hsub ht, ?_⟩
  rw [hR, ← hval, Nat.factorial_succ]
  push_cast
  have hf : ((n.factorial : ℝ)) ≠ 0 := by positivity
  field_simp

/-! ## The estimate for `eˣ` (p. 426) and the expansion of `log(1+x)` (p. 427) -/

/-- **p. 426** (4th ed.).  For `x ≥ 0` the remainder for `eˣ` satisfies
`0 ≤ R_{n,0}(x) ≤ eˣxⁿ⁺¹/(n+1)!`.  The 4th edition reads this off the Lagrange form
(the 3rd edition estimated the integral form instead). -/
theorem exp_remainder_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ remainder Chapter20.expD n 0 x ∧
      remainder Chapter20.expD n 0 x ≤ Real.exp x * x ^ (n + 1) / (n + 1).factorial := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [Chapter20.remainder_self]; exact ⟨le_rfl, by positivity⟩
  · obtain ⟨t, ht, h⟩ := theorem4 (F := Chapter20.expD) (n := n) hx0
      (fun k _ s _ => Chapter20.expD_deriv k s)
    have hfac : (0:ℝ) < ((n + 1).factorial : ℝ) := by positivity
    rw [h]
    simp only [Chapter20.expD, sub_zero]
    constructor
    · positivity
    · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfac]
      have : Real.exp t ≤ Real.exp x := Real.exp_le_exp.mpr ht.2.le
      nlinarith [pow_nonneg hx (n + 1)]

/-- **p. 427** (4th ed.).  For `x > 0` the Lagrange form gives
`log(1+x) = x - x²/2 + ⋯ + (-1)ⁿ⁻¹xⁿ/n + (-1)ⁿsⁿ⁺¹/(n+1)` for some `s ∈ (0, x)`.

(As printed, the remainder is written `(-1)ⁿtⁿ⁺¹/(n+1)` with `t` the point supplied by the
Lagrange form; that form of the remainder is really `(-1)ⁿ/(n+1)·(x/(1+t))ⁿ⁺¹`, and
`s = x/(1+t)` does lie in `(0, x)`, so the printed statement is correct as it stands.) -/
theorem log1p_lagrange (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ s ∈ Ioo 0 x, Real.log (1 + x) =
      ∑ k ∈ range n, (-1) ^ k * x ^ (k + 1) / (k + 1) + (-1) ^ n * s ^ (n + 1) / (n + 1) := by
  obtain ⟨t, ht, h⟩ := theorem4 (F := Chapter20.log1pD) (n := n) hx
    (fun k _ s hs => Chapter20.log1pD_deriv k (by linarith [hs.1]))
  have ht0 : (0:ℝ) < 1 + t := by linarith [ht.1]
  refine ⟨x / (1 + t), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ ht0]; nlinarith [ht.1]
  · have hL : Chapter20.log1pD (n + 1) t = (-1) ^ n * (n.factorial : ℝ) / (1 + t) ^ (n + 1) := by
      simp only [Chapter20.log1pD, Chapter20.logD]
    have hr : remainder Chapter20.log1pD n 0 x =
        Real.log (1 + x) - ∑ k ∈ range n, (-1) ^ k * x ^ (k + 1) / (k + 1) := by
      rw [Chapter20.remainder, Chapter20.taylor_log1p]
      simp [Chapter20.log1pD, Chapter20.logD]
    rw [hr, hL, sub_zero, Nat.factorial_succ] at h
    have hfac : ((n.factorial : ℝ)) ≠ 0 := by positivity
    have hne : ((1:ℝ) + t) ^ (n + 1) ≠ 0 := by positivity
    have hn1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow]
    push_cast at h ⊢
    field_simp at h ⊢
    linarith [h]

/-- The estimate that accompanies it: `|(-1)ⁿsⁿ⁺¹/(n+1)| ≤ xⁿ⁺¹/(n+1)`. -/
theorem log1p_lagrange_le (n : ℕ) {x s : ℝ} (hs : s ∈ Ioo 0 x) :
    |(-1 : ℝ) ^ n * s ^ (n + 1) / (n + 1)| ≤ x ^ (n + 1) / (n + 1) := by
  have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_pos hs.1, abs_of_pos hn]
  gcongr
  exacts [hs.1.le, hs.2.le]

/-! ## Problem 15 (= 3rd ed. 10, restated for the remainder) -/

/-- **Problem 15.**  For `x ≤ 0` the remainder `R_{n,0}` for `eˣ` satisfies
`|R_{n,0}| ≤ |x|ⁿ⁺¹/(n+1)!`. -/
theorem problem15 (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    |remainder Chapter20.expD n 0 x| ≤ |x| ^ (n + 1) / (n + 1).factorial := by
  have hb := Chapter20.remainder_bound (F := Chapter20.expD) (n := n) (a := 0) (x := x) (M := 1)
    Chapter20.expD_deriv.on
    (fun t ht => by
      rw [uIcc_of_ge hx] at ht
      simp only [Chapter20.expD]
      rw [abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_one_iff.mpr ht.2)
  simpa using hb

/-! ## Problem 16 (= 3rd ed. 11, restated for the remainder) -/

/-- **Problem 16.**  For `-1 < x ≤ 0` the remainder `R_{n,0}` for `log(1+x)` satisfies
`|R_{n,0}| ≤ |x|ⁿ⁺¹/((1+x)(n+1))`. -/
theorem problem16 (n : ℕ) {x : ℝ} (hx1 : -1 < x) (hx : x ≤ 0) :
    |remainder Chapter20.log1pD n 0 x| ≤ |x| ^ (n + 1) / ((1 + x) * (n + 1)) := by
  have hr : remainder Chapter20.log1pD n 0 x =
      (-1) ^ n * integral (fun t => t ^ n / (1 + t)) 0 x := by
    rw [Chapter20.remainder, Chapter20.taylor_log1p]
    have := Chapter20.log_integral n hx1
    simp only [Chapter20.log1pD, Chapter20.logD]
    rw [this]; ring
  rw [hr, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact Chapter20.problem11 n hx1 hx

/-! ## Problem 19: Lagrange's device (the 3rd edition's proof of Theorem 4) -/

/-- **Problem 19(a)**, first step: with `S(t) = R_{n,t}(x)`, everything collapses and
`S'(t) = -f⁽ⁿ⁺¹⁾(t)/n! · (x - t)ⁿ`. -/
theorem problem19_S_deriv (F : ℕ → ℝ → ℝ) (x : ℝ) (n : ℕ) (t : ℝ)
    (hF : ∀ k ≤ n, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    HasDerivAtPoint (fun t => remainder F n t x) t
      (-(F (n + 1) t / n.factorial * (x - t) ^ n)) := by
  have := Chapter10.sub_deriv (Chapter09.hasDeriv_const (F 0 x) t)
    (Spivak.Chapter20.hasDeriv_taylor_t F x n t hF)
  simpa [Spivak.Chapter20.remainder] using this

/-- **Problem 19(a)**: applying the Cauchy Mean Value Theorem to `S` and
`h(t) = (x-t)ⁿ⁺¹` gives the Lagrange form. -/
theorem problem19_a {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∃ t ∈ Ioo a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1) :=
  (Spivak.Chapter20.theorem4 hax hF).2.1

/-- **Problem 19(b)**: the regular Mean Value Theorem applied to `S` gives the "strange
hybrid formula" `R_{n,a}(x) = f⁽ⁿ⁺¹⁾(t)/n! · (x-t)ⁿ(x-a)`, the **Cauchy form**. -/
theorem problem19_b {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    ∃ t ∈ Ioo a x, remainder F n a x = F (n + 1) t / n.factorial * (x - t) ^ n * (x - a) :=
  (Spivak.Chapter20.theorem4 hax hF).1

/-! ## Problem 5(a): the fifth degree Taylor polynomial (new in the 4th edition) -/

/-- **Problem 5(a)**, second half (new in the 4th edition): using the *fifth* degree Taylor
polynomial of `cos`, the solutions of `x² = cos x` satisfy `|x² - (18 - 10√3)| < 1/1000`,
a much better approximation than the `|x² - 2/3| < 1/70` given by the third degree
polynomial.  (`18 - 10√3 = 0.67949…` is the root of `u²/24 - 3u/2 + 1 = 0` in `[0,1]`.) -/
theorem problem5_a_fifth (x : ℝ) (hx : x ^ 2 = cos x) :
    |x ^ 2 - (18 - 10 * √3)| < 1 / 1000 := by
  obtain ⟨-, hB, -⟩ := (Spivak.Chapter20.problem5_a).2 x hx
  rw [abs_lt] at hB
  have hc := Spivak.Chapter20.cos_error' 2 x
  have hsum : ∑ i ∈ range 3, (-1:ℝ) ^ i * x ^ (2 * i) / (2 * i).factorial =
      1 - x ^ 2 / 2 + (x ^ 2) ^ 2 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  have hx6 : |x| ^ (2 * 2 + 2) = (x ^ 2) ^ 3 := by
    rw [← abs_pow, show x ^ (2 * 2 + 2) = (x ^ 2) ^ 3 by ring,
      abs_of_nonneg (show (0:ℝ) ≤ (x ^ 2) ^ 3 by positivity)]
  have hf6 : (((2 * 2 + 2 : ℕ)).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hsum, hx6, hf6, ← hx] at hc
  set u := x ^ 2 with hudef
  have hu0 : (0:ℝ) ≤ u := sq_nonneg x
  have hub : u < 2 / 3 + 1 / 70 := by linarith [hB.2]
  have hs2 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsl : (1.7320508 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hsu : √3 < 1.7320509 := by nlinarith [Real.sqrt_nonneg 3]
  set u0 := 18 - 10 * √3 with hu0d
  have hfac : (u - u0) * (3 / 2 - (u + u0) / 24) = 3 / 2 * u - u ^ 2 / 24 - 1 := by
    rw [hu0d]; nlinarith [hs2]
  have hcube : u ^ 3 / 720 < 1 / 2000 := by nlinarith
  have hpos : (1.44 : ℝ) < 3 / 2 - (u + u0) / 24 := by rw [hu0d]; nlinarith
  have h1 : |(u - u0) * (3 / 2 - (u + u0) / 24)| ≤ u ^ 3 / 720 := by
    rw [hfac, show 3 / 2 * u - u ^ 2 / 24 - 1 = u - (1 - u / 2 + u ^ 2 / 24) by ring]
    exact hc
  rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 3 / 2 - (u + u0) / 24)] at h1
  have h2 : |u - u0| * 1.44 < 1 / 2000 := by nlinarith [abs_nonneg (u - u0)]
  linarith [abs_nonneg (u - u0)]

/-! ## Problem 12 (new): `f(x) = sin x / x` -/

/-- Spivak's `f(x) = sin x/x` for `x ≠ 0`, `f(0) = 1`. -/
noncomputable def sinc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x

theorem sinc_zero : sinc 0 = 1 := by simp [sinc]

theorem sinc_of_ne {x : ℝ} (hx : x ≠ 0) : sinc x = Real.sin x / x := by simp [sinc, hx]

/-- **Problem 12**, first part: `f(x) = (1 - x²/3! + x⁴/5! - ⋯ + (-1)ⁿx²ⁿ/(2n+1)!) + R(x)`
with `|R(x)| ≤ |x|²ⁿ⁺¹/(2n+2)!`, obtained by dividing the estimate for `sin` by `x`. -/
theorem problem12_bound (n : ℕ) (x : ℝ) :
    |sinc x - ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i + 1).factorial| ≤
      |x| ^ (2 * n + 1) / (2 * n + 2).factorial := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sinc_zero]
    have : ∑ i ∈ range (n + 1), (-1:ℝ) ^ i * (0:ℝ) ^ (2 * i) / (2 * i + 1).factorial = 1 := by
      rw [Finset.sum_eq_single 0]
      · norm_num
      · intro i _ hi; rw [zero_pow (by omega)]; ring
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    rw [this]
    simp [zero_pow]
  · have hs := Spivak.Chapter20.sin_error n x
    have hxa : (0:ℝ) < |x| := abs_pos.mpr hx
    have he : sinc x - ∑ i ∈ range (n + 1), (-1:ℝ) ^ i * x ^ (2 * i) / (2 * i + 1).factorial =
        (Real.sin x - ∑ i ∈ range (n + 1), (-1:ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial)
          / x := by
      rw [sinc_of_ne hx, sub_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ]
      field_simp
    rw [he, abs_div]
    rw [div_le_div_iff₀ hxa (by positivity)]
    calc |Real.sin x - ∑ i ∈ range (n + 1), (-1:ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1).factorial| *
          ((2 * n + 2).factorial : ℝ)
        ≤ (|x| ^ (2 * n + 2) / (2 * n + 2).factorial) * ((2 * n + 2).factorial : ℝ) := by
          gcongr
      _ = |x| ^ (2 * n + 1) * |x| := by
          rw [div_mul_cancel₀ _ (by positivity), pow_succ]

theorem sinc_continuous : Continuous sinc := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rw [sub_zero] at hy
    have h := problem12_bound 0 y
    have hsum : ∑ i ∈ range 1, (-1:ℝ) ^ i * y ^ (2 * i) / (2 * i + 1).factorial = 1 := by
      norm_num
    rw [hsum] at h
    rw [sinc_zero]
    have hf : (((2 * 0 + 2 : ℕ)).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf, show 2 * 0 + 1 = 1 from rfl, pow_one] at h
    linarith
  · have : sinc =ᶠ[nhds x] fun y => Real.sin y / y :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy => sinc_of_ne hy
    exact ContinuousAt.congr (Real.continuous_sin.continuousAt.div continuousAt_id hx) this.symm

/-- **Problem 12**, second part: `∫₀¹ (sin x)/x dx = 1703/1800 + R` with `|R| < 10⁻³`
(and `1703/1800 = 0.946…`). -/
theorem problem12_integral :
    |integral sinc 0 1 - 1703 / 1800| < 1 / 1000 := by
  have hP : Continuous fun x : ℝ => 1 - x ^ 2 / 6 + x ^ 4 / 120 := by fun_prop
  have hsi : integral sinc 0 1 = ∫ x in (0:ℝ)..1, sinc x :=
    Spivak.Chapter20.sint_eq sinc_continuous 0 1
  have hPi : ∫ x in (0:ℝ)..1, (1 - x ^ 2 / 6 + x ^ 4 / 120) = 1703 / 1800 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x - x ^ 3 / 18 + x ^ 5 / 600)
      (fun x _ => by
        have h := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 18)).add
          ((hasDerivAt_pow 5 x).div_const 600))
        convert h using 1
        push_cast
        ring)
      (hP.intervalIntegrable _ _)]
    norm_num
  have hd : IntervalIntegrable (fun x : ℝ => sinc x - (1 - x ^ 2 / 6 + x ^ 4 / 120))
      MeasureTheory.volume 0 1 := (sinc_continuous.sub hP).intervalIntegrable _ _
  have hb : ∀ x ∈ uIcc (0:ℝ) 1, |sinc x - (1 - x ^ 2 / 6 + x ^ 4 / 120)| ≤ x ^ 5 / 720 := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    have h := problem12_bound 2 x
    have hsum : ∑ i ∈ range 3, (-1:ℝ) ^ i * x ^ (2 * i) / (2 * i + 1).factorial =
        1 - x ^ 2 / 6 + x ^ 4 / 120 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    have hf : (((2 * 2 + 2 : ℕ)).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hsum, hf, show 2 * 2 + 1 = 5 from rfl, abs_of_nonneg hx.1] at h
    exact h
  have hbound : |∫ x in (0:ℝ)..1, (sinc x - (1 - x ^ 2 / 6 + x ^ 4 / 120))| ≤
      ∫ x in (0:ℝ)..1, x ^ 5 / 720 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) hd.abs
      (((continuous_pow 5).div_const 720).intervalIntegrable _ _) fun x hx => ?_
    exact hb x (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hx)
  have hrhs : (∫ x in (0:ℝ)..1, x ^ 5 / 720) = 1 / 4320 := by
    rw [intervalIntegral.integral_div, _root_.integral_pow]
    norm_num
  rw [intervalIntegral.integral_sub (sinc_continuous.intervalIntegrable _ _)
    (hP.intervalIntegrable _ _), hPi, hrhs] at hbound
  rw [hsi]
  linarith [hbound]

/-! ## Problem 13 (new): `f(x) = (eˣ - 1)/x` -/

/-- Spivak's `f(x) = (eˣ - 1)/x` for `x ≠ 0`, `f(0) = 1`. -/
noncomputable def expm1x (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x

theorem expm1x_zero : expm1x 0 = 1 := by simp [expm1x]

theorem expm1x_of_ne {x : ℝ} (hx : x ≠ 0) : expm1x x = (Real.exp x - 1) / x := by
  simp [expm1x, hx]

/-- The estimate for `eˣ` used below: `|eˣ - ∑_{k ≤ m} xᵏ/k!| ≤ e^{|x|}|x|^{m+1}/(m+1)!`. -/
theorem exp_error (m : ℕ) (x : ℝ) :
    |Real.exp x - ∑ k ∈ range (m + 1), x ^ k / k.factorial| ≤
      Real.exp |x| * |x| ^ (m + 1) / (m + 1).factorial := by
  have hb := Spivak.Chapter20.remainder_bound (F := Spivak.Chapter20.expD) (n := m) (a := 0)
    (x := x) (M := Real.exp |x|) Spivak.Chapter20.expD_deriv.on
    (fun t ht => by
      simp only [Spivak.Chapter20.expD]
      rw [abs_of_pos (Real.exp_pos t)]
      refine Real.exp_le_exp.mpr ?_
      rcases le_total (0:ℝ) x with hx | hx
      · rw [uIcc_of_le hx] at ht; rw [abs_of_nonneg hx]; exact ht.2
      · rw [uIcc_of_ge hx] at ht; rw [abs_of_nonpos hx]; linarith [ht.1])
  rw [Spivak.Chapter20.remainder, Spivak.Chapter20.taylor_exp] at hb
  simpa using hb

/-- **Problem 13(a)**, the remainder estimate:
`|f(x) - ∑_{k ≤ n} xᵏ/(k+1)!| ≤ e^{|x|}|x|ⁿ⁺¹/(n+2)!`. -/
theorem problem13_a_bound (n : ℕ) (x : ℝ) :
    |expm1x x - ∑ k ∈ range (n + 1), x ^ k / (k + 1).factorial| ≤
      Real.exp |x| * |x| ^ (n + 1) / (n + 2).factorial := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [expm1x_zero]
    have : ∑ k ∈ range (n + 1), (0:ℝ) ^ k / (k + 1).factorial = 1 := by
      rw [Finset.sum_eq_single 0]
      · norm_num
      · intro i _ hi; rw [zero_pow hi]; ring
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    rw [this]
    simp
  · have hxa : (0:ℝ) < |x| := abs_pos.mpr hx
    have he : expm1x x - ∑ k ∈ range (n + 1), x ^ k / (k + 1).factorial =
        (Real.exp x - ∑ k ∈ range (n + 2), x ^ k / k.factorial) / x := by
      rw [expm1x_of_ne hx, Finset.sum_range_succ' (fun k => x ^ k / (k.factorial : ℝ)) (n + 1)]
      rw [sub_div, Finset.sum_div]
      have : ∀ k ∈ range (n + 1), x ^ k / ((k + 1).factorial : ℝ) =
          x ^ (k + 1) / ((k + 1).factorial : ℝ) / x := by
        intro k _; rw [pow_succ]; field_simp
      rw [Finset.sum_congr rfl this]
      push_cast
      field_simp
    rw [he, abs_div]
    rw [div_le_div_iff₀ hxa (by positivity)]
    have hE := exp_error (n + 1) x
    calc |Real.exp x - ∑ k ∈ range (n + 2), x ^ k / k.factorial| * ((n + 2).factorial : ℝ)
        ≤ (Real.exp |x| * |x| ^ (n + 2) / (n + 2).factorial) * ((n + 2).factorial : ℝ) := by
          gcongr
      _ = Real.exp |x| * |x| ^ (n + 1) * |x| := by
          rw [div_mul_cancel₀ _ (by positivity), pow_succ]
          ring

/-- **Problem 13(a)**: the polynomial `∑_{k ≤ n} xᵏ/(k+1)!` equals `f` up to order `n`
at `0`, so (by the Corollary to Theorem 3) it *is* the Taylor polynomial `P_{n,0,f}`. -/
theorem problem13_a (n : ℕ) :
    Spivak.Chapter20.EqualUpTo expm1x
      (Spivak.Chapter20.polyA (fun k => 1 / (k + 1).factorial) n 0) n 0 := by
  refine Spivak.Chapter20.equalUpTo_of_bound (C := Real.exp 1 / (n + 1).factorial) one_pos
    fun x hx => ?_
  rw [sub_zero] at hx ⊢
  have he : Spivak.Chapter20.polyA (fun k => 1 / ((k + 1).factorial : ℝ)) n 0 x =
      ∑ k ∈ range (n + 1), x ^ k / (k + 1).factorial := by
    simp only [Spivak.Chapter20.polyA, sub_zero]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h := problem13_a_bound 0 x
    refine h.trans ?_
    have hx1 : Real.exp |x| ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.le
    rw [div_mul_eq_mul_div]
    gcongr
    · positivity
    · norm_num [Nat.factorial]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := problem13_a_bound m x
    refine le_trans ?_ ?_
    · exact h
    · have hx1 : Real.exp |x| ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.le
      have hfac : ((m + 1).factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have h1 : (0:ℝ) < ((m + 1).factorial : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : |x| ^ (m + 1) ≤ |x| ^ (m + 1 + 1) * 1 := by
        rw [mul_one]
        nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) (m + 1)]
      nlinarith [Real.exp_pos |x|, abs_nonneg x, pow_nonneg (abs_nonneg x) (m + 1),
        pow_nonneg (abs_nonneg x) (m + 2), Real.exp_pos (1:ℝ)]

/-- **Problem 13(a)**, the derivatives: for any derivative sequence `F` of `f` near `0`,
`f⁽ᵏ⁾(0) = 1/(k+1)`.  (Combined with `problem13_a` this is the Corollary to Theorem 3.) -/
theorem problem13_a_deriv {F : ℕ → ℝ → ℝ} {δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ∀ k, k + 1 < m + 1 → ∀ x, |x - 0| < δ → HasDerivAtPoint (F k) x (F (k + 1) x))
    (hd : HasDerivAtPoint (F m) 0 (F (m + 1) 0)) (h0 : F 0 = expm1x) :
    ∀ k ≤ m + 1, F k 0 = 1 / (k + 1) := by
  have h := Spivak.Chapter20.corollary hδ hF hd (fun k => 1 / ((k + 1).factorial : ℝ))
    (by rw [h0]; exact problem13_a (m + 1))
  intro k hk
  have hkk := h k hk
  have hf : ((k.factorial : ℝ)) ≠ 0 := by positivity
  have hf1 : (((k + 1).factorial : ℝ)) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have : (1:ℝ) / ((k + 1).factorial : ℝ) = F k 0 / k.factorial := hkk
  rw [hf1] at this
  field_simp at this ⊢
  linarith

theorem expm1x_continuous : Continuous expm1x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 2), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rw [sub_zero] at hy
    have hy1 : |y| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y| < ε / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    have h := problem13_a_bound 0 y
    have hsum : ∑ k ∈ range 1, y ^ k / ((k + 1).factorial : ℝ) = 1 := by norm_num
    rw [hsum] at h
    rw [expm1x_zero]
    have he3 : Real.exp |y| < 3 := by
      have : Real.exp |y| < Real.exp 1 := Real.exp_lt_exp.mpr hy1
      linarith [Real.exp_one_lt_d9]
    have hf2 : (((0 + 2 : ℕ)).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2, show 0 + 1 = 1 from rfl, pow_one] at h
    nlinarith [abs_nonneg y]
  · have : expm1x =ᶠ[nhds x] fun y => (Real.exp y - 1) / y :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) fun y hy => expm1x_of_ne hy
    exact ContinuousAt.congr
      ((Real.continuous_exp.continuousAt.sub continuousAt_const).div continuousAt_id hx) this.symm

/-- **Problem 13(b)**: `∫₀¹ (eˣ-1)/x dx = 14233/10800 + R` with `|R| < 10⁻⁴`
(`14233/10800 = 1.31787…`; the fifth degree Taylor polynomial suffices). -/
theorem problem13_b : |integral expm1x 0 1 - 14233 / 10800| < 1 / 10000 := by
  set P : ℝ → ℝ := fun x => 1 + x / 2 + x ^ 2 / 6 + x ^ 3 / 24 + x ^ 4 / 120 + x ^ 5 / 720 with hP
  have hPc : Continuous P := by fun_prop
  have hsi : integral expm1x 0 1 = ∫ x in (0:ℝ)..1, expm1x x :=
    Spivak.Chapter20.sint_eq expm1x_continuous 0 1
  have hPi : ∫ x in (0:ℝ)..1, P x = 14233 / 10800 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x + x ^ 2 / 4 + x ^ 3 / 18 + x ^ 4 / 96 + x ^ 5 / 600 + x ^ 6 / 4320)
      (fun x _ => by
        have h := (((((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 4)).add
          ((hasDerivAt_pow 3 x).div_const 18)).add ((hasDerivAt_pow 4 x).div_const 96)).add
          ((hasDerivAt_pow 5 x).div_const 600)).add ((hasDerivAt_pow 6 x).div_const 4320)
        convert h using 1
        simp only [hP]
        push_cast
        ring)
      (hPc.intervalIntegrable _ _)]
    norm_num
  have hb : ∀ x ∈ Icc (0:ℝ) 1, |expm1x x - P x| ≤ 3 * x ^ 6 / 5040 := by
    intro x hx
    have h := problem13_a_bound 5 x
    have hsum : ∑ k ∈ range 6, x ^ k / ((k + 1).factorial : ℝ) = P x := by
      simp [Finset.sum_range_succ, Nat.factorial, hP]
      ring
    have hf : (((5 + 2 : ℕ)).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hsum, hf, abs_of_nonneg hx.1] at h
    refine h.trans ?_
    have he3 : Real.exp x ≤ 3 := by
      have : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
      linarith [Real.exp_one_lt_d9]
    gcongr
    · positivity
  have hd : IntervalIntegrable (fun x : ℝ => expm1x x - P x) MeasureTheory.volume 0 1 :=
    (expm1x_continuous.sub hPc).intervalIntegrable _ _
  have hbound : |∫ x in (0:ℝ)..1, (expm1x x - P x)| ≤ ∫ x in (0:ℝ)..1, 3 * x ^ 6 / 5040 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) hd.abs
      ((((continuous_pow 6).const_mul 3).div_const 5040).intervalIntegrable _ _) fun x hx => hb x hx
  have hrhs : (∫ x in (0:ℝ)..1, 3 * x ^ 6 / 5040) = 1 / 11760 := by
    rw [show (fun x : ℝ => 3 * x ^ 6 / 5040) = fun x : ℝ => x ^ 6 / 1680 by funext x; ring,
      intervalIntegral.integral_div, _root_.integral_pow]
    norm_num
  rw [intervalIntegral.integral_sub (expm1x_continuous.intervalIntegrable _ _)
    (hPc.intervalIntegrable _ _), hPi, hrhs] at hbound
  rw [hsi]
  rw [abs_le] at hbound
  rw [abs_lt]
  constructor <;> linarith [hbound.1, hbound.2]

/-! ## Problem 14 (new): `∫₀^{0.1} exp(x²) dx` -/

/-- **Problem 14**: `∫₀^{1/10} e^{x²} dx = 1/10 + 1/3000 + R` with `|R| < 10⁻⁵`. -/
theorem problem14 :
    |integral (fun x => Real.exp (x ^ 2)) 0 (1 / 10) - (1 / 10 + 1 / 3000)| < 1 / 100000 := by
  have hc : Continuous fun x : ℝ => Real.exp (x ^ 2) := by fun_prop
  have hQc : Continuous fun x : ℝ => 1 + x ^ 2 := by fun_prop
  have hsi : integral (fun x => Real.exp (x ^ 2)) 0 (1 / 10) =
      ∫ x in (0:ℝ)..(1 / 10), Real.exp (x ^ 2) := Spivak.Chapter20.sint_eq hc 0 (1 / 10)
  have hQi : ∫ x in (0:ℝ)..(1 / 10), (1 + x ^ 2) = 1 / 10 + 1 / 3000 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x + x ^ 3 / 3)
      (fun x _ => by
        have h := (hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)
        convert h using 1
        push_cast
        ring)
      (hQc.intervalIntegrable _ _)]
    norm_num
  have hb : ∀ x ∈ Icc (0:ℝ) (1 / 10), |Real.exp (x ^ 2) - (1 + x ^ 2)| ≤ x ^ 4 := by
    intro x hx
    have h := exp_remainder_le 1 (show (0:ℝ) ≤ x ^ 2 by positivity)
    have hr : remainder Spivak.Chapter20.expD 1 0 (x ^ 2) = Real.exp (x ^ 2) - (1 + x ^ 2) := by
      rw [Spivak.Chapter20.remainder, Spivak.Chapter20.taylor_exp]
      simp [Finset.sum_range_succ, Nat.factorial, Spivak.Chapter20.expD]
    rw [hr] at h
    have hx2 : x ^ 2 ≤ 1 / 100 := by nlinarith [hx.1, hx.2]
    have he : Real.exp (x ^ 2) ≤ 2 := by
      have : Real.exp (x ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_one_lt_d9]
    rw [abs_of_nonneg h.1]
    have hf : (((1 + 1 : ℕ)).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf] at h
    nlinarith [h.2, sq_nonneg x, pow_nonneg (sq_nonneg x) 2]
  have hd : IntervalIntegrable (fun x : ℝ => Real.exp (x ^ 2) - (1 + x ^ 2))
      MeasureTheory.volume 0 (1 / 10) := (hc.sub hQc).intervalIntegrable _ _
  have hbound : |∫ x in (0:ℝ)..(1 / 10), (Real.exp (x ^ 2) - (1 + x ^ 2))| ≤
      ∫ x in (0:ℝ)..(1 / 10), x ^ 4 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) hd.abs
      ((continuous_pow 4).intervalIntegrable _ _) fun x hx => hb x hx
  have hrhs : (∫ x in (0:ℝ)..(1 / 10), x ^ 4) = 1 / 500000 := by
    rw [_root_.integral_pow]; norm_num
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hQc.intervalIntegrable _ _),
    hQi, hrhs] at hbound
  rw [hsi]
  rw [abs_le] at hbound
  rw [abs_lt]
  constructor <;> linarith [hbound.1, hbound.2]

end Chapter20
end Fourth
end Spivak
