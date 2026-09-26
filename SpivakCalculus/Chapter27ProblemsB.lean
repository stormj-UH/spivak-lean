/-
# Spivak, *Calculus*, Chapter 27: problems 10–16

* 10: a differentiable complex function `f = u + iv` on the real axis (`problem10_a/b/c/d`);
  `e^{bx} cos cx` and `e^{bx} sin cx` solve a linear differential equation with a complex root
  `b + ci`.
* 11: `exp` is not one-one; solving `eᶻ = w`; there is no continuous complex logarithm
  (`problem11_c`); complex powers as *sets* (`cpowSet`, `cpowSet2`) and parts (d)–(i).
* 12: the two logarithms of `x ± i` and the check that `(1/2i)[log(x−i) − log(x+i)]` is an
  antiderivative of `1/(1+x²)`.
* 13: Cauchy sequences of complex numbers (`CIsCauchy`), their convergence, and direct proofs
  that absolute convergence implies convergence and that rearrangements preserve sums.
* 14: `∑_{k=1}^n e^{ikx}` in closed form, and the formulas of Problem 15-33 for `∑ cos kx`,
  `∑ sin kx`.
* 15: the Fibonacci numbers: `rₙ₊₁ = 1 + 1/rₙ`, `lim rₙ = (1+√5)/2`, and the radius of
  convergence `2/(1+√5)` of `∑ aₙzⁿ`.
* 16: the Bernoulli numbers `bₙ` (Mathlib's `bernoulli`).  `z/(eᶻ − 1) = ∑ bₙzⁿ/n!` with radius
  of convergence exactly `2π` (`isRadius_bC`), parts (a), (b) with `b₂, b₄, b₆, b₈`, the series
  for `z cot z` (`problem16_c`), `tan z = cot z − 2cot 2z` (`problem16_d`) and the series for
  `tan` (`problem16_e`).
-/

import SpivakCalculus.Chapter27Problems

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace Spivak
namespace Chapter27

open Filter Topology Set Chapter22 Chapter23
open Chapter26 (CSeqLim Lim ContAt CHasDeriv CDifferentiableAt cHasDeriv_iff contAt_iff_continuousAt)

noncomputable section

/-! ## Problem 10: real and imaginary parts of a differentiable complex function -/

/-- A *sequence of complex derivatives*: `(F k)' = F (k+1)` everywhere (the complex analogue of
Chapter 20's `DerivSeq`). -/
def CDerivSeq (F : ℕ → ℂ → ℂ) : Prop := ∀ k z, CHasDeriv (F k) z (F (k + 1) z)

/-- **Problem 10 (a).** If `f = u + iv` is differentiable at a real `x` with `f'(x) = d`, then the
restrictions `ū`, `v̄` of `u`, `v` to `ℝ` are differentiable at `x` with
`f'(x) = ū'(x) + i v̄'(x)`. -/
theorem problem10_a {f : ℂ → ℂ} {x : ℝ} {d : ℂ} (hf : CHasDeriv f (x : ℂ) d) :
    Chapter09.HasDerivAtPoint (fun t : ℝ => (f t).re) x d.re ∧
    Chapter09.HasDerivAtPoint (fun t : ℝ => (f t).im) x d.im := by
  have hf' : CHasDeriv f ((x : ℂ) + (0 : ℝ) * Complex.I) ((d.re : ℂ) + (d.im : ℝ) * Complex.I) := by
    simpa [Complex.re_add_im] using hf
  have h := Chapter26.problem9_a hf'
  simpa using h

/-- **Problem 10 (b).** If `F` is a sequence of complex derivatives (`F 0 = f`, `(F k)' = F (k+1)`),
then `k ↦ ū⁽ᵏ⁾` and `k ↦ v̄⁽ᵏ⁾` are sequences of real derivatives, with
`f⁽ᵏ⁾(x) = ū⁽ᵏ⁾(x) + i v̄⁽ᵏ⁾(x)` for real `x`. -/
theorem problem10_b {F : ℕ → ℂ → ℂ} (hF : CDerivSeq F) :
    Chapter20.DerivSeq (fun k (t : ℝ) => (F k t).re) ∧
    Chapter20.DerivSeq (fun k (t : ℝ) => (F k t).im) :=
  ⟨fun k x => (problem10_a (hF k x)).1, fun k x => (problem10_a (hF k x)).2⟩

/-- **Problem 10 (c).** If `f` satisfies `f⁽ⁿ⁾ + aₙ₋₁f⁽ⁿ⁻¹⁾ + ⋯ + a₀f = 0` with real `aᵢ`, then
`ū` and `v̄` satisfy the same equation (as real functions). -/
theorem problem10_c {F : ℕ → ℂ → ℂ} (hF : CDerivSeq F) {n : ℕ} {a : ℕ → ℝ}
    (heq : ∀ z, F n z + ∑ i ∈ Finset.range n, (a i : ℂ) * F i z = 0) :
    (Chapter20.DerivSeq (fun k (t : ℝ) => (F k t).re) ∧
      ∀ x : ℝ, (F n x).re + ∑ i ∈ Finset.range n, a i * (F i x).re = 0) ∧
    (Chapter20.DerivSeq (fun k (t : ℝ) => (F k t).im) ∧
      ∀ x : ℝ, (F n x).im + ∑ i ∈ Finset.range n, a i * (F i x).im = 0) := by
  refine ⟨⟨(problem10_b hF).1, fun x => ?_⟩, ⟨(problem10_b hF).2, fun x => ?_⟩⟩
  · have h := congrArg Complex.re (heq x)
    simpa [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul] using h
  · have h := congrArg Complex.im (heq x)
    simpa [Complex.add_im, Complex.im_sum, Complex.im_ofReal_mul] using h

/-- The derivative sequence `z ↦ aᵏe^{az}` of `e^{az}`. -/
def cexpSeq (a : ℂ) (k : ℕ) (z : ℂ) : ℂ := a ^ k * cexpS (a * z)

theorem cDerivSeq_cexpSeq (a : ℂ) : CDerivSeq (cexpSeq a) := by
  intro k z
  rw [cHasDeriv_iff]
  have h : HasDerivAt (fun z : ℂ => Complex.exp (a * z)) (Complex.exp (a * z) * a) z := by
    simpa using ((hasDerivAt_id z).const_mul a).cexp
  have h2 := h.const_mul (a ^ k)
  have e : cexpSeq a (k + 1) z = a ^ k * (Complex.exp (a * z) * a) := by
    simp only [cexpSeq, cexpS_eq, pow_succ]; ring
  rw [e]
  exact h2.congr_deriv rfl |>.congr_of_eventuallyEq (by
    filter_upwards with y using by simp [cexpSeq, cexpS_eq])

/-- **Problem 10 (d).** If `a = b + ci` is a root of `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀ = 0` (real `aᵢ`),
then `f(x) = e^{bx} cos cx` and `f(x) = e^{bx} sin cx` are solutions of
`f⁽ⁿ⁾ + aₙ₋₁f⁽ⁿ⁻¹⁾ + ⋯ + a₀f = 0` — they are the real and imaginary parts of `e^{ax}`. -/
theorem problem10_d {n : ℕ} {α : ℕ → ℝ} {b c : ℝ}
    (hroot : (⟨b, c⟩ : ℂ) ^ n + ∑ i ∈ Finset.range n, (α i : ℂ) * (⟨b, c⟩ : ℂ) ^ i = 0) :
    ∃ Fre Fim : ℕ → ℝ → ℝ,
      (Fre 0 = fun x => Real.exp (b * x) * Real.cos (c * x)) ∧
      (Fim 0 = fun x => Real.exp (b * x) * Real.sin (c * x)) ∧
      (Chapter20.DerivSeq Fre ∧ ∀ x, Fre n x + ∑ i ∈ Finset.range n, α i * Fre i x = 0) ∧
      (Chapter20.DerivSeq Fim ∧ ∀ x, Fim n x + ∑ i ∈ Finset.range n, α i * Fim i x = 0) := by
  set a : ℂ := ⟨b, c⟩
  have heq : ∀ z, cexpSeq a n z + ∑ i ∈ Finset.range n, (α i : ℂ) * cexpSeq a i z = 0 := by
    intro z
    simp only [cexpSeq]
    calc a ^ n * cexpS (a * z) + ∑ i ∈ Finset.range n, (α i : ℂ) * (a ^ i * cexpS (a * z))
        = (a ^ n + ∑ i ∈ Finset.range n, (α i : ℂ) * a ^ i) * cexpS (a * z) := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hroot, zero_mul]
  obtain ⟨⟨hre, hre'⟩, ⟨him, him'⟩⟩ := problem10_c (cDerivSeq_cexpSeq a) heq
  have hval : ∀ x : ℝ, cexpSeq a 0 (x : ℂ) =
      ((Real.exp (b * x) * Real.cos (c * x) : ℝ) : ℂ) +
      ((Real.exp (b * x) * Real.sin (c * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    have hz : a * (x : ℂ) = ((b * x : ℝ) : ℂ) + ((c * x : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [a] <;> ring
    simp only [cexpSeq, pow_zero, one_mul, cexpS_eq, hz, Complex.exp_add_mul_I]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  refine ⟨fun k (t : ℝ) => (cexpSeq a k t).re, fun k (t : ℝ) => (cexpSeq a k t).im, ?_, ?_,
    ⟨hre, hre'⟩, ⟨him, him'⟩⟩
  · funext x
    show (cexpSeq a 0 (x : ℂ)).re = _
    rw [hval x, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · funext x
    show (cexpSeq a 0 (x : ℂ)).im = _
    rw [hval x, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

/-! ## Problem 11: the complex logarithm and complex powers -/

/-- **Problem 11 (a).** `exp` is not one-one on `ℂ` (`e⁰ = e^{2πi} = 1`). -/
theorem problem11_a : ¬ Function.Injective cexpS := by
  intro h
  have h1 : cexpS 0 = cexpS (2 * Real.pi * Complex.I) := by
    simp only [cexpS_eq]
    rw [Complex.exp_zero, Complex.exp_two_pi_mul_I]
  have := h h1
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [eq_comm] at this
  have : (2 * Real.pi : ℝ) = 0 := by
    have := congrArg Complex.im this
    simpa using this
  linarith

/-- **Problem 11 (b).** For `w ≠ 0`: `e^z = w` if and only if `z = x + iy` with `x = log |w|`
and `y` an argument of `w`. -/
theorem cexp_ofReal_add_mul_I (x y : ℝ) :
    cexpS ((x : ℂ) + (y : ℂ) * Complex.I) = (Real.exp x : ℂ) * Chapter26.ccis y := by
  rw [cexpS_eq, Complex.exp_add_mul_I, Chapter26.ccis_eq, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem problem11_b {w : ℂ} (hw : w ≠ 0) (x y : ℝ) :
    cexpS ((x : ℂ) + (y : ℂ) * Complex.I) = w ↔ x = Real.log ‖w‖ ∧ Chapter26.IsArgC w y := by
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [cexp_ofReal_add_mul_I]
  constructor
  · intro h
    have hnorm : Real.exp x = ‖w‖ := by
      have := congrArg (fun u : ℂ => ‖u‖) h
      simpa [Chapter26.norm_ccis, Real.exp_pos x |>.le, abs_of_pos (Real.exp_pos x)] using this
    rw [hnorm] at h
    exact ⟨by rw [← hnorm, Real.log_exp], hw, h.symm⟩
  · rintro ⟨hx, -, harg⟩
    rw [hx, Real.exp_log hnw, ← harg]

/-- **Problem 11 (c).** There is no continuous function `log` on `ℂ ∖ {0}` with
`exp(log z) = z` — indeed none even on the unit circle: `z ↦ exp(log z/2)` would be a
continuous square root there (Chapter 26). -/
theorem problem11_c :
    ¬ ∃ L : ℂ → ℂ, Chapter26.ContOn L Chapter26.unitCircle ∧
      ∀ z ∈ Chapter26.unitCircle, cexpS (L z) = z := by
  rintro ⟨L, hL, hLz⟩
  refine Chapter26.no_continuous_root (n := 2) le_rfl ⟨fun z => Complex.exp (L z / 2), ?_, ?_⟩
  · rw [Chapter26.contOn_iff_continuousOn] at hL ⊢
    exact Complex.continuous_exp.comp_continuousOn (hL.div_const 2)
  · intro z hz
    rw [← Complex.exp_nat_mul]
    have := hLz z hz
    rw [cexpS_eq] at this
    rw [show (2 : ℕ) * (L z / 2) = L z by push_cast; ring]
    exact this

/-- **Definition** (Spivak).  `a ^ b` is the *set* of all numbers `e^{bz}` where `z` is a
logarithm for `a` (i.e. `e^z = a`). -/
def cpowSet (a b : ℂ) : Set ℂ := {w | ∃ z, Complex.exp z = a ∧ w = Complex.exp (b * z)}

/-- The set of logarithms of `a ≠ 0` is `log a + 2πiℤ`. -/
theorem logs_eq {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    Complex.exp z = a ↔ ∃ k : ℤ, z = Complex.log a + k * (2 * Real.pi * Complex.I) := by
  rw [← Complex.exp_log ha, Complex.exp_eq_exp_iff_exists_int, Complex.exp_log ha]

/-- **Problem 11 (d).** For integer `m` (and `a ≠ 0`), `a ^ m` consists of the single number
`aᵐ` given by the elementary definition. -/
theorem problem11_d {a : ℂ} (ha : a ≠ 0) (m : ℤ) : cpowSet a m = {a ^ m} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff, ← hz, Complex.exp_int_mul]
  · rintro rfl
    refine ⟨Complex.log a, Complex.exp_log ha, ?_⟩
    rw [Complex.exp_int_mul, Complex.exp_log ha]

/-- **Problem 11 (e).** For integers `m`, `n` (`n ≠ 0`, `a ≠ 0`) the set `a^{m/n}` is the set of
all `bᵐ` where `b` is an `n`-th root of `a`. -/
theorem problem11_e {a : ℂ} (ha : a ≠ 0) (m : ℤ) {n : ℕ} (hn : n ≠ 0) :
    cpowSet a (m / n) = {w | ∃ b : ℂ, b ^ n = a ∧ w = b ^ m} := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.exp (z / n), ?_, ?_⟩
    · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn', hz]
    · rw [← Complex.exp_int_mul]
      congr 1
      field_simp
  · rintro ⟨b, hb, rfl⟩
    have hb0 : b ≠ 0 := by
      intro h; rw [h, zero_pow hn] at hb; exact ha hb.symm
    refine ⟨n * Complex.log b, ?_, ?_⟩
    · rw [Complex.exp_nat_mul, Complex.exp_log hb0, hb]
    · rw [show ((m : ℂ) / (n : ℂ)) * ((n : ℂ) * Complex.log b) = (m : ℂ) * Complex.log b by
        field_simp, Complex.exp_int_mul, Complex.exp_log hb0]

/-- **Problem 11 (f).** If `a > 0` and `b` is real and irrational, then `a^b` has infinitely
many members. -/
theorem problem11_f {a b : ℝ} (ha : 0 < a) (hb : Irrational b) :
    (cpowSet (a : ℂ) (b : ℂ)).Infinite := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set L := Complex.log (a : ℂ)
  have hinj : Function.Injective (fun k : ℤ => Complex.exp ((b : ℂ) * (L + k * (2 * Real.pi * Complex.I)))) := by
    intro k l hkl
    simp only at hkl
    rw [Complex.exp_eq_exp_iff_exists_int] at hkl
    obtain ⟨j, hj⟩ := hkl
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hb' : (b : ℂ) * ((k : ℂ) - l) = j := by
      have := hj
      field_simp at this ⊢
      have h2 : ((b : ℂ) * ((k : ℂ) - (l : ℂ)) - j) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
        linear_combination this
      rcases mul_eq_zero.mp h2 with h | h
      · linear_combination h
      · exact absurd h hpi
    have hbr : b * ((k : ℝ) - l) = (j : ℝ) := by exact_mod_cast congrArg Complex.re hb'
    by_contra hne
    have hkl : ((k : ℝ) - l) ≠ 0 := by
      intro h
      exact hne (by exact_mod_cast sub_eq_zero.mp h)
    apply hb
    refine ⟨(j : ℚ) / ((k : ℚ) - l), ?_⟩
    have hq : ((k : ℚ) - l) ≠ 0 := by
      intro h
      apply hkl
      have : ((k : ℚ) - l : ℚ) = 0 := h
      push_cast at this ⊢
      exact_mod_cast this
    push_cast
    field_simp
    linarith [hbr]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ =>
    Complex.exp ((b : ℂ) * (L + k * (2 * Real.pi * Complex.I)))) hinj (fun k => ?_)
  exact ⟨L + k * (2 * Real.pi * Complex.I), ((logs_eq ha' _).mpr ⟨k, rfl⟩), rfl⟩

/-- **Problem 11 (g).** The logarithms of `i` are the numbers `iπ/2 + 2πik`, and the values of
`i^i` are the numbers `e^{-π/2 - 2πk}`, `k ∈ ℤ`. -/
theorem problem11_g :
    (∀ z : ℂ, Complex.exp z = Complex.I ↔
      ∃ k : ℤ, z = (Real.pi / 2 : ℝ) * Complex.I + k * (2 * Real.pi * Complex.I)) ∧
    cpowSet Complex.I Complex.I =
      {w : ℂ | ∃ k : ℤ, w = ((Real.exp (-(Real.pi / 2) - 2 * Real.pi * k) : ℝ) : ℂ)} := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hlog : Complex.log Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log_I]; push_cast; ring
  have hlogs : ∀ z : ℂ, Complex.exp z = Complex.I ↔
      ∃ k : ℤ, z = (Real.pi / 2 : ℝ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
    intro z; rw [logs_eq hI, hlog]
  refine ⟨hlogs, ?_⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := (hlogs z).mp hz
    refine ⟨k, ?_⟩
    have e : Complex.I * ((Real.pi / 2 : ℝ) * Complex.I + k * (2 * Real.pi * Complex.I)) =
        ((-(Real.pi / 2) - 2 * Real.pi * k : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [e, ← Complex.ofReal_exp]
  · rintro ⟨k, rfl⟩
    refine ⟨(Real.pi / 2 : ℝ) * Complex.I + k * (2 * Real.pi * Complex.I),
      (hlogs _).mpr ⟨k, rfl⟩, ?_⟩
    have e : Complex.I * ((Real.pi / 2 : ℝ) * Complex.I + k * (2 * Real.pi * Complex.I)) =
        ((-(Real.pi / 2) - 2 * Real.pi * k : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [e, ← Complex.ofReal_exp]

/-- `(a^b)^c`: the set of all `z^c` for `z` in the set `a^b`. -/
def cpowSet2 (a b c : ℂ) : Set ℂ := ⋃ z ∈ cpowSet a b, cpowSet z c

/-- **Problem 11 (h).** `(1^i)^i` has infinitely many values, while `1^{i·i}` has only one. -/
theorem problem11_h :
    (cpowSet2 1 Complex.I Complex.I).Infinite ∧ cpowSet 1 (Complex.I * Complex.I) = {1} := by
  constructor
  · have hone : (1 : ℂ) ∈ cpowSet 1 Complex.I := ⟨0, by simp, by simp⟩
    have hmem : ∀ k : ℤ, ((Real.exp (2 * Real.pi * k) : ℝ) : ℂ) ∈ cpowSet2 1 Complex.I Complex.I := by
      intro k
      refine Set.mem_biUnion hone ⟨-((k : ℂ) * (2 * Real.pi * Complex.I)), ?_, ?_⟩
      · rw [Complex.exp_neg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I]; simp
      · have e : Complex.I * -((k : ℂ) * (2 * Real.pi * Complex.I)) =
            ((2 * Real.pi * k : ℝ) : ℂ) := by
          apply Complex.ext <;> simp <;> ring
        rw [e, ← Complex.ofReal_exp]
    have hinj : Function.Injective (fun k : ℤ => ((Real.exp (2 * Real.pi * k) : ℝ) : ℂ)) := by
      intro k l hkl
      simp only at hkl
      have h1 : Real.exp (2 * Real.pi * k) = Real.exp (2 * Real.pi * l) := by exact_mod_cast hkl
      have h2 := Real.exp_injective h1
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have h3 : (k : ℝ) = l := by
        have := mul_left_cancel₀ (ne_of_gt hpi) h2
        exact this
      exact_mod_cast h3
    exact Set.infinite_of_injective_forall_mem hinj hmem
  · have he : Complex.I * Complex.I = ((-1 : ℤ) : ℂ) := by
      push_cast; exact Complex.I_mul_I
    rw [he, problem11_d one_ne_zero (-1)]
    norm_num

/-- **Problem 11 (i).** Every value of `a^{bc}` is a value of `(a^b)^c`; but
`a^{bc} = (a^b)^c ∩ (a^c)^b` is **false** in general (`a = 1`, `b = i`, `c = −i`).

**Correction to Spivak:** the answer to his question is negative, as the counterexample shows. -/
theorem problem11_i (a b c : ℂ) :
    cpowSet a (b * c) ⊆ cpowSet2 a b c ∧
    ¬ ∀ a b c : ℂ, a ≠ 0 → cpowSet a (b * c) = cpowSet2 a b c ∩ cpowSet2 a c b := by
  constructor
  · rintro w ⟨z, hz, rfl⟩
    refine Set.mem_biUnion (show Complex.exp (b * z) ∈ cpowSet a b from ⟨z, hz, rfl⟩)
      ⟨b * z, rfl, ?_⟩
    rw [mul_comm b c, mul_assoc]
  · intro h
    have hc := h 1 Complex.I (-Complex.I) one_ne_zero
    have hone : (1 : ℂ) ∈ cpowSet 1 Complex.I := ⟨0, by simp, by simp⟩
    have hone' : (1 : ℂ) ∈ cpowSet 1 (-Complex.I) := ⟨0, by simp, by simp⟩
    have hmem : ((Real.exp (2 * Real.pi) : ℝ) : ℂ) ∈ cpowSet2 1 Complex.I (-Complex.I) ∩
        cpowSet2 1 (-Complex.I) Complex.I := by
      constructor
      · refine Set.mem_biUnion hone ⟨2 * Real.pi * Complex.I, Complex.exp_two_pi_mul_I, ?_⟩
        have e : -Complex.I * (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) := by
          apply Complex.ext <;> simp <;> ring
        rw [e, ← Complex.ofReal_exp]
      · refine Set.mem_biUnion hone' ⟨-(2 * Real.pi * Complex.I), ?_, ?_⟩
        · rw [Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
        · have e : Complex.I * -(2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) := by
            apply Complex.ext <;> simp <;> ring
          rw [e, ← Complex.ofReal_exp]
    rw [← hc] at hmem
    have he : Complex.I * -Complex.I = ((1 : ℤ) : ℂ) := by
      push_cast
      rw [show Complex.I * -Complex.I = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]
      norm_num
    rw [he, problem11_d one_ne_zero 1, Set.mem_singleton_iff] at hmem
    rw [one_zpow] at hmem
    have h1 : Real.exp (2 * Real.pi) = 1 := by exact_mod_cast hmem
    have := (Real.exp_eq_one_iff _).mp h1
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    linarith

/-! ## Problem 12 -/

/-- **Problem 12 (a).** For real `x`, `log(1 + x²)/2 + i(π/2 − arctan x)` is a logarithm of
`x + i`, and `log(1 + x²)/2 − i(π/2 − arctan x)` is a logarithm of `x − i`.

**Correction to Spivak:** the 3rd edition prints `log(1 + x²)` for the real part, which is
wrong; it must be `log√(1 + x²) = ½log(1 + x²)`, as here.  (The 4th edition corrects the
statement to `log(√(1 + x²))`; see `Chapter27Audit.problem12_a_as_printed_false` and
`Fourth.Chapter27.problem12_a`.)  Spivak's parenthetical "`π/2 − arctan x = arctan 1/x`
for `x ≠ 0`" is likewise wrong for `x < 0`; the 4th edition says `x > 0`. -/
theorem problem12_a (x : ℝ) :
    cexpS ((Real.log (1 + x ^ 2) / 2 : ℝ) + ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I) =
      (x : ℂ) + Complex.I ∧
    cexpS ((Real.log (1 + x ^ 2) / 2 : ℝ) - ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I) =
      (x : ℂ) - Complex.I := by
  have hs : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hsq : Real.sqrt (1 + x ^ 2) > 0 := Real.sqrt_pos.mpr hs
  have hne : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hexp : Real.exp (Real.log (1 + x ^ 2) / 2) = Real.sqrt (1 + x ^ 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs]
    ring_nf
  have hcos : Real.cos (Real.pi / 2 - Real.arctan x) = x / Real.sqrt (1 + x ^ 2) := by
    rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hsin : Real.sin (Real.pi / 2 - Real.arctan x) = 1 / Real.sqrt (1 + x ^ 2) := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan]
  constructor
  · rw [cexp_ofReal_add_mul_I, Chapter26.ccis_eq, hexp, hcos, hsin]
    push_cast
    field_simp
  · rw [show ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) -
        ((Real.pi / 2 - Real.arctan x : ℝ) : ℂ) * Complex.I =
        ((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) +
          ((-(Real.pi / 2 - Real.arctan x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      cexp_ofReal_add_mul_I, Chapter26.ccis_eq, hexp, Real.cos_neg, Real.sin_neg, hcos, hsin]
    push_cast
    field_simp
    ring

/-- **Problem 12 (b).** With the logarithms of (a), the formal answer
`(1/2i)[log(x − i) − log(x + i)]` equals `arctan x − π/2`: it differs from the usual
antiderivative `arctan x` of `1/(1 + x²)` by a constant, and is itself an antiderivative. -/
theorem problem12_b :
    (∀ x : ℝ,
      (1 / (2 * Complex.I)) * (((Real.log (1 + x ^ 2) / 2 : ℝ) -
          ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I) -
        ((Real.log (1 + x ^ 2) / 2 : ℝ) + ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I)) =
        ((Real.arctan x - Real.pi / 2 : ℝ) : ℂ)) ∧
    ∀ x : ℝ, Chapter09.HasDerivAtPoint (fun t : ℝ => Real.arctan t - Real.pi / 2) x
      (1 / (1 + x ^ 2)) := by
  constructor
  · intro x
    have hI : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    have e : (((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) -
          ((Real.pi / 2 - Real.arctan x : ℝ) : ℂ) * Complex.I) -
        (((Real.log (1 + x ^ 2) / 2 : ℝ) : ℂ) +
          ((Real.pi / 2 - Real.arctan x : ℝ) : ℂ) * Complex.I) =
        -(2 * ((Real.pi / 2 - Real.arctan x : ℝ) : ℂ) * Complex.I) := by ring
    rw [e, div_mul_eq_mul_div, one_mul, div_eq_iff hI]
    push_cast
    ring
  · intro x
    exact Bridge.of_hasDerivAt (by simpa using (Real.hasDerivAt_arctan x).sub_const (Real.pi / 2))

/-! ## Problem 13: the Cauchy criterion for complex sequences -/

/-- **Definition.** `{aₙ}` is a *Cauchy sequence* of complex numbers. -/
def CIsCauchy (a : ℕ → ℂ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ m n, N < m → N < n → ‖a n - a m‖ < ε

/-- **Problem 13 (a).** `{aₙ}` is a Cauchy sequence if and only if `{bₙ}` and `{cₙ}` are
(`aₙ = bₙ + icₙ`). -/
theorem problem13_a (a : ℕ → ℂ) :
    CIsCauchy a ↔ IsCauchy (fun n => (a n).re) ∧ IsCauchy (fun n => (a n).im) := by
  constructor
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩ <;> obtain ⟨N, hN⟩ := h ε hε <;>
      refine ⟨N, fun m n hm hn => lt_of_le_of_lt ?_ (hN m n hm hn)⟩
    · rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    · rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  · rintro ⟨h1, h2⟩ ε hε
    obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun m n hm hn => ?_⟩
    have e1 := hN₁ m n (lt_of_le_of_lt (le_max_left _ _) hm) (lt_of_le_of_lt (le_max_left _ _) hn)
    have e2 := hN₂ m n (lt_of_le_of_lt (le_max_right _ _) hm) (lt_of_le_of_lt (le_max_right _ _) hn)
    calc ‖a n - a m‖ ≤ |(a n - a m).re| + |(a n - a m).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < ε := by rw [Complex.sub_re, Complex.sub_im]; linarith

/-- **Problem 13 (b).** Every Cauchy sequence of complex numbers converges. -/
theorem problem13_b {a : ℕ → ℂ} (h : CIsCauchy a) : ∃ l, CSeqLim a l := by
  obtain ⟨h1, h2⟩ := (problem13_a a).mp h
  obtain ⟨β, hβ⟩ := (Chapter22.theorem3 _).mpr h1
  obtain ⟨γ, hγ⟩ := (Chapter22.theorem3 _).mpr h2
  exact ⟨β + γ * Complex.I, Chapter26.cSeqLim_of_re_im (by simpa using hβ) (by simpa using hγ)⟩

/-- **Problem 13 (c), first half (direct proof).** An absolutely convergent complex series
converges: its partial sums form a Cauchy sequence, because `|∑_{m<k≤n} aₖ| ≤ ∑_{m<k≤n} |aₖ|`. -/
theorem problem13_c_abs {a : ℕ → ℂ} (h : CAbsSummable a) : CSummable a := by
  have hcauchy : CIsCauchy (cpsum a) := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Chapter23.cauchy_criterion (fun n => ‖a n‖)).mp h ε hε
    have key : ∀ m n : ℕ, N < n → n < m → ‖cpsum a m - cpsum a n‖ < ε := by
      intro m n hn hnm
      have e : cpsum a m - cpsum a n = ∑ i ∈ Finset.Ioc n m, a i := by
        simp only [cpsum]
        rw [← Finset.sum_sdiff (show Finset.Icc 1 n ⊆ Finset.Icc 1 m from
          Finset.Icc_subset_Icc le_rfl hnm.le)]
        have hset : Finset.Icc 1 m \ Finset.Icc 1 n = Finset.Ioc n m := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [hset]; ring
      have habs := hN m n hn hnm
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)] at habs
      rw [e]
      exact lt_of_le_of_lt (norm_sum_le _ _) habs
    refine ⟨N, fun m n hm hn => ?_⟩
    rcases lt_trichotomy n m with hnm | rfl | hnm
    · rw [← norm_neg, neg_sub]; exact key m n hn hnm
    · simpa using hε
    · exact key n m hm hnm
  exact problem13_b hcauchy

/-- **Problem 13 (c), second half (direct proof).** Any rearrangement of an absolutely convergent
complex series has the same sum (proved directly for complex series, not through real parts). -/
theorem problem13_c_rearr {a b : ℕ → ℂ} (ha : CAbsSummable a) (hr : CIsRearrangement a b) :
    CAbsSummable b ∧ CSumsTo b (csum a) := by
  obtain ⟨f, hf0, hfb, hfab⟩ := hr
  set e : ℕ ≃ ℕ := Equiv.ofBijective f hfb
  have hsa : Summable (fun i => ‖a (i + 1)‖) := cAbsSummable_iff.mp ha
  have hshift : ∀ i : ℕ, ∃ j : ℕ, f (i + 1) = j + 1 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, f (i + 1) = j := ⟨_, rfl⟩
    rcases Nat.eq_zero_or_pos (f (i + 1)) with h | h
    · exact absurd (hfb.1 (h.trans hf0.symm)) (by omega)
    · exact ⟨f (i + 1) - 1, by omega⟩
  -- the shifted index map `g i = f (i+1) − 1` is a bijection of `ℕ`
  set g : ℕ → ℕ := fun i => f (i + 1) - 1
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      obtain ⟨p, hp⟩ := hshift i
      obtain ⟨q, hq⟩ := hshift j
      simp only [g, hp, hq, Nat.add_sub_cancel] at hij
      have := hfb.1 (show f (i + 1) = f (j + 1) by rw [hp, hq, hij])
      omega
    · intro j
      obtain ⟨i, hi⟩ := hfb.2 (j + 1)
      have hi0 : i ≠ 0 := by rintro rfl; rw [hf0] at hi; omega
      obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      exact ⟨p, by simp only [g, hi, Nat.add_sub_cancel]⟩
  set eg : ℕ ≃ ℕ := Equiv.ofBijective g hg
  have hb_eq : ∀ i : ℕ, b (i + 1) = a (g i + 1) := by
    intro i
    obtain ⟨p, hp⟩ := hshift i
    rw [hfab (i + 1) (by omega)]
    simp only [g, hp, Nat.add_sub_cancel]
  have hsb : Summable (fun i => ‖b (i + 1)‖) := by
    have := (Equiv.summable_iff eg).mpr hsa
    exact this.congr fun i => by rw [hb_eq]; rfl
  refine ⟨cAbsSummable_iff.mpr hsb, ?_⟩
  have hsum : HasSum (fun i => a (i + 1)) (csum a) := by
    have h1 := cSumsTo_csum (problem13_c_abs ha)
    have h2 : HasSum (fun i => a (i + 1)) (∑' i, a (i + 1)) := cAbsSummable_hasSum ha
    rw [csum_eq (cSumsTo_of_hasSum h2)]
    exact h2
  have := (Equiv.hasSum_iff eg).mpr hsum
  refine cSumsTo_of_hasSum (this.congr_fun fun i => ?_)
  rw [hb_eq]; rfl

/-! ## Problem 14 -/

/-- The key identity `e^{it} − 1 = 2i sin(t/2) e^{it/2}`. -/
theorem pC14_key (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) - 1 =
    2 * Complex.I * (Real.sin (t / 2) : ℂ) * Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) =
      (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpy : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq]
    norm_num
  rw [h1, h2]
  have hI := Complex.I_mul_I
  linear_combination hpy - (Real.sin (t / 2) : ℂ) ^ 2 * hI

/-- The algebra behind Problem 14 (a): `u²(1 − w²)/(1 − u²) = (Sn/S)·uw` when
`u² − 1 = 2iSu` and `w² − 1 = 2iSn·w`. -/
theorem pC14_alg {u w S Sn : ℂ} (hS : S ≠ 0) (hden : (1 : ℂ) - u ^ 2 ≠ 0)
    (hP : u ^ 2 - 1 = 2 * Complex.I * S * u) (hQ : w ^ 2 - 1 = 2 * Complex.I * Sn * w) :
    u ^ 2 * (1 - w ^ 2) / (1 - u ^ 2) = Sn / S * (u * w) := by
  rw [div_eq_iff hden, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_comm, div_eq_iff hS, eq_comm]
  linear_combination (-(S * u ^ 2)) * hQ + (Sn * u * w) * hP

/-- **Problem 14 (a).** For `x` with `sin(x/2) ≠ 0`,
`∑_{k=1}^n e^{ikx} = e^{ix}(1 − e^{inx})/(1 − e^{ix}) = (sin(nx/2)/sin(x/2))·e^{i(n+1)x/2}`. -/
theorem problem14_a (n : ℕ) {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    ∑ k ∈ Finset.range n, cexpS (((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) =
      cexpS ((x : ℂ) * Complex.I) * (1 - cexpS ((n : ℂ) * (x : ℂ) * Complex.I)) /
        (1 - cexpS ((x : ℂ) * Complex.I)) ∧
    ∑ k ∈ Finset.range n, cexpS (((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) =
      ((Real.sin (n * x / 2) / Real.sin (x / 2) : ℝ) : ℂ) *
        cexpS ((((n + 1) * x / 2 : ℝ)) * Complex.I) := by
  simp only [cexpS_eq]
  have hu : Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hw : Complex.exp (((n * x / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hEu : Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hEn : Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (((n * x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hP : Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 - 1 =
      2 * Complex.I * (Real.sin (x / 2) : ℂ) * Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) := by
    have := pC14_key x
    rw [hEu] at this
    exact this
  have hQ : Complex.exp (((n * x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 - 1 =
      2 * Complex.I * (Real.sin (n * x / 2) : ℂ) *
        Complex.exp (((n * x / 2 : ℝ) : ℂ) * Complex.I) := by
    have := pC14_key (n * x)
    have hcast : (((n : ℝ) * x : ℝ) : ℂ) * Complex.I = (n : ℂ) * (x : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, hEn] at this
    exact this
  have hS : ((Real.sin (x / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  have hden : (1 : ℂ) - Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 ≠ 0 := by
    intro h
    apply hS
    have : Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) ^ 2 - 1 = 0 := by linear_combination -h
    rw [hP] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (by simp [Complex.I_ne_zero])
      · exact h2
    · exact absurd h1 (Complex.exp_ne_zero _)
  have hpow : ∀ k : ℕ, Complex.exp (((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) ^ (k + 1) := by
    intro k
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE1 : (1 : ℂ) - Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := by rw [hEu]; exact hden
  have hEne : Complex.exp ((x : ℂ) * Complex.I) ≠ 1 := fun h => hE1 (by rw [h]; ring)
  have hgeom : ∑ k ∈ Finset.range n, Complex.exp ((x : ℂ) * Complex.I) ^ (k + 1) =
      Complex.exp ((x : ℂ) * Complex.I) * (1 - Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)) /
        (1 - Complex.exp ((x : ℂ) * Complex.I)) := by
    have h := geom_sum_eq hEne n
    have hsplit : ∑ k ∈ Finset.range n, Complex.exp ((x : ℂ) * Complex.I) ^ (k + 1) =
        Complex.exp ((x : ℂ) * Complex.I) * ∑ i ∈ Finset.range n,
          Complex.exp ((x : ℂ) * Complex.I) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hEn' : Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp ((x : ℂ) * Complex.I) ^ n := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hE1' : Complex.exp ((x : ℂ) * Complex.I) - 1 ≠ 0 := sub_ne_zero.mpr hEne
    rw [hsplit, h, hEn']
    field_simp
    ring
  refine ⟨by rw [Finset.sum_congr rfl fun k _ => hpow k, hgeom], ?_⟩
  rw [Finset.sum_congr rfl fun k _ => hpow k, hgeom, hEu, hEn]
  have halg := pC14_alg (u := Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I))
    (w := Complex.exp (((n * x / 2 : ℝ) : ℂ) * Complex.I)) (S := ((Real.sin (x / 2) : ℝ) : ℂ))
    (Sn := ((Real.sin (n * x / 2) : ℝ) : ℂ)) hS hden hP hQ
  rw [halg]
  have hmul : Complex.exp ((((n + 1) * x / 2 : ℝ)) * Complex.I) =
      Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((n * x / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hmul]
  push_cast
  ring

/-- **Problem 14 (b).** Taking real and imaginary parts in (a) gives the formulas of
Problem 15-33: `∑_{k=1}^n cos kx = sin(nx/2)cos((n+1)x/2)/sin(x/2)` and
`∑_{k=1}^n sin kx = sin(nx/2)sin((n+1)x/2)/sin(x/2)`. -/
theorem pC_eq_of_ofReal {A B C D : ℝ}
    (h : ((A : ℂ) + (B : ℂ) * Complex.I) = ((C : ℂ) + (D : ℂ) * Complex.I)) : A = C ∧ B = D := by
  constructor
  · have := congrArg Complex.re h; simpa using this
  · have := congrArg Complex.im h; simpa using this

/-- **Problem 14 (b).** Taking real and imaginary parts in (a) gives the formulas of
Problem 15-33: `∑_{k=1}^n cos kx = sin(nx/2)cos((n+1)x/2)/sin(x/2)` and
`∑_{k=1}^n sin kx = sin(nx/2)sin((n+1)x/2)/sin(x/2)`. -/
theorem problem14_b (n : ℕ) {x : ℝ} (hx : Real.sin (x / 2) ≠ 0) :
    ∑ k ∈ Finset.range n, Real.cos ((k + 1 : ℕ) * x) =
      Real.sin (n * x / 2) * Real.cos ((n + 1) * x / 2) / Real.sin (x / 2) ∧
    ∑ k ∈ Finset.range n, Real.sin ((k + 1 : ℕ) * x) =
      Real.sin (n * x / 2) * Real.sin ((n + 1) * x / 2) / Real.sin (x / 2) := by
  have h := (problem14_a n hx).2
  simp only [cexpS_eq] at h
  have hsum : ∑ k ∈ Finset.range n, Complex.exp (((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I) =
      ((∑ k ∈ Finset.range n, Real.cos ((k + 1 : ℕ) * x) : ℝ) : ℂ) +
      ((∑ k ∈ Finset.range n, Real.sin ((k + 1 : ℕ) * x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show ((k + 1 : ℕ) : ℂ) * (x : ℂ) * Complex.I = (((k + 1 : ℕ) * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hrhs : ((Real.sin (n * x / 2) / Real.sin (x / 2) : ℝ) : ℂ) *
      Complex.exp ((((n + 1) * x / 2 : ℝ)) * Complex.I) =
      ((Real.sin (n * x / 2) * Real.cos ((n + 1) * x / 2) / Real.sin (x / 2) : ℝ) : ℂ) +
      ((Real.sin (n * x / 2) * Real.sin ((n + 1) * x / 2) / Real.sin (x / 2) : ℝ) : ℂ) *
        Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hsum, hrhs] at h
  exact pC_eq_of_ofReal h

/-! ## Problem 15: the Fibonacci numbers -/

/-- **Problem 15 (a).** With `rₙ = aₙ₊₁/aₙ` for the Fibonacci numbers, `rₙ₊₁ = 1 + 1/rₙ`. -/
theorem problem15_a {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 1) = 1 + 1 / ((Nat.fib (n + 1) : ℝ) / Nat.fib n) := by
  have h0 : (0 : ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have h1 : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hrec : (Nat.fib (n + 2) : ℝ) = Nat.fib n + Nat.fib (n + 1) := by
    exact_mod_cast Nat.fib_add_two (n := n)
  rw [hrec]
  field_simp
  ring

/-- **Problem 15 (b).** `r = lim rₙ` exists, satisfies `r = 1 + 1/r`, and equals `(1 + √5)/2`. -/
theorem problem15_b :
    SeqLim (fun n => (Nat.fib (n + 1) : ℝ) / Nat.fib n) ((1 + Real.sqrt 5) / 2) ∧
    (1 + Real.sqrt 5) / 2 = 1 + 1 / ((1 + Real.sqrt 5) / 2) := by
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  constructor
  · rw [Chapter23.seqLim_iff_tendsto]
    have := tendsto_fib_succ_div_fib_atTop
    rwa [hφ] at this
  · have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 1 + Real.sqrt 5 := by positivity
    field_simp
    nlinarith [h5]

/-- **Problem 15 (c).** `∑ aₙ zⁿ` (Fibonacci coefficients) has radius of convergence
`2/(1 + √5) = (−1 + √5)/2`, the smaller absolute value of the roots of `z² + z − 1 = 0`. -/
theorem problem15_c :
    IsRadius (fun n : ℕ => (Nat.fib n : ℂ)) (ENNReal.ofReal (2 / (1 + Real.sqrt 5))) ∧
    2 / (1 + Real.sqrt 5) = (-1 + Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
  have hne : ∀ n : ℕ, n ≥ 1 → (Nat.fib n : ℂ) ≠ 0 := fun n hn => by
    have : Nat.fib n ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
    exact_mod_cast this
  have hlim : Tendsto (fun n : ℕ => ‖(Nat.fib (n + 1) : ℂ)‖ / ‖(Nat.fib n : ℂ)‖) atTop
      (𝓝 ((1 + Real.sqrt 5) / 2)) := by
    have := tendsto_fib_succ_div_fib_atTop
    have hg : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    rw [hg] at this
    refine this.congr fun n => ?_
    rw [Complex.norm_natCast, Complex.norm_natCast]
  refine ⟨?_, by rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith⟩
  have := radius_of_ratio (a := fun n : ℕ => (Nat.fib n : ℂ)) hφ hne hlim
  have he : 1 / ((1 + Real.sqrt 5) / 2) = 2 / (1 + Real.sqrt 5) := by
    rw [one_div, inv_div]
  rwa [he] at this

end

noncomputable section

/-! ## Problem 16: the Bernoulli numbers

`z/(e^z − 1) = ∑ bₙzⁿ/n!` defines the Bernoulli numbers `bₙ`; they are Mathlib's `bernoulli n`
(the convention with `b₁ = −1/2`).  We first set up the two functions `(e^z − 1)/z` and
`z/(e^z − 1)` (both extended by the value `1` at `0`) and identify the Taylor coefficients of the
second with `bₙ/n!`, obtaining the radius of convergence `2π` promised in the problem. -/

/-- Coefficients of `(eᶻ − 1)/z = 1 + z/2! + z²/3! + ⋯`. -/
def eC (n : ℕ) : ℂ := 1 / (n + 1).factorial

/-- The coefficients `bₙ/n!` of `z/(eᶻ − 1)`. -/
def bC (n : ℕ) : ℂ := ((bernoulli n : ℚ) : ℂ) / n.factorial

/-- `(eᶻ − 1)/z`, with the removable singularity at `0` filled in. -/
def Efun (z : ℂ) : ℂ := if z = 0 then 1 else (Complex.exp z - 1) / z

/-- `z/(eᶻ − 1)`, with the removable singularity at `0` filled in. -/
def Bfun (z : ℂ) : ℂ := if z = 0 then 1 else z / (Complex.exp z - 1)

theorem eC_hasSum (z : ℂ) : HasSum (fun n => eC n * z ^ n) (Efun z) := by
  by_cases hz : z = 0
  · subst hz
    rw [Efun, if_pos rfl]
    have := hasSum_single (f := fun n => eC n * (0 : ℂ) ^ n) 0 (fun n hn => by
      simp [zero_pow hn])
    simpa [eC] using this
  · rw [Efun, if_neg hz]
    have h := expC_hasSum z
    have h1 : HasSum (fun n : ℕ => expC (n + 1) * z ^ (n + 1)) (Complex.exp z - 1) := by
      have := (hasSum_nat_add_iff' (f := fun n => expC n * z ^ n) 1).mpr h
      simpa [expC] using this
    have h2 := h1.div_const z
    refine h2.congr_fun fun n => ?_
    simp only [eC, expC]
    rw [pow_succ]
    have hf : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
    field_simp

theorem psf_eC (z : ℂ) : psf eC z = Efun z := psf_of_hasSum (eC_hasSum z)

theorem psAbs_eC (z : ℂ) : PSAbs eC z := psAbs_of_summable (eC_hasSum z).summable

theorem isRadius_eC : IsRadius eC ⊤ :=
  ⟨fun z _ => psAbs_eC z, fun z hz => absurd hz (by simp)⟩

/-- `eᶻ = 1` exactly at the points `2πik`; hence for `0 < |z| < 2π` we have `eᶻ ≠ 1`. -/
theorem exp_ne_one_of_lt {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) : Complex.exp z ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hknz : k ≠ 0 := by rintro rfl; simp at hk; exact hz0 hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs (by exact_mod_cast hknz)
    have : ((1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs, Int.cast_one] at this
  have hnorm : ‖z‖ = |(k : ℝ)| * (2 * Real.pi) := by
    rw [hk, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  rw [hnorm] at hz
  nlinarith [Real.pi_pos]

theorem Efun_ne_zero {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : Efun z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Efun]
  · rw [Efun, if_neg hz0]
    refine div_ne_zero (sub_ne_zero.mpr (exp_ne_one_of_lt hz0 hz)) hz0

theorem Efun_mul_Bfun {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : Efun z * Bfun z = 1 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Efun, Bfun]
  · rw [Efun, Bfun, if_neg hz0, if_neg hz0]
    have h1 : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr (exp_ne_one_of_lt hz0 hz)
    field_simp

theorem hasDerivAt_Efun (z : ℂ) : HasDerivAt Efun (psf (dco eC) z) z := by
  have h := cHasDeriv_iff.mp (theorem6_R isRadius_eC (z := z) (by simp))
  have hev : psf eC =ᶠ[𝓝 z] Efun := Eventually.of_forall psf_eC
  exact h.congr_of_eventuallyEq hev.symm

theorem differentiableOn_Bfun :
    DifferentiableOn ℂ Bfun (Metric.ball (0 : ℂ) (2 * Real.pi)) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hne : Efun z ≠ 0 := Efun_ne_zero hz
  have hd : DifferentiableAt ℂ (fun w => (Efun w)⁻¹) z :=
    ((hasDerivAt_Efun z).differentiableAt).inv hne
  have hev : (fun w => (Efun w)⁻¹) =ᶠ[𝓝 z] Bfun := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [mem_ball_zero_iff] at hw
    have h := Efun_mul_Bfun hw
    have hne' := Efun_ne_zero hw
    field_simp
    linear_combination -h
  exact ((hev.differentiableAt_iff).mp hd).differentiableWithinAt

/-- The Taylor coefficients of `z/(eᶻ − 1)` at `0`. -/
def dB (n : ℕ) : ℂ := iteratedDeriv n Bfun 0 / n.factorial

theorem psConv_of_hasSum {a : ℕ → ℂ} {z L : ℂ} (h : HasSum (fun n => a n * z ^ n) L) :
    PSConv a z := ⟨L, cSumsTo_of_hasSum (by simpa using h)⟩

theorem dB_hasSum {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n => dB n * z ^ n) (Bfun z) := by
  have hdiff : ∀ w ∈ Metric.ball (0 : ℂ) (2 * Real.pi), CDifferentiableAt Bfun w := by
    intro w hw
    have := (differentiableOn_Bfun.differentiableAt (Metric.isOpen_ball.mem_nhds hw))
    exact ⟨_, cHasDeriv_iff.mpr this.hasDerivAt⟩
  have := complex_analysis_taylor hdiff (z := z) (by simpa using hz)
  simpa [dB] using this

theorem psAbs_dB {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : PSAbs dB z := by
  obtain ⟨x, hzx, hx2⟩ := exists_between hz
  have hx0 : 0 < x := lt_of_le_of_lt (norm_nonneg z) hzx
  have hconv : PSConv dB (x : ℂ) :=
    psConv_of_hasSum (dB_hasSum (z := (x : ℂ)) (by rwa [norm_ofReal_nonneg hx0.le]))
  exact (theorem4 hconv (by rwa [norm_ofReal_nonneg hx0.le])).1

theorem psf_dB {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : psf dB z = Bfun z :=
  psf_of_hasSum (dB_hasSum hz)

/-- The "unit" power series `1 + 0·z + 0·z² + ⋯`. -/
def unitC (n : ℕ) : ℂ := if n = 0 then 1 else 0

theorem psf_unitC (z : ℂ) : psf unitC z = 1 ∧ PSAbs unitC z := by
  have h : HasSum (fun n => unitC n * z ^ n) 1 := by
    have := hasSum_single (f := fun n => unitC n * z ^ n) 0 (fun n hn => by simp [unitC, hn])
    simpa [unitC] using this
  exact ⟨psf_of_hasSum h, psAbs_of_summable h.summable⟩

/-- The Cauchy product of the series of `z/(eᶻ − 1)` with that of `(eᶻ − 1)/z` is `1`. -/
theorem cauchyC_dB_eC : cauchyC dB eC = unitC := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ps_unique (r := 2 * Real.pi) hpi (fun z hz => ?_) (fun z hz => (psf_unitC z).2.conv)
    (fun z hz => ?_)
  · exact (ps_mul (psAbs_dB hz) (psAbs_eC z)).1.conv
  · rw [(ps_mul (psAbs_dB hz) (psAbs_eC z)).2, psf_dB hz, psf_eC, (psf_unitC z).1,
      mul_comm (Bfun z) (Efun z), Efun_mul_Bfun hz]

/-- One term of the Bernoulli convolution: `(k+m)!·(b_k/k!)(1/(m+1)!) = C(k+m,m)/(m+1)·b_k`. -/
theorem pD_term (k m : ℕ) :
    (((k + m).factorial : ℕ) : ℂ) * (bC k * eC m) =
      (((((k + m).choose m : ℕ) : ℚ) / ((m : ℚ) + 1) * bernoulli k : ℚ) : ℂ) := by
  have hc : ((k + m).choose m : ℕ) * k.factorial * m.factorial = (k + m).factorial :=
    Nat.add_choose_mul_factorial_mul_factorial k m
  have hcC : (((k + m).choose m : ℕ) : ℂ) * (k.factorial : ℕ) * ((m.factorial : ℕ) : ℂ) =
      (((k + m).factorial : ℕ) : ℂ) := by exact_mod_cast congrArg (fun t : ℕ => (t : ℂ)) hc
  simp only [bC, eC]
  have h1 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h3 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination (-((bernoulli k : ℚ) : ℂ)) * hcC

/-- The Bernoulli recursion (Mathlib's `bernoulli_spec'`) says exactly that the Cauchy product of
`∑ bₙzⁿ/n!` with `∑ zⁿ/(n+1)!` is `1`. -/
theorem cauchyC_bC_eC : cauchyC bC eC = unitC := by
  funext n
  have hspec := bernoulli_spec' n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hspec
  have hkey : ((n.factorial : ℕ) : ℂ) * cauchyC bC eC n =
      ((∑ k ∈ Finset.range (n + 1),
        (((k + (n - k)).choose (n - k) : ℕ) : ℚ) / (((n - k : ℕ) : ℚ) + 1) * bernoulli k :
          ℚ) : ℂ) := by
    rw [cauchyC, Finset.mul_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hn : k + (n - k) = n := by omega
    have h := pD_term k (n - k)
    rw [hn] at h
    rw [h, hn]
  rw [hspec] at hkey
  have hfc : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [if_pos rfl, Rat.cast_one] at hkey
    simp only [unitC, if_pos rfl]
    simpa using hkey
  · rw [if_neg (by omega), Rat.cast_zero] at hkey
    simp only [unitC, if_neg (by omega : n ≠ 0)]
    exact (mul_eq_zero.mp hkey).resolve_left hfc

/-- The coefficients of a power series are determined by its Cauchy product with `∑ zⁿ/(n+1)!`. -/
theorem coeff_unique_of_cauchy {a a' : ℕ → ℂ} (h : cauchyC a eC = cauchyC a' eC) : a = a' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn := congrFun h n
    rw [cauchyC, cauchyC, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.sub_self] at hn
    have heq : ∑ k ∈ Finset.range n, a k * eC (n - k) = ∑ k ∈ Finset.range n, a' k * eC (n - k) :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    rw [heq] at hn
    have h0 : eC 0 = 1 := by simp [eC]
    rw [h0, mul_one, mul_one] at hn
    exact add_left_cancel hn

theorem dB_eq_bC : dB = bC :=
  coeff_unique_of_cauchy (by rw [cauchyC_dB_eC, cauchyC_bC_eC])

/-- `∑ bₙzⁿ/n! = z/(eᶻ − 1)` for `|z| < 2π`. -/
theorem bC_hasSum {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n => bC n * z ^ n) (Bfun z) := by
  rw [← dB_eq_bC]; exact dB_hasSum hz

theorem psf_bC {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) : psf bC z = Bfun z :=
  psf_of_hasSum (bC_hasSum hz)

/-- **The radius of convergence of `∑ bₙzⁿ/n!` is `2π`** (as predicted in Problem 16: `2π` is the
smallest absolute value of the zeros `2kπi` of `eᶻ − 1`). -/
theorem isRadius_bC : IsRadius bC (ENNReal.ofReal (2 * Real.pi)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · intro z hz
    rw [← dB_eq_bC]
    exact psAbs_dB ((ENNReal.ofReal_lt_ofReal_iff hpi).mp hz)
  · intro z hz hconv
    have hz' : 2 * Real.pi < ‖z‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpi.le).mp hz
    -- `psf bC` would be continuous at `2πi`, but `|z/(e^z − 1)| → ∞` there
    have hcont : ContinuousAt (psf bC) ((2 * Real.pi : ℝ) * Complex.I) := by
      refine (hasDerivAt_psf hconv ?_).continuousAt
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpi]
      exact hz'
    refine not_continuousAt_of_blowup (C := Real.pi) (D := 1) Real.pi_pos one_pos
      (fun s hs0 hs1 => ?_) hcont
    set t : ℝ := 2 * Real.pi * (1 - s / 2)
    refine ⟨(t : ℂ) * Complex.I, ?_, ?_⟩
    · have e : (t : ℂ) * Complex.I - ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I := by
        simp only [t]; push_cast; ring
      rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by nlinarith [Real.pi_pos])]
      nlinarith [Real.pi_pos]
    · -- `|(t i)/(e^{ti} − 1)| = t/(2|sin(t/2)|) ≥ π/(π s)`
      have hts : ‖(t : ℂ) * Complex.I‖ = t := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by simp only [t]; nlinarith [Real.pi_pos])]
      have htlt : ‖(t : ℂ) * Complex.I‖ < 2 * Real.pi := by
        rw [hts]; simp only [t]; nlinarith [Real.pi_pos]
      have hne : (t : ℂ) * Complex.I ≠ 0 := by
        rw [← norm_ne_zero_iff, hts]; simp only [t]; nlinarith [Real.pi_pos]
      rw [psf_bC htlt, Bfun, if_neg hne, norm_div, hts]
      have hkey := pC14_key t
      have hden : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
        rw [hkey, norm_mul, norm_mul, norm_mul, Complex.norm_exp]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, Complex.norm_ofNat]
        norm_num
      have hsin : |Real.sin (t / 2)| ≤ Real.pi * s / 2 := by
        have he : t / 2 = Real.pi - Real.pi * s / 2 := by simp only [t]; ring
        rw [he, Real.sin_pi_sub, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity) (by nlinarith [Real.pi_pos]))]
        calc Real.sin (Real.pi * s / 2) ≤ Real.pi * s / 2 :=
              Real.sin_le (by positivity)
          _ ≤ Real.pi * s / 2 := le_rfl
      have hdpos : 0 < 2 * |Real.sin (t / 2)| := by
        have h0 : 0 < ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          exact exp_ne_one_of_lt hne htlt
        rwa [hden] at h0
      rw [hden, div_le_div_iff₀ (by positivity) hdpos]
      have ht1 : Real.pi ≤ t := by simp only [t]; nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos, abs_nonneg (Real.sin (t / 2))]

end

noncomputable section

/-! ### Problem 16 (a) -/

/-- **Problem 16 (a), first identity.** `z/(eᶻ − 1) = −z/2 + (z/2)·(eᶻ + 1)/(eᶻ − 1)`. -/
theorem problem16_a_id1 {z : ℂ} (hz : Complex.exp z ≠ 1) :
    z / (Complex.exp z - 1) = -(z / 2) + z / 2 * ((Complex.exp z + 1) / (Complex.exp z - 1)) := by
  have h : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr hz
  field_simp
  ring

/-- **Problem 16 (a), second identity.** `(e^{−z} + 1)/(e^{−z} − 1) = −(eᶻ + 1)/(eᶻ − 1)`. -/
theorem problem16_a_id2 {z : ℂ} (hz : Complex.exp z ≠ 1) :
    (Complex.exp (-z) + 1) / (Complex.exp (-z) - 1) =
      -((Complex.exp z + 1) / (Complex.exp z - 1)) := by
  have h : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have h0 : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have h' : Complex.exp (-z) - 1 ≠ 0 := by
    rw [Complex.exp_neg]
    intro hc
    apply h
    field_simp at hc
    linear_combination -hc
  rw [Complex.exp_neg]
  field_simp
  ring

/-- **Problem 16 (a), conclusion.** `b₀ = 1`, `b₁ = −1/2`, and `bₙ = 0` for odd `n > 1`
(the function `z/(eᶻ − 1) + z/2` is even). -/
theorem problem16_a :
    (bernoulli 0 = 1) ∧ (bernoulli 1 = -1 / 2) ∧
    ∀ n : ℕ, Odd n → 1 < n → bernoulli n = 0 :=
  ⟨bernoulli_zero, bernoulli_one, fun n hodd hlt => bernoulli_eq_zero_of_odd hodd hlt⟩

/-! ### Problem 16 (b) -/

/-- **Problem 16 (b).** `∑_{i<n} C(n,i) bᵢ = 0` for `n > 1` (the coefficient of `zⁿ` in
`z = (∑ bₖzᵏ/k!)(z + z²/2! + ⋯)`), which determines the `bₖ` recursively and shows they are
rational. -/
theorem problem16_b {n : ℕ} (hn : 1 < n) : ∑ i ∈ Finset.range n, (n.choose i : ℚ) * bernoulli i = 0 := by
  rw [sum_bernoulli n, if_neg (by omega)]

/-- **Problem 16 (b), the first values.** `b₂ = 1/6`, `b₄ = −1/30`, `b₆ = 1/42`, `b₈ = −1/30`. -/
theorem problem16_b_values :
    bernoulli 2 = 1 / 6 ∧ bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧
      bernoulli 8 = -1 / 30 := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have hb7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 := problem16_b (n := 5) (by norm_num)
  have h7 := problem16_b (n := 7) (by norm_num)
  have h9 := problem16_b (n := 9) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, hb3, hb5, hb7] at h5 h7 h9
  norm_num [Nat.choose] at h5 h7 h9
  exact ⟨by rw [bernoulli_two]; norm_num, by linarith, by linarith, by linarith⟩

/-! ### Problem 16 (c): the series for `z cot z` -/

theorem bC_one : bC 1 = -(1 / 2) := by
  simp only [bC, bernoulli_one]
  norm_num

theorem bC_odd {k : ℕ} (hk : 1 ≤ k) : bC (2 * k + 1) = 0 := by
  simp only [bC]
  rw [bernoulli_eq_zero_of_odd ⟨k, by ring⟩ (by omega)]
  simp

/-- `z cot z` as a quotient of exponentials: `2iz/(e^{2iz} − 1) + iz = z cos z / sin z`. -/
theorem cot_expr {z : ℂ} (hz : z ≠ 0) (hsin : Complex.sin z ≠ 0) :
    Bfun (2 * Complex.I * z) + Complex.I * z = z * Complex.cos z / Complex.sin z := by
  have hzI : 2 * Complex.I * z ≠ 0 := by simp [Complex.I_ne_zero, hz]
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ, E = Complex.exp (z * Complex.I) := ⟨_, rfl⟩
  have hE : E ≠ 0 := by rw [hEdef]; exact Complex.exp_ne_zero _
  have hEn : Complex.exp (-z * Complex.I) = E⁻¹ := by
    rw [hEdef, show -z * Complex.I = -(z * Complex.I) by ring, Complex.exp_neg]
  have hexp2 : Complex.exp (2 * Complex.I * z) = E ^ 2 := by
    rw [hEdef, show (2 : ℂ) * Complex.I * z = ((2 : ℕ) : ℂ) * (z * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul]
  have hsin' : Complex.sin z = (E⁻¹ - E) * Complex.I / 2 := by
    rw [Complex.sin, hEn, ← hEdef]
  have hcos' : Complex.cos z = (E + E⁻¹) / 2 := by
    rw [Complex.cos, hEn, ← hEdef]
  have hden : E ^ 2 - 1 ≠ 0 := by
    intro hc
    apply hsin
    have hEinv : E⁻¹ = E := by field_simp; linear_combination -hc
    rw [hsin', hEinv]
    ring
  have hA : Bfun (2 * Complex.I * z) + Complex.I * z =
      Complex.I * z * (E ^ 2 + 1) / (E ^ 2 - 1) := by
    rw [Bfun, if_neg hzI, hexp2]
    field_simp
    ring
  have hsinne : (E⁻¹ - E) * Complex.I / 2 ≠ 0 := by rw [← hsin']; exact hsin
  have hden' : (1 : ℂ) - E ^ 2 ≠ 0 := fun h => hden (by linear_combination -h)
  have hB : z * Complex.cos z / Complex.sin z = Complex.I * z * (E ^ 2 + 1) / (E ^ 2 - 1) := by
    rw [hsin', hcos']
    have hI := Complex.I_mul_I
    field_simp
    linear_combination (E ^ 4 - 1) * hI
  rw [hA, hB]

/-- **Problem 16 (c).** For `0 < |z| < π` with `sin z ≠ 0`,
`z cot z = ∑_{n=0}^∞ (−1)ⁿ b_{2n} 2^{2n} z^{2n}/(2n)!`. -/
theorem problem16_c {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) (hsin : Complex.sin z ≠ 0) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k * ((bernoulli (2 * k) : ℚ) : ℂ) * 4 ^ k /
      ((2 * k).factorial : ℕ) * z ^ (2 * k)) (z * Complex.cos z / Complex.sin z) := by
  set w : ℂ := 2 * Complex.I * z
  have hw : ‖w‖ < 2 * Real.pi := by
    simp only [w, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    linarith
  have htot := bC_hasSum hw
  have hsummable := htot.summable
  have heven : Summable (fun k : ℕ => bC (2 * k) * w ^ (2 * k)) :=
    hsummable.comp_injective (fun a b hab => by omega)
  have hodd : HasSum (fun k : ℕ => bC (2 * k + 1) * w ^ (2 * k + 1)) (bC 1 * w) := by
    have := hasSum_single (f := fun k : ℕ => bC (2 * k + 1) * w ^ (2 * k + 1)) 0
      (fun k hk => by rw [bC_odd (by omega), zero_mul])
    simpa using this
  have hsplit := HasSum.even_add_odd (f := fun n : ℕ => bC n * w ^ n) heven.hasSum hodd
  have huniq : (∑' k : ℕ, bC (2 * k) * w ^ (2 * k)) + bC 1 * w = Bfun w :=
    hsplit.unique htot
  have hval : (∑' k : ℕ, bC (2 * k) * w ^ (2 * k)) = z * Complex.cos z / Complex.sin z := by
    have h1 : bC 1 * w = -(Complex.I * z) := by
      rw [bC_one]; simp only [w]; ring
    rw [h1] at huniq
    rw [← cot_expr hz0 hsin]
    linear_combination huniq
  rw [← hval]
  refine heven.hasSum.congr_fun fun k => ?_
  simp only [bC, w]
  have hw2 : (2 * Complex.I * z) ^ (2 * k) = (-4 : ℂ) ^ k * z ^ (2 * k) := by
    rw [mul_pow, pow_mul]
    congr 1
    rw [mul_pow, Complex.I_sq]
    norm_num
  rw [hw2]
  have hfac : (((2 * k).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
  field_simp
  rw [show (-4 : ℂ) ^ k = (-1 : ℂ) ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
  ring_nf

/-! ### Problem 16 (d) -/

/-- **Problem 16 (d).** `tan z = cot z − 2 cot 2z`. -/
theorem problem16_d {z : ℂ} (hsin : Complex.sin z ≠ 0) (hcos : Complex.cos z ≠ 0) :
    Complex.tan z = Complex.cos z / Complex.sin z -
      2 * (Complex.cos (2 * z) / Complex.sin (2 * z)) := by
  have hs2 : Complex.sin (2 * z) = 2 * Complex.sin z * Complex.cos z := by
    rw [Complex.sin_two_mul]
  have hpy : Complex.sin z ^ 2 + Complex.cos z ^ 2 = 1 := Complex.sin_sq_add_cos_sq z
  have hc2 : Complex.cos (2 * z) = 1 - 2 * Complex.sin z ^ 2 := by
    rw [Complex.cos_two_mul']; linear_combination hpy
  rw [Complex.tan_eq_sin_div_cos, hs2, hc2]
  field_simp
  linear_combination (-1 : ℂ) * hpy

/-! ### Problem 16 (e) -/

/-- Shifting a series whose first term vanishes. -/
theorem pE_shift {f : ℕ → ℂ} {L : ℂ} (h : HasSum f L) (h0 : f 0 = 0) :
    HasSum (fun k => f (k + 1)) L := by
  have := (hasSum_nat_add_iff' (f := f) 1).mpr h
  simpa [h0] using this

/-- **Problem 16 (e).** For `0 < |z| < π/2` (with `sin z, cos z, sin 2z ≠ 0`),
`tan z = ∑_{n=1}^∞ (−1)^{n−1} b_{2n} 2^{2n}(2^{2n} − 1) z^{2n−1}/(2n)!`.
(Spivak notes that the series converges for `|z| < π/2`.) -/
theorem problem16_e {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi / 2) (hsin : Complex.sin z ≠ 0)
    (hcos : Complex.cos z ≠ 0) :
    HasSum (fun k : ℕ => (-1 : ℂ) ^ k * ((bernoulli (2 * (k + 1)) : ℚ) : ℂ) * 4 ^ (k + 1) *
      (4 ^ (k + 1) - 1) / ((2 * (k + 1)).factorial : ℕ) * z ^ (2 * k + 1)) (Complex.tan z) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs2 : Complex.sin (2 * z) ≠ 0 := by
    rw [Complex.sin_two_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
  have hz2 : ‖(2 : ℂ) * z‖ < Real.pi := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have h1 := problem16_c hz0 (by linarith) hsin
  have h2 := problem16_c (z := 2 * z) (by simp [hz0]) hz2 hs2
  -- `2z cot 2z = ∑ cₖ 4ᵏ z^{2k}`
  have h2' : HasSum (fun k : ℕ => (-1 : ℂ) ^ k * ((bernoulli (2 * k) : ℚ) : ℂ) * 4 ^ k /
      ((2 * k).factorial : ℕ) * (4 ^ k * z ^ (2 * k)))
      (2 * z * Complex.cos (2 * z) / Complex.sin (2 * z)) := by
    refine h2.congr_fun fun k => ?_
    rw [mul_pow, show ((2 : ℂ)) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
  have hdiff := h1.sub h2'
  -- `z tan z = z cot z − 2z cot 2z`
  have hval : z * Complex.cos z / Complex.sin z -
      2 * z * Complex.cos (2 * z) / Complex.sin (2 * z) = z * Complex.tan z := by
    have := problem16_d hsin hcos
    field_simp at this ⊢
    linear_combination (-1 : ℂ) * this
  rw [hval] at hdiff
  have hdiv := hdiff.div_const z
  have hf0 : ((-1 : ℂ) ^ 0 * ((bernoulli (2 * 0) : ℚ) : ℂ) * 4 ^ 0 /
      ((2 * 0).factorial : ℕ) * z ^ (2 * 0) -
      (-1 : ℂ) ^ 0 * ((bernoulli (2 * 0) : ℚ) : ℂ) * 4 ^ 0 / ((2 * 0).factorial : ℕ) *
        (4 ^ 0 * z ^ (2 * 0))) / z = 0 := by
    norm_num
  have hfin := pE_shift hdiv hf0
  have hzt : z * Complex.tan z / z = Complex.tan z := by field_simp
  rw [hzt] at hfin
  refine hfin.congr_fun fun k => ?_
  have hfac : (((2 * (k + 1)).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (2 * (k + 1)).factorial_ne_zero
  have hpow : z ^ (2 * (k + 1)) = z ^ (2 * k + 1) * z := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
  rw [hpow]
  field_simp
  ring

end

end Chapter27
end Spivak
