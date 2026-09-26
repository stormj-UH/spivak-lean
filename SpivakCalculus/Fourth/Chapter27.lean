/-
# Spivak, *Calculus*, 4th edition, Chapter 27: the new and changed problems

The 4th edition's Chapter 27 (pp. 555–578) has exactly the same text as the 3rd edition
(pp. 546–568) — Theorems 1–6, the definitions of `exp`, `sin`, `cos` by power series,
Figures 1–8, the preview of complex analysis, Liouville's Theorem and the Fundamental
Theorem of Algebra are word for word identical.  The problem set still has nineteen
problems with the same numbers, but several parts were changed and two parts are new;
see `docs/fourth/chapter27.md` for the full concordance.  This file covers the parts that
are new or whose statement changed:

* **3(ii), 3(iii)** — the two series are interchanged: the 4th edition's `3(ii)` is
  `∑ n zⁿ/2ⁿ` and its `3(iii)` is `∑ n! zⁿ/nⁿ`.  `problem3_ii`, `problem3_iii` here are
  the 4th edition's numbering (they are `Chapter27.problem3_iii`, `problem3_ii`).
* **12(a)** — the 4th edition corrects `log(1 + x²)` to `log(√(1 + x²))` and the hint's
  range from `x ≠ 0` to `x > 0`.  `problem12_a` restates the corrected identity (the
  existing `Chapter27.problem12_a` already proves it) and `arctan_inv` proves the hint.
* **15(b), 15(c), 15(d)** — the 3rd edition's 15(b) is split: the 4th edition's 15(b) only
  derives `r = 1 + 1/r` *assuming* the limit exists, and a new part 15(c) asks for a proof
  that it does, with a hint.  `problem15_b`, `problem15_c`, `problem15_c_hint`.
* **17(d)** — the first display is corrected from `∑_{k=1}^{n}` to `∑_{k=1}^{n-1}`; the
  existing `Chapter27.problem17_d_1` already has `n − 1`.
* **18(a)** — the reflection formula `φₙ(x) = (−1)ⁿφₙ(1 − x)` is now asserted for all `n`
  (the 3rd edition said "for `n > 1`"); `Chapter27.problem18_a_refl` already has all `n`.
* **19(e), (f), (g), (h), (i)** — the 3rd edition's part (e) is expanded into three parts
  with a new Figure 9.  The genuinely new content is the study of the iterated
  antiderivatives of `ψ₂`: `psiBar x = ∫₀ˣ ψ₂` and `psiBarBar x = ∫₀ˣ ψ̄`.  Here
  `problem19_e` gives the sign of `ψ̄` on `[0, 1]` and `ψ̄(n) = 0`, `problem19_f` gives
  `ψ̄(x) = −ψ̄(1 − x)` and `ψ̄̄ ≥ 0` everywhere with `ψ̄̄(n) = 0`, `problem19_g` is the
  positivity of the tail and `problem19_h` the two-sided bound `0 < ∫ₙ^∞ < 1/(12n)` (the
  3rd edition only asked for `|∫ₙ^∞| < 1/(12n)`).
-/
import SpivakCalculus.Chapter27ProblemsC

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace Spivak
namespace Fourth
namespace Chapter27

open Filter Topology Set MeasureTheory
open Spivak.Chapter27 Spivak.Chapter22 Spivak.Chapter23

noncomputable section

/-! ## Problem 3: the two middle series are interchanged -/

/-- **Problem 3(ii) (4th ed.).**  `∑ n zⁿ/2ⁿ` has radius of convergence `2`.  (This is the
3rd edition's 3(iii), `Chapter27.problem3_iii`.) -/
theorem problem3_ii : IsRadius (fun n : ℕ => (n : ℂ) / 2 ^ n) (ENNReal.ofReal 2) :=
  Spivak.Chapter27.problem3_iii

/-- **Problem 3(iii) (4th ed.).**  `∑ n! zⁿ/nⁿ` has radius of convergence `e`.  (This is the
3rd edition's 3(ii), `Chapter27.problem3_ii`.)

**Correction to Spivak (4th ed.):** the answer section gives, under the heading "3(iii)",
the computation `lim ⁿ√(n|z|ⁿ/2ⁿ) = |z|/2` and the radius `2` — that is the answer to the
4th edition's 3(ii).  The 3rd edition's answer to this series claims the radius is `∞`,
using `lim ⁿ√(n!)/n ≤ lim 1/n = 0`; but `ⁿ√(n!)/n → 1/e`, so the radius is `e`. -/
theorem problem3_iii :
    IsRadius (fun n : ℕ => (n.factorial : ℂ) / (n : ℂ) ^ n) (ENNReal.ofReal (Real.exp 1)) :=
  Spivak.Chapter27.problem3_ii

/-! ## Problem 12(a): the corrected logarithm -/

/-- **Problem 12(a), the 4th edition's hint.**  `π/2 − arctan x = arctan(1/x)` for `x > 0`
(the 3rd edition said "for `x ≠ 0`", which is false for `x < 0`: there the difference is
`−π`). -/
theorem arctan_inv {x : ℝ} (hx : 0 < x) :
    Real.pi / 2 - Real.arctan x = Real.arctan (1 / x) := by
  rw [one_div, Real.arctan_inv_of_pos hx]

/-- **Problem 12(a), as printed in the 4th edition.**  `log(√(1 + x²)) + i(π/2 − arctan x)`
is a logarithm of `x + i`, and `log(√(1 + x²)) − i(π/2 − arctan x)` is a logarithm of
`x − i`.

**Correction to Spivak (3rd ed.):** the 3rd edition prints `log(1 + x²)` in place of
`log(√(1 + x²)) = ½log(1 + x²)`; the 4th edition corrects it.  The existing
`Chapter27.problem12_a` already proves the corrected form. -/
theorem problem12_a (x : ℝ) :
    cexpS ((Real.log (Real.sqrt (1 + x ^ 2)) : ℝ) +
        ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I) = (x : ℂ) + Complex.I ∧
    cexpS ((Real.log (Real.sqrt (1 + x ^ 2)) : ℝ) -
        ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I) = (x : ℂ) - Complex.I := by
  have hs : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hlog : Real.log (Real.sqrt (1 + x ^ 2)) = Real.log (1 + x ^ 2) / 2 := by
    rw [Real.log_sqrt hs.le]
  rw [hlog]
  exact Spivak.Chapter27.problem12_a x

/-! ## Problem 15: the existence of the limit is now a separate part -/

/-- **Problem 15(b) (4th ed.).**  *If* `r = lim rₙ` exists then `r = 1 + 1/r`, so
`r = (1 + √5)/2`.  (The 3rd edition asked for the existence of the limit here as well.) -/
theorem problem15_b {r : ℝ} (hr : SeqLim (fun n => (Nat.fib (n + 1) : ℝ) / Nat.fib n) r) :
    r = 1 + 1 / r ∧ r = (1 + Real.sqrt 5) / 2 := by
  have h := Spivak.Chapter27.problem15_b.1
  have heq : r = (1 + Real.sqrt 5) / 2 := by
    have := seqLim_unique hr h
    exact this
  refine ⟨?_, heq⟩
  rw [heq]
  exact Spivak.Chapter27.problem15_b.2

/-- **Problem 15(c) (4th ed.), new.**  The limit `r = lim aₙ₊₁/aₙ` does exist. -/
theorem problem15_c :
    ∃ r : ℝ, SeqLim (fun n => (Nat.fib (n + 1) : ℝ) / Nat.fib n) r :=
  ⟨(1 + Real.sqrt 5) / 2, Spivak.Chapter27.problem15_b.1⟩

/-- **Problem 15(c), the 4th edition's hint.**  If `rₙ < (1 + √5)/2` then `rₙ² − rₙ − 1 < 0`
and `rₙ < rₙ₊₂` (for positive `rₙ`); the odd-indexed ratios increase. -/
theorem problem15_c_hint {s : ℝ} (hs : 0 < s) (h : s < (1 + Real.sqrt 5) / 2) :
    s ^ 2 - s - 1 < 0 ∧ s < 1 + 1 / (1 + 1 / s) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlt1 : (1 : ℝ) < Real.sqrt 5 := by nlinarith
  have hd1 : (0 : ℝ) < (1 + Real.sqrt 5) / 2 - s := by linarith
  have hd2 : (0 : ℝ) < s - (1 - Real.sqrt 5) / 2 := by linarith
  have hsq : s ^ 2 - s - 1 < 0 := by nlinarith [mul_pos hd1 hd2]
  refine ⟨hsq, ?_⟩
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hval : 1 + 1 / (1 + 1 / s) = (2 * s + 1) / (s + 1) := by
    rw [show (1 : ℝ) + 1 / s = (s + 1) / s by field_simp]
    rw [one_div_div]
    field_simp
    ring
  rw [hval, lt_div_iff₀ hs1]
  nlinarith

/-! ## Problem 19(e), (f): the iterated antiderivatives of `ψ₂`

Spivak's `ψ̄(x) = ∫₀ˣ ψ₂(t) dt` and `ψ̄̄(x) = ∫₀ˣ ψ̄(t) dt`.  Both are periodic with
period `1` and vanish at the integers; `ψ̄ ≥ 0` on `[0, ½]` and `≤ 0` on `[½, 1]`, while
`ψ̄̄ ≥ 0` everywhere. -/

/-- `ψ̄(x) = ∫₀ˣ ψ₂(t) dt`. -/
def psiBar (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, psi 2 t

/-- `ψ̄̄(x) = ∫₀ˣ ψ̄(t) dt`. -/
def psiBarBar (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, psiBar t

/-- `ψ₂` is integrable on every bounded interval (it is measurable and `|ψ₂| ≤ 1/6`). -/
theorem psi2_intervalIntegrable (a b : ℝ) : IntervalIntegrable (psi 2) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1 / 6) ?_ ?_ ?_
  · exact (measure_Ioc_lt_top).ne
  · exact measurable_psi_two.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      simpa [Real.norm_eq_abs] using abs_psi_two_le t

/-- On `[0, 1]`, `ψ̄(x) = x³/3 − x²/2 + x/6 = x(1 − x)(1 − 2x)/6`. -/
theorem psiBar_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    psiBar x = x ^ 3 / 3 - x ^ 2 / 2 + x / 6 := by
  have hcongr : (∫ t in (0 : ℝ)..x, psi 2 t) = ∫ t in (0 : ℝ)..x, (t ^ 2 - t + 1 / 6) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx0, mem_Icc] at ht
    have := psi_two_on (k := 0) (by exact_mod_cast ht.1) (by push_cast; linarith [ht.2])
    simpa using this
  rw [psiBar, hcongr]
  have hderiv : ∀ y : ℝ, HasDerivAt (fun u : ℝ => u ^ 3 / 3 - u ^ 2 / 2 + u / 6)
      (y ^ 2 - y + 1 / 6) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * y ^ 2 / 3) y := by
      simpa using (hasDerivAt_pow 3 y).div_const 3
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * y / 2) y := by
      simpa using (hasDerivAt_pow 2 y).div_const 2
    have h3 : HasDerivAt (fun u : ℝ => u / 6) (1 / 6) y := by
      simpa using (hasDerivAt_id y).div_const 6
    have h := (h1.sub h2).add h3
    have he : 3 * y ^ 2 / 3 - 2 * y / 2 + 1 / 6 = y ^ 2 - y + 1 / 6 := by ring
    rwa [he] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    ((by fun_prop : Continuous fun t : ℝ => t ^ 2 - t + 1 / 6).intervalIntegrable _ _)]
  norm_num

/-- `ψ̄` has period `1`. -/
theorem psiBar_periodic (x : ℝ) : psiBar (x + 1) = psiBar x := by
  have hsplit : psiBar (x + 1) = (∫ t in (0 : ℝ)..(1 : ℝ), psi 2 t) +
      ∫ t in (1 : ℝ)..(x + 1), psi 2 t := by
    rw [psiBar]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (psi2_intervalIntegrable 0 1) (psi2_intervalIntegrable 1 (x + 1))).symm
  have hzero : (∫ t in (0 : ℝ)..(1 : ℝ), psi 2 t) = 0 := by
    have := psiBar_eq (x := 1) (by norm_num) le_rfl
    rw [psiBar] at this
    rw [this]; norm_num
  have hshift : (∫ t in (1 : ℝ)..(x + 1), psi 2 t) = ∫ t in (0 : ℝ)..x, psi 2 t := by
    have := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := x)
      (f := psi 2) (d := (1 : ℝ))
    rw [zero_add] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := psi_periodic 2 t 1
    simpa using this
  rw [hsplit, hzero, hshift, zero_add, psiBar]

/-- `ψ̄(x) = ψ̄(x − ⌊x⌋)`: `ψ̄` is determined by its values on `[0, 1)`. -/
theorem psiBar_fract (x : ℝ) : psiBar x = psiBar (x - ⌊x⌋) := by
  have key : ∀ m : ℤ, ∀ y : ℝ, psiBar (y + m) = psiBar y := by
    intro m
    induction m using Int.induction_on with
    | zero => intro y; simp
    | succ k ih =>
        intro y
        have hc : (y : ℝ) + (((k : ℤ) + 1 : ℤ) : ℝ) = (y + ((k : ℤ) : ℝ)) + 1 := by
          push_cast; ring
        rw [hc, psiBar_periodic]
        exact ih y
    | pred k ih =>
        intro y
        have hc : (y + ((-(k : ℤ) - 1 : ℤ) : ℝ)) + 1 = y + ((-(k : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        have hp := psiBar_periodic (y + ((-(k : ℤ) - 1 : ℤ) : ℝ))
        rw [hc] at hp
        rw [← hp]
        exact ih y
  have h := key (⌊x⌋) (x - ⌊x⌋)
  have he : x - ((⌊x⌋ : ℤ) : ℝ) + ((⌊x⌋ : ℤ) : ℝ) = x := by ring
  rw [he] at h
  exact h

/-- **Problem 19(e) (4th ed.).**  `∫₀^{1/2} φ₂ = ∫₀¹ φ₂ = 0`, and
`ψ̄(x) = ∫₀ˣ ψ₂(t) dt` satisfies `ψ̄ ≥ 0` on `[0, ½]`, `ψ̄ ≤ 0` on `[½, 1]`, and
`ψ̄(n) = 0` for every integer `n`. -/
theorem problem19_e :
    ((∫ x in (0 : ℝ)..(1 / 2 : ℝ), phi 2 x) = 0 ∧ (∫ x in (0 : ℝ)..(1 : ℝ), phi 2 x) = 0) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 0 ≤ psiBar x) ∧
    (∀ x : ℝ, 1 / 2 ≤ x → x ≤ 1 → psiBar x ≤ 0) ∧
    (∀ n : ℤ, psiBar n = 0) := by
  refine ⟨Spivak.Chapter27.problem19_e_integrals, ?_, ?_, ?_⟩
  · intro x hx0 hx1
    rw [psiBar_eq hx0 (by linarith)]
    nlinarith [mul_nonneg hx0 (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * x)
      (by linarith : (0:ℝ) ≤ 1 - x))]
  · intro x hx0 hx1
    rw [psiBar_eq (by linarith) hx1]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ x)
      (by linarith : (0:ℝ) ≤ 2 * x - 1)) (by linarith : (0:ℝ) ≤ 1 - x)]
  · intro n
    rw [psiBar_fract]
    have : ((n : ℝ) - ⌊(n : ℝ)⌋) = 0 := by simp
    rw [this, psiBar_eq le_rfl (by norm_num)]
    norm_num

/-- `ψ̄` is measurable (it is `x ↦ P(x − ⌊x⌋)` for the polynomial `P(u) = u³/3 − u²/2 + u/6`). -/
theorem measurable_psiBar : Measurable psiBar := by
  have he : psiBar = fun x : ℝ =>
      (x - ⌊x⌋) ^ 3 / 3 - (x - ⌊x⌋) ^ 2 / 2 + (x - ⌊x⌋) / 6 := by
    funext x
    rw [psiBar_fract x]
    refine psiBar_eq ?_ ?_
    · linarith [Int.floor_le x]
    · linarith [Int.lt_floor_add_one x]
  rw [he]
  have hfl : Measurable fun t : ℝ => ((⌊t⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp Int.measurable_floor
  have h : Measurable fun t : ℝ => t - (⌊t⌋ : ℝ) := measurable_id.sub hfl
  exact ((h.pow_const 3).div_const 3 |>.sub ((h.pow_const 2).div_const 2)).add (h.div_const 6)

theorem abs_psiBar_le (x : ℝ) : |psiBar x| ≤ 1 := by
  rw [psiBar_fract x]
  have h0 : (0 : ℝ) ≤ x - ⌊x⌋ := by linarith [Int.floor_le x]
  have h1 : x - (⌊x⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one x]
  rw [psiBar_eq h0 h1, abs_le]
  constructor <;> nlinarith [h0, h1, sq_nonneg (x - (⌊x⌋ : ℝ))]

theorem psiBar_intervalIntegrable (a b : ℝ) : IntervalIntegrable psiBar volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
  · exact (measure_Ioc_lt_top).ne
  · exact measurable_psiBar.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      simpa [Real.norm_eq_abs] using abs_psiBar_le t

/-- On `[0, 1]`, `ψ̄̄(x) = x⁴/12 − x³/6 + x²/12 = x²(x − 1)²/12`. -/
theorem psiBarBar_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    psiBarBar x = x ^ 4 / 12 - x ^ 3 / 6 + x ^ 2 / 12 := by
  have hcongr : (∫ t in (0 : ℝ)..x, psiBar t) =
      ∫ t in (0 : ℝ)..x, (t ^ 3 / 3 - t ^ 2 / 2 + t / 6) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx0, mem_Icc] at ht
    exact psiBar_eq ht.1 (ht.2.trans hx1)
  rw [psiBarBar, hcongr]
  have hderiv : ∀ y : ℝ, HasDerivAt (fun u : ℝ => u ^ 4 / 12 - u ^ 3 / 6 + u ^ 2 / 12)
      (y ^ 3 / 3 - y ^ 2 / 2 + y / 6) y := by
    intro y
    have h1 : HasDerivAt (fun u : ℝ => u ^ 4 / 12) (4 * y ^ 3 / 12) y := by
      simpa using (hasDerivAt_pow 4 y).div_const 12
    have h2 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (3 * y ^ 2 / 6) y := by
      simpa using (hasDerivAt_pow 3 y).div_const 6
    have h3 : HasDerivAt (fun u : ℝ => u ^ 2 / 12) (2 * y / 12) y := by
      simpa using (hasDerivAt_pow 2 y).div_const 12
    have h := (h1.sub h2).add h3
    have he : 4 * y ^ 3 / 12 - 3 * y ^ 2 / 6 + 2 * y / 12 = y ^ 3 / 3 - y ^ 2 / 2 + y / 6 := by
      ring
    rwa [he] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    ((by fun_prop : Continuous fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + t / 6).intervalIntegrable _ _)]
  norm_num

/-- `ψ̄̄` also has period `1` (because `ψ̄̄(1) = 0`). -/
theorem psiBarBar_periodic (x : ℝ) : psiBarBar (x + 1) = psiBarBar x := by
  have hsplit : psiBarBar (x + 1) = (∫ t in (0 : ℝ)..(1 : ℝ), psiBar t) +
      ∫ t in (1 : ℝ)..(x + 1), psiBar t := by
    rw [psiBarBar]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (psiBar_intervalIntegrable 0 1) (psiBar_intervalIntegrable 1 (x + 1))).symm
  have hzero : (∫ t in (0 : ℝ)..(1 : ℝ), psiBar t) = 0 := by
    have := psiBarBar_eq (x := 1) (by norm_num) le_rfl
    rw [psiBarBar] at this
    rw [this]; norm_num
  have hshift : (∫ t in (1 : ℝ)..(x + 1), psiBar t) = ∫ t in (0 : ℝ)..x, psiBar t := by
    have := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := x)
      (f := psiBar) (d := (1 : ℝ))
    rw [zero_add] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => (psiBar_periodic t)
  rw [hsplit, hzero, hshift, zero_add, psiBarBar]

theorem psiBarBar_fract (x : ℝ) : psiBarBar x = psiBarBar (x - ⌊x⌋) := by
  have key : ∀ m : ℤ, ∀ y : ℝ, psiBarBar (y + m) = psiBarBar y := by
    intro m
    induction m using Int.induction_on with
    | zero => intro y; simp
    | succ k ih =>
        intro y
        have hc : (y : ℝ) + (((k : ℤ) + 1 : ℤ) : ℝ) = (y + ((k : ℤ) : ℝ)) + 1 := by
          push_cast; ring
        rw [hc, psiBarBar_periodic]
        exact ih y
    | pred k ih =>
        intro y
        have hc : (y + ((-(k : ℤ) - 1 : ℤ) : ℝ)) + 1 = y + ((-(k : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        have hp := psiBarBar_periodic (y + ((-(k : ℤ) - 1 : ℤ) : ℝ))
        rw [hc] at hp
        rw [← hp]
        exact ih y
  have h := key (⌊x⌋) (x - ⌊x⌋)
  have he : x - ((⌊x⌋ : ℤ) : ℝ) + ((⌊x⌋ : ℤ) : ℝ) = x := by ring
  rw [he] at h
  exact h

/-- **Problem 19(f) (4th ed.), new.**  `ψ̄(x) = −ψ̄(1 − x)`, and hence
`ψ̄̄(x) = ∫₀ˣ ψ̄(t) dt ≥ 0` on `[0, 1]` and therefore everywhere, with `ψ̄̄(n) = 0` for
every integer `n`. -/
theorem problem19_f :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → psiBar x = -psiBar (1 - x)) ∧
    (∀ x : ℝ, 0 ≤ psiBarBar x) ∧
    (∀ n : ℤ, psiBarBar n = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hx1
    rw [psiBar_eq hx0 hx1, psiBar_eq (by linarith) (by linarith)]
    ring
  · intro x
    rw [psiBarBar_fract x]
    have h0 : (0 : ℝ) ≤ x - ⌊x⌋ := by linarith [Int.floor_le x]
    have h1 : x - (⌊x⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one x]
    rw [psiBarBar_eq h0 h1]
    nlinarith [sq_nonneg ((x - (⌊x⌋ : ℝ)) * (x - (⌊x⌋ : ℝ) - 1))]
  · intro n
    rw [psiBarBar_fract]
    have : ((n : ℝ) - ⌊(n : ℝ)⌋) = 0 := by simp
    rw [this, psiBarBar_eq le_rfl (by norm_num)]
    norm_num

/-- **Problem 19(g) (4th ed.).**  `∫ₙ^∞ ψ₂(t)/(2t²) dt > 0` (the 3rd edition's 19(e),
second half). -/
theorem problem19_g {n : ℕ} (hn : 1 ≤ n) : 0 < tailInt n :=
  Spivak.Chapter27.problem19_e_pos hn

/-- **Problem 19(h) (4th ed.).**  The maximum of `|φ₂|` on `[0, 1]` is `1/6`, and
`0 < ∫ₙ^∞ ψ₂(t)/(2t²) dt < 1/(12n)`.  (The 3rd edition's 19(f) only claimed
`|∫ₙ^∞| < 1/(12n)`.) -/
theorem problem19_h :
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, |phi 2 x| ≤ 1 / 6) ∧ |phi 2 0| = 1 / 6) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < tailInt n ∧ tailInt n < 1 / (12 * (n : ℝ)) := by
  refine ⟨Spivak.Chapter27.problem19_f.1, fun n hn => ⟨tail_pos hn, tail_lt hn⟩⟩

/-- **Problem 19(i) (4th ed.).**  Stirling's Formula (the 3rd edition's 19(g)). -/
theorem problem19_i {n : ℕ} (hn : 1 ≤ n) :
    √(2 * Real.pi) * (√(n : ℝ) * (n : ℝ) ^ n) * Real.exp (-(n : ℝ)) < (n.factorial : ℝ) ∧
    (n.factorial : ℝ) <
      √(2 * Real.pi) * (√(n : ℝ) * (n : ℝ) ^ n) * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) :=
  Spivak.Chapter27.problem19_g hn

end

end Chapter27
end Fourth
end Spivak
