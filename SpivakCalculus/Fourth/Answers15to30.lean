/-
# Spivak, *Calculus*, 4th edition: audit of the answer section, Chapters 15–30

The 4th edition's "Answers to Selected Problems" (book pp. 643–662, PDF pp. 657–676) answers
problems from Chapters 15, 18, 19, 20, 22, 23, 24, 25 and 27 only (none from 16, 17, 21, 26,
28, 29, 30, nor from the Appendix to Chapter 19).  Every answered part was checked against
the Lean (3rd-edition names, via the concordances `docs/fourth/chapterNN.md`).

This file records what the existing Lean does not already record:

* **new errors** in the 4th edition's answers
  (`answer18_1_xi_printed_false`, `answer19_6_ix_printed_false`, `answer18_9_a`);
* **errors present in both editions** that the 3rd-edition audit did not record
  (`answer18_8_e_printed_false`, `answer20_3_iii_printed_false`);
* **3rd-edition errors that survive** into the 4th (`answer19_21_c`, `answer20_7_iii`);
* the mislabelled answer to 27-3 (`answer27_3`);
* an answer with no previous Lean counterpart (`answer18_10_b`, the `a, b < −1` branch).
-/
import SpivakCalculus.Chapter18Problems
import SpivakCalculus.Chapter19ProblemsB
import SpivakCalculus.Chapter20Problems
import SpivakCalculus.Chapter27Audit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth

open Set Real
open Spivak.Chapter09 Spivak.Chapter13 Spivak.Chapter19

noncomputable section

/-! ## Chapter 18 -/

/-- The value printed in the 4th edition's answer to 18-1(xi) for the derivative of
`sin(x^{sin(x^{sin x})})`. -/
def answer18_1_xi_printed (x : ℝ) : ℝ :=
  Real.cos (x ^ Real.sin (x ^ Real.sin x)) *
    (x ^ Real.sin (x ^ Real.sin x) *
      (Real.cos (x ^ Real.sin x) * (x ^ Real.sin x * (Real.cos x * Real.log x +
        Real.cos x / x)) * Real.log x + Real.sin (x ^ Real.sin x) / x))

/-- For `1 < x < π/2` and `0 < s < 1`: `1 < x^s < x`. -/
theorem rpow_between {x s : ℝ} (hx : 1 < x) (hs0 : 0 < s) (hs1 : s < 1) :
    1 < x ^ s ∧ x ^ s < x := by
  refine ⟨Real.one_lt_rpow hx hs0, ?_⟩
  have := Real.rpow_lt_rpow_of_exponent_lt hx hs1
  rwa [Real.rpow_one] at this

/-- `0 < sin y < 1` and `0 < cos y` for `0 < y < π/2`. -/
theorem sin_cos_facts {y : ℝ} (h0 : 0 < y) (h1 : y < π / 2) :
    0 < Real.sin y ∧ Real.sin y < 1 ∧ 0 < Real.cos y := by
  have hpi := Real.pi_pos
  refine ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith), ?_,
    Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩⟩
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
  rwa [Real.sin_pi_div_two] at this

/-- **18-1(xi)** (new in the 4th edition): `f(x) = sin(x^{sin(x^{sin x})})`.
**Correction to Spivak (4th ed., answer section):** p. 646 prints the innermost factor as
`{cos x · log x + cos x/x}`; since `(x^{sin x})′ = x^{sin x}(cos x · log x + sin x/x)`, it must
be `{cos x · log x + sin x/x}` (as in `Chapter18.problem1_v_sin_reading`, which is
`Fourth.Chapter18.problem1_xi`).  The printed expression is not the derivative: at `x = 3/2`
it differs from the true derivative by
`cos(g)·g·cos(h)·h·log x·(cos x − sin x)/x ≠ 0` (`h = x^{sin x}`, `g = x^{sin h}`). -/
theorem answer18_1_xi_printed_false :
    ¬ HasDerivAtPoint (fun x => Real.sin (x ^ Real.sin (x ^ Real.sin x))) (3 / 2)
      (answer18_1_xi_printed (3 / 2)) := by
  intro hp
  have ht := Spivak.Chapter18.problem1_v_sin_reading (x := 3 / 2) (by norm_num)
  have E := deriv_unique hp ht
  unfold answer18_1_xi_printed at E
  set x : ℝ := 3 / 2 with hxdef
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hx1 : 1 < x := by norm_num [hxdef]
  have hxpi : x < π / 2 := by rw [hxdef]; linarith
  obtain ⟨hs0, hs1, hcx⟩ := sin_cos_facts (by linarith) hxpi
  obtain ⟨hh1, hhx⟩ := rpow_between hx1 hs0 hs1
  set h := x ^ Real.sin x with hhdef
  obtain ⟨hsh0, hsh1, hch⟩ := sin_cos_facts (y := h) (by linarith) (lt_trans hhx hxpi)
  obtain ⟨hg1, hgx⟩ := rpow_between hx1 hsh0 hsh1
  set g := x ^ Real.sin h with hgdef
  obtain ⟨-, -, hcg⟩ := sin_cos_facts (y := g) (by linarith) (lt_trans hgx hxpi)
  have hlog : 0 < Real.log x := Real.log_pos hx1
  -- `sin x > cos x`, since `π/4 < x < π/2`
  have hsc : Real.cos x < Real.sin x := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hxpi.le (by linarith)
  have hxpos : (0 : ℝ) < x := by linarith
  have hdiff : Real.cos x / x - Real.sin x / x < 0 := by
    rw [← sub_div]; exact div_neg_of_neg_of_pos (by linarith) hxpos
  have hprod : Real.cos g * g * Real.cos h * h * Real.log x *
      (Real.cos x / x - Real.sin x / x) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hdiff
  have hzero : Real.cos g * g * Real.cos h * h * Real.log x *
      (Real.cos x / x - Real.sin x / x) = 0 := by
    linear_combination E
  linarith

/-- **18-8(e)** (3rd ed. 7(e)): `sinh′ = cosh`.
**Correction to Spivak (4th ed., answer section):** p. 647 (as p. 637 of the 3rd edition)
begins "Since `sinh x = (eˣ + e⁻ˣ)/2`, we have `sinh′(x) = (eˣ − e⁻ˣ)/2 = cosh x`": the two
formulas are interchanged — `sinh x = (eˣ − e⁻ˣ)/2`, and its derivative `(eˣ + e⁻ˣ)/2` is
`cosh x`.  The conclusion is `Chapter18.problem7_e`; the printed formula for `sinh` already
fails at `0`. -/
theorem answer18_8_e_printed_false :
    (∀ x, HasDerivAtPoint Real.sinh x (Real.cosh x)) ∧
      ¬ ∀ x : ℝ, Real.sinh x = (Real.exp x + Real.exp (-x)) / 2 := by
  refine ⟨Spivak.Chapter18.problem7_e, fun h => ?_⟩
  have := h 0
  simp at this

/-- **18-9(a)** (3rd ed. 8(a)): if `y = cosh⁻¹ x` then `y ≥ 0` and `sinh y = √(x² − 1)`
(`Chapter18.problem8_a`).
**Correction to Spivak (4th ed., answer section):** p. 647 justifies `cosh y = √(1 + sinh² y)`
"by Problem 7(a)"; after the renumbering the identity `cosh² − sinh² = 1` is 4th-edition
Problem **8(a)** (4th-ed. 7 is the definition/graph problem).  The 4th edition does fix the
3rd edition's "then `x ≥ 0`" to "then `y ≥ 0`". -/
theorem answer18_9_a {x y : ℝ} (hy : 0 ≤ y) (h : Real.cosh y = x) :
    Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := by
  rw [Real.cosh_sq, Real.sinh_sq]; ring

/-- **18-10(b)**, second integral, the branch `a, b < −1`, in the logarithmic form the
4th edition prints (the 3rd edition gave only the `a, b > 1` branch):
`∫ₐᵇ dx/√(x² − 1) = −log(−b + √(b² − 1)) + log(−a + √(a² − 1))`.  It agrees with the book. -/
theorem answer18_10_b {a b : ℝ} (ha : a < -1) (hb : b < -1) :
    integral (fun x => 1 / Real.sqrt (x ^ 2 - 1)) a b =
      -Real.log (-b + Real.sqrt (b ^ 2 - 1)) + Real.log (-a + Real.sqrt (a ^ 2 - 1)) := by
  rw [Spivak.Chapter18.problem9_b_ii' ha hb]
  simp only [Spivak.Chapter18.arcoshS, neg_sq]
  ring

/-! ## Chapter 19 -/

/-- The primitive printed in the 4th edition's answer to 19-6(ix). -/
def answer19_6_ix_printed (x : ℝ) : ℝ :=
  -(1 / (x ^ 2 + x + 1)) - √3 * (x + 1 / 2) / (4 * (x ^ 2 + x + 1))
    - 4 * √3 / 9 * arctan (2 / √3 * (x + 1 / 2))

/-- **19-6(ix)**: `∫ 2x/(x² + x + 1)² dx`.
**Correction to Spivak (4th ed., answer section):** the 4th edition removes the 3rd
edition's spurious logarithm (see `Chapter19.problem6_ix`) but its new answer (p. 655),
`−1/(x²+x+1) − √3(x + ½)/(4(x²+x+1)) − (4√3/9) arctan((2/√3)(x + ½))`, is still wrong: in
`−(8√3/9)[u/(2(u²+1)) + ½∫du/(u²+1)]` with `u = (2/√3)(x + ½)`, `u²+1 = (4/3)(x²+x+1)`, the
first term is `−(2/3)(x + ½)/(x²+x+1)`, not `−(√3/4)(x + ½)/(x²+x+1)` (the factor `8√3/9` was
dropped).  The correct primitive is
`−1/(x²+x+1) − (2x+1)/(3(x²+x+1)) − (4√3/9) arctan(…) = −(2x+4)/(3(x²+x+1)) − …`
(`Chapter19.problem6_ix`).  The printed function differs from it by
`(2/3 − √3/4)(x + ½)/(x²+x+1)`, which is not constant, so it is not a primitive. -/
theorem answer19_6_ix_printed_false :
    ¬ Primitive answer19_6_ix_printed (fun x => 2 * x / (x ^ 2 + x + 1) ^ 2) univ := by
  intro hp
  have ht := Spivak.Chapter19.problem6_ix
  have h3 : (0:ℝ) < √3 := by positivity
  have h3sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- the difference `printed − correct` is `c · (x + ½)/(x² + x + 1)`
  set c : ℝ := 2 / 3 - √3 / 4 with hc
  have hdiff : ∀ x : ℝ, answer19_6_ix_printed x -
      (-(2 * x + 4) / (3 * (x ^ 2 + x + 1)) - 4 / 3 / √3 * arctan ((2 * x + 1) / √3)) =
      c * ((x + 1 / 2) / (x ^ 2 + x + 1)) := by
    intro x
    have hq : x ^ 2 + x + 1 ≠ 0 := (Spivak.Chapter19.p19_q_pos x).ne'
    have harg : 2 / √3 * (x + 1 / 2) = (2 * x + 1) / √3 := by field_simp
    have hco : 4 * √3 / 9 = 4 / 3 / √3 := by field_simp; nlinarith [h3sq]
    unfold answer19_6_ix_printed
    rw [harg, hco, hc]
    field_simp
    ring
  -- derivative of the difference at `0`
  have hd1 := Bridge.to_hasDerivAt (hp 0 (mem_univ _))
  have hd2 := Bridge.to_hasDerivAt (ht 0 (mem_univ _))
  have hsub := hd1.sub hd2
  have hfun : (fun x => answer19_6_ix_printed x -
      (-(2 * x + 4) / (3 * (x ^ 2 + x + 1)) - 4 / 3 / √3 * arctan ((2 * x + 1) / √3))) =
      fun x => c * ((x + 1 / 2) / (x ^ 2 + x + 1)) := funext hdiff
  have hsub' : HasDerivAt (fun x => c * ((x + 1 / 2) / (x ^ 2 + x + 1))) 0 0 := by
    have := hsub
    simp only [sub_self] at this
    rw [show (fun x => answer19_6_ix_printed x -
      (-(2 * x + 4) / (3 * (x ^ 2 + x + 1)) - 4 / 3 / √3 * arctan ((2 * x + 1) / √3))) =
      (answer19_6_ix_printed - fun x =>
        (-(2 * x + 4) / (3 * (x ^ 2 + x + 1)) - 4 / 3 / √3 * arctan ((2 * x + 1) / √3)))
      from rfl, ← hfun] at *
    exact this
  have hq : HasDerivAt (fun x : ℝ => (x + 1 / 2) / (x ^ 2 + x + 1))
      ((1 * ((0:ℝ) ^ 2 + 0 + 1) - (0 + 1 / 2) * (2 * 0 + 1)) / ((0:ℝ) ^ 2 + 0 + 1) ^ 2) 0 := by
    have hn : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 0 := (hasDerivAt_id' 0).add_const _
    have hd : HasDerivAt (fun x : ℝ => x ^ 2 + x + 1) (2 * 0 + 1) 0 := by
      have := ((hasDerivAt_pow 2 (0:ℝ)).add (hasDerivAt_id' 0)).add_const 1
      simpa using this
    exact hn.div hd (by norm_num)
  have hcq := hq.const_mul c
  have := hsub'.unique hcq
  norm_num at this
  -- so `c = 0`, i.e. `√3 = 8/3`, which is false
  have : √3 = 8 / 3 := by rw [hc] at this; linarith
  nlinarith [h3sq]

/-- **19-21(c)** (3rd ed. 20(c)): the reduction formula
`∫dx/(1+x²)ⁿ = x/(2(n−1)(1+x²)ⁿ⁻¹) + (2n−3)/(2(n−1)) ∫dx/(1+x²)ⁿ⁻¹` (third component of
`Chapter19.problem20`).
**Correction to Spivak (4th ed., answer section):** the 3rd edition's sign error survives:
p. 657 of the 4th edition still prints `− (2n−3)/(2(n−1)) ∫dx/(x²+1)ⁿ⁻¹` at the end of the
first derivation; the sign must be `+` (as in the second derivation on the same page). -/
theorem answer19_21_c (m : ℕ) (G : ℝ → ℝ)
    (hG : Primitive G (fun x => 1 / (x ^ 2 + 1) ^ (m + 1)) univ) :
    Primitive (fun x => 1 / (2 * (m : ℝ) + 2) * (x / (x ^ 2 + 1) ^ (m + 1))
        + (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) * G x) (fun x => 1 / (x ^ 2 + 1) ^ (m + 2)) univ :=
  (Spivak.Chapter19.problem20 m).2.2 G hG

/-! ## Chapter 20 -/

/-- **20-3(iii)**: `sin(1/2) = ∑_{i=0}^{8} (−1)ⁱ/(2²ⁱ⁺¹(2i+1)!)` to within `10⁻²⁰`
(`Chapter20.problem3_iii`).
**Correction to Spivak (4th ed., answer section):** p. 657 (like p. 647 of the 3rd edition)
prints the sum as `∑_{i=0}^{8} (−1)ⁱ/(2ⁱ(2i+1)!)`; the power of `2` must be `2²ⁱ⁺¹`, since the
terms are `(−1)ⁱ(½)²ⁱ⁺¹/(2i+1)!`.  The printed sum is about `0.92`, nowhere near
`sin(1/2) ≈ 0.48`.  (The error estimate printed with it, `1/(2²ⁿ⁺²(2n+2)!) < 10⁻²⁰` for
`n ≥ 8`, is right.) -/
theorem answer20_3_iii_printed_false :
    ¬ |Real.sin (1 / 2) - ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i / (2 ^ i * (2 * i + 1).factorial)| <
      1 / 10 ^ 20 := by
  intro h
  have hs : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt (by norm_num)
  have hsum : ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i / (2 ^ i * (2 * i + 1).factorial) > 9 / 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have := (abs_lt.mp h).1
  linarith

/-- **20-7(iii)** (3rd ed. 8(iii)): the Taylor coefficients of `f′` are `cᵢ = (i+1)a_{i+1}`
(`Chapter20.problem8_iii`).
**Correction to Spivak (4th ed., answer section):** the 3rd edition's index error survives:
p. 658 of the 4th edition still prints `cᵢ = (i + 1)aᵢ`. -/
theorem answer20_7_iii {F H : ℕ → ℝ → ℝ} (hF : Chapter20.DerivSeq F) (hH : Chapter20.DerivSeq H)
    (h0 : H 0 = F 1) (a : ℝ) (i : ℕ) :
    H i a / i.factorial = (i + 1) * (F (i + 1) a / (i + 1).factorial) :=
  Chapter20.problem8_iii hF hH h0 a i

/-! ## Chapter 27 -/

/-- **27-3(ii), (iii)**: `∑ n zⁿ/2ⁿ` has radius `2`; `∑ n! zⁿ/nⁿ` has radius `e`
(`Chapter27.problem3_iii`, `Chapter27.problem3_ii`), and not `∞`.
**Correction to Spivak (4th ed., answer section):** the 4th edition interchanges these two
series (now (ii) `∑ n zⁿ/2ⁿ`, (iii) `∑ n! zⁿ/nⁿ`), but its answer (p. 662) headed "(iii)"
computes `lim ⁿ√(n|z|ⁿ/2ⁿ) = |z|/2`, radius `2` — the answer to **(ii)**; the series actually
numbered (iii) gets no answer.  The 3rd edition's wrong answer (radius `∞` for
`∑ n! zⁿ/nⁿ`, which was also printed under "(iii)" although in the 3rd edition that series
is 3(ii)) is gone. -/
theorem answer27_3 :
    Chapter27.IsRadius (fun n : ℕ => (n : ℂ) / 2 ^ n) (ENNReal.ofReal 2) ∧
      Chapter27.IsRadius (fun n : ℕ => (n.factorial : ℂ) / (n : ℂ) ^ n)
        (ENNReal.ofReal (Real.exp 1)) ∧
      ¬ Chapter27.IsRadius (fun n : ℕ => (n.factorial : ℂ) / (n : ℂ) ^ n) ⊤ :=
  ⟨Chapter27.problem3_iii, Chapter27.problem3_ii, Chapter27.answer_3_iii_not_infinite⟩

end

end Fourth
end Spivak
