# Chapter 6 (Continuous Functions): 4th edition vs 3rd edition

4th ed. pp. 115–121 (PDF pp. 129–135). 3rd ed. pp. 113–119 (PDF pp. 125–131).
Lean names without a prefix are in `Spivak.Chapter06` (files `SpivakCalculus/Chapter06.lean`,
`Chapter06Problems.lean`, `Chapter06ProblemsB.lean`, `Chapter06Audit.lean`). Names prefixed
`Fourth.` are in `Spivak.Fourth.Chapter06` (`SpivakCalculus/Fourth/Chapter06.lean`).

## Text

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Figure 2 (now split into panels (a), (b), (c)) | Figure 2 | figure relabelled only | — |
| Definition of continuity at `a` | same | identical | `ContinuousAtPoint`, `continuousAtPoint_iff` |
| Examples: `x sin 1/x`, `sin 1/x`, `x`·(rational indicator), `c, x, x²` | same | identical | covered by the existing Chapter 5/6 files |
| Thomae example: "In Chapter 5 we showed that lim f(x) = 0 for all a (**actually, only for 0 < a < 1, but you can easily see that this is true for all a**)" | same without the parenthetical | changed (parenthetical added) | `problem16_c` (limit `0` at *every* `x`, which is the new remark) |
| Theorem 1 (sums, products, `1/g`) | Theorem 1 | identical | `theorem1_add`, `theorem1_mul`, `theorem1_div` |
| Theorem 2 (composition) | Theorem 2 | identical | `theorem2` |
| "continuous on **R** = (−∞, ∞)" if continuous at every `x` (with a reference to p. 57), and "we also often simply say that a function is continuous if it is continuous at `x` for all `x` in its domain" | not present | new definitions (terminology only) | expressed in all files as `∀ x, ContinuousAtPoint f x` |
| Continuity on `[a, b]` (one-sided at the ends) | same | identical | `ContinuousOnIccS`, `continuousOnIccS_of`, `continuousOnIcc_of_S` (Audit) |
| Theorem 3: now "`f(x) > 0` for all `x` in some interval containing `a`; more precisely, there is `δ > 0` …"; **new proof** with `ε = ½ f(a)` and new Figure 5, giving `f(x) > ½ f(a)`; negative case `ε = −½ f(a)` | Theorem 3, proof with `ε = f(a)` (no figure) | changed (statement reworded, proof and figure new) | `theorem3`, `theorem3'` (3rd-ed. statement); `Fourth.theorem3` (`f(x) > ½f(a)`), `Fourth.theorem3_neg` (`f(x) < ½f(a)`), `Fourth.theorem3_interval` (interval formulation) |

## Problems

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `problem1_i`, `problem1_i_cont` |
| 1(ii) | 1(ii) | identical | `problem1_ii` |
| 1(iii) | 1(iii) | identical | `problem1_iii` |
| 1(iv) | 1(iv) | identical | `problem1_iv` |
| 2 | 2 | identical | `problem2_floor`, `problem2_frac`, `problem2_sqrt_frac`, `problem2_floor_add_sqrt`, `problem2_floor_inv`, `problem2_floor_inv_zero`, `problem2_inv_floor_inv`, `problem2_inv_floor_inv_zero`, `problem2_digit1`, `problem2_digit2`, `problem2_count7`, `problem2_inf7`, `problem2_cut7`, `problem2_first1` |
| 3(a) | 3(a) | identical | `problem3_a` |
| 3(b) | 3(b) | identical | `problem3_b` |
| 3(c) | 3(c) | identical | `problem3_c` |
| 4 | 4 | identical | `problem4_abs`, `problem4_abs_continuous`, `problem4_not_continuous` |
| 5 | 5 | identical | `problem5_continuous`, `problem5_not_continuous` |
| 6(a) | 6(a) | identical | `problem6_a` |
| 6(b) | 6(b) | identical | `problem6_b` |
| 7 | 7 | identical | `problem7` |
| 8 | 8 | identical | `problem8` |
| 9(a) | 9(a) | changed in wording only ("Suppose `f` is *defined at `a`* but is not continuous at `a`"); for total functions `ℝ → ℝ` the statement is the same | `problem9_a` |
| 9(b) | 9(b) | identical | `problem9_b` |
| 10(a) | 10(a) | identical | `problem10_a` |
| 10(b) | 10(b) | changed in wording only ("every function `f` continuous on **R**" for "every continuous `f`"); same statement | `problem10_b` |
| 10(c) | 10(c) | identical | `problem10_c_max`, `problem10_c_min` |
| 10(d) | 10(d) | identical | `problem10_d` |
| 11 | 11 | identical | `problem11` |
| 12(a) | 12(a) | identical | `problem12_a` |
| 12(b) | 12(b) | identical | `problem12_b` |
| 13(a) | 13(a) | identical | `problem13_a`, `problem13_a_spivak` |
| 13(b) | 13(b) | identical | `problem13_b` |
| 14(a) | 14(a) | identical | `problem14_a` |
| 14(b) | 14(b) | identical | `problem14_b`, `problem14_b_spivak` |
| **15** | — | **new** | `Fourth.problem15` |
| 16(a) | 15(a) | renumbered | `problem15_a`, `problem15_a_neg` |
| 16(b) | 15(b) | renumbered | `problem15_b`, `problem15_b_neg` |
| 17(a) | 16(a) | renumbered | `problem16_a` |
| 17(b) | 16(b) | renumbered | `problem16_b` |
| 17(c) | 16(c) | renumbered | `problem16_c`, `thomae_rat`, `thomae_irrat` |
| 17(d) | 16(d) | renumbered | `problem16_d` |
| 17(e) | 16(e) | renumbered | `problem16_e`, `problem16_e_countable` |

## Summary

- Problems: 17 (4th) vs 16 (3rd). Identical (same number): 14 problems, with 2 wording-only
  changes (9(a), 10(b)) that leave the formal statement unchanged. Renumbered: 2 (3rd 15, 16 →
  4th 16, 17). New: 1 (Problem 15).
- Text: Theorem 3 restated with a new proof and figure (formalized in its sharper form); new
  parenthetical in the Thomae example (covered by `problem16_c`); new terminology "continuous on
  **R**".
- No corrections to Spivak were needed.
