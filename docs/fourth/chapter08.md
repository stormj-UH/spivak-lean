# Chapter 8 (Least Upper Bounds) and its Appendix (Uniform Continuity): 4th edition vs 3rd edition

4th ed. pp. 133–146, appendix pp. 144–146 (PDF pp. 147–160). 3rd ed. pp. 131–144, appendix
pp. 142–144 (PDF pp. 143–156).
Lean names without a prefix are in `Spivak.Chapter08` (files `SpivakCalculus/Chapter08.lean`,
`Chapter08Problems.lean`, `Chapter08ProblemsB.lean`, `Chapter08Audit.lean`). Names prefixed
`Fourth.` are in `Spivak.Fourth.Chapter08` (`SpivakCalculus/Fourth/Chapter08.lean`).

## Text

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Definitions: bounded above, upper bound, least upper bound, sup; bounded below, glb, inf | same | identical | `IsUpperBd`, `IsLUB'`, `lub_unique`, `glb_exists` |
| (P13) least upper bound property | same | identical | `P13` |
| Rational counterexample `x² < 2` | same | identical | `exists_sqrt_two`, `sqrt_two_isLUB` |
| Theorem 7-1 (proof cites "Problem 6-16", formerly "6-15") | Theorem 7-1 | identical (cross-reference renumbered) | `hard_theorem_1`, `Chapter07.theorem1` |
| Theorem 1 (local boundedness) and the one-sided remarks | same | identical | `theorem1`, `theorem1_bounded`, `theorem1_right`, `theorem1_left` |
| Theorem 7-2 | same | identical | `hard_theorem_2`, `Chapter07.theorem2` |
| Theorem 7-3 | same | identical | `hard_theorem_3`, `Chapter07.theorem3` |
| Theorem 2 (**N** not bounded above); reference [14] (formerly [17]) of the Suggested Reading; "Archimedean" spelling | same | identical (bibliographic reference renumbered) | `theorem2`, `nat_not_bddAbove`, `archimedean'` |
| Theorem 3 (`1/n < ε`) | same | identical | `theorem3` |
| Appendix: definition of uniform continuity | same | identical | `UniformlyContinuousOn'` |
| Appendix: Lemma | same | identical | `appendix_lemma` |
| Appendix: Theorem 1 | same | identical statement; the proof's typo "`f` is ε-good on `[a, a + δ₀]`, so `a + δ₀` is in `A`" is corrected to "`[a, α + δ₀]`, so `α + δ₀`", and "if `|b − y| < δ₀`" becomes "if `b − δ₀ < y < b`" | `EpsGood`, `appendix_theorem1`, `appendix_theorem1_S` |

## Problems

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `problem1_i` |
| 1(ii) | 1(ii) | identical | `problem1_ii` |
| 1(iii) | 1(iii) | identical | `problem1_iii` |
| 1(iv) | 1(iv) | identical | `problem1_iv` |
| 1(v) | 1(v) | identical | `problem1_v` |
| 1(vi) | 1(vi) | identical | `problem1_vi` |
| 1(vii) | 1(vii) | identical | `problem1_vii` |
| 1(viii) | 1(viii) | identical | `problem1_viii` |
| 2(a), (b) | 2(a), (b) | identical | `problem2_a`, `problem2_b` |
| 3(a) | 3(a) | identical (refers to "Theorem 7-1" instead of "Theorem 1") | `problem3_a`, `problem3_a_no_second`, `smallest_zero`, `largest_zero`, `problem3_a_S` |
| 3(b) | 3(b) | identical (same reference change) | `problem3_b`, `problem3_b_example`, `problem3_b_locates` |
| 4(a), (b) | 4(a), (b) | identical | `problem4_a`, `problem4_b`, `problem4_a_S`, `problem4_b_S` |
| 5(a)–(d) | 5(a)–(d) | identical | `problem5_a`, `problem5_b`, `problem5_c`, `problem5_d` |
| 6(a)–(c) | 6(a)–(c) | identical | `Dense'`, `problem6_a`, `problem6_b`, `problem6_c`, `problem6_c_strict` |
| 7 | 7 | identical (the closing "point of information" now cites reference [7] of the Suggested Reading) | `problem7` |
| 8(a)–(c) | 8(a)–(c) | identical ((b) now cites "Problem 6-17", formerly 6-16) | `problem8_a`, `problem8_b`, `problem8_c` |
| 9 | 9 | identical | `IsSupNorm`, `problem9_a`, `problem9_b`, `problem9_c` |
| 10 | 10 | identical | `problem10` |
| 11(a)–(d) | 11(a)–(d) | identical | `problem11_a`, `problem11_b`, `problem11_c`, `problem11_d`, `problem11_d_instance` |
| 12(a), (b) | 12(a), (b) | identical | `problem12` |
| 13 | 13 | identical | `problem13` |
| 14(a), (b) | 14(a), (b) | identical | `problem14_a`, `problem14_b` |
| 15 | 15 | identical ("let `I₁` be the interval on which `f` changes sign") | `bisection`, `problem15`, `problem15_S` |
| 16 | 16 | identical | `problem16`, `problem16_S` |
| 17(a), (b) | 17(a), (b) | identical | `problem17_a`, `problem17_b` |
| 18(a)–(d) | 18(a)–(d) | identical | `AlmostUpperBound`, `AlmostLowerBound`, `problem18_a_i` … `problem18_a_viii`, `problem18_b`, `problem18_c`, `problem18_d` |
| 19(a)–(d) | 19(a)–(d) | identical | `problem19_a`, `problem19_b`, `problem19_c`, `problem19_d` |
| 20 (preamble) "Clearly, `f(a) ≥ f(b)`." | — | **changed** (new assertion) | `Fourth.problem20_clearly` |
| 20(a) Suppose `f(a) > f(b)`: the point where `f` takes on its maximum on `[a, b]` must be `a` | 20(a) `f(x) ≤ f(b)` for `x ∈ (a, b)` | **changed** | `Fourth.problem20_a`, `Fourth.problem20_a_exists` (helper `Fourth.shadow_not_max`) |
| 20(b) this leads to a contradiction, so `f(a) = f(b)` | 20(b) `f(a) ≤ f(b)`; 20(c) `f(a) = f(b)` | **changed** (3rd-ed. (b), (c) merged into a new (b)); star removed (3rd `*20`, 4th `20`) | `Fourth.problem20_b_false`, `Fourth.problem20_b`; the 3rd-ed. parts remain `problem20` |

## Appendix problems

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(a) | 1(a) | identical | `appendix_problem1_a`, `uc_rpow`, `rpow_sub_le` |
| 1(b) | 1(b) | identical | `appendix_problem1` |
| 1(c) | 1(c) | identical | `appendix_problem1_c` |
| 2(a)–(d) | 2(a)–(d) | identical | `appendix_problem2_a`, `appendix_problem2_b`, `appendix_problem2_c`, `appendix_problem2_d` |
| 3 | 3 | identical (now cites "page 142", formerly 140) | `appendix_problem3`, `appendix_problem3_S` |
| 4 | 4 | identical | `appendix_problem4`, `appendix_problem4_S` |

## Summary

- Chapter problems: 20 in both editions. Identical: 19 (1–19; only cross-references to renumbered
  problems/pages changed). Renumbered: 0. Changed: 1 (Problem 20, the Rising Sun Lemma, restructured
  into "clearly `f(a) ≥ f(b)`", (a) and (b)). New: 0.
- Appendix problems: 4, all identical.
- Text: unchanged apart from cross-references and a corrected typo (`a + δ₀` → `α + δ₀`) in the
  proof of Appendix Theorem 1, whose statement is unchanged.
- No corrections to Spivak were needed.
