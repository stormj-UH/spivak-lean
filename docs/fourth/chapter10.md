# Chapter 10 (Differentiation): 4th edition vs 3rd edition

4th edition pp. 168–187 (PDF pp. 182–201); 3rd edition pp. 166–184.

## Text

The text has no new or changed definitions, theorems, proofs or examples. There is one
wording change:

* **Theorem 4** (p. 169) now reads "If `f` and `g` are differentiable at `a`, then
  `f · g` is *also differentiable at `a`*, and …". The 3rd edition leaves the
  differentiability of `f · g` implicit. `Chapter10.theorem4` already concludes
  `HasDerivAtPoint (f * g) a …`, so nothing needs to be added.

## Problems

Two new problems, 17 and 18, are inserted after 3rd-edition Problem 16. As a result, 3rd-ed
Problems 17–33 become 4th-ed Problems 19–35. Cross-references are updated to match: 4th 25
cites "Problem 24", 26(a) cites "Problem 24", and 33 cites "Problem 21". The star on
3rd-ed *27 (4th 29) is removed.

The misprint in the binomial form of 3rd-ed Problem 28, `C(n+k−1, k−1)`, is **corrected**
to `C(n+k−1, k)` in the 4th edition (Problem 30). The existing `Chapter10.problem28_binom`
proves exactly the 4th-edition formula, and `problem28_printed_false` refutes the old
misprint.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(viii) | 1(i)–(viii) | identical | `Chapter10.problem1_i` … `Chapter10.problem1_viii` |
| 2(i)–(xviii) | 2(i)–(xviii) | identical | `Chapter10.problem2_i` … `Chapter10.problem2_xviii` |
| 3 | 3 | identical | `Chapter10.problem3_tan`, `problem3_cot`, `problem3_sec`, `problem3_csc` |
| 4(i)–(iv) | 4(i)–(iv) | identical | `Chapter10.problem4_i` … `Chapter10.problem4_iv` |
| 5(i)–(iv) | 5(i)–(iv) | identical | `Chapter10.problem5` |
| 6(i)–(vi) | 6(i)–(vi) | identical | `Chapter10.problem6_i` … `Chapter10.problem6_vi` |
| 7(a) | 7(a) | identical | `Chapter10.problem7_a` |
| 7(b) | 7(b) | identical | `Chapter10.problem7_b` |
| 7(c) | 7(c) | identical | `Chapter10.problem7_c` |
| 8 | 8 | identical | `Chapter10.problem8` |
| 9 | 9 | identical | `Chapter10.problem9` |
| 10(i)–(iii) | 10(i)–(iii) | identical | `Chapter10.problem10_i`, `problem10_ii`, `problem10_iii` |
| 11 | 11 | identical | `Chapter10.problem11` |
| 12 | 12 | identical | `Chapter10.problem12` |
| 13(a) | 13(a) | identical | `Chapter10.problem13_a` |
| 13(b) | 13(b) | identical | `Chapter10.problem13_b` |
| 14 | 14 | identical | `Chapter10.problem14_ellipse`, `problem14_hyperbola` |
| 15 | 15 | identical | `Chapter10.problem15_a`, `problem15_b` |
| 16(a)–(d) | 16(a)–(d) | identical | `Chapter10.problem16_a` … `Chapter10.problem16_d` |
| **17** | — | **new** | `Fourth.Chapter10.problem17` |
| **18(a)** | — | **new** | `Fourth.Chapter10.problem18_a` |
| **18(b)** | — | **new** | `Fourth.Chapter10.problem18_b` |
| **18(c)** | — | **new** | `Fourth.Chapter10.problem18_c` |
| 19(a) | 17(a) | renumbered | `Chapter10.problem17_a` |
| 19(b) | 17(b) | renumbered | `Chapter10.problem17_b`, `Chapter10.problem17_b_comp` |
| 20 | 18 | renumbered | `Chapter10.problem18`, `Chapter10.problem18_local` |
| *21 | *19 | renumbered | `Chapter10.problem19` |
| 22(a) | 20(a) | renumbered | `Chapter10.problem20_a` |
| 22(b) | 20(b) | renumbered | `Chapter10.problem20_b` |
| 22(c) | 20(c) | renumbered | `Chapter10.problem20_c` |
| 23(a)–(d) | 21(a)–(d) | renumbered | `Chapter10.problem21_a`, `problem21_b`, `problem21_c`, `problem21_d` |
| 24(a) | 22(a) | renumbered | `Chapter10.problem22_a` |
| 24(b) | 22(b) | renumbered | `Chapter10.problem22_b` |
| 25 | 23 | renumbered | `Chapter10.problem23` |
| *26(a) | *24(a) | renumbered | `Chapter10.problem24_a` |
| *26(b) | *24(b) | renumbered | `Chapter10.problem24_b` |
| *27(a),(b) | *25(a),(b) | renumbered | `Chapter10.problem25` |
| *27(c) | *25(c) | renumbered | `Chapter10.problem25_c` |
| 28 | 26 | renumbered | `Chapter10.problem26` |
| 29 | *27 | renumbered (star removed) | `Chapter10.problem27` |
| 30 | 28 | renumbered; binomial misprint corrected | `Chapter10.problem28`, `Chapter10.problem28_formula`, `Chapter10.problem28_binom` (the 4th-ed form `(-1)ᵏ k! C(n+k−1, k) x⁻ⁿ⁻ᵏ`) |
| *31 | *29 | renumbered | `Chapter10.problem29` |
| 32(a) | 30(a) | renumbered | `Chapter10.problem30_a` |
| *32(b) | *30(b) | renumbered | `Chapter10.problem30_b` |
| *33 | *31 | renumbered | `Chapter10.problem31` |
| *34 | *32 | renumbered | `Chapter10.problem32` |
| 35(i)–(iv) | 33(i)–(iv) | renumbered | `Chapter10.problem33_i` … `Chapter10.problem33_iv` |

**Counts:** 35 problems. 16 are identical (1–16), 17 are renumbered (19–35, of which 30
also has a corrected misprint), 0 are changed, and 2 are new (17 and 18, with 18 in three
parts).

## New results (`SpivakCalculus/Fourth/Chapter10.lean`)

* `problem17`: `g(x) = x|x|` is surjective and differentiable, and `f(y) = sign(y)√|y|`
  satisfies `f ∘ g = id`, yet `f` is not differentiable at 0 (via Problem 9-17 with
  `β = 1/2`). Helpers: `sgnSqrt`, `hasDeriv_mul_abs`, `sgnSqrt_mul_abs`, `abs_sgnSqrt`.
* `problem18_a`: `(f²)' = 2ff'`. `problem18_b`: `((f')²)' = 2f'f''`.
* `problem18_c`: if `f > 0` and `(f')² = f + 1/f³`, then `f'' = 1/2 − 3/(2f⁴)` everywhere.
  The step that needs care is dividing by `f'`. That is valid because
  `(f')² = f + 1/f³ > 0`, so `f'` never vanishes.
