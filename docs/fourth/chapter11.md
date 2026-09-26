# Chapter 11 (Significance of the Derivative): 4th edition vs 3rd edition

4th edition pp. 188–229 (PDF pp. 202–243), appendix pp. 219–229; 3rd edition pp. 185–226,
appendix pp. 216–226.

## Text

The chapter text is unchanged: Definitions (maximum/minimum point, local maximum,
critical point, increasing/decreasing), Theorems 1–9 (including Rolle's Theorem, the
Mean Value Theorem, its corollaries, the second-derivative test, Theorem 7, the Cauchy
Mean Value Theorem and l'Hôpital's Rule), their proofs, and the worked examples
(`x³ − x`, `1/(1 − x²)`, `x⁴ − 2x²`, `(x² − 2x + 2)/(x − 1)`) all agree word for word
with the 3rd edition apart from cross-references: the discussion after Theorem 7 now
points to "Problem 61" and "Problem 62" (3rd: 55, 56).  Lean: `SpivakCalculus/Chapter11.lean`.

The appendix text is also unchanged in substance — Definitions 1 and 2, the concave
counterparts, Theorems 1–4, the Lemma, and the analysis of `1/(1 + x²)` are the same.
Two wording changes:

* the Lemma's proof is shortened: the 4th edition proves only "`f(x) ≥ f(a)` for some
  `x ∈ (a, b)`" is impossible and stops there, dropping the 3rd edition's separate
  treatment of `f(x) = f(a)`.  The statement is identical, and `Chapter11Appendix.lemma_horizontal`
  covers it;
* the preamble to Theorem 4 now says "the only proof I know is rather tricky" instead of
  deferring to Chapter 12, and the proof ends without the 3rd edition's "(compare
  pages 231–232)".

## Chapter problems

The 4th edition has 71 problems against the 3rd edition's 67.  New: 6, 19, 26, 57, 59
(whole problems) and the parts 30(c) and 41(b).  Changed: 35 and 45.  The 3rd edition's
**58 (tangent lines of `xⁿ`, `n` even) is absorbed into the 4th edition's 58, which states
only the general form (3rd **59).  Everything from 3rd-ed 6 onwards is renumbered; the
optimization problems are also reordered (3rd 6–17 become 4th 8, 9, 10, 11, 12, 15, 16,
13, 14, 17, 18 as shown below).  Several stars are dropped (3rd *20, *21, *26, *41, *47,
*60, *61 lose theirs).

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(vi) | 1(i)–(vi) | identical | `Chapter11.problem1_i` … `problem1_vi` |
| 2(i)–(vi) | 2(i)–(vi) | identical | `Chapter11.problem2_i`, `problem2_i_mono`, … `problem2_vi_mono` |
| 3(i)–(iv) | 3(i)–(iv) | identical | `Chapter11.problem3_i_*`, `problem3_ii_*`, `problem3_iii_*`, `problem3_iv_*` |
| 4(a) | 4(a) | identical | `Chapter11.problem4_a` |
| *4(b) | *4(b) | identical | `Chapter11.problem4_b` |
| *4(c) | *4(c) | identical | `Chapter11.problem4_c` |
| 5(i)–(v) | 5(i)–(v) | identical | `Chapter11.problem5_i_max` … `problem5_v_min_example` |
| **6** | — | **new** | `Fourth.Chapter11.problem6`; the closing "in particular" (continuous on `[a, b]` with `f' > 0` on `(a, b)` ⟹ increasing on `[a, b]`) is the existing `Chapter11.corollary3_increasing` |
| 7 | 8 | renumbered | `Chapter11.problem8` |
| 8(a)–(d) | 6(a)–(d) | renumbered | `Chapter11.problem6_a`, `problem6_b`, `problem6_c` (Audit), `problem6_d` |
| 9 | 7 | renumbered | `Chapter11.problem7` |
| 10 | 9 | renumbered | `Chapter11.problem9` |
| 11 | 10 | renumbered | `Chapter11.problem10` |
| 12 | 11 | renumbered | `Chapter11.problem11` |
| 13 | 14 | renumbered | `Chapter11.problem14` |
| 14 | 15 | renumbered | `Chapter11.problem15` |
| 15 | 12 | renumbered | `Chapter11.problem12` |
| 16 | 13 | renumbered | `Chapter11.problem13` |
| 17 | 16 | renumbered | `Chapter11.problem16`, `problem16'` |
| 18(i),(ii) | 17(i),(ii) | renumbered | `Chapter11.problem17_i`, `problem17_ii`, `problem17_slowest` |
| **19(a)** | — | **new** | `Fourth.Chapter11.problem19_a` |
| **19(b)** | — | **new** | `Fourth.Chapter11.problem19_b` |
| *20 | *18 | renumbered | `Chapter11.problem18` |
| 21 | 19 | renumbered (Figure 31, formerly 30) | `Chapter11.problem19_max`, `problem19_min`, `problem19_not`, `problem19_not'` |
| 22 | *20 | renumbered (star removed) | `Chapter11.problem20` |
| 23(a),(b) | *21(a),(b) | renumbered (star removed) | `Chapter11.problem21_a`, `problem21_b` |
| 24 | 22 | renumbered | `Chapter11.problem22_infinity`, `problem22_pole`, `problem22_deriv`, `problem22_finite` |
| 25(a) | 23(a) | renumbered | `Chapter11.problem23_a` |
| 25(b) | 23(b) | renumbered | `Chapter11.problem23_b` |
| **26** | — | **new** | `Fourth.Chapter11.problem26` (with `sumDerivs`, `problem26_deriv`, `sumDerivs_derivative`) |
| *27(a)–(d) | *24(a)–(d) | renumbered | `Chapter11.problem24_a`, `problem24_b`, `problem24_c`, `problem24_d` |
| 28(a)–(c) | 25(a)–(c) | renumbered | `Chapter11.problem25_a`, `problem25_b`, `problem25_c` |
| 29 | *26 | renumbered (star removed) | `Chapter11.problem26` |
| 30(a) | 27(a) | renumbered | `Chapter11.problem27_a` |
| 30(b) | 27(b) | renumbered | `Chapter11.problem27_b`, `problem27_b'` |
| **30(c)** | — | **new** | `Fourth.Chapter11.problem30_c` |
| 31(a)–(c) | 28(a)–(c) | renumbered | `Chapter11.problem28_a`, `problem28_b`, `problem28_b_conv`, `problem28_c`, `problem28_c_conv` |
| 32(a)–(c) | 29(a)–(c) | renumbered | `Chapter11.problem29_ab`, `problem29_c` |
| 33(a),(b) | 30(a),(b) | renumbered | `Chapter11.problem30_a`, `problem30_b` |
| 34(a)–(c) | 31(a)–(c) | renumbered (now cites Problem 20-22) | `Chapter11.problem31_a`, `problem31_b`, `problem31_c` |
| **35** | 32 | **changed**: the 3rd edition asks that the zeros of `f` and `g` separate each other; the 4th asks that `f = 0` on an interval around a zero `a` of `f` with `g(a) ≠ 0` | `Fourth.Chapter11.problem35` (3rd-ed. form: `Chapter11.problem32`, `problem32_printed`) |
| 36 | 33 | renumbered | `Chapter11.problem33` |
| 37(a)–(e) | 34(a)–(e) | renumbered | `Chapter11.problem34_a` … `problem34_e`, `LipschitzAt` |
| 38 | 35 | renumbered | `Chapter11.problem35` |
| 39 | 36 | renumbered | `Chapter11.problem36` |
| 40 | 37 | renumbered | `Chapter11.problem37` |
| 41(a) | 38(a) | renumbered | `Chapter11.problem38_a` |
| **41(b)** | — | **new** (`x² − x sin x − cos x`) | `Fourth.Chapter11.problem41_b` |
| *41(c) | 38(b) | renumbered (star added) | `Chapter11.problem38_b` |
| *42(a) | *39(a) | renumbered | `Chapter11.problem39_a` |
| *42(b) | *39(b) | renumbered | `Chapter11.problem39_b` |
| 43 | 40 | renumbered | `Chapter11.problem40` |
| 44 | *41 | renumbered (star removed) | `Chapter11.problem41`, `problem41_aux` |
| **45** | 42 | **changed**: hypotheses localized (`f` continuous on `[a, b]`, `n`-times differentiable on `(a, b)`, `n + 1` zeros in `[a, b]`), conclusion `f⁽ⁿ⁾(x) = 0` for some `x ∈ (a, b)` | `Fourth.Chapter11.problem45` (3rd-ed. global form: `Chapter11.problem42`) |
| 46 | 43 | renumbered; the points are now called `x₁, …, xₙ₊₁` (3rd: `a₁, …, aₙ₊₁`) and the reference is to Problem 3-6 and Problem 45 | `Chapter11.problem43` |
| 47 | 44 | renumbered | `Chapter11.problem44` |
| 48 | 45 | renumbered | `Chapter11.problem45` |
| 49 | 46 | renumbered | `Chapter11.problem46` |
| 50 | *47 | renumbered (star removed) | `Chapter11.problem47` |
| 51 | 48 | renumbered | `Chapter11.problem48` |
| 52(i),(ii) | 49(i),(ii) | renumbered | `Chapter11.problem49_i`, `problem49_ii` |
| 53 | 50 | renumbered | `Chapter11.problem50` |
| 54(a)–(d) | 51(a)–(d) | renumbered | `Chapter11.problem51_a`, `problem51_b*`, `problem51_c*`, `problem51_d` |
| 55(a),(b) | 52(a),(b) | renumbered | `Chapter11.problem52` |
| 56 | 53 | renumbered | `Chapter11.problem53_top_top`, `problem53_above`, `problem53_bot_top` |
| **57** | — | **new** (converse of l'Hôpital's Rule: it fails) | `Fourth.Chapter11.problem57` |
| 58 | **59 (and **58) | renumbered; the 3rd edition's special case `f(x) = xⁿ`, `n` even (**58) is now a parenthetical remark inside the general statement | `Chapter11.problem59` (and `Chapter11.problem58` for `xⁿ`) |
| **59** | — | **new** (redo Problem 10-18(c) for `(f')² = f − 1/f²`) | `Fourth.Chapter11.problem59`, `problem59_counterexample` |
| *60(a)–(c) | *54(a)–(c) | renumbered | `Chapter11.problem54_a_left`, `problem54_a_right`, `problem54_b`, `problem54_c` |
| 61(a),(b) | 55(a),(b) | renumbered | `Chapter11.problem55_a`, `problem55_b_above_top`, `problem55_b_above_bot`, `problem55_b_below_top`, `problem55_b_below_bot` |
| *62 | *56 | renumbered | `Chapter11.problem56` |
| *63(a),(b) | *57(a),(b) | renumbered | `Chapter11.problem57_a`, `problem57_b`, `problem57_b_n_eq_one` |
| 64 | *60 | renumbered (star removed) | `Chapter11.problem60` |
| 65 | *61 | renumbered (star removed) | `Chapter11.problem61`, `problem61_n_eq_one` |
| 66(a),(b) | 62(a),(b) | renumbered | `Chapter11.problem62` |
| *67(a)–(c) | *63(a)–(c) | renumbered | `Chapter11.problem63_a`, `problem63_b`, `problem63_c` |
| **68(a)–(d) | **64(a)–(d) | renumbered | `Chapter11.problem64_a`, `problem64_b`, `problem64_c`, `problem64_d` (+`_fact`) |
| **69(a)–(f) | **65(a)–(f) | renumbered (reference [54], formerly [40]) | `Chapter11.problem65_a` … `problem65_f`, `IncreasingAt` |
| **70(a),(b) | **66(a),(b) | renumbered | `Chapter11.problem66_a`, `problem66_a_min`, `problem66_b` |
| **71(a),(b) | **67(a),(b) | renumbered | `Chapter11.problem67_a`, `problem67_b`, `IsLocalStrictMaxPoint` |

**Counts (chapter problems):** 71 problems. Identical: 5 (1–5). Renumbered: 57
(7–18, 20–25, 27–29, 31–34, 36–40, 41(a), 41(c), 42–44, 46–56, 58, 60–71). Changed: 2
(35 and 45). New: 5 whole problems (6, 19, 26, 57, 59) plus 2 new parts (30(c), 41(b)).

## Appendix problems

The appendix keeps 13 problems, but 3rd-ed Problem 3 moves to the end (4th 12, with a new
hint), so 3rd 4–12 become 4th 3–11. Problem 8 (Jensen) and Problem 9 change.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1 | 1 | identical | `Chapter11.problem1_i_deriv` … `problem1_vi` (in `Chapter11AppendixB`), `pD1_Inflection` |
| 2 | 2 | identical | `Chapter11.problem2`, `problem2_dual` |
| 3 | 4 | renumbered | `Chapter11Appendix.problem4`, `convex_weak` |
| 4(a) | 5(a) | renumbered (now cites Problem 3) | `Chapter11Appendix.problem5_a` |
| 4(b) | 5(b) | renumbered | `Chapter11Appendix.problem5_b` |
| 4(c) | 5(c) | renumbered | `Chapter11.problem5_c`, `problem5_c'` |
| 5(a)–(c) | 6(a)–(c) | renumbered (now cites Problem 4(a)) | `Chapter11.problem6_a`, `problem6_b`, `problem6_c`, `problem6_c_cont`, `problem6_c_closed_fails` |
| *6 | *7 | renumbered | `Chapter11.problem7`, `problem7_antitone`, `problem7_counter1`, `problem7_counter2`, `problem7_counter3` |
| *7(a)–(c) | *8(a)–(c) | renumbered | `Chapter11Appendix.problem8_a`, `Chapter11.problem8_b`, `problem8_c` |
| **8(a),(b)** | *9(a),(b) | renumbered | `Chapter11Appendix.problem9` (parts (a), (b) and the non-strict (c)) |
| **8(c)** | *9(c) | **changed**: `n > 1` and Jensen's inequality is now *strict* | `Fourth.Chapter11Appendix.appendix_problem8_c` (with the needed extra hypothesis, see below) |
| *9(a) | *10(a) | renumbered | `Chapter11.problem10_a_exists`, `problem10_a_left_le_right`, `problem10_a_right_mono`, `problem10_a_left_mono` |
| **9(b)** | — | **new**: gluing two convex functions at `b` when `f'₋(b) ≤ g'₊(b)` | `Fourth.Chapter11Appendix.appendix_problem9_b` |
| *9(c) | *10(b) | renumbered | `Chapter11.problem10_b`, `problem10_b_diff` |
| *10(a),(b) | *11(a),(b) | renumbered | `Chapter11Appendix.problem11_a`, `Chapter11.problem11_b`, `problem11_b_example`, `problem11_b_converse` |
| 11(a),(b) | 12(a),(b) | renumbered | `Chapter11.problem12_a`, `problem12_b_*`, `problem12_b_iff`, `WeaklyConvexOnI` |
| 12 | 3 | renumbered (new hint referring to Problem 9) | `Chapter11.problem3`, `problem3_f_convex`, `problem3_g_convex`, `problem3_eq_iff` |
| 13 | 13 | identical (reference [18], formerly [19]) | `Chapter11.problem13`, `problem13_convex`, `pD2_epi` |

**Counts (appendix):** 13 problems. Identical: 3 (1, 2, 13). Renumbered: 9. Changed: 1
(8, strict Jensen). New: 1 part (9(b)).

## New and changed results in Lean

`SpivakCalculus/Fourth/Chapter11.lean` (chapter) and
`SpivakCalculus/Fourth/Chapter11Appendix.lean` (appendix):

* `problem6` — increasing on `(a, b)` + continuity at the end points ⟹ increasing on `[a, b]`.
* `problem19_a` — `(r²/2)(sin θ + sin(α − θ))` is maximal exactly at `θ = α/2`
  (proved from `sin θ + sin(α − θ) = 2 sin(α/2) cos(θ − α/2)`).
* `problem19_b` — `∑ sin θᵢ ≤ n sin(2π/n)` for `θᵢ ≥ 0` with `∑ θᵢ = 2π` and `n ≥ 3`
  (Jensen for the concave `sin` when every `θᵢ ≤ π`; otherwise the remaining angles sum
  to less than `π`).
* `sumDerivs`, `sumDerivs_derivative`, `problem26_deriv`, `problem26` — for `p ≥ 0`,
  `∑ₖ p⁽ᵏ⁾ ≥ 0`.
* `problem30_c`, `problem35`, `problem41_b`, `problem45`, `problem57` as described above.
* `problem59`, `problem59_counterexample` — at every point where `f' ≠ 0`,
  `f'' = 1/2 + 1/f³`; at a zero of `f'`, `f = 1` and `f'' ∈ {0, 3/2}` (l'Hôpital), and
  the constant function `1` shows the unqualified answer is false.
* `appendix_problem8_c` — strict Jensen (with `slope_mid_left`, `slope_mid_right`).
* `appendix_problem9_b` — gluing convex functions (with `chord_lt_leftDeriv`, `rightDeriv_lt_chord`).

**Corrections to Spivak (4th ed.):**

1. Problem 45 needs `n ≥ 1`.
2. Problem 59's answer `f'' = 1/2 + 1/f³` fails for `f = 1` (`problem59_counterexample`);
   the correct statement is the dichotomy proved in `problem59`.
3. Appendix Problem 8(c) as printed (strict Jensen) fails when all the `xᵢ` are equal, so
   `appendix_problem8_c` adds the hypothesis that they are not all equal.
