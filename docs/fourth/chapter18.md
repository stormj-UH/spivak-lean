# Chapter 18 (The Logarithm and Exponential Functions): 4th edition vs 3rd edition

4th edition pp. 339–362 (PDF pp. 353–376); 3rd edition pp. 336–358.

## Text

The text (4th ed. pp. 339–351 = 3rd ed. pp. 336–348) is **word-for-word identical**: the
same motivating discussion of `10ˣ`, the same Definition of `log`, Theorem 1 and its two
corollaries, the Definition of `exp`, Theorems 2 and 3, the Definitions of `e`, `eˣ` and
`aˣ`, Theorem 4, the derivatives of `aˣ`, `log_a x` and `g(x)^{h(x)}`, Theorem 5,
Theorem 6 with its three steps, and the closing analysis of `e^{−1/x²}` and
`e^{−1/x²} sin(1/x)`. Figures 1–9 are the same.

No new or changed definitions, theorems, proofs or examples. Nothing to add for the text.

## Problems

Three structural changes:

1. **Problem 1 gains a part (xi)**: `f(x) = sin(x^{sin(x^{sin x})})`.
2. **A new Problem 6** is inserted (three `1^∞` limits by l'Hôpital's Rule), so that
   3rd-edition Problems 6–24 become 4th-edition 7–25.
3. **3rd-edition Problem 25** ("Given a differentiable function `f`, find all continuous
   functions `g` satisfying `∫₀^{f(x)} fg = g(f(x)) − 1`") is **deleted**, so that
   3rd-edition Problems 26–49 keep their numbers. The chapter still ends at Problem 49.

Two mathematical corrections/changes:

* **8(c)** (3rd-ed. 7(c)) now reads `sinh(x + y) = sinh x cosh y + cosh x sinh y`; the 3rd
  edition misprinted `sinh x cosh x + cosh x sinh y`. `Chapter18.problem7_c` already proves
  the corrected identity (its docstring records the misprint).
* **28** is rewritten. 3rd ed.: "(a) Let `f` and `g` be continuous **nonnegative**
  functions on `[a,b]`, and let **`C > 0`**. Suppose `f(x) ≤ C + ∫ₐˣ fg` … Prove Gronwall's
  inequality `f(x) ≤ Ce^{∫ₐˣ g}`. Hint: consider the derivative of `h(x) = C + ∫ₐˣ fg`.
  (b) Use a limiting argument to show that this result holds even for `C = 0`.
  (c) Suppose `f'(x) = g(x)f(x)` …, `f(0) = 0`. Then `f = 0`."
  4th ed.: "(a) Let `f` and `g` be continuous functions on `[a,b]` **with `g` nonnegative**.
  Suppose that **for some `C`** we have `f(x) ≤ C + ∫ₐˣ fg` … Prove Gronwall's inequality …
  Hint: consider the derivative of `h(x) = (C + ∫ₐˣ fg)e^{−∫ₐˣ g}`. (b) Let `f` and `g` be
  nonnegative functions with `g` continuous and `f` differentiable. Suppose `f'(x) =
  g(x)f(x)` and `f(0) = 0`. Prove `f = 0`." So (a) is genuinely more general (no `f ≥ 0`,
  any `C`), and the old (b) and (c) are merged into the new (b).

Smaller changes: **2(a)** is reworded ("Check that the derivative of `log ∘ f` is `f′/f`");
**40** gains a hint ("you will encounter the same sort of difficulties as in Problem 10-21.
Hint: Consider functions `g(x) = e^{−1/x²}P(1/x)` for a polynomial function `P`"); **47**'s
example is made precise ("for any polynomial function `P` with `lim P(x) = ∞`, i.e. `P` is
non-constant and has positive leading coefficient"); the star on 3rd-ed. \*26 is dropped.
Cross-references are renumbered throughout: 14 cites "Problem 13(e)" (was 12(e)), 18 cites
"Problem 17(c)" (was 16(c)), 30 cites "Problem 11-56" (was 11-53), 33's hint cites
"Problem 23" (was 22), 35(b) cites "Problem 8 from the Appendix to Chapter 11" (was
Problem 9), 42 cites "Problem 21 and the next two problems" (was 20) and "Problem 20-26"
(was 20-19), and 44(a) cites "Problem 43" (unchanged).

### Concordance

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(x) | 1(i)–(x) | identical | `Chapter18.problem1_i` … `problem1_x` (also `problem1_x'`) |
| **1(xi)** | — | **new** | `Fourth.Chapter18.problem1_xi` (= `Chapter18.problem1_v_sin_reading`) |
| 2(a) | 2(a) | changed (wording: "`log ∘ f`") | `Chapter18.problem2_a` |
| 2(b)(i)–(iv) | 2(b)(i)–(iv) | identical | `Chapter18.problem2_b_i` … `problem2_b_iv` |
| 3 | 3 | identical | `Chapter18.problem3` |
| 4(a)–(e) | 4(a)–(e) | identical | `Chapter18.problem4_a` … `problem4_e` |
| 5(i)–(vi) | 5(i)–(vi) | identical | `Chapter18.problem5_i` … `problem5_vi` |
| **6(i)** | — | **new** | `Fourth.Chapter18.problem6_i` |
| **6(ii)** | — | **new** | `Fourth.Chapter18.problem6_ii` (with `gAux`, `tendsto_gAux`) |
| **6(iii)** | — | **new** | `Fourth.Chapter18.problem6_iii` |
| 7 | 6 | renumbered | `Chapter18.problem6_defs`, `problem6_area`, `problem6_graphs` |
| 8(a), (b) | 7(a), (b) | renumbered | `Chapter18.problem7_a`, `problem7_b` |
| 8(c) | 7(c) | renumbered + **corrected** (3rd ed. printed `sinh x cosh x + cosh x sinh y`) | `Chapter18.problem7_c` |
| 8(d)–(g) | 7(d)–(g) | renumbered | `Chapter18.problem7_d` … `problem7_g` |
| 9(a)–(e) | 8(a)–(e) | renumbered | `Chapter18.problem8_a` … `problem8_e`, `problem8_injective` |
| 10(a), (b) | 9(a), (b) | renumbered | `Chapter18.problem9_a_sinh`, `problem9_a_cosh`, `problem9_a_tanh`, `problem9_b_i`, `problem9_b_ii`, `problem9_b_ii'`, `problem9_b_iii` |
| 11 | 10 | renumbered | `Chapter18.problem10` |
| 12 | 11 | renumbered | `Chapter18.problem11` |
| 13(a)–(e) | 12(a)–(e) | renumbered | `Chapter18.problem12_a` … `problem12_e` |
| 14 | 13 | renumbered | `Chapter18.problem13_deriv`, `problem13_min`, `problem13_mono`, `problem13_anti`, `problem13_top`, `problem13_zero` |
| 15(a), (b) | 14(a), (b) | renumbered | `Chapter18.problem14_a`, `problem14_b`, `problem14_b_limit`, `problem14_deriv` |
| 16 | 15 | renumbered | `Chapter18.problem15_limits`, `problem15_pos`, `problem15_neg`, `problem15_zero_below` |
| 17(a)–(e) | 16(a)–(e) | renumbered | `Chapter18.problem16_a` … `problem16_e` |
| 18 | 17 | renumbered | `Chapter18.problem17_mono`, `problem17_lt_e`, `problem17_top`, `problem17_zero` |
| 19 | 18 | renumbered | `Chapter18.problem18` |
| 20(a), (b) | 19(a), (b) | renumbered | `Chapter18.problem19_a`, `problem19_b` |
| 21(a)–(d) | 20(a)–(d) | renumbered | `Chapter18.problem20_a`, `problem20_b`, `problem20_b_hint`, `problem20_b_hint_right`, `problem20_c`, `problem20_d` |
| *22(a), (b) | *21(a), (b) | renumbered | `Chapter18.problem21_a`, `problem21_b`, `problem21_b_needs_decay` |
| 23 | 22 | renumbered | `Chapter18.problem22` |
| 24 | 23 | renumbered | `Chapter18.problem23` |
| 25(i), (ii) | 24(i), (ii) | renumbered | `Chapter18.problem24_i`, `problem24_ii` |
| — | 25 | **deleted** | (`Chapter18.problem25`, `problem25_alt`, `problem25_printed`, `problem25_counterexample` have no 4th-edition counterpart) |
| 26 | *26 | identical (star dropped) | `Chapter18.problem26` |
| 27 | 27 | identical | `Chapter18.problem27`, `problem27_other_solution` |
| **28(a)** | 28(a) | **changed** (hypotheses `f ≥ 0`, `C > 0` dropped; new hint) | `Fourth.Chapter18.problem28_a` (= `Chapter18.p28_gen`; the 3rd-ed. form is `Chapter18.problem28_a`) |
| **28(b)** | 28(b)+(c) | **changed** (the two parts merged) | `Fourth.Chapter18.problem28_b` (= `Chapter18.problem28_c`; also `Chapter18.problem28_b`, `problem28_b'`) |
| 29(a), (b) | 29(a), (b) | identical | `Chapter18.problem29_a`, `problem29_b` |
| 30 | 30 | identical (cross-ref 11-53 → 11-56) | `Chapter18.problem30` |
| 31(a), (b)(i)–(iii) | 31(a), (b)(i)–(iii) | identical | `Chapter18.problem31_a`, `problem31_b_i`, `problem31_b_ii`, `problem31_b_iii` |
| 32(a)–(d) | 32(a)–(d) | identical | `Chapter18.problem32_a`, `problem32_a_exp`, `problem32_a_identity`, `problem32_a_loge`, `problem32_b`, `problem32_b_formula`, `problem32_b_strictMono`, `problem32_c`, `problem32_c_exp`, `problem32_c_fact`, `problem32_c_lt_three`, `problem32_d`, `problem32_d_atTop`, `problem32_d_atBot`, `problem32_d_sandwich`, `problem32_d_sandwich_printed` |
| *33 | *33 | identical (hint cites Problem 23) | `Chapter18.problem33`, `problem33_P` |
| *34(a)–(f) | *34(a)–(f) | identical | `Chapter18.problem34_a_*`, `problem34_b`, `problem34_c_i` … `problem34_c_iv`, `problem34_d`, `problem34_e_*`, `problem34_f`, `problem34_f_differentiable`, `problem34_f_spec` |
| *35(a)–(c) | *35(a)–(c) | identical (cites App. 11 Problem 8 instead of 9) | `Chapter18.problem35_a`, `problem35_b`, `problem35_b_strict`, `problem35_b_not_strict`, `problem35_c` |
| 36(a)–(d) | 36(a)–(d) | identical | `Chapter18.problem36_a` … `problem36_d`, `problem36_c_jensen`, `problem36_c_lower`, `problem36_d_concave`, `problem36_d_univ` |
| 37 | 37 | identical | `Chapter18.problem37` |
| *38 | *38 | identical | `Chapter18.problem38` |
| *39 | *39 | identical | `Chapter18.problem39`, `problem39'` |
| *40 | *40 | changed (hint added; statement unchanged) | `Chapter18.problem40`, `problem40_iteratedDeriv` |
| *41 | *41 | identical | `Chapter18.problem41`, `problem41_iteratedDeriv` |
| 42(a)–(d) | 42(a)–(d) | identical (cross-refs renumbered) | `Chapter18.problem42_a` … `problem42_d` |
| *43(a)–(c) | *43(a)–(c) | identical | `Chapter18.problem43`, `problem43_a`, `problem43_b`, `problem43_c`, `problem43_c_neg` |
| *44(a), (b) | *44(a), (b) | identical | `Chapter18.problem44_a`, `problem44_b` |
| 45(a), (b) | 45(a), (b) | identical | `Chapter18.problem45_a`, `problem45_b` |
| *46(a)–(d) | *46(a)–(d) | identical | `Chapter18.problem46_a` … `problem46_d` |
| 47(a)–(e) | 47(a)–(e) | changed (the `exp ≫ P` example is qualified) | `Chapter18.problem47_a` … `problem47_d`, `problem47_e_i`, `problem47_e_ii`, `problem47_e_iii` |
| 48 | 48 | identical | `Chapter18.problem48` |
| 49 | 49 | identical | `Chapter18.problem49`, `problem49_logb` |

**Counts.** identical 39 problems; renumbered 19 (4th 7–25, from 3rd 6–24); changed 5
(2(a) wording, 8(c) corrected, 28 generalized and restructured, 40 hint added, 47 example
qualified); new 4 parts (1(xi) and 6(i)–(iii), the latter a whole new problem); deleted 1
(3rd-ed. 25).

**Note (not a 4th-edition issue).** Problem 1(i) is printed `f(x) = e^{e^{e^{eˣ}}}` in both
editions; the existing `Chapter18.problem1_i` differentiates the three-fold composite
`e^{e^{eˣ}}`. That is a discrepancy in the 3rd-edition file, not a change between the
editions.
