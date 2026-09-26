# Chapter 15 (The Trigonometric Functions): 4th edition vs 3rd edition

4th edition pp. 303–323 (PDF pp. 317–337); 3rd edition pp. 300–320.

## Text

The text (pp. 303–315, up to and including the closing "alternative approach to the
definition of sin") is **word-for-word identical** to the 3rd edition's pp. 300–312:
the same informal discussion of angles, the same `sin°`/`sinʳ` warning, the same
definitions of `π`, `A(x)`, `cos x`, `sin x`, the same Theorems 1–5 with the same proofs,
the same Lemma, the same list of `sec`, `tan`, `csc`, `cot` and their derivatives
(Theorem 2), the same Theorem 3 on the inverse functions, and the same Figures 1–23.
Only the page breaks and figure placement differ (the 4th edition fits the text into one
page fewer, so that the problem set starts on p. 315 instead of p. 313).

No new or changed definitions, theorems, proofs or examples. Nothing to add for the text.

## Problems

The problem set is still numbered **1–33** and no problem is inserted or removed, so there
are no renumberings. Three items differ:

* **Problem 28**: the parenthetical about the improper integral is expanded from
  "(This is actually an improper integral, as defined in Problem 14-28.)" to
  "(This is an improper integral, as defined in Problem 14-28, so you must first prove the
  corresponding assertion for the length on `[x, 1 − ε]` and then prove that `ℒ(x)` is the
  limit of these lengths as `ε → 0⁺`.)", and `L` is renamed `ℒ`. This is an expanded hint;
  the mathematical content of (a), (b), (c) is unchanged.
* **Problem 29(c)** is **rewritten** (see below).
* **Problem 30(c)**: the cross-reference "Problem 7 of the Appendix to Chapter 11" becomes
  "Problem 6 of the Appendix to Chapter 11" (the appendix's problems were renumbered).
  The mathematical statement is unchanged.
* **Problem 32(b)**: the 3rd edition misprints a `+` between the two brackets of the
  conclusion; the 4th edition **corrects it to `−`**:
  `[φ₁′(b)φ₂(b) − φ₁′(a)φ₂(a)] − [φ₁(b)φ₂′(b) − φ₁(a)φ₂′(a)] > 0`.
  This is exactly what `Chapter15.problem32_b` already proves (it carries a
  "Correction to Spivak" docstring for the 3rd-edition misprint), so the 4th-edition text
  needs nothing new.
* **Problem 32, closing remark**: "any solution of `y″ + (x+1)y = 0` must have zeros on the
  positive horizontal axis which are within `π` of each other" becomes "… must have at
  least one zero in any interval `(nπ, (n+1)π)`". Formalized anew as
  `Fourth.Chapter15.problem32_example_interval`.
* **Problem 33(b)**: the cross-references "Problems 19-42 and 23-19" become
  "Problems 19-43 and 23-22". Statement unchanged.

### Problem 29(c), 3rd vs 4th

3rd edition: for `x = kπ + x′` with `x′ ≠ ±π/2`, define `tan x = α⁻¹(x′)`, then
`cos x = 1/√(1 + tan²x)` (and `cos(kπ ± π/2) = 0`); prove `cos′(x) = −tan x · cos x` and
then `cos″(x) = −cos x` for all `x`.

4th edition: for `−π/2 < x < π/2`, define `tan x = α⁻¹(x)` and
`sin x = tan x/√(1 + tan²x)`; show

&nbsp;&nbsp;(i) `lim_{x→(π/2)⁻} sin x = 1`;
&nbsp;&nbsp;(ii) `lim_{x→(−π/2)⁺} sin x = −1`;
&nbsp;&nbsp;(iii) `sin′(x) = sin x/tan x` for `−π/2 < x < π/2`, `x ≠ 0`, and `sin′(0) = 1`;
&nbsp;&nbsp;(iv) `sin″(x) = −sin x` for `−π/2 < x < π/2`.

This removes the 3rd edition's difficulty (the printed `cos x = 1/√(1 + tan²x)` is really
`|cos x|`, which is not twice differentiable at `kπ + π/2` — see the "Correction to Spivak"
on `Chapter15.problem29_c`); the 4th-edition version needs no correction.

### Concordance

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(iv) | 1(i)–(iv) | identical | `Chapter15.problem1_i` … `problem1_iv` |
| 2(i)–(vi) | 2(i)–(vi) | identical | `Chapter15.problem2_i` … `problem2_vi` |
| 3(a), 3(b) | 3(a), 3(b) | identical | `Chapter15.problem3_a`, `problem3_b` |
| 4(a)–(g) | 4(a)–(g) | identical | `Chapter15.problem4_a` … `problem4_g` |
| *5 | *5 | identical | `Chapter15.problem5` |
| 6 | 6 | identical | `Chapter15.problem6` |
| 7(a), 7(b) | 7(a), 7(b) | identical | `Chapter15.problem7_a`, `problem7_b` |
| 8(a)–(c) | 8(a)–(c) | identical | `Chapter15.problem8_a`, `problem8_b`, `problem8_c` |
| 9(a), 9(b) | 9(a), 9(b) | identical | `Chapter15.problem9_a`, `problem9_b` |
| 10 | 10 | identical | `Chapter15.problem10` |
| 11 | 11 | identical | `Chapter15.problem11` |
| 12 | 12 | identical | `Chapter15.problem12` |
| 13(a), 13(b) | 13(a), 13(b) | identical | `Chapter15.problem13_a`, `problem13_b`, `problem13_b_min` |
| 14(a), 14(b) | 14(a), 14(b) | identical | `Chapter15.problem14_a`, `problem14_b` |
| 15(a)–(d) | 15(a)–(d) | identical | `Chapter15.problem15_a` … `problem15_d` |
| 16 | 16 | identical | `Chapter15.problem16` |
| 17 | 17 | identical | `Chapter15.problem17` |
| 18(a), 18(b) | 18(a), 18(b) | identical | `Chapter15.problem18_a`, `problem18_b` |
| 19(a), 19(b) | 19(a), 19(b) | identical | `Chapter15.problem19_a`, `problem19_b` |
| 20 | 20 | identical | `Chapter15.problem20` |
| 21(a), 21(b) | 21(a), 21(b) | identical | `Chapter15.problem21_a`, `problem21_b` |
| 22 | 22 | identical | `Chapter15.problem22` |
| 23(a), 23(b) | 23(a), 23(b) | identical | `Chapter15.problem23_a`, `problem23_b` |
| 24 | 24 | identical | `Chapter15.problem24` |
| 25 | 25 | identical | `Chapter15.problem25` |
| *26(a)–(c) | *26(a)–(c) | identical | `Chapter15.problem26_a`, `problem26_b`, `problem26_c` |
| 27(a)–(d) | 27(a)–(d) | identical | `Chapter15.problem27_a` … `problem27_d` |
| *28(a)–(c) | *28(a)–(c) | changed (hint expanded only) | `Chapter15.problem28_a`, `problem28_b`, `problem28_c` |
| *29(a) | *29(a) | identical | `Chapter15.problem29_a` |
| *29(b) | *29(b) | identical | `Chapter15.problem29_b` |
| **\*29(c)** | *29(c) | **changed** (completely rewritten) | `Fourth.Chapter15.sinA`, `sinA'`, `sinA_eq`, `sinA'_eq`, `problem29_c_i`, `problem29_c_ii`, `problem29_c_iii`, `problem29_c_iv` |
| *30(a), (b) | *30(a), (b) | identical | `Chapter15.problem30_a`, `problem30_b` |
| *30(c) | *30(c) | changed (cross-reference only) | `Chapter15.problem30_c` |
| *30(d)–(f) | *30(d)–(f) | identical | `Chapter15.problem30_def` |
| 31(a), 31(b) | 31(a), 31(b) | identical | `Chapter15.problem31_a`, `problem31_b` |
| *32(a) | *32(a) | identical | `Chapter15.problem32_a` |
| *32(b) | *32(b) | changed (3rd-ed. `+` corrected to `−`) | `Chapter15.problem32_b` |
| *32(c), (d) | *32(c), (d) | identical | `Chapter15.problem32_c`, `problem32_d` |
| *32, closing remark | *32, closing remark | **changed** | `Fourth.Chapter15.problem32_example_interval` (and `Chapter15.problem32_example`, `Chapter15.sturm`) |
| 33(a)–(d) | 33(a)–(d) | identical | `Chapter15.problem33_a` … `problem33_d` |

**Counts.** identical 30 problems (all parts); renumbered 0; changed 3 problems
(28 — hint only, 30 — cross-reference only, 32 — sign corrected plus a changed closing
remark) and 1 genuinely rewritten part (29(c)); new 0.
