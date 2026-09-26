# Chapter 24 (Uniform Convergence and Power Series): 4th edition vs 3rd edition

4th edition pp. 499–525 (PDF pp. 513–539); 3rd edition pp. 491–516 (PDF pp. 503–528).
The text occupies 18 pages in both editions (4th pp. 499–516, 3rd pp. 491–508) and matches
page for page; the 4th edition's problem set is one page longer (pp. 516–525 against
pp. 508–516).

## Text

The chapter text is **unchanged**: the opening counterexamples (`xⁿ`, the ramps, `x²sin(1/x)`,
the triangles), the definitions of pointwise and uniform convergence, Theorems 1–3 (continuity,
integrability, differentiability of uniform limits) with their proofs, the Weierstrass `M`-test
(Theorem 4), the nowhere differentiable continuous function (Theorem 5), the radius of
convergence and Theorem 6, the term-by-term differentiation and integration corollaries, and
the closing discussion of `1/(1 + x²)` all agree page for page (a word-by-word comparison of
the running text shows only OCR-level differences).
Lean: `SpivakCalculus/Chapter24.lean`.

## Chapter problems

The 4th edition has **31 problems** against the 3rd edition's **30**.  New: **8** (a whole
problem) and the part **30(g)**.  The 3rd edition's Problem **18** is moved to **22** (after
Abel's Theorem, with an added rhetorical question).  Counts: **26 identical**, **4 changed**,
**1 new problem** plus **1 new part**.

Renumbering: 1–7 keep their numbers; the new 8 pushes 3rd-ed 8–17 to 9–18; 3rd-ed 18 becomes
22; 3rd-ed 19–21 keep their numbers; 3rd-ed 22–30 become 23–31.

Real (mathematical) changes:

* **3(ii)**: `a ≠ 0` becomes `a < 0` (the 3rd edition's hypothesis is wrong, since
  `log(x − a)` is undefined near `0` for `a > 0`);
* **11(b)** (3rd **10(b)**): the conclusion is written `f(1/N²) ≥ 1/4` instead of
  `f(1/N) ≥ 1/4`;
* **18(b)** (3rd **17(b)**): `M ≥ √2` is replaced by `M/(M² − 1) ≤ 1`, which is exactly what
  the induction needs (the 3rd edition's condition is false);
* **2**, hint (iii): "express `f(x) − fₙ(x)` as a fraction and estimate" becomes "Mean Value
  Theorem"; **22** adds "(Why doesn't this contradict Abel's Theorem (Problem 19)?)";
  **29(c)** (3rd 28(c)) asks for "infinitely many distinct `xₙ`" in the hint.

Cross-references are updated throughout: 20-7 → 20-21, 23-18 → 23-21, 19-35 → 19-36,
10-18 → 10-20.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(v) | 1(i)–(v) | identical | `Chapter24.problem1_i` … `problem1_v`, `problem1_v'` (Audit) |
| 2(i)–(viii) | 2(i)–(viii) | identical (hint (iii) changed) | `Chapter24.problem2_i` … `problem2_viii` |
| 3(i) | 3(i) | identical | `Chapter24.problem3_i` (`invLinC`) |
| **3(ii)** | 3(ii) | **changed** (`a ≠ 0` → `a < 0`) | `Chapter24.problem3_ii` (proved for all `a ≠ 0`) |
| 3(iii)–(v) | 3(iii)–(v) | identical (cross-ref 20-7 → 20-21) | `Chapter24.problem3_iii`, `problem3_iv`, `problem3_v` |
| 4(i)–(iii) | 4(i)–(iii) | identical | `Chapter24.problem4_i`, `problem4_ii`, `problem4_iii` |
| 5(i)–(vi) | 5(i)–(vi) | identical | `Chapter24.problem5_i` … `problem5_vi` |
| 6 | 6 | identical | `Chapter24.problem6` (`sinc`) |
| 7(a), (b) | 7(a), (b) | identical (cross-ref 23-18 → 23-21) | `Chapter24.problem7_a`, `problem7_b` |
| **8** | — | **new** | `Fourth.Chapter24.problem8` (`p8A`, `p8f`, `p8_sup`, `p8_psum`) |
| 9 | 8 | renumbered | `Chapter24.problem8` |
| 10(a), (b) | 9(a), (b) | renumbered | `Chapter24.problem9_a`, `problem9_b` |
| 11(a) | 10(a) | renumbered | `Chapter24.problem10_a` |
| **11(b)** | 10(b) | **changed** (`f(1/N)` → `f(1/N²)`) | `Chapter24.problem10_b`, `problem10_b'` (Audit, for every `N ≥ 1`) |
| 11(c) | 10(c) | renumbered | `Chapter24.problem10_c` |
| 12(a), (b) | 11(a), (b) | renumbered (cross-ref 19-35 → 19-36) | `Chapter24.problem11_a`, `problem11_b` |
| 13(a)–(c) | 12(a)–(c) | renumbered | `Chapter24.problem12_a`, `problem12_b`, `problem12_c`, `problem12_unique` |
| 14 | 13 | renumbered | `Chapter24.problem13` |
| 15 | 14 | renumbered | `Chapter24.problem14_log1m`, `problem14_logRatio` |
| *16(a)–(e) | *15(a)–(e) | renumbered | `Chapter24.problem15_a` … `problem15_e` (`fibC`) |
| 17 | 16 | renumbered (cross-ref 10-18 → 10-20) | `Chapter24.problem16` |
| 18(a) | 17(a) | renumbered | `Chapter24.problem17_a` |
| **18(b)** | 17(b) | **changed** (`M ≥ √2` → `M/(M²−1) ≤ 1`) | `Fourth.Chapter24.problem18_b`, `p18_geom`; 3rd: `Chapter24.problem17_b`, `problem17_b_counterexample` |
| 18(c) | 17(c) | renumbered | `Chapter24.problem17_c` |
| *19 | *19 | identical (cross-ref 19-35 → 19-36) | `Chapter24.problem19` |
| 20 | 20 | identical | `Chapter24.problem20` (`AbelSumTo`) |
| 21(a), (b) | 21(a), (b) | identical | `Chapter24.problem21_a_i`, `problem21_a_ii`, `problem21_b` |
| 22(a) | 18 | moved (question added) | `Chapter24.problem18` |
| 23(a), (b) | 22(a), (b) | renumbered | `Chapter24.problem22_a`, `problem22_b` |
| 24 | *23 | renumbered (star dropped) | `Chapter24.problem23` |
| 25 | 24 | renumbered | `Chapter24.problem24` (`qEnum`) |
| 26(a)–(d) | 25(a)–(d) | renumbered | `Chapter24.problem25_a`, `problem25_b`, `problem25_c`, `problem25_d` |
| 27 | 26 | renumbered | `Chapter24.problem26`, `problem26_not_unif` |
| 28(a)–(c) | 27(a)–(c) | renumbered | `Chapter24.problem27_a`, `problem27_b`, `problem27_b'`, `problem27_c` |
| 29(a)–(c) | 28(a)–(c) | renumbered (hint changed) | `Chapter24.problem28_a`, `problem28_b`, `problem28_c` |
| 30(a)–*(f) | 29(a)–*(f) | renumbered | `Chapter24.stepSum`, `problem29_a`, `IsRegulated`, `problem29_b` … `problem29_f` |
| **30(g)** | — | **new** | `Fourth.Chapter24.step_const_right`, `step_const_left`, `step_right_limit`, `step_left_limit`, `regulated_right_limit`, `regulated_left_limit`, `sinInv`, `sinInv_integrable`, `sinInv_no_right_limit`, `problem30_g_example` |
| *31 | *30 | renumbered | `Chapter24.problem30` (`saw`) |

## Corrections to Spivak (4th ed.)

* **Problem 11(b).** The 4th edition's displayed inequality is `f(1/N) ≥ (N/2)·∑_{n ≥ √N} 1/n³`
  but the conclusion drawn from it is written `f(1/N²) ≥ 1/4`; the bound the computation gives
  is `f(1/N) ≥ 1/4` (which is what the 3rd edition states).  `Chapter24.problem10_b'` proves
  `f(1/N) ≥ 1/4` for *every* `N ≥ 1`, so both readings are covered.
* **Problem 18(b).** The 4th edition's hypothesis `M/(M² − 1) ≤ 1` is the correct replacement
  for the 3rd edition's `M ≥ √2` (`Chapter24.problem17_b_counterexample` shows `M = √2` fails);
  `Fourth.Chapter24.problem18_b` proves the bound under exactly the 4th edition's hypothesis.
* **Problem 3(ii).** Likewise a correction already made in the 3rd-edition formalization: the
  Taylor series of `log(x − a)` at `0` needs `a < 0` (`Chapter24.problem3_ii` is stated for
  `a ≠ 0` using Lean's `log |·|`).
