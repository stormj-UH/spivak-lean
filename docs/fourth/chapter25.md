# Chapter 25 (Complex Numbers): 4th edition vs 3rd edition

4th edition pp. 526–540 (PDF pp. 540–554); 3rd edition pp. 517–531 (PDF pp. 529–543).
The two chapters are the same length, page for page.

## Text

The chapter text is **unchanged**.  A page-by-page comparison of 4th-ed pp. 526–538 with
3rd-ed pp. 517–529 shows no difference beyond typesetting: the motivation from
`x² + 1 = 0` and the quadratic formula, the definition of a complex number as an ordered
pair, P1–P9 and the proofs, the convention `(a, 0) = a`, `i = (0, 1)`, the impossibility of
P10–P12, conjugation and absolute value with **Theorem 1** (1)–(9) and the strict triangle
inequality, polar form and arguments, De Moivre's Theorem, **Theorem 2** (exactly `n` `n`-th
roots) and its proof, the cube roots of `i` and of `2 + 11i`, the statement of the
Fundamental Theorem of Algebra and the forward reference to Problem 26-5 are all identical.
Lean: `SpivakCalculus/Chapter25.lean`.

## Chapter problems

Both editions have **12 problems** with the same numbering and the same parts.  Two are
reworded (neither changes what is asked in substance, but both make an implicit
multiplicity explicit); nothing is new and nothing is renumbered.

* **1** — "Find the absolute value and **argument(s)**" (3rd: "argument").  The 4th edition
  asks for *all* arguments; `Chapter25.isArg_iff` already says these are `θ₀ + 2kπ`, and
  `Fourth.Chapter25.problem1_*_args` spells this out for each of (i)–(v).
* **6** — the 4th edition adds "(Note that there may be more than one answer, because `√i`
  and `√(−i)` both have two different possible values.)"  The two answers are the
  reflection of `z` in the line `y = x` and the reflection in the line `y = −x`
  (`Fourth.Chapter25.problem6_values`, `problem6_reflection_xy`,
  `problem6_reflection_neg_xy`).  The 3rd-edition `Chapter25.problem6_general` already
  covered the general choice of roots.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | changed (all arguments asked for) | `Chapter25.problem1_i`; `Fourth.Chapter25.problem1_i_args` |
| 1(ii) | 1(ii) | changed (all arguments) | `Chapter25.problem1_ii`; `Fourth.Chapter25.problem1_ii_args` |
| 1(iii) | 1(iii) | changed (all arguments) | `Chapter25.problem1_iii`; `Fourth.Chapter25.problem1_iii_args` |
| 1(iv) | 1(iv) | changed (all arguments) | `Chapter25.problem1_iv`; `Fourth.Chapter25.problem1_iv_args` |
| 1(v) | 1(v) | changed (all arguments) | `Chapter25.problem1_v`; `Fourth.Chapter25.problem1_v_args` |
| 2(i) | 2(i) | identical | `Chapter25.problem2_i` |
| 2(ii) | 2(ii) | identical | `Chapter25.problem2_ii` |
| 2(iii) | 2(iii) | identical | `Chapter25.problem2_iii` |
| 2(iv) | 2(iv) | identical | `Chapter25.problem2_iv` |
| 2(v) | 2(v) | identical | `Chapter25.problem2_v` |
| 3(i) | 3(i) | identical | `Chapter25.problem3_i` |
| 3(ii) | 3(ii) | identical | `Chapter25.problem3_ii` (with `norm_eq_norm_iff`) |
| 3(iii) | 3(iii) | identical | `Chapter25.problem3_iii` |
| 3(iv) | 3(iv) | identical | `Chapter25.problem3_iv_empty`, `problem3_iv_segment`, `problem3_iv_ellipse`, `problem3_iv_circle` |
| 3(v) | 3(v) | identical | `Chapter25.problem3_v` |
| 4 | 4 | identical | `Chapter25.problem4` |
| 5 | 5 | identical | `Chapter25.problem5`, `problem5_geometric` |
| *6 | 6 | changed (note on the two values of each square root) | `Chapter25.problem6_hint`, `problem6`, `problem6_general`; `Fourth.Chapter25.problem6_values`, `problem6_reflection_xy`, `problem6_reflection_neg_xy` |
| 7(a) | 7(a) | identical | `Chapter25.problem7_a`, `problem7_a'`, `problem7_a_even` |
| 7(b) | 7(b) | identical | `Chapter25.problem7_b` |
| *8(a) | *8(a) | identical | `Chapter25.problem8_a` (`exists_sqrt_int`, `rat_form_unique`) |
| *8(b) | *8(b) | identical | `Chapter25.problem8_b_conj_conj`, `problem8_b_fixed`, `problem8_b_add`, `problem8_b_neg`, `problem8_b_mul`, `problem8_b_inv` |
| *8(c) | *8(c) | identical | `Chapter25.problem8_c` |
| 9 | 9 | identical | `Chapter25.problem9`, `problem9_smallest` |
| *10(a) | *10(a) | identical | `Chapter25.problem10_a`, `problem10_a_int` |
| *10(b) | *10(b) | identical | `Chapter25.problem10_b` (`IsPrimitiveS`, `card_primitiveS`) |
| *10(c) | *10(c) | identical | `Chapter25.problem10_c` |
| *11(a) | *11(a) | identical | `Chapter25.problem11_a` |
| *11(b) | *11(b) | identical | `Chapter25.problem11_b` |
| *12 | *12 | identical | `Chapter25.problem12`, `problem12_wlog` |

Counts: **identical 26 parts, renumbered 0, changed 6 parts (problems 1(i)–(v) and 6),
new 0.**

New Lean: `SpivakCalculus/Fourth/Chapter25.lean`.
