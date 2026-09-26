# Chapter 1 (Basic Properties of Numbers): 4th edition vs 3rd edition

4th ed. pp. 3–20 (PDF pp. 17–34). 3rd ed. pp. 3–20 (PDF pp. 15–32).
Lean names without a prefix are in `Spivak.Chapter01` (file `SpivakCalculus/Chapter01.lean`).
Names prefixed `Fourth.` are in `Spivak.Fourth.Chapter01`
(`SpivakCalculus/Fourth/Chapter01.lean`).

## Text

The text of Chapter 1 (P1–P12, the worked deductions, the discussion of `|·|`,
the closing remarks) is **word for word the same** in the two editions; there
are no new or changed definitions, theorems, proofs, examples or figures.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| P1–P9 (field axioms) and the deductions from them | same | identical | `theorem1`, `eq_zero_of_add_self_eq`, `eq_of_mul_eq_mul_left'`, `eq_zero_or_eq_zero_of_mul_eq_zero'`, `mul_zero'`, `neg_mul'`, `neg_mul_neg'` |
| P10–P12 (`P`, `<`) and the deductions | same | identical | `lt_trans'`, `add_lt_add_right'`, `mul_pos_of_neg_of_neg'`, `sq_pos_of_ne_zero`, `one_pos'` |
| Theorem 1 (`\|a + b\| ≤ \|a\| + \|b\|`) and its proof | same | identical | `theorem1`, `theorem1_eq_iff` |
| Worked factorizations / `x² − y² = (x − y)(x + y)` etc. | same | identical | `factor_quadratic`, `sample_quadratic` |

## Problems

25 problems in both editions, with the same numbering throughout.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(vi) | 1(i)–(vi) | identical | `problem1_i`, `problem1_ii`, `problem1_iii`, `problem1_iv`, `problem1_v`, `problem1_vi`, `problem1_vi'` |
| 2 | 2 | identical | `problem2_valid_step`, `problem2_invalid_conclusion`, `problem2_cancellation` |
| 3(i)–(vi) | 3(i)–(vi) | identical | `problem3_i`, `problem3_ii`, `problem3_iii`, `problem3_iv`, `problem3_v`, `problem3_vi`, `problem3_vi'` |
| 4(i)–(xiv) | 4(i)–(xiv) | identical | `problem4_i` … `problem4_xiv` |
| 5(i)–(x) | 5(i)–(x) | identical | `problem5_i` … `problem5_x` |
| 6(a)–(d) | 6(a)–(d) | identical | `problem6_a`, `problem6_b`, `problem6_c`, `problem6_d` |
| 7 | 7 | identical | `problem7`, `problem7_amgm` |
| 8 (P′10–P′13) | 8 | identical | `problem8_P10`, `problem8_P11`, `problem8_P12` |
| 9(i)–(v) | 9(i)–(v) | identical | `problem9_i` … `problem9_v` |
| 10(i)–(iv) | 10(i)–(iv) | identical | `problem10_i` … `problem10_iv` |
| 11(i)–(viii) | 11(i)–(viii) | identical | `problem11_i` … `problem11_viii` |
| 12(i)–(vii) | 12(i)–(vii) | identical | `problem12_i` … `problem12_vii`, `problem12_vii_eq`, `problem12_vii_eq_of_same_sign`, `problem12_vii_eq_iff` |
| 13 | 13 | identical | `problem13_max`, `problem13_min`, `problem13_max3`, `problem13_max3_formula`, `problem13_min3_formula` |
| 14(a)–(c) | 14(a)–(c) | identical | `problem14_a`, `problem14_b`, `problem14_b'`, `problem14_c` |
| 15 | 15 | identical | `problem15_i`, `problem15_ii` |
| 16(a)–(d) | 16(a)–(d) | changed (cross-reference only): the closing remark now says the proof "is contained in Problem **11-63**" (3rd ed.: Problem 11-57) | `problem16_a_sq`, `problem16_a_cube`, `problem16_b`, `problem16_c`, `problem16_d` |
| 17(a)–(c) | 17(a)–(c) | identical | `problem17_a_lb`, `problem17_a_attained`, `problem17_b_lb`, `problem17_b_attained`, `problem17_c_lb`, `problem17_c_attained` |
| 18(a)–(e) | 18(a)–(e) | identical | `problem18_a`, `problem18_b`, `problem18_b'`, `problem18_c`, `problem18_d`, `problem18_e_lb`, `problem18_e_attained`, `problem18_e_general` |
| 19 (statement of the Schwarz inequality) | 19 | identical | `problem19` |
| **19(a)** | 19(a) | **changed**: "if `x₁ = λy₁` and `x₂ = λy₂` for some number `λ **≥ 0**`" (the 3rd edition said only "for some number `λ`", which makes the equality claim false, e.g. `λ = −1`) | `Fourth.problem19_a`, `Fourth.problem19_a_zero`, `Fourth.problem19_a_strict`, `Fourth.problem19_d_neg_example`; the 3rd-ed. names are `problem19_a`, `problem19_a_eq`, `problem19_a_neg`, `problem19_a_zero`, `problem19_a_strict` |
| 19(b) | 19(b) | identical | `problem19_b` |
| 19(c) | 19(c) | identical | `problem19_c` |
| **19(d)** | 19(d) | **changed**: "equality holds only when `y₁ = y₂ = 0` or when there is a number `λ **≥ 0**` such that `x₁ = λy₁` and `x₂ = λy₂`" | `Fourth.problem19_d`, `Fourth.problem19_d_iff`; 3rd-ed. name `problem19_d`, `problem19_d'` |
| 20 | 20 | identical | `problem20_add`, `problem20_sub` |
| 21 | 21 | identical | `problem21` |
| 22 | 22 | identical | `problem22` |
| 23 | 23 | identical | `problem23` |
| 24(a)–(c) | 24(a)–(c) | identical | `problem24_a`, `problem24_b`, `problem24_c`, `spivakSum`, `SumTree` |
| 25 | 25 | identical | `problem25_one_add_one`, `problem25_add_table`, `problem25_mul_table`, `problem25_one_ne_zero` |

## Summary

* identical: 24 problems (all parts), whole text
* renumbered: 0
* changed: 2 problem parts (19(a), 19(d)) + 1 cross-reference (16)
* new: 0
