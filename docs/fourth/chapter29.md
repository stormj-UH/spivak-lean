# Chapter 29 (Construction of the Real Numbers): 4th edition vs 3rd edition

4th edition pp. 588–600 (PDF pp. 602–614); 3rd edition pp. 578–590 (PDF pp. 590–602).
Same length, page for page.

## Text

The chapter text is **completely unchanged**.  A page-by-page comparison shows no
difference at all beyond OCR/typesetting noise: the motivation for describing a real number
by the set of rationals below it, the definition of a real number as a Dedekind cut
(conditions (1)–(4)), the examples (`{x : x < 0 or x² < 2}`, the cuts `α_q` of rationals,
the failures of (4)), `<` as proper inclusion, the least upper bound of a union, addition
and its properties, `−α` and the lemma that makes `α + (−α) = 0` work, the positive cuts,
multiplication for non-negative cuts and then in general, distributivity, inverses, the
verification of (1)–(11), and the final theorem that a complete ordered field exists are
all identical.  Lean: `SpivakCalculus/Chapter29.lean`.

## Chapter problems

Both editions have the same **2 problems** with the same parts and the same introductory
paragraph ("There are only two problems in this set…").  Nothing is new, changed, or
renumbered.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(a) | 1(a) | identical | `Chapter29.problem1_a_refl`, `problem1_a_symm`, `problem1_a_trans` (`IsCauchy`, `SeqEquiv`) |
| 1(b) | 1(b) | identical | `Chapter29.problem1_b`, `problem1_b_hint` (`cls`) |
| 1(c) | 1(c) | identical | `Chapter29.problem1_c_add_cauchy`, `problem1_c_add_wd`, `problem1_c_add_cls`, `problem1_c_mul_cauchy`, `problem1_c_mul_wd`, `problem1_c_mul_cls` |
| 1(d) | 1(d) | identical | `Chapter29.problem1_d_add`, `problem1_d_mul`, `problem1_d_zero`, `problem1_d_one`, `problem1_d_inverse`, `problem1_d_inv_exists`; independently of Mathlib's reals in `Chapter29Direct.problem1_d_add_direct`, `problem1_d_mul_direct`, `problem1_d_neg_direct`, `problem1_d_zero_direct`, `problem1_d_one_direct`, `problem1_d_inv_direct` |
| 1(e) | 1(e) | identical | `Chapter29.problem1_e` (`P`); directly: `Chapter29Direct.problem1_e_direct` |
| 1(f) | 1(f) | identical | `Chapter29.problem1_f` (`CauchyP`, `ConvergesP`); directly: `Chapter29Direct.problem1_f_direct` (summary `problem1_direct_summary`) |
| 2(a) | 2(a) | identical | `Chapter29.problem2_a`, `problem2_a_trans`, `problem2_a_trichotomy` (`Dec`, `lt`, `sup`); directly: `Chapter29DirectB.problem2_a_direct`, `problem2_a_trans_direct` |
| 2(b) | 2(b) | identical | `Chapter29.problem2_b_add`, `problem2_b_mul`, `problem2_b_neg`, `problem2_b_zero`, `problem2_b_one`, `problem2_b_inv`, `problem2_b_mul_inv`, `problem2_b_ordered`, `problem2_b_order`, `problem2_b_complete`, `problem2_b_naive_mul_fails`; directly: `Chapter29DirectB.problem2_b_add_direct`, `problem2_b_mul_direct`, `problem2_b_mulNN_direct`, `problem2_b_neg_direct`, `problem2_b_zero_direct`, `problem2_b_one_direct`, `problem2_b_inv_direct`, `problem2_b_mul_inv_direct`, `problem2_b_ordered_direct`, `problem2_b_order_direct`, `problem2_b_complete_direct`, `problem2_b_naive_mul_fails_direct` (summary `problem2_direct_summary`) |

Counts: **identical 8 parts, renumbered 0, changed 0, new 0.**

No new Lean file is needed for this chapter.
