# Chapter 2 (Numbers of Various Sorts): 4th edition vs 3rd edition

4th ed. pp. 21–35 (PDF pp. 35–49). 3rd ed. pp. 21–35 (PDF pp. 33–47).
Lean names without a prefix are in `Spivak.Chapter02` (files
`SpivakCalculus/Chapter02.lean`, `Chapter02ProblemsB.lean`). Names prefixed
`Fourth.` are in `Spivak.Fourth.Chapter02` (`SpivakCalculus/Fourth/Chapter02.lean`).

## Text

The text of Chapter 2 (induction, the well-ordering principle, complete
induction, `ℕ ⊂ ℤ ⊂ ℚ ⊂ ℝ`, the irrationality of `√2`, the closing remarks) is
**unchanged**.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Principle of mathematical induction (both formulations) | same | identical | `Nat.rec`-based arguments throughout; `sum_range_id` is the worked example `1 + ⋯ + n = n(n+1)/2` |
| Well-ordering principle | same | identical | `wellOrdering` |
| Principle of complete induction | same | identical | `completeInduction` |
| Recursive definitions, `n!`, `Σ`-notation | same | identical | `factorial_succ`, `factorial_one`, `sum_succ` |
| `√2` is irrational | same | identical | `sqrt_two_irrational`, `even_sq`, `odd_sq`, `even_of_even_sq` |

## Problems

28 problems in both editions, with the same numbering throughout.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i), (ii) | 1(i), (ii) | identical | `problem1_i`, `problem1_ii` |
| 2(i), (ii) | 2(i), (ii) | identical | `problem2_i`, `problem2_ii` |
| **3 (the definition of `C(n,k)`)** | 3 | **changed**: the 4th edition adds "and for `k < 0` or `k > n` we just define the binomial coefficient to be `0`" | `Fourth.binom`, `Fourth.binom_natCast`, `Fourth.binom_neg`, `Fourth.binom_gt`, `Fourth.binom_zero_right` |
| **3(a)** | 3(a) | **changed**: with the new convention, `C(n+1,k) = C(n,k−1) + C(n,k)` now holds for *every* integer `k` (3rd ed.: only for `1 ≤ k ≤ n`) | `Fourth.problem3_a`, `Fourth.problem3_a_edges`; 3rd-ed. name `problem3_a` |
| 3(b) | 3(b) | identical | `problem3_b`, `problem3_b'`, `problem3_b_rat` |
| 3(c) | 3(c) | identical | `problem3_c` |
| 3(d) (binomial theorem) | 3(d) | identical | `problem3_d` |
| 3(e)(i)–(iv) | 3(e)(i)–(iv) | identical | `problem3_e_i`, `problem3_e_ii`, `problem3_e_iii_iv` |
| 4(a), (b) | 4(a), (b) | identical | `problem4_a`, `problem4_b` |
| 5(a), (b) | 5(a), (b) | identical | `problem5_a`, `problem5_b` |
| 6(i)–(iv) | 6(i)–(iv) | identical | `problem6_telescope`, `problem6_telescope_sum`, `problem6_i`, `problem6_ii`, `problem6_iii`, `problem6_iv` |
| 7 (incl. the table of `Σkᵖ`, `p ≤ 10`, and the reference to Problem 27-17) | 7 | identical | `problem7`, `problem7_second`, `problem7_faulhaber`, `problem7_leading_term` |
| 8 | 8 | identical | `problem8` |
| 9 | 9 | identical | `problem9` |
| 10 | 10 | identical | `problem10` |
| 11 | 11 | identical | `problem11` |
| 12(a)–(d) | 12(a)–(d) | identical | `problem12_a`, `problem12_a'`, `problem12_b`, `problem12_b'`, `problem12_c`, `problem12_d` |
| 13(a), (b) | 13(a), (b) | identical | `problem13_a_three`, `problem13_a_five`, `problem13_a_six`, `problem13_a_four_not`, `problem13_b_two`, `problem13_b_three` |
| 14(a), (b) | 14(a), (b) | identical | `problem14_a`, `problem14_b` |
| 15(a), (b) | 15(a), (b) | identical | `problem15`, `problem15'` |
| 16(a)–(c) | 16(a)–(c) | identical | `problem16_a`, `problem16_a'`, `problem16_b`, `problem16_b'`, `problem16_c` |
| 17(a)–(d) | 17(a)–(d) | identical | `problem17_a`, `problem17_b`, `problem17_c`, `problem17_d` |
| 18(a)–(c) | 18(a)–(c) | identical | `problem18_a`, `problem18_b`, `problem18_c`, `problem18_c_poly` |
| 19 (Bernoulli) | 19 | identical | `problem19`, `problem19_trivial_case` |
| 20 (Fibonacci) | 20 | changed (cross-reference only): the closing sentence now refers to Problem **24-16** (3rd ed.: 24-15) | `problem20`, `sqrt5_sq` |
| 21 (general Schwarz) | 21 | identical | `problem21` |
| 22(a)–(c) (AM–GM) | 22(a)–(c) | identical | `problem22`, `problem22_a`, `problem22_eq`, `problem22_b`, `problem22_c`, `amgm_two'` |
| 23 | 23 | identical | `problem23_add`, `problem23_mul` |
| 24 | 24 | identical | `problem24_rec`, `problem24_distrib`, `problem24_one`, `problem24_comm`, `problem24_a`, `problem24_b`, `problem24_c`, `rmul`, `rmul_eq_mul` |
| 25(a)(i)–(v), (b)(i), (ii) | 25 | identical | `Inductive`, `problem25_a_i` … `problem25_a_v`, `IsNat'`, `problem25_b_i`, `problem25_b_ii` |
| 26 (towers of Hanoi) | 26 | identical | `hanoi`, `problem26`, `problem26_lower`, `problem26_upper` |
| 27 (the 17 professors) | 27 | identical | `problem27`, `problem27_seventeen` |
| 28 | 28 | identical | `problem28`, `EveryoneKnows`, `everyoneKnows_iter` |

## Summary

* identical: 27 problems (all parts), whole text
* renumbered: 0
* changed: the definition preceding Problem 3 and Problem 3(a); 1 cross-reference (20)
* new: 0
