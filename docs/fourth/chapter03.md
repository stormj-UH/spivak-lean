# Chapter 3 (Functions) and its Appendix (Ordered Pairs): 4th edition vs 3rd edition

4th ed. pp. 39–55 (PDF pp. 53–69), Appendix p. 54. 3rd ed. pp. 39–55 (PDF pp. 51–67).
Lean names without a prefix are in `Spivak.Chapter03` (files
`SpivakCalculus/Chapter03.lean`, `Chapter03ProblemsB.lean`, `Chapter03Audit.lean`).
Names prefixed `Fourth.` are in `Spivak.Fourth.Chapter03`
(`SpivakCalculus/Fourth/Chapter03.lean`).

## Text

The text of Chapter 3 is **unchanged** (the provisional definition of a
function, the examples, the formal definition as a set of ordered pairs,
`f + g`, `f · g`, `f ∘ g`, the identity `I`, the closing remarks).

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Provisional and formal definitions of a function; domain | same | identical | functions `ℝ → ℝ` throughout |
| `f + g`, `f · g`, `f/g`, `f ∘ g`, `I` | same | identical | `add_apply`, `mul_apply`, `comp_apply`, `comp_assoc`, `comp_not_comm`, `comp_id_id` |
| Worked examples (`x sin 1/x`, characteristic-type functions, polynomials, `S`, `P`, `s`) | same | identical | `S`, `P`, `s`, `charFun`, `hIrr` |

## Appendix: Ordered Pairs

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Definition `(a, b) = {{a}, {a, b}}` | same | identical | `kpair` |
| Theorem 1: if `(a,b) = (c,d)` then `a = c` and `b = d`, with the two-case proof | same | identical | `kpair_inj` |
| Problems | none in either edition | — | — |

## Problems

28 problems in both editions, with the same numbering throughout.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(vii) | 1(i)–(vii) | identical | `problem1_i`, `problem1_i_domain`, `problem1_ii`, `problem1_ii'`, `problem1_iii`, `problem1_iv`, `problem1_v`, `problem1_vi`, `problem1_vii` |
| 2(i)–(v) | 2(i)–(v) | identical | `problem2_i` … `problem2_v` |
| 3(i)–(v) | 3(i)–(v) | identical | `problem3_i` … `problem3_v` |
| 4(i)–(iv) | 4(i)–(iv) | identical | `problem4_i` … `problem4_iv` |
| 5(i)–(viii) | 5(i)–(viii) | identical | `problem5_i` … `problem5_viii` |
| 6(a), (b) | 6(a), (b) | identical | `lagrangeBasis`, `problem6_a_degree`, `problem6_a_eval`, `lagrangeInterp`, `problem6_b` |
| 7(a)–(d) | 7(a)–(d) | identical | `problem7_a`, `problem7_b`, `problem7_c`, `problem7_d_roots`, `problem7_d_even`, `problem7_d_odd` |
| **8** | 8 | **changed**: "satisfy `f(f(x)) = x` for all `x` **(for which this equation makes sense)**" — the 3rd edition asked for `f(f(x)) = x` "for all `x`" | `Fourth.problem8`, `Fourth.problem8_vacuous`; 3rd-ed. names `problem8`, `problem8_comp`, `problem8_only_if`, `problem8_vacuous_example` |
| 9(a)–(c) | 9(a)–(c) | identical | `charFun`, `problem9_a`, `problem9_b`, `problem9_c` |
| 10(a)–(d) | 10(a)–(d) | identical | `problem10_a`, `problem10_b`, `problem10_c`, `problem10_d`, `problem10_d_infinite` |
| 11(a)–(e) | 11(a)–(e) | identical | `problem11_a`, `problem11_b`, `problem11_c`, `H11d`, `problem11_d`, `H11e`, `problem11_e` |
| 12(a)–(d) | 12(a)–(d) | identical | `IsEven`, `IsOdd`, `even_add`, `odd_add`, `even_mul_even`, `odd_mul_odd`, `even_mul_odd`, `problem12_a`, `problem12_a_mixed`, `problem12_b`, `problem12_c`, `problem12_d` |
| 13(a), (b) | 13(a), (b) | identical | `problem13_a`, `problem13_b`, `exists_even_add_odd`, `even_add_odd_unique` |
| 14 | 14 | identical | `problem14` |
| 15(a), (b) | 15(a), (b) | identical | `problem15_a`, `problem15_b` |
| 16(a), (b) | 16(a), (b) | identical | `problem16_a`, `problem16_b` |
| 17(a)–(e) | 17(a)–(e) | identical | `problem17`, `problem17_zero`, `problem17_parts` |
| 18 | 18 | identical | `problem18` |
| 19(a)(i), (ii), (b) | 19 | identical | `problem19_a`, `problem19_b` |
| 20(a), (b) | 20(a), (b) | identical | `problem20_a`, `problem20_b`, `problem20_b_abs` |
| 21(a)–(d) | 21(a)–(d) | identical | `problem21` |
| 22(a), (b) | 22(a), (b) | identical | `problem22_a`, `problem22_b` |
| 23(a), (b) | 23(a), (b) | identical | `problem23` |
| 24(a), (b) | 24(a), (b) | identical | `problem24_a`, `problem24_b` |
| 25 | 25 | identical | `problem25` |
| 26 | 26 | identical | `problem26` |
| 27(a)–(c) | 27(a)–(c) | identical | `problem27_a`, `problem27_a_examples`, `problem27_b`, `problem27_c` |
| 28(a)–(e) | 28(a)–(e) | identical | `problem28_a`, `problem28_b`, `problem28_c`, `FunLt`, `problem28_d`, `problem28_e` |

## Summary

* identical: 27 problems (all parts), whole text, whole appendix
* renumbered: 0
* changed: 1 problem (8)
* new: 0
