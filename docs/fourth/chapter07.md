# Chapter 7 (Three Hard Theorems): 4th edition vs 3rd edition

4th ed. pp. 122–132 (PDF pp. 136–146). 3rd ed. pp. 120–130 (PDF pp. 132–142).
Lean names without a prefix are in `Spivak.Chapter07` (files `SpivakCalculus/Chapter07.lean`,
`Chapter07Problems.lean`, `Chapter07ProblemsB.lean`, `Chapter07Audit.lean`). Names prefixed
`Fourth.` are in `Spivak.Fourth.Chapter07` (`SpivakCalculus/Fourth/Chapter07.lean`).

## Text

The text is word-for-word the 3rd edition's; the only change is the cross-reference in the
discussion before Figure 12 ("as well as Problem 6-16", formerly 6-15, because of the new
Problem 6-15).

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Theorem 1 (IVT, zero) | Theorem 1 | identical | `theorem1`, `theorem1_general`, `theorem1_S` |
| Theorem 2 (bounded above) | Theorem 2 | identical | `theorem2`, `theorem2_S` |
| Theorem 3 (maximum) | Theorem 3 | identical | `theorem3`, `theorem3_S` |
| Examples (Figures 4–6) | same | identical | covered by the existing files |
| Theorems 4, 5 (IVT for `c`) | same | identical | `theorem4`, `theorem5`, `theorem4_S`, `theorem5_S` |
| Theorem 6, bounded below; boundedness | same | identical | `theorem6`, `abs_bounded`, `theorem6_S` |
| Theorem 7 (minimum) | same | identical | `theorem7`, `theorem7_S` |
| Theorem 8 (square roots), n-th roots | same | identical | `theorem8` |
| Theorem 9 (odd degree) | same | identical | `theorem9`, `poly_continuous`, `tail_bound` |
| Theorem 10 (even degree minimum) | same | identical | `theorem10`, `even_poly_lower` |
| Theorem 11 | same | identical | `theorem11` |
| Closing discussion (reference "Problem 6-16") | "Problem 6-15" | cross-reference renumbered | — |

## Problems

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `problem1_i` |
| 1(ii) | 1(ii) | identical | `problem1_ii` |
| 1(iii), 1(iv) | 1(iii), 1(iv) | identical | `problem1_iii_iv` |
| 1(v) | 1(v) | changed: the remark "(It will be necessary to consider several possibilities for `a`.)" becomes "(We assume `a > −1`, so that `−a − 1 < a + 1`; it will be necessary to consider several possibilities for `a`.)" | `problem1_v` (already assumes `-1 < a`, exactly the 4th-ed. hypothesis) |
| 1(vi) | 1(vi) | changed: "(Again assume `a > −1`.)" added | `problem1_vi` (assumes `-1 ≤ a`, which covers `a > −1`) |
| 1(vii) | 1(vii) | identical | `problem1_vii` |
| 1(viii) | 1(viii) | identical | `problem1_viii` |
| 1(ix) | 1(ix) | identical | `problem1_ix` |
| 1(x) | 1(x) | identical | `problem1_x` |
| 1(xi) | 1(xi) | identical | `problem1_xi` |
| 1(xii) | 1(xii) | identical | `problem1_xii` |
| 2(i)–(iv) | 2(i)–(iv) | identical | `problem2_i`, `problem2_ii`, `problem2_iii`, `problem2_iv` |
| 3(i), (ii) | 3(i), (ii) | identical | `problem3_i`, `problem3_ii` |
| 4(a) | 4(a) | identical | `problem4_a` |
| 4(b) | 4(b) | identical | `problem4_b`, `multiplicity_spivak` |
| 5 | 5 | identical | `problem5`, `problem5_S` |
| 6 | 6 | identical | `problem6` |
| 7 | 7 | identical | `problem7` |
| 8 | 8 | identical | `problem8` |
| 9(a), (b), (c) | 9(a), (b), (c) | identical | `problem9_a`, `problem9_b`, `problem9_c` |
| 10 | 10 | identical | `problem10`, `problem10_S` |
| 11 | 11 | identical | `problem11`, `problem11_S` |
| 12(a), (b) | 12(a), (b) | identical | `problem12_a`, `problem12_b`, `problem12_a_S`, `problem12_b_S` |
| 13(a) | 13(a) | identical | `problem13_a`, `sin_inv_hits` |
| 13(b) | 13(b) | identical | `problem13_b` |
| 13(c) | 13(c) | identical | `problem13_c` |
| 14(a) | 14(a) | identical | `problem14_a`, `problem14_a_norm`, `maxNorm_exists`, `maxNorm_exists_S` |
| 14(b) | 14(b) | identical | `problem14_b`, `problem14_b_strict` |
| 14(c) | 14(c) | identical | `problem14_c` |
| 15(a), (b) | 15(a), (b) | identical | `problem15_a`, `problem15_b` |
| **16(a)** | — | **new**: `f` continuous on `(a, b)`, `lim_{x→a⁺} f = lim_{x→b⁻} f = ∞` ⟹ `f` has a minimum on `(a, b)` | `Fourth.problem16_a` |
| **16(b)** | — | **new**: the same for `a = −∞` and/or `b = ∞` | `Fourth.problem16_b_bot`, `Fourth.problem16_b_top`, `Fourth.problem16_b_both` (helpers `Fourth.min_of_large_outside`, `Fourth.left_end`, `Fourth.right_end`, `Fourth.bot_end`, `Fourth.top_end`) |
| 17 | 16 | renumbered | `problem16` |
| 18 | 17 | renumbered | `problem17` |
| 19(a)–(e) | 18(a)–(e) | renumbered | `problem18_a`, `problem18_b`, `problem18_c`, `problem18_d`, `problem18_e`, `problem18_a_S`, `problem18_d_Icc`, `problem18_e_S` |
| 20(a), (b) | 19(a), (b) | renumbered (difficulty stars changed: 3rd `**19`, 4th `20`, `*(b)`) | `problem19_a`, `problem19_b`, `problem19_a_S` |
| 21(a)–(d) | 20(a)–(d) | renumbered (star: 3rd `**20`, 4th `*21`) | `problem20_a`, `problem20_b`, `problem20_c`, `problem20_c_three`, `problem20_d` |

## Summary

- Problems: 21 (4th) vs 20 (3rd). Identical: 15 problems (1–15), of which 1(v) and 1(vi) have
  the added hypothesis `a > −1` (already present in the existing Lean statements). Renumbered: 5
  (3rd 16–20 → 4th 17–21). New: 1 (Problem 16, two parts).
- Text: unchanged except for the cross-reference 6-15 → 6-16.
- No corrections to Spivak were needed.
