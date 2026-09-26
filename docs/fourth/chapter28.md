# Chapter 28 (Fields): 4th edition vs 3rd edition

4th edition pp. 581–587 (PDF pp. 595–601); 3rd edition pp. 571–577 (PDF pp. 583–589).
Same length; one line of the text crosses the p. 583/584 boundary differently from
3rd-ed p. 573/574, but the wording is the same.

## Text

The chapter text is **unchanged**: the definition of a field by conditions (1)–(7), the
remarks that (1)–(7) are P1–P9, the elementary consequences (`0 + a = a`, uniqueness of
`0` and `1`, uniqueness of negatives, `a · 0 = 0`, `(−a)(−b) = ab`, no zero divisors), the
examples `Q`, `R`, `C`, `F₁ = {a + b√2}`, `F₂ = {0, 1}`, `F₃ = {(a, a) : a ∈ R}`, the
definition of an ordered field by (8)–(10), the examples and non-examples (`C` and `F₂`
cannot be ordered), completeness (11) and the closing remark that no assumptions about `Q`
would be necessary if one really began from the beginning.  Lean:
`SpivakCalculus/Chapter28.lean`.

The 4th edition prints the abstract operations with a bold `+` and a raised `·` where the
3rd edition used `⊕` and `⊙`; this is typographical only.

## Chapter problems

Both editions have **11 problems** with the same numbering and the same parts.  Nothing is
new or renumbered; two problems gain a clarifying phrase.

* **7** — "Show that **for any α and β in F** the equations … can be solved for `x` and `y`
  **in F**" (3rd: "Show that the equations … can be solved for `x` and `y`").  The existing
  `Chapter28.problem7` already quantifies over `α β : F` and produces `x y : F`.
* **9(a)** — the 4th edition adds "(Here `2 = 1 + 1` and `4 = 2 + 2`.)"  `Chapter28.problem9_a`
  already writes the solution as `(−b + r)/(1 + 1)` and uses `4 = 2 + 2` in the
  discriminant.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1 | 1 | identical | `Chapter28.problem1_rule`, `problem1_tables`, `problem1_a` (field), `problem1_b` (not orderable) |
| 2 | 2 | identical | `Chapter28.problem2` |
| 3 | 3 | identical | `Chapter28.problem3` |
| 4(a) | 4(a) | identical | `Chapter28.problem4_a` |
| 4(b) | 4(b) | identical | `Chapter28.problem4_b` |
| 5(a) | 5(a) | identical | `Chapter28.problem5_a` (`ones`, `ones_eq_cast`, `ones_add`) |
| 5(b) | 5(b) | identical | `Chapter28.problem5_b` |
| 6(a) | 6(a) | identical | `Chapter28.problem6_a` |
| 6(b) | 6(b) | identical | `Chapter28.problem6_b` |
| 7 | 7 | changed (wording: "for any α and β in F … in F") | `Chapter28.problem7` |
| 8(a) | 8(a) | identical | `Chapter28.problem8_a` |
| 8(b) | 8(b) | identical | `Chapter28.problem8_b` |
| 9(a) | 9(a) | changed (adds "Here 2 = 1 + 1 and 4 = 2 + 2") | `Chapter28.problem9_a` |
| 9(b) | 9(b) | identical | `Chapter28.problem9_b` |
| 10(a) | 10(a) | identical | `Chapter28.problem10_a` (`extAdd`, `extMul`) |
| 10(b) | 10(b) | identical | `Chapter28.problem10_b` |
| 10(c) | 10(c) | identical | `Chapter28.problem10_c` |
| 11(a) | 11(a) | identical | `Chapter28.problem11_a`, `problem11_a_two_sided` |
| 11(b) | 11(b) | identical | `Chapter28.problem11_b`, `problem11_b_not_comm` |

Counts: **identical 17 parts, renumbered 0, changed 2 (7, 9(a) — wording only), new 0.**

No new Lean file is needed for this chapter.
