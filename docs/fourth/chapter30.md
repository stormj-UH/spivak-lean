# Chapter 30 (Uniqueness of the Real Numbers): 4th edition vs 3rd edition

4th edition pp. 601–606 (PDF pp. 615–620); 3rd edition pp. 591–596 (PDF pp. 603–608).
Same length, page for page.  (The Suggested Reading follows immediately in both.)

## Text

The chapter text is **completely unchanged**: the question whether there are complete
ordered fields other than `R`, the "silly" example `F₃`, the fully general notion of a
function as a collection of ordered pairs with its domain and the phrase "a function from
`A` to `B`", the five examples (`sin` on `R`, `sin` and `exp` on `C`, the argument function
`θ`, and the pairs `(a, (a, a))`), conditions (1)–(4) and the **Definition** of an
isomorphism (and of an isomorphism of ordered fields), the construction of `f` on the
natural numbers, the integers and the rationals of `F`, the Archimedean property of `F`,
the definition of `f(x) = sup{f(r) : r rational, r < x}`, and **Theorem 1** (every complete
ordered field is isomorphic to `R`) with its proof are identical.  Lean:
`SpivakCalculus/Chapter30.lean`.

## Chapter problems

Both editions have the same **5 problems** with the same parts.  Nothing is new, changed,
or renumbered; even the hint in Problem 4 still points at Problem 3-17.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(a) | 1(a) | identical | `Chapter30.problem1_a_zero`, `problem1_a_one`, `problem1_a`; for abstract operations `problem1_a_ops` |
| 1(b) | 1(b) | identical | `Chapter30.problem1_b`; for abstract operations `problem1_b_ops` |
| 2(a) | 2(a) | identical | `Chapter30.problem2_a` |
| 2(b) | 2(b) | identical | `Chapter30.problem2_b` |
| 2(c) | 2(c) | identical | `Chapter30.problem2_c` |
| 2(d) | 2(d) | identical | `Chapter30.problem2_d` (`IsOrderedIsomorphism`, `complete_of_strictMono`) |
| 3 | 3 | identical | `Chapter30.problem3`, `problem3_ordered` |
| 4 | 4 | identical | `Chapter30.problem4`, `problem4_existsUnique` (with `real_iso_eq_id`) |
| 5 | 5 | identical | `Chapter30.problem5` |

Counts: **identical 9 parts, renumbered 0, changed 0, new 0.**

No new Lean file is needed for this chapter.
