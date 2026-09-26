# Chapter 9 (Derivatives): 4th edition vs 3rd edition

4th edition pp. 149–167 (PDF pp. 163–181); 3rd edition pp. 147–165.

## Text

The text is the same as in the 3rd edition. There are no new or changed definitions,
theorems, proofs or examples. The only differences are small rewordings, for example
"A similar difficulty arises for this function" on p. 157. Figures 1–22 carry the same
numbers. Lean: `SpivakCalculus/Chapter09.lean` (`HasDerivAtPoint`, `theorem1`,
`HasSecondDerivAtPoint`, …).

## Problems

The 4th edition has the same 30 problems in the same order. The differences are:

* The stars have been removed from Problems 15, 22(a), 23, 24, 28 and 29. Problems 18 and
  22(b) keep theirs.
* 12(c) is reworded as "Suppose, instead, that B always stays …". The content is the same.
* 22(b) gains a paragraph explaining what `lim_{h,k→0⁺}` means, noting that only positive
  `h` and `k` are allowed. The statement is unchanged. `problem22_b` already quantifies
  over `0 < h, 0 < k`.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(a) | 1(a) | identical | `Chapter09.problem1_a` |
| 1(b) | 1(b) | identical | `Chapter09.problem1_b` |
| 2(a) | 2(a) | identical | `Chapter09.problem2_a` |
| 2(b) | 2(b) | identical | `Chapter09.problem2_b` |
| 3 | 3 | identical | `Chapter09.problem3` |
| 4 | 4 | identical | `Chapter09.problem4` |
| 5 | 5 | identical | `Chapter09.problem5` |
| 6(a) | 6(a) | identical | `Chapter09.problem6_a` |
| 6(b) | 6(b) | identical | `Chapter09.problem6_b` |
| 7(a)–(d) | 7(a)–(d) | identical | `Chapter09.problem7` |
| 8(a) | 8(a) | identical | `Chapter09.problem8_a` |
| 8(b) | 8(b) | identical | `Chapter09.problem8_b` |
| 8(c) | 8(c) | identical | `Chapter09.problem8_c` |
| 9(i)–(iii) | 9(i)–(iii) | identical | `Chapter09.problem9_i`, `problem9_ii`, `problem9_iii` |
| 10 | 10 | identical | `Chapter09.problem10` |
| 11(a) | 11(a) | identical | `Chapter09.problem11_a` |
| 11(b) | 11(b) | identical | `Chapter09.problem11_b` |
| 11(c) | 11(c) | identical | `Chapter09.problem11_c` |
| 12(a),(b) | 12(a),(b) | identical | `Chapter09.problem12_b` (states (a) as its hypothesis) |
| 12(c) | 12(c) | identical (reworded) | `Chapter09.problem12_c` |
| 13 | 13 | identical | `Chapter09.problem13` |
| 14 | 14 | identical | `Chapter09.problem14` |
| 15(a) | *15(a) | identical (star removed) | `Chapter09.problem15_a` |
| 15(b) | *15(b) | identical (star removed) | `Chapter09.problem15_b` |
| 16 | 16 | identical | `Chapter09.problem16` |
| 17 | 17 | identical | `Chapter09.problem17` |
| *18 | *18 | identical | `Chapter09.problem18` |
| 19(a) | 19(a) | identical | `Chapter09.problem19_a` |
| 19(b) | 19(b) | identical | `Chapter09.problem19_b` |
| 20(a) | 20(a) | identical | `Chapter09.problem20_a` |
| 20(b) | 20(b) | identical | `Chapter09.problem20_b` |
| 21(a) | 21(a) | identical | `Chapter09.problem21_a` |
| 21(b) | 21(b) | identical | `Chapter09.problem21_b` |
| 22(a) | *22(a) | identical (star removed) | `Chapter09.problem22_a` |
| **22(b) | **22(b) | identical (explanatory note added) | `Chapter09.problem22_b` |
| 23 | *23 | identical (star removed) | `Chapter09.problem23` |
| 24 | *24 | identical (star removed) | `Chapter09.problem24` |
| 25 | 25 | identical | `Chapter09.problem25`, `Chapter09.problem25_odd` |
| 26(i)–(iv) | 26(i)–(iv) | identical | `Chapter09.problem26` |
| 27 | 27 | identical | `Chapter09.problem27`, `Chapter09.problem27_formula` |
| 28(a) | *28(a) | identical (star removed) | `Chapter09.problem28_a` |
| 28(b) | *28(b) | identical (star removed) | `Chapter09.problem28_b` |
| 29 | *29 | identical (star removed) | `Chapter09.problem29` |
| 30(i)–(x) | 30(i)–(x) | identical | `Chapter09.problem30_i` … `Chapter09.problem30_x` |

**Counts:** 30 problems. All 30 are identical, with none renumbered, changed or new.
There is nothing new to formalize, so this chapter has no `Fourth/Chapter09*.lean` file.
