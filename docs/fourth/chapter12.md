# Chapter 12 (Inverse Functions): 4th edition vs 3rd edition

4th edition pp. 230–252 (PDF pp. 244–266), appendix pp. 244–252; 3rd edition pp. 227–249,
appendix pp. 241–249.  The pagination runs exactly three pages ahead of the 3rd edition
from the first page of the chapter to the last page of the appendix.

## Text

The chapter text is unchanged.  The Definition of *one-one*, the Definition of the
*inverse*, Theorems 1–5 with their proofs, the worked examples (`g(x) = x²`, `x ≥ 0`;
the graph-reflection discussion; the modification of the identity function that swaps `3`
and `5`; `gₙ(x) = x^{1/n}` and the derivative of `xᵃ` for rational `a`) and the figures
all agree word for word with the 3rd edition.  Lean: `SpivakCalculus/Chapter12.lean`.

The appendix text is unchanged in substance.  Two cosmetic differences: the 4th edition
writes the degenerate case of the tangent line as `c'(a) = (0, 0)` rather than `c'(a) = 0`
(likewise "curves `c` with `c'` never equal to `(0, 0)`" in Problem 2), and the internal
cross-references are renumbered (`(∗)` is now "on page 246"; Problem 21 cites
"Problems 14-14 and 19-16" where the 3rd edition cited "14-17 and 19-15").
Lean: `SpivakCalculus/Chapter12Appendix.lean`, `Chapter12AppendixB.lean`.

## Chapter problems

The 4th edition has **27** problems against the 3rd edition's 26.  One problem is new
(**10**, a follow-up to the new Problem 10-17) and one is changed (**\*12**, which adopts
the correction to the 3rd edition's \*21).  The 3rd edition's 20 and 21 are moved up to
11 and 12; everything from 3rd-ed 10 onwards is therefore renumbered (10 → 13,
11 → 14, …, 19 → 22, 22 → 23, …, 26 → 27).  Problem 13 now cites "Problem 10-19" for the
Schwarzian derivative (3rd: 10-17) and Problem 21 cites "Problems 14-14 and 19-16".

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `Chapter12.problem1_i` |
| 1(ii) | 1(ii) | identical | `Chapter12.problem1_ii` |
| 1(iii) | 1(iii) | identical | `Chapter12.problem1_iii` |
| 1(iv) | 1(iv) | identical | `Chapter12.problem1_iv` (with `f1iv`, `g1iv`) |
| 1(v) | 1(v) | identical | `Chapter12.problem1_v` (`cycle`, `cyclePerm_apply`) |
| 1(vi) | 1(vi) | identical | `Chapter12.problem1_vi` |
| 1(vii) | 1(vii) | identical | `Chapter12.problem1_vii` (`swapDigits`) |
| 1(viii) | 1(viii) | identical | `Chapter12.problem1_viii` |
| 2(i)–(iv) | 2(i)–(iv) | identical | `Chapter12.problem2_i` … `problem2_iv` (`inv_graph`) |
| 3 | 3 | identical | `Chapter12.problem3`, `problem3_anti` |
| 4 | 4 | identical | `Chapter12.problem4` |
| 5(a) | 5(a) | identical | `Chapter12.problem5_a` |
| 5(b) | 5(b) | identical | `Chapter12.problem5_b` |
| 6 | 6 | identical | `Chapter12.problem6`, `problem6_inverse` |
| 7(i)–(iv) | 7(i)–(iv) | identical | `Chapter12.problem7_i` … `problem7_iv`; `Chapter12Audit.problem7_i_iff` … `problem7_iv_iff` |
| 8 | 8 | identical | `Chapter12.problem8` |
| 9 | 9 | identical | `Chapter12.problem9` |
| **10** | — | **new** | `Fourth.Chapter12.problem10`, `problem10_at`, `problem10_needed` |
| 11 | 20 | renumbered | `Chapter12.problem20` |
| *12 | *21 | **changed** (hypothesis corrected to `f'(f⁻¹(x)) ≠ 0`) | `Chapter12.problem21`, `Chapter12.problem21_literal_false` |
| 13(a),(b) | 10(a),(b) | renumbered (cites 10-19) | `Chapter12.problem10` |
| *14(a) | *11(a) | renumbered | `Chapter12.problem11` |
| *14(b) | *11(b) | renumbered | `Chapter12.problem11` |
| *14(c) | *11(c) | renumbered | `Chapter12.problem11_c` |
| 15(a) | 12(a) | renumbered | `Chapter12.problem12_a` |
| 15(b) | 12(b) | renumbered | `Chapter12.problem12_b` |
| *15(c) | *12(c) | renumbered | `Chapter12.problem12_c`, `problem12_c_unique`, `problem12_c_exists` |
| 16(a) | 13(a) | renumbered | `Chapter12.problem13_a` |
| 16(b) | 13(b) | renumbered | `Chapter12.problem13_b` |
| 16(c) | 13(c) | renumbered | `Chapter12.problem13_c` |
| 17(a) | 14(a) | renumbered | `Chapter12.problem14_a` |
| 17(b) | 14(b) | renumbered | `Chapter12.problem14_b`, `problem14_b'` |
| 18 | 15 | renumbered | `Chapter12.problem15` |
| 19 | 16 | renumbered | `Chapter12.problem16` |
| 20 | 17 | renumbered | `Chapter12.problem17` |
| 21 | 18 | renumbered (cites 14-14, 19-16) | `Chapter12.problem18` |
| 22(i) | 19(i) | renumbered | `Chapter12.problem19_i` |
| 22(ii) | 19(ii) | renumbered | `Chapter12.problem19_ii` |
| 23(a) | 22(a) | renumbered | `Chapter12.problem22_a` |
| 23(b) | 22(b) | renumbered | `Chapter12.problem22_b` |
| 23(c) | 22(c) | renumbered | `Chapter12.problem22_c` |
| *24(a) | *23(a) | renumbered | `Chapter12.problem23_a` |
| *24(b) | *23(b) | renumbered | `Chapter12.problem23_b`; `Chapter12Audit.problem23_b_family` |
| *24(c) | *23(c) | renumbered | `Chapter12.problem23_c` |
| *25 | *24 | renumbered | `Chapter12.problem24` (`antiReflect`) |
| 26(a) | 25(a) | renumbered | `Chapter12.problem25_a` |
| 26(b) | 25(b) | renumbered | `Chapter12.problem25_b` |
| 26(c) | 25(c) | renumbered | `Chapter12.problem25_c` |
| *27(a) | *26(a) | renumbered | `Chapter12.problem26_a` |
| *27(b) | *26(b) | renumbered | `Chapter12.problem26_b` |

**Counts (chapter):** 27 problems — 16 identical (1–9), 9 renumbered (11, 13–27), 1
changed (\*12), 1 new (10).

## Appendix problems (Parametric Representation of Curves)

Ten problems in both editions, with the same numbering.  Problem 3's hypothesis changes,
Problem 8 gains a new part (c), and Problems 8(d)/(e) and 9 silently adopt the two
corrections that the 3rd-edition formalization had already had to make.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| App 1(a),(b) | App 1(a),(b) | identical | `Chapter12.Appendix.problem1` |
| App 2 | App 2 | identical (`c'(0) = (0,0)`) | `Chapter12.Appendix.problem2` |
| App 3(a) | App 3(a) | **changed**: hypothesis is "`u` is one-one", not "`u' ≠ 0`" | `Fourth.Chapter12Appendix.problem3_a` |
| App 3(b) | App 3(b) | **changed**: `u` differentiable with `u'(t) ≠ 0` only at the point `t` | `Fourth.Chapter12Appendix.problem3_b` (3rd-ed form: `Chapter12.Appendix.problem3`) |
| App 3(c) | App 3(c) | identical | `Chapter12.Appendix.problem3_c` |
| App 4(i) | App 4(i) | identical | `Chapter12.Appendix.problem4_i` |
| App 4(ii) | App 4(ii) | identical | `Chapter12.Appendix.problem4_ii` |
| App 5 | App 5 | identical | `Chapter12.Appendix.problem5` (`dist_sq_deriv`) |
| App 6(a) | App 6(a) | identical | `Chapter12.Appendix.problem6_a` (`polar`, `polar_deriv`) |
| App 6(b) | App 6(b) | identical ("differentiable at `θ`"; 3rd ed. misprints "at `0`") | `Chapter12.Appendix.problem6_b` |
| App 6(c) | App 6(c) | identical | `Chapter12.Appendix.problem6_c` |
| App 6(d) | App 6(d) | identical | `Chapter12.Appendix.problem6_d` |
| App 7(a)(i) | App 7(a)(i) | identical (cites Appendix 3 to Ch. 4, Problem 8) | `Chapter12.Appendix.problem7_a_i` |
| App 7(a)(ii) | App 7(a)(ii) | identical | `Chapter12.Appendix.problem7_a_ii` |
| App 7(b) | App 7(b) | identical | `Chapter12.Appendix.problem7_b` |
| App 8(a) | App 8(a) | identical | `Chapter12.Appendix.problem8_a` (`cycloid`) |
| App 8(b) | App 8(b) | identical | `Chapter12.Appendix.problem8_b` |
| **App 8(c)** | — | **new**: the tangent lines at the vertices are vertical | `Fourth.Chapter12Appendix.problem8_c`, `problem8_c_slope`, `problem8_c_slope_left` |
| App 8(d) | App 8(c) | renumbered; `arccos((a − v)/a)` | `Chapter12.Appendix.problem8_c` |
| App 8(e) | App 8(d) | renumbered; the 3rd edition's `arccos((a − y)/y)` is **corrected** to `(a − y)/a` | `Chapter12.Appendix.problem8_d` |
| App 9 | App 9 | **changed**: `P = (u(a), v(a))`, `Q = (u(b), v(b))` (3rd ed. misprints `(u(a), u(b))`, `(v(a), v(b))`), and `u'(x) = v'(x) = 0` is excluded | `Chapter12.Appendix.problem9` |
| App 10(a) | App 10(a) | identical | `Chapter12.Appendix.problem10_ineq`, `problem10` |
| App 10(b) | App 10(b) | identical | `Chapter12.Appendix.problem10` |

**Counts (appendix):** 10 problems — 7 identical, 0 renumbered as wholes (only the parts
8(d),(e) shift), 3 changed (3, 8(d)/(e) and 9, the last two by adopting corrections), 1
new part (8(c)).

## New and changed results (`SpivakCalculus/Fourth/Chapter12.lean`, `Chapter12Appendix.lean`)

* `problem10_at`, `problem10`: with `g` one-one and onto, differentiable with `g'` nowhere
  `0`, and `f ∘ g` differentiable, `f` is differentiable with
  `f'(y) = (f ∘ g)'(g⁻¹y)/g'(g⁻¹y)`.  `problem10_needed` checks that Problem 10-17's
  `g(x) = x|x|` is one-one with `g'(0) = 0`, so it is exactly this condition that fails
  there.
* `problem3_a`, `problem3_b`: Appendix Problem 3 under the 4th edition's hypotheses.
* `problem8_c` (`lim_{t→0} (1 − cos t)/sin t = 0`), `problem8_c_slope`
  (`sin t/(1 − cos t) → +∞` as `t → 0⁺`) and `problem8_c_slope_left` (`→ −∞` as `t → 0⁻`):
  the tangent direction of the cycloid at a vertex is vertical.  Helper: `cusp_bounds`.
