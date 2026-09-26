# Chapter 14 (The Fundamental Theorem of Calculus): 4th edition vs 3rd edition

4th edition pp. 285–302 (PDF pp. 299–316); 3rd edition pp. 282–299.  The pagination runs
three pages ahead of the 3rd edition throughout.

## Text

The text is unchanged: Theorem 1 (the First Fundamental Theorem) and its proof, the
discussion of `G(x) = ∫ₓᵇ f` and of `F` for `x < a`, the Corollary, Theorem 2 (the Second
Fundamental Theorem) with its proof, the remarks on areas and on `∫ₐᵇ f` as a difference
of areas, the worked differentiations, and the "more elementary argument" giving upper and
lower integrals and a second proof of Theorem 13-3, all agree with the 3rd edition.
Lean: `SpivakCalculus/Chapter14.lean` (including `lowerInt`, `upperInt`, `theorem13_3'`).

## Problems

Both editions have **30** problems, but the 4th edition reorders them substantially.  The
3rd edition's Problem 3 is moved to the end of the "theory" run (4th 19), and the two
starred problems 3rd \*8 and \*9 are moved past the differential-equations material (4th
\*22 and \*20).  As a result 3rd 4–7 become 4th 3–6 and 3rd 10–23 become 4th 7–18, while
3rd 24–30 keep their numbers.  Cross-references are updated: 4th 14 cites "Problem 12-21"
(3rd: 12-18), 4th 17 cites "Problem 11-60" (3rd: 11-54), 4th 20's hint says "page 179"
(3rd: 177), and 4th 24 cites "Problem 10-19" (3rd: 10-17).  Several stars are dropped
(3rd \*15, \*25, \*27 lose theirs; 4th 12 keeps a star only on its new part (d)).

Substantive changes: **6** (= 3rd 7) is restated and gains two new parts, **12** (= 3rd 15)
gains a new part (d), **29(b)** changes its hypothesis, and **3(ii)** (= 3rd 4(ii))
restricts `x` to the open interval `(0, π/2)` — which is exactly the correction recorded
at `Chapter14.problem4_ii`.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `Chapter14.problem1_i` |
| 1(ii) | 1(ii) | identical | `Chapter14.problem1_ii` |
| 1(iii) | 1(iii) | identical | `Chapter14.problem1_iii`; `Chapter14Audit.problem1_iii'` |
| 1(iv) | 1(iv) | identical | `Chapter14.problem1_iv`; `Chapter14Audit.problem1_iv'` |
| 1(v) | 1(v) | identical | `Chapter14.problem1_v`; `Chapter14Audit.problem1_v'` |
| 1(vi) | 1(vi) | identical | `Chapter14.problem1_vi` |
| 1(vii) | 1(vii) | identical | `Chapter14.problem1_vii` |
| 1(viii) | 1(viii) | identical | `Chapter14.problem1_viii` |
| 2(i)–(vi), (viii) | 2(i)–(vi), (viii) | identical | `Chapter14.problem2_i` … `problem2_vi`, `problem2_viii` |
| 2(vii) | 2(vii) | identical (Figure 6 unchanged) | `Chapter14.problem2_vii` (`ChapterFigures.lean`: `fig6`) |
| 3(i) | 4(i) | renumbered | `Chapter14.problem4_i_deriv`, `problem4_i_pos`, `problem4_i_neg` |
| 3(ii) | 4(ii) | renumbered; **changed**: `x ∈ (0, π/2)` (3rd ed.: `[0, π/2]`, where the integral is improper) | `Chapter14.problem4_ii` |
| 4(i) | 5(i) | renumbered | `Chapter14.problem5_i` |
| 4(ii) | 5(ii) | renumbered | `Chapter14.problem5_ii` |
| 5(i) | 6(i) | renumbered | `Chapter14.problem6_i` |
| 5(ii) | 6(ii) | renumbered | `Chapter14.problem6_ii`, `problem6_ii'`; `Chapter14Audit.problem6_ii_improper` |
| 6(a) | 7 | renumbered and **changed**: `C ≠ 0`, and `f` is assumed to have at most one zero; the answer is `f(x) = (x − a)/2`, `a ≠ 0` | `Fourth.Chapter14.problem6_a` (from `Chapter14.problem7`, `P7sol`) |
| **6(b)** | — | **new**: a solution vanishing exactly on `(−∞, b]`, `b > 0` | `Fourth.Chapter14.problem6_b` |
| **6(c)** | — | **new**: for `C = 0` and `a < 0 < b`, a solution vanishing exactly on `[a, b]` | `Fourth.Chapter14.problem6_c` |
| 7(i) | 10(i) | renumbered | `Chapter14.problem10_i` |
| 7(ii) | 10(ii) | renumbered | `Chapter14.problem10_ii` |
| 8 | 11 | renumbered | `Chapter14.problem11` |
| 9 | 12 | renumbered | `Chapter14.problem12` |
| *10 | *13 | renumbered | `Chapter14.problem13` |
| 11 | 14 | renumbered | `Chapter14.problem14` |
| 12(a) | *15(a) | renumbered (star dropped) | `Chapter14.problem15_a`; `Chapter14Audit.problem15_a_int` |
| 12(b) | *15(b) | renumbered | `Chapter14.problem15_b` |
| 12(c) | *15(c) | renumbered | `Chapter14.problem15_c` |
| ***12(d)** | — | **new**: conversely, if `f'` has period `a` and `f` is periodic with some period, then `f(a) = f(0)` | `Fourth.Chapter14.problem12_d` (`bounded_of_periodic`) |
| 13 | 16 | renumbered | `Chapter14.problem16`, `problem16_check`, `problem13_21` |
| *14 | *17 | renumbered (cites 12-21) | `Chapter14.problem17` |
| *15(a) | 18(a) | renumbered (star added) | `Chapter14.problem18_a` |
| *15(b) | 18(b) | renumbered | `Chapter14.problem18_b` |
| 16(a) | 19(a) | renumbered | `Chapter14.problem19_F`, `problem19_G` |
| 16(b) | 19(b) | renumbered | `Chapter14.problem19_b` |
| *17 | *20 | renumbered (cites 11-60) | `Chapter14.problem20` |
| 18 | 21 | renumbered | `Chapter14.problem21` |
| 19(a) | 3(a) | **moved** | `Chapter14.problem3_a` |
| 19(b) | 3(b) | moved | `Chapter14.problem3_b` |
| 19(c) | 3(c) | moved | `Chapter14.problem3_c` |
| *20 | *9 | **moved** (hint: "page 179") | `Chapter14.problem9` |
| 21 | 22 | renumbered | `Chapter14.problem22`, `problem22_needed` |
| *22 | *8 | **moved** | `Chapter14.problem8` |
| *23(a),(b) | *23(a),(b) | identical | `Chapter14.problem23`; `Chapter14Audit.problem23_interval` |
| *23(c) | *23(c) | identical | `Chapter14.problem23_c`, `problem23_c_no_global` |
| *23(d) | *23(d) | identical (cites 12-14) | `Chapter14.problem23_d`, `problem23_d_exists` |
| *23(e) | *23(e) | identical | `Chapter14.problem23_e`, `problem23_e_ivp`, `problem23_e_sol` |
| 24(a) | 24(a) | identical (cites 10-19) | `Chapter14.problem24_a` |
| 24(b) | 24(b) | identical | `Chapter14.problem24_b` |
| 25(a) | *25(a) | identical (star dropped) | `Chapter14.problem25_a`, `problem25_a'` |
| 25(b) | *25(b) | identical | `Chapter14.problem25_b` |
| 25(c) | *25(c) | identical | `Chapter14.problem25_c` (`comparison`) |
| 25(d) | *25(d) | identical | `Chapter14.problem25_d` |
| 26(i) | 26(i) | identical | `Chapter14.problem26_i` |
| 26(ii) | 26(ii) | identical | `Chapter14.problem26_ii` |
| 26(iii) | 26(iii) | identical (new cross-reference to Problem 28) | `Chapter14.problem26_iii` |
| 27(a) | *27(a) | identical (star dropped) | `Chapter14.problem27_a` |
| 27(b) | *27(b) | identical | `Chapter14.problem27_b` |
| 27(c) | *27(c) | identical | `Chapter14.problem27_c`, `problem27_c_general` |
| 28(a)–(e) | *28(a)–(e) | identical (star dropped) | `Chapter14.problem28_a` … `problem28_e` |
| 29(a) | 29(a) | identical | `Chapter14.problem29_a` |
| *29(b) | 29(b) | **changed**: "`f` is continuous at `0`" replaces "`lim_{x→0} f(x)` exists" | `Fourth.Chapter14.problem29_b` (3rd-ed form: `Chapter14.problem29_b`) |
| *30(a) | *30(a) | identical | `Chapter14.problem30_a` |
| *30(b) | *30(b) | identical | `Chapter14.problem30_b` |

**Counts:** 30 problems — 13 identical (1, 2, 23–30 apart from 29(b)), 14 renumbered or
moved (3–5, 7–18, 19, 20, 21, 22), 3 changed (3(ii), 6(a), 29(b)), 3 new parts (6(b),
6(c), 12(d)).

## New and changed results (`SpivakCalculus/Fourth/Chapter14.lean`)

* `problem6_a`: the continuous `f` with `∫₀ˣ f = f(x)² + C` for some `C ≠ 0` and with at
  most one zero are exactly `f(x) = (x − a)/2`, `a ≠ 0` (and then `C = −a²/4`).
* `problem6_b`: `f(x) = max(x − b, 0)/2` (`b > 0`) solves the equation with `C = 0` and
  vanishes exactly on `(−∞, b]`.
* `problem6_c`: for `a < 0 < b`, `f(x) = (max(x − b, 0) + min(x − a, 0))/2` solves it with
  `C = 0` and vanishes exactly on `[a, b]`.
* `bounded_of_periodic`, `problem12_d`: a continuous periodic function is bounded; hence
  if `f'` is periodic with period `a` and `f` is periodic with some period, then
  `f(x + a) − f(x)` is a constant `c` with `f(na) = f(0) + nc` bounded, so `c = 0` and
  `f(a) = f(0)`.
* `problem29_b`: Problem 29(b) with "continuous at `0`" in place of "`lim_{x→0} f` exists".
