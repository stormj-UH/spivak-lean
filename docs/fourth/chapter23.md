# Chapter 23 (Infinite Series): 4th edition vs 3rd edition

4th edition pp. 471–498 (PDF pp. 485–512); 3rd edition pp. 464–490 (PDF pp. 476–502).
The text occupies 19 pages in both editions (4th pp. 471–489, 3rd pp. 464–482) and matches
page for page; the 4th edition's problem set is one page longer (pp. 489–498 against
pp. 482–490).

## Text

The chapter text is **unchanged**: the definition of `∑ aₙ`, Theorem 1 (the boundedness
criterion), the Cauchy criterion, the vanishing condition, the harmonic series, the comparison
tests (Theorems 1–3), the ratio and integral tests (Theorems 3, 4), absolute convergence
(Theorem 5), Leibniz's Theorem (Theorem 6), the rearrangement theorems (Theorems 7, 8) and the
product theorem (Theorem 9), together with all the examples and the closing list of power
series for `sin`, `cos`, `exp`, `arctan` and `log(1 + x)`, agree word for word (a page-by-page
comparison of the running text shows only OCR-level differences).
Lean: `SpivakCalculus/Chapter23.lean`.

## Chapter problems

The 4th edition has **30 problems** against the 3rd edition's **27**.  New: **5**, **6** and
**11** (whole problems); Problem **28** also gains three new parts (d), (e), (f).  Counts:
**24 identical** (20 of them renumbered), **3 changed**, **3 new**.

Renumbering: 1–4 keep their numbers; the new 5 and 6 push 3rd-ed 5–8 to 7–10; the new 11 then
pushes 3rd-ed 9–27 to 12–30.

Real (mathematical) changes:

* **8** (3rd **6**): the Leibniz estimate is `< a_{N+1}` instead of `< a_N`;
* **25** (3rd **22**): "each `aₙ ≥ 0`" becomes "each `aₙ > 0`";
* **28** (3rd **25**): the infinite product is now written `∏ bₙ` with `bₙ > 0` (the 3rd
  edition wrote `bₙ ≠ 0` and then only treated `∏ (1 + aₙ)`), and three parts are added.

Editorial changes: the hint to Problem 1 drops "(ii)" from the comparison-test list; Problem 3(a)
integrates `∫₁^∞ e^y/y^y dy` rather than `∫₀^∞`; Problem 9 (3rd 7) is split into (a) and (b),
part (b) ("if the ratio test works, so does the root test") being lifted out of the 3rd
edition's trailing discussion; Problem 10 (3rd 8) points to the picture on p. 486 (3rd: 479);
Problem 26 (3rd 23) rephrases "finding a counterexample requires a little ingenuity" as
"Find a counterexample … Hint: …"; cross-references are updated (19-42 → 19-43, 19-35 → 19-36,
20-7 → 20-21, 23-18 → 23-21, 10-18 → 10-20).

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(xx) | 1(i)–(xx) | identical (hint list changed) | `Chapter23.problem1_i` … `problem1_xx` |
| *2(a), (b) | *2(a), (b) | identical | `Chapter23.problem2_a`, `problem2_b` |
| *3(a)–(c) | *3(a)–(c) | identical (`∫₀^∞` → `∫₁^∞`) | `Chapter23.problem3_a`, `problem3_b`, `problem3_c` |
| 4 | 4 | identical | `Chapter23.problem4` |
| **5(a)** | — | **new** | `Fourth.Chapter23.problem5_a` |
| **\*5(b)** | — | **new** | `Fourth.Chapter23.problem5_b` (`p5u`, `p5c`) |
| **6(a)** | — | **new** | `Fourth.Chapter23.problem6_a` |
| **6(b)** | — | **new** | `Fourth.Chapter23.problem6_b` (`p6_pos_diverges`) |
| **6(c)** | — | **new** | `Fourth.Chapter23.problem6_c` |
| **6(d)** | — | **new** | `Fourth.Chapter23.problem6_d` |
| **6(e)** | — | **new** | `Fourth.Chapter23.problem6_e` |
| 7(a)–(d) | 5(a)–(d) | renumbered | `Chapter23.problem5_a`, `problem5_b`, `problem5_c`, `problem5_c'`, `problem5_d` |
| **8** | 6 | **changed** (`a_N` → `a_{N+1}`) | `Chapter23.problem6` (proves `≤ a_{N+1}`), `Fourth.Chapter23.problem8_strict_false` |
| 9(a) | 7 | renumbered | `Chapter23.problem7_converges`, `problem7_diverges`, `problem7_delicate_converges`, `problem7_delicate_diverges`, `problem7_limsup_lt`, `problem7_limsup_gt`, `problem7_inconclusive`, `problem7_example` |
| 9(b) | 7 (discussion) | promoted to a part | `Chapter22.problem18_root_test` |
| 10 | 8 | renumbered | `Chapter23.problem8` (`q8_a`, `q8_bound`) |
| **11(a)** | — | **new** | `Fourth.Chapter23.problem11_a`, `problem11_digit` (`missingF`, `kBlock`, `kBlock_card`, `kempner_block`, `kempner_partial`) |
| **11(b)** | — | **new** | `Fourth.Chapter23.problem11_b` (`notAllDigits`, `isSummable_finset_sum`) |
| 12 | 9 | renumbered | `Chapter23.problem9`, `CesaroSumTo`, `problem9_summable_cesaro` |
| 13 | 10 | renumbered | `Chapter23.problem10`, `problem10_identity`, `problem10_hint` |
| 14(a)–(d) | 11(a)–(d) | renumbered | `Chapter23.problem11_a`, `problem11_b`, `problem11_c`, `problem11_d` |
| 15(a), (b), *(c) | 12(a), (b), *(c) | renumbered | `Chapter23.problem12_a`, `problem12_b`, `problem12_c` |
| 16 | 13 | renumbered | `Chapter23.problem13` |
| *17 | *14 | renumbered (cross-ref 19-42 → 19-43) | `Chapter23.problem14` |
| *18 | *15 | renumbered | `Chapter23.problem15` |
| *19 | *16 | renumbered | `Chapter23.problem16` |
| 20 | 17 | renumbered | `Chapter23.problem17`, `problem17_shape` |
| *21(a)–(e) | *18(a)–(e) | renumbered (cross-ref 20-7 → 20-21) | `Chapter23.problem18`, `problem18_a`, `problem18_b`, `problem18_c` |
| 22(a)–(d) | 19(a)–(d) | renumbered (cross-ref 19-35 → 19-36) | `Chapter23.problem19_a`, `problem19_b`, `problem19_c`, `problem19_d` |
| *23 | *20 | renumbered | `Chapter23.problem20`, `problem20_harmonic` |
| *24(a), (b) | *21(a), (b) | renumbered | `Chapter23.problem21_a`, `problem21_b` |
| **\*25** | *22 | **changed** (`aₙ ≥ 0` → `aₙ > 0`) | `Chapter23.problem22` (proved under the weaker `aₙ ≥ 0`) |
| *26 | *23 | renumbered (rephrased) | `Chapter23.problem23`, `problem23_bounded_of_summable` |
| 27 | 24 | renumbered | `Chapter23.problem24`, `problem24_converse` |
| **28(a)** | 25(a) | **changed** (general `∏ bₙ`) | `Fourth.Chapter23.problem28_a` (3rd: `Chapter23.problem25_a`) |
| **28(b)** | 25(b) | **changed** (general `∏ bₙ`) | `Fourth.Chapter23.problem28_b` (3rd: `Chapter23.problem25_b`) |
| 28(c) | 25(c) | identical | `Chapter23.problem25_c` |
| **28(d)** | — | **new** | `Fourth.Chapter23.log_gap_bounds`, `p28_nonneg_of_deriv_sign`, `problem28_d1`, `problem28_d2`, `seqLim_zero_of_sq` |
| **28(e)** | — | **new** | `Fourth.Chapter23.problem28_e` (`p28e`, `p28e_summable`, `p28e_sq_not_summable`) |
| **28(f)** | — | **new** | `Fourth.Chapter23.problem28_f`, `problem28_f_sum`, `problem28_f_prod` (`p28k`, `p28f`) |
| 29(a), (b) | 26(a), (b) | renumbered | `Chapter23.problem26_a`, `problem26_b`, `problem26_b'` |
| 30(a), (b) | 27(a), (b) | renumbered | `Chapter23.problem27_a`, `problem27_b`, `problem27_example` |

## Corrections to Spivak (4th ed.)

* **Problem 8.** Even the 4th edition's improved bound must be `≤ a_{N+1}`, not `< a_{N+1}`:
  for `1, 1, 0, 0, …` and `N = 1` the error is exactly `a₂ = 1`
  (`Fourth.Chapter23.problem8_strict_false`; the sharp estimate is `Chapter23.problem6`).
* **Problem 28(b).** As in the 3rd edition, `bₙ > 0` is needed for `log bₙ` to make sense; with
  Lean's convention `log x = log |x|` the equivalence fails without it
  (`Chapter23.problem25_b_needs_pos`).
