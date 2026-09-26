# Chapter 5 (Limits): 4th edition vs 3rd edition

4th edition pp. 90–114 (PDF pp. 104–128), 3rd edition pp. 90–112. Both were compared
on the page images. The 4th edition rewrites the opening examples (pp. 92–94). Most of the
extra two pages come from these new worked examples and the two new problem items
(40(c), 41).

Lean: 3rd-edition names are in namespace `Spivak.Chapter05`
(`SpivakCalculus/Chapter05.lean`, `Chapter05Problems.lean`, `Chapter05ProblemsB.lean`,
`Chapter05Audit.lean`). New names are in `Spivak.Fourth.Chapter05`
(`SpivakCalculus/Fourth/Chapter05.lean`).

## Text changes

| 4th ed (page) | 3rd ed (page) | status | Lean |
|---|---|---|---|
| Provisional definition, Figs. 1–5 (pp. 90–91) | pp. 90–91 | identical | — |
| `f(x) = 3x`: within 1/10 of 15 if `\|x−5\| < 1/30`, 1/100 if `< 1/300`, `ε` if `< ε/3`; `3x → 3a` with `δ = ε/3` (p. 92, Fig. 6) | — | new | `text_3x_near_five`, `text_3x_near_five_instances`, `text_3x` |
| `f(x) = 3,000,000x`, `δ = ε/3,000,000` (p. 92) | — | new; **misprint**: the text says this ensures `\|f(x) − a\| < ε`, but it should say `\|f(x) − 3,000,000a\| < ε` | `text_3000000x` (corrected), `text_3000000x_limit` |
| `x² → 9` near 3: `\|x+3\| < 7` when `\|x−3\| < 1`, `δ = min(ε/7, 1)` (pp. 92–93) | — | new | `text_sq_near_three`, `text_sq_near_three_limit` |
| Exercise: the same argument starting from `\|x−3\| < 10` (p. 93) | — | new | `text_sq_near_three_ten` (`δ = min(ε/16, 10)`) |
| `x² → a²`, `δ = min(ε/(2\|a\|+1), 1)` (p. 93) | pp. 94–95 (`δ = min(1, ε/(2\|a\|+1))`) | reworded, same `δ` | `Spivak.Chapter05.sq_approaches`; also `text_sq` |
| `1/x → 1/3` near 3: `2 < x < 4`, `1/\|x\| < 1/2`, `δ = min(6ε, 1)` (pp. 93–94) | — | new | `text_inv_near_three`, `text_inv_near_three_limit` |
| `1/x → −1/3` near −3 (p. 94) | — | new | `text_inv_near_neg_three`, `text_inv_near_neg_three_limit` |
| `1/x → 1/a`: first require `\|x−a\| < \|a\|/2` (Fig. 7), check `x ≠ 0` and `1/\|x\| < 2/\|a\|`, "work out the rest" (p. 94) | — | new | `text_inv_step`, `text_inv_delta` (`δ = min(\|a\|/2, ε\|a\|²/2)`), `text_inv` |
| `x sin 1/x → 0` (p. 94, Fig. 8), now phrased for any `ε`, with no worked `1/10` case | p. 92 | reworded, same content | `Spivak.Chapter05.x_mul_sin_inv_approaches` |
| `x² sin 1/x`, `√\|x\| sin 1/x` (p. 95, Figs. 9–10) | p. 93 | identical | (not formalized in the 3rd-ed files either; unchanged) |
| `sin 1/x` has no limit at 0 (p. 96, Figs. 11–12): points are now `1/(π/2 + 2nπ)` and `1/(3π/2 + 2mπ)` (radians), not `1/(90 + 360n)` (degrees) | pp. 93–94 | changed (radians) | `Spivak.Chapter05.sin_inv_no_limit` (already uses exactly these radian points) |
| Dirichlet function, `x`-on-rationals function (pp. 96–97, Fig. 13) | p. 94 | identical | `Spivak.Chapter05.problem19` (Dirichlet) |
| Constant function `c`, identity `x`, and `x³` with `δ = min(1, ε/((1+\|a\|)² + \|a\|(1+\|a\|) + \|a\|²))` | pp. 94–95 | **removed** in the 4th ed.; p. 94 now says we will not bother with `x³` or `1/x³` | (3rd-ed `const_approaches`, `id_approaches` still used) |
| Sign function (`−1` for `x < 0`, `1` for `x > 0`): limits `1` near `a > 0` (`δ = a`), `−1` near `b < 0` (`δ = −b`), none at 0. Now "We conclude with a very simple example" (p. 97, Fig. 14) | p. 94, Fig. 13 | moved, same content | `signFn`, `signFn_pos`, `signFn_neg`, `signFn_no_limit` |
| Path to the definition, Definition (pp. 97–98) | pp. 95–96 | identical, except for one reworded sentence ("giving formal proofs of each. In most cases, this will merely involve a bit of rewording…") | `Spivak.Chapter05.ApproachesLimit` |
| Negation of the definition, `sin 1/x` with `x = 1/(π/2 + 2nπ)` (p. 99) | p. 97 (`1/(90 + 360n)`) | radians | `Spivak.Chapter05.sin_inv_no_limit` |
| Thomae-type function, Fig. 15 ("As a *final* illustration") (pp. 99–100) | pp. 97–98, Fig. 14 | identical | (unchanged; `Spivak.Chapter05.problem24` covers the general principle) |
| Theorem 1 (p. 100, Fig. 16) | p. 98 | identical | `Spivak.Chapter05.theorem1` |
| `lim` notation discussion (pp. 101–102) | pp. 99–100 | identical | `Spivak.Chapter05.problem9` (the `lim f(a+h)` exercise) |
| Lemma (pp. 102–103) | p. 101 | identical ("as we promised long ago" added to the lead-in) | `Spivak.Chapter05.lemma_1`, `lemma_2`, `lemma_3` |
| Theorem 2 (pp. 103–104) | pp. 102–103 | identical | `Spivak.Chapter05.theorem2_add`, `theorem2_mul`, `theorem2_inv`, `theorem2_div` |
| `δ` recipes for `x² + x` and `1/x²` (pp. 104–105) | pp. 103–104 | identical | (unchanged) |
| One-sided limits (p. 106, Figs. 17–18), sign function `lim_{0+} = 1`, `lim_{0−} = −1` (now "Figure 14") | pp. 104–105 | identical | `Spivak.Chapter05.ApproachesAbove`, `ApproachesBelow`; `signFn_one_sided` |
| Limits at `∞` (pp. 106–107, Fig. 19) | p. 105, Fig. 18 | identical | `Spivak.Chapter05.ApproachesAtTop` |

Figure numbering shifts: the 4th ed. has Figs. 1–20 (new Figs. 6 `3x` and 7 `|x−a|<|a|/2`; the
3rd-ed `x³`/constant figures 12–13 are gone), and the old Fig. 19 for the last problem is now Fig. 20.

## Problems

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(vi) | 1(i)–(vi) | identical | `Spivak.Chapter05.problem1_i`, `problem1_ii`, `problem1_iii`, `problem1_iv`, `problem1_v`, `problem1_vi` |
| 2(i)–(iii) | 2(i)–(iii) | identical | `Spivak.Chapter05.problem2_i`, `problem2_ii`, `problem2_iii` |
| 3 (stem) | 3 (stem) | changed: now "determine the limit `l` for the given `a`, and prove that it is the limit by showing how to find a `δ`…" (the 3rd ed. gave `l`) | see parts |
| 3(i) `x[3 − cos(x²)]`, `a = 0` | — | new | `problem3_i` (`l = 0`, `δ = ε/4`), `problem3_i_limit` |
| 3(ii) `x² + 5x − 2`, `a = 2` | — | new | `problem3_ii` (`l = 12`, `δ = min(1, ε/10)`), `problem3_ii_limit` |
| 3(iii) `100/x`, `a = 1` | (3(ii) was `1/x`, `a = 1`) | new (replaces old 3(ii)) | `problem3_iii` (`l = 100`, `δ = min(1/2, ε/200)`), `problem3_iii_limit` |
| 3(iv) `x⁴`, arbitrary `a` | 3(i) (`l = a⁴`) | renumbered (the answer `l = a⁴` was given in the 3rd ed.) | `Spivak.Chapter05.problem3_i` |
| 3(v) `x⁴ + 1/x`, `a = 1` | 3(iii) (`l = 2`) | renumbered | `Spivak.Chapter05.problem3_iii` |
| 3(vi) `x/(2 − sin²x)`, `a = 0` | (3(iv) was `x/(1 + sin²x)`) | changed (denominator `2 − sin²x`) | `problem3_vi` (`l = 0`, `δ = ε`), `problem3_vi_limit` |
| 3(vii) `√\|x\|`, `a = 0` | 3(v) | renumbered | `Spivak.Chapter05.problem3_v` |
| 3(viii) `√x`, `a = 1` | 3(vi) | renumbered | `Spivak.Chapter05.problem3_vi` |
| 4 | 4 | identical | `Spivak.Chapter05.problem4_i` … `problem4_vi` |
| *5(a), (b) | *5(a), (b) | identical | `Spivak.Chapter05.problem5_a_i`, `problem5_a_ii`, `problem5_b_i_ii`, `problem5_28_iii_iv`, `problem5_v`, `problem5_vi` |
| 6(i)–(iv) | 6(i)–(iv) | identical | `Spivak.Chapter05.problem6_i` … `problem6_iv` |
| 7 | 7 | identical | `Spivak.Chapter05.problem7` |
| 8(a)–(d) | 8(a)–(d) | identical | `Spivak.Chapter05.problem8_a` … `problem8_d` |
| 9 | 9 | identical | `Spivak.Chapter05.problem9` |
| 10(a)–(d) | 10(a)–(d) | identical | `Spivak.Chapter05.problem10_a`, `problem10_b`, `problem10_c`, `problem10_d` |
| 11 | 11 | identical | `Spivak.Chapter05.problem11` |
| 12(a)–(c) | 12(a)–(c) | identical | `Spivak.Chapter05.problem12_a`, `problem12_b`, `problem12_c` |
| 13 | 13 | identical | `Spivak.Chapter05.problem13` |
| *14(a)–(c) | *14(a)–(c) | identical | `Spivak.Chapter05.problem14_a`, `problem14_b`, `problem14_c` |
| 15(i) `lim sin 3x / x` | 15(i) `lim sin 2x / x` | changed (`2x` → `3x`) | `problem15_i` (`= 3α`) |
| 15(ii)–(xi) | 15(ii)–(xi) | identical | `Spivak.Chapter05.problem15_ii` … `problem15_xi`, `problem15_xi'` |
| 16(a), (b) | 16(a), (b) | identical | `Spivak.Chapter05.problem16_a`, `problem16_b_max`, `problem16_b_min` |
| 17(a), (b) | 17(a), (b) | identical | `Spivak.Chapter05.problem17_a`, `problem17_b` |
| 18 | 18 | identical | `Spivak.Chapter05.problem18` |
| 19 | 19 | identical | `Spivak.Chapter05.problem19` |
| *20 | *20 | identical | `Spivak.Chapter05.problem20` |
| 21(a), (b) | 21(a), (b) | identical | `Spivak.Chapter05.problem21_a`, `problem21_b` |
| 22 | 22 | identical | `Spivak.Chapter05.problem22`, `problem22_converse` |
| **23(a)–(c) | **23(a)–(c) | identical | `Spivak.Chapter05.problem23_a`, `problem23_b`, `problem23_c` |
| *24 | *24 | identical | `Spivak.Chapter05.problem24` |
| 25(i)–(iv) | 25(i)–(iv) | identical | `Spivak.Chapter05.problem25_i` … `problem25_iv` |
| *26(a), (b) | *26(a), (b) | identical | `Spivak.Chapter05.problem26_a`, `problem26_b` |
| 27 | 27 | identical | `Spivak.Chapter05.problem27_i` … `problem27_vi` |
| *28(a), (b) | *28(a), (b) | identical | `Spivak.Chapter05.problem28_i_ii`, `problem5_28_iii_iv`, `problem28_v`, `problem28_vi` |
| 29 | 29 | identical | `Spivak.Chapter05.problem29` |
| 30(i)–(iii) | 30(i)–(iii) | identical | `Spivak.Chapter05.problem30_i`, `problem30_ii`, `problem30_iii` |
| 31 | *31 | identical (star dropped) | `Spivak.Chapter05.problem31`, `problem31_converse_fails` |
| 32 | *32 | changed only by adding "(with `aₙ ≠ 0` and `bₘ ≠ 0`)" and dropping the star; the existing formalization already assumes nonzero leading coefficients (`p ≠ 0`, `q ≠ 0` with degrees `n`, `m`) | `Spivak.Chapter05.problem32` |
| 33(i)–(iv) | 33(i)–(iv) | identical | `Spivak.Chapter05.problem33_i` … `problem33_iv` |
| 34 | 34 | identical | `Spivak.Chapter05.problem34`, `problem34_converse` |
| 35(i), (ii) | 35(i), (ii) | identical | `Spivak.Chapter05.problem35_i`, `problem35_ii` |
| 36(a)–(c) | 36(a)–(c) | identical | `Spivak.Chapter05.problem36_a`, `problem36_b`, `problem36_c`, `problem36_c_converse` |
| 37(a), (b) | 37(a), (b) | changed only by an added remark ("we may still say that `lim f(x)` 'does not exist' in the usual sense"); no mathematical change | `Spivak.Chapter05.ApproachesInfinity`, `problem37_a`, `problem37_b` |
| 38(a) | 38(a) | changed: asks only for `lim_{x→a⁺} f = ∞` and `lim_{x→a⁻} f = ∞` (the 3rd ed. also asked for `lim_{x→a} f = ∞`, which Problem 37 already defines); the existing formalization covers the new, smaller request | `Spivak.Chapter05.ApproachesInfinityAbove`, `ApproachesInfinityBelow`, `problem38_a` |
| 38(b), (c) | 38(b), (c) | identical | `Spivak.Chapter05.problem38_b`, `problem38_c` |
| 39(i)–(vii) | 39(i)–(vii) | identical | `Spivak.Chapter05.problem39_i` … `problem39_vii` |
| 40(a), (b) | 40(a), (b) | identical ("use radian measure…" dropped from (a)) | `Spivak.Chapter05.problem40_a`, `problem40_a_perimeter`, `problem40_b` |
| 40(c) "What limit can you guess from this?" | — | new | `problem40_c` (the guess `lim_{x→0} sin x/x = 1` is forced by perimeter → `2πr`; it is true; so the perimeter → `2πr`); `sin_div_limit`, `atTop_unique` |
| 41(a) `c^{1/n} → 1` for `c > 1` (with hint) | — | new | `problem41_a_hint`, `problem41_a` |
| 41(b) `c^{1/n} → 1` for `c > 0` | — | new | `problem41_b` |
| *42 (fallacious proof that `lim x² = a²`) | 41 | renumbered; now starred; it cites "page 92" (was 95) and "Figure 19" (the figure is now numbered 20, a 4th-ed. misprint) | `Spivak.Chapter05.problem41`, `problem41_steps_valid` |

## Counts (top-level problems, 42 in the 4th ed.)

* identical (same number): 34 (1, 2, 4–14, 16–31, 33–36, 39)
* renumbered: 1 (42 = old 41). Within Problem 3, parts (iv), (v), (vii), (viii) are old (i), (iii), (v), (vi).
* changed: 6. These are 3 (new parts (i), (ii), (iii), (vi); old parts (ii) `1/x` and (iv) `x/(1+sin²x)` dropped), 15 (part (i)), 32 (hypothesis made explicit), 37 (remark only), 38 (part (a) shortened) and 40 (new part (c)).
* new: 1 (41)

Corrections: text p. 92 (`3,000,000x`: the target is `3,000,000a`, not `a`), in `text_3000000x`.
Problem 42's "Figure 19" should be "Figure 20" (a figure-reference misprint only; no math affected).
