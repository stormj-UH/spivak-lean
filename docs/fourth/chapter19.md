# Chapter 19 (Integration in Elementary Terms) and its Appendix: 4th edition vs 3rd edition

4th edition pp. 363–410 (PDF pp. 377–424); 3rd edition pp. 359–404.
Chapter body pp. 363–380, problems pp. 381–401, Appendix pp. 402–408.

## Text

The chapter's text (4th ed. pp. 363–380 = 3rd ed. pp. 359–377) is **word-for-word
identical**: the same opening on primitives and elementary functions (with the same
footnote about algebraic functions), the same remark that `e^{−x²}` has no elementary
primitive, the same table of indefinite integrals, Theorem 1 (integration by parts) and
Theorem 2 (the substitution formula) with the same proofs and the same worked examples,
and the same three sections 1. Trigonometric functions, 2. Reduction formulas,
3. Rational functions (including the big partial-fraction example). Only the internal
cross-references move, because of the new Problem 7:

* "it is possible (Problem **14**) to obtain contradictions" (was Problem 13);
* "you should be able to integrate all the functions in Problems 1 to **10**" (was 1 to 9);
* "by means of the methods already at our disposal (Problem **13**)" (was Problem 12);
* "Integration by parts yields (Problem **21**)" (was Problem 20).

The **Appendix** text (4th ed. pp. 402–404 = 3rd ed. pp. 397–399) is likewise identical,
apart from "a *solid* of revolution" for "a *volume* of revolution" and the correction of
the 3rd edition's typo "volumn V" to "volume V". Figures 1–19 are the same, and Figure 20
is new (it belongs to the new Problem 11(c)).

**New text, pp. 395–396** (inserted after Problem 41(d), before Problem 42): two
paragraphs and a page of displays on *Wallis' own* derivation of his product — the formula
`∫₀¹(1 − x²)ⁿ dx = (2·4⋯2n)²/(2·3·4⋯2n(2n+1))`, the generalized binomial coefficient
`W(q) = C(½+q, ½)` with its recursion `W(q+1) = (2q+3)/(2q+2) W(q)`, the two tables of
values of `W` at integers and at half-integers (using `W(½) = 4/π`), the log-convexity
remark, and the final chain of inequalities "from which Wallis' product follows
immediately". Also a reference is added: "See reference [43] of the Suggested Reading" for
the Bohr–Mollerup theorem in Problem 40, and "A complete account can be found in
reference [49]".

Formalized in `SpivakCalculus/Fourth/Chapter19.lean`:

| new text | Lean |
|---|---|
| `∫₀¹(1 − x²)ⁿ dx = 2²ⁿ(n!)²/((2n+1)(2n)!)` | `Fourth.Chapter19.wallis_closed_form` (and `Chapter19.problem41_a` for the product form) |
| the printed `2ⁿ` is a misprint | `Fourth.Chapter19.wallis_closed_form_printed_false` |
| `W(q) = C(½+q,½) = (½+q)⋯(3/2)/q!` | `Fourth.Chapter19.wallisWq`, `wallisWq_binom` |
| `W(q+1) = (2q+3)/(2q+2) W(q)` | `Fourth.Chapter19.wallisWq_rec` |
| the table `W(1) = 3/2`, `W(2) = 3/2·5/4`, `W(3) = 3/2·5/4·7/6` | `wallisWq_one`, `wallisWq_two`, `wallisWq_three` |
| `a₂/a₁ > a₃/a₂ > a₄/a₃` ("`log∘(1/W)` is convex") | `Fourth.Chapter19.wallisWq_logconvex` |
| `√(a₃/a₁) > a₃/a₂ > √(a₄/a₂)` | `Fourth.Chapter19.ratio_sqrt_of_ratio_decreasing` |
| Wallis' product itself | `Chapter19.problem40_wallis` (unchanged from the 3rd ed.) |

**Correction to Spivak (4th ed.), p. 395:** the closed form is printed
`2ⁿ/(2n+1) · (n!)²/(2n)!`; the exponent must be `2n`. For `n = 1` the printed value is
`1/3`, whereas `∫₀¹(1 − x²) dx = 2/3`. (The very next display, evaluating the same formula
at `n = 1/2` as `2¹(½!)²/(2·1!)`, already uses the exponent `2n`.) The last step of the
new text — the four-term inequality "from which Wallis' product follows immediately" — is
Wallis' own heuristic (Spivak writes "Wallis then argues that this should still be true
when …"), not a proof; the rigorous statement is Problem 41, already formalized.

## Problems

One new problem is inserted, **Problem 7** (starred): "Find `∫ dx/√(xⁿ − x²)`, which looks
a little different from any of the previous problems. Hint: it helps to write
`(xⁿ − x²)^{1/2} = x(x^{n−2} − 1)^{1/2}`. Extra Hint 1: use a substitution of the form
`u² = …` to obtain an answer involving `arctan`. Extra Hint 2: use a substitution of the
form `y = xᵅ` to obtain an answer involving `arcsin`." So 3rd-edition Problems 7–48 become
4th-edition Problems 8–49.

Two 3rd-edition misprints are corrected, and one annotation is added:

* **43(c)** (3rd-ed. 42(c)): the limit is now `lim_{λ→∞}`; the 3rd edition printed
  `lim_{λ→π}`. This is exactly the correction recorded on `Chapter19.problem42_c`.
* **47(b)** (3rd-ed. 46(b)): the bounds are now
  `−nᵢh³/12 ≥ ∫_{tᵢ₋₁}^{tᵢ}(f − Pᵢ) ≥ −Nᵢh³/12`; the 3rd edition printed them without the
  minus signs and with the inequalities reversed. This is the correction recorded on
  `Chapter19.problem46_ab`.
* **49(d)** (3rd-ed. 48(d)), Simpson's rule: the factor in front is now printed
  `(b − a)/6n`; the 3rd edition printed `(b − a)/n`. This is the correction recorded on
  `Chapter19.problem48_d` (with `Chapter19.problem48_d_printed_wrong` refuting the
  3rd-edition form).
* **10(vi), (vii)** (3rd-ed. 9(vi), (vii)) gain a brace-comment: "There are obvious
  substitutions to try, but integration by parts is much easier. Comparing the answers
  obtained is, perhaps, instructive." No change of statement.

Cross-references are renumbered throughout: 11 cites "Problem 18-10" (was 18-9),
12 cites "Problem 15-17" (unchanged), 16(b) cites "Problems 12-21 and 14-14" (was 12-18
and 14-17), 23 cites "Problem 18-7" (was 18-6), 33 generalizes "Problem 14-10" (was
14-13), 44 cites "Problem 43 … as in Problem 38" (was 42 and 37), 47 and 48–49 cite
"Problem 11-46" (was 11-43).

### Concordance (chapter)

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(x) | 1(i)–(x) | identical | `Chapter19.problem1_i` … `problem1_x` (+ `problem1_vi'`, `problem1_vii'`, `problem1_x'`) |
| 2(i)–(x) | 2(i)–(x) | identical | `Chapter19.problem2_i` … `problem2_x` |
| 3(i)–(x) | 3(i)–(x) | identical | `Chapter19.problem3_i` … `problem3_x` |
| 4(i)–(x) | 4(i)–(x) | identical | `Chapter19.problem4_i` … `problem4_x` (+ `problem4_i_subst`, `problem4_ii_subst`) |
| 5(i)–(x) | 5(i)–(x) | identical | `Chapter19.problem5_i` … `problem5_x` (+ `problem5_x'`) |
| 6(i)–(x) | 6(i)–(x) | identical | `Chapter19.problem6_i` … `problem6_x` |
| **\*7** | — | **new** | `Fourth.Chapter19.problem7_arctan`, `problem7_arcsin` (+ `p7_sqrt`, `p7_arcsin_id`) |
| *8(i)–(x) | *7(i)–(x) | renumbered | `Chapter19.problem7_i` … `problem7_x` |
| 9(i)–(x) | 8(i)–(x) | renumbered | `Chapter19.problem8_i` … `problem8_x` (+ `problem8_i_zero`, `problem8_iii'`, `problem8_viii'`) |
| 10(i)–(x) | 9(i)–(x) | renumbered (brace comment added to (vi), (vii)) | `Chapter19.problem9_i` … `problem9_x` (+ `problem9_ii'`) |
| 11 | 10 | renumbered (cites 18-10) | `Chapter19.problem10_ii`, `problem10_iii`, `problem10_iv`, `problem10_vi`, `problem10_ix`, `problem10_x` |
| *12(i)–(v) | *11(i)–(v) | renumbered | `Chapter19.problem11_i` … `problem11_v` (+ `problem11_i_compare`, `problem11_ii_why`, `problem11_iv_t`) |
| *13(a), (b) | *12(a), (b) | renumbered | `Chapter19.problem12_a`, `problem12_a_alg`, `problem12_a_minus`, `problem12_b`, `problem12_b_identity` |
| 14 | 13 | renumbered | `Chapter19.problem13` |
| 15 | 14 | renumbered | `Chapter19.problem14` |
| 16(a), (b) | 15(a), (b) | renumbered (cites 12-21, 14-14) | `Chapter19.problem15_a`, `problem15_b`, `problem15_b_definite` |
| 17(a), (b) | 16(a), (b) | renumbered | `Chapter19.problem16_a`, `problem16_b` |
| 18 | 17 | renumbered | `Chapter19.problem17` |
| 19 | 18 | renumbered | `Chapter19.problem18` |
| 20 | 19 | renumbered | `Chapter19.problem19`, `Chapter19Liouville` (`e^{−x²}` is not elementary) |
| 21 | 20 | renumbered | `Chapter19.problem20`, `problem20_hint` |
| 22(a), (b) | 21(a), (b) | renumbered | `Chapter19.problem21_a`, `problem21_b` |
| *23 | *22 | renumbered (cites 18-7) | `Chapter19.problem22`, `problem22_neg` |
| 24 | 23 | renumbered | `Chapter19.problem23`, `problem23'` |
| 25 | 24 | renumbered | `Chapter19.problem24` |
| 26(a)–(d) | 25(a)–(d) | renumbered | `Chapter19.problem25_a` … `problem25_d` |
| 27(i)–(iv) | 26(i)–(iv) | renumbered | `Chapter19.problem26_i` … `problem26_iv` |
| 28 | 27 | renumbered | `Chapter19.problem27` |
| 29(a), (b) | 28(a), (b) | renumbered | `Chapter19.problem28_a`, `problem28_b` |
| 30(i)–(vi) | 29(i)–(vi) | renumbered | `Chapter19.problem29_i` … `problem29_vi` (+ `problem29_iii'`) |
| 31(i)–(v) | 30(i)–(v) | renumbered | `Chapter19.problem30_i` … `problem30_v` |
| 32(a), (b) | 31(a), (b) | renumbered | `Chapter19.problem31_a`, `problem31_b` |
| 33 | 32 | renumbered (generalizes 14-10) | `Chapter19.problem32` |
| 34 | 33 | renumbered | `Chapter19.problem33` |
| 35(a)–(d) | 34(a)–(d) | renumbered | `Chapter19.problem34`, `problem34_a` … `problem34_d` |
| 36(a)–(c) | 35(a)–(c) | renumbered | `Chapter19.problem35_a`, `problem35_b`, `problem35_b'`, `problem35_c`, `problem35_c_sums` |
| 37(a), (b) | 36(a), (b) | renumbered | `Chapter19.problem36_a`, `problem36_b_i`, `problem36_b_ii` |
| 38(a)–(e) | 37(a)–(e) | renumbered | `Chapter19.problem37_a` … `problem37_e` |
| 39 | 38 | renumbered | `Chapter19.problem38` |
| *40(a)–(c) | *39(a)–(c) | renumbered (reference [43] added) | `Chapter19.problem39_a`, `problem39_b`, `problem39_b'`, `problem39_c` |
| *41(a)–(d) | *40(a)–(d) | renumbered | `Chapter19.problem40_a`, `problem40_b`, `problem40_b'`, `problem40_c`, `problem40_d`, `problem40_wallis` |
| \*\*42(a)–(d) | \*\*41(a)–(d) | renumbered | `Chapter19.problem41_a` … `problem41_d` |
| \*\*43(a), (b), (d) | \*\*42(a), (b), (d) | renumbered | `Chapter19.problem42_a`, `problem42_a_parts`, `problem42_b`, `problem42_d` |
| \*\*43(c) | \*\*42(c) | renumbered + **corrected** (`λ→π` → `λ→∞`) | `Chapter19.problem42_c` |
| 44 | 43 | renumbered | `Chapter19.problem43` |
| *45(a), (b) | *44(a), (b) | renumbered | `Chapter19.problem44_a`, `problem44_b` |
| *46(a)–(c) | *45(a)–(c) | renumbered | `Chapter19.problem45_a`, `problem45_b`, `problem45_c_i`, `problem45_c_ii` |
| 47(a) | 46(a) | renumbered (cites 11-46) | `Chapter19.problem46_ab` |
| 47(b) | 46(b) | renumbered + **corrected** (signs) | `Chapter19.problem46_ab` |
| 47(c) | 46(c) | renumbered | `Chapter19.problem46_c` |
| 48(a)–(c) | 47(a)–(c) | renumbered | `Chapter19.problem47_a`, `problem47_b`, `problem47_bc` |
| 49(a)–(c) | 48(a)–(c) | renumbered | `Chapter19.problem48_a`, `problem48_b`, `problem48_c` |
| 49(d) | 48(d) | renumbered + **corrected** (`(b−a)/n` → `(b−a)/6n`) | `Chapter19.problem48_d`, `problem48_d_printed_wrong` |

### Concordance (Appendix, "The Cosmopolitan Integral")

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| text (disc method, shell method, pyramid/cone/frustum, surface of revolution) | same | identical (one word: "solid of revolution"; typo "volumn" fixed) | `Chapter19.Appendix.disc_sums_eq`, `disc_method`, `shell_bounds`, `shell_method`, `shell_sums_tendsto`, `pyramid_area`, `cone_area`, `cone_area_limit`, `frustum_area`, `frustum_term_eq`, `frustum_term_mvt`, `surface_sums_tendsto` |
| 1(a), (b) | 1(a), (b) | identical | `Appendix.problem1_a`, `problem1_b`, `problem1_region` |
| 2 | 2 | identical | `Appendix.problem2` |
| 3 | 3 | identical | `Appendix.problem3` |
| 4 | 4 | identical | `Appendix.problem4` |
| 5 | 5 | identical | `Appendix.problem5` |
| 6(a), (b) | 6(a), (b) | identical | `Appendix.problem6_a`, `problem6_b`, `problem6_b_slice` |
| 7 | 7 | changed (cites "Problem 19-16", was 19-15; "or more simply by going through the steps by which this formula was derived" added) | `Appendix.problem7` |
| 8(a), (b) | 8(a), (b) | identical | `Appendix.problem8_a`, `problem8_b` |
| 9 | 9 | identical | `Appendix.problem9` |
| 10 | 10 | identical | `Appendix.problem10`, `problem10_section` |
| 11(a) | 11(a) | identical | `Appendix.problem11_a` |
| 11(b) | 11(b) | identical | `Appendix.problem11_b` |
| **11(c)** | — | **new** (Figure 20) | `Fourth.Chapter19.zone_area`, `problem11_c_width`, `problem11_c_parallel`, `problem11_c_no_overlap` |
| 12(a), (b) | 12(a), (b) | identical | `Appendix.problem12_a_sphere`, `problem12_a_oblate`, `problem12_a_prolate`, `problem12_b` |
| 13(a)–(c) | 13(a)–(c) | identical | `Appendix.problem13_a`, `problem13_b`, `problem13_c` |

### The new Appendix Problem 11(c)

> A circular mud puddle can just be covered by a parallel collection of boards of length at
> least the radius of the circle, as in Figure 20(a). Prove that it cannot be covered by
> the same boards if they are arranged in any non-parallel configuration, as in (b).

The hint is Problem 11(b): the zone of the sphere between two parallel planes at distance
`h` has area `2πrh`, *whatever the direction of the planes*. Set the sphere of radius `r`
on the puddle and project vertically; a board of width `w` covers exactly a zone of area
`2πrw`. Hence, if the boards cover the puddle, their zones cover the sphere and

  `4πr² ≤ ∑ 2πr wᵢ`,  i.e.  `∑ wᵢ ≥ 2r`

(`Fourth.Chapter19.problem11_c_width` — this is Tarski's plank theorem for the disc, in
the form the projection argument gives it). Boards that "just" cover the puddle therefore
have `∑ wᵢ = 2r` exactly, as the parallel configuration of Figure 20(a) does
(`problem11_c_parallel`). In that critical case the zones must cover the sphere with no
overlap of positive area (`problem11_c_no_overlap`, stated for an abstract measure). A
non-parallel arrangement puts two zones about different axes, which overlap, so the same
boards can no longer cover.

**Note on the formalization.** The Appendix itself says it will "assume some results from
elementary geometry (and allow a little fudging)"; `problem11_c_width` and
`problem11_c_no_overlap` are formalized in the same spirit — the zone areas come from
`Appendix.problem11_b` (`zone_area`) and the sphere's total area from
`Appendix.problem11_a`, and what is proved is the deduction from them. The remaining
geometric ingredient (two spherical bands about different axes overlap in a set of
positive area) is the "elementary geometry" the Appendix allows itself.

**Counts.** Chapter: identical 42 problems; renumbered 42 (4th 8–49, from 3rd 7–48);
changed 4 (10 — comment only; 43(c), 47(b) and 49(d) — three 3rd-edition misprints
corrected); new 1 (Problem 7). Appendix: identical 12 problems; renumbered 0; changed 1
(Problem 7 — reference only); new 1 part (11(c)). Text: chapter body and Appendix
unchanged apart from cross-references and two typos; two new pages on Wallis' derivation
(with one misprint of their own).
