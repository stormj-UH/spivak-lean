# Chapter 13 (Integrals): 4th edition vs 3rd edition

4th edition pp. 253–284 (PDF pp. 267–298), appendix pp. 282–284; 3rd edition pp. 250–281,
appendix pp. 279–281.  The pagination runs exactly three pages ahead of the 3rd edition
throughout.

## Text

The chapter text is unchanged: the discussion of area and of `R(f, a, b)`, the Definitions
of partition, lower and upper sums, of integrability and of `∫ₐᵇ f`, the Lemma on
refinements, Theorems 1–8 with their proofs, the computations of `∫₀ᵇ x dx` and
`∫₀ᵇ x² dx`, the remarks on the notation `∫ f(x) dx`, and Figures 1–14 all agree with the
3rd edition.  Lean: `SpivakCalculus/Chapter13.lean`.

The **appendix** keeps the Definition of a Riemann sum, the statement of Theorem 1 and the
closing "moral of this tale" paragraph verbatim, but **replaces the proof**.  The 3rd
edition proved Theorem 1 first for continuous `f` (using uniform continuity) and then in
general by sandwiching `f` between continuous `g ≤ f ≤ h` from Problem 13-27.  The 4th
edition gives a short direct proof for any integrable `f`: since both the Riemann sum and
the integral lie between `L(f, P)` and `U(f, P)`, it suffices to make `U(f, P) − L(f, P)`
small for *every* partition of small enough mesh; and that follows by fixing one partition
`P* = {u₀, …, u_K}` with `U(f, P*) − L(f, P*) < ε/2`, taking `δ < ε/(4MK)` where `|f| ≤ M`,
and splitting `∑(Mᵢ − mᵢ)(tᵢ − tᵢ₋₁)` into the terms whose interval lies inside one
`[u_{j−1}, u_j]` (total `< ε/2`) and the at most `K − 1` remaining ones (total
`< (K − 1)·2M·δ < ε/2`).  The statement the new proof isolates — the *uniform* Darboux
criterion, which the 3rd edition never states — is `Fourth.Chapter13.gap_of_mesh`;
`Fourth.Chapter13.appendix_theorem1` then derives Theorem 1 from it in the 4th edition's
one-line way.  (The 3rd-edition route is `Chapter13.riemann_sums` /
`Chapter13.riemann_sums_integrable`.)

## Chapter problems

Both editions have **40** problems with the same numbering.  Four problems change
(15, 23, 25, 40), one of them (25) by gaining a new part (h); the only other differences
are added cross-references: 4(c) now adds "(You might find Problem 5-41 useful.)",
26(iii) adds "(this is really a type considered in Problem 28)", and 32(b) cites
"reference [22] of the Suggested Reading".

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1 | 1 | identical | `Chapter13.problem1`, `Chapter13.integral_pow` |
| 2 | 2 | identical | `Chapter13.problem2`, `Chapter13.integral_pow` |
| *3(a) | *3(a) | identical | `Chapter13.problem3_a` |
| *3(b) | *3(b) | identical | `Chapter13.integral_pow` |
| *4(a) | *4(a) | identical | `Chapter13.problem4_a` |
| *4(b) | *4(b) | identical | `Chapter13.problem4_b` (`geomPart`) |
| *4(c) | *4(c) | identical (new cross-reference to 5-41) | `Chapter13.integral_pow` |
| 5(i) | 5(i) | identical | `Chapter13.problem5_i` |
| 5(ii) | 5(ii) | identical | `Chapter13.problem5_ii` |
| 6 | 6 | identical | `Chapter13.problem6` |
| 7(i)–(v) | 7(i)–(v) | identical | `Chapter13.problem7_i` … `problem7_v` |
| 7(vi) | 7(vi) | identical | `Chapter13.problem7_vi` |
| 7(vii) | 7(vii) | identical (Figure 15 unchanged) | `Chapter13.problem7_vii` (`ChapterFigures.lean`: `saw`, `fig15`) |
| 8(i)–(vi) | 8(i)–(vi) | identical | `Chapter13.problem8_i` … `problem8_vi` |
| 9 | 9 | identical | `Chapter13.problem9` |
| 10 | 10 | identical | `Chapter13.problem10`; `Chapter13Audit.problem10_eq` |
| 11(a) | 11(a) | identical | `Chapter13.problem11_a` |
| 11(b) | 11(b) | identical | `Chapter13.problem11_b` |
| 11(c) | 11(c) | identical | `Chapter13.problem11_c` |
| *11(d) | *11(d) | identical | `Chapter13.problem11_d`, `problem11_d'` |
| 12 | 12 | identical | `Chapter13.problem12` |
| 13(a) | 13(a) | identical | `Chapter13.problem13_a` |
| 13(b) | 13(b) | identical | `Chapter13.problem13_b` |
| 14 | 14 | identical | `Chapter13.problem14` |
| *15 | *15 | **changed**: now stated "For `a, b > 1`" | `Chapter13.problem15` (already the `a, b > 1` form); `Chapter13Audit.problem15_pos` for all `a, b > 0` |
| *16 | *16 | identical | `Chapter13.problem16`; `Chapter13AuditB.problem16_neg`, `problem16_all`, `problem16_general` |
| 17 | 17 | identical | `Chapter13.problem17` |
| 18(a) | 18(a) | identical | `Chapter13.problem18_a` |
| 18(b) | 18(b) | identical | `Chapter13.problem18_b` |
| 18(c) | 18(c) | identical | `Chapter13.problem18_c`, `problem18_c'` |
| 19 | 19 | identical | `Chapter13.problem19` |
| 20(a)–(d) | 20(a)–(d) | identical | `Chapter13.problem20_a` … `problem20_d` |
| *21(a) | *21(a) | identical | `Chapter13.problem21_a` |
| *21(b) | *21(b) | identical | `Chapter13.problem21_b` |
| *21(c) | *21(c) | identical | `Chapter13.problem21_c` |
| 22 | 22 | identical | `Chapter13.problem22` |
| 23(a) | 23(a) | identical | `Chapter13.problem23_a` |
| 23(b) | 23(b), first half | **relettered** | `Chapter13.problem23_b` |
| 23(c) | 23(b), second half | **relettered** ("show by an example that continuity is essential" is now its own part) | `Chapter13.problem23_b_essential` |
| 23(d) | 23(c) | relettered | `Chapter13.problem23_c` |
| 23(e) | 23(d) | relettered | `Chapter13.problem23_d` |
| 23(f) | 23(e) | relettered | `Chapter13.problem23_e` |
| 24 | 24 | identical | `Chapter13.problem24` |
| *25(a)–(f) | *25(a)–(f) | identical | `Chapter13.problem25_a` … `problem25_f` (`polyLen`, `arcLength`) |
| *25(g) | *25(g) | **changed**: hypotheses "`√(1 + (f')²)` integrable on `[a, b]` and `f'` continuous at `a`", limit taken as `x → a⁺` | `Fourth.Chapter13.problem25_g` (3rd-ed form: `Chapter13.problem25_g`) |
| ***25(h)** | — | **new**: for the self-similar `f` of Figure 21 the conclusion of (g) fails | `Fourth.Chapter13.problem25_h` (`fig21`) |
| 26(a) | 26(a) | identical | `Chapter13.problem26_a` |
| 26(b) | 26(b) | identical | `Chapter13.problem26_b` |
| 26(c) | 26(c) | identical | `Chapter13.problem26_c` |
| *27 | *27 | identical | `Chapter13.problem27` (`exists_cont_below`) |
| 28(a) | 28(a) | identical | `Chapter13.problem28_a` |
| 28(b) | 28(b) | identical | `Chapter13.problem28_b` |
| 28(c) | 28(c) | identical | `Chapter13.problem28_c` |
| 29 | 29 | identical | `Chapter13.problem29`, `problem29_example` |
| *30(a)–(e) | *30(a)–(e) | identical | `Chapter13.problem30_a` … `problem30_e` |
| *31(a) | *31(a) | identical | `Chapter13.problem31_a` |
| *31(b) | *31(b) | identical | `Chapter13.problem31_b` |
| *31(c) | *31(c) | identical | `Chapter13.problem31_c` |
| *32(a) | *32(a) | identical | `Chapter13.problem32_a` |
| *32(b) | *32(b) | identical (cites reference [22]) | `Chapter13.problem32_b` |
| 33(a),(b) | 33(a),(b) | identical | `Chapter13.problem33` |
| *34 | *34 | identical | `Chapter13.problem34` (`thomae`) |
| *35 | *35 | identical | `Chapter13.problem35` |
| *36(a)–(d) | *36(a)–(d) | identical | `Chapter13.problem36_a` … `problem36_d` |
| 37 | 37 | identical | `Chapter13.problem37` |
| *38(a)–(e) | *38(a)–(e) | identical | `Chapter13.problem38`; `Chapter13Audit.problem38_a`, `problem38_b`, `problem38_c` |
| 39(a) | 39(a) | identical | `Chapter13.problem39_a` |
| 39(b) | 39(b) | identical | `Chapter13.problem39_b1`, `problem39_b2`, `problem39_b3`, `problem39` |
| 39(c) | 39(c) | identical | `Chapter13.problem39_c_counter`, `problem39_c_cont`, `problem39_c_cont_counter` |
| 39(d) | 39(d) | identical | `Chapter13.problem39_d01`, `problem39_d`, `problem39_d_counter` |
| *40 | *40 | **changed**: "`f` is integrable on `[0, x]` for all `x > 0`" replaces "`f` is continuous" | `Fourth.Chapter13.problem40` (3rd-ed form: `Chapter13.problem40`) |

**Counts (chapter):** 40 problems — 36 identical, 0 renumbered, 4 changed (15, 23, 25(g),
40; 23 only by re-lettering, 15 only by adopting the hypothesis the Lean proof already
used), 1 new part (25(h)).

## Appendix problems (Riemann Sums)

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| App 1 | App 1 | identical (now cites "Chapter 8, Appendix" for uniform continuity) | `Chapter13.appendix_problem1` |
| App 2 | App 2 | identical | `Chapter13.appendix_problem2` |
| App 3 | App 3 | identical | `Chapter13.appendix_problem3` (`curveLen`) |
| App 4 | App 4 | identical | `Chapter13.appendix_problem4` |
| App 5 | App 5 | identical | `Chapter13.appendix_problem5` |

**Counts (appendix):** 5 problems, all identical; the appendix *text* changes (new proof
of Theorem 1, see above).

## New and changed results (`SpivakCalculus/Fourth/Chapter13.lean`)

* `problem40`: Problem 40 with integrability in place of continuity.
* `sqrt_one_add_sq_lip`: `u ↦ √(1 + u²)` is `1`-Lipschitz (this is what makes continuity
  of `f'` at `a` enough in 25(g)).
* `problem25_g`: Problem 25(g) under the 4th-edition hypotheses.
* `fig21`, `fig21_pow`, `fig21_mid`, `problem25_h`: Figure 21's function
  `f(x) = x · saw x` (`saw` from `ChapterFigures.lean`), which satisfies `f(2x) = 2f(x)`
  — "the part between `1/4` and `1/2` is just half the size of the part between `1/2` and
  `1`" — and for which `L(x)/d(x)` does **not** tend to `1`: at `x = 2⁻ᵏ` the inscribed
  polygon through the peak already has length `≥ 1.8 x`, while `d(x) = x`.
* `gap_of_mesh` and `appendix_theorem1`: the uniform Darboux criterion isolated by the
  4th edition's new proof of Appendix Theorem 1, and Theorem 1 re-derived from it.
