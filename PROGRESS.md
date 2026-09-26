# Progress

Spivak's *Calculus* has **30 chapters** and, by the author's count in the
prefaces, about **785 problems**, most with several lettered parts. The
formalization covers **the whole book in both editions**: the text of every
chapter and appendix (definitions, theorems, corollaries, and the unnumbered
worked examples of the running text) and every problem, in every part, of
Chapters 1–30 — of the **3rd edition** (1994), and then of the **4th edition**
(2008), whose new, changed and renumbered material is formalized on top of it.

Both editions build. There is no `sorry`, no `axiom` and no `native_decide`
anywhere.

The docstrings in the Lean sources say what each result formalizes;
`docs/fourth/` holds the per-chapter 4th-edition concordance.

## Status (3rd edition)

| Ch. | Title | Text | Problems | Files |
|---|---|---|---|---|
| 1 | Basic Properties of Numbers | all | all 25 | `Chapter01` |
| 2 | Numbers of Various Sorts | all | all 28 | `Chapter02`, `Chapter02ProblemsB` |
| 3 | Functions (+ appendix: ordered pairs) | all | all 28 | `Chapter03`, `Chapter03ProblemsB`, `Chapter03Audit` |
| 4 | Graphs (+ appendices: vectors, conics, polar coordinates) | all | all 23, and all appendix problems | `Chapter04`, `Chapter04ProblemsB`, `Chapter04Audit`, `Chapter04Answers` |
| 5 | Limits | all, including every worked example | all 41 | `Chapter05`, `Chapter05Problems`, `Chapter05ProblemsB`, `Chapter05Text`, `Chapter05Audit` |
| 6 | Continuous Functions | all, including every worked example | all 16 | `Chapter06`, `Chapter06Problems`, `Chapter06ProblemsB`, `Chapter06Text`, `Chapter06Audit` |
| 7 | Three Hard Theorems | all (Theorems 1–11) + the text's counterexamples | all 20 | `Chapter07`, `Chapter07Problems`, `Chapter07ProblemsB`, `Chapter07Text`, `Chapter07Audit` |
| 8 | Least Upper Bounds (+ appendix: uniform continuity) | all (Theorems 1–3) + the text's examples | all 20, and the appendix problems | `Chapter08`, `Chapter08Problems`, `Chapter08ProblemsB`, `Chapter08Text`, `Chapter08Audit` |
| 9 | Derivatives | all | all 30 | `Chapter09`, `Chapter09Problems`, `Chapter09ProblemsB`, `Chapter09Audit` |
| 10 | Differentiation | all (Theorems 1–9) | all 33 | `Chapter10`, `Chapter10Problems`, `Chapter10ProblemsB`, `Chapter10Audit`, `Chapter10Answers` |
| 11 | Significance of the Derivative | all (Theorems 1–9) | all 67 | `Chapter11`, `Chapter11Problems`, `Chapter11ProblemsB`, `Chapter11Audit`, `Chapter11ContS` |
| 11 App. | Convexity and Concavity | all (Theorems 1–4) | all 13 | `Chapter11Appendix`, `Chapter11AppendixB` |
| 12 | Inverse Functions | all (Theorems 1–5) | all 26 | `Chapter12`, `Chapter12Problems`, `Chapter12ProblemsB`, `Chapter12Audit`, `Chapter12ContS` |
| 12 App. | Parametric Representation of Curves | all | all 10 | `Chapter12Appendix`, `Chapter12AppendixB` |
| 13 | Integrals (+ appendix: Riemann sums) | all (Lemma, Theorems 1–8) | all 40, including 7(vii) from Figure 15; appendix 1–5 | `Chapter13`, `Chapter13Problems`, `Chapter13ProblemsB`, `Chapter13Audit`, `Chapter13AuditB`, `Chapter13ContS`, `ChapterFigures` |
| 14 | The Fundamental Theorem of Calculus | all | all 30, including 2(vii) from Figure 6 | `Chapter14`, `Chapter14Problems`, `Chapter14ProblemsB`, `Chapter14Audit`, `Chapter14ContS`, `ChapterFigures` |
| 15 | The Trigonometric Functions | all (Theorems 1–5), `π`, `sin`, `cos` constructed | all 33 | `Chapter15`, `Chapter15Problems` |
| 16 | π is Irrational | all | all (1, 2) | `Chapter16`, `Chapter16Problems` |
| 17 | Planetary Motion | all (Theorems 1–4), with the ellipse's area derived | — | `Chapter17`, `Chapter17Area` |
| 18 | The Logarithm and Exponential Functions | all (Theorems 1–6), `log`, `exp` constructed | all 49 | `Chapter18`, `Chapter18Problems` |
| 19 | Integration in Elementary Terms (+ appendix) | all, including Liouville's theorem and the non-elementarity of `∫e^{−x²}` | all 48; appendix 1–13 | `Chapter19`, `Chapter19Text`, `Chapter19Problems`, `Chapter19ProblemsB`, `Chapter19Appendix`, `Chapter19ContS`, `Chapter19Liouville`, `Liouville` |
| 20 | Approximation by Polynomial Functions | all (Theorems 1–5) | all 21 | `Chapter20`, `Chapter20Text`, `Chapter20Problems`, `Chapter20Audit`, `Chapter20ContS` |
| 21 | e is Transcendental | all (proved twice) | all 8 | `Chapter21`, `Chapter21Problems`, `Chapter21ContS`, `TranscendenceE` |
| 22 | Infinite Sequences | all (Theorems 1–3, Bolzano–Weierstrass) | all 33 | `Chapter22`, `Chapter22Problems`, `Chapter22ProblemsB`, `Chapter22Audit`, `Chapter22ContS` |
| 23 | Infinite Series | all (Theorems 1–9) | all 27 | `Chapter23`, `Chapter23Problems`, `Chapter23ProblemsB` |
| 24 | Uniform Convergence and Power Series | all (Theorems 1–6) | all 30 | `Chapter24`, `Chapter24Problems`, `Chapter24ProblemsB`, `Chapter24ProblemsC`, `Chapter24Audit`, `Chapter24ContS` |
| 25 | Complex Numbers | all (Theorems 1, 2) | all 12 | `Chapter25`, `Chapter25Problems` |
| 26 | Complex Functions | all (Theorems 1, 2 = FTA) | all 10 | `Chapter26`, `Chapter26Problems`, `Chapter26Audit` |
| 27 | Complex Power Series | all (Theorems 1–6, `e^{iπ} = −1`, Liouville's Theorem, the FTA) | all 19, through Stirling's formula | `Chapter27`, `Chapter27Problems`, `Chapter27ProblemsB`, `Chapter27ProblemsC`, `Chapter27Audit` |
| 28 | Fields | all | all 11 | `Chapter28`, `Chapter28Problems` |
| 29 | Construction of the Real Numbers | all (Dedekind cuts, from `ℚ`) | both, verified directly from `ℚ` | `Chapter29`, `Chapter29Problems`, `Chapter29Direct`, `Chapter29DirectB` |
| 30 | Uniqueness of the Real Numbers | all | all 5 | `Chapter30`, `Chapter30Problems` |
| — | the nine appendices, text results | all | — | `AppendixAudit` |
| — | `π` is transcendental (mentioned, not proved, by Spivak) | proved | — | `TranscendencePi`, `TranscendencePiAux` |

## Status (4th edition)

`SpivakCalculus/Fourth/*.lean` (namespace `Spivak.Fourth.ChapterNN`) adds the
4th edition's new, changed and rewritten material; `docs/fourth/chapterNN.md`
gives, for each chapter, a row-by-row concordance
(4th-ed number ↔ 3rd-ed number ↔ status ↔ Lean name). Chapters 9, 28, 29 and
30 need no file: their text and problems are unchanged.

| Ch. | Problems (4th / 3rd) | Identical | Renumbered | Changed | New |
|---|---|---|---|---|---|
| 1 | 25 / 25 | 24 | 0 | 2 parts (19(a), (d)) | 0 |
| 2 | 28 / 28 | 27 | 0 | Problem 3 and the definition before it | 0 |
| 3 | 28 / 28 | 27 | 0 | 1 (8) | 0 |
| 4 | 23 / 23 (+3 appendices) | 21 + 18 appendix | 0 | 16, 21(b), App 2 P3, App 3 P2(iii), App 1 P1(a) | App 2's vertical-plane paragraph |
| 5 | 42 / 41 | 34 | 1 | 6 | 1 (41) |
| 6 | 17 / 16 | 14 | 2 | 0 (2 wording only) | 1 (15) |
| 7 | 21 / 20 | 15 | 5 | 0 | 1 (16) |
| 8 | 20 / 20 (+4 appendix) | 19 + 4 | 0 | 1 (20) | 0 |
| 9 | 30 / 30 | 30 | 0 | 0 | 0 |
| 10 | 35 / 33 | 16 | 17 | 0 | 2 (17, 18) |
| 11 | 71 / 67 | 5 | 57 | 2 (35, 45) | 5 + 2 parts |
| 11 App. | 13 / 13 | 3 | 9 | 1 (8) | 1 part (9(b)) |
| 12 | 27 / 26 | 16 | 9 | 1 (12) | 1 (10) |
| 12 App. | 10 / 10 | 7 | 0 | 3 (3, 8(d)/(e), 9) | 1 part (8(c)) |
| 13 | 40 / 40 (+5 appendix) | 36 + 5 | 0 | 4 | 1 part (25(h)) |
| 14 | 30 / 30 | 13 | 14 | 3 | 3 parts |
| 15 | 33 / 33 | 30 | 0 | 3 + 29(c) rewritten | 0 |
| 16 | 2 / 2 | 4 parts | 0 | 1 part (1(a)) | 0 |
| 17 | none | — | — | 4 text changes | — |
| 18 | 49 / 49 | 39 | 19 | 5 | 4 parts; 1 deleted |
| 19 | 49 / 48 (+13 appendix) | 42 + 12 | 42 | 4 + 1 appendix | 1 (7) + 1 part (App 11(c)) |
| 20 | 28 / 21 | 18 | 13 | 3 | 7 |
| 21 | 8 / 8 | 20 parts | 0 | 1 (3(c)) | 0 |
| 22 | 33 / 33 | 20 | 0 | 13 | 1 part (17(a)) |
| 23 | 30 / 27 | 24 | 20 | 3 | 3 + 3 parts |
| 24 | 31 / 30 | 26 | 0 | 4 | 1 + 1 part (30(g)) |
| 25 | 12 / 12 | 26 parts | 0 | 6 parts | 0 |
| 26 | 10 / 10 | 24 parts | 0 | 2 | 0 |
| 27 | 19 / 19 | 65 parts | 5 | 9 | 2 |
| 28 | 11 / 11 | 17 parts | 0 | 2 (wording) | 0 |
| 29 | 2 / 2 | 8 parts | 0 | 0 | 0 |
| 30 | 5 / 5 | 9 parts | 0 | 0 | 0 |

Highlights of the 4th edition:

- **Chapter 20** is the chapter whose *text* Spivak substantially rewrote: a new
  **Lemma** (`Fourth.Chapter20.lemma_ratio`) proved by induction with the Cauchy
  Mean Value Theorem, a four-line derivation of the Lagrange remainder
  (`theorem4`), and the Lagrange form obtained directly from the integral form
  (`lagrange_of_integral`). The 3rd edition's own proof of Taylor's Theorem,
  deleted from the text, becomes the new Problem 19
  (`Fourth.Chapter20.problem19_a`, `problem19_b`). Six further new problems
  (9–14) are built on the quantitative `ApproxAt` of `Fourth/Chapter20B.lean`.
- **Chapter 5's text** is rewritten: new worked `ε`–`δ` examples for `3x`,
  `3,000,000x`, `x²` near `3`, `1/x` near `±3` and `1/x → 1/a`, all with
  Spivak's own `δ`s (`Fourth.Chapter05.text_*`); the degree-measure discussion
  of `sin 1/x` becomes radians here and in Chapter 4.
- New problems include **Kempner's series** (23-11:
  `Fourth.Chapter23.problem11_a`, `problem11_b`), **Tarski's plank theorem** for
  the disc (19 App 11(c): `Fourth.Chapter19.problem11_c_width`,
  `problem11_c_no_overlap`), an **integrable non-regulated function** (24-30(g):
  `Fourth.Chapter24.sinInv_integrable`, `sinInv_no_right_limit`), the **failure
  of the converse of the M-test** (24-8: `Fourth.Chapter24.problem8`), the
  self-similar counterexample of Figure 21 (13-25(h):
  `Fourth.Chapter13.fig21`, `problem25_h`), Chapter 7's new Problem 16 (a
  minimum on `(a, b)` when `f → ∞` at both ends), and Chapter 11's new Problems
  6, 19, 26, 57 (the converse of l'Hôpital's Rule fails) and 59.
- **Chapter 13's appendix** has a new proof of Theorem 1; the *uniform* Darboux
  criterion it isolates, which the 3rd edition never states, is
  `Fourth.Chapter13.gap_of_mesh`.
- **Chapter 17's Theorem 2** gains the clause that the orbit is an ellipse, a
  parabola or *one branch* of a hyperbola (`Fourth.Chapter17.theorem2_classify`,
  `theorem2_one_branch`), and Theorem 4 is generalized from an ellipse to any
  conic.

## How the book is formalized

- **Spivak's definitions, not Mathlib's.** Limits and continuity are his
  `ε`–`δ` notions (`Chapter05.ApproachesLimit`, `Chapter06.ContinuousAtPoint`),
  the derivative is the limit of his difference quotient
  (`Chapter09.HasDerivAtPoint`), the integral is his lower/upper-sum integral
  (`Chapter13.integral`), sequences and series use his `SeqLim`, `IsSummable`,
  uniform convergence his `UnifLimOn`, complex numbers are his ordered pairs
  (`Chapter25.SpivakComplex`), and the reals of Chapter 29 are his Dedekind cuts
  (`Chapter29.Cut`). The three hard theorems of Chapter 7 are proved by his
  least-upper-bound arguments, not by Mathlib's topology.
- **Spivak's continuity on `[a, b]`.** He defines (p. 116) "`f` is continuous on
  `[a, b]`" as continuity at every point of `(a, b)` together with
  `lim_{x→a⁺} f = f(a)` and `lim_{x→b⁻} f = f(b)`. The development's
  `Chapter07.ContinuousOnIcc` asks for two-sided continuity at the endpoints,
  which constrains `f` outside `[a, b]` and is strictly stronger.
  `Chapter06Audit.lean` defines the faithful `ContinuousOnIccS`, proves
  `continuousOnIcc_of_S` (Problem 6-13(a): such an `f` agrees on `[a, b]` with an
  everywhere-continuous function), and the `ChapterNNContS` files
  (11, 12, 13, 14, 19, 20, 21, 22, 24, and `Chapter07Audit`, `Chapter08Audit`)
  restate under Spivak's hypothesis the three hard theorems, Rolle, the Mean
  Value Theorem and its corollaries, Cauchy's Mean Value Theorem,
  "continuous ⇒ integrable", both parts of the Fundamental Theorem,
  integration by parts, the substitution formula, the Riemann-sum theorem and
  every problem whose hypothesis is that phrase. Three of the restatements are
  strictly stronger than what was there before, not merely equivalent:
  Theorem 14-1 at the endpoints (`theorem1_left_end_S`, `theorem1_right_end_S`,
  proved from the one-sided limit alone), Problem 11-65(a) (reproved from
  scratch, since `IncreasingAt` is two-sided at the endpoints) and Problems
  13-32(a), (b) (whose hypothesis quantifies over continuous `g`, so weakening
  the class would weaken the theorem).
- **Bridges.** `Bridge.hasDerivAtPoint_iff` (his derivative is Mathlib's
  `HasDerivAt`), the same for continuity, translations of his limits into filter
  limits, and `integral_eq_intervalIntegral` (his integral of a continuous
  function is Mathlib's interval integral) are used only to *compute* concrete
  derivatives, limits and integrals.
- **Identification lemmas.** Chapter 15 constructs `π`, `sin`, `cos` from
  `∫√(1−x²)` and inverse functions and proves `Chapter15.piS_eq`, `sinS_eq`,
  `cosS_eq`: they equal `Real.pi`, `Real.sin`, `Real.cos`. Chapter 18 constructs
  `log x = ∫₁ˣ 1/t`, `exp = log⁻¹`, `e`, `aˣ` and proves `Chapter18.logS_eq`,
  `expS_eq`, `eS_eq`, `rpowS_eq`. These are what justify stating later chapters
  with Mathlib's `Real.sin`, `Real.exp`, `Real.log` and real powers.

## The audit against the printed book

The development was originally written from an OCR text extraction. It has since
been checked, problem part by problem part and theorem by theorem, against page
images of the printed 3rd edition: all thirty chapters, all nine appendices, and
the answer section (pp. 609–654). The results live in `ChapterNNAudit.lean`,
`ChapterNNText.lean`, `ChapterNNAnswers.lean` and `AppendixAudit.lean`.

What the audit produced:

- **Real misreadings, fixed in place.** 13-7(vi) is `1/[1/x]` (integrable on
  `[0, 2]` with integral `π²/6 − 1`, `Chapter13ProblemsB.problem7_vi`);
  24-1(v) is `e^{−x²}/n`, not `e^{−x²/n}` (`Chapter24Audit.problem1_v'`);
  11-28(b), (c) had lost primes (they are `f''(x) = x³` and `f'''(x) = x + x²`);
  11-32 as printed has `fg' − f'g = 0` (`Chapter11Audit.problem32_printed`);
  7-1(xi) had lost a radical; 8-1(iii), (iv) (and with them 18(a)(iii), (iv),
  18(c), (d)) had garbled sets; 27-1(ii) is `∑ (1 + 2i)/2ⁿ`
  (`Chapter27Audit.problem1_ii_printed`); 5-15(xi) admits a second reading, now
  also formalized.
- **Statements that were weaker than the book asks, now full.** Among many:
  13-16 for *every* `c`, by a new reflection lemma for lower and upper sums
  (`Chapter13AuditB.integral_reflect`, `problem16_all`, `problem16_general`);
  13-10's equality, 13-15 for all `a, b > 0`, 13-38(a)–(c); 14-1(iii)–(v) for
  the book's own integrand, 14-15(a) for merely integrable `f`, 14-23 on an
  interval; 10-18 (Leibniz) under Spivak's local hypotheses; 11-6(a)–(c),
  11-34(d), 12-7's "on which intervals", 22-2(v) without sign hypotheses,
  24-10(b) for every `N`, 26-6(d) for every small `δ`; 4-22(a), (b) with the
  minimum attained; 9-25 for odd `f`.
- **Missing text results, now stated.** The Lemma of p. 101 behind Theorem 5-2;
  Theorems 8-1 and 8-3; Theorem 11-2 for minima. The unnumbered worked examples
  of the running text had been skipped entirely and are now formalized in
  `Chapter05Text`, `Chapter06Text`, `Chapter07Text` and `Chapter08Text`, always
  with Spivak's own `δ` for his own `ε`; the text results of the nine appendices
  are in `AppendixAudit`.
- **The figure problems, done from the actual figures.** 13-7(vii) and 14-2(vii)
  (the sawtooth of tents of Figures 15 and 6, `ChapterFigures`); 11-16, 11-19,
  Appendix 11 Problem 2 and Appendix 19 Problem 6 (`ChapterFiguresB`).
- **Errors in Spivak's answer section** — sixteen in the 3rd edition, eight of which
  survive into the 4th; see below.

## Gaps closed

- **`π` is transcendental** (`TranscendencePi.transcendental_pi`), by the
  Hermite–Lindemann argument in Niven's form. Mathlib supplies only the
  analytical half of Lindemann–Weierstrass; the algebraic half — that
  `∏_t (X − a·βₜ)` has integer coefficients, by the fundamental theorem of
  symmetric polynomials applied to the algebraic integers `a·αⱼ` — is proved in
  `TranscendencePiAux`.
- **Liouville's theorem on integration in finite terms** (`Liouville.liouville`),
  in Rosenlicht's form for differential fields, and from it Spivak's remark that
  `e^{−x²}` has no elementary primitive
  (`Chapter19Liouville.exp_neg_sq_not_elementary`). Mathlib had only the
  algebraic step (`isLiouville_of_finiteDimensional`); the transcendental
  logarithmic and exponential steps, with the partial-fraction/local-ring
  argument, are proved here. *Honest statement of what this means:* the theorem
  is about the differential-field model — no elementary extension of `ℂ(x)(θ)`
  with `θ' = −2xθ` and no new constants contains a primitive of `θ`. The
  translation of an arbitrary real elementary expression into such a tower is
  not formalized.
- **Kepler's third law without assuming the ellipse's area.**
  `Chapter17Area.Motion.theorem3_full` derives `½∫₀^{2π} ρ² = πab` from the
  motion itself, using an everywhere-smooth primitive of `1/(1 + ε cos θ)²` (no
  `tan(θ/2)` singularity); the area hypothesis `harea` of `Chapter17.theorem3`
  is gone.
- **Chapter 29, Problems 1 and 2, without Mathlib's reals.**
  `Chapter29Direct` verifies the field, order and completeness axioms for
  Cauchy-sequence classes directly from `ℚ`; `Chapter29DirectB` does the same for
  decimals, comparing them with the chapter's own Dedekind cuts through
  `toCut`/`ofCut` rather than through `ℝ`. The correction to 2(b) (the naive
  product) is re-proved without Mathlib's reals
  (`problem2_b_naive_mul_fails_direct`). The transported versions remain in
  `Chapter29Problems`.
- **Chapter 27 in full**: Theorems 1–6, the radius of convergence
  (`IsRadius`, Cauchy–Hadamard), `exp`, `sin`, `cos` by power series and their
  identification with Mathlib's, `e^{iπ} = −1`, Liouville's Theorem for entire
  functions and the Fundamental Theorem of Algebra from it, and all 19 problems
  — the complex logarithm, complex powers as sets, the Bernoulli numbers and
  `z/(e^z − 1)` with radius exactly `2π`, the Euler–Maclaurin summation formula,
  and Stirling's formula with the two-sided estimate
  `√(2π)n^{n+½}e^{−n} < n! < √(2π)n^{n+½}e^{−n+1/(12n)}`.
- **The figure problems** and **the audit**, described above.

## Corrections to Spivak

Each is marked **Correction to Spivak:** in the docstring of the named
declaration; `grep -rn 'Correction to Spivak' SpivakCalculus` finds all 83
markers.

### (a) The text and problems of the 3rd edition

| Problem | What is wrong as printed | What is proved | Lean |
|---|---|---|---|
| 1-19(a), (d) | equality needs `λ ≥ 0` (or `y = 0`) | `λ ≥ 0` | `Chapter01.problem19_a_eq`, `problem19_a_neg` |
| 2-16 | improvement needs `m > 0`; (c): `(m+2n)/(m+n)` jumps over `√2` | `m > 0`; witness `(3m+4n)/(2m+3n)` | `Chapter02.problem16_a'`, `problem16_c` |
| 3-8 | vacuous if `f∘f` is defined nowhere, e.g. `(x−1)/(x−1)` | proviso that `f∘f` is defined somewhere | `Chapter03.problem8_only_if` |
| 4-16 | a point or one/two lines also occur | classification with degenerate cases | `Chapter04.problem16`, `problem16_degenerate` |
| 4 App. 2 (text) | the reduced equation carries a spurious `α²` on `y²` (and `A` for `C`), so the "division by `α²`" is impossible | `C²y² − α²(M² − C²)x² + Ex + F = 0` | `AppendixAudit.conic_text_reduction` |
| 7-1(xi) | the radical had been lost in the OCR | `sin²(cos x + √(a + a²))` | `Chapter07.problem1_xi` |
| 8-1(iii), (iv) | the sets had been garbled | the printed sets | `Chapter08.problem1_iii`, `problem1_iv` |
| 10-18 | only `f⁽ⁿ⁾(a)`, `g⁽ⁿ⁾(a)` are assumed to exist | Leibniz under Spivak's local hypotheses | `Chapter10Audit.problem18_local` |
| 10-28 | the binomial form is printed `C(n+k−1, k−1)` | `C(n+k−1, k)` | `Chapter10.problem28_binom`, `problem28_printed_false` |
| 11-28(b), (c) | primes lost in the OCR | `f'' = x³`; `f''' = x + x²` | `Chapter11.problem28_b`, `problem28_c` |
| 11-32 | printed with `fg' − f'g = 0` | that form proved | `Chapter11Audit.problem32_printed` |
| 11-43 | nodes must be distinct, and `a < b` | interpolation error with distinct nodes | `Chapter11.problem43` |
| 11-57(b) | false for `n = 1` | proved for odd `n ≥ 3` | `problem57_b`, `problem57_b_n_eq_one` |
| 11-61 | equality at `n = 1` | strict for `n ≥ 2` | `problem61`, `problem61_n_eq_one` |
| 11 App. 6(c) | closed halves fail without continuity | strict halves; closed with continuity | `problem6_c`, `problem6_c_closed_fails`, `problem6_c_cont` |
| 11 App. 7 | `x²` also fails positivity | counterexample `x² + 1` | `problem7_counter2`, `problem7_counter2_spivak` |
| 12-6 | needs `(c, d) ≠ (0, 0)` | hypothesis added | `Chapter12.problem6` |
| 12-21 | nonvanishing must be of `f'(f⁻¹(b))`, not `f⁽ᵏ⁾` (`x³`) | corrected hypothesis | `Chapter12.problem21`, `problem21_literal_false` |
| 12 App. 8(d) | `arccos((a − y)/y)` | `(a − y)/a` | `Chapter12.Appendix.problem8_d` |
| 12 App. 9 | `P = (u(a), u(b))`, `Q = (v(a), v(b))` | `P = (u(a), v(a))`, `Q = (u(b), v(b))` | `Chapter12.Appendix.problem9` |
| 13-7(vi) | misread from the OCR | `1/[1/x]`, integrable with integral `π²/6 − 1` | `Chapter13.problem7_vi` |
| 13-39(c) | `g = 0`, `f = 1` gives equality | `f = λg` or `g = 0` | `problem39_c_cont` |
| 14-4(ii) | improper at the endpoints | constancy on `(0, π/2)` | `Chapter14.problem4_ii` |
| 14-6(ii) | no such `g` (left side even) | nonexistence; an improper reading for `x > 0` | `Chapter14.problem6_ii`, `Chapter14Audit.problem6_ii_improper` |
| 15-1(ii) | reading made a hypothesis | — | `Chapter15.problem1_ii` |
| 15-29(c) | `cos x = 1/√(1 + tan²x)` is `\|cos x\|`, not twice differentiable at `kπ + π/2` | the intended `(−1)ᵏ/√(1 + tan²x)` | `Chapter15.cosA`, `problem29_c` |
| 15-32(b) | a `+` between the two brackets | `−` | `Chapter15.problem32_b` |
| 16-1(a) | needs angle `AOC ≤ π/4` | hypothesis added | `Chapter16.problem1_a`, `problem1_a_needs_angle` |
| 16-1(b) | fails for `m = 2, 3` | proved for `m ≥ 4` | `problem1_b`, `problem1_b_fails_two`, `_three` |
| 18-1(vii) | function has empty domain | `\|x/sin x\| > 1` | `Chapter18.problem1_vii` |
| 18-7(c) | misprint `sinh x cosh x` | `sinh(x+y)` formula | `Chapter18.problem7_c` |
| 18-9(b) | `a, b < 1` should be `a, b < −1` | corrected range | `problem9_b_ii'` |
| 18-21(b) | needs `c < 0` (decay) | half-life for `c < 0` | `problem21_b`, `problem21_b_needs_decay` |
| 18-27 | solution family incomplete | full family | `Chapter18.problem27`, `problem27_other_solution` |
| 18-35(b) | `<` false when all `zᵢ` equal | `≤`, strict iff not all equal | `problem35_b`, `problem35_b_not_strict`, `problem35_b_strict` |
| 18-46(a) | printed `g` has `g' = 2g` | `g(x) = f(x₀+x) f(x₀−x)` | `problem46_a`, `p46_printed_g` |
| 19 text | partial-fraction numerator misprinted twice | correct numerator | `ex_rational_decomp`, `ex_book_numerator_wrong(')` |
| 19-22 | needs `x ≥ 0` | both signs | `Chapter19.problem22`, `problem22_neg` |
| 19-42(c) | the limit is printed `lim_{λ→π}` | `lim_{λ→∞}` | `Chapter19.problem42_c` |
| 19-46(b) | integrand must be `P − f` | corrected bounds | `problem46_ab` |
| 19-48(d) | Simpson's rule printed with factor `(b − a)/n` | `(b − a)/6n` | `problem48_d`, `problem48_d_printed_wrong` |
| 20 text | `0 < R` fails at `x = 0` | `x > 0` | `exp_unit_remainder` |
| 20-12(b) | needs `g(a) = 0` | hypothesis added | `Chapter20.problem12_b`, `problem12_b_counterexample` |
| 20-19(c) | the general bound is printed `2Nᵏ⁺¹` | `2ᵏNᵏ⁺¹` | `Chapter20.problem19_c`, `Chapter20Audit.problem19_c_printed_false` |
| 21-3(c) | `>` should be `≥` | `≥` | `Chapter21.problem3_c` |
| 21-3(c) | `c = max(1, 1/M)` should be smaller than both | `c = 1/(2(M+1))` | `problem3_c_const` |
| 22-13(a) | strict only for `n ≥ 2` | `n ≥ 2` | `Chapter22.problem13_a` |
| 22-25 | needs `bₙ ≠ b` eventually | eventually constant or `\|f'(b)\| ≤ 1` | `Chapter22.problem25`, `problem25_counterexample` |
| 22-29(a) | needs `a > 1` | `a > 1` | `problem29_a`, `problem29_a_correction` |
| 23 text | displayed index formulas describe the inverse permutation | correct rearrangement | `paradox_perm_bijective` |
| 23-5(b) | hint fails at `x = 1` | `0.999…` | `Chapter23.problem5_b`, `problem5_b_hint` |
| 23-6 | strict `< a_N` can fail | `≤ a_{N+1} ≤ a_N` | `Chapter23.problem6`, `problem6_strict_false` |
| 23-25(b) | needs `1 + aₙ > 0` | hypothesis added | `problem25_b`, `problem25_b_needs_pos` |
| 24-1(v) | misread from the OCR | `e^{−x²}/n`, uniformly convergent on `ℝ` | `Chapter24Audit.problem1_v'` |
| 24-10(b) | bound only for `N = K²` | for every `N ≥ 1` | `Chapter24.problem10_b`, `Chapter24Audit.problem10_b'` |
| 24-17(b) | `M ≥ √2` too weak | `M + 1 ≤ M²` | `problem17_b`, `problem17_b_counterexample` |
| 25-8(b) | conjugate of `α⁻¹` only with rational coefficients | rational form | `problem8_b_inv` |
| 27-1(ii) | misread from the OCR | `∑ (1 + 2i)/2ⁿ` | `Chapter27Audit.problem1_ii_printed` |
| 27-11(i) | the answer to the question asked is negative | counterexample `a = 1`, `b = i`, `c = −i` | `Chapter27.problem11_i` |
| 27-12(a) | the real part is printed `log(1 + x²)` | `½log(1 + x²)` | `Chapter27.problem12_a`, `Chapter27Audit.problem12_a_as_printed_false` |
| 27-17(d) | the left sum is printed `∑_{k=1}^{n}` | `∑_{k=1}^{n−1}` | `Chapter27.problem17_d_1`, `Chapter27Audit.problem17_d_as_printed_false` |
| 28-9(a) | needs `1 + 1 ≠ 0` | hypothesis; (b) shows failure | `Chapter28.problem9_a`, `problem9_b` |
| 29-2(b) | "similar" product fails for negatives (`−1/3`) | nonnegative product + rule of signs | `spivakMul`, `problem2_b_naive_mul_fails`, `Chapter29DirectB.problem2_b_naive_mul_fails_direct` |

Also silently corrected: Appendix 12 Problem 9 (`P`, `Q`) and 8(d)
(`(a − y)/a`), listed above once the audit confirmed them from the page images.

### (b) Spivak's answer section (3rd ed., pp. 609–654)

Checked entry by entry, first against the 3rd edition and then again against the
4th. In each case the development's value was already correct, and the answer
section is wrong. The last five rows were missed by the first pass and found by
the 4th-edition audit; all five are printed word for word in both editions.

| Problem | Spivak's answer (page) | The correct value | Lean |
|---|---|---|---|
| 4-1(v) | the *open* interval `(−2, 2)` (p. 614) | `[−2, 2]`: the inequality is `≥`, and `1/(1+x²) = 1/5` at `x = ±2` | `Chapter04.problem1_v` |
| 4-1(vii) | `(−∞, 1] ∪ [1, ∞)`, i.e. all of `ℝ` (p. 614) | `(−∞, −1] ∪ [1, ∞)` | `Chapter04.problem1_vii` |
| 7-1(v) | a maximum only for `a ≤ (1 + √5)/2` (p. 618) | `a ≤ (√5 − 1)/2`: the roots of `a² + a − 1` are `(−1 ± √5)/2` | `Chapter07.problem1_v` |
| 9-9(ii) | `f'(x + 3) = 5·0⁴ = 0` (p. 622) | `5x⁴` — the derivative is evaluated at the wrong point | `Chapter09.problem9_ii` |
| 18-1(vii) | a derivative formula (p. 636) for a function whose domain is empty | there is no point at which it can be asserted | `Chapter18.problem1_vii` |
| 18-22 | `T(t) = M + T₀e^{ct}` (p. 640) | `T(t) = M + (T₀ − M)e^{ct}`; as printed it fails at `t = 0` | `Chapter18.problem22` |
| 19-6(ix) | a primitive containing `log((4/3)(x²+x+1))` (p. 645) | no logarithm at all: `u/(2(u²+1))` was replaced by `log(u²+1)/4` | `Chapter19.problem6_ix` |
| 19-20 (third formula) | `… − (2n−3)/(2(n−1)) ∫dx/(x²+1)ⁿ⁻¹` (p. 646) | the second sign is `+`, as Spivak's own derivation on p. 647 has it | `Chapter19.problem20` |
| 20-3(v) | `∑_{i=0}^{11} 2ⁱ/i!` for `e²` to `10⁻⁵` (p. 647) | twelve terms miss by `≈1.01·10⁻⁵`; `∑_{k ≤ 13}` is needed | `Chapter20.problem3_v` |
| 20-8(iii) | `cᵢ = (i + 1)aᵢ` (p. 647) | `cᵢ = (i + 1)a_{i+1}` | `Chapter20.problem8_iii` |
| 24-6 | `f⁽ᵏ⁾(0) = (−1)ⁿ/(2n+1)!` for `k = 2n` (p. 650) | that is the Taylor *coefficient*; `f⁽ᵏ⁾(0) = k!aₖ = (−1)ⁿ/(2n+1)` | `Chapter24.problem6` |
| 27-3(iii) | radius `∞` for `∑ n!zⁿ/nⁿ` (p. 651) | radius `e`: `ⁿ√(n!)/n → 1/e`, not `0` | `Chapter27.problem3_ii`, `Chapter27Audit.answer_3_iii_not_infinite` |
| 4-7(a) | the line as `y = (−A/B)x + (−C/A)` (p. 614) | the constant term is `−C/B` (the printed one divides by `A`, which may be `0`) | `Fourth.ans04_problem7_a`, `ans04_problem7_a_printed_false` |
| 11-25(c) | "then `−M ≤ f(x) ≤ M`" (p. 637) | the step is about `f'(x)`; the final inequality is right | `Fourth.ans11_problem28_c`, `ans11_problem28_c_printed_false` |
| 11-28(c) | "`f''(x) = x² + x³/3 + a`" (p. 637) | `x²/2 + x³/3 + a`; the final formula for `f` is right | `Fourth.ans11_problem31_c` |
| 18-7(e) | `sinh x = (eˣ + e⁻ˣ)/2`, with derivative `cosh x = (eˣ − e⁻ˣ)/2` | the two formulas are the wrong way round | `Fourth.answer18_8_e_printed_false` |
| 20-3(iii) | the sum printed with `2ⁱ` for `2²ⁱ⁺¹` | the printed sum is `≈ 0.92`; `sin(½) ≈ 0.48` | `Fourth.answer20_3_iii_printed_false` |

Two further slips with no mathematical content: the answer section mislabels the
parts of Problem 4-1 (its "(iii)" is the answer to (ii)), and the answer to
27-2(i) writes the ratio of successive terms as `((n+1)/n)²|z|` for
`(n/(n+1))²|z|` (the limit is unaffected; the 4th edition corrects it).

### The 4th edition's answer section

Audited entry by entry in the same way (`Fourth/Answers01to14.lean`,
`Fourth/Answers15to30.lean`). Of the errors above that appear in the 3rd edition:

- **Fixed in the 4th:** 4-1(v), 7-1(v), 9-9(ii), 18-22 (now 18-23), 20-3(v),
  24-6.
- **Still present:** 4-1(vii); 19-20's sign (now 19-21(c)); 20-8(iii) (now
  20-7(iii)); and the five found only on the second pass (4-7(a), 11-25(c) = 4th
  11-28(c), 11-28(c) = 4th 11-31(c), 18-7(e) = 4th 18-8(e), 20-3(iii)).
- **Half fixed:** 19-6(ix) — the spurious logarithm is gone, but the new answer
  drops a factor of `8√3/9` and is still not a primitive
  (`Fourth.answer19_6_ix_printed_false`).
- **Replaced by a mislabelling:** 27-3 — the 4th edition swaps parts (ii) and
  (iii) and drops the "radius `∞`" answer, but its answer headed "(iii)" (radius
  `2`) is the answer to the new (ii), so `∑ n!zⁿ/nⁿ` (radius `e`) is left
  unanswered (`Fourth.answer27_3`).

New in the 4th edition's answers: 18-1(xi), a new part, prints `cos x/x` where
`sin x/x` belongs (`Fourth.answer18_1_xi_printed_false`), and 18-9(a) cites
Problem 7(a) where the renumbering made it 8(a). The answer to 11-5(v) is now
pinned down (`Fourth.ans11_problem5_v`): Spivak's answer is right when numbers
are written with non-terminating expansions, which his wording assumes.

### (c) Material new in the 4th edition

| Item | What is wrong | Lean |
|---|---|---|
| Ch. 5 text, p. 92 | for `f(x) = 3,000,000x` the text says `δ = ε/3,000,000` gives `\|f(x) − a\| < ε`; the limit is `3,000,000a` | `Fourth.Chapter05.text_3000000x` |
| 3-8 (expected answer) | "`a + d = 0` or `f = I`" misses the vacuous case `(x−1)/(x−1)` | `Fourth.Chapter03.problem8`, `problem8_vacuous` |
| 11-45 | needs `n ≥ 1` | `Fourth.Chapter11.problem45` |
| 11-59 | the answer `f'' = 1/2 + 1/f³` fails for the solution `f = 1` | `Fourth.Chapter11.problem59`, `problem59_counterexample` |
| 11 App. 8(c) | strict Jensen fails when all the `xᵢ` are equal | `Fourth.Chapter11Appendix.appendix_problem8_c` |
| 15-32, closing remark | the interval must be `(nπ, (n+1)π)` with `n ≥ 0` | `Fourth.Chapter15.problem32_example_interval` |
| Ch. 19 text, p. 395 (Wallis) | `∫₀¹(1−x²)ⁿ dx` printed with `2ⁿ`; the exponent is `2²ⁿ` (at `n = 1` the printed value is `1/3`, the true one `2/3`) | `Fourth.Chapter19.wallis_closed_form`, `wallis_closed_form_printed_false` |
| 21-3(c) | after the `max`→`min` fix, the printed inequality is still strict; Spivak's own constant gives only `≥` | `Fourth.Chapter21.problem3_c_min` |
| 22-32(a) | with the *open* interval, the illustrative counts `N(2;⅓,⅔) = 2`, `N(4;⅓,⅔) = 3` are wrong; both are `1` | `Fourth.Chapter22.problem32_a_examples` |
| 23-8 | the improved Leibniz estimate must be `≤ a_{N+1}`, not `<` (take `1, 1, 0, 0, …`, `N = 1`) | `Fourth.Chapter23.problem8_strict_false` |
| 24-11(b) | the conclusion drawn is written `f(1/N²) ≥ ¼`; the computation gives `f(1/N) ≥ ¼` | `Chapter24Audit.problem10_b'` |
| 27, answer "3(iii)" | the printed answer (radius `2`) is the answer to the 4th edition's 3(ii); its own 3(iii) is left unanswered | `Fourth.Chapter27.problem3_ii`, `problem3_iii` |

### (d) Corrections the 4th edition itself makes, which this project had already found

This is the strongest external check on the audit: in twenty-six places
Spivak's own revision changes exactly what the formalization had had to change.

| 3rd ed. | 4th ed. | The shared correction |
|---|---|---|
| 1-19(a), (d) | 1-19(a), (d) | `λ` must be `≥ 0` |
| 4-16 | 4-16 | the degenerate cases (two lines, one line, a point, `∅`) |
| 4 App. 2 (text) | same | the reduced cone–plane equation, without the spurious `α²` |
| 10-28 | 10-30 | `C(n+k−1, k)` for `C(n+k−1, k−1)` |
| 12-21 | 12-12 | the hypothesis is `f'(f⁻¹(x)) ≠ 0` |
| 12 App. 8(d) | 12 App. 8(e) | `arccos((a − y)/a)` |
| 12 App. 9 | 12 App. 9 | `P = (u(a), v(a))`, `Q = (u(b), v(b))` |
| 14-4(ii) | 14-3(ii) | the open interval `(0, π/2)` |
| 15-29(c) | 15-29(c) | rewritten so that the `|cos|` difficulty does not arise |
| 15-32(b) | 15-32(b) | the sign between the brackets is `−` |
| 16-1(a) | 16-1(a) | the hypothesis `∠AOB ≤ π/4` |
| Ch. 16 text | same | `aⁿ/n! → 0` needs `a` *positive* |
| Ch. 17, eq. (∗) | same | the lower limit of the integral is `θ(0)` |
| 18-7(c) | 18-8(c) | `sinh x cosh y + cosh x sinh y` |
| 19-42(c) | 19-43(c) | `lim_{λ→∞}` |
| 19-46(b) | 19-47(b) | the signs of the bounds |
| 19-48(d) | 19-49(d) | Simpson's factor `(b − a)/6n` |
| 20-16(d) | 20-23(d) | `− 2hf′(a)` |
| 20-19(c) | 20-26(c) | `\|b_jᵏ\| ≤ 2ᵏNᵏ⁺¹` |
| 21-3(c) | 21-3(c) | `c = min(1, 1/M)`, not `max` |
| 22-25 | 22-25 | the proviso that `bₙ ≠ b` |
| 23-6 | 23-8 | the Leibniz estimate is against `a_{N+1}` |
| 24-3(ii) | 24-3(ii) | `log(x − a)` needs `a < 0` |
| 24-17(b) | 24-18(b) | `M ≥ √2` is not enough |
| 27-12(a) | 27-12(a) | the real part is `½log(1 + x²)` |
| 27-17(d) | 27-17(d) | the left sum runs to `n − 1` |

Besides these, in about a dozen further places the 4th edition adds a hypothesis
the formalization had already been stated with — 5-32's nonzero leading
coefficients, 7-1(v), (vi)'s `a > −1`, 13-15's `a, b > 1`, 17's Theorem 4 for a
general conic, 26-7's `mᵢ > 0`, 28-7's quantifiers, 27-18(a) for all `n` — so no
new Lean was needed.

## Caveats

Everything in the book is formalized. What remains are matters of modelling, not
of coverage.

- **Liouville's theorem** (Chapter 19) is proved for the differential-field model
  of "elementary function"; translating an arbitrary real elementary expression
  into such a tower is not formalized. See "Gaps closed" above.
- **Drawing problems** and the **Appendix to Chapter 19** (volumes and surface
  areas, which the book never defines) are formalized through their analytic
  content. The drawing requests of Appendix 12 Problem 6(b) have no content
  beyond 6(b) itself. The new 19 App 11(c) takes from the Appendix's own
  "elementary geometry" the one fact that two spherical bands about different
  axes overlap in a set of positive area.
- **Implicit hypotheses** (e.g. in l'Hôpital's Rule, domains of `log`, Lean's
  `1/0 = 0`) are made explicit.
- `Chapter22.problem22_c` and `Chapter23.problem22` are proved under hypotheses
  *weaker* than the 4th edition's (`c < 1` for `0 < c < 1`, `aₙ ≥ 0` for
  `aₙ > 0`), so they cover both editions.

## How to audit

```sh
lake build +SpivakCalculus          # the 3rd edition (129 modules)
lake build SpivakCalculus.Fourth    # both editions (129 + 29 modules)
lake env lean SpivakCalculus/AuditAll.lean
```

`AuditAll.lean` imports both editions and runs `Lean.collectAxioms` on every
declaration whose name starts with `Spivak` (excluding internal names). Expected
output:

    audited 9110 declarations: all use only propext, Classical.choice, Quot.sound

Any other axiom (in particular `sorryAx`) is reported as an error.
`Verify.lean` prints `#print axioms` for 148 representative results from
Chapters 1–14 and of the transcendence of `e`.

## Conventions

- Namespace `Spivak.ChapterNN` (4th edition: `Spivak.Fourth.ChapterNN`); text in
  `ChapterNN.lean` (and `ChapterNNText`), problems in `ChapterNNProblems` /
  `…ProblemsB` / `…ProblemsC`, appendices in `ChapterNNAppendix*`, the audit
  against the page images in `ChapterNNAudit` / `ChapterNNAnswers` /
  `AppendixAudit`, and the restatements under Spivak's continuity on `[a, b]` in
  `ChapterNNContS`.
- Problem `n` part `(iii)` becomes `problemn_iii`; lettered parts `problemn_a`.
  Numbered theorems of the text are `theoremN`.
- Where Spivak's point is that something follows from a restricted axiom list,
  the statement is made over the corresponding algebraic structure.
- "Find all `x` such that …" becomes an `iff` characterizing the solution set;
  "sketch" becomes the analytic facts the sketch displays.
