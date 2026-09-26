# Progress

Spivak's *Calculus* has **30 chapters** and, by the author's count in the
prefaces, about **785 problems**, most with several lettered parts. This branch
formalizes **the whole book in the 3rd edition** (1994): the text of every
chapter and appendix (definitions, theorems, corollaries, and the unnumbered
worked examples of the running text) and every problem, in every part, of
Chapters 1–30.

It builds. There is no `sorry`, no `axiom` and no `native_decide` anywhere.

The docstrings in the Lean sources say what each result formalizes.

## The companion 4th-edition branch

This branch is the 3rd edition alone. A companion branch, `fourth-edition`,
contains everything here and extends the development to the **4th edition**
(2008): its new, changed and rewritten material, together with a per-chapter
concordance between the two editions' problem numbers. The editions number
their problems differently, so a problem number used here is often a different
problem in the 4th edition; the concordance, which lives on that branch and not
here, is what translates between them.

## Status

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
- **Errors in Spivak's answer section** — eleven of them; see below. A later audit of
  the 4th edition's answers found five more that both editions print (4-7(a), 11-25(c),
  11-28(c), 18-7(e), 20-3(iii)); they are recorded on the `fourth-edition` branch.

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
declaration; `grep -rn 'Correction to Spivak' SpivakCalculus` finds all 68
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

Checked entry by entry. In each case the development's value was already
correct, and the answer section is wrong.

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

Two further slips with no mathematical content: the answer section mislabels the
parts of Problem 4-1 (its "(iii)" is the answer to (ii)), and the answer to
27-2(i) writes the ratio of successive terms as `((n+1)/n)²|z|` for
`(n/(n+1))²|z|` (the limit is unaffected; the 4th edition corrects it).

### (c) The 4th edition's independent agreement

The strongest external check on the list above is not on this branch at all.
In twenty-six of these places Spivak's own 4th edition (2008) changes exactly
what the formalization of the 3rd had had to change — `λ ≥ 0` in 1-19(a), (d);
the degenerate cases of 4-16; `C(n+k−1, k)` in 10-28; the hypothesis
`f'(f⁻¹(x)) ≠ 0` in 12-21; the open interval in 14-4(ii); the sign in 15-32(b);
the angle hypothesis in 16-1(a); `lim_{λ→∞}` in 19-42(c); Simpson's factor
`(b − a)/6n` in 19-48(d); `2ᵏNᵏ⁺¹` in 20-19(c); `min` for `max` in 21-3(c);
`½log(1 + x²)` in 27-12(a); and so on. The two sets of corrections were made
independently and years apart — by a reader with page images and a proof
assistant on one side, and by the author revising his own book on the other —
and they agree item for item. In about a dozen further places the 4th edition
adds a hypothesis the Lean statement already carried, so no new Lean was
needed.

This is a fact about the 3rd-edition corrections, not about any code on this
branch. The full item-by-item table, and the 4th edition's own new errors, are
on the `fourth-edition` branch.

## Caveats

Everything in the book is formalized. What remains are matters of modelling, not
of coverage.

- **Liouville's theorem** (Chapter 19) is proved for the differential-field model
  of "elementary function"; translating an arbitrary real elementary expression
  into such a tower is not formalized. See "Gaps closed" above.
- **Drawing problems** and the **Appendix to Chapter 19** (volumes and surface
  areas, which the book never defines) are formalized through their analytic
  content. The drawing requests of Appendix 12 Problem 6(b) have no content
  beyond 6(b) itself.
- **Implicit hypotheses** (e.g. in l'Hôpital's Rule, domains of `log`, Lean's
  `1/0 = 0`) are made explicit.
- `Chapter22.problem22_c` and `Chapter23.problem22` are proved under hypotheses
  *weaker* than Spivak's (`c < 1` for `0 < c < 1`, `aₙ ≥ 0` for `aₙ > 0`), so
  one statement covers both editions.

## How to audit

```sh
lake build +SpivakCalculus          # the 3rd edition (129 modules)
lake env lean SpivakCalculus/AuditAll.lean
```

`AuditAll.lean` runs `Lean.collectAxioms` on every declaration whose name
starts with `Spivak` (excluding internal names). Expected output:

    audited 8593 declarations: all use only propext, Classical.choice, Quot.sound

Any other axiom (in particular `sorryAx`) is reported as an error.
`Verify.lean` prints `#print axioms` for 148 representative results from
Chapters 1–14 and of the transcendence of `e`.

## Conventions

- Namespace `Spivak.ChapterNN`; text in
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
