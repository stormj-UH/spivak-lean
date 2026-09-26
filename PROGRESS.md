# Progress

Spivak's *Calculus* has **30 chapters** and, by the author's count in the
prefaces, about **785 problems**, most with several lettered parts. The
formalization now covers **the whole book**: the text of every chapter and
appendix (definitions, theorems, corollaries, worked examples) and every
problem, in every part, of Chapters 1–30. The exceptions are listed under
[Caveats](#caveats); they are a handful of individual items, not chapters.

`docs/spivak-formalization.pdf` renders all of it as English mathematics.

## Status

| Ch. | Title | Text | Problems | Files |
|---|---|---|---|---|
| 1 | Basic Properties of Numbers | all | all 25 | `Chapter01` |
| 2 | Numbers of Various Sorts | all | all 28 | `Chapter02`, `Chapter02ProblemsB` |
| 3 | Functions (+ appendix: ordered pairs) | all | all 28 | `Chapter03`, `Chapter03ProblemsB` |
| 4 | Graphs (+ appendices: vectors, conics, polar coordinates) | all | all 23, and all appendix problems | `Chapter04`, `Chapter04ProblemsB` |
| 5 | Limits | all | all 41 | `Chapter05`, `Chapter05Problems`, `Chapter05ProblemsB` |
| 6 | Continuous Functions | all | all 16 | `Chapter06`, `Chapter06Problems`, `Chapter06ProblemsB` |
| 7 | Three Hard Theorems | all (Theorems 1–11) | all 20 | `Chapter07`, `Chapter07Problems`, `Chapter07ProblemsB` |
| 8 | Least Upper Bounds (+ appendix: uniform continuity) | all | all 20, and the appendix problems | `Chapter08`, `Chapter08Problems`, `Chapter08ProblemsB` |
| 9 | Derivatives | all | all 30 | `Chapter09`, `Chapter09Problems`, `Chapter09ProblemsB` |
| 10 | Differentiation | all (Theorems 1–9) | all 33 | `Chapter10`, `Chapter10Problems`, `Chapter10ProblemsB` |
| 11 | Significance of the Derivative | all (Theorems 1–9) | all 67 | `Chapter11`, `Chapter11Problems`, `Chapter11ProblemsB` |
| 11 App. | Convexity and Concavity | all (Theorems 1–4) | all 13 | `Chapter11Appendix`, `Chapter11AppendixB` |
| 12 | Inverse Functions | all (Theorems 1–5) | all 26 | `Chapter12`, `Chapter12Problems`, `Chapter12ProblemsB` |
| 12 App. | Parametric Representation of Curves | all | all 10 | `Chapter12Appendix`, `Chapter12AppendixB` |
| 13 | Integrals (+ appendix: Riemann sums) | all (Lemma, Theorems 1–8) | all 40 except 7(vii)\*; appendix 1–5 | `Chapter13`, `Chapter13Problems`, `Chapter13ProblemsB` |
| 14 | The Fundamental Theorem of Calculus | all | all 30 except 2(vii)\* | `Chapter14`, `Chapter14Problems`, `Chapter14ProblemsB` |
| 15 | The Trigonometric Functions | all (Theorems 1–5), `π`, `sin`, `cos` constructed | all 33 | `Chapter15`, `Chapter15Problems` |
| 16 | π is Irrational | all | all (1, 2) | `Chapter16`, `Chapter16Problems` |
| 17 | Planetary Motion | all (Theorems 1–4)\* | — | `Chapter17` |
| 18 | The Logarithm and Exponential Functions | all (Theorems 1–6), `log`, `exp` constructed | all 49 | `Chapter18`, `Chapter18Problems` |
| 19 | Integration in Elementary Terms (+ appendix) | all\* | all 48; appendix 1–13 | `Chapter19`, `Chapter19Text`, `Chapter19Problems`, `Chapter19ProblemsB`, `Chapter19Appendix` |
| 20 | Approximation by Polynomial Functions | all (Theorems 1–5) | all 21 | `Chapter20`, `Chapter20Text`, `Chapter20Problems` |
| 21 | e is Transcendental | all (proved twice) | all 8 | `Chapter21`, `Chapter21Problems`, `TranscendenceE` |
| 22 | Infinite Sequences | all (Theorems 1–3, Bolzano–Weierstrass) | all 33 | `Chapter22`, `Chapter22Problems`, `Chapter22ProblemsB` |
| 23 | Infinite Series | all (Theorems 1–9) | all 27 | `Chapter23`, `Chapter23Problems`, `Chapter23ProblemsB` |
| 24 | Uniform Convergence and Power Series | all (Theorems 1–6) | all 30 | `Chapter24`, `Chapter24Problems`, `Chapter24ProblemsB`, `Chapter24ProblemsC` |
| 25 | Complex Numbers | all (Theorems 1, 2) | all 12 | `Chapter25`, `Chapter25Problems` |
| 26 | Complex Functions | all (Theorems 1, 2 = FTA) | all 10 | `Chapter26`, `Chapter26Problems` |
<!-- TODO Chapter 27 -->
| 27 | Complex Power Series | *TODO Chapter 27* | *TODO Chapter 27* | *TODO Chapter 27* |
| 28 | Fields | all | all 11 | `Chapter28`, `Chapter28Problems` |
| 29 | Construction of the Real Numbers | all (Dedekind cuts, from `ℚ`) | all (1, 2)\* | `Chapter29`, `Chapter29Problems` |
| 30 | Uniqueness of the Real Numbers | all | all 5 | `Chapter30`, `Chapter30Problems` |

\* see [Caveats](#caveats).

Everything builds with no `sorry`. `SpivakCalculus/AuditAll.lean` checks
**every** declaration in the `Spivak` namespace — 7358 of them
<!-- TODO Chapter 27: coordinator updates the declaration count after Chapter 27 -->
— and all depend only on `propext`, `Classical.choice` and `Quot.sound`.
About 89,900 lines of Lean in 83 files (excluding Chapter 27).
<!-- TODO Chapter 27: update the line count -->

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

## Chapter notes

### Chapters 1–14

The text of Chapters 1–14 was completed first (see the PDF for the full
account). The second-phase `…ProblemsB` files finished every problem set:

- **Ch. 2:** `∛2`, `∛3` irrational (13(b)); `√2 + ∛2` irrational via a monic
  sextic and Problem 18(a) (18(c)); the seventeen professors (27, 28) in a
  possible-worlds model of knowledge.
- **Ch. 3:** the "only if" of Problem 8; parity tables (12); the pointwise order
  on functions (28).
- **Ch. 4:** every drawing problem, via the analytic facts the drawing displays;
  the classification of `Ax² + Bx + Cy² + Dy + E = 0`; the conic-sections and
  polar-coordinates appendix problems. Problem 19 (decimal-expansion functions)
  is in `Chapter05ProblemsB` with the digit machinery.
- **Ch. 5:** decimal-expansion functions (5, 28), `[x]`-type limits (4, 27), and
  the remaining parts.
- **Ch. 6:** points of continuity of the functions of 4-17 and 4-19 (2); 16(e), a
  function with only removable discontinuities is continuous off a countable set.
- **Ch. 7:** Problem 20: continuous functions taking every value exactly `n`
  times exist iff `n` is odd; 4(b), 13(b, c).
- **Ch. 8:** method of exhaustion (11); bisection proofs of Theorems 7-1, 7-2
  (15, 16); `lim sup`/`lim inf` of sets (18, 19); appendix problems.
- **Ch. 9:** Problem 30, readings of Leibniz notation.
- **Ch. 10:** the drill (2), particles (9), `(f∘g)⁽ⁿ⁾` (19), Hermite
  interpolation (24), `x^{2n} sin(1/x)` (31, 32), Leibnizian chain rule (33).
- **Ch. 11:** graph sketching (2, 3), median (4(b)), geometric optimization (12,
  15–18), interpolation error (43), l'Hôpital variants, 55(b), 57(b), 64–67.
  Appendix: inflection points, midpoint convexity, one-sided derivatives, weak
  convexity, epigraph.
- **Ch. 12:** remaining inverses, Schwarzian of `f⁻¹` (10), `f³ − 3f = x` (16),
  `(f⁻¹)⁽ᵏ⁾` (21), 24, 26. Appendix: Problems 2–10 (astroid, cardioid, cycloid,
  Cauchy MVT as tangent lines).
- **Ch. 13:** integrals needing `sin`/`π`/FTC (5–8), 17–35, 39, 40; Theorem 1 of
  the appendix for every integrable function; appendix problems 1–5.
- **Ch. 14:** Problems 1–7, 9, 10, 13–18, 20, 23, 24; improper integrals
  (`ImpTop`, `ImpBot`, `ImpBoth`, `ImpLeft`, `ImpRight`) and Problems 25–30.

### Chapter 15 — trigonometric functions

`π = 2∫₋₁¹√(1−x²)` (`piS`); `cos` on `[0, π]` as the inverse of `2A`, `A` the
sector area; Theorem 1 (`cos' = −sin`, `sin' = cos`); extension to `ℝ`;
identification with Mathlib; Theorems 2–5 (derivatives of `tan` etc.; of
`arcsin`, `arccos`, `arctan`; `f'' + f = 0`; addition formulas). Problems: all
33, including three alternative constructions (28–30), `sin` not algebraic over
rational functions (31), Sturm comparison (32), Riemann–Lebesgue (26).

### Chapter 16 — π is irrational

Niven's proof as Spivak gives it: `Chapter16.theorem1_sq` (`π²` irrational) and
`theorem1`. Problems: polygon areas `Aₘ = (m/2) sin(2π/m)`, `Aₘ → π`, and Viète's
product (`problem2_c_viete`).

### Chapter 17 — planetary motion

Newton's parallelogram argument; `det(c, c') = r²θ'`; Theorem 1 (second law ⇔
central force), Theorem 2 (inverse square ⇒ conic with the sun at a focus),
Theorem 3 (third law), Theorem 4 (conic orbit ⇒ inverse square law). There is no
separate problems file for this chapter.

### Chapter 18 — log and exp

`logS`, `expS`, `eS`, `rpowS`; Theorems 1–6; `e^{-1/x²}`; identification lemmas.
All 49 problems (hyperbolic functions, growth rates, differential and integral
equations, Gronwall, Napier, `xʸ = yˣ`, AM–GM and Jensen for integrals, flat
functions, `log₁₀ 2 ∉ ℚ`).

### Chapter 19 — integration in elementary terms

`Primitive`; table of primitives; Theorem 1 (parts), Theorem 2 (substitution);
`Chapter19Text`: every worked example, trigonometric integrals, reduction
formulas, factorization of real polynomials and the partial fraction theorem
(which Spivak does not prove). All 48 problems (Wallis, `∫e^{-x²} = √π/2`,
`∫ sin x/x = π/2`, Gamma function, Frullani, trapezoid and Simpson rules).
Appendix (the cosmopolitan integral): the analytic content of the disc, shell
and surface-area arguments, and all 13 appendix problems.

### Chapter 20 — Taylor polynomials

Derivative sequences; Theorems 1–4 (Taylor's Theorem with Cauchy, Lagrange and
integral remainders); Theorem 5 (`e` irrational); `Chapter20Text`: standard
Taylor polynomials, flat functions, `arctan` and `log(1+x)` estimates, numerical
values. All 21 problems (Landau's inequality, Machin, `10⁻¹⁰⁰⁰` error bounds).

### Chapter 21 — e is transcendental

Proved twice. `Chapter21.theorem1` follows Spivak's (Hilbert's) proof literally
with improper integrals and no Mathlib transcendence result
(`theorem1_transcendental`, `theorem1_transcendental_rat`, `theorem1_eS` for
Spivak's own `e`). `TranscendenceE.transcendental_e` is Hermite's argument on top
of Mathlib's `LindemannWeierstrass.exp_polynomial_approx` (the analytical half
of Lindemann–Weierstrass). Problems: all 8 (Liouville's inequality, a Liouville
number is transcendental, Cantor's diagonal argument, discontinuities of
monotone functions).

### Chapters 22–24 — sequences, series, uniform convergence

`SeqLim`; Theorems 1–3, the peak-point Lemma and Bolzano–Weierstrass; all 33
problems (Newton's method, the tower `a^{a^{⋯}}`, uniformly distributed
sequences). Series: Theorems 1–9 including Riemann's rearrangement theorem and
products of absolutely convergent series, and the Taylor series of the
elementary functions; all 27 problems. Uniform convergence: Theorems 1–6, the
nowhere-differentiable `∑{10ⁿx}/10ⁿ`, power series; all 30 problems (Abel's
theorem, Dini's theorem, regulated functions).

### Chapters 25–26 — complex numbers and functions

`SpivakComplex` (`ℂₛ`) as ordered pairs, isomorphic to Mathlib's `ℂ` (`toC`);
Theorem 1 (1)–(9), De Moivre, Theorem 2 (`n` distinct `n`-th roots), Cardano.
Complex limits, continuity and derivatives; no continuous square root on the
circle; Theorem 2 (the Fundamental Theorem of Algebra) by Spivak's
minimum-modulus proof, not by Mathlib's `Complex.isAlgClosed`. All 12 and all 10
problems.

### Chapter 27 — complex power series

<!-- TODO Chapter 27 -->
*TODO Chapter 27.*

### Chapters 28–30 — the Epilogue

Ch. 28: `SpivakField` / `SpivakOrderedField` on abstract operations, proved
equivalent to Mathlib's `Field` / linearly ordered field; the text's examples;
`ℂ` not orderable; the Archimedean property does not follow from the axioms
(hyperreals). All 11 problems. Ch. 29: Dedekind cuts built from scratch over `ℚ`
(Mathlib's `Real` is not used), the least upper bound theorem, all field and
order axioms, `Cut.complete_ordered_field_exists`. Both problems (Cauchy
sequences; decimals). Ch. 30: `theorem1`, every complete ordered field is
isomorphic to `ℝ`, by Spivak's construction; all 5 problems, including
uniqueness of the isomorphism. (This supersedes the earlier note that Chapter 29
was formalized only in the sibling `RealConstruction` project.)

## Corrections to Spivak

Each is marked **Correction to Spivak** in the docstring of the named
declaration (those marked ° were recorded in the first phase, in prose).

| Problem | What is wrong as printed | What is proved | Lean |
|---|---|---|---|
| 2-16° | improvement needs `m > 0`; (c): `(m+2n)/(m+n)` jumps over `√2` | `m > 0` added; witness `(3m+4n)/(2m+3n)` | `Chapter02.problem16_a'`, `problem16_c` |
| 3-8 | vacuous if `f∘f` is defined nowhere, e.g. `(x−1)/(x−1)` | proviso that `f∘f` is defined somewhere | `Chapter03.problem8_only_if` |
| 4-16 | a point or one/two lines also occur | classification with degenerate cases | `Chapter04.problem16`, `problem16_degenerate` |
| 11-43 | nodes must be distinct, and `a < b` | interpolation error with distinct nodes | `Chapter11.problem43` |
| 11-57(b) | false for `n = 1` | proved for odd `n ≥ 3` | `problem57_b`, `problem57_b_n_eq_one` |
| 11-61° | equality at `n = 1` | strict for `n ≥ 2` | `problem61`, `problem61_n_eq_one` |
| 11 App. 6(c) | closed halves fail without continuity | strict halves; closed with continuity | `problem6_c`, `problem6_c_closed_fails`, `problem6_c_cont` |
| 11 App. 7 | `x²` also fails positivity | counterexample `x² + 1` | `problem7_counter2`, `problem7_counter2_spivak` |
| 12-6° | needs `(c, d) ≠ (0, 0)` | hypothesis added | `Chapter12.problem6` |
| 12-21 | nonvanishing must be of `f'`, not `f⁽ᵏ⁾` (`x³`) | corrected hypothesis | `Chapter12.problem21`, `problem21_literal_false` |
| 13-39(c) | `g = 0`, `f = 1` gives equality | `f = λg` or `g = 0` | `problem39_c_cont` |
| 14-4(ii) | improper at the endpoints | constancy on `(0, π/2)` | `Chapter14.problem4_ii` |
| 14-6(ii) | no such `g` (left side even) | nonexistence | `Chapter14.problem6_ii` |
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
| 19-46(b) | integrand must be `P − f` | corrected bounds | `problem46_ab` |
| 20 text | `0 < R` fails at `x = 0` | `x > 0` | `exp_unit_remainder` |
| 20-12(b) | needs `g(a) = 0` | hypothesis added | `Chapter20.problem12_b`, `problem12_b_counterexample` |
| 21-3(c) | `>` should be `≥` | `≥` | `Chapter21.problem3_c` |
| 21-3(c) | `c = max(1, 1/M)` should be smaller than both | `c = 1/(2(M+1))` | `problem3_c_const` |
| 22-13(a) | strict only for `n ≥ 2` | `n ≥ 2` | `Chapter22.problem13_a` |
| 22-25 | needs `bₙ ≠ b` eventually | eventually constant or `\|f'(b)\| ≤ 1` | `Chapter22.problem25`, `problem25_counterexample` |
| 22-29(a) | needs `a > 1` | `a > 1` | `problem29_a`, `problem29_a_correction` |
| 23 text | displayed index formulas describe the inverse permutation | correct rearrangement | `paradox_perm_bijective` |
| 23-5(b) | hint fails at `x = 1` | `0.999…` | `Chapter23.problem5_b`, `problem5_b_hint` |
| 23-6 | strict `< a_N` can fail | `≤ a_{N+1} ≤ a_N` | `Chapter23.problem6`, `problem6_strict_false` |
| 23-25(b) | needs `1 + aₙ > 0` | hypothesis added | `problem25_b`, `problem25_b_needs_pos` |
| 24-10(b) | bound only for `N = K²` | suffices | `Chapter24.problem10_b` |
| 24-17(b) | `M ≥ √2` too weak | `M ≥ 2` | `problem17_b`, `problem17_b_counterexample` |
| 25-8(b) | conjugate of `α⁻¹` only with rational coefficients | rational form | `problem8_b_inv` |
| 28-9(a) | needs `1 + 1 ≠ 0` | hypothesis; (b) shows failure | `Chapter28.problem9_a`, `problem9_b` |
| 29-2(b) | "similar" product fails for negatives (`−1/3`) | nonnegative product + rule of signs | `spivakMul`, `problem2_b_naive_mul_fails` |

Also silently corrected misprints: Appendix 12 Problem 9 (`P`, `Q`) and 8(d)
(`(a − y)/a`). Chapter 15 readings: 1(ii) made a hypothesis, 29(c) needs the
sign `(−1)ᵏ`, 32(b) needs `g₁, g₂` continuous.

## Caveats

<!-- TODO gap: 13-7(vii) and 14-2(vii) (figures) -->
- **13-7(vii) and 14-2(vii)** refer to a function given only by a figure that
  was not available; they are not formalized. (Other figure-dependent problems —
  11-16, 11-19, Appendix 11 Problem 2, 16-1 — are formalized by modelling the
  figure or formalizing every natural reading.)
<!-- /TODO gap -->
<!-- TODO gap: Liouville / e^{-x²} non-elementary -->
- **Chapter 19:** Spivak's remark that `e^{-x²}` has no elementary primitive
  (Liouville) is not formalized; only the existence of a primitive
  (`ex_exp_neg_sq_primitive`) is.
<!-- /TODO gap -->
<!-- TODO gap: Ch17 ellipse area -->
- **Chapter 17, Theorem 3** (second law → third law) takes the area `πab` of the
  ellipse as a hypothesis (`harea`) instead of deriving it.
<!-- /TODO gap -->
<!-- TODO gap: Ch29 problems via bijection with Mathlib's ℝ -->
- **Chapter 29, Problems 1 and 2** define Spivak's operations on Cauchy-sequence
  classes and on decimals directly, but verify the field, order and completeness
  axioms by transport along a bijection with Mathlib's `ℝ` (`val`,
  `valRingEquiv`). The chapter's text (Dedekind cuts) does *not* use Mathlib's
  `ℝ`.
<!-- /TODO gap -->
<!-- TODO gap: π transcendental -->
- **`π` is transcendental** is not proved. Spivak only mentions it. It needs the
  full Lindemann–Weierstrass theorem, whose *algebraic* half is not in Mathlib:
  the argument for `e` works because the auxiliary polynomial has integer roots,
  so `gₚ` evaluated at them is visibly an integer; for `iπ` one needs symmetric
  functions of the conjugates of an arbitrary algebraic number and facts about
  algebraic integers.
<!-- /TODO gap -->
- Drawing problems and the Appendix to Chapter 19 (volumes and surface areas,
  which the book never defines) are formalized through their analytic content.
  The drawing requests of Appendix 12 Problem 6(b) have no content beyond 6(b).
- Implicit hypotheses (e.g. in l'Hôpital's Rule, domains of `log`, Lean's
  `1/0 = 0`) are made explicit.

## How to audit

```sh
../lakex build +SpivakCalculus          # the whole development (root module)
../lakex env lean SpivakCalculus/AuditAll.lean
```

`AuditAll.lean` imports `SpivakCalculus` and runs `Lean.collectAxioms` on every
declaration whose name starts with `Spivak` (excluding internal names). Expected
output:

    audited 7358 declarations: all use only propext, Classical.choice, Quot.sound

<!-- TODO Chapter 27: coordinator updates the count -->
Any other axiom (in particular `sorryAx`) is reported as an error.
`Verify.lean` prints `#print axioms` for 148 representative results from
Chapters 1–14 and `e`.

## Conventions

- Namespace `Spivak.ChapterNN`; text in `ChapterNN.lean` (and `ChapterNNText`),
  problems in `ChapterNNProblems` / `…ProblemsB` / `…ProblemsC`, appendices in
  `ChapterNNAppendix*`.
- Problem `n` part `(iii)` becomes `problemn_iii`; lettered parts `problemn_a`.
  Numbered theorems of the text are `theoremN`.
- Where Spivak's point is that something follows from a restricted axiom list,
  the statement is made over the corresponding algebraic structure.
- "Find all `x` such that …" becomes an `iff` characterizing the solution set;
  "sketch" becomes the analytic facts the sketch displays.
