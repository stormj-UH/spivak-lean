# Progress

Spivak's *Calculus* has **30 chapters** and, by the author's own count in the
prefaces, about **785 problems** (≈625 in the first edition plus ≈160 added in
the second), most of which have several lettered or roman-numbered parts. A
complete formalization is a multi-year project comparable in size to a large
slice of Mathlib's analysis library. This file records exactly what is done.

## Done

| Chapter | Title | Text results | Problems | Status |
|---|---|---|---|---|
| 1 | Basic Properties of Numbers | all | **25 of 25** | complete |
| 2 | Numbers of Various Sorts | all | 14 of 28 | partial |

Both files build with no `sorry`, and the audited results depend only on
`propext`, `Classical.choice` and `Quot.sound`.

### Chapter 1 — complete

All twelve properties P1–P12, the consequences derived in the text (including
Theorem 1, the triangle inequality, proved by Spivak's four-case argument), and
every one of Problems 1–25. Where a problem is really a consequence of P1–P12
it is stated for an arbitrary ordered field
(`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`), which is exactly Spivak's
axiom list; problems mentioning `√`, `∛`, `π` or `2^x` are stated over `ℝ` and
say so.

Notable: Problem 8 derives P10–P12 from P'10–P'13 for an abstract order
relation; Problem 24 models an arbitrary parenthesization by a binary tree and
proves every parenthesization of a sum gives the same value; Problem 25 uses
`ZMod 2` as the two-element field where `1 + 1 = 0`.

### Chapter 2 — partial

Done: the text results (induction, well-ordering, complete induction,
factorials, even/odd squares, irrationality of `√2`) and Problems
**1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 19, 20**. This includes the binomial
theorem, Vandermonde's identity, the four binomial-sum identities, the
geometric sum, telescoping sums, the three equivalent forms of induction,
rational/irrational combinations, and Binet's formula for the Fibonacci
numbers.

Not done:
- **7** (starred): `∑ kᵖ` is a polynomial in `n` of degree `p+1` with leading
  coefficient `1/(p+1)` — Faulhaber's formula. The telescoping lemma Spivak's
  method rests on *is* formalized (`problem6_telescope_sum`); the general
  statement is not.
- **14–18**: irrationality of `√2+√6` and `√2+√3`; `(p+√q)^m = a+b√q`; rational
  approximations to `√2`; prime factorization, `√n` irrational unless `n` is a
  square, and Euclid's infinitude of primes; the rational root theorem.
- **21–26**: not yet read from the source.
- **27, 28**: logic puzzles about a mathematics department, not mathematical
  statements; there is nothing to formalize.

## Not started

Chapters 3–30, i.e. functions, graphs, limits, continuity, the three hard
theorems, least upper bounds, derivatives, differentiation, the significance of
the derivative, inverse functions, integrals, the fundamental theorem,
trigonometric functions, `π` irrational, planetary motion, log and exp,
integration in elementary terms, polynomial approximation, `e` transcendental,
sequences, series, uniform convergence, complex numbers, complex functions,
complex power series, fields, and the construction and uniqueness of ℝ.

Note that Chapter 29 (Construction of the Real Numbers) is already formalized
independently in the sibling `RealConstruction` project in this workspace,
which builds ℝ from Cauchy sequences of rationals and proves it is a complete
Archimedean ordered field.

## Conventions

- One file per chapter, `SpivakCalculus/ChapterNN.lean`, namespace
  `Spivak.ChapterNN`.
- A problem with Spivak's number `n` and part `(iii)` becomes `problemn_iii`;
  lettered parts become `problemn_a`. Results proved in the running text keep
  descriptive names, except numbered theorems, which are `theoremN`.
- Mathlib is used freely for background facts and tactics. Where Spivak's point
  is that something follows from a restricted list of axioms, the statement is
  made over the corresponding algebraic structure rather than over `ℝ`, so the
  restriction is visible in the type.
- Where Spivak asks "find all `x` such that …", the formalization is an `iff`
  characterizing the solution set.
