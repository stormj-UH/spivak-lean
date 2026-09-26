# The 4th edition: concordance

Spivak's *Calculus*, 4th edition (2008), against the 3rd (1994). One file per
chapter, `chapterNN.md`, each containing:

- the page ranges of the two editions;
- a description of every change to the chapter's **text** (definitions,
  theorems, proofs, worked examples, figures), with the Lean name of anything
  new or restated;
- a **concordance table** of every problem and lettered part, with four columns:
  *4th-ed number*, *3rd-ed number*, *status* (identical / renumbered / changed /
  new / deleted, with the change described) and *Lean name*;
- the chapter's **counts**, and, where they arise, the **corrections to Spivak**
  needed for 4th-edition-only material.

The Lean is in `SpivakCalculus/Fourth/*.lean`, namespace
`Spivak.Fourth.ChapterNN`; the root module `SpivakCalculus/Fourth.lean` imports
the whole 3rd edition and then those 29 files. Chapters 9, 28, 29 and 30 need no
Lean file: their text and problems are unchanged.

Build both editions with `../lakex build SpivakCalculus.Fourth`.

## Index

Counts are of whole problems unless the entry says "parts". "Changed" counts a
problem with any altered part, wording included.

| File | Chapter | Problems 4th / 3rd | Identical | Renumbered | Changed | New | Lean |
|---|---|---|---|---|---|---|---|
| [chapter01.md](chapter01.md) | Basic Properties of Numbers | 25 / 25 | 24 | 0 | 2 parts (19(a), (d)) + 1 cross-reference | 0 | `Fourth/Chapter01.lean` |
| [chapter02.md](chapter02.md) | Numbers of Various Sorts | 28 / 28 | 27 | 0 | Problem 3 and the definition of `C(n,k)` before it | 0 | `Fourth/Chapter02.lean` |
| [chapter03.md](chapter03.md) | Functions (+ Ordered Pairs) | 28 / 28 | 27 | 0 | 1 (8) | 0 | `Fourth/Chapter03.lean` |
| [chapter04.md](chapter04.md) | Graphs (+ 3 appendices) | 23 / 23, appendices 7 + 3 + 10 | 21 + 18 | 0 | 16, 21(b), App 2 P3, App 3 P2(iii), App 1 P1(a) | App 2's vertical-plane paragraph | `Fourth/Chapter04.lean` |
| [chapter05.md](chapter05.md) | Limits | 42 / 41 | 34 | 1 | 6 | 1 (41) | `Fourth/Chapter05.lean` |
| [chapter06.md](chapter06.md) | Continuous Functions | 17 / 16 | 14 | 2 | 2 (wording only) | 1 (15) | `Fourth/Chapter06.lean` |
| [chapter07.md](chapter07.md) | Three Hard Theorems | 21 / 20 | 15 | 5 | 0 | 1 (16) | `Fourth/Chapter07.lean` |
| [chapter08.md](chapter08.md) | Least Upper Bounds (+ Uniform Continuity) | 20 / 20, appendix 4 | 19 + 4 | 0 | 1 (20, the Rising Sun Lemma) | 0 | `Fourth/Chapter08.lean` |
| [chapter09.md](chapter09.md) | Derivatives | 30 / 30 | 30 | 0 | 0 | 0 | — |
| [chapter10.md](chapter10.md) | Differentiation | 35 / 33 | 16 | 17 | 0 | 2 (17, 18) | `Fourth/Chapter10.lean` |
| [chapter11.md](chapter11.md) | Significance of the Derivative | 71 / 67 | 5 | 57 | 2 (35, 45) | 5 + 2 parts | `Fourth/Chapter11.lean` |
| [chapter11.md](chapter11.md) | — Appendix: Convexity | 13 / 13 | 3 | 9 | 1 (8, strict Jensen) | 1 part (9(b)) | `Fourth/Chapter11Appendix.lean` |
| [chapter12.md](chapter12.md) | Inverse Functions | 27 / 26 | 16 | 9 | 1 (12) | 1 (10) | `Fourth/Chapter12.lean` |
| [chapter12.md](chapter12.md) | — Appendix: Parametric Curves | 10 / 10 | 7 | 0 | 3 (3, 8(d)/(e), 9) | 1 part (8(c)) | `Fourth/Chapter12Appendix.lean` |
| [chapter13.md](chapter13.md) | Integrals (+ Riemann Sums) | 40 / 40, appendix 5 | 36 + 5 | 0 | 4 (15, 23, 25(g), 40) | 1 part (25(h)) | `Fourth/Chapter13.lean` |
| [chapter14.md](chapter14.md) | The Fundamental Theorem | 30 / 30 | 13 | 14 | 3 (3(ii), 6(a), 29(b)) | 3 parts (6(b), 6(c), 12(d)) | `Fourth/Chapter14.lean` |
| [chapter15.md](chapter15.md) | The Trigonometric Functions | 33 / 33 | 30 | 0 | 3, plus 29(c) rewritten | 0 | `Fourth/Chapter15.lean` |
| [chapter16.md](chapter16.md) | π is Irrational | 2 / 2 (4 parts) | 4 parts | 0 | 1 part (1(a)) + 1 text sentence | 0 | `Fourth/Chapter16.lean` |
| [chapter17.md](chapter17.md) | Planetary Motion | none in either edition | — | — | 4 text changes | — | `Fourth/Chapter17.lean` |
| [chapter18.md](chapter18.md) | Logarithm and Exponential | 49 / 49 | 39 | 19 | 5 | 4 parts; 3rd-ed 25 deleted | `Fourth/Chapter18.lean` |
| [chapter19.md](chapter19.md) | Integration in Elementary Terms (+ Cosmopolitan Integral) | 49 / 48, appendix 13 | 42 + 12 | 42 | 4 + 1 appendix | 1 (7) + 1 part (App 11(c)) + 2 pages of new text | `Fourth/Chapter19.lean` |
| [chapter20.md](chapter20.md) | Approximation by Polynomials | 28 / 21 | 18 | 13 | 3 | 7 (9–14, 19); text rewritten | `Fourth/Chapter20.lean`, `Fourth/Chapter20B.lean` |
| [chapter21.md](chapter21.md) | e is Transcendental | 8 / 8 (21 parts) | 20 parts | 0 | 1 (3(c)) | 0 | `Fourth/Chapter21.lean` |
| [chapter22.md](chapter22.md) | Infinite Sequences | 33 / 33 | 20 | 0 | 13 | 1 part (17(a)) | `Fourth/Chapter22.lean` |
| [chapter23.md](chapter23.md) | Infinite Series | 30 / 27 | 24 | 20 | 3 | 3 (5, 6, 11) + 3 parts (28(d)–(f)) | `Fourth/Chapter23.lean` |
| [chapter24.md](chapter24.md) | Uniform Convergence and Power Series | 31 / 30 | 26 | 0 | 4 | 1 (8) + 1 part (30(g)) | `Fourth/Chapter24.lean` |
| [chapter25.md](chapter25.md) | Complex Numbers | 12 / 12 (32 parts) | 26 parts | 0 | 6 parts (1(i)–(v), 6) | 0 | `Fourth/Chapter25.lean` |
| [chapter26.md](chapter26.md) | Complex Functions | 10 / 10 (26 parts) | 24 parts | 0 | 2 (4(c), 7) | 0 | `Fourth/Chapter26.lean` |
| [chapter27.md](chapter27.md) | Complex Power Series | 19 / 19 (82 rows) | 65 | 5 | 9 | 2 (15(c), 19(f)) | `Fourth/Chapter27.lean` |
| [chapter28.md](chapter28.md) | Fields | 11 / 11 (19 parts) | 17 parts | 0 | 2 (7, 9(a); wording) | 0 | — |
| [chapter29.md](chapter29.md) | Construction of the Real Numbers | 2 / 2 (8 parts) | 8 parts | 0 | 0 | 0 | — |
| [chapter30.md](chapter30.md) | Uniqueness of the Real Numbers | 5 / 5 (9 parts) | 9 parts | 0 | 0 | 0 | — |

## What the concordance is for

Two things came out of building it.

1. **Where the 4th edition confirms the audit.** In twenty-six places the 4th
   edition makes exactly a correction this project had already had to make to
   the 3rd — from `λ ≥ 0` in 1-19(a) to the upper limit `n − 1` in 27-17(d).
   The list is in [../../PROGRESS.md](../../PROGRESS.md), section (d) of
   "Corrections to Spivak". In a dozen further places it adds a hypothesis the
   Lean statement already carried, so nothing had to change.
2. **Where the 4th edition introduces errors of its own.** Twelve, including the
   exponent in Wallis' closed form (p. 395), the illustrative counts in 22-32(a),
   the strict inequality in 23-8 and the conclusion of 24-11(b); each is refuted
   in Lean. Section (c) of the same list.
