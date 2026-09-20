# Progress

Spivak's *Calculus* has **30 chapters** and, by the author's count in the
prefaces, about **785 problems**, most with several lettered parts. This file
records exactly what is formalized.

## Status

| Chapter | Title | Text results | Problems |
|---|---|---|---|
| 1 | Basic Properties of Numbers | all | **25 of 25** |
| 2 | Numbers of Various Sorts | all | **26 of 28** |
| 3 | Functions | operations, composition | selected |
| 4 | Graphs | distance, lines, quadratics, circle | selected |
| 5 | Limits | **Theorems 1 and 2**, worked examples | — |
| 6 | Continuous Functions | **Theorems 1 and 2** | — |
| 7 | Three Hard Theorems | **Theorems 1, 2, 3** | — |
| 8 | Least Upper Bounds | **P13** and consequences | selected |
| 21 | `e` is Transcendental | **the main theorem** | — |

Everything builds with no `sorry`, and every audited result depends only on
`propext`, `Classical.choice` and `Quot.sound`. About 2,800 lines.

### Chapters 1 and 2 — complete

Chapter 1: P1–P12, all results derived in the text (including Theorem 1, the
triangle inequality, by Spivak's four-case argument), and Problems 1–25.
Problems that really follow from P1–P12 are stated over an arbitrary ordered
field, so the restriction is visible in the type.

Chapter 2: induction in its three equivalent forms, the binomial theorem,
Vandermonde, Faulhaber, the irrationality of `√2`, `√3`, `√5`, `√6`, `√2+√3`,
`√2+√6` and `√6−√2−√3`, the rational root theorem, Euclid's infinitude of
primes, the `n`-term Schwarz and arithmetic–geometric mean inequalities,
inductive sets, the Towers of Hanoi, and Binet's formula. Problems 1–26.
Not done: **18(c)** (`√2 + ∛2` irrational, needing a degree-six minimal
polynomial) and **27, 28**, which are logic puzzles about a mathematics
department with nothing to formalize.

### Chapters 5–8 — the analytic core

These use **Spivak's own `ε`–`δ` definitions**, not Mathlib's filters, so the
theorems are his:

- `Chapter05.ApproachesLimit f a l` is his boxed definition from page 96.
  Theorem 1 (limits are unique) and Theorem 2 (sum, product, reciprocal,
  quotient) are proved from it, along with his worked examples, including that
  `sin(1/x)` has no limit at `0`.
- `Chapter06.ContinuousAtPoint` and Theorems 1 and 2, plus the local sign
  lemmas Chapter 7 needs.
- `Chapter07` proves all three hard theorems — intermediate value, boundedness,
  extreme value — by Spivak's own least-upper-bound arguments, not by citing
  Mathlib's topology.
- `Chapter08` states P13 explicitly, proves uniqueness of least upper bounds,
  the greatest lower bound property, that `sup {x | x² < 2} = √2`, and the
  Archimedean property.

Problem coverage in Chapters 3–8 is selective rather than complete; the text's
theorems are all there.

### `e` is transcendental

`TranscendenceE.transcendental_e : Transcendental ℚ (Real.exp 1)`.

This is **not in Mathlib**. Mathlib has only the *analytical* half of
Lindemann–Weierstrass (`LindemannWeierstrass.exp_polynomial_approx`), which is
used here as input. The argument is Hermite's: with
`f = ∏_{i<N}(X − (i+1))`, whose roots are `1, …, N`, the estimates combine with
the integer coefficients `aₖ` into an integer

    I = a₀·nₚ − p·(a₀·gₚ(0) − ∑ₖ aₖ·gₚ(k))

that `p` does not divide, so `|I| ≥ 1`, while `|I| ≤ (∑|aₖ|)·c^p/(p−1)! → 0`.

## Not done

**`π` is transcendental.** This needs the full Lindemann–Weierstrass theorem,
whose *algebraic* half is the hard part and is not in Mathlib. The argument for
`e` above works because the roots of the auxiliary polynomial are ordinary
integers, so `gₚ` evaluated at them is visibly an integer. For `π` one applies
the theorem to `iπ`, whose conjugates are arbitrary algebraic numbers, and
proving the corresponding quantity is a rational integer requires the theory of
symmetric functions over the conjugates together with algebraic integers. That
is a substantial project in its own right — Mathlib has been carrying the
analytical half for years without it. Nothing here should be read as progress
toward it.

Also not done: Chapters 9–20 and 22–30 (derivatives through complex power
series, and the Epilogue), and full problem coverage for Chapters 3–8.
Chapter 29 (Construction of the Real Numbers) is formalized independently in
the sibling `RealConstruction` project in this workspace.

## Conventions

- One file per chapter, `SpivakCalculus/ChapterNN.lean`, namespace
  `Spivak.ChapterNN`.
- Problem `n` part `(iii)` becomes `problemn_iii`; lettered parts `problemn_a`.
  Numbered theorems of the text are `theoremN`.
- Where Spivak's point is that something follows from a restricted axiom list,
  the statement is made over the corresponding algebraic structure.
- "Find all `x` such that …" becomes an `iff` characterizing the solution set.
