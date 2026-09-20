# SpivakCalculus

Lean 4 formalizations of the theorems and problems in Michael Spivak,
*Calculus* (3rd/4th edition).

See [PROGRESS.md](PROGRESS.md) for exactly which chapters and problems are
formalized. In short: **Chapters 1 and 2 are complete; Chapters 3–8 have all of
the text's theorems with selected problems; and `e` is proved transcendental.**
The transcendence of `π` is *not* done, and PROGRESS.md explains why. The book
has roughly 785 problems across 30 chapters, so this remains a partial project.

Chapters 5–8 use Spivak's own `ε`–`δ` definitions rather than Mathlib's
filters, so the three hard theorems are proved by his least-upper-bound
arguments.

## The document

`docs/spivak-formalization.pdf` is the English counterpart of the whole
development: every theorem and problem rendered as ordinary mathematical prose,
with the Lean name attached to each. Rebuild it with

```sh
cd docs && tectonic spivak-formalization.tex
```

## Building

```sh
../lakex build
```

`lakex` is the workspace's `lake` wrapper for the macOS 27 toolchain problem;
see the workspace README. On other systems, `lake exe cache get && lake build`.

`SpivakCalculus/Verify.lean` prints the axioms of a representative result from
each chapter. There is no `sorry` anywhere in the project.

## Layout

| File | Content |
|---|---|
| `SpivakCalculus/Chapter01.lean` | Basic Properties of Numbers: P1–P12, Theorem 1, Problems 1–25 |
| `SpivakCalculus/Chapter02.lean` | Numbers of Various Sorts: induction, binomial theorem, irrationality, Problems 1–26 |
| `SpivakCalculus/Chapter03.lean` | Functions: operations, composition, even/odd decomposition |
| `SpivakCalculus/Chapter04.lean` | Graphs: distance, lines, quadratic minima, circles |
| `SpivakCalculus/Chapter05.lean` | Limits: Spivak's `ε`–`δ` definition, Theorems 1 and 2 |
| `SpivakCalculus/Chapter06.lean` | Continuous Functions: Theorems 1 and 2, local sign lemmas |
| `SpivakCalculus/Chapter07.lean` | Three Hard Theorems: intermediate value, boundedness, extreme value |
| `SpivakCalculus/Chapter08.lean` | Least Upper Bounds: P13 and its consequences |
| `SpivakCalculus/Chapter09.lean` | Derivatives: Theorem 1, the power rule, the standard counterexamples |
| `SpivakCalculus/Chapter10.lean` | Differentiation: Theorems 1-9, including the Chain Rule |
| `SpivakCalculus/Chapter11.lean` | Significance of the Derivative: Rolle, the Mean Value Theorem, corollaries |
| `SpivakCalculus/TranscendenceE.lean` | Chapter 21: `e` is transcendental |
| `SpivakCalculus/Verify.lean` | axiom audit |
| `docs/spivak-formalization.tex` / `.pdf` | the whole development written out as English mathematics |
