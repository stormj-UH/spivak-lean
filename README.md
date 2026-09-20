# SpivakCalculus

Lean 4 formalizations of the theorems and problems in Michael Spivak,
*Calculus* (3rd/4th edition).

See [PROGRESS.md](PROGRESS.md) for exactly which chapters and problems are
formalized. In short: **Chapter 1 is complete (all 25 problems); Chapter 2 is
partial (14 of 28); Chapters 3–30 are not started.** The book has roughly 785
problems across 30 chapters, so this is the beginning of a long project, not a
finished one.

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
| `SpivakCalculus/Chapter02.lean` | Numbers of Various Sorts: induction, binomial theorem, `√2` irrational, Problems 1–6, 8–13, 19, 20 |
| `SpivakCalculus/Verify.lean` | axiom audit |
