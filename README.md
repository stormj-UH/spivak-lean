# SpivakCalculus

Lean 4 formalization of Michael Spivak, *Calculus*, 3rd edition (Cambridge University Press / Publish or Perish, 1994; problem numbers follow this edition): **the
complete book** — every definition, theorem and worked example of the text of
Chapters 1–30 and their appendices, and every problem, in every lettered part.

- Spivak's own definitions are used throughout: `ε`–`δ` limits and continuity,
  the derivative as a limit of difference quotients, the lower/upper-sum
  integral, and constructions of `π`, `sin`, `cos` (Chapter 15), `log`, `exp`
  (Chapter 18), the complex numbers (Chapter 25) and the real numbers as
  Dedekind cuts (Chapter 29). Identification lemmas (`Chapter15.piS_eq`,
  `sinS_eq`, `cosS_eq`, `Chapter18.logS_eq`, `expS_eq`, `eS_eq`, `rpowS_eq`)
  prove these are Mathlib's functions, which later chapters then use.
- `e` is transcendental, proved twice: by Spivak's argument (`Chapter21`, no
  Mathlib transcendence results) and by Hermite's on top of Mathlib's analytical
  half of Lindemann–Weierstrass (`TranscendenceE`). `π` is irrational
  (Chapter 16).
<!-- TODO gap: π transcendental -->
- The transcendence of `π` is **not** proved; Spivak only mentions it.
<!-- /TODO gap -->
- About forty statements are false as printed in the book; each is marked
  **Correction to Spivak** in its docstring and listed in PROGRESS.md.

See [PROGRESS.md](PROGRESS.md) for the per-chapter status, the list of
corrections, and the few caveats.

## The document

`docs/spivak-formalization.pdf` is the English counterpart of the whole
development: every chapter rendered as ordinary mathematical prose, with the
Lean name attached to each result, followed by the corrections to Spivak, the
caveats, and the verification. Rebuild it with

```sh
cd docs && tectonic spivak-formalization.tex
```

## Building

```sh
../lakex build +SpivakCalculus
```

builds the root module `SpivakCalculus.lean`, which imports every chapter.
`lakex` is the workspace's `lake` wrapper for the macOS 27 toolchain problem;
see the workspace README. On other systems, `lake exe cache get && lake build`.

There is no `sorry` anywhere in the project. The full axiom audit is
`SpivakCalculus/AuditAll.lean` (not imported by the root module):

```sh
../lakex env lean SpivakCalculus/AuditAll.lean
```

It runs `Lean.collectAxioms` over every declaration in the `Spivak` namespace
and reports

    audited 7358 declarations: all use only propext, Classical.choice, Quot.sound

<!-- TODO Chapter 27: coordinator updates the count -->
`SpivakCalculus/Verify.lean` additionally prints the axioms of 148
representative results from Chapters 1–14.

## Layout

All files are in `SpivakCalculus/`, namespace `Spivak.ChapterNN`.

| Chapter | Files | Content |
|---|---|---|
| 1 | `Chapter01` | Basic Properties of Numbers: P1–P12, Theorem 1, Problems 1–25 |
| 2 | `Chapter02`, `Chapter02ProblemsB` | Numbers of Various Sorts: induction, binomial theorem, irrationality; all problems |
| 3 | `Chapter03`, `Chapter03ProblemsB` | Functions; ordered pairs; all problems |
| 4 | `Chapter04`, `Chapter04ProblemsB` | Graphs; vectors, conics, polar coordinates; all problems |
| 5 | `Chapter05`, `Chapter05Problems`, `Chapter05ProblemsB` | Limits (Spivak's `ε`–`δ`); all problems |
| 6 | `Chapter06`, `Chapter06Problems`, `Chapter06ProblemsB` | Continuous Functions; all problems |
| 7 | `Chapter07`, `Chapter07Problems`, `Chapter07ProblemsB` | Three Hard Theorems by least upper bounds; all problems |
| 8 | `Chapter08`, `Chapter08Problems`, `Chapter08ProblemsB` | Least Upper Bounds; uniform continuity; all problems |
| 9 | `Chapter09`, `Chapter09Problems`, `Chapter09ProblemsB` | Derivatives; all problems |
| 10 | `Chapter10`, `Chapter10Problems`, `Chapter10ProblemsB` | Differentiation, the Chain Rule; all problems |
| 11 | `Chapter11`, `Chapter11Problems`, `Chapter11ProblemsB`, `Chapter11Appendix`, `Chapter11AppendixB` | Rolle, MVT, l'Hôpital; convexity; all problems |
| 12 | `Chapter12`, `Chapter12Problems`, `Chapter12ProblemsB`, `Chapter12Appendix`, `Chapter12AppendixB` | Inverse functions; parametric curves; all problems |
| 13 | `Chapter13`, `Chapter13Problems`, `Chapter13ProblemsB` | Spivak's integral; Riemann sums; problems |
| 14 | `Chapter14`, `Chapter14Problems`, `Chapter14ProblemsB` | Fundamental Theorem; improper integrals; problems |
| 15 | `Chapter15`, `Chapter15Problems` | Trigonometric functions constructed; all problems |
| 16 | `Chapter16`, `Chapter16Problems` | `π` is irrational; Viète; all problems |
| 17 | `Chapter17` | Planetary motion: Kepler's laws |
| 18 | `Chapter18`, `Chapter18Problems` | `log`, `exp` constructed; all problems |
| 19 | `Chapter19`, `Chapter19Text`, `Chapter19Problems`, `Chapter19ProblemsB`, `Chapter19Appendix` | Integration in elementary terms; cosmopolitan integral; all problems |
| 20 | `Chapter20`, `Chapter20Text`, `Chapter20Problems` | Taylor's Theorem, `e` irrational; all problems |
| 21 | `Chapter21`, `Chapter21Problems`, `TranscendenceE` | `e` is transcendental (two proofs); all problems |
| 22 | `Chapter22`, `Chapter22Problems`, `Chapter22ProblemsB` | Sequences, Bolzano–Weierstrass, Cauchy; all problems |
| 23 | `Chapter23`, `Chapter23Problems`, `Chapter23ProblemsB` | Series, rearrangements; all problems |
| 24 | `Chapter24`, `Chapter24Problems`, `Chapter24ProblemsB`, `Chapter24ProblemsC` | Uniform convergence, power series; all problems |
| 25 | `Chapter25`, `Chapter25Problems` | Complex numbers as ordered pairs; all problems |
| 26 | `Chapter26`, `Chapter26Problems` | Complex functions, Fundamental Theorem of Algebra; all problems |
| 27 | <!-- TODO Chapter 27 --> *TODO Chapter 27* | Complex power series |
| 28 | `Chapter28`, `Chapter28Problems` | Fields; all problems |
| 29 | `Chapter29`, `Chapter29Problems` | Reals as Dedekind cuts; all problems |
| 30 | `Chapter30`, `Chapter30Problems` | Uniqueness of the reals; all problems |
| — | `Bridge` | Spivak's derivative and continuity agree with Mathlib's |
| — | `Verify` | axioms of 148 representative results |
| — | `AuditAll` | full axiom audit of every `Spivak` declaration |
| — | `docs/spivak-formalization.tex` / `.pdf` | the whole development as English mathematics |
