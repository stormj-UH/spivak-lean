# Progress

Spivak's *Calculus* has **30 chapters** and, by the author's count in the
prefaces, about **785 problems**, most with several lettered parts. This file
records exactly what is formalized.

## Status

| Chapter | Title | Text results | Problems |
|---|---|---|---|
| 1 | Basic Properties of Numbers | all | **25 of 25** |
| 2 | Numbers of Various Sorts | all | **26 of 28** |
| 3 | Functions | operations, composition; appendix on ordered pairs | **28 of 28** |
| 4 | Graphs | distance, lines, quadratics, circle; vectors and polar appendices | 10 of 23 |
| 5 | Limits | **Theorems 1 and 2**, worked examples, all four extra limit notions | **38 of 41** |
| 6 | Continuous Functions | **Theorems 1, 2, 3** | **16 of 16** |
| 7 | Three Hard Theorems | **Theorems 1–11** | **19 of 20** |
| 8 | Least Upper Bounds | **P13** and consequences; appendix on uniform continuity | **16 of 20** |
| 9 | Derivatives | **Theorem 1**, all worked examples | **29 of 30** |
| 10 | Differentiation | **Theorems 1–9**, including the Chain Rule | **26 of 33** |
| 11 | Significance of the Derivative | **Theorems 1–9**, Corollaries 1–3 | **48 of 67** |
| 11 App. | Convexity and Concavity | **Definitions 1–2, Lemma, Theorems 1–4**, Spivak's example | 5 of 13 |
| 12 | Inverse Functions | **Theorems 1–5**, derivative of `x^{1/n}` | 19 of 26 |
| 12 App. | Parametric Curves | derivative rules for curves | 1 |
| 13 | Integrals | **Lemma, Theorems 1–8**, all worked examples | **25 of 40** |
| 13 App. | Riemann Sums | **Theorem 1** for continuous `f` | — |
| 14 | The Fundamental Theorem | **Theorems 1, 2**, Corollary, second proof of 13-3 | 12 of 30 |
| 21 | `e` is Transcendental | **the main theorem** | — |

Everything builds with no `sorry`, and every audited result depends only on
`propext`, `Classical.choice` and `Quot.sound`. About 17,400 lines.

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
  Mathlib's topology, and then his Theorems 4–9: the two intermediate-value
  variants, boundedness below, the minimum, the existence of square roots, and
  that **every odd-degree equation has a root**.  The last is proved as Spivak
  does, by showing the leading term dominates once `|x|` exceeds the sum of the
  absolute values of the remaining coefficients, then applying Theorem 1.
- `Chapter08` states P13 explicitly, proves uniqueness of least upper bounds,
  the greatest lower bound property, that `sup {x | x² < 2} = √2`, and the
  Archimedean property.

Chapter 5's problem set now includes the algebraic limits of Problems 1 and 2,
the translation and locality results (9, 10, 11), monotonicity and the squeeze
theorem (12, 13), the behaviour of `|f|`, `max` and `min` (16), the
non-existence results for `1/x` and the Dirichlet function (17, 19), the
bounded-times-vanishing lemma (21), the sum criterion (22), the equivalent and
inequivalent restatements of the definition (25, 26), the one-sided limit
criterion (29, 30), limits at infinity (33, 34), infinite limits (37, 38), and
the fallacy of Problem 41.  Chapter 7 adds Problems 5, 10, 11, 14 and 19.  Chapter 6 adds Theorem 3 and
Problems 1, 3, 4, 5, 7, 8, 10, 14 and 16: continuous extensions, the
`|f(x)| ≤ |x|` criterion, a function continuous nowhere whose absolute value is
continuous everywhere, a function continuous at exactly one point, additive
functions continuous at `0`, the even/odd and nonnegative-difference
decompositions of a continuous function, pasting, and filling a removable
discontinuity.

The problem sets of Chapters 3–8 are now nearly complete, in
`Chapter03`, `Chapter04` and the `ChapterNNProblems` files: in Chapter 3 all 28
(Lagrange interpolation, the even/odd decomposition, functional equations,
ordered pairs as sets); in Chapter 4 the line, distance and parabola problems
together with the vectors and polar-coordinates appendices; in Chapter 5 all but
Problems 5, 28 and 32; in Chapter 6 all sixteen (Thomae's function, removable
discontinuities, sign preservation); in Chapter 7 all but the starred Problem
20, together with Spivak's Theorems 10 and 11 on even-degree equations, which
had been missing; and in Chapter 8 everything except Problems 15, 16, 18 and 19,
including the Rising Sun lemma (Problem 20) and the appendix's proof that a
continuous function on `[a, b]` is uniformly continuous.

### Chapter 9 — derivatives

`HasDerivAtPoint f a d` is Spivak's boxed definition, built on the Chapter 5
limit, so the derivative is literally the limit of difference quotients. The
derivative is unique (by Theorem 5-1). The chapter's worked examples are all
here: constants, linear functions, `x²` and `x³` with Spivak's own `δ`'s, and
the general power rule `(xⁿ)' = n xⁿ⁻¹`, obtained from the factorization of
Problem 1-1(v) together with a lemma that limits add over a finite sum.

Theorem 1, that differentiability implies continuity, is proved as Spivak does.
The counterexamples are all there too: `|x|` is not differentiable at `0`
because the one-sided quotients are `1` and `−1`; `x sin(1/x)` is not, because
its difference quotient at `0` is exactly `sin(1/h)`, which Chapter 5 already
showed has no limit; and `x² sin(1/x)` **is**, with derivative `0`. Second
derivatives are defined and computed for `x²`.

**Problems** (`Chapter09Problems`), all but Problem 30, which asks only for
readings of Leibniz notation: derivatives of `1/x`, `1/x²` and `√x` with the
geometry of their tangent lines; `[x]`; shifting, scaling and periodicity;
Galileo's error and the falling chandelier; speed limits; pasting one-sided
derivatives; `|f| ≤ x²`, `|f| ≤ |x|^α` (`α > 1`) and `|f| ≥ |x|^β` (`β < 1`);
**Thomae's function is differentiable nowhere** (at irrationals via Dirichlet's
approximation theorem); the squeeze for derivatives; the tangent line meets a
polynomial doubly (`(x−a)² ∣ f − f'(a)(x−a) − f(a)`, by Spivak's argument);
the local property; symmetric and two-sided difference quotients; derivatives
of even and odd functions and of their `k`-th derivatives; the `k`-th
derivative of `xⁿ`; and the functions `|x|³`, `x⁴ sgn x` and `xⁿ·[x ≥ 0]`,
whose `(n−1)`-st derivative exists and whose `n`-th does not at `0`.

### Chapter 10 — the rules of differentiation

All nine of Spivak's theorems: constants and the identity, the sum rule, the
product rule, constant multiples (with negation and subtraction as corollaries),
the power rule by induction on `n` — which supersedes the direct proof in
Chapter 9 — the reciprocal rule, the quotient rule, and the **Chain Rule**.

The Chain Rule is proved Spivak's way, through the auxiliary function

    φ(h) = (f(g(a+h)) − f(g(a)))/(g(a+h) − g(a))  when the denominator is nonzero,
    φ(h) = f'(g(a))                               otherwise.

The point of the two-case definition, as Spivak stresses, is that
`(f∘g)(a+h) − (f∘g)(a) = φ(h)·(g(a+h) − g(a))` then holds in *both* cases, so
no division by a quantity that may vanish for arbitrarily small `h` is ever
performed. The naive argument fails for exactly this reason, and
`x² sin(1/x)` is the standard witness.

The reciprocal rule needs `g(a+h) ≠ 0` near `a`, which comes from continuity
(Theorem 9-1) and the local sign lemma (Theorem 6-3); this is recorded
explicitly rather than assumed.

As an application, the derivative of `x² sin(1/x)` away from `0` is computed to
be `2x sin(1/x) − cos(1/x)`, which together with `f'(0) = 0` from Chapter 9
shows that `f'` is not continuous at `0`.

**Problems** (`Chapter10Problems`): the warm-up derivatives of Problem 1;
`tan`, `cot`, `sec`, `csc`; `f'(f(x))` versus `f(f'(x))`; the chain-rule
exercises of Problem 6; the related rates of Problems 7 and 8; Problems 10–12;
the tangent lines of the circle, ellipse and hyperbola meet them once; `f + g`,
`f·g`, `|f|`, `max` and `min`; the **Schwarzian derivative**, its composition
law and its vanishing on Möbius transformations; **Leibniz's formula** for
`(fg)⁽ⁿ⁾`; antiderivatives of polynomials and of `∑ bₖ/xᵏ`; critical points of
`xⁿ + x` and `xⁿ`; double roots are the common roots of `f` and `f'`;
**Rolle's theorem for polynomials** by Spivak's sign argument; `f(x) = x g(x)`;
the `k`-th derivatives of `x⁻ⁿ`, `(x−a)⁻ⁿ` and `1/(x²−1)`; and the
impossibility of `x = f(x) g(x)` with `f(0) = g(0) = 0`.  Not done: the drill
of Problem 2, the particles of Problem 9, Problems 19 and 24 (the `n`-th
derivative of a composite and Hermite interpolation), Problems 31–32
(`x^{2n} sin(1/x)`), and the notation of Problem 33.

### Chapter 11 — where the derivative starts paying

Theorem 1: an interior maximum or minimum at which `f` is differentiable has
`f'(x) = 0`.  The proof is Spivak's sign argument on the two sides, run
directly against the `ε`–`δ` definition rather than through one-sided limits:
if `f'(x) > 0` the difference quotient is eventually positive, contradicting
its being `≤ 0` for small positive `h`.  Theorem 2 is the local version.

Theorem 3 is **Rolle's Theorem**, proved from the extreme value theorem of
Chapter 7: take the maximum and minimum guaranteed there; if either is
interior, Theorem 1 finishes it, and otherwise both are at the endpoints, where
`f(a) = f(b)` forces `f` to be constant, so the midpoint is an interior
maximum.

Theorem 4 is the **Mean Value Theorem**, obtained by applying Rolle to
`g(t) = f(t) − s(t − a)` with `s` the average slope.

The corollaries are the payoff, and are the first results that deduce
properties of `f` from properties of `f'`: a vanishing derivative on an
interval means constant; equal derivatives mean differing by a constant; and a
positive derivative means increasing, a negative one decreasing.  Both places
where the converse fails are recorded: `x³` has a critical point at `0` that is
not a local extremum, and `x³` is increasing although its derivative vanishes
somewhere.

Theorems 5 and 6 are the **second-derivative test** and its partial converse.
Spivak's hypothesis "`f''(a)` exists" is stated as: `f'` is the derivative of
`f` on an interval around `a`, and `f'` has derivative `d` at `a`.  The proof
of Theorem 5 is his — the sign of `f'(a+h)/h` fixes the sign of `f'` on each
side of `a` — except that the Mean Value Theorem is applied directly on
`[a, y]` rather than through Corollary 3.  It in fact gives a *strict* local
minimum, and that strict form shortens Theorem 6: where Spivak concludes that
`f` would be constant near `a`, here `a` would be a strict local maximum, which
a local minimum cannot be.  His worked example — `x³ − x` has a local maximum at
`−1/√3` and a local minimum at `1/√3` — is included.

Theorem 7 (a derivative with a limit at `a` takes that limit as its value)
supplies the `ε`–`δ` argument Spivak invites the reader to write: the Mean Value
Theorem on `[a, a+h]` or `[a+h, a]` gives `αₕ` strictly between, and `|αₕ − a| <
|h|` transfers the limit.

Theorem 8 is the **Cauchy Mean Value Theorem**, by Rolle applied to
`h(x) = f(x)[g(b) − g(a)] − g(x)[f(b) − f(a)]`, and `theorem8_gives_mvt`
records Spivak's remark that `g(x) = x` gives back the Mean Value Theorem.

Theorem 9 is **l'Hôpital's Rule**.  Spivak's two "implicit assumptions" — that
`f'` and `g'` exist near `a`, and `g' ≠ 0` there — become explicit hypotheses,
since in Lean `f'/g'` is just a quotient of two functions and carries no such
information.  His device of redefining `f(a) = g(a) = 0` is `redefineAt`, with
lemmas that the result is continuous at `a` and has the same derivative
everywhere else; then Rolle shows `g(x) ≠ 0` and Cauchy gives `f(x)/g(x) =
f'(αₓ)/g'(αₓ)`, with the final limit argument written out.

### `Bridge` — Spivak's definitions agree with Mathlib's

`Bridge.hasDerivAtPoint_iff : HasDerivAtPoint f a d ↔ HasDerivAt f d a`, and the
same for continuity.  Every theorem is still stated and proved with Spivak's
`ε`–`δ` definitions; the bridge is used only to *compute* derivatives of
concrete functions (polynomials, `√x`, and the `sin`/`cos` that Spivak himself
uses as examples before Chapter 15).

### Chapter 11 problems

48 of the 67 problems (most in every part), including: the closed-interval maximum problems (1),
unboundedness near a pole (1(vi)), the least-squares mean (4a) and 4(c), distance
to a line (6d), the optimization problems 8–11, 13, 14, polynomial intersections
(23a), the derivative bounds of 25, antiderivatives and falling bodies (28–30),
`lim f' = 0` at `∞` (31), Sturm separation (32), Lipschitz conditions (33, 34),
Rolle applications (35–37, 42), `x² = cos x` (38a), the acceleration bound (39a),
the logarithm's functional equation (40), Problem 41 via Theorem 6, `√66` by the
Mean Value Theorem (44), the one-sided MVT (45), Cauchy variants (46, 47), the
misuse of l'Hôpital (48), `x/tan x` and `(cos²x − 1)/x²` (49), Problem 50,
one-sided and `∞/∞` l'Hôpital (51a, 52), **Darboux's Theorem** (54), Problem 55(a),
`|f|` differentiable (56), `xⁿ + yⁿ = (x+y)ⁿ` (57a), tangent lines meeting once
(58, 59), 60, Bernoulli's inequality (61), `x⁴ sin²(1/x)` (62), the derivative of
`x² sin(1/x)` near `0` (63), and "increasing at a point" (65 a, c, d, e).

**Correction to Spivak:** Problem 61 claims `(1 + x)ⁿ > 1 + nx` for `n ≥ 1`; at
`n = 1` the sides are equal, so the strict inequality needs `n ≥ 2`
(`problem61_n_eq_one` records the equality).

Not formalized: 2, 3, 19–22 (sketching), 12, 15–18 (trigonometric geometry),
5, 53 (open-ended), and the starred 24, 26, 43, 64, 66, 67.  Parts left out of
formalized problems: 4(b), 23(b), 31(c), 38(b), 39(b), 51(b–d), 55(b), 57(b),
65(b, f).

### Appendix to Chapter 11 — convexity

Convexity is Spivak's *strict* notion.  Definitions 1 and 2 are proved
equivalent; Theorem 1 (the graph lies above each tangent line, and `f'` is
increasing) is proved from Definition 2 by bounding `f'(a)` between chord
slopes; the Lemma, and Theorems 2 and 3, follow.  The Lemma is proved with two
applications of the Mean Value Theorem, one on each side of `x`, instead of
Spivak's argument through the maximum.  **Theorem 4** (a function meeting each
tangent line once is convex or concave) follows Spivak's two steps: Rolle's
Theorem rules out three collinear points, and then a continuous path between
any two triples of points keeps the sign of the slope difference, by the
Intermediate Value Theorem.  Spivak's example — `1/(1+x²)` is convex on
`(1/√3, ∞)` and concave on `(−1/√3, 1/√3)` — is included.  Problems 4, 5(a, b),
8(a), **Jensen's inequality** (9) and 11(a).

### Chapter 12 — inverse functions

An inverse is any `g` with `g(f(x)) = x` on the interval.  Theorem 1 (`f⁻¹`, as
a set of reversed pairs, is a function iff `f` is one-one); Theorem 2 by
Spivak's straight-line path argument (the same device as Appendix Theorem 4);
Theorem 3 (the inverse is continuous); Theorem 4 (`f'(f⁻¹(b)) = 0` rules out
differentiability, with the cube root as example); Theorem 5, first in the form
its proof uses and then in Spivak's form; and `(x^{1/n})' = (1/n)x^{1/n−1}`.

Problems: 1(iii), 1(viii), 3, 4, 5, 6, 7(i–iii), 8, 9, 11 (the function defined
implicitly by `y⁵ + y + x = 0`), 12, 13, 14(b), 15, 18, 19, 20, 22, 23, 25.
**Correction to Spivak:** in Problem 6, "one-one iff `ad − bc ≠ 0`" needs
`(c, d) ≠ (0, 0)`; otherwise the domain is empty and the function is vacuously
one-one.  Not formalized: 1(i, ii, iv–vii), 2, 10, 14(a), 16, 17, 21, 24, 26.

### Appendix to Chapter 12 — parametric curves

Curves as pairs of functions, with the sum, scalar-multiple, reparameterization,
dot-product and determinant rules, the unit circle, and Problem 1 (the new
tangent line agrees with the old one for graphs).

### Chapter 13 — integrals

The integral is Spivak's, built from scratch rather than taken from Mathlib:
a partition of `[a, b]` is a finite set of points of `[a, b]` containing both
ends (`IsPartition`), `mᵢ` and `Mᵢ` are the `inf` and `sup` of `f` on
`[tᵢ₋₁, tᵢ]`, `L(f, P)` and `U(f, P)` are the usual sums, and `f` is integrable
when `sup L = inf U`; the common value is `integral f a b`, with Spivak's
conventions for `b ≤ a`.

Everything in the text is proved: the **Lemma** (adding points raises lower sums
and lowers upper sums, by inserting one point at a time), **Theorem 1**
(`L(f, P₁) ≤ U(f, P₂)`), **Theorem 2** (the `ε` criterion), **Theorem 3**
(continuous functions are integrable, via the uniform continuity of the
Appendix to Chapter 8 and the partition into `n` equal pieces), **Theorem 4**
(additivity over `[a, c] ∪ [c, b]`, both directions), **Theorems 5 and 6**
(linearity, with the sign cases for `c·f`), **Theorem 7** (`m(b−a) ≤ ∫ ≤
M(b−a)`) and **Theorem 8** (`∫ₐˣ f` is continuous). The worked examples are
there too: constants, the nonintegrable Dirichlet function, `∫ₐᵇ x dx` and
Archimedes' `∫ₐᵇ x² dx`.

**Problems** (`Chapter13Problems`): `∫ₐᵇ xᵖ dx` for all `p` (1–4); the double
integral of `f(x)g(y)` (9); Problems 10, 12, 13; functions all of whose lower
and upper sums agree (11a); translation and scaling of the variable, and
`∫₁ᵃ + ∫₁ᵇ = ∫₁ᵃᵇ` for `1/t` (14–16); monotone functions (20a–c); the mean
value theorem for integrals (23a–d); Problems 29, 31(b), 32(a) and 33; `|f|`,
`max`, `min`, positive and negative parts (36); `|∫f| ≤ ∫|f|` (37); **the
product of integrable functions is integrable** (38); and the **Cauchy–Schwarz
inequality** (39). From the Appendix, Theorem 1 on Riemann sums is proved for
continuous `f`. Not done: Problems 5–8 and 17, which need `sin`, `π` or the
Fundamental Theorem; 18, 21, 22, 24–28, 30, 34, 35 and 40; and the Appendix
problems.

### Chapter 14 — the Fundamental Theorem of Calculus

Both of Spivak's arguments in this chapter rest on one estimate
(`deriv_of_bounds`): if `Φ(y) − Φ(x)` lies between `m(y − x)` and `M(y − x)`
whenever `m ≤ f ≤ M` on `[x, y]`, then `Φ'(c) = f(c)` wherever `f` is continuous.
Applied to `F(x) = ∫ₐˣ f` it is **Theorem 1** (with the one-sided versions at
`a` and `b`, the lower-limit version `(∫ₓᵇ f)' = −f(x)`, and composition with the
Chain Rule); applied to the lower and upper integrals `𝐋∫ₐˣ f` and `𝐔∫ₐˣ f` —
whose additivity and bounds are proved too — it is Spivak's **second proof of
Theorem 13-3**: the two have the same derivative, so they differ by the constant
`0`. **Theorem 2** (`∫ₐᵇ g' = g(b) − g(a)` for integrable `g'`) is proved from
the Mean Value Theorem on each subinterval, and the **Corollary** follows. The
examples: `∫ₐᵇ xⁿ` for all `a < b`, `∫ₐᵇ x⁻ⁿ` away from `0`, and two areas.

**Problems** (`Chapter14Problems`) begin with Spivak's conventions in full —
`∫ₐᶜ + ∫ᶜᵇ = ∫ₐᵇ` for all orderings — and the First Fundamental Theorem on any
open interval of continuity. Then: 1(iii–v), 3(a), 8 (`∫₀ˣ f³ ≤ (∫₀ˣ f)²`),
11, 12 (`∫₀ˣ f(u)(x−u) du = ∫₀ˣ ∫₀ᵘ f`), 15(a, c) on periodic functions,
19 (`∫₁ᵃ + ∫₁ᵇ = ∫₁ᵃᵇ` for `1/t`, all `a, b > 0`), 21, 22, 23(a, b) on
separable equations, and 25(a) for `r = −n`. Most of the rest involve `sin`,
`cos`, `log` or inverse functions and are left for after Chapters 15–18.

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

Also not done: the Chapter 10–14 problems listed above, Chapters 15–20
and 22–30 (the trigonometric functions through complex power series, and the Epilogue), and the
few remaining problems of Chapters 3–8: Chapter 4 Problems 3, 5, 10–20; Chapter
5 Problems 5, 28, 32; Chapter 7 Problem 20; Chapter 8 Problems 15, 16, 18, 19;
and some lettered parts elsewhere.  Problem 6-16(e) is one Spivak explicitly
says cannot be settled with the tools available at that point in the book.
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
