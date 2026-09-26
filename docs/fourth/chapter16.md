# Chapter 16 (π is Irrational): 4th edition vs 3rd edition

4th edition pp. 324–329 (PDF pp. 338–343); 3rd edition pp. 321–326.

## Text

The chapter (still starred) is otherwise word-for-word the 3rd edition's: the same
`fₙ(x) = xⁿ(1−x)ⁿ/n!`, the same integrality of `fₙ⁽ᵏ⁾(0)` and `fₙ⁽ᵏ⁾(1)`, the same Theorem 1
(`π²` is irrational, hence `π` is), the same `G`, `H`, the same closing discussion of which
properties of `sin` the proof really uses. Figure 1 is the same.

One word changes, and it is a correction:

* p. 325 (3rd ed. p. 322): "if `a` is any number, and `ε > 0`, then for sufficiently large
  `n` we will have `aⁿ/n! < ε`" becomes "**if `a` is any positive number**, and `ε > 0`, …".
  (The argument that follows takes `n ≥ 2a`, which presupposes `a > 0`.) The existing
  `Chapter16.pow_div_factorial_small` already assumes `0 ≤ a`, so it proves the
  4th-edition statement; nothing new is needed.

No new or changed theorems, definitions, proofs or examples.

## Problems

Still two problems, 1 and 2, with the same parts and the same numbering. One change:

* **Problem 1(a)** gains the hypothesis "with `∠AOB ≤ π/4`":
  "For the areas of triangles `OAB` and `OAC` in Figure 1, **with `∠AOB ≤ π/4`**, show that
  we have `area OAC = ½√((1 − √(1 − 16 (area OAB)²))/2)`."

  This is exactly the hypothesis the 3rd-edition statement was missing: with
  `A = (x, y)` on the unit circle, `y⁴ − y² + 4(area OAB)² = 0`, and the printed formula
  picks the root `y² = (1 − √(1 − 16(area OAB)²))/2`, i.e. the one with `y ≤ x`, i.e.
  `∠AOB ≤ π/4`. `Chapter16.problem1_a` already proves precisely this (with the hypothesis
  written `y ≤ x`), and `Chapter16.problem1_a_needs_angle` refutes the 3rd-edition
  statement as printed. `Fourth.Chapter16.problem1_a` restates it with the 4th edition's
  own hypothesis `A = (cos θ, sin θ)`, `0 ≤ θ ≤ π/4`.

Problem 1(b) is unchanged (the `m ≥ 4` restriction recorded on `Chapter16.problem1_b` is
still needed in the 4th edition, and is still not printed). Problem 2 is unchanged, down to
the reference to "Problem 15-15" and the Viète product.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| **1(a)** | 1(a) | **changed** (hypothesis `∠AOB ≤ π/4` added; the 3rd ed. was false as printed) | `Fourth.Chapter16.problem1_a`, `Fourth.Chapter16.sin_le_cos_of_le_pi_div_four`; = `Chapter16.problem1_a` (with `Chapter16.problem1_a_areas`, `Chapter16.problem1_a_needs_angle`) |
| 1(b) | 1(b) | identical | `Chapter16.problem1_b` (+ `problem1_b_fails_two`, `problem1_b_fails_three`, `Chapter16.polyArea`, `polyArea_eq`) |
| 2(a) | 2(a) | identical | `Chapter16.problem2_a`, `problem2_a_ratio`, `Chapter16.alpha`, `alpha_isLeast`, `alpha_eq` |
| 2(b) | 2(b) | identical | `Chapter16.problem2_b` |
| 2(c) | 2(c) | identical | `Chapter16.problem2_c`, `problem2_c_4`, `problem2_c_8`, `problem2_c_16`, `viete_partial`, `problem2_c_viete` |
| Theorem 1 | Theorem 1 | identical | `Chapter16.theorem1`, `theorem1_sq` |
| text observation `aⁿ/n! → 0` | same | changed ("any *positive* number") | `Chapter16.pow_div_factorial_small` |

**Counts.** identical 4 problem parts + all of the text; renumbered 0; changed 1 problem
part (1(a)) and 1 text sentence; new 0.
