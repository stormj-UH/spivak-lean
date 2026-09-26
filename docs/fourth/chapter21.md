# Chapter 21 (*e* is Transcendental): 4th edition vs 3rd edition

4th edition pp. 442–451 (PDF pp. 456–465); 3rd edition pp. 435–444 (PDF pp. 447–456).

The chapter is essentially unchanged: same text, same Theorem 1 with the same (Hilbert's)
proof, same eight problems in the same order.  Only one definition, one problem and a
handful of cross-references differ.

## Text

* **p. 442 — the definition of an algebraic number changed.**  The 3rd edition (p. 435)
  requires the coefficients of `aₙxⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀ = 0` to be "integers and
  `a₀ ≠ 0` (this condition rules out the possibility that all `aᵢ = 0`)".  The 4th edition
  requires only that they be "integers **not all 0**", i.e. the standard definition.
  The two agree for every `x ≠ 0` and differ exactly at `x = 0`, which is algebraic in the
  4th-edition sense and not in the 3rd-edition sense.  Since `e ≠ 0`, the two readings of
  "`e` is transcendental" coincide.
  **Lean:** the existing `Chapter21Problems.Algebraic` is already the 4th-edition
  definition (with `algebraic_iff : Algebraic x ↔ IsAlgebraic ℤ x`); the comparison with
  the 3rd-edition definition is new: `Fourth.Chapter21.Algebraic₃`,
  `algebraic₃_iff` (`x ≠ 0`), `algebraic_zero`, `not_algebraic₃_zero`.
  `Chapter21.theorem1` / `theorem1_transcendental` cover Theorem 1 under either reading.
* **p. 444** — the reference to the gamma function is updated from "Problem 19-39" to
  "Problem 19-40"; the 3rd edition's `M_K` in the display defining the numbers is printed
  correctly as `M_k`.
* **p. 446** — the 3rd edition's typos `a₀M + a₁M + ⋯ + aₙMₙ` and `|eε_k|` are corrected
  to `a₀M + a₁M₁ + ⋯ + aₙMₙ` and `|ε_k|`.  (The Lean proof always used the correct forms.)
* **p. 450** — the Suggested Reading reference for the Rising Sun Lemma changes from
  `[32]` to `[38]`, and "Problem 10 of the Appendix to Chapter 11" becomes "Problem 9 of
  the Appendix to Chapter 11".

Everything else — the strategy discussion, the definitions of `M`, `M_k`, `ε_k`, the
divisibility arguments, the estimate `|ε_k| ≤ eⁿ(nA)ᵖ/(p-1)!`, and the philosophic
afterthoughts on "elementary" proofs and Lindemann's theorem — is word for word the same.

## Problems

Eight problems in both editions, in the same order and with the same stars.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(a) | 1(a) | identical | `Chapter21.problem1_a` |
| 1(b) | 1(b) | identical | `Chapter21.problem1_b_add`, `problem1_b_mul`, `problem1_remark` |
| 2 | 2 | identical | `Chapter21.problem2_i`, `problem2_ii`, `problem2_ii'` |
| *3(a) | *3(a) | identical | `Chapter21.problem3_a` |
| *3(b) | *3(b) | identical | `Chapter21.problem3_b` |
| *3(c) | *3(c) | **changed** — the constant is **corrected** from `c = max(1, 1/M)` to `c = min(1, 1/M)` | `Chapter21.problem3_c`, `problem3_c_core`, `problem3_c_const`; new: `Fourth.Chapter21.problem3_c_min` |
| *4 | *4 | identical | `Chapter21.problem4`, `problem4'` |
| *5(a) | *5(a) | identical | `Chapter21.problem5_a` |
| *5(b) | *5(b) | identical | `Chapter21.problem5_b` |
| *5(c) | *5(c) | identical | `Chapter21.problem5_c` |
| *5(d) | *5(d) | identical | `Chapter21.problem5_d` |
| *5(e) | *5(e) | identical | `Chapter21.problem5_e` |
| *5(f) | *5(f) | identical | `Chapter21.problem5_f` |
| *5(g) | *5(g) | identical | `Chapter21.problem5_g` |
| *5(h) | *5(h) | identical | `Chapter21.problem5_h` |
| *6 | *6 | identical | `Chapter21.problem6`, `problem6_uncountable` |
| *7(a) | *7(a) | identical | `Chapter21.problem7_a`, `problem7_a'` |
| *7(b) | *7(b) | identical (the trailing remark's reference `[32]` → `[38]`, "Problem 10" → "Problem 9" of the Appendix to Chapter 11) | `Chapter21.problem7_b`, `problem7_b'` |
| *8(a) | *8(a) | identical except the cross-reference 11-66 → 11-70 | `Chapter21.problem8_a`, `problem8_b_min` |
| *8(b) | *8(b) | identical except 11-66(a) → 11-70(a) | `Chapter21.problem8_b` |
| *8(c) | *8(c) | identical except 11-66(b) → 11-70(b) | `Chapter21.problem8_c`, `problem8_c'` |

**Counts.**  8 problems (21 parts): **20 identical**, **1 changed** (3(c), a corrected
misprint), **0 renumbered**, **0 new**.

## Corrections

* **Problem 3(c).**  The 4th edition corrects `max` to `min`, exactly as the 3rd-edition
  audit (`Chapter21Problems.problem3_c_const`) predicted.  A second, smaller inaccuracy
  survives: the printed inequality is strict (`|α - p/q| > c/qⁿ`), but with
  `c = min(1, 1/M)` the argument only gives `≥`, because Problem 3(b)/(c) yields
  `|α - p/q| ≥ 1/(Mqⁿ)` and the supremum `M` may be attained.
  `Fourth.Chapter21.problem3_c_min` proves the `≥` version with Spivak's own constant;
  `Chapter21.problem3_c_const` proves the strict version with the smaller constant
  `1/(2(M+1))`.
