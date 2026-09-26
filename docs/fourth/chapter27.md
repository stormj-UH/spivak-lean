# Chapter 27 (Complex Power Series): 4th edition vs 3rd edition

4th edition pp. 555–578 (PDF pp. 569–592); 3rd edition pp. 546–568 (PDF pp. 558–580).
The 4th edition's chapter is one page longer, entirely because Problem 19 was expanded.

## Text

The chapter text is **unchanged**, page for page and word for word: infinite sequences of
complex numbers and their convergence, **Theorem 1** (convergence via real and imaginary
parts), sums and summability, **Theorem 2**, absolute convergence and **Theorem 3**, the
two consequences (absolute convergence implies convergence; rearrangement), complex power
series, **Theorem 4** and its proof, **Theorem 5** (the trichotomy) with the radius and
circle of convergence, the remark that the terms are unbounded outside the circle, the
algebraic manipulations (sums, Cauchy products, reciprocals), **Theorem 6** (term-by-term
differentiation) with the full ε/3 proof, its corollary, the explanation of the radius of
the Taylor series of `1/(1 + z²)` (Figure 5) and of `e^{−1/x²}`, the definitions of
`sin`, `cos`, `exp` by power series, `e^{iz} = cos z + i sin z`, `sin z = (e^{iz} −
e^{−iz})/2i`, `e^{iπ} = −1`, power series centered at `a` (Figure 6), re-expansion about
another point, the preview of complex analysis (Figures 7, 8), the unboundedness of `sin`,
Liouville's Theorem and the Fundamental Theorem of Algebra.  Figures 1–8 are identical.
Lean: `SpivakCalculus/Chapter27.lean`.

The only new figure in the chapter is **Figure 9** (the graph of `φ₂` on `[0, 1]` with its
roots `x₀`, `x₁`), which belongs to the new part 19(e).

## Chapter problems

Both editions have **19 problems**.  Nothing is added or removed at the top level; the
numbering of the problems themselves is unchanged.  Within them: two parts of Problem 3 are
interchanged, Problem 12(a) is corrected, Problem 15 gains a part, Problem 17(d) is
corrected, Problem 18(a) is generalised, and Problem 19's part (e) is split into four with
one strengthened conclusion.  Cross-references are renumbered (23-7 → 23-9, 24-15 → 24-16,
19-40 → 19-41) to match the 4th edition's own problem numbers.

New/changed Lean is in `SpivakCalculus/Fourth/Chapter27.lean`
(namespace `Spivak.Fourth.Chapter27`).

### Summary of the changes

* **3 (preamble)** — "the root test (Problem 23-9)" (3rd: 23-7), and a new sentence: "(In
  some cases, you will need limits derived in the problems to Chapter 22.)"
* **3(ii) / 3(iii)** — interchanged.  4th-ed 3(ii) is `∑ n zⁿ/2ⁿ`, 4th-ed 3(iii) is
  `∑ n! zⁿ/nⁿ`.
* **4(a)** — "Use Problem 23-9" (3rd: 23-7).  Statement unchanged.
* **12(a)** — **corrected**: `log(x ± i) = log(√(1 + x²)) ± i(π/2 − arctan x)`, where the
  3rd edition printed `log(1 + x²)` (false: the real part must be ½log(1 + x²)).  The
  parenthetical hint now says "`π/2 − arctan x = arctan 1/x` for `x > 0`" (3rd: `x ≠ 0`,
  also false for `x < 0`).
* **15(b)** — weakened to a conditional: "Show that **if** `r = lim rₙ` exists, then
  `r = 1 + 1/r`, so `r = (1 + √5)/2`."
* **15(c)** — **new**: "Prove that the limit does exist.  Hint: If `rₙ < (1 + √5)/2`, then
  `rₙ² − rₙ − 1 < 0` and `rₙ < rₙ₊₂`."
* **15(d)** — the 3rd edition's 15(c), with "Problem 24-16" (3rd: 24-15).
* **16 (preamble)** — "the smallest absolute value of the **non-zero** numbers `z = 2kπi`
  for which `eᶻ − 1 = 0`" (3rd: "the numbers `z = 2kπi`").  No mathematical change.
* **17(d)** — **corrected**: the first display is `∑_{k=1}^{n−1} kᵖ = n^{p+1}/(p+1) +
  ∑_{k=1}^{p} (b_k/k)C(p, k−1)n^{p−k+1}` (3rd: `∑_{k=1}^{n}`, which is false).
* **18(a)** — the reflection formula `φₙ(x) = (−1)ⁿφₙ(1 − x)` is now stated for all `n`
  (3rd: "for `n > 1`"), and the hint drops "starting with `n = 2`".
* **19(d)** — "Problem 19-41(d)" (3rd: 19-40(d)).
* **19(e)** — rewritten.  It still begins with `∫₀^{1/2} φ₂ = ∫₀¹ φ₂ = 0`, but now asks
  for the sign of `ψ̄(x) = ∫₀ˣ ψ₂` (`≥ 0` on `[0, ½]`, `≤ 0` on `[½, 1]`) with
  `ψ̄(n) = 0`, with the hint "Graph `ψ̄` on `[0,1]`, paying particular attention to its
  values at `x₀`, `½`, and `x₁`, where `x₀` and `x₁` are the roots of `φ₂`" (Figure 9).
* **19(f)** — **new**: "Noting that `ψ̄(x) = −ψ̄(1 − x)`, show that `ψ̄̄(x) = ∫₀ˣ ψ̄(t) dt
  ≥ 0` on `[0,1]`, and hence everywhere, with `ψ̄̄(n) = 0` for all `n`."
* **19(g)** — the second half of the 3rd edition's 19(e): `∫ₙ^∞ ψ₂(t)/2t² dt > 0`.
* **19(h)** — the 3rd edition's 19(f), **strengthened** to the two-sided bound
  `0 < ∫ₙ^∞ ψ₂(t)/2t² dt < 1/(12n)` (3rd: `|∫ₙ^∞ ψ₂(t)/2t² dt| < 1/(12n)`).
* **19(i)** — the 3rd edition's 19(g) (Stirling's Formula), unchanged.

### Concordance

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `Chapter27.problem1_i` |
| 1(ii) | 1(ii) | identical | `Chapter27.problem1_ii'` = `Chapter27Audit.problem1_ii_printed` |
| 1(iii) | 1(iii) | identical | `Chapter27.problem1_iii` |
| 1(iv) | 1(iv) | identical | `Chapter27.problem1_iv` |
| 1(v) | 1(v) | identical | `Chapter27.problem1_v` (with `p1v`) |
| 2(i) | 2(i) | identical | `Chapter27.problem2_i` (`invSqCoeff`) |
| 2(ii) | 2(ii) | identical | `Chapter27.problem2_ii` (`invCoeff`) |
| 2(iii) | 2(iii) | identical | `Chapter27.problem2_iii` (`oneCoeff`) |
| 2(iv) | 2(iv) | identical | `Chapter27.problem2_iv` (`p2Coeff`) |
| 2(v) | 2(v) | identical | `Chapter27.problem2_v` |
| 3 (preamble) | 3 | changed (reference 23-9; new hint sentence) | — |
| 3(i) | 3(i) | identical | `Chapter27.problem3_i` (`p3Coeff`) |
| 3(ii) | 3(iii) | renumbered | `Fourth.Chapter27.problem3_ii` = `Chapter27.problem3_iii` |
| 3(iii) | 3(ii) | renumbered | `Fourth.Chapter27.problem3_iii` = `Chapter27.problem3_ii` |
| 3(iv) | 3(iv) | identical | `Chapter27.problem3_iv` |
| 3(v) | 3(v) | identical | `Chapter27.problem3_v` |
| 4(a) | 4(a) | changed (reference 23-9 only) | `Chapter27.problem4_a` (`rootC`, `limsup_exists`) |
| 4(b) | 4(b) | identical | `Chapter27.problem4_b` |
| 4(c) | 4(c) | identical | `Chapter27.problem4_c`, `problem4_c_unbounded` |
| 5 | 5 | identical | `Chapter27.problem5_a`, `problem5_b`, `problem5_c` |
| 6(a) | 6(a) | identical | `Chapter27.problem6_a` |
| 6(b) | 6(b) | identical | `Chapter27.problem6_b` |
| 7(a) | 7(a) | identical | `Chapter27.problem7_a` |
| 7(b) | 7(b) | identical | `Chapter27.problem7_b` |
| 8(a) | 8(a) | identical | `Chapter27.problem8_a` |
| 8(b) | 8(b) | identical | `Chapter27.problem8_b` |
| 9(i) | 9(i) | identical | `Chapter27.problem9_i` |
| 9(ii) | 9(ii) | identical | `Chapter27.problem9_ii` |
| 9(iii) | 9(iii) | identical | `Chapter27.problem9_iii` |
| 9(iv) | 9(iv) | identical | `Chapter27.problem9_iv` |
| 9(v) | 9(v) | identical | `Chapter27.problem9_v` |
| 9(vi) | 9(vi) | identical | `Chapter27.problem9_vi` |
| 9(vii) | 9(vii) | identical | `Chapter27.problem9_vii` |
| 9(viii) | 9(viii) | identical | `Chapter27.problem9_viii` (Taylor form: `problem9_taylor`) |
| 10(a) | 10(a) | identical | `Chapter27.problem10_a` |
| 10(b) | 10(b) | identical | `Chapter27.problem10_b` (`CDerivSeq`) |
| 10(c) | 10(c) | identical | `Chapter27.problem10_c` |
| 10(d) | 10(d) | identical | `Chapter27.problem10_d` (`cexpSeq`) |
| 11(a) | 11(a) | identical | `Chapter27.problem11_a` |
| 11(b) | 11(b) | identical | `Chapter27.problem11_b` |
| *11(c) | *11(c) | identical | `Chapter27.problem11_c` |
| 11(d) | 11(d) | identical | `Chapter27.problem11_d` (`cpowSet`) |
| 11(e) | 11(e) | identical | `Chapter27.problem11_e` |
| 11(f) | 11(f) | identical | `Chapter27.problem11_f` |
| 11(g) | 11(g) | identical | `Chapter27.problem11_g` |
| 11(h) | 11(h) | identical | `Chapter27.problem11_h` (`cpowSet2`) |
| 11(i) | 11(i) | identical | `Chapter27.problem11_i` |
| 12(a) | 12(a) | **changed (3rd ed. false as printed)** | `Fourth.Chapter27.problem12_a`, `arctan_inv`; = `Chapter27.problem12_a`; refutation of the printed 3rd-ed form: `Chapter27Audit.problem12_a_as_printed_false` |
| 12(b) | 12(b) | identical | `Chapter27.problem12_b` |
| 13(a) | 13(a) | identical | `Chapter27.problem13_a` (`CIsCauchy`) |
| 13(b) | 13(b) | identical | `Chapter27.problem13_b` |
| 13(c) | 13(c) | identical | `Chapter27.problem13_c_abs`, `problem13_c_rearr` |
| 14(a) | 14(a) | identical | `Chapter27.problem14_a` |
| 14(b) | 14(b) | identical | `Chapter27.problem14_b` |
| 15(a) | 15(a) | identical | `Chapter27.problem15_a` |
| 15(b) | 15(b) (first half) | changed (now conditional on the limit existing) | `Fourth.Chapter27.problem15_b` |
| 15(c) | — | **new** | `Fourth.Chapter27.problem15_c`, `problem15_c_hint`; the limit itself is `Chapter27.problem15_b` |
| 15(d) | 15(c) | renumbered (reference 24-16) | `Chapter27.problem15_c` |
| 16 (preamble) | 16 | changed ("non-zero" added) | radius `2π`: `Chapter27.isRadius_bC` |
| 16(a) | 16(a) | identical | `Chapter27.problem16_a_id1`, `problem16_a_id2`, `problem16_a` |
| 16(b) | 16(b) | identical | `Chapter27.problem16_b`, `problem16_b_values` |
| *16(c) | *16(c) | identical | `Chapter27.problem16_c` |
| *16(d) | *16(d) | identical | `Chapter27.problem16_d` |
| *16(e) | *16(e) | identical | `Chapter27.problem16_e` |
| 17(a) | 17(a) | identical | `Chapter27.problem17_a` (`PolyD`, `taylor_exact`) |
| 17(b) | 17(b) | identical | `Chapter27.problem17_b` |
| 17(c) | 17(c) | identical | `Chapter27.problem17_c` |
| 17(d) | 17(d) | **changed (3rd ed. false as printed)** | `Chapter27.problem17_d_1` (already `n − 1`), `problem17_d_2`; refutation of the printed 3rd-ed form: `Chapter27Audit.problem17_d_as_printed_false` |
| *18(a) | *18(a) | changed (reflection formula now for all `n`) | `Chapter27.problem18_a_zero`, `problem18_a_one`, `problem18_a_deriv`, `problem18_a_refl` (already for all `n`) |
| *18(b) | *18(b) | identical | `Chapter27.problem18_b` (`Rem`) |
| *18(c) | *18(c) | identical | `Chapter27.problem18_c` |
| *18(d) | *18(d) | identical | `Chapter27.problem18_d` (`SRem`) |
| *18(e) | *18(e) | identical | `Chapter27.problem18_e`, `problem18_e_int` (`psi`, `psi_parity`) |
| **19(a) | **19(a) | identical | `Chapter27.problem19_a` |
| **19(b) | **19(b) | identical | `Chapter27.problem19_b` |
| **19(c) | **19(c) | identical | `Chapter27.problem19_c` (`betaC`, `alphaC`) |
| **19(d) | **19(d) | changed (reference 19-41(d)) | `Chapter27.problem19_d` |
| **19(e) | **19(e) (first half) | **changed/extended** | `Fourth.Chapter27.problem19_e` (`psiBar`, `psiBar_eq`, `psiBar_periodic`, `psiBar_fract`); the two `φ₂` integrals are `Chapter27.problem19_e_integrals` |
| **19(f) | — | **new** | `Fourth.Chapter27.problem19_f` (`psiBarBar`, `psiBarBar_eq`, `psiBarBar_periodic`) |
| **19(g) | **19(e) (second half) | renumbered | `Fourth.Chapter27.problem19_g` = `Chapter27.problem19_e_pos` |
| **19(h) | **19(f) | changed (two-sided bound) | `Fourth.Chapter27.problem19_h` (`tail_pos`, `tail_lt`) |
| **19(i) | **19(g) | renumbered | `Fourth.Chapter27.problem19_i` = `Chapter27.problem19_g` |

Counts: **65 identical**, **5 renumbered**, **9 changed**, **2 new** (82 rows in all).

## Spivak's answers (3rd ed. pp. 651–652; 4th ed. pp. 662)

Both editions answer 1(i), 1(iii), 1(v), 2(i), 2(iii), 2(v), 3(i), 3(iii) only.

* **1(i), 1(iii), 1(v), 2(i), 2(iii), 2(v), 3(i), 3(v)** agree with the Lean.
* **2(i)** — the 3rd edition writes the ratio of successive terms as `((n+1)/n)²|z|`; it is
  `(n/(n+1))²|z|`.  The limit `|z|` (and hence the answer) is unaffected, and the 4th
  edition corrects the typo.
* **3(iii)** (3rd ed.) — *Spivak is wrong.*  For `∑ n! zⁿ/nⁿ` he computes
  `lim ⁿ√(n!|z|ⁿ/nⁿ) = lim |z|ⁿ√(n!)/n ≤ lim |z|/n = 0` and concludes that the radius is
  `∞`.  But `ⁿ√(n!)/n → 1/e`, not `0`, so the limit is `|z|/e` and the radius is `e`.  The
  Lean proves the radius is `e` (`Chapter27.problem3_ii`), and
  `Chapter27Audit.answer_3_iii_not_infinite` records that it is not `∞`.
* **3(iii)** (4th ed.) — the 4th edition drops that answer, but its replacement is
  mislabelled: under the heading "3(iii)" it computes `lim ⁿ√(n|z|ⁿ/2ⁿ) = |z|/2` and gives
  the radius `2`, which is the answer to the 4th edition's **3(ii)**.  (With the parts
  interchanged, the 4th edition's 3(iii) — `∑ n! zⁿ/nⁿ`, radius `e` — is left unanswered.)
