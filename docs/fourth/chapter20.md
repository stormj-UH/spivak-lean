# Chapter 20 (Approximation by Polynomial Functions): 4th edition vs 3rd edition

4th edition pp. 411–441 (PDF pp. 425–455); 3rd edition pp. 405–434 (PDF pp. 417–446).

Chapter 20 is one of the two chapters the 4th-edition preface singles out as having a
changed **text** ("especially in Chapters 5 and 20"), and the changes are substantial:
the route to Taylor's Theorem is rewritten, and seven new problems (9–14, 19) are inserted.

## Text

The two editions agree verbatim from the start of the chapter through the discussion of
the integral form of the remainder (4th p. 423 top = 3rd p. 417 top).  Page pairs
411/405 … 422/416 are identical.  From p. 423 on the treatment changes.

### 1. The Lagrange form is derived from the integral form (4th p. 423, new)

Where the 3rd edition (p. 417) simply *records* the Cauchy and the Lagrange forms and
defers their derivation to Problem 15, the 4th edition estimates the integral form
directly: if `m` and `M` are the minimum and maximum of `f⁽ⁿ⁺¹⁾/n!` on `[a, x]` then

    m ∫ₐˣ (x-t)ⁿ dt ≤ R_{n,a}(x) ≤ M ∫ₐˣ (x-t)ⁿ dt,   so   R_{n,a}(x) = α·(x-a)ⁿ⁺¹/(n+1)

for some `α` between `m` and `M`, and (by continuity of `f⁽ⁿ⁺¹⁾`) `α = f⁽ⁿ⁺¹⁾(t)/n!` for
some `t ∈ (a, x)`, which is the Lagrange form.
**Lean:** `Fourth.Chapter20.integral_sub_pow`, `lagrange_of_integral`,
`lagrange_of_integral_cont`.

### 2. A new **Lemma** (4th p. 423) replaces Spivak's function `S(t)`

> **Lemma.** Suppose that `R` is `(n+1)`-times differentiable on `[a,b]` and
> `R⁽ᵏ⁾(a) = 0` for `k = 0, 1, 2, …, n`.  Then for any `x ∈ (a,b]`,
> `R(x)/(x-a)ⁿ⁺¹ = R⁽ⁿ⁺¹⁾(t)/(n+1)!` for some `t ∈ (a,x)`.

proved by induction on `n` with the Cauchy Mean Value Theorem (the case `n = 0` being the
ordinary Mean Value Theorem).  This lemma does not exist in the 3rd edition.
**Lean:** `Fourth.Chapter20.lemma_ratio`.

### 3. **Theorem 4 (Taylor's Theorem)** is restated and re-proved (4th p. 424)

The 3rd edition's Theorem 4 has three conclusions — the Cauchy form (1), the Lagrange
form (2), and the integral form (3) — and a two-page proof built on
`S(t) = R_{n,t}(x)`.  The 4th edition's Theorem 4 states **only the Lagrange form**, and
its proof is four lines: `R_{n,a}` satisfies the hypotheses of the Lemma, and
`R_{n,a}⁽ⁿ⁺¹⁾ = f⁽ⁿ⁺¹⁾` because `R_{n,a} - f` is a polynomial of degree `n`.
The whole 3rd-edition proof (pp. 418–420) is deleted from the text — it reappears as the
new **Problem 19**.
**Lean:** `Fourth.Chapter20.remSeq`, `remSeq_deriv`, `theorem4` (proved through
`lemma_ratio`), `theorem4_uIcc`.  The 3rd-edition three-part Theorem 4 is
`Chapter20.theorem4`.

### 4. The estimates are rewritten in terms of the Lagrange form

* **sin, cos, exp (4th p. 424)** are now expanded with Lagrange remainders
  `sin⁽²ⁿ⁺²⁾(t)x²ⁿ⁺²/(2n+2)!` etc. instead of integral remainders; the resulting bounds
  `|x|²ⁿ⁺²/(2n+2)!`, `|x|²ⁿ⁺¹/(2n+1)!` are unchanged
  (`Chapter20.sin_error`, `cos_error`).
* **p. 425** adds a closing sentence: "Nowadays, computers, and even cheap calculators,
  determine the values of such functions 'on-the-fly', though by specialized methods that
  are even faster."
* **eˣ (4th p. 426)** the estimate is now stated for the remainder itself,
  `R_{n,0} ≤ eˣxⁿ⁺¹/(n+1)!`; the cross-reference "Problem 10" becomes "Problem 15"; the
  step `= 65/24 + R` and the parenthesis "(The inequality `0 < R` follows immediately from
  the integral form for `R`.)" are dropped; and the 3rd edition's typo `2 < ε < 3` is
  **corrected** to `2 < e < 3`.  **Lean:** `Fourth.Chapter20.exp_remainder_le`.
* **arctan (4th p. 426)** "so that the integral form of the remainder is useless" becomes
  "so that our expressions for the remainder are pretty useless".
* **log(1+x) (4th p. 427)** is no longer obtained by dividing `1` by `1+t`; the 4th
  edition reads the expansion off the Lagrange form ("From the calculations on page 413"),
  printing the remainder as `(-1)ⁿtⁿ⁺¹/(n+1)` with `|(-1)ⁿtⁿ⁺¹/(n+1)| ≤ xⁿ⁺¹/(n+1)`.
  Strictly the Lagrange remainder is `(-1)ⁿ/(n+1)·(x/(1+t))ⁿ⁺¹`; since `x/(1+t)` again lies
  in `(0,x)` for `t ∈ (0,x)`, the printed statement is **true as it stands**, and that is
  what is proved.  The cross-reference "Problem 11" becomes "Problem 16".
  **Lean:** `Fourth.Chapter20.log1p_lagrange`, `log1p_lagrange_le`.
* **p. 428** inserts the division identity `1/(1+t) = 1 - t + ⋯ + (-1)ⁿtⁿ/(1+t)` and the
  resulting integral formula for `log(1+x)` *here*, as the tool for the *lower* estimate
  `∫₀ˣ tⁿ/(1+t) dt ≥ xⁿ/(2n+2)` (in the 3rd edition this identity appeared earlier,
  on p. 423, as the main derivation).  `Chapter20.log_integral`, `log_rem_lower` already
  cover it.
* **p. 429** "but it has equally important theoretical consequences" becomes "but it has
  even more important theoretical consequences".
* **p. 430** Taylor's Theorem is quoted as `f(x) = f⁽ⁿ⁺¹⁾(t)/(n+1)!·(x-a)ⁿ` — a misprint
  for `(x-a)ⁿ⁺¹` (with `a = 0`), as the very next line's bound `M|x|ⁿ⁺¹/(n+1)!` shows.
  The corrected statement is `Chapter20Text.linear_ode_zero`-style material already
  covered by `Chapter20.theorem4` / `Fourth.Chapter20.theorem4`.

### 5. Table of factorials (4th p. 432)

`8!` is **corrected** from the 3rd edition's `40,430` to `40,320`.  (`2¹⁹` is still
printed as `524,888` instead of `524,288` in both editions.)

## Problems

The 4th edition has **28** problems where the 3rd has **21**.  Six wholly new problems
(**9, 10, 11, 12, 13, 14**) are inserted after Problem 8, together with the sentence "The
ideas in this problem can be extended significantly, in ways that are explored in the next
three problems"; the 3rd edition's Problem 7 (the binomial series) is moved to the end of
the Lagrange/Cauchy group as **Problem 21**; and the 3rd edition's own proof of Taylor's
Theorem becomes the new **Problem 19**.

Cross-references are updated throughout: 11-38 → 11-41 (Problem 5(a)), 11-31 → 11-34
(22(d)), 23-18 → 23-21 (21), "Problem 20" → "Problem 27" (28(b)), "Problem 19" →
"Problem 26" (25), "Problem 13" → "Problem 18" (20), "Problem 16" → "Problem 23" (27).

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(x) | 1(i)–(x) | identical | `Chapter20.problem1_i` … `problem1_x` |
| 2(i)–(iv) | 2(i)–(iv) | identical | `Chapter20.problem2_i` … `problem2_iv`, `problem2_why` |
| 3(i)–(v) | 3(i)–(v) | identical | `Chapter20.problem3_i` … `problem3_v` |
| *4(i)–(v) | *4(i)–(v) | identical | `Chapter20.problem4_i` … `problem4_v` |
| 5(a) | 5(a) | **changed** — reference 11-38 → 11-41; "Use the *third degree* Taylor polynomial … Then use the *fifth degree* Taylor polynomial to get a better approximation" is new | `Chapter20.problem5_a`; new: `Fourth.Chapter20.problem5_a_fifth` |
| 5(b) | 5(b) | identical | `Chapter20.problem5_b` |
| 6(a), (b) | 6(a), (b) | identical | `Chapter20.problem6_a`, `problem6_b` |
| 7(i)–(v) | 8(i)–(v) | renumbered, identical | `Chapter20.problem8_i` … `problem8_v` |
| 8(a) | 9(a) | renumbered, identical | `Chapter20.problem9_a` |
| 8(b) | 9(b) | renumbered, identical | `Chapter20.problem9_b` |
| 8(c) | 9(c) | renumbered; `g(xⁿ)` → `g(xᵐ)` (variable renaming only) | `Chapter20.problem9_c` |
| 9(a) | — | **new** | `Fourth.Chapter20.problem9_a` |
| 9(b) | — | **new** (truncated product `[P·Q]ₙ`) | `Fourth.Chapter20.cmul`, `problem9_b`, `problem9_b_trunc` |
| 9(c) | — | **new** | `Fourth.Chapter20.polyS`, `poly_sub_factor`, `problem9_c`, `problem9_c_approx`, `problem9_c_high` |
| 9(d) | — | **new** | `Fourth.Chapter20.problem9_d` |
| 9(e) | — | **new** | `Fourth.Chapter20.problem9_e`, `problem9_e_trunc`, `lipschitz_near` |
| 9(f) | — | **new** | `Fourth.Chapter20.problem9_f` |
| 10(a) | — | **new** | `Fourth.Chapter20.problem10_a` |
| 10(b) | — | **new** | `Fourth.Chapter20.problem10_b` |
| 10(c) | — | **new** | `Fourth.Chapter20.problem10_c` |
| 10(d) | — | **new** | `Fourth.Chapter20.problem10_d` |
| 10(e) | — | **new** | `Fourth.Chapter20.problem10_e` |
| 10(f) | — | **new** | `Fourth.Chapter20.problem10_f` |
| 11(a) | — | **new** | `Fourth.Chapter20.problem11_a` |
| 11(b) | — | **new** | `Fourth.Chapter20.problem11_b` |
| 11(c) | — | **new** | `Fourth.Chapter20.problem11_c` |
| 11(d) | — | **new** | `Fourth.Chapter20.problem11_d` |
| 11(e) | — | **new** | `Fourth.Chapter20.problem11_e` |
| 11(f) | — | **new** | `Fourth.Chapter20.problem11_f` |
| 12 | — | **new** (`sin x/x`: the expansion and `∫₀¹`) | `Fourth.Chapter20.sinc`, `problem12_bound`, `sinc_continuous`, `problem12_integral` |
| 13(a) | — | **new** | `Fourth.Chapter20.expm1x`, `problem13_a_bound`, `problem13_a`, `problem13_a_deriv` |
| 13(b) | — | **new** | `Fourth.Chapter20.expm1x_continuous`, `problem13_b` |
| 14 | — | **new** | `Fourth.Chapter20.problem14` |
| 15 | 10 | renumbered and **restated** for the remainder `R_{n,0}` instead of the integral `∫₀ˣ eᵗ(x-t)ⁿ/n! dt` | `Chapter20.problem10`; restated: `Fourth.Chapter20.problem15` |
| 16 | 11 | renumbered and **restated** for the remainder `R_{n,0}` instead of `∫₀ˣ tⁿ/(1+t) dt` | `Chapter20.problem11`; restated: `Fourth.Chapter20.problem16` |
| *17(a)–(d) | *12(a)–(d) | renumbered, identical | `Chapter20.problem12_a`, `problem12_b`, `problem12_b_counterexample`, `problem12_c`, `problem12_d` |
| 18 | 13 | renumbered, identical | `Chapter20.problem13` |
| 19(a) | — | **new** (Lagrange's device: the 3rd edition's own proof of Theorem 4) | `Fourth.Chapter20.problem19_S_deriv`, `problem19_a` |
| 19(b) | — | **new** (the Cauchy form from the ordinary MVT) | `Fourth.Chapter20.problem19_b` |
| 20 | 14 | renumbered, identical (the "Problem 13" reference becomes "Problem 18") | `Chapter20.problem14` |
| 21 | 7 | **moved** from before Problem 8 to after Problem 20; statement identical except "`t` in `[0,x]` or `[x,0]`" → "`t` in `(0,x)` or `(x,0)`" and the reference 23-18 → 23-21 | `Chapter20.problem7_taylor`, `problem7_cauchy`, `problem7_lagrange`, `problem7_signs` |
| 22(a) | 15(a) | renumbered; "Use an appropriate Taylor polynomial to prove" added (no change of statement) | `Chapter20.problem15_a` |
| 22(b) | 15(b) | renumbered; a hint ("Consider the smallest value of the expression appearing in (a)") added | `Chapter20.problem15_b` |
| 22(c) | 15(c) | renumbered, identical | `Chapter20.problem15_c` |
| 22(d) | 15(d) | renumbered; reference 11-31 → 11-34 | `Chapter20.problem15_d` |
| 23(a) | 16(a) | renumbered, identical | `Chapter20.problem16_a` |
| 23(b) | 16(b) | renumbered, identical | `Chapter20.problem16_b` |
| 23(c) | 16(c) | renumbered, identical | `Chapter20.problem16_c` |
| 23(d) | 16(d) | renumbered; the 3rd edition's misprint `- 2hf′(x)` is **corrected** to `- 2hf′(a)` | `Chapter20.problem16_d` (already states the corrected version) |
| 24 | 17 | renumbered, identical | `Chapter20.problem17` |
| *25 | *18 | renumbered; "Problem 19" → "Problem 26" | `Chapter20.problem18` |
| **26(a), (b) | **19(a), (b) | renumbered, identical | `Chapter20.problem19_a`, `problem19_b` |
| **26(c) | **19(c) | renumbered; the 3rd edition's misprint `|b_jᵏ| ≤ 2Nᵏ⁺¹` is **corrected** to `|b_jᵏ| ≤ 2ᵏNᵏ⁺¹` | `Chapter20.problem19_c`; the 3rd-edition printed bound is refuted by `Chapter20Audit.problem19_c_printed_false` |
| **26(d)–(f) | **19(d)–(f) | renumbered, identical | `Chapter20.problem19_d`, `problem19_e`, `problem19_f`, `problem19_remark`, `problem19_remark_two` |
| **27(a), (b) | **20(a), (b) | renumbered; "(Problem 16)" → "(Problem 23)", "Problem 16(c)" → "Problem 23(c)" | `Chapter20.problem20_a`, `problem20_b` |
| *28(a)–(c) | *21(a)–(c) | renumbered; "Use Problem 20" → "Use Problem 27" | `Chapter20.problem21_a`, `problem21_a_star`, `problem21_b'`, `problem21_c` |

**Counts.** 28 4th-edition problems: **5 identical and unmoved** (1, 2, 3, 4, 6),
**13 renumbered but identical** (7, 8, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28),
**3 changed** (5(a) gains the fifth-degree question; 15 and 16 are restated for the
remainder instead of the integral) — plus the two misprint corrections inside 23(d) and
26(c), which the existing Lean already states correctly — and **7 new**
(9, 10, 11, 12, 13, 14, 19).  The 3rd edition's Problem 7 survives as 4th-edition
Problem 21; no 3rd-edition problem is dropped.

## Notes on the Lean files

* `SpivakCalculus/Fourth/Chapter20.lean` — the changed text (Lemma, Theorem 4, the
  Lagrange form from the integral form, the `eˣ` and `log(1+x)` estimates) and Problems
  5(a) (new half), 12, 13, 14, 15, 16, 19.
* `SpivakCalculus/Fourth/Chapter20B.lean` — Problems 9, 10, 11, built on a small
  quantitative version `ApproxAt n a f P` ("`|f - P| ≤ C|x-a|ⁿ⁺¹` near `a`") of
  "equal up to order `n` at `a`"; `ApproxAt n a f P` implies
  `Chapter20.EqualUpTo f P n a`, so for a polynomial `P` of degree `≤ n` it says exactly
  that `P = P_{n,a,f}` (Theorem 3 and its Corollary).
