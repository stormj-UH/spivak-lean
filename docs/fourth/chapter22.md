# Chapter 22 (Infinite Sequences): 4th edition vs 3rd edition

4th edition pp. 452–470 (PDF pp. 466–484); 3rd edition pp. 445–463 (PDF pp. 457–475).
Both editions run to exactly 19 pages: 8 pages of text and 11 pages of problems, with the
problem set starting at the top of p. 460 (4th) / p. 453 (3rd).

## Text

The chapter text is **unchanged**, word for word: the definition of an infinite sequence, the
examples `{n}`, `{(−1)ⁿ}`, `{1/n}`, Figures 1–6, the definition of `lim aₙ = l`, the
`√(n+1) − √n` and `(3n³+7n²+1)/(4n³−8n+63)` discussions, the (unnumbered) limit rules, the
passage relating `lim aₙ` to `lim_{x→∞} f(x)`, Theorem 1 and its proof, Theorem 2 and its
proof, the definition of a subsequence, the Lemma on peak points, the Corollary
(Bolzano–Weierstrass), the definition of a Cauchy sequence and Theorem 3 with its proof.
Lean: `SpivakCalculus/Chapter22.lean`.

## Chapter problems

Both editions have **33 problems, numbered identically**; nothing is added or removed and
nothing is renumbered.  Counts: **20 identical**, **0 renumbered**, **13 changed** (counting
problems with any altered part, wording included), **0 new whole problems** but **one new
part**, 17(a).

Real (mathematical) changes:

* **11(b)** "each `aₙ > 0`" → "**some** `aₙ > 0`";
* **14** Newton's method is re-indexed to start at `x₁` instead of `x₀`, and 14(b)'s chain
  `x₀ ≥ x₁ ≥ ⋯ ≥ c` becomes the strict `x₁ > x₂ > x₃ > ⋯ > c`; in 14(c) the 3rd edition's
  `f″(η)` is corrected to `f″(ηₖ)`; in 14(d) `m` is identified as `f′(c)` and `M = sup f″`
  loses its (redundant) absolute value;
* **17** gains a new part (a) — `aₙ₊₁ − aₙ → l` implies `aₙ/n → l` — and the old Problem 17
  becomes 17(b) with the limit `0` replaced by an arbitrary `l`;
* **22(c)** `c < 1` → `0 < c < 1`;
* **25** adds the proviso "(provided that we don't already have `bₙ = b` for some `n`)" — i.e.
  the 4th edition adopts the correction that the 3rd-edition formalization already had to make;
* **26** the 3rd edition's part (a) (`b` exists ⟹ `a^b = b`) is moved into the preamble as a
  remark referring to Problem 20, and parts (b)–(h) are re-lettered (a)–(g);
* **29(a)** now covers `a < 1` as well (`aˣ > aʸ` for `x < y`), **29(c)**'s misprint
  `aˣ − aʸ = aʸ(a^{x+y} − 1)` is corrected to `aʸ(a^{x−y} − 1)`, and **29(d)** adds
  "decreasing for `a < 1`";
* **32(a)** `N(n; a, b)` now counts the `aⱼ` in the **open** interval `(a, b)` instead of
  `[a, b]` (and hence so does the definition of "uniformly distributed" in 32(b)).

Purely editorial changes: the hint to 1(iv) (`n! = n(n−1)⋯k!`) is dropped; Problem 7 renames
the 3rd edition's `m, n` to `k, l`; 18's hint gains "except using multiplication instead of
addition"; the star on 3rd-edition **23 is dropped; 33(b) now refers to Problem 6-17 instead
of 6-16.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i) | 1(i) | identical | `Chapter22.problem1_i` |
| 1(ii) | 1(ii) | identical | `Chapter22.problem1_ii` |
| 1(iii) | 1(iii) | identical | `Chapter22.problem1_iii` |
| 1(iv) | 1(iv) | identical (hint dropped) | `Chapter22.problem1_iv` |
| 1(v)–(ix) | 1(v)–(ix) | identical | `Chapter22.problem1_v` … `problem1_ix` |
| *1(x) | *1(x) | identical | `Chapter22.problem1_x` |
| 2(i)–(vii) | 2(i)–(vii) | identical | `Chapter22.problem2_i` … `problem2_vii`; `Chapter22.problem2_v'` (Audit) |
| 3(a)–(d) | 3(a)–(d) | identical | `Chapter22.problem3_a`, `problem3_b`, `problem3_c`, `problem3_d` |
| 4(a), (b) | 4(a), (b) | identical | `Chapter22.problem4_a`, `problem4_b` |
| 5(a)–(c) | 5(a)–(c) | identical | `Chapter22.problem5_a`, `problem5_b`, `problem5_c` |
| 6(a), (b) | 6(a), (b) | identical | `Chapter22.problem6_a`, `problem6_b` |
| 7(a)–(c) | 7(a)–(c) | identical (`m, n` → `k, l`) | `Chapter22.problem7_a`, `problem7_b`, `problem7_c` |
| 8 | 8 | identical | `Chapter22.problem8` |
| 9(i)–(vi) | 9(i)–(vi) | identical | `Chapter22.problem9_i` … `problem9_vi` |
| 10(a)–(e) | 10(a)–(e) | identical | `Chapter22.problem10_a` … `problem10_e` |
| 11(a) | 11(a) | identical | `Chapter22.problem11_a` |
| **11(b)** | 11(b) | **changed** (`some aₙ > 0`) | `Fourth.Chapter22.problem11_b` |
| 12(a), (b) | 12(a), (b) | identical | `Chapter22.problem12_a`, `problem12_b` |
| 13(a), (b) | 13(a), (b) | identical | `Chapter22.problem13_a`, `problem13_b` |
| 14(a) | 14(a) | identical (re-indexed) | `Chapter22.problem14_a` |
| **14(b)** | 14(b) | **changed** (strict chain) | `Fourth.Chapter22.problem14_b`, `newton_tangent_below_strict` |
| 14(c) | 14(c) | identical (`f″(η)` → `f″(ηₖ)`) | `Chapter22.problem14_c` |
| **14(d)** | 14(d) | **changed** (`m = f′(c)`, `M = sup f″`) | `Chapter22.problem14_d`, `Fourth.Chapter22.problem14_d_inf` |
| 14(e) | 14(e) | identical (re-indexed) | `Chapter22.problem14_e` |
| 15(i)–(iv) | 15(i)–(iv) | identical | `Chapter22.problem15_i` … `problem15_iv`; `Chapter22.problem15_iii'` (Audit) |
| *16 | *16 | identical | `Chapter22.problem16` |
| **17(a)** | — | **new** | `Fourth.Chapter22.problem17_a` |
| **17(b)** | 17 | **changed** (limit `l`, not `0`) | `Fourth.Chapter22.problem17_b` (3rd: `Chapter22.problem17`) |
| *18 | *18 | identical | `Chapter22.problem18`, `problem18_root_test` |
| 19(a), (b) | 19(a), (b) | identical | `Chapter22.problem19_a`, `problem19_b` |
| 20 | 20 | identical | `Chapter22.problem20` |
| 21(a), *(b) | 21(a), *(b) | identical | `Chapter22.problem21_a`, `problem21_b` |
| 22(a), (b) | 22(a), (b) | identical | `Chapter22.problem22_a`, `problem22_b` |
| 22(c) | 22(c) | changed (`0 < c < 1`) | `Chapter22.problem22_c` (proved under the weaker `c < 1`) |
| 23(a)–(c) | *23(a)–(c) | identical (star dropped) | `Chapter22.problem23_a`, `problem23_b`, `problem23_c` |
| 24(a)–(c) | 24(a)–(c) | identical | `Chapter22.problem24_a`, `problem24_b`, `problem24_c` |
| 25 | 25 | changed (proviso added) | `Chapter22.problem25`, `problem25_counterexample` |
| 26 preamble | 26(a) | moved into the preamble | `Chapter22.problem26_a` |
| 26(a) | 26(b) | re-lettered | `Chapter22.problem26_b` (`gfun`, `gfun_mono`) |
| 26(b) | 26(c) | re-lettered | `Chapter22.problem26_c` |
| 26(c) | 26(d) | re-lettered | `Chapter22.problem26_d` |
| 26(d) | 26(e) | re-lettered | `Chapter22.problem26_e` |
| 26(e) | 26(f) | re-lettered | `Chapter22.problem26_f_fixed`, `problem26_f_step` |
| 26(f), (g) | 26(g), (h) | re-lettered | `Chapter22.problem26_fgh`, `problem26` |
| 27(a)–(e) | 27(a)–(e) | identical | `Chapter22.problem27_a` … `problem27_e` (`tailSup`, `upperLim`, `lowerLim`) |
| 28(a)–(c) | 28(a)–(c) | identical | `Chapter22.problem28_a`, `problem28_b`, `problem28_c` (`UnifContRat`, `ratExt`) |
| **29(a)** | 29(a) | **changed** (`a < 1` case added) | `Fourth.Chapter22.problem29_a` (3rd: `Chapter22.problem29_a`, `problem29_a_correction`) |
| 29(b) | 29(b) | identical | `Chapter22.problem29_b` |
| 29(c) | 29(c) | identical (misprint fixed) | `Chapter22.problem29_c` |
| **29(d)** | 29(d) | **changed** (decreasing for `a < 1`) | `Fourth.Chapter22.problem29_d`, `ratExtR_rpow` |
| *30(a)(i)–(v) | *30(a)(i)–(v) | identical | `Chapter22.problem30_a_i` … `problem30_a_v` |
| *30(b)–(e) | *30(b)–(e) | identical | `Chapter22.problem30_b`, `problem30_c`, `problem30_d`, `problem30_e` |
| 31(a), (b) | 31(a), (b) | identical | `Chapter22.problem31_a`, `problem31_b` |
| **32(a)** | **32(a) | **changed** (open interval `(a, b)`) | `Fourth.Chapter22.countInOpen`, `UniformlyDistributedOpen`, `problem32_a`, `problem32_a_examples` |
| **32(b) | **32(b) | identical (new `N`) | `Chapter22.problem32_b` via `Fourth.Chapter22.udOpen_iff` |
| **32(c) | **32(c) | identical (new `N`) | `Chapter22.problem32_c` via `Fourth.Chapter22.udOpen_iff` |
| **33(a), (b) | **33(a), (b) | identical (cross-ref 6-16 → 6-17) | `Chapter22.problem33_a`, `problem33_b` |

## Corrections to Spivak (4th ed.)

* **32(a).** With `N(n; a, b)` counting the terms in the *open* interval, the parenthetical
  values `N(2; 1/3, 2/3) = 2` and `N(4; 1/3, 2/3) = 3` are wrong: both counts are `1`.  They
  are the correct counts for the closed interval `[1/3, 2/3]` used in the 3rd edition
  (`Fourth.Chapter22.problem32_a_examples` vs `Chapter22.problem32_a_examples`).
* **25.** Already corrected by the 4th edition itself (the proviso `bₙ ≠ b`), matching the
  correction recorded in `Chapter22.problem25`.
