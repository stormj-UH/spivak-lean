# Chapter 26 (Complex Functions): 4th edition vs 3rd edition

4th edition pp. 541–554 (PDF pp. 555–568); 3rd edition pp. 532–545 (PDF pp. 544–557).
Same length, page for page.

## Text

The chapter text is **unchanged**: the extension of "function" to complex numbers, the
polynomial, absolute-value, `Re`, `Im`, conjugate and argument functions, the decomposition
`f = u + iv`, the pictures (Figures 1–3), the ε–δ definition of `lim`, the limit rules,
**Theorem 1** and its proof, continuity, the examples, the discontinuity of the argument
function and of any square-root function, the complex derivative and its rules, the failure
of differentiability of `f(z) = z̄`, the Bolzano–Weierstrass machinery on rectangles, and
**Theorem 2** (the Fundamental Theorem of Algebra) with its proof are identical word for
word.  Lean: `SpivakCalculus/Chapter26.lean`.

Two purely presentational changes: Figure 8 now carries the captions "(a) a convex subset
of the plane" / "(b) a nonconvex subset of the plane", and Figure 9 is redrawn with three
panels showing a point `P` outside a convex hull together with separating lines.

## Chapter problems

Both editions have **10 problems** with the same numbering and the same parts.  Nothing is
new or renumbered; two problems are reworded.

* **4(c)** — the hint is replaced.  3rd ed.: "First write `f(x) = xᵏ g(x)`, where
  `g(x) ≠ 0` for all `x`.  Then `k` must be even (why?), and `g(x) > 0` for all `x`.  Now
  use Problem 3(b)."  4th ed.: "First write `f(x) = ∏ᵢ₌₁ᵏ (x − aᵢ)² g(x)`, where
  `g(x) > 0` for all `x`.  Then use Problem 3(b)."  The problem itself is unchanged.  The
  new hint is `Fourth.Chapter26.problem4_c_hint`, and `problem4_c_from_hint` derives the
  problem from it; the 3rd edition's hint remains `Chapter26.problem4_c_even` and
  `Chapter26.problem4_c_pos`.
* **7** — the preamble now reads "Let `f(z) = (z − z₁)^{m₁} · … · (z − z_k)^{m_k}` **for
  `m₁, …, m_k > 0`**".  The existing `Chapter26.problem7_b` and `problem7_c` already assume
  `1 ≤ mα`, so nothing new is needed.
* **7(c)** — the pointer to the Suggested Reading is now "reference [18]" (3rd: [19]);
  no mathematical content.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(a) | 1(a) | identical | `Chapter26.problem1_a_alpha`, `problem1_a_beta` |
| 1(b) | 1(b) | identical | `Chapter26.problem1_b_g`, `problem1_b_h` |
| 2(a) | 2(a) | identical | `Chapter26.problem2_a` (with `rect_convex`) |
| *2(b) | *2(b) | identical | `Chapter26.problem2_b` |
| 3(a) | 3(a) | identical | `Chapter26.problem3_a` (`monic_form`, `monic_root`, `monic_factor`) |
| 3(b) | 3(b) | identical | `Chapter26.problem3_b` (`real_root_or_quad`, `real_factor`) |
| 4(a) | 4(a) | identical | `Chapter26.problem4_a` |
| 4(b) | 4(b) | identical | `Chapter26.problem4_b` |
| 4(c) | 4(c) | changed (new hint; same statement) | `Chapter26.problem4_c`; hint: `Fourth.Chapter26.problem4_c_hint`, `problem4_c_from_hint` (3rd-ed hint: `Chapter26.problem4_c_even`, `problem4_c_pos`) |
| 5(a) | 5(a) | identical | `Chapter26.problem5_a` |
| 5(b) | 5(b) | identical | `Chapter26.problem5_b` |
| 5(c) | 5(c) | identical | `Chapter26.problem5_c` |
| *6(a) | *6(a) | identical | `Chapter26.problem6_a` (`sqrtExplicit`) |
| *6(b) | *6(b) | identical | `Chapter26.problem6_b` |
| *6(c) | *6(c) | identical | `Chapter26.problem6_c` |
| *6(d) | *6(d) | identical | `Chapter26.problem6_d`, `problem6_d_images`, and `Chapter26Audit.problem6_d_small` (the statement "for all small δ" as printed) |
| *6 (conclusion) | *6 | identical | `Chapter26.problem6` |
| 7 (preamble) | 7 | changed (`m₁, …, m_k > 0` now explicit) | hypothesis `hm : ∀ α ∈ s, 1 ≤ m α` in `Chapter26.problem7_b`, `problem7_c` |
| 7(a) | 7(a) | identical | `Chapter26.problem7_a` (`prodPoly`, `cHasDeriv_factor`) |
| 7(b) | 7(b) | identical | `Chapter26.problem7_b` |
| 7(c) | 7(c) | identical (reference [19] → [18]) | `Chapter26.problem7_c` (with `separation`) |
| 8 | 8 | identical | `Chapter26.problem8` |
| *9(a) | *9(a) | identical | `Chapter26.problem9_a` |
| *9(b) | *9(b) | identical | `Chapter26.problem9_b` |
| *9(c) | *9(c) | identical | `Chapter26.problem9_c` |
| 10(a) | 10(a) | identical | `Chapter26.problem10_a` (`E10`, `F10`) |
| 10(b) | 10(b) | identical | `Chapter26.problem10_b` (`arctanD`) |

Counts: **identical 24 parts, renumbered 0, changed 2 (4(c) hint, 7 preamble), new 0.**

New Lean: `SpivakCalculus/Fourth/Chapter26.lean`.
