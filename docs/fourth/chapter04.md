# Chapter 4 (Graphs) and its three Appendices: 4th edition vs 3rd edition

4th ed. pp. 56–89 (PDF pp. 70–103): chapter pp. 56–74, Appendix 1 (Vectors)
pp. 75–79, Appendix 2 (The Conic Sections) pp. 80–83, Appendix 3 (Polar
Coordinates) pp. 84–89. 3rd ed. pp. 56–89 (PDF pp. 68–101).

Lean names without a prefix are in `Spivak.Chapter04` (files
`SpivakCalculus/Chapter04.lean`, `Chapter04ProblemsB.lean`, `Chapter04Audit.lean`);
`Chapter05.` names are in `Spivak.Chapter05` (`Chapter05ProblemsB.lean`).
Names prefixed `Fourth.` are in `Spivak.Fourth.Chapter04`
(`SpivakCalculus/Fourth/Chapter04.lean`).

## Text of the chapter

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| The real line; intervals `(a,b)`, `[a,b]`, `(−∞,a)`, `(a,∞)`, … (Figures 1–3) | same | identical (only the marginal figures are laid out differently) | `Set.Ioo`, `Set.Icc`, … as used in `problem1_*` |
| Coordinate system, graph of a function, linear functions, slope, `dist` (Figures 4–9) | same | identical | `dist2`, `line_through`, `parallel_iff`, `graph` |
| Power functions, polynomials, rational functions (Figures 10–17) | same | identical | `problem10_*`, `problem12_*`, `quadratic_min` |
| Piecewise-linear "spike" function (Figure 18) | same | identical | — (figure only) |
| **`sin x` and `sin 1/x` (Figures 19–20)**: "As usual, we are using **radian measure**, so an angle of `2π` means an angle 'all the way around' a circle, an angle of `π` an angle half way around (or `180°` in layman's terms), an angle of `π/2` a right angle, etc."; the three lists of special values become `x = 1/π, 1/2π, 1/3π, …`, `x = 1/(½π), 1/(½π+2π), 1/(½π+4π), …`, `x = 1/(3π/2), 1/(3π/2+2π), …` | 3rd ed. postponed radians: "for the time being it will be easiest to use **degree** measurements for angles", with `x = 1/180, 1/360, 1/540, …`, `1/90, 1/(90+360), …`, `1/270, 1/(270+360), …`, and a note that the horizontal scale of Figure 19 has been altered | **changed** (degrees → radians) | `Fourth.text_sin_inv_zero`, `Fourth.text_sin_inv_one`, `Fourth.text_sin_inv_neg_one` |
| `x sin 1/x`, `x² sin 1/x` (Figures 21–22) | same | identical | — (figures only) |
| Non-drawable graphs; the Dirichlet function (Figures 23–24) | same | identical | `hIrr`-style examples; `Chapter06.problem16_*` |
| Circle, ellipse, hyperbola, the derivation of `x²/a² + y²/b² = 1` and `x²/a² − y²/b² = 1` (Figures 25–28) | same | identical | `circle_eq`, `IsEllipse`, `IsHyperbola` |
| "the two sets are actually identical, except for a rotation through an angle of **`π/4` (Problem 23)**" | "…through an angle of **45°**" (no cross-reference) | changed (radians + new cross-reference); no new mathematics | `problem23_a`, `problem23_b`, `vec_problem1_d` |
| Ellipses as unions of graphs; closing remarks on "reasonable" functions | same | identical | — |

## Problems (chapter)

23 problems in both editions, with the same numbering throughout.

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| 1(i)–(viii) | 1(i)–(viii) | identical | `problem1_i` … `problem1_viii` |
| 2(a)–(d) | 2(a)–(d) | identical | `problem2_a`, `problem2_b`, `problem2_b_points`, `problem2_c`, `problem2_d` |
| 3(i)–(x) | 3(i)–(x) | identical | `problem3_i` … `problem3_x` |
| 4(i)–(viii) | 4(i)–(viii) | identical | `problem4_i` … `problem4_viii` |
| 5(i)–(iv) | 5(i)–(iv) | identical | `problem5_i` … `problem5_iv` |
| 6(a)–(c) | 6(a)–(c) | identical | `problem6_a`, `problem6_a'`, `problem6_b`, `problem6_c` |
| 7(a), (b) | 7(a), (b) | identical | `problem7_a`, `problem7_b` |
| 8(a), (b) | 8(a), (b) | identical | `problem8_a`, `problem8_b` |
| 9(a), (b) | 9(a), (b) | identical | `problem9_a`, `problem9_b`, `problem9_b_eq` |
| 10(i)–(iv) | 10(i)–(iv) | identical | `problem10_i` … `problem10_iv` |
| 11(i)–(iv) | 11(i)–(iv) | identical | `problem11_i` … `problem11_iv` |
| 12 | 12 | identical | `problem12_odd`, `problem12_even` |
| 13(a), (b) | 13(a), (b) | identical | `problem13_a`, `problem13_b` |
| 14(i)–(x) | 14(i)–(x) | identical | `problem14_i` … `problem14_x` |
| 15 | 15 | identical | `problem15`, `quadratic_min` |
| **16** | 16 | **changed**: "…is either a parabola, an ellipse, or an hyperbola (or a **'degenerate case': two lines [either intersecting or parallel], one line, a point, or ∅**)", and the new closing question "**When do we have a circle?**". The 3rd edition only said "(or possibly ∅)", which is why the 3rd-edition formalization already carries a *Correction to Spivak* supplying the degenerate cases | `problem16`, `problem16_degenerate` (classification, now exactly the 4th-edition statement); **new**: `Fourth.circleAt`, `Fourth.problem16_circle_of`, `Fourth.problem16_circle` (it is a circle iff `A = C` and `B² + D² − 4AE > 0`) |
| 17(i)–(vi) | 17(i)–(vi) | identical | `problem17_i` … `problem17_vi` |
| 18(i)–(v) | 18(i)–(v) | identical | `dn`, `dn_spec`, `problem18_i` … `problem18_v` |
| 19(i)–(vi) | 19(i)–(vi) | identical | `Chapter05.ch4_problem19_i`, `…_ii`, `…_iii_iv`, `…_v`, `…_vi` |
| 20 | 20 | identical | `problem20` |
| 21(a) | 21(a) | identical | `problem21_a` |
| **21(b)** | 21(b) | **changed**: the point `P = (α, β)` is now required to be **not on** the line `L` ("so that `γ ≠ β`"), and the new question "**What is this set if `γ = β`?**" is added | `problem21_b` (the `β ≠ γ` case, as in the 3rd-edition formalization); **new**: `Fourth.problem21_b_eq` (for `γ = β` the set is the vertical line `x = α`) |
| 22(a), (b) | 22(a), (b) | identical | `problem22_a`, `problem22_a_min`, `problem22_b`, `problem22_b_min`, `dist_to_line_point` |
| 23(a), (b) | 23(a), (b) | identical | `problem23_a`, `problem23_b` |

## Appendix 1: Vectors

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Text: `v + w`, `−v`, `w − v`, `a · v`, the parallelogram picture, the footnote about Chapter 25 | same | identical | `dot`, `norm2`, `rot`, `det` |
| Problem 1(a) | 1(a) | changed (notational aside only): "`R_θ(1,0) = (cos θ, sin θ)` **[we should really write `R_θ((1,0))`, etc.]**" | `vec_problem1_a` |
| Problem 1(b)–(d) | 1(b)–(d) | identical | `vec_problem1`, `vec_problem1_b`, `vec_problem1_rotation`, `vec_problem1_d` |
| Problem 2(a)–(e) | 2(a)–(e) | identical | `vec_problem2_a` … `vec_problem2_e`, `vec_problem2_c'`, `vec_problem2_d_eq`, `norm2_sq`, `norm2_eq_zero` |
| Problem 3(a), (b) | 3(a), (b) | identical | `vec_problem3_a`, `vec_problem3_b`, `vec_problem3_b_7` |
| Problem 4(a) | 4(a) | identical | `vec_problem4`, `vec_problem4_a` |
| Problem 5(a), (b) | 5(a), (b) | identical | `vec_problem5_a`, `vec_problem5_a'`, `vec_problem5_b`, `vec_problem5_b'` |
| Problem 6 | 6 | identical | `vec_problem6` |
| Problem 7 | 7 | identical | `vec_problem3_b_7` |

## Appendix 2: The Conic Sections

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Three-dimensional coordinates; the cone `z = ±C√(x²+y²)` (1); the plane `P` (Figures 1–4) | same | identical | `dist3`, `conic_problem1` |
| **New paragraph (p. 81)**: "If this line `L` happens to be vertical, consisting of all points `(a, z)` for some `a`, then equation (1) says that the intersection of the cone and the plane consists of all points `(a, y, z)` with `z² − C²y² = C²a²`, which is an hyperbola." | not present | **new** | `Fourth.app2_vertical_plane`, `Fourth.app2_vertical_plane_hyperbola` |
| `(x, Mx + B)`, equation (2), equation (∗) | same | identical | `Fourth.app2_star_iff` |
| The equation obtained by squaring: 4th ed. `C²y² − α²(M² − C²)x² + Ex + F = 0`; 3rd ed. `α²C²y² + α²(M² − A²)x² + Ex + F = 0` followed by "Dividing by `α²` simplifies this to `C²y² + (C² − M²)x² + Gx + H = 0`" | see left | **changed** — the 3rd edition's displayed equation is wrong (an extra `α²` on the `y²` term and `A` for `C`); the 4th edition prints the correct one and drops the division step and the parenthetical "(and interchanging the roles of `x` and `y`)" | `Fourth.app2_squared_equation` (with a *Correction to Spivak* docstring) |
| Classification `M = ±C` / `C² > M²` / `C² < M²`; the geometric reading; the etymological paragraph and its footnote | same | identical | `problem16`, `conic_problem3` |
| Problem 1 | 1 | identical | `conic_problem1` |
| Problem 2(a), (b) | 2(a), (b) | identical | `conic_problem2`, `conic_problem2_k`, `cyl_dist` |
| **Problem 3** | 3 | **changed/extended**: "Similarly, use Figure **9(a)** to prove geometrically that the intersection of a plane and a cone is an ellipse **when the plane intersects just one half of the cone. Similarly, use (b) to prove that the intersection is an hyperbola when the plane intersects both halves of the cone.**" (3rd ed.: "use Figure 9 to prove geometrically that the intersection of a plane and a cone is an ellipse", with a single figure) | ellipse half: `conic_problem3`; **new** hyperbola half: `Fourth.foot`, `Fourth.tangent_length`, `Fourth.conic_problem3_hyperbola` |

## Appendix 3: Polar Coordinates

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Definition of `(r, θ)`: "`θ` is the measure, **in radians**, of the angle …", with the ambiguity `θ = 0` or `θ = 2π` | "This angle can be measured either in degrees or in radians (Chapter 15) … `θ = 0` or `θ = 360`" | changed (radians only) | `polarGraph`, `polar_exists`, `polar_sq` |
| "it **is possible (though not approved of by all)** to associate a point to `(r, θ)` when `r < 0` … 'the point with polar coordinates `(r, θ)`' **(with or without the possibility of `r < 0`)**" (Figure 2, now with a caption) | "we can even associate a point to `(r, θ)` when `r < 0`" | changed (remark added) | `polarGraph` (which admits negative `r`) |
| `x = r cos θ`, `y = r sin θ`; `r = ±√(x²+y²)`, `tan θ = y/x`; graph of `f` in polar coordinates; `r = a`; `r = θ` (Figure 4, now captioned "Spiral of Archimedes") | same | identical | `polar_exists`, `polar_sq`, `polar_problem3_ii` |
| `r = cos θ`: "Figure 5(a) shows the part that corresponds to `0 ≤ θ ≤ π/2`, Figure 5(b) the part corresponding to `π/2 ≤ θ ≤ π` … no new points for `θ > π` or `θ < 0`" | the same with `0 ≤ θ ≤ 90`, `90 ≤ θ ≤ 180`, `θ > 180` "[with `θ` in degrees]" | changed (radians) | `polar_problem4_i`-style computation; `polar_problem3_i` |
| Ellipse with a focus at `O`: equations (1)–(5), `ε`, `Λ` | same | identical | `polar_problem5`, `polar_problem7`, `conic_eq_shift` |
| "Since the distance between the foci is `2c`, **when this ellipse is moved left by `c` units, so that the focus `(c, 0)` is now at the origin, we get the ellipse (4)** when we take `c = εa` …" | "Since the distance between the foci is `2c`, this corresponds to the ellipse (4) when we take `c = εa` …" | changed (explanation added) | `Fourth.app3_shift_focus` |
| Problem 1 | 1 | identical | `polar_problem1` |
| Problem 2(i), (ii) | 2(i), (ii) | identical | `polar_problem2` |
| **Problem 2(iii)** | 2(iii) | changed (radians): `f(θ) = f(θ + π)` (3rd ed.: `f(θ) = f(θ + 180)` "[when `θ` is measured in degrees]") | `polar_problem2` (already stated with `π`) |
| Problem 3(i)–(vi) | 3(i)–(vi) | identical | `polar_problem3_i` … `polar_problem3_vi` |
| Problem 4 | 4 | identical | `polar_problem4_i`, `polar_problem4_ii`, `polar_problem3_iii` |
| Problem 5 | 5 | identical | `polar_problem5` |
| Problem 6 | 6 | identical | `polar_problem6`, `polar_problem6'` |
| Problem 7 | 7 | identical | `polar_problem7`, `polar_problem7_classify`, `conic_eq_shift` |
| Problem 8(a)–(c) | 8(a)–(c) | identical | `polar_problem8_a`, `polar_problem8_b`, `polar_problem8_c`, `polar_problem8_c_set` |
| Problem 9(i)–(iii) | 9(i)–(iii) | identical | `polar_problem9` |
| Problem 10(a)–(d) | 10(a)–(d) | identical | `polar_problem10_a`, `polar_problem10`, `polar_problem10_b`, `polar_problem10_d` |

## Summary

* identical: 21 of the 23 chapter problems, 7 of the 7 Appendix-1 problems,
  2 of the 3 Appendix-2 problems, 9 of the 10 Appendix-3 problems, and all the
  rest of the text
* renumbered: 0
* changed: chapter Problems 16 and 21(b); Appendix 2 Problem 3; Appendix 3
  Problem 2(iii); Appendix 1 Problem 1(a) (notational aside); plus the text
  changes to radian measure (chapter p. 63, Appendix 3) and the corrected
  displayed equation in Appendix 2
* new: the vertical-line paragraph in Appendix 2
