# Chapter 17 (Planetary Motion): 4th edition vs 3rd edition

4th edition pp. 330–338 (PDF pp. 344–352); 3rd edition pp. 327–335.

**There is no problem set in either edition**, so the concordance is entirely about the
text. The chapter is still starred, has the same Alexander Pope epigraph, the same
Figures 1–5, the same Theorems 1–4 with the same proofs, and the same displayed equations
(1)–(6), (K₂), (∗), (∗∗), (A), (a)–(c).

## Text changes

| 4th ed | 3rd ed | status | Lean |
|---|---|---|---|
| Newton's parallelogram argument, p. 331 | p. 328 | identical (one typo fixed: "the same **area** as the triangle `SP₂P₃`", 3rd ed. printed "the same **are**") | `Chapter17.newton_parallelogram` |
| p. 331: "`θ` gives the angle, **which we will assume is increasing (the case where `θ` is decreasing then follows easily)**" | p. 328 (no such clause) | **changed** (new standing assumption) | needed for `ρ = r ∘ θ⁻¹` in `Chapter17.eq5`, whose hypothesis `∀ t, ρ (θ t) = r t` already encodes it |
| p. 332: "using the formulas on page 247" | "page 244" | changed (page reference) | — |
| p. 332, equation (∗): `A(t) = ½∫_{θ(0)}^{θ(t)} ρ(φ)² dφ` | `A(t) = ½∫_{0}^{θ(t)} ρ(φ)² dφ` | **changed** (corrects the lower limit) | `Chapter17.eq5` already uses `θ(0)`, i.e. the 4th-edition form |
| p. 333: "(see page 248)" | "(see page 245)" | changed (page reference) | — |
| p. 334, **Theorem 2**: "… a conic section having the sun at one focus **(more precisely, either an ellipse, parabola, or one branch of an hyperbola)**" | no parenthetical | **changed** (new assertion) | `Fourth.Chapter17.conicSet`, `theorem2_conic`, `theorem2_classify`, `theorem2_one_branch`; the conic itself is `Chapter17.theorem2` |
| p. 334: "Notice that **our** conclusion specifies the shape" | "out conclusion" | changed (typo fixed) | — |
| p. 335: "…derived in Appendix 3 of Chapter 4 **(together with Problems 5, 6, and 7 of that Appendix)**" | no parenthetical | changed (reference added) | `Chapter04.polar_problem5`, `polar_problem6`, `polar_problem7`, `polar_problem7_classify` |
| p. 336, **Theorem 3**: "iff **the accelerations `c″(t)` of the various planets**, moving on ellipses, satisfy …" | "iff **the acceleration `c″(t)` of any planet**, moving on an ellipse, satisfies …" | changed (wording only) | `Chapter17.theorem3`, `theorem3_family`, `Chapter17Area.theorem3_full` |
| p. 337, **Theorem 4**: "If the path of a planet moving under a central gravitational force **lies on a conic section** with the sun as focus, then the force must satisfy an inverse square law." | "… **is an ellipse** with the sun as focus …" | **changed** (statement generalized from ellipse to arbitrary conic) | `Chapter17.theorem4` is already stated for the general conic `r(1 + ε cos θ) = Λ`, so it proves the 4th-edition version |
| p. 337–338, proof of Theorem 4: the constant is written `Λ` throughout (`Λr′ − εM sin θ = 0`, …, `c″ = −(M²/Λr²)e(θ)`) | same with `ℓ` | identical (notation) | `Chapter17.theorem4` |
| everything else | | identical | `Chapter17.det`, `Motion`, `eq4`, `deriv_det`, `eq5`, `theorem1`, `amplitude_phase`, `theorem2`, `eq6`, `theorem4`, `area_linear`, `theorem3`, `Chapter17Area.*` |

**Counts.** problems: none in either edition (identical 0 / renumbered 0 / changed 0 /
new 0). Text: 4 substantive changes (the increasing-`θ` assumption; the lower limit of the
integral (∗), a correction; the Theorem 2 parenthetical, new content; Theorem 4
generalized from an ellipse to any conic), plus 2 typo fixes, 2 page references and 1
added problem reference.

## The new content in detail

Spivak's Theorem 2 concludes with `r(1 + ε cos θ) = Λ`, where `Λ = M²/H`. Writing
`x = r cos θ`, `y = r sin θ`, this is `(1 − ε²)x² + y² = Λ² − 2Λεx`
(`Fourth.Chapter17.theorem2_conic`, from `Chapter04.polar_problem7`), and that set is

* an ellipse for `0 ≤ ε < 1`,
* a parabola for `ε = 1`,
* a hyperbola for `ε > 1`

(`Fourth.Chapter17.theorem2_classify`, from `Chapter04.polar_problem7_classify`).

For the "one branch" clause: if `Λ > 0` and `r > 0`, then `r = Λ − εx`, so every orbit
point satisfies `εx < Λ`. Of the two vertices of the hyperbola, `(Λ/(1+ε), 0)` satisfies
`εx < Λ` and `(Λ/(ε−1), 0)` satisfies `εx > Λ`; so the orbit meets only the branch through
the first vertex (`Fourth.Chapter17.theorem2_one_branch`).
