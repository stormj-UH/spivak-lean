/-
# Spivak, *Calculus*, 4th edition, Chapter 4: Graphs — changed material

Chapter 4 keeps all 23 of its problems and all three appendices (Vectors, The
Conic Sections, Polar Coordinates) with the same numbering as the 3rd edition
(see `SpivakCalculus/Chapter04*.lean`, namespace `Spivak.Chapter04`, and
`docs/fourth/chapter04.md` for the concordance).  The 4th edition does change
the following, all of which is formalized here.

**Text of the chapter.**

* p. 63: the discussion of `sin 1/x` is now in **radian** measure (the 3rd
  edition used degrees, with an altered horizontal scale in Figure 19).  The
  three lists of special values become `1/(nπ)`, `1/(π/2 + 2nπ)`,
  `1/(3π/2 + 2nπ)` — `text_sin_inv_zero`, `text_sin_inv_one`,
  `text_sin_inv_neg_one`.
* p. 67: "a rotation through an angle of `π/4`" (3rd ed.: `45°`), with a new
  reference to Problem 23; no new mathematical content.

**Problems.**

* **16** now lists the degenerate cases explicitly ("two lines [either
  intersecting or parallel], one line, a point, or ∅"), which the 3rd-edition
  formalization already had to supply (`Chapter04.problem16`,
  `Chapter04.problem16_degenerate`), and adds the new question *"When do we have
  a circle?"* — `problem16_circle`, `problem16_circle_of`.
* **21(b)** now assumes that the point `P = (α, β)` is *not* on the line
  `y = γ` (i.e. `γ ≠ β`, which the 3rd-edition formalization already assumed),
  and adds the new question *"What is this set if `γ = β`?"* —
  `problem21_b_eq`.

**Appendix 2 (The Conic Sections).**

* New paragraph (p. 81) treating the case of a *vertical* line `L`: the
  intersection is then `z² − C²y² = C²a²`, a hyperbola —
  `app2_vertical_plane`, `app2_vertical_plane_hyperbola`.
* The displayed equation after squaring is corrected: the 3rd edition had
  `α²C²y² + α²(M² − A²)x² + Ex + F = 0` and then divided by `α²`; the 4th
  edition has the correct `C²y² − α²(M² − C²)x² + Ex + F = 0` (and drops the
  division step, and the parenthetical "interchanging the roles of `x` and `y`")
  — `app2_squared_equation`, `app2_star_iff`.
* **Problem 3** now asks for the hyperbola case as well: "use (b) to prove that
  the intersection is an hyperbola when the plane intersects both halves of the
  cone" — `conic_problem3_hyperbola` (the ellipse half is the 3rd edition's
  `Chapter04.conic_problem3`).

**Appendix 3 (Polar Coordinates).**

* The angle `θ` is now measured in radians throughout (`θ = 2π` for `θ = 360`,
  Figure 5 uses `0 ≤ θ ≤ π/2` and `π/2 ≤ θ ≤ π`), and Problem **2(iii)** is now
  `f(θ) = f(θ + π)`; the 3rd-edition formalization already used radians, so
  `Chapter04.polar_problem2` covers it unchanged.
* Two remarks are added to the text: that associating a point to `(r, θ)` with
  `r < 0` is "not approved of by all", and that the ellipse (5) becomes the
  ellipse (4) "when this ellipse is moved left by `c` units, so that the focus
  `(c, 0)` is now at the origin" — `app3_shift_focus`.
-/
import SpivakCalculus.Chapter04Audit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter04

open Set Real
open Spivak.Chapter04 (dist2 dist3 IsHyperbola)

/-! ## Text, p. 63: `sin 1/x` in radian measure -/

/-- Text, p. 63 (4th ed.): `f(x) = sin 1/x` is `0` for `x = 1/π, 1/2π, 1/3π, …`.
(The 3rd edition used degrees: `x = 1/180, 1/360, 1/540, …`.) -/
theorem text_sin_inv_zero (n : ℕ) (hn : 0 < n) :
    Real.sin (1 / (1 / (n * π))) = 0 := by
  rw [one_div_one_div]
  exact Real.sin_nat_mul_pi n

/-- Text, p. 63 (4th ed.): `f(x) = sin 1/x` is `1` for
`x = 1/(π/2), 1/(π/2 + 2π), 1/(π/2 + 4π), …`. -/
theorem text_sin_inv_one (n : ℕ) :
    Real.sin (1 / (1 / (π / 2 + 2 * n * π))) = 1 := by
  rw [one_div_one_div, show π / 2 + 2 * (n : ℝ) * π = π / 2 + (n : ℝ) * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- Text, p. 63 (4th ed.): `f(x) = sin 1/x` is `−1` for
`x = 1/(3π/2), 1/(3π/2 + 2π), 1/(3π/2 + 4π), …`. -/
theorem text_sin_inv_neg_one (n : ℕ) :
    Real.sin (1 / (1 / (3 * π / 2 + 2 * n * π))) = -1 := by
  rw [one_div_one_div, show 3 * π / 2 + 2 * (n : ℝ) * π = 3 * π / 2 + (n : ℝ) * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi,
    show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

/-! ## Problem 16: "When do we have a circle?" -/

/-- The circle with centre `p` and radius `r`. -/
def circleAt (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {z | dist2 z p = r}

/-- Problem 16 (4th ed.), the new final question, easy half: if `C = A ≠ 0` and
`B² + D² − 4AE > 0`, then `Ax² + Bx + Cy² + Dy + E = 0` is the circle with
centre `(−B/2A, −D/2A)` and radius `√(B² + D² − 4AE)/(2|A|)`. -/
theorem problem16_circle_of {A B D E : ℝ} (hA : A ≠ 0) (hpos : 0 < B ^ 2 + D ^ 2 - 4 * A * E) :
    {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + A * z.2 ^ 2 + D * z.2 + E = 0} =
      circleAt (-B / (2 * A), -D / (2 * A)) (√(B ^ 2 + D ^ 2 - 4 * A * E) / (2 * |A|)) := by
  have hA2 : (0:ℝ) < A ^ 2 := by positivity
  have hAa : (0:ℝ) < |A| := abs_pos.mpr hA
  have habs : |A| ^ 2 = A ^ 2 := sq_abs A
  have hR : (√(B ^ 2 + D ^ 2 - 4 * A * E) / (2 * |A|)) ^ 2 =
      (B ^ 2 + D ^ 2 - 4 * A * E) / (4 * A ^ 2) := by
    rw [div_pow, Real.sq_sqrt hpos.le, mul_pow, habs]; norm_num
  have hRnn : (0:ℝ) ≤ √(B ^ 2 + D ^ 2 - 4 * A * E) / (2 * |A|) := by positivity
  ext z
  simp only [mem_setOf_eq, circleAt, dist2]
  have hexp : (z.1 - -B / (2 * A)) ^ 2 + (z.2 - -D / (2 * A)) ^ 2 -
      (B ^ 2 + D ^ 2 - 4 * A * E) / (4 * A ^ 2) =
      (A * z.1 ^ 2 + B * z.1 + A * z.2 ^ 2 + D * z.2 + E) / A := by
    field_simp; ring
  constructor
  · intro h
    rw [h, zero_div, sub_eq_zero] at hexp
    rw [hexp, ← hR]
    exact Real.sqrt_sq hRnn
  · intro h
    have h2 : (z.1 - -B / (2 * A)) ^ 2 + (z.2 - -D / (2 * A)) ^ 2 =
        (B ^ 2 + D ^ 2 - 4 * A * E) / (4 * A ^ 2) := by
      rw [← hR, ← h]
      exact (Real.sq_sqrt (by positivity)).symm
    have hzero : (A * z.1 ^ 2 + B * z.1 + A * z.2 ^ 2 + D * z.2 + E) / A = 0 := by
      rw [← hexp, h2, sub_self]
    exact (div_eq_zero_iff.mp hzero).resolve_right hA

/-- Problem 16 (4th ed.), the new final question: with `A` and `C` not both `0`,
the set of `(x, y)` with `Ax² + Bx + Cy² + Dy + E = 0` is a circle (of positive
radius) **exactly** when `A = C` and `B² + D² − 4AE > 0`. -/
theorem problem16_circle {A B C D E : ℝ} (hAC : A ≠ 0 ∨ C ≠ 0) :
    (∃ p r, 0 < r ∧
        {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} = circleAt p r) ↔
      A = C ∧ 0 < B ^ 2 + D ^ 2 - 4 * A * E := by
  constructor
  · rintro ⟨⟨p₁, p₂⟩, r, hr, hS⟩
    have mem : ∀ u v : ℝ, (u - p₁) ^ 2 + (v - p₂) ^ 2 = r ^ 2 →
        A * u ^ 2 + B * u + C * v ^ 2 + D * v + E = 0 := by
      intro u v huv
      have : ((u, v) : ℝ × ℝ) ∈ circleAt (p₁, p₂) r := by
        simp only [circleAt, mem_setOf_eq, dist2]
        rw [huv]
        exact Real.sqrt_sq hr.le
      rw [← hS] at this
      exact this
    have e1 := mem (p₁ + r) p₂ (by ring)
    have e2 := mem (p₁ - r) p₂ (by ring)
    have e3 := mem p₁ (p₂ + r) (by ring)
    have e4 := mem p₁ (p₂ - r) (by ring)
    -- `B = −2Ap₁` and `D = −2Cp₂`
    have hB : B = -(2 * A * p₁) := by
      have hz : 2 * r * (2 * A * p₁ + B) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp hz with h | h
      · exfalso; linarith
      · linarith
    have hD : D = -(2 * C * p₂) := by
      have hz : 2 * r * (2 * C * p₂ + D) = 0 := by linear_combination e3 - e4
      rcases mul_eq_zero.mp hz with h | h
      · exfalso; linarith
      · linarith
    have hAeqC : A = C := by
      have hz : (A - C) * r ^ 2 = 0 := by linear_combination (e1 + e2 - e3 - e4) / 2
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · exfalso; nlinarith
    refine ⟨hAeqC, ?_⟩
    have hA : A ≠ 0 := by
      rcases hAC with h | h
      · exact h
      · rw [hAeqC]; exact h
    have e1' : A * r ^ 2 = A * p₁ ^ 2 + A * p₂ ^ 2 - E := by
      have h := e1
      rw [hB, hD, ← hAeqC] at h
      linear_combination h
    have hkey : B ^ 2 + D ^ 2 - 4 * A * E = 4 * A ^ 2 * r ^ 2 := by
      rw [hB, hD, ← hAeqC]
      linear_combination (-4 * A) * e1'
    rw [hkey]
    have hA2 : (0:ℝ) < A ^ 2 := by positivity
    positivity
  · rintro ⟨rfl, hpos⟩
    have hA := hAC.elim id id
    exact ⟨_, _, div_pos (Real.sqrt_pos.mpr hpos)
      (mul_pos (by norm_num : (0:ℝ) < 2) (abs_pos.mpr hA)), problem16_circle_of hA hpos⟩

/-! ## Problem 21(b): the degenerate case `γ = β` -/

/-- Problem 21(b) (4th ed.), the new final question.  If `P = (α, β)` **is** on
the line `y = γ` (that is, `γ = β`), then the set of points equidistant from `P`
and the line is not the graph of a quadratic at all: it is the *vertical* line
`x = α`. -/
theorem problem21_b_eq (α β : ℝ) :
    {z : ℝ × ℝ | (z.1 - α) ^ 2 + (z.2 - β) ^ 2 = (z.2 - β) ^ 2} = {z : ℝ × ℝ | z.1 = α} := by
  ext z
  simp only [mem_setOf_eq]
  constructor
  · intro h
    have : (z.1 - α) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; rw [h]; ring

/-! ## Appendix 2: a vertical line `L` -/

/-- Appendix 2, new paragraph (4th ed., p. 81).  If the line `L` is vertical,
consisting of all `(a, z)`, then the intersection of the cone
`z = ±C√(x² + y²)` with the plane consists of the points `(a, y, z)` with
`z² − C²y² = C²a²`. -/
theorem app2_vertical_plane (C a y z : ℝ) :
    z ^ 2 = C ^ 2 * (a ^ 2 + y ^ 2) ↔ z ^ 2 - C ^ 2 * y ^ 2 = C ^ 2 * a ^ 2 := by
  constructor <;> intro h <;> linarith [h]

/-- …and that really is a hyperbola in the `(y, z)`-plane, for `C, a ≠ 0`. -/
theorem app2_vertical_plane_hyperbola {C a : ℝ} (hC : C ≠ 0) (ha : a ≠ 0) :
    IsHyperbola {p : ℝ × ℝ | p.2 ^ 2 - C ^ 2 * p.1 ^ 2 = C ^ 2 * a ^ 2} := by
  refine ⟨0, 0, |a|, |C * a|, abs_pos.mpr ha, abs_pos.mpr (mul_ne_zero hC ha), Or.inr ?_⟩
  have h1 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h2 : |C * a| ^ 2 = C ^ 2 * a ^ 2 := by rw [sq_abs]; ring
  have ha2 : (0:ℝ) < a ^ 2 := by positivity
  have hC2 : (0:ℝ) < C ^ 2 := by positivity
  have key : ∀ q : ℝ × ℝ,
      (((q.2 - 0) / |C * a|) ^ 2 - ((q.1 - 0) / |a|) ^ 2 = 1) ↔
        (q.2 ^ 2 - C ^ 2 * q.1 ^ 2 = C ^ 2 * a ^ 2) := by
    intro q
    rw [sub_zero, sub_zero, div_pow, div_pow, h1, h2,
      div_sub_div _ _ (by positivity) (by positivity), div_eq_iff (by positivity)]
    constructor
    · intro h
      have h' : a ^ 2 * (q.2 ^ 2 - C ^ 2 * q.1 ^ 2) = a ^ 2 * (C ^ 2 * a ^ 2) := by
        linear_combination h
      exact mul_left_cancel₀ (ne_of_gt ha2) h'
    · intro h; linear_combination a ^ 2 * h
  ext q
  simp only [mem_setOf_eq]
  exact (key q).symm

/-- Appendix 2 (4th ed.): `u = ±C√v` (for `v ≥ 0`) is the same as `u² = C²v`;
this is the step from `(∗)` to the displayed quadratic. -/
theorem app2_star_iff (u C v : ℝ) (hv : 0 ≤ v) :
    (u = C * √v ∨ u = -(C * √v)) ↔ u ^ 2 = C ^ 2 * v := by
  constructor
  · rintro (rfl | rfl)
    · rw [mul_pow, Real.sq_sqrt hv]
    · rw [neg_sq, mul_pow, Real.sq_sqrt hv]
  · intro h
    have : u ^ 2 = (C * √v) ^ 2 := by rw [mul_pow, Real.sq_sqrt hv]; exact h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this

/-- Appendix 2 (4th ed.), the corrected displayed equation.  Substituting
`x ↦ αx + β` in `(∗)` and squaring gives

  `C²y² − α²(M² − C²)x² + Ex + F = 0`,  `E = 2α(C²β − M²β − MB)`,
  `F = C²β² − (Mβ + B)²`.

**Correction to Spivak:** the 3rd edition printed
`α²C²y² + α²(M² − A²)x² + Ex + F = 0` (an extra factor `α²` on `y²`, and `A`
for `C`) and then "divided by `α²`"; the 4th edition's equation, proved here, is
the correct one. -/
theorem app2_squared_equation (C M B α β x y : ℝ) :
    (M * (α * x + β) + B) ^ 2 = C ^ 2 * ((α * x + β) ^ 2 + y ^ 2) ↔
      C ^ 2 * y ^ 2 - α ^ 2 * (M ^ 2 - C ^ 2) * x ^ 2 +
        (2 * α * (C ^ 2 * β - M ^ 2 * β - M * B)) * x +
        (C ^ 2 * β ^ 2 - (M * β + B) ^ 2) = 0 := by
  constructor <;> intro h <;> linarith [h, sq_nonneg (M * (α * x + β) + B)]

/-! ## Appendix 2, Problem 3(b): the hyperbola case -/

/-- The foot of the perpendicular from the centre `(0, 0, c)` of a Dandelin
sphere to the plane `z = Mx + B`. -/
noncomputable def foot (M B c : ℝ) : ℝ × ℝ × ℝ :=
  (-((B - c) * M / (1 + M ^ 2)), 0, c + (B - c) / (1 + M ^ 2))

/-- The tangent length from a point of the cone `z² = C²(x² + y²)` lying in the
plane `z = Mx + B` to the sphere with centre `(0, 0, c)` inscribed in the cone
and tangent to the plane, measured to the point of tangency `foot M B c`.
(This is the computation inside `Chapter04.conic_problem3`, isolated so that it
can serve both the ellipse and the hyperbola case.) -/
theorem tangent_length {C M B c x y z : ℝ} (hC : 0 < C)
    (htan : (B - c) ^ 2 * (1 + C ^ 2) = c ^ 2 * (1 + M ^ 2))
    (hcone : z ^ 2 = C ^ 2 * (x ^ 2 + y ^ 2)) (hplane : z = M * x + B) :
    dist3 (x, y, z) (foot M B c) =
      √(1 + C ^ 2) / C * |z - c * C ^ 2 / (1 + C ^ 2)| := by
  set σ := √(1 + C ^ 2) with hσdef
  have hσ2 : σ ^ 2 = 1 + C ^ 2 := Real.sq_sqrt (by positivity)
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  simp only [Spivak.Chapter04.dist3, foot]
  rw [show σ / C * |z - c * C ^ 2 / (1 + C ^ 2)| =
      √((σ / C * (z - c * C ^ 2 / (1 + C ^ 2))) ^ 2) by
    rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < σ / C)]]
  congr 1
  have s1 : (x - -((B - c) * M / (1 + M ^ 2))) ^ 2 + (y - 0) ^ 2 +
      (z - (c + (B - c) / (1 + M ^ 2))) ^ 2 =
      x ^ 2 + y ^ 2 + (z - c) ^ 2 - (B - c) ^ 2 / (1 + M ^ 2) := by
    subst hplane; field_simp; ring
  have s2 : (B - c) ^ 2 / (1 + M ^ 2) = c ^ 2 / (1 + C ^ 2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  have s3 : x ^ 2 + y ^ 2 = z ^ 2 / C ^ 2 := by field_simp; linarith
  rw [s1, s2, s3]
  field_simp
  rw [hσ2]
  ring

/-- Appendix 2, Problem 3(b) (4th ed., new).  When the plane `z = Mx + B`
(`B > 0`) slopes *more* than the generating line of the cone, `|M| > C`, it
meets **both** halves of the cone `z² = C²(x² + y²)`, and the two Dandelin
spheres — with centres `(0, 0, c₁)`, `c₁ = Bσ/(σ + τ) > 0` in the upper half and
`(0, 0, c₂)`, `c₂ = Bσ/(σ − τ) < 0` in the lower half, where `σ = √(1 + C²)`,
`τ = √(1 + M²)` — touch the plane at points `F₁`, `F₂` for which the
**difference** `|pF₁| − |pF₂|` has constant absolute value `(C/σ)(c₁ − c₂)`:
the intersection is a hyperbola with foci `F₁`, `F₂`. -/
theorem conic_problem3_hyperbola {C M B : ℝ} (hC : 0 < C) (hM : C < |M|) (hB : 0 < B) :
    let σ := √(1 + C ^ 2)
    let τ := √(1 + M ^ 2)
    let c₁ := B * σ / (σ + τ)
    let c₂ := B * σ / (σ - τ)
    (0 < c₁ ∧ c₂ < 0) ∧
    ((B - c₁) ^ 2 / τ ^ 2 = c₁ ^ 2 / σ ^ 2 ∧ (B - c₂) ^ 2 / τ ^ 2 = c₂ ^ 2 / σ ^ 2) ∧
      ((foot M B c₁).2.2 = M * (foot M B c₁).1 + B ∧
        (foot M B c₂).2.2 = M * (foot M B c₂).1 + B) ∧
      ∀ x y z : ℝ, z ^ 2 = C ^ 2 * (x ^ 2 + y ^ 2) → z = M * x + B →
        |dist3 (x, y, z) (foot M B c₁) - dist3 (x, y, z) (foot M B c₂)| =
          C / σ * (c₁ - c₂) := by
  intro σ τ c₁ c₂
  have hσ2 : σ ^ 2 = 1 + C ^ 2 := Real.sq_sqrt (by positivity)
  have hτ2 : τ ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hMa : M ^ 2 = |M| ^ 2 := (sq_abs M).symm
  have hM2 : C ^ 2 < M ^ 2 := by rw [hMa]; nlinarith [abs_nonneg M]
  have hστ' : σ < τ := by nlinarith
  have hστ : 1 + C * |M| ≤ σ * τ := by
    have h1 : (1 + C * |M|) ^ 2 ≤ (σ * τ) ^ 2 := by
      rw [mul_pow, hσ2, hτ2, hMa]; nlinarith [sq_nonneg (C - |M|), abs_nonneg M]
    nlinarith [h1, mul_pos hσ0 hτ0, mul_nonneg hC.le (abs_nonneg M)]
  have hpos1 : 0 < σ + τ := by linarith
  have hneg2 : σ - τ < 0 := by linarith
  have hc₁ : 0 < c₁ := by simp only [c₁]; exact div_pos (mul_pos hB hσ0) hpos1
  have hc₂ : c₂ < 0 := by
    simp only [c₂]
    exact div_neg_of_pos_of_neg (by positivity) hneg2
  have tan1 : (B - c₁) ^ 2 * σ ^ 2 = c₁ ^ 2 * τ ^ 2 := by
    simp only [c₁]; field_simp; ring
  have hne2 : σ - τ ≠ 0 := ne_of_lt hneg2
  have tan2 : (B - c₂) ^ 2 * σ ^ 2 = c₂ ^ 2 * τ ^ 2 := by
    simp only [c₂]; field_simp; ring
  have tan1' : (B - c₁) ^ 2 * (1 + C ^ 2) = c₁ ^ 2 * (1 + M ^ 2) := by
    rw [← hσ2, ← hτ2]; exact tan1
  have tan2' : (B - c₂) ^ 2 * (1 + C ^ 2) = c₂ ^ 2 * (1 + M ^ 2) := by
    rw [← hσ2, ← hτ2]; exact tan2
  refine ⟨⟨hc₁, hc₂⟩, ⟨?_, ?_⟩,
    ⟨by simp only [foot]; field_simp; ring, by simp only [foot]; field_simp; ring⟩,
    fun x y z hcone hplane => ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  · rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  have hσe : √(1 + C ^ 2) = σ := rfl
  have hσne : σ ≠ 0 := ne_of_gt hσ0
  have hCne : C ≠ 0 := ne_of_gt hC
  have hd : 0 < τ - σ := by linarith
  have hdne : τ - σ ≠ 0 := ne_of_gt hd
  have hsumne : σ + τ ≠ 0 := ne_of_gt hpos1
  rw [tangent_length hC tan1' hcone hplane, tangent_length hC tan2' hcone hplane, hσe]
  have hσ2' : (1 : ℝ) + C ^ 2 = σ ^ 2 := hσ2.symm
  have hC2 : (0:ℝ) < C ^ 2 := by positivity
  have hCx : C * |x| ≤ |z| := by
    have h1 : (C * |x|) ^ 2 ≤ z ^ 2 := by
      rw [mul_pow, sq_abs, hcone]; nlinarith [sq_nonneg y, sq_nonneg C]
    have h2 : (C * |x|) ^ 2 ≤ |z| ^ 2 := by rwa [sq_abs]
    nlinarith [mul_nonneg hC.le (abs_nonneg x), abs_nonneg z]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hcone
    have hsum : x ^ 2 + y ^ 2 = 0 := by nlinarith [hcone]
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    rw [h, hx] at hplane; simp at hplane; linarith
  have key1 : 0 < c₁ * C ^ 2 / (1 + C ^ 2) := div_pos (mul_pos hc₁ hC2) (by positivity)
  have key2 : c₂ * C ^ 2 / (1 + C ^ 2) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc₂ hC2) (by positivity)
  have hfinish : σ / C * (c₁ * C ^ 2 / (1 + C ^ 2) - c₂ * C ^ 2 / (1 + C ^ 2)) =
      C / σ * (c₁ - c₂) := by
    rw [hσ2']; field_simp
  have habs_const : |C / σ * (c₁ - c₂)| = C / σ * (c₁ - c₂) :=
    abs_of_nonneg (mul_nonneg (by positivity) (by linarith))
  have hpc : z * C = M * x * C + B * C := by rw [hplane]; ring
  rcases lt_or_gt_of_ne hz0 with hz | hz
  · -- the lower branch, `z < 0`
    have hzx : C * |x| ≤ -z := by rwa [abs_of_neg hz] at hCx
    have hlow : B * C ≤ -z * (|M| - C) := by
      have h1 : -(|M| * |x|) ≤ M * x := by
        have h := neg_abs_le (M * x); rw [abs_mul] at h; linarith
      have h1' := mul_le_mul_of_nonneg_left h1 hC.le
      have h2 : |M| * (C * |x|) ≤ |M| * -z := mul_le_mul_of_nonneg_left hzx (abs_nonneg M)
      linarith [h1', h2, hpc]
    have hval : c₂ * C ^ 2 / (1 + C ^ 2) = -(B * C ^ 2 / (σ * (τ - σ))) := by
      simp only [c₂]; rw [hσ2']; field_simp; ring
    have hgoal : B * C ^ 2 ≤ -z * (σ * (τ - σ)) := by
      have h1 : C * (|M| - C) ≤ σ * (τ - σ) := by nlinarith [hστ, hσ2]
      have h2 : -z * (C * (|M| - C)) ≤ -z * (σ * (τ - σ)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hlow hC.le, h2]
    have hupper : z ≤ c₂ * C ^ 2 / (1 + C ^ 2) := by
      rw [hval]
      have hlt : B * C ^ 2 / (σ * (τ - σ)) ≤ -z := by
        rw [div_le_iff₀ (mul_pos hσ0 hd)]; linarith
      linarith
    rw [abs_of_nonpos (show z - c₁ * C ^ 2 / (1 + C ^ 2) ≤ 0 by linarith),
      abs_of_nonpos (show z - c₂ * C ^ 2 / (1 + C ^ 2) ≤ 0 by linarith),
      show σ / C * -(z - c₁ * C ^ 2 / (1 + C ^ 2)) - σ / C * -(z - c₂ * C ^ 2 / (1 + C ^ 2)) =
        σ / C * (c₁ * C ^ 2 / (1 + C ^ 2) - c₂ * C ^ 2 / (1 + C ^ 2)) from by ring,
      hfinish]
    exact habs_const
  · -- the upper branch, `z > 0`
    have hzx : C * |x| ≤ z := by rwa [abs_of_pos hz] at hCx
    have hlow : B * C ≤ z * (C + |M|) := by
      have h1 : -(|M| * |x|) ≤ M * x := by
        have h := neg_abs_le (M * x); rw [abs_mul] at h; linarith
      have h1' := mul_le_mul_of_nonneg_left h1 hC.le
      have h2 : |M| * (C * |x|) ≤ |M| * z := mul_le_mul_of_nonneg_left hzx (abs_nonneg M)
      linarith [h1', h2, hpc]
    have hval : c₁ * C ^ 2 / (1 + C ^ 2) = B * C ^ 2 / (σ * (σ + τ)) := by
      simp only [c₁]; rw [hσ2']; field_simp
    have hgoal : B * C ^ 2 ≤ z * (σ * (σ + τ)) := by
      have h1 : C * (C + |M|) ≤ σ * (σ + τ) := by nlinarith [hστ, hσ2]
      have h2 : z * (C * (C + |M|)) ≤ z * (σ * (σ + τ)) :=
        mul_le_mul_of_nonneg_left h1 hz.le
      nlinarith [mul_le_mul_of_nonneg_right hlow hC.le, h2]
    have hlower : c₁ * C ^ 2 / (1 + C ^ 2) ≤ z := by
      rw [hval, div_le_iff₀ (mul_pos hσ0 hpos1)]; linarith
    rw [abs_of_nonneg (show (0:ℝ) ≤ z - c₁ * C ^ 2 / (1 + C ^ 2) by linarith),
      abs_of_nonneg (show (0:ℝ) ≤ z - c₂ * C ^ 2 / (1 + C ^ 2) by linarith),
      show σ / C * (z - c₁ * C ^ 2 / (1 + C ^ 2)) - σ / C * (z - c₂ * C ^ 2 / (1 + C ^ 2)) =
        -(σ / C * (c₁ * C ^ 2 / (1 + C ^ 2) - c₂ * C ^ 2 / (1 + C ^ 2))) from by ring,
      hfinish, abs_neg]
    exact habs_const

/-! ## Appendix 3: the ellipse (5) shifted so that a focus is at the origin -/

/-- Appendix 3 (4th ed.), the added explanation: the ellipse `x²/a² + y²/b² = 1`
with `b² = a² − c²` has foci `(±c, 0)`; moving it left by `c` units puts the
focus `(c, 0)` at the origin, and the resulting ellipse is the one with the
polar equation `r = Λ/(1 + ε cos θ)`, `ε = c/a`, `Λ = (1 − ε²)a`.  Concretely,
the shifted ellipse is the set of `(x, y)` with
`(x + c)²/a² + y²/(a² − c²) = 1`, and every such point satisfies
`√(x² + y²) = Λ − εx`. -/
theorem app3_shift_focus {a c x y : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c < a)
    (h : (x + c) ^ 2 / a ^ 2 + y ^ 2 / (a ^ 2 - c ^ 2) = 1) :
    √(x ^ 2 + y ^ 2) = (1 - (c / a) ^ 2) * a - (c / a) * x := by
  have ha2 : (0:ℝ) < a ^ 2 := by positivity
  have hac : (0:ℝ) < a ^ 2 - c ^ 2 := by nlinarith
  have hx : x ^ 2 + y ^ 2 = ((1 - (c / a) ^ 2) * a - (c / a) * x) ^ 2 := by
    field_simp at h ⊢
    nlinarith [h]
  have hnn : 0 ≤ (1 - (c / a) ^ 2) * a - (c / a) * x := by
    -- on the shifted ellipse `−a − c ≤ x ≤ a − c`
    have hy : (0:ℝ) ≤ y ^ 2 / (a ^ 2 - c ^ 2) := div_nonneg (sq_nonneg y) hac.le
    have h1 : (x + c) ^ 2 / a ^ 2 ≤ 1 := by linarith
    have hxb : (x + c) ^ 2 ≤ a ^ 2 := by rwa [div_le_one ha2] at h1
    have hxa : x ≤ a - c := by nlinarith [hxb, ha]
    have hrw : (1 - (c / a) ^ 2) * a - (c / a) * x = (a ^ 2 - c ^ 2 - c * x) / a := by
      field_simp
    rw [hrw]
    apply div_nonneg _ ha.le
    nlinarith [hxa, hc, ha, hca]
  rw [hx]
  exact Real.sqrt_sq hnn

end Chapter04
end Fourth
end Spivak
