/-
# Appendix audit: text results of the nine appendices

A completeness sweep of Spivak's nine appendices turned up a handful of *text*
results (displayed formulas, worked examples, classifications) and one problem
part that had no Lean counterpart.  They are collected here.

* Chapter 3, Appendix (Ordered Pairs): Theorem 1 for ordered pairs of
  arbitrary mathematical objects (the book's `kpair` is stated for reals).
* Chapter 4, Appendix 1 (Vectors): the vector-space laws and the
  parallelogram/slope computation of the text.
* Chapter 4, Appendix 2 (The Conic Sections): the equation `(∗)` of the
  cone–plane intersection, its reduction to a conic, and the classification
  `M = ±C` / `C² > M²` / `C² < M²` into parabola / ellipse / hyperbola.
* Chapter 4, Appendix 3 (Polar Coordinates): `r = a` is a circle, `r = cos θ`
  is `x² + y² = x`, the derivation `r = Λ − εx`, `r(1 + ε cos θ) = Λ` of the
  ellipse in polar coordinates, and the formulas for `a`, `b`, `ε`.
* Chapter 8, Appendix (Uniform Continuity): Problem 1(b) in full, and the
  text's remark that `x²` *is* uniformly continuous on `[−N, N]`.
* Chapter 11, Appendix (Convexity and Concavity): the missing third region of
  the worked example `1/(1 + x²)`, its two inflection points, and the text's
  warning example `x⁴` (`f''(0) = 0` at a non-inflection point).
* Chapter 12, Appendix (Parametric Representation of Curves): the limit rules
  `lim (c + d) = lim c + lim d`, `lim (α · c) = lim α · lim c`, and the
  equivalence of the two definitions of `c'(a)`.
* Chapter 13, Appendix (Riemann Sums): the opening inequality
  `L(f, P) ≤ ∑ f(xᵢ)(tᵢ − tᵢ₋₁) ≤ U(f, P)`.
* Chapter 19, Appendix (The Cosmopolitan Integral): already complete.

**Correction to Spivak:** in Appendix 2 to Chapter 4 the 3rd edition reduces
the intersection equation to `α²C²y² + α²(M² − A²)x² + Ex + F = 0` and then
divides by `α²` to get `C²y² + (C²−M²)x² + Gx + H = 0`.  The coefficient of
`y²` is `C²`, not `α²C²`, so no division by `α²` occurs; the correct reduced
equation is `C²y² − α²(M² − C²)x² + Ex + F = 0` (which is what the 4th edition
prints).  `conic_text_reduction` below proves the corrected identity.
-/
import SpivakCalculus.Chapter04ProblemsB
import SpivakCalculus.Chapter08ProblemsB
import SpivakCalculus.Chapter11AppendixB
import SpivakCalculus.Chapter12AppendixB
import SpivakCalculus.Chapter13Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak

/-! ## Chapter 3, Appendix: ordered pairs of arbitrary objects -/

namespace Chapter03

/-- Spivak's definition `(a, b) = {{a}, {a, b}}`, for elements of any type
(the appendix insists that ordered pairs of *any* two mathematical objects
should be available). -/
def kpairG {α : Type*} (a b : α) : Set (Set α) := {{a}, {a, b}}

/-- **Theorem 1** of the Appendix, for an arbitrary type. -/
theorem kpairG_inj {α : Type*} {a b c d : α} (h : kpairG a b = kpairG c d) : a = c ∧ b = d := by
  have hmem : ∀ s, s ∈ kpairG a b ↔ s ∈ kpairG c d := fun s => by rw [h]
  simp only [kpairG, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hac : a = c := by
    rcases (hmem {a}).mp (Or.inl rfl) with h1 | h1
    · exact Set.singleton_eq_singleton_iff.mp h1
    · have : c ∈ ({a} : Set α) := by rw [h1]; exact Or.inl rfl
      exact (Set.mem_singleton_iff.mp this).symm
  subst hac
  refine ⟨rfl, ?_⟩
  have hb : b = a ∨ b = d := by
    have hbm : b ∈ ({a, b} : Set α) := Or.inr rfl
    rcases (hmem {a, b}).mp (Or.inr rfl) with h1 | h1 <;> rw [h1] at hbm
    · exact Or.inl hbm
    · exact hbm
  have hd : d = a ∨ d = b := by
    have hdm : d ∈ ({a, d} : Set α) := Or.inr rfl
    rcases (hmem {a, d}).mpr (Or.inr rfl) with h1 | h1 <;> rw [h1] at hdm
    · exact Or.inl hdm
    · exact hdm
  rcases hb with hb | hb <;> rcases hd with hd | hd
  · rw [hb, hd]
  · exact hd.symm
  · exact hb
  · exact hb

end Chapter03

/-! ## Chapter 4, Appendix 1: the vector laws of the text -/

namespace Chapter04

open Set

/-- Appendix 1, text: the slope of the line `L` joining `v` to `v + w` is
`w₂/w₁`, the slope of `w`; and the slope of the line `M` joining `w` to
`v + w` is `v₂/v₁`, the slope of `v`.  (So `v + w` is the fourth vertex of the
parallelogram spanned by `v` and `w`.) -/
theorem vec_text_parallelogram (v w : ℝ × ℝ) (hw : w.1 ≠ 0) (hv : v.1 ≠ 0) :
    ((v.2 + w.2) - v.2) / ((v.1 + w.1) - v.1) = w.2 / w.1 ∧
      ((v.2 + w.2) - w.2) / ((v.1 + w.1) - w.1) = v.2 / v.1 := by
  constructor <;> simp

/-- Appendix 1, text: the commutative law `v + w = w + v`. -/
theorem vec_text_add_comm (v w : ℝ × ℝ) : v + w = w + v := by
  ext <;> simp <;> ring

/-- Appendix 1, text: the associative law `[v + w] + z = v + [w + z]`. -/
theorem vec_text_add_assoc (v w z : ℝ × ℝ) : (v + w) + z = v + (w + z) := by
  ext <;> simp <;> ring

/-- Appendix 1, text: `O = (0, 0)` is an additive identity. -/
theorem vec_text_zero (v : ℝ × ℝ) : ((0, 0) : ℝ × ℝ) + v = v ∧ v + ((0, 0) : ℝ × ℝ) = v := by
  constructor <;> ext <;> simp

/-- Appendix 1, text: with `−v = (−v₁, −v₂)` we have `v + (−v) = −v + v = O`. -/
theorem vec_text_neg (v : ℝ × ℝ) :
    v + (-v.1, -v.2) = ((0, 0) : ℝ × ℝ) ∧ (-v.1, -v.2) + v = ((0, 0) : ℝ × ℝ) := by
  constructor <;> ext <;> simp

/-- Appendix 1, text: `w − v = w + (−v) = (w₁ − v₁, w₂ − v₂)`, and this is the
unique vector with `v + (w − v) = w`. -/
theorem vec_text_sub (v w : ℝ × ℝ) :
    w + (-v.1, -v.2) = (w.1 - v.1, w.2 - v.2) ∧
      v + (w.1 - v.1, w.2 - v.2) = w := by
  constructor <;> ext <;> simp <;> ring

/-- Appendix 1, text: `a · (b · v) = (ab) · v`, `1 · v = v`, `0 · v = O`,
`(−1) · v = −v`. -/
theorem vec_text_smul (a b : ℝ) (v : ℝ × ℝ) :
    a • (b • v) = (a * b) • v ∧ (1 : ℝ) • v = v ∧ (0 : ℝ) • v = ((0, 0) : ℝ × ℝ) ∧
      (-1 : ℝ) • v = (-v.1, -v.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

/-! ## Chapter 4, Appendix 2: the cone–plane intersection and its classification -/

/-- Appendix 2, equations (1), (2) and `(∗)`: a point `(x, y, z)` lies on the
cone `z = ±C√(x² + y²)` and on the plane `z = Mx + B` exactly when
`z = Mx + B` and `(Mx + B)² = C²(x² + y²)`. -/
theorem conic_text_intersection (C M B x y z : ℝ) :
    (z ^ 2 = C ^ 2 * (x ^ 2 + y ^ 2) ∧ z = M * x + B) ↔
      (z = M * x + B ∧ (M * x + B) ^ 2 = C ^ 2 * (x ^ 2 + y ^ 2)) := by
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h2⟩; exact ⟨h2, rfl⟩

/-- Appendix 2, the reduction to a conic.  Measuring the first coordinate of a
point of the plane `P` along the line `L` (so that its old first coordinate is
`αx + β`), the intersection is given by
`C²y² − α²(M² − C²)x² + Ex + F = 0` for suitable `E`, `F`.

**Correction to Spivak:** the 3rd edition writes this as
`α²C²y² + α²(M² − A²)x² + Ex + F = 0` and then "divides by `α²`"; the
coefficient of `y²` is `C²`, not `α²C²`, and no division takes place.  The 4th
edition prints the equation as proved here. -/
theorem conic_text_reduction (C M B α β : ℝ) :
    ∃ E F : ℝ, ∀ x y : ℝ,
      (M * (α * x + β) + B) ^ 2 = C ^ 2 * ((α * x + β) ^ 2 + y ^ 2) ↔
        C ^ 2 * y ^ 2 - α ^ 2 * (M ^ 2 - C ^ 2) * x ^ 2 + E * x + F = 0 := by
  refine ⟨-2 * α * β * (M ^ 2 - C ^ 2) - 2 * M * B * α,
    -(β ^ 2 * (M ^ 2 - C ^ 2)) - 2 * M * B * β - B ^ 2, fun x y => ?_⟩
  constructor <;> intro h <;> nlinarith [h]

/-- Completing the square: for `A ≠ 0`,
`C²y² + Ax² + Gx + H = 0` iff `A(x − h₀)² + C²y² = K`, where `h₀ = −G/(2A)`
and `K = G²/(4A) − H`. -/
theorem conic_shift {A C G H x y : ℝ} (hA : A ≠ 0) :
    C ^ 2 * y ^ 2 + A * x ^ 2 + G * x + H = 0 ↔
      A * (x - (-G / (2 * A))) ^ 2 + C ^ 2 * y ^ 2 = G ^ 2 / (4 * A) - H := by
  have e : A * (x - (-G / (2 * A))) ^ 2 = A * x ^ 2 + G * x + G ^ 2 / (4 * A) := by
    field_simp; ring
  rw [e]; constructor <;> intro h <;> linarith

/-- Appendix 2, classification (1): if `M = ±C` (the plane is parallel to a
generating line) and `C ≠ 0`, the reduced equation
`C²y² + (C² − M²)x² + Gx + H = 0` — that is, `C²y² + Gx + H = 0` — is a
parabola, provided `G ≠ 0`.  (If `G = 0` it degenerates into two horizontal
lines, one line, or nothing, so Spivak's "the values of `G` and `H` are
irrelevant" needs `G ≠ 0` here.) -/
theorem conic_text_parabola {C M G H : ℝ} (hC : C ≠ 0) (hMC : M ^ 2 = C ^ 2) (hG : G ≠ 0) :
    IsParabola {z : ℝ × ℝ | C ^ 2 * z.2 ^ 2 + (C ^ 2 - M ^ 2) * z.1 ^ 2 + G * z.1 + H = 0} := by
  refine ⟨-(C ^ 2) / G, 0, -H / G, div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hC)) hG, Or.inr ?_⟩
  ext z; simp only [Set.mem_setOf_eq, hMC, sub_self, zero_mul, add_zero, zero_add]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]; field_simp; ring

/-- Appendix 2, classification (2): if `C² > M²` (the plane slopes less than
the generating line) the reduced equation is an ellipse, provided the
"discriminant" `K = G²/(4(C² − M²)) − H` is positive (otherwise the set is a
single point or empty). -/
theorem conic_text_ellipse {C M G H : ℝ} (hC : C ≠ 0) (hMC : M ^ 2 < C ^ 2)
    (hK : 0 < G ^ 2 / (4 * (C ^ 2 - M ^ 2)) - H) :
    IsEllipse {z : ℝ × ℝ | C ^ 2 * z.2 ^ 2 + (C ^ 2 - M ^ 2) * z.1 ^ 2 + G * z.1 + H = 0} := by
  set A := C ^ 2 - M ^ 2 with hAdef
  have hA : 0 < A := by simp only [hAdef]; linarith
  set K := G ^ 2 / (4 * A) - H with hKdef
  have hC2 : 0 < C ^ 2 := by positivity
  have hKA : 0 < K / A := div_pos hK hA
  have hKC : 0 < K / C ^ 2 := div_pos hK hC2
  refine ⟨-G / (2 * A), 0, √(K / A), √(K / C ^ 2), Real.sqrt_pos.mpr hKA,
    Real.sqrt_pos.mpr hKC, ?_⟩
  ext z; simp only [Set.mem_setOf_eq]
  rw [sq_div_sqrt _ _ hKA, sq_div_sqrt _ _ hKC, conic_shift hA.ne', sub_zero,
    show (z.1 - -G / (2 * A)) ^ 2 / (K / A) + z.2 ^ 2 / (K / C ^ 2) =
      (A * (z.1 - -G / (2 * A)) ^ 2 + C ^ 2 * z.2 ^ 2) / K by field_simp,
    div_eq_one_iff_eq hK.ne']

/-- Appendix 2, classification (3): if `C² < M²` (the plane slopes more than
the generating line) the reduced equation is a hyperbola, provided
`K = G²/(4(C² − M²)) − H ≠ 0` (for `K = 0` it degenerates into two crossing
lines). -/
theorem conic_text_hyperbola {C M G H : ℝ} (hC : C ≠ 0) (hMC : C ^ 2 < M ^ 2)
    (hK : G ^ 2 / (4 * (C ^ 2 - M ^ 2)) - H ≠ 0) :
    IsHyperbola {z : ℝ × ℝ | C ^ 2 * z.2 ^ 2 + (C ^ 2 - M ^ 2) * z.1 ^ 2 + G * z.1 + H = 0} := by
  set A := C ^ 2 - M ^ 2 with hAdef
  have hA : A < 0 := by simp only [hAdef]; linarith
  set K := G ^ 2 / (4 * A) - H with hKdef
  have hC2 : 0 < C ^ 2 := by positivity
  rcases lt_or_gt_of_ne hK with hKneg | hKpos
  · -- `K < 0`: `((x − h₀)/p)² − (y/q)² = 1`
    have hKA : 0 < K / A := div_pos_of_neg_of_neg hKneg hA
    have hKC : 0 < -K / C ^ 2 := div_pos (by linarith) hC2
    refine ⟨-G / (2 * A), 0, √(K / A), √(-K / C ^ 2), Real.sqrt_pos.mpr hKA,
      Real.sqrt_pos.mpr hKC, Or.inl ?_⟩
    ext z; simp only [Set.mem_setOf_eq]
    rw [sq_div_sqrt _ _ hKA, sq_div_sqrt _ _ hKC, conic_shift hA.ne, sub_zero,
      show (z.1 - -G / (2 * A)) ^ 2 / (K / A) - z.2 ^ 2 / (-K / C ^ 2) =
        (A * (z.1 - -G / (2 * A)) ^ 2 + C ^ 2 * z.2 ^ 2) / K by field_simp; ring,
      div_eq_one_iff_eq hKneg.ne]
  · -- `K > 0`: `(y/q)² − ((x − h₀)/p)² = 1`
    have hKA : 0 < K / -A := div_pos hKpos (by linarith)
    have hKC : 0 < K / C ^ 2 := div_pos hKpos hC2
    refine ⟨-G / (2 * A), 0, √(K / -A), √(K / C ^ 2), Real.sqrt_pos.mpr hKA,
      Real.sqrt_pos.mpr hKC, Or.inr ?_⟩
    ext z; simp only [Set.mem_setOf_eq]
    rw [sq_div_sqrt _ _ hKC, sq_div_sqrt _ _ hKA, conic_shift hA.ne, sub_zero,
      show z.2 ^ 2 / (K / C ^ 2) - (z.1 - -G / (2 * A)) ^ 2 / (K / -A) =
        (A * (z.1 - -G / (2 * A)) ^ 2 + C ^ 2 * z.2 ^ 2) / K by field_simp; ring,
      div_eq_one_iff_eq hKpos.ne']

/-! ## Chapter 4, Appendix 3: the text's examples and the ellipse in polar form -/

section PolarText

open Real

/-- Appendix 3, text: the graph of the constant function `f(θ) = a` in polar
coordinates is the circle of radius `|a|` with centre `O`. -/
theorem polar_text_circle (a : ℝ) :
    polarGraph (fun _ => a) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = a ^ 2} := by
  ext p
  simp only [polarGraph, Set.mem_setOf_eq]
  constructor
  · rintro ⟨θ, rfl⟩; exact polar_sq a θ
  · intro h
    obtain ⟨ρ, θ, hρ, hx, hy⟩ := polar_exists p.1 p.2
    have hρ2 : ρ ^ 2 = a ^ 2 := by rw [← polar_sq ρ θ, ← hx, ← hy]; exact h
    rcases le_total 0 a with ha | ha
    · have : ρ = a := by nlinarith
      exact ⟨θ, Prod.ext (by rw [hx, this]) (by rw [hy, this])⟩
    · have hρa : ρ = -a := by nlinarith
      refine ⟨θ + π, Prod.ext ?_ ?_⟩
      · rw [hx, hρa, cos_add_pi]; ring
      · rw [hy, hρa, sin_add_pi]; ring

/-- Appendix 3, text: the graph of `r = cos θ` in polar coordinates is the
circle `x² + y² = x` (both directions, as the text's bracketed remark asks). -/
theorem polar_text_cos : polarGraph cos = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = p.1} := by
  ext p
  simp only [polarGraph, Set.mem_setOf_eq]
  constructor
  · rintro ⟨θ, rfl⟩
    show (cos θ * cos θ) ^ 2 + (cos θ * sin θ) ^ 2 = cos θ * cos θ
    linear_combination (cos θ ^ 2) * sin_sq_add_cos_sq θ
  · intro h
    obtain ⟨ρ, θ, hρ, hx, hy⟩ := polar_exists p.1 p.2
    have hρ2 : ρ ^ 2 = ρ * cos θ := by rw [← polar_sq ρ θ, ← hx, ← hy]; exact h
    rcases eq_or_lt_of_le hρ with h0 | h0
    · refine ⟨π / 2, Prod.ext ?_ ?_⟩ <;>
        simp [hx, hy, ← h0, cos_pi_div_two]
    · have hc : ρ = cos θ := by
        have := mul_left_cancel₀ h0.ne' (show ρ * ρ = ρ * cos θ by rw [← sq]; exact hρ2)
        exact this
      exact ⟨θ, Prod.ext (by rw [hx, hc]) (by rw [hy, hc])⟩

/-- Appendix 3, text, equations (1)–(3): if `(x, y)` is at distance `r` from
the focus `O` and at distance `2a − r` from the other focus `f = (−2εa, 0)`,
then `r = Λ − εx` with `Λ = (1 − ε²)a`. -/
theorem polar_text_ellipse_eq3 {a ε r x y : ℝ} (ha : a ≠ 0) (h1 : r ^ 2 = x ^ 2 + y ^ 2)
    (h2 : (2 * a - r) ^ 2 = (x - -(2 * ε * a)) ^ 2 + y ^ 2) :
    r = (1 - ε ^ 2) * a - ε * x := by
  have h : 4 * a * (a - r) = 4 * a * (ε * x + ε ^ 2 * a) := by nlinarith [h1, h2]
  have := mul_left_cancel₀ (show (4 : ℝ) * a ≠ 0 by simpa using ha) h
  linarith

/-- Appendix 3, text, equation (4): substituting `x = r cos θ` in `r = Λ − εx`
gives `r(1 + ε cos θ) = Λ`, i.e. `r = Λ/(1 + ε cos θ)`. -/
theorem polar_text_ellipse_eq4 {Λ ε r θ : ℝ} (h : r = Λ - ε * (r * cos θ)) :
    r * (1 + ε * cos θ) = Λ ∧ (1 + ε * cos θ ≠ 0 → r = Λ / (1 + ε * cos θ)) := by
  have h1 : r * (1 + ε * cos θ) = Λ := by rw [mul_add, mul_one]; linarith [h]
  exact ⟨h1, fun hne => by rw [eq_div_iff hne]; exact h1⟩

/-- Appendix 3, text: with `Λ = (1 − ε²)a`, `c = εa` and `b = √(a² − c²)` we
recover `a = Λ/(1 − ε²)`, `b = Λ/√(1 − ε²)`, and the eccentricity
`ε = √(a² − b²)/a`. -/
theorem polar_text_axes {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hε1 : ε < 1) :
    (1 - ε ^ 2) * a / (1 - ε ^ 2) = a ∧
      √(a ^ 2 - (ε * a) ^ 2) = (1 - ε ^ 2) * a / √(1 - ε ^ 2) ∧
        √(a ^ 2 - √(a ^ 2 - (ε * a) ^ 2) ^ 2) / a = ε := by
  have hpos : 0 < 1 - ε ^ 2 := by nlinarith
  have hsq : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt hpos.le
  have hs0 : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hb : √(a ^ 2 - (ε * a) ^ 2) = a * √(1 - ε ^ 2) := by
    rw [show a ^ 2 - (ε * a) ^ 2 = a ^ 2 * (1 - ε ^ 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq ha.le]
  refine ⟨by field_simp, ?_, ?_⟩
  · rw [hb]; field_simp; nlinarith [hsq]
  · rw [hb, mul_pow, Real.sq_sqrt hpos.le,
      show a ^ 2 - a ^ 2 * (1 - ε ^ 2) = (ε * a) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp

end PolarText

end Chapter04

/-! ## Chapter 8, Appendix: uniform continuity -/

namespace Chapter08

open Set Chapter06

/-- Appendix, Problem 1(b), in full: `sin(1/x)` is continuous at every point of
`(0, 1]` and bounded there, but is not uniformly continuous on `(0, 1]`. -/
theorem appendix_problem1_b :
    (∀ a ∈ Ioc (0 : ℝ) 1, ContinuousAtPoint (fun x => Real.sin (1 / x)) a) ∧
      (∀ x, |Real.sin (1 / x)| ≤ 1) ∧
        ¬ UniformlyContinuousOn' (fun x => Real.sin (1 / x)) (Ioc 0 1) :=
  ⟨fun a ha => Bridge.of_continuousAt (by
      have : a ≠ 0 := ne_of_gt ha.1
      fun_prop (disch := assumption)),
    fun x => Real.abs_sin_le_one _, appendix_problem1.2⟩

/-- Appendix, text: although no single `δ` works for `x²` on the whole line,
for every `ε > 0` there is one that works on `[−N, N]`: `x²` is uniformly
continuous on every closed interval. -/
theorem appendix_text_sq_uc (N : ℝ) :
    UniformlyContinuousOn' (fun x => x ^ 2) (Icc (-N) N) := by
  intro ε hε
  have hden : 0 < 2 * |N| + 1 := by positivity
  refine ⟨ε / (2 * |N| + 1), by positivity, fun x hx y hy hxy => ?_⟩
  have hxN : |x| ≤ |N| := abs_le.mpr ⟨le_trans (neg_le_neg (le_abs_self N)) hx.1,
    le_trans hx.2 (le_abs_self N)⟩
  have hyN : |y| ≤ |N| := abs_le.mpr ⟨le_trans (neg_le_neg (le_abs_self N)) hy.1,
    le_trans hy.2 (le_abs_self N)⟩
  have key : |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by
    rw [← abs_mul]; congr 1; ring
  have hsum : |x + y| ≤ 2 * |N| := le_trans (abs_add_le x y) (by linarith)
  show |x ^ 2 - y ^ 2| < ε
  calc |x ^ 2 - y ^ 2| = |x - y| * |x + y| := key
    _ ≤ |x - y| * (2 * |N| + 1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
    _ < ε / (2 * |N| + 1) * (2 * |N| + 1) := by
        exact mul_lt_mul_of_pos_right hxy hden
    _ = ε := by field_simp

end Chapter08

/-! ## Chapter 11, Appendix: the worked example and the `x⁴` warning -/

namespace Chapter11
namespace Appendix

open Set Chapter09 Chapter10

/-- The worked example `f(x) = 1/(1 + x²)`, third region: `f` is also convex on
`(−∞, −1/√3)` (`Chapter11Appendix` has the other two regions). -/
theorem example_convex_left : ConvexOnI (fun x => 1 / (1 + x ^ 2)) (Iio (-(1 / √3))) := by
  refine theorem2 ordConnected_Iio (fun x _ => example_deriv x) ?_
  refine strictMonoOn_of_deriv_pos ordConnected_Iio (fun x _ => example_deriv2 x) (fun x hx => ?_)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have hx' : x < -(1 / √3) := hx
  rw [lt_neg, div_lt_iff₀ hs] at hx'
  have h1 : 1 < 3 * x ^ 2 := by nlinarith
  positivity

/-- The worked example: `√(1/3)` and `−√(1/3)` are points of inflection of
`1/(1 + x²)` (convexity changes there). -/
theorem example_inflection :
    pD1_Inflection (fun x => 1 / (1 + x ^ 2)) univ (1 / √3) ∧
      pD1_Inflection (fun x => 1 / (1 + x ^ 2)) univ (-(1 / √3)) := by
  have hs : 0 < 1 / √3 := by positivity
  constructor
  · refine pD1_cv_infl_of (mem_univ _) (show -(1 / √3) < 1 / √3 by linarith)
      (show 1 / √3 < 1 / √3 + 1 by linarith) (Or.inr ⟨example_concave, ?_⟩)
    exact pD1_cv_convex_sub example_convex (fun y hy => hy.1)
  · refine pD1_cv_infl_of (mem_univ _) (show -(1 / √3) - 1 < -(1 / √3) by linarith)
      (show -(1 / √3) < 1 / √3 by linarith) (Or.inl ⟨?_, example_concave⟩)
    exact pD1_cv_convex_sub example_convex_left (fun y hy => hy.2)

/-- The text's warning: `f''(a) = 0` does **not** make `a` a point of
inflection.  For `f(x) = x⁴` the second derivative vanishes at `0`, yet `f` is
convex everywhere, so `0` is not a point of inflection. -/
theorem example_pow4 :
    ConvexOnI (fun x : ℝ => x ^ 4) univ ∧
      HasDerivAtPoint (fun x : ℝ => x ^ 4) 0 0 ∧
        HasDerivAtPoint (fun x : ℝ => 4 * x ^ 3) 0 0 ∧
          ¬ pD1_Inflection (fun x : ℝ => x ^ 4) univ 0 := by
  have hd : ∀ x : ℝ, HasDerivAtPoint (fun x : ℝ => x ^ 4) x (4 * x ^ 3) := fun x =>
    Bridge.of_hasDerivAt ((hasDerivAt_pow 4 x).congr_deriv (by push_cast; ring))
  have hd2 : ∀ x : ℝ, HasDerivAtPoint (fun x : ℝ => 4 * x ^ 3) x (12 * x ^ 2) := fun x =>
    Bridge.of_hasDerivAt (((hasDerivAt_pow 3 x).const_mul 4).congr_deriv (by push_cast; ring))
  have hconv : ConvexOnI (fun x : ℝ => x ^ 4) univ := by
    refine theorem2 ordConnected_univ (fun x _ => hd x) (fun u _ v _ huv => ?_)
    show 4 * u ^ 3 < 4 * v ^ 3
    have hne : (0 : ℝ) < (u - v) ^ 2 := by
      have : u - v ≠ 0 := sub_ne_zero.mpr huv.ne
      positivity
    have hq : 0 < u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_nonneg (u + v), hne]
    nlinarith [mul_pos (sub_pos.mpr huv) hq]
  refine ⟨hconv, by simpa using hd 0, by simpa using hd2 0, ?_⟩
  exact pD1_cv_not_infl (x := (0 : ℝ)) (p := -1) (q := 1) ⟨by norm_num, by norm_num⟩
    (subset_univ _) (Or.inl hconv)

end Appendix
end Chapter11

/-! ## Chapter 12, Appendix: the limit rules and the two definitions of `c′` -/

namespace Chapter12
namespace Appendix

open Chapter05 Chapter09

/-- Appendix, text: `lim_{t→a} (c + d) = lim c + lim d`. -/
theorem curve_limit_add {c d : Curve} {a : ℝ} {l m : ℝ × ℝ} (hc : CurveApproaches c a l)
    (hd : CurveApproaches d a m) : CurveApproaches (add c d) a (l + m) := by
  rw [problem10] at hc hd ⊢
  exact ⟨theorem2_add hc.1 hd.1, theorem2_add hc.2 hd.2⟩

/-- Appendix, text: `lim_{t→a} (α · c) = (lim α) · (lim c)`. -/
theorem curve_limit_smul {α : ℝ → ℝ} {c : Curve} {a k : ℝ} {l : ℝ × ℝ}
    (hα : ApproachesLimit α a k) (hc : CurveApproaches c a l) :
    CurveApproaches (smul α c) a (k • l) := by
  rw [problem10] at hc ⊢
  exact ⟨theorem2_mul hα hc.1, theorem2_mul hα hc.2⟩

/-- The difference-quotient curve `h ↦ (1/h) · [c(a + h) − c(a)]`. -/
noncomputable def diffQuot (c : Curve) (a : ℝ) : Curve :=
  ⟨fun h => (c.u (a + h) - c.u a) / h, fun h => (c.v (a + h) - c.v a) / h⟩

/-- Appendix, text: the two definitions of `c′(a)` agree — the componentwise
derivative `(u′(a), v′(a))` is exactly the limit of `(1/h) · [c(a+h) − c(a)]`
in the sense of Problem 10. -/
theorem curve_deriv_iff (c : Curve) (a : ℝ) (d : ℝ × ℝ) :
    HasCurveDeriv c a d ↔ CurveApproaches (diffQuot c a) 0 d :=
  (problem10 (diffQuot c a) 0 d).symm

end Appendix
end Chapter12

/-! ## Chapter 13, Appendix: the opening inequality -/

namespace Chapter13

open Set

/-- Appendix, the opening inequality: for any partition `P` of `[a, b]` and any
choice `xᵢ ∈ [tᵢ₋₁, tᵢ]`,
`L(f, P) ≤ ∑ f(xᵢ)(tᵢ − tᵢ₋₁) ≤ U(f, P)`. -/
theorem appendix_riemann_bounds {f : ℝ → ℝ} {a b : ℝ} (hbdd : BddOn f a b)
    {P : Finset ℝ} (hP : IsPartition P a b) (τ : ℝ → ℝ → ℝ)
    (hτ : ∀ x y, x ≤ y → τ x y ∈ Icc x y) :
    lowerSum f P ≤ chainSum (fun x y => f (τ x y) * (y - x)) (pts P) ∧
      chainSum (fun x y => f (τ x y) * (y - x)) (pts P) ≤ upperSum f P := by
  constructor
  · exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (infOn_le hbdd hx hy (hτ x y hxy.le)) (by linarith)) _ (pts_pairwise P) (pts_sub hP)
  · exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (le_supOn hbdd hx hy (hτ x y hxy.le)) (by linarith)) _ (pts_pairwise P) (pts_sub hP)

end Chapter13

end Spivak
