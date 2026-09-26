/-
# Spivak, *Calculus*, Chapter 25: Problems

All problems of Chapter 25, every part, for Spivak's complex numbers `ℂₛ`
(`SpivakCalculus/Chapter25.lean`): absolute values and arguments (1), solving equations (2),
describing sets in the plane (3: imaginary axis, unit circle, perpendicular bisector,
ellipse/segment/empty set, parabolic region), real/imaginary parts (4), the parallelogram law
(5), reflection in the line `y = x` (6), conjugate roots of real polynomials and the quadratic
factor (7), conjugation in `ℤ[√c]` (8), fourth roots of `i` (9), roots of unity and primitive
roots (10), points on one side of a line (11), and the equilateral triangle (12).
-/
import SpivakCalculus.Chapter25

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter25

open Real SpivakComplex

noncomputable section

/-! ## Helpers -/

theorem ofReal_ne_zero' {a : ℝ} (h : a ≠ 0) : (a : ℂₛ) ≠ 0 := by
  rwa [Ne, ← ofReal_zero, ofReal_inj]

/-- A monic quadratic with roots `r₁, r₂` (given via their sum and product). -/
theorem quad_roots {b c r₁ r₂ : ℂₛ} (hs : r₁ + r₂ = -b) (hp : r₁ * r₂ = c) (x : ℂₛ) :
    x ^ 2 + b * x + c = 0 ↔ x = r₁ ∨ x = r₂ := by
  have : x ^ 2 + b * x + c = (x - r₁) * (x - r₂) := by linear_combination x * hs - hp
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The inverse of `r(cos θ + i sin θ)` is `r⁻¹(cos(−θ) + i sin(−θ))`. -/
theorem isArg_inv {z : ℂₛ} {θ : ℝ} (h : IsArg z θ) : ‖z⁻¹‖ = ‖z‖⁻¹ ∧ IsArg z⁻¹ (-θ) := by
  refine ⟨norm_inv z, ?_⟩
  have hp := norm_pos h.1
  apply isArg_of_polar (inv_pos.mpr hp)
  symm
  apply eq_inv_of_mul_eq_one_right
  have e : z = (‖z‖ : ℂₛ) * cis θ := h.2
  calc z * ((‖z‖⁻¹ : ℝ) * cis (-θ)) = ((‖z‖ : ℂₛ) * cis θ) * ((‖z‖⁻¹ : ℝ) * cis (-θ)) := by
        rw [← e]
    _ = 1 := by rw [mul_polar, mul_inv_cancel₀ hp.ne', add_neg_cancel, cis_zero]; simp

/-! ## Problem 1 -/

/-- Problem 1(i): `|3 + 4i| = 5`, and `arctan(4/3)` is an argument. -/
theorem problem1_i : ‖(⟨3, 4⟩ : ℂₛ)‖ = 5 ∧ IsArg ⟨3, 4⟩ (Real.arctan (4 / 3)) := by
  refine ⟨?_, isArg_arctan (by norm_num)⟩
  rw [norm_def, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Problem 1(ii): `|(3 + 4i)⁻¹| = 1/5`, with argument `−arctan(4/3)`. -/
theorem problem1_ii :
    ‖(⟨3, 4⟩ : ℂₛ)⁻¹‖ = 1 / 5 ∧ IsArg (⟨3, 4⟩ : ℂₛ)⁻¹ (-Real.arctan (4 / 3)) := by
  obtain ⟨h1, h2⟩ := isArg_inv problem1_i.2
  exact ⟨by rw [h1, problem1_i.1]; norm_num, h2⟩

/-- Problem 1(iii): `(1 + i)⁵ = −4 − 4i` has absolute value `4√2` and argument `5π/4`. -/
theorem problem1_iii :
    (⟨1, 1⟩ : ℂₛ) ^ 5 = ⟨-4, -4⟩ ∧ ‖(⟨1, 1⟩ : ℂₛ) ^ 5‖ = 4 * √2 ∧
      IsArg ((⟨1, 1⟩ : ℂₛ) ^ 5) (5 * π / 4) := by
  have hA : IsArg (⟨1, 1⟩ : ℂₛ) (π / 4) := by
    have := isArg_arctan (x := 1) (y := 1) one_pos
    rwa [div_one, Real.arctan_one] at this
  have hn : ‖(⟨1, 1⟩ : ℂₛ)‖ = √2 := by rw [norm_def]; norm_num
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h5 : √2 ^ 5 = 4 * √2 := by
    rw [show √2 ^ 5 = (√2 ^ 2) ^ 2 * √2 by ring, h2]; ring
  refine ⟨by ext <;> simp [pow_succ] <;> norm_num, by rw [norm_pow, hn, h5], ?_⟩
  apply isArg_of_polar (r := √2 ^ 5) (by positivity)
  rw [de_moivre hA 5, hn]; congr 2; push_cast; ring

/-- Problem 1(iv): the seventh roots of `3 + 4i`: `z⁷ = 3 + 4i` iff `z` is one of the seven
numbers `⁷√5 (cos θₖ + i sin θₖ)`, `θₖ = arctan(4/3)/7 + 2kπ/7`; each has absolute value
`5^{1/7}` and argument `θₖ`. -/
theorem problem1_iv (z : ℂₛ) :
    (z ^ 7 = ⟨3, 4⟩ ↔ ∃ k ∈ Finset.range 7, z = rootK 5 (Real.arctan (4 / 3)) 7 k) ∧
    ∀ k : ℕ, ‖rootK 5 (Real.arctan (4 / 3)) 7 k‖ = (5 : ℝ) ^ ((7 : ℕ) : ℝ)⁻¹ ∧
      IsArg (rootK 5 (Real.arctan (4 / 3)) 7 k) (Real.arctan (4 / 3) / 7 + 2 * k * π / 7) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [theorem2_iff problem1_i.2 (by norm_num), problem1_i.1]
  · have hp : (0 : ℝ) < (5 : ℝ) ^ ((7 : ℕ) : ℝ)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
    have e : rootK 5 (Real.arctan (4 / 3)) 7 k =
        (((5 : ℝ) ^ ((7 : ℕ) : ℝ)⁻¹ : ℝ) : ℂₛ) * cis (Real.arctan (4 / 3) / 7 + 2 * k * π / 7) := by
      simp [rootK]
    exact ⟨by rw [e, norm_ofReal_mul_cis hp], isArg_of_polar hp e⟩

/-- Problem 1(v): `|3 + 4i| = 5` is the complex number `5`, with absolute value `5` and
argument `0`. -/
theorem problem1_v : ((‖(⟨3, 4⟩ : ℂₛ)‖ : ℝ) : ℂₛ) = 5 ∧ ‖((5 : ℝ) : ℂₛ)‖ = 5 ∧
    IsArg ((5 : ℝ) : ℂₛ) 0 := by
  refine ⟨by rw [problem1_i.1]; simp, by rw [norm_ofReal]; norm_num, ?_⟩
  exact isArg_of_polar (r := 5) (by norm_num) (by rw [cis_zero, mul_one])

/-! ## Problem 2 -/

/-- Problem 2(i): `x² + ix + 1 = 0` iff `x = ((−1 ± √5)/2) i`. -/
theorem problem2_i (x : ℂₛ) :
    x ^ 2 + I * x + 1 = 0 ↔ x = ⟨0, (-1 + √5) / 2⟩ ∨ x = ⟨0, (-1 - √5) / 2⟩ := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  apply quad_roots
  · ext <;> simp <;> ring
  · ext
    · simp; linear_combination (1 / 4 : ℝ) * h5
    · simp

/-- Problem 2(ii): `x⁴ + x² + 1 = 0` iff `x = (±1 ± √3 i)/2`
(since `x⁴ + x² + 1 = (x² + x + 1)(x² − x + 1)`). -/
theorem problem2_ii (x : ℂₛ) :
    x ^ 4 + x ^ 2 + 1 = 0 ↔ x = ⟨-1 / 2, √3 / 2⟩ ∨ x = ⟨-1 / 2, -(√3 / 2)⟩ ∨
      x = ⟨1 / 2, √3 / 2⟩ ∨ x = ⟨1 / 2, -(√3 / 2)⟩ := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have f : x ^ 4 + x ^ 2 + 1 = (x ^ 2 + 1 * x + 1) * (x ^ 2 + (-1) * x + 1) := by ring
  rw [f, mul_eq_zero, quad_roots (r₁ := ⟨-1 / 2, √3 / 2⟩) (r₂ := ⟨-1 / 2, -(√3 / 2)⟩),
    quad_roots (r₁ := ⟨1 / 2, √3 / 2⟩) (r₂ := ⟨1 / 2, -(√3 / 2)⟩), or_assoc]
  · ext <;> simp <;> ring
  · ext
    · simp; linear_combination (1 / 4 : ℝ) * h3
    · simp; ring
  · ext <;> simp <;> ring
  · ext
    · simp; linear_combination (1 / 4 : ℝ) * h3
    · simp; ring

/-- Problem 2(iii): `x² + 2ix − 1 = (x + i)² = 0` iff `x = −i`. -/
theorem problem2_iii (x : ℂₛ) : x ^ 2 + 2 * I * x - 1 = 0 ↔ x = -I := by
  have := quad_roots (b := 2 * I) (c := -1) (r₁ := -I) (r₂ := -I) (by ring)
    (by linear_combination I_mul_I) x
  rw [or_self] at this
  rw [← this]; constructor <;> intro h <;> linear_combination h

/-- Problem 2(iv): the system `ix − (1 + i)y = 3`, `(2 + i)x + iy = 4` has the unique solution
`x = (7 − 4i)/3`, `y = (1 + 6i)/3`. -/
theorem problem2_iv (x y : ℂₛ) :
    (I * x - (1 + I) * y = 3 ∧ (2 + I) * x + I * y = 4) ↔
      (x = ⟨7 / 3, -4 / 3⟩ ∧ y = ⟨1 / 3, 2⟩) := by
  have hI := I_mul_I
  have ex : (⟨7 / 3, -4 / 3⟩ : ℂₛ) = (7 - 4 * I) / 3 := by
    rw [eq_div_iff (by norm_num)]; ext <;> norm_num
  have ey : (⟨1 / 3, 2⟩ : ℂₛ) = (1 + 6 * I) / 3 := by
    rw [eq_div_iff (by norm_num)]; ext <;> norm_num
  rw [ex, ey]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : 3 * I * x = 4 + 7 * I := by
      linear_combination I * h1 + (1 + I) * h2 - 2 * x * hI
    have e2 : 3 * I * y = -6 + I := by
      linear_combination -(2 + I) * h1 + I * h2 - 2 * y * hI
    constructor
    · linear_combination (-I / 3) * e1 + (x - 7 / 3) * hI
    · linear_combination (-I / 3) * e2 + (y - 1 / 3) * hI
  · rintro ⟨rfl, rfl⟩
    constructor
    · linear_combination (-10 / 3 : ℂₛ) * hI
    · linear_combination (2 / 3 : ℂₛ) * hI

/-- Problem 2(v): `x³ − x² − x − 2 = (x − 2)(x² + x + 1) = 0` iff `x = 2` or
`x = (−1 ± √3 i)/2`. -/
theorem problem2_v (x : ℂₛ) :
    x ^ 3 - x ^ 2 - x - 2 = 0 ↔ x = 2 ∨ x = ⟨-1 / 2, √3 / 2⟩ ∨ x = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have f : x ^ 3 - x ^ 2 - x - 2 = (x - 2) * (x ^ 2 + 1 * x + 1) := by ring
  rw [f, mul_eq_zero, sub_eq_zero,
    quad_roots (r₁ := ⟨-1 / 2, √3 / 2⟩) (r₂ := ⟨-1 / 2, -(√3 / 2)⟩)]
  · ext <;> simp <;> ring
  · ext
    · simp; linear_combination (1 / 4 : ℝ) * h3
    · simp; ring

/-! ## Problem 3 -/

/-- Problem 3(i): `z̄ = −z` iff `z` is purely imaginary (lies on the imaginary axis). -/
theorem problem3_i : {z : ℂₛ | conj z = -z} = {z | z.re = 0} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h; have := congrArg SpivakComplex.re h; simp at this; linarith
  · intro h; ext <;> simp [h]

/-- Problem 3(ii): for `z ≠ 0`, `z̄ = z⁻¹` iff `|z| = 1`: the unit circle.
(`z⁻¹` is only meaningful for `z ≠ 0`; Lean's convention `0⁻¹ = 0` would otherwise add `0`.) -/
theorem problem3_ii : {z : ℂₛ | z ≠ 0 ∧ conj z = z⁻¹} = {z | ‖z‖ = 1} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, h⟩
    have h1 : z * conj z = 1 := by rw [h, mul_inv_cancel₀ hz]
    rw [← theorem1_7] at h1
    have h2 : ‖z‖ ^ 2 = 1 := by
      have := congrArg SpivakComplex.re h1; simpa using this
    nlinarith [norm_nonneg' z]
  · intro h
    have hz : z ≠ 0 := fun h0 => by rw [h0] at h; simp [norm_def] at h
    refine ⟨hz, ?_⟩
    apply eq_inv_of_mul_eq_one_right
    rw [← theorem1_7, h]; simp

theorem norm_eq_norm_iff (u v : ℂₛ) : ‖u‖ = ‖v‖ ↔ ‖u‖ ^ 2 = ‖v‖ ^ 2 :=
  (pow_left_inj₀ (norm_nonneg' u) (norm_nonneg' v) two_ne_zero).symm

/-- Problem 3(iii): for `a ≠ b`, `|z − a| = |z − b|` describes the perpendicular bisector of
the segment from `a` to `b`: the line through `(a + b)/2` perpendicular to `b − a`.
(If `a = b` it is the whole plane.) -/
theorem problem3_iii (a b : ℂₛ) :
    {z : ℂₛ | ‖z - a‖ = ‖z - b‖} =
      {z | (z.re - (a.re + b.re) / 2) * (b.re - a.re) + (z.im - (a.im + b.im) / 2) * (b.im - a.im)
        = 0} ∧
    (a = b → {z : ℂₛ | ‖z - a‖ = ‖z - b‖} = Set.univ) := by
  refine ⟨?_, fun h => by subst h; simp⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  rw [norm_eq_norm_iff, norm_sq_eq, norm_sq_eq]
  simp
  constructor <;> intro h <;> linarith

/-- The unit vector `u = (b − a)/|b − a|` in the direction from `a` to `b ≠ a`. -/
theorem unit_dir {a b : ℂₛ} (hab : a ≠ b) :
    ‖(b - a) / ((‖b - a‖ : ℝ) : ℂₛ)‖ = 1 ∧
      (b - a) / ((‖b - a‖ : ℝ) : ℂₛ) * conj ((b - a) / ((‖b - a‖ : ℝ) : ℂₛ)) = 1 ∧
      (b - a) / ((‖b - a‖ : ℝ) : ℂₛ) * ((‖b - a‖ : ℝ) : ℂₛ) = b - a := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hn := norm_pos hba
  have hu1 := (eq_norm_mul_unit hba).2
  refine ⟨hu1, by rw [← theorem1_7, hu1]; simp, ?_⟩
  field_simp [ofReal_ne_zero' hn.ne']

/-- Rotated coordinates, general form: if `|u| = 1` and `u|b − a| = b − a`, and
`w = ū(z − (a + b)/2)`, then `z = (a + b)/2 + uw`, `|z − a| = |w + e|`, `|z − b| = |w − e|`
with `e = |b − a|/2`. -/
theorem foci_gen {a b u : ℂₛ} (hu : u * conj u = 1) (hu1 : ‖u‖ = 1)
    (hue : u * ((‖b - a‖ : ℝ) : ℂₛ) = b - a) (z w : ℂₛ) (hw : w = conj u * (z - (a + b) / 2)) :
    z = (a + b) / 2 + u * w ∧ ‖z - a‖ = √((w.re + ‖b - a‖ / 2) ^ 2 + w.im ^ 2) ∧
      ‖z - b‖ = √((w.re - ‖b - a‖ / 2) ^ 2 + w.im ^ 2) := by
  have hz : z = (a + b) / 2 + u * w := by
    rw [hw]; linear_combination (-(z - (a + b) / 2)) * hu
  have hue2 : u * ((‖b - a‖ / 2 : ℝ) : ℂₛ) = (b - a) / 2 := by
    rw [ofReal_div, ofReal_ofNat]; linear_combination hue / 2
  have e1 : z - a = u * (w + ((‖b - a‖ / 2 : ℝ) : ℂₛ)) := by
    rw [mul_add, hue2]; linear_combination hz
  have e2 : z - b = u * (w - ((‖b - a‖ / 2 : ℝ) : ℂₛ)) := by
    rw [mul_sub, hue2]; linear_combination hz
  refine ⟨hz, ?_, ?_⟩
  · rw [e1, theorem1_8, hu1, one_mul, norm_def]; simp
  · rw [e2, theorem1_8, hu1, one_mul, norm_def]; simp

/-- Two facts from the plane: the "rotated coordinates" for foci `a ≠ b`.  With
`u = (b − a)/|b − a|`, `m = (a + b)/2`, `w = ū(z − m)` and `e = |b − a|/2`, we have
`|z − a| = |w + e|` and `|z − b| = |w − e|`. -/
theorem foci_coords {a b : ℂₛ} (hab : a ≠ b) (z : ℂₛ) :
    let u := (b - a) / ((‖b - a‖ : ℝ) : ℂₛ)
    let w := conj u * (z - (a + b) / 2)
    ‖z - a‖ = √((w.re + ‖b - a‖ / 2) ^ 2 + w.im ^ 2) ∧
      ‖z - b‖ = √((w.re - ‖b - a‖ / 2) ^ 2 + w.im ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := unit_dir hab
  exact (foci_gen h2 h1 h3 z _ rfl).2
/-- The real-variable ellipse lemma: for `0 ≤ e < A`,
`√((x+e)² + y²) + √((x−e)² + y²) = 2A` iff `x²/A² + y²/(A² − e²) = 1`. -/
theorem ellipse_real {e A x y : ℝ} (he : 0 ≤ e) (hA : e < A) :
    √((x + e) ^ 2 + y ^ 2) + √((x - e) ^ 2 + y ^ 2) = 2 * A ↔
      x ^ 2 / A ^ 2 + y ^ 2 / (A ^ 2 - e ^ 2) = 1 := by
  have hA0 : 0 < A := by linarith
  have hB : 0 < A ^ 2 - e ^ 2 := by nlinarith
  set P := √((x + e) ^ 2 + y ^ 2) with hP
  set Q := √((x - e) ^ 2 + y ^ 2) with hQ
  have hP2 : P ^ 2 = (x + e) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hQ2 : Q ^ 2 = (x - e) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  constructor
  · intro h
    have hdiff : P - Q = 2 * e * x / A := by
      field_simp
      have : (P - Q) * (P + Q) = 4 * e * x := by nlinarith
      rw [h] at this; linarith
    have hPv : P = A + e * x / A := by
      have : P = ((P + Q) + (P - Q)) / 2 := by ring
      rw [this, h, hdiff]; field_simp
    rw [hPv] at hP2
    field_simp
    field_simp at hP2
    nlinarith [hP2]
  · intro h
    have hx : x ^ 2 ≤ A ^ 2 := by
      have h1 : 0 ≤ y ^ 2 / (A ^ 2 - e ^ 2) := div_nonneg (sq_nonneg _) hB.le
      have h2 : x ^ 2 / A ^ 2 ≤ 1 := by linarith
      rwa [div_le_one (by positivity)] at h2
    have hy : y ^ 2 = (A ^ 2 - e ^ 2) * (1 - x ^ 2 / A ^ 2) := by
      field_simp at h ⊢; linarith
    have hxA : |x| ≤ A := abs_le_of_sq_le_sq' hx hA0.le |> fun h => abs_le.mpr h
    have hex : |e * x / A| ≤ e := by
      rw [abs_div, abs_mul, abs_of_nonneg he, abs_of_pos hA0]
      rw [div_le_iff₀ hA0]; exact mul_le_mul_of_nonneg_left hxA he
    have hex' := abs_le.mp hex
    have hPv : P = A + e * x / A := by
      rw [hP, show (x + e) ^ 2 + y ^ 2 = (A + e * x / A) ^ 2 by rw [hy]; field_simp; ring]
      exact Real.sqrt_sq (by linarith)
    have hQv : Q = A - e * x / A := by
      rw [hQ, show (x - e) ^ 2 + y ^ 2 = (A - e * x / A) ^ 2 by rw [hy]; field_simp; ring]
      exact Real.sqrt_sq (by linarith)
    rw [hPv, hQv]; ring

/-- The degenerate case: `√((x+e)² + y²) + √((x−e)² + y²) = 2e` iff `y = 0` and `−e ≤ x ≤ e`. -/
theorem segment_real {e x y : ℝ} (he : 0 ≤ e) :
    √((x + e) ^ 2 + y ^ 2) + √((x - e) ^ 2 + y ^ 2) = 2 * e ↔ y = 0 ∧ -e ≤ x ∧ x ≤ e := by
  have h1 : |x + e| ≤ √((x + e) ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have h2 : |x - e| ≤ √((x - e) ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  constructor
  · intro h
    have a1 := le_abs_self (x + e)
    have a2 := neg_abs_le (x - e)
    have hP : √((x + e) ^ 2 + y ^ 2) = x + e := by
      have := neg_le_abs (x - e); linarith [le_abs_self (x + e)]
    have hxe : -e ≤ x := by
      have := Real.sqrt_nonneg ((x + e) ^ 2 + y ^ 2); linarith
    have hxe' : x ≤ e := by
      have := Real.sqrt_nonneg ((x - e) ^ 2 + y ^ 2)
      have := neg_le_abs (x - e); linarith [le_abs_self (x + e)]
    have hP2 := Real.sq_sqrt (show 0 ≤ (x + e) ^ 2 + y ^ 2 by positivity)
    rw [hP] at hP2
    exact ⟨by nlinarith [sq_nonneg y], hxe, hxe'⟩
  · rintro ⟨rfl, h1, h2⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Problem 3(iv), `c < |a − b|`: the set `|z − a| + |z − b| = c` is empty. -/
theorem problem3_iv_empty {a b : ℂₛ} {c : ℝ} (hc : c < ‖a - b‖) :
    {z : ℂₛ | ‖z - a‖ + ‖z - b‖ = c} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have := theorem1_9 (a - z) (z - b)
  rw [show a - z + (z - b) = a - b by ring, show ‖a - z‖ = ‖z - a‖ by
    rw [show a - z = -(z - a) by ring, SpivakComplex.norm_neg]] at this
  linarith

/-- Problem 3(iv), `c = |a − b|`: the set is the segment from `a` to `b`. -/
theorem problem3_iv_segment (a b : ℂₛ) :
    {z : ℂₛ | ‖z - a‖ + ‖z - b‖ = ‖a - b‖} =
      {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = a + t * (b - a)} := by
  ext z
  simp only [Set.mem_ofPred_eq]
  by_cases hab : a = b
  · subst hab
    have h00 : ‖a - a‖ = 0 := by simp [norm_def]
    rw [h00]
    constructor
    · intro h
      have : ‖z - a‖ = 0 := by linarith [norm_nonneg' (z - a)]
      refine ⟨0, le_refl _, zero_le_one, ?_⟩
      rw [sub_self, mul_zero, add_zero]; exact sub_eq_zero.mp (norm_eq_zero_iff.mp this)
    · rintro ⟨t, -, -, rfl⟩; simp [norm_def]
  · have hn := norm_pos (sub_ne_zero.mpr (Ne.symm hab))
    have hab' : ‖a - b‖ = 2 * (‖b - a‖ / 2) := by
      rw [show a - b = -(b - a) by ring, SpivakComplex.norm_neg]; ring
    obtain ⟨u, hu1, huc, hue⟩ : ∃ u : ℂₛ, ‖u‖ = 1 ∧ u * conj u = 1 ∧
        u * ((‖b - a‖ : ℝ) : ℂₛ) = b - a := ⟨_, unit_dir hab⟩
    obtain ⟨hz, f1, f2⟩ := foci_gen huc hu1 hue z _ rfl
    generalize hw : conj u * (z - (a + b) / 2) = w at hz f1 f2
    rw [f1, f2, hab', segment_real (by linarith)]
    have hb : b = a + u * ((‖b - a‖ : ℝ) : ℂₛ) := by linear_combination -hue
    generalize hN : ‖b - a‖ = N at *
    rw [hb] at hz hw ⊢
    have hN0 : (N : ℂₛ) ≠ 0 := ofReal_ne_zero' hn.ne'
    constructor
    · rintro ⟨hy, h1, h2⟩
      refine ⟨(w.re + N / 2) / N, div_nonneg (by linarith) hn.le, ?_, ?_⟩
      · rw [div_le_one hn]; linarith
      · have hwr : w = (w.re : ℂₛ) := by ext <;> simp [hy]
        rw [hz]
        set r := w.re with hr
        rw [hwr, ofReal_div, ofReal_add, ofReal_div, ofReal_ofNat]
        field_simp
        ring
    · rintro ⟨t, ht0, ht1, rfl⟩
      have hw' : w = ((N * (t - 1 / 2) : ℝ) : ℂₛ) := by
        rw [← hw]; simp only [ofReal_mul, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
        linear_combination ((t : ℂₛ) - 1 / 2) * (N : ℂₛ) * huc
      rw [hw']
      simp only [ofReal_re, ofReal_im]
      exact ⟨trivial, by nlinarith, by nlinarith⟩

/-- Problem 3(iv), `c > |a − b|`, `a ≠ b`: the set is the ellipse with foci `a`, `b` and major
axis `c`: in the coordinates `w = x + iy = ū(z − (a + b)/2)` (`u = (b − a)/|b − a|`),
it is `x²/(c/2)² + y²/((c/2)² − (|b − a|/2)²) = 1`. -/
theorem problem3_iv_ellipse {a b : ℂₛ} (hab : a ≠ b) {c : ℝ} (hc : ‖a - b‖ < c) (z : ℂₛ) :
    let u := (b - a) / ((‖b - a‖ : ℝ) : ℂₛ)
    let w := conj u * (z - (a + b) / 2)
    ‖z - a‖ + ‖z - b‖ = c ↔
      w.re ^ 2 / (c / 2) ^ 2 + w.im ^ 2 / ((c / 2) ^ 2 - (‖b - a‖ / 2) ^ 2) = 1 := by
  intro u w
  obtain ⟨f1, f2⟩ := foci_coords hab z
  have hba : ‖a - b‖ = ‖b - a‖ := by
    rw [show a - b = -(b - a) by ring, SpivakComplex.norm_neg]
  have := ellipse_real (e := ‖b - a‖ / 2) (A := c / 2) (x := w.re) (y := w.im)
    (div_nonneg (norm_nonneg' _) two_pos.le) (by rw [hba] at hc; linarith)
  rw [show 2 * (c / 2) = c by ring] at this
  rw [f1, f2]; exact this

/-- Problem 3(iv), `a = b`: the set is the circle of radius `c/2` about `a`. -/
theorem problem3_iv_circle (a : ℂₛ) (c : ℝ) :
    {z : ℂₛ | ‖z - a‖ + ‖z - a‖ = c} = {z | ‖z - a‖ = c / 2} := by
  ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

/-- Problem 3(v): `|z| < 1 − Re z` iff `y² < 1 − 2x` (`z = x + iy`): the inside of the parabola
`x = (1 − y²)/2` with focus `0` and directrix `x = 1`. -/
theorem problem3_v : {z : ℂₛ | ‖z‖ < 1 - z.re} = {z | z.im ^ 2 < 1 - 2 * z.re} := by
  ext z
  simp only [Set.mem_ofPred_eq, norm_def]
  constructor
  · intro h
    have h0 : 0 < 1 - z.re := lt_of_le_of_lt (Real.sqrt_nonneg _) h
    rw [Real.sqrt_lt' h0] at h
    nlinarith
  · intro h
    have h0 : 0 < 1 - z.re := by nlinarith [sq_nonneg z.im]
    rw [Real.sqrt_lt' h0]
    nlinarith

/-! ## Problem 4 -/

/-- Problem 4: `|z| = |z̄|`, `Re z = (z + z̄)/2`, `Im z = (z − z̄)/2i`. -/
theorem problem4 (z : ℂₛ) :
    ‖z‖ = ‖conj z‖ ∧ (z.re : ℂₛ) = (z + conj z) / 2 ∧ (z.im : ℂₛ) = (z - conj z) / (2 * I) := by
  have hI : (2 * I : ℂₛ) ≠ 0 := fun h => by
    have := congrArg SpivakComplex.im h; norm_num at this
  refine ⟨(norm_conj z).symm, ?_, ?_⟩
  · rw [eq_div_iff (by norm_num)]; ext <;> simp; ring
  · rw [eq_div_iff hI]; ext <;> simp; ring

/-! ## Problem 5 -/

/-- Problem 5: `|z + w|² + |z − w|² = 2(|z|² + |w|²)`. -/
theorem problem5 (z w : ℂₛ) : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, norm_sq_eq]; simp; ring

/-- Problem 5, interpretation: in the parallelogram with vertices `0, z, z + w, w`, the sum of
the squares of the diagonals (from `0` to `z + w` and from `w` to `z`) equals the sum of the
squares of the four sides. -/
theorem problem5_geometric (z w : ℂₛ) :
    ‖(z + w) - 0‖ ^ 2 + ‖z - w‖ ^ 2 =
      ‖z - 0‖ ^ 2 + ‖(z + w) - z‖ ^ 2 + ‖(z + w) - w‖ ^ 2 + ‖w - 0‖ ^ 2 := by
  simp only [sub_zero, add_sub_cancel_left, add_sub_cancel_right]
  rw [problem5]; ring

/-! ## Problem 6 -/

/-- `√i = (1 + i)/√2` and `√(−i) = (1 − i)/√2`. -/
def sqrtI : ℂₛ := ⟨√2 / 2, √2 / 2⟩
def sqrtNegI : ℂₛ := ⟨√2 / 2, -(√2 / 2)⟩

theorem sqrtI_sq : sqrtI ^ 2 = I := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ext
  · simp [sqrtI]
  · simp [sqrtI]; linear_combination (1 / 2 : ℝ) * h2

theorem sqrtNegI_sq : sqrtNegI ^ 2 = -I := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  ext
  · simp [sqrtNegI]
  · simp [sqrtNegI]; linear_combination (-1 / 2 : ℝ) * h2

/-- Problem 6 (hint): multiplication by `√(−i)` takes the line `y = x` into the real axis. -/
theorem problem6_hint (t : ℝ) : (sqrtNegI * ⟨t, t⟩).im = 0 := by
  simp [sqrtNegI]

/-- Problem 6: `√i · (z √(−i))‾ = i z̄ = (y, x)`: it is the reflection of `z = (x, y)` in the
line `y = x` (rotate that line to the real axis, reflect, rotate back).  The map fixes the line
`y = x` pointwise, is an involution, and the segment from `z` to its image is perpendicular to
the line with midpoint on it. -/
theorem problem6 (z : ℂₛ) :
    let σ : ℂₛ → ℂₛ := fun z => sqrtI * conj (z * sqrtNegI)
    σ z = ⟨z.im, z.re⟩ ∧ σ z = I * conj z ∧ σ (σ z) = z ∧ (z.re = z.im → σ z = z) ∧
      ((σ z - z).re + (σ z - z).im = 0) ∧ ((σ z + z) / 2).re = ((σ z + z) / 2).im := by
  intro σ
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hσ : ∀ z : ℂₛ, σ z = ⟨z.im, z.re⟩ := by
    intro z
    ext
    · simp [σ, sqrtI, sqrtNegI]; linear_combination (z.im / 2 : ℝ) * h2
    · simp [σ, sqrtI, sqrtNegI]; linear_combination (z.re / 2 : ℝ) * h2
  refine ⟨hσ z, by rw [hσ]; ext <;> simp, by rw [hσ, hσ], fun h => by rw [hσ]; ext <;> simp [h],
    by rw [hσ]; simp, ?_⟩
  rw [hσ]
  have h2' : (2 : ℂₛ) ≠ 0 := by norm_num
  have : ∀ v : ℂₛ, v / 2 = ⟨v.re / 2, v.im / 2⟩ := by
    intro v; rw [div_eq_iff h2']; ext <;> simp
  rw [this]; simp; ring

/-- Problem 6, other choices of the square roots: if `s² = i` and `r² = −i`, then
`s (z r)‾ = ± i z̄`, the reflection in `y = x` or in `y = −x`. -/
theorem problem6_general {s r : ℂₛ} (hs : s ^ 2 = I) (hr : r ^ 2 = -I) (z : ℂₛ) :
    s * conj (z * r) = I * conj z ∨ s * conj (z * r) = -(I * conj z) := by
  have sq_eq : ∀ {a b : ℂₛ}, a ^ 2 = b ^ 2 → a = b ∨ a = -b := by
    intro a b h
    have : (a - b) * (a + b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hs' := sq_eq (hs.trans sqrtI_sq.symm)
  have hr' := sq_eq (hr.trans sqrtNegI_sq.symm)
  have base : sqrtI * conj (z * sqrtNegI) = I * conj z := (problem6 z).2.1
  rw [theorem1_5] at base ⊢
  rcases hs' with rfl | rfl <;> rcases hr' with rfl | rfl
  · left; exact base
  · right; rw [theorem1_4]; linear_combination -base
  · right; linear_combination -base
  · left; rw [theorem1_4]; linear_combination base

/-! ## Problem 7 -/

/-- The monic polynomial `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀` with real coefficients, evaluated at `z`. -/
def rpoly (n : ℕ) (a : ℕ → ℝ) (z : ℂₛ) : ℂₛ := z ^ n + ∑ k ∈ Finset.range n, (a k : ℂₛ) * z ^ k

/-- Problem 7(a): if the `aₖ` are real and `z` is a root, so is `z̄`. -/
theorem problem7_a (n : ℕ) (a : ℕ → ℝ) {z : ℂₛ} (h : rpoly n a z = 0) : rpoly n a (conj z) = 0 := by
  have := congrArg conjHom h
  simpa [rpoly, map_add, map_sum, map_mul, map_pow, conj_ofReal, conj_zero] using this

/-- Problem 7(a), as stated: if `a + bi` is a root then so is `a − bi`. -/
theorem problem7_a' (n : ℕ) (a : ℕ → ℝ) {x y : ℝ} (h : rpoly n a ⟨x, y⟩ = 0) :
    rpoly n a ⟨x, -y⟩ = 0 :=
  problem7_a n a h

/-- The polynomial of Problem 7 as an element of `ℂₛ[X]`. -/
def cpolyP (n : ℕ) (a : ℕ → ℝ) : Polynomial ℂₛ :=
  Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k : ℂₛ) * Polynomial.X ^ k

theorem cpolyP_eval (n : ℕ) (a : ℕ → ℝ) (z : ℂₛ) : (cpolyP n a).eval z = rpoly n a z := by
  simp [cpolyP, rpoly, Polynomial.eval_finset_sum]

theorem cpolyP_ne_zero (n : ℕ) (a : ℕ → ℝ) : cpolyP n a ≠ 0 := by
  intro h
  have := congrArg (fun p => Polynomial.coeff p n) h
  simp [cpolyP, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this

theorem rpoly_roots_finite (n : ℕ) (a : ℕ → ℝ) : {z : ℂₛ | rpoly n a z = 0}.Finite := by
  apply (Polynomial.finite_setOf_isRoot (cpolyP_ne_zero n a)).subset
  intro z hz
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, cpolyP_eval] at hz ⊢
  exact hz

/-- Problem 7(a), parenthetical remark: the nonreal roots occur in conjugate pairs, so their
number is even. -/
theorem problem7_a_even (n : ℕ) (a : ℕ → ℝ) :
    Even {z : ℂₛ | rpoly n a z = 0 ∧ z.im ≠ 0}.ncard := by
  set U := {z : ℂₛ | rpoly n a z = 0 ∧ 0 < z.im}
  set L := {z : ℂₛ | rpoly n a z = 0 ∧ z.im < 0}
  have hU : U.Finite := (rpoly_roots_finite n a).subset fun z hz => hz.1
  have hL : L.Finite := (rpoly_roots_finite n a).subset fun z hz => hz.1
  have hsplit : {z : ℂₛ | rpoly n a z = 0 ∧ z.im ≠ 0} = U ∪ L := by
    ext z
    simp only [U, L, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, h'⟩
      rcases lt_or_gt_of_ne h' with h'' | h''
      · exact Or.inr ⟨h, h''⟩
      · exact Or.inl ⟨h, h''⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, h'.ne'⟩
      · exact ⟨h, h'.ne⟩
  have hdisj : Disjoint U L := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    linarith
  have hconj : conj '' U = L := by
    ext z
    simp only [U, L, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨problem7_a n a hw, by simp; linarith⟩
    · rintro ⟨hz, hz'⟩
      refine ⟨conj z, ⟨problem7_a n a hz, by simp; linarith⟩, theorem1_1 z⟩
  have hinj : Function.Injective conj := fun x y h => by
    rw [← theorem1_1 x, h, theorem1_1]
  rw [hsplit, Set.ncard_union_eq hdisj hU hL, ← hconj, Set.ncard_image_of_injective _ hinj]
  exact ⟨_, rfl⟩

/-- The real polynomial `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀ ∈ ℝ[X]`. -/
def rpolyP (n : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k

theorem rpolyP_map (n : ℕ) (a : ℕ → ℝ) : (rpolyP n a).map ofRealHom = cpolyP n a := by
  simp [rpolyP, cpolyP, Polynomial.map_sum]

/-- Problem 7(b): if `a + bi` (`b ≠ 0`) is a root, then `zⁿ + ⋯ + a₀` is divisible, in `ℝ[X]`,
by the real quadratic `z² − 2az + (a² + b²)`.  (The book leaves `b ≠ 0` implicit, from the
context of part (a) about nonreal roots; for a real root `a` the square `(z − a)²` need not
divide, e.g. `z` is not divisible by `z²`.) -/
theorem problem7_b (n : ℕ) (a : ℕ → ℝ) {x y : ℝ} (hy : y ≠ 0) (h : rpoly n a ⟨x, y⟩ = 0) :
    (Polynomial.X ^ 2 - Polynomial.C (2 * x) * Polynomial.X + Polynomial.C (x ^ 2 + y ^ 2)) ∣
      rpolyP n a := by
  open Polynomial in
  set z : ℂₛ := ⟨x, y⟩
  have hmon : (X ^ 2 - C (2 * x) * X + C (x ^ 2 + y ^ 2) : ℝ[X]).Monic := by monicity!
  rw [← Polynomial.map_dvd_map ofRealHom ofReal_injective hmon, rpolyP_map]
  have hq : (X ^ 2 - C (2 * x) * X + C (x ^ 2 + y ^ 2) : ℝ[X]).map ofRealHom =
      (X - C z) * (X - C (conj z)) := by
    have e1 : z + conj z = ((2 * x : ℝ) : ℂₛ) := by ext <;> simp [z]; ring
    have e2 : z * conj z = ((x ^ 2 + y ^ 2 : ℝ) : ℂₛ) := by ext <;> simp [z] <;> ring
    rw [show (X - C z) * (X - C (conj z)) = X ^ 2 - C (z + conj z) * X + C (z * conj z) by
      simp only [C_add, C_mul]; ring, e1, e2]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, ofRealHom_apply]
  rw [hq]
  have hz : (cpolyP n a).IsRoot z := by rw [Polynomial.IsRoot, cpolyP_eval]; exact h
  have hz' : (cpolyP n a).IsRoot (conj z) := by
    rw [Polynomial.IsRoot, cpolyP_eval]; exact problem7_a n a h
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hne : conj z - z ≠ 0 := by
    intro h0; have := congrArg SpivakComplex.im h0; simp [z] at this; exact hy (by linarith)
  have hQ' : Q.IsRoot (conj z) := by
    have := hz'
    rw [hQ, Polynomial.IsRoot, Polynomial.eval_mul] at this
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ'
  exact ⟨R, by rw [hQ, hR, mul_assoc]⟩

/-! ## Problem 8

We fix an integer `c` which is not a square and a number `s` with `s² = c` (for `c > 0` this is
`√c`, for `c < 0` it is `i√(−c)`; any choice works).  Numbers `a + b s` are handled with
rational `a, b` (this is needed for `α⁻¹`), which contains Spivak's integer case. -/

section Problem8

variable {c : ℤ} {s : ℂₛ}

/-- A square root `s` of `c` always exists in `ℂₛ` (e.g. `√c`, or `i√(−c)` when `c < 0`). -/
theorem exists_sqrt_int (c : ℤ) : ∃ s : ℂₛ, s ^ 2 = c := exists_pow_eq (c : ℂₛ) two_pos

/-- Uniqueness of the representation `a + b s` with rational `a, b`. -/
theorem rat_form_unique (hs : s ^ 2 = c) (hc : ¬ IsSquare c) {a b a' b' : ℚ}
    (h : (a : ℂₛ) + b * s = a' + b' * s) : a = a' ∧ b = b' := by
  by_cases hb : b = b'
  · subst hb
    refine ⟨?_, rfl⟩
    have : (a : ℂₛ) = a' := by linear_combination h
    exact_mod_cast this
  · exfalso; apply hc
    have hbb : ((b - b' : ℚ) : ℂₛ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
    have hsr : s = (((a' - a) / (b - b') : ℚ) : ℂₛ) := by
      rw [Rat.cast_div, eq_div_iff hbb]; push_cast; linear_combination h
    have e : ((((a' - a) / (b - b')) ^ 2 : ℚ) : ℂₛ) = ((c : ℚ) : ℂₛ) := by
      rw [Rat.cast_pow, ← hsr, hs, Rat.cast_intCast]
    have e' : (((a' - a) / (b - b')) ^ 2 : ℚ) = (c : ℚ) := by exact_mod_cast e
    exact Rat.isSquare_intCast_iff.mp ⟨(a' - a) / (b - b'), by rw [← e']; ring⟩

/-- Problem 8(a): a number can be written `a + b√c` (`a, b` integers) in only one way. -/
theorem problem8_a (hs : s ^ 2 = c) (hc : ¬ IsSquare c) {a b a' b' : ℤ}
    (h : (a : ℂₛ) + b * s = a' + b' * s) : a = a' ∧ b = b' := by
  have h' : ((a : ℚ) : ℂₛ) + ((b : ℚ) : ℂₛ) * s = ((a' : ℚ) : ℂₛ) + ((b' : ℚ) : ℂₛ) * s := by
    simpa only [Rat.cast_intCast] using h
  obtain ⟨h1, h2⟩ := rat_form_unique hs hc h'
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- `α` is of the form `a + b s` with rational `a, b`. -/
def IsForm (s α : ℂₛ) : Prop := ∃ a b : ℚ, α = a + b * s

open Classical in
/-- The conjugate `a + b√c ↦ a − b√c` (well defined by `rat_form_unique`). -/
def qconj (s α : ℂₛ) : ℂₛ :=
  if h : ∃ p : ℚ × ℚ, α = p.1 + p.2 * s then (h.choose.1 : ℂₛ) - h.choose.2 * s else α

theorem qconj_mk (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b : ℚ) :
    qconj s (a + b * s) = a - b * s := by
  have h : ∃ p : ℚ × ℚ, (a : ℂₛ) + b * s = p.1 + p.2 * s := ⟨(a, b), rfl⟩
  rw [qconj, dif_pos h]
  obtain ⟨h1, h2⟩ := rat_form_unique hs hc h.choose_spec
  rw [← h1, ← h2]

theorem qconj_int (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b : ℤ) :
    qconj s (a + b * s) = a - b * s := by
  have := qconj_mk hs hc a b
  simpa only [Rat.cast_intCast] using this

theorem isForm_int (a b : ℤ) : IsForm s (a + b * s) := ⟨a, b, by simp only [Rat.cast_intCast]⟩

theorem isForm_intCast (m : ℤ) : IsForm s m := ⟨m, 0, by simp⟩

theorem qconj_intCast (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (m : ℤ) : qconj s m = m := by
  have := qconj_mk hs hc m 0
  simpa using this

theorem isForm_add {α β : ℂₛ} (hα : IsForm s α) (hβ : IsForm s β) : IsForm s (α + β) := by
  obtain ⟨a, b, rfl⟩ := hα; obtain ⟨a', b', rfl⟩ := hβ
  exact ⟨a + a', b + b', by push_cast; ring⟩

theorem isForm_mul (hs : s ^ 2 = c) {α β : ℂₛ} (hα : IsForm s α) (hβ : IsForm s β) :
    IsForm s (α * β) := by
  obtain ⟨a, b, rfl⟩ := hα; obtain ⟨a', b', rfl⟩ := hβ
  exact ⟨a * a' + b * b' * c, a * b' + a' * b, by
    push_cast; linear_combination ((b : ℂₛ) * b') * hs⟩

theorem qconj_add (hs : s ^ 2 = c) (hc : ¬ IsSquare c) {α β : ℂₛ} (hα : IsForm s α)
    (hβ : IsForm s β) : qconj s (α + β) = qconj s α + qconj s β := by
  obtain ⟨a, b, rfl⟩ := hα; obtain ⟨a', b', rfl⟩ := hβ
  rw [show (a : ℂₛ) + b * s + (a' + b' * s) = ((a + a' : ℚ) : ℂₛ) + ((b + b' : ℚ) : ℂₛ) * s by
    push_cast; ring, qconj_mk hs hc, qconj_mk hs hc, qconj_mk hs hc]
  push_cast; ring

theorem qconj_mul (hs : s ^ 2 = c) (hc : ¬ IsSquare c) {α β : ℂₛ} (hα : IsForm s α)
    (hβ : IsForm s β) : qconj s (α * β) = qconj s α * qconj s β := by
  obtain ⟨a, b, rfl⟩ := hα; obtain ⟨a', b', rfl⟩ := hβ
  rw [show ((a : ℂₛ) + b * s) * (a' + b' * s) =
      ((a * a' + b * b' * c : ℚ) : ℂₛ) + ((a * b' + a' * b : ℚ) : ℂₛ) * s by
    push_cast; linear_combination ((b : ℂₛ) * b') * hs, qconj_mk hs hc, qconj_mk hs hc,
    qconj_mk hs hc]
  push_cast; linear_combination (-((b : ℂₛ) * b')) * hs

theorem s_ne_zero (hs : s ^ 2 = c) (hc : ¬ IsSquare c) : s ≠ 0 := by
  rintro rfl
  apply hc
  have : ((c : ℤ) : ℂₛ) = ((0 : ℤ) : ℂₛ) := by rw [← hs]; simp
  exact ⟨0, by exact_mod_cast this⟩

/-- Problem 8(b): `(ᾱ)‾ = α`. -/
theorem problem8_b_conj_conj (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b : ℤ) :
    qconj s (qconj s (a + b * s)) = a + b * s := by
  rw [qconj_int hs hc, show (a : ℂₛ) - b * s = ((a : ℤ) : ℂₛ) + ((-b : ℤ) : ℂₛ) * s by
    push_cast; ring, qconj_int hs hc]
  push_cast; ring

/-- Problem 8(b): `ᾱ = α` iff `α` is an integer. -/
theorem problem8_b_fixed (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b : ℤ) :
    qconj s (a + b * s) = a + b * s ↔ ∃ m : ℤ, (a : ℂₛ) + b * s = m := by
  rw [qconj_int hs hc]
  constructor
  · intro h
    have h2 : ((2 * b : ℤ) : ℂₛ) * s = 0 := by push_cast; linear_combination -h
    have hb : ((2 * b : ℤ) : ℂₛ) = 0 := (mul_eq_zero.mp h2).resolve_right (s_ne_zero hs hc)
    have hb' : b = 0 := by
      have : (2 * b : ℤ) = 0 := by exact_mod_cast hb
      omega
    exact ⟨a, by rw [hb']; simp⟩
  · rintro ⟨m, hm⟩
    have := problem8_a hs hc (a := a) (b := b) (a' := m) (b' := 0) (by rw [hm]; simp)
    rw [this.2]; simp

/-- Problem 8(b): `(α + β)‾ = ᾱ + β̄`. -/
theorem problem8_b_add (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b a' b' : ℤ) :
    qconj s ((a + b * s) + (a' + b' * s)) = qconj s (a + b * s) + qconj s (a' + b' * s) :=
  qconj_add hs hc (isForm_int a b) (isForm_int a' b')

/-- Problem 8(b): `(−α)‾ = −ᾱ`. -/
theorem problem8_b_neg (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b : ℤ) :
    qconj s (-(a + b * s)) = -qconj s (a + b * s) := by
  rw [show -((a : ℂₛ) + b * s) = ((-a : ℤ) : ℂₛ) + ((-b : ℤ) : ℂₛ) * s by push_cast; ring,
    qconj_int hs hc, qconj_int hs hc]
  push_cast; ring

/-- Problem 8(b): `(α · β)‾ = ᾱ · β̄`. -/
theorem problem8_b_mul (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b a' b' : ℤ) :
    qconj s ((a + b * s) * (a' + b' * s)) = qconj s (a + b * s) * qconj s (a' + b' * s) :=
  qconj_mul hs hc (isForm_int a b) (isForm_int a' b')

/-- Problem 8(b): for `α ≠ 0`, `(α⁻¹)‾ = (ᾱ)⁻¹`.
**Correction to Spivak:** `α⁻¹ = (a − b√c)/(a² − cb²)` is in general only of the form
`a' + b'√c` with *rational* `a', b'`, so the conjugate must be (and here is) taken in that sense;
we also show `α⁻¹` has this form. -/
theorem problem8_b_inv (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (a b : ℤ)
    (hα : (a : ℂₛ) + b * s ≠ 0) :
    IsForm s ((a : ℂₛ) + b * s)⁻¹ ∧ qconj s ((a + b * s)⁻¹) = (qconj s (a + b * s))⁻¹ := by
  have hN : (a ^ 2 - c * b ^ 2 : ℤ) ≠ 0 := by
    intro hN
    by_cases hb : b = 0
    · subst hb
      have : a = 0 := by simpa using hN
      subst this; exact hα (by simp)
    · apply hc
      have e : ((a : ℚ) / b) ^ 2 = (c : ℚ) := by
        have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
        have : ((a ^ 2 - c * b ^ 2 : ℤ) : ℚ) = 0 := by exact_mod_cast hN
        push_cast at this
        field_simp; linarith
      exact Rat.isSquare_intCast_iff.mp ⟨(a : ℚ) / b, by rw [← e]; ring⟩
  have hNc : ((a : ℂₛ) ^ 2 - c * b ^ 2) ≠ 0 := by exact_mod_cast hN
  have key : ((a : ℂₛ) + b * s) * ((a : ℂₛ) - b * s) = (a : ℂₛ) ^ 2 - c * b ^ 2 := by
    linear_combination (-(b : ℂₛ) ^ 2) * hs
  have hinv : ((a : ℂₛ) + b * s)⁻¹ =
      (((a / (a ^ 2 - c * b ^ 2) : ℚ)) : ℂₛ) + (((-b / (a ^ 2 - c * b ^ 2) : ℚ)) : ℂₛ) * s := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    calc _ = ((a : ℂₛ) + b * s) * ((a : ℂₛ) - b * s) / ((a : ℂₛ) ^ 2 - c * b ^ 2) := by ring
      _ = 1 := by rw [key, div_self hNc]
  refine ⟨⟨_, _, hinv⟩, ?_⟩
  rw [hinv, qconj_mk hs hc, qconj_int hs hc]
  symm
  apply inv_eq_of_mul_eq_one_right
  push_cast
  calc _ = ((a : ℂₛ) + b * s) * ((a : ℂₛ) - b * s) / ((a : ℂₛ) ^ 2 - c * b ^ 2) := by ring
    _ = 1 := by rw [key, div_self hNc]

/-- The monic polynomial `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀` with integer coefficients. -/
def zpoly (n : ℕ) (a : ℕ → ℤ) (z : ℂₛ) : ℂₛ := z ^ n + ∑ k ∈ Finset.range n, (a k : ℂₛ) * z ^ k

theorem qconj_pow (hs : s ^ 2 = c) (hc : ¬ IsSquare c) {α : ℂₛ} (hα : IsForm s α) (k : ℕ) :
    IsForm s (α ^ k) ∧ qconj s (α ^ k) = qconj s α ^ k := by
  induction k with
  | zero =>
    have := isForm_intCast (s := s) 1
    refine ⟨by simpa using this, ?_⟩
    have := qconj_intCast hs hc 1
    simpa using this
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨isForm_mul hs ih.1 hα, by rw [qconj_mul hs hc ih.1 hα, ih.2]⟩

theorem qconj_zpoly (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (n : ℕ) (a : ℕ → ℤ) {α : ℂₛ}
    (hα : IsForm s α) : IsForm s (zpoly n a α) ∧ qconj s (zpoly n a α) = zpoly n a (qconj s α) := by
  have hsum : ∀ m : ℕ, IsForm s (∑ k ∈ Finset.range m, (a k : ℂₛ) * α ^ k) ∧
      qconj s (∑ k ∈ Finset.range m, (a k : ℂₛ) * α ^ k) =
        ∑ k ∈ Finset.range m, (a k : ℂₛ) * qconj s α ^ k := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 := isForm_intCast (s := s) 0
      have h0' := qconj_intCast hs hc 0
      simp only [Int.cast_zero] at h0 h0'
      exact ⟨h0, h0'⟩
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have ht := isForm_mul hs (isForm_intCast (a m)) (qconj_pow hs hc hα m).1
      refine ⟨isForm_add ih.1 ht, ?_⟩
      rw [qconj_add hs hc ih.1 ht, ih.2,
        qconj_mul hs hc (isForm_intCast (a m)) (qconj_pow hs hc hα m).1,
        qconj_intCast hs hc, (qconj_pow hs hc hα m).2]
  obtain ⟨p1, p2⟩ := qconj_pow hs hc hα n
  obtain ⟨s1, s2⟩ := hsum n
  exact ⟨isForm_add p1 s1, by rw [zpoly, qconj_add hs hc p1 s1, p2, s2, zpoly]⟩

/-- Problem 8(c): if the `aₖ` are integers and `z = a + b√c` satisfies
`zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀ = 0`, then so does `z̄ = a − b√c`. -/
theorem problem8_c (hs : s ^ 2 = c) (hc : ¬ IsSquare c) (n : ℕ) (a : ℕ → ℤ) (x y : ℤ)
    (h : zpoly n a (x + y * s) = 0) : zpoly n a (x - y * s) = 0 := by
  have := (qconj_zpoly hs hc n a (isForm_int x y)).2
  rw [h, qconj_int hs hc] at this
  rw [← this]
  have := qconj_intCast hs hc 0
  simpa using this

end Problem8

/-! ## Problem 9 -/

/-- Problem 9: the fourth roots of `i` are `cos θₖ + i sin θₖ`, `θₖ = π/8 + kπ/2`, `k = 0,1,2,3`. -/
theorem problem9 (z : ℂₛ) : z ^ 4 = I ↔ ∃ k ∈ Finset.range 4, z = cis (π / 8 + k * π / 2) := by
  have e : ∀ k : ℕ, rootK 1 (π / 2) 4 (k : ℤ) = cis (π / 8 + k * π / 2) := by
    intro k
    rw [rootK, Real.one_rpow, ofReal_one, one_mul]
    congr 1; push_cast; ring
  rw [theorem2_iff isArg_I (by norm_num), norm_I]
  exact exists_congr fun k => and_congr_right fun _ => by rw [e]

/-- Problem 9, second part: the arguments `θₖ = π/8 + kπ/2` (`k < 4`) lie in `[0, 2π)`, the
smallest being `π/8`, and that root is `cos(π/8) + i sin(π/8) = √(2+√2)/2 + i √(2−√2)/2`. -/
theorem problem9_smallest :
    (∀ k : ℕ, k < 4 → IsArg (cis (π / 8 + k * π / 2)) (π / 8 + k * π / 2) ∧
      0 ≤ π / 8 + k * π / 2 ∧ π / 8 + k * π / 2 < 2 * π ∧ π / 8 ≤ π / 8 + k * π / 2) ∧
    cis (π / 8) = ⟨√(2 + √2) / 2, √(2 - √2) / 2⟩ ∧ cis (π / 8) ^ 4 = I := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hπ := Real.pi_pos
    refine ⟨isArg_of_polar one_pos (by rw [ofReal_one, one_mul]), by positivity, by nlinarith,
      by nlinarith⟩
  · ext
    · simp [Real.cos_pi_div_eight]
    · simp [Real.sin_pi_div_eight]
  · rw [problem9]; exact ⟨0, by simp, by simp⟩

/-! ## Problem 10 -/

/-- Problem 10(a): if `ωⁿ = 1` then `(ωᵏ)ⁿ = 1`. -/
theorem problem10_a {n : ℕ} {ω : ℂₛ} (h : ω ^ n = 1) (k : ℕ) : (ω ^ k) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, h, one_pow]

/-- Problem 10(a), for integer `k` as well. -/
theorem problem10_a_int {n : ℕ} {ω : ℂₛ} (h : ω ^ n = 1) (k : ℤ) : (ω ^ k) ^ n = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

/-- Spivak's definition: `ω` is a *primitive* `n`-th root of `1` if `{1, ω, …, ωⁿ⁻¹}` is the set
of all `n`-th roots of `1`. -/
def IsPrimitiveS (n : ℕ) (ω : ℂₛ) : Prop :=
  (fun j : ℕ => ω ^ j) '' (Finset.range n : Set ℕ) = {z | z ^ n = 1}

/-- For `n ≥ 2` Spivak's notion agrees with Mathlib's `IsPrimitiveRoot`. -/
theorem isPrimitiveS_iff {n : ℕ} (hn : 2 ≤ n) (ω : ℂₛ) : IsPrimitiveS n ω ↔ IsPrimitiveRoot ω n := by
  constructor
  · intro h
    have h1 : ω ^ n = 1 := by
      have : ω ^ 1 ∈ (fun j : ℕ => ω ^ j) '' (Finset.range n : Set ℕ) :=
        ⟨1, by simp; omega, rfl⟩
      rw [h] at this; simpa using this
    have hcard : ((fun j : ℕ => ω ^ j) '' (Finset.range n : Set ℕ)).ncard =
        (Finset.range n : Set ℕ).ncard := by
      rw [h, theorem2 one_ne_zero (by omega), Set.ncard_coe_finset, Finset.card_range]
    have hinj := (Set.ncard_image_iff (Finset.finite_toSet _)).mp hcard
    refine IsPrimitiveRoot.mk_of_lt ω (by omega) h1 fun l hl0 hln hl => ?_
    have := hinj (by simp [hln] : l ∈ (Finset.range n : Set ℕ))
      (by simp; omega : 0 ∈ (Finset.range n : Set ℕ)) (by simp [hl])
    omega
  · intro h
    haveI : NeZero n := ⟨by omega⟩
    ext z
    simp only [Set.mem_image, Finset.coe_range, Set.mem_Iio, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, -, rfl⟩; rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    · intro hz
      obtain ⟨i, hi, e⟩ := h.eq_pow_of_pow_eq_one hz
      exact ⟨i, hi, e⟩

/-- A primitive `n`-th root of unity in `ℂₛ`, namely `cos(2π/n) + i sin(2π/n)`. -/
theorem exists_primitive (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (toC.symm (Complex.exp (2 * π * Complex.I / n))) n :=
  (Complex.isPrimitiveRoot_exp n hn).map_of_injective toC.symm.injective

/-- For `n ≥ 2` there are exactly `φ(n)` primitive `n`-th roots of `1`. -/
theorem card_primitiveS {n : ℕ} (hn : 2 ≤ n) : {ω : ℂₛ | IsPrimitiveS n ω}.ncard = n.totient := by
  have : {ω : ℂₛ | IsPrimitiveS n ω} = (primitiveRoots n ℂₛ : Set ℂₛ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    rw [isPrimitiveS_iff hn, mem_primitiveRoots (by omega)]
  rw [this, Set.ncard_coe_finset, (exists_primitive n (by omega)).card_primitiveRoots]

/-- Problem 10(b): there are `2, 2, 4, 6` primitive `n`-th roots of `1` for `n = 3, 4, 5, 9`. -/
theorem problem10_b :
    {ω : ℂₛ | IsPrimitiveS 3 ω}.ncard = 2 ∧ {ω : ℂₛ | IsPrimitiveS 4 ω}.ncard = 2 ∧
      {ω : ℂₛ | IsPrimitiveS 5 ω}.ncard = 4 ∧ {ω : ℂₛ | IsPrimitiveS 9 ω}.ncard = 6 := by
  rw [card_primitiveS (by norm_num), card_primitiveS (by norm_num), card_primitiveS (by norm_num),
    card_primitiveS (by norm_num)]
  decide

/-- Problem 10(c): if `ωⁿ = 1` and `ω ≠ 1` then `∑_{k=0}^{n-1} ωᵏ = 0`. -/
theorem problem10_c {n : ℕ} {ω : ℂₛ} (h : ω ^ n = 1) (h1 : ω ≠ 1) :
    ∑ k ∈ Finset.range n, ω ^ k = 0 := by
  have := geom_sum_mul ω n
  rw [h, sub_self] at this
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h1)

/-! ## Problem 11 -/

theorem im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂₛ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  have := congrArg Complex.im (map_sum toC f s)
  rw [Complex.im_sum] at this
  simp only [toC_im] at this
  exact this

/-- Problem 11(a): if `z₁, …, z_k` (`k ≥ 1`) lie strictly on one side of the line through `0`
in the direction `u ≠ 0` — i.e. `Im(zⱼ/u) > 0` (dividing by `u` rotates the line to the real
axis, the hint's trick) — then `z₁ + ⋯ + z_k ≠ 0`.  (The extracted text's "`= 0`" is a
garbled `≠`.) -/
theorem problem11_a {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℂₛ) {u : ℂₛ}
    (hu : u ≠ 0) (h : ∀ i ∈ s, 0 < (z i / u).im) : ∑ i ∈ s, z i ≠ 0 := by
  intro h0
  have h1 : (∑ i ∈ s, z i / u).im = 0 := by rw [← Finset.sum_div, h0, zero_div]; rfl
  rw [im_sum] at h1
  have := Finset.sum_pos h hs
  linarith

theorem conj_ne_zero {u : ℂₛ} (hu : u ≠ 0) : conj u ≠ 0 := fun h =>
  hu (by rw [← theorem1_1 u, h, conj_zero])

/-- If `z` lies on the positive side of the line through `0` in direction `u`, then `z⁻¹` lies on
the positive side of the line in direction `−ū`. -/
theorem one_side_inv {z u : ℂₛ} (hu : u ≠ 0) (hz : 0 < (z / u).im) : 0 < (z⁻¹ / -conj u).im := by
  set w := z / u with hw
  have hw0 : w ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hz' : z = w * u := by rw [hw, div_mul_cancel₀ _ hu]
  have hcu := conj_ne_zero hu
  have huu : u * conj u = ((‖u‖ ^ 2 : ℝ) : ℂₛ) := (theorem1_7 u).symm
  have hn : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos hu) 2
  have e : z⁻¹ / -conj u = (((‖u‖ ^ 2)⁻¹ : ℝ) : ℂₛ) * -(w⁻¹) := by
    rw [ofReal_inv, ← huu, hz']
    field_simp
  rw [e, ofReal_mul_im, neg_im, inv_im]
  apply mul_pos (inv_pos.mpr hn)
  rw [neg_div, neg_neg]
  exact div_pos hz (normSq_pos hw0)

/-- Problem 11(b): `z₁⁻¹, …, z_k⁻¹` also lie on one side of a straight line through `0`
(the line in direction `−ū`), so `z₁⁻¹ + ⋯ + z_k⁻¹ ≠ 0`. -/
theorem problem11_b {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℂₛ) {u : ℂₛ}
    (hu : u ≠ 0) (h : ∀ i ∈ s, 0 < (z i / u).im) :
    (∀ i ∈ s, 0 < ((z i)⁻¹ / -conj u).im) ∧ ∑ i ∈ s, (z i)⁻¹ ≠ 0 := by
  have side : ∀ i ∈ s, 0 < ((z i)⁻¹ / -conj u).im := fun i hi => one_side_inv hu (h i hi)
  exact ⟨side, problem11_a s hs (fun i => (z i)⁻¹) (neg_ne_zero.mpr (conj_ne_zero hu)) side⟩

/-! ## Problem 12 -/

/-- Problem 12: if `|z₁| = |z₂| = |z₃|` and `z₁ + z₂ + z₃ = 0`, then `z₁, z₂, z₃` are the
vertices of an equilateral triangle: `|z₁ − z₂| = |z₂ − z₃| = |z₃ − z₁|`. -/
theorem problem12 {z₁ z₂ z₃ : ℂₛ} (h12 : ‖z₁‖ = ‖z₂‖) (h23 : ‖z₂‖ = ‖z₃‖)
    (hsum : z₁ + z₂ + z₃ = 0) : ‖z₁ - z₂‖ = ‖z₂ - z₃‖ ∧ ‖z₂ - z₃‖ = ‖z₃ - z₁‖ := by
  have h3 : z₃ = -z₁ - z₂ := by linear_combination hsum
  subst h3
  rw [norm_eq_norm_iff, norm_sq_eq, norm_sq_eq] at h12 h23
  simp only [sub_re, sub_im, neg_re, neg_im] at h23
  constructor <;> rw [norm_eq_norm_iff, norm_sq_eq, norm_sq_eq] <;>
    simp only [sub_re, sub_im, neg_re, neg_im] <;> nlinarith [h12, h23]

/-- Problem 12, hint ("why may we assume `z₁` real?"): for `z₁ ≠ 0` there is `u` with `|u| = 1`
making `u z₁` real and positive, and multiplication by such `u` preserves absolute values,
distances and the condition `z₁ + z₂ + z₃ = 0`. -/
theorem problem12_wlog {z₁ : ℂₛ} (hz : z₁ ≠ 0) :
    ∃ u : ℂₛ, ‖u‖ = 1 ∧ (u * z₁).im = 0 ∧ 0 < (u * z₁).re ∧
      ∀ z w v : ℂₛ, ‖u * z‖ = ‖z‖ ∧ ‖u * z - u * w‖ = ‖z - w‖ ∧
        (u * z + u * w + u * v = 0 ↔ z + w + v = 0) := by
  have hn := norm_pos hz
  have hn' : ((‖z₁‖ : ℝ) : ℂₛ) ≠ 0 := ofReal_ne_zero' hn.ne'
  set u := conj z₁ / ((‖z₁‖ : ℝ) : ℂₛ)
  have e : u * z₁ = ((‖z₁‖ : ℝ) : ℂₛ) := by
    simp only [u]
    rw [div_mul_eq_mul_div, mul_comm (conj z₁), ← theorem1_7, div_eq_iff hn', ← ofReal_mul]
    congr 1; ring
  have hu : ‖u‖ = 1 := by
    simp only [u]
    rw [div_eq_mul_inv, theorem1_8, norm_conj, norm_inv, norm_ofReal, abs_of_pos hn,
      mul_inv_cancel₀ hn.ne']
  have hu0 : u ≠ 0 := fun h => by rw [h] at hu; simp [norm_def] at hu
  refine ⟨u, hu, by rw [e]; simp, by rw [e]; simpa using hn, fun z w v => ⟨?_, ?_, ?_⟩⟩
  · rw [theorem1_8, hu, one_mul]
  · rw [← mul_sub, theorem1_8, hu, one_mul]
  · rw [← mul_add, ← mul_add, mul_eq_zero, or_iff_right hu0]

end
end Chapter25
end Spivak
