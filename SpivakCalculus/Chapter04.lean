/-
# Spivak, *Calculus*, Chapter 4: Graphs

Chapter 4 is largely pictorial.  What is formalizable is the analytic geometry:
the distance formula, equations of lines, the shape of a quadratic graph, and
(Appendix 2) the conic sections.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter04

/-- The distance between two points of the plane. -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem dist2_self (p : ℝ × ℝ) : dist2 p p = 0 := by simp [dist2]

theorem dist2_comm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  simp only [dist2]
  congr 1
  ring

theorem dist2_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

theorem dist2_eq_zero_iff (p q : ℝ × ℝ) : dist2 p q = 0 ↔ p = q := by
  rw [dist2, Real.sqrt_eq_zero']
  constructor
  · intro h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (by nlinarith [h1]) (by nlinarith [h2])
  · rintro rfl
    simp

/-! ## Lines -/

/-- The line through `(x₁,y₁)` and `(x₂,y₂)` with `x₁ ≠ x₂`, in point-slope form. -/
theorem line_through {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    ∃ m c : ℝ, y₁ = m * x₁ + c ∧ y₂ = m * x₂ + c := by
  have hx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨(y₂ - y₁) / (x₂ - x₁), y₁ - (y₂ - y₁) / (x₂ - x₁) * x₁, by ring, ?_⟩
  field_simp
  ring

/-- Two non-vertical lines are parallel (never meet) exactly when their slopes
agree and their intercepts differ. -/
theorem parallel_iff {m₁ c₁ m₂ c₂ : ℝ} :
    (¬ ∃ x : ℝ, m₁ * x + c₁ = m₂ * x + c₂) ↔ (m₁ = m₂ ∧ c₁ ≠ c₂) := by
  constructor
  · intro h
    by_cases hm : m₁ = m₂
    · refine ⟨hm, fun hc => h ⟨0, by rw [hm, hc]⟩⟩
    · exact absurd ⟨(c₂ - c₁) / (m₁ - m₂), by field_simp [sub_ne_zero.mpr hm]; ring⟩ h
  · rintro ⟨rfl, hc⟩ ⟨x, hx⟩
    exact hc (by linarith)

/-! ## Quadratics -/

/-- The graph of `x ↦ ax² + bx + c` with `a > 0` has its minimum at
`x = -b/(2a)`, of value `c - b²/(4a)`. -/
theorem quadratic_min {a b c : ℝ} (ha : 0 < a) (x : ℝ) :
    a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c ≤ a * x ^ 2 + b * x + c := by
  have h : a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c = c - b ^ 2 / (4 * a) := by
    field_simp; ring
  rw [h]
  have key : a * x ^ 2 + b * x + c - (c - b ^ 2 / (4 * a)) = (2 * a * x + b) ^ 2 / (4 * a) := by
    field_simp; ring
  have : 0 ≤ (2 * a * x + b) ^ 2 / (4 * a) := by positivity
  linarith

/-! ## Appendix 2: the conic sections -/

/-- The circle of radius `r ≥ 0` about the origin, the set of points at
distance `r` from `O`, is `x² + y² = r²`. -/
theorem circle_eq (r : ℝ) (p : ℝ × ℝ) :
    dist2 p (0, 0) = r ↔ (0 ≤ r ∧ p.1 ^ 2 + p.2 ^ 2 = r ^ 2) := by
  simp only [dist2]
  constructor
  · intro h
    refine ⟨h ▸ Real.sqrt_nonneg _, ?_⟩
    rw [← h, Real.sq_sqrt (by positivity)]
    simp
  · rintro ⟨hr, h⟩
    rw [show (p.1 - (0:ℝ)) ^ 2 + (p.2 - (0:ℝ)) ^ 2 = r ^ 2 by simpa using h]
    exact Real.sqrt_sq hr

open Set

/-! ## Problem 1: sets on the line -/

theorem problem1_i : {x : ℝ | |x - 3| < 1} = Ioo 2 4 := by
  ext x; simp only [mem_setOf_eq, mem_Ioo, abs_lt]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem problem1_ii : {x : ℝ | |x - 3| ≤ 1} = Icc 2 4 := by
  ext x; simp only [mem_setOf_eq, mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem problem1_iii (a ε : ℝ) : {x : ℝ | |x - a| < ε} = Ioo (a - ε) (a + ε) := by
  ext x; simp only [mem_setOf_eq, mem_Ioo, abs_lt]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem problem1_iv : {x : ℝ | |x ^ 2 - 1| < 1 / 2} =
    Ioo (-√(3 / 2)) (-√(1 / 2)) ∪ Ioo (√(1 / 2)) (√(3 / 2)) := by
  have h3 : √(3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h1 : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have p3 : 0 < √(3 / 2) := by positivity
  have p1 : 0 < √(1 / 2) := by positivity
  ext x
  simp only [mem_setOf_eq, mem_union, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨ha, hb⟩
    have hx2 : 1 / 2 < x ^ 2 := by linarith
    have hx3 : x ^ 2 < 3 / 2 := by linarith
    have ha' : √(1 / 2) < |x| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by norm_num) hx2
    have hb' : |x| < √(3 / 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hx3
    rcases abs_choice x with h | h <;> rw [h] at ha' hb'
    · right; exact ⟨ha', hb'⟩
    · left; constructor <;> linarith
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> constructor <;> nlinarith

/-- (v): `1/(1 + x²) ≥ 1/5` exactly on the **closed** interval `[−2, 2]`.

**Correction to Spivak (answer section):** the answer section (p. 614) gives the
answer to this part as the *open* interval `(−2, 2)`.  Since the inequality is
`≥`, the endpoints `x = ±2` (where `1/(1 + x²) = 1/5`) belong to the set, so the
answer is `[−2, 2]`.  (The answer section also mislabels the parts of Problem 1:
its entry "(iii) `[2, 4]`" is the answer to part (ii), `|x − 3| ≤ 1`.) -/
theorem problem1_v : {x : ℝ | 1 / 5 ≤ 1 / (1 + x ^ 2)} = Icc (-2) 2 := by
  ext x
  simp only [mem_setOf_eq, mem_Icc]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

/-- (vi): `1/(1 + x²) ≤ a` — everything if `a ≥ 1`, nothing if `a ≤ 0`, and
`|x| ≥ √(1/a − 1)` in between. -/
theorem problem1_vi (a : ℝ) :
    (1 ≤ a → {x : ℝ | 1 / (1 + x ^ 2) ≤ a} = univ) ∧
      (a ≤ 0 → {x : ℝ | 1 / (1 + x ^ 2) ≤ a} = ∅) ∧
      (0 < a → a < 1 → {x : ℝ | 1 / (1 + x ^ 2) ≤ a} = {x | √(1 / a - 1) ≤ |x|}) := by
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha0 ha1 => ?_⟩
  · ext x; simp only [mem_setOf_eq, mem_univ, iff_true]
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x]
  · ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
    have : 0 < 1 / (1 + x ^ 2) := by positivity
    linarith
  · ext x; simp only [mem_setOf_eq]
    have hb : 0 ≤ 1 / a - 1 := by rw [sub_nonneg, le_div_iff₀ ha0]; linarith
    rw [div_le_iff₀ (by positivity), ← Real.sqrt_sq_eq_abs]
    constructor
    · intro h
      apply Real.sqrt_le_sqrt
      rw [sub_le_iff_le_add, div_le_iff₀ ha0]; linarith
    · intro h
      have := (Real.sqrt_le_sqrt_iff (sq_nonneg x)).mp h
      rw [sub_le_iff_le_add, div_le_iff₀ ha0] at this; linarith

/-- (vii): `x² + 1 ≥ 2` exactly on `(−∞, −1] ∪ [1, ∞)`.

**Correction to Spivak (answer section):** the answer section (p. 614) prints
`(−∞, 1] ∪ [1, ∞)`, which is all of `ℝ`; the left-hand interval should be
`(−∞, −1]`. -/
theorem problem1_vii : {x : ℝ | 2 ≤ x ^ 2 + 1} = Iic (-1) ∪ Ici 1 := by
  ext x; simp only [mem_setOf_eq, mem_union, mem_Iic, mem_Ici]
  constructor
  · intro h
    by_contra hc; push_neg at hc
    nlinarith [hc.1, hc.2]
  · rintro (h | h) <;> nlinarith

theorem problem1_viii : {x : ℝ | 0 < (x + 1) * (x - 1) * (x - 2)} = Ioo (-1) 1 ∪ Ioi 2 := by
  ext x; simp only [mem_setOf_eq, mem_union, mem_Ioo, mem_Ioi]
  constructor
  · intro h
    by_contra hc; push_neg at hc
    rcases le_or_gt x (-1) with h1 | h1
    · nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ -(x + 1) by linarith)
        (show 0 ≤ 1 - x by linarith)) (show 0 ≤ 2 - x by linarith)]
    rcases le_or_gt x 1 with h2 | h2
    · have := hc.1 h1
      have hx : x = 1 := le_antisymm h2 this
      subst hx; norm_num at h
    · have h3 := hc.2
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ x + 1 by linarith)
        (show 0 ≤ x - 1 by linarith)) (show 0 ≤ 2 - x by linarith)]
  · rintro (⟨h1, h2⟩ | h)
    · nlinarith [mul_pos (mul_pos (show 0 < x + 1 by linarith) (show 0 < 1 - x by linarith))
        (show 0 < 2 - x by linarith)]
    · nlinarith [mul_pos (mul_pos (show 0 < x + 1 by linarith) (show 0 < x - 1 by linarith))
        (show 0 < x - 2 by linarith)]

/-! ## Problem 2: points of an interval -/

theorem problem2_a {b x : ℝ} (hb : 0 < b) (hx : x ∈ Icc 0 b) :
    ∃ t ∈ Icc (0:ℝ) 1, x = t * b :=
  ⟨x / b, ⟨div_nonneg hx.1 hb.le, (div_le_one hb).mpr hx.2⟩, by field_simp⟩

theorem problem2_b {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, x = (1 - t) * a + t * b := by
  have : b - a ≠ 0 := by linarith
  refine ⟨(x - a) / (b - a), ⟨div_nonneg (by linarith [hx.1]) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith [hx.2])⟩, ?_⟩
  field_simp; ring

/-- The midpoint and the point a third of the way. -/
theorem problem2_b_points (a b : ℝ) :
    (1 - 1 / 2) * a + 1 / 2 * b = (a + b) / 2 ∧ (1 - 1 / 3) * a + 1 / 3 * b = (2 * a + b) / 3 :=
  ⟨by ring, by ring⟩

theorem problem2_c {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * a + t * b ∈ Icc a b :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

theorem problem2_d {a b : ℝ} (hab : a < b) (x : ℝ) :
    x ∈ Ioo a b ↔ ∃ t ∈ Ioo (0:ℝ) 1, x = (1 - t) * a + t * b := by
  have : b - a ≠ 0 := by linarith
  constructor
  · intro hx
    refine ⟨(x - a) / (b - a), ⟨div_pos (by linarith [hx.1]) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith [hx.2])⟩, ?_⟩
    field_simp; ring
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-! ## Problem 4: some sets in the plane -/

theorem problem4_iii (x y : ℝ) : |x - 1| = |y - 1| ↔ y = x ∨ y = 2 - x := by
  rw [abs_eq_abs]; constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem problem4_v (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  · rintro ⟨rfl, rfl⟩; norm_num

theorem problem4_vi (x y : ℝ) : x * y = 0 ↔ x = 0 ∨ y = 0 := mul_eq_zero

/-- (vii): a circle of radius `√5` about `(1, 0)`. -/
theorem problem4_vii (x y : ℝ) : x ^ 2 - 2 * x + y ^ 2 = 4 ↔ (x - 1) ^ 2 + y ^ 2 = 5 := by
  constructor <;> intro h <;> linarith

theorem problem4_viii (x y : ℝ) : x ^ 2 = y ^ 2 ↔ y = x ∨ y = -x := by
  rw [sq_eq_sq_iff_eq_or_eq_neg]; constructor <;> rintro (h | h)
  · left; exact h.symm
  · right; linarith
  · left; exact h.symm
  · right; linarith

/-! ## Problems 6–9: lines, perpendicularity, the triangle inequality -/

/-- 6(a): the point-slope form. -/
theorem problem6_a (a b m : ℝ) : (fun x => m * (x - a) + b) a = b := by simp

/-- 6(b): the line through two points. -/
theorem problem6_b {a b c d : ℝ} (h : a ≠ c) :
    (fun x => (d - b) / (c - a) * (x - a) + b) a = b ∧
      (fun x => (d - b) / (c - a) * (x - a) + b) c = d := by
  have : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨by simp, ?_⟩
  simp only
  field_simp; ring

/-- 6(c): the graphs are parallel (disjoint) exactly when the slopes agree and
the intercepts differ. -/
theorem problem6_c {m b m' b' : ℝ} :
    (¬ ∃ x : ℝ, m * x + b = m' * x + b') ↔ (m = m' ∧ b ≠ b') := parallel_iff

/-- 7(a): with `A, B` not both `0`, `Ax + By + C = 0` is a line: vertical if
`B = 0`, otherwise the graph of `x ↦ −(A/B)x − C/B`. -/
theorem problem7_a {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    (B = 0 → {p : ℝ × ℝ | A * p.1 + B * p.2 + C = 0} = {p | p.1 = -C / A}) ∧
      (B ≠ 0 → {p : ℝ × ℝ | A * p.1 + B * p.2 + C = 0} = {p | p.2 = -(A / B) * p.1 - C / B}) := by
  constructor
  · rintro rfl
    have hA : A ≠ 0 := hAB.resolve_right (by simp)
    ext p; simp only [mem_setOf_eq, zero_mul, add_zero]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring
  · intro hB
    ext p; simp only [mem_setOf_eq]
    constructor
    · intro h; field_simp; linarith
    · intro h; rw [h]; field_simp; ring

/-- 7(b): conversely, every line is of this form. -/
theorem problem7_b (m b a : ℝ) :
    {p : ℝ × ℝ | p.2 = m * p.1 + b} = {p | m * p.1 + (-1) * p.2 + b = 0} ∧
      {p : ℝ × ℝ | p.1 = a} = {p | 1 * p.1 + 0 * p.2 + -a = 0} := by
  constructor <;> ext p <;> simp only [mem_setOf_eq] <;> constructor <;> intro h <;> linarith

/-- 8(a): the lines `y = mx` and `y = nx` are perpendicular — the triangle with
vertices `(0,0)`, `(1,m)`, `(1,n)` satisfies Pythagoras — exactly when `mn = −1`. -/
theorem problem8_a (m n : ℝ) :
    (1 - 1) ^ 2 + (m - n) ^ 2 = (1 ^ 2 + m ^ 2) + (1 ^ 2 + n ^ 2) ↔ m * n = -1 := by
  constructor <;> intro h <;> nlinarith

/-- 8(b): the lines `Ax + By + C = 0` and `A'x + B'y + C' = 0` have direction
vectors `(B, −A)` and `(B', −A')`, which are orthogonal iff `AA' + BB' = 0`. -/
theorem problem8_b (A B A' B' : ℝ) : B * B' + (-A) * (-A') = 0 ↔ A * A' + B * B' = 0 := by
  constructor <;> intro h <;> linarith

/-- 9(a) (Minkowski). -/
theorem problem9_a (x₁ x₂ y₁ y₂ : ℝ) :
    √((x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2) ≤ √(x₁ ^ 2 + x₂ ^ 2) + √(y₁ ^ 2 + y₂ ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  have hx := Real.sq_sqrt (show 0 ≤ x₁ ^ 2 + x₂ ^ 2 by positivity)
  have hy := Real.sq_sqrt (show 0 ≤ y₁ ^ 2 + y₂ ^ 2 by positivity)
  -- Schwarz: `x₁y₁ + x₂y₂ ≤ √(x₁² + x₂²)√(y₁² + y₂²)`
  have hs : x₁ * y₁ + x₂ * y₂ ≤ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc x₁ * y₁ + x₂ * y₂ ≤ |x₁ * y₁ + x₂ * y₂| := le_abs_self _
      _ = √((x₁ * y₁ + x₂ * y₂) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)])
  nlinarith

/-- 9(b): the triangle inequality for distances in the plane. -/
theorem problem9_b (p q r : ℝ × ℝ) : dist2 p r ≤ dist2 p q + dist2 q r := by
  have := problem9_a (q.1 - p.1) (q.2 - p.2) (r.1 - q.1) (r.2 - q.2)
  simp only [dist2]
  rw [show (p.1 - r.1) ^ 2 + (p.2 - r.2) ^ 2 =
      ((q.1 - p.1) + (r.1 - q.1)) ^ 2 + ((q.2 - p.2) + (r.2 - q.2)) ^ 2 by ring,
    show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 by ring,
    show (q.1 - r.1) ^ 2 + (q.2 - r.2) ^ 2 = (r.1 - q.1) ^ 2 + (r.2 - q.2) ^ 2 by ring]
  exact this

/-! ## Problems 21–23 -/

/-- 21(a): each point of `y = x²` is equidistant from `(0, 1/4)` and the line
`y = −1/4`. -/
theorem problem21_a (x : ℝ) : dist2 (x, x ^ 2) (0, 1 / 4) = |x ^ 2 - -1 / 4| := by
  simp only [dist2]
  rw [show (x - 0) ^ 2 + (x ^ 2 - 1 / 4) ^ 2 = (x ^ 2 - -1 / 4) ^ 2 by ring]
  exact Real.sqrt_sq_eq_abs _

/-- 21(b): the points equidistant from `(α, β)` and the line `y = γ` (`β ≠ γ`)
form the graph of a quadratic. -/
theorem problem21_b {α β γ : ℝ} (h : β ≠ γ) (x y : ℝ) :
    (x - α) ^ 2 + (y - β) ^ 2 = (y - γ) ^ 2 ↔
      y = ((x - α) ^ 2 + β ^ 2 - γ ^ 2) / (2 * (β - γ)) := by
  have : β - γ ≠ 0 := sub_ne_zero.mpr h
  rw [eq_div_iff (mul_ne_zero two_ne_zero this)]
  constructor <;> intro h' <;> linarith

/-- 22(a): the squared distance from `(c, d)` to `(x, mx)`, and its minimum
`(cm − d)²/(m² + 1)`. -/
theorem problem22_a (c d m x : ℝ) :
    (x - c) ^ 2 + (m * x - d) ^ 2 = x ^ 2 * (m ^ 2 + 1) + x * (-2 * m * d - 2 * c) + d ^ 2 + c ^ 2 ∧
      (c * m - d) ^ 2 / (m ^ 2 + 1) ≤ (x - c) ^ 2 + (m * x - d) ^ 2 := by
  refine ⟨by ring, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((m ^ 2 + 1) * x - (c + m * d))]

/-- 22(b): the distance to `y = mx + b` reduces to (a) by moving `(c, d)` down
by `b`. -/
theorem problem22_b (c d m b x : ℝ) :
    (c * m - (d - b)) ^ 2 / (m ^ 2 + 1) ≤ (x - c) ^ 2 + (m * x + b - d) ^ 2 := by
  have := (problem22_a c (d - b) m x).2
  rw [show m * x - (d - b) = m * x + b - d by ring] at this
  exact this

/-- 23(b): in coordinates rotated by 45°, `(x′/√2)² − (y′/√2)² = 1` is `xy = 1`. -/
theorem problem23_b (x y : ℝ) :
    ((x / √2 + y / √2) / √2) ^ 2 - ((-x / √2 + y / √2) / √2) ^ 2 = 1 ↔ x * y = 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √2 ≠ 0 := by positivity
  rw [show ((x / √2 + y / √2) / √2) ^ 2 - ((-x / √2 + y / √2) / √2) ^ 2 = x * y by
    field_simp; rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, h2]; ring]

/-! ## Appendix 1: vectors -/

section Vectors

/-- Rotation through `θ`. -/
noncomputable def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * Real.cos θ - v.2 * Real.sin θ, v.1 * Real.sin θ + v.2 * Real.cos θ)

/-- Problem 1: a map sending `(1,0)` and `(0,1)` to `(cos θ, sin θ)` and
`(−sin θ, cos θ)` and preserving sums and scalar multiples is `rot θ`. -/
theorem vec_problem1 (θ : ℝ) (R : ℝ × ℝ → ℝ × ℝ) (hadd : ∀ v w, R (v + w) = R v + R w)
    (hsmul : ∀ (a : ℝ) v, R (a • v) = a • R v) (h1 : R (1, 0) = (Real.cos θ, Real.sin θ))
    (h2 : R (0, 1) = (-Real.sin θ, Real.cos θ)) (v : ℝ × ℝ) : R v = rot θ v := by
  have : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  rw [this, hadd, hsmul, hsmul, h1, h2]
  ext <;> simp [rot] <;> ring

/-- The dot product. -/
def dot (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + v.2 * w.2

/-- The norm. -/
noncomputable def norm2 (v : ℝ × ℝ) : ℝ := √(dot v v)

/-- Problem 2(a): the vectors orthogonal to a nonzero `v` are the multiples of
`(−v₂, v₁)`. -/
theorem vec_problem2_a {v : ℝ × ℝ} (hv : v ≠ 0) (w : ℝ × ℝ) :
    dot v w = 0 ↔ ∃ a : ℝ, w = a • (-v.2, v.1) := by
  simp only [dot]
  constructor
  · intro h
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      refine ⟨-w.1 / v.2, Prod.ext ?_ ?_⟩ <;> simp [h1] at h ⊢
      · field_simp
      · rcases h with h | h
        · exact absurd h h2
        · exact h
    · refine ⟨w.2 / v.1, Prod.ext ?_ ?_⟩ <;> simp
      · field_simp; linarith
      · field_simp
  · rintro ⟨a, rfl⟩; simp; ring

theorem vec_problem2_b (v w z : ℝ × ℝ) (a : ℝ) :
    dot v w = dot w v ∧ dot v (w + z) = dot v w + dot v z ∧
      a * dot v w = dot (a • v) w ∧ a * dot v w = dot v (a • w) := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem vec_problem2_c (v : ℝ × ℝ) : 0 ≤ dot v v ∧ (dot v v = 0 ↔ v = 0) := by
  simp only [dot]
  refine ⟨by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2], ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  exact Prod.ext (by show v.1 = 0; nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2])
    (by show v.2 = 0; nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2])

/-- Problem 2(d): the triangle inequality for the norm. -/
theorem vec_problem2_d (v w : ℝ × ℝ) : norm2 (v + w) ≤ norm2 v + norm2 w := by
  have := problem9_a v.1 v.2 w.1 w.2
  simp only [norm2, dot, Prod.fst_add, Prod.snd_add]
  convert this using 2 <;> ring

/-- Problem 2(e): polarization. -/
theorem vec_problem2_e (v w : ℝ × ℝ) :
    dot v w = (norm2 (v + w) ^ 2 - norm2 (v - w) ^ 2) / 4 := by
  simp only [norm2, dot]
  rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)),
    Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Problem 3(a): rotation preserves the dot product. -/
theorem vec_problem3_a (θ : ℝ) (v w : ℝ × ℝ) : dot (rot θ v) (rot θ w) = dot v w := by
  simp only [dot, rot]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (v.1 * w.1 + v.2 * w.2) * this

/-- Problems 3(b) and 7: for `v = r(cos α, sin α)` and `w = s(cos β, sin β)`,
`v · w = rs cos(β − α)` and `det(v, w) = rs sin(β − α)`. -/
def det (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - w.1 * v.2

theorem vec_problem3_b_7 (r s α β : ℝ) :
    dot (r * Real.cos α, r * Real.sin α) (s * Real.cos β, s * Real.sin β) =
        r * s * Real.cos (β - α) ∧
      det (r * Real.cos α, r * Real.sin α) (s * Real.cos β, s * Real.sin β) =
        r * s * Real.sin (β - α) := by
  simp only [dot, det, Real.cos_sub, Real.sin_sub]
  constructor <;> ring

/-- Problem 4: `det(w, v) = −det(v, w)`. -/
theorem vec_problem4 (v w : ℝ × ℝ) : det w v = -det v w := by simp only [det]; ring

/-- Problem 5(a): for `v` along the positive first axis, `det(v, w) = |v| w₂`,
the signed area. -/
theorem vec_problem5_a {a : ℝ} (w : ℝ × ℝ) : det (a, 0) w = a * w.2 := by simp only [det]; ring

/-- Problem 5(b): rotation preserves `det`. -/
theorem vec_problem5_b (θ : ℝ) (v w : ℝ × ℝ) : det (rot θ v) (rot θ w) = det v w := by
  simp only [det, rot]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (v.1 * w.2 - w.1 * v.2) * this

/-- Problem 6: `det` is bilinear. -/
theorem vec_problem6 (v w z : ℝ × ℝ) (a : ℝ) :
    det v (w + z) = det v w + det v z ∧ det (v + w) z = det v z + det w z ∧
      a * det v w = det (a • v) w ∧ a * det v w = det v (a • w) := by
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Problem 1(d): rotating by `−45°` gives the coordinates of Problem 23. -/
theorem vec_problem1_d (x y : ℝ) :
    rot (-(Real.pi / 4)) (x, y) = (x / √2 + y / √2, -x / √2 + y / √2) := by
  simp only [rot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have : √2 ≠ 0 := by positivity
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext <;> simp <;> field_simp <;> rw [h2] <;> ring

end Vectors

/-! ## Appendix 3: polar coordinates -/

/-- Problem 1: the law of cosines. -/
theorem polar_problem1 (r₁ r₂ θ₁ θ₂ : ℝ) :
    (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 + (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2

/-- Problem 4(i): `r = a sin θ` is the circle `x² + y² = ay`. -/
theorem polar_problem4_i (a θ : ℝ) :
    let r := a * Real.sin θ
    (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = a * (r * Real.sin θ) := by
  intro r
  simp only [r]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (a * Real.sin θ) ^ 2 * this

/-- Problem 4(ii): `r = a sec θ` is the vertical line `x = a`. -/
theorem polar_problem4_ii {a θ : ℝ} (h : Real.cos θ ≠ 0) :
    a / Real.cos θ * Real.cos θ = a := by field_simp

/-- Problem 6: a point equidistant from `O` and the line `x = a` (on the near
side) satisfies `a = r(1 + cos θ)`. -/
theorem polar_problem6 {a r θ : ℝ} (h : r = a - r * Real.cos θ) : a = r * (1 + Real.cos θ) := by
  linarith

/-- Problem 7: `r(1 + ε cos θ) = Λ` gives `(1 − ε²)x² + y² = Λ² − 2Λεx`. -/
theorem polar_problem7 {Λ ε r θ : ℝ} (h : r * (1 + ε * Real.cos θ) = Λ) :
    (1 - ε ^ 2) * (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      Λ ^ 2 - 2 * Λ * ε * (r * Real.cos θ) := by
  have hs := Real.sin_sq_add_cos_sq θ
  have : r = Λ - ε * (r * Real.cos θ) := by linarith
  have hr2 : r ^ 2 = (Λ - ε * (r * Real.cos θ)) ^ 2 := by rw [← this]
  linear_combination r ^ 2 * hs + hr2

/-- Problem 8(c): the cardioid `r = 1 − sin θ` satisfies
`(x² + y² + y)² = x² + y²`. -/
theorem polar_problem8_c (θ : ℝ) :
    let r := 1 - Real.sin θ
    ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + r * Real.sin θ) ^ 2 =
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
  intro r
  simp only [r]
  have hs := Real.sin_sq_add_cos_sq θ
  have e : ((1 - Real.sin θ) * Real.cos θ) ^ 2 + ((1 - Real.sin θ) * Real.sin θ) ^ 2 =
      (1 - Real.sin θ) ^ 2 := by linear_combination (1 - Real.sin θ) ^ 2 * hs
  rw [e]; ring

/-- Problem 10(b), (c): the lemniscate `(x² + y²)² = 2a²(x² − y²)` is the set of
points whose distances `d₁, d₂` to `(±a, 0)` have `d₁d₂ = a²`. -/
theorem polar_problem10 (a x y : ℝ) :
    ((x - a) ^ 2 + y ^ 2) * ((x + a) ^ 2 + y ^ 2) = (a ^ 2) ^ 2 ↔
      (x ^ 2 + y ^ 2) ^ 2 = 2 * a ^ 2 * (x ^ 2 - y ^ 2) := by
  constructor <;> intro h <;> nlinarith [h]

theorem polar_problem10_b (a r θ : ℝ) (h : r ^ 2 = 2 * a ^ 2 * Real.cos (2 * θ)) :
    ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) ^ 2 =
      2 * a ^ 2 * ((r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2) := by
  have hs := Real.sin_sq_add_cos_sq θ
  have e1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * hs
  rw [e1, show (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = r ^ 2 * Real.cos (2 * θ) by
    rw [Real.cos_two_mul]; linear_combination (-r ^ 2) * hs, h]
  ring

end Chapter04
end Spivak
