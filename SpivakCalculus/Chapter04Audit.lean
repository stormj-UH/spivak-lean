/-
# Spivak, *Calculus*, Chapter 4: audit against the printed book

Additions found necessary when the Chapter 4 formalization (`Chapter04.lean`,
`Chapter04ProblemsB.lean`) was checked problem by problem against the page
images of the book (pp. 68–89):

* 6(a): the point-slope form really is the line of slope `m` through `(a, b)`,
  equal to `mx + (b − ma)`;
* 9(b): "When does strict inequality hold?" — equality holds exactly when `q`
  lies on the segment from `p` to `r`;
* 22(a), (b): the minimum is *attained*, so the distance from `(c, d)` to the
  graph of `mx` is `|cm − d|/√(m² + 1)`, and to the graph of `mx + b` it is
  `|cm + b − d|/√(m² + 1)` (previously only the lower bound was proved);
* Appendix 3, Problem 6: the actual geometric statement (a point equidistant from
  `O` and the line satisfies `a = r(1 + cos θ)`), not just the final algebra.
-/
import SpivakCalculus.Chapter04ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter04

open Set

/-- Problem 6(a): `f(x) = m(x − a) + b` equals `mx + (b − ma)`, has slope `m`
(the difference quotient between any two points is `m`), and `f(a) = b`. -/
theorem problem6_a' (a b m : ℝ) :
    (fun x => m * (x - a) + b) = (fun x => m * x + (b - m * a)) ∧
      (∀ x y : ℝ, x ≠ y → ((m * (y - a) + b) - (m * (x - a) + b)) / (y - x) = m) ∧
      m * (a - a) + b = b := by
  refine ⟨funext fun x => by ring, fun x y hxy => ?_, by ring⟩
  rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hxy))]; ring

/-- The distance from `p` to `q` is the norm of the vector `q − p`. -/
theorem dist2_eq_norm2 (p q : ℝ × ℝ) : dist2 p q = norm2 (q - p) := by
  simp only [dist2, norm2, dot, Prod.fst_sub, Prod.snd_sub]
  congr 1; ring

/-- Problem 9(b), "when does strict inequality hold?": the triangle inequality
`d(p, r) ≤ d(p, q) + d(q, r)` is an equality exactly when `q` lies on the
segment from `p` to `r`; strict inequality holds for every other `q`. -/
theorem problem9_b_eq (p q r : ℝ × ℝ) :
    dist2 p r = dist2 p q + dist2 q r ↔ ∃ t ∈ Icc (0:ℝ) 1, q = (1 - t) • p + t • r := by
  simp only [dist2_eq_norm2]
  rw [show r - p = (q - p) + (r - q) by abel, vec_problem2_d_eq]
  constructor
  · rintro (h | h | ⟨a, ha, h⟩)
    · refine ⟨0, by norm_num, ?_⟩
      rw [sub_eq_zero] at h; simp [h]
    · refine ⟨1, by norm_num, ?_⟩
      rw [sub_eq_zero] at h; simp [h]
    · have hpos : 0 < 1 + a := by linarith
      set t := 1 / (1 + a) with htdef
      have ht : t * (1 + a) = 1 := by rw [htdef]; field_simp
      refine ⟨t, ⟨by positivity, by rw [htdef, div_le_one hpos]; linarith⟩, ?_⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (-t) * h1 - (q.1 - p.1) * ht
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-t) * h2 - (q.2 - p.2) * ht
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases ht0.lt_or_eq with ht0 | rfl
    · rcases ht1.lt_or_eq with ht1 | rfl
      · right; right
        refine ⟨(1 - t) / t, div_pos (by linarith) ht0, ?_⟩
        refine Prod.ext ?_ ?_ <;>
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
      · right; left; simp
    · left; simp

/-- The distance from `(c, d)` to the point `(x, mx)`. -/
theorem dist_to_line_point (c d m x : ℝ) :
    dist2 (c, d) (x, m * x) = √((x - c) ^ 2 + (m * x - d) ^ 2) := by
  simp only [dist2]; congr 1; ring

/-- Problem 22(a), completed: the minimum of the squared distances
`(x − c)² + (mx − d)²` is attained at `x₀ = (c + md)/(m² + 1)` and equals
`(cm − d)²/(m² + 1)`; hence the distance from `(c, d)` to the graph of
`f(x) = mx` is `|cm − d|/√(m² + 1)` — attained at `(x₀, mx₀)`, and a lower bound
for the distance to every point of the graph. -/
theorem problem22_a_min (c d m : ℝ) :
    ((c + m * d) / (m ^ 2 + 1) - c) ^ 2 + (m * ((c + m * d) / (m ^ 2 + 1)) - d) ^ 2 =
        (c * m - d) ^ 2 / (m ^ 2 + 1) ∧
      dist2 (c, d) ((c + m * d) / (m ^ 2 + 1), m * ((c + m * d) / (m ^ 2 + 1))) =
        |c * m - d| / √(m ^ 2 + 1) ∧
      ∀ x, |c * m - d| / √(m ^ 2 + 1) ≤ dist2 (c, d) (x, m * x) := by
  have hm : 0 < m ^ 2 + 1 := by positivity
  have e : ((c + m * d) / (m ^ 2 + 1) - c) ^ 2 + (m * ((c + m * d) / (m ^ 2 + 1)) - d) ^ 2 =
      (c * m - d) ^ 2 / (m ^ 2 + 1) := by
    field_simp; ring
  have hval : |c * m - d| / √(m ^ 2 + 1) = √((c * m - d) ^ 2 / (m ^ 2 + 1)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  refine ⟨e, ?_, fun x => ?_⟩
  · rw [dist_to_line_point, e, hval]
  · rw [dist_to_line_point, hval]
    exact Real.sqrt_le_sqrt (problem22_a c d m x).2

/-- Problem 22(b): the distance from `(c, d)` to the graph of `f(x) = mx + b` is
`|cm + b − d|/√(m² + 1)`: it is attained (at `x₀ = (c + m(d − b))/(m² + 1)`) and
is a lower bound for the distance to every point of the graph.  (Moving
everything down by `b` reduces this to part (a).) -/
theorem problem22_b_min (c d m b : ℝ) :
    dist2 (c, d) ((c + m * (d - b)) / (m ^ 2 + 1), m * ((c + m * (d - b)) / (m ^ 2 + 1)) + b) =
        |c * m + b - d| / √(m ^ 2 + 1) ∧
      ∀ x, |c * m + b - d| / √(m ^ 2 + 1) ≤ dist2 (c, d) (x, m * x + b) := by
  have shift : ∀ x, dist2 (c, d) (x, m * x + b) = dist2 (c, d - b) (x, m * x) := by
    intro x; simp only [dist2]; congr 1; ring
  have e : c * m + b - d = c * m - (d - b) := by ring
  obtain ⟨-, h2, h3⟩ := problem22_a_min c (d - b) m
  rw [e]
  exact ⟨by rw [shift]; exact h2, fun x => by rw [shift]; exact h3 x⟩

/-- Polar coordinates, Problem 6.  Let `a > 0` and let the point `(x, y)` have
polar coordinates `(r, θ)`, `r ≥ 0`.  If its distance `√(x² + y²)` to `O` equals
its distance `|a − x|` to the vertical line through `(a, 0)` (the line of
Figure 7; the text's label "`y = a`" should read "`x = a`"), then the point is
on the near side of the line, the distance to the line is `a − r cos θ`, and
`a = r(1 + cos θ)`. -/
theorem polar_problem6' {a x y r θ : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hx : x = r * Real.cos θ)
    (hy : y = r * Real.sin θ) (h : √(x ^ 2 + y ^ 2) = |a - x|) :
    |a - x| = a - r * Real.cos θ ∧ a = r * (1 + Real.cos θ) := by
  have e : √(x ^ 2 + y ^ 2) = r := by
    rw [hx, hy, polar_sq, Real.sqrt_sq hr]
  rw [e] at h
  have hxr : x ≤ r := by rw [hx]; nlinarith [Real.cos_le_one θ]
  have hax : 0 ≤ a - x := by
    by_contra hc; rw [not_le] at hc
    rw [abs_of_neg hc] at h; linarith
  rw [abs_of_nonneg hax] at h ⊢
  subst hx
  exact ⟨rfl, by linear_combination -h⟩

end Chapter04
end Spivak
