/-
# Spivak, *Calculus*, Chapter 4: answers pinned down

A back-matter cross-check against Spivak's "Answers to Selected Problems"
(3rd ed., pp. 614) turned up one answered part of Chapter 4 whose *value* was
not actually pinned down by the existing formalization:

* Problem 4(i): Spivak's answer is "a square with vertices `(1,0)`, `(0,1)`,
  `(−1,0)` and `(0,−1)`".  `Chapter04ProblemsB.problem4_i` describes the set
  `|x| + |y| = 1` by the equations of its four edges, but never says that the
  set *is* that square.  `problem4_i_square` states exactly that: the set is
  the union of the four closed segments joining consecutive vertices.
-/
import SpivakCalculus.Chapter04ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter04

open Set

/-- Problem 4(i): `{(x, y) : |x| + |y| = 1}` is the square with vertices
`(1,0)`, `(0,1)`, `(−1,0)`, `(0,−1)`, i.e. the union of the four closed
segments joining consecutive vertices. -/
theorem problem4_i_square :
    {p : ℝ × ℝ | |p.1| + |p.2| = 1} =
      segment ℝ (1, 0) (0, 1) ∪ segment ℝ (0, 1) (-1, 0) ∪
        segment ℝ (-1, 0) (0, -1) ∪ segment ℝ (0, -1) (1, 0) := by
  have seg : ∀ u v : ℝ × ℝ, segment ℝ u v =
      {p : ℝ × ℝ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = (1 - t) • u + t • v} := by
    intro u v
    ext p
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨b, hb, by linarith, by rw [show (1:ℝ) - b = a by linarith]⟩
    · rintro ⟨t, ht0, ht1, rfl⟩
      exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  ext p
  obtain ⟨x, y⟩ := p
  simp only [mem_setOf_eq, mem_union, seg, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Prod.mk.injEq]
  constructor
  · intro h
    rcases le_or_gt 0 x with hx | hx
    · rcases le_or_gt 0 y with hy | hy
      · -- first quadrant: the segment from `(1,0)` to `(0,1)`
        rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
        exact Or.inl (Or.inl (Or.inl ⟨y, hy, by linarith, by constructor <;> ring_nf <;> linarith⟩))
      · -- fourth quadrant: the segment from `(0,−1)` to `(1,0)`
        rw [abs_of_nonneg hx, abs_of_neg hy] at h
        exact Or.inr ⟨x, hx, by linarith, by constructor <;> ring_nf <;> linarith⟩
    · rcases le_or_gt 0 y with hy | hy
      · -- second quadrant: the segment from `(0,1)` to `(−1,0)`
        rw [abs_of_neg hx, abs_of_nonneg hy] at h
        exact Or.inl (Or.inl (Or.inr ⟨-x, by linarith, by linarith,
          by constructor <;> ring_nf <;> linarith⟩))
      · -- third quadrant: the segment from `(−1,0)` to `(0,−1)`
        rw [abs_of_neg hx, abs_of_neg hy] at h
        exact Or.inl (Or.inr ⟨-y, by linarith, by linarith,
          by constructor <;> ring_nf <;> linarith⟩)
  · rintro (((⟨t, ht0, ht1, hx, hy⟩ | ⟨t, ht0, ht1, hx, hy⟩) | ⟨t, ht0, ht1, hx, hy⟩) |
      ⟨t, ht0, ht1, hx, hy⟩) <;> subst hx <;> subst hy <;> ring_nf
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

end Chapter04
end Spivak
