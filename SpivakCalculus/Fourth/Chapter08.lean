/-
# Spivak, *Calculus*, 4th edition, Chapter 8: what is new

Chapter 8 of the 4th edition (pp. 133–146, appendix pp. 144–146) agrees with the
3rd edition's (pp. 131–144) except for cross-references, one typo fix in the proof
of Appendix Theorem 1, and the rewritten **Problem 20** (the Rising Sun Lemma).
In the 3rd edition it asked for `f(x) ≤ f(b)` on `(a, b)`, then `f(a) ≤ f(b)`, then
`f(a) = f(b)`.  The 4th edition says instead: "Clearly, `f(a) ≥ f(b)`"
(`problem20_clearly`);
(a) suppose `f(a) > f(b)`; show that the point where `f` takes on its maximum value
on `[a, b]` must be `a` (`problem20_a`, with the existence of such a point in
`problem20_a_exists`);
(b) show that this leads to a contradiction, so that `f(a) = f(b)` (`problem20_b`,
`problem20_b_false`).

Everything here uses the existing `Spivak.Chapter08.IsShadow`.
-/
import SpivakCalculus.Chapter08Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter08

open Spivak.Chapter06 Spivak.Chapter07 Spivak.Chapter08 Set

/-- **Problem 20, "clearly":** if `a` is not a shadow point and `a < b`, then
`f(a) ≥ f(b)`. -/
theorem problem20_clearly {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ha : ¬ IsShadow f a) :
    f b ≤ f a := by
  by_contra h; push_neg at h; exact ha ⟨b, hab, h⟩

/-- The key step: if `b` is not a shadow point, then a shadow point `y ∈ [x, b]`
cannot be a point where `f` takes on its maximum value on `[x, b]` (a larger value
`f(z)`, `z > y`, would lie either in `[x, b]` or beyond `b`, where `f ≤ f(b)`). -/
theorem shadow_not_max {f : ℝ → ℝ} {x b y : ℝ} (hb : ¬ IsShadow f b)
    (hy : y ∈ Icc x b) (hys : IsShadow f y) (hmax : ∀ z ∈ Icc x b, f z ≤ f y) : False := by
  obtain ⟨z, hz, hfz⟩ := hys
  rcases le_or_gt z b with hzb | hzb
  · linarith [hmax z ⟨by linarith [hy.1], hzb⟩]
  · have : f z ≤ f b := by by_contra h; push_neg at h; exact hb ⟨z, hzb, h⟩
    linarith [hmax b ⟨hy.1.trans hy.2, le_rfl⟩]

/-- **Problem 20(a).** Let `f` be continuous, all points of `(a, b)` shadow points, `a`
and `b` not shadow points, and suppose `f(a) > f(b)`.  Then any point where `f` takes on
its maximum value on `[a, b]` is `a`. -/
theorem problem20_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hsh : ∀ x ∈ Ioo a b, IsShadow f x) (ha : ¬ IsShadow f a) (hb : ¬ IsShadow f b)
    (hgt : f b < f a) {y : ℝ} (hy : y ∈ Icc a b) (hmax : ∀ x ∈ Icc a b, f x ≤ f y) :
    y = a := by
  rcases eq_or_lt_of_le hy.1 with h | h
  · exact h.symm
  rcases eq_or_lt_of_le hy.2 with h' | h'
  · exfalso; rw [h'] at hmax; linarith [hmax a ⟨le_rfl, hab.le⟩]
  · exact (shadow_not_max hb hy (hsh y ⟨h, h'⟩) hmax).elim

/-- **Problem 20(a)**, existence: `f` does take on a maximum value on `[a, b]`
(Theorem 7-3), and under the hypotheses of (a) it is taken on at `a` only. -/
theorem problem20_a_exists {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ∀ x, ContinuousAtPoint f x)
    (hsh : ∀ x ∈ Ioo a b, IsShadow f x) (ha : ¬ IsShadow f a) (hb : ¬ IsShadow f b)
    (hgt : f b < f a) :
    (∀ x ∈ Icc a b, f x ≤ f a) ∧
      ∀ y ∈ Icc a b, (∀ x ∈ Icc a b, f x ≤ f y) → y = a := by
  obtain ⟨y, hy, hmax⟩ := Spivak.Chapter07.theorem3 hab.le (fun x _ => hc x)
  have hya := problem20_a hab hsh ha hb hgt hy hmax
  subst hya
  exact ⟨hmax, fun y hy hm => problem20_a hab hsh ha hb hgt hy hm⟩

/-- **Problem 20(b).** Under the hypotheses of (a), `f(a) > f(b)` is contradictory:
by continuity at `a` there is `x ∈ (a, b)` with `f(x) > f(b)`; the maximum of `f` on
`[x, b]` cannot be at `b` (as `f(x) > f(b)`) nor at a point of `[x, b)`, which is a
shadow point (the argument of (a) on `[x, b]`). -/
theorem problem20_b_false {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ∀ x, ContinuousAtPoint f x)
    (hsh : ∀ x ∈ Ioo a b, IsShadow f x) (ha : ¬ IsShadow f a) (hb : ¬ IsShadow f b)
    (hgt : f b < f a) : False := by
  obtain ⟨δ, hδ, hd⟩ := hc a (f a - f b) (by linarith)
  set x := a + min (δ / 2) ((b - a) / 2)
  have hm1 := min_le_left (δ / 2) ((b - a) / 2)
  have hm2 := min_le_right (δ / 2) ((b - a) / 2)
  have hm0 : 0 < min (δ / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
  have hx1 : a < x := by simp only [x]; linarith
  have hx2 : x < b := by simp only [x]; linarith
  have hfx : f b < f x := by
    have := abs_lt.mp (hd x (by rw [abs_of_pos (by linarith)]; simp only [x]; linarith))
    linarith [this.1]
  obtain ⟨y, hy, hmax⟩ := Spivak.Chapter07.theorem3 hx2.le (fun z _ => hc z)
  rcases eq_or_lt_of_le hy.2 with h' | h'
  · rw [h'] at hmax; linarith [hmax x ⟨le_rfl, hx2.le⟩]
  · exact shadow_not_max hb hy (hsh y ⟨by linarith [hy.1], h'⟩) hmax

/-- **Problem 20(b)**, conclusion: the **Rising Sun Lemma**, `f(a) = f(b)`. -/
theorem problem20_b {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ∀ x, ContinuousAtPoint f x)
    (hsh : ∀ x ∈ Ioo a b, IsShadow f x) (ha : ¬ IsShadow f a) (hb : ¬ IsShadow f b) :
    f a = f b := by
  rcases lt_or_eq_of_le (problem20_clearly hab ha) with h | h
  · exact (problem20_b_false hab hc hsh ha hb h).elim
  · exact h.symm

end Chapter08
end Fourth
end Spivak
