/-
# Spivak, *Calculus*, Chapter 6: audit against the printed book

Additions found necessary when the Chapter 6 formalization (`Chapter06.lean`,
`Chapter06Problems.lean`, `Chapter06ProblemsB.lean`) was checked problem by
problem against the page images of the book (pp. 113–119):

* **Continuity on `[a, b]`.**  Spivak's definition (p. 116) asks for continuity at
  every point of `(a, b)` and only *one-sided* continuity at the end points:
  `lim_{x→a⁺} f(x) = f(a)` and `lim_{x→b⁻} f(x) = f(b)`.  The formalization's
  `Chapter07.ContinuousOnIcc` asks for two-sided continuity at every point of
  `[a, b]`, which is stronger.  Here is Spivak's notion, `ContinuousOnIccS`, with
  the fact that it is implied by `ContinuousOnIcc` (`continuousOnIccS_of`) and —
  the content of Problem 13(a) in Spivak's sense — that a function continuous on
  `[a, b]` in Spivak's sense agrees on `[a, b]` with a function continuous
  everywhere (`problem13_a_spivak`, `continuousOnIcc_of_S`).  This is what lets
  every theorem stated with `ContinuousOnIcc` be applied to Spivak's hypothesis
  (see `Chapter07Audit.lean`).
* 14(b): the pasted function is continuous on `[a, c]` *in Spivak's sense*,
  including the one-sided conditions at `a` and `c` (the existing `problem14_b`
  only treats the points of `(a, c)`).
* 15(a), (b): the "similarly, if `f(a) < 0`" halves.
-/
import SpivakCalculus.Chapter06ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter06

open Chapter05 Set

/-- Spivak's definition (p. 116): `f` is **continuous on `[a, b]`** if it is
continuous at every `x ∈ (a, b)`, `lim_{x→a⁺} f(x) = f(a)` and
`lim_{x→b⁻} f(x) = f(b)`. -/
def ContinuousOnIccS (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Ioo a b, ContinuousAtPoint f x) ∧ ApproachesAbove f a (f a) ∧ ApproachesBelow f b (f b)

/-- Continuity at a point gives continuity from the right there. -/
theorem above_of_cont {f : ℝ → ℝ} {a : ℝ} (h : ContinuousAtPoint f a) :
    ApproachesAbove f a (f a) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_pos h1]; exact h2)⟩

/-- Continuity at a point gives continuity from the left there. -/
theorem below_of_cont {f : ℝ → ℝ} {a : ℝ} (h : ContinuousAtPoint f a) :
    ApproachesBelow f a (f a) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_sub_comm, abs_of_pos h1]; exact h2)⟩

/-- The formalization's `ContinuousOnIcc` (two-sided continuity at every point of
`[a, b]`) implies Spivak's continuity on `[a, b]`. -/
theorem continuousOnIccS_of {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : Chapter07.ContinuousOnIcc f a b) : ContinuousOnIccS f a b :=
  ⟨fun x hx => h x ⟨hx.1.le, hx.2.le⟩, above_of_cont (h a ⟨le_rfl, hab⟩),
    below_of_cont (h b ⟨hab, le_rfl⟩)⟩

/-- Problem 13(a), with Spivak's definition of continuity on `[a, b]`: a function
continuous on `[a, b]` agrees on `[a, b]` with a function continuous on all of `ℝ`
(namely `x ↦ f(max(a, min(x, b)))`, constant on `(−∞, a]` and on `[b, ∞)`). -/
theorem problem13_a_spivak {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ g : ℝ → ℝ, (∀ x, ContinuousAtPoint g x) ∧ ∀ x ∈ Icc a b, g x = f x := by
  have c_in : ∀ x, a ≤ x → x ≤ b → max a (min x b) = x := fun x h1 h2 => by
    rw [min_eq_left h2, max_eq_right h1]
  have c_lo : ∀ x, x ≤ a → max a (min x b) = a := fun x h =>
    max_eq_left ((min_le_left _ _).trans h)
  have c_hi : ∀ x, b ≤ x → max a (min x b) = b := fun x h => by
    rw [min_eq_right h, max_eq_right hab]
  refine ⟨fun x => f (max a (min x b)), fun x₀ => ?_, fun x hx => by
    show f (max a (min x b)) = f x
    rw [c_in x hx.1 hx.2]⟩
  rcases eq_or_lt_of_le hab with hab' | hab'
  · -- `a = b`: the extension is constant
    rw [← hab']
    refine cont_of_loc_const one_pos (fun x _ => ?_)
    show f (max a (min x a)) = f (max a (min x₀ a))
    rw [max_eq_left (min_le_right x a), max_eq_left (min_le_right x₀ a)]
  rcases lt_or_ge x₀ a with h0 | h0
  · -- to the left of `a` the extension is constant
    refine cont_of_loc_const (δ := a - x₀) (by linarith) (fun x hx => ?_)
    have := abs_lt.mp hx
    show f (max a (min x b)) = f (max a (min x₀ b))
    rw [c_lo x (by linarith), c_lo x₀ h0.le]
  rcases lt_or_ge b x₀ with h1 | h1
  · -- to the right of `b` the extension is constant
    refine cont_of_loc_const (δ := x₀ - b) (by linarith) (fun x hx => ?_)
    have := abs_lt.mp hx
    show f (max a (min x b)) = f (max a (min x₀ b))
    rw [c_hi x (by linarith), c_hi x₀ h1.le]
  rcases eq_or_lt_of_le h0 with heq | h0'
  · -- at `a`: constant on the left, `f` (continuous from the right) on the right
    rw [← heq]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hf.2.1 ε hε
    refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x hx => ?_⟩
    have hx1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
    have hx2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
    show |f (max a (min x b)) - f (max a (min a b))| < ε
    rw [c_lo a le_rfl]
    rcases le_or_gt x a with hxa | hxa
    · rw [c_lo x hxa, sub_self, abs_zero]; exact hε
    · rw [c_in x hxa.le (by linarith)]
      exact hd x (by linarith) (by linarith [hx1.2])
  rcases eq_or_lt_of_le h1 with heq | h1'
  · -- at `b`: `f` (continuous from the left) on the left, constant on the right
    rw [heq]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hf.2.2 ε hε
    refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x hx => ?_⟩
    have hx1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
    have hx2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
    show |f (max a (min x b)) - f (max a (min b b))| < ε
    rw [c_hi b le_rfl]
    rcases le_or_gt b x with hxb | hxb
    · rw [c_hi x hxb, sub_self, abs_zero]; exact hε
    · rw [c_in x (by linarith) hxb.le]
      exact hd x (by linarith) (by linarith [hx1.1])
  · -- inside `(a, b)` the extension is `f`
    refine cont_of_loc (δ := min (x₀ - a) (b - x₀)) (lt_min (by linarith) (by linarith))
      (hf.1 x₀ ⟨h0', h1'⟩) (fun x hx => ?_)
    have := abs_lt.mp hx
    have := min_le_left (x₀ - a) (b - x₀)
    have := min_le_right (x₀ - a) (b - x₀)
    show f (max a (min x b)) = f x
    rw [c_in x (by linarith) (by linarith)]

/-- Consequently a function continuous on `[a, b]` in Spivak's sense agrees on
`[a, b]` with one satisfying the formalization's `ContinuousOnIcc`. -/
theorem continuousOnIcc_of_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b ∧ ∀ x ∈ Icc a b, g x = f x := by
  obtain ⟨g, hg, hgf⟩ := problem13_a_spivak hab hf
  exact ⟨g, fun x _ => hg x, hgf⟩

/-- Problem 14(b), with Spivak's definition: if `g` is continuous on `[a, b]`, `h`
is continuous on `[b, c]` and `g(b) = h(b)`, then the function equal to `g` on
`[a, b]` and to `h` on `[b, c]` is continuous on `[a, c]` — at the points of
`(a, c)`, and from the right at `a` and from the left at `c`. -/
theorem problem14_b_spivak {g h : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hg : ContinuousOnIccS g a b) (hh : ContinuousOnIccS h b c) (hb : g b = h b) :
    ContinuousOnIccS (fun x => if b ≤ x then h x else g x) a c := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rcases lt_trichotomy x b with hxb | hxb | hxb
    · refine cont_of_loc (δ := min (x - a) (b - x)) (lt_min (by linarith [hx.1]) (by linarith))
        (hg.1 x ⟨hx.1, hxb⟩) (fun y hy => ?_)
      have := abs_lt.mp hy
      have := min_le_right (x - a) (b - x)
      show (if b ≤ y then h y else g y) = g y
      rw [if_neg (by intro h'; linarith)]
    · rw [hxb]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hd₁⟩ := hg.2.2 ε hε
      obtain ⟨δ₂, hδ₂, hd₂⟩ := hh.2.1 ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
      have hy1 := abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))
      have hy2 := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))
      show |(if b ≤ y then h y else g y) - (if b ≤ b then h b else g b)| < ε
      rw [if_pos le_rfl]
      rcases le_or_gt b y with hyb | hyb
      · rw [if_pos hyb]
        rcases eq_or_lt_of_le hyb with hyb' | hyb'
        · rw [← hyb', sub_self, abs_zero]; exact hε
        · exact hd₂ y (by linarith) (by linarith [hy2.2])
      · rw [if_neg (not_le.mpr hyb), ← hb]
        exact hd₁ y (by linarith) (by linarith [hy1.1])
    · refine cont_of_loc (δ := min (x - b) (c - x)) (lt_min (by linarith) (by linarith [hx.2]))
        (hh.1 x ⟨hxb, hx.2⟩) (fun y hy => ?_)
      have := abs_lt.mp hy
      have := min_le_left (x - b) (c - x)
      show (if b ≤ y then h y else g y) = h y
      rw [if_pos (by linarith)]
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hg.2.1 ε hε
    refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x h1 h2 => ?_⟩
    have := min_le_left δ (b - a)
    have := min_le_right δ (b - a)
    show |(if b ≤ x then h x else g x) - (if b ≤ a then h a else g a)| < ε
    rw [if_neg (by intro h'; linarith), if_neg (not_le.mpr hab)]
    exact hd x h1 (by linarith)
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hh.2.2 ε hε
    refine ⟨min δ (c - b), lt_min hδ (by linarith), fun x h1 h2 => ?_⟩
    have := min_le_left δ (c - b)
    have := min_le_right δ (c - b)
    show |(if b ≤ x then h x else g x) - (if b ≤ c then h c else g c)| < ε
    rw [if_pos (by linarith), if_pos hbc.le]
    exact hd x h1 (by linarith)

/-- Problem 15(a), the case `f(a) < 0`: if `lim_{x→a⁺} f(x) = f(a) < 0`, then
`f(x) < 0` for `0 ≤ x − a < δ`. -/
theorem problem15_a_neg {f : ℝ → ℝ} {a : ℝ} (hc : ApproachesAbove f a (f a)) (hneg : f a < 0) :
    ∃ δ > 0, ∀ x, 0 ≤ x - a → x - a < δ → f x < 0 := by
  obtain ⟨δ, hδ, hd⟩ := hc (-f a) (by linarith)
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h1 with h | h
  · rw [show x = a by linarith]; exact hneg
  · linarith [(abs_lt.mp (hd x h h2)).2]

/-- Problem 15(b), the case `f(b) < 0`: if `lim_{x→b⁻} f(x) = f(b) < 0`, then
`f(x) < 0` for `0 ≤ b − x < δ`. -/
theorem problem15_b_neg {f : ℝ → ℝ} {b : ℝ} (hc : ApproachesBelow f b (f b)) (hneg : f b < 0) :
    ∃ δ > 0, ∀ x, 0 ≤ b - x → b - x < δ → f x < 0 := by
  obtain ⟨δ, hδ, hd⟩ := hc (-f b) (by linarith)
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h1 with h | h
  · rw [show x = b by linarith]; exact hneg
  · linarith [(abs_lt.mp (hd x h h2)).2]

end Chapter06
end Spivak
