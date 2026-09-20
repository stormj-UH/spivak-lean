/-
# Spivak, *Calculus*, Chapter 7: Three Hard Theorems

The three theorems about continuous functions on a closed interval:

* **Theorem 1** (intermediate value): a continuous function changing sign on
  `[a,b]` has a zero inside.
* **Theorem 2** (boundedness): a continuous function on `[a,b]` is bounded above.
* **Theorem 3** (extreme value): it attains a maximum.

Spivak states them here and proves them in Chapter 8 from the least upper bound
property.  We do the same: each proof below is Spivak's, run off
`Real.exists_isLUB`, which is exactly his property P13.
-/
import SpivakCalculus.Chapter06

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter07

open Chapter06 Set

/-- Continuity on a closed interval, in Spivak's sense. -/
def ContinuousOnIcc (f : ℝ → ℝ) (a b : ℝ) : Prop := ∀ x ∈ Icc a b, ContinuousAtPoint f x

/-! ## Theorem 1: the intermediate value theorem -/

theorem theorem1 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x, x ∈ Ioo a b ∧ f x = 0 := by
  set A : Set ℝ := {x | x ∈ Icc a b ∧ f x < 0} with hA
  have haA : a ∈ A := ⟨⟨le_refl a, hab.le⟩, ha⟩
  have hne : A.Nonempty := ⟨a, haA⟩
  have hbdd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  obtain ⟨α, hub, hlub⟩ := Real.exists_isLUB hne hbdd
  have hαa : a ≤ α := hub haA
  have hαb : α ≤ b := hlub (fun x hx => hx.1.2)
  have hαmem : α ∈ Icc a b := ⟨hαa, hαb⟩
  have hc := hcont α hαmem
  -- `f α > 0` is impossible: then `α - δ` would be a smaller upper bound
  have hnotpos : ¬ (0 < f α) := by
    intro hpos
    obtain ⟨δ, hδ, hd⟩ := pos_nbhd hc hpos
    have hub' : α - δ ∈ upperBounds A := by
      intro x hx
      by_contra hcon
      push Not at hcon
      have hxα : x ≤ α := hub hx
      have : |x - α| < δ := by rw [abs_lt]; constructor <;> linarith
      exact absurd hx.2 (not_lt.mpr (hd x this).le)
    have := hlub hub'
    linarith
  -- `f α < 0` is impossible: then a point just to the right would be in `A`
  have hnotneg : ¬ (f α < 0) := by
    intro hneg
    obtain ⟨δ, hδ, hd⟩ := neg_nbhd hc hneg
    have hαltb : α < b := by
      rcases lt_or_eq_of_le hαb with h | h
      · exact h
      · rw [h] at hneg; linarith
    set x₀ := min (α + δ / 2) ((α + b) / 2) with hx₀
    have h1 : α < x₀ := by
      rw [hx₀]
      exact lt_min (by linarith) (by linarith)
    have h2 : x₀ < b := by
      rw [hx₀]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h3 : |x₀ - α| < δ := by
      rw [abs_of_pos (by linarith)]
      have : x₀ ≤ α + δ / 2 := by rw [hx₀]; exact min_le_left _ _
      linarith
    have : x₀ ∈ A := ⟨⟨by linarith, h2.le⟩, hd x₀ h3⟩
    have := hub this
    linarith
  have hfα : f α = 0 := le_antisymm (not_lt.mp hnotpos) (not_lt.mp hnotneg)
  refine ⟨α, ⟨?_, ?_⟩, hfα⟩
  · rcases lt_or_eq_of_le hαa with h | h
    · exact h
    · rw [← h] at hfα; linarith
  · rcases lt_or_eq_of_le hαb with h | h
    · exact h
    · rw [h] at hfα; linarith

/-- The general intermediate value theorem: a continuous function takes every
value between `f a` and `f b`. -/
theorem theorem1_general {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOnIcc f a b) (hc : f a < c ∧ c < f b) :
    ∃ x, x ∈ Ioo a b ∧ f x = c := by
  obtain ⟨x, hx, hfx⟩ := theorem1 (f := fun x => f x - c) hab
    (fun y hy => by
      have h := theorem1_add (hcont y hy) (const_continuous (-c) y)
      simpa only [sub_eq_add_neg] using h)
    (by simpa using hc.1) (by simpa using hc.2)
  exact ⟨x, hx, by linarith [hfx]⟩

/-! ## Theorem 2: a continuous function on `[a,b]` is bounded above -/

theorem theorem2 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ M, ∀ x ∈ Icc a b, f x ≤ M := by
  set A : Set ℝ := {x | x ∈ Icc a b ∧ ∃ M, ∀ y ∈ Icc a x, f y ≤ M} with hA
  have haA : a ∈ A := ⟨⟨le_refl a, hab⟩, f a, fun y hy => by
    have : y = a := le_antisymm hy.2 hy.1
    rw [this]⟩
  have hne : A.Nonempty := ⟨a, haA⟩
  have hbdd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  obtain ⟨α, hub, hlub⟩ := Real.exists_isLUB hne hbdd
  have hαa : a ≤ α := hub haA
  have hαb : α ≤ b := hlub (fun x hx => hx.1.2)
  have hc := hcont α ⟨hαa, hαb⟩
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  -- there is a point of `A` within `δ` of `α`
  obtain ⟨x₀, hx₀A, hx₀⟩ : ∃ x₀ ∈ A, α - δ < x₀ := by
    by_contra hcon
    push Not at hcon
    have : α - δ ∈ upperBounds A := fun x hx => hcon x hx
    have := hlub this
    linarith
  obtain ⟨M₀, hM₀⟩ := hx₀A.2
  -- `f` is bounded on `[a, min b (α + δ/2)]`
  set β := min b (α + δ / 2) with hβ
  have hbound : ∀ y ∈ Icc a β, f y ≤ max M₀ (|f α| + 1) := by
    intro y hy
    rcases le_or_gt y x₀ with h | h
    · exact le_trans (hM₀ y ⟨hy.1, h⟩) (le_max_left _ _)
    · have hyα : |y - α| < δ := by
        rw [abs_lt]
        constructor
        · linarith [hx₀A.1.1, hx₀]
        · have : y ≤ α + δ / 2 := le_trans hy.2 (by rw [hβ]; exact min_le_right _ _)
          linarith
      have := hd y hyα
      rw [abs_lt] at this
      have : f y < f α + 1 := by linarith [this.2]
      have hfa : f α ≤ |f α| := le_abs_self _
      linarith [le_max_right M₀ (|f α| + 1)]
  -- hence `β ∈ A`, so `α = b` and the bound holds on all of `[a,b]`
  have hβmem : β ∈ A := ⟨⟨le_trans hαa (by rw [hβ]; exact le_min hαb (by linarith)),
    by rw [hβ]; exact min_le_left _ _⟩, _, hbound⟩
  have hβα : β ≤ α := hub hβmem
  have hαeqb : α = b := by
    by_contra hcon
    have hlt : α < b := lt_of_le_of_ne hαb hcon
    have : α < β := by
      rw [hβ]
      exact lt_min hlt (by linarith)
    linarith
  refine ⟨max M₀ (|f α| + 1), fun y hy => hbound y ⟨hy.1, ?_⟩⟩
  rw [hβ, hαeqb] at *
  exact le_min hy.2 (by linarith [hy.2])

/-! ## Theorem 3: the extreme value theorem -/

theorem theorem3 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ y ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f y := by
  obtain ⟨M₀, hM₀⟩ := theorem2 hab hcont
  set S : Set ℝ := f '' Icc a b with hS
  have hne : S.Nonempty := ⟨f a, a, ⟨le_refl a, hab⟩, rfl⟩
  have hbdd : BddAbove S := ⟨M₀, by rintro _ ⟨x, hx, rfl⟩; exact hM₀ x hx⟩
  obtain ⟨M, hub, hlub⟩ := Real.exists_isLUB hne hbdd
  by_cases hattained : ∃ y ∈ Icc a b, f y = M
  · obtain ⟨y, hy, hfy⟩ := hattained
    exact ⟨y, hy, fun x hx => by rw [hfy]; exact hub ⟨x, hx, rfl⟩⟩
  · exfalso
    push Not at hattained
    have hlt : ∀ x ∈ Icc a b, f x < M := fun x hx =>
      lt_of_le_of_ne (hub ⟨x, hx, rfl⟩) (hattained x hx)
    -- `g = 1/(M - f)` is continuous on `[a,b]`, hence bounded, which bounds `f`
    -- away from `M` and contradicts `M` being the least upper bound.
    set g : ℝ → ℝ := fun x => 1 / (M - f x) with hg
    have hgcont : ContinuousOnIcc g a b := by
      intro x hx
      have h1 : ContinuousAtPoint (fun t => M - f t) x := by
        have := theorem1_add (const_continuous M x)
          (theorem1_mul (const_continuous (-1) x) (hcont x hx))
        simpa [sub_eq_add_neg] using this
      have h2 : (fun t => M - f t) x ≠ 0 := by
        simp only []
        have := hlt x hx
        intro hc; linarith
      have := theorem1_div (const_continuous 1 x) h1 h2
      simpa [hg] using this
    obtain ⟨K, hK⟩ := theorem2 hab hgcont
    have hKpos : 0 < K := by
      have := hK a ⟨le_refl a, hab⟩
      have h1 : 0 < M - f a := by linarith [hlt a ⟨le_refl a, hab⟩]
      have : 0 < g a := by rw [hg]; positivity
      linarith
    have hbnd : ∀ x ∈ Icc a b, f x ≤ M - 1 / K := by
      intro x hx
      have h1 : 0 < M - f x := by linarith [hlt x hx]
      have h2 : 1 / (M - f x) ≤ K := hK x hx
      rw [div_le_iff₀ h1] at h2
      have h3 : 1 / K ≤ M - f x := by
        rw [div_le_iff₀ hKpos]
        nlinarith [h2]
      linarith
    have := hlub (fun z hz => by obtain ⟨x, hx, rfl⟩ := hz; exact hbnd x hx)
    have hKinv : 0 < 1 / K := by positivity
    linarith

end Chapter07
end Spivak
