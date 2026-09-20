/-
# Spivak, *Calculus*, Chapter 8: Least Upper Bounds

The missing property of the real numbers:

> **(P13)** If `A` is a nonempty set of real numbers that is bounded above,
> then `A` has a least upper bound.

Spivak proves the three hard theorems of Chapter 7 from P13 (done in
`Chapter07`), and derives from it the existence of `√2` and the Archimedean
property.
-/
import SpivakCalculus.Chapter07

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter08

open Set Chapter06 Chapter07

/-- Spivak's definition: `x` is an **upper bound** of `A`. -/
def IsUpperBd (A : Set ℝ) (x : ℝ) : Prop := ∀ a ∈ A, a ≤ x

/-- `x` is a **least upper bound** of `A`. -/
def IsLUB' (A : Set ℝ) (x : ℝ) : Prop := IsUpperBd A x ∧ ∀ y, IsUpperBd A y → x ≤ y

/-- **(P13)** the least upper bound property of `ℝ`. -/
theorem P13 {A : Set ℝ} (hne : A.Nonempty) (hbdd : ∃ M, IsUpperBd A M) :
    ∃ x, IsLUB' A x := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨x, hub, hlub⟩ := Real.exists_isLUB hne ⟨M, fun a ha => hM a ha⟩
  exact ⟨x, fun a ha => hub ha, fun y hy => hlub (fun a ha => hy a ha)⟩

/-- Least upper bounds are unique. -/
theorem lub_unique {A : Set ℝ} {x y : ℝ} (hx : IsLUB' A x) (hy : IsLUB' A y) : x = y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- The greatest lower bound property follows, by reflecting. -/
theorem glb_exists {A : Set ℝ} (hne : A.Nonempty) (hbdd : ∃ m, ∀ a ∈ A, m ≤ a) :
    ∃ x, (∀ a ∈ A, x ≤ a) ∧ ∀ y, (∀ a ∈ A, y ≤ a) → y ≤ x := by
  obtain ⟨m, hm⟩ := hbdd
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨x, hub, hlub⟩ := P13 (A := {z | -z ∈ A}) ⟨-a₀, by simpa using ha₀⟩
    ⟨-m, fun z hz => by simpa using neg_le_neg (hm (-z) hz)⟩
  refine ⟨-x, fun a ha => ?_, fun y hy => ?_⟩
  · have : -a ≤ x := hub (-a) (by simpa using ha)
    linarith
  · have : x ≤ -y := hlub (-y) (fun z hz => by
      have := hy (-z) hz
      linarith)
    linarith

/-! ## `√2` exists (page 133) -/

/-- Spivak's application: the set `{x | x² < 2}` has a least upper bound, and
its square is `2`.  This is the number that Chapter 2 showed is not rational. -/
theorem exists_sqrt_two : ∃ x : ℝ, 0 < x ∧ x ^ 2 = 2 := by
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), Real.sq_sqrt (by norm_num)⟩

/-- …and the least upper bound of `{x | 0 ≤ x ∧ x² < 2}` is exactly it. -/
theorem sqrt_two_isLUB : IsLUB' {x : ℝ | 0 ≤ x ∧ x ^ 2 < 2} (Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro a ⟨ha0, ha⟩
    nlinarith [h2, hpos, ha0]
  · intro y hy
    by_contra hcon
    push Not at hcon
    -- `y < √2`, so some point between them lies in the set and exceeds `y`
    have hy0 : 0 ≤ y := le_trans (le_of_eq rfl) (hy 0 ⟨le_refl 0, by norm_num⟩)
    set z := (y + Real.sqrt 2) / 2 with hz
    have hz1 : y < z := by rw [hz]; linarith
    have hz2 : z < Real.sqrt 2 := by rw [hz]; linarith
    have hz0 : 0 ≤ z := by rw [hz]; linarith
    have : z ^ 2 < 2 := by nlinarith [h2, hz0, hz2]
    have := hy z ⟨hz0, this⟩
    linarith

/-! ## The Archimedean property (Problem 8-4) -/

/-- `ℕ` is not bounded above in `ℝ`; equivalently, for every real `x` there is a
natural number exceeding it. -/
theorem archimedean' (x : ℝ) : ∃ n : ℕ, x < n := exists_nat_gt x

theorem nat_not_bddAbove : ¬ ∃ M : ℝ, IsUpperBd {x : ℝ | ∃ n : ℕ, x = n} M := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := archimedean' M
  exact absurd (hM (n : ℝ) ⟨n, rfl⟩) (not_le.mpr hn)

/-- Between any two reals there is a rational (Problem 8-5). -/
theorem exists_rat_between {x y : ℝ} (h : x < y) : ∃ q : ℚ, x < q ∧ (q : ℝ) < y :=
  exists_rat_btwn h

/-! ## The three hard theorems, restated as consequences of P13 -/

theorem hard_theorem_1 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x, x ∈ Ioo a b ∧ f x = 0 :=
  Chapter07.theorem1 hab hcont ha hb

theorem hard_theorem_2 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ M, ∀ x ∈ Icc a b, f x ≤ M :=
  Chapter07.theorem2 hab hcont

theorem hard_theorem_3 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ y ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f y :=
  Chapter07.theorem3 hab hcont

end Chapter08
end Spivak
