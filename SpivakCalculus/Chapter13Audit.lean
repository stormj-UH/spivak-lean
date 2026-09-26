/-
# Spivak, *Calculus*, Chapter 13: audit additions

Statements added after checking the Chapter 13 problems against the printed book:

* Problem 10 asks for the *equality* `m'ᵢ + m''ᵢ = inf {f(x₁) + g(x₂) : tᵢ₋₁ ≤ x₁, x₂ ≤ tᵢ}`
  as well as the inequality `≤ mᵢ`; `Chapter13Problems.problem10` has only the combined
  inequality.  Full statement: `problem10_eq`.
* Problem 15 is stated for all `a, b > 0` (the text's conventions for `∫ₐᵇ` with `a > b` make
  this meaningful); `Chapter13Problems.problem15` only has `a, b > 1`.  General form:
  `problem15_pos` (the proof is Problem 14-19(b)).
* Problem 38(a)–(c), the intermediate steps of the proof that `fg` is integrable, were not
  stated separately: `problem38_a`, `problem38_b`, `problem38_c`.  (Parts (d), (e) are
  `Chapter13Problems.problem38`.)
-/
import SpivakCalculus.Chapter13ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set
open scoped Pointwise

/-- Problem 10, in full: `m'ᵢ + m''ᵢ = inf {f(x₁) + g(x₂) : x₁, x₂ ∈ [tᵢ₋₁, tᵢ]} ≤ mᵢ`. -/
theorem problem10_eq {f g : ℝ → ℝ} {a b x y : ℝ} (hf : BddOn f a b) (hg : BddOn g a b)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    infOn f x y + infOn g x y =
        sInf {s | ∃ x₁ ∈ Icc x y, ∃ x₂ ∈ Icc x y, s = f x₁ + g x₂} ∧
      sInf {s | ∃ x₁ ∈ Icc x y, ∃ x₂ ∈ Icc x y, s = f x₁ + g x₂} ≤
        infOn (fun z => f z + g z) x y := by
  have hset : {s | ∃ x₁ ∈ Icc x y, ∃ x₂ ∈ Icc x y, s = f x₁ + g x₂} =
      f '' Icc x y + g '' Icc x y := by
    ext s
    simp only [mem_setOf_eq, Set.mem_add, mem_image]
    constructor
    · rintro ⟨x₁, h₁, x₂, h₂, rfl⟩
      exact ⟨f x₁, ⟨x₁, h₁, rfl⟩, g x₂, ⟨x₂, h₂, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x₁, h₁, rfl⟩, _, ⟨x₂, h₂, rfl⟩, rfl⟩
      exact ⟨x₁, h₁, x₂, h₂, rfl⟩
  have heq : infOn f x y + infOn g x y =
      sInf {s | ∃ x₁ ∈ Icc x y, ∃ x₂ ∈ Icc x y, s = f x₁ + g x₂} := by
    rw [hset, csInf_add (img_nonempty hxy) (bddBelow_img hf hx hy) (img_nonempty hxy)
      (bddBelow_img hg hx hy)]
    rfl
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact problem10 hf hg hx hxy hy

/-- Problem 15 for all `a, b > 0`: `∫₁ᵃ 1/t + ∫₁ᵇ 1/t = ∫₁ᵃᵇ 1/t`. -/
theorem problem15_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    integral (fun t => 1 / t) 1 a + integral (fun t => 1 / t) 1 b =
      integral (fun t => 1 / t) 1 (a * b) :=
  Chapter14.problem19_b ha hb

section P38
variable {f g : ℝ → ℝ} {a b : ℝ}

/-- Problem 38(a): for `f, g ≥ 0`, `Mᵢ ≤ M'ᵢ M''ᵢ` and `mᵢ ≥ m'ᵢ m''ᵢ` (`Mᵢ`, `mᵢ` for `fg`). -/
theorem problem38_a (hf : BddOn f a b) (hg : BddOn g a b) (hf0 : ∀ z ∈ Icc a b, 0 ≤ f z)
    (hg0 : ∀ z ∈ Icc a b, 0 ≤ g z) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    supOn (fun z => f z * g z) x y ≤ supOn f x y * supOn g x y ∧
      infOn f x y * infOn g x y ≤ infOn (fun z => f z * g z) x y := by
  have hI : ∀ z ∈ Icc x y, z ∈ Icc a b := fun z hz => ⟨hx.trans hz.1, hz.2.trans hy⟩
  have hm'0 : 0 ≤ infOn f x y := le_infOn hxy fun z hz => hf0 z (hI z hz)
  have hm''0 : 0 ≤ infOn g x y := le_infOn hxy fun z hz => hg0 z (hI z hz)
  constructor
  · refine supOn_le hxy fun z hz => ?_
    have hM'0 : 0 ≤ supOn f x y := (hf0 z (hI z hz)).trans (le_supOn hf hx hy hz)
    exact mul_le_mul (le_supOn hf hx hy hz) (le_supOn hg hx hy hz) (hg0 z (hI z hz)) hM'0
  · refine le_infOn hxy fun z hz => ?_
    exact mul_le_mul (infOn_le hf hx hy hz) (infOn_le hg hx hy hz) hm''0 (hf0 z (hI z hz))

/-- Problem 38(b): `U(fg, P) − L(fg, P) ≤ ∑ [M'ᵢ M''ᵢ − m'ᵢ m''ᵢ](tᵢ − tᵢ₋₁)` (for `f, g ≥ 0`). -/
theorem problem38_b (hf : BddOn f a b) (hg : BddOn g a b) (hf0 : ∀ z ∈ Icc a b, 0 ≤ f z)
    (hg0 : ∀ z ∈ Icc a b, 0 ≤ g z) {P : Finset ℝ} (hP : IsPartition P a b) :
    upperSum (fun z => f z * g z) P - lowerSum (fun z => f z * g z) P ≤
      chainSum (fun x y => (supOn f x y * supOn g x y - infOn f x y * infOn g x y) * (y - x))
        (pts P) := by
  rw [gap_eq]
  refine chainSum_le (fun x y hx hxy hy => ?_) _ (pts_pairwise P) (pts_sub hP)
  obtain ⟨h1, h2⟩ := problem38_a hf hg hf0 hg0 hx hxy.le hy
  have : 0 ≤ y - x := by linarith
  nlinarith

/-- Problem 38(c): if moreover `|f|, |g| ≤ M` on `[a, b]`, then
`U(fg, P) − L(fg, P) ≤ M {∑ [M'ᵢ − m'ᵢ](tᵢ − tᵢ₋₁) + ∑ [M''ᵢ − m''ᵢ](tᵢ − tᵢ₋₁)}`. -/
theorem problem38_c (hf : BddOn f a b) (hg : BddOn g a b) (hf0 : ∀ z ∈ Icc a b, 0 ≤ f z)
    (hg0 : ∀ z ∈ Icc a b, 0 ≤ g z) {M : ℝ} (hfM : ∀ z ∈ Icc a b, |f z| ≤ M)
    (hgM : ∀ z ∈ Icc a b, |g z| ≤ M) {P : Finset ℝ} (hP : IsPartition P a b) :
    upperSum (fun z => f z * g z) P - lowerSum (fun z => f z * g z) P ≤
      M * ((upperSum f P - lowerSum f P) + (upperSum g P - lowerSum g P)) := by
  refine (problem38_b hf hg hf0 hg0 hP).trans ?_
  rw [gap_eq, gap_eq, ← chainSum_add, ← chainSum_mul]
  refine chainSum_le (fun x y hx hxy hy => ?_) _ (pts_pairwise P) (pts_sub hP)
  have hI : ∀ z ∈ Icc x y, z ∈ Icc a b := fun z hz => ⟨hx.trans hz.1, hz.2.trans hy⟩
  have hx' : x ∈ Icc x y := ⟨le_rfl, hxy.le⟩
  have hM' : supOn f x y ≤ M := supOn_le hxy.le fun z hz => (le_abs_self _).trans (hfM z (hI z hz))
  have hm'' : infOn g x y ≤ M :=
    (infOn_le hg hx hy hx').trans ((le_abs_self _).trans (hgM x (hI x hx')))
  have hm''0 : 0 ≤ infOn g x y := le_infOn hxy.le fun z hz => hg0 z (hI z hz)
  have hd' : 0 ≤ supOn f x y - infOn f x y := sub_nonneg.mpr (infOn_le_supOn hf hx hxy.le hy)
  have hd'' : 0 ≤ supOn g x y - infOn g x y := sub_nonneg.mpr (infOn_le_supOn hg hx hxy.le hy)
  have hyx : 0 ≤ y - x := by linarith
  -- `M'M'' − m'm'' = M'(M'' − m'') + m''(M' − m')`
  have key : supOn f x y * supOn g x y - infOn f x y * infOn g x y ≤
      M * ((supOn f x y - infOn f x y) + (supOn g x y - infOn g x y)) := by
    have e : supOn f x y * supOn g x y - infOn f x y * infOn g x y =
        supOn f x y * (supOn g x y - infOn g x y) + infOn g x y * (supOn f x y - infOn f x y) := by
      ring
    rw [e]
    have hM'0 : 0 ≤ supOn f x y :=
      (hf0 x (hI x hx')).trans (le_supOn hf hx hy hx')
    nlinarith [mul_le_mul_of_nonneg_right hM' hd'', mul_le_mul_of_nonneg_right hm'' hd']
  have := mul_le_mul_of_nonneg_right key hyx
  linarith

end P38

end Chapter13
end Spivak
