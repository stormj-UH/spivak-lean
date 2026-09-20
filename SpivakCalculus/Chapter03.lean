/-
# Spivak, *Calculus*, Chapter 3: Functions

A function in Spivak's sense is a rule assigning a number to each number in its
domain.  In Lean a total `f : ℝ → ℝ` together with a domain set is the faithful
rendering; for most of the chapter the domain is all of `ℝ`.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter03

/-! ## Operations on functions (page 45) -/

theorem add_apply (f g : ℝ → ℝ) (x : ℝ) : (f + g) x = f x + g x := rfl
theorem mul_apply (f g : ℝ → ℝ) (x : ℝ) : (f * g) x = f x * g x := rfl
theorem comp_apply (f g : ℝ → ℝ) (x : ℝ) : (f ∘ g) x = f (g x) := rfl

/-- Composition is associative. -/
theorem comp_assoc (f g h : ℝ → ℝ) : (f ∘ g) ∘ h = f ∘ (g ∘ h) := rfl

/-- Composition is *not* commutative. -/
theorem comp_not_comm : ∃ f g : ℝ → ℝ, f ∘ g ≠ g ∘ f := by
  refine ⟨fun x => x ^ 2, fun x => x + 1, fun hc => ?_⟩
  have h := congrFun hc 1
  norm_num [Function.comp_def] at h

/-! ## Problem 1: computing values -/

theorem problem1_i (f : ℝ → ℝ) (hf : ∀ x, f x = 1 / (1 + x)) (x : ℝ) (hx : x ≠ -1)
    (hfx : f x ≠ -1) : f (f x) = (1 + x) / (2 + x) := by
  have h1 : (1 : ℝ) + x ≠ 0 := fun hc => hx (by linarith)
  rw [hf, hf]
  rw [hf] at hfx
  have h2 : (2 : ℝ) + x ≠ 0 := by
    intro hc
    apply hfx
    field_simp
    linarith
  field_simp
  ring_nf
  field_simp
  ring

theorem problem1_ii (f : ℝ → ℝ) (hf : ∀ x, f x = 1 / (1 + x)) (c x : ℝ)
    (hc : 1 + c * x ≠ 0) : f (c * x) = 1 / (1 + c * x) := hf _

/-! ## Problem 6: the identity and constant functions -/

theorem problem6_id (f : ℝ → ℝ) : f ∘ id = f ∧ id ∘ f = f := ⟨rfl, rfl⟩

/-! ## Problem 7: `f ∘ g = g ∘ f` can fail badly -/

theorem problem7 : ∃ f g : ℝ → ℝ, (∀ x, f (g x) = 0) ∧ ¬ (∀ x, g (f x) = 0) := by
  refine ⟨fun _ => 0, fun x => x + 1, fun _ => rfl, fun hc => ?_⟩
  have h := hc 1
  norm_num at h

/-! ## Problem 12–13: even and odd functions -/

def IsEven (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x
def IsOdd (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

theorem even_add {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsEven g) : IsEven (f + g) :=
  fun x => by simp [hf x, hg x]

theorem odd_add {f g : ℝ → ℝ} (hf : IsOdd f) (hg : IsOdd g) : IsOdd (f + g) :=
  fun x => by simp [hf x, hg x]; ring

theorem even_mul_even {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsEven g) : IsEven (f * g) :=
  fun x => by simp [hf x, hg x]

theorem odd_mul_odd {f g : ℝ → ℝ} (hf : IsOdd f) (hg : IsOdd g) : IsEven (f * g) :=
  fun x => by simp [hf x, hg x]

theorem even_mul_odd {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsOdd g) : IsOdd (f * g) :=
  fun x => by simp [hf x, hg x]

/-- Every function is uniquely the sum of an even and an odd function. -/
theorem exists_even_add_odd (f : ℝ → ℝ) :
    ∃ E O : ℝ → ℝ, IsEven E ∧ IsOdd O ∧ f = E + O := by
  refine ⟨fun x => (f x + f (-x)) / 2, fun x => (f x - f (-x)) / 2, ?_, ?_, ?_⟩
  · intro x; simp; ring
  · intro x; simp; ring
  · funext x; simp; ring

theorem even_add_odd_unique {E₁ O₁ E₂ O₂ : ℝ → ℝ} (hE₁ : IsEven E₁) (hO₁ : IsOdd O₁)
    (hE₂ : IsEven E₂) (hO₂ : IsOdd O₂) (h : E₁ + O₁ = E₂ + O₂) : E₁ = E₂ ∧ O₁ = O₂ := by
  have key : ∀ x, E₁ x = E₂ x := by
    intro x
    have h1 := congrFun h x
    have h2 := congrFun h (-x)
    simp only [Pi.add_apply, hE₁ x, hO₁ x, hE₂ x, hO₂ x] at h1 h2
    linarith
  refine ⟨funext key, funext fun x => ?_⟩
  have := congrFun h x
  simp only [Pi.add_apply, key x] at this
  linarith

end Chapter03
end Spivak
