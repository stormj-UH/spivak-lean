/-
# Spivak, *Calculus*, Chapter 6: Continuous Functions

> The function `f` is **continuous at `a`** if `lim_{x→a} f(x) = f(a)`.

We use Spivak's `ε`–`δ` form directly and prove his Theorem 1 (sums, products
and quotients) and Theorem 2 (composition).
-/
import SpivakCalculus.Chapter05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter06

open Chapter05

/-- Spivak's definition of continuity at a point. -/
def ContinuousAtPoint (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε

/-- Continuity at `a` is exactly "`f` approaches `f a` near `a`". -/
theorem continuousAtPoint_iff (f : ℝ → ℝ) (a : ℝ) :
    ContinuousAtPoint f a ↔ ApproachesLimit f a (f a) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x _ hx => hd x hx⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rcases eq_or_ne x a with rfl | hne
    · simpa using hε
    · exact hd x (abs_pos.mpr (sub_ne_zero.mpr hne)) hx

theorem const_continuous (c a : ℝ) : ContinuousAtPoint (fun _ => c) a :=
  fun ε hε => ⟨1, one_pos, fun x _ => by simpa using hε⟩

theorem id_continuous (a : ℝ) : ContinuousAtPoint (fun x => x) a :=
  fun ε hε => ⟨ε, hε, fun x h => h⟩

/-! ## Theorem 1 (page 115) -/

theorem theorem1_add {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) : ContinuousAtPoint (fun x => f x + g x) a := by
  rw [continuousAtPoint_iff] at *
  exact theorem2_add hf hg

theorem theorem1_mul {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) : ContinuousAtPoint (fun x => f x * g x) a := by
  rw [continuousAtPoint_iff] at *
  exact theorem2_mul hf hg

theorem theorem1_div {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) (hga : g a ≠ 0) :
    ContinuousAtPoint (fun x => f x / g x) a := by
  rw [continuousAtPoint_iff] at *
  exact theorem2_div hf hg hga

/-! ## Theorem 2 (page 118): composition -/

theorem theorem2 {f g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAtPoint g a)
    (hf : ContinuousAtPoint f (g a)) : ContinuousAtPoint (f ∘ g) a := by
  intro ε hε
  obtain ⟨η, hη, hfd⟩ := hf ε hε
  obtain ⟨δ, hδ, hgd⟩ := hg η hη
  exact ⟨δ, hδ, fun x hx => hfd (g x) (hgd x hx)⟩

/-! ## Polynomials are continuous -/

theorem pow_continuous (a : ℝ) (n : ℕ) : ContinuousAtPoint (fun x => x ^ n) a := by
  induction n with
  | zero => simpa using const_continuous 1 a
  | succ k ih =>
    have := theorem1_mul ih (id_continuous a)
    simpa [pow_succ] using this

/-- Local sign: a function continuous at `a` with `f a > 0` is positive on a
neighbourhood of `a` (Spivak uses this repeatedly in Chapter 7). -/
theorem pos_nbhd {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hpos : 0 < f a) :
    ∃ δ > 0, ∀ x, |x - a| < δ → 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := hc (f a) hpos
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := h x hx
  rw [abs_lt] at this
  linarith [this.1]

theorem neg_nbhd {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hneg : f a < 0) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f x < 0 := by
  obtain ⟨δ, hδ, h⟩ := hc (-f a) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := h x hx
  rw [abs_lt] at this
  linarith [this.2]

end Chapter06
end Spivak
