/-
# Spivak, *Calculus*, Chapter 3: the remaining problems

Problems of Chapter 3 not already in `Chapter03.lean`:

* 8: the "only if" direction — if `f(x) = (ax + b)/(cx + d)` satisfies
  `f(f(x)) = x` wherever `f(f(x))` is defined (and it is defined somewhere), then
  `a + d = 0` or `f` is the identity (`b = c = 0`, `a = d`);
* 12(a), (b): the complete parity tables for `f + g` and `f · g`;
* 28(a) (as a named theorem) and 28(d): the order `f < g` (pointwise) on
  functions satisfies P′11–P′13 but not P′10.

(The appendix on ordered pairs has no problems.)
-/
import SpivakCalculus.Chapter03

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter03

/-! ## Problem 8, "only if" -/

/-- A quadratic expression vanishing on an infinite set has all coefficients `0`. -/
theorem quadratic_coeffs_zero {α β γ : ℝ} {D : Set ℝ} (hD : D.Infinite)
    (h : ∀ x ∈ D, α * x ^ 2 + β * x + γ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  open Polynomial in
  have hP : (C α * X ^ 2 + C β * X + C γ : ℝ[X]) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun x hx => ?_) hD
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact h x hx
  have h2 := congrArg (fun p => Polynomial.coeff p 2) hP
  have h1 := congrArg (fun p => Polynomial.coeff p 1) hP
  have h0 := congrArg (fun p => Polynomial.coeff p 0) hP
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

/-- The zero set of a nonzero linear expression has at most one point. -/
theorem linear_zero_subsingleton {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) :
    {x : ℝ | p * x + q = 0}.Subsingleton := by
  intro x hx y hy
  simp only [Set.mem_setOf_eq] at hx hy
  rcases h with h | h
  · have : p * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h
    · linarith
  · have hp : p ≠ 0 := by
      rintro rfl; simp at hx; exact h hx
    have : p * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hp
    · linarith

/-- Problem 8 ("only if").  Let `f(x) = (ax + b)/(cx + d)`.  If `f(f(x)) = x`
for every `x` at which `f(f(x))` is defined (`cx + d ≠ 0` and `c f(x) + d ≠ 0`),
and there is at least one such `x`, then `a + d = 0`, or else `b = c = 0` and
`a = d` (so that `f` is the identity).  Together with `problem8` this answers
the question completely.

**Correction to Spivak:** the proviso that `f ∘ f` is defined somewhere is
needed: e.g. for `f(x) = (x − 1)/(x − 1)` (`a = c = 1`, `b = d = −1`) the
function `f ∘ f` is defined nowhere, so the condition holds vacuously although
`a + d = 0` fails and `f` is not the identity. -/
theorem problem8_only_if {a b c d : ℝ}
    (hne : ∃ x, c * x + d ≠ 0 ∧ c * ((a * x + b) / (c * x + d)) + d ≠ 0)
    (h : ∀ x, c * x + d ≠ 0 → c * ((a * x + b) / (c * x + d)) + d ≠ 0 →
      (a * ((a * x + b) / (c * x + d)) + b) / (c * ((a * x + b) / (c * x + d)) + d) = x) :
    a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d) := by
  -- the domain of `f ∘ f` is `{cx + d ≠ 0} ∩ {c(a+d)x + (bc + d²) ≠ 0}`
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hlin1 : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc; push_neg at hc; apply hx₀; rw [hc.1, hc.2]; ring
  have hden : ∀ x, c * x + d ≠ 0 →
      c * ((a * x + b) / (c * x + d)) + d = (c * (a + d) * x + (b * c + d ^ 2)) / (c * x + d) :=
    fun x hx => (problem8_comp (a := a) (b := b) hx).2
  have hlin2 : c * (a + d) ≠ 0 ∨ b * c + d ^ 2 ≠ 0 := by
    by_contra hc; push_neg at hc; apply hfx₀; rw [hden x₀ hx₀, hc.1, hc.2]; ring
  set D := {x : ℝ | c * x + d ≠ 0 ∧ c * (a + d) * x + (b * c + d ^ 2) ≠ 0}
  have hDc : Dᶜ ⊆ {x | c * x + d = 0} ∪ {x | c * (a + d) * x + (b * c + d ^ 2) = 0} := by
    intro x hx
    simp only [D, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_not] at hx
    simpa using hx
  have hDinf : D.Infinite := by
    have hfin : (Dᶜ).Finite :=
      Set.Finite.subset ((linear_zero_subsingleton hlin1).finite.union
        (linear_zero_subsingleton hlin2).finite) hDc
    intro hD
    exact Set.infinite_univ (by simpa using hD.union hfin)
  have key : ∀ x ∈ D, c * (a + d) * x ^ 2 + (d ^ 2 - a ^ 2) * x + (-(b * (a + d))) = 0 := by
    intro x ⟨hx1, hx2⟩
    have hf2 : c * ((a * x + b) / (c * x + d)) + d ≠ 0 := by
      rw [hden x hx1]; exact div_ne_zero hx2 hx1
    have := h x hx1 hf2
    obtain ⟨e1, e2⟩ := problem8_comp (a := a) (b := b) hx1
    rw [e1, e2, div_div_div_cancel_right₀ hx1, div_eq_iff hx2] at this
    linear_combination -this
  obtain ⟨h2, h1, h0⟩ := quadratic_coeffs_zero hDinf key
  by_cases had : a + d = 0
  · exact Or.inl had
  · right
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h had
    have hb : b = 0 := by
      have : b * (a + d) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h had
    have : (d - a) * (d + a) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact ⟨hb, hc, by linarith⟩
    · exact absurd (by linarith) had

/-- The degenerate example of the correction: `f(x) = (x − 1)/(x − 1)` makes
`f ∘ f` nowhere defined. -/
theorem problem8_vacuous_example :
    ∀ x : ℝ, ¬ (1 * x + -1 ≠ 0 ∧ 1 * ((1 * x + -1) / (1 * x + -1)) + -1 ≠ 0) := by
  rintro x ⟨h1, h2⟩
  apply h2
  rw [div_self h1]; ring

/-! ## Problem 12 -/

/-- Problem 12(a): the table for `f + g` — even + even is even, odd + odd is
odd, and even + odd (in either order) is not necessarily either. -/
theorem problem12_a :
    (∀ f g : ℝ → ℝ, IsEven f → IsEven g → IsEven (f + g)) ∧
      (∀ f g : ℝ → ℝ, IsOdd f → IsOdd g → IsOdd (f + g)) ∧
      (∃ f g : ℝ → ℝ, IsEven f ∧ IsOdd g ∧ ¬ IsEven (f + g) ∧ ¬ IsOdd (f + g)) ∧
      (∃ f g : ℝ → ℝ, IsOdd f ∧ IsEven g ∧ ¬ IsEven (f + g) ∧ ¬ IsOdd (f + g)) := by
  refine ⟨fun f g hf hg x => ?_, fun f g hf hg x => ?_, problem12_a_mixed, ?_⟩
  · simp [hf x, hg x]
  · simp [hf x, hg x]; ring
  · obtain ⟨f, g, hf, hg, h1, h2⟩ := problem12_a_mixed
    exact ⟨g, f, hg, hf, by rwa [add_comm], by rwa [add_comm]⟩

/-- Problem 12(b): the table for `f · g` — even · even and odd · odd are even,
even · odd and odd · even are odd. -/
theorem problem12_b :
    (∀ f g : ℝ → ℝ, IsEven f → IsEven g → IsEven (f * g)) ∧
      (∀ f g : ℝ → ℝ, IsOdd f → IsOdd g → IsEven (f * g)) ∧
      (∀ f g : ℝ → ℝ, IsEven f → IsOdd g → IsOdd (f * g)) ∧
      (∀ f g : ℝ → ℝ, IsOdd f → IsEven g → IsOdd (f * g)) :=
  ⟨fun _ _ hf hg => even_mul_even hf hg, fun _ _ hf hg => odd_mul_odd hf hg,
    fun _ _ hf hg => even_mul_odd hf hg,
    fun f g hf hg => by rw [mul_comm]; exact even_mul_odd hg hf⟩

/-! ## Problem 28 -/

/-- Problem 28(a): the functions with domain `ℝ`, with pointwise `+` and `·` and
the constant functions `0` and `1`, satisfy P1–P6, P8 and P9 (P7 fails, by
`problem28_b`). -/
theorem problem28_a :
    (∀ f g h : ℝ → ℝ, f + (g + h) = (f + g) + h) ∧ (∀ f : ℝ → ℝ, f + 0 = f ∧ 0 + f = f) ∧
      (∀ f : ℝ → ℝ, f + -f = 0 ∧ -f + f = 0) ∧ (∀ f g : ℝ → ℝ, f + g = g + f) ∧
      (∀ f g h : ℝ → ℝ, f * (g * h) = (f * g) * h) ∧
      (∀ f : ℝ → ℝ, f * 1 = f ∧ 1 * f = f) ∧ (1 : ℝ → ℝ) ≠ 0 ∧
      (∀ f g : ℝ → ℝ, f * g = g * f) ∧ (∀ f g h : ℝ → ℝ, f * (g + h) = f * g + f * h) := by
  refine ⟨fun f g h => (add_assoc f g h).symm, fun f => ⟨add_zero f, zero_add f⟩,
    fun f => ⟨add_neg_cancel f, neg_add_cancel f⟩, add_comm, fun f g h => (mul_assoc f g h).symm,
    fun f => ⟨mul_one f, one_mul f⟩, fun h => by simpa using congrFun h 0, mul_comm, mul_add⟩

/-- The pointwise order on functions: `f < g` when `f(x) < g(x)` for all `x`. -/
def FunLt (f g : ℝ → ℝ) : Prop := ∀ x, f x < g x

/-- Problem 28(d): with `f < g` meaning `f(x) < g(x)` for all `x`, P′10 fails
(at most one of `f = g`, `f < g`, `g < f` holds, but there are `f`, `g` for
which none does), while P′11, P′12 and P′13 hold. -/
theorem problem28_d :
    (∀ f g : ℝ → ℝ, ¬ (f = g ∧ FunLt f g) ∧ ¬ (f = g ∧ FunLt g f) ∧ ¬ (FunLt f g ∧ FunLt g f)) ∧
      (∃ f g : ℝ → ℝ, f ≠ g ∧ ¬ FunLt f g ∧ ¬ FunLt g f) ∧
      (∀ f g h : ℝ → ℝ, FunLt f g → FunLt g h → FunLt f h) ∧
      (∀ f g h : ℝ → ℝ, FunLt f g → FunLt (f + h) (g + h)) ∧
      (∀ f g h : ℝ → ℝ, FunLt f g → FunLt 0 h → FunLt (f * h) (g * h)) := by
  refine ⟨fun f g => ⟨?_, ?_, ?_⟩, ⟨fun x => x, 0, ?_, ?_, ?_⟩, fun f g h h1 h2 x => (h1 x).trans (h2 x),
    fun f g h h1 x => by simpa using h1 x, fun f g h h1 h2 x => ?_⟩
  · rintro ⟨rfl, h⟩; exact lt_irrefl _ (h 0)
  · rintro ⟨rfl, h⟩; exact lt_irrefl _ (h 0)
  · rintro ⟨h1, h2⟩; exact lt_asymm (h1 0) (h2 0)
  · intro h; simpa using congrFun h 1
  · intro h; have := h 1; simp at this; linarith
  · intro h; have := h (-1); simp at this; linarith
  · have := h2 x; simp only [Pi.zero_apply] at this
    simpa using mul_lt_mul_of_pos_right (h1 x) this

end Chapter03
end Spivak
