/-
# Spivak, *Calculus*, Chapter 3: audit against the printed book

Additions found necessary when the Chapter 3 formalization (`Chapter03.lean`,
`Chapter03ProblemsB.lean`) was checked problem by problem against the page
images of the book (pp. 48–55):

* 1(i): the question "for which `x` does `f(f(x))` make sense?" — exactly
  `x ≠ −1, −2`;
* 10(d): the question "how many such functions `x` will there be?" — one if `a`
  never vanishes (`problem10_d`), otherwise (when there is one at all)
  *infinitely many*;
* 17(a)–(d): the intermediate steps, as separately stated facts (and the remark
  that the zero function has both properties);
* 20(b): the parenthetical question — the hypothesis already implies
  `|f(y) − f(x)| ≤ (y − x)²`;
* 27(a): there are functions commuting with `x ↦ x + 1` (e.g. every
  translation).
-/
import SpivakCalculus.Chapter03ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter03

/-- Problem 1(i), the domain question: for `f(x) = 1/(1 + x)`, `f(f(x))` is
defined (`x ≠ −1` and `f(x) ≠ −1`) exactly when `x ≠ −1` and `x ≠ −2`. -/
theorem problem1_i_domain (x : ℝ) :
    (x ≠ -1 ∧ 1 / (1 + x) ≠ -1) ↔ (x ≠ -1 ∧ x ≠ -2) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => h2 ?_⟩
    subst h; norm_num
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    have h0 : 1 + x ≠ 0 := fun h' => h1 (by linarith)
    rw [div_eq_iff h0] at h
    exact h2 (by linarith)

/-- Problem 10(d), "how many such functions `x`": if `a(t₀) = 0` for some `t₀`
and `a(t)x(t) + b(t) = 0` has a solution at all, it has infinitely many (an
injective family of them, indexed by the free value at `t₀`).  Together with
`problem10_d` (uniqueness when `a` never vanishes) this answers the question. -/
theorem problem10_d_infinite (a b : ℝ → ℝ) {t₀ : ℝ} (ht₀ : a t₀ = 0)
    (hx : ∃ x : ℝ → ℝ, ∀ t, a t * x t + b t = 0) :
    ∃ X : ℝ → ℝ → ℝ, Function.Injective X ∧ ∀ c t, a t * X c t + b t = 0 := by
  obtain ⟨x, hx⟩ := hx
  refine ⟨fun c => Function.update x t₀ c, fun c₁ c₂ h => ?_, fun c t => ?_⟩
  · have := congrFun h t₀
    simpa using this
  · by_cases ht : t = t₀
    · subst ht
      have := hx t
      rw [ht₀] at this ⊢
      simpa using this
    · simp only [Function.update, ht, dite_false]
      exact hx t

/-- Problem 17: the zero function satisfies `f(x + y) = f(x) + f(y)` and
`f(x · y) = f(x) · f(y)`. -/
theorem problem17_zero :
    (∀ x y : ℝ, (fun _ : ℝ => (0:ℝ)) (x + y) = (fun _ : ℝ => (0:ℝ)) x + (fun _ : ℝ => (0:ℝ)) y) ∧
      ∀ x y : ℝ, (fun _ : ℝ => (0:ℝ)) (x * y) = (fun _ : ℝ => (0:ℝ)) x * (fun _ : ℝ => (0:ℝ)) y :=
  ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- Problem 17(a)–(d), stated separately: for `f` additive, multiplicative and
not identically `0`, (a) `f(1) = 1`, (b) `f(x) = x` for rational `x`,
(c) `f(x) > 0` for `x > 0`, (d) `f(x) > f(y)` for `x > y`.  (Part (e) is
`problem17`.) -/
theorem problem17_parts {f : ℝ → ℝ} (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hne : ∃ x, f x ≠ 0) :
    f 1 = 1 ∧ (∀ q : ℚ, f q = q) ∧ (∀ x, 0 < x → 0 < f x) ∧ (∀ x y, y < x → f y < f x) := by
  have h := problem17 hadd hmul hne
  exact ⟨h 1, fun q => h q, fun x hx => by rw [h]; exact hx,
    fun x y hxy => by rw [h, h]; exact hxy⟩

/-- Problem 20(b), the parenthetical question: `f(y) − f(x) ≤ (y − x)²` for all
`x, y` implies `|f(y) − f(x)| ≤ (y − x)²` (apply it with `x` and `y`
interchanged). -/
theorem problem20_b_abs {f : ℝ → ℝ} (h : ∀ x y, f y - f x ≤ (y - x) ^ 2) (x y : ℝ) :
    |f y - f x| ≤ (y - x) ^ 2 := by
  rw [abs_le]
  refine ⟨?_, h x y⟩
  have h1 := h y x
  have e : (x - y) ^ 2 = (y - x) ^ 2 := by ring
  linarith

/-- Problem 27(a): yes — for instance every translation `g(x) = x + c` commutes
with `f(x) = x + 1` (and `problem27_a` characterizes all such `g`). -/
theorem problem27_a_examples (c : ℝ) :
    (fun x : ℝ => x + 1) ∘ (fun x => x + c) = (fun x => x + c) ∘ (fun x : ℝ => x + 1) := by
  funext x; simp only [Function.comp_apply]; ring

end Chapter03
end Spivak
