/-
# Spivak, *Calculus*, Chapter 19: Integration in Elementary Terms (core)

A *primitive* of `f` on a set `S` is an `F` with `F'(x) = f(x)` (Spivak's derivative)
for `x ∈ S`.  This file proves the table of primitives, linearity, **Theorem 1**
(integration by parts) and **Theorem 2** (the substitution formula), all for the
Chapter 13 integral via the Fundamental Theorem (Chapter 14).  `sin`, `cos`, `exp`,
`log`, `arctan`, `arcsin` are Mathlib's, identified with Spivak's in Chapters 15 and 18.
The worked examples, reduction formulas and rational functions are in
`Chapter19Text.lean`.
-/
import SpivakCalculus.Chapter18

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter19

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-- `F` is a primitive of `f` on `S`. -/
def Primitive (F f : ℝ → ℝ) (S : Set ℝ) : Prop := ∀ x ∈ S, HasDerivAtPoint F x (f x)

/-! ## The table of primitives -/

theorem table_const (a : ℝ) : Primitive (fun x => a * x) (fun _ => a) univ := fun x _ => by
  simpa using hasDeriv_linear a 0 x

theorem table_pow (n : ℕ) : Primitive (fun x => x ^ (n + 1) / (n + 1)) (fun x => x ^ n) univ :=
  fun x _ => by
    have := Chapter10.theorem5 (1 / ((n : ℝ) + 1)) (Chapter10.theorem6 x (n + 1))
    convert this using 1
    · funext y; ring
    · push_cast; field_simp

theorem table_log : Primitive Real.log (fun x => 1 / x) (Ioi 0) := fun x hx => by
  simpa using Bridge.of_hasDerivAt (Real.hasDerivAt_log (ne_of_gt hx))

theorem table_exp : Primitive Real.exp Real.exp univ := fun x _ =>
  Bridge.of_hasDerivAt (Real.hasDerivAt_exp x)

theorem table_sin : Primitive (fun x => -Real.cos x) Real.sin univ := fun x _ => by
  simpa using Chapter10.neg_deriv (Bridge.hasDeriv_cos x)

theorem table_cos : Primitive Real.sin Real.cos univ := fun x _ => Bridge.hasDeriv_sin x

theorem table_sec_sq : Primitive Real.tan (fun x => 1 / Real.cos x ^ 2) {x | Real.cos x ≠ 0} :=
  fun x hx => Bridge.of_hasDerivAt (Real.hasDerivAt_tan hx)

theorem table_sec_tan :
    Primitive (fun x => 1 / Real.cos x) (fun x => 1 / Real.cos x * Real.tan x) {x | Real.cos x ≠ 0} :=
  fun x hx => by
    have := Chapter10.theorem7 (Bridge.hasDeriv_cos x) hx
    convert this using 1
    show 1 / Real.cos x * Real.tan x = _
    rw [Real.tan_eq_sin_div_cos]; field_simp

theorem table_arctan : Primitive Real.arctan (fun x => 1 / (1 + x ^ 2)) univ := fun x _ =>
  Chapter15.theorem3_arctan x

theorem table_arcsin : Primitive Real.arcsin (fun x => 1 / √(1 - x ^ 2)) (Ioo (-1) 1) :=
  fun x hx => Chapter15.theorem3_arcsin hx

/-- Linearity of primitives: `∫(f + g) = ∫f + ∫g`, `∫cf = c∫f`. -/
theorem primitive_add {F G f g : ℝ → ℝ} {S : Set ℝ} (hF : Primitive F f S) (hG : Primitive G g S) :
    Primitive (fun x => F x + G x) (fun x => f x + g x) S := fun x hx =>
  Chapter10.theorem3 (hF x hx) (hG x hx)

theorem primitive_smul {F f : ℝ → ℝ} {S : Set ℝ} (c : ℝ) (hF : Primitive F f S) :
    Primitive (fun x => c * F x) (fun x => c * f x) S := fun x hx => Chapter10.theorem5 c (hF x hx)

/-- The definite integral from a primitive: if `F' = f` on `[a, b]` and `f` is
continuous there, `∫ₐᵇ f = F(b) - F(a)`. -/
theorem integral_of_primitive {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter07.ContinuousOnIcc f a b) (hF : Primitive F f (Icc a b)) :
    integral f a b = F b - F a :=
  Chapter14.corollary hab hc hF

/-! ## Theorem 1: integration by parts -/

/-- **Theorem 1** (indefinite form): if `f'` and `g'` exist and `H` is a primitive of
`f'g`, then `fg - H` is a primitive of `fg'`. -/
theorem theorem1_primitive {f f' g g' H : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ x ∈ S, HasDerivAtPoint f x (f' x)) (hg : ∀ x ∈ S, HasDerivAtPoint g x (g' x))
    (hH : Primitive H (fun x => f' x * g x) S) :
    Primitive (fun x => f x * g x - H x) (fun x => f x * g' x) S := fun x hx => by
  have := Chapter10.sub_deriv (Chapter10.theorem4 (hf x hx) (hg x hx)) (hH x hx)
  convert this using 1; ring

/-- **Theorem 1** (definite form): `∫ₐᵇ f g' = f(b)g(b) - f(a)g(a) - ∫ₐᵇ f' g` when `f'`
and `g'` are continuous on `[a, b]`. -/
theorem theorem1 {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (g' x))
    (hf' : Chapter07.ContinuousOnIcc f' a b) (hg' : Chapter07.ContinuousOnIcc g' a b) :
    integral (fun x => f x * g' x) a b = f b * g b - f a * g a - integral (fun x => f' x * g x) a b := by
  have hfc : Chapter07.ContinuousOnIcc f a b := fun x hx => Chapter09.theorem1 ⟨_, hf x hx⟩
  have hgc : Chapter07.ContinuousOnIcc g a b := fun x hx => Chapter09.theorem1 ⟨_, hg x hx⟩
  have h1 : Chapter07.ContinuousOnIcc (fun x => f x * g' x) a b := fun x hx =>
    Chapter06.theorem1_mul (hfc x hx) (hg' x hx)
  have h2 : Chapter07.ContinuousOnIcc (fun x => f' x * g x) a b := fun x hx =>
    Chapter06.theorem1_mul (hf' x hx) (hgc x hx)
  have hsum : integral (fun x => f' x * g x + f x * g' x) a b = f b * g b - f a * g a :=
    Chapter14.corollary hab (fun x hx => Chapter06.theorem1_add (h2 x hx) (h1 x hx))
      (fun x hx => Chapter10.theorem4 (hf x hx) (hg x hx))
  rw [(Chapter13.theorem5 hab (Chapter13.theorem3 hab h2) (Chapter13.theorem3 hab h1)).2] at hsum
  linarith

/-! ## Theorem 2: the substitution formula -/

/-- **Theorem 2** (the substitution formula): if `f` is continuous on an open interval
`(p, q)` containing `g([a, b])`, and `g'` is continuous on `[a, b]`, then
`∫_{g(a)}^{g(b)} f = ∫ₐᵇ (f ∘ g)·g'`. -/
theorem theorem2 {f g g' : ℝ → ℝ} {a b p q : ℝ} (hab : a < b)
    (hf : ∀ u ∈ Ioo p q, ContinuousAtPoint f u) (hgI : ∀ x ∈ Icc a b, g x ∈ Ioo p q)
    (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (g' x)) (hg' : Chapter07.ContinuousOnIcc g' a b) :
    integral f (g a) (g b) = integral (fun x => f (g x) * g' x) a b := by
  set c := g a
  have hc : c ∈ Ioo p q := hgI a ⟨le_rfl, hab.le⟩
  -- `F(u) = ∫_c^u f` is a primitive of `f` on `(p, q)`
  have hF : ∀ u ∈ Ioo p q, HasDerivAtPoint (fun u => integral f c u) u (f u) :=
    fun u hu => ftc_open hf hc hu
  have hcomp : ∀ x ∈ Icc a b, HasDerivAtPoint (fun x => integral f c (g x)) x (f (g x) * g' x) :=
    fun x hx => Chapter10.theorem9 (hg x hx) (hF (g x) (hgI x hx))
  have hcont : Chapter07.ContinuousOnIcc (fun x => f (g x) * g' x) a b := fun x hx =>
    Chapter06.theorem1_mul (Chapter06.theorem2 (Chapter09.theorem1 ⟨_, hg x hx⟩) (hf _ (hgI x hx)))
      (hg' x hx)
  rw [Chapter14.corollary hab hcont hcomp]
  simp [c, integral_self]

end Chapter19
end Spivak
