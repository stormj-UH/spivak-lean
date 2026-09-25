/-
# Spivak, *Calculus*, Appendix to Chapter 12: Parametric Representation of Curves

A curve is a pair of functions `c(t) = (u(t), v(t))`; its derivative is taken
componentwise.  The rules for sums, scalar multiples, reparameterization, dot
products and determinants follow from those of Chapter 10.
-/
import SpivakCalculus.Chapter12Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter12
namespace Appendix

open Chapter05 Chapter06 Chapter09 Chapter10

/-- A plane curve `t ↦ (u(t), v(t))`. -/
structure Curve where
  u : ℝ → ℝ
  v : ℝ → ℝ

/-- `c'(a) = (u'(a), v'(a))`. -/
def HasCurveDeriv (c : Curve) (a : ℝ) (d : ℝ × ℝ) : Prop :=
  HasDerivAtPoint c.u a d.1 ∧ HasDerivAtPoint c.v a d.2

def add (c d : Curve) : Curve := ⟨fun t => c.u t + d.u t, fun t => c.v t + d.v t⟩

def smul (α : ℝ → ℝ) (c : Curve) : Curve := ⟨fun t => α t * c.u t, fun t => α t * c.v t⟩

def comp (c : Curve) (p : ℝ → ℝ) : Curve := ⟨fun t => c.u (p t), fun t => c.v (p t)⟩

/-- The dot product `c · d`, a real-valued function. -/
def dot (c d : Curve) : ℝ → ℝ := fun t => c.u t * d.u t + c.v t * d.v t

/-- The determinant `det(c, d)`, a real-valued function. -/
def det (c d : Curve) : ℝ → ℝ := fun t => c.u t * d.v t - c.v t * d.u t

/-- `(c + d)' = c' + d'`. -/
theorem deriv_add {c d : Curve} {a : ℝ} {dc dd : ℝ × ℝ} (hc : HasCurveDeriv c a dc)
    (hd : HasCurveDeriv d a dd) : HasCurveDeriv (add c d) a (dc + dd) :=
  ⟨Chapter10.theorem3 hc.1 hd.1, Chapter10.theorem3 hc.2 hd.2⟩

/-- `(α · c)' = α' · c + α · c'`. -/
theorem deriv_smul {α : ℝ → ℝ} {c : Curve} {a dα : ℝ} {dc : ℝ × ℝ}
    (hα : HasDerivAtPoint α a dα) (hc : HasCurveDeriv c a dc) :
    HasCurveDeriv (smul α c) a (dα * c.u a + α a * dc.1, dα * c.v a + α a * dc.2) :=
  ⟨Chapter10.theorem4 hα hc.1, Chapter10.theorem4 hα hc.2⟩

/-- Reparameterization: `(c ∘ p)'(a) = p'(a) · c'(p(a))`. -/
theorem deriv_comp {c : Curve} {p : ℝ → ℝ} {a dp : ℝ} {dc : ℝ × ℝ}
    (hp : HasDerivAtPoint p a dp) (hc : HasCurveDeriv c (p a) dc) :
    HasCurveDeriv (comp c p) a (dp * dc.1, dp * dc.2) := by
  refine ⟨?_, ?_⟩
  · have := Chapter10.theorem9 hp hc.1
    rw [mul_comm] at this; exact this
  · have := Chapter10.theorem9 hp hc.2
    rw [mul_comm] at this; exact this

/-- `(c · d)' = c · d' + c' · d`. -/
theorem deriv_dot {c d : Curve} {a : ℝ} {dc dd : ℝ × ℝ} (hc : HasCurveDeriv c a dc)
    (hd : HasCurveDeriv d a dd) :
    HasDerivAtPoint (dot c d) a
      ((c.u a * dd.1 + c.v a * dd.2) + (dc.1 * d.u a + dc.2 * d.v a)) := by
  have := Chapter10.theorem3 (Chapter10.theorem4 hc.1 hd.1) (Chapter10.theorem4 hc.2 hd.2)
  rw [show dc.1 * d.u a + c.u a * dd.1 + (dc.2 * d.v a + c.v a * dd.2) =
    (c.u a * dd.1 + c.v a * dd.2) + (dc.1 * d.u a + dc.2 * d.v a) by ring] at this
  exact this

/-- `det(c, d)' = det(c', d) + det(c, d')`. -/
theorem deriv_det {c d : Curve} {a : ℝ} {dc dd : ℝ × ℝ} (hc : HasCurveDeriv c a dc)
    (hd : HasCurveDeriv d a dd) :
    HasDerivAtPoint (det c d) a
      ((dc.1 * d.v a - dc.2 * d.u a) + (c.u a * dd.2 - c.v a * dd.1)) := by
  have := sub_deriv (Chapter10.theorem4 hc.1 hd.2) (Chapter10.theorem4 hc.2 hd.1)
  rw [show dc.1 * d.v a + c.u a * dd.2 - (dc.2 * d.u a + c.v a * dd.1) =
    (dc.1 * d.v a - dc.2 * d.u a) + (c.u a * dd.2 - c.v a * dd.1) by ring] at this
  exact this

/-- The unit circle `e(t) = (cos t, sin t)` has `e'(t) = (−sin t, cos t)`. -/
theorem circle_deriv (t : ℝ) :
    HasCurveDeriv ⟨Real.cos, Real.sin⟩ t (-Real.sin t, Real.cos t) :=
  ⟨Bridge.hasDeriv_cos t, Bridge.hasDeriv_sin t⟩

/-- Problem 1: for the graph `c(t) = (t, f(t))`, the tangent line
`c(a) + s·c'(a)` is the old tangent line `y = f'(a)(x − a) + f(a)`. -/
theorem problem1 {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAtPoint f a d) :
    HasCurveDeriv ⟨fun t => t, f⟩ a (1, d) ∧
      ∀ s : ℝ, f a + s * d = d * ((a + s * 1) - a) + f a :=
  ⟨⟨Chapter10.theorem2 a, hf⟩, fun s => by ring⟩

/-- A reparameterization with `p'(a) = 0`, like `c(t³)` at `0`, has zero velocity
there, so its tangent line is undefined. -/
theorem cube_reparam_zero {c : Curve} {dc : ℝ × ℝ} (hc : HasCurveDeriv c 0 dc) :
    HasCurveDeriv (comp c (fun t => t ^ 3)) 0 (0, 0) := by
  have hp : HasDerivAtPoint (fun t : ℝ => t ^ 3) 0 0 := by simpa using hasDeriv_cube 0
  have := deriv_comp hp (by simpa using hc)
  simpa using this

end Appendix
end Chapter12
end Spivak
