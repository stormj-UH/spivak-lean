/-
# Spivak, *Calculus*, 4th edition, Chapter 12: the new and changed problems

The 4th edition's Chapter 12 problem set has 27 problems against the 3rd edition's 26
(see `docs/fourth/chapter12.md` for the full concordance).  Only one problem is new, and
one is changed:

* **Problem 10** (new): a follow-up to the new Problem 10-17 (which produces `f`, `g` with
  `g` onto, `g` and `f ∘ g` differentiable, but `f` not differentiable).  The extra
  condition on `g` that forces `f` to be differentiable is that `g` be one-one with a
  nowhere-zero derivative: then `g⁻¹` is differentiable by Theorem 5 and
  `f = (f ∘ g) ∘ g⁻¹` (`problem10`, with the sharper local form `problem10_at` and the
  counterexample check `problem10_needed` that `g(x) = x|x|` of Problem 10-17 is exactly
  the case `g'(0) = 0`).
* **Problem 12** (changed): the 3rd edition's Problem 21 read "if `f⁽ᵏ⁾(f⁻¹(x))` exists,
  *and is nonzero*, then `(f⁻¹)⁽ᵏ⁾(x)` exists", which is false; the 4th edition corrects
  the hypothesis to `f'(f⁻¹(x)) ≠ 0`.  That corrected statement is already proved as
  `Chapter12.problem21` (with `Chapter12.problem21_literal_false` refuting the 3rd-edition
  reading), so nothing new is needed here.
-/
import SpivakCalculus.Chapter12ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter12

open Set Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter12

/-! ## Problem 10 (new): when does `f ∘ g` differentiable force `f` differentiable? -/

/-- The local form of Problem 10: if `g` is one-one and continuous on an interval `I`,
`ginv` inverts it there, `a` is interior to `I`, `g'(a) ≠ 0` and `f ∘ g` is differentiable
at `a`, then `f` is differentiable at `g(a)`, with `f'(g(a)) = (f ∘ g)'(a)/g'(a)`. -/
theorem problem10_at {f g ginv : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint g x) (hinj : InjOn g I) (hgi : ∀ x ∈ I, ginv (g x) = x)
    (hgg : ∀ y, g (ginv y) = y) {a η d e : ℝ} (hη : 0 < η) (hball : Icc (a - η) (a + η) ⊆ I)
    (hd : HasDerivAtPoint g a d) (hd0 : d ≠ 0)
    (he : HasDerivAtPoint (fun t => f (g t)) a e) :
    HasDerivAtPoint f (g a) (e / d) := by
  have hinv : HasDerivAtPoint ginv (g a) (1 / d) := theorem5' hI hc hinj hgi hη hball hd hd0
  have hga : ginv (g a) = a := hgi a (hball ⟨by linarith, by linarith⟩)
  have hchain : HasDerivAtPoint ((fun t => f (g t)) ∘ ginv) (g a) (e * (1 / d)) := by
    refine Chapter10.theorem9 hinv ?_
    rw [hga]; exact he
  have hfun : ((fun t => f (g t)) ∘ ginv) = f := by
    funext y; simp only [Function.comp_apply, hgg y]
  rw [hfun] at hchain
  convert hchain using 1
  field_simp

/-- **Problem 10** (new in the 4th edition).  In Problem 10-17 one has `g` onto with `g`
and `f ∘ g` differentiable but `f` not differentiable.  The additional condition on `g`
which insures that `f` *is* differentiable is that `g` be one-one with a nowhere-zero
derivative: then `f` is differentiable everywhere, with `f'(y) = (f∘g)'(g⁻¹y)/g'(g⁻¹y)`. -/
theorem problem10 {f g ginv g' fg' : ℝ → ℝ}
    (hinj : Function.Injective g) (hsurj : Function.Surjective g)
    (hgi : ∀ x, ginv (g x) = x)
    (hg : ∀ x, HasDerivAtPoint g x (g' x)) (hg0 : ∀ x, g' x ≠ 0)
    (hfg : ∀ x, HasDerivAtPoint (fun t => f (g t)) x (fg' x)) :
    ∀ y, HasDerivAtPoint f y (fg' (ginv y) / g' (ginv y)) := by
  have hgg : ∀ y, g (ginv y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hgi x]
  intro y
  obtain ⟨a, rfl⟩ := hsurj y
  rw [hgi a]
  exact problem10_at (I := univ) ordConnected_univ
    (fun x _ => Chapter09.theorem1 ⟨_, hg x⟩) (fun x _ z _ h => hinj h)
    (fun x _ => hgi x) hgg one_pos (fun _ _ => mem_univ _) (hg a) (hg0 a) (hfg a)

/-- The extra condition really is about `g'`: for Problem 10-17's `g(x) = x|x|` (one-one
and onto, with `f ∘ g` and `g` differentiable but `f` not differentiable at `0`) the
derivative `g'(0)` is `0`. -/
theorem problem10_needed :
    HasDerivAtPoint (fun x : ℝ => x * |x|) 0 0 ∧
      Function.Injective (fun x : ℝ => x * |x|) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨ε, hε, fun h h0 hlt => ?_⟩
    rw [sub_zero] at h0 hlt
    have hh : h ≠ 0 := by
      intro h'; rw [h', abs_zero] at h0; exact lt_irrefl 0 h0
    show |((0 + h) * |0 + h| - 0 * |(0:ℝ)|) / h - 0| < ε
    rw [show ((0 + h) * |0 + h| - 0 * |(0:ℝ)|) / h = |h| by
      rw [zero_add]; field_simp; ring, sub_zero, abs_abs]
    exact hlt
  · intro x y hxy
    simp only at hxy
    rcases lt_trichotomy x y with h | h | h
    · exfalso
      rcases le_or_gt 0 x with hx | hx
      · nlinarith [abs_of_nonneg hx, abs_of_nonneg (hx.trans h.le)]
      · rcases le_or_gt 0 y with hy | hy
        · nlinarith [abs_of_neg hx, abs_of_nonneg hy]
        · nlinarith [abs_of_neg hx, abs_of_neg hy]
    · exact h
    · exfalso
      rcases le_or_gt 0 y with hy | hy
      · nlinarith [abs_of_nonneg hy, abs_of_nonneg (hy.trans h.le)]
      · rcases le_or_gt 0 x with hx | hx
        · nlinarith [abs_of_neg hy, abs_of_nonneg hx]
        · nlinarith [abs_of_neg hy, abs_of_neg hx]

end Chapter12
end Fourth
end Spivak
