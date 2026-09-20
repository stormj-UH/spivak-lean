/-
# Spivak, *Calculus*, Chapter 10: Differentiation

The mechanical rules: sums, products, constant multiples, powers, reciprocals,
quotients, and the Chain Rule.  Spivak numbers them Theorems 1–9, and the
proofs below are his, including the auxiliary function `φ` that makes the Chain
Rule proof work even when `g(a+h) − g(a)` vanishes for arbitrarily small `h`.
-/
import SpivakCalculus.Chapter09

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter10

open Chapter05 Chapter06 Chapter09

/-- If `f` is continuous at `a` then `h ↦ f(a+h)` tends to `f a` near `0`. -/
theorem continuous_shift {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) :
    ApproachesLimit (fun h => f (a + h)) 0 (f a) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hc ε hε
  refine ⟨δ, hδ, fun h hh0 hh => ?_⟩
  show |f (a + h) - f a| < ε
  refine hd (a + h) ?_
  rw [add_sub_cancel_left]
  rw [sub_zero] at hh
  exact hh

/-! ## Theorems 1 and 2 -/

theorem theorem1 (c a : ℝ) : HasDerivAtPoint (fun _ => c) a 0 := hasDeriv_const c a

theorem theorem2 (a : ℝ) : HasDerivAtPoint (fun x => x) a 1 := by
  have := hasDeriv_linear 1 0 a
  simpa using this

/-! ## Theorem 3: the sum rule -/

theorem theorem3 {f g : ℝ → ℝ} {a df dg : ℝ} (hf : HasDerivAtPoint f a df)
    (hg : HasDerivAtPoint g a dg) : HasDerivAtPoint (fun x => f x + g x) a (df + dg) := by
  have hsum := Chapter05.theorem2_add hf hg
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h hh0 _ => ?_) hsum
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  show (f (a + h) - f a) / h + (g (a + h) - g a) / h
      = (f (a + h) + g (a + h) - (f a + g a)) / h
  field_simp
  ring

/-! ## Theorem 4: the product rule -/

theorem theorem4 {f g : ℝ → ℝ} {a df dg : ℝ} (hf : HasDerivAtPoint f a df)
    (hg : HasDerivAtPoint g a dg) :
    HasDerivAtPoint (fun x => f x * g x) a (df * g a + f a * dg) := by
  have hfc : ContinuousAtPoint f a := Chapter09.theorem1 ⟨df, hf⟩
  have hshift : ApproachesLimit (fun h => f (a + h)) 0 (f a) := continuous_shift hfc
  -- `f(a+h)·(g(a+h)−g(a))/h + ((f(a+h)−f(a))/h)·g(a)`
  have hlim : ApproachesLimit
      (fun h => f (a + h) * ((g (a + h) - g a) / h) + ((f (a + h) - f a) / h) * g a) 0
      (f a * dg + df * g a) :=
    Chapter05.theorem2_add (Chapter05.theorem2_mul hshift hg)
      (Chapter05.theorem2_mul hf (const_approaches (g a) 0))
  have hval : f a * dg + df * g a = df * g a + f a * dg := by ring
  rw [hval] at hlim
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h hh0 _ => ?_) hlim
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  show f (a + h) * ((g (a + h) - g a) / h) + ((f (a + h) - f a) / h) * g a
      = (f (a + h) * g (a + h) - f a * g a) / h
  field_simp
  ring

/-! ## Theorem 5: constant multiples -/

theorem theorem5 {f : ℝ → ℝ} {a df : ℝ} (c : ℝ) (hf : HasDerivAtPoint f a df) :
    HasDerivAtPoint (fun x => c * f x) a (c * df) := by
  have h := theorem4 (theorem1 c a) hf
  simpa using h

theorem neg_deriv {f : ℝ → ℝ} {a df : ℝ} (hf : HasDerivAtPoint f a df) :
    HasDerivAtPoint (fun x => -f x) a (-df) := by
  have h := theorem5 (-1) hf
  have he : (fun x => (-1 : ℝ) * f x) = fun x => -f x := by funext x; ring
  rw [he] at h
  simpa using h

theorem sub_deriv {f g : ℝ → ℝ} {a df dg : ℝ} (hf : HasDerivAtPoint f a df)
    (hg : HasDerivAtPoint g a dg) : HasDerivAtPoint (fun x => f x - g x) a (df - dg) := by
  have h := theorem3 hf (neg_deriv hg)
  have he : (fun x => f x + -g x) = fun x => f x - g x := by funext x; ring
  rw [he] at h
  simpa [sub_eq_add_neg] using h

/-! ## Theorem 6: the power rule, by induction on `n` -/

theorem theorem6 (a : ℝ) (n : ℕ) : HasDerivAtPoint (fun x => x ^ n) a (n * a ^ (n - 1)) := by
  induction n with
  | zero => simpa using theorem1 1 a
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using theorem2 a
    · have h := theorem4 ih (theorem2 a)
      have he : (fun x : ℝ => x ^ m * x) = fun x : ℝ => x ^ (m + 1) := by funext x; ring
      rw [he] at h
      have hval : (m : ℝ) * a ^ (m - 1) * a + a ^ m * 1 = ((m : ℝ) + 1) * a ^ m := by
        have hpow : a ^ (m - 1) * a = a ^ m := by
          rw [← pow_succ]
          congr 1
          omega
        rw [mul_assoc, hpow]
        ring
      rw [hval] at h
      have hcast : (((m + 1 : ℕ) : ℝ)) * a ^ (m + 1 - 1) = ((m : ℝ) + 1) * a ^ m := by
        push_cast
        congr 1
      rw [hcast]
      exact h

/-! ## Theorem 7: the reciprocal rule -/

theorem theorem7 {g : ℝ → ℝ} {a dg : ℝ} (hg : HasDerivAtPoint g a dg) (hga : g a ≠ 0) :
    HasDerivAtPoint (fun x => 1 / g x) a (-dg / (g a) ^ 2) := by
  have hgc : ContinuousAtPoint g a := Chapter09.theorem1 ⟨dg, hg⟩
  have hshift : ApproachesLimit (fun h => g (a + h)) 0 (g a) := continuous_shift hgc
  -- `g(a+h) ≠ 0` for small `h`
  obtain ⟨δ₀, hδ₀, hnz⟩ : ∃ δ₀ > 0, ∀ h : ℝ, |h| < δ₀ → g (a + h) ≠ 0 := by
    obtain ⟨δ, hδ, hd⟩ := hgc (|g a|) (abs_pos.mpr hga)
    refine ⟨δ, hδ, fun h hh hc => ?_⟩
    have := hd (a + h) (by rw [add_sub_cancel_left]; exact hh)
    rw [hc, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  -- the quotient of the reciprocals
  have hden : ApproachesLimit (fun h => 1 / (g a * g (a + h))) 0 (1 / (g a) ^ 2) := by
    have hprod : ApproachesLimit (fun h => g a * g (a + h)) 0 (g a * g a) :=
      Chapter05.theorem2_mul (const_approaches (g a) 0) hshift
    have hne : g a * g a ≠ 0 := mul_ne_zero hga hga
    have h := Chapter05.theorem2_inv hprod hne
    have he : (1 : ℝ) / (g a * g a) = 1 / (g a) ^ 2 := by rw [sq]
    rwa [he] at h
  have hnegdq : ApproachesLimit (fun h => -((g (a + h) - g a) / h)) 0 (-dg) := by
    have hm := Chapter05.theorem2_mul (const_approaches (-1 : ℝ) 0) hg
    have he : (fun h => (-1 : ℝ) * ((g (a + h) - g a) / h))
        = fun h => -((g (a + h) - g a) / h) := by funext t; ring
    rw [he] at hm
    simpa using hm
  have hlim : ApproachesLimit
      (fun h => -((g (a + h) - g a) / h) * (1 / (g a * g (a + h)))) 0
      (-dg * (1 / (g a) ^ 2)) := Chapter05.theorem2_mul hnegdq hden
  have hval : -dg * (1 / (g a) ^ 2) = -dg / (g a) ^ 2 := by ring
  rw [hval] at hlim
  refine Chapter05.problem11 (δ₀ := δ₀) hδ₀ (fun h hh0 hh => ?_) hlim
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  have hgh : g (a + h) ≠ 0 := hnz h (by rw [sub_zero] at hh; exact hh)
  show -((g (a + h) - g a) / h) * (1 / (g a * g (a + h)))
      = (1 / g (a + h) - 1 / g a) / h
  field_simp
  ring

/-! ## Theorem 8: the quotient rule -/

theorem theorem8 {f g : ℝ → ℝ} {a df dg : ℝ} (hf : HasDerivAtPoint f a df)
    (hg : HasDerivAtPoint g a dg) (hga : g a ≠ 0) :
    HasDerivAtPoint (fun x => f x / g x) a ((g a * df - f a * dg) / (g a) ^ 2) := by
  have h := theorem4 hf (theorem7 hg hga)
  have he : (fun x => f x * (1 / g x)) = fun x => f x / g x := by
    funext x; rw [mul_one_div]
  rw [he] at h
  have hval : df * (1 / g a) + f a * (-dg / (g a) ^ 2)
      = (g a * df - f a * dg) / (g a) ^ 2 := by
    field_simp
    ring
  rwa [hval] at h

/-! ## Theorem 9: the Chain Rule

Spivak's proof, with the auxiliary function

    φ(h) = (f(g(a+h)) − f(g(a)))/(g(a+h) − g(a))   if the denominator is nonzero,
    φ(h) = f'(g(a))                                otherwise,

which is continuous at `0` precisely so that the identity
`(f∘g)(a+h) − (f∘g)(a) = φ(h)·(g(a+h) − g(a))` holds in *both* cases. -/

open Classical in
/-- Spivak's auxiliary function. -/
noncomputable def phi (f g : ℝ → ℝ) (a df' : ℝ) : ℝ → ℝ := fun h =>
  if g (a + h) - g a = 0 then df'
  else (f (g (a + h)) - f (g a)) / (g (a + h) - g a)

open Classical in
theorem phi_limit {f g : ℝ → ℝ} {a dg df' : ℝ} (hg : HasDerivAtPoint g a dg)
    (hf : HasDerivAtPoint f (g a) df') :
    ApproachesLimit (phi f g a df') 0 df' := by
  intro ε hε
  obtain ⟨δ', hδ', hd'⟩ := hf ε hε
  have hgc : ContinuousAtPoint g a := Chapter09.theorem1 ⟨dg, hg⟩
  obtain ⟨δ, hδ, hd⟩ := hgc δ' hδ'
  refine ⟨δ, hδ, fun h hh0 hh => ?_⟩
  show |phi f g a df' h - df'| < ε
  rw [phi]
  by_cases hk : g (a + h) - g a = 0
  · rw [if_pos hk, sub_self, abs_zero]; exact hε
  · rw [if_neg hk]
    have hkabs : |g (a + h) - g a| < δ' := by
      have := hd (a + h) (by rw [add_sub_cancel_left]; rw [sub_zero] at hh; exact hh)
      exact this
    have hval := hd' (g (a + h) - g a) (by rw [sub_zero]; exact abs_pos.mpr hk)
      (by rw [sub_zero]; exact hkabs)
    have he : g a + (g (a + h) - g a) = g (a + h) := by ring
    simp only [] at hval
    rwa [he] at hval

theorem theorem9 {f g : ℝ → ℝ} {a dg df' : ℝ} (hg : HasDerivAtPoint g a dg)
    (hf : HasDerivAtPoint f (g a) df') :
    HasDerivAtPoint (f ∘ g) a (df' * dg) := by
  have hφ := phi_limit hg hf
  have hlim : ApproachesLimit (fun h => phi f g a df' h * ((g (a + h) - g a) / h)) 0
      (df' * dg) := Chapter05.theorem2_mul hφ hg
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h hh0 _ => ?_) hlim
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  show phi f g a df' h * ((g (a + h) - g a) / h) = (f (g (a + h)) - f (g a)) / h
  rw [phi]
  by_cases hk : g (a + h) - g a = 0
  · rw [if_pos hk, hk, zero_div, mul_zero]
    have hgeq : g (a + h) = g a := by linarith [sub_eq_zero.mp hk]
    rw [hgeq, sub_self, zero_div]
  · rw [if_neg hk]
    field_simp

/-! ## The examples of the text -/

/-- Page 177: for `x ≠ 0`, the derivative of `x² sin(1/x)` is
`2x sin(1/x) − cos(1/x)`.  Taken together with `f'(0) = 0` from Chapter 9, this
shows `f'` is not continuous at `0`. -/
theorem xsqsin_deriv_ne_zero {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ t : ℝ, HasDerivAtPoint Real.sin t (Real.cos t)) :
    HasDerivAtPoint (fun t => t ^ 2 * Real.sin (1 / t)) x
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) := by
  have hinv : HasDerivAtPoint (fun t : ℝ => 1 / t) x (-1 / x ^ 2) := by
    have h := theorem7 (theorem2 x) hx
    simpa using h
  have hchain : HasDerivAtPoint (Real.sin ∘ fun t : ℝ => 1 / t) x
      (Real.cos (1 / x) * (-1 / x ^ 2)) := theorem9 hinv (hsin (1 / x))
  have hcomp : (Real.sin ∘ fun t : ℝ => 1 / t) = fun t => Real.sin (1 / t) := rfl
  rw [hcomp] at hchain
  have hprod := theorem4 (theorem6 x 2) hchain
  have hval : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * Real.sin (1 / x) +
      x ^ 2 * (Real.cos (1 / x) * (-1 / x ^ 2))
      = 2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
    push_cast
    field_simp
    ring
  rwa [hval] at hprod


end Chapter10
end Spivak
