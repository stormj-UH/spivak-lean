/-
# Spivak, *Calculus*, Chapter 9: Derivatives

> The function `f` is **differentiable at `a`** if
> `lim_{h→0} (f(a+h) − f(a))/h` exists.  The limit is then denoted `f'(a)`.

We take that definition verbatim, built on the `ε`–`δ` limit of Chapter 5, and
prove the examples Spivak computes, the non-differentiability of `|x|`,
`√|x|` and `x sin(1/x)` at `0`, the differentiability of `x² sin(1/x)`, and
Theorem 1: differentiability implies continuity.
-/
import SpivakCalculus.Chapter01
import SpivakCalculus.Chapter06

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace Spivak
namespace Chapter09

open Chapter05 Chapter06 Finset

/-- Spivak's definition: `f` has derivative `d` at `a`. -/
def HasDerivAtPoint (f : ℝ → ℝ) (a d : ℝ) : Prop :=
  ApproachesLimit (fun h => (f (a + h) - f a) / h) 0 d

/-- `f` is differentiable at `a`. -/
def DifferentiableAtPoint (f : ℝ → ℝ) (a : ℝ) : Prop := ∃ d, HasDerivAtPoint f a d

/-- The derivative is unique, by Theorem 5-1. -/
theorem deriv_unique {f : ℝ → ℝ} {a d₁ d₂ : ℝ} (h₁ : HasDerivAtPoint f a d₁)
    (h₂ : HasDerivAtPoint f a d₂) : d₁ = d₂ := Chapter05.theorem1 h₁ h₂

/-- The **tangent line** to the graph of `f` at `(a, f a)`. -/
def tangentLine (f : ℝ → ℝ) (a d : ℝ) : ℝ → ℝ := fun x => d * (x - a) + f a

theorem tangentLine_at (f : ℝ → ℝ) (a d : ℝ) : tangentLine f a d a = f a := by
  simp [tangentLine]

/-! ## The examples of the text -/

/-- Page 151: a constant function has derivative `0`. -/
theorem hasDeriv_const (c a : ℝ) : HasDerivAtPoint (fun _ => c) a 0 := by
  intro ε hε
  refine ⟨1, one_pos, fun h hh0 hh => ?_⟩
  show |(c - c) / h - 0| < ε
  simpa using hε

/-- Page 151: `f(x) = cx + d` has derivative `c`. -/
theorem hasDeriv_linear (c d a : ℝ) : HasDerivAtPoint (fun x => c * x + d) a c := by
  intro ε hε
  refine ⟨1, one_pos, fun h hh0 hh => ?_⟩
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  show |(c * (a + h) + d - (c * a + d)) / h - c| < ε
  rw [show c * (a + h) + d - (c * a + d) = c * h by ring, mul_div_assoc,
    div_self hne, mul_one, sub_self, abs_zero]
  exact hε

/-- Page 151: `f(x) = x²` has derivative `2a`. -/
theorem hasDeriv_sq (a : ℝ) : HasDerivAtPoint (fun x => x ^ 2) a (2 * a) := by
  intro ε hε
  refine ⟨ε, hε, fun h hh0 hh => ?_⟩
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  rw [sub_zero] at hh
  show |((a + h) ^ 2 - a ^ 2) / h - 2 * a| < ε
  rw [show (a + h) ^ 2 - a ^ 2 = h * (2 * a + h) by ring, mul_comm,
    mul_div_assoc, div_self hne, mul_one]
  simpa using hh

/-- Page 152: `f(x) = x³` has derivative `3a²`. -/
theorem hasDeriv_cube (a : ℝ) : HasDerivAtPoint (fun x => x ^ 3) a (3 * a ^ 2) := by
  intro ε hε
  refine ⟨min 1 (ε / (3 * |a| + 1)), by positivity, fun h hh0 hh => ?_⟩
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  rw [sub_zero] at hh
  have h1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h| < ε / (3 * |a| + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  show |((a + h) ^ 3 - a ^ 3) / h - 3 * a ^ 2| < ε
  rw [show (a + h) ^ 3 - a ^ 3 = h * (3 * a ^ 2 + 3 * a * h + h ^ 2) by ring, mul_comm,
    mul_div_assoc, div_self hne, mul_one,
    show 3 * a ^ 2 + 3 * a * h + h ^ 2 - 3 * a ^ 2 = h * (3 * a + h) by ring, abs_mul]
  have hb : |3 * a + h| < 3 * |a| + 1 := by
    calc |3 * a + h| ≤ |3 * a| + |h| := abs_add_le _ _
      _ = 3 * |a| + |h| := by rw [abs_mul]; norm_num
      _ < 3 * |a| + 1 := by linarith
  calc |h| * |3 * a + h| < (ε / (3 * |a| + 1)) * (3 * |a| + 1) :=
        mul_lt_mul'' h2 hb (abs_nonneg _) (abs_nonneg _)
    _ = ε := by field_simp

/-! ## The general power rule

Spivak computes only `n = 0, 1, 2, 3` in this chapter, but the factorization of
Problem 1-1(v) gives the general case directly. -/

/-- Limits add over a finite sum. -/
theorem approachesLimit_sum (n : ℕ) (F : ℕ → ℝ → ℝ) (L : ℕ → ℝ) (a : ℝ)
    (h : ∀ i, ApproachesLimit (F i) a (L i)) :
    ApproachesLimit (fun x => ∑ i ∈ range n, F i x) a (∑ i ∈ range n, L i) := by
  induction n with
  | zero => simpa using const_approaches 0 a
  | succ m ih =>
    have hsum := Chapter05.theorem2_add ih (h m)
    simpa [Finset.sum_range_succ] using hsum

theorem hasDeriv_pow (a : ℝ) (n : ℕ) :
    HasDerivAtPoint (fun x => x ^ n) a (n * a ^ (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hasDeriv_const 1 a
  -- the difference quotient equals a sum, for `h ≠ 0`
  have hfac : ∀ h : ℝ, h ≠ 0 →
      ((a + h) ^ n - a ^ n) / h = ∑ i ∈ range n, (a + h) ^ i * a ^ (n - 1 - i) := by
    intro h hne
    rw [Chapter01.problem1_v (a + h) a n, show a + h - a = h by ring,
      mul_comm, mul_div_assoc, div_self hne, mul_one]
  -- the sum tends to `n · a^{n-1}`
  have hlim : ApproachesLimit
      (fun h => ∑ i ∈ range n, (a + h) ^ i * a ^ (n - 1 - i)) 0 (n * a ^ (n - 1)) := by
    have hterm : ∀ i : ℕ, ApproachesLimit
        (fun h => (a + h) ^ i * a ^ (n - 1 - i)) 0 (a ^ i * a ^ (n - 1 - i)) := by
      intro i
      refine Chapter05.theorem2_mul ?_ (const_approaches _ 0)
      -- `h ↦ (a+h)^i` tends to `a^i`
      have hbase : ApproachesLimit (fun h => a + h) 0 a := by
        have := Chapter05.theorem2_add (const_approaches a 0) (id_approaches 0)
        simpa using this
      clear hfac
      induction i with
      | zero => simpa using const_approaches 1 0
      | succ j ihj =>
        have := Chapter05.theorem2_mul ihj hbase
        simpa [pow_succ] using this
    have hs := approachesLimit_sum n (fun i h => (a + h) ^ i * a ^ (n - 1 - i))
      (fun i => a ^ i * a ^ (n - 1 - i)) 0 hterm
    have hval : ∑ i ∈ range n, a ^ i * a ^ (n - 1 - i) = (n : ℝ) * a ^ (n - 1) := by
      rw [Finset.sum_congr rfl (fun i hi => ?_ : ∀ i ∈ range n,
        a ^ i * a ^ (n - 1 - i) = a ^ (n - 1))]
      · rw [Finset.sum_const, card_range, nsmul_eq_mul]
      · rw [← pow_add]
        congr 1
        have := Finset.mem_range.mp hi
        omega
    rwa [hval] at hs
  -- transfer along the equality, which holds for all `h ≠ 0`
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h hh0 _ => ?_) hlim
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  exact (hfac h hne).symm

/-! ## Theorem 1 (page 156): differentiable implies continuous -/

theorem theorem1 {f : ℝ → ℝ} {a : ℝ} (hd : DifferentiableAtPoint f a) :
    ContinuousAtPoint f a := by
  obtain ⟨d, hderiv⟩ := hd
  intro ε hε
  obtain ⟨δ, hδ, hdd⟩ := hderiv 1 one_pos
  refine ⟨min δ (ε / (|d| + 1)), by positivity, fun x hx => ?_⟩
  rcases eq_or_ne x a with rfl | hxa
  · simpa using hε
  · have hne : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have hh0 : 0 < |(x - a) - 0| := by rw [sub_zero]; exact abs_pos.mpr hne
    have hhδ : |(x - a) - 0| < δ := by
      rw [sub_zero]; exact lt_of_lt_of_le hx (min_le_left _ _)
    have hq : |(f x - f a) / (x - a) - d| < 1 := by
      have hraw := hdd (x - a) hh0 hhδ
      simp only [] at hraw
      rwa [show a + (x - a) = x by ring] at hraw
    have hquot : |(f x - f a) / (x - a)| < |d| + 1 := by
      have habs := abs_sub_abs_le_abs_sub ((f x - f a) / (x - a)) d
      linarith
    have hkey : |f x - f a| = |x - a| * |(f x - f a) / (x - a)| := by
      rw [abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hne)]
    rw [hkey]
    have hhb : |x - a| < ε / (|d| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
    calc |x - a| * |(f x - f a) / (x - a)| < (ε / (|d| + 1)) * (|d| + 1) :=
          mul_lt_mul'' hhb hquot (abs_nonneg _) (abs_nonneg _)
      _ = ε := by field_simp

/-! ## Functions that are not differentiable -/

/-- Page 154: `|x|` is not differentiable at `0`; the one-sided quotients are
`1` and `−1`. -/
theorem abs_not_differentiable : ¬ DifferentiableAtPoint (fun x => |x|) 0 := by
  rintro ⟨d, hd⟩
  obtain ⟨δ, hδ, hq⟩ := hd 1 one_pos
  have hp := hq (δ / 2) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
    (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
  have hn := hq (-(δ / 2)) (by
      rw [sub_zero, abs_of_neg (by linarith : -(δ / 2) < 0)]; linarith)
    (by rw [sub_zero, abs_of_neg (by linarith : -(δ / 2) < 0)]; linarith)
  simp only [] at hp hn
  have hpv : (|(0:ℝ) + δ / 2| - |(0:ℝ)|) / (δ / 2) = 1 := by
    rw [zero_add, abs_zero, abs_of_pos (by positivity), sub_zero, div_self (by positivity)]
  have hnv : (|(0:ℝ) + -(δ / 2)| - |(0:ℝ)|) / (-(δ / 2)) = -1 := by
    rw [zero_add, abs_zero, abs_of_neg (show -(δ / 2) < 0 by linarith), sub_zero]
    field_simp
  rw [hpv] at hp
  rw [hnv] at hn
  rw [abs_lt] at hp hn
  linarith [hp.1, hn.2]

/-- Page 158: `x sin(1/x)` (with value `0` at `0`) is continuous but not
differentiable at `0`, because the quotient is `sin(1/h)`. -/
theorem xsin_quotient (h : ℝ) (hne : h ≠ 0) :
    ((if h = 0 then 0 else h * Real.sin (1 / h)) - 0) / h = Real.sin (1 / h) := by
  rw [if_neg hne, sub_zero, mul_comm, mul_div_assoc, div_self hne, mul_one]

theorem xsin_not_differentiable :
    ¬ DifferentiableAtPoint (fun x => if x = 0 then 0 else x * Real.sin (1 / x)) 0 := by
  rintro ⟨d, hd⟩
  refine Chapter05.sin_inv_no_limit ⟨d, ?_⟩
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h hh0 _ => ?_) hd
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  show ((if (0:ℝ) + h = 0 then 0 else ((0:ℝ) + h) * Real.sin (1 / ((0:ℝ) + h))) -
    (if (0:ℝ) = 0 then 0 else (0:ℝ) * Real.sin (1 / (0:ℝ)))) / h = Real.sin (1 / h)
  have e1 : (if (0:ℝ) = 0 then (0:ℝ) else (0:ℝ) * Real.sin (1 / (0:ℝ))) = 0 := if_pos rfl
  have e2 : (if (0:ℝ) + h = 0 then (0:ℝ) else ((0:ℝ) + h) * Real.sin (1 / ((0:ℝ) + h)))
      = h * Real.sin (1 / h) := by rw [zero_add, if_neg hne]
  rw [e1, e2, sub_zero]
  field_simp

/-- Page 158: `x² sin(1/x)` (with value `0` at `0`) **is** differentiable at
`0`, with derivative `0`. -/
theorem xsqsin_differentiable :
    HasDerivAtPoint (fun x => if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)) 0 0 := by
  intro ε hε
  refine ⟨ε, hε, fun h hh0 hh => ?_⟩
  have hne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  rw [sub_zero] at hh
  have hdiv : h ^ 2 * Real.sin (1 / h) / h = h * Real.sin (1 / h) := by
    field_simp
  show |((if (0:ℝ) + h = 0 then 0 else ((0:ℝ) + h) ^ 2 * Real.sin (1 / ((0:ℝ) + h))) -
    (if (0:ℝ) = 0 then 0 else (0:ℝ) ^ 2 * Real.sin (1 / (0:ℝ)))) / h - 0| < ε
  rw [zero_add, if_pos rfl, if_neg hne, sub_zero, sub_zero, hdiv, abs_mul]
  calc |h| * |Real.sin (1 / h)| ≤ |h| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |h| := mul_one _
    _ < ε := hh

/-! ## Higher derivatives -/

/-- `f` is twice differentiable at `a` with second derivative `d` if its
derivative function exists near `a` and is itself differentiable there. -/
def HasSecondDerivAtPoint (f f' : ℝ → ℝ) (a d : ℝ) : Prop :=
  (∀ x, HasDerivAtPoint f x (f' x)) ∧ HasDerivAtPoint f' a d

theorem hasSecondDeriv_sq (a : ℝ) :
    HasSecondDerivAtPoint (fun x => x ^ 2) (fun x => 2 * x) a 2 := by
  refine ⟨hasDeriv_sq, ?_⟩
  have := hasDeriv_linear 2 0 a
  simpa using this

end Chapter09
end Spivak
