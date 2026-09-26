/-
# Spivak, *Calculus*, Chapter 20 under Spivak's definition of continuity on `[a, b]`

Spivak's "continuous on `[a, b]`" (p. 116) asks only for the one-sided limits at
the endpoints, whereas `Chapter07.ContinuousOnIcc` asks for two-sided continuity
there and so constrains the function outside `[a, b]`.

Restated here with `Chapter06.ContinuousOnIccS`:

* Problem 14 (`problem14_S`): the Cauchy and Lagrange forms of the Taylor
  remainder, where the hypothesis is that `f⁽ⁿ⁺¹⁾` is continuous on `[a, x]`;
* Problem 20(a), (b) (`schwarz_le_S`, `problem20_a_S`, `problem20_b_S`): a
  function continuous on `[a, b]` whose Schwarz second derivative vanishes on
  `(a, b)` is linear there.

Theorem 4 (Taylor's Theorem) itself and Theorems 1–3 have no continuity
hypothesis on a closed interval, so nothing there needs restating.

For Problem 20 the Schwarz second derivative is a *local* condition at points of
the open interval `(a, b)`, so it transfers to the extension
(`schwarzD_transfer`); for Problem 14 the family `F` is modified only in its
`(n+1)`-st member, which changes neither the Taylor polynomial nor the remainder.
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter13ContS
import SpivakCalculus.Chapter20Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter20

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real Finset

/-! ## Problem 14: the Taylor remainder -/

/-- Problem 14 with Spivak's hypothesis: if `F 0, …, F n` are differentiable on
`[a, x]` with `(F k)' = F (k+1)` and `F (n+1)` is continuous on `[a, x]` in
Spivak's sense, the remainder has the Cauchy and the Lagrange forms. -/
theorem problem14_S {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F k) t (F (k + 1) t))
    (hc : ContinuousOnIccS (F (n + 1)) a x) :
    (∃ t ∈ Icc a x, remainder F n a x = F (n + 1) t / n.factorial * (x - t) ^ n * (x - a)) ∧
    (∃ t ∈ Icc a x, remainder F n a x =
      F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1)) := by
  classical
  obtain ⟨G, hG, hGe⟩ := Chapter06.continuousOnIcc_of_S hax.le hc
  set F₂ : ℕ → ℝ → ℝ := fun k => if k = n + 1 then G else F k with hF₂
  have hlow : ∀ k, k ≤ n → F₂ k = F k := fun k hk => by
    simp only [hF₂]; rw [if_neg (by omega)]
  have htop : F₂ (n + 1) = G := by simp only [hF₂]; simp
  have hrem : remainder F₂ n a x = remainder F n a x := by
    simp only [remainder, taylor, hlow 0 (Nat.zero_le n)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hlow k (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hF' : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F₂ k) t (F₂ (k + 1) t) := by
    intro k hk t ht
    rw [hlow k hk]
    rcases Nat.lt_or_ge (k + 1) (n + 1) with hk1 | hk1
    · rw [hlow (k + 1) (by omega)]; exact hF k hk t ht
    · have hkn : k + 1 = n + 1 := by omega
      rw [hkn, htop, hGe t ht, ← hkn]
      exact hF k hk t ht
  obtain ⟨h1, h2⟩ := problem14 hax hF' (by rw [htop]; exact hG)
  constructor
  · obtain ⟨t, ht, he⟩ := h1
    exact ⟨t, ht, by rw [← hrem, he, htop, hGe t ht]⟩
  · obtain ⟨t, ht, he⟩ := h2
    exact ⟨t, ht, by rw [← hrem, he, htop, hGe t ht]⟩

/-! ## Problem 20: the Schwarz second derivative -/

/-- The Schwarz second derivative at a point of `(a, b)` only sees the values of
the function on `[a, b]`. -/
theorem schwarzD_transfer {f g : ℝ → ℝ} {a b : ℝ} (hgf : ∀ z ∈ Icc a b, g z = f z)
    {y L : ℝ} (hy : y ∈ Ioo a b) (h : SchwarzD f y L) : SchwarzD g y L := by
  refine Chapter05.problem11 (δ₀ := min (y - a) (b - y))
    (lt_min (by linarith [hy.1]) (by linarith [hy.2])) (fun t ht0 ht => ?_) h
  rw [sub_zero] at ht0 ht
  have h1 := abs_lt.mp ht
  have h2 := min_le_left (y - a) (b - y)
  have h3 := min_le_right (y - a) (b - y)
  show (f (y + t) + f (y - t) - 2 * f y) / t ^ 2 =
    (g (y + t) + g (y - t) - 2 * g y) / t ^ 2
  rw [hgf (y + t) ⟨by linarith [h1.1], by linarith [h1.2]⟩,
    hgf (y - t) ⟨by linarith [h1.2], by linarith [h1.1]⟩,
    hgf y ⟨hy.1.le, hy.2.le⟩]

/-- The key step of Problem 20(a) with Spivak's hypothesis: `f ≤ f(a)` on
`[a, b]`. -/
theorem schwarz_le_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOnIccS f a b)
    (hfab : f a = f b) (hS : ∀ x ∈ Ioo a b, SchwarzD f x 0) : ∀ x ∈ Icc a b, f x ≤ f a := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have := schwarz_le hab hg (by rw [hgf a ⟨le_rfl, hab.le⟩, hgf b ⟨hab.le, le_rfl⟩]; exact hfab)
    (fun y hy => schwarzD_transfer hgf hy (hS y hy))
  intro x hx
  rw [← hgf x hx, ← hgf a ⟨le_rfl, hab.le⟩]
  exact this x hx

/-- Problem 20(a) with Spivak's hypothesis: continuous on `[a, b]` with
`f(a) = f(b)` and vanishing Schwarz second derivative on `(a, b)` implies
constant. -/
theorem problem20_a_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOnIccS f a b)
    (hfab : f a = f b) (hS : ∀ x ∈ Ioo a b, SchwarzD f x 0) : ∀ x ∈ Icc a b, f x = f a := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  have := problem20_a hab hg (by rw [hgf a ⟨le_rfl, hab.le⟩, hgf b ⟨hab.le, le_rfl⟩]; exact hfab)
    (fun y hy => schwarzD_transfer hgf hy (hS y hy))
  intro x hx
  rw [← hgf x hx, ← hgf a ⟨le_rfl, hab.le⟩]
  exact this x hx

/-- Problem 20(b) with Spivak's hypothesis: continuous on `[a, b]` with vanishing
Schwarz second derivative on `(a, b)` implies linear on `[a, b]`. -/
theorem problem20_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOnIccS f a b)
    (hS : ∀ x ∈ Ioo a b, SchwarzD f x 0) : ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab.le hc
  obtain ⟨m, c, h⟩ := problem20_b hab hg (fun y hy => schwarzD_transfer hgf hy (hS y hy))
  exact ⟨m, c, fun x hx => by rw [← hgf x hx]; exact h x hx⟩

end Chapter20
end Spivak
