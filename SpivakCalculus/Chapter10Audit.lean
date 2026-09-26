/-
# Spivak, *Calculus*, Chapter 10: audit additions

Checked against the printed book (pp. 166–184).  Additions:

* Problem 18 (Leibniz's formula) only assumes that `f⁽ⁿ⁾(a)` and `g⁽ⁿ⁾(a)` exist; the
  existing `problem18` assumes every derivative exists everywhere.  `problem18_local`
  proves the formula under Spivak's hypotheses (`f, …, f⁽ⁿ⁻¹⁾` exist on an interval around
  `a`, and `f⁽ⁿ⁻¹⁾` is differentiable at `a`), via the pointwise step `leibniz_step`.
* Problem 28: Spivak's second expression, `(-1)ᵏ k! C(n+k-1, k-1) x⁻ⁿ⁻ᵏ`, is a misprint;
  the correct binomial form is `(-1)ᵏ k! C(n+k-1, k) x⁻ⁿ⁻ᵏ` (`problem28_binom`), and the
  printed one is refuted (`problem28_printed_false`).
* Problem 17(b), "consequently `𝒟(f ∘ g) = 𝒟g`" (`problem17_b_comp`).
-/
import SpivakCalculus.Chapter10Problems

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter10

open Chapter05 Chapter06 Chapter09 Real

/-- The Leibniz sum `∑_{k=0}^{m} C(m,k) F k · G (m-k)`. -/
noncomputable def leibnizSum (F G : ℕ → ℝ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (F k y * G (m - k) y)

theorem leibnizSum_zero (F G : ℕ → ℝ → ℝ) (y : ℝ) : leibnizSum F G 0 y = F 0 y * G 0 y := by
  simp [leibnizSum]

/-- The pointwise step of Leibniz's formula: if `F 0, …, F n` and `G 0, …, G n` have
derivatives `F 1, …, F (n+1)` and `G 1, …, G (n+1)` at `x`, then the `n`-th Leibniz sum
has the `(n+1)`-st as its derivative at `x`. -/
theorem leibniz_step {F G : ℕ → ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hF : ∀ k ≤ n, HasDerivAtPoint (F k) x (F (k + 1) x))
    (hG : ∀ k ≤ n, HasDerivAtPoint (G k) x (G (k + 1) x)) :
    HasDerivAtPoint (leibnizSum F G n) x (leibnizSum F G (n + 1) x) := by
  have h := hasDeriv_finset_sum (Finset.range (n + 1)) (x := x)
    (F := fun k y => (n.choose k : ℝ) * (F k y * G (n - k) y))
    (fun k hk => theorem5 _ (theorem4
      (hF k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (hG (n - k) (Nat.sub_le n k))))
  unfold leibnizSum
  convert h using 1
  rw [Finset.sum_choose_succ_mul (fun i j => F i x * G j x) n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - k = n - k + 1 by omega]
  ring

/-- **Problem 18 (Leibniz's formula), with Spivak's hypotheses.**  Let `n ≥ 1`, and let
`F 0 = f`, `F 1 = f'`, …: `F k` is differentiable with derivative `F (k+1)` on
`(a - δ, a + δ)` for `k + 1 < n`, and `F (n-1)` has derivative `F n a` at `a` (that is,
`f⁽ⁿ⁾(a)` exists); likewise for `G`.  Then the Leibniz sums `H m = ∑ C(m,k) F k · G (m-k)`
(with `H 0 = f·g`) are the successive derivatives of `f·g` in the same sense, so
`(f·g)⁽ⁿ⁾(a) = H n a = ∑_{k=0}^{n} C(n,k) f⁽ᵏ⁾(a) g⁽ⁿ⁻ᵏ⁾(a)`. -/
theorem problem18_local {F G : ℕ → ℝ → ℝ} {n : ℕ} {a δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    (hF : ∀ k, k + 1 < n → ∀ x, |x - a| < δ → HasDerivAtPoint (F k) x (F (k + 1) x))
    (hFa : HasDerivAtPoint (F (n - 1)) a (F n a))
    (hG : ∀ k, k + 1 < n → ∀ x, |x - a| < δ → HasDerivAtPoint (G k) x (G (k + 1) x))
    (hGa : HasDerivAtPoint (G (n - 1)) a (G n a)) :
    (∀ y, leibnizSum F G 0 y = F 0 y * G 0 y) ∧
      (∀ m, m + 1 < n → ∀ x, |x - a| < δ →
        HasDerivAtPoint (leibnizSum F G m) x (leibnizSum F G (m + 1) x)) ∧
      HasDerivAtPoint (leibnizSum F G (n - 1)) a (leibnizSum F G n a) := by
  refine ⟨leibnizSum_zero F G, fun m hm x hx => ?_, ?_⟩
  · exact leibniz_step (fun k hk => hF k (by omega) x hx) (fun k hk => hG k (by omega) x hx)
  · have ha : |a - a| < δ := by simpa using hδ
    have e : n - 1 + 1 = n := by omega
    have := leibniz_step (F := F) (G := G) (n := n - 1) (x := a)
      (fun k hk => by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact hF k h a ha
        · have : k = n - 1 := by omega
          subst this; rw [e]; exact hFa)
      (fun k hk => by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact hG k h a ha
        · have : k = n - 1 := by omega
          subst this; rw [e]; exact hGa)
    rwa [e] at this

/-- Problem 28, the binomial form, corrected: `n(n+1)⋯(n+k-1) = (n+k-1)!/(n-1)! =
k! C(n+k-1, k)`, so `f⁽ᵏ⁾(x) = (-1)ᵏ k! C(n+k-1, k) x⁻ⁿ⁻ᵏ` for `f(x) = x⁻ⁿ`
(the successive derivatives are those of `problem28`).

**Correction to Spivak:** the book prints `C(n+k-1, k-1)`; see `problem28_printed_false`. -/
theorem problem28_binom {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n.ascFactorial k : ℝ) = k.factorial * (n + k - 1).choose k ∧
      (n - 1).factorial * n.ascFactorial k = (n + k - 1).factorial := by
  refine ⟨by exact_mod_cast Nat.ascFactorial_eq_factorial_mul_choose' n k,
    problem28_formula hn⟩

/-- The printed form `(-1)ᵏ k! C(n+k-1, k-1) x⁻ⁿ⁻ᵏ` of Problem 28 is wrong: for
`f(x) = 1/x` (`n = 1`) and `k = 2`, `f''(x) = 2/x³`, while the printed coefficient is
`2! C(2, 1) = 4`. -/
theorem problem28_printed_false :
    (1 : ℕ).ascFactorial 2 = 2 ∧ Nat.factorial 2 * Nat.choose (1 + 2 - 1) (2 - 1) = 4 ∧
      ¬ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        n.ascFactorial k = k.factorial * (n + k - 1).choose (k - 1) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := h 1 2 le_rfl (by norm_num)
  revert this; decide

/-- Problem 17(b), the consequence: if `𝒟f = 0` (as for a Möbius transformation), then
`𝒟(f ∘ g) = 𝒟g`, by Problem 17(a). -/
theorem problem17_b_comp {f1 f2 f3 g1 g2 g3 : ℝ} (hf : f1 ≠ 0) (hg : g1 ≠ 0)
    (hD : schwarzian f1 f2 f3 = 0) :
    schwarzian (f1 * g1) (f2 * g1 ^ 2 + f1 * g2) (f3 * g1 ^ 3 + 3 * f2 * g1 * g2 + f1 * g3) =
      schwarzian g1 g2 g3 := by
  rw [problem17_a hf hg, hD, zero_mul, zero_add]

end Chapter10
end Spivak
