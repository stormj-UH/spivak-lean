/-
# Spivak, *Calculus*, 4th edition, Chapter 26: the changed problems

The 4th edition's Chapter 26 (pp. 541–554) has the same text and the same ten problems as
the 3rd edition (pp. 532–545); see `docs/fourth/chapter26.md` for the concordance.  The only
mathematical change is in the **hint to Problem 4(c)**, which the 4th edition replaces:

> 3rd ed.: "First write `f(x) = xᵏ g(x)`, where `g(x) ≠ 0` for all `x`.  Then `k` must be
>   even (why?), and `g(x) > 0` for all `x`.  Now use Problem 3(b)."
> 4th ed.: "First write `f(x) = ∏ᵢ₌₁ᵏ (x − aᵢ)² g(x)`, where `g(x) > 0` for all `x`.  Then
>   use Problem 3(b)."

`problem4_c_hint` proves the 4th edition's factorization: every nonzero real polynomial `f`
with `f ≥ 0` is `∏ᵢ (X − aᵢ)² · g` with `g` strictly positive everywhere.  (The 3rd
edition's hint is `Chapter26Problems.problem4_c_even` and `problem4_c_pos`, and the
conclusion of the problem itself — unchanged in the 4th edition — is
`Chapter26Problems.problem4_c`.)  `problem4_c_from_hint` closes the 4th edition's argument:
the hint plus Problem 3(b) gives the problem.

Problem 7's preamble now says explicitly "for `m₁, …, m_k > 0`"; the existing
`Chapter26Problems.problem7_b` and `problem7_c` already carry that hypothesis, so nothing
new is needed.
-/
import SpivakCalculus.Chapter26Problems

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter26

open Polynomial Spivak.Chapter26

noncomputable section

/-- **Problem 4(c), the 4th edition's hint.**  If `f ≠ 0` is a real polynomial with
`f(x) ≥ 0` for all `x`, then `f = ∏ᵢ₌₁ᵏ (X − aᵢ)² · g` for some reals `a₁, …, a_k` and a
polynomial `g` with `g(x) > 0` for all `x`. -/
theorem problem4_c_hint : ∀ (n : ℕ) (f : ℝ[X]), f.natDegree = n → f ≠ 0 →
    (∀ x, 0 ≤ f.eval x) →
    ∃ (k : ℕ) (a : Fin k → ℝ) (g : ℝ[X]),
      f = (∏ i, (X - C (a i)) ^ 2) * g ∧ ∀ x, 0 < g.eval x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hd hf0 hf
    by_cases hroot : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := hroot
      obtain ⟨h, hfe, hh⟩ := double_root hf hr
      have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [hfe, h0, mul_zero])
      have hlt : h.natDegree < n := by
        rw [← hd, hfe]
        exact natDegree_lt_of_mul (by rw [natDegree_pow, natDegree_X_sub_C]; norm_num) hh0
          (pow_ne_zero 2 (X_sub_C_ne_zero r))
      obtain ⟨k, a, g, hge, hgp⟩ := ih _ hlt h rfl hh0 hh
      refine ⟨k + 1, Fin.cons r a, g, ?_, hgp⟩
      rw [hfe, hge, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · push Not at hroot
      refine ⟨0, Fin.elim0, f, by simp, fun x => ?_⟩
      exact lt_of_le_of_ne (hf x) (Ne.symm (hroot x))

/-- A product of squares `∏ (X − aᵢ)²` is a sum of squares. -/
theorem isSOS_prod_sq : ∀ (k : ℕ) (a : Fin k → ℝ), IsSOS (∏ i, (X - C (a i)) ^ 2)
  | 0, _ => by simpa using isSOS_const (c := 1) zero_le_one
  | k + 1, a => by
      rw [Fin.prod_univ_succ]
      exact problem4_b (isSOS_sq _) (isSOS_prod_sq k fun i => a i.succ)

/-- **Problem 4(c) from the 4th edition's hint.**  Granting the factorization and
Problem 3(b) (through `Chapter26Problems.problem4_c`, which supplies that a polynomial with
no real root is a sum of squares), `f ≥ 0` implies `f` is a sum of squares. -/
theorem problem4_c_from_hint {f : ℝ[X]} (hf : ∀ x, 0 ≤ f.eval x) : IsSOS f := by
  by_cases hf0 : f = 0
  · rw [hf0]; exact isSOS_zero
  obtain ⟨k, a, g, hfe, hgp⟩ := problem4_c_hint f.natDegree f rfl hf0 hf
  rw [hfe]
  exact problem4_b (isSOS_prod_sq k a) (problem4_c g.natDegree g rfl fun x => (hgp x).le)

end

end Chapter26
end Fourth
end Spivak
