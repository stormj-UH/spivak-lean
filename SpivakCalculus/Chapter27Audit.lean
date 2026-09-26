/-
# Spivak, *Calculus*, Chapter 27: audit additions

Audit of Chapter 27 against the printed 3rd edition (pp. 546–568) and against Spivak's
answer section (pp. 651–652).  Four discrepancies were found; each is recorded here.

1. **Problem 1(ii)** is `∑_{n=1}^∞ (1 + 2i)/2ⁿ` (the `2` is raised to the `n`-th power in
   the printed text).  `Chapter27Problems.problem1_ii` formalizes the other reading
   `∑ (1 + 2i)/(2n)`; the printed series is `Chapter27Problems.problem1_ii'`, completed
   here as `problem1_ii_printed` (it converges absolutely, hence converges).

2. **Problem 12(a)** as printed asks to show that `log(x + i) = log(1 + x²) + i(π/2 −
   arctan x)`, which is false: the real part must be `log√(1 + x²) = ½log(1 + x²)`.  The
   4th edition corrects it to `log(√(1 + x²))`.  `Chapter27ProblemsB.problem12_a` already
   proves the corrected identity; `problem12_a_as_printed_false` refutes the printed one.
   (The parenthetical hint "`π/2 − arctan x = arctan 1/x` for `x ≠ 0`" is also wrong for
   `x < 0`; the 4th edition changes it to `x > 0`.)

3. **Problem 17(d)** as printed states `∑_{k=1}^{n} kᵖ = n^{p+1}/(p+1) + ∑_{k=1}^{p}
   (b_k/k)C(p, k−1)n^{p−k+1}`; the upper limit of the left sum must be `n − 1` (the
   4th edition corrects it).  `Chapter27ProblemsC.problem17_d_1` already has `n − 1`;
   `problem17_d_as_printed_false` gives the counterexample `p = 1`, `n = 2`.

4. **The answer to Problem 3(iii)** (`∑ n! zⁿ/nⁿ`) claims the radius of convergence is
   `∞`, from "`lim ⁿ√(n! |z|ⁿ)/n ≤ lim |z|/n = 0`" — but `ⁿ√(n!)/n → 1/e`, not `0`, and
   the radius is `e`.  `Chapter27Problems.problem3_ii` proves the radius is `e`;
   `answer_3_iii_not_infinite` records that it is not `∞`.  (The 4th edition drops this
   answer; there the printed answer to "3(iii)" is in fact the answer to 3(ii).)

Two further printed slips with no mathematical content: the answer to Problem 2(i) writes
the ratio of successive terms as `((n+1)/n)²|z|` where it should be `(n/(n+1))²|z|` (the
limit `|z|` is unaffected; the 4th edition corrects it), and Problem 18(a)'s reflection
formula `φₙ(x) = (−1)ⁿφₙ(1 − x)` is stated "for `n > 1`" although it holds for every `n`
(`Chapter27ProblemsC.problem18_a_refl` proves it for all `n`; the 4th edition drops the
restriction).
-/
import SpivakCalculus.Chapter27ProblemsC

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter27

open Filter Topology Set

noncomputable section

/-- **Problem 1(ii), as printed.**  `∑_{n=1}^∞ (1 + 2i)/2ⁿ` converges absolutely, and hence
converges.  (`Chapter27Problems.problem1_ii` treats the other reading `∑ (1 + 2i)/(2n)`,
which diverges.) -/
theorem problem1_ii_printed :
    CAbsSummable (fun n => (1 + 2 * Complex.I) / 2 ^ n) ∧
    CSummable (fun n => (1 + 2 * Complex.I) / 2 ^ n) :=
  ⟨problem1_ii', abs_conv_conv problem1_ii'⟩

/-- **Problem 12(a) is false as printed (3rd ed.).**  `log(1 + x²) + i(π/2 − arctan x)` is
not a logarithm of `x + i`: at `x = 1` its exponential has absolute value `2`, while
`|1 + i| = √2`.  The correct real part is `log√(1 + x²) = ½log(1 + x²)`
(`Chapter27ProblemsB.problem12_a`). -/
theorem problem12_a_as_printed_false :
    ¬ ∀ x : ℝ, cexpS ((Real.log (1 + x ^ 2) : ℝ) +
        ((Real.pi / 2 - Real.arctan x : ℝ)) * Complex.I) = (x : ℂ) + Complex.I := by
  intro h
  have h1 := h 1
  have habs := congrArg norm h1
  rw [cexpS_eq] at habs
  have hre : (((Real.log (1 + (1 : ℝ) ^ 2) : ℝ) : ℂ) +
      ((Real.pi / 2 - Real.arctan 1 : ℝ) : ℂ) * Complex.I).re =
      Real.log (1 + (1 : ℝ) ^ 2) := by
    simp
  rw [Complex.norm_exp, hre] at habs
  have hlog : Real.exp (Real.log (1 + (1 : ℝ) ^ 2)) = 2 := by
    rw [Real.exp_log (by norm_num)]; norm_num
  rw [hlog] at habs
  have hr : ‖(((1 : ℝ) : ℂ) + Complex.I)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    norm_num
  rw [hr] at habs
  have h2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith [habs]

/-- **Problem 17(d) is false as printed (3rd ed.).**  With the upper limit `n` on the left
(instead of `n − 1`) the formula fails already for `p = 1`, `n = 2`: the left side is
`1 + 2 = 3`, the right side is `2²/2 + (b₁/1)C(1,0)·2 = 2 − 1 = 1`.
`Chapter27ProblemsC.problem17_d_1` proves the corrected formula, as printed in the
4th edition. -/
theorem problem17_d_as_printed_false :
    (∑ k ∈ Finset.Icc (1 : ℕ) 2, ((k : ℝ) ^ 1)) ≠
      (2 : ℝ) ^ (1 + 1) / (1 + 1) +
        ∑ k ∈ Finset.Icc (1 : ℕ) 1, (((bernoulli k : ℚ) : ℝ) / k) *
          (Nat.choose 1 (k - 1) : ℝ) * (2 : ℝ) ^ (1 - k + 1) := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} from rfl]
  norm_num [bernoulli_one]

/-- **The answer to Problem 3(iii) is wrong.**  `∑ n! zⁿ/nⁿ` does *not* have radius of
convergence `∞`; its radius is `e` (`Chapter27Problems.problem3_ii`). -/
theorem answer_3_iii_not_infinite :
    ¬ IsRadius (fun n : ℕ => (n.factorial : ℂ) / (n : ℂ) ^ n) ⊤ := by
  intro h
  have := isRadius_unique problem3_ii h
  exact (ENNReal.ofReal_ne_top) this

end

end Chapter27
end Spivak
