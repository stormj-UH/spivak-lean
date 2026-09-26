/-
# Spivak, *Calculus*, Chapter 24: audit corrections

Statements re-checked against the printed book (3rd edition, pp. 508–516):

* **Problem 1(v)** is printed `fₙ(x) = e^{-x²}/n` on `ℝ` (a text-style fraction with numerator
  `e^{-x²}`), not `e^{-x²/n}` as read from the OCR text (`Chapter24Problems.problem1_v` treats
  that other reading). The printed sequence converges to `0` uniformly on `ℝ`: `problem1_v'`.
* **Problem 10(b)**: Spivak's bound `f(1/N) ≥ 1/4` holds for *every* `N ≥ 1`, not only for
  perfect squares (`Chapter24Problems.problem10_b`): `problem10_b'`. With `k = ⌊√N⌋`, the terms
  with `n ≤ k` contribute at least `k(k+1)/(4N)` and those with `n > k` at least
  `N/(4(k+1)²)`, and `k(k+1)/N + N/(k+1)² ≥ 1`.
-/
import SpivakCalculus.Chapter24ProblemsC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter24

open Set Filter Topology Chapter05 Chapter06 Chapter09 Chapter22 Chapter23

/-- **Problem 1 (v)**, as printed: `fₙ(x) = e^{-x²}/n` on `ℝ` converges to `0`, and uniformly
(`0 < fₙ(x) ≤ 1/n`). -/
theorem problem1_v' :
    PtwiseLimOn (fun n x => Real.exp (-x ^ 2) / n) (fun _ => 0) univ ∧
      UnifLimOn (fun n x => Real.exp (-x ^ 2) / n) (fun _ => 0) univ := by
  have hu : UnifLimOn (fun n x => Real.exp (-x ^ 2) / n) (fun _ => 0) univ := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun x _ n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNn : (N : ℝ) < n := by exact_mod_cast hn
    have he : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hpos : 0 < Real.exp (-x ^ 2) / n := by positivity
    rw [zero_sub, abs_neg, abs_of_pos hpos, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  exact ⟨hu.ptwise, hu⟩

/-- `k(k+1)/N + N/(k+1)² ≥ 1` for `k ≥ 1`, `N > 0`, in cleared form. -/
theorem p10_quad (k N : ℝ) (hk : 1 ≤ k) :
    N * ((k + 1) ^ 2) ≤ k * (k + 1) * (k + 1) ^ 2 + N ^ 2 := by
  nlinarith [sq_nonneg (2 * N - (k + 1) ^ 2), mul_nonneg (show (0:ℝ) ≤ (k + 1) ^ 3 by positivity)
    (show (0:ℝ) ≤ 3 * k - 1 by linarith)]

/-- `∑_{n=1}^k n = k(k+1)/2`. -/
theorem p10_sum_id (k : ℕ) : ∑ n ∈ Finset.Icc 1 k, (n : ℝ) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

/-- **Problem 10 (b)**, as printed: `f(1/N) ≥ 1/4` for **every** `N ≥ 1`. -/
theorem problem10_b' (N : ℕ) (hN : 1 ≤ N) : 1 / 4 ≤ p10F (1 / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set k := Nat.sqrt N with hkdef
  have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by simpa using hN)
  have hkN : k * k ≤ N := Nat.sqrt_le N
  have hNk : N < (k + 1) * (k + 1) := Nat.lt_succ_sqrt N
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkNR : (k : ℝ) * k ≤ N := by exact_mod_cast hkN
  have hNkR : (N : ℝ) < (k + 1) * (k + 1) := by exact_mod_cast hNk
  have hnn : ∀ n ≥ 1, 0 ≤ p10f n (1 / N) := fun n _ => by unfold p10f; positivity
  have hS := sumsTo_ssum (p10_summable (show (0:ℝ) < 1 / N by positivity))
  -- the value of each term
  have hterm : ∀ n : ℕ, p10f n (1 / N) = n * N / (N ^ 2 + n ^ 4) := fun n => by
    unfold p10f; field_simp
  -- lower bound for every partial sum with `M ≥ k + 1`
  have hbound : ∀ M : ℕ, k + 1 ≤ M →
      (k : ℝ) * (k + 1) / (4 * N) + N / 2 * ((1 / ((k : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2)
        ≤ p10F (1 / N) := by
    intro M hM
    refine le_trans ?_ (psum_le_ssum hnn hS M)
    unfold psum
    rw [show Finset.Icc 1 M = Finset.Ioc 0 M by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
      ← Finset.sum_Ioc_consecutive _ (show 0 ≤ k by omega) (show k ≤ M by omega)]
    have hI1 : Finset.Ioc 0 k = Finset.Icc 1 k := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hI2 : Finset.Ioc k M = Finset.Icc (k + 1) M := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hI1, hI2]
    have hhead : (k : ℝ) * (k + 1) / (4 * N) ≤ ∑ n ∈ Finset.Icc 1 k, p10f n (1 / N) := by
      calc (k : ℝ) * (k + 1) / (4 * N) = ∑ n ∈ Finset.Icc 1 k, (n : ℝ) / (2 * N) := by
            rw [← Finset.sum_div, p10_sum_id]; field_simp; ring
        _ ≤ ∑ n ∈ Finset.Icc 1 k, p10f n (1 / N) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Icc] at hn
            have hnk : (n : ℝ) ≤ k := by exact_mod_cast hn.2
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
            have h4 : (n : ℝ) ^ 4 ≤ (N : ℝ) ^ 2 := by
              have h2 : (n : ℝ) ^ 2 ≤ N := by nlinarith
              nlinarith
            rw [hterm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ n * N by positivity)]
    have htail : N / 2 * ((1 / ((k : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2) ≤
        ∑ n ∈ Finset.Icc (k + 1) M, p10f n (1 / N) := by
      have h2 := p10_tail (k + 1) (by omega) M hM
      push_cast at h2
      calc N / 2 * ((1 / ((k : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2)
          ≤ N / 2 * ∑ n ∈ Finset.Icc (k + 1) M, 1 / (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ∑ n ∈ Finset.Icc (k + 1) M, (N : ℝ) / (2 * n ^ 3) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have : (0 : ℝ) < n := by
              have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 0 < n by omega)
            field_simp
        _ ≤ ∑ n ∈ Finset.Icc (k + 1) M, p10f n (1 / N) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_Icc] at hn
            have hnk : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
            have hn0 : (0 : ℝ) < n := by linarith
            have h4 : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
              have h2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              nlinarith
            rw [hterm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ n * N by positivity)]
    linarith
  -- the combined bound `k(k+1)/(4N) + N/(4(k+1)²) ≥ 1/4`
  have hq := p10_quad k N hkR
  have hmain : 1 / 4 ≤ (k : ℝ) * (k + 1) / (4 * N) + N / (4 * ((k : ℝ) + 1) ^ 2) := by
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  -- let `M → ∞`
  by_contra hlt
  push Not at hlt
  set F := p10F (1 / N)
  have hgap : 0 < (k : ℝ) * (k + 1) / (4 * N) + N / (4 * ((k : ℝ) + 1) ^ 2) - F := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / ((k : ℝ) * (k + 1) / (4 * N) +
    N / (4 * ((k : ℝ) + 1) ^ 2) - F) + k + 1)
  have hMk : k + 1 ≤ M := by
    have : (k : ℝ) + 1 < M := by
      have : 0 ≤ (N : ℝ) / ((k : ℝ) * (k + 1) / (4 * N) + N / (4 * ((k : ℝ) + 1) ^ 2) - F) :=
        by positivity
      linarith
    exact_mod_cast this.le
  have hb := hbound M hMk
  have hM1 : (N : ℝ) / ((k : ℝ) * (k + 1) / (4 * N) + N / (4 * ((k : ℝ) + 1) ^ 2) - F) <
      (M : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ hgap] at hM1
  have hM1' : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [(show (0:ℝ) ≤ M by positivity)]
  have hsmall : (N : ℝ) / (4 * ((M : ℝ) + 1) ^ 2) <
      (k : ℝ) * (k + 1) / (4 * N) + N / (4 * ((k : ℝ) + 1) ^ 2) - F := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hexp : (k : ℝ) * (k + 1) / (4 * N) + N / 2 * ((1 / ((k : ℝ) + 1) ^ 2 - 1 / ((M : ℝ) + 1) ^ 2) / 2)
      = (k : ℝ) * (k + 1) / (4 * N) + N / (4 * ((k : ℝ) + 1) ^ 2) - N / (4 * ((M : ℝ) + 1) ^ 2) := by
    field_simp; ring
  linarith

end Chapter24
end Spivak
