/-
# Spivak, *Calculus*, Chapter 27: problems 17–19

* 17: the Bernoulli numbers and the "difference operator".  For a polynomial function with
  derivative sequence `F` (`PolyD`), `f'(x) = ∑ (b_k/k!)[f⁽ᵏ⁾(x+1) − f⁽ᵏ⁾(x)]`
  (`problem17_a`), its summed form (`problem17_b`), the integral form (`problem17_c`) and the
  power sums `∑ kᵖ` (`problem17_d_1`, `problem17_d_2`).
* 18: the Bernoulli polynomials `φₙ` (`phi`), their values, derivative and reflection formula
  (`problem18_a_*`); the Euler–Maclaurin identity with the Taylor remainders `Rem`
  (`problem18_b`), its integral form (`problem18_c`), the **Euler–Maclaurin Summation Formula**
  (`problem18_d`) with remainder `SRem`, and the periodic function `ψ_N` (`psi`) with
  `S_N(x,n) = −∫ ψ_N(x−t)/N!·f⁽ᴺ⁺¹⁾(t) dt` (`problem18_e`, `problem18_e_int`).
* 19: **Stirling's Formula**.  The one-interval computation `∫_k^{k+1} ψ₂(t)/(2t²) dt`
  (`sInt_step`), (a) the log-sum identity, (b) `log(n!/n^{n+1/2}e^{−n+1/12n}) = 11/12 + ∫₁ⁿ`,
  (c) the improper integral `β`, the constant `α = e^{β+11/12}` and
  `log(n!/(αn^{n+1/2}e^{−n+1/12n})) = −∫_n^∞` (`problem19_c`), (d) `α = √(2π)`
  (`problem19_d`), (e) `∫₀^{1/2}φ₂ = ∫₀¹φ₂ = 0` and positivity of the tail, (f) `max|φ₂| = 1/6`
  and `|∫_n^∞| < 1/(12n)`, and (g) the two-sided estimate
  `√(2π)n^{n+1/2}e^{−n} < n! < √(2π)n^{n+1/2}e^{−n+1/(12n)}` (`problem19_g`).
-/

import SpivakCalculus.Chapter27ProblemsB

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace Spivak
namespace Chapter27

open Filter Topology Set Chapter22 Chapter23 Chapter09 MeasureTheory
open Chapter26 (CSeqLim Lim ContAt CHasDeriv CDifferentiableAt cHasDeriv_iff contAt_iff_continuousAt)

noncomputable section

/-! ## Problem 17: the Bernoulli numbers and the "difference operator"

A *polynomial derivative sequence* `PolyD F N`: `F 0` is the function, `(F k)' = F (k+1)`, and
`F k = 0` for `k > N` (so `F 0` is a polynomial function of degree `≤ N`). -/

/-- `F` is the sequence of derivatives of a polynomial function of degree `≤ N`. -/
def PolyD (F : ℕ → ℝ → ℝ) (N : ℕ) : Prop :=
  Chapter20.DerivSeq F ∧ ∀ k, N < k → ∀ x, F k x = 0

theorem PolyD.shift {F : ℕ → ℝ → ℝ} {N : ℕ} (h : PolyD F N) (m : ℕ) :
    PolyD (fun k => F (m + k)) N :=
  ⟨fun k x => by
    have h1 := h.1 (m + k) x
    show HasDerivAtPoint (F (m + k)) x (F (m + (k + 1)) x)
    rw [show m + (k + 1) = m + k + 1 from by omega]
    exact h1,
   fun k hk x => h.2 (m + k) (by omega) x⟩

/-- **Taylor's Theorem with vanishing remainder** for a polynomial function:
`f(x+1) = ∑_{n ≤ N} f⁽ⁿ⁾(x)/n!`. -/
theorem taylor_exact {F : ℕ → ℝ → ℝ} {N : ℕ} (h : PolyD F N) (x : ℝ) :
    F 0 (x + 1) = ∑ n ∈ Finset.range (N + 1), F n x / n.factorial := by
  have hlt : x < x + 1 := by linarith
  have hF : ∀ k ≤ N, ∀ t ∈ Icc x (x + 1), HasDerivAtPoint (F k) t (F (k + 1) t) :=
    fun k _ t _ => h.1 k t
  obtain ⟨-, ⟨t, ht, hlag⟩, -⟩ := Chapter20.theorem4 hlt hF
  rw [h.2 (N + 1) (by omega) t] at hlag
  simp only [zero_div, zero_mul] at hlag
  have hrem : Chapter20.remainder F N x (x + 1) = 0 := hlag
  rw [Chapter20.remainder] at hrem
  have htay : Chapter20.taylor F N x (x + 1) = ∑ n ∈ Finset.range (N + 1), F n x / n.factorial := by
    rw [Chapter20.taylor]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp
  linarith [hrem, htay.symm ▸ hrem]

/-- The difference `f⁽ᵐ⁾(x+1) − f⁽ᵐ⁾(x) = ∑_{n=1}^{N} f⁽ᵐ⁺ⁿ⁾(x)/n!` (Spivak's `(∗)`). -/
theorem diff_expansion {F : ℕ → ℝ → ℝ} {N : ℕ} (h : PolyD F N) (m : ℕ) (x : ℝ) :
    F m (x + 1) - F m x = ∑ n ∈ Finset.Ico 1 (N + 1), F (m + n) x / n.factorial := by
  have hs := taylor_exact (h.shift m) x
  simp only [Nat.add_zero] at hs
  rw [hs, Finset.sum_range_succ' (fun n => F (m + n) x / n.factorial) N,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right,
    Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show m + (i + 1) = m + (1 + i) by omega, show i + 1 = 1 + i by omega]

/-- The inner Bernoulli sum `∑_{k<j} b_k/(k!(j−k)!) = (1/j!)∑_{k<j} C(j,k) b_k` is `1` for `j = 1`
and `0` otherwise. -/
theorem bern_inner (j : ℕ) :
    ∑ k ∈ Finset.range j, (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) =
      if j = 1 then 1 else 0 := by
  have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hsum : ∑ k ∈ Finset.range j, ((j.choose k : ℚ) * bernoulli k) = if j = 1 then 1 else 0 :=
    sum_bernoulli j
  have hcast : ∑ k ∈ Finset.range j, ((j.choose k : ℝ) * ((bernoulli k : ℚ) : ℝ)) =
      ((if j = 1 then (1 : ℚ) else 0 : ℚ) : ℝ) := by
    rw [← hsum]
    push_cast
    rfl
  have hterm : ∀ k ∈ Finset.range j,
      (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) =
        (1 / j.factorial) * ((j.choose k : ℝ) * ((bernoulli k : ℚ) : ℝ)) := by
    intro k hk
    have hkj : k ≤ j := (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hc : ((j.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((j - k).factorial : ℝ) =
        (j.factorial : ℝ) := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hkj)
    have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : ((j - k).factorial : ℝ) ≠ 0 := by exact_mod_cast (j - k).factorial_ne_zero
    field_simp
    linear_combination (-((bernoulli k : ℚ) : ℝ)) * hc
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcast]
  split_ifs with hj1
  · subst hj1; norm_num
  · simp

/-- **Problem 17 (a).** For a polynomial function `f` (with derivative sequence `F`),
`f'(x) = ∑_{k} (b_k/k!)·[f⁽ᵏ⁾(x+1) − f⁽ᵏ⁾(x)]` — the identity `(∗∗)`. -/
theorem problem17_a {F : ℕ → ℝ → ℝ} {N : ℕ} (h : PolyD F N) (x : ℝ) :
    F 1 x = ∑ k ∈ Finset.range (N + 1),
      (bernoulli k : ℝ) / k.factorial * (F k (x + 1) - F k x) := by
  -- expand each difference and reindex the double sum by `j = k + n`
  have hstep : ∀ k ∈ Finset.range (N + 1),
      (bernoulli k : ℝ) / k.factorial * (F k (x + 1) - F k x) =
      ∑ j ∈ Finset.range (N + 1),
        (if k < j then (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x else 0) := by
    intro k hk
    rw [diff_expansion h k, Finset.mul_sum]
    -- map `n ↦ k + n`
    have hmap : ∑ n ∈ Finset.Ico 1 (N + 1),
        (bernoulli k : ℝ) / k.factorial * (F (k + n) x / n.factorial) =
        ∑ j ∈ Finset.Ico (k + 1) (k + N + 1),
          (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show N + 1 - 1 = N by omega, show k + N + 1 - (k + 1) = N by omega]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : k + 1 + i - k = 1 + i := by omega
      rw [this]
      have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have h2 : ((1 + i).factorial : ℝ) ≠ 0 := by exact_mod_cast (1 + i).factorial_ne_zero
      rw [show k + (1 + i) = k + 1 + i by omega]
      field_simp
    rw [hmap]
    -- terms with `j > N` vanish
    have hsub : Finset.Ico (k + 1) (N + 1) ⊆ Finset.Ico (k + 1) (k + N + 1) :=
      Finset.Ico_subset_Ico le_rfl (by omega)
    have hvanish : ∀ j ∈ Finset.Ico (k + 1) (k + N + 1), j ∉ Finset.Ico (k + 1) (N + 1) →
        (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x = 0 := by
      intro j hj hj'
      simp only [Finset.mem_Ico, not_and, not_lt] at hj hj'
      rw [h.2 j (by omega) x, mul_zero]
    rw [← Finset.sum_subset hsub hvanish]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.range (N + 1),
        (if k < j then (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x else 0) =
      (if j = 1 then 1 else 0) * F j x := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hset : Finset.filter (fun k => k < j) (Finset.range (N + 1)) = Finset.range j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, ← Finset.sum_mul, bern_inner j]
  rw [Finset.sum_congr rfl hinner]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [h.2 1 (by omega) x]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj; simp [hj]
    · intro h1
      exact absurd (Finset.mem_range.mpr (by omega : 1 < N + 1)) h1

/-- **Problem 17 (b).** `f'(0) + ⋯ + f'(n) = ∑_k (b_k/k!)[f⁽ᵏ⁾(n+1) − f⁽ᵏ⁾(0)]`. -/
theorem problem17_b {F : ℕ → ℝ → ℝ} {N : ℕ} (h : PolyD F N) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), F 1 (i : ℝ) =
      ∑ k ∈ Finset.range (N + 1),
        (bernoulli k : ℝ) / k.factorial * (F k ((n : ℝ) + 1) - F k 0) := by
  induction n with
  | zero =>
    simpa using problem17_a h 0
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [problem17_a h ((n : ℝ) + 1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring

/-- **Problem 17 (c).** For a polynomial function `g = f'` (so `f` is a primitive of `g`),
`g(0) + ⋯ + g(n) = ∫₀^{n+1} g + ∑_{k≥1} (b_k/k!)[g⁽ᵏ⁻¹⁾(n+1) − g⁽ᵏ⁻¹⁾(0)]`. -/
theorem problem17_c {F : ℕ → ℝ → ℝ} {N : ℕ} (h : PolyD F N) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), F 1 (i : ℝ) =
      Chapter13.integral (F 1) 0 ((n : ℝ) + 1) +
        ∑ k ∈ Finset.Ico 1 (N + 1),
          (bernoulli k : ℝ) / k.factorial * (F k ((n : ℝ) + 1) - F k 0) := by
  have hb := problem17_b h n
  have hcont : Chapter14.Cont (F 1) := Chapter14.cont_of_deriv (g' := F 2) (fun x => h.1 1 x)
  have hint : Chapter13.integral (F 1) 0 ((n : ℝ) + 1) = F 0 ((n : ℝ) + 1) - F 0 0 := by
    have hconst := Chapter11.const_of_deriv_zero
      (f := fun y => Chapter13.integral (F 1) 0 y - F 0 y) (fun x => by
        have h1 := Chapter14.ftc_global hcont 0 x
        have := Chapter10.sub_deriv h1 (h.1 0 x)
        simpa using this) ((n : ℝ) + 1) 0
    simp only [Chapter14.integral_self] at hconst
    linarith
  rw [hb, hint, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ N + 1)]
  simp

/-! ### Problem 17 (d): the power sums -/

/-- The derivative sequence of `g(x) = x^p`, with the primitive `x^{p+1}/(p+1)` in position `0`:
`F(k+1)(x) = p(p−1)⋯(p−k+1)x^{p−k}`. -/
def powD (p : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun x => x ^ (p + 1) / (p + 1)
  | (k + 1) => fun x => (p.descFactorial k : ℝ) * x ^ (p - k)

theorem powD_one (p : ℕ) : powD p 1 = fun x => x ^ p := by
  funext x; simp [powD]

theorem polyD_powD (p : ℕ) : PolyD (powD p) (p + 1) := by
  constructor
  · intro k x
    rcases k with _ | k
    · apply Bridge.of_hasDerivAt
      have h : HasDerivAt (fun y : ℝ => y ^ (p + 1) / ((p : ℝ) + 1))
          (((p : ℝ) + 1) * x ^ p / ((p : ℝ) + 1)) x := by
        simpa using ((hasDerivAt_pow (p + 1) x).div_const ((p : ℝ) + 1))
      have hp : ((p : ℝ) + 1) ≠ 0 := by positivity
      have e : ((p : ℝ) + 1) * x ^ p / ((p : ℝ) + 1) = x ^ p := by field_simp
      rw [e] at h
      have e2 : powD p 1 x = x ^ p := by simp [powD]
      rw [e2]
      convert h using 1
      simp [powD]
    · apply Bridge.of_hasDerivAt
      have h : HasDerivAt (fun y : ℝ => (p.descFactorial k : ℝ) * y ^ (p - k))
          ((p.descFactorial k : ℝ) * (((p - k : ℕ) : ℝ) * x ^ (p - k - 1))) x :=
        (hasDerivAt_pow (p - k) x).const_mul _
      have e : (p.descFactorial k : ℝ) * (((p - k : ℕ) : ℝ) * x ^ (p - k - 1)) =
          powD p (k + 1 + 1) x := by
        simp only [powD]
        rw [Nat.descFactorial_succ, show p - (k + 1) = p - k - 1 by omega]
        push_cast
        ring
      rw [← e]
      exact h
  · intro k hk x
    rcases k with _ | k
    · omega
    · simp only [powD]
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

theorem powD_zero_at_zero {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    powD p k 0 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [powD]
  rw [zero_pow (by omega : p - j ≠ 0), mul_zero]

/-- The coefficient identity `b_k/k! · p(p−1)⋯(p−k+2) = (b_k/k)·C(p, k−1)`. -/
theorem powD_coeff {p k : ℕ} (hk : 1 ≤ k) :
    (bernoulli k : ℝ) / k.factorial * (p.descFactorial (k - 1) : ℝ) =
      (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Problem 17 (d).** `∑_{k=1}^{n−1} kᵖ = n^{p+1}/(p+1) + ∑_{k=1}^{p} (b_k/k)C(p,k−1)n^{p−k+1}`.

**Correction to Spivak:** the 3rd edition prints `∑_{k=1}^{n}` on the left, which is false
(take `p = 1`, `n = 2`); the upper limit must be `n − 1`, as the 4th edition has it.  See
`Chapter27Audit.problem17_d_as_printed_false`.

**Correction to Spivak:** as printed, the first formula of Problem 17(d) has upper limit `n` on the
left; with the `+ n^p/2` of the second formula it must be `n − 1` (equivalently, the sum
`∑_{i<n} iᵖ`), since the two displays differ exactly by the term `nᵖ`. -/
theorem problem17_d_1 (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ p =
      (n : ℝ) ^ (p + 1) / (p + 1) +
        ∑ k ∈ Finset.Icc 1 p, (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) *
          (n : ℝ) ^ (p - k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : ∀ k ∈ Finset.Icc 1 p, (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) *
        ((0 : ℕ) : ℝ) ^ (p - k + 1) = 0 := by
      intro k hk
      rw [Nat.cast_zero, zero_pow (by omega), mul_zero]
    rw [Finset.sum_congr rfl hz]
    simp [zero_pow (show p + 1 ≠ 0 by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hc := problem17_c (polyD_powD p) m
    rw [powD_one] at hc
    have hsum : ∑ i ∈ Finset.range (m + 1), ((i : ℝ)) ^ p =
        ∑ i ∈ Finset.range (m + 1), (fun x : ℝ => x ^ p) (i : ℝ) := rfl
    have hint : Chapter13.integral (fun x : ℝ => x ^ p) 0 ((m : ℝ) + 1) =
        ((m : ℝ) + 1) ^ (p + 1) / (p + 1) := by
      rw [Chapter14.integral_pow p (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      simp
    rw [hsum, hc, hint]
    push_cast
    congr 1
    -- the Bernoulli sum: only `1 ≤ k ≤ p` contributes
    have hterm : ∀ k ∈ Finset.Icc 1 p,
        (bernoulli k : ℝ) / k.factorial * (powD p k ((m : ℝ) + 1) - powD p k 0) =
        (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) * ((m : ℝ) + 1) ^ (p - k + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [powD_zero_at_zero hp hk.1 hk.2, sub_zero]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [powD, Nat.add_sub_cancel]
      rw [show p - j = p - (j + 1) + 1 by omega]
      have hco := powD_coeff (p := p) (k := j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hco
      rw [← hco]
      ring
    have hsplit : ∑ k ∈ Finset.Ico 1 (p + 1 + 1),
        (bernoulli k : ℝ) / k.factorial * (powD p k ((m : ℝ) + 1) - powD p k 0) =
        ∑ k ∈ Finset.Icc 1 p,
          (bernoulli k : ℝ) / k.factorial * (powD p k ((m : ℝ) + 1) - powD p k 0) := by
      rw [Finset.Ico_add_one_right_eq_Icc,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]
      have hlast : (bernoulli (p + 1) : ℝ) / (p + 1).factorial *
          (powD p (p + 1) ((m : ℝ) + 1) - powD p (p + 1) 0) = 0 := by
        simp only [powD, Nat.add_sub_cancel]
        rw [show p - p = 0 by omega]
        simp
      rw [hlast, add_zero]
    rw [hsplit, Finset.sum_congr rfl hterm]

/-- **Problem 17 (d), second form.** `∑_{k=1}^{n} kᵖ = n^{p+1}/(p+1) + nᵖ/2 +
∑_{k=2}^{p} (b_k/k)C(p,k−1)n^{p−k+1}` (using `b₁ = −1/2`). -/
theorem problem17_d_2 (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ p =
      (n : ℝ) ^ (p + 1) / (p + 1) + (n : ℝ) ^ p / 2 +
        ∑ k ∈ Finset.Icc 2 p, (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) *
          (n : ℝ) ^ (p - k + 1) := by
  rw [Finset.sum_range_succ, problem17_d_1 p hp n]
  have hsplit : ∑ k ∈ Finset.Icc 1 p, (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) *
      (n : ℝ) ^ (p - k + 1) =
      (bernoulli 1 : ℝ) / 1 * (p.choose 0 : ℝ) * (n : ℝ) ^ p +
      ∑ k ∈ Finset.Icc 2 p, (bernoulli k : ℝ) / k * (p.choose (k - 1) : ℝ) *
        (n : ℝ) ^ (p - k + 1) := by
    rw [show Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    congr 2
    · norm_num
    · rw [show p - 1 + 1 = p by omega]
  rw [hsplit, bernoulli_one, Nat.choose_zero_right]
  push_cast
  ring

end

noncomputable section

/-! ## Problem 18: the Bernoulli polynomials and the Euler–Maclaurin formula -/

/-- The `n`-th Bernoulli polynomial with real coefficients. -/
def bernR (n : ℕ) : Polynomial ℝ := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)

/-- **Definition (Problem 18 (a)).** `φₙ(x) = ∑_{k≤n} C(n,k) b_{n−k} xᵏ`. -/
def phi (n : ℕ) (x : ℝ) : ℝ := (bernR n).eval x

theorem phi_eq (n : ℕ) (x : ℝ) :
    phi n x = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((bernoulli (n - k) : ℚ) : ℝ) * x ^ k := by
  simp only [phi, bernR, Polynomial.bernoulli_def, Polynomial.map_sum, Polynomial.map_monomial,
    Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ac_rfl

/-- The first three Bernoulli polynomials: `φ₁(x) = x − 1/2`, `φ₂(x) = x² − x + 1/6`,
`φ₃(x) = x³ − 3x²/2 + x/2`. -/
theorem phi_one_two_three (x : ℝ) :
    phi 1 x = x - 1 / 2 ∧ phi 2 x = x ^ 2 - x + 1 / 6 ∧
      phi 3 x = x ^ 3 - 3 * x ^ 2 / 2 + x / 2 := by
  have hb2 : ((bernoulli 2 : ℚ) : ℝ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb3 : ((bernoulli 3 : ℚ) : ℝ) = 0 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [phi_eq, Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num [Nat.choose, hb2, hb3] <;> ring

/-- **Problem 18 (a).** `φₙ(0) = bₙ`. -/
theorem problem18_a_zero (n : ℕ) : phi n 0 = ((bernoulli n : ℚ) : ℝ) := by
  simp only [phi, bernR]
  rw [Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]
  rfl

/-- **Problem 18 (a).** `φₙ(1) = bₙ` for `n > 1`. -/
theorem problem18_a_one {n : ℕ} (hn : 1 < n) : phi n 1 = ((bernoulli n : ℚ) : ℝ) := by
  simp only [phi, bernR]
  rw [Polynomial.eval_one_map, Polynomial.bernoulli_eval_one,
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega : n ≠ 1)]
  rfl

/-- **Problem 18 (a).** `φₙ'(x) = n φₙ₋₁(x)`. -/
theorem problem18_a_deriv (n : ℕ) (x : ℝ) :
    HasDerivAtPoint (phi n) x ((n : ℝ) * phi (n - 1) x) := by
  apply Bridge.of_hasDerivAt
  have hd : Polynomial.derivative (bernR n) = Polynomial.C (n : ℝ) * bernR (n - 1) := by
    simp only [bernR, Polynomial.derivative_map, Polynomial.derivative_bernoulli,
      Polynomial.map_mul, Polynomial.map_natCast, Polynomial.C_eq_natCast]
  have h := (bernR n).hasDerivAt x
  rw [hd] at h
  have he : Polynomial.eval x (Polynomial.C (n : ℝ) * bernR (n - 1)) = (n : ℝ) * phi (n - 1) x := by
    simp [phi]
  rw [he] at h
  exact h

/-- **Problem 18 (a).** `φₙ(x) = (−1)ⁿ φₙ(1 − x)` (for all `n`; the 3rd edition states it
only for `n > 1`, the 4th edition for all `n`). -/
theorem problem18_a_refl (n : ℕ) (x : ℝ) : phi n x = (-1) ^ n * phi n (1 - x) := by
  have h : (bernR n).comp (1 - Polynomial.X) = (-1) ^ n * bernR n := by
    have hq : (1 : Polynomial ℝ) - Polynomial.X =
        Polynomial.map (algebraMap ℚ ℝ) (1 - Polynomial.X) := by simp
    simp only [bernR]
    rw [hq, ← Polynomial.map_comp, Polynomial.bernoulli_comp_one_sub_X, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one]
  have hx := congrArg (Polynomial.eval x) h
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg] at hx
  simp only [phi]
  rw [hx, ← mul_assoc, ← mul_pow]
  norm_num

/-! ### Problem 18 (b): the Euler–Maclaurin identity with a remainder -/

/-- The remainder in Taylor's Theorem for `f⁽ᵏ⁾` on `[x, x+1]` (Spivak's `R_{N,k}`):
`f⁽ᵏ⁾(x+1) − f⁽ᵏ⁾(x) = ∑_{n=1}^{N} f⁽ᵏ⁺ⁿ⁾(x)/n! + R_{N,k}(x)`. -/
def Rem (F : ℕ → ℝ → ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  F k (x + 1) - F k x - ∑ n ∈ Finset.Icc 1 N, F (k + n) x / n.factorial

theorem Rem_spec (F : ℕ → ℝ → ℝ) (N k : ℕ) (x : ℝ) :
    F k (x + 1) - F k x = (∑ n ∈ Finset.Icc 1 N, F (k + n) x / n.factorial) + Rem F N k x := by
  simp [Rem]

/-- The remainder `R_{N,k}` is Chapter 20's Taylor remainder of `f⁽ᵏ⁾` at order `N`. -/
theorem Rem_eq_remainder (F : ℕ → ℝ → ℝ) (N k : ℕ) (x : ℝ) :
    Rem F N k x = Chapter20.remainder (fun j => F (k + j)) N x (x + 1) := by
  simp only [Rem, Chapter20.remainder, Chapter20.taylor, add_sub_cancel_left, one_pow, mul_one,
    Nat.add_zero]
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ N + 1)]
  rw [Finset.Ico_add_one_right_eq_Icc]
  simp
  ring

/-- **Problem 18 (b).** With the remainders `R_{N−k,k}`,
`f'(x) = ∑_{k≤N} (b_k/k!)[f⁽ᵏ⁾(x+1) − f⁽ᵏ⁾(x)] − ∑_{k≤N} (b_k/k!) R_{N−k,k}(x)`.
(The identity is purely algebraic: it needs no hypothesis on `F` at all.) -/
theorem problem18_b (F : ℕ → ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    F 1 x = ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial *
        (F k (x + 1) - F k x) -
      ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial * Rem F (N - k) k x := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (bernoulli k : ℝ) / k.factorial * (F k (x + 1) - F k x) =
        (∑ j ∈ Finset.range (N + 1),
          (if k < j then (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x else 0)) +
        (bernoulli k : ℝ) / k.factorial * Rem F (N - k) k x := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Rem_spec F (N - k) k x, mul_add]
    congr 1
    rw [Finset.mul_sum]
    -- reindex `n ↦ k + n`
    have hmap : ∑ n ∈ Finset.Icc 1 (N - k),
        (bernoulli k : ℝ) / k.factorial * (F (k + n) x / n.factorial) =
        ∑ j ∈ Finset.Icc (k + 1) N,
          (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x := by
      rw [show Finset.Icc 1 (N - k) = Finset.Ico 1 (N - k + 1) by
            rw [Finset.Ico_add_one_right_eq_Icc],
        show Finset.Icc (k + 1) N = Finset.Ico (k + 1) (N + 1) by
            rw [Finset.Ico_add_one_right_eq_Icc],
        Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show N - k + 1 - 1 = N - k by omega, show N + 1 - (k + 1) = N - k by omega]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have h2 : ((1 + i).factorial : ℝ) ≠ 0 := by exact_mod_cast (1 + i).factorial_ne_zero
      rw [show k + 1 + i - k = 1 + i by omega, show k + (1 + i) = k + 1 + i by omega]
      field_simp
    rw [hmap]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have hmain : ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial *
        (F k (x + 1) - F k x) =
      F 1 x +
        ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial * Rem F (N - k) k x := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N + 1),
          (if k < j then (bernoulli k : ℝ) / (k.factorial * (j - k).factorial) * F j x else 0) =
        (if j = 1 then 1 else 0) * F j x := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hset : Finset.filter (fun k => k < j) (Finset.range (N + 1)) = Finset.range j := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hset, ← Finset.sum_mul, bern_inner j]
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 1]
    · simp
    · intro j _ hj; simp [hj]
    · intro h1
      exact absurd (Finset.mem_range.mpr (by omega : 1 < N + 1)) h1
  linarith [hmain]

end

noncomputable section

/-! ### Problem 18 (c), (d), (e): the Euler–Maclaurin Summation Formula

We work with a function given by a derivative sequence `F` (`F 0 = f`, `(F k)' = F (k+1)`) whose
`(N+1)`-st derivative is continuous. -/

/-- The key coefficient identity: `φ_N(y)/N! = ∑_{k≤N} b_k y^{N−k}/(k!(N−k)!)`. -/
theorem phi_div_factorial (N : ℕ) (y : ℝ) :
    phi N y / N.factorial =
      ∑ k ∈ Finset.range (N + 1),
        (bernoulli k : ℝ) / k.factorial * (y ^ (N - k) / (N - k).factorial) := by
  have hN : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [phi_eq, ← Finset.sum_range_reflect, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel]
  have hc : ((N.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
      (N.factorial : ℝ) := by
    exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_mul_factorial_mul_factorial hkN)
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((N - k).factorial : ℝ) ≠ 0 := by exact_mod_cast (N - k).factorial_ne_zero
  rw [show N - (N - k) = k by omega, Nat.choose_symm hkN]
  field_simp
  linear_combination (((bernoulli k : ℚ) : ℝ) * y ^ (N - k)) * hc

/-- Spivak's integral form of the remainder `R_{N−k,k}`. -/
theorem Rem_integral {F : ℕ → ℝ → ℝ} {N : ℕ} (hF : Chapter20.DerivSeq F)
    (hc : Continuous (F (N + 1))) {k : ℕ} (hk : k ≤ N) (x : ℝ) :
    Rem F (N - k) k x =
      ∫ t in x..(x + 1), F (N + 1) t / (N - k).factorial * (x + 1 - t) ^ (N - k) := by
  have hlt : x < x + 1 := by linarith
  have hint : Chapter13.Integrable (F (k + (N - k) + 1)) x (x + 1) := by
    rw [show k + (N - k) + 1 = N + 1 by omega]
    exact Chapter13.theorem3 hlt (Chapter07.contOn_of_cont hc x (x + 1))
  have hFk : ∀ j ≤ N - k, ∀ t ∈ Icc x (x + 1),
      HasDerivAtPoint ((fun i => F (k + i)) j) t ((fun i => F (k + i)) (j + 1) t) := by
    intro j _ t _
    have h := hF (k + j) t
    show HasDerivAtPoint (F (k + j)) t (F (k + (j + 1)) t)
    rw [show k + (j + 1) = k + j + 1 by omega]
    exact h
  obtain ⟨-, -, hintform⟩ := Chapter20.theorem4 hlt hFk
  have h := hintform hint
  rw [Rem_eq_remainder, h]
  rw [show k + (N - k + 1) = N + 1 by omega]
  have hcont : Continuous (fun t => F (N + 1) t / ((N - k).factorial : ℝ) * (x + 1 - t) ^ (N - k)) := by
    fun_prop
  rw [Chapter18.integral_eq_intervalIntegral_of_continuous hcont]

/-- **Problem 18 (c).** `∑_{k≤N} (b_k/k!) R_{N−k,k}(x) = ∫_x^{x+1} φ_N(x+1−t)/N! · f⁽ᴺ⁺¹⁾(t) dt`. -/
theorem problem18_c {F : ℕ → ℝ → ℝ} {N : ℕ} (hF : Chapter20.DerivSeq F)
    (hc : Continuous (F (N + 1))) (x : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial * Rem F (N - k) k x =
      ∫ t in x..(x + 1), phi N (x + 1 - t) / N.factorial * F (N + 1) t := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (bernoulli k : ℝ) / k.factorial * Rem F (N - k) k x =
        ∫ t in x..(x + 1), (bernoulli k : ℝ) / k.factorial *
          (F (N + 1) t / (N - k).factorial * (x + 1 - t) ^ (N - k)) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Rem_integral hF hc hkN x, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl hterm]
  rw [← intervalIntegral.integral_finset_sum]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [phi_div_factorial N (x + 1 - t), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro k hk
    apply Continuous.intervalIntegrable
    fun_prop

/-- **Problem 18 (b) + (c).** Euler–Maclaurin on one interval:
`f'(x) = ∑_{k≤N}(b_k/k!)[f⁽ᵏ⁾(x+1) − f⁽ᵏ⁾(x)] − ∫_x^{x+1} φ_N(x+1−t)/N!·f⁽ᴺ⁺¹⁾(t) dt`. -/
theorem euler_maclaurin_step {F : ℕ → ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hF : Chapter20.DerivSeq F)
    (hc : Continuous (F (N + 1))) (x : ℝ) :
    F 1 x = ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial *
        (F k (x + 1) - F k x) -
      ∫ t in x..(x + 1), phi N (x + 1 - t) / N.factorial * F (N + 1) t := by
  rw [← problem18_c hF hc x]
  exact problem18_b F hN x

/-- The remainder `S_N(x, n)` of the Euler–Maclaurin Summation Formula. -/
def SRem (F : ℕ → ℝ → ℝ) (N : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  -∑ j ∈ Finset.range (n + 1),
    ∫ t in (x + j)..(x + j + 1), phi N (x + j + 1 - t) / N.factorial * F (N + 1) t

/-- A telescoping sum over unit steps. -/
theorem telescope (g : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (g (x + j + 1) - g (x + j)) = g (x + n + 1) - g x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Problem 18 (d), the Euler–Maclaurin Summation Formula** (for `g = f'`):
`g(x) + g(x+1) + ⋯ + g(x+n) = ∫_x^{x+n+1} g + ∑_{k=1}^{N} (b_k/k!)[g⁽ᵏ⁻¹⁾(x+n+1) − g⁽ᵏ⁻¹⁾(x)] +
S_N(x,n)`. -/
theorem problem18_d {F : ℕ → ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hF : Chapter20.DerivSeq F)
    (hc : Continuous (F (N + 1))) (hc1 : Continuous (F 1)) (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), F 1 (x + j) =
      (∫ t in x..(x + n + 1), F 1 t) +
      (∑ k ∈ Finset.Icc 1 N, (bernoulli k : ℝ) / k.factorial *
        (F k (x + n + 1) - F k x)) + SRem F N x n := by
  have hstep : ∀ j ∈ Finset.range (n + 1), F 1 (x + j) =
      ∑ k ∈ Finset.range (N + 1), (bernoulli k : ℝ) / k.factorial *
        (F k (x + j + 1) - F k (x + j)) -
      ∫ t in (x + j)..(x + j + 1), phi N (x + j + 1 - t) / N.factorial * F (N + 1) t :=
    fun j _ => euler_maclaurin_step hN hF hc (x + j)
  have hdouble : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (N + 1),
      (bernoulli k : ℝ) / k.factorial * (F k (x + j + 1) - F k (x + j)) =
      (∫ t in x..(x + n + 1), F 1 t) +
      ∑ k ∈ Finset.Icc 1 N, (bernoulli k : ℝ) / k.factorial *
        (F k (x + n + 1) - F k x) := by
    rw [Finset.sum_comm]
    have hk : ∀ k ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (n + 1), (bernoulli k : ℝ) / k.factorial *
          (F k (x + j + 1) - F k (x + j)) =
        (bernoulli k : ℝ) / k.factorial * (F k (x + n + 1) - F k x) := by
      intro k _
      rw [← Finset.mul_sum, telescope (F k) x n]
    rw [Finset.sum_congr rfl hk, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (show 1 ≤ N + 1 by omega),
      Finset.Ico_add_one_right_eq_Icc]
    congr 1
    rw [show Finset.Ico 0 1 = {0} from rfl, Finset.sum_singleton, bernoulli_zero]
    norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Bridge.to_hasDerivAt (hF 0 t)) (hc1.intervalIntegrable _ _)]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, hdouble, SRem]
  ring

/-- The periodic function `ψ_N` of Problem 18 (e): `ψ_N(t) = φ_N(t − ⌊t⌋)`, of period `1`,
agreeing with `φ_N` on `[0, 1)`. -/
def psi (N : ℕ) (t : ℝ) : ℝ := phi N (t - ⌊t⌋)

theorem psi_eq_phi {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : psi N t = phi N t := by
  rw [psi, Int.floor_eq_zero_iff.mpr ⟨ht, ht1⟩]
  norm_num

theorem psi_periodic (N : ℕ) (t : ℝ) (m : ℤ) : psi N (t + m) = psi N t := by
  simp only [psi, Int.floor_add_intCast]
  push_cast
  ring_nf

/-- `ψ_N` is even for even `N` and odd for odd `N` (at non-integer points, where both sides are
given by the reflection formula of (a)). -/
theorem psi_parity (N : ℕ) {t : ℝ} (ht : (t - ⌊t⌋) ≠ 0) :
    psi N (-t) = (-1) ^ N * psi N t := by
  have hfl : ⌊-t⌋ = -⌊t⌋ - 1 := by
    have h1 : ((⌊t⌋ : ℤ) : ℝ) ≤ t := Int.floor_le t
    have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    have h3 : ((⌊t⌋ : ℤ) : ℝ) < t := lt_of_le_of_ne h1 (fun h => ht (by rw [← h]; simp))
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  simp only [psi, hfl]
  push_cast
  rw [show -t - (-(⌊t⌋ : ℝ) - 1) = 1 - (t - ⌊t⌋) by ring]
  rw [problem18_a_refl N (1 - (t - (⌊t⌋ : ℝ)))]
  congr 2
  ring

/-- **Problem 18 (e).** The remainder is `S_N(x,n) = −∫_x^{x+n+1} ψ_N(x − t)/N!·f⁽ᴺ⁺¹⁾(t) dt`. -/
theorem problem18_e {F : ℕ → ℝ → ℝ} {N : ℕ} (hc : Continuous (F (N + 1))) (x : ℝ) (n : ℕ) :
    SRem F N x n = -∫ t in x..(x + n + 1), psi N (x - t) / N.factorial * F (N + 1) t := by
  have hpsi : ∀ j : ℕ, ∀ t ∈ Set.uIoc (x + (j : ℝ)) (x + (j : ℝ) + 1),
      psi N (x - t) / N.factorial * F (N + 1) t =
        phi N (x + j + 1 - t) / N.factorial * F (N + 1) t := by
    intro j t ht
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at ht
    have hfl : ⌊x - t⌋ = -(j : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast; linarith [ht.2]
      · push_cast; linarith [ht.1]
    simp only [psi, hfl]
    push_cast
    congr 2
    ring
  have hint : ∀ j : ℕ, IntervalIntegrable (fun t => psi N (x - t) / (N.factorial : ℝ) *
      F (N + 1) t) MeasureTheory.volume (x + (j : ℝ)) (x + (j : ℝ) + 1) := by
    intro j
    refine IntervalIntegrable.congr (f := fun t => phi N (x + j + 1 - t) / (N.factorial : ℝ) *
      F (N + 1) t) ?_ ?_
    · intro t ht
      exact (hpsi j t ht).symm
    · apply Continuous.intervalIntegrable
      unfold phi
      fun_prop
  rw [SRem]
  congr 1
  have hcongr : ∀ j ∈ Finset.range (n + 1),
      (∫ t in (x + (j : ℝ))..(x + (j : ℝ) + 1),
          phi N (x + j + 1 - t) / N.factorial * F (N + 1) t) =
        ∫ t in (x + (j : ℝ))..(x + (j : ℝ) + 1), psi N (x - t) / N.factorial * F (N + 1) t := by
    intro j _
    exact (intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall (fun t ht => hpsi j t ht))).symm
  rw [Finset.sum_congr rfl hcongr]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => x + (j : ℝ)) (n := n + 1)
    (f := fun t => psi N (x - t) / (N.factorial : ℝ) * F (N + 1) t)
    (fun k hk => by
      have := hint k
      have he : x + ((k + 1 : ℕ) : ℝ) = x + (k : ℝ) + 1 := by push_cast; ring
      rw [he]
      exact this)
  have hstep : ∑ j ∈ Finset.range (n + 1),
      (∫ t in (x + (j : ℝ))..(x + (j : ℝ) + 1), psi N (x - t) / (N.factorial : ℝ) * F (N + 1) t) =
      ∑ k ∈ Finset.range (n + 1),
        ∫ t in (x + (k : ℝ))..(x + ((k + 1 : ℕ) : ℝ)), psi N (x - t) / (N.factorial : ℝ) *
          F (N + 1) t := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  rw [hstep, hadj]
  norm_num
  rw [show x + ((n : ℝ) + 1) = x + (n : ℝ) + 1 by ring]

end

noncomputable section

/-- **Problem 18 (e), second form.** When `x` is an integer,
`S_N(x,n) = (−1)^{N+1} ∫_x^{x+n+1} ψ_N(t)/N!·f⁽ᴺ⁺¹⁾(t) dt`. -/
theorem problem18_e_int {F : ℕ → ℝ → ℝ} {N : ℕ} (hc : Continuous (F (N + 1))) (j : ℤ) (n : ℕ) :
    SRem F N (j : ℝ) n =
      (-1) ^ (N + 1) *
        ∫ t in ((j : ℝ))..((j : ℝ) + n + 1), psi N t / N.factorial * F (N + 1) t := by
  rw [problem18_e hc]
  have hcount : (Set.range ((↑) : ℤ → ℝ)).Countable := Set.countable_range _
  have hnull : MeasureTheory.volume (Set.range ((↑) : ℤ → ℝ)) = 0 :=
    hcount.measure_zero _
  have hae : ∀ᵐ t : ℝ, t ∈ Set.uIoc ((j : ℝ)) ((j : ℝ) + n + 1) →
      psi N ((j : ℝ) - t) / N.factorial * F (N + 1) t =
        (-1) ^ N * (psi N t / N.factorial * F (N + 1) t) := by
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hnull] with t ht _
    have hfrac : t - (⌊t⌋ : ℝ) ≠ 0 := by
      intro h
      exact ht ⟨⌊t⌋, by linarith⟩
    have hshift : (j : ℝ) - t = -t + (j : ℤ) := by push_cast; ring
    rw [hshift, psi_periodic, psi_parity N hfrac]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
  ring

/-! ## Problem 19: Stirling's Formula

We use the Euler–Maclaurin formula with `N = 2` for `g = log`.  The second Bernoulli polynomial is
`φ₂(x) = x² − x + 1/6` and `ψ₂` is its periodic extension. -/

theorem phi_two (x : ℝ) : phi 2 x = x ^ 2 - x + 1 / 6 := (phi_one_two_three x).2.1

/-- On `[k, k+1]` (`k` an integer) the periodic function `ψ₂` is `φ₂(t − k)`. -/
theorem psi_two_on {k : ℕ} {t : ℝ} (ht : (k : ℝ) ≤ t) (ht1 : t ≤ (k : ℝ) + 1) :
    psi 2 t = (t - k) ^ 2 - (t - k) + 1 / 6 := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have : ⌊(k : ℝ) + 1⌋ = (k : ℤ) + 1 := by
      rw [show ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [psi, this]
    push_cast
    rw [show (k : ℝ) + 1 - ((k : ℝ) + 1) = 0 by ring, phi_two]
    norm_num
  · have hfl : ⌊t⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith
    rw [psi, hfl, phi_two]
    push_cast
    ring

/-- The integrand `ψ₂(t)/(2t²)` of Problem 19. -/
def sInt (t : ℝ) : ℝ := psi 2 t / (2 * t ^ 2)

/-- **The one-interval Euler–Maclaurin computation.** For `k ≥ 1`,
`∫_k^{k+1} ψ₂(t)/(2t²) dt = 1 − (k + 1/2)(log(k+1) − log k) + 1/(12k(k+1))`. -/
theorem sInt_step {k : ℕ} (hk : 1 ≤ k) :
    (∫ t in (k : ℝ)..((k : ℝ) + 1), sInt t) =
      1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) +
        1 / (12 * k * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  -- replace `ψ₂` by the polynomial `φ₂(t − k)`
  have hcongr : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      sInt t = 1 / 2 - (2 * k + 1) / (2 * t) + ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t ^ 2) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
    have htpos : 0 < t := lt_of_lt_of_le hk0 ht.1
    rw [sInt, psi_two_on ht.1 ht.2]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  -- integrate the explicit rational function
  set G : ℝ → ℝ := fun t => t / 2 - ((2 * (k : ℝ) + 1) / 2) * Real.log t -
    ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t) with hG
  have hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt G (1 / 2 - (2 * k + 1) / (2 * t) + ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
    have htpos : 0 < t := lt_of_lt_of_le hk0 ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => ((2 * (k : ℝ) + 1) / 2) * Real.log t)
        (((2 * (k : ℝ) + 1) / 2) * (1 / t)) t := by
      simpa using (Real.hasDerivAt_log htne).const_mul ((2 * (k : ℝ) + 1) / 2)
    have h3 : HasDerivAt (fun t : ℝ => ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t))
        (-(((k : ℝ) ^ 2 + k + 1 / 6) * (2 / (2 * t) ^ 2))) t := by
      have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have := (hd.inv (by positivity)).const_mul ((k : ℝ) ^ 2 + k + 1 / 6)
      simpa [div_eq_mul_inv, mul_comm] using this
    have hsum := (h1.sub h2).sub h3
    have heq : 1 / 2 - ((2 * (k : ℝ) + 1) / 2) * (1 / t) -
          (-(((k : ℝ) ^ 2 + k + 1 / 6) * (2 / (2 * t) ^ 2))) =
        1 / 2 - (2 * (k : ℝ) + 1) / (2 * t) + ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t ^ 2) := by
      field_simp
      ring
    rw [← heq]
    exact hsum
  have hcont : ContinuousOn
      (fun t : ℝ => 1 / 2 - (2 * (k : ℝ) + 1) / (2 * t) + ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t ^ 2))
      (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    rw [Set.mem_Icc] at ht
    have htpos : 0 < t := lt_of_lt_of_le hk0 ht.1
    have hne : (2 * t) ≠ 0 := by positivity
    have hne2 : (2 * t ^ 2) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul continuousAt_id) hne)).add
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hne2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [hG]
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk0
  have hk1ne : ((k : ℝ) + 1) ≠ 0 := ne_of_gt hk1
  field_simp
  ring

/-! ### Basic properties of `ψ₂` and the integrand -/

/-- `|φ₂(u)| ≤ 1/6` on `[0,1]`, so `|ψ₂| ≤ 1/6` everywhere (Problem 19 (f), first half). -/
theorem abs_phi_two_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |phi 2 u| ≤ 1 / 6 := by
  rw [phi_two, abs_le]
  constructor <;> nlinarith [sq_nonneg (u - 1 / 2), sq_nonneg u]

theorem abs_psi_two_le (t : ℝ) : |psi 2 t| ≤ 1 / 6 := by
  have h0 : (0 : ℝ) ≤ t - ⌊t⌋ := by linarith [Int.floor_le t]
  have h1 : t - (⌊t⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  exact abs_phi_two_le h0 h1

theorem measurable_psi_two : Measurable (psi 2) := by
  have hfl : Measurable fun t : ℝ => ((⌊t⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp Int.measurable_floor
  have h : Measurable fun t : ℝ => t - (⌊t⌋ : ℝ) := measurable_id.sub hfl
  have hc : Continuous (phi 2) := by
    have he : phi 2 = fun x : ℝ => x ^ 2 - x + 1 / 6 := funext phi_two
    rw [he]; fun_prop
  exact hc.measurable.comp h

theorem measurable_sInt : Measurable sInt :=
  measurable_psi_two.div (measurable_const.mul (measurable_id.pow_const 2))

/-- `ψ₂` agrees with a polynomial on each interval `[k, k+1]`, so `ψ₂(t)/(2t²)` is
interval-integrable there. -/
theorem sInt_intervalIntegrable {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable sInt volume (k : ℝ) ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine IntervalIntegrable.congr
    (f := fun t : ℝ => 1 / 2 - (2 * (k : ℝ) + 1) / (2 * t) + ((k : ℝ) ^ 2 + k + 1 / 6) / (2 * t ^ 2))
    ?_ ?_
  · intro t ht
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at ht
    have htpos : 0 < t := lt_trans hk0 ht.1
    rw [sInt, psi_two_on ht.1.le ht.2]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro t ht
    rw [Set.mem_Icc] at ht
    have htpos : 0 < t := lt_of_lt_of_le hk0 ht.1
    have hne : (2 * t) ≠ 0 := by positivity
    have hne2 : (2 * t ^ 2) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul continuousAt_id) hne)).add
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hne2))

theorem sInt_intervalIntegrable_one {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable sInt volume 1 (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using IntervalIntegrable.refl
    · have h1 := ih hm
      have h2 := sInt_intervalIntegrable hm
      have he : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [he]
      exact h1.trans h2

/-- `T n = ∫₁ⁿ ψ₂(t)/(2t²) dt`. -/
def Tint (n : ℕ) : ℝ := ∫ t in (1 : ℝ)..(n : ℝ), sInt t

theorem Tint_succ {n : ℕ} (hn : 1 ≤ n) :
    Tint (n + 1) = Tint n +
      (1 - ((n : ℝ) + 1 / 2) * (Real.log ((n : ℝ) + 1) - Real.log n) +
        1 / (12 * n * ((n : ℝ) + 1))) := by
  rw [← sInt_step hn, Tint, Tint]
  have he : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [he]
  exact (intervalIntegral.integral_add_adjacent_intervals (sInt_intervalIntegrable_one hn)
    (sInt_intervalIntegrable hn)).symm

/-- **Problem 19 (a).** `log 1 + ⋯ + log(n−1) = ∫₁ⁿ log t dt − (1/2)log n + (1/12)(1/n − 1) +
∫₁ⁿ ψ₂(t)/(2t²) dt`, where `∫₁ⁿ log t dt = n log n − n + 1`. -/
theorem problem19_a {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, Real.log i =
      ((n : ℝ) * Real.log n - n + 1) - (1 / 2) * Real.log n +
        (1 / 12) * (1 / (n : ℝ) - 1) + Tint n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Tint]
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      rw [Finset.sum_range_succ, ih hm, Tint_succ hm]
      push_cast
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm0
      have hm1ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring

/-- `∫₁ⁿ log t dt = n log n − n + 1`. -/
theorem integral_log_one_to {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (1 : ℝ)..(n : ℝ), Real.log t) = (n : ℝ) * Real.log n - n + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (n : ℝ) := by
    rw [Set.uIcc_of_le hn1, Set.mem_Icc]
    push_neg
    intro h
    linarith
  rw [integral_log (a := (1 : ℝ)) (b := (n : ℝ)), Real.log_one]
  ring

/-! ### Problem 19 (b) -/

theorem sum_log_eq_log_factorial (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Real.log i = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast m.factorial_ne_zero)]
    ring

/-- **Problem 19 (b).** `log (n!/(n^{n+1/2}e^{−n+1/12n})) = 11/12 + ∫₁ⁿ ψ₂(t)/(2t²) dt`. -/
theorem problem19_b (m : ℕ) :
    Real.log (((m + 1).factorial : ℝ)) -
        ((((m : ℝ) + 1) + 1 / 2) * Real.log ((m : ℝ) + 1) - ((m : ℝ) + 1) +
          1 / (12 * ((m : ℝ) + 1))) =
      11 / 12 + Tint (m + 1) := by
  have ha := problem19_a (n := m + 1) (by omega)
  have hs := sum_log_eq_log_factorial m
  have he : ∑ i ∈ Finset.range (m + 1), Real.log i = Real.log (m.factorial : ℝ) := hs
  rw [he] at ha
  have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, Real.log_mul (by positivity) (by exact_mod_cast m.factorial_ne_zero)]
  push_cast at ha ⊢
  have hmne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [ha]
  field_simp
  ring_nf

/-! ### Problem 19 (c): the improper integral -/

theorem abs_sInt_le {t : ℝ} (ht : 1 ≤ t) : |sInt t| ≤ 1 / (12 * t ^ 2) := by
  have htpos : (0 : ℝ) < t := by linarith
  rw [sInt, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t ^ 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [abs_psi_two_le t, sq_nonneg t]

theorem sInt_integrableOn_Ioc {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn sInt (Set.Ioc (1 : ℝ) (n : ℝ)) := by
  have h := sInt_intervalIntegrable_one hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn1).mp h

theorem integral_abs_sInt_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (1 : ℝ)..(n : ℝ), ‖sInt t‖) ≤ 1 / 12 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : ∀ t ∈ Set.Icc (1 : ℝ) (n : ℝ), ‖sInt t‖ ≤ 1 / (12 * t ^ 2) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact abs_sInt_le ht.1
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (12 * t ^ 2)) volume 1 (n : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hn1]
    intro t ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
  have hf : IntervalIntegrable (fun t => ‖sInt t‖) volume 1 (n : ℝ) :=
    (sInt_intervalIntegrable_one hn).norm
  have hmono := intervalIntegral.integral_mono_on hn1 hf hg hb
  have hval : (∫ t in (1 : ℝ)..(n : ℝ), 1 / (12 * t ^ 2)) = 1 / 12 - 1 / (12 * (n : ℝ)) := by
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (12 * t))) (1 / (12 * t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hn1, Set.mem_Icc] at ht
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
      have hd : HasDerivAt (fun t : ℝ => 12 * t) 12 t := by
        simpa using (hasDerivAt_id t).const_mul (12 : ℝ)
      have h := ((hd.inv (by positivity)).const_mul (1 : ℝ)).neg
      have heq : -(1 * (-12 / (12 * t) ^ 2)) = 1 / (12 * t ^ 2) := by
        field_simp
      rw [← heq]
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg]
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    field_simp
    ring
  rw [hval] at hmono
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have : (0 : ℝ) < 1 / (12 * n) := by positivity
  linarith

theorem sInt_integrableOn : IntegrableOn sInt (Set.Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop)
    (b := fun n : ℕ => (n : ℝ)) (f := sInt) (1 / 12 : ℝ) (1 : ℝ) (fun n => ?_)
    tendsto_natCast_atTop_atTop ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero]
      rw [Set.Ioc_eq_empty (by norm_num)]
      exact integrableOn_empty
    · exact sInt_integrableOn_Ioc hn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_abs_sInt_le hn

/-- The tail `∫_n^∞ ψ₂(t)/(2t²) dt`. -/
def tailInt (n : ℕ) : ℝ := ∫ t in Set.Ioi (n : ℝ), sInt t

/-- `β = ∫₁^∞ ψ₂(t)/(2t²) dt`. -/
def betaC : ℝ := tailInt 1

/-- `α = exp(β + 11/12)`. -/
def alphaC : ℝ := Real.exp (betaC + 11 / 12)

theorem alphaC_pos : 0 < alphaC := Real.exp_pos _

/-! ### The one-interval contribution `Iₖ` and its bounds -/

/-- The contribution of `[k, k+1]` to the integral: `Iₖ = ∫_k^{k+1} ψ₂(t)/(2t²) dt`. -/
def Istep (k : ℕ) : ℝ :=
  1 - ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) + 1 / (12 * k * ((k : ℝ) + 1))

theorem sInt_step' {k : ℕ} (hk : 1 ≤ k) :
    (∫ t in (k : ℝ)..((k : ℝ) + 1), sInt t) = Istep k := sInt_step hk

/-- The series `(k + 1/2)·log(1 + 1/k) = ∑_{j≥0} x^{2j}/(2j+1)`, `x = 1/(2k+1)`. -/
theorem log_series {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun j : ℕ => (1 / (2 * (k : ℝ) + 1)) ^ (2 * j) / (2 * j + 1))
      (((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log (1 + ((k : ℝ))⁻¹) = Real.log ((k : ℝ) + 1) - Real.log k := by
    rw [show (1 : ℝ) + ((k : ℝ))⁻¹ = ((k : ℝ) + 1) / k by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have h := (Real.hasSum_log_one_add_inv hk0).mul_left ((k : ℝ) + 1 / 2)
  rw [hlog] at h
  refine h.congr_fun fun j => ?_
  have hx : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have hxx : ((k : ℝ) + 1 / 2) * 2 * (1 / (2 * (k : ℝ) + 1)) = 1 := by field_simp
  calc (1 / (2 * (k : ℝ) + 1)) ^ (2 * j) / (2 * (j : ℝ) + 1)
      = (((k : ℝ) + 1 / 2) * 2 * (1 / (2 * (k : ℝ) + 1))) *
          ((1 / (2 * (k : ℝ) + 1)) ^ (2 * j) / (2 * (j : ℝ) + 1)) := by rw [hxx, one_mul]
    _ = ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * (j : ℝ) + 1)) *
          ((1 / (2 * (k : ℝ) + 1)) ^ (2 * j + 1))) := by rw [pow_succ]; ring

/-- **Bounds on `Iₖ`:** `0 < Iₖ < 1/(12k(k+1))` for `k ≥ 1`. -/
theorem Istep_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < Istep k ∧ Istep k < 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 1 / (2 * (k : ℝ) + 1) := ⟨_, rfl⟩
  have hxpos : 0 < x := by rw [hxdef]; positivity
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one (by positivity)]
    linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) :=
    ⟨_, rfl⟩
  have hseries : HasSum (fun j : ℕ => x ^ (2 * j) / (2 * (j : ℝ) + 1)) S := by
    rw [hS, hxdef]; exact log_series hk
  have htail : HasSum (fun j : ℕ => x ^ (2 * (j + 1)) / (2 * ((j : ℝ) + 1) + 1)) (S - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun j : ℕ => x ^ (2 * j) / (2 * (j : ℝ) + 1)) 1).mpr
      hseries
    simpa using h
  have hgeom : HasSum (fun j : ℕ => x ^ (2 * (j + 1)) / 3)
      (1 / (12 * (k : ℝ) * ((k : ℝ) + 1))) := by
    have h := ((hasSum_geometric_of_lt_one (by positivity) hx2).mul_right (x ^ 2 / 3))
    have hval : (1 - x ^ 2)⁻¹ * (x ^ 2 / 3) = 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
      have hxx : x ^ 2 = 1 / (2 * (k : ℝ) + 1) ^ 2 := by rw [hxdef]; field_simp
      have h1 : ((2 * (k : ℝ) + 1) ^ 2) ≠ 0 := by positivity
      have h2 : (1 : ℝ) - x ^ 2 = (4 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) / (2 * (k : ℝ) + 1) ^ 2 := by
        rw [hxx]; field_simp; ring
      have h5 : (4 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) ≠ 0 := by positivity
      rw [h2, hxx]
      field_simp
      ring
    rw [hval] at h
    refine h.congr_fun fun j => ?_
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, ← pow_mul]
    ring
  have hlt : S - 1 < 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
    refine hasSum_lt (i := 1) (fun j => ?_) ?_ htail hgeom
    · have hpow : (0 : ℝ) < x ^ (2 * (j + 1)) := by positivity
      apply div_le_div_of_nonneg_left hpow.le (by norm_num)
      have hjj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    · have hpow : (0 : ℝ) < x ^ (2 * (1 + 1)) := by positivity
      show x ^ (2 * (1 + 1)) / (2 * (((1 : ℕ) : ℝ) + 1) + 1) < x ^ (2 * (1 + 1)) / 3
      have h5 : (2 * (((1 : ℕ) : ℝ) + 1) + 1) = 5 := by norm_num
      rw [h5, div_lt_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
  have hgt : 0 < S - 1 := by
    have hz : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
    refine hasSum_lt (i := 0) (fun j => ?_) ?_ hz htail
    · have hpos : (0 : ℝ) < x ^ (2 * (j + 1)) / (2 * ((j : ℝ) + 1) + 1) := by positivity
      exact hpos.le
    · show (0 : ℝ) < x ^ (2 * (0 + 1)) / (2 * (((0 : ℕ) : ℝ) + 1) + 1)
      positivity
  rw [Istep, ← hS]
  constructor <;> linarith

/-! ### The tail integral -/

theorem sInt_integrableOn_Ioi {n : ℕ} (hn : 1 ≤ n) : IntegrableOn sInt (Set.Ioi (n : ℝ)) := by
  refine sInt_integrableOn.mono_set ?_
  intro t ht
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_le_of_lt hn1 ht

theorem sInt_intervalIntegrable_nm {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    IntervalIntegrable sInt volume (n : ℝ) (m : ℝ) := by
  induction m with
  | zero => omega
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · have hcast : (n : ℝ) = ((p + 1 : ℕ) : ℝ) := by rw [h]
      rw [hcast]
    · have hp : n ≤ p := by omega
      have h1 := ih hp
      have h2 := sInt_intervalIntegrable (k := p) (by omega)
      have he : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
      rw [he]
      exact h1.trans h2

theorem partial_sum_eq {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (∫ t in (n : ℝ)..(m : ℝ), sInt t) = ∑ k ∈ Finset.Ico n m, Istep k := by
  induction m with
  | zero => omega
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · have hnp : (n : ℝ) = ((p + 1 : ℕ) : ℝ) := by rw [h]
      rw [← hnp, intervalIntegral.integral_same]
      rw [show Finset.Ico n (p + 1) = ∅ by rw [Finset.Ico_eq_empty]; omega]
      simp
    · have hp : n ≤ p := by omega
      have he : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
      rw [he, ← intervalIntegral.integral_add_adjacent_intervals
        (sInt_intervalIntegrable_nm hn hp) (sInt_intervalIntegrable (k := p) (by omega)),
        ih hp, sInt_step' (by omega : 1 ≤ p)]
      rw [Finset.sum_Ico_succ_top hp]

theorem tail_tendsto {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun m : ℕ => ∑ k ∈ Finset.Ico n m, Istep k) atTop (𝓝 (tailInt n)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (a := (n : ℝ)) (f := sInt)
    (b := fun m : ℕ => (m : ℝ)) (sInt_integrableOn_Ioi hn) tendsto_natCast_atTop_atTop
  refine (h.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact partial_sum_eq hn hm

theorem harmonic_telescope {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) =
      1 / (12 * (n : ℝ)) - 1 / (12 * (m : ℝ)) := by
  induction m with
  | zero => omega
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · rw [show Finset.Ico n (p + 1) = ∅ by rw [Finset.Ico_eq_empty]; omega]
      rw [h]
      simp
    · have hp : n ≤ p := by omega
      have hp1 : 1 ≤ p := by omega
      have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
      rw [Finset.sum_Ico_succ_top hp, ih hp]
      push_cast
      field_simp
      ring

theorem tail_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tailInt n := by
  have hmono : ∀ᶠ m : ℕ in atTop, Istep n ≤ ∑ k ∈ Finset.Ico n m, Istep k := by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    have hsub : ({n} : Finset ℕ) ⊆ Finset.Ico n m := by
      intro j hj
      simp only [Finset.mem_singleton] at hj
      subst hj
      simp only [Finset.mem_Ico]
      omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => (Istep_bounds (k := k) (by
        simp only [Finset.mem_Ico] at hk
        omega)).1.le)
    simpa using hsum
  have hle := ge_of_tendsto (tail_tendsto hn) hmono
  exact lt_of_lt_of_le (Istep_bounds hn).1 hle

theorem tail_le {n : ℕ} (hn : 1 ≤ n) : tailInt n ≤ 1 / (12 * (n : ℝ)) := by
  have hbd : ∀ᶠ m : ℕ in atTop, ∑ k ∈ Finset.Ico n m, Istep k ≤ 1 / (12 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop n] with m hm
    have h1 : ∑ k ∈ Finset.Ico n m, Istep k ≤
        ∑ k ∈ Finset.Ico n m, 1 / (12 * (k : ℝ) * ((k : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      exact (Istep_bounds (k := k) (by omega)).2.le
    rw [harmonic_telescope hn hm] at h1
    have h2 : (0 : ℝ) ≤ 1 / (12 * (m : ℝ)) := by positivity
    linarith
  exact le_of_tendsto (tail_tendsto hn) hbd

theorem tail_step {n : ℕ} (hn : 1 ≤ n) : tailInt n = Istep n + tailInt (n + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsplit : Set.Ioi (n : ℝ) = Set.Ioc (n : ℝ) ((n : ℝ) + 1) ∪ Set.Ioi ((n : ℝ) + 1) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hint1 : IntegrableOn sInt (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (sInt_intervalIntegrable hn)
  have hint2 : IntegrableOn sInt (Set.Ioi ((n : ℝ) + 1)) := by
    have h := sInt_integrableOn_Ioi (n := n + 1) (by omega)
    have he : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rwa [he] at h
  have hdisj : Disjoint (Set.Ioc (n : ℝ) ((n : ℝ) + 1)) (Set.Ioi ((n : ℝ) + 1)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  rw [tailInt, hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have he : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [tailInt, he]
  congr 1
  rw [← sInt_step' hn, intervalIntegral.integral_of_le (by linarith)]

theorem tail_lt {n : ℕ} (hn : 1 ≤ n) : tailInt n < 1 / (12 * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := tail_step hn
  have h2 := (Istep_bounds hn).2
  have h3 := tail_le (n := n + 1) (by omega)
  have he : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [he] at h3
  have hbound : 1 / (12 * (n : ℝ) * ((n : ℝ) + 1)) + 1 / (12 * ((n : ℝ) + 1)) =
      1 / (12 * (n : ℝ)) := by
    field_simp
    ring
  linarith

/-! ### Problem 19 (c), (d): the constant `α` -/

theorem tail_split {n : ℕ} (hn : 1 ≤ n) : betaC = Tint n + tailInt n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (n : ℝ) ∪ Set.Ioi (n : ℝ) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hn1]
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) (n : ℝ)) (Set.Ioi (n : ℝ)) := Set.Ioc_disjoint_Ioi le_rfl
  have hint1 : IntegrableOn sInt (Set.Ioc (1 : ℝ) (n : ℝ)) := sInt_integrableOn_Ioc hn
  have hint2 : IntegrableOn sInt (Set.Ioi (n : ℝ)) := sInt_integrableOn_Ioi hn
  rw [betaC, tailInt, show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hsplit,
    setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  congr 1
  rw [Tint, intervalIntegral.integral_of_le hn1]

/-- `n^{n+1/2}e^{−n+1/(12n)}`, written with `√n · nⁿ`. -/
def stirTerm (n : ℕ) : ℝ := √(n : ℝ) * (n : ℝ) ^ n * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ)))

theorem stirTerm_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stirTerm n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold stirTerm
  positivity

theorem log_stirTerm {n : ℕ} (hn : 1 ≤ n) :
    Real.log (stirTerm n) = ((n : ℝ) + 1 / 2) * Real.log n - n + 1 / (12 * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold stirTerm
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_mul (by positivity)
    (by positivity), Real.log_sqrt hn0.le, Real.log_pow, Real.log_exp]
  ring

/-- **Problem 19 (c).** `log (n!/(α n^{n+1/2}e^{−n+1/12n})) = −∫_n^∞ ψ₂(t)/(2t²) dt`. -/
theorem problem19_c (m : ℕ) :
    Real.log (((m + 1).factorial : ℝ) / (alphaC * stirTerm (m + 1))) = -tailInt (m + 1) := by
  have hn : 1 ≤ m + 1 := by omega
  have hpos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
    exact_mod_cast (m + 1).factorial_pos
  have hst : 0 < stirTerm (m + 1) := stirTerm_pos hn
  rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos alphaC_pos hst)),
    Real.log_mul (ne_of_gt alphaC_pos) (ne_of_gt hst), log_stirTerm hn, alphaC, Real.log_exp]
  have hb := problem19_b m
  have hsplit := tail_split hn
  push_cast at hb hsplit ⊢
  linarith [hb, hsplit]

theorem tail_tendsto_zero : Tendsto (fun n : ℕ => tailInt n) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => 1 / (12 * (n : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 12 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [mul_one_div, div_div]
  refine squeeze_zero' ?_ ?_ hsq
  · filter_upwards [eventually_ge_atTop 1] with n hn using (tail_pos hn).le
  · filter_upwards [eventually_ge_atTop 1] with n hn using (tail_lt hn).le

/-- **Problem 19 (d).** `α = √(2π)` (Spivak deduces this from Wallis' product, Problem 19-40(d);
Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi` is proved from the same Wallis product). -/
theorem problem19_d : alphaC = √(2 * Real.pi) := by
  -- `stirlingSeq n = (α/√2)·exp(1/(12n) − tailInt n) → α/√2`, and it tends to `√π`
  have hform : ∀ n : ℕ, 1 ≤ n → Stirling.stirlingSeq n =
      alphaC / √2 * Real.exp (1 / (12 * (n : ℝ)) - tailInt n) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hfacpos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast (m + 1).factorial_pos
    have hst : 0 < stirTerm (m + 1) := stirTerm_pos (by omega)
    have hlog := problem19_c m
    have hquot : (((m + 1).factorial : ℕ) : ℝ) / (alphaC * stirTerm (m + 1)) =
        Real.exp (-tailInt (m + 1)) := by
      rw [← hlog, Real.exp_log (div_pos hfacpos (mul_pos alphaC_pos hst))]
    have hfac : (((m + 1).factorial : ℕ) : ℝ) =
        alphaC * stirTerm (m + 1) * Real.exp (-tailInt (m + 1)) := by
      rw [← hquot]
      field_simp
      rw [div_self (ne_of_gt alphaC_pos)]
    have hden : (0 : ℝ) < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
      have hq : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / Real.exp 1 := by positivity
      positivity
    have hsqrt : √(2 * ((m + 1 : ℕ) : ℝ)) = √2 * √((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_mul (by norm_num) _
    have hpow : (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) =
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) * Real.exp (-((m + 1 : ℕ) : ℝ)) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
    obtain ⟨E1, hE1⟩ : ∃ E : ℝ, E =
      Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ))) := ⟨_, rfl⟩
    obtain ⟨E2, hE2⟩ : ∃ E : ℝ, E = Real.exp (-tailInt (m + 1)) := ⟨_, rfl⟩
    obtain ⟨E3, hE3⟩ : ∃ E : ℝ, E =
      Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ)) - tailInt (m + 1)) := ⟨_, rfl⟩
    obtain ⟨E4, hE4⟩ : ∃ E : ℝ, E = Real.exp (-((m + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
    have hexp : E1 * E2 = E4 * E3 := by
      rw [hE1, hE2, hE3, hE4, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [Stirling.stirlingSeq, div_eq_iff (ne_of_gt hden), hfac, stirTerm, hsqrt, hpow,
      ← hE1, ← hE2, ← hE3, ← hE4]
    have hs2 : (0 : ℝ) < √2 := by positivity
    have hR : alphaC / √2 * E3 * (√2 * √(((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ (m + 1) * E4)) =
        alphaC * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * (E4 * E3) := by
      field_simp
    rw [hR, ← hexp]
    ring

  have hlim1 : Tendsto (fun n : ℕ => alphaC / √2 *
      Real.exp (1 / (12 * (n : ℝ)) - tailInt n)) atTop (𝓝 (alphaC / √2)) := by
    have hz : Tendsto (fun n : ℕ => 1 / (12 * (n : ℝ)) - tailInt n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / (12 * (n : ℝ))) atTop (𝓝 0) := by
        have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 12 : ℝ)
        rw [mul_zero] at h
        refine h.congr fun n => ?_
        rw [mul_one_div, div_div]
      simpa using h1.sub tail_tendsto_zero
    have := (Real.continuous_exp.tendsto 0).comp hz
    simpa using (this.const_mul (alphaC / √2))
  have hlim2 : Tendsto Stirling.stirlingSeq atTop (𝓝 (alphaC / √2)) := by
    refine hlim1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hform n hn).symm
  have heq := tendsto_nhds_unique Stirling.tendsto_stirlingSeq_sqrt_pi hlim2
  have hs2 : (0 : ℝ) < √2 := by positivity
  have : alphaC = √Real.pi * √2 := by
    field_simp at heq
    linarith [heq]
  rw [this, ← Real.sqrt_mul (by positivity)]
  ring_nf

/-! ### Problem 19 (e), (f) -/

/-- **Problem 19 (e), first part.** `∫₀^{1/2} φ₂ = ∫₀¹ φ₂ = 0`. -/
theorem problem19_e_integrals :
    (∫ x in (0 : ℝ)..(1 / 2 : ℝ), phi 2 x) = 0 ∧ (∫ x in (0 : ℝ)..(1 : ℝ), phi 2 x) = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6) (phi 2 x) x := by
    intro x
    have h : HasDerivAt (fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
        (3 * x ^ 2 / 3 - 2 * x / 2 + 1 / 6) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (3 * x ^ 2 / 3) x := by
        simpa using (hasDerivAt_pow 3 x).div_const 3
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have h3 : HasDerivAt (fun y : ℝ => y / 6) (1 / 6) x := by
        simpa using (hasDerivAt_id x).div_const 6
      exact (h1.sub h2).add h3
    have he : 3 * x ^ 2 / 3 - 2 * x / 2 + 1 / 6 = phi 2 x := by rw [phi_two]; ring
    rwa [he] at h
  have hcont : Continuous (phi 2) := by
    have he : phi 2 = fun x : ℝ => x ^ 2 - x + 1 / 6 := funext phi_two
    rw [he]; fun_prop
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable _ _)]
    norm_num
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable _ _)]
    norm_num

/-- **Problem 19 (e), second part.** `∫_n^∞ ψ₂(t)/(2t²) dt > 0`. -/
theorem problem19_e_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tailInt n := tail_pos hn

/-- **Problem 19 (f).** The maximum of `|φ₂|` on `[0,1]` is `1/6`, and
`|∫_n^∞ ψ₂(t)/(2t²) dt| < 1/(12n)`. -/
theorem problem19_f :
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, |phi 2 x| ≤ 1 / 6) ∧ |phi 2 0| = 1 / 6) ∧
    ∀ n : ℕ, 1 ≤ n → |tailInt n| < 1 / (12 * (n : ℝ)) := by
  refine ⟨⟨fun x hx => abs_phi_two_le hx.1 hx.2, ?_⟩, fun n hn => ?_⟩
  · rw [phi_two]; norm_num
  · rw [abs_of_pos (tail_pos hn)]
    exact tail_lt hn

/-! ### Problem 19 (g): Stirling's Formula -/

theorem factorial_eq_stir {m : ℕ} :
    (((m + 1).factorial : ℕ) : ℝ) =
      alphaC * stirTerm (m + 1) * Real.exp (-tailInt (m + 1)) := by
  have hfacpos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast (m + 1).factorial_pos
  have hst : 0 < stirTerm (m + 1) := stirTerm_pos (by omega)
  have hlog := problem19_c m
  have hquot : (((m + 1).factorial : ℕ) : ℝ) / (alphaC * stirTerm (m + 1)) =
      Real.exp (-tailInt (m + 1)) := by
    rw [← hlog, Real.exp_log (div_pos hfacpos (mul_pos alphaC_pos hst))]
  rw [← hquot]
  field_simp
  rw [div_self (ne_of_gt alphaC_pos)]

/-- **Problem 19 (g), Stirling's Formula.**
`√(2π) n^{n+1/2} e^{−n} < n! < √(2π) n^{n+1/2} e^{−n+1/(12n)}` (with `n^{n+1/2} = √n · nⁿ`). -/
theorem problem19_g {n : ℕ} (hn : 1 ≤ n) :
    √(2 * Real.pi) * (√(n : ℝ) * (n : ℝ) ^ n) * Real.exp (-(n : ℝ)) < (n.factorial : ℝ) ∧
    (n.factorial : ℝ) <
      √(2 * Real.pi) * (√(n : ℝ) * (n : ℝ) ^ n) * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac := factorial_eq_stir (m := m)
  have hpos := tail_pos (n := m + 1) (by omega)
  have hlt := tail_lt (n := m + 1) (by omega)
  have hbase : (0 : ℝ) < √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
    have h1 : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h2 : (0 : ℝ) < √(((m + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hn0
    positivity
  rw [problem19_d] at hfac
  rw [stirTerm] at hfac
  constructor
  · -- `exp(−tail) > exp(−1/(12n))`
    have hexp : Real.exp (-(1 / (12 * ((m + 1 : ℕ) : ℝ)))) < Real.exp (-tailInt (m + 1)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hcalc : √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
        Real.exp (-((m + 1 : ℕ) : ℝ)) =
        √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
          Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ)))) *
          Real.exp (-(1 / (12 * ((m + 1 : ℕ) : ℝ)))) := by
      have hexpsum : Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ))) *
          Real.exp (-(1 / (12 * ((m + 1 : ℕ) : ℝ)))) = Real.exp (-((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [mul_assoc (√(2 * Real.pi)), mul_assoc (√(2 * Real.pi))]
      rw [show √(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
          Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ))) *
          Real.exp (-(1 / (12 * ((m + 1 : ℕ) : ℝ)))) =
          √(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
          (Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ))) *
          Real.exp (-(1 / (12 * ((m + 1 : ℕ) : ℝ))))) by ring, hexpsum]
    rw [hfac, hcalc]
    have hmulpos : (0 : ℝ) < √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) *
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
        Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ)))) := by
      have h1 : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2 : (0 : ℝ) < √(((m + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hn0
      positivity
    exact (mul_lt_mul_of_pos_left hexp hmulpos)
  · have hexp : Real.exp (-tailInt (m + 1)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    rw [hfac]
    have hmulpos : (0 : ℝ) < √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) *
        ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
        Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ)))) := by
      have h1 : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2 : (0 : ℝ) < √(((m + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hn0
      positivity
    calc √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
          Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ)))) *
          Real.exp (-tailInt (m + 1))
        < √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) *
          Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ)))) * 1 := by
          exact mul_lt_mul_of_pos_left hexp hmulpos
      _ = √(2 * Real.pi) * (√(((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
          Real.exp (-((m + 1 : ℕ) : ℝ) + 1 / (12 * ((m + 1 : ℕ) : ℝ))) := by ring

/-- `n^{n+1/2} = √n · nⁿ` (the form in which Spivak writes the Stirling factor). -/
theorem rpow_half_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((n : ℝ) + 1 / 2) = √(n : ℝ) * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  ring

end

end Chapter27
end Spivak
