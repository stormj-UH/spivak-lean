/-
# Spivak, *Calculus*, Chapter 21: `e` is transcendental

`Transcendental ℚ (Real.exp 1)`: no nonzero rational polynomial has `e` as a
root.

The proof is Hermite's.  Mathlib supplies the analytical heart as
`LindemannWeierstrass.exp_polynomial_approx`: for `f : ℤ[X]` with `f(0) ≠ 0`
there is a constant `c` such that for every large prime `p` there are an
integer `nₚ` with `p ∤ nₚ` and a `gₚ : ℤ[X]` with

    ‖nₚ·exp r − p·gₚ(r)‖ ≤ c^p/(p−1)!  for every complex root `r` of `f`.

Take `f = ∏_{i<N}(X − (i+1))`, whose roots are `1, …, N`.  If
`∑_{k≤N} aₖ eᵏ = 0` with `aₖ ∈ ℤ` and `a₀ ≠ 0`, combining the estimates with the
`aₖ` gives an integer

    I = a₀·nₚ − p·(a₀·gₚ(0) − ∑_{k≤N} aₖ·gₚ(k))

not divisible by `p`, hence `|I| ≥ 1`, yet bounded by `(∑|aₖ|)·c^p/(p−1)! → 0`.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Spivak
namespace TranscendenceE

open Polynomial Filter Finset
open scoped Nat Topology

/-! ## Reductions -/

/-- A real number algebraic over `ℚ` is a root of a nonzero integer polynomial. -/
theorem exists_int_poly_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ q : ℤ[X], q ≠ 0 ∧ aeval x q = 0 := by
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, ?_, ?_⟩
  · simpa [IsLocalization.integerNormalization_eq_zero_iff] using hp0
  · obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) p
    have hmap : aeval x (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p) =
        aeval x ((IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).map
          (algebraMap ℤ ℚ)) := by
      simp [aeval_def, eval₂_map, IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
    rw [hmap, hb]
    simp [hp]

/-- Every nonzero integer polynomial is `Xᵐ` times one with nonzero constant term. -/
theorem exists_eval_zero_ne (q : ℤ[X]) (hq : q ≠ 0) :
    ∃ (m : ℕ) (q' : ℤ[X]), q' ≠ 0 ∧ q'.eval 0 ≠ 0 ∧ q = X ^ m * q' := by
  have key := pow_mul_divByMonic_rootMultiplicity_eq q (0 : ℤ)
  have hne := eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : ℤ) hq
  rw [C_0, sub_zero] at key hne
  refine ⟨q.rootMultiplicity 0, q /ₘ X ^ q.rootMultiplicity 0, ?_, hne, key.symm⟩
  intro hc
  rw [hc, mul_zero] at key
  exact hq key.symm

/-! ## The main theorem -/

/-- **`e` is transcendental.** -/
theorem transcendental_e : Transcendental ℚ (Real.exp 1) := by
  intro halg
  -- Step 1: an integer polynomial with nonzero constant term vanishing at `e`.
  obtain ⟨q₀, hq₀, hq₀e⟩ := exists_int_poly_of_isAlgebraic halg
  obtain ⟨m, q, hq, hq0, hqeq⟩ := exists_eval_zero_ne q₀ hq₀
  have hqe : aeval (Real.exp 1) q = 0 := by
    rw [hqeq, map_mul, map_pow, aeval_X] at hq₀e
    rcases mul_eq_zero.mp hq₀e with h | h
    · exact absurd h (by positivity)
    · exact h
  set N := q.natDegree with hNdef
  set a : ℕ → ℤ := fun k => q.coeff k with hadef
  have ha0 : a 0 ≠ 0 := by
    simpa [hadef, Polynomial.coeff_zero_eq_eval_zero] using hq0
  -- Step 2: the vanishing sum, with `e^k` written as `Real.exp k`.
  have hexp : ∀ k : ℕ, (Real.exp 1) ^ k = Real.exp k := by
    intro k; rw [← Real.exp_nat_mul]; norm_num
  have hsum : ∑ k ∈ range (N + 1), (a k : ℝ) * Real.exp k = 0 := by
    rw [← hqe, aeval_eq_sum_range]
    refine (sum_congr rfl fun k _ => ?_).symm
    rw [zsmul_eq_mul, hexp]
    try push_cast
    try ring
  -- Step 3: `N ≥ 1`, else the sum is the nonzero constant `a 0`.
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at hsum
      simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, Real.exp_zero, mul_one] at hsum
      exact ha0 (by exact_mod_cast hsum)
    · exact h
  -- Step 4: the auxiliary polynomial `f` with roots `1, …, N`.
  set f : ℤ[X] := ∏ i ∈ range N, (X - C ((i : ℤ) + 1)) with hfdef
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hfdef, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
    positivity
  have hfne : f ≠ 0 := fun hc => hf0 (by rw [hc]; simp)
  -- every `k+1` for `k < N` is a complex root of `f`
  have hroot : ∀ i ∈ range N, ((i : ℂ) + 1) ∈ f.aroots ℂ := by
    intro i hi
    rw [mem_aroots]
    refine ⟨hfne, ?_⟩
    rw [hfdef, map_prod]
    refine Finset.prod_eq_zero hi ?_
    simp
  -- Step 5: the analytical input.
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set A : ℤ := ∑ k ∈ range (N + 1), |a k| with hAdef
  have hApos : 0 < A := by
    refine lt_of_lt_of_le (abs_pos.mpr ha0) ?_
    rw [hAdef]
    exact Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _)
      (mem_range.mpr (by omega))
  -- Step 6: choose the prime `p`.
  have hlim : Tendsto (fun n : ℕ => (A : ℝ) * |c| * (|c| ^ n / n !)) atTop (𝓝 0) := by
    have h := FloorSemiring.tendsto_pow_div_factorial_atTop (|c|)
    have := h.const_mul ((A : ℝ) * |c|)
    simpa using this
  have hev : ∀ᶠ n : ℕ in atTop, (A : ℝ) * |c| * (|c| ^ n / n !) < 1 := by
    have := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
    exact this
  obtain ⟨P, hP⟩ := eventually_atTop.mp hev
  obtain ⟨p, hpge, hpprime⟩ :=
    Nat.exists_infinite_primes (max (max (P + 1) ((f.eval 0).natAbs + 1)) ((a 0).natAbs + 1))
  have hpP : P ≤ p - 1 := by
    have : P + 1 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpge
    omega
  have hpf : p > (f.eval 0).natAbs := by
    have : (f.eval 0).natAbs + 1 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpge
    omega
  have hpa : (a 0).natAbs < p := by
    have : (a 0).natAbs + 1 ≤ p := le_trans (le_max_right _ _) hpge
    omega
  have hp1 : 1 ≤ p := hpprime.one_lt.le
  obtain ⟨n, hpn, gp, hgpdeg, hgp⟩ := hc p hpf hpprime
  -- Step 7: the integer `I` and its two contradictory estimates.
  set G : ℕ → ℤ := fun k => gp.eval (k : ℤ) with hGdef
  -- the bound at each root, transported to `ℝ`
  have hbound : ∀ k ∈ range N, |(n : ℝ) * Real.exp (k + 1) - p * (G (k + 1) : ℝ)| ≤
      |c| ^ p / (p - 1)! := by
    intro k hk
    have h := hgp (hroot k hk)
    have hcast : (n : ℂ) * Complex.exp ((k : ℂ) + 1) - (p : ℂ) * (G (k + 1) : ℂ) =
        (((n : ℝ) * Real.exp (k + 1) - p * (G (k + 1) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have haev : (aeval ((k : ℂ) + 1) gp) = ((G (k + 1) : ℤ) : ℂ) := by
      have : ((k : ℂ) + 1) = ((((k : ℤ) + 1 : ℤ)) : ℂ) := by push_cast; ring
      rw [this, hGdef]
      rw [show (((k : ℤ) + 1 : ℤ) : ℂ) = algebraMap ℤ ℂ ((k : ℤ) + 1) by simp]
      rw [aeval_algebraMap_apply_eq_algebraMap_eval]
      push_cast
      simp
    rw [zsmul_eq_mul, nsmul_eq_mul, haev, hcast, Complex.norm_real] at h
    have hpow : c ^ p ≤ |c| ^ p := le_trans (le_abs_self _) (le_of_eq (abs_pow c p))
    have hfac : (0:ℝ) < ((p - 1)! : ℝ) := by positivity
    refine h.trans ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  -- the integer combination
  set M : ℤ := ∑ k ∈ range (N + 1), a k * G k with hMdef
  set I : ℤ := a 0 * n - p * (a 0 * G 0 - M) with hIdef
  -- (i) `I` is bounded by the analytic estimate
  have hIbound : |(I : ℝ)| ≤ (A : ℝ) * (|c| ^ p / (p - 1)!) := by
    have key : (I : ℝ) = -∑ k ∈ range N, (a (k + 1) : ℝ) *
        ((n : ℝ) * Real.exp (k + 1) - p * (G (k + 1) : ℝ)) := by
      have e1 : ∑ k ∈ range (N + 1), (a k : ℝ) *
          ((n : ℝ) * Real.exp k - p * (G k : ℝ)) = -(p : ℝ) * (M : ℝ) := by
        rw [Finset.sum_congr rfl (fun k _ => by ring :
          ∀ k ∈ range (N + 1), (a k : ℝ) * ((n : ℝ) * Real.exp k - p * (G k : ℝ)) =
            (n : ℝ) * ((a k : ℝ) * Real.exp k) - (p : ℝ) * ((a k : ℝ) * (G k : ℝ)))]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_zero,
          zero_sub, hMdef]
        push_cast
        ring
      rw [Finset.sum_range_succ'] at e1
      simp only [Nat.cast_zero, Real.exp_zero, mul_one] at e1
      rw [hIdef]
      push_cast
      push_cast at e1
      linarith [e1]
    rw [key, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ k ∈ range N, |(a (k + 1) : ℝ) *
        ((n : ℝ) * Real.exp (k + 1) - p * (G (k + 1) : ℝ))| ≤
        |(a (k + 1) : ℝ)| * (|c| ^ p / (p - 1)!) := by
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound k hk) (abs_nonneg _)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hA : (A : ℝ) = ∑ k ∈ range (N + 1), |(a k : ℝ)| := by
      rw [hAdef]; push_cast; rfl
    rw [hA, Finset.sum_range_succ']
    linarith [abs_nonneg ((a 0 : ℝ))]
  -- (ii) `p ∤ I`, so `|I| ≥ 1`
  have hIne : I ≠ 0 := by
    intro hc0
    have hdvd : (p : ℤ) ∣ a 0 * n := ⟨a 0 * G 0 - M, by rw [hIdef] at hc0; linarith⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpprime
    rcases hpZ.dvd_mul.mp hdvd with h | h
    · have h1 : (p : ℤ) ≤ |a 0| := Int.le_of_dvd (abs_pos.mpr ha0) ((dvd_abs _ _).mpr h)
      rw [Int.abs_eq_natAbs] at h1
      have h2 : p ≤ (a 0).natAbs := by exact_mod_cast h1
      omega
    · exact hpn h
  have hIge : (1 : ℝ) ≤ |(I : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hIne
  -- Step 8: the contradiction.
  have hfin : (A : ℝ) * (|c| ^ p / (p - 1)!) < 1 := by
    have hpe : |c| ^ p = |c| * |c| ^ (p - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpe]
    have := hP (p - 1) hpP
    calc (A : ℝ) * (|c| * |c| ^ (p - 1) / (p - 1)!)
        = (A : ℝ) * |c| * (|c| ^ (p - 1) / (p - 1)!) := by ring
      _ < 1 := this
  linarith [hIbound, hIge, hfin]

end TranscendenceE
end Spivak
