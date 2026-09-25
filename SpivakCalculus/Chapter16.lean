/-
# Spivak, *Calculus*, Chapter 16: `π` is irrational

Niven's proof as Spivak gives it, with Spivak's derivative, the Chapter 13 integral
and the Second Fundamental Theorem (Chapter 14).  `π`, `sin`, `cos` are Mathlib's,
which Chapter 15 identifies with Spivak's (`Chapter15.piS_eq`, `sinS_eq`, `cosS_eq`).

* `fₙ(x) = xⁿ(1-x)ⁿ/n!` satisfies `0 < fₙ < 1/n!` on `(0, 1)`, and all its
  derivatives take integer values at `0` and `1` (`f_deriv_int_zero/one`);
* `aⁿ/n! → 0` (`pow_div_factorial_small`), by Spivak's halving argument;
* **Theorem 1**: `π²` is irrational, hence so is `π`.
-/
import SpivakCalculus.Chapter15

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace Spivak
namespace Chapter16

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real Polynomial

/-! ## The functions `fₙ` -/

/-- `xⁿ(1 - x)ⁿ` with integer coefficients. -/
noncomputable def fZ (n : ℕ) : ℤ[X] := X ^ n * (1 - X) ^ n

/-- `fₙ = xⁿ(1 - x)ⁿ/n!` as a real polynomial. -/
noncomputable def fR (n : ℕ) : ℝ[X] := C (1 / (n.factorial : ℝ)) * (fZ n).map (Int.castRingHom ℝ)

/-- `fₙ⁽ᵏ⁾(x)`. -/
noncomputable def D (n k : ℕ) (x : ℝ) : ℝ := ((⇑derivative)^[k] (fR n)).eval x

theorem D_zero (n : ℕ) (x : ℝ) : D n 0 x = x ^ n * (1 - x) ^ n / n.factorial := by
  simp [D, fR, fZ]; ring

theorem hasDeriv_D (n k : ℕ) (x : ℝ) : HasDerivAtPoint (D n k) x (D n (k + 1) x) := by
  have := polynomial_hasDeriv ((⇑derivative)^[k] (fR n)) x
  simp only [D, Function.iterate_succ_apply']
  exact this

theorem fZ_natDegree (n : ℕ) : (fZ n).natDegree ≤ 2 * n := by
  unfold fZ
  calc (X ^ n * (1 - X) ^ n : ℤ[X]).natDegree ≤ (X ^ n : ℤ[X]).natDegree + ((1 - X) ^ n : ℤ[X]).natDegree :=
        natDegree_mul_le
    _ ≤ n + n := by
        gcongr
        · exact natDegree_pow_le.trans (by simp)
        · exact natDegree_pow_le.trans (by
            have : (1 - X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
            nlinarith)
    _ = 2 * n := by ring

theorem D_high (n : ℕ) (x : ℝ) : D n (2 * n + 2) x = 0 := by
  have : (fR n).natDegree < 2 * n + 2 := by
    unfold fR
    calc (C (1 / (n.factorial : ℝ)) * (fZ n).map (Int.castRingHom ℝ)).natDegree
        ≤ (C (1 / (n.factorial : ℝ))).natDegree + ((fZ n).map (Int.castRingHom ℝ)).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + 2 * n := add_le_add (by simp) ((natDegree_map_le).trans (fZ_natDegree n))
      _ < 2 * n + 2 := by omega
  simp [D, iterate_derivative_eq_zero this]

/-- The integer `k! · (coefficient of xᵏ in xⁿ(1-x)ⁿ)` is divisible by `n!`. -/
theorem fZ_deriv_zero_dvd (n k : ℕ) :
    (n.factorial : ℤ) ∣ ((⇑derivative)^[k] (fZ n)).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self]
  unfold fZ
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [nsmul_eq_mul]
    exact Dvd.dvd.mul_right (by exact_mod_cast Nat.factorial_dvd_factorial h) _
  · simp

theorem D_eval_int (n k : ℕ) (m : ℤ) :
    D n k m = ((((⇑derivative)^[k] (fZ n)).eval m : ℤ) : ℝ) / n.factorial := by
  simp only [D, fR, iterate_derivative_C_mul, iterate_derivative_map, eval_mul, eval_C]
  rw [eval_intCast_map]
  simp only [eq_intCast, Int.cast_id]
  ring

theorem fZ_comp (n : ℕ) : (fZ n).comp (1 - X) = fZ n := by
  simp [fZ, mul_comm]

theorem fZ_deriv_one_dvd (n k : ℕ) :
    (n.factorial : ℤ) ∣ ((⇑derivative)^[k] (fZ n)).eval 1 := by
  have h := iterate_derivative_comp_one_sub_X (fZ n) k
  rw [fZ_comp] at h
  rw [h, eval_mul, eval_comp]
  simp only [eval_pow, eval_neg, eval_one, eval_sub, eval_X, sub_self]
  exact Dvd.dvd.mul_left (fZ_deriv_zero_dvd n k) _

/-- `fₙ⁽ᵏ⁾(0)` is an integer. -/
theorem f_deriv_int_zero (n k : ℕ) : ∃ z : ℤ, D n k 0 = z := by
  obtain ⟨m, hm⟩ := fZ_deriv_zero_dvd n k
  refine ⟨m, ?_⟩
  have := D_eval_int n k 0
  push_cast at this
  rw [this, hm]; push_cast
  field_simp

/-- `fₙ⁽ᵏ⁾(1)` is an integer. -/
theorem f_deriv_int_one (n k : ℕ) : ∃ z : ℤ, D n k 1 = z := by
  obtain ⟨m, hm⟩ := fZ_deriv_one_dvd n k
  refine ⟨m, ?_⟩
  have := D_eval_int n k 1
  push_cast at this
  rw [this, hm]; push_cast
  field_simp

/-- `0 < fₙ(x) < 1/n!` for `0 < x < 1`. -/
theorem f_bounds {n : ℕ} (hn1 : 1 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < D n 0 x ∧ D n 0 x < 1 / n.factorial := by
  rw [D_zero]
  have h1 : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  have h2 : x * (1 - x) < 1 := by nlinarith [hx.1, hx.2]
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [← mul_pow]
  constructor
  · positivity
  · rw [div_lt_div_iff_of_pos_right hf]
    exact pow_lt_one₀ h1.le h2 (by omega)

/-! ## `aⁿ/n!` is eventually small -/

/-- Spivak's argument: past `n₀ ≥ 2a` each step at least halves `aⁿ/n!`. -/
theorem pow_div_factorial_small {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ n : ℕ, a ^ n / n.factorial < ε := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * a)
  have step : ∀ k : ℕ, a ^ (n₀ + k) / (n₀ + k).factorial ≤ (1 / 2) ^ k * (a ^ n₀ / n₀.factorial) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n₀ + (k + 1) = (n₀ + k) + 1 by ring, pow_succ, Nat.factorial_succ]
      push_cast
      have hf : (0:ℝ) < (n₀ + k).factorial := by exact_mod_cast Nat.factorial_pos _
      have hn1 : (0:ℝ) < n₀ + k + 1 := by positivity
      have hle : a / (n₀ + k + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn1]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
      calc a ^ (n₀ + k) * a / ((n₀ + k + 1) * (n₀ + k).factorial)
          = (a / (n₀ + k + 1)) * (a ^ (n₀ + k) / (n₀ + k).factorial) := by field_simp
        _ ≤ (1 / 2) * ((1 / 2) ^ k * (a ^ n₀ / n₀.factorial)) := by
          gcongr
        _ = (1 / 2) ^ (k + 1) * (a ^ n₀ / n₀.factorial) := by ring
  set c := a ^ n₀ / n₀.factorial
  have hc : 0 ≤ c := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (c + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n₀ + k, lt_of_le_of_lt (step k) ?_⟩
  calc (1 / 2) ^ k * c ≤ (1 / 2) ^ k * (c + 1) := by gcongr; linarith
    _ < ε / (c + 1) * (c + 1) := by gcongr
    _ = ε := by field_simp

/-! ## Theorem 1 -/

/-- **Theorem 1.** `π²` is irrational. -/
theorem theorem1_sq : Irrational (π ^ 2) := by
  rintro ⟨q, hq⟩
  -- write `π² = a/b` with `a, b` positive integers
  have hpos : (0:ℝ) < π ^ 2 := by positivity
  have hq0 : 0 < q := by exact_mod_cast (hq ▸ hpos : (0:ℝ) < q)
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have hb : (0:ℝ) < b := by exact_mod_cast q.den_pos
  have hnum : (q.num : ℝ) = a := by
    have : 0 ≤ q.num := (Rat.num_pos.mpr hq0).le
    have h := Int.toNat_of_nonneg this
    simp only [a]
    exact_mod_cast h.symm
  have hab : π ^ 2 = a / b := by
    rw [← hq, ← hnum]; exact_mod_cast (Rat.num_div_den q).symm
  have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hapos : (0:ℝ) < a := by rw [← hnum]; exact_mod_cast Rat.num_pos.mpr hq0
  -- choose `n` with `π aⁿ/n! < 1`
  obtain ⟨n, hn⟩ := pow_div_factorial_small ha0 (show 0 < 1 / π by positivity)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn
      have := Real.pi_gt_three
      rw [lt_inv_comm₀ one_pos Real.pi_pos] at hn
      linarith
    · exact h
  set Q := π ^ 2
  set c : ℕ → ℝ := fun j => (-1) ^ j * Q ^ (n - j) * (b : ℝ) ^ n
  have hc : ∀ j < n, c j + Q * c (j + 1) = 0 := fun j hj => by
    simp only [c]
    rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ, pow_succ]
    ring
  -- `G = bⁿ ∑ (-1)ʲ π^{2n-2j} fₙ^{(2j)}` and its first two derivatives
  set G : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (n + 1), c j * D n (2 * j) x
  set G1 : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (n + 1), c j * D n (2 * j + 1) x
  set G2 : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (n + 1), c j * D n (2 * j + 2) x
  have hG : ∀ x, HasDerivAtPoint G x (G1 x) := fun x =>
    Chapter10.hasDeriv_finset_sum _ fun j _ => Chapter10.theorem5 _ (hasDeriv_D n (2 * j) x)
  have hG1 : ∀ x, HasDerivAtPoint G1 x (G2 x) := fun x =>
    Chapter10.hasDeriv_finset_sum _ fun j _ => Chapter10.theorem5 _ (hasDeriv_D n (2 * j + 1) x)
  -- (3): `G'' + π² G = π² aⁿ fₙ`
  have hbn : (b : ℝ) ^ n * Q ^ n = a ^ n := by
    rw [hab, div_pow, mul_div_cancel₀ _ (pow_pos hb n).ne']
  have h3 : ∀ x, G2 x + Q * G x = Q * a ^ n * D n 0 x := by
    intro x
    simp only [G, G2]
    rw [Finset.sum_range_succ, Finset.mul_sum, Finset.sum_range_succ']
    have e1 : D n (2 * n + 2) x = 0 := D_high n x
    rw [e1, mul_zero, add_zero]
    have hsum : ∑ j ∈ Finset.range n, c j * D n (2 * j + 2) x +
        ∑ j ∈ Finset.range n, Q * (c (j + 1) * D n (2 * (j + 1)) x) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      have := hc j (Finset.mem_range.mp hj)
      linear_combination (D n (2 * j + 2) x) * this
    simp only [c, Nat.sub_zero, pow_zero, one_mul, mul_zero] at hsum ⊢
    rw [← hbn]
    linear_combination hsum
  -- `H = G' sin πx - π G cos πx` has `H' = π² aⁿ fₙ sin πx`
  set H : ℝ → ℝ := fun x => G1 x * Real.sin (π * x) - π * G x * Real.cos (π * x)
  have hlin : ∀ x, HasDerivAtPoint (fun x => π * x) x π := fun x => by
    simpa using hasDeriv_linear π 0 x
  have hH : ∀ x, HasDerivAtPoint H x (Q * a ^ n * D n 0 x * Real.sin (π * x)) := fun x => by
    have hs := Chapter10.theorem9 (hlin x) (Bridge.hasDeriv_sin (π * x))
    have hco := Chapter10.theorem9 (hlin x) (Bridge.hasDeriv_cos (π * x))
    have := Chapter10.sub_deriv (Chapter10.theorem4 (hG1 x) hs)
      (Chapter10.theorem4 (Chapter10.theorem5 π (hG x)) hco)
    simp only [Function.comp_def] at this
    convert this using 1
    have := h3 x
    simp only [Q] at this ⊢
    linear_combination (-Real.sin (π * x)) * this
  -- the integrand and the Second Fundamental Theorem
  set F : ℝ → ℝ := fun x => Q * a ^ n * D n 0 x * Real.sin (π * x)
  have hFc : Cont F := fun x => Chapter09.theorem1 ⟨_, by
    have := Chapter10.theorem4 (Chapter10.theorem5 (Q * a ^ n) (hasDeriv_D n 0 x))
      (Chapter10.theorem9 (hlin x) (Bridge.hasDeriv_sin (π * x)))
    exact this⟩
  have hFint : Integrable F 0 1 := integrable_of_cont hFc one_pos
  have hFTC : integral F 0 1 = H 1 - H 0 := Chapter14.theorem2 one_pos hFint (fun x _ => hH x)
  have hH1 : H 1 - H 0 = π * (G 1 + G 0) := by
    simp only [H, mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]; ring
  -- `G(0) + G(1)` is an integer
  have hGint : ∃ z : ℤ, G 1 + G 0 = z := by
    have hcj : ∀ j ∈ Finset.range (n + 1), ∃ z : ℤ, c j = z := fun j hj => by
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine ⟨(-1) ^ j * (a : ℤ) ^ (n - j) * (b : ℤ) ^ j, ?_⟩
      simp only [c]
      rw [hab]
      push_cast
      rw [div_pow, show (b : ℝ) ^ n = b ^ (n - j) * b ^ j by rw [← pow_add]; congr 1; omega]
      field_simp
    have hterm : ∀ y : ℝ, (∀ k, ∃ z : ℤ, D n k y = z) → ∃ z : ℤ, G y = z := by
      intro y hy
      choose zc hzc using hcj
      choose zd hzd using hy
      refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, zc j.1 j.2 * zd (2 * j.1), ?_⟩
      simp only [G]
      push_cast
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hzc j.1 j.2, hzd]
    obtain ⟨z1, hz1⟩ := hterm 1 (f_deriv_int_one n)
    obtain ⟨z0, hz0⟩ := hterm 0 (f_deriv_int_zero n)
    exact ⟨z1 + z0, by rw [hz1, hz0]; push_cast; ring⟩
  obtain ⟨z, hz⟩ := hGint
  -- `0 < ∫₀¹ F ≤ π² aⁿ/n!`, so `0 < z < 1`
  have hF0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ F x := by
    intro x hx
    rcases hx.1.lt_or_eq with h0 | rfl
    · rcases hx.2.lt_or_eq with h1 | rfl
      · have := (f_bounds hn1 ⟨h0, h1⟩).1
        have : 0 ≤ Real.sin (π * x) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos])
        simp only [F]; positivity
      · simp [F]
    · simp [F]
  have hFpos : 0 < integral F 0 1 := by
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
    refine problem31_b (a := 0) (b := 1) (x₀ := 1 / 2) one_pos hFint hF0
      ⟨by norm_num, by norm_num⟩ (hFc _) ?_
    have := (f_bounds hn1 hhalf).1
    have : 0 < Real.sin (π * (1 / 2)) := by rw [mul_one_div, Real.sin_pi_div_two]; norm_num
    simp only [F]; positivity
  have hFle : integral F 0 1 ≤ Q * a ^ n / n.factorial := by
    have := (theorem7 one_pos hFint (m := 0) (M := Q * a ^ n / n.factorial)
      hF0 (fun x hx => ?_)).2
    · simpa using this
    · rcases hx.1.lt_or_eq with h0 | rfl
      · rcases hx.2.lt_or_eq with h1 | rfl
        · have hb1 := f_bounds hn1 ⟨h0, h1⟩
          have hs1 := Real.sin_le_one (π * x)
          have hs0 : 0 ≤ Real.sin (π * x) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [Real.pi_pos])
          have hQa : 0 ≤ Q * a ^ n := by positivity
          have hQaD : 0 ≤ Q * a ^ n * D n 0 x := by have := hb1.1; positivity
          simp only [F]
          calc Q * a ^ n * D n 0 x * Real.sin (π * x) ≤ Q * a ^ n * D n 0 x * 1 := by gcongr
            _ ≤ Q * a ^ n * (1 / n.factorial) := by rw [mul_one]; gcongr; exact hb1.2.le
            _ = Q * a ^ n / n.factorial := by ring
        · simp [F]; positivity
      · simp [F]; positivity
  rw [hFTC, hH1, hz] at hFpos hFle
  have hzpos : (0:ℝ) < z := by
    have := Real.pi_pos
    exact pos_of_mul_pos_right hFpos this.le
  have hzlt : (z:ℝ) < 1 := by
    have hpi := Real.pi_pos
    have : π * z ≤ π * (π * (a ^ n / n.factorial)) := by
      calc π * z ≤ Q * a ^ n / n.factorial := hFle
        _ = π * (π * (a ^ n / n.factorial)) := by simp only [Q]; ring
    have h2 : (z:ℝ) ≤ π * (a ^ n / n.factorial) := le_of_mul_le_mul_left this hpi
    have h3 : π * (a ^ n / n.factorial) < 1 := by
      rw [lt_div_iff₀ hpi] at hn; linarith
    linarith
  have h1 : (0:ℤ) < z := by exact_mod_cast hzpos
  have h2 : z < (1:ℤ) := by exact_mod_cast hzlt
  omega

/-- **Theorem 1.** `π` is irrational. -/
theorem theorem1 : Irrational π := fun h => theorem1_sq (by
  obtain ⟨q, hq⟩ := h
  exact ⟨q ^ 2, by push_cast; rw [hq]⟩)

end Chapter16
end Spivak
