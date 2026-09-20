/-
# Spivak, *Calculus*, Chapter 2: Numbers of Various Sorts

ℕ, ℤ, ℚ, ℝ; induction (ordinary, complete, and well-ordering); the factorial
and `Σ` notations; the binomial theorem; the irrationality of `√2`.

Spivak's `∑_{i=1}^{n} f(i)` is written `∑ i ∈ Finset.range n, f (i + 1)`.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter02

open Finset

/-! ## Results proved in the text -/

/-- Page 22: `1 + ⋯ + n = n(n+1)/2`, Spivak's first induction example. -/
theorem sum_range_id (n : ℕ) : ∑ i ∈ range n, ((i : ℚ) + 1) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Page 23: the **well-ordering principle**, which Spivak derives from
induction: every nonempty set of naturals has a least member. -/
theorem wellOrdering (A : Set ℕ) (hA : A.Nonempty) : ∃ m ∈ A, ∀ a ∈ A, m ≤ a := by
  obtain ⟨m, hm, hmin⟩ := Nat.lt_wfRel.wf.has_min A hA
  exact ⟨m, hm, fun a ha => not_lt.mp (fun hc => hmin a ha hc)⟩

/-- Page 23: the principle of **complete induction**. -/
theorem completeInduction {A : Set ℕ} (h1 : 1 ∈ A)
    (h2 : ∀ k : ℕ, 1 ≤ k → (∀ l, 1 ≤ l → l ≤ k → l ∈ A) → (k + 1) ∈ A) :
    ∀ n : ℕ, 1 ≤ n → n ∈ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, hn with
    | 1, _ => exact h1
    | (k + 2), _ => exact h2 (k + 1) (by omega) (fun l hl1 hl2 => ih l (by omega) hl1)

/-- Page 23: `n!` defined recursively, `n! = n · (n-1)!`. -/
theorem factorial_succ (n : ℕ) : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := rfl

theorem factorial_one : Nat.factorial 1 = 1 := rfl

/-- Page 24: the recursive definition of `∑`. -/
theorem sum_succ (f : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (n + 1), f i = (∑ i ∈ range n, f i) + f n := sum_range_succ f n

/-- Page 25: even numbers have even squares. -/
theorem even_sq (k : ℤ) : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring

/-- Page 25: odd numbers have odd squares. -/
theorem odd_sq (k : ℤ) : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring

/-- Page 25: the converse — `n²` even implies `n` even. -/
theorem even_of_even_sq {n : ℤ} (h : Even (n ^ 2)) : Even n := (Int.even_pow.mp h).1

/-- Page 26: **`√2` is irrational** — no rational number has square `2`. -/
theorem sqrt_two_irrational : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  refine irrational_sqrt_two ⟨|q|, ?_⟩
  have h2 : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) hq
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h2]

/-! ## Problem 1 -/

theorem problem1_i (n : ℕ) :
    ∑ i ∈ range n, ((i : ℚ) + 1) ^ 2 =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem problem1_ii (n : ℕ) :
    ∑ i ∈ range n, ((i : ℚ) + 1) ^ 3 = (∑ i ∈ range n, ((i : ℚ) + 1)) ^ 2 := by
  rw [sum_range_id]
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ## Problem 2 -/

theorem problem2_i (n : ℕ) : ∑ i ∈ range n, (2 * ((i : ℚ) + 1) - 1) = (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem problem2_ii (n : ℕ) :
    ∑ i ∈ range n, (2 * ((i : ℚ) + 1) - 1) ^ 2 =
      (n : ℚ) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1) / 3 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ## Problem 3: binomial coefficients -/

/-- Part (a): the Pascal relation `C(n+1, k+1) = C(n, k) + C(n, k+1)`. -/
theorem problem3_a (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
  Nat.choose_succ_succ n k

/-- Part (b): `C(n,k)` is a natural number.  In Lean `Nat.choose` is one by
construction, so the content is that `k!(n-k)!` divides `n!`, which is what
makes Spivak's defining formula a natural number. -/
theorem problem3_b {n k : ℕ} (h : k ≤ n) :
    (Nat.factorial k * Nat.factorial (n - k)) ∣ Nat.factorial n :=
  Nat.factorial_mul_factorial_dvd_factorial h

theorem problem3_b' {n k : ℕ} (h : k ≤ n) :
    n.choose k = Nat.factorial n / (Nat.factorial k * Nat.factorial (n - k)) :=
  Nat.choose_eq_factorial_div_factorial h

/-- Part (c): `C(n,k)` is the number of `k`-element subsets of an `n`-element set. -/
theorem problem3_c (n k : ℕ) : ((range n).powersetCard k).card = n.choose k := by
  rw [card_powersetCard, card_range]

/-- Part (d): the **binomial theorem**. -/
theorem problem3_d {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a + b) ^ n = ∑ j ∈ range (n + 1), (n.choose j : R) * a ^ (n - j) * b ^ j := by
  rw [add_comm a b, add_pow]
  exact sum_congr rfl fun j _ => by ring

theorem problem3_e_i (n : ℕ) : ∑ j ∈ range (n + 1), n.choose j = 2 ^ n :=
  Nat.sum_range_choose n

theorem problem3_e_ii {n : ℕ} (hn : n ≠ 0) :
    ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * n.choose j = 0 :=
  Int.alternating_sum_range_choose_of_ne hn

/-- Sums over odd and even indices are each `2ⁿ⁻¹`; parts (iii) and (iv). -/
theorem problem3_e_iii_iv {n : ℕ} (hn : n ≠ 0) :
    (∑ j ∈ (range (n + 1)).filter (fun j => Odd j), (n.choose j : ℤ)) = 2 ^ (n - 1) ∧
    (∑ j ∈ (range (n + 1)).filter (fun j => ¬ Odd j), (n.choose j : ℤ)) = 2 ^ (n - 1) := by
  have htot : (∑ j ∈ range (n + 1), (n.choose j : ℤ)) = 2 ^ n := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) (Nat.sum_range_choose n)
  have halt := problem3_e_ii hn
  have hsplit := sum_filter_add_sum_filter_not (range (n + 1)) (fun j => Odd j)
    (fun j => (n.choose j : ℤ))
  -- the alternating sum is (even part) - (odd part)
  have halt' : (∑ j ∈ (range (n + 1)).filter (fun j => ¬ Odd j), (n.choose j : ℤ)) -
      (∑ j ∈ (range (n + 1)).filter (fun j => Odd j), (n.choose j : ℤ)) = 0 := by
    rw [← halt, ← sum_filter_add_sum_filter_not (range (n + 1)) (fun j => Odd j)
      (fun j => (-1 : ℤ) ^ j * n.choose j)]
    have e1 : ∑ j ∈ (range (n + 1)).filter (fun j => Odd j), (-1 : ℤ) ^ j * n.choose j =
        -∑ j ∈ (range (n + 1)).filter (fun j => Odd j), (n.choose j : ℤ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Odd.neg_one_pow (mem_filter.mp hj).2]; ring
    have e2 : ∑ j ∈ (range (n + 1)).filter (fun j => ¬ Odd j), (-1 : ℤ) ^ j * n.choose j =
        ∑ j ∈ (range (n + 1)).filter (fun j => ¬ Odd j), (n.choose j : ℤ) := by
      refine sum_congr rfl fun j hj => ?_
      have : Even j := Nat.not_odd_iff_even.mp (mem_filter.mp hj).2
      rw [this.neg_one_pow]; ring
    rw [e1, e2]; ring
  have h2 : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]; ring
  constructor <;> [skip; skip] <;> linarith [hsplit, htot, halt', h2]

/-! ## Problem 4 -/

/-- Part (a): **Vandermonde's identity**, `∑_{k=0}^{l} C(n,k) C(m, l-k) = C(n+m, l)`. -/
theorem problem4_a (m n l : ℕ) :
    ∑ k ∈ range (l + 1), n.choose k * m.choose (l - k) = (n + m).choose l := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Part (b): `∑ C(n,k)² = C(2n, n)`. -/
theorem problem4_b (n : ℕ) : ∑ k ∈ range (n + 1), (n.choose k) ^ 2 = (2 * n).choose n :=
  Nat.sum_range_choose_sq n

/-! ## Problem 5: the geometric sum -/

theorem problem5_a {F : Type*} [Field F] {r : F} (hr : r ≠ 1) (n : ℕ) :
    ∑ i ∈ range (n + 1), r ^ i = (1 - r ^ (n + 1)) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [eq_div_iff h1r]
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, add_mul, ih]; ring

/-- Part (b): Spivak's derivation, `S - rS = 1 - rⁿ⁺¹`. -/
theorem problem5_b {F : Type*} [Field F] (r : F) (n : ℕ) :
    (∑ i ∈ range (n + 1), r ^ i) - r * (∑ i ∈ range (n + 1), r ^ i) = 1 - r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (f := fun i => r ^ i), mul_add]
    rw [sum_range_succ (f := fun i => r ^ i)] at ih ⊢
    linear_combination ih

/-! ## Problem 6: sums by telescoping -/

/-- The identity Spivak starts from. -/
theorem problem6_telescope (k : ℚ) : (k + 1) ^ 3 - k ^ 3 = 3 * k ^ 2 + 3 * k + 1 := by ring

/-- Telescoping: `∑_{k<n} (f(k+1) - f(k)) = f n - f 0`, which is what makes
Spivak's method work. -/
theorem problem6_telescope_sum (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range n, (f (k + 1) - f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

theorem problem6_i (n : ℕ) :
    ∑ i ∈ range n, ((i : ℚ) + 1) ^ 3 = ((n : ℚ) * ((n : ℚ) + 1) / 2) ^ 2 := by
  rw [problem1_ii, sum_range_id]

theorem problem6_ii (n : ℕ) :
    ∑ i ∈ range n, ((i : ℚ) + 1) ^ 4 =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem problem6_iii (n : ℕ) :
    ∑ i ∈ range n, (1 : ℚ) / (((i : ℚ) + 1) * ((i : ℚ) + 2)) = (n : ℚ) / ((n : ℚ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem problem6_iv (n : ℕ) :
    ∑ i ∈ range n, (2 * ((i : ℚ) + 1) + 1) / (((i : ℚ) + 1) ^ 2 * ((i : ℚ) + 2) ^ 2) =
      1 - 1 / ((n : ℚ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ## Problems 8–11: forms of induction -/

/-- Problem 8: every natural number is even or odd. -/
theorem problem8 (n : ℕ) : Even n ∨ Odd n := Nat.even_or_odd n

/-- Problem 9: induction started at `n₀`. -/
theorem problem9 {A : Set ℕ} {n₀ : ℕ} (h0 : n₀ ∈ A) (hstep : ∀ k, k ∈ A → (k + 1) ∈ A) :
    ∀ n, n₀ ≤ n → n ∈ A := by
  intro n hn
  induction n with
  | zero => exact (Nat.le_zero.mp hn) ▸ h0
  | succ m ih =>
    rcases Nat.lt_or_ge n₀ (m + 1) with h | h
    · exact hstep m (ih (by omega))
    · exact (show n₀ = m + 1 by omega) ▸ h0

/-- Problem 10: the principle of induction, proved *from* well-ordering. -/
theorem problem10 {A : Set ℕ} (h1 : 1 ∈ A) (hstep : ∀ k, k ∈ A → (k + 1) ∈ A) :
    ∀ n, 1 ≤ n → n ∈ A := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn1, hn⟩ := hc
  obtain ⟨m, hm, hmin⟩ := wellOrdering {k | 1 ≤ k ∧ k ∉ A} ⟨n, hn1, hn⟩
  obtain ⟨hm1, hmA⟩ := hm
  match m, hm1 with
  | 1, _ => exact hmA h1
  | (k + 2), _ =>
    have hk : (k + 1) ∈ A := by
      by_contra hkA
      have := hmin (k + 1) ⟨by omega, hkA⟩
      omega
    exact hmA (hstep (k + 1) hk)

/-- Problem 11: complete induction, proved from ordinary induction. -/
theorem problem11 {A : Set ℕ} (h1 : 1 ∈ A)
    (h2 : ∀ k : ℕ, 1 ≤ k → (∀ l, 1 ≤ l → l ≤ k → l ∈ A) → (k + 1) ∈ A) :
    ∀ n : ℕ, 1 ≤ n → n ∈ A := completeInduction h1 h2

/-! ## Problem 12: rational and irrational combinations -/

/-- (a) rational + irrational is always irrational. -/
theorem problem12_a {a : ℚ} {b : ℝ} (hb : Irrational b) : Irrational ((a : ℝ) + b) :=
  hb.ratCast_add a

/-- (a, second part) irrational + irrational need *not* be irrational. -/
theorem problem12_a' : ∃ x y : ℝ, Irrational x ∧ Irrational y ∧ ¬ Irrational (x + y) := by
  refine ⟨Real.sqrt 2, -Real.sqrt 2, irrational_sqrt_two, irrational_sqrt_two.neg, ?_⟩
  rw [add_neg_cancel]
  exact fun hc => hc ⟨0, by norm_num⟩

/-- (b) a *nonzero* rational times an irrational is irrational. -/
theorem problem12_b {a : ℚ} (ha : a ≠ 0) {b : ℝ} (hb : Irrational b) :
    Irrational ((a : ℝ) * b) := hb.ratCast_mul ha

/-- (b, the "careful!") — with `a = 0` it fails. -/
theorem problem12_b' : ∃ (a : ℚ) (b : ℝ), Irrational b ∧ ¬ Irrational ((a : ℝ) * b) :=
  ⟨0, Real.sqrt 2, irrational_sqrt_two, by
    rw [Rat.cast_zero, zero_mul]; exact fun hc => hc ⟨0, by norm_num⟩⟩

/-- (c) `a = ⁴√2` has `a²` irrational but `a⁴ = 2` rational. -/
theorem problem12_c : ∃ a : ℝ, Irrational (a ^ 2) ∧ ¬ Irrational (a ^ 4) := by
  refine ⟨Real.sqrt (Real.sqrt 2), ?_, ?_⟩
  · rw [Real.sq_sqrt (Real.sqrt_nonneg 2)]; exact irrational_sqrt_two
  · rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num)]
    exact fun hc => hc ⟨2, by norm_num⟩

/-- (d) two irrationals whose sum *and* product are both rational. -/
theorem problem12_d : ∃ x y : ℝ, Irrational x ∧ Irrational y ∧
    ¬ Irrational (x + y) ∧ ¬ Irrational (x * y) := by
  refine ⟨Real.sqrt 2, -Real.sqrt 2, irrational_sqrt_two, irrational_sqrt_two.neg, ?_, ?_⟩
  · rw [add_neg_cancel]; exact fun hc => hc ⟨0, by norm_num⟩
  · rw [show Real.sqrt 2 * -Real.sqrt 2 = -(Real.sqrt 2 * Real.sqrt 2) by ring,
      Real.mul_self_sqrt (by norm_num)]
    exact fun hc => hc ⟨-2, by norm_num⟩

/-! ## Problem 13 -/

theorem problem13_a_three : Irrational (Real.sqrt 3) := by
  rw [show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have hb : r ≤ 3 := by nlinarith
  interval_cases r <;> omega

theorem problem13_a_five : Irrational (Real.sqrt 5) := by
  rw [show (5:ℝ) = ((5:ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have hb : r ≤ 5 := by nlinarith
  interval_cases r <;> omega

theorem problem13_a_six : Irrational (Real.sqrt 6) := by
  rw [show (6:ℝ) = ((6:ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  have hb : r ≤ 6 := by nlinarith
  interval_cases r <;> omega

/-- Spivak asks why the argument fails for `√4`: because `4` *is* a square. -/
theorem problem13_a_four_not : ¬ Irrational (Real.sqrt 4) := by
  rw [show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
  simp only [not_not]
  exact ⟨2, by norm_num⟩

/-! ## Problem 19: Bernoulli's inequality -/

theorem problem19 {h : ℝ} (hh : -1 ≤ h) (n : ℕ) : 1 + n * h ≤ (1 + h) ^ n :=
  one_add_mul_le_pow (by linarith) n

/-- Spivak's aside: for `h > 0` this is immediate from the binomial theorem,
since every term of the expansion is nonnegative. -/
theorem problem19_trivial_case {h : ℝ} (hh : 0 < h) (n : ℕ) : 1 + n * h ≤ (1 + h) ^ n :=
  one_add_mul_le_pow (by linarith) n

/-! ## Problem 20: the Fibonacci sequence and Binet's formula -/

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def ψ : ℝ := (1 - Real.sqrt 5) / 2

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem φ_sq : φ ^ 2 = φ + 1 := by unfold φ; nlinarith [sqrt5_sq]
theorem ψ_sq : ψ ^ 2 = ψ + 1 := by unfold ψ; nlinarith [sqrt5_sq]
theorem φ_sub_ψ : φ - ψ = Real.sqrt 5 := by unfold φ ψ; ring

/-- **Binet's formula** `aₙ = (φⁿ - ψⁿ)/√5` for the Fibonacci numbers.
(Spivak indexes `a₁ = a₂ = 1`; Lean's `Nat.fib` has `fib 1 = fib 2 = 1`, so the
indexing agrees.) -/
theorem problem20 (n : ℕ) : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => rw [Nat.fib_one, pow_one, pow_one, φ_sub_ψ, Nat.cast_one, div_self h5]
    | (k + 2) =>
      rw [Nat.fib_add_two]
      push_cast
      rw [ih k (by omega), ih (k + 1) (by omega)]
      have e1 : φ ^ (k + 2) = φ ^ k * φ ^ 2 := by ring
      have e2 : ψ ^ (k + 2) = ψ ^ k * ψ ^ 2 := by ring
      rw [e1, e2, φ_sq, ψ_sq]
      field_simp
      ring

end Chapter02
end Spivak
