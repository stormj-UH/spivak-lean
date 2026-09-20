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

/-! ## Problem 7: Faulhaber's formula

`∑_{k<n} kᵖ` is a polynomial in `n` of degree `p+1` with leading coefficient
`1/(p+1)`.  Spivak asks for this via the telescoping method of Problem 6; the
closed form is classical and given by the Bernoulli numbers. -/

theorem problem7_faulhaber (n p : ℕ) :
    ∑ k ∈ range n, (k : ℚ) ^ p =
      ∑ i ∈ range (p + 1), bernoulli i * ((p + 1).choose i) * (n : ℚ) ^ (p + 1 - i) / (p + 1) :=
  sum_range_pow n p

/-- The leading term is `n^{p+1}/(p+1)`, as Spivak's table shows: the `i = 0`
summand of Faulhaber's formula. -/
theorem problem7_leading_term (n p : ℕ) :
    bernoulli 0 * (((p + 1).choose 0 : ℚ)) * (n : ℚ) ^ (p + 1 - 0) / (p + 1) =
      (n : ℚ) ^ (p + 1) / (p + 1) := by
  simp [bernoulli_zero]

/-! ## Problem 14 -/

theorem problem14_a : Irrational (Real.sqrt 2 + Real.sqrt 6) := by
  intro ⟨q, hq⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [show (2:ℝ) * 6 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  -- (√2+√6)² = 8 + 4√3, so √3 would be rational
  have key : Real.sqrt 3 = ((q ^ 2 - 8) / 4 : ℚ) := by
    have e : (Real.sqrt 2 + Real.sqrt 6) ^ 2 = 8 + 4 * Real.sqrt 3 := by
      have : (Real.sqrt 2 + Real.sqrt 6) ^ 2
          = Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * Real.sqrt 6) + Real.sqrt 6 ^ 2 := by ring
      rw [this, h2, h6, h26]; ring
    rw [← hq] at e
    push_cast at e ⊢
    linarith
  exact problem13_a_three ⟨(q ^ 2 - 8) / 4, key.symm⟩

theorem problem14_b : Irrational (Real.sqrt 2 + Real.sqrt 3) := by
  intro ⟨q, hq⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have key : Real.sqrt 6 = ((q ^ 2 - 5) / 2 : ℚ) := by
    have e : (Real.sqrt 2 + Real.sqrt 3) ^ 2 = 5 + 2 * Real.sqrt 6 := by
      have : (Real.sqrt 2 + Real.sqrt 3) ^ 2
          = Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * Real.sqrt 3) + Real.sqrt 3 ^ 2 := by ring
      rw [this, h2, h3, h23]; ring
    rw [← hq] at e
    push_cast at e ⊢
    linarith
  exact problem13_a_six ⟨(q ^ 2 - 5) / 2, key.symm⟩

/-! ## Problem 15

`(p ± √q)^m = a ± b√q` for rationals `a, b`; both halves at once, by induction. -/

theorem problem15 (p : ℚ) (q : ℕ) (m : ℕ) :
    ∃ a b : ℚ, ((p : ℝ) + Real.sqrt q) ^ m = (a : ℝ) + (b : ℝ) * Real.sqrt q ∧
      ((p : ℝ) - Real.sqrt q) ^ m = (a : ℝ) - (b : ℝ) * Real.sqrt q := by
  have hq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  induction m with
  | zero => exact ⟨1, 0, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨a, b, h1, h2⟩ := ih
    refine ⟨a * p + b * q, a + b * p, ?_, ?_⟩
    · rw [pow_succ, h1]; push_cast; linear_combination (b : ℝ) * hq
    · rw [pow_succ, h2]; push_cast; linear_combination (b : ℝ) * hq

/-! ## Problem 16: rational approximations to `√2` -/

theorem problem16_a {m n : ℕ} (hn : 0 < n) (h : (m : ℚ) ^ 2 / (n : ℚ) ^ 2 < 2) :
    2 < ((m : ℚ) + 2 * n) ^ 2 / ((m : ℚ) + n) ^ 2 := by
  have hn0 : (0:ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hm0 : (0:ℚ) ≤ (m : ℚ) := by positivity
  have hmn : (0:ℚ) < (m : ℚ) + n := by linarith
  rw [lt_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at h
  nlinarith

/-- Note: this part needs `0 < m`; at `m = 0` both sides equal `2`. -/
theorem problem16_a' {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : (m : ℚ) ^ 2 / (n : ℚ) ^ 2 < 2) :
    ((m : ℚ) + 2 * n) ^ 2 / ((m : ℚ) + n) ^ 2 - 2 < 2 - (m : ℚ) ^ 2 / (n : ℚ) ^ 2 := by
  have hn0 : (0:ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hm0 : (0:ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hmn : (0:ℚ) < (m : ℚ) + n := by linarith
  have hsq : (m : ℚ) ^ 2 < 2 * (n : ℚ) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at h; linarith
  have key : ((m : ℚ) + 2 * n) ^ 2 / ((m : ℚ) + n) ^ 2 + (m : ℚ) ^ 2 / (n : ℚ) ^ 2 < 4 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hm0 hmn, mul_pos hn0 hn0, mul_pos hm0 hn0]
  linarith

theorem problem16_b {m n : ℕ} (hn : 0 < n) (h : 2 < (m : ℚ) ^ 2 / (n : ℚ) ^ 2) :
    ((m : ℚ) + 2 * n) ^ 2 / ((m : ℚ) + n) ^ 2 < 2 := by
  have hn0 : (0:ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hm0 : (0:ℚ) ≤ (m : ℚ) := by positivity
  have hmn : (0:ℚ) < (m : ℚ) + n := by linarith
  rw [div_lt_iff₀ (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith

/-- Part (c): between any rational below `√2` and `√2` there is another
rational.  Spivak's map `m/n ↦ (m+2n)/(m+n)` jumps *over* `√2` by part (a), so
the witness is that map applied twice, `(3m+4n)/(2m+3n)`. -/
theorem problem16_c {m n : ℕ} (hn : 0 < n) (h : ((m : ℝ)) / n < Real.sqrt 2) :
    ∃ m' n' : ℕ, 0 < n' ∧ (m : ℝ) / n < (m' : ℝ) / n' ∧ (m' : ℝ) / n' < Real.sqrt 2 := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0:ℝ) ≤ (m : ℝ) := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hm : (m : ℝ) < Real.sqrt 2 * n := by rw [div_lt_iff₀ hn0] at h; linarith
  have hsq : (m : ℝ) ^ 2 < 2 * (n : ℝ) ^ 2 := by nlinarith
  have hden : (0:ℝ) < 2 * (m : ℝ) + 3 * n := by linarith
  refine ⟨3 * m + 4 * n, 2 * m + 3 * n, by omega, ?_, ?_⟩
  · push_cast
    rw [div_lt_div_iff₀ hn0 hden]
    nlinarith
  · push_cast
    rw [div_lt_iff₀ hden]
    nlinarith

/-! ## Problem 17: primes -/

/-- Part (a): every natural number `> 1` is a product of primes. -/
theorem problem17_a {n : ℕ} (hn : 2 ≤ n) :
    ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n :=
  ⟨n.primeFactorsList, fun p hp => Nat.prime_of_mem_primeFactorsList hp,
    Nat.prod_primeFactorsList (by omega)⟩

/-- Part (b): `√n` is irrational unless `n` is a perfect square. -/
theorem problem17_b {n : ℕ} (h : ¬ ∃ m : ℕ, n = m ^ 2) : Irrational (Real.sqrt n) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  exact h ⟨r, by rw [hr]; ring⟩

/-- Part (c): the `k`-th root of `n` is irrational unless `n` is a `k`-th power. -/
theorem problem17_c {n k : ℕ} (hk : 0 < k) (h : ¬ ∃ m : ℕ, n = m ^ k) :
    Irrational ((n : ℝ) ^ ((1 : ℝ) / k)) := by
  refine irrational_nrt_of_notint_nrt k n ?_ ?_ hk
  · rw [← Real.rpow_natCast ((n : ℝ) ^ ((1:ℝ)/k)) k, ← Real.rpow_mul (by positivity),
      one_div, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), Real.rpow_one]
    norm_cast
  · rintro ⟨m, hm⟩
    have hnn : (0:ℝ) ≤ (n : ℝ) ^ ((1:ℝ)/k) := Real.rpow_nonneg (by positivity) _
    have hm0 : (0:ℤ) ≤ m := by exact_mod_cast hm ▸ hnn
    refine h ⟨m.toNat, ?_⟩
    have hk' : ((n : ℝ) ^ ((1:ℝ)/k)) ^ (k : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1:ℝ)/k)) k, ← Real.rpow_mul (by positivity),
        one_div, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), Real.rpow_one]
    rw [hm] at hk'
    have hcast : ((m.toNat : ℕ) : ℝ) = ((m : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    rw [← hcast] at hk'
    exact_mod_cast hk'.symm

/-- Part (d): **Euclid** — there are infinitely many primes. -/
theorem problem17_d (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := Nat.exists_infinite_primes n

/-! ## Problem 18 -/

/-- Part (a): the **rational root theorem** for monic integer polynomials — a
rational root is an integer.  (Problem 17(b) is the case `Xⁿ - n`.) -/
theorem problem18_a {f : Polynomial ℤ} (hf : f.Monic) {x : ℚ} (hx : Polynomial.aeval x f = 0) :
    ∃ m : ℤ, x = (m : ℚ) := by
  have hint : IsIntegral ℤ x := ⟨f, hf, hx⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨y, by rw [← hy]; simp⟩

/-- Part (b): `√6 - √2 - √3` is irrational.

If it equalled a rational `r`, then squaring `√6 = r + √2 + √3` and using
`2√6 = 2r + 2√2 + 2√3` again gives `1 - r² - 2r = 2(r+1)(√2+√3)`, making
`√2 + √3` rational unless `r = -1`; and `r = -1` is excluded because the number
is strictly greater than `-1`. -/
theorem problem18_b : Irrational (Real.sqrt 6 - Real.sqrt 2 - Real.sqrt 3) := by
  set s := Real.sqrt 2 with hs_def
  set t := Real.sqrt 3 with ht_def
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have h6 : Real.sqrt 6 = s * t := by
    rw [hs_def, ht_def, ← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h6]
  have hst : 0 < s * t := mul_pos hs0 ht0
  have e1 : (s * t + 1) ^ 2 = 7 + 2 * (s * t) := by linear_combination (t ^ 2) * hs + 2 * ht
  have e2 : (s + t) ^ 2 = 5 + 2 * (s * t) := by linear_combination hs + ht
  -- the number is `> -1`
  have hgt : -1 < s * t - s - t := by nlinarith [hst, e1, e2, hs0, ht0]
  rintro ⟨r, hr⟩
  -- `r = -1` is impossible
  have hrne : (r : ℝ) + 1 ≠ 0 := by rw [hr]; intro hc; linarith
  have hr1 : r + 1 ≠ 0 := by
    intro hc
    exact hrne (by exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hc)
  -- squaring `√6 = r + √2 + √3` gives `1 - r² - 2r = 2(r+1)(√2+√3)`
  have hsum : (1 - (r : ℝ) ^ 2 - 2 * r) = 2 * ((r : ℝ) + 1) * (s + t) := by
    have hst_eq : s * t = (r : ℝ) + s + t := by linarith [hr]
    have hsq : (s * t) ^ 2 = ((r : ℝ) + s + t) ^ 2 := by rw [hst_eq]
    have h6' : (s * t) ^ 2 = 6 := by linear_combination (t ^ 2) * hs + 2 * ht
    rw [h6'] at hsq
    have hexp : ((r : ℝ) + s + t) ^ 2
        = (r : ℝ) ^ 2 + 2 + 3 + 2 * r * s + 2 * r * t + 2 * (s * t) := by
      linear_combination hs + ht
    rw [hexp, hst_eq] at hsq
    linarith [hsq]
  -- hence `√2 + √3` would be rational
  exact problem14_b ⟨(1 - r ^ 2 - 2 * r) / (2 * (r + 1)), by
    have h2r : (2 : ℝ) * ((r : ℝ) + 1) ≠ 0 := by
      intro hc; exact hrne (by linarith)
    push_cast
    rw [div_eq_iff h2r]
    linarith [hsum]⟩

/-! ## Problem 21: the Schwarz inequality for `n` terms -/

theorem problem21 {n : ℕ} (x y : Fin n → ℝ) :
    ∑ i, x i * y i ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  rcases le_or_gt (∑ i, x i * y i) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · rw [show ∑ i, x i * y i = Real.sqrt ((∑ i, x i * y i) ^ 2) by rw [Real.sqrt_sq h.le]]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)

/-! ## Problem 22: the arithmetic–geometric mean inequality -/

theorem problem22 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∏ i, a i) ^ ((1 : ℝ) / n) ≤ (∑ i, a i) / n := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hw : ∑ _i : Fin n, (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1:ℝ)/n) a
    (fun i _ => by positivity) hw (fun i _ => ha i)
  calc (∏ i, a i) ^ ((1:ℝ)/n) = ∏ i, a i ^ ((1:ℝ)/n) := by
        rw [← Real.finsetProd_rpow _ _ (fun i _ => ha i)]
    _ ≤ ∑ i, (1/(n:ℝ)) * a i := h
    _ = (∑ i, a i) / n := by rw [← Finset.mul_sum]; ring

/-! ## Problem 23: the recursive definition of `aⁿ` -/

theorem problem23_add {M : Type*} [Monoid M] (a : M) (n m : ℕ) : a ^ (n + m) = a ^ n * a ^ m :=
  pow_add a n m

theorem problem23_mul {M : Type*} [Monoid M] (a : M) (n m : ℕ) : (a ^ n) ^ m = a ^ (n * m) :=
  (pow_mul a n m).symm

/-! ## Problem 24: multiplication defined recursively from addition -/

/-- Spivak's recursive multiplication: `1 · b = b` and `(a+1) · b = a · b + b`.
On `ℕ` this is `Nat.mul`, and the three laws asked for hold. -/
theorem problem24_rec (a b : ℕ) : (a + 1) * b = a * b + b := by ring

theorem problem24_distrib (a b c : ℕ) : a * (b + c) = a * b + a * c := Nat.mul_add a b c
theorem problem24_one (a : ℕ) : a * 1 = a := Nat.mul_one a
theorem problem24_comm (a b : ℕ) : a * b = b * a := Nat.mul_comm a b

/-! ## Problem 25: inductive sets -/

/-- A set of reals is **inductive** if it contains `1` and is closed under `+1`. -/
def Inductive (A : Set ℝ) : Prop := (1 : ℝ) ∈ A ∧ ∀ k ∈ A, k + 1 ∈ A

theorem problem25_a_i : Inductive Set.univ := ⟨trivial, fun _ _ => trivial⟩

theorem problem25_a_ii : Inductive {x : ℝ | 0 < x} :=
  ⟨by norm_num, fun k hk => by simp only [Set.mem_setOf_eq] at hk ⊢; linarith⟩

theorem problem25_a_iii : Inductive {x : ℝ | 0 < x ∧ x ≠ 1 / 2} := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk
  exact ⟨by linarith, by intro hc; linarith⟩

theorem problem25_a_iv : ¬ Inductive {x : ℝ | 0 < x ∧ x ≠ 5} := by
  rintro ⟨-, hstep⟩
  have h4 : (4:ℝ) ∈ {x : ℝ | 0 < x ∧ x ≠ 5} := ⟨by norm_num, by norm_num⟩
  exact (hstep 4 h4).2 (by norm_num)

theorem problem25_a_v {A B : Set ℝ} (hA : Inductive A) (hB : Inductive B) :
    Inductive (A ∩ B) :=
  ⟨⟨hA.1, hB.1⟩, fun k hk => ⟨hA.2 k hk.1, hB.2 k hk.2⟩⟩

/-- A real number is a **natural number** if it lies in every inductive set. -/
def IsNat' (x : ℝ) : Prop := ∀ A : Set ℝ, Inductive A → x ∈ A

theorem problem25_b_i : IsNat' 1 := fun _ hA => hA.1

theorem problem25_b_ii {k : ℝ} (hk : IsNat' k) : IsNat' (k + 1) :=
  fun A hA => hA.2 k (hk A hA)

/-! ## Problem 26: the Towers of Hanoi

`h n` is the number of moves Spivak's recursive strategy uses for `n` rings:
move the top `n-1` to the spare spindle, move the largest, move the `n-1` back.
The content of the problem is the closed form `h n = 2ⁿ - 1`. -/

def hanoi : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * hanoi n + 1

theorem problem26 (n : ℕ) : hanoi n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hanoi, ih, pow_succ]
    omega

/-- The recursion is also a lower bound for any strategy that must move the
largest ring: before it can move, all `n-1` smaller rings sit on one spindle,
and afterwards they must all be moved again. -/
theorem problem26_lower (n : ℕ) : 2 * hanoi n + 1 = hanoi (n + 1) := rfl


end Chapter02
end Spivak
