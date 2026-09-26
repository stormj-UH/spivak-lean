/-
# Spivak, *Calculus*, Chapter 22 (Infinite Sequences): Problems 1–15

Statements use Spivak's notions from `Chapter22`: `SeqLim a l` (`lim aₙ = l`), `Converges`,
`SeqLimInf` (`aₙ → ∞`), `IsCauchy`, subsequences as `a ∘ φ` with `φ` strictly increasing.
Sequences are functions `ℕ → ℝ`; Spivak's `a₁, a₂, …` are usually indexed from `0` here, which
does not affect any limit (e.g. `1/n` at `n = 0` is `0`).  Mathlib's limit calculus is used in
proofs through `Chapter23.seqLim_iff_tendsto`.  Roots `ⁿ√x` are `x ^ (1/n)` (`Real.rpow`).

* Problem 1: ten limits (`problem1_i` … `problem1_x`).
* Problem 2: seven limits (`problem2_i` … `problem2_vii`).
* Problem 3: integer sequences, subsequences of `1, -1, 1, …`, of `1, 2, 1, 2, 3, …`, and of
  `1/2, 1/3, 2/3, 1/4, …` (`problem3_a` … `problem3_d`, built on the enumeration `triDec`).
* Problem 4: subsequences and Cauchy sequences.
* Problem 5: `√2, √(2√2), …` → 2.  Problem 6: the arithmetic–geometric mean.
* Problem 7: the continued fraction of `√2` and of `√(a² + b)`.
* Problem 8: `lim lim (cos n!πx)^{2k}` is the Dirichlet function.
* Problem 9: Riemann sums in disguise.  Problem 10: elementary proofs of `aⁿ → ∞`, `ⁿ√a → 1`, …
* Problem 11: convergent sequences are bounded.  Problem 12: Euler's constant.
* Problem 13: `f(1) + ⋯ + f(n-1) < ∫₁ⁿ f < f(2) + ⋯ + f(n)` and `ⁿ√(n!)/n → 1/e`
  (with Spivak's Darboux integral `Chapter13.integral`).
* Problem 14: Newton's method (monotone convergence, the quadratic error estimate).
* Problem 15: the four zeros located by Newton's method.

Problems 16–33 are in `Chapter22ProblemsB`.
-/
import SpivakCalculus.Chapter23ProblemsB
import SpivakCalculus.Chapter08ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter22

open Set Filter Topology Chapter05 Chapter06
open Chapter23 (seqLim_iff_tendsto approachesAtTop_iff_tendsto seqLimInf_iff_tendsto converges_iff
  seqLim_sub seqLim_const_mul seqLim_neg seqLim_shift seqLim_le_of_le seqLim_ge_of_ge seqLim_of_even_odd)

/-! ## Tools -/

/-- The squeeze principle for sequences. -/
theorem seqLim_squeeze {a b c : ℕ → ℝ} {l : ℝ} (N : ℕ) (h : ∀ n, N < n → b n ≤ a n ∧ a n ≤ c n)
    (hb : SeqLim b l) (hc : SeqLim c l) : SeqLim a l := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hb ε hε
  obtain ⟨N₂, h₂⟩ := hc ε hε
  refine ⟨max N (max N₁ N₂), fun n hn => ?_⟩
  have e1 := h₁ n (by omega)
  have e2 := h₂ n (by omega)
  have e3 := h n (by omega)
  rw [abs_lt] at *
  constructor <;> linarith [e1.1, e2.2, e3.1, e3.2]

/-- `y^m - x^m` lies between `m x^{m-1} (y - x)` and `m y^{m-1} (y - x)` for `0 ≤ x ≤ y`. -/
theorem pow_sub_pow_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    (y - x) * (m * x ^ (m - 1)) ≤ y ^ m - x ^ m ∧ y ^ m - x ^ m ≤ (y - x) * (m * y ^ (m - 1)) := by
  have hy : 0 ≤ y := hx.trans hxy
  rw [← geom_sum₂_mul, mul_comm _ (y - x)]
  have hd : 0 ≤ y - x := by linarith
  have hlo : ∀ i ∈ Finset.range m, x ^ (m - 1) ≤ y ^ i * x ^ (m - 1 - i) := fun i hi => by
    have hi' := Finset.mem_range.mp hi
    calc x ^ (m - 1) = x ^ i * x ^ (m - 1 - i) := by rw [← pow_add]; congr 1; omega
      _ ≤ y ^ i * x ^ (m - 1 - i) := by gcongr
  have hhi : ∀ i ∈ Finset.range m, y ^ i * x ^ (m - 1 - i) ≤ y ^ (m - 1) := fun i hi => by
    have hi' := Finset.mem_range.mp hi
    calc y ^ i * x ^ (m - 1 - i) ≤ y ^ i * y ^ (m - 1 - i) := by gcongr
      _ = y ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  constructor
  · apply mul_le_mul_of_nonneg_left _ hd
    have := Finset.sum_le_sum hlo
    simpa using this
  · apply mul_le_mul_of_nonneg_left _ hd
    have := Finset.sum_le_sum hhi
    simpa using this

/-- `x ^ (1/k)` raised to the `k`-th power. -/
theorem rpow_one_div_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≠ 0) :
    (x ^ (1 / (k : ℝ))) ^ k = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx hk

theorem lim_one_div_nat : SeqLim (fun n => 1 / (n : ℝ)) 0 := lim_inv_nat

/-! ## Problem 1 -/

/-- **Problem 1(i).** `n/(n+1) → 1`. -/
theorem problem1_i : SeqLim (fun n => (n : ℝ) / (n + 1)) 1 :=
  seqLim_iff_tendsto.mpr (tendsto_natCast_div_add_atTop (1 : ℝ))

/-- **Problem 1(ii).** `(n+3)/(n³+4) → 0`. -/
theorem problem1_ii : SeqLim (fun n => ((n : ℝ) + 3) / ((n : ℝ) ^ 3 + 4)) 0 := by
  have h4 : SeqLim (fun n => 4 * (1 / (n : ℝ))) 0 := by
    simpa using seqLim_const_mul 4 lim_inv_nat
  refine seqLim_squeeze 0 (fun n hn => ⟨?_, ?_⟩) (seqLim_const 0) h4
  · positivity
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [pow_pos (show (0:ℝ) < n by linarith) 3, sq_nonneg ((n:ℝ) - 1)]

/-- `(x^{1/8})^8 = x`, `(x^{1/4})^4 = x` in the form used below. -/
theorem rpow_eighth_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 8 : ℝ)) ^ 8 = x := by
  have := rpow_one_div_pow hx (k := 8) (by norm_num); simpa using this

theorem rpow_fourth_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  have := rpow_one_div_pow hx (k := 4) (by norm_num); simpa using this

/-- If `0 < b ≤ a` and `aᵏ - bᵏ ≤ 1` with `b ≥ 1`, `k ≥ 1`, then `a - b ≤ 1/b`. -/
theorem root_diff_le {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) {k : ℕ} (hk : 2 ≤ k)
    (h : a ^ k - b ^ k ≤ 1) : a - b ≤ 1 / b := by
  have h1 := (pow_sub_pow_bounds (by linarith) hba k).1
  have hbk : b ≤ b ^ (k - 1) * k := by
    have : b ≤ b ^ (k - 1) := le_self_pow₀ hb (by omega)
    have : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Problem 1(iii).** `⁸√(n²+1) - ⁴√(n+1) → 0` (and the hint, `⁸√(n²+1) - ⁸√(n²) → 0`). -/
theorem problem1_iii :
    SeqLim (fun n => ((n : ℝ) ^ 2 + 1) ^ (1 / 8 : ℝ) - ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) 0 ∧
      SeqLim (fun n => ((n : ℝ) ^ 2 + 1) ^ (1 / 8 : ℝ) - ((n : ℝ) ^ 2) ^ (1 / 8 : ℝ)) 0 := by
  -- `q = n^{1/4}`
  have hq : SeqLim (fun n => (n : ℝ) ^ (-(1 / 4 : ℝ))) 0 :=
    seqLim_iff_tendsto.mpr ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have key : ∀ n : ℕ, 1 ≤ n →
      0 ≤ ((n : ℝ) ^ 2 + 1) ^ (1 / 8 : ℝ) - (n : ℝ) ^ (1 / 4 : ℝ) ∧
      ((n : ℝ) ^ 2 + 1) ^ (1 / 8 : ℝ) - (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      0 ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) - (n : ℝ) ^ (1 / 4 : ℝ) ∧
      ((n : ℝ) + 1) ^ (1 / 4 : ℝ) - (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      ((n : ℝ) ^ 2) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    set q := (n : ℝ) ^ (1 / 4 : ℝ) with hqdef
    have hq1 : 1 ≤ q := Real.one_le_rpow hn1 (by norm_num)
    have hq4 : q ^ 4 = n := rpow_fourth_pow hn0
    have hinv : (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / q := by
      rw [Real.rpow_neg hn0]; exact (one_div _).symm
    have e8 : ((n : ℝ) ^ 2) ^ (1 / 8 : ℝ) = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, hqdef]; norm_num
    set r := ((n : ℝ) ^ 2 + 1) ^ (1 / 8 : ℝ)
    set s := ((n : ℝ) + 1) ^ (1 / 4 : ℝ)
    have hr8 : r ^ 8 = n ^ 2 + 1 := rpow_eighth_pow (by positivity)
    have hs4 : s ^ 4 = n + 1 := rpow_fourth_pow (by positivity)
    have hqr : q ≤ r := by
      rw [← e8]; exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hqs : q ≤ s := Real.rpow_le_rpow hn0 (by linarith) (by norm_num)
    refine ⟨by linarith, ?_, by linarith, ?_, e8⟩
    · rw [hinv]; apply root_diff_le hq1 hqr (k := 8) (by norm_num)
      rw [hr8, show q ^ 8 = (q ^ 4) ^ 2 by ring, hq4]; linarith
    · rw [hinv]; apply root_diff_le hq1 hqs (k := 4) (by norm_num)
      rw [hs4, hq4]; linarith
  have h2 : SeqLim (fun n => 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) 0 := by
    simpa using seqLim_const_mul 2 hq
  constructor
  · have hneg : SeqLim (fun n => -(2 * (n : ℝ) ^ (-(1 / 4 : ℝ)))) 0 := by simpa using seqLim_neg h2
    refine seqLim_squeeze 0 (fun n hn => ?_) hneg h2
    obtain ⟨a1, a2, a3, a4, -⟩ := key n (by omega)
    have : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    constructor <;> linarith
  · refine seqLim_squeeze 0 (fun n hn => ?_) (seqLim_const 0) hq
    obtain ⟨a1, a2, a3, a4, a5⟩ := key n (by omega)
    rw [a5]; exact ⟨a1, a2⟩

/-- **Problem 1(iv).** `n!/nⁿ → 0`. -/
theorem problem1_iv : SeqLim (fun n => (n.factorial : ℝ) / (n : ℝ) ^ n) 0 :=
  seqLim_iff_tendsto.mpr tendsto_factorial_div_pow_self_atTop

/-- **Problem 1(v).** `ⁿ√a → 1` for `a > 0`. -/
theorem problem1_v {a : ℝ} (ha : 0 < a) : SeqLim (fun n => a ^ (1 / (n : ℝ))) 1 := by
  rw [seqLim_iff_tendsto]
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).rpow h (Or.inl ha.ne')
  simpa using this

/-- **Problem 1(vi).** `ⁿ√n → 1`. -/
theorem problem1_vi : SeqLim (fun n => (n : ℝ) ^ (1 / (n : ℝ))) 1 :=
  seqLim_iff_tendsto.mpr (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop)

/-- **Problem 1(vii).** `ⁿ√(n² + n) → 1`. -/
theorem problem1_vii : SeqLim (fun n => ((n : ℝ) ^ 2 + n) ^ (1 / (n : ℝ))) 1 := by
  have h6 := problem1_vi
  have h2 := problem1_v (a := 2) (by norm_num)
  have hup : SeqLim (fun n => (2 : ℝ) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ)) * (n : ℝ) ^ (1 / (n : ℝ)))) 1 := by
    simpa using seqLim_mul h2 (seqLim_mul h6 h6)
  refine seqLim_squeeze 0 (fun n hn => ⟨?_, ?_⟩) (seqLim_const 1) hup
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.one_le_rpow (by nlinarith) (by positivity)
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    rw [← Real.mul_rpow hn0 hn0, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)

/-- **Problem 1(viii).** `ⁿ√(aⁿ + bⁿ) → max(a, b)` for `a, b ≥ 0`. -/
theorem problem1_viii {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SeqLim (fun n => (a ^ n + b ^ n) ^ (1 / (n : ℝ))) (max a b) := by
  set M := max a b
  have hM : 0 ≤ M := le_max_of_le_left ha
  have h2 := problem1_v (a := 2) (by norm_num)
  have hup : SeqLim (fun n => (2 : ℝ) ^ (1 / (n : ℝ)) * M) M := by
    simpa using seqLim_mul h2 (seqLim_const M)
  refine seqLim_squeeze 0 (fun n hn => ⟨?_, ?_⟩) (seqLim_const M) hup
  · have hMn : (M ^ n) ^ (1 / (n : ℝ)) = M := by
      rw [one_div]; exact Real.pow_rpow_inv_natCast hM (by omega)
    calc M = (M ^ n) ^ (1 / (n : ℝ)) := hMn.symm
      _ ≤ (a ^ n + b ^ n) ^ (1 / (n : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rcases le_total a b with h | h
        · rw [show M = b from max_eq_right h]; linarith [pow_nonneg ha n]
        · rw [show M = a from max_eq_left h]; linarith [pow_nonneg hb n]
  · have hMn : (M ^ n) ^ (1 / (n : ℝ)) = M := by
      rw [one_div]; exact Real.pow_rpow_inv_natCast hM (by omega)
    calc (a ^ n + b ^ n) ^ (1 / (n : ℝ)) ≤ (2 * M ^ n) ^ (1 / (n : ℝ)) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          have := pow_le_pow_left₀ ha (le_max_left a b) n
          have := pow_le_pow_left₀ hb (le_max_right a b) n
          linarith
      _ = (2 : ℝ) ^ (1 / (n : ℝ)) * M := by rw [Real.mul_rpow (by norm_num) (by positivity), hMn]

/-- `α(n)`, the number of primes dividing `n`. -/
def numPrimeDivisors (n : ℕ) : ℕ := n.primeFactors.card

/-- `2^{α(n)} ≤ n` for `n ≥ 1`: each prime factor is at least `2`. -/
theorem two_pow_numPrimeDivisors_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ numPrimeDivisors n ≤ n := by
  unfold numPrimeDivisors
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- **Problem 1(ix).** `α(n)/n → 0`, where `α(n)` is the number of primes dividing `n`. -/
theorem problem1_ix : SeqLim (fun n => (numPrimeDivisors n : ℝ) / n) 0 := by
  have hlog : SeqLim (fun n => Real.log n / n / Real.log 2) 0 := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have h := seqLim_iff_tendsto.mpr this
    have := seqLim_div h (seqLim_const (Real.log 2)) (Real.log_pos one_lt_two).ne'
    simpa using this
  refine seqLim_squeeze 0 (fun n hn => ⟨by positivity, ?_⟩) (seqLim_const 0) hlog
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ((2 : ℕ) : ℝ) ^ numPrimeDivisors n ≤ n := by
    exact_mod_cast two_pow_numPrimeDivisors_le (show 1 ≤ n by omega)
  have hl := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hl
  have hl2 := Real.log_pos one_lt_two
  push_cast at hl
  rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- `n^{p+1} ≤ (p+1)(1ᵖ + ⋯ + nᵖ) ≤ (n+1)^{p+1}`. -/
theorem sum_pow_bounds (p n : ℕ) :
    (n : ℝ) ^ (p + 1) ≤ (p + 1) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p ∧
      (p + 1) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ (p + 1) := by
  constructor
  · have := Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (p + 1)) n
    simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (pow_sub_pow_bounds (x := (k : ℝ)) (y := (k : ℝ) + 1) (by positivity) (by linarith) (p + 1)).2
    push_cast at this ⊢
    simpa [mul_comm] using this
  · have := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ) + 1) ^ (p + 1)) n
    simp only [Nat.cast_zero, zero_add, one_pow] at this
    have hle : (p + 1) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p ≤
        ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) - ((k : ℝ) + 1) ^ (p + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have := (pow_sub_pow_bounds (x := (k : ℝ) + 1) (y := (k : ℝ) + 1 + 1) (by positivity) (by linarith) (p + 1)).1
      push_cast at this ⊢
      simpa [mul_comm] using this
    rw [this] at hle
    linarith

/-- **Problem 1(x).** `(1ᵖ + 2ᵖ + ⋯ + nᵖ)/n^{p+1} → 1/(p+1)`. -/
theorem problem1_x (p : ℕ) :
    SeqLim (fun n => (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p) / (n : ℝ) ^ (p + 1)) (1 / (p + 1)) := by
  have hup : SeqLim (fun n => (1 + 1 / (n : ℝ)) ^ (p + 1) / (p + 1)) (1 / (p + 1)) := by
    have h1 : SeqLim (fun n => 1 + 1 / (n : ℝ)) 1 := by simpa using seqLim_add (seqLim_const 1) lim_inv_nat
    rw [seqLim_iff_tendsto] at h1 ⊢
    have := (h1.pow (p + 1)).div_const ((p : ℝ) + 1)
    simpa using this
  refine seqLim_squeeze 0 (fun n hn => ?_) (seqLim_const _) hup
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h1, h2⟩ := sum_pow_bounds p n
  have hp : (0 : ℝ) < p + 1 := by positivity
  have hnp : (0 : ℝ) < (n : ℝ) ^ (p + 1) := by positivity
  constructor
  · rw [div_le_div_iff₀ hp hnp]; linarith
  · rw [div_le_div_iff₀ hnp hp]
    have : (1 + 1 / (n : ℝ)) ^ (p + 1) * (n : ℝ) ^ (p + 1) = ((n : ℝ) + 1) ^ (p + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    nlinarith

/-- If `|aₙ| ≤ cₙ` eventually and `cₙ → 0`, then `aₙ → 0`. -/
theorem seqLim_zero_of_abs_le {a c : ℕ → ℝ} (N : ℕ) (h : ∀ n, N < n → |a n| ≤ c n)
    (hc : SeqLim c 0) : SeqLim a 0 := by
  have hc' : SeqLim (fun n => -c n) 0 := by simpa using seqLim_neg hc
  exact seqLim_squeeze N (fun n hn => by have := abs_le.mp ((le_refl _).trans (h n hn)); exact ⟨this.1, this.2⟩) hc' hc

/-- `1/√n → 0`, written `n^{-1/2}`. -/
theorem lim_rpow_neg_half : SeqLim (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) 0 :=
  seqLim_iff_tendsto.mpr ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

/-! ## Problem 2 -/

/-- **Problem 2(i).** `n/(n+1) - (n+1)/n → 0`. -/
theorem problem2_i : SeqLim (fun n => (n : ℝ) / (n + 1) - ((n : ℝ) + 1) / n) 0 := by
  have h : SeqLim (fun n => 1 + 1 / (n : ℝ)) 1 := by simpa using seqLim_add (seqLim_const 1) lim_inv_nat
  have := seqLim_sub problem1_i h
  rw [sub_self] at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  show (n : ℝ) / (n + 1) - (1 + 1 / (n : ℝ)) = (n : ℝ) / (n + 1) - ((n : ℝ) + 1) / n
  field_simp

/-- **Problem 2(ii).** `n - √(n+a) √(n+b) → -(a+b)/2`. -/
theorem problem2_ii (a b : ℝ) :
    SeqLim (fun n => (n : ℝ) - Real.sqrt (n + a) * Real.sqrt (n + b)) (-(a + b) / 2) := by
  set u : ℕ → ℝ := fun n => (-(a + b) - a * b * (1 / (n : ℝ))) /
    (1 + Real.sqrt ((1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ)))))
  have hu : SeqLim u (-(a + b) / 2) := by
    have h0 := seqLim_iff_tendsto.mp lim_inv_nat
    rw [seqLim_iff_tendsto]
    have hnum : Tendsto (fun n : ℕ => -(a + b) - a * b * (1 / (n : ℝ))) atTop (𝓝 (-(a + b) - a * b * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
    have hin : Tendsto (fun n : ℕ => (1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ)))) atTop
        (𝓝 ((1 + a * 0) * (1 + b * 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h0)).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul h0))
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).add (Real.continuous_sqrt.tendsto _ |>.comp hin)
    have := hnum.div hden (by norm_num)
    have e : (-(a + b) - a * b * 0) / (1 + Real.sqrt ((1 + a * 0) * (1 + b * 0))) = -(a + b) / 2 := by
      norm_num
    rw [e] at this; exact this
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |b| + 1)
  refine seqLim_congr N (fun n hn => ?_) hu
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith [abs_nonneg a, abs_nonneg b]
  have ha : 0 ≤ (n : ℝ) + a := by linarith [neg_abs_le a, abs_nonneg b]
  have hb : 0 ≤ (n : ℝ) + b := by linarith [neg_abs_le b, abs_nonneg a]
  set t := Real.sqrt ((1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ))))
  have hX : 0 ≤ (1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ))) := by
    have e : (1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ))) = ((n + a) * (n + b)) / n ^ 2 := by
      field_simp
    rw [e]; positivity
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = (1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ))) := Real.sq_sqrt hX
  have hs : Real.sqrt (n + a) * Real.sqrt (n + b) = n * t := by
    rw [← Real.sqrt_mul ha]
    rw [show ((n : ℝ) + a) * (n + b) = (n : ℝ) ^ 2 * ((1 + a * (1 / (n : ℝ))) * (1 + b * (1 / (n : ℝ)))) by
      field_simp]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
  show (-(a + b) - a * b * (1 / (n : ℝ))) / (1 + t) = (n : ℝ) - Real.sqrt (n + a) * Real.sqrt (n + b)
  rw [hs, div_eq_iff (by positivity)]
  have : (n : ℝ) * t ^ 2 = n + (a + b) + a * b * (1 / n) := by rw [ht2]; field_simp; ring
  linear_combination this

/-- **Problem 2(iii).** `(2ⁿ + (-1)ⁿ)/(2ⁿ⁺¹ + (-1)ⁿ⁺¹) → 1/2`. -/
theorem problem2_iii :
    SeqLim (fun n => ((2 : ℝ) ^ n + (-1) ^ n) / (2 ^ (n + 1) + (-1) ^ (n + 1))) (1 / 2) := by
  have hr : SeqLim (fun n => (-1 / 2 : ℝ) ^ n) 0 := lim_pow_small (by norm_num [abs_div])
  have h := seqLim_div (seqLim_add (seqLim_const 1) hr) (seqLim_sub (seqLim_const 2) hr) (by norm_num)
  simp only [add_zero, sub_zero] at h
  refine seqLim_congr 0 (fun n _ => ?_) h
  show (1 + (-1 / 2 : ℝ) ^ n) / (2 - (-1 / 2) ^ n) = ((2 : ℝ) ^ n + (-1) ^ n) / (2 ^ (n + 1) + (-1) ^ (n + 1))
  have e : ((-1 : ℝ)) ^ n = (-1 / 2) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hb : |(-1 / 2 : ℝ) ^ n| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by norm_num [abs_div])
  have hd : (2 : ℝ) - (-1 / 2) ^ n ≠ 0 := by
    have := (abs_le.mp hb).2; intro h; linarith
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [pow_succ, pow_succ, e]
  rw [show (2 : ℝ) ^ n + (-1 / 2) ^ n * 2 ^ n = 2 ^ n * (1 + (-1 / 2) ^ n) by ring,
    show (2 : ℝ) ^ n * 2 + (-1 / 2) ^ n * 2 ^ n * (-1) = 2 ^ n * (2 - (-1 / 2) ^ n) by ring,
    mul_div_mul_left _ _ h2.ne']

/-- **Problem 2(iv).** `(-1)ⁿ √n sin(nⁿ)/(n+1) → 0`. -/
theorem problem2_iv :
    SeqLim (fun n => (-1 : ℝ) ^ n * Real.sqrt n * Real.sin ((n : ℝ) ^ n) / (n + 1)) 0 := by
  refine seqLim_zero_of_abs_le 0 (fun n hn => ?_) lim_rpow_neg_half
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have e : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]; exact (one_div _).symm
  rw [e, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hs, abs_of_pos (show (0 : ℝ) < n + 1 by linarith), div_le_div_iff₀ (by linarith) hs]
  have := Real.abs_sin_le_one ((n : ℝ) ^ n)
  have hsq := Real.sq_sqrt hn0.le
  nlinarith [mul_le_mul_of_nonneg_left this hs.le]

/-- `(1 - rⁿ)/(1 + rⁿ) → 1` for `0 ≤ r < 1`. -/
theorem lim_one_sub_div_one_add {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    SeqLim (fun n => (1 - r ^ n) / (1 + r ^ n)) 1 := by
  have hr := lim_pow_small (show |r| < 1 by rwa [abs_of_nonneg h0])
  have := seqLim_div (seqLim_sub (seqLim_const 1) hr) (seqLim_add (seqLim_const 1) hr) (by norm_num)
  simpa using this

/-- **Problem 2(v).** For `a, b > 0`: `(aⁿ - bⁿ)/(aⁿ + bⁿ)` tends to `1` if `a > b`, to `-1` if
`a < b`, and to `0` if `a = b`. -/
theorem problem2_v {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b < a → SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) 1) ∧
    (a < b → SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) (-1)) ∧
    (a = b → SeqLim (fun n => (a ^ n - b ^ n) / (a ^ n + b ^ n)) 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := lim_one_sub_div_one_add (r := b / a) (by positivity) (by rwa [div_lt_one ha])
    refine seqLim_congr 0 (fun n _ => ?_) this
    show (1 - (b / a) ^ n) / (1 + (b / a) ^ n) = (a ^ n - b ^ n) / (a ^ n + b ^ n)
    have : (0 : ℝ) < a ^ n := by positivity
    rw [div_pow]; field_simp
  · have := seqLim_neg (lim_one_sub_div_one_add (r := a / b) (by positivity) (by rwa [div_lt_one hb]))
    refine seqLim_congr 0 (fun n _ => ?_) this
    show -((1 - (a / b) ^ n) / (1 + (a / b) ^ n)) = (a ^ n - b ^ n) / (a ^ n + b ^ n)
    have : (0 : ℝ) < b ^ n := by positivity
    rw [div_pow]; field_simp; ring
  · subst h; simpa using seqLim_const (0 : ℝ)

/-- **Problem 2(vi).** `n cⁿ → 0` for `|c| < 1`. -/
theorem problem2_vi {c : ℝ} (hc : |c| < 1) : SeqLim (fun n => (n : ℝ) * c ^ n) 0 :=
  seqLim_iff_tendsto.mpr (tendsto_self_mul_const_pow_of_abs_lt_one hc)

theorem factorial_mul_two_pow_le (n : ℕ) : n.factorial * 2 ^ n ≤ 2 ^ (n ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : n + 1 ≤ 2 ^ (2 * n) := by
      have := Nat.lt_two_pow_self (n := n)
      have : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc (n + 1).factorial * 2 ^ (n + 1) = (n + 1) * 2 * (n.factorial * 2 ^ n) := by
          rw [Nat.factorial_succ, pow_succ]; ring
      _ ≤ 2 ^ (2 * n) * 2 * 2 ^ (n ^ 2) := by gcongr
      _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_succ, ← pow_add]; congr 1; ring

/-- **Problem 2(vii).** `2^{n²}/n! → ∞`. -/
theorem problem2_vii : SeqLimInf (fun n => (2 : ℝ) ^ (n ^ 2) / n.factorial) := by
  intro M
  obtain ⟨N, hN⟩ := lim_pow_big (a := 2) (by norm_num) M
  refine ⟨N, fun n hn => lt_of_lt_of_le (hN n hn) ?_⟩
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [le_div_iff₀ hf]
  have := factorial_mul_two_pow_le n
  have : ((n.factorial * 2 ^ n : ℕ) : ℝ) ≤ ((2 ^ (n ^ 2) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  linarith

/-! ## Problem 3 -/

/-- **Problem 3(a).** A sequence of integers converges iff it is eventually constant. -/
theorem problem3_a {a : ℕ → ℝ} (hint : ∀ n, ∃ k : ℤ, a n = k) :
    Converges a ↔ ∃ N : ℕ, ∃ c : ℝ, ∀ n, N < n → a n = c := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := hl (1 / 2) (by norm_num)
    refine ⟨N, a (N + 1), fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN (N + 1) (by omega)
    obtain ⟨k, hk⟩ := hint n
    obtain ⟨j, hj⟩ := hint (N + 1)
    have : |((k - j : ℤ) : ℝ)| < 1 := by
      push_cast; rw [← hk, ← hj]
      calc |a n - a (N + 1)| = |(a n - l) - (a (N + 1) - l)| := by ring_nf
        _ ≤ |a n - l| + |a (N + 1) - l| := abs_sub _ _
        _ < 1 := by linarith
    have : |k - j| < 1 := by exact_mod_cast this
    have : k - j = 0 := Int.abs_lt_one_iff.mp this
    rw [hk, hj]; exact_mod_cast (show k = j by omega)
  · rintro ⟨N, c, h⟩
    exact ⟨c, seqLim_congr N (fun n hn => (h n hn).symm) (seqLim_const c)⟩

/-- **Problem 3(b).** A subsequence `(-1)^{φ(n)}` of `1, -1, 1, -1, …` converges iff its
indices are eventually all even or eventually all odd; the only possible limits are `1` and `-1`. -/
theorem problem3_b :
    (∀ φ : ℕ → ℕ, StrictMono φ → (Converges (fun n => (-1 : ℝ) ^ φ n) ↔
      ∃ N, (∀ n, N < n → Even (φ n)) ∨ (∀ n, N < n → Odd (φ n)))) ∧
    {l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (fun n => (-1 : ℝ) ^ φ n) l} = {1, -1} := by
  have hint : ∀ φ : ℕ → ℕ, ∀ n, ∃ k : ℤ, (-1 : ℝ) ^ φ n = k := fun φ n =>
    ⟨(-1) ^ φ n, by push_cast; rfl⟩
  have main : ∀ φ : ℕ → ℕ, (Converges (fun n => (-1 : ℝ) ^ φ n) ↔
      ∃ N, (∀ n, N < n → Even (φ n)) ∨ (∀ n, N < n → Odd (φ n))) := by
    intro φ
    rw [problem3_a (hint φ)]
    constructor
    · rintro ⟨N, c, h⟩
      refine ⟨N, ?_⟩
      rcases Nat.even_or_odd (φ (N + 1)) with he | ho
      · left; intro n hn
        have h1 := h n hn; have h2 := h (N + 1) (by omega)
        rw [he.neg_one_pow] at h2
        rcases Nat.even_or_odd (φ n) with he' | ho'
        · exact he'
        · rw [ho'.neg_one_pow] at h1; linarith
      · right; intro n hn
        have h1 := h n hn; have h2 := h (N + 1) (by omega)
        rw [ho.neg_one_pow] at h2
        rcases Nat.even_or_odd (φ n) with he' | ho'
        · rw [he'.neg_one_pow] at h1; linarith
        · exact ho'
    · rintro ⟨N, h | h⟩
      · exact ⟨N, 1, fun n hn => (h n hn).neg_one_pow⟩
      · exact ⟨N, -1, fun n hn => (h n hn).neg_one_pow⟩
  refine ⟨fun φ _ => main φ, ?_⟩
  ext l
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨φ, hφ, hl⟩
    obtain ⟨N, h | h⟩ := (main φ).mp ⟨l, hl⟩
    · left
      exact seqLim_unique hl (seqLim_congr N (fun n hn => ((h n hn).neg_one_pow).symm) (seqLim_const 1))
    · right
      exact seqLim_unique hl (seqLim_congr N (fun n hn => ((h n hn).neg_one_pow).symm) (seqLim_const (-1)))
  · rintro (rfl | rfl)
    · exact ⟨fun n => 2 * n, fun m n h => show 2 * m < 2 * n by omega,
        seqLim_congr 0 (fun n _ => by simp [pow_mul]) (seqLim_const 1)⟩
    · exact ⟨fun n => 2 * n + 1, fun m n h => show 2 * m + 1 < 2 * n + 1 by omega,
        seqLim_congr 0 (fun n _ => by simp [pow_succ, pow_mul]) (seqLim_const (-1))⟩

/-! ### The "triangular" enumeration used in Problems 3(c), 3(d) and 32 -/

/-- Triangular numbers `T(m) = 0 + 1 + ⋯ + m`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m + 1

/-- `triDec n = (m, i)` with `n = T(m) + i`, `i ≤ m`: the enumeration
`(0,0), (1,0), (1,1), (2,0), (2,1), (2,2), …`. -/
def triDec : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if (triDec n).2 < (triDec n).1 then ((triDec n).1, (triDec n).2 + 1)
      else ((triDec n).1 + 1, 0)

theorem triDec_tri : ∀ m i, i ≤ m → triDec (tri m + i) = (m, i) := by
  intro m
  induction m with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ m ih =>
    intro i hi
    induction i with
    | zero =>
      have h := ih m le_rfl
      show triDec (tri m + m + 1) = (m + 1, 0)
      rw [show tri m + m + 1 = (tri m + m) + 1 by ring]
      simp only [triDec, h]; simp
    | succ i ihi =>
      have h := ihi (by omega)
      rw [show tri (m + 1) + (i + 1) = (tri (m + 1) + i) + 1 by ring]
      simp only [triDec, h]
      rw [if_pos (by omega)]

theorem triDec_spec : ∀ n, (triDec n).2 ≤ (triDec n).1 ∧ n = tri (triDec n).1 + (triDec n).2 := by
  intro n
  induction n with
  | zero => simp [triDec, tri]
  | succ n ih =>
    simp only [triDec]
    split_ifs with h
    · simp only; omega
    · simp only [tri]; omega

theorem tri_mono {m m' : ℕ} (h : m ≤ m') : tri m ≤ tri m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [tri]; omega

theorem le_tri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => simp only [tri]; omega

/-- The sequence `1, 2, 1, 2, 3, 1, 2, 3, 4, 1, …` of Problem 3(c). -/
noncomputable def seqC (n : ℕ) : ℝ := (triDec (n + 1)).2 + 1

/-- The sequence `1/2, 1/3, 2/3, 1/4, 2/4, 3/4, 1/5, …` of Problems 3(d) and 32. -/
noncomputable def seqD (n : ℕ) : ℝ := ((triDec n).2 + 1) / ((triDec n).1 + 2)

theorem seqC_first : [seqC 0, seqC 1, seqC 2, seqC 3, seqC 4, seqC 5] = [1, 2, 1, 2, 3, 1] := by
  simp [seqC, triDec]; norm_num

theorem seqD_first : [seqD 0, seqD 1, seqD 2, seqD 3, seqD 4, seqD 5] = [1/2, 1/3, 2/3, 1/4, 2/4, 3/4] := by
  simp [seqD, triDec]; norm_num

/-- **Problem 3(c).** A subsequence of `1, 2, 1, 2, 3, 1, 2, 3, 4, …` converges iff it is
eventually constant, and the possible limits are exactly the natural numbers `m ≥ 1`. -/
theorem problem3_c :
    (∀ φ : ℕ → ℕ, StrictMono φ → (Converges (seqC ∘ φ) ↔ ∃ N : ℕ, ∃ c : ℝ, ∀ n, N < n → seqC (φ n) = c)) ∧
    {l : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (seqC ∘ φ) l} = {l : ℝ | ∃ m : ℕ, 1 ≤ m ∧ l = (m : ℝ)} := by
  have hint : ∀ φ : ℕ → ℕ, ∀ n, ∃ k : ℤ, (seqC ∘ φ) n = k := fun φ n =>
    ⟨(triDec (φ n + 1)).2 + 1, by simp [seqC]⟩
  refine ⟨fun φ _ => problem3_a (hint φ), ?_⟩
  ext l
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨φ, hφ, hl⟩
    obtain ⟨N, c, h⟩ := (problem3_a (hint φ)).mp ⟨l, hl⟩
    have hlc : l = c := seqLim_unique hl (seqLim_congr N (fun n hn => (h n hn).symm) (seqLim_const c))
    refine ⟨(triDec (φ (N + 1) + 1)).2 + 1, by omega, ?_⟩
    rw [hlc, ← h (N + 1) (by omega)]; simp [seqC]
  · rintro ⟨m, hm, rfl⟩
    have htri : ∀ k, 1 ≤ tri (m + k) := fun k => (show 1 ≤ m + k by omega).trans (le_tri _)
    refine ⟨fun k => tri (m + k) + (m - 1) - 1, strictMono_nat_of_lt_succ fun k => ?_, ?_⟩
    · have := htri k
      show tri (m + k) + (m - 1) - 1 < tri (m + (k + 1)) + (m - 1) - 1
      rw [show m + (k + 1) = (m + k) + 1 by ring]; simp only [tri]; omega
    · refine seqLim_congr 0 (fun k _ => ?_) (seqLim_const (m : ℝ))
      show (m : ℝ) = seqC (tri (m + k) + (m - 1) - 1)
      have := htri k
      unfold seqC
      rw [show tri (m + k) + (m - 1) - 1 + 1 = tri (m + k) + (m - 1) by omega,
        triDec_tri _ _ (by omega)]
      simp only
      rw [Nat.cast_sub hm]; ring

theorem seqD_pos (n : ℕ) : 0 < seqD n := by unfold seqD; positivity

theorem seqD_lt_one (n : ℕ) : seqD n < 1 := by
  unfold seqD
  have := (triDec_spec n).1
  rw [div_lt_one (by positivity)]
  have : ((triDec n).2 : ℝ) ≤ (triDec n).1 := by exact_mod_cast this
  linarith

/-- Choosing, in block `M`, the term `(i+1)/(M+2)` nearest to `α ∈ [0,1]`. -/
theorem block_approx {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (M : ℕ) :
    ∃ i ≤ M, |((i : ℝ) + 1) / (M + 2) - α| ≤ 1 / (M + 2) := by
  set f := ⌊α * (M + 2)⌋₊
  have hpos : (0 : ℝ) < M + 2 := by positivity
  have hx0 : 0 ≤ α * (M + 2) := by positivity
  have hf1 : (f : ℝ) ≤ α * (M + 2) := Nat.floor_le hx0
  have hf2 : α * (M + 2) < f + 1 := Nat.lt_floor_add_one _
  have hxM : α * (M + 2) ≤ M + 2 := by nlinarith
  have key : ∀ i : ℕ, |((i : ℝ) + 1) - α * (M + 2)| ≤ 1 → |((i : ℝ) + 1) / (M + 2) - α| ≤ 1 / (M + 2) := by
    intro i hi
    rw [show ((i : ℝ) + 1) / (M + 2) - α = (((i : ℝ) + 1) - α * (M + 2)) / (M + 2) by field_simp,
      abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hi hpos.le
  by_cases hf0 : f = 0
  · refine ⟨0, by omega, key 0 ?_⟩
    rw [hf0] at hf2; push_cast at hf2 ⊢
    rw [abs_le]; constructor <;> linarith
  · by_cases hfM : f ≤ M + 1
    · refine ⟨f - 1, by omega, key _ ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast
      rw [abs_le]; constructor <;> linarith
    · refine ⟨M, le_rfl, key _ ?_⟩
      have : (M : ℝ) + 2 ≤ f := by exact_mod_cast (show M + 2 ≤ f by omega)
      rw [abs_le]; constructor <;> linarith

/-- **Problem 3(d).** The numbers `α` for which some subsequence of
`1/2, 1/3, 2/3, 1/4, 2/4, 3/4, …` converges to `α` are exactly those in `[0, 1]`. -/
theorem problem3_d : {α : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ SeqLim (seqD ∘ φ) α} = Icc 0 1 := by
  ext α
  simp only [mem_setOf_eq, mem_Icc]
  constructor
  · rintro ⟨φ, hφ, hl⟩
    exact ⟨seqLim_ge_of_ge hl fun n => (seqD_pos _).le, seqLim_le_of_le hl fun n => (seqD_lt_one _).le⟩
  · rintro ⟨h0, h1⟩
    choose i hi happ using block_approx h0 h1
    refine ⟨fun M => tri M + i M, strictMono_nat_of_lt_succ fun M => ?_, ?_⟩
    · show tri M + i M < tri (M + 1) + i (M + 1)
      have := hi M; simp only [tri]; omega
    · have hc : SeqLim (fun M : ℕ => 1 / ((M : ℝ) + 2)) 0 := by
        have := (seqLim_shift 2).mpr lim_inv_nat
        refine seqLim_congr 0 (fun n _ => ?_) this
        show 1 / ((n + 2 : ℕ) : ℝ) = 1 / ((n : ℝ) + 2)
        push_cast; ring
      have : SeqLim (fun M => (seqD ∘ fun M => tri M + i M) M - α) 0 := by
        refine seqLim_zero_of_abs_le 0 (fun M _ => ?_) hc
        show |seqD (tri M + i M) - α| ≤ 1 / ((M : ℝ) + 2)
        unfold seqD; rw [triDec_tri _ _ (hi M)]; exact happ M
      have := seqLim_add this (seqLim_const α)
      rw [zero_add] at this
      exact seqLim_congr 0 (fun n _ => by simp) this

/-! ## Problem 4 -/

/-- **Problem 4(a).** If a subsequence of a Cauchy sequence converges, so does the sequence
(to the same limit). -/
theorem problem4_a {a : ℕ → ℝ} (hc : IsCauchy a) {φ : ℕ → ℕ} (hφ : StrictMono φ) {l : ℝ}
    (hl : SeqLim (a ∘ φ) l) : SeqLim a l := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hc (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hl (ε / 2) (by linarith)
  refine ⟨N₁, fun n hn => ?_⟩
  set k := max N₁ N₂ + 1
  have hk : N₁ < φ k := by have := hφ.id_le k; simp only [id] at this; omega
  have e1 := h₁ (φ k) n hk hn
  have e2 := h₂ k (by omega)
  simp only [Function.comp] at e2
  calc |a n - l| = |(a n - a (φ k)) + (a (φ k) - l)| := by congr 1; ring
    _ ≤ |a n - a (φ k)| + |a (φ k) - l| := abs_add_le _ _
    _ < ε := by linarith

/-- **Problem 4(b).** Every subsequence of a convergent sequence converges (to the same limit). -/
theorem problem4_b {a : ℕ → ℝ} {l : ℝ} (ha : SeqLim a l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    SeqLim (a ∘ φ) l := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun n hn => hN (φ n) (lt_of_lt_of_le hn (hφ.id_le n))⟩

/-! ## Problem 5: `√2, √(2√2), √(2√(2√2)), …` -/

/-- **Problem 5(a).** If `0 < a < 2` then `a < √(2a) < 2`. -/
theorem problem5_a {a : ℝ} (h0 : 0 < a) (h2 : a < 2) : a < Real.sqrt (2 * a) ∧ Real.sqrt (2 * a) < 2 := by
  constructor
  · rw [Real.lt_sqrt h0.le]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- The sequence `√2, √(2√2), √(2√(2√2)), …` (indexed from `0`). -/
noncomputable def sqrtSeq : ℕ → ℝ
  | 0 => Real.sqrt 2
  | n + 1 => Real.sqrt (2 * sqrtSeq n)

theorem sqrtSeq_bounds (n : ℕ) : 0 < sqrtSeq n ∧ sqrtSeq n < 2 ∧ sqrtSeq n < sqrtSeq (n + 1) := by
  induction n with
  | zero =>
    have h1 : 0 < Real.sqrt 2 := by positivity
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact ⟨h1, h2, (problem5_a h1 h2).1⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have := problem5_a h1 h2
    have h1' : 0 < sqrtSeq (n + 1) := by linarith
    have h2' : sqrtSeq (n + 1) < 2 := this.2
    exact ⟨h1', h2', (problem5_a h1' h2').1⟩

/-- **Problem 5(b).** The sequence converges. -/
theorem problem5_b : Converges sqrtSeq :=
  ⟨_, theorem2 (monotone_nat_of_le_succ fun n => (sqrtSeq_bounds n).2.2.le)
    ⟨2, fun n => (sqrtSeq_bounds n).2.1.le⟩⟩

/-- **Problem 5(c).** Its limit is `2`. -/
theorem problem5_c : SeqLim sqrtSeq 2 := by
  obtain ⟨l, hl⟩ := problem5_b
  have hpos : sqrtSeq 0 ≤ l := seqLim_ge_of_ge ((seqLim_shift 0).mpr hl) fun n =>
    (monotone_nat_of_le_succ fun n => (sqrtSeq_bounds n).2.2.le) (Nat.zero_le (n + 0))
  have h0 : 0 < l := lt_of_lt_of_le (sqrtSeq_bounds 0).1 hpos
  have h1 : SeqLim (fun n => sqrtSeq (n + 1)) l := (seqLim_shift 1).mpr hl
  have h2 : SeqLim (fun n => sqrtSeq (n + 1)) (Real.sqrt (2 * l)) := by
    rw [seqLim_iff_tendsto] at hl ⊢
    exact (Real.continuous_sqrt.tendsto _).comp (hl.const_mul 2)
  have e := seqLim_unique h1 h2
  have : l ^ 2 = 2 * l := by rw [e, Real.sq_sqrt (by linarith)]; rw [← e]
  have : l = 2 := by nlinarith
  rwa [this] at hl

/-! ## Problem 6: the arithmetic–geometric mean -/

/-- `(aₙ, bₙ)` with `aₙ₊₁ = √(aₙbₙ)`, `bₙ₊₁ = (aₙ + bₙ)/2`. -/
noncomputable def agm (a₁ b₁ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₁, b₁)
  | n + 1 => (Real.sqrt ((agm a₁ b₁ n).1 * (agm a₁ b₁ n).2), ((agm a₁ b₁ n).1 + (agm a₁ b₁ n).2) / 2)

theorem agm_props {a₁ b₁ : ℝ} (h0 : 0 < a₁) (h1 : a₁ < b₁) (n : ℕ) :
    0 < (agm a₁ b₁ n).1 ∧ (agm a₁ b₁ n).1 ≤ (agm a₁ b₁ n).2 ∧
      (agm a₁ b₁ n).1 ≤ (agm a₁ b₁ (n + 1)).1 ∧ (agm a₁ b₁ (n + 1)).2 ≤ (agm a₁ b₁ n).2 := by
  have step : ∀ x y : ℝ, 0 < x → x ≤ y →
      0 < Real.sqrt (x * y) ∧ Real.sqrt (x * y) ≤ (x + y) / 2 ∧ x ≤ Real.sqrt (x * y) ∧ (x + y) / 2 ≤ y := by
    intro x y hx hxy
    refine ⟨Real.sqrt_pos.mpr (by nlinarith), ?_, ?_, by linarith⟩
    · rw [Real.sqrt_le_left (by linarith)]
      all_goals nlinarith [sq_nonneg (x - y)]
    · rw [Real.le_sqrt hx.le]
      all_goals nlinarith
  induction n with
  | zero =>
    obtain ⟨s1, s2, s3, s4⟩ := step a₁ b₁ h0 h1.le
    exact ⟨h0, h1.le, s3, s4⟩
  | succ n ih =>
    obtain ⟨i1, i2, -, -⟩ := ih
    obtain ⟨s1, s2, -, -⟩ := step _ _ i1 i2
    obtain ⟨t1, t2, t3, t4⟩ := step _ _ s1 s2
    exact ⟨s1, s2, t3, t4⟩

/-- **Problem 6(a).** Both sequences converge. -/
theorem problem6_a {a₁ b₁ : ℝ} (h0 : 0 < a₁) (h1 : a₁ < b₁) :
    Converges (fun n => (agm a₁ b₁ n).1) ∧ Converges (fun n => (agm a₁ b₁ n).2) := by
  have hmono : Monotone (fun n => (agm a₁ b₁ n).1) :=
    monotone_nat_of_le_succ fun n => (agm_props h0 h1 n).2.2.1
  have hanti : Antitone (fun n => (agm a₁ b₁ n).2) :=
    antitone_nat_of_succ_le fun n => (agm_props h0 h1 n).2.2.2
  refine ⟨⟨_, theorem2 hmono ⟨b₁, fun n => ?_⟩⟩, theorem2' hanti ⟨a₁, fun n => ?_⟩⟩
  · exact (agm_props h0 h1 n).2.1.trans (hanti (Nat.zero_le n))
  · exact (hmono (Nat.zero_le n)).trans (agm_props h0 h1 n).2.1

/-- **Problem 6(b).** They have the same limit. -/
theorem problem6_b {a₁ b₁ : ℝ} (h0 : 0 < a₁) (h1 : a₁ < b₁) :
    ∃ l, SeqLim (fun n => (agm a₁ b₁ n).1) l ∧ SeqLim (fun n => (agm a₁ b₁ n).2) l := by
  obtain ⟨⟨L, hL⟩, ⟨M, hM⟩⟩ := problem6_a h0 h1
  have h2 : SeqLim (fun n => (agm a₁ b₁ (n + 1)).2) M := (seqLim_shift 1).mpr hM
  have h3 : SeqLim (fun n => (agm a₁ b₁ (n + 1)).2) ((L + M) / 2) := by
    have := seqLim_div (seqLim_add hL hM) (seqLim_const 2) (by norm_num)
    exact seqLim_congr 0 (fun n _ => rfl) this
  have := seqLim_unique h2 h3
  exact ⟨L, hL, by rwa [show M = L by linarith] at hM⟩

/-! ## Problem 7: the continued fraction for `√2` -/

/-- The approximations `m/n` of Problem 2-16: `(m, n) ↦ (m + 2n, m + n)` starting from `(1, 1)`. -/
def sqrt2Pairs : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((sqrt2Pairs k).1 + 2 * (sqrt2Pairs k).2, (sqrt2Pairs k).1 + (sqrt2Pairs k).2)

/-- The continued fraction sequence `c₁ = a`, `cₙ₊₁ = a + b/(a + cₙ)`, i.e.
`cₙ = a + b/(2a + b/(2a + ⋯ + b/(2a)))`. -/
noncomputable def cfSeq (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => a + b / (a + cfSeq a b n)

theorem sqrt2Pairs_first : sqrt2Pairs 1 = (3, 2) ∧ sqrt2Pairs 2 = (7, 5) := by decide

theorem sqrt2Pairs_pos (k : ℕ) : 1 ≤ (sqrt2Pairs k).1 ∧ 1 ≤ (sqrt2Pairs k).2 := by
  induction k with
  | zero => simp [sqrt2Pairs]
  | succ k ih => simp only [sqrt2Pairs]; omega

/-- **Problem 7(a).** The sequence `1, 3/2, 7/5, …` is given by `a₁ = 1`, `aₙ₊₁ = 1 + 1/(1 + aₙ)`. -/
theorem problem7_a (k : ℕ) : ((sqrt2Pairs k).1 : ℝ) / (sqrt2Pairs k).2 = cfSeq 1 1 k := by
  induction k with
  | zero => simp [sqrt2Pairs, cfSeq]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := sqrt2Pairs_pos k
    have hm : (1 : ℝ) ≤ (sqrt2Pairs k).1 := by exact_mod_cast h1
    have hn : (1 : ℝ) ≤ (sqrt2Pairs k).2 := by exact_mod_cast h2
    simp only [sqrt2Pairs, cfSeq, ← ih]
    push_cast
    field_simp
    ring

/-- **Problem 7(c)** (for real `a > 0`, `b ≥ 0`): `cₙ → √(a² + b)`, i.e.
`√(a² + b) = a + b/(2a + b/(2a + ⋯))`. -/
theorem cfSeq_lim {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : SeqLim (cfSeq a b) (Real.sqrt (a ^ 2 + b)) := by
  set L := Real.sqrt (a ^ 2 + b)
  have hL2 : L ^ 2 = a ^ 2 + b := Real.sq_sqrt (by positivity)
  have hLa : a ≤ L := Real.le_sqrt_of_sq_le (by linarith)
  have hc : ∀ n, a ≤ cfSeq a b n := by
    intro n; induction n with
    | zero => simp [cfSeq]
    | succ n ih =>
      show a ≤ a + b / (a + cfSeq a b n)
      have : 0 ≤ b / (a + cfSeq a b n) := div_nonneg hb (by linarith)
      linarith
  set c := cfSeq a b
  have hstep : ∀ n, c (n + 1) - L = -(b / ((a + c n) * (a + L))) * (c n - L) := by
    intro n
    have h1 : 0 < a + c n := by linarith [hc n]
    have h2 : 0 < a + L := by linarith
    show a + b / (a + c n) - L = _
    field_simp
    linear_combination (-(a + c n)) * hL2
  have hq : ∀ n, |c (n + 2) - L| ≤ b / (4 * a ^ 2 + b) * |c n - L| := by
    intro n
    have h1 : 0 < a + c n := by linarith [hc n]
    have h1' : 0 < a + c (n + 1) := by linarith [hc (n + 1)]
    have h2 : 0 < a + L := by linarith
    rw [hstep (n + 1), hstep n, ← mul_assoc, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hP : (a + c (n + 1)) * (a + c n) = 2 * a * (a + c n) + b := by
      show (a + (a + b / (a + c n))) * (a + c n) = _
      field_simp; ring
    have hP' : 4 * a ^ 2 + b ≤ (a + c (n + 1)) * (a + c n) := by rw [hP]; nlinarith [hc n]
    have hQ : b ≤ (a + L) ^ 2 := by nlinarith
    rw [neg_mul_neg, abs_of_nonneg (by positivity), div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (4 * a ^ 2 + b) * b ≤ ((a + c (n + 1)) * (a + c n)) * (a + L) ^ 2 :=
      mul_le_mul hP' hQ hb (by positivity)
    calc b * b * (4 * a ^ 2 + b) = b * ((4 * a ^ 2 + b) * b) := by ring
      _ ≤ b * (((a + c (n + 1)) * (a + c n)) * (a + L) ^ 2) := mul_le_mul_of_nonneg_left this hb
      _ = b * ((a + c (n + 1)) * (a + L) * ((a + c n) * (a + L))) := by ring
  set q := b / (4 * a ^ 2 + b)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  have hpow : ∀ r m, |c (2 * m + r) - L| ≤ q ^ m * |c r - L| := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + r = (2 * m + r) + 2 by ring, pow_succ]
      calc |c (2 * m + r + 2) - L| ≤ q * |c (2 * m + r) - L| := hq _
        _ ≤ q * (q ^ m * |c r - L|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ m * q * |c r - L| := by ring
  have hqm := lim_pow_small (show |q| < 1 by rwa [abs_of_nonneg hq0])
  have hd : ∀ r, SeqLim (fun m => c (2 * m + r) - L) 0 := fun r => by
    have := seqLim_mul hqm (seqLim_const |c r - L|)
    rw [zero_mul] at this
    exact seqLim_zero_of_abs_le 0 (fun m _ => hpow r m) this
  have hall : SeqLim (fun n => c n - L) 0 :=
    seqLim_of_even_odd (by simpa using hd 0) (hd 1)
  have := seqLim_add hall (seqLim_const L)
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- **Problem 7(b).** `aₙ → √2`, i.e. `√2 = 1 + 1/(2 + 1/(2 + ⋯))`. -/
theorem problem7_b : SeqLim (cfSeq 1 1) (Real.sqrt 2) := by
  have := cfSeq_lim (a := 1) (b := 1) one_pos zero_le_one
  norm_num at this; exact this

/-- **Problem 7(c).** For natural numbers `a ≥ 1` and `b`,
`√(a² + b) = a + b/(2a + b/(2a + ⋯))`. -/
theorem problem7_c (a b : ℕ) (ha : 1 ≤ a) :
    SeqLim (cfSeq (a : ℝ) (b : ℝ)) (Real.sqrt ((a : ℝ) ^ 2 + b)) :=
  cfSeq_lim (by exact_mod_cast ha) (Nat.cast_nonneg b)

/-! ## Problem 8 -/

/-- **Problem 8.** `lim_{n→∞} lim_{k→∞} (cos(n! π x))^{2k}` is the Dirichlet function: `1` for
rational `x` and `0` for irrational `x`. -/
theorem problem8 (x : ℝ) :
    ∃ g : ℕ → ℝ, (∀ n, SeqLim (fun k => (Real.cos (n.factorial * Real.pi * x)) ^ (2 * k)) (g n)) ∧
      SeqLim g (Chapter13.dirichlet x) := by
  classical
  let g : ℕ → ℝ := fun n => if Real.sin (n.factorial * Real.pi * x) = 0 then 1 else 0
  refine ⟨g, fun n => ?_, ?_⟩
  · set θ := (n.factorial : ℝ) * Real.pi * x
    have hc : ∀ k, Real.cos θ ^ (2 * k) = (1 - Real.sin θ ^ 2) ^ k := fun k => by
      rw [pow_mul, ← Real.cos_sq']
    simp only [hc, g]
    split_ifs with h
    · have h' : Real.sin θ = 0 := h
      simpa [h'] using seqLim_const (1 : ℝ)
    · apply lim_pow_small
      have h' : Real.sin θ ≠ 0 := h
      have : 0 < Real.sin θ ^ 2 := by positivity
      have := Real.sin_sq_le_one θ
      rw [abs_lt]; constructor <;> linarith
  · unfold Chapter13.dirichlet
    split_ifs with hx
    · obtain ⟨q, rfl⟩ := hx
      refine seqLim_congr q.den (fun n hn => ?_) (seqLim_const 1)
      show (1 : ℝ) = g n
      simp only [g]
      rw [if_pos]
      have hd : q.den ∣ n.factorial := Nat.dvd_factorial q.den_pos hn.le
      obtain ⟨m, hm⟩ := hd
      have : (n.factorial : ℝ) * q = (m * q.num : ℤ) := by
        have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
        rw [Rat.cast_def, hm]; push_cast; field_simp
      rw [show (n.factorial : ℝ) * Real.pi * q = ((n.factorial : ℝ) * q) * Real.pi by ring, this]
      exact Real.sin_int_mul_pi _
    · refine seqLim_congr 0 (fun n _ => ?_) (seqLim_const 0)
      show (0 : ℝ) = g n
      simp only [g]
      rw [if_neg]
      intro h
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
      apply hx
      refine ⟨(m : ℚ) / n.factorial, ?_⟩
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hpi := Real.pi_pos
      push_cast
      field_simp
      nlinarith [hm]

/-! ## Problem 9: limits that are Riemann sums in disguise -/

/-- For `f` nondecreasing on `[0, m]` with antiderivative `F`, the right-endpoint sums
`(1/n) ∑_{k=1}^{mn} f(k/n)` (upper sums for the partition into pieces of length `1/n`)
tend to `F(m) - F(0) = ∫₀ᵐ f`. -/
theorem riemann_lim_mono {F f : ℝ → ℝ} {m : ℕ} (hF : ∀ x ∈ Icc (0 : ℝ) m, HasDerivAt F (f x) x)
    (hf : MonotoneOn f (Icc 0 (m : ℝ))) :
    SeqLim (fun n => (1 / (n : ℝ)) * ∑ k ∈ Finset.range (m * n), f (((k : ℝ) + 1) / n)) (F m - F 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      0 ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range (m * n), f (((k : ℝ) + 1) / n) - (F m - F 0) ∧
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (m * n), f (((k : ℝ) + 1) / n) - (F m - F 0) ≤
        (1 / (n : ℝ)) * (f m - f 0) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmem : ∀ k : ℕ, k ≤ m * n → (k : ℝ) / n ∈ Icc (0 : ℝ) m := fun k hk => by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn0]; exact_mod_cast hk
    have piece : ∀ k ∈ Finset.range (m * n),
        (1 / (n : ℝ)) * f ((k : ℝ) / n) ≤ F (((k : ℝ) + 1) / n) - F ((k : ℝ) / n) ∧
        F (((k : ℝ) + 1) / n) - F ((k : ℝ) / n) ≤ (1 / (n : ℝ)) * f (((k : ℝ) + 1) / n) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have ha := hmem k hk'.le
      have hb : ((k : ℝ) + 1) / n ∈ Icc (0 : ℝ) m := by
        have := hmem (k + 1) (by omega); push_cast at this; exact this
      have hab : (k : ℝ) / n < ((k : ℝ) + 1) / n := by
        apply div_lt_div_of_pos_right (by linarith) hn0
      have hsub : Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n) ⊆ Icc (0 : ℝ) m :=
        fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
      obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope F f hab
        (fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hF x (hsub (Ioo_subset_Icc_self hx)))
      have hcI : c ∈ Icc (0 : ℝ) m := hsub (Ioo_subset_Icc_self hc)
      have hlen : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by field_simp; ring
      rw [hlen, eq_div_iff (by positivity)] at hcv
      have h1 := hf ha hcI hc.1.le
      have h2 := hf hcI hb hc.2.le
      have hpos : (0 : ℝ) < 1 / n := by positivity
      constructor
      · rw [← hcv]; nlinarith
      · rw [← hcv]; nlinarith
    have htel1 : ∑ k ∈ Finset.range (m * n), (F (((k : ℝ) + 1) / n) - F ((k : ℝ) / n)) = F m - F 0 := by
      have := Finset.sum_range_sub (fun k : ℕ => F ((k : ℝ) / n)) (m * n)
      push_cast at this
      rw [this, mul_div_assoc, div_self hn0.ne', mul_one, zero_div]
    have htel2 : ∑ k ∈ Finset.range (m * n), (f (((k : ℝ) + 1) / n) - f ((k : ℝ) / n)) = f m - f 0 := by
      have := Finset.sum_range_sub (fun k : ℕ => f ((k : ℝ) / n)) (m * n)
      push_cast at this
      rw [this, mul_div_assoc, div_self hn0.ne', mul_one, zero_div]
    rw [Finset.mul_sum, ← htel1]
    constructor
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun k hk => by linarith [(piece k hk).2]
    · rw [← Finset.sum_sub_distrib, ← htel2, Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by linarith [(piece k hk).1]
  have hc : SeqLim (fun n => (1 / (n : ℝ)) * (f m - f 0)) 0 := by
    simpa using seqLim_mul lim_inv_nat (seqLim_const (f m - f 0))
  have := seqLim_squeeze 0 (fun n hn => hbound n (by omega)) (seqLim_const 0) hc
  simpa using seqLim_add this (seqLim_const (F m - F 0))

/-- The same for `f` nonincreasing. -/
theorem riemann_lim_anti {F f : ℝ → ℝ} {m : ℕ} (hF : ∀ x ∈ Icc (0 : ℝ) m, HasDerivAt F (f x) x)
    (hf : AntitoneOn f (Icc 0 (m : ℝ))) :
    SeqLim (fun n => (1 / (n : ℝ)) * ∑ k ∈ Finset.range (m * n), f (((k : ℝ) + 1) / n)) (F m - F 0) := by
  have := seqLim_neg (riemann_lim_mono (F := fun x => -F x) (f := fun x => -f x) (m := m)
    (fun x hx => (hF x hx).neg) (fun x hx y hy hxy => neg_le_neg (hf hx hy hxy)))
  simp only [Finset.sum_neg_distrib, mul_neg, neg_neg] at this
  convert this using 1; ring

/-- **Problem 9(i).** `(ⁿ√e + ⁿ√e² + ⋯ + ⁿ√eⁿ)/n → e - 1`. -/
theorem problem9_i :
    SeqLim (fun n => (∑ k ∈ Finset.range n, Real.exp (((k : ℝ) + 1) / n)) / n) (Real.exp 1 - 1) := by
  have := riemann_lim_mono (F := Real.exp) (f := Real.exp) (m := 1)
    (fun x _ => Real.hasDerivAt_exp x) (Real.exp_monotone.monotoneOn _)
  simp only [one_mul, Nat.cast_one, Real.exp_zero] at this
  refine seqLim_congr 0 (fun n _ => ?_) this
  ring

/-- **Problem 9(ii).** `(ⁿ√e + ⁿ√e² + ⋯ + ⁿ√e²ⁿ)/n → e² - 1`. -/
theorem problem9_ii :
    SeqLim (fun n => (∑ k ∈ Finset.range (2 * n), Real.exp (((k : ℝ) + 1) / n)) / n) (Real.exp 2 - 1) := by
  have := riemann_lim_mono (F := Real.exp) (f := Real.exp) (m := 2)
    (fun x _ => Real.hasDerivAt_exp x) (Real.exp_monotone.monotoneOn _)
  simp only [Nat.cast_ofNat, Real.exp_zero] at this
  refine seqLim_congr 0 (fun n _ => ?_) this
  ring

/-- **Problem 9(iii).** `1/(n+1) + ⋯ + 1/(2n) → log 2`. -/
theorem problem9_iii :
    SeqLim (fun n => ∑ k ∈ Finset.range n, 1 / ((n : ℝ) + k + 1)) (Real.log 2) := by
  have := riemann_lim_anti (F := fun x => Real.log (1 + x)) (f := fun x => 1 / (1 + x)) (m := 1)
    (fun x hx => by
      have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
      have := ((hasDerivAt_id x).const_add 1).log h1
      simpa [one_div] using this)
    (fun x hx y hy hxy => by
      simp only
      apply one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith))
  simp only [one_mul, Nat.cast_one, add_zero, Real.log_one, sub_zero] at this
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-- **Problem 9(iv)** (the red herring). `1/n² + 1/(n+1)² + ⋯ + 1/(2n)² → 0`, since the sum is
at most `(n+1)/n²`. -/
theorem problem9_iv : SeqLim (fun n => ∑ k ∈ Finset.range (n + 1), 1 / ((n : ℝ) + k) ^ 2) 0 := by
  have hc : SeqLim (fun n => 2 * (1 / (n : ℝ))) 0 := by simpa using seqLim_const_mul 2 lim_inv_nat
  refine seqLim_squeeze 0 (fun n hn => ⟨Finset.sum_nonneg fun k _ => by positivity, ?_⟩) (seqLim_const 0) hc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc ∑ k ∈ Finset.range (n + 1), 1 / ((n : ℝ) + k) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), 1 / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) 2)
    _ = ((n : ℝ) + 1) / n ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 * (1 / (n : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith

/-- **Problem 9(v).** `n/(n+1)² + n/(n+2)² + ⋯ + n/(n+n)² → 1/2`. -/
theorem problem9_v :
    SeqLim (fun n => ∑ k ∈ Finset.range n, (n : ℝ) / ((n : ℝ) + k + 1) ^ 2) (1 / 2) := by
  have := riemann_lim_anti (F := fun x => -1 / (1 + x)) (f := fun x => 1 / (1 + x) ^ 2) (m := 1)
    (fun x hx => by
      have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
      have h := (hasDerivAt_const x (-1 : ℝ)).div ((hasDerivAt_id x).const_add 1) h1
      simp only [id] at h
      refine h.congr_deriv ?_
      field_simp; ring)
    (fun x hx y hy hxy => by
      simp only
      apply one_div_le_one_div_of_le (by nlinarith [hx.1]) (by nlinarith [hx.1]))
  norm_num at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-- **Problem 9(vi).** `n/(n²+1) + n/(n²+2²) + ⋯ + n/(n²+n²) → π/4`. -/
theorem problem9_vi :
    SeqLim (fun n => ∑ k ∈ Finset.range n, (n : ℝ) / ((n : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2)) (Real.pi / 4) := by
  have := riemann_lim_anti (F := Real.arctan) (f := fun x => 1 / (1 + x ^ 2)) (m := 1)
    (fun x _ => Real.hasDerivAt_arctan x)
    (fun x hx y hy hxy => by
      simp only
      apply one_div_le_one_div_of_le (by positivity) (by nlinarith [hx.1]))
  simp only [one_mul, Nat.cast_one, Real.arctan_one, Real.arctan_zero, sub_zero] at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-! ## Problem 10: elementary proofs via the binomial theorem -/

/-- `(1 + h)ⁿ ≥ 1 + nh + n(n-1)/2 · h²` for `h ≥ 0`. -/
theorem one_add_pow_ge {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    1 + n * h + n * ((n : ℝ) - 1) / 2 * h ^ 2 ≤ (1 + h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * h ^ 3 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        have : 0 ≤ (n : ℝ) - 1 := by linarith
        positivity
    have h2 := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 1 + h by linarith)
    have e : (1 + n * h + n * ((n : ℝ) - 1) / 2 * h ^ 2) * (1 + h) =
        1 + ((n : ℝ) + 1) * h + ((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) / 2 * h ^ 2 +
          (n : ℝ) * ((n : ℝ) - 1) / 2 * h ^ 3 := by ring
    rw [pow_succ (1 + h) n]; push_cast
    linarith

/-- **Problem 10(a).** `aⁿ → ∞` for `a > 1` (write `a = 1 + h`, `aⁿ ≥ 1 + nh`). -/
theorem problem10_a {a : ℝ} (ha : 1 < a) : SeqLimInf (fun n => a ^ n) := by
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (a - 1))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) n
  rw [show 1 + (a - 1) = a by ring] at this
  rw [div_lt_iff₀ (by linarith)] at hN
  nlinarith

/-- **Problem 10(b).** `aⁿ → 0` for `0 < a < 1`. -/
theorem problem10_b {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : SeqLim (fun n => a ^ n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := problem10_a (a := 1 / a) (by rw [lt_div_iff₀ h0]; linarith) (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have : 1 / ε < (1 / a) ^ n := hN n hn
  rw [div_pow, one_pow, div_lt_div_iff₀ hε (by positivity), one_mul, one_mul] at this
  rw [sub_zero, abs_of_pos (by positivity)]; exact this

/-- **Problem 10(c).** `ⁿ√a → 1` for `a > 1`: if `ⁿ√a = 1 + hₙ` then `a ≥ 1 + nhₙ`, so
`0 ≤ hₙ ≤ (a-1)/n`. -/
theorem problem10_c {a : ℝ} (ha : 1 < a) : SeqLim (fun n => a ^ (1 / (n : ℝ))) 1 := by
  have hup : SeqLim (fun n => 1 + (a - 1) * (1 / (n : ℝ))) 1 := by
    simpa using seqLim_add (seqLim_const 1) (seqLim_const_mul (a - 1) lim_inv_nat)
  refine seqLim_squeeze 0 (fun n hn => ?_) (seqLim_const 1) hup
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set x := a ^ (1 / (n : ℝ))
  have hx1 : 1 ≤ x := Real.one_le_rpow ha.le (by positivity)
  have hxn : x ^ n = a := rpow_one_div_pow (by linarith) (by omega)
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ x - 1 by linarith) n
  rw [show 1 + (x - 1) = x by ring, hxn] at this
  refine ⟨hx1, ?_⟩
  rw [show (a - 1) * (1 / (n : ℝ)) = (a - 1) / n by ring, ← sub_le_iff_le_add', le_div_iff₀ hn0]
  nlinarith

/-- **Problem 10(d).** `ⁿ√a → 1` for `0 < a < 1`. -/
theorem problem10_d {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : SeqLim (fun n => a ^ (1 / (n : ℝ))) 1 := by
  have := seqLim_div (seqLim_const 1) (problem10_c (a := 1 / a) (by rw [lt_div_iff₀ h0]; linarith))
    one_ne_zero
  rw [div_one] at this
  refine seqLim_congr 0 (fun n _ => ?_) this
  show 1 / (1 / a) ^ (1 / (n : ℝ)) = a ^ (1 / (n : ℝ))
  rw [Real.div_rpow zero_le_one h0.le, Real.one_rpow, one_div_one_div]

/-- **Problem 10(e).** `ⁿ√n → 1`: if `ⁿ√n = 1 + hₙ` then `n ≥ n(n-1)/2 · hₙ²`. -/
theorem problem10_e : SeqLim (fun n => (n : ℝ) ^ (1 / (n : ℝ))) 1 := by
  have hup : SeqLim (fun n => 1 + 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) 1 := by
    simpa using seqLim_add (seqLim_const 1) (seqLim_const_mul 2 lim_rpow_neg_half)
  refine seqLim_squeeze 1 (fun n hn => ?_) (seqLim_const 1) hup
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  set x := (n : ℝ) ^ (1 / (n : ℝ))
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) (by positivity)
  have hxn : x ^ n = n := rpow_one_div_pow hn0.le (by omega)
  have hb := one_add_pow_ge (show 0 ≤ x - 1 by linarith) n
  rw [show 1 + (x - 1) = x by ring, hxn] at hb
  refine ⟨hx1, ?_⟩
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  have e : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]; exact (one_div _).symm
  rw [e]
  -- `(x-1)² ≤ 2/(n-1) ≤ 4/n`
  have hh : (x - 1) ^ 2 * n ≤ 4 := by
    have h1 : n * ((n : ℝ) - 1) / 2 * (x - 1) ^ 2 ≤ n := by nlinarith [sq_nonneg (x - 1), mul_pos hn0 hn0]
    have h2 : ((n : ℝ) - 1) * (x - 1) ^ 2 ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2 / n by positivity)
      field_simp at this; nlinarith [sq_nonneg (x - 1)]
    nlinarith [sq_nonneg (x - 1)]
  have : (x - 1) * Real.sqrt n ≤ 2 := by
    have h0 : 0 ≤ (x - 1) * Real.sqrt n := mul_nonneg (by linarith) hs.le
    nlinarith [sq_nonneg ((x - 1) * Real.sqrt n - 2)]
  rw [show 1 + 2 * (1 / Real.sqrt n) = 1 + 2 / Real.sqrt n by ring, ← sub_le_iff_le_add', le_div_iff₀ hs]
  exact this

/-! ## Problem 11 -/

/-- **Problem 11(a).** A convergent sequence is bounded. -/
theorem problem11_a {a : ℕ → ℝ} (h : Converges a) : ∃ M, ∀ n, |a n| ≤ M := by
  obtain ⟨l, hl⟩ := h; exact seqLim_bdd hl

/-- **Problem 11(b).** If `aₙ → 0` and each `aₙ > 0`, then `{aₙ}` has a largest member. -/
theorem problem11_b {a : ℕ → ℝ} (hl : SeqLim a 0) (hpos : ∀ n, 0 < a n) : ∃ m, ∀ n, a n ≤ a m := by
  obtain ⟨N, hN⟩ := hl (a 0) (hpos 0)
  obtain ⟨m, hm, hmax⟩ := (Finset.range (N + 1)).exists_max_image a ⟨0, by simp⟩
  refine ⟨m, fun n => ?_⟩
  by_cases hn : N < n
  · have := hN n hn
    rw [sub_zero, abs_of_pos (hpos n)] at this
    exact this.le.trans (hmax 0 (by simp))
  · exact hmax n (Finset.mem_range.mpr (by omega))

/-! ## Problem 12: Euler's constant -/

/-- **Problem 12(a).** `1/(n+1) < log(n+1) - log n < 1/n` for `n ≥ 1`. -/
theorem problem12_a {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) < Real.log (n + 1) - Real.log n ∧ Real.log (n + 1) - Real.log n < 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
      (by rw [ne_eq, div_eq_one_iff_eq (by positivity)]; linarith)
    rw [Real.log_div hn0.ne' (by positivity)] at this
    have e : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by field_simp; ring
    linarith
  · have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
      (by rw [ne_eq, div_eq_one_iff_eq hn0.ne']; linarith)
    rw [Real.log_div (by positivity) hn0.ne'] at this
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith

/-- The harmonic numbers `Hₙ = 1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ)

theorem harm_succ (n : ℕ) : harm (n + 1) = harm n + 1 / ((n : ℝ) + 1) := by
  unfold harm; rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; ring

theorem log_succ_le_harm (n : ℕ) : Real.log (n + 1) ≤ harm n := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [harm_succ]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := (problem12_a (n := 1) le_rfl).2
      norm_num [harm] at this ⊢; linarith
    · have := (problem12_a (n := n + 1) (by omega)).2
      push_cast at this ⊢
      linarith

/-- **Problem 12(b).** `aₙ = 1 + 1/2 + ⋯ + 1/n - log n` is decreasing and nonnegative, hence
converges (to Euler's constant `γ`). -/
theorem problem12_b :
    (∀ n, 1 ≤ n → harm (n + 1) - Real.log ((n : ℝ) + 1) < harm n - Real.log n) ∧
      (∀ n, 0 ≤ harm n - Real.log n) ∧ Converges (fun n => harm n - Real.log n) := by
  have hdec : ∀ n, 1 ≤ n → harm (n + 1) - Real.log ((n : ℝ) + 1) < harm n - Real.log n := by
    intro n hn
    rw [harm_succ]
    have := (problem12_a hn).1
    linarith
  have hnn : ∀ n, 0 ≤ harm n - Real.log n := by
    intro n
    have := log_succ_le_harm n
    have : Real.log n ≤ Real.log (n + 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
    linarith
  refine ⟨hdec, hnn, ?_⟩
  obtain ⟨l, hl⟩ := theorem2' (a := fun n => harm (n + 1) - Real.log ((n + 1 : ℕ) : ℝ))
    (antitone_nat_of_succ_le fun n => by
      have := hdec (n + 1) (by omega); push_cast at this ⊢; linarith)
    ⟨0, fun n => hnn (n + 1)⟩
  exact ⟨l, (seqLim_shift 1).mp hl⟩

/-! ## Problem 13: estimates for `n!` -/

/-- Pairing the terms of a sum over `range (2m)`. -/
theorem sum_range_two_mul (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), g i = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

/-- **Problem 13(a).** If `f` is increasing on `[1, ∞)` then, for `n = m + 1 ≥ 2`,
`f(1) + ⋯ + f(n-1) < ∫₁ⁿ f < f(2) + ⋯ + f(n)`.
**Correction to Spivak:** the inequalities are strict only for `n ≥ 2` (for `n = 1` all three
quantities are `0`). -/
theorem problem13_a {f : ℝ → ℝ} (hf : StrictMonoOn f (Ici 1)) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, f ((k : ℝ) + 1) < Chapter13.integral f 1 ((m : ℝ) + 1) ∧
      Chapter13.integral f 1 ((m : ℝ) + 1) < ∑ k ∈ Finset.range m, f ((k : ℝ) + 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : (1 : ℝ) < m + 1 := by linarith
  have hmono : MonotoneOn f (Icc 1 ((m : ℝ) + 1)) :=
    (hf.monotoneOn).mono (fun x hx => hx.1)
  have hI := Chapter13.problem20_c hmono hab
  have hN : 0 < 2 * m := by omega
  have hP := Chapter13.isPartition_unif hab hN
  obtain ⟨hL, hU⟩ := Chapter13.problem20_a hmono hP
  have hlow := Chapter13.lower_le_integral hI hab hP
  have hup := Chapter13.integral_le_upper hI hab hP
  rw [hL, Chapter13.chainSum_unif _ hab hN] at hlow
  rw [hU, Chapter13.chainSum_unif _ hab hN] at hup
  have hw : ((m : ℝ) + 1 - 1) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp; ring
  simp only [hw] at hlow hup
  rw [sum_range_two_mul] at hlow hup
  have hfx : ∀ x y : ℝ, 1 ≤ x → x < y → f x < f y := fun x y hx hxy =>
    hf (show x ∈ Ici 1 from hx) (show y ∈ Ici 1 from by simp only [mem_Ici]; linarith) hxy
  constructor
  · refine lt_of_lt_of_le ?_ hlow
    apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
    intro k _
    push_cast
    have := hfx ((k : ℝ) + 1) (1 + (2 * k + 1) * (1 / 2)) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      (by linarith)
    rw [show 1 + 2 * (k : ℝ) * (1 / 2) = (k : ℝ) + 1 by ring,
      show 1 + (2 * (k : ℝ) + 1 + 1) * (1 / 2) = (k : ℝ) + 2 by ring,
      show 1 + (2 * (k : ℝ) + 1) * (1 / 2) = 1 + (2 * k + 1) * (1 / 2) by ring]
    ring_nf; ring_nf at this; linarith
  · refine lt_of_le_of_lt hup ?_
    apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
    intro k _
    push_cast
    have := hfx (1 + (2 * k + 1) * (1 / 2)) ((k : ℝ) + 2) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      (by linarith)
    rw [show 1 + (2 * (k : ℝ) + 1) * (1 / 2) = 1 + (2 * k + 1) * (1 / 2) by ring,
      show 1 + (2 * (k : ℝ) + 1 + 1) * (1 / 2) = (k : ℝ) + 2 by ring]
    ring_nf; ring_nf at this; linarith

theorem log_factorial (m : ℕ) : Real.log (m.factorial : ℝ) = ∑ k ∈ Finset.range m, Real.log ((k : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      Finset.sum_range_succ]
    push_cast; ring

/-- `∫₁ⁿ log = n log n - n + 1`, with `n = m + 1`. -/
theorem integral_log (m : ℕ) (hm : 1 ≤ m) :
    Chapter13.integral Real.log 1 ((m : ℝ) + 1) = ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - m := by
  have hab : (1 : ℝ) < m + 1 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                   linarith
  have hmono : MonotoneOn Real.log (Icc 1 ((m : ℝ) + 1)) :=
    Real.strictMonoOn_log.monotoneOn.mono fun x hx => show (0 : ℝ) < x by linarith [hx.1]
  have hI := Chapter13.problem20_c hmono hab
  rw [Chapter14.theorem2 (g := fun x => x * Real.log x - x) hab hI fun x hx => by
    apply Bridge.of_hasDerivAt
    have := (Real.hasDerivAt_mul_log (show x ≠ 0 by linarith [hx.1])).sub (hasDerivAt_id' x)
    exact this.congr_deriv (by ring)]
  simp; ring

/-- The logarithmic form of Problem 13(b): `log m! < (m+1) log(m+1) - m < log (m+1)!` for `m ≥ 1`. -/
theorem log_factorial_bounds {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) < ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - m ∧
      ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) - m < Real.log ((m + 1).factorial : ℝ) := by
  have hlog : StrictMonoOn Real.log (Ici 1) :=
    Real.strictMonoOn_log.mono fun x hx => show (0 : ℝ) < x from lt_of_lt_of_le one_pos hx
  obtain ⟨h1, h2⟩ := problem13_a hlog hm
  rw [integral_log m hm] at h1 h2
  refine ⟨by rw [log_factorial]; exact h1, ?_⟩
  rw [log_factorial, Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_add, Real.log_one, add_zero]
  convert h2 using 2 with k; ring

/-- **Problem 13(b).** `nⁿ/e^{n-1} < n! < (n+1)^{n+1}/eⁿ` (the left inequality for `n ≥ 2`, the
right one for `n ≥ 1`), and consequently `ⁿ√(n!)/n → 1/e`. -/
theorem problem13_b :
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ n / Real.exp ((n : ℝ) - 1) < n.factorial) ∧
      (∀ n : ℕ, 1 ≤ n → (n.factorial : ℝ) < ((n : ℝ) + 1) ^ (n + 1) / Real.exp n) ∧
      SeqLim (fun n => (n.factorial : ℝ) ^ (1 / (n : ℝ)) / n) (1 / Real.exp 1) := by
  have lower : ∀ n : ℕ, 2 ≤ n → (n : ℝ) * Real.log n - ((n : ℝ) - 1) < Real.log (n.factorial : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := (log_factorial_bounds (m := m) (by omega)).2
    push_cast; linarith
  have upper : ∀ n : ℕ, 1 ≤ n → Real.log (n.factorial : ℝ) < ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - n :=
    fun n hn => (log_factorial_bounds hn).1
  have hf : ∀ n : ℕ, (0 : ℝ) < n.factorial := fun n => by exact_mod_cast Nat.factorial_pos n
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_lt_iff₀ (Real.exp_pos _), ← Real.exp_log (hf n), ← Real.exp_log (pow_pos hn0 n),
      ← Real.exp_add, Real.exp_lt_exp, Real.log_pow]
    linarith [lower n hn]
  · rw [lt_div_iff₀ (Real.exp_pos _), ← Real.exp_log (hf n),
      ← Real.exp_log (pow_pos (show (0 : ℝ) < n + 1 by positivity) (n + 1)),
      ← Real.exp_add, Real.exp_lt_exp, Real.log_pow]
    push_cast; linarith [upper n hn]
  · -- work with `xₙ = log(n!)/n - log n`
    set x : ℕ → ℝ := fun n => Real.log (n.factorial : ℝ) / n - Real.log n
    have hlo : SeqLim (fun n => -1 + 1 / (n : ℝ)) (-1) := by
      simpa using seqLim_add (seqLim_const (-1)) lim_inv_nat
    have hup : SeqLim (fun n => Real.log (1 + 1 / (n : ℝ)) + Real.log ((n : ℝ) + 1) / n - 1) (-1) := by
      have h1 : SeqLim (fun n => Real.log (1 + 1 / (n : ℝ))) 0 := by
        have := seqLim_iff_tendsto.mp (seqLim_add (seqLim_const 1) lim_inv_nat)
        rw [add_zero] at this
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp this
        rw [Real.log_one] at this
        exact seqLim_iff_tendsto.mpr this
      have h2 : SeqLim (fun n => Real.log ((n : ℝ) + 1) / n) 0 := by
        have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
        refine seqLim_iff_tendsto.mpr (this.congr fun n => ?_)
        simp only [Function.comp, pow_one, one_mul]; ring_nf
      have := seqLim_sub (seqLim_add h1 h2) (seqLim_const 1)
      simpa using this
    have hx : SeqLim x (-1) := by
      refine seqLim_squeeze 1 (fun n hn => ?_) hlo hup
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hl := lower n (by omega)
      have hu := upper n (by omega)
      have e : Real.log (1 + 1 / (n : ℝ)) = Real.log ((n : ℝ) + 1) - Real.log n := by
        rw [← Real.log_div (by positivity) hn0.ne']; congr 1; field_simp
      simp only [x]
      rw [e]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hn0]; field_simp at hl ⊢; nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hn0]
        have : (Real.log ((n : ℝ) + 1) - Real.log n + Real.log ((n : ℝ) + 1) / n - 1 + Real.log n) * n
            = ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - n := by field_simp; ring
        rw [this]; linarith
    have hexp := seqLim_iff_tendsto.mpr ((Real.continuous_exp.tendsto _).comp (seqLim_iff_tendsto.mp hx))
    rw [Real.exp_neg, inv_eq_one_div] at hexp
    refine seqLim_congr 0 (fun n hn => ?_) hexp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    show Real.exp (x n) = _
    simp only [x]
    rw [Real.exp_sub, Real.exp_log hn0, Real.rpow_def_of_pos (hf n)]
    congr 2; ring

/-! ## Problem 14: Newton's method -/

/-- Newton's iteration `xₙ₊₁ = xₙ - f(xₙ)/f'(xₙ)`, starting from `x₀`. -/
noncomputable def newton (f f' : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => newton f f' x₀ n - f (newton f f' x₀ n) / f' (newton f f' x₀ n)

/-- **Problem 14(a).** If `f'(x₀) ≠ 0`, the tangent line at `(x₀, f(x₀))` meets the horizontal
axis exactly at `x₁ = x₀ - f(x₀)/f'(x₀)`. -/
theorem problem14_a {f : ℝ → ℝ} {x₀ d : ℝ} (hf : Chapter09.HasDerivAtPoint f x₀ d) (hd : d ≠ 0) (x : ℝ) :
    Chapter09.tangentLine f x₀ d x = 0 ↔ x = x₀ - f x₀ / d := by
  unfold Chapter09.tangentLine
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

section Newton
variable {f f' f'' : ℝ → ℝ} {c x₀ : ℝ}
  (hf : ∀ x, Chapter09.HasDerivAtPoint f x (f' x)) (hf' : ∀ x, Chapter09.HasDerivAtPoint f' x (f'' x))
  (h1 : ∀ x, 0 < f' x) (h2 : ∀ x, 0 < f'' x) (hc : f c = 0)
include hf hf' h1 h2 hc

theorem newton_tangent_below {y : ℝ} (hy : c ≤ y) : 0 ≤ f y ∧ f y ≤ f' y * (y - c) := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  have hF' := fun x => Bridge.to_hasDerivAt (hf' x)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [(hF x).deriv]; exact h1 x
  have hmono' : StrictMono f' := strictMono_of_deriv_pos fun x => by rw [(hF' x).deriv]; exact h2 x
  rcases hy.lt_or_eq with hy | rfl
  · obtain ⟨ξ, hξ, hv⟩ := exists_hasDerivAt_eq_slope f f' hy (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => hF x)
    rw [hc, sub_zero, eq_div_iff (by linarith)] at hv
    have := hmono' hξ.2
    refine ⟨by rw [← hc]; exact (hmono hy).le, ?_⟩
    rw [← hv]; exact mul_le_mul_of_nonneg_right this.le (by linarith)
  · rw [hc]; simp

/-- **Problem 14(b).** If `f' > 0`, `f'' > 0`, `f(c) = 0` and `f(x₀) > 0`, then
`x₀ ≥ x₁ ≥ x₂ ≥ ⋯ ≥ c` (indeed `x₀ > c`). -/
theorem problem14_b (hx₀ : 0 < f x₀) :
    c < x₀ ∧ ∀ n, c ≤ newton f f' x₀ (n + 1) ∧ newton f f' x₀ (n + 1) ≤ newton f f' x₀ n := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [(hF x).deriv]; exact h1 x
  have hcx : c < x₀ := by
    by_contra h; push_neg at h
    have := hmono.monotone h; linarith
  have step : ∀ y, c ≤ y → c ≤ y - f y / f' y ∧ y - f y / f' y ≤ y := fun y hy => by
    obtain ⟨t1, t2⟩ := newton_tangent_below hf hf' h1 h2 hc hy
    have hp := h1 y
    constructor
    · have : f y / f' y ≤ y - c := by rw [div_le_iff₀ hp]; linarith
      linarith
    · have : 0 ≤ f y / f' y := div_nonneg t1 hp.le
      linarith
  have hge : ∀ n, c ≤ newton f f' x₀ n := by
    intro n; induction n with
    | zero => exact hcx.le
    | succ n ih => exact (step _ ih).1
  exact ⟨hcx, fun n => step _ (hge n)⟩

/-- **Problem 14(b), continued.** Under these hypotheses Newton's method converges to `c`. -/
theorem problem14_b_lim (hx₀ : 0 < f x₀) : SeqLim (newton f f' x₀) c := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  have hF' := fun x => Bridge.to_hasDerivAt (hf' x)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [(hF x).deriv]; exact h1 x
  obtain ⟨hcx, hstep⟩ := problem14_b hf hf' h1 h2 hc hx₀
  have hge : ∀ n, c ≤ newton f f' x₀ n := fun n => by
    cases n with
    | zero => exact hcx.le
    | succ n => exact (hstep n).1
  obtain ⟨L, hL⟩ := theorem2' (antitone_nat_of_succ_le fun n => (hstep n).2) ⟨c, hge⟩
  have hcL : c ≤ L := seqLim_ge_of_ge hL hge
  have hL1 : SeqLim (fun n => newton f f' x₀ (n + 1)) L := (seqLim_shift 1).mpr hL
  have hL2 : SeqLim (fun n => newton f f' x₀ (n + 1)) (L - f L / f' L) := by
    rw [seqLim_iff_tendsto] at hL ⊢
    have hc1 := (hF L).continuousAt.tendsto.comp hL
    have hc2 := (hF' L).continuousAt.tendsto.comp hL
    exact hL.sub (hc1.div hc2 (h1 L).ne')
  have e := seqLim_unique hL1 hL2
  have hfL : f L = 0 := by
    have : f L / f' L = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h (h1 L).ne'
  have : L = c := hmono.injective (hfL.trans hc.symm)
  rwa [this] at hL

/-- **Problem 14(c).** Write `δ = y - c` for a point `y > c` and `y₁ = y - f(y)/f'(y)`. Then
`δ = f(y)/f'(ξ)` for some `ξ ∈ (c, y)`, `y₁ - c = f(y)/f'(ξ) - f(y)/f'(y)
= f(y)/(f'(ξ)f'(y)) · f''(η)(y - ξ)` for some `η ∈ (ξ, y) ⊆ (c, y)`, and hence
`(∗) y₁ - c ≤ f''(η)/f'(y) · δ²`. (Applied to `y = x_k`, `y₁ = x_{k+1}`.) -/
theorem problem14_c {y : ℝ} (hy : c < y) :
    ∃ ξ ∈ Ioo c y, y - c = f y / f' ξ ∧ (y - f y / f' y) - c = f y / f' ξ - f y / f' y ∧
      ∃ η ∈ Ioo ξ y, (y - f y / f' y) - c = f y / (f' ξ * f' y) * (f'' η * (y - ξ)) ∧
        (y - f y / f' y) - c ≤ f'' η / f' y * (y - c) ^ 2 := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  have hF' := fun x => Bridge.to_hasDerivAt (hf' x)
  obtain ⟨ξ, hξ, hv⟩ := exists_hasDerivAt_eq_slope f f' hy (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => hF x)
  rw [hc, sub_zero] at hv
  have hξp := h1 ξ
  have hyp := h1 y
  have hfy : 0 < f y := by
    have h := hξp; rw [hv] at h; exact (div_pos_iff_of_pos_right (by linarith)).mp h
  have hδ : y - c = f y / f' ξ := by rw [hv]; field_simp
  refine ⟨ξ, hξ, hδ, by rw [← hδ]; ring, ?_⟩
  obtain ⟨η, hη, hw⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.2
    (fun x _ => (hF' x).continuousAt.continuousWithinAt) (fun x _ => hF' x)
  have hyξ : 0 < y - ξ := by linarith [hξ.2]
  have e : (y - f y / f' y) - c = f y / (f' ξ * f' y) * (f'' η * (y - ξ)) := by
    rw [hw, show y - f y / f' y - c = (y - c) - f y / f' y by ring, hδ]
    field_simp
  refine ⟨η, hη, e, ?_⟩
  rw [e]
  have hfy : f y / (f' ξ * f' y) = (y - c) / f' y := by rw [hδ]; field_simp
  rw [hfy]
  have hη2 := h2 η
  have hyc : 0 < y - c := by linarith
  calc (y - c) / f' y * (f'' η * (y - ξ)) ≤ (y - c) / f' y * (f'' η * (y - c)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith [hξ.1]) hη2.le
    _ = f'' η / f' y * (y - c) ^ 2 := by ring

/-- **Problem 14(d).** If `m ≤ f'` and `f'' ≤ M` on `[c, x₀]` and `x₀ - c < m/M`, then
`xₖ - c ≤ (m/M) ((x₀ - c)M/m)^{2ᵏ}` (so the number of correct digits roughly doubles at each
step) and Newton's method converges to `c`.  (We take the bounds on `[c, x₀]`, which contains all
the `xₖ`, since the estimate `(∗)` for `k = 0` involves `f'(x₀)`.) -/
theorem problem14_d (hx₀ : 0 < f x₀) {m M : ℝ} (hm : ∀ x ∈ Icc c x₀, m ≤ f' x)
    (hM : ∀ x ∈ Icc c x₀, f'' x ≤ M) (hsmall : (x₀ - c) * M < m) :
    (∀ k, newton f f' x₀ k - c ≤ m / M * ((x₀ - c) * M / m) ^ (2 ^ k)) ∧ SeqLim (newton f f' x₀) c := by
  obtain ⟨hcx, hstep⟩ := problem14_b hf hf' h1 h2 hc hx₀
  have hge : ∀ n, c ≤ newton f f' x₀ n := fun n => by
    cases n with
    | zero => exact hcx.le
    | succ n => exact (hstep n).1
  have hle : ∀ n, newton f f' x₀ n ≤ x₀ := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hstep n).2.trans ih
  have hMpos : 0 < M := lt_of_lt_of_le (h2 c) (hM c ⟨le_rfl, hcx.le⟩)
  have hmpos : 0 < m := lt_of_le_of_lt (by nlinarith) hsmall
  set x := newton f f' x₀
  -- `δₖ₊₁ ≤ (M/m) δₖ²`
  have hq : ∀ k, x (k + 1) - c ≤ M / m * (x k - c) ^ 2 := by
    intro k
    rcases (hge k).lt_or_eq with hk | hk
    · obtain ⟨ξ, hξ, -, -, η, hη, -, hbd⟩ := problem14_c hf hf' h1 h2 hc hk
      have hηI : η ∈ Icc c x₀ := ⟨(hξ.1.trans hη.1).le, hη.2.le.trans (hle k)⟩
      have hkI : x k ∈ Icc c x₀ := ⟨hge k, hle k⟩
      have : f'' η / f' (x k) ≤ M / m :=
        div_le_div₀ hMpos.le (hM η hηI) hmpos (hm _ hkI)
      calc x (k + 1) - c ≤ f'' η / f' (x k) * (x k - c) ^ 2 := hbd
        _ ≤ M / m * (x k - c) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · have : x (k + 1) = c := by
        show x k - f (x k) / f' (x k) = c
        rw [← hk, hc]; simp
      rw [this, sub_self]; positivity
  set r := (x₀ - c) * M / m
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one hmpos]; exact hsmall
  have hbd : ∀ k, x k - c ≤ m / M * r ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => show x₀ - c ≤ _; simp only [pow_zero, pow_one, r]; field_simp; rfl
    | succ k ih =>
      have h0 : 0 ≤ x k - c := by linarith [hge k]
      calc x (k + 1) - c ≤ M / m * (x k - c) ^ 2 := hq k
        _ ≤ M / m * (m / M * r ^ (2 ^ k)) ^ 2 := by gcongr
        _ = m / M * r ^ (2 ^ (k + 1)) := by
          rw [pow_succ 2 k, pow_mul]; field_simp
  refine ⟨hbd, ?_⟩
  have hlim : SeqLim (fun k => m / M * r ^ k) 0 := by
    simpa using seqLim_mul (seqLim_const (m / M)) (lim_pow_small (show |r| < 1 by rwa [abs_of_nonneg hr0]))
  have : SeqLim (fun k => x k - c) 0 := by
    refine seqLim_squeeze 0 (fun k _ => ⟨by linarith [hge k], ?_⟩) (seqLim_const 0) hlim
    refine (hbd k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_two_pow_self).le
  simpa using seqLim_add this (seqLim_const c)

end Newton

/-- **Problem 14(e).** For `f(x) = x² - A`, Newton's method is `xₙ₊₁ = (xₙ + A/xₙ)/2`, and
`xₙ₊₁ - √A = (xₙ - √A)²/(2xₙ)` (the number of correct digits doubles).  With `A = 2`, `x₀ = 1.4`:
`x₁ = 99/70 ≈ 1.4142857`, `x₂ = 19601/13860 ≈ 1.4142136`, `x₃ ≈ 1.4142136`, and `x₂` is already
within `10⁻⁸` of `√2`. -/
theorem problem14_e :
    (∀ A x : ℝ, x ≠ 0 → x - (x ^ 2 - A) / (2 * x) = (x + A / x) / 2) ∧
    (∀ A x : ℝ, 0 ≤ A → x ≠ 0 → (x + A / x) / 2 - Real.sqrt A = (x - Real.sqrt A) ^ 2 / (2 * x)) ∧
    newton (fun x => x ^ 2 - 2) (fun x => 2 * x) 1.4 1 = 99 / 70 ∧
    newton (fun x => x ^ 2 - 2) (fun x => 2 * x) 1.4 2 = 19601 / 13860 ∧
    |(99 / 70 : ℝ) - 1.4142857| < 1e-7 ∧ |(19601 / 13860 : ℝ) - 1.4142136| < 1e-7 ∧
    |newton (fun x => x ^ 2 - 2) (fun x => 2 * x) 1.4 3 - 1.4142136| < 1e-7 ∧
    |(19601 / 13860 : ℝ) - Real.sqrt 2| < 1e-8 := by
  have hx1 : newton (fun x => x ^ 2 - 2) (fun x => 2 * x) 1.4 1 = 99 / 70 := by
    simp only [newton]; norm_num
  have hx2 : newton (fun x => x ^ 2 - 2) (fun x => 2 * x) 1.4 2 = 19601 / 13860 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl]; simp only [newton] at hx1 ⊢; rw [hx1]; norm_num
  refine ⟨fun A x hx => by field_simp; ring, fun A x hA hx => ?_, hx1, hx2, by norm_num [abs_lt],
    by norm_num [abs_lt], ?_, ?_⟩
  · have := Real.sq_sqrt hA
    field_simp; nlinarith [this]
  · rw [show (3 : ℕ) = 2 + 1 from rfl]; simp only [newton] at hx2 ⊢; rw [hx2]; norm_num [abs_lt]
  · have h2 : Real.sqrt 2 < 19601 / 13860 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h3 : (19601 / 13860 : ℝ) - 1e-8 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith

/-! ## Problem 15: Newton's method on four examples

We locate each zero in an interval of length `10⁻³` (the values Newton's method produces are
`0.59877`, `±0.82413`, `0.68233`, `0.65270`).  The trigonometric estimates use the Taylor
bounds below, proved by repeatedly integrating inequalities. -/

/-- If `g(0) = 0` and `g' ≥ 0` on `[0, ∞)`, then `g ≥ 0` on `[0, ∞)`. -/
theorem nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : g 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨c, hc, hv⟩ := exists_hasDerivAt_eq_slope g g' hx (fun y _ => (hg y).continuousAt.continuousWithinAt)
      (fun y _ => hg y)
    rw [h0, sub_zero, sub_zero, eq_div_iff hx.ne'] at hv
    rw [← hv]; exact mul_nonneg (hd c hc.1.le) hx.le
  · rw [h0]

theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := nonneg_of_deriv_nonneg (g := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (g' := fun x => -x + x ^ 3 / 6 + Real.sin x)
    (fun x => by
      have := ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x))
      exact this.congr_deriv (by push_cast; ring))
    (by simp) (fun x hx => by linarith [Real.sin_ge_sub_cube hx]) hx
  linarith [this]

theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := nonneg_of_deriv_nonneg (g := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (g' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (fun x => by
      have := ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x))
      exact this.congr_deriv (by push_cast; ring))
    (by simp) (fun x hx => by linarith [cos_le_taylor4 hx]) hx
  linarith [this]

theorem taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg (g := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (g' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (fun x => by
      have := (Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 4 x).div_const 24)).sub
        ((hasDerivAt_pow 6 x).div_const 720))
      exact this.congr_deriv (by push_cast; ring))
    (by simp) (fun x hx => by linarith [sin_le_taylor5 hx]) hx
  linarith [this]

theorem taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg (g := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (g' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (fun x => by
      have := (Real.hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 120)).sub
        ((hasDerivAt_pow 7 x).div_const 5040))
      exact this.congr_deriv (by push_cast; ring))
    (by simp) (fun x hx => by linarith [taylor6_le_cos hx]) hx
  linarith [this]

/-- **Problem 15(i).** `tan x - cos² x` has a zero in `(0.598, 0.6)` (Newton from `0`: `0.59877…`). -/
theorem problem15_i : ∃ z ∈ Ioo (0.598 : ℝ) 0.6, Real.tan z - Real.cos z ^ 2 = 0 := by
  set g : ℝ → ℝ := fun x => Real.sin x - Real.cos x ^ 3
  have hcont : ContinuousOn g (Icc 0.598 0.6) :=
    (Real.continuous_sin.sub (Real.continuous_cos.pow 3)).continuousOn
  have ha : g 0.598 < 0 := by
    have h1 := sin_le_taylor5 (x := 0.598) (by norm_num)
    have h2 := taylor6_le_cos (x := 0.598) (by norm_num)
    have h3 : (1 - (0.598 : ℝ) ^ 2 / 2 + 0.598 ^ 4 / 24 - 0.598 ^ 6 / 720) ^ 3 ≤ Real.cos 0.598 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h2 3
    simp only [g]; norm_num at h1 h3 ⊢; linarith
  have hb : 0 < g 0.6 := by
    have h1 := taylor7_le_sin (x := 0.6) (by norm_num)
    have h2 := cos_le_taylor4 (x := 0.6) (by norm_num)
    have hc0 : 0 ≤ Real.cos 0.6 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have h3 : Real.cos 0.6 ^ 3 ≤ (1 - (0.6 : ℝ) ^ 2 / 2 + 0.6 ^ 4 / 24) ^ 3 := pow_le_pow_left₀ hc0 h2 3
    simp only [g]; norm_num at h1 h3 ⊢; linarith
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo (by norm_num) hcont ⟨ha, hb⟩
  refine ⟨z, hz, ?_⟩
  have hcz : 0 < Real.cos z := Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_gt_three],
    by linarith [hz.2, Real.pi_gt_three]⟩
  simp only [g] at hgz
  rw [Real.tan_eq_sin_div_cos, div_sub' hcz.ne', div_eq_zero_iff]
  left; linear_combination hgz

/-- **Problem 15(ii).** `cos x - x²` has exactly two zeros, one in `(0.824, 0.825)` and its negative
(Newton: `±0.82413…`). -/
theorem problem15_ii : ∃ z ∈ Ioo (0.824 : ℝ) 0.825, Real.cos z - z ^ 2 = 0 ∧ Real.cos (-z) - (-z) ^ 2 = 0 ∧
    ∀ y, Real.cos y - y ^ 2 = 0 → y = z ∨ y = -z := by
  have hcont : ContinuousOn (fun x : ℝ => Real.cos x - x ^ 2) (Icc 0.824 0.825) := by fun_prop
  have ha : 0 < Real.cos 0.824 - (0.824 : ℝ) ^ 2 := by
    have := taylor6_le_cos (x := 0.824) (by norm_num)
    norm_num at this ⊢; linarith
  have hb : Real.cos 0.825 - (0.825 : ℝ) ^ 2 < 0 := by
    have := cos_le_taylor4 (x := 0.825) (by norm_num)
    norm_num at this ⊢; linarith
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo' (by norm_num) hcont ⟨hb, ha⟩
  simp only at hgz
  refine ⟨z, hz, hgz, by rw [Real.cos_neg]; linear_combination hgz, fun y hy => ?_⟩
  -- `g` is strictly decreasing on `[0, ∞)`, and even
  have hanti : StrictAntiOn (fun x : ℝ => Real.cos x - x ^ 2) (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hd : HasDerivAt (fun x : ℝ => Real.cos x - x ^ 2) (-Real.sin x - 2 * x) x := by
      have := (Real.hasDerivAt_cos x).sub (hasDerivAt_pow 2 x)
      exact this.congr_deriv (by push_cast; ring)
    rw [hd.deriv]
    have : -x ≤ Real.sin x := by
      rcases le_or_gt x 1 with h | h
      · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_gt_three])]
      · linarith [Real.neg_one_le_sin x]
    linarith
  have hz0 : (0 : ℝ) ≤ z := by linarith [hz.1]
  rcases le_total 0 y with h | h
  · left; exact hanti.injOn h hz0 (hy.trans hgz.symm)
  · right
    have : (fun x : ℝ => Real.cos x - x ^ 2) (-y) = (fun x : ℝ => Real.cos x - x ^ 2) z := by
      simp only; rw [Real.cos_neg, neg_sq]; exact hy.trans hgz.symm
    have := hanti.injOn (show -y ∈ Ici (0 : ℝ) by simp only [mem_Ici]; linarith) hz0 this
    linarith

/-- **Problem 15(iii).** `x³ + x - 1` has exactly one zero, and it lies in `(0.682, 0.683)`
(Newton: `0.68233…`). -/
theorem problem15_iii : ∃! z : ℝ, z ^ 3 + z - 1 = 0 ∧ z ∈ Ioo (0.682 : ℝ) 0.683 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 + x - 1) (Icc 0.682 0.683) := by fun_prop
  have h0 : (0 : ℝ) ∈ Ioo ((fun x : ℝ => x ^ 3 + x - 1) 0.682) ((fun x : ℝ => x ^ 3 + x - 1) 0.683) := by
    simp only [mem_Ioo]; norm_num
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo (by norm_num) hcont h0
  refine ⟨z, ⟨hgz, hz⟩, fun y ⟨hy, _⟩ => ?_⟩
  simp only at hgz
  nlinarith [sq_nonneg (y - z), sq_nonneg (y + z), sq_nonneg y, sq_nonneg z]

/-- **Problem 15(iv).** `x³ - 3x² + 1` has exactly one zero in `[0, 1]`, and it lies in
`(0.652, 0.653)` (Newton: `0.65270…`). -/
theorem problem15_iv : ∃ z ∈ Ioo (0.652 : ℝ) 0.653, z ^ 3 - 3 * z ^ 2 + 1 = 0 ∧
    ∀ y ∈ Icc (0 : ℝ) 1, y ^ 3 - 3 * y ^ 2 + 1 = 0 → y = z := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2 + 1) (Icc 0.652 0.653) := by fun_prop
  have h0 : (0 : ℝ) ∈ Ioo ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 + 1) 0.653)
      ((fun x : ℝ => x ^ 3 - 3 * x ^ 2 + 1) 0.652) := by
    simp only [mem_Ioo]; norm_num
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo' (by norm_num) hcont h0
  simp only at hgz
  refine ⟨z, hz, hgz, fun y hy hy0 => ?_⟩
  -- `(y - z)(y² + yz + z² - 3(y + z)) = 0` and the second factor is negative on `[0, 1]`
  have hfac : (y - z) * (y ^ 2 + y * z + z ^ 2 - 3 * (y + z)) = 0 := by linear_combination hy0 - hgz
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    have hz1 := hz.1; have hz2 := hz.2
    nlinarith [hy.1, hy.2, mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]

end Chapter22
end Spivak
