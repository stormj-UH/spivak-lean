/-
# Spivak, *Calculus*, Chapter 23: Problems 1–10

Problems 1–4 (convergence tests on concrete series, `∑ aⁿn!/nⁿ`, `∑ 1/(log n)^{log n}`,
`∑ 1/n^{1+1/n}`), 5 (decimal expansions), 6 (the Leibniz error estimate), 7 (the root test, its
delicate and `lim sup` forms, and the example), 8 (a divergent Cauchy product), 9 and 10 (Cesàro
summability).  Notions are those of `Chapter23`: `IsSummable`, `SumsTo`, `ssum`, `psum`
(sequences indexed from `1`), `AbsSummable`, Spivak's `SeqLim`, `Chapter13.integral` and
`ApproachesAtTop`.  A series `∑_{n=2}^∞ f n` is written `IsSummable (fun m => f (m + 1))`.
-/
import SpivakCalculus.Chapter23

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter23

open Set Filter Topology Chapter05 Chapter22 Real

/-! ## Problem 1: convergence or divergence of twenty series

Convention: a series `∑_{n=2}^∞ f n` is written `IsSummable (fun m => f (m + 1))`
(the `m`-th term, `m ≥ 1`, is `f (m+1)`).  Proofs transport Mathlib's `Summable` through
the bridge lemmas `p1_iff_summable` / `p1_of_summable`. -/

/-! ## Bridges -/

/-- A nonnegative series is summable (Spivak) iff Mathlib's `Summable` holds for its terms
`a 1, a 2, …`. -/
theorem p1_iff_summable {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) :
    IsSummable a ↔ Summable (fun i => a (i + 1)) := by
  rw [boundedness_criterion ha]
  constructor
  · rintro ⟨M, hM⟩
    exact summable_of_sum_range_le (c := M) (fun i => ha _ (by omega))
      (fun n => by rw [← psum_eq_range]; exact hM n)
  · intro h
    refine ⟨∑' i, a (i + 1), fun n => ?_⟩
    rw [psum_eq_range]
    exact h.sum_le_tsum _ (fun i _ => ha _ (by omega))

theorem p1_of_summable {a : ℕ → ℝ} (h : Summable (fun i => a (i + 1))) : IsSummable a :=
  (sumsTo_of_hasSum h.hasSum).isSummable

/-- If `|aₙ| ≤ bₙ` for `n ≥ 1` and `∑ b` converges (Mathlib), then `∑ a` converges absolutely. -/
theorem p1_abs_of_le {a : ℕ → ℝ} {b : ℕ → ℝ} (hab : ∀ n ≥ 1, |a n| ≤ b n)
    (hb : Summable (fun i => b (i + 1))) : AbsSummable a :=
  p1_of_summable (hb.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => hab _ (by omega)))

/-- `∑_{m ≥ 1} c/(m + k)` diverges for `c > 0`. -/
theorem p1_harm_shift_diverges {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ¬ IsSummable (fun m => c / ((m : ℝ) + k)) := by
  intro h
  apply harmonic_not_summable
  have h2 := (h.const_mul (1 / c))
  have h3 : IsSummable (fun m => 1 / ((m + k : ℕ) : ℝ)) := by
    refine (isSummable_congr fun n hn => ?_).mp h2
    push_cast; field_simp
  exact (isSummable_shift_iff (a := fun n => 1 / (n : ℝ)) k).mp h3

/-- Divergence by comparison with `c/(m+k)`, eventually. -/
theorem p1_diverges_of_ge {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (k N : ℕ)
    (h : ∀ n, N < n → c / ((n : ℝ) + k) ≤ a n) : ¬ IsSummable a :=
  comparison_diverges N (fun n hn => by positivity) h (p1_harm_shift_diverges hc k)

/-- If `0 ≤ bₙ ≤ 1/n` for `n ≥ 1` then `bₙ → 0`. -/
theorem p1_seqLim_zero {b : ℕ → ℝ} (h : ∀ n ≥ 1, 0 ≤ b n ∧ b n ≤ 1 / (n : ℝ)) : SeqLim b 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := lim_inv_nat ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  obtain ⟨h2, h3⟩ := h n (by omega)
  simp only [sub_zero] at h1 ⊢
  rw [abs_of_nonneg h2]
  rw [abs_of_nonneg (by positivity)] at h1
  linarith

/-! ## Problem 1 -/

/-- **Problem 1 (i).** `∑ sin(nθ)/n²` converges (absolutely), for every `θ`,
since `|sin(nθ)/n²| ≤ 1/n²`. -/
theorem problem1_i (θ : ℝ) :
    AbsSummable (fun n => Real.sin (n * θ) / (n : ℝ) ^ 2) ∧
      IsSummable (fun n => Real.sin (n * θ) / (n : ℝ) ^ 2) := by
  have hs : Summable (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have h : AbsSummable (fun n => Real.sin (n * θ) / (n : ℝ) ^ 2) := by
    refine p1_abs_of_le (b := fun n => 1 / (n : ℝ) ^ 2) (fun n hn => ?_) hs
    have hn2 : (0:ℝ) ≤ (n:ℝ)^2 := by positivity
    rw [abs_div, abs_of_nonneg hn2]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hn2
  exact ⟨h, theorem5 h⟩

/-- **Problem 1 (ii).** `1 - 1/3 + 1/5 - 1/7 + ⋯ = ∑ (-1)^{n+1}/(2n-1)` converges
(Leibniz's Theorem). -/
theorem problem1_ii : IsSummable (fun n => (-1 : ℝ) ^ (n + 1) / (2 * n - 1)) := by
  have h := theorem6' (a := fun n => 1 / (2 * (n : ℝ) - 1)) (fun n hn => ?_) (fun n hn => ?_)
    (p1_seqLim_zero fun n hn => ⟨?_, ?_⟩)
  · refine (isSummable_congr fun n hn => ?_).mp h
    simp only [alt]; ring
  all_goals have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  · apply one_div_le_one_div_of_le (by linarith); push_cast; linarith
  · apply le_of_lt; apply one_div_pos.mpr; linarith
  · apply le_of_lt; apply one_div_pos.mpr; linarith
  · apply one_div_le_one_div_of_le (by linarith); linarith

/-- The sequence `1, -1/2, 2/3, -1/3, 2/4, -1/4, …` of Problem 1 (iii):
`a_{2k-1} = 2/(k+1)`, `a_{2k} = -1/(k+1)`. -/
noncomputable def p1_iii_seq (n : ℕ) : ℝ :=
  if Even n then -1 / ((n : ℝ) / 2 + 1) else 2 / (((n : ℝ) + 1) / 2 + 1)

theorem p1_iii_psum (k : ℕ) :
    psum p1_iii_seq (2 * k) = psum (fun n => 1 / (n : ℝ)) (k + 1) - 1 := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    have ho : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
    have he : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, psum_succ, psum_succ, ih,
      show k + 1 + 1 = (k + 1) + 1 from rfl, psum_succ (fun n => 1 / (n : ℝ)) (k + 1)]
    simp only [p1_iii_seq, ho, he, if_false, if_true, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    push_cast
    field_simp
    ring

/-- **Problem 1 (iii).** `1 - 1/2 + 2/3 - 1/3 + 2/4 - 1/4 + 2/5 - 1/5 + ⋯` diverges: the sum
of the first `2k` terms is `1/2 + 1/3 + ⋯ + 1/(k+1)`. (Leibniz's Theorem does not apply
since the terms do not decrease in absolute value.) -/
theorem problem1_iii : ¬ IsSummable p1_iii_seq := by
  rintro ⟨l, hl⟩
  obtain ⟨M, hM⟩ := seqLim_bdd hl
  apply harmonic_not_summable
  refine (boundedness_criterion fun n hn => by positivity).mpr ⟨M + 1, fun n => ?_⟩
  rcases n with _ | k
  · simp [psum]; linarith [(abs_nonneg _).trans (hM 0)]
  · have := p1_iii_psum k
    have := (le_abs_self _).trans (hM (2 * k))
    linarith

/-- **Problem 1 (iv).** `∑ (-1)ⁿ (log n)/n` converges: from `n = 3` on, `(log n)/n` decreases
to `0` (Leibniz's Theorem applied to the shifted series). -/
theorem problem1_iv : IsSummable (fun n => (-1 : ℝ) ^ n * Real.log n / n) := by
  rw [← isSummable_shift_iff 2]
  set b : ℕ → ℝ := fun m => Real.log ((m : ℝ) + 2) / ((m : ℝ) + 2) with hb
  have hlim : SeqLim b 0 := by
    rw [seqLim_iff_tendsto]
    have h1 := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2:ℝ))))
    refine h1.congr fun m => ?_
    simp [hb]
  have h := theorem6' (a := b) (fun n hn => ?_) (fun n hn => ?_) hlim
  · refine (isSummable_congr fun n hn => ?_).mp h.neg
    simp only [alt, hb]; push_cast; ring
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he : Real.exp 1 ≤ (n:ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simp only [hb]
    exact Real.log_div_self_antitoneOn (show Real.exp 1 ≤ (n:ℝ) + 2 from he)
      (show Real.exp 1 ≤ ((n + 1 : ℕ) : ℝ) + 2 by push_cast; linarith) (by push_cast; linarith)
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [hb]
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

/-- `y^{1/3} ≤ x` when `0 ≤ y ≤ x³`. -/
theorem p1_cbrt_le {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (h : y ≤ x ^ 3) : y ^ ((1 : ℝ) / 3) ≤ x := by
  have h1 : y ^ ((1 : ℝ) / 3) ≤ (x ^ 3) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hy h (by norm_num)
  have h2 : (x ^ 3) ^ ((1 : ℝ) / 3) = x := by
    rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hx (by norm_num)
  linarith

/-- **Problem 1 (v).** `∑_{n=2}^∞ 1/∛(n² - 1)` diverges, since `∛(n²-1) ≤ n`.
(Series from `n = 2`: the `m`-th term is `f (m+1)`.) -/
theorem problem1_v :
    ¬ IsSummable (fun m : ℕ => 1 / ((((m + 1 : ℕ) : ℝ) ^ 2 - 1) ^ ((1 : ℝ) / 3))) := by
  refine p1_diverges_of_ge (c := 1) one_pos 1 0 (fun n hn => ?_)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have hpos : 0 < ((n:ℝ) + 1) ^ 2 - 1 := by nlinarith
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos _)
  exact p1_cbrt_le hpos.le (by linarith) (by nlinarith)

/-- **Problem 1 (vi).** `∑ 1/∛(n² + 1)` diverges, since `∛(n²+1) ≤ 2n`. -/
theorem problem1_vi : ¬ IsSummable (fun n : ℕ => 1 / (((n : ℝ) ^ 2 + 1) ^ ((1 : ℝ) / 3))) := by
  refine p1_diverges_of_ge (c := 1 / 2) (by norm_num) 0 0 (fun n hn => ?_)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ 2 + 1 := by positivity
  have := p1_cbrt_le hpos.le (x := 2 * n) (by linarith) (by nlinarith)
  rw [Nat.cast_zero, add_zero, div_div, one_div_le_one_div (by positivity) (Real.rpow_pos_of_pos hpos _)]
  linarith

/-- **Problem 1 (vii).** `∑ n²/n!` converges (the ratio `(n+1)/n² → 0`; here we compare with
`∑ 4ⁿ/n!`, using `n² ≤ 4ⁿ`). -/
theorem problem1_vii : IsSummable (fun n : ℕ => (n : ℝ) ^ 2 / n.factorial) := by
  rw [p1_iff_summable (fun n hn => by positivity)]
  refine ((summable_nat_add_iff (f := fun n : ℕ => (4 : ℝ) ^ n / n.factorial) 1).mpr
    (Real.summable_pow_div_factorial 4)).of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ (i + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc ((i + 1 : ℕ) : ℝ) ^ 2 ≤ (2 ^ (i + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ (i + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- `1 ≤ log x` for `x ≥ 3`. -/
theorem p1_one_le_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) this

/-- **Problem 1 (viii).** `∑ (log n)/n` diverges, since `(log n)/n ≥ 1/n` for `n ≥ 3`. -/
theorem problem1_viii : ¬ IsSummable (fun n : ℕ => Real.log n / n) := by
  refine p1_diverges_of_ge (c := 1) one_pos 0 2 (fun n hn => ?_)
  have h1 : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_zero, add_zero]
  exact div_le_div_of_nonneg_right (p1_one_le_log h1) (by linarith)

/-- **Problem 1 (ix).** `∑_{n=2}^∞ 1/log n` diverges, since `log n < n`.
(Series from `n = 2`.) -/
theorem problem1_ix : ¬ IsSummable (fun m : ℕ => 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
  refine p1_diverges_of_ge (c := 1) one_pos 0 0 (fun n hn => ?_)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < n + 1 by linarith)
  have hp : 0 < Real.log ((n:ℝ) + 1) := Real.log_pos (by linarith)
  rw [add_zero]
  exact one_div_le_one_div_of_le hp (by linarith)

/-- **Problem 1 (x).** For every `k`, `∑_{n=2}^∞ 1/(log n)^k` diverges, since
`(log n)^k ≤ n` for large `n`. (Series from `n = 2`.) -/
theorem problem1_x (k : ℕ) :
    ¬ IsSummable (fun m : ℕ => 1 / Real.log ((m + 1 : ℕ) : ℝ) ^ k) := by
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((Real.isLittleO_pow_log_id_atTop (n := k)).bound one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine p1_diverges_of_ge (c := 1) one_pos 1 N (fun n hn => ?_)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := hN (n + 1) (by omega)
  simp only [Real.norm_eq_abs, id, one_mul] at h
  push_cast at h ⊢
  have hp : 0 < Real.log ((n:ℝ) + 1) := Real.log_pos (by linarith)
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)] at h
  exact one_div_le_one_div_of_le (by positivity) ((le_abs_self _).trans h)

/-- `2 ≤ log x` for `x ≥ 8`. -/
theorem p1_two_le_log {x : ℝ} (hx : 8 ≤ x) : 2 ≤ Real.log x := by
  have : Real.exp 2 ≤ x := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  calc (2:ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) this

/-- **Problem 1 (xi).** `∑_{n=2}^∞ 1/(log n)ⁿ` converges, since `1/(log n)ⁿ ≤ 1/2ⁿ` for `n ≥ 8`.
(Series from `n = 2`.) -/
theorem problem1_xi :
    IsSummable (fun m : ℕ => 1 / Real.log ((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
  refine comparison_eventually 6 (fun n hn => ?_) (fun n hn => ?_)
    (geometric' (r := 1 / 2) (by norm_num [abs_of_pos])).isSummable
  · have h1 : (7:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
    positivity
  · have h7 : (7:ℝ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
    have h1 : (8:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 := p1_two_le_log h1
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    calc (2:ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _

/-- **Problem 1 (xii).** `∑_{n=2}^∞ (-1)ⁿ/(log n)ⁿ` converges (absolutely, by (xi)).
(Series from `n = 2`.) -/
theorem problem1_xii :
    IsSummable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) / Real.log ((m + 1 : ℕ) : ℝ) ^ (m + 1)) := by
  refine theorem5 ((isSummable_congr fun n hn => ?_).mp problem1_xi)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  rw [abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hp]

/-- **Problem 1 (xiii).** `∑ n²/(n³+1)` diverges, since `n²/(n³+1) ≥ 1/(2n)`. -/
theorem problem1_xiii : ¬ IsSummable (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) ^ 3 + 1)) := by
  refine p1_diverges_of_ge (c := 1 / 2) (by norm_num) 0 0 (fun n hn => ?_)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_zero, add_zero, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by norm_num) h1 3, sq_nonneg (n:ℝ)]

/-- **Problem 1 (xiv).** `∑ sin(1/n)` diverges, since `sin(1/n) ≥ (2/π)(1/n) ≥ 1/(2n)`. -/
theorem problem1_xiv : ¬ IsSummable (fun n : ℕ => Real.sin (1 / (n : ℝ))) := by
  refine p1_diverges_of_ge (c := 1 / 2) (by norm_num) 0 0 (fun n hn => ?_)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  have h := Real.mul_le_sin hx0 (by linarith [Real.pi_gt_three])
  have h2 : 1 / 2 * (1 / (n : ℝ)) ≤ 2 / π * (1 / (n : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hx0
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
  rw [Nat.cast_zero, add_zero, show (1:ℝ) / 2 / n = 1 / 2 * (1 / n) by ring]
  linarith

/-- `∑ 1/n²` converges. -/
theorem p1_inv_sq : IsSummable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  p1_of_summable ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num)))

/-- **Problem 1 (xvii).** `∑_{n=2}^∞ 1/(n² log n)` converges, since the terms are `≤ 1/n²`
for `n ≥ 3`. (Series from `n = 2`.) -/
theorem problem1_xvii :
    IsSummable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.log ((m + 1 : ℕ) : ℝ))) := by
  refine comparison_eventually 1 (fun n hn => ?_) (fun n hn => ?_)
    ((isSummable_shift_iff 1).mpr p1_inv_sq)
  all_goals have h1 : (3:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              push_cast; linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
  all_goals have h2 := p1_one_le_log h1
  · have : (0:ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) := by positivity
    positivity
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]

/-! ## Problem 1 (xv), (xvi), (xviii)–(xx); Problems 2, 3, 4 -/

/-- A series `∑_{n=2}^∞ g n` (written `fun m => g (m + 1)`) with nonnegative terms is summable iff
Mathlib's `Summable g`. -/
theorem q1_from2_iff {g : ℕ → ℝ} (hg : ∀ n ≥ 2, 0 ≤ g n) :
    IsSummable (fun m => g (m + 1)) ↔ Summable g := by
  rw [p1_iff_summable (fun n hn => hg _ (by omega))]
  exact summable_nat_add_iff (f := g) 2

theorem q1_log_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n

theorem q1_log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem q1_nlogn_mono {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * Real.log k ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
  have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) h1
  have := q1_log_pos hk
  exact mul_le_mul h1 h2 this.le (by positivity)

/-- **Problem 1 (xv).** `∑_{n=2}^∞ 1/(n log n)` diverges. (Series from `n = 2`; proved by
condensation: `2ᵏ · 1/(2ᵏ log 2ᵏ) = 1/(k log 2)`.) -/
theorem problem1_xv :
    ¬ IsSummable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) := by
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; have := q1_log_nonneg n; positivity
  show ¬ IsSummable (fun m => g (m + 1))
  rw [q1_from2_iff (fun n _ => hg0 n)]
  rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall hg0)]
  · intro hs
    have h2 : Summable (fun k : ℕ => 1 / (k : ℝ)) := by
      refine (hs.mul_left (Real.log 2)).congr fun k => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hg]
      · simp only [hg]
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
        push_cast
        rw [Real.log_pow]
        field_simp
    exact Real.not_summable_one_div_natCast h2
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [hg]
    have := q1_log_pos hk
    exact one_div_le_one_div_of_le (by positivity) (q1_nlogn_mono hk)

/-- **Problem 1 (xvi).** `∑_{n=2}^∞ 1/(n (log n)²)` converges. (Series from `n = 2`; by
condensation: `2ᵏ · 1/(2ᵏ (log 2ᵏ)²) = 1/(k² (log 2)²)`.) -/
theorem problem1_xvi :
    IsSummable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n ^ 2) with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; positivity
  show IsSummable (fun m => g (m + 1))
  rw [q1_from2_iff (fun n _ => hg0 n)]
  rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall hg0)]
  · have h2 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine (h2.mul_left (1 / Real.log 2 ^ 2)).congr fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hg]
    · simp only [hg]
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      push_cast
      rw [Real.log_pow]
      field_simp
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [hg]
    have h0 := q1_log_pos hk
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) h1
    apply one_div_le_one_div_of_le (by positivity)
    have : Real.log k ^ 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ h0.le h2 2
    exact mul_le_mul h1 this (by positivity) (by positivity)

/-- The terms `aⁿ n!/nⁿ` of Problems 1 (xviii)–(xx) and 2. -/
noncomputable def q1_b (a : ℝ) (n : ℕ) : ℝ := a ^ n * (n.factorial : ℝ) / (n : ℝ) ^ n

theorem q1_b_pos {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : 0 < q1_b a n := by
  unfold q1_b
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem q1_b_ratio {a : ℝ} (n : ℕ) (hn : 1 ≤ n) :
    q1_b a (n + 1) / q1_b a n = a / (1 + 1 / (n : ℝ)) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_ne a 0 with rfl | ha
  · simp [q1_b]
  unfold q1_b
  rw [show (1 + 1 / (n : ℝ)) = ((n : ℝ) + 1) / n by field_simp, div_pow, Nat.factorial_succ]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  push_cast
  field_simp
  ring

/-- `aₙ₊₁/aₙ → a/e` for `aₙ = aⁿ n!/nⁿ`, since `aₙ₊₁/aₙ = a/(1 + 1/n)ⁿ`. -/
theorem q1_ratio_lim (a : ℝ) : SeqLim (fun n => q1_b a (n + 1) / q1_b a n) (a / Real.exp 1) := by
  rw [seqLim_iff_tendsto]
  have h2 : Tendsto (fun n : ℕ => a / (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (a / Real.exp 1)) :=
    tendsto_const_nhds.div (tendsto_one_add_div_pow_exp 1) (Real.exp_pos 1).ne'
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (q1_b_ratio n hn).symm

theorem q1_e_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
theorem q1_e_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- **Problem 1 (xviii).** `∑ n!/nⁿ` converges (ratio test: the ratios tend to `1/e < 1`). -/
theorem problem1_xviii : IsSummable (fun n : ℕ => (n.factorial : ℝ) / (n : ℝ) ^ n) := by
  have := theorem3 (fun n hn => q1_b_pos one_pos n hn) (q1_ratio_lim 1)
    (by rw [div_lt_one (Real.exp_pos 1)]; linarith [q1_e_gt])
  refine (isSummable_congr fun n _ => ?_).mp this
  simp [q1_b]

/-- **Problem 1 (xix).** `∑ 2ⁿ n!/nⁿ` converges (ratio test: the ratios tend to `2/e < 1`). -/
theorem problem1_xix : IsSummable (fun n : ℕ => 2 ^ n * (n.factorial : ℝ) / (n : ℝ) ^ n) :=
  theorem3 (fun n hn => q1_b_pos two_pos n hn) (q1_ratio_lim 2)
    (by rw [div_lt_one (Real.exp_pos 1)]; linarith [q1_e_gt])

/-- **Problem 1 (xx).** `∑ 3ⁿ n!/nⁿ` diverges (ratio test: the ratios tend to `3/e > 1`). -/
theorem problem1_xx : ¬ IsSummable (fun n : ℕ => 3 ^ n * (n.factorial : ℝ) / (n : ℝ) ^ n) :=
  (theorem3_diverges (fun n hn => q1_b_pos (by norm_num : (0:ℝ) < 3) n hn) (q1_ratio_lim 3)
    (by rw [one_lt_div (Real.exp_pos 1)]; linarith [q1_e_lt])).2

/-- Problem 22-13: `(1 + 1/n)ⁿ < e` for `n ≥ 1`. -/
theorem q1_pow_lt_e (n : ℕ) (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < Real.exp 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.add_one_lt_exp (x := 1 / (n : ℝ)) (by positivity)
  have h2 : (1 + 1 / (n : ℝ)) ^ n < Real.exp (1 / n) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  rwa [← Real.exp_nat_mul, show (n : ℝ) * (1 / n) = 1 by field_simp] at h2

/-- Problem 22-13: `e < (1 + 1/n)ⁿ⁺¹` for `n ≥ 1`. -/
theorem q1_e_lt_pow (n : ℕ) (hn : 1 ≤ n) : Real.exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.add_one_lt_exp (x := -1 / ((n : ℝ) + 1)) (by
    have : (0:ℝ) < (n : ℝ) + 1 := by linarith
    exact div_ne_zero (by norm_num) this.ne')
  have e1 : -1 / ((n : ℝ) + 1) + 1 = (1 + 1 / (n : ℝ))⁻¹ := by field_simp; ring
  rw [e1] at h
  have h2 : ((1 + 1 / (n : ℝ))⁻¹) ^ (n + 1) < Real.exp (-1 / ((n : ℝ) + 1)) ^ (n + 1) :=
    pow_lt_pow_left₀ h (by positivity) (by omega)
  rw [← Real.exp_nat_mul, show ((n + 1 : ℕ) : ℝ) * (-1 / ((n : ℝ) + 1)) = -1 by
    push_cast; field_simp, inv_pow, Real.exp_neg] at h2
  have hp : 0 < (1 + 1 / (n : ℝ)) ^ (n + 1) := by positivity
  exact (inv_lt_inv₀ hp (Real.exp_pos 1)).mp h2

/-- **Problem 2 (a).** For `a > 0`, `∑ aⁿ n!/nⁿ` converges iff `a < e`. For `a ≠ e` this is the ratio
test (ratios `→ a/e`); for `a = e` the ratios `e/(1 + 1/n)ⁿ` are `> 1` by Problem 22-13, so the
terms increase and do not tend to `0`. -/
theorem problem2_a (a : ℝ) (ha : 0 < a) :
    IsSummable (fun n : ℕ => a ^ n * (n.factorial : ℝ) / (n : ℝ) ^ n) ↔ a < Real.exp 1 := by
  show IsSummable (q1_b a) ↔ _
  rcases lt_trichotomy a (Real.exp 1) with h | rfl | h
  · simp only [h, iff_true]
    exact theorem3 (fun n hn => q1_b_pos ha n hn) (q1_ratio_lim a)
      (by rw [div_lt_one (Real.exp_pos 1)]; exact h)
  · simp only [lt_irrefl, iff_false]
    intro hs
    have hinc : ∀ n ≥ 1, q1_b (Real.exp 1) n < q1_b (Real.exp 1) (n + 1) := by
      intro n hn
      have hr := q1_b_ratio (a := Real.exp 1) n hn
      have hpos := q1_b_pos (Real.exp_pos 1) n hn
      have hp : 0 < (1 + 1 / (n : ℝ)) ^ n := by
        have : (0:ℝ) < n := by exact_mod_cast hn
        positivity
      have h1 : 1 < Real.exp 1 / (1 + 1 / (n : ℝ)) ^ n := by
        rw [one_lt_div hp]; exact q1_pow_lt_e n hn
      rw [← hr, one_lt_div hpos] at h1
      exact h1
    have hge : ∀ n ≥ 1, q1_b (Real.exp 1) 1 ≤ q1_b (Real.exp 1) n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (hinc n hn).le
    have h1 : q1_b (Real.exp 1) 1 = Real.exp 1 := by simp [q1_b]
    obtain ⟨N, hN⟩ := vanishing hs 1 one_pos
    have := hN (N + 1) (by omega)
    have h2 := hge (N + 1) (by omega)
    rw [h1] at h2
    rw [sub_zero, abs_of_pos (by linarith [Real.exp_pos 1])] at this
    linarith [q1_e_gt]
  · simp only [not_lt.mpr h.le, iff_false]
    exact (theorem3_diverges (fun n hn => q1_b_pos ha n hn) (q1_ratio_lim a)
      (by rw [one_lt_div (Real.exp_pos 1)]; exact h)).2

/-- **Problem 2 (b).** For `a > 0`, `∑ nⁿ/(aⁿ n!)` converges iff `a > e`. For `a ≠ e` this is the
ratio test (ratios `(1 + 1/n)ⁿ/a → e/a`); for `a = e`, Problem 22-13 (`e < (1 + 1/n)ⁿ⁺¹`) gives
ratios `> n/(n+1)`, so `n·cₙ` increases, `cₙ ≥ c₁/n`, and the series diverges by comparison with
`∑ 1/n`. -/
theorem problem2_b (a : ℝ) (ha : 0 < a) :
    IsSummable (fun n : ℕ => (n : ℝ) ^ n / (a ^ n * (n.factorial : ℝ))) ↔ Real.exp 1 < a := by
  have hc : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ n / (a ^ n * (n.factorial : ℝ)) = 1 / q1_b a n := by
    intro n hn; simp [q1_b]
  have hcpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ n / (a ^ n * (n.factorial : ℝ)) := fun n hn => by
    rw [hc n hn]; exact one_div_pos.mpr (q1_b_pos ha n hn)
  set c : ℕ → ℝ := fun n => (n : ℝ) ^ n / (a ^ n * (n.factorial : ℝ)) with hcdef
  have hratio : ∀ n ≥ 1, c (n + 1) / c n = (1 + 1 / (n : ℝ)) ^ n / a := by
    intro n hn
    have hx := q1_b_pos ha n hn
    have hy := q1_b_pos ha (n + 1) (by omega)
    have hq := q1_b_ratio (a := a) n hn
    have e1 : c n = 1 / q1_b a n := hc n hn
    have e2 : c (n + 1) = 1 / q1_b a (n + 1) := hc (n + 1) (by omega)
    rw [e1, e2]
    calc 1 / q1_b a (n + 1) / (1 / q1_b a n) = 1 / (q1_b a (n + 1) / q1_b a n) := by
          field_simp
      _ = _ := by rw [hq, one_div_div]
  have hlim : SeqLim (fun n => c (n + 1) / c n) (Real.exp 1 / a) := by
    rw [seqLim_iff_tendsto]
    have h2 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n / a) atTop (𝓝 (Real.exp 1 / a)) :=
      (tendsto_one_add_div_pow_exp 1).div_const a
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hratio n hn).symm
  show IsSummable c ↔ _
  rcases lt_trichotomy a (Real.exp 1) with h | rfl | h
  · simp only [not_lt.mpr h.le, iff_false]
    exact (theorem3_diverges hcpos hlim (by rw [one_lt_div ha]; exact h)).2
  · simp only [lt_irrefl, iff_false]
    have hmono : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * c n < ((n + 1 : ℕ) : ℝ) * c (n + 1) := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hr := hratio n hn
      have hcn : 0 < c n := hcpos n hn
      have he := q1_e_lt_pow n hn
      have hp : 0 < (1 + 1 / (n : ℝ)) ^ n := by positivity
      rw [pow_succ] at he
      have h1 : c (n + 1) = c n * ((1 + 1 / (n : ℝ)) ^ n / Real.exp 1) := by
        rw [← hr]; field_simp
      rw [h1]
      have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) * ((1 + 1 / (n : ℝ)) ^ n / Real.exp 1) := by
        rw [mul_div_assoc', lt_div_iff₀ (Real.exp_pos 1)]
        have e : ((n + 1 : ℕ) : ℝ) = n * (1 + 1 / (n : ℝ)) := by push_cast; field_simp
        rw [e]
        nlinarith
      nlinarith
    have hge : ∀ n : ℕ, 1 ≤ n → c 1 ≤ (n : ℝ) * c n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih => exact ih.trans (hmono n hn).le
    have hc1 : c 1 = 1 / Real.exp 1 := by simp [hcdef]
    refine p1_diverges_of_ge (c := 1 / Real.exp 1) (by positivity) 0 0 fun n hn => ?_
    have := hge n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hc1] at this
    rw [Nat.cast_zero, add_zero, div_le_iff₀ hn']
    linarith
  · simp only [h, iff_true]
    exact theorem3 hcpos hlim (by rw [div_lt_one ha]; exact h)

/-! ### Problem 3 -/

/-- For `y ≥ 0`, `eʸ/yʸ = exp(y - y log y)` (at `y = 0` both sides are `1`, with `0⁰ = 1`). -/
theorem problem3_integrand {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (y - y * Real.log y) = Real.exp y / y ^ y := by
  rcases hy.lt_or_eq with hy | rfl
  · rw [Real.rpow_def_of_pos hy, Real.exp_sub, mul_comm]
  · simp

/-- **Problem 3 (a).** `∫₀^∞ eʸ/yʸ dy` exists (the integrand is written `exp(y - y log y)`, which
equals `eʸ/yʸ` for `y ≥ 0` by `problem3_integrand`). The integrand is `≤ e^{-y}` for `y ≥ e²`. -/
theorem problem3_a :
    ∃ L, ApproachesAtTop (fun A => Chapter13.integral (fun y => Real.exp (y - y * Real.log y)) 0 A) L := by
  set g : ℝ → ℝ := fun y => Real.exp (y - y * Real.log y) with hg
  have hc : Continuous g := (continuous_id.sub Real.continuous_mul_log).rexp
  have h1 : MeasureTheory.IntegrableOn g (Ioc 0 (Real.exp 2)) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : MeasureTheory.IntegrableOn g (Ioi (Real.exp 2)) := by
    refine MeasureTheory.Integrable.mono' (integrableOn_exp_neg_Ioi _) hc.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
    have hy0 : 0 < y := lt_trans (Real.exp_pos 2) hy
    have hl : 2 < Real.log y := (Real.lt_log_iff_exp_lt hy0).mpr hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint : MeasureTheory.IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (Real.exp_pos 2).le]; exact h1.union h2
  have := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine ⟨_, approachesAtTop_iff_tendsto.mpr (this.congr' (Eventually.of_forall fun A => ?_))⟩
  exact (integral_eq_of_continuous hc 0 A).symm

/-- **Problem 3 (b).** `∑_{n=2}^∞ 1/(log n)^{log n}` converges. (Series from `n = 2`.) Proof by
comparison: `(log n)^{log n} = n^{log log n} ≥ n²` once `log log n ≥ 2`, i.e. `n ≥ e^{e²}`. -/
theorem problem3_b :
    IsSummable (fun m : ℕ => 1 / Real.log ((m + 1 : ℕ) : ℝ) ^ Real.log ((m + 1 : ℕ) : ℝ)) := by
  set N := ⌈Real.exp (Real.exp 2)⌉₊
  have hsq : IsSummable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    (isSummable_shift_iff (a := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr p1_inv_sq
  refine comparison_eventually N (fun n hn => ?_) (fun n hn => ?_) hsq
  all_goals
    have hx : Real.exp (Real.exp 2) ≤ ((n + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show N ≤ n + 1 by omega))
    have hx0 : 0 < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx
    have hL : Real.exp 2 ≤ Real.log ((n + 1 : ℕ) : ℝ) := (Real.le_log_iff_exp_le hx0).mpr hx
    have hL0 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL
  · positivity
  · apply one_div_le_one_div_of_le (by positivity)
    set x := ((n + 1 : ℕ) : ℝ)
    set L := Real.log x
    have hLL : 2 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hL
    rw [Real.rpow_def_of_pos hL0]
    have : x ^ 2 = Real.exp (2 * L) := by
      rw [show (2 : ℝ) * L = L + L by ring, Real.exp_add, Real.exp_log hx0]; ring
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Problem 3 (c).** `∑_{n=2}^∞ 1/(log n)^{log (log n)}` diverges. (Series from `n = 2`.) Proof by
comparison: `(log n)^{log log n} = e^{(log log n)²} ≤ e^{log n} = n` once `(log log n)² ≤ log n`,
which holds for `log n ≥ 256` (from `log t ≤ 4 t^{1/4}`). -/
theorem problem3_c :
    ¬ IsSummable (fun m : ℕ =>
      1 / Real.log ((m + 1 : ℕ) : ℝ) ^ Real.log (Real.log ((m + 1 : ℕ) : ℝ))) := by
  set N := ⌈Real.exp 256⌉₊
  refine p1_diverges_of_ge (c := 1) one_pos 1 N fun n hn => ?_
  have hx : Real.exp 256 ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show N ≤ n + 1 by omega))
  have hx0 : 0 < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx
  set x := ((n + 1 : ℕ) : ℝ) with hxdef
  have hL : 256 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hLL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hle := Real.log_le_rpow_div hL0.le (show (0:ℝ) < 1 / 4 by norm_num)
  set s := L ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  have hs4 : s ^ 4 = L := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hkey : Real.log L ^ 2 ≤ L := by
    have h1 : Real.log L ≤ 4 * s := by rw [div_eq_mul_inv] at hle; norm_num at hle; linarith
    have h2 : 16 ≤ s ^ 2 := by nlinarith [sq_nonneg (s ^ 2)]
    nlinarith
  have hpow : L ^ Real.log L ≤ x := by
    rw [Real.rpow_def_of_pos hL0]
    calc Real.exp (Real.log L * Real.log L) ≤ Real.exp L := Real.exp_le_exp.mpr (by nlinarith)
      _ = x := Real.exp_log hx0
  have hp : 0 < L ^ Real.log L := Real.rpow_pos_of_pos hL0 _
  rw [show (n : ℝ) + ((1 : ℕ) : ℝ) = x by rw [hxdef]; push_cast; ring]
  exact one_div_le_one_div_of_le hp hpow

/-! ### Problem 4 -/

/-- **Problem 4.** `∑ 1/n^{1+1/n}` diverges: `n^{1/n} ≤ 2` (as `n ≤ 2ⁿ`), so the terms are
`≥ 1/(2n)`. -/
theorem problem4 : ¬ IsSummable (fun n : ℕ => 1 / (n : ℝ) ^ (1 + 1 / (n : ℝ))) := by
  refine p1_diverges_of_ge (c := 1 / 2) (by norm_num) 0 0 fun n hn => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ^ (1 / (n : ℝ)) ≤ 2 := by
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (n : ℝ) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hn'.le h1 (by positivity)
      _ = 2 := by rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
  have hp : 0 < (n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hn' _
  rw [Real.rpow_add hn', Real.rpow_one, Nat.cast_zero, add_zero]
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

/-! # Chapter 23, Problems 5–10

Decimal expansions (Problem 5), the error estimate for Leibniz's theorem (Problem 6), the root
test and its variants (Problem 7), the Cauchy product of `∑ (-1)ⁿ/√n` with itself (Problem 8),
Cesàro summability (Problems 9, 10).

Decimal digits are natural numbers `a : ℕ → ℕ` with `aₙ ≤ 9` (`n ≥ 1`), and `0.a₁a₂a₃…` is the
series `∑_{n=1}^∞ aₙ 10⁻ⁿ`, written `fun n => (a n : ℝ) / 10 ^ n`.
-/

/-! ## Problem 5: decimal expansions -/

/-- Helper: the decimal series converges, to a number in `[0,1]`. -/
theorem p5_dec_sumsTo (a : ℕ → ℕ) (ha : ∀ n ≥ 1, a n ≤ 9) :
    ∃ x, SumsTo (fun n => (a n : ℝ) / 10 ^ n) x ∧ 0 ≤ x ∧ x ≤ 1 := by
  set f : ℕ → ℝ := fun i => (a (i + 1) : ℝ) / 10 ^ (i + 1) with hf
  set g : ℕ → ℝ := fun i => 9 / 10 * (1 / 10) ^ i with hg
  have hgs : HasSum g 1 := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (9 / 10)
    have e : (9 / 10 : ℝ) * (1 - 1 / 10)⁻¹ = 1 := by norm_num
    rw [e] at this; exact this
  have hf0 : ∀ i, 0 ≤ f i := fun i => by positivity
  have hfg : ∀ i, f i ≤ g i := fun i => by
    simp only [hf, hg]
    have : (a (i + 1) : ℝ) ≤ 9 := by exact_mod_cast ha (i + 1) (by omega)
    rw [div_le_iff₀ (by positivity), one_div_pow, pow_succ]
    field_simp
    nlinarith [show (0 : ℝ) < 10 ^ i by positivity]
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfg hgs.summable
  refine ⟨∑' i, f i, sumsTo_of_hasSum hfs.hasSum, tsum_nonneg hf0, ?_⟩
  exact hasSum_le hfg hfs.hasSum hgs

/-- **Problem 5(a).** If `{aₙ}` are integers with `0 ≤ aₙ ≤ 9`, then `∑ aₙ 10⁻ⁿ` exists (this is the
number `0.a₁a₂a₃…`) and lies between `0` and `1`. -/
theorem problem5_a (a : ℕ → ℕ) (ha : ∀ n ≥ 1, a n ≤ 9) :
    IsSummable (fun n => (a n : ℝ) / 10 ^ n) ∧
      0 ≤ ssum (fun n => (a n : ℝ) / 10 ^ n) ∧ ssum (fun n => (a n : ℝ) / 10 ^ n) ≤ 1 := by
  obtain ⟨x, hx, h0, h1⟩ := p5_dec_sumsTo a ha
  rw [ssum_eq hx]; exact ⟨hx.isSummable, h0, h1⟩

/-- Helper: `0 ≤ [10y] - 10[y] ≤ 9`. -/
theorem p5_digit_bounds (y : ℝ) : 0 ≤ ⌊10 * y⌋ - 10 * ⌊y⌋ ∧ ⌊10 * y⌋ - 10 * ⌊y⌋ ≤ 9 := by
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  have h3 : 10 * ⌊y⌋ ≤ ⌊10 * y⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have h4 : ⌊10 * y⌋ < 10 * ⌊y⌋ + 10 := Int.floor_lt.mpr (by push_cast; linarith)
  omega

/-- Helper: `[10ⁿ x]/10ⁿ → x`. -/
theorem p5_floor_lim (x : ℝ) : SeqLim (fun n => (⌊10 ^ n * x⌋ : ℝ) / 10 ^ n) x := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := Int.floor_le (10 ^ n * x)
  have h2 := Int.lt_floor_add_one (10 ^ n * x)
  have hp : (0 : ℝ) < 10 ^ n := by positivity
  have hle : (1 / 10 : ℝ) ^ n ≤ (1 / 10) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
  rw [one_div_pow] at hle
  have e : x - (⌊10 ^ n * x⌋ : ℝ) / 10 ^ n = (10 ^ n * x - ⌊10 ^ n * x⌋) / 10 ^ n := by
    field_simp
  rw [abs_sub_comm, abs_lt]
  constructor
  · rw [e]; have : 0 ≤ (10 ^ n * x - ⌊10 ^ n * x⌋) / 10 ^ n := div_nonneg (by linarith) hp.le
    linarith
  · rw [e]
    have : (10 ^ n * x - ⌊10 ^ n * x⌋) / 10 ^ n < 1 / 10 ^ n :=
      div_lt_div_of_pos_right (by linarith) hp
    linarith

/-- **Problem 5(b).** Every `x ∈ [0,1]` has a decimal expansion `x = ∑ aₙ 10⁻ⁿ` with integers
`0 ≤ aₙ ≤ 9`.  For `0 ≤ x < 1` we take `aₙ = [10ⁿx] - 10[10ⁿ⁻¹x]` (so `a₁ = [10x]` as in Spivak's
hint; the partial sums are `[10ⁿx]/10ⁿ`).

**Correction to Spivak:** the hint `a₁ = [10x]` does not work for `x = 1` (it gives `a₁ = 10`,
see `problem5_b_hint`); for `x = 1` we use `aₙ = 9` for all `n` (`1 = 0.999…`). -/
theorem problem5_b (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ a : ℕ → ℕ, (∀ n, a n ≤ 9) ∧ SumsTo (fun n => (a n : ℝ) / 10 ^ n) x := by
  rcases h1.lt_or_eq with hx1 | rfl
  · set d : ℕ → ℤ := fun n => ⌊10 * (10 ^ (n - 1) * x)⌋ - 10 * ⌊10 ^ (n - 1) * x⌋ with hd
    refine ⟨fun n => (d n).toNat, fun n => ?_, ?_⟩
    · show (d n).toNat ≤ 9
      have := p5_digit_bounds (10 ^ (n - 1) * x)
      simp only [hd]; omega
    · have hcast : ∀ n, (((d n).toNat : ℕ) : ℝ) = (d n : ℝ) := fun n => by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (p5_digit_bounds _).1]
      have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using hx1⟩
      have hps : ∀ n, psum (fun n => (((d n).toNat : ℕ) : ℝ) / 10 ^ n) n =
          (⌊10 ^ n * x⌋ : ℝ) / 10 ^ n := by
        intro n
        induction n with
        | zero => simp [hfl0]
        | succ n ih =>
          rw [psum_succ, ih, hcast, hd]
          simp only [Nat.add_sub_cancel]
          rw [show (10 : ℝ) * (10 ^ n * x) = 10 ^ (n + 1) * x by ring]
          push_cast
          field_simp
          ring
      unfold SumsTo
      rw [show psum (fun n => (((d n).toNat : ℕ) : ℝ) / 10 ^ n) =
        fun n => (⌊10 ^ n * x⌋ : ℝ) / 10 ^ n from funext hps]
      exact p5_floor_lim x
  · refine ⟨fun _ => 9, fun _ => le_rfl, ?_⟩
    have := sumsTo_const_mul 9 (geometric' (r := 1 / 10) (by norm_num [abs_of_pos]))
    refine sumsTo_congr (fun n _ => ?_) (by convert this using 1; norm_num)
    push_cast; rw [one_div_pow]; ring

/-- The hint of Problem 5(b) fails for `x = 1`: `[10·1] = 10` is not a digit. -/
theorem problem5_b_hint : ⌊(10 : ℝ) * 1⌋ = 10 ∧ ¬ (⌊(10 : ℝ) * 1⌋ ≤ 9) := by
  norm_num

/-- **Problem 5(c).** If the digits repeat with period `k ≥ 1`
(`a₁, …, a_k, a₁, …, a_k, …`), then
`0.a₁a₂a₃… = (a₁ 10^{k-1} + a₂ 10^{k-2} + ⋯ + a_k) / (10^k - 1)`, a rational number. -/
theorem problem5_c (a : ℕ → ℕ) (ha : ∀ n ≥ 1, a n ≤ 9) (k : ℕ) (hk : 0 < k)
    (hper : ∀ n ≥ 1, a (n + k) = a n) :
    SumsTo (fun n => (a n : ℝ) / 10 ^ n)
        ((∑ i ∈ Finset.Icc 1 k, (a i : ℝ) * 10 ^ (k - i)) / (10 ^ k - 1)) ∧
      ∃ q : ℚ, ssum (fun n => (a n : ℝ) / 10 ^ n) = q := by
  obtain ⟨x, hx, -, -⟩ := p5_dec_sumsTo a ha
  set b : ℕ → ℝ := fun n => (a n : ℝ) / 10 ^ n with hb
  have h1 := (sumsTo_shift_iff k).mpr hx
  have h2 := sumsTo_const_mul (1 / 10 ^ k) hx
  have h3 : SumsTo (fun m => b (m + k)) (1 / 10 ^ k * x) :=
    sumsTo_congr (fun n hn => by simp only [hb]; rw [hper n hn, pow_add]; field_simp) h2
  have heq := sumsTo_unique h1 h3
  have hP : psum b k * 10 ^ k = ∑ i ∈ Finset.Icc 1 k, (a i : ℝ) * 10 ^ (k - i) := by
    unfold psum; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    simp only [hb]
    rw [show (10 : ℝ) ^ k = 10 ^ (k - i) * 10 ^ i by rw [← pow_add, Nat.sub_add_cancel hik]]
    field_simp
  have hk1 : (1 : ℝ) < 10 ^ k := one_lt_pow₀ (by norm_num) hk.ne'
  have hx' : x = (∑ i ∈ Finset.Icc 1 k, (a i : ℝ) * 10 ^ (k - i)) / (10 ^ k - 1) := by
    rw [← hP, eq_div_iff (by linarith)]
    have hpk : (0 : ℝ) < 10 ^ k := by positivity
    field_simp at heq
    linarith
  refine ⟨hx' ▸ hx, (∑ i ∈ Finset.Icc 1 k, (a i : ℚ) * 10 ^ (k - i)) / (10 ^ k - 1), ?_⟩
  rw [ssum_eq hx, hx']; push_cast; rfl

/-- **Problem 5(c), eventually repeating case.** If `{a_{N+n}}` is repeating for some `N`, then
`0.a₁a₂a₃…` is rational. -/
theorem problem5_c' (a : ℕ → ℕ) (ha : ∀ n ≥ 1, a n ≤ 9)
    (hev : ∃ N k, 0 < k ∧ ∀ n > N, a (n + k) = a n) :
    ∃ q : ℚ, SumsTo (fun n => (a n : ℝ) / 10 ^ n) q := by
  obtain ⟨N, k, hk, hper⟩ := hev
  obtain ⟨hs, q', hq'⟩ := problem5_c (fun m => a (m + N)) (fun n hn => ha _ (by omega)) k hk
    (fun n hn => by rw [show n + k + N = n + N + k by ring]; exact hper _ (by omega))
  have hb := sumsTo_ssum hs.isSummable
  rw [hq'] at hb
  have h2 := sumsTo_const_mul (1 / 10 ^ N) hb
  have h3 : SumsTo (fun m => (a (m + N) : ℝ) / 10 ^ (m + N)) (1 / 10 ^ N * q') :=
    sumsTo_congr (fun n hn => by rw [pow_add]; field_simp) h2
  refine ⟨(∑ i ∈ Finset.Icc 1 N, (a i : ℚ) / 10 ^ i) + q' / 10 ^ N, ?_⟩
  apply (sumsTo_shift_iff N).mp
  convert h3 using 1
  unfold psum; push_cast; ring

/-! ### Problem 5(d) -/

/-- **Problem 5(d).** If `x = 0.a₁a₂a₃…` is rational, then `{aₙ}` is eventually repeating.
(Proof: with `x = p/q`, the remainders `rₙ = 10ⁿ(x - sₙ) = 0.a_{n+1}a_{n+2}… ∈ [0,1]` satisfy
`r_{n+1} = 10 rₙ - a_{n+1}` and `q rₙ ∈ ℤ`, so they take finitely many values — this is long
division.  If some `rₙ ∈ {0, 1}` the digits are eventually all `0` or all `9`; otherwise
`a_{n+1} = [10 rₙ]` and `r_{n+1} = 10rₙ - [10rₙ]` are determined by `rₙ`, and a repeated
remainder forces the digits to repeat.) -/
theorem problem5_d (a : ℕ → ℕ) (ha : ∀ n ≥ 1, a n ≤ 9) (x : ℝ)
    (hx : SumsTo (fun n => (a n : ℝ) / 10 ^ n) x) (hq : ∃ q : ℚ, x = q) :
    ∃ N k, 0 < k ∧ ∀ n > N, a (n + k) = a n := by
  set b : ℕ → ℝ := fun n => (a n : ℝ) / 10 ^ n with hb
  set r : ℕ → ℝ := fun n => 10 ^ n * (x - psum b n) with hr
  have hrec : ∀ n, r (n + 1) = 10 * r n - a (n + 1) := fun n => by
    simp only [hr, hb]; rw [psum_succ, pow_succ]; field_simp; ring
  -- `0 ≤ rₙ ≤ 1`
  have hj : ∀ n j, 0 ≤ 10 ^ n * (psum b (n + j) - psum b n) ∧
      10 ^ n * (psum b (n + j) - psum b n) ≤ 1 - 1 / 10 ^ j := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, psum_succ]
      have e : (10 : ℝ) ^ n * (psum b (n + j) + b (n + j + 1) - psum b n) =
          10 ^ n * (psum b (n + j) - psum b n) + (a (n + j + 1) : ℝ) / 10 ^ (j + 1) := by
        simp only [hb]; rw [show n + j + 1 = n + (j + 1) by ring, pow_add]; field_simp; ring
      rw [e]
      have ha9 : (a (n + j + 1) : ℝ) ≤ 9 := by exact_mod_cast ha _ (by omega)
      have ha0 : (0 : ℝ) ≤ a (n + j + 1) := Nat.cast_nonneg _
      have hp : (0 : ℝ) < 10 ^ j := by positivity
      have e2 : (a (n + j + 1) : ℝ) / 10 ^ (j + 1) = a (n + j + 1) / 10 * (1 / 10 ^ j) := by
        rw [pow_succ]; field_simp
      have e3 : (1 : ℝ) / 10 ^ (j + 1) = 1 / 10 * (1 / 10 ^ j) := by rw [pow_succ]; field_simp
      rw [e2, e3]
      have ht : 0 < 1 / (10 : ℝ) ^ j := by positivity
      constructor
      · nlinarith [ih.1]
      · nlinarith [ih.2]
  have hbd : ∀ n, 0 ≤ r n ∧ r n ≤ 1 := by
    intro n
    have hl : SeqLim (fun j => 10 ^ n * (psum b (j + n) - psum b n)) (r n) :=
      seqLim_const_mul _ (seqLim_sub ((seqLim_shift n).mpr hx) (seqLim_const _))
    constructor
    · exact seqLim_ge_of_ge hl fun j => by rw [add_comm]; exact (hj n j).1
    · refine seqLim_le_of_le hl fun j => ?_
      rw [add_comm]
      have : (0 : ℝ) < 1 / 10 ^ j := by positivity
      linarith [(hj n j).2]
  -- `q rₙ` is an integer
  obtain ⟨q, rfl⟩ := hq
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hqx : (q.den : ℝ) * (q : ℝ) = q.num := by
    rw [Rat.cast_def]; field_simp
  have hzs : ∀ n, ∃ z : ℤ, (10 : ℝ) ^ n * psum b n = z := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨10 * z + a (n + 1), ?_⟩
      rw [psum_succ, pow_succ]; push_cast; rw [← hz]; simp only [hb]; field_simp; ring
  have hint : ∀ n, ∃ z : ℤ, (q.den : ℝ) * r n = z := by
    intro n
    obtain ⟨z, hz⟩ := hzs n
    refine ⟨10 ^ n * q.num - q.den * z, ?_⟩
    push_cast
    rw [← hz, ← hqx]; simp only [hr]; ring
  by_cases hA : ∃ n, r n = 0 ∨ r n = 1
  · -- the digits are eventually all `0` or all `9`
    obtain ⟨n, hn⟩ := hA
    have hc : ∀ j, r (n + j) = r n := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← add_assoc, hrec, ih]
        have h1 := hbd (n + j + 1)
        rw [hrec, ih] at h1
        have ha9 : (a (n + j + 1) : ℝ) ≤ 9 := by exact_mod_cast ha _ (by omega)
        have ha0 : (0 : ℝ) ≤ a (n + j + 1) := Nat.cast_nonneg _
        rcases hn with h | h <;> rw [h] at h1 ⊢ <;> linarith [h1.1, h1.2]
    have hd : ∀ m, n < m → (a m : ℝ) = 9 * r n := by
      intro m hm
      obtain ⟨j, rfl⟩ : ∃ j, m = n + j + 1 := ⟨m - n - 1, by omega⟩
      have h1 := hrec (n + j)
      have h2 : r (n + j + 1) = r n := hc (j + 1)
      have h3 := hc j
      linarith
    refine ⟨n, 1, one_pos, fun m hm => ?_⟩
    have := (hd (m + 1) (by omega)).trans (hd m hm).symm
    exact_mod_cast this
  · push_neg at hA
    have hpos : ∀ n, 0 < r n ∧ r n < 1 := fun n =>
      ⟨lt_of_le_of_ne (hbd n).1 (hA n).1.symm, lt_of_le_of_ne (hbd n).2 (hA n).2⟩
    have hdig : ∀ n, (a (n + 1) : ℤ) = ⌊10 * r n⌋ := fun n => by
      symm; rw [Int.floor_eq_iff]
      have := hrec n
      have := hpos (n + 1)
      push_cast
      constructor <;> linarith
    have hnext : ∀ n, r (n + 1) = 10 * r n - ⌊10 * r n⌋ := fun n => by
      rw [hrec, ← hdig]; push_cast; ring
    -- pigeonhole
    choose z hz using hint
    obtain ⟨n, -, m, -, hnm, hzeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (q.den + 2)) (t := Finset.Icc (0 : ℤ) q.den) (f := z)
      (by rw [Int.card_Icc, Finset.card_range]; omega)
      (fun i _ => by
        have h1 := hbd i
        have h2 := hz i
        have h3 : (0 : ℝ) ≤ z i := by rw [← h2]; exact mul_nonneg hden.le h1.1
        have h4 : (z i : ℝ) ≤ q.den := by rw [← h2]; nlinarith
        simp only [Finset.coe_Icc, Finset.mem_Icc]
        exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩)
    have hreq : ∀ n m, z n = z m → r n = r m := fun n m h => by
      have := (hz n).trans ((congrArg (fun t : ℤ => (t : ℝ)) h).trans (hz m).symm)
      exact mul_left_cancel₀ hden.ne' this
    have key : ∀ n m, n < m → r n = r m → ∃ N k, 0 < k ∧ ∀ t > N, a (t + k) = a t := by
      intro n m hlt heq
      have hall : ∀ j, r (n + j) = r (m + j) := by
        intro j
        induction j with
        | zero => simpa using heq
        | succ j ih => rw [← add_assoc, ← add_assoc, hnext, hnext, ih]
      refine ⟨n, m - n, by omega, fun t ht => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, t = n + j + 1 := ⟨t - n - 1, by omega⟩
      have h1 := hdig (n + j)
      have h2 := hdig (m + j)
      rw [hall j] at h1
      rw [show n + j + 1 + (m - n) = m + j + 1 by omega]
      exact_mod_cast h2.trans h1.symm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact key n m h (hreq n m hzeq)
    · exact key m n h (hreq m n hzeq.symm)

/-! ## Problem 6 -/

/-- **Problem 6.** Under the hypotheses of Leibniz's Theorem (`a₁ ≥ a₂ ≥ ⋯ ≥ 0`, `aₙ → 0`),
`|∑_{n=1}^∞ (-1)^{n+1} aₙ - (a₁ - a₂ + ⋯ ± a_N)| ≤ a_{N+1} ≤ a_N`.

**Correction to Spivak:** Spivak states the strict estimate `< a_N`; this can fail (e.g. for
`1, 1, 0, 0, …` with `N = 1`, see `problem6_strict_false`), so we prove the `≤` version. -/
theorem problem6 {a : ℕ → ℝ} (hmono : ∀ n ≥ 1, a (n + 1) ≤ a n) (hnn : ∀ n ≥ 1, 0 ≤ a n)
    (hlim : SeqLim a 0) (N : ℕ) :
    |ssum (alt a) - psum (alt a) N| ≤ a (N + 1) ∧ (1 ≤ N → a (N + 1) ≤ a N) := by
  refine ⟨?_, fun hN => hmono N hN⟩
  obtain ⟨x, hx, hb⟩ := theorem6 hmono hnn hlim
  rw [ssum_eq hx]
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have h1 := hb k k
    have h2 := psum_alt_even_succ a k
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have h1 := hb (k + 1) k
    have h2 := psum_alt_odd_succ a k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at h1
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- The sequence `1, 1, 0, 0, 0, …` used in `problem6_strict_false`. -/
noncomputable def p5_oneOne (n : ℕ) : ℝ := if n ≤ 2 then 1 else 0

/-- Spivak's strict estimate `|∑(-1)^{n+1}aₙ - (a₁ - ⋯ ± a_N)| < a_N` is false in general: for
`1, 1, 0, 0, …` the sum is `0`, and for `N = 1` the error is `1 = a₁`. -/
theorem problem6_strict_false :
    ¬ ∀ a : ℕ → ℝ, (∀ n ≥ 1, a (n + 1) ≤ a n) → (∀ n ≥ 1, 0 ≤ a n) → SeqLim a 0 →
      ∀ N ≥ 1, |ssum (alt a) - psum (alt a) N| < a N := by
  intro h
  have hps : ∀ n ≥ 2, psum (alt p5_oneOne) n = 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [psum_succ, psum_one]; simp [alt, p5_oneOne]; norm_num
    | succ n hn ih => rw [psum_succ, ih]; simp [alt, p5_oneOne]; omega
  have hs : SumsTo (alt p5_oneOne) 0 :=
    seqLim_congr 2 (fun n hn => (hps n hn.le).symm) (seqLim_const 0)
  have := h p5_oneOne (fun n hn => by unfold p5_oneOne; split_ifs <;> first | omega | norm_num)
    (fun n hn => by unfold p5_oneOne; split_ifs <;> norm_num)
    (seqLim_congr 2 (fun n hn => by unfold p5_oneOne; rw [if_neg (by omega)]) (seqLim_const 0))
    1 le_rfl
  rw [ssum_eq hs, psum_one] at this
  simp [alt, p5_oneOne] at this

/-! ## Problem 7: the root test -/

/-- `(x^{1/n})ⁿ = x` for `x ≥ 0`, `n ≥ 1`. -/
theorem q7_root_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) : (x ^ (1 / (n : ℝ))) ^ n = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx (by omega)

/-- **Problem 7, delicate root test (convergence).** If `aₙ ≥ 0` and there is `s < 1` with
`ⁿ√aₙ ≤ s` for all but finitely many `n`, then `∑ aₙ` converges. -/
theorem problem7_delicate_converges {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) {s : ℝ} (hs : s < 1)
    (N : ℕ) (h : ∀ n, N < n → a n ^ (1 / (n : ℝ)) ≤ s) : IsSummable a := by
  have hs0 : 0 ≤ s := (Real.rpow_nonneg (ha (N + 1) (by omega)) _).trans (h (N + 1) (by omega))
  have hg : IsSummable (fun n => s ^ n) :=
    (geometric' (r := s) (by rw [abs_of_nonneg hs0]; exact hs)).isSummable
  refine comparison_eventually N (fun n hn => ha n (by omega)) (fun n hn => ?_) hg
  rw [← q7_root_pow (ha n (by omega)) (show 1 ≤ n by omega)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (ha n (by omega)) _) (h n hn) n

/-- **Problem 7, delicate root test (divergence).** If `aₙ ≥ 0` and infinitely many `ⁿ√aₙ ≥ 1`,
then `∑ aₙ` diverges (infinitely many terms are `≥ 1`). -/
theorem problem7_delicate_diverges {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n)
    (h : ∀ N : ℕ, ∃ n, N < n ∧ 1 ≤ a n ^ (1 / (n : ℝ))) : ¬ IsSummable a := by
  intro hs
  obtain ⟨N, hN⟩ := vanishing hs 1 one_pos
  obtain ⟨n, hn, h1⟩ := h N
  have hn1 : 1 ≤ a n := by
    rw [← q7_root_pow (ha n (by omega)) (show 1 ≤ n by omega)]
    exact one_le_pow₀ h1
  have := hN n hn
  rw [sub_zero, abs_of_nonneg (ha n (by omega))] at this
  linarith

/-- **Problem 7 (the root test).** If `aₙ ≥ 0` and `lim ⁿ√aₙ = r < 1`, then `∑ aₙ` converges. -/
theorem problem7_converges {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) {r : ℝ}
    (hlim : SeqLim (fun n => a n ^ (1 / (n : ℝ))) r) (hr : r < 1) : IsSummable a := by
  obtain ⟨N, hN⟩ := hlim ((1 - r) / 2) (by linarith)
  refine problem7_delicate_converges ha (s := (1 + r) / 2) (by linarith) N fun n hn => ?_
  have := hN n hn
  rw [abs_lt] at this
  linarith [this.2]

/-- **Problem 7 (the root test).** If `aₙ ≥ 0` and `lim ⁿ√aₙ = r > 1`, then `∑ aₙ` diverges. -/
theorem problem7_diverges {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) {r : ℝ}
    (hlim : SeqLim (fun n => a n ^ (1 / (n : ℝ))) r) (hr : 1 < r) : ¬ IsSummable a := by
  obtain ⟨N, hN⟩ := hlim (r - 1) (by linarith)
  refine problem7_delicate_diverges ha fun M => ⟨max M N + 1, by omega, ?_⟩
  have := hN (max M N + 1) (by omega)
  rw [abs_lt] at this
  linarith [this.1]

/-- The example of Problem 7: `½ + ⅓ + (½)² + (⅓)² + (½)³ + (⅓)³ + ⋯`, i.e.
`a_{2k-1} = (½)ᵏ`, `a_{2k} = (⅓)ᵏ`. -/
noncomputable def q7_ex (n : ℕ) : ℝ := if n % 2 = 0 then (1 / 3) ^ (n / 2) else (1 / 2) ^ ((n + 1) / 2)

theorem q7_ex_odd (k : ℕ) : q7_ex (2 * k + 1) = (1 / 2) ^ (k + 1) := by
  unfold q7_ex; rw [if_neg (by omega), show (2 * k + 1 + 1) / 2 = k + 1 by omega]

theorem q7_ex_even (k : ℕ) : q7_ex (2 * k) = (1 / 3) ^ k := by
  unfold q7_ex; rw [if_pos (by omega), show 2 * k / 2 = k by omega]

theorem q7_ex_pos (n : ℕ) : 0 < q7_ex n := by unfold q7_ex; split_ifs <;> positivity

/-- In the example, `ⁿ√aₙ ≤ (½)^{1/2} < 1` for every `n ≥ 1`. -/
theorem q7_ex_root (n : ℕ) (hn : 1 ≤ n) : q7_ex n ^ (1 / (n : ℝ)) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [q7_ex_even, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [show (k : ℝ) * (1 / ((2 * k : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  · rw [q7_ex_odd, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith

/-- **Problem 7, the example.** `½ + ⅓ + (½)² + (⅓)² + ⋯` converges by the (delicate) root test
(`ⁿ√aₙ ≤ 1/√2 < 1`), even though the ratios `aₙ₊₁/aₙ` do not approach a limit (they are
`(2/3)ᵏ⁺¹ → 0` at odd `n = 2k+1`, but `≥ ½` at even `n`). -/
theorem problem7_example :
    IsSummable q7_ex ∧ ¬ ∃ L, SeqLim (fun n => q7_ex (n + 1) / q7_ex n) L := by
  constructor
  · exact problem7_delicate_converges (fun n _ => (q7_ex_pos n).le)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)) 0
      fun n hn => q7_ex_root n (by omega)
  · rintro ⟨L, hL⟩
    obtain ⟨N, hN⟩ := hL (1 / 8) (by norm_num)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)
    set k := N + K + 1
    -- odd index `2k+1`: ratio `(2/3)^{k+1}`
    have h1 : |q7_ex (2 * k + 1 + 1) / q7_ex (2 * k + 1) - L| < 1 / 8 := hN (2 * k + 1) (by omega)
    have h2 : |q7_ex (2 * k + 1) / q7_ex (2 * k) - L| < 1 / 8 := hN (2 * k) (by omega)
    have r1 : q7_ex (2 * k + 1 + 1) / q7_ex (2 * k + 1) = (2 / 3) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, q7_ex_even, q7_ex_odd, ← div_pow]; norm_num
    have r2 : q7_ex (2 * k + 1) / q7_ex (2 * k) = 1 / 2 * (3 / 2) ^ k := by
      have e : (3 / 2 : ℝ) ^ k * (1 / 3) ^ k = (1 / 2) ^ k := by rw [← mul_pow]; norm_num
      rw [q7_ex_odd, q7_ex_even, div_eq_iff (by positivity), pow_succ, mul_assoc, e]; ring
    rw [r1] at h1
    rw [r2] at h2
    have hs : (2 / 3 : ℝ) ^ (k + 1) ≤ (2 / 3) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hb : (1 : ℝ) ≤ (3 / 2) ^ k := one_le_pow₀ (by norm_num)
    rw [abs_lt] at h1 h2
    have : (0 : ℝ) ≤ (2 / 3) ^ (k + 1) := by positivity
    linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The `lim sup` form of the root test -/

/-- `sup {cₙ : n ≥ N}` (Problem 22-27: `lim sup cₙ = lim_{N→∞} sup {cₙ : n ≥ N}`). -/
noncomputable def q7_tailSup (c : ℕ → ℝ) (N : ℕ) : ℝ := sSup {x | ∃ n, N ≤ n ∧ x = c n}

theorem q7_tail_nonempty (c : ℕ → ℝ) (N : ℕ) : ({x | ∃ n, N ≤ n ∧ x = c n} : Set ℝ).Nonempty :=
  ⟨c N, N, le_rfl, rfl⟩

theorem q7_tail_bdd {c : ℕ → ℝ} (hc : BddAbove (range c)) (N : ℕ) :
    BddAbove ({x | ∃ n, N ≤ n ∧ x = c n} : Set ℝ) := by
  obtain ⟨B, hB⟩ := hc
  exact ⟨B, by rintro _ ⟨n, -, rfl⟩; exact hB ⟨n, rfl⟩⟩

/-- If `cₙ → L` then `lim sup cₙ = L`. -/
theorem q7_tailSup_of_lim {c : ℕ → ℝ} {L : ℝ} (hc : SeqLim c L) : SeqLim (q7_tailSup c) L := by
  obtain ⟨B, hB⟩ := seqLim_bdd hc
  have hbdd : BddAbove (range c) := ⟨B, by rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (hB n)⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
  refine ⟨N, fun M hM => ?_⟩
  have hup : q7_tailSup c M ≤ L + ε / 2 := by
    apply csSup_le (q7_tail_nonempty c M)
    rintro _ ⟨n, hn, rfl⟩
    have := hN n (by omega); rw [abs_lt] at this; linarith
  have hlo : c M ≤ q7_tailSup c M := le_csSup (q7_tail_bdd hbdd M) ⟨M, le_rfl, rfl⟩
  have := hN M hM; rw [abs_lt] at this
  rw [abs_lt]; constructor <;> linarith

/-- **Problem 7 (`lim sup` form).** If `aₙ ≥ 0`, `{ⁿ√aₙ}` is bounded and `lim sup ⁿ√aₙ < 1`, then
`∑ aₙ` converges. -/
theorem problem7_limsup_lt {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n)
    (hbdd : BddAbove (range fun n => a n ^ (1 / (n : ℝ)))) {L : ℝ}
    (hL : SeqLim (q7_tailSup fun n => a n ^ (1 / (n : ℝ))) L) (hL1 : L < 1) : IsSummable a := by
  obtain ⟨N, hN⟩ := hL ((1 - L) / 2) (by linarith)
  have h := hN (N + 1) (by omega)
  rw [abs_lt] at h
  refine problem7_delicate_converges ha (s := (1 + L) / 2) (by linarith) N fun n hn => ?_
  have : a n ^ (1 / (n : ℝ)) ≤ q7_tailSup (fun n => a n ^ (1 / (n : ℝ))) (N + 1) :=
    le_csSup (q7_tail_bdd hbdd _) ⟨n, by omega, rfl⟩
  linarith [h.2]

/-- **Problem 7 (`lim sup` form).** If `aₙ ≥ 0`, `{ⁿ√aₙ}` is bounded and `lim sup ⁿ√aₙ > 1`, then
`∑ aₙ` diverges. (If `{ⁿ√aₙ}` is unbounded, infinitely many `ⁿ√aₙ ≥ 1` and
`problem7_delicate_diverges` applies.) -/
theorem problem7_limsup_gt {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) {L : ℝ}
    (hL : SeqLim (q7_tailSup fun n => a n ^ (1 / (n : ℝ))) L) (hL1 : 1 < L) : ¬ IsSummable a := by
  obtain ⟨N, hN⟩ := hL (L - 1) (by linarith)
  refine problem7_delicate_diverges ha fun M => ?_
  have h := hN (max M N + 1) (by omega)
  rw [abs_lt] at h
  have h1 : 1 < q7_tailSup (fun n => a n ^ (1 / (n : ℝ))) (max M N + 1) := by linarith [h.1]
  obtain ⟨_, ⟨n, hn, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (q7_tail_nonempty _ _) h1
  exact ⟨n, by omega, hx.le⟩

/-- `ⁿ√(1/n) → 1` and `ⁿ√(1/n²) → 1`. -/
theorem q7_root_inv_pow (p : ℕ) (hp : 1 ≤ p) :
    SeqLim (fun n => (1 / (n : ℝ) ^ p) ^ (1 / (n : ℝ))) 1 := by
  rw [seqLim_iff_tendsto]
  have h := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow p
  rw [one_pow] at h
  have h2 := h.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : ((n : ℝ) ^ p) ^ (1 / (n : ℝ)) = ((n : ℝ) ^ (1 / (n : ℝ))) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (n : ℝ))), ← Real.rpow_mul hn'.le,
      ← Real.rpow_mul hn'.le, mul_comm]
  show (((n : ℝ) ^ (1 / (n : ℝ))) ^ p)⁻¹ = (1 / (n : ℝ) ^ p) ^ (1 / (n : ℝ))
  rw [one_div ((n : ℝ) ^ p), Real.inv_rpow (by positivity), e1]

/-- **Problem 7 (no conclusion when the limit is `1`).** For `aₙ = 1/n` and `aₙ = 1/n²` we have
`ⁿ√aₙ → 1` (so also `lim sup ⁿ√aₙ = 1`), yet the first series diverges and the second converges. -/
theorem problem7_inconclusive :
    SeqLim (fun n => (1 / (n : ℝ) ^ 1) ^ (1 / (n : ℝ))) 1 ∧
    SeqLim (q7_tailSup fun n => (1 / (n : ℝ) ^ 1) ^ (1 / (n : ℝ))) 1 ∧
    ¬ IsSummable (fun n => 1 / (n : ℝ) ^ 1) ∧
    SeqLim (fun n => (1 / (n : ℝ) ^ 2) ^ (1 / (n : ℝ))) 1 ∧
    SeqLim (q7_tailSup fun n => (1 / (n : ℝ) ^ 2) ^ (1 / (n : ℝ))) 1 ∧
    IsSummable (fun n => 1 / (n : ℝ) ^ 2) := by
  refine ⟨q7_root_inv_pow 1 le_rfl, q7_tailSup_of_lim (q7_root_inv_pow 1 le_rfl), ?_,
    q7_root_inv_pow 2 (by norm_num), q7_tailSup_of_lim (q7_root_inv_pow 2 (by norm_num)), ?_⟩
  · simpa using harmonic_not_summable
  · exact p1_inv_sq

/-! ## Problem 8: a divergent Cauchy product -/

/-- `aₙ = (-1)ⁿ/√n`. -/
noncomputable def q8_a (n : ℕ) : ℝ := (-1) ^ n / Real.sqrt n

theorem q8_term (n k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    q8_a k * q8_a (n + 1 - k) =
      (-1) ^ (n + 1) * (1 / (Real.sqrt k * Real.sqrt ((n + 1 - k : ℕ) : ℝ))) := by
  have hk' := Finset.mem_Icc.mp hk
  unfold q8_a
  rw [div_mul_div_comm, ← pow_add, show k + (n + 1 - k) = n + 1 by omega]
  ring

theorem q8_bound (n k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    2 / ((n : ℝ) + 1) ≤ 1 / (Real.sqrt k * Real.sqrt ((n + 1 - k : ℕ) : ℝ)) := by
  have hk' := Finset.mem_Icc.mp hk
  set m := n + 1 - k with hm
  have hkm : (k : ℝ) + m = n + 1 := by exact_mod_cast (show k + m = n + 1 by omega)
  have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < k by omega))
  have hm0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
  have h1 : Real.sqrt k * Real.sqrt m ≤ ((n : ℝ) + 1) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt k - Real.sqrt m), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `1/√n` decreases to `0`. -/
theorem q8_lim : SeqLim (fun n => 1 / Real.sqrt n) 0 := by
  rw [seqLim_iff_tendsto]
  have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine this.congr fun n => ?_
  simp [Function.comp]

/-- **Problem 8.** For `aₙ = bₙ = (-1)ⁿ/√n` (a convergent series, by Leibniz's Theorem), the
Cauchy product `cₙ = ∑_{k=1}^n a_k b_{n+1-k}` satisfies `|cₙ| ≥ 1`, so `∑ cₙ` does not converge.
(`|cₙ| = ∑_{k=1}^n 1/√(k(n+1-k)) ≥ n · 2/(n+1) ≥ 1` since `√(k(n+1-k)) ≤ (n+1)/2`.) -/
theorem problem8 :
    IsSummable q8_a ∧ (∀ n ≥ 1, 1 ≤ |cauchyProduct q8_a q8_a n|) ∧
      ¬ IsSummable (cauchyProduct q8_a q8_a) := by
  have hge : ∀ n ≥ 1, 1 ≤ |cauchyProduct q8_a q8_a n| := by
    intro n hn
    unfold cauchyProduct
    rw [Finset.sum_congr rfl fun k hk => q8_term n k hk, ← Finset.mul_sum, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
    have hS : ∑ k ∈ Finset.Icc 1 n, 2 / ((n : ℝ) + 1) ≤
        ∑ k ∈ Finset.Icc 1 n, 1 / (Real.sqrt k * Real.sqrt ((n + 1 - k : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun k hk => q8_bound n k hk
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, 1 / (Real.sqrt k * Real.sqrt ((n + 1 - k : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun k _ => by positivity
    rw [abs_of_nonneg hnn]
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at hS
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ n * (2 / ((n : ℝ) + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨?_, hge, fun hs => ?_⟩
  · have h := theorem6' (a := fun n => 1 / Real.sqrt n)
      (fun n hn => one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn))
        (Real.sqrt_le_sqrt (by push_cast; linarith)))
      (fun n _ => by positivity) q8_lim
    refine (isSummable_congr fun n _ => ?_).mp h.neg
    simp only [alt, q8_a, pow_succ]; ring
  · obtain ⟨N, hN⟩ := vanishing hs 1 one_pos
    have := hN (N + 1) (by omega)
    have h1 := hge (N + 1) (by omega)
    rw [sub_zero] at this
    linarith

/-! ## Problems 9 and 10: Cesàro summability -/

/-- `{aₙ}` is *Cesàro summable* with Cesàro sum `l` if `(s₁ + ⋯ + sₙ)/n → l`, `sₖ = a₁ + ⋯ + aₖ`. -/
def CesaroSumTo (a : ℕ → ℝ) (l : ℝ) : Prop := SeqLim (fun n => psum (psum a) n / n) l

/-- Problem 22-16 (quoted in Problem 9): a summable sequence is Cesàro summable, with the same sum. -/
theorem problem9_summable_cesaro {a : ℕ → ℝ} {l : ℝ} (h : SumsTo a l) : CesaroSumTo a l := by
  unfold CesaroSumTo
  rw [seqLim_iff_tendsto]
  have h1 : Tendsto (fun i => psum a (i + 1)) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat 1).mpr (seqLim_iff_tendsto.mp h)
  refine (h1.cesaro).congr fun n => ?_
  rw [psum_eq_range, div_eq_inv_mul]

theorem q9_psum (n : ℕ) : psum (fun k => (-1 : ℝ) ^ (k + 1)) n = (1 - (-1) ^ n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [psum_succ, ih]; ring

theorem q9_psum2 (n : ℕ) :
    psum (psum fun k => (-1 : ℝ) ^ (k + 1)) n = n / 2 + (1 - (-1) ^ n) / 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [psum_succ, ih, q9_psum]; push_cast; ring

/-- **Problem 9.** `1, -1, 1, -1, …` is not summable, but it is Cesàro summable with Cesàro sum
`½` (the partial sums are `1, 0, 1, 0, …`). -/
theorem problem9 :
    ¬ IsSummable (fun n => (-1 : ℝ) ^ (n + 1)) ∧ CesaroSumTo (fun n => (-1 : ℝ) ^ (n + 1)) (1 / 2) := by
  refine ⟨not_summable_alternating_one, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := lim_inv_nat (2 * ε) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [sub_zero, abs_of_pos (by positivity)] at h
  show |psum (psum fun k => (-1 : ℝ) ^ (k + 1)) n / n - 1 / 2| < ε
  rw [q9_psum2]
  have e : ((n : ℝ) / 2 + (1 - (-1) ^ n) / 4) / n - 1 / 2 = (1 - (-1) ^ n) / 4 * (1 / n) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 1 / n by positivity)]
  have hb : |(1 - (-1 : ℝ) ^ n) / 4| ≤ 1 / 2 := by
    rcases neg_one_pow_eq_or ℝ n with h1 | h1 <;> rw [h1] <;> norm_num
  have : |(1 - (-1 : ℝ) ^ n) / 4| * (1 / n) ≤ 1 / 2 * (1 / n) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  linarith

/-- The identity behind the hint of Problem 10: `(n+1)sₙ - σₙ = ∑_{i=1}^n i aᵢ`, where
`σₙ = s₁ + ⋯ + sₙ`. -/
theorem problem10_identity (a : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * psum a n - psum (psum a) n = psum (fun i => (i : ℝ) * a i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [psum_succ, psum_succ (psum a), psum_succ, psum_succ]; push_cast; linarith

/-- **Problem 10, the hint.** If `|n aₙ| ≤ M`, then `sₙ - (n/(n+1))(σₙ/n)` is bounded (by `M`). -/
theorem problem10_hint {a : ℕ → ℝ} {M : ℝ} (hM : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) * a n| ≤ M) (n : ℕ) :
    |psum a n - (n / ((n : ℝ) + 1)) * (psum (psum a) n / n)| ≤ M := by
  have hM0 : ∀ n, 1 ≤ n → 0 ≤ M := fun n hn => (abs_nonneg _).trans (hM n hn)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [psum_zero, CharP.cast_eq_zero, zero_div, mul_zero, sub_zero, abs_zero]
    exact le_trans (abs_nonneg _) (hM 1 le_rfl)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : psum a n - (n / ((n : ℝ) + 1)) * (psum (psum a) n / n) =
      psum (fun i => (i : ℝ) * a i) n / ((n : ℝ) + 1) := by
    rw [← problem10_identity]; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < n + 1), div_le_iff₀ (by positivity)]
  have hT : |psum (fun i => (i : ℝ) * a i) n| ≤ n * M := by
    unfold psum
    calc _ ≤ ∑ i ∈ Finset.Icc 1 n, |(i : ℝ) * a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 n, M := Finset.sum_le_sum fun i hi => hM i (Finset.mem_Icc.mp hi).1
      _ = n * M := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  nlinarith [hM0 1 le_rfl]

/-- **Problem 10.** If `aₙ > 0`, `{aₙ}` is Cesàro summable and `{n aₙ}` is bounded, then `∑ aₙ`
converges. -/
theorem problem10 {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 < a n) (hc : ∃ l, CesaroSumTo a l)
    (hb : ∃ M, ∀ n : ℕ, 1 ≤ n → |(n : ℝ) * a n| ≤ M) : IsSummable a := by
  obtain ⟨l, hl⟩ := hc
  obtain ⟨M, hM⟩ := hb
  obtain ⟨B, hB⟩ := seqLim_bdd hl
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1 le_rfl)
  rw [boundedness_criterion fun n hn => (ha n hn).le]
  refine ⟨B + M, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := problem10_hint hM n
  have hσ0 : 0 ≤ psum (psum a) n :=
    psum_nonneg (fun k _ => psum_nonneg (fun i hi => (ha i hi).le) k) n
  have h2 : psum (psum a) n / n ≤ B := (le_abs_self _).trans (hB n)
  have h3 : (n / ((n : ℝ) + 1)) * (psum (psum a) n / n) ≤ B := by
    have hf : n / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ psum (psum a) n / n := by positivity
    nlinarith
  rw [abs_le] at h1
  linarith [h1.2]

end Chapter23
end Spivak
