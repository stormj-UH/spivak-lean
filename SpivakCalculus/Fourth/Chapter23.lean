/-
# Spivak, *Calculus*, 4th edition, Chapter 23: the new and changed problems

The 4th edition's Chapter 23 (Infinite Series, pp. 471–498) has the same text as the 3rd
edition, but three new problems (**5**, **6**, **11**) and a considerably enlarged Problem 28;
see `docs/fourth/chapter23.md` for the full concordance.  This file covers everything new or
changed:

* **Problem 5** (new): `∑ aₙ` absolutely convergent implies `∑ aₙ³` absolutely convergent
  (`problem5_a`), which fails for conditional convergence (`problem5_b`).
* **Problem 6** (new): `aₙ = f(1/n)` for `f` continuous near `0` — (a) `f(0) = 0`,
  (b) `f'(0) = 0`, (c) convergence when `f''(0)` exists, (d) and (e) the two converses fail.
* **Problem 8** (changed): the Leibniz estimate is now `< a_{N+1}` instead of `< a_N`; the
  strict inequality is still false (`problem8_strict_false`), and `Chapter23.problem6` already
  proves the sharp `≤ a_{N+1}`.
* **Problem 11** (new): the reciprocals of the natural numbers whose decimal representation
  omits a digit form a convergent series (`problem11_digit`, `problem11_a`), and so do the
  reciprocals of the numbers that do not use all ten digits (`problem11_b`).
* **Problem 28** (changed and enlarged): infinite products are now written `∏ bₙ` with
  `bₙ > 0` (`problem28_a`, `problem28_b`, `problem28_c`), and the new parts (d), (e), (f) relate
  `∑ log(1 + aₙ)` to `∑ aₙ` and `∑ aₙ²` (`log_gap_bounds`, `problem28_d`), give a convergent
  `∑ aₙ` with a divergent product (`problem28_e`), and a divergent `∑ aₙ` with
  `∏ (1 + aₙ) = 1` (`problem28_f`).
-/
import SpivakCalculus.Chapter23ProblemsB
import SpivakCalculus.Chapter22ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter23

open Set Filter Topology
open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter22 Spivak.Chapter23

/-! ## Problem 5 (new): cubes of an absolutely convergent series -/

/-- **Problem 5(a)** (new in the 4th edition).  If `∑ aₙ` converges absolutely, so does
`∑ aₙ³`. -/
theorem problem5_a {a : ℕ → ℝ} (h : AbsSummable a) : AbsSummable (fun n => a n ^ 3) := by
  have hv : SeqLim (fun n => |a n|) 0 := vanishing h
  obtain ⟨N, hN⟩ := hv 1 one_pos
  refine comparison_eventually N (fun n _ => abs_nonneg _) (fun n hn => ?_) h
  have h1 : |a n| < 1 := by have := hN n hn; rwa [sub_zero, abs_of_nonneg (abs_nonneg _)] at this
  calc |a n ^ 3| = |a n| ^ 3 := by rw [abs_pow]
    _ ≤ |a n| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) h1.le (by norm_num)
    _ = |a n| := pow_one _

/-- The sequence of Problem 5(b): the blocks `u_k, u_k, -2u_k` with `u_k = (k+1)^{-1/3}`. -/
noncomputable def p5u (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(1 / 3) : ℝ)

/-- The sequence `u₀, u₀, -2u₀, u₁, u₁, -2u₁, …` (indexed from `1`). -/
noncomputable def p5c (n : ℕ) : ℝ :=
  if (n - 1) % 3 = 2 then -2 * p5u ((n - 1) / 3) else p5u ((n - 1) / 3)

theorem p5u_pos (k : ℕ) : 0 < p5u k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem p5u_cube (k : ℕ) : p5u k ^ 3 = 1 / ((k : ℝ) + 1) := by
  unfold p5u
  rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (-(1 / 3) : ℝ)) 3,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem p5u_lim : SeqLim p5u 0 := by
  rw [seqLim_iff_tendsto]
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp h

theorem p5c_val (m : ℕ) :
    p5c (3 * m + 1) = p5u m ∧ p5c (3 * m + 2) = p5u m ∧ p5c (3 * m + 3) = -2 * p5u m := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold p5c
  · rw [show 3 * m + 1 - 1 = 3 * m by omega, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 3), if_neg (by norm_num)]
  · rw [show 3 * m + 2 - 1 = 3 * m + 1 by omega, Nat.mul_add_mod,
      Nat.mul_add_div (by norm_num : 0 < 3)]
    norm_num
  · rw [show 3 * m + 3 - 1 = 3 * m + 2 by omega, Nat.mul_add_mod,
      Nat.mul_add_div (by norm_num : 0 < 3)]
    norm_num

theorem p5c_psum (m : ℕ) :
    psum p5c (3 * m) = 0 ∧ psum p5c (3 * m + 1) = p5u m ∧ psum p5c (3 * m + 2) = 2 * p5u m := by
  induction m with
  | zero =>
      obtain ⟨h1, h2, -⟩ := p5c_val 0
      refine ⟨by simp, ?_, ?_⟩
      · rw [show 3 * 0 + 1 = 0 + 1 by ring, psum_succ, psum_zero, zero_add]
        simpa using h1
      · rw [show 3 * 0 + 2 = (0 + 1) + 1 by ring, psum_succ, psum_succ, psum_zero, zero_add]
        rw [show (0 : ℕ) + 1 = 3 * 0 + 1 by ring, show (0 : ℕ) + 1 + 1 = 3 * 0 + 2 by ring, h1, h2]
        ring
  | succ m ih =>
      obtain ⟨e1, e2, e3⟩ := p5c_val m
      obtain ⟨i1, i2, i3⟩ := ih
      have h0 : psum p5c (3 * (m + 1)) = 0 := by
        rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring, psum_succ, i3,
          show 3 * m + 2 + 1 = 3 * m + 3 by ring, e3]
        ring
      obtain ⟨f1, f2, -⟩ := p5c_val (m + 1)
      refine ⟨h0, ?_, ?_⟩
      · rw [show 3 * (m + 1) + 1 = 3 * (m + 1) + 1 from rfl, psum_succ, h0, zero_add, f1]
      · rw [show 3 * (m + 1) + 2 = (3 * (m + 1) + 1) + 1 by ring, psum_succ, psum_succ, h0,
          zero_add, f1, f2]
        ring

/-- **Problem 5(b)** (new in the 4th edition).  Part (a) fails for conditional convergence:
the series `u₀ + u₀ - 2u₀ + u₁ + u₁ - 2u₁ + ⋯` with `uₖ = (k+1)^{-1/3}` converges (to `0`),
but the series of its cubes has partial sums `-6(1 + ½ + ⋯ + 1/m)`, so it diverges. -/
theorem problem5_b : IsSummable p5c ∧ ¬ IsSummable (fun n => p5c n ^ 3) := by
  constructor
  · refine ⟨0, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := p5u_lim (ε / 2) (by linarith)
    refine ⟨3 * N + 2, fun n hn => ?_⟩
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hmN : N < m := by omega
    have hu := hN m hmN
    rw [sub_zero, abs_of_pos (p5u_pos m)] at hu
    obtain ⟨s0, s1, s2⟩ := p5c_psum m
    interval_cases r
    · rw [Nat.add_zero, sub_zero, s0]; simpa using hε
    · rw [sub_zero, s1, abs_of_pos (p5u_pos m)]; linarith
    · rw [sub_zero, s2, abs_of_pos (by linarith [p5u_pos m])]; linarith
  · rintro ⟨L, hL⟩
    obtain ⟨M, hM⟩ := seqLim_bdd hL
    have key : ∀ m : ℕ, psum (fun n => p5c n ^ 3) (3 * m) =
        -6 * psum (fun n => 1 / (n : ℝ)) m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          obtain ⟨e1, e2, e3⟩ := p5c_val m
          have expand : p5u m ^ 3 + p5u m ^ 3 + (-2 * p5u m) ^ 3 = -6 * (1 / ((m : ℝ) + 1)) := by
            rw [mul_pow, p5u_cube m]; norm_num
          rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, psum_succ, psum_succ, psum_succ, ih,
            show 3 * m + 1 + 1 = 3 * m + 2 by ring, show 3 * m + 2 + 1 = 3 * m + 3 by ring,
            e1, e2, e3, psum_succ]
          push_cast
          linarith [expand]
    refine harmonic_not_summable ((boundedness_criterion (fun n hn => by positivity)).mpr
      ⟨M / 6, fun m => ?_⟩)
    have h1 := abs_le.mp (hM (3 * m))
    rw [key m] at h1
    linarith [h1.1]

/-! ## Problem 6 (new): `aₙ = f(1/n)` -/

/-- **Problem 6(a)** (new).  If `f` is continuous at `0` and `∑ f(1/n)` converges, then
`f(0) = 0`. -/
theorem problem6_a {f : ℝ → ℝ} (hf : ContinuousAtPoint f 0)
    (h : IsSummable (fun n => f (1 / (n : ℝ)))) : f 0 = 0 := by
  have h1 : SeqLim (fun n => f (1 / (n : ℝ))) (f 0) := seqLim_comp_cont hf lim_inv_nat
  exact seqLim_unique h1 (vanishing h)

/-- If `g'(0) = e > 0` then `∑ g(1/n)` cannot converge: eventually `g(1/n) ≥ (e/2)·(1/n)`. -/
theorem p6_pos_diverges {g : ℝ → ℝ} {e : ℝ} (hg : HasDerivAtPoint g 0 e) (he : 0 < e)
    (hs : IsSummable (fun n => g (1 / (n : ℝ)))) : False := by
  have hg0 : g 0 = 0 :=
    problem6_a (Bridge.of_continuousAt (Bridge.to_hasDerivAt hg).continuousAt) hs
  obtain ⟨δ, hδ, hD⟩ := hg (e / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hbig : ∀ n : ℕ, N < n → e / 2 * (1 / (n : ℝ)) ≤ g (1 / (n : ℝ)) := by
    intro n hn
    have hn1 : (0 : ℝ) < n := by
      have : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le N) hn
      exact_mod_cast this
    have hNn : (N : ℝ) < n := by exact_mod_cast hn
    have hlt : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hn1]
      have h1 : 1 / δ < (n : ℝ) := lt_trans hN hNn
      rw [div_lt_iff₀ hδ] at h1; linarith
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have h2 := hD (1 / (n : ℝ)) (by rw [sub_zero, abs_of_pos hpos]; exact hpos)
      (by rw [sub_zero, abs_of_pos hpos]; exact hlt)
    simp only [zero_add, hg0, sub_zero] at h2
    rw [abs_lt] at h2
    have h3 : e / 2 < g (1 / (n : ℝ)) / (1 / (n : ℝ)) := by linarith [h2.1]
    rw [lt_div_iff₀ hpos] at h3
    linarith
  exact comparison_diverges N (fun n hn => by positivity) hbig
    (fun hc => harmonic_not_summable (by
      have := sumsTo_const_mul (2 / e) (sumsTo_ssum hc)
      refine ⟨_, sumsTo_congr (fun n hn => ?_) this⟩
      field_simp)) hs

/-- **Problem 6(b)** (new).  If `f'(0)` exists and `∑ f(1/n)` converges, then `f'(0) = 0`. -/
theorem problem6_b {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAtPoint f 0 d)
    (h : IsSummable (fun n => f (1 / (n : ℝ)))) : d = 0 := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · exfalso
    have hneg' : HasDerivAtPoint (fun x => -f x) 0 (-d) := by
      intro ε hε
      obtain ⟨δ, hδ, hD⟩ := hd ε hε
      refine ⟨δ, hδ, fun x hx1 hx2 => ?_⟩
      have := hD x hx1 hx2
      rw [show (-f (0 + x) - -f 0) / x - -d = -((f (0 + x) - f 0) / x - d) by ring, abs_neg]
      exact this
    exact p6_pos_diverges hneg' (by linarith) (isSummable_neg_iff.mpr h)
  · rfl
  · exact absurd (p6_pos_diverges hd hpos h) not_false

/-- **Problem 6(c)** (new).  If `f''(0)` exists and `f(0) = f'(0) = 0`, then `∑ f(1/n)`
converges. -/
theorem problem6_c {f f' : ℝ → ℝ} {d : ℝ} (hf : HasSecondDerivAtPoint f f' 0 d)
    (h0 : f 0 = 0) (h1 : f' 0 = 0) : IsSummable (fun n => f (1 / (n : ℝ))) := by
  obtain ⟨hderiv, hsecond⟩ := hf
  obtain ⟨δ, hδ, hD⟩ := hsecond 1 one_pos
  -- `|f'(t)| ≤ (|d| + 1)|t|` for `|t| < δ`
  have hbound : ∀ t : ℝ, |t| < δ → |f' t| ≤ (|d| + 1) * |t| := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | hne
    · simp [h1]
    · have hpos : 0 < |t| := abs_pos.mpr hne
      have hx := hD t (by rwa [sub_zero]) (by rwa [sub_zero])
      simp only [zero_add, h1, sub_zero] at hx
      have h2 : |f' t / t| ≤ |d| + 1 := by
        have := (abs_sub_abs_le_abs_sub (f' t / t) d).trans_lt hx
        linarith
      rw [abs_div, div_le_iff₀ hpos] at h2
      exact h2
  -- hence `|f(x)| ≤ (|d| + 1)x²` for `|x| < δ`
  have hfb : ∀ x : ℝ, |x| < δ → |f x| ≤ (|d| + 1) * x ^ 2 := by
    intro x hx
    have hF := fun y => Bridge.to_hasDerivAt (hderiv y)
    set r := |x| with hr
    have hs : Convex ℝ (Icc (-r) r) := convex_Icc _ _
    have hmem : ∀ t ∈ Icc (-r) r, |t| ≤ r := fun t ht => abs_le.mpr ⟨ht.1, ht.2⟩
    have hb2 : ∀ t ∈ Icc (-r) r, ‖f' t‖ ≤ (|d| + 1) * r := by
      intro t ht
      have h3 : |t| ≤ r := hmem t ht
      have := hbound t (lt_of_le_of_lt h3 hx)
      have hd0 : (0 : ℝ) ≤ |d| + 1 := by positivity
      calc ‖f' t‖ = |f' t| := rfl
        _ ≤ (|d| + 1) * |t| := this
        _ ≤ (|d| + 1) * r := mul_le_mul_of_nonneg_left h3 hd0
    have h0mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by simp [hr, abs_nonneg], by simp [hr, abs_nonneg]⟩
    have hxmem : x ∈ Icc (-r) r := ⟨neg_abs_le x, le_abs_self x⟩
    have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hF t).hasDerivWithinAt) hb2 h0mem hxmem
    rw [h0, sub_zero] at this
    calc |f x| = ‖f x‖ := rfl
      _ ≤ (|d| + 1) * r * ‖x - 0‖ := this
      _ = (|d| + 1) * x ^ 2 := by
          rw [sub_zero]
          show (|d| + 1) * |x| * |x| = (|d| + 1) * x ^ 2
          rw [mul_assoc, ← abs_mul, ← sq, abs_sq]
  -- comparison with `∑ 1/n²`
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hsq : IsSummable (fun n => (|d| + 1) * (1 / (n : ℝ) ^ (2 : ℝ))) := by
    have := (p_series 2).mpr (by norm_num)
    exact ⟨_, sumsTo_const_mul (|d| + 1) (sumsTo_ssum this)⟩
  refine theorem5 (comparison_eventually N (fun n _ => abs_nonneg _) (fun n hn => ?_) hsq)
  have hn1 : (0 : ℝ) < n := by
    have : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le N) hn
    exact_mod_cast this
  have hNn : (N : ℝ) < n := by exact_mod_cast hn
  have hlt : |1 / (n : ℝ)| < δ := by
    rw [abs_of_pos (by positivity), div_lt_iff₀ hn1]
    have h1 : 1 / δ < (n : ℝ) := lt_trans hN hNn
    rw [div_lt_iff₀ hδ] at h1; linarith
  have := hfb (1 / (n : ℝ)) hlt
  have he : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, div_pow, one_pow]
  rwa [he] at this

/-- **Problem 6(d)** (new).  `∑ f(1/n)` can converge although `f'(0)` does not exist:
take `f(x) = x·sin(π/x)`. -/
theorem problem6_d : ∃ f : ℝ → ℝ, ContinuousAtPoint f 0 ∧ f 0 = 0 ∧
    IsSummable (fun n => f (1 / (n : ℝ))) ∧ ¬ ∃ d, HasDerivAtPoint f 0 d := by
  refine ⟨fun x => x * Real.sin (Real.pi / x), fun ε hε => ⟨ε, hε, fun y hy => ?_⟩, by simp, ?_, ?_⟩
  · simp only [Real.div_zero, Real.sin_zero, mul_zero, sub_zero, zero_mul]
    calc |y * Real.sin (Real.pi / y)| = |y| * |Real.sin (Real.pi / y)| := abs_mul _ _
      _ ≤ |y| * 1 := by
          refine mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ < ε := by rw [mul_one]; simpa using hy
  · -- every term is `0`
    refine ⟨0, sumsTo_congr (b := fun n : ℕ => (1 / (n : ℝ)) * Real.sin (Real.pi / (1 / (n : ℝ))))
      (fun n hn => ?_) (by simpa using (sumsTo_ssum (a := fun _ : ℕ => (0 : ℝ))
        ⟨0, by simpa using seqLim_const (0 : ℝ)⟩))⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_one_div, show Real.pi * (n : ℝ) = (n : ℕ) * Real.pi by ring]
    rw [Real.sin_nat_mul_pi]
    ring
  · rintro ⟨d, hd⟩
    obtain ⟨δ, hδ, hD⟩ := hd (1 / 2) (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ + 1)
    have hk0 : (0 : ℝ) < k := by
      have : (0 : ℝ) < 1 / δ + 1 := by positivity
      linarith
    have hkδ : ∀ y : ℝ, 0 < y → y ≤ 1 / (k : ℝ) → y < δ := by
      intro y hy hle
      have h1 : 1 / δ < (k : ℝ) := by linarith
      have : 1 / (k : ℝ) < δ := by
        rw [div_lt_iff₀ hk0]; rw [div_lt_iff₀ hδ] at h1; linarith
      linarith
    -- the difference quotient is `sin (π/y)`
    have hquot : ∀ y : ℝ, y ≠ 0 →
        ((fun x : ℝ => x * Real.sin (Real.pi / x)) (0 + y) -
          (fun x : ℝ => x * Real.sin (Real.pi / x)) 0) / y = Real.sin (Real.pi / y) := by
      intro y hy
      simp only [zero_add, Real.div_zero, Real.sin_zero, mul_zero, sub_zero]
      field_simp
    -- `y = 1/k` gives quotient `0`
    have h1 : |(0 : ℝ) - d| < 1 / 2 := by
      have hy : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have := hD (1 / (k : ℝ)) (by rw [sub_zero, abs_of_pos hy]; exact hy)
        (by rw [sub_zero, abs_of_pos hy]; exact hkδ _ hy le_rfl)
      rwa [hquot _ (ne_of_gt hy), one_div_one_div,
        show Real.pi * (k : ℝ) = (k : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi] at this
    -- `y = 2/(4k+1)` gives quotient `1`
    have h2 : |(1 : ℝ) - d| < 1 / 2 := by
      set y : ℝ := 2 / (4 * (k : ℝ) + 1) with hy'
      have hy : (0 : ℝ) < y := by rw [hy']; positivity
      have hle : y ≤ 1 / (k : ℝ) := by
        rw [hy', div_le_div_iff₀ (by positivity) hk0]; linarith
      have := hD y (by rw [sub_zero, abs_of_pos hy]; exact hy)
        (by rw [sub_zero, abs_of_pos hy]; exact hkδ _ hy hle)
      rw [hquot _ (ne_of_gt hy)] at this
      have hval : Real.pi / y = 2 * (k : ℝ) * Real.pi + Real.pi / 2 := by
        rw [hy']; field_simp; ring
      rw [hval, show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi_add, Real.sin_pi_div_two] at this
      exact this
    rw [zero_sub, abs_neg] at h1
    rcases abs_lt.mp h1 with ⟨-, hb⟩
    rcases abs_lt.mp h2 with ⟨ha, -⟩
    linarith

/-- **Problem 6(e)** (new).  `f(0) = f'(0) = 0` does not force `∑ f(1/n)` to converge:
take `f(x) = -x/log x`, for which `f(1/n) = 1/(n log n)`. -/
theorem problem6_e : ∃ f : ℝ → ℝ, ContinuousAtPoint f 0 ∧ f 0 = 0 ∧
    HasDerivAtPoint f 0 0 ∧ ¬ IsSummable (fun n => f (1 / (n : ℝ))) := by
  refine ⟨fun x => -x / Real.log x, ?_, by simp, ?_, ?_⟩
  all_goals sorry

end Chapter23
end Fourth
end Spivak
