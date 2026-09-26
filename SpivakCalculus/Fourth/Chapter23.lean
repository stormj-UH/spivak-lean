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
  omits a given digit form a convergent series (`problem11_digit`, `problem11_a`), and so do
  the reciprocals of the numbers that do not use all ten digits (`problem11_b`).
* **Problem 28** (changed and enlarged): infinite products are now written `∏ bₙ` with
  `bₙ > 0` (`problem28_a`, `problem28_b`; part (c) is unchanged, `Chapter23.problem25_c`), and
  the new parts (d), (e), (f) relate `∑ log(1 + aₙ)` to `∑ aₙ` and `∑ aₙ²` (`log_gap_bounds`,
  `problem28_d1`, `problem28_d2`), give a convergent `∑ aₙ` with a divergent product
  (`problem28_e`), and a divergent `∑ aₙ` with `∏ (1 + aₙ) = 1` (`problem28_f`).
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
  rw [Real.rpow_neg_one]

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
          rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, psum_succ, psum_succ, psum_succ, ih,
            show 3 * m + 1 + 1 = 3 * m + 2 by ring, show 3 * m + 2 + 1 = 3 * m + 3 by ring,
            e1, e2, e3, psum_succ,
            show (-2 * p5u m) ^ 3 = -8 * (p5u m ^ 3) by ring, p5u_cube m]
          push_cast
          ring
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
take `f(x) = x·sin(π/x)`, for which every `f(1/n)` is `0`. -/
theorem problem6_d : ∃ f : ℝ → ℝ, ContinuousAtPoint f 0 ∧ f 0 = 0 ∧
    IsSummable (fun n => f (1 / (n : ℝ))) ∧ ¬ ∃ d, HasDerivAtPoint f 0 d := by
  set f : ℝ → ℝ := fun x => x * Real.sin (Real.pi / x) with hfdef
  have hf0 : f 0 = 0 := by simp [hfdef]
  have hfbd : ∀ y : ℝ, |f y| ≤ |y| := by
    intro y
    calc |f y| = |y| * |Real.sin (Real.pi / y)| := by rw [hfdef]; exact abs_mul _ _
      _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |y| := mul_one _
  have hzeros : ∀ n : ℕ, f (1 / (n : ℝ)) = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hfdef]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : Real.pi / (1 / (n : ℝ)) = (n : ℕ) * Real.pi := by field_simp
      rw [hfdef]
      simp only [this, Real.sin_nat_mul_pi, mul_zero]
  refine ⟨f, fun ε hε => ⟨ε, hε, fun y hy => ?_⟩, hf0, ?_, ?_⟩
  · rw [hf0, sub_zero]
    exact lt_of_le_of_lt (hfbd y) (by simpa using hy)
  · refine ⟨0, ?_⟩
    show SeqLim (psum fun n => f (1 / (n : ℝ))) 0
    have he : (psum fun n => f (1 / (n : ℝ))) = fun _ => (0 : ℝ) :=
      funext fun n => Finset.sum_eq_zero fun i _ => hzeros i
    rw [he]; exact seqLim_const 0
  · rintro ⟨d, hd⟩
    obtain ⟨δ, hδ, hD⟩ := hd (1 / 2) (by norm_num)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ + 1)
    have hk0 : (0 : ℝ) < k := by
      have : (0 : ℝ) < 1 / δ + 1 := by positivity
      linarith
    have hkδ : ∀ y : ℝ, 0 < y → y ≤ 1 / (k : ℝ) → y < δ := by
      intro y hy hle
      have h1 : 1 / δ < (k : ℝ) := by linarith
      have h2 : 1 / (k : ℝ) < δ := by
        rw [div_lt_iff₀ hk0]; rw [div_lt_iff₀ hδ] at h1; linarith
      linarith
    have hquot : ∀ y : ℝ, 0 < y → y ≤ 1 / (k : ℝ) → |Real.sin (Real.pi / y) - d| < 1 / 2 := by
      intro y hy hle
      have h := hD y (by rw [sub_zero, abs_of_pos hy]; exact hy)
        (by rw [sub_zero, abs_of_pos hy]; exact hkδ y hy hle)
      simp only [zero_add, hf0, sub_zero] at h
      have he : f y / y = Real.sin (Real.pi / y) := by
        rw [hfdef]; field_simp
      rwa [he] at h
    have h1 : |(0 : ℝ) - d| < 1 / 2 := by
      have hy : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have := hquot (1 / (k : ℝ)) hy le_rfl
      have he : Real.pi / (1 / (k : ℝ)) = (k : ℕ) * Real.pi := by
        field_simp
      rwa [he, Real.sin_nat_mul_pi] at this
    have h2 : |(1 : ℝ) - d| < 1 / 2 := by
      have hy : (0 : ℝ) < 2 / (4 * (k : ℝ) + 1) := by positivity
      have hle : 2 / (4 * (k : ℝ) + 1) ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk0]; linarith
      have := hquot _ hy hle
      have he : Real.pi / (2 / (4 * (k : ℝ) + 1)) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
        field_simp; ring
      rw [he, (Real.sin_periodic.nat_mul k) (Real.pi / 2), Real.sin_pi_div_two] at this
      exact this
    rw [zero_sub, abs_neg] at h1
    have c1 := abs_lt.mp h1
    have c2 := abs_lt.mp h2
    linarith [c1.2, c2.2]

/-- **Problem 6(e)** (new).  `f(0) = f'(0) = 0` does not force `∑ f(1/n)` to converge:
take `f(x) = -x/log x`, for which `f(1/n) = 1/(n log n)`. -/
theorem problem6_e : ∃ f : ℝ → ℝ, ContinuousAtPoint f 0 ∧ f 0 = 0 ∧
    HasDerivAtPoint f 0 0 ∧ ¬ IsSummable (fun n => f (1 / (n : ℝ))) := by
  set f : ℝ → ℝ := fun x => -x / Real.log x with hfdef
  have hf0 : f 0 = 0 := by simp [hfdef]
  -- the difference quotient is `-1/log y`
  have hquot : ∀ y : ℝ, y ≠ 0 → (f (0 + y) - f 0) / y = -(1 / Real.log y) := by
    intro y hy
    rw [zero_add, hf0, sub_zero, hfdef]
    field_simp
  have hlogbig : ∀ (c : ℝ), 0 < c → ∀ y : ℝ, y ≠ 0 → |y| < Real.exp (-c) → c < |Real.log y| := by
    intro c hc y hy hsmall
    rw [← Real.log_abs]
    have hpos : 0 < |y| := abs_pos.mpr hy
    have : Real.log |y| < -c := by
      calc Real.log |y| < Real.log (Real.exp (-c)) := Real.log_lt_log hpos hsmall
        _ = -c := Real.log_exp _
    rw [abs_of_neg (by linarith)]
    linarith
  refine ⟨f, ?_, hf0, ?_, ?_⟩
  · -- continuity at `0`
    intro ε hε
    refine ⟨min ε (Real.exp (-1)), lt_min hε (Real.exp_pos _), fun y hy => ?_⟩
    rw [sub_zero] at hy
    rcases eq_or_ne y 0 with rfl | hne
    · simpa using hε
    · have h1 : |y| < ε := lt_of_lt_of_le hy (min_le_left _ _)
      have h2 : |y| < Real.exp (-1) := lt_of_lt_of_le hy (min_le_right _ _)
      have h3 : (1 : ℝ) < |Real.log y| := hlogbig 1 one_pos y hne h2
      have h4 : |f y| = |y| / |Real.log y| := by
        rw [hfdef]; simp [abs_div]
      rw [hf0, sub_zero, h4]
      calc |y| / |Real.log y| ≤ |y| / 1 := by
            apply div_le_div_of_nonneg_left (abs_nonneg y) one_pos h3.le
        _ = |y| := div_one _
        _ < ε := h1
  · -- the derivative at `0` is `0`
    intro ε hε
    refine ⟨Real.exp (-(1 / ε)), Real.exp_pos _, fun y hy1 hy2 => ?_⟩
    rw [sub_zero] at hy1 hy2
    have hne : y ≠ 0 := by
      intro h; rw [h] at hy1; simp at hy1
    have h3 : 1 / ε < |Real.log y| := hlogbig (1 / ε) (by positivity) y hne hy2
    have hL : Real.log y ≠ 0 := by
      intro h; rw [h] at h3; simp at h3; linarith [one_div_pos.mpr hε]
    show |(fun h => (f (0 + h) - f 0) / h) y - 0| < ε
    simp only []
    rw [hquot y hne, sub_zero, abs_neg, abs_div, abs_one]
    rw [div_lt_iff₀ (abs_pos.mpr hL)]
    rw [div_lt_iff₀ hε] at h3
    linarith
  · -- `f(1/n) = 1/(n log n)` is not summable
    have hval : ∀ n : ℕ, f (1 / (n : ℝ)) = 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
      intro n
      rw [hfdef]
      simp only [one_div, Real.log_inv, neg_div_neg_eq, div_div]
      rw [div_eq_mul_inv, ← mul_inv]
    intro hsum
    refine Chapter23.problem1_xv ?_
    have h1 : IsSummable (fun n : ℕ => 1 / ((n : ℝ) * Real.log (n : ℝ))) := by
      refine (isSummable_congr (fun n hn => ?_)).mp hsum
      exact hval n
    have h2 := (isSummable_shift_iff (a := fun n : ℕ => 1 / ((n : ℝ) * Real.log (n : ℝ))) 1).mpr h1
    exact h2

/-! ## Problem 8 (changed): the Leibniz estimate -/

/-- **Problem 8** (4th ed.).  The 4th edition replaces the 3rd edition's `< a_N` by
`< a_{N+1}`, but the *strict* inequality is still false: for `1, 1, 0, 0, …` and `N = 1` the
error is `1 = a₂`.  The sharp estimate `≤ a_{N+1}` is `Chapter23.problem6`.

**Correction to Spivak (4th ed.):** the estimate must be `≤ a_{N+1}`, not `< a_{N+1}`. -/
theorem problem8_strict_false :
    ¬ ∀ a : ℕ → ℝ, (∀ n ≥ 1, a (n + 1) ≤ a n) → (∀ n ≥ 1, 0 ≤ a n) → SeqLim a 0 →
      ∀ N ≥ 1, |ssum (alt a) - psum (alt a) N| < a (N + 1) := by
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

/-! ## Problem 11 (new): reciprocals of the numbers missing a digit -/

open Classical in
/-- `1/n` if the decimal representation of `n` omits the digit `c`, and `0` otherwise. -/
noncomputable def missingF (c n : ℕ) : ℝ := if c ∈ Nat.digits 10 n then 0 else 1 / (n : ℝ)

open Classical in
/-- The `d`-digit numbers omitting `c`. -/
noncomputable def kBlock (c d : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ d) (10 ^ (d + 1))).filter (fun n => c ∉ Nat.digits 10 n)

theorem kBlock_card {c : ℕ} (hc : c < 10) (d : ℕ) : (kBlock c d).card ≤ 9 ^ (d + 1) := by
  classical
  induction d with
  | zero =>
      have hsub : kBlock c 0 ⊆ Finset.Ico 1 10 := by
        intro n hn
        have := (Finset.mem_filter.mp hn).1
        simpa using this
      calc (kBlock c 0).card ≤ (Finset.Ico 1 10).card := Finset.card_le_card hsub
        _ = 9 := by decide
        _ ≤ 9 ^ (0 + 1) := by norm_num
  | succ d ih =>
      set D : Finset ℕ := (Finset.range 10).erase c with hD
      have hsub : kBlock c (d + 1) ⊆ (kBlock c d ×ˢ D).image (fun p => 10 * p.1 + p.2) := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn1
        have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hlo
        have hdig : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
          Nat.digits_def' (by norm_num) hnpos
        have hne : c ≠ n % 10 := by
          intro h; exact hn2 (by rw [hdig, h]; exact List.mem_cons_self)
        have hnot : c ∉ Nat.digits 10 (n / 10) := by
          intro h; exact hn2 (by rw [hdig]; exact List.mem_cons_of_mem _ h)
        refine Finset.mem_image.mpr ⟨(n / 10, n % 10), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hnot⟩
          · have : 10 ^ (d + 1) ≤ n := hlo
            omega
          · have : n < 10 ^ (d + 2) := hhi
            have h10 : 10 ^ (d + 2) = 10 ^ (d + 1) * 10 := by ring
            omega
        · exact Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_range.mpr (by omega)⟩
        · simp only []
          omega
      have hDcard : D.card = 9 := by
        rw [hD, Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]
      calc (kBlock c (d + 1)).card ≤ ((kBlock c d ×ˢ D).image (fun p => 10 * p.1 + p.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (kBlock c d ×ˢ D).card := Finset.card_image_le
        _ = (kBlock c d).card * D.card := Finset.card_product _ _
        _ ≤ 9 ^ (d + 1) * 9 := by rw [hDcard]; exact Nat.mul_le_mul_right 9 ih
        _ = 9 ^ (d + 2) := by ring

theorem missingF_nonneg (c n : ℕ) : 0 ≤ missingF c n := by
  unfold missingF; split_ifs
  · exact le_rfl
  · positivity

theorem kempner_block {c : ℕ} (hc : c < 10) (d : ℕ) :
    ∑ n ∈ Finset.Ico (10 ^ d) (10 ^ (d + 1)), missingF c n ≤ 9 * (9 / 10 : ℝ) ^ d := by
  classical
  have h1 : ∑ n ∈ Finset.Ico (10 ^ d) (10 ^ (d + 1)), missingF c n
      = ∑ n ∈ kBlock c d, (1 / (n : ℝ)) := by
    rw [kBlock, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold missingF
    by_cases h : c ∈ Nat.digits 10 n
    · rw [if_pos h, if_neg (by simpa using h)]
    · rw [if_neg h, if_pos (by simpa using h)]
  have h2 : ∀ n ∈ kBlock c d, (1 / (n : ℝ)) ≤ 1 / (10 : ℝ) ^ d := by
    intro n hn
    have hlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    have : ((10 : ℝ)) ^ d ≤ (n : ℝ) := by
      have : ((10 ^ d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
      simpa using this
    exact one_div_le_one_div_of_le (by positivity) this
  have h3 := Finset.sum_le_card_nsmul _ _ _ h2
  rw [h1]
  refine le_trans h3 ?_
  rw [nsmul_eq_mul]
  have h4 : ((kBlock c d).card : ℝ) ≤ 9 ^ (d + 1) := by exact_mod_cast kBlock_card hc d
  calc ((kBlock c d).card : ℝ) * (1 / (10 : ℝ) ^ d) ≤ (9 : ℝ) ^ (d + 1) * (1 / (10 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 9 * (9 / 10 : ℝ) ^ d := by rw [div_pow]; ring

theorem kempner_partial {c : ℕ} (hc : c < 10) (D : ℕ) :
    ∑ n ∈ Finset.Ico 1 (10 ^ D), missingF c n ≤ 90 * (1 - (9 / 10 : ℝ) ^ D) := by
  induction D with
  | zero => simp
  | succ D ih =>
      have hsplit : ∑ n ∈ Finset.Ico 1 (10 ^ (D + 1)), missingF c n
          = (∑ n ∈ Finset.Ico 1 (10 ^ D), missingF c n)
            + ∑ n ∈ Finset.Ico (10 ^ D) (10 ^ (D + 1)), missingF c n := by
        rw [Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by norm_num))
          (Nat.pow_le_pow_right (by norm_num) (by omega))]
      rw [hsplit]
      have hb := kempner_block hc D
      have : (90 : ℝ) * (1 - (9 / 10 : ℝ) ^ D) + 9 * (9 / 10 : ℝ) ^ D
          = 90 * (1 - (9 / 10 : ℝ) ^ (D + 1)) := by
        rw [pow_succ]; ring
      linarith

/-- **Problem 11(a)** (new in the 4th edition), for an arbitrary digit `c`: the sum of the
reciprocals of the natural numbers whose decimal representation omits `c` converges. -/
theorem problem11_digit {c : ℕ} (hc : c < 10) : IsSummable (missingF c) := by
  refine (boundedness_criterion (fun n _ => missingF_nonneg c n)).mpr ⟨90, fun N => ?_⟩
  have hsub : Finset.Icc 1 N ⊆ Finset.Ico 1 (10 ^ N) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_Ico.mpr ⟨h1, lt_of_le_of_lt h2 ?_⟩
    exact Nat.lt_pow_self (by norm_num)
  have h1 : psum (missingF c) N ≤ ∑ n ∈ Finset.Ico 1 (10 ^ N), missingF c n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => missingF_nonneg c i)
  have h2 := kempner_partial hc N
  have h3 : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ N := by positivity
  linarith

/-- **Problem 11(a)** (new in the 4th edition): the reciprocals of the natural numbers with no
`9` in their decimal representation form a convergent series. -/
theorem problem11_a : IsSummable (missingF 9) := problem11_digit (by norm_num)

/-- A finite sum of summable series is summable. -/
theorem isSummable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, IsSummable (f i)) : IsSummable (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, ?_⟩
      show SeqLim (psum fun _ : ℕ => (0 : ℝ)) 0
      have he : (psum fun _ : ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) :=
        funext fun n => by simp [psum]
      rw [he]; exact seqLim_const 0
  | insert a s ha ih =>
      obtain ⟨L, hL⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨L', hL'⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      refine ⟨L + L', sumsTo_congr (b := fun n => ∑ i ∈ insert a s, f i n) (fun n _ => ?_)
        (sumsTo_add hL hL')⟩
      rw [Finset.sum_insert ha]

open Classical in
/-- `1/n` if `n` does not use all ten digits, and `0` otherwise. -/
noncomputable def notAllDigits (n : ℕ) : ℝ :=
  if ∀ c < 10, c ∈ Nat.digits 10 n then 0 else 1 / (n : ℝ)

/-- **Problem 11(b)** (new in the 4th edition): the reciprocals of the natural numbers that do
not use all ten digits also form a convergent series. -/
theorem problem11_b : IsSummable notAllDigits := by
  classical
  have hsum : IsSummable (fun n => ∑ c ∈ Finset.range 10, missingF c n) :=
    isSummable_finset_sum _ _ fun c hc => problem11_digit (Finset.mem_range.mp hc)
  refine theorem1 (fun n _ => ?_) (fun n hn => ?_) hsum
  · unfold notAllDigits; split_ifs
    · exact le_rfl
    · positivity
  · unfold notAllDigits
    split_ifs with h
    · exact Finset.sum_nonneg fun c _ => missingF_nonneg c n
    · push_neg at h
      obtain ⟨c, hc10, hcn⟩ := h
      have hmem : c ∈ Finset.range 10 := Finset.mem_range.mpr hc10
      have hval : missingF c n = 1 / (n : ℝ) := by
        unfold missingF; rw [if_neg hcn]
      calc (1 : ℝ) / (n : ℝ) = missingF c n := hval.symm
        _ ≤ ∑ c ∈ Finset.range 10, missingF c n :=
            Finset.single_le_sum (fun i _ => missingF_nonneg i n) hmem

/-! ## Problem 28 (changed and enlarged): infinite products -/

/-- **Problem 28(a)** (4th ed.).  If `∏ bₙ` converges then `bₙ → 1`.  (The 3rd edition wrote
the product as `∏ (1 + aₙ)` and concluded `aₙ → 0`: `Chapter23.problem25_a`.) -/
theorem problem28_a {b : ℕ → ℝ} (h : ProdConverges b) : SeqLim b 1 := by
  have h' : ProdConverges (fun n => 1 + (b n - 1)) := by simpa using h
  have h1 := Chapter23.problem25_a h'
  have h2 := seqLim_add h1 (seqLim_const 1)
  simpa using h2

/-- **Problem 28(b)** (4th ed.).  For `bₙ > 0`, `∏ bₙ` converges iff `∑ log bₙ` converges. -/
theorem problem28_b {b : ℕ → ℝ} (hpos : ∀ n ≥ 1, 0 < b n) :
    ProdConverges b ↔ IsSummable (fun n => Real.log (b n)) := by
  have h := Chapter23.problem25_b (a := fun n => b n - 1) (by simpa using hpos)
  simpa using h

/-- A function vanishing at `0` whose derivative has the sign of `t` is `≥ 0` on `[-r, r]`. -/
theorem p28_nonneg_of_deriv_sign {φ φ' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ t ∈ Icc (-r) r, HasDerivAt φ (φ' t) t) (h0 : φ 0 = 0)
    (hsign : ∀ t ∈ Icc (-r) r, 0 ≤ t * φ' t) : ∀ x ∈ Icc (-r) r, 0 ≤ φ x := by
  intro x hx
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hsub : ∀ t ∈ Icc x 0, t ∈ Icc (-r) r := fun t ht =>
      ⟨le_trans hx.1 ht.1, le_trans ht.2 (le_of_lt hr)⟩
    obtain ⟨ξ, hξ, hv⟩ := exists_hasDerivAt_eq_slope φ φ' hneg
      (fun t ht => (hd t (hsub t ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hsub t ⟨ht.1.le, ht.2.le⟩))
    have hmem : ξ ∈ Icc (-r) r := hsub ξ ⟨hξ.1.le, hξ.2.le⟩
    have hs := hsign ξ hmem
    have hφ' : φ' ξ ≤ 0 := nonpos_of_mul_nonneg_right hs hξ.2
    rw [h0, eq_div_iff (by linarith)] at hv
    nlinarith [hv]
  · rw [h0]
  · have hsub : ∀ t ∈ Icc (0:ℝ) x, t ∈ Icc (-r) r := fun t ht =>
      ⟨le_trans (by linarith) ht.1, le_trans ht.2 hx.2⟩
    obtain ⟨ξ, hξ, hv⟩ := exists_hasDerivAt_eq_slope φ φ' hpos
      (fun t ht => (hd t (hsub t ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hsub t ⟨ht.1.le, ht.2.le⟩))
    have hmem : ξ ∈ Icc (-r) r := hsub ξ ⟨hξ.1.le, hξ.2.le⟩
    have hs := hsign ξ hmem
    have hφ' : 0 ≤ φ' ξ := nonneg_of_mul_nonneg_right hs hξ.1
    rw [h0, sub_zero, eq_div_iff (by linarith)] at hv
    nlinarith [hv]

/-- The Taylor estimate of **Problem 28(d)**: for `|x| ≤ 1/8`,
`x²/4 ≤ x - log(1 + x) ≤ 3x²/4`. -/
theorem log_gap_bounds {x : ℝ} (hx : |x| ≤ 1 / 8) :
    x ^ 2 / 4 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ 3 * x ^ 2 / 4 := by
  have hb := abs_le.mp hx
  have hmem : x ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := ⟨hb.1, hb.2⟩
  have hlog : ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8),
      HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
    intro t ht
    have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    exact (((hasDerivAt_id' (x := t)).const_add (1 : ℝ))).log hp.ne'
  have hlow := p28_nonneg_of_deriv_sign (φ := fun y => y - Real.log (1 + y) - y ^ 2 / 4)
    (φ' := fun t => 1 - 1 / (1 + t) - t / 2) (r := 1 / 8) (by norm_num) ?_ (by norm_num) ?_ x hmem
  have hhigh := p28_nonneg_of_deriv_sign (φ := fun y => 3 * y ^ 2 / 4 - (y - Real.log (1 + y)))
    (φ' := fun t => 3 * t / 2 - (1 - 1 / (1 + t))) (r := 1 / 8) (by norm_num) ?_ (by norm_num) ?_ x hmem
  · constructor <;> linarith
  · intro t ht
    have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun y : ℝ => 3 * y ^ 2 / 4) (3 * t / 2) t := by
      have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have := (h0.const_mul (3 / 4 : ℝ)).congr_deriv (show (3 / 4 : ℝ) * (2 * t) = 3 * t / 2 by ring)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards with y using by ring
    exact h1.sub (((hasDerivAt_id' (x := t)).sub (hlog t ht)))
  · intro t ht
    have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h2 : 0 ≤ t ^ 2 * ((1 + 3 * t) / (2 * (1 + t))) := by
      have : (0 : ℝ) ≤ 1 + 3 * t := by linarith [ht.1]
      positivity
    have he : t * (3 * t / 2 - (1 - 1 / (1 + t))) = t ^ 2 * ((1 + 3 * t) / (2 * (1 + t))) := by
      field_simp; ring
    rw [he]; exact h2
  · intro t ht
    have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (t / 2) t := by
      have := (hasDerivAt_pow 2 t).div_const (4 : ℝ)
      refine this.congr_deriv ?_
      push_cast; ring
    exact ((hasDerivAt_id' (x := t)).sub (hlog t ht)).sub h1
  · intro t ht
    have hp : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h2 : 0 ≤ t ^ 2 * ((1 - t) / (2 * (1 + t))) := by
      have : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
      positivity
    have he : t * (1 - 1 / (1 + t) - t / 2) = t ^ 2 * ((1 - t) / (2 * (1 + t))) := by
      field_simp; ring
    rw [he]; exact h2

/-- If `∑ aₙ²` converges then `aₙ → 0`. -/
theorem seqLim_zero_of_sq {a : ℕ → ℝ} (h : IsSummable (fun n => a n ^ 2)) : SeqLim a 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := vanishing h (min (ε ^ 2) ε) (lt_min (by positivity) hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [sub_zero]
  by_contra hcon
  push_neg at hcon
  have h2 : ε ^ 2 ≤ a n ^ 2 := by
    rw [← sq_abs (a n)]; exact pow_le_pow_left₀ hε.le hcon 2
  have := lt_of_le_of_lt h2 (lt_of_lt_of_le h1 (min_le_left _ _))
  exact lt_irrefl _ this

section P28d
variable {a : ℕ → ℝ}

/-- With `g n = aₙ - log(1 + aₙ)`: once `|aₙ| ≤ 1/8`, `aₙ²/4 ≤ g n ≤ 3aₙ²/4`. -/
theorem p28_gap_summable {N : ℕ} (hsmall : ∀ n, N < n → |a n| ≤ 1 / 8)
    (hsq : IsSummable (fun n => a n ^ 2)) :
    IsSummable (fun n => a n - Real.log (1 + a n)) := by
  have h3 : IsSummable (fun n => 3 * a n ^ 2 / 4) := by
    refine ⟨_, sumsTo_congr (b := fun n => 3 * a n ^ 2 / 4) (fun n hn => by ring)
      (sumsTo_const_mul (3 / 4) (sumsTo_ssum hsq))⟩
  refine comparison_eventually N (fun n hn => ?_) (fun n hn => ?_) h3
  · have := (log_gap_bounds (hsmall n hn)).1
    nlinarith [sq_nonneg (a n)]
  · exact (log_gap_bounds (hsmall n hn)).2

/-- **Problem 28(d)**, first half (4th ed.).  If every `aₙ > -1` and `∑ aₙ` converges, then
`∑ log(1 + aₙ)` converges iff `∑ aₙ²` converges. -/
theorem problem28_d1 (hgt : ∀ n ≥ 1, -1 < a n) (ha : IsSummable a) :
    IsSummable (fun n => Real.log (1 + a n)) ↔ IsSummable (fun n => a n ^ 2) := by
  obtain ⟨N, hN⟩ := vanishing ha (1 / 8) (by norm_num)
  have hsmall : ∀ n, N < n → |a n| ≤ 1 / 8 := by
    intro n hn; have := hN n hn; rw [sub_zero] at this; exact this.le
  constructor
  · intro hlog
    have hgap : IsSummable (fun n => a n - Real.log (1 + a n)) := by
      refine ⟨_, sumsTo_congr (b := fun n => a n - Real.log (1 + a n)) (fun n hn => rfl)
        (sumsTo_sub (sumsTo_ssum ha) (sumsTo_ssum hlog))⟩
    have h4 : IsSummable (fun n => a n ^ 2 / 4) := by
      refine comparison_eventually N (fun n hn => by positivity) (fun n hn => ?_) hgap
      exact (log_gap_bounds (hsmall n hn)).1
    refine ⟨_, sumsTo_congr (b := fun n => a n ^ 2) (fun n hn => by ring)
      (sumsTo_const_mul 4 (sumsTo_ssum h4))⟩
  · intro hsq
    have hgap := p28_gap_summable hsmall hsq
    refine ⟨_, sumsTo_congr (b := fun n => Real.log (1 + a n)) (fun n hn => by ring)
      (sumsTo_sub (sumsTo_ssum ha) (sumsTo_ssum hgap))⟩

/-- **Problem 28(d)**, second half (4th ed.).  If every `aₙ > -1` and `∑ aₙ²` converges, then
`∑ log(1 + aₙ)` converges iff `∑ aₙ` converges. -/
theorem problem28_d2 (hgt : ∀ n ≥ 1, -1 < a n) (hsq : IsSummable (fun n => a n ^ 2)) :
    IsSummable (fun n => Real.log (1 + a n)) ↔ IsSummable a := by
  obtain ⟨N, hN⟩ := seqLim_zero_of_sq hsq (1 / 8) (by norm_num)
  have hsmall : ∀ n, N < n → |a n| ≤ 1 / 8 := by
    intro n hn; have := hN n hn; rw [sub_zero] at this; exact this.le
  have hgap := p28_gap_summable hsmall hsq
  constructor
  · intro hlog
    refine ⟨_, sumsTo_congr (b := a) (fun n hn => by ring)
      (sumsTo_add (sumsTo_ssum hlog) (sumsTo_ssum hgap))⟩
  · intro ha
    refine ⟨_, sumsTo_congr (b := fun n => Real.log (1 + a n)) (fun n hn => by ring)
      (sumsTo_sub (sumsTo_ssum ha) (sumsTo_ssum hgap))⟩

end P28d

/-! ### Problem 28(e) -/

/-- The sequence `aₙ = (-1)ⁿ/√n` (with `a₁ = 0`, so that the series and the product both start
effectively at `n = 2`). -/
noncomputable def p28e (n : ℕ) : ℝ := if n = 1 then 0 else (-1) ^ n / Real.sqrt n

theorem p28e_small {n : ℕ} (hn : 2 ≤ n) : |p28e n| ≤ 1 / Real.sqrt 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [p28e, if_neg (by omega), abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_left zero_le_one hs2 h2

theorem p28e_gt {n : ℕ} (hn : 1 ≤ n) : -1 < p28e n := by
  rcases eq_or_lt_of_le hn with h | h
  · rw [p28e, if_pos h.symm]; norm_num
  · have := abs_le.mp (p28e_small (n := n) (by omega))
    have h2 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    linarith [this.1]

theorem p28e_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 1 + p28e n := by linarith [p28e_gt hn]

theorem lim_one_div_sqrt : SeqLim (fun n : ℕ => 1 / Real.sqrt n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε) ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le N) hn
    exact_mod_cast this
  have hNn : (N : ℝ) < n := by exact_mod_cast hn
  have hlt : (1 / ε) ^ 2 < (n : ℝ) := lt_trans hN hNn
  have hs : 1 / ε < Real.sqrt n := by
    have := Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_sq (by positivity)] at this
  have hspos : (0 : ℝ) < Real.sqrt n := lt_trans (by positivity) hs
  rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hspos]
  rw [div_lt_iff₀ hε] at hs
  linarith

theorem p28e_summable : IsSummable p28e := by
  have hu : SeqLim (fun n : ℕ => 1 / Real.sqrt n) 0 := lim_one_div_sqrt
  have hmono : ∀ n ≥ 1, 1 / Real.sqrt ((n : ℕ) + 1) ≤ 1 / Real.sqrt (n : ℕ) := by
    intro n hn
    have h1 : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    exact div_le_div_of_nonneg_left zero_le_one h1 h2
  have halt : IsSummable (alt fun n : ℕ => 1 / Real.sqrt n) := by
    refine theorem6' (a := fun n : ℕ => 1 / Real.sqrt n) ?_ (fun n hn => by positivity) hu
    intro n hn
    have := hmono n hn
    push_cast at this ⊢
    exact this
  have hneg : IsSummable (fun n => -(alt (fun n : ℕ => 1 / Real.sqrt n) n)) :=
    isSummable_neg_iff.mpr halt
  refine (isSummable_congr_eventually 1 (fun n hn => ?_)).mp hneg
  rw [p28e, if_neg (by omega), alt]
  field_simp
  rw [pow_succ]
  ring

theorem p28e_sq_not_summable : ¬ IsSummable (fun n => p28e n ^ 2) := by
  intro h
  refine harmonic_not_summable ?_
  refine (isSummable_congr_eventually 1 (fun n hn => ?_)).mp h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [p28e, if_neg (by omega), div_pow, ← pow_mul, mul_comm n 2, pow_mul,
    Real.sq_sqrt hn0]
  norm_num

/-- **Problem 28(e)** (new in the 4th edition).  `∑ (-1)ⁿ/√n` converges, but the infinite
product `∏ (1 + (-1)ⁿ/√n)` diverges. -/
theorem problem28_e : IsSummable p28e ∧ ¬ ProdConverges (fun n => 1 + p28e n) := by
  refine ⟨p28e_summable, fun hprod => ?_⟩
  have hlog := (problem28_b (b := fun n => 1 + p28e n) (fun n hn => p28e_pos hn)).mp hprod
  exact p28e_sq_not_summable
    ((problem28_d1 (a := p28e) (fun n hn => p28e_gt hn) p28e_summable).mp hlog)

/-! ### Problem 28(f) -/

theorem p28k_ex (j : ℕ) : ∃ k, j ≤ k ^ 2 := ⟨j, by nlinarith [Nat.zero_le j]⟩

/-- `p28k j` is the least `k` with `j ≤ k²`; the `j`-th pair of Spivak's sequence belongs to
block `p28k j`, which consists of the `2k - 1` pairs with `(k-1)² < j ≤ k²`. -/
noncomputable def p28k (j : ℕ) : ℕ := Nat.find (p28k_ex j)

theorem p28k_spec (j : ℕ) : j ≤ (p28k j) ^ 2 := Nat.find_spec (p28k_ex j)

theorem p28k_min (j : ℕ) {k : ℕ} (h : k < p28k j) : ¬ (j ≤ k ^ 2) :=
  Nat.find_min (p28k_ex j) h

theorem p28k_pos {j : ℕ} (hj : 1 ≤ j) : 1 ≤ p28k j := by
  rcases Nat.eq_zero_or_pos (p28k j) with h | h
  · exfalso
    have hs := p28k_spec j
    rw [h] at hs
    simp at hs
    omega
  · exact h

theorem p28k_lt {j : ℕ} (hj : 1 ≤ j) : (p28k j - 1) ^ 2 < j :=
  not_le.mp (p28k_min j (by have := p28k_pos hj; omega))

theorem p28k_sq_le {j : ℕ} (hj : 1 ≤ j) : (p28k j) ^ 2 ≤ 4 * j := by
  have h1 := p28k_pos hj
  have h2 := p28k_lt hj
  obtain ⟨m, hm⟩ : ∃ m, p28k j = m + 1 := ⟨p28k j - 1, by omega⟩
  rw [hm] at h2 ⊢
  simp only [Nat.add_sub_cancel] at h2
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simpa using by omega
  · nlinarith

theorem p28k_big {K : ℕ} {j : ℕ} (hj : (K - 1) ^ 2 < j) (hK : 1 ≤ K) : K ≤ p28k j := by
  by_contra h
  push_neg at h
  have hs : j ≤ (p28k j) ^ 2 := p28k_spec j
  have h2 : p28k j ≤ K - 1 := by omega
  have := Nat.pow_le_pow_left h2 2
  omega

/-- Spivak's sequence of **Problem 28(f)**: the `j`-th pair is `1/(2k-1), -1/(2k)` where
`k = p28k j`, so that block `k` consists of `2k - 1` copies of that pair. -/
noncomputable def p28f (n : ℕ) : ℝ :=
  if n % 2 = 1 then 1 / (2 * (p28k ((n + 1) / 2) : ℝ) - 1)
  else -(1 / (2 * (p28k ((n + 1) / 2) : ℝ)))

theorem p28f_odd (j : ℕ) : p28f (2 * j - 1) = 1 / (2 * (p28k j : ℝ) - 1) ∨ j = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Or.inr rfl
  · left
    have h1 : (2 * j - 1) % 2 = 1 := by omega
    have h2 : (2 * j - 1 + 1) / 2 = j := by omega
    rw [p28f, if_pos h1, h2]

theorem p28f_odd' (j : ℕ) : p28f (2 * j + 1) = 1 / (2 * (p28k (j + 1) : ℝ) - 1) := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  rw [p28f, if_pos h1, h2]

theorem p28f_even (j : ℕ) : p28f (2 * j + 2) = -(1 / (2 * (p28k (j + 1) : ℝ))) := by
  have h1 : (2 * j + 2) % 2 = 0 := by omega
  have h2 : (2 * j + 2 + 1) / 2 = j + 1 := by omega
  rw [p28f, if_neg (by omega), h2]

theorem p28f_ne {j : ℕ} (hj : 1 ≤ j) :
    (2 * (p28k j : ℝ) - 1) ≠ 0 ∧ (2 * (p28k j : ℝ)) ≠ 0 := by
  have h1 : (1 : ℝ) ≤ (p28k j : ℝ) := by exact_mod_cast p28k_pos hj
  constructor <;> [linarith; linarith]

theorem p28f_nonzero : ∀ n ≥ 1, 1 + p28f n ≠ 0 := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `n = 2m`, `m ≥ 1`
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have he : n = 2 * j + 2 := by omega
    subst he
    rw [p28f_even j]
    have h1 : (1 : ℝ) ≤ (p28k (j + 1) : ℝ) := by exact_mod_cast p28k_pos (by omega)
    have h3 : 1 / (2 * (p28k (j + 1) : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    intro hc
    linarith
  · have he : n = 2 * m + 1 := by omega
    subst he
    rw [p28f_odd' m]
    obtain ⟨h1, -⟩ := p28f_ne (j := m + 1) (by omega)
    have h2 : (1 : ℝ) ≤ (p28k (m + 1) : ℝ) := by exact_mod_cast p28k_pos (by omega)
    have h3 : (0 : ℝ) < 2 * (p28k (m + 1) : ℝ) - 1 := by linarith
    positivity

/-- The partial products over complete pairs are all `1`. -/
theorem p28f_prod_even (j : ℕ) : ∏ i ∈ Finset.Icc 1 (2 * j), (1 + p28f i) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
      have he : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
      rw [he, Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ih,
        show 2 * j + 1 + 1 = 2 * j + 2 from rfl, p28f_odd' j, p28f_even j]
      set K : ℝ := (p28k (j + 1) : ℝ) with hKdef
      have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast p28k_pos (Nat.le_add_left 1 j)
      have hne1 : 2 * K - 1 ≠ 0 := by intro h; linarith
      have hne2 : K ≠ 0 := by intro h; linarith
      field_simp
      ring

theorem p28f_prod_odd (j : ℕ) :
    ∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 + p28f i) = 1 + 1 / (2 * (p28k (j + 1) : ℝ) - 1) := by
  rw [Finset.prod_Icc_succ_top (by omega), p28f_prod_even j, p28f_odd' j, one_mul]

/-- **Problem 28(f)** (new in the 4th edition), the product.  For Spivak's sequence
`1, -1/2, 1/3, -1/4, 1/3, -1/4, 1/3, -1/4, 1/5, …` the infinite product `∏ (1 + aₙ)` equals `1`. -/
theorem problem28_f_prod : ProdTo (fun n => 1 + p28f n) 1 := by
  refine ⟨p28f_nonzero, one_ne_zero, ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε + 1)
  have hK1 : 1 ≤ K := by
    by_contra h
    have h0 : K = 0 := by omega
    rw [h0] at hK
    simp at hK
    linarith [inv_pos.mpr hε]
  refine ⟨2 * (K - 1) ^ 2 + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : n = 2 * m := by omega
    subst he
    show |∏ i ∈ Finset.Icc 1 (2 * m), (1 + p28f i) - 1| < ε
    rw [p28f_prod_even m]
    simpa using hε
  · have he : n = 2 * m + 1 := by omega
    subst he
    show |∏ i ∈ Finset.Icc 1 (2 * m + 1), (1 + p28f i) - 1| < ε
    rw [p28f_prod_odd m]
    have hjb : (K - 1) ^ 2 < m + 1 := by omega
    have hkK : K ≤ p28k (m + 1) := p28k_big hjb hK1
    have hkR : (K : ℝ) ≤ (p28k (m + 1) : ℝ) := by exact_mod_cast hkK
    have hK0 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hden : (0 : ℝ) < 2 * (p28k (m + 1) : ℝ) - 1 := by linarith
    rw [show (1 : ℝ) + 1 / (2 * (p28k (m + 1) : ℝ) - 1) - 1 = 1 / (2 * (p28k (m + 1) : ℝ) - 1) by ring,
      abs_of_pos (by positivity), div_lt_iff₀ hden]
    have h1 : 1 / ε < (K : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    nlinarith

/-- The sum of the `j`-th pair. -/
theorem p28f_psum_even (j : ℕ) :
    psum p28f (2 * j) = ∑ i ∈ Finset.Icc 1 j, 1 / ((2 * (p28k i : ℝ) - 1) * (2 * (p28k i : ℝ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have he : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
      rw [he, psum_succ, psum_succ, ih, show 2 * j + 1 + 1 = 2 * j + 2 from rfl,
        p28f_odd' j, p28f_even j, Finset.sum_Icc_succ_top (by omega)]
      set K : ℝ := (p28k (j + 1) : ℝ) with hKdef
      have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; exact_mod_cast p28k_pos (Nat.le_add_left 1 j)
      have hne1 : 2 * K - 1 ≠ 0 := by intro h; linarith
      have hne2 : K ≠ 0 := by intro h; linarith
      field_simp
      ring

/-- **Problem 28(f)** (new in the 4th edition), the sum.  `∑ aₙ` diverges. -/
theorem problem28_f_sum : ¬ IsSummable p28f := by
  rintro ⟨L, hL⟩
  obtain ⟨M, hM⟩ := seqLim_bdd hL
  set c : ℕ → ℝ := fun i => 1 / ((2 * (p28k i : ℝ) - 1) * (2 * (p28k i : ℝ))) with hc
  have hcnn : ∀ i ≥ 1, 0 ≤ c i := by
    intro i hi
    have h1 : (1 : ℝ) ≤ (p28k i : ℝ) := by exact_mod_cast p28k_pos hi
    have : (0 : ℝ) < 2 * (p28k i : ℝ) - 1 := by linarith
    simp only [hc]; positivity
  have hcsum : IsSummable c := by
    refine (boundedness_criterion hcnn).mpr ⟨M, fun j => ?_⟩
    have : psum c j = psum p28f (2 * j) := by
      rw [p28f_psum_even j]; rfl
    rw [this]
    exact (le_abs_self _).trans (hM (2 * j))
  refine harmonic_not_summable ?_
  have hcomp : IsSummable (fun i => 1 / (16 * (i : ℝ))) := by
    refine theorem1 (fun i hi => by positivity) (fun i hi => ?_) hcsum
    have hk1 : 1 ≤ p28k i := p28k_pos hi
    have hkr : (1 : ℝ) ≤ (p28k i : ℝ) := by exact_mod_cast hk1
    have hsq : ((p28k i : ℝ)) ^ 2 ≤ 4 * (i : ℝ) := by exact_mod_cast p28k_sq_le hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    have hd1 : (0 : ℝ) < 2 * (p28k i : ℝ) - 1 := by linarith
    simp only [hc]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hkr, hsq]
  refine ⟨_, sumsTo_congr (b := fun i => 1 / (i : ℝ)) (fun i hi => by ring)
    (sumsTo_const_mul 16 (sumsTo_ssum hcomp))⟩

/-- **Problem 28(f)** (new in the 4th edition): `∑ aₙ` diverges, but `∏ (1 + aₙ) = 1`. -/
theorem problem28_f : ¬ IsSummable p28f ∧ ProdTo (fun n => 1 + p28f n) 1 :=
  ⟨problem28_f_sum, problem28_f_prod⟩

end Chapter23
end Fourth
end Spivak
