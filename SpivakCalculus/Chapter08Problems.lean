/-
# Spivak, *Calculus*, Chapter 8: Problems, and the Appendix on uniform continuity

Least upper bounds are Mathlib's `sSup`/`IsLUB`, which Chapter 8 identifies with
Spivak's `IsLUB'`.
-/
import SpivakCalculus.Chapter08
import SpivakCalculus.Chapter07Problems
import SpivakCalculus.Chapter03

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter08

open Set Chapter05 Chapter06 Chapter07 Real
open scoped Pointwise

/-! ## Problem 1: suprema and infima -/

theorem problem1_i :
    IsLUB {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} 1 ∧ IsGLB {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} 0 ∧
      (1:ℝ) ∈ {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} ∧ (0:ℝ) ∉ {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} := by
  refine ⟨⟨?_, fun b hb => hb ⟨1, one_pos, by norm_num⟩⟩, ⟨?_, fun b hb => ?_⟩,
    ⟨1, one_pos, by norm_num⟩, ?_⟩
  · rintro x ⟨n, hn, rfl⟩
    rw [div_le_one (by positivity)]; exact_mod_cast hn
  · rintro x ⟨n, hn, rfl⟩; positivity
  · by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / b)
    have hn0' : (0:ℝ) < n := lt_trans (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hn0'
    have := hb ⟨n, hn0, rfl⟩
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_lt_iff₀ h, mul_comm] at hn
    linarith
  · rintro ⟨n, hn, h⟩
    have : (0:ℝ) < 1 / n := by positivity
    linarith

theorem problem1_ii :
    IsGreatest {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n} 1 ∧ IsLeast {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n} (-1) := by
  have hb : ∀ n : ℤ, n ≠ 0 → |(1:ℝ) / n| ≤ 1 := by
    intro n hn
    rw [abs_div, abs_one, div_le_one (by positivity)]
    have : (1:ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  refine ⟨⟨⟨1, one_ne_zero, by norm_num⟩, ?_⟩, ⟨⟨-1, by norm_num, by norm_num⟩, ?_⟩⟩
  · rintro x ⟨n, hn, rfl⟩; exact le_of_abs_le (hb n hn)
  · rintro x ⟨n, hn, rfl⟩; exact neg_le_of_abs_le (hb n hn)

/-- (iv): `{x : 0 ≤ x ≤ √2, x rational}` has least element `0` and least upper
bound `√2`, which (being irrational) is not in the set, so there is no greatest
element. -/
theorem problem1_iv :
    IsLUB {x : ℝ | 0 ≤ x ∧ x ≤ √2 ∧ ∃ q : ℚ, x = q} (√2) ∧
      √2 ∉ {x : ℝ | 0 ≤ x ∧ x ≤ √2 ∧ ∃ q : ℚ, x = q} ∧
      IsLeast {x : ℝ | 0 ≤ x ∧ x ≤ √2 ∧ ∃ q : ℚ, x = q} 0 := by
  refine ⟨⟨fun x hx => hx.2.1, fun b hb => ?_⟩, ?_,
    ⟨⟨le_rfl, Real.sqrt_nonneg _, 0, by norm_num⟩, fun x hx => hx.1⟩⟩
  · by_contra hlt; push_neg at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (show (0:ℝ) < √2 by positivity))
    have := hb ⟨(le_max_right _ _).trans hq1.le, hq2.le, q, rfl⟩
    linarith [le_max_left b 0]
  · rintro ⟨-, -, q, hq⟩
    exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- (v): `x² + x + 1 ≥ 0` for every `x`, so the set is `ℝ`, with no bounds. -/
theorem problem1_v : {x : ℝ | 0 ≤ x ^ 2 + x + 1} = univ := by
  ext x; simp only [mem_setOf_eq, mem_univ, iff_true]; nlinarith [sq_nonneg (x + 1 / 2)]

/-- (vi): `x² + x − 1 < 0` exactly between the roots `(−1 ± √5)/2`, which are the
infimum and supremum (not attained). -/
theorem problem1_vi :
    {x : ℝ | x ^ 2 + x - 1 < 0} = Ioo ((-1 - √5) / 2) ((-1 + √5) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 0 < √5 := by positivity
  ext x; simp only [mem_setOf_eq, mem_Ioo]
  rw [show x ^ 2 + x - 1 = (x - (-1 - √5) / 2) * (x - (-1 + √5) / 2) by linear_combination (1/4) * h5]
  constructor
  · intro h
    constructor
    · by_contra hle; push_neg at hle
      nlinarith [mul_nonneg (show 0 ≤ (-1 - √5) / 2 - x by linarith) (show 0 ≤ (-1 + √5) / 2 - x by linarith)]
    · by_contra hle; push_neg at hle
      nlinarith [mul_nonneg (show 0 ≤ x - (-1 - √5) / 2 by linarith) (show 0 ≤ x - (-1 + √5) / 2 by linarith)]
  · rintro ⟨h1, h2⟩
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- (viii): `1/n + (−1)ⁿ` has greatest element `3/2` (at `n = 2`) and infimum
`−1`, not attained. -/
theorem problem1_viii :
    IsGreatest {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} (3 / 2) ∧
      IsGLB {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} (-1) ∧
      (-1:ℝ) ∉ {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} := by
  have hpar : ∀ n : ℕ, (-1:ℝ) ^ n = 1 ∨ (-1:ℝ) ^ n = -1 := fun n => by
    rcases Nat.even_or_odd n with h | h
    · left; exact h.neg_one_pow
    · right; exact h.neg_one_pow
  refine ⟨⟨⟨2, two_pos, by norm_num⟩, ?_⟩, ⟨?_, fun b hb => ?_⟩, ?_⟩
  · rintro x ⟨n, hn, rfl⟩
    rcases hpar n with h | h <;> rw [h]
    · -- `n` even and positive, so `n ≥ 2`
      have hn2 : 2 ≤ n := by
        rcases Nat.even_or_odd n with he | ho
        · obtain ⟨k, rfl⟩ := he; omega
        · rw [ho.neg_one_pow] at h; norm_num at h
      have : (2:ℝ) ≤ n := by exact_mod_cast hn2
      rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    · have : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact this
      linarith
  · rintro x ⟨n, hn, rfl⟩
    have : 0 < 1 / (n:ℝ) := by positivity
    rcases hpar n with h | h <;> rw [h] <;> linarith
  · by_contra hlt
    push_neg at hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (b + 1))
    set n := 2 * m + 1
    have hbpos : 0 < b + 1 := by linarith
    have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
    have hn : (m:ℝ) < n := by push_cast [n]; linarith
    have := hb ⟨n, by omega, rfl⟩
    rw [(odd_two_mul_add_one m).neg_one_pow] at this
    have : 1 / (n:ℝ) < b + 1 := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hbpos] at hm; nlinarith
    linarith
  · rintro ⟨n, hn, h⟩
    have : 0 < 1 / (n:ℝ) := by positivity
    rcases hpar n with h' | h' <;> rw [h'] at h <;> linarith

/-! ## Problem 2: greatest lower bounds from least upper bounds -/

theorem problem2_a {A : Set ℝ} {s : ℝ} (h : IsLUB {x | -x ∈ A} s) : IsGLB A (-s) := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have := h.1 (show -(-a) ∈ A by simpa using ha); linarith
  · have := h.2 (show -b ∈ upperBounds {x | -x ∈ A} from fun x hx => by linarith [hb hx])
    linarith

theorem problem2_b {A : Set ℝ} (hne : A.Nonempty) {s : ℝ} (h : IsLUB (lowerBounds A) s) :
    IsGLB A s :=
  ⟨fun a ha => h.2 (fun b hb => hb ha), fun b hb => h.1 hb⟩

/-! ## Problems 3 and 4: extreme zeros -/

/-- The largest zero of a continuous function on `[a, b]` (when there is one). -/
theorem largest_zero {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOnIcc f a b)
    (hz : ∃ z ∈ Icc a b, f z = 0) : ∃ z ∈ Icc a b, f z = 0 ∧ ∀ w ∈ Icc a b, f w = 0 → w ≤ z := by
  set Z := {w | w ∈ Icc a b ∧ f w = 0} with hZ
  have hne : Z.Nonempty := let ⟨z, hz, hfz⟩ := hz; ⟨z, hz, hfz⟩
  have hbdd : BddAbove Z := ⟨b, fun w hw => hw.1.2⟩
  obtain ⟨z₀, hz₀, hfz₀⟩ := hz
  set s := sSup Z
  have hs : s ∈ Icc a b :=
    ⟨le_trans hz₀.1 (le_csSup hbdd ⟨hz₀, hfz₀⟩), csSup_le hne fun w hw => hw.1.2⟩
  refine ⟨s, hs, ?_, fun w hw hfw => le_csSup hbdd ⟨hw, hfw⟩⟩
  by_contra hfs
  obtain ⟨δ, hδ, hd⟩ := hc s hs (|f s|) (abs_pos.mpr hfs)
  obtain ⟨w, hw, hsw⟩ := exists_lt_of_lt_csSup hne (show s - δ < s by linarith)
  have hws : w ≤ s := le_csSup hbdd hw
  have := hd w (by rw [abs_lt]; constructor <;> linarith)
  rw [hw.2, zero_sub, abs_neg] at this
  exact lt_irrefl _ this

/-- The smallest zero, by reflecting. -/
theorem smallest_zero {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOnIcc f a b)
    (hz : ∃ z ∈ Icc a b, f z = 0) : ∃ z ∈ Icc a b, f z = 0 ∧ ∀ w ∈ Icc a b, f w = 0 → z ≤ w := by
  have hc' : ContinuousOnIcc (fun x => f (-x)) (-b) (-a) := fun x hx =>
    Chapter06.theorem2 (theorem1_mul (const_continuous (-1) x) (id_continuous x) |>
      fun h => by simpa using h) (hc (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  obtain ⟨z, hz, hfz⟩ := hz
  obtain ⟨m, hm, hfm, hmax⟩ := largest_zero hc' ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩,
    by simpa using hfz⟩
  refine ⟨-m, ⟨by linarith [hm.2], by linarith [hm.1]⟩, hfm, fun w hw hfw => ?_⟩
  have := hmax (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩ (by simpa using hfw)
  linarith

/-- Problem 3(a): there is a largest zero (but not necessarily a second smallest:
`f(x) = x` on `[−1, 1]` has only one zero). -/
theorem problem3_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ z ∈ Icc a b, f z = 0 ∧ ∀ w ∈ Icc a b, f w = 0 → w ≤ z := by
  obtain ⟨x, hx, hfx⟩ := theorem1 hab hc ha hb
  exact largest_zero hc ⟨x, ⟨hx.1.le, hx.2.le⟩, hfx⟩

/-- Problem 3(b): `sup {x ∈ [a, b] : f(x) < 0}` is a zero. -/
theorem problem3_b {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) : f (sSup {x | x ∈ Icc a b ∧ f x < 0}) = 0 := by
  set B := {x | x ∈ Icc a b ∧ f x < 0}
  have hne : B.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, ha⟩
  have hbdd : BddAbove B := ⟨b, fun w hw => hw.1.2⟩
  set s := sSup B
  have hs : s ∈ Icc a b := ⟨le_csSup hbdd ⟨⟨le_rfl, hab.le⟩, ha⟩, csSup_le hne fun w hw => hw.1.2⟩
  rcases lt_trichotomy (f s) 0 with hneg | hzero | hpos
  · -- then `f < 0` a little to the right of `s`, still in `[a, b]`
    have hsb : s < b := lt_of_le_of_ne hs.2 (fun h => by rw [h] at hneg; linarith)
    obtain ⟨δ, hδ, hd⟩ := hc s hs (-f s) (by linarith)
    set t := s + min (δ / 2) ((b - s) / 2)
    have ht1 : s < t := by have := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hsb)); linarith
    have ht2 : t ≤ b := by have := min_le_right (δ / 2) ((b - s) / 2); linarith
    have := hd t (by rw [abs_of_pos (by linarith)]; have := min_le_left (δ / 2) ((b - s) / 2); linarith)
    have htB : t ∈ B := ⟨⟨by linarith [hs.1], ht2⟩, by linarith [(abs_lt.mp this).2]⟩
    linarith [le_csSup hbdd htB]
  · exact hzero
  · obtain ⟨δ, hδ, hd⟩ := hc s hs (f s) hpos
    obtain ⟨w, hw, hsw⟩ := exists_lt_of_lt_csSup hne (show s - δ < s by linarith)
    have hws : w ≤ s := le_csSup hbdd hw
    have := hd w (by rw [abs_lt]; constructor <;> linarith)
    linarith [(abs_lt.mp this).1, hw.2]

/-- ... and the sets `A` (of Spivak's proof) and `B` can differ:
`(x − 1)(x − 2)(x − 3)` on `[0, 4]` is negative at `5/2` but not on `[0, 5/2]`. -/
theorem problem3_b_example :
    (fun x : ℝ => (x - 1) * (x - 2) * (x - 3)) (5 / 2) < 0 ∧
      ¬ ∀ y ∈ Icc (0:ℝ) (5 / 2), (fun x : ℝ => (x - 1) * (x - 2) * (x - 3)) y < 0 := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h 1 ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- Problem 4(a): around a point where `f > 0`, between two zeros, there is a
maximal interval `(c, d)` on which `f > 0`. -/
theorem problem4_a {f : ℝ → ℝ} {a b x₀ : ℝ} (hc : ContinuousOnIcc f a b) (ha : f a = 0)
    (hb : f b = 0) (hx₀ : x₀ ∈ Icc a b) (hpos : 0 < f x₀) :
    ∃ c d, a ≤ c ∧ c < x₀ ∧ x₀ < d ∧ d ≤ b ∧ f c = 0 ∧ f d = 0 ∧ ∀ x ∈ Ioo c d, 0 < f x := by
  have hax : a < x₀ := lt_of_le_of_ne hx₀.1 (fun h => by rw [← h, ha] at hpos; exact lt_irrefl 0 hpos)
  have hxb : x₀ < b := lt_of_le_of_ne hx₀.2 (fun h => by rw [h, hb] at hpos; exact lt_irrefl 0 hpos)
  obtain ⟨c, hc1, hfc, hcmax⟩ := largest_zero (a := a) (b := x₀)
    (fun y hy => hc y ⟨hy.1, le_trans hy.2 hx₀.2⟩) ⟨a, ⟨le_rfl, hax.le⟩, ha⟩
  obtain ⟨d, hd1, hfd, hdmin⟩ := smallest_zero (a := x₀) (b := b)
    (fun y hy => hc y ⟨le_trans hx₀.1 hy.1, hy.2⟩) ⟨b, ⟨hxb.le, le_rfl⟩, hb⟩
  have hcx : c < x₀ := lt_of_le_of_ne hc1.2 (fun h => by rw [h] at hfc; linarith)
  have hxd : x₀ < d := lt_of_le_of_ne hd1.1 (fun h => by rw [← h] at hfd; linarith)
  refine ⟨c, d, hc1.1, hcx, hxd, hd1.2, hfc, hfd, ?_⟩
  -- no zeros in `(c, d)`, and `f(x₀) > 0`, so `f > 0` there
  have hne : ∀ x ∈ Ioo c d, f x ≠ 0 := by
    intro x hx h
    rcases le_or_gt x x₀ with h' | h'
    · linarith [hcmax x ⟨by linarith [hc1.1, hx.1], h'⟩ h, hx.1]
    · linarith [hdmin x ⟨h'.le, by linarith [hd1.2, hx.2]⟩ h, hx.2]
  rcases sign_const ordConnected_Ioo (fun x hx => hc x ⟨by linarith [hc1.1, hx.1], by linarith [hd1.2, hx.2]⟩)
    hne with h | h
  · exact h
  · linarith [h x₀ ⟨hcx, hxd⟩]

/-! ## Problem 5: integers, rationals and irrationals between two numbers -/

theorem problem5_a {x y : ℝ} (h : 1 < y - x) : ∃ k : ℤ, x < k ∧ (k : ℝ) < y :=
  ⟨⌊x⌋ + 1, by push_cast; linarith [Int.lt_floor_add_one x], by push_cast; linarith [Int.floor_le x]⟩

theorem problem5_b {x y : ℝ} (h : x < y) : ∃ r : ℚ, x < r ∧ (r : ℝ) < y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y - x))
  have hyx : 0 < y - x := by linarith
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  have : 1 < n * y - n * x := by
    rw [div_lt_iff₀ hyx] at hn; linarith
  obtain ⟨k, hk1, hk2⟩ := problem5_a this
  refine ⟨k / n, ?_, ?_⟩
  · push_cast; rw [lt_div_iff₀ hn0]; linarith
  · push_cast; rw [div_lt_iff₀ hn0]; linarith

theorem problem5_c {r s : ℚ} (h : r < s) : ∃ t : ℝ, Irrational t ∧ (r : ℝ) < t ∧ t < s := by
  have hrs : (0:ℝ) < s - r := by exact_mod_cast sub_pos.mpr h
  have h2 : Irrational (1 / √2) := by
    simpa using irrational_sqrt_two.inv
  have hs2 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨r + (s - r) * (1 / √2), ?_, ?_, ?_⟩
  · have := (h2.mul_ratCast (q := s - r) (by exact_mod_cast (sub_pos.mpr h).ne')).ratCast_add r
    push_cast at this; convert this using 1; ring
  · have : 0 < (s - r : ℝ) * (1 / √2) := by positivity
    linarith
  · have : (s - r : ℝ) * (1 / √2) < s - r := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

theorem problem5_d {x y : ℝ} (h : x < y) : ∃ t : ℝ, Irrational t ∧ x < t ∧ t < y := by
  obtain ⟨r, hr1, hr2⟩ := problem5_b h
  obtain ⟨s, hs1, hs2⟩ := problem5_b hr2
  obtain ⟨t, ht, h1, h2⟩ := problem5_c (show r < s by exact_mod_cast hs1)
  exact ⟨t, ht, by linarith, by linarith⟩

/-! ## Problems 6 and 7: dense sets -/

/-- A set meeting every open interval. -/
def Dense' (A : Set ℝ) : Prop := ∀ x y, x < y → ∃ a ∈ A, x < a ∧ a < y

theorem problem6_a {f : ℝ → ℝ} {A : Set ℝ} (hA : Dense' A) (hc : ∀ x, ContinuousAtPoint f x)
    (h0 : ∀ a ∈ A, f a = 0) (x : ℝ) : f x = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hd⟩ := hc x (|f x|) (abs_pos.mpr hne)
  obtain ⟨a, ha, h1, h2⟩ := hA x (x + δ) (by linarith)
  have := hd a (by rw [abs_of_pos (by linarith)]; linarith)
  rw [h0 a ha, zero_sub, abs_neg] at this
  exact lt_irrefl _ this

theorem problem6_b {f g : ℝ → ℝ} {A : Set ℝ} (hA : Dense' A) (hf : ∀ x, ContinuousAtPoint f x)
    (hg : ∀ x, ContinuousAtPoint g x) (h : ∀ a ∈ A, f a = g a) (x : ℝ) : f x = g x := by
  have := problem6_a hA (fun y => sub_continuous' (hf y) (hg y)) (fun a ha => by simp [h a ha]) x
  linarith
where
  sub_continuous' {f g : ℝ → ℝ} {y : ℝ} (hf : ContinuousAtPoint f y) (hg : ContinuousAtPoint g y) :
      ContinuousAtPoint (fun x => f x - g x) y := by
    simpa [sub_eq_add_neg] using theorem1_add hf (theorem1_mul (const_continuous (-1) y) hg)

theorem problem6_c {f g : ℝ → ℝ} {A : Set ℝ} (hA : Dense' A) (hf : ∀ x, ContinuousAtPoint f x)
    (hg : ∀ x, ContinuousAtPoint g x) (h : ∀ a ∈ A, g a ≤ f a) (x : ℝ) : g x ≤ f x := by
  by_contra hlt
  push_neg at hlt
  have hc := problem6_b.sub_continuous' (hg x) (hf x)
  obtain ⟨δ, hδ, hd⟩ := hc (g x - f x) (by linarith)
  obtain ⟨a, ha, h1, h2⟩ := hA x (x + δ) (by linarith)
  have := hd a (by rw [abs_of_pos (by linarith)]; linarith)
  have := h a ha
  linarith [(abs_lt.mp ‹|g a - f a - (g x - f x)| < g x - f x›).1]

/-- ... but `>` cannot replace `≥`: `x² > 0` on the (dense) irrationals, not at `0`. -/
theorem problem6_c_strict : Dense' {x : ℝ | Irrational x} ∧ (∀ x : ℝ, Irrational x → 0 < x ^ 2) ∧
    ¬ (0:ℝ) < 0 ^ 2 :=
  ⟨fun x y h => let ⟨t, ht, h1, h2⟩ := problem5_d h; ⟨t, ht, h1, h2⟩,
    fun x hx => by have : x ≠ 0 := fun h => hx ⟨0, by simp [h]⟩; positivity, by norm_num⟩

/-- Problem 7: a continuous additive function is `x ↦ cx`. -/
theorem problem7 {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (hadd : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  refine problem6_b (A := {x | ∃ q : ℚ, x = q}) (fun x y h => ?_) hc
    (fun y => theorem1_mul (const_continuous _ y) (id_continuous y)) ?_
  · obtain ⟨r, hr1, hr2⟩ := problem5_b h; exact ⟨r, ⟨r, rfl⟩, hr1, hr2⟩
  · rintro a ⟨q, rfl⟩; exact Chapter03.problem16_b hadd q

/-! ## Problem 8: monotone functions -/

/-- (a): a nondecreasing function has one-sided limits everywhere. -/
theorem problem8_a {f : ℝ → ℝ} (hf : Monotone f) (a : ℝ) :
    ApproachesBelow f a (sSup (f '' Iio a)) ∧ ApproachesAbove f a (sInf (f '' Ioi a)) := by
  have hne1 : (f '' Iio a).Nonempty := ⟨f (a - 1), a - 1, by simp, rfl⟩
  have hbdd1 : BddAbove (f '' Iio a) := ⟨f a, by rintro _ ⟨x, hx, rfl⟩; exact hf hx.le⟩
  have hne2 : (f '' Ioi a).Nonempty := ⟨f (a + 1), a + 1, by simp, rfl⟩
  have hbdd2 : BddBelow (f '' Ioi a) := ⟨f a, by rintro _ ⟨x, hx, rfl⟩; exact hf hx.le⟩
  constructor
  · intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne1 (show sSup (f '' Iio a) - ε < _ by linarith)
    refine ⟨a - x₀, by simp at hx₀; linarith, fun x h1 h2 => ?_⟩
    have hle : f x ≤ sSup (f '' Iio a) := le_csSup hbdd1 ⟨x, by simp; linarith, rfl⟩
    have hge : f x₀ ≤ f x := hf (by linarith)
    rw [abs_lt]; constructor <;> linarith
  · intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne2 (show _ < sInf (f '' Ioi a) + ε by linarith)
    refine ⟨x₀ - a, by simp at hx₀; linarith, fun x h1 h2 => ?_⟩
    have hge : sInf (f '' Ioi a) ≤ f x := csInf_le hbdd2 ⟨x, by simp; linarith, rfl⟩
    have hle : f x ≤ f x₀ := hf (by linarith)
    rw [abs_lt]; constructor <;> linarith

/-- (b): a nondecreasing function never has a removable discontinuity: if its
limit at `a` exists, it equals `f(a)`. -/
theorem problem8_b {f : ℝ → ℝ} (hf : Monotone f) {a l : ℝ} (hl : ApproachesLimit f a l) : l = f a := by
  obtain ⟨hR, hL⟩ := problem29.mp hl
  -- `l` is a limit from below of values `≤ f(a)`, and from above of values `≥ f(a)`
  have h1 : l ≤ f a := by
    by_contra h; push_neg at h
    obtain ⟨δ, hδ, hd⟩ := hL (l - f a) (by linarith)
    have := hd (a - δ / 2) (by linarith) (by linarith)
    have := hf (show a - δ / 2 ≤ a by linarith)
    linarith [(abs_lt.mp ‹|f (a - δ / 2) - l| < l - f a›).1]
  have h2 : f a ≤ l := by
    by_contra h; push_neg at h
    obtain ⟨δ, hδ, hd⟩ := hR (f a - l) (by linarith)
    have := hd (a + δ / 2) (by linarith) (by linarith)
    have := hf (show a ≤ a + δ / 2 by linarith)
    linarith [(abs_lt.mp ‹|f (a + δ / 2) - l| < f a - l›).2]
  linarith

/-- (c): a nondecreasing function with the intermediate value property is
continuous. -/
theorem problem8_c {f : ℝ → ℝ} (hf : Monotone f)
    (hivt : ∀ u v c, u < v → f u < c → c < f v → ∃ x ∈ Ioo u v, f x = c) (a : ℝ) :
    ContinuousAtPoint f a := by
  intro ε hε
  -- find points on either side within `ε` in value
  have hleft : ∃ u < a, f a - ε < f u := by
    by_contra h; push_neg at h
    have hu := h (a - 1) (by linarith)
    obtain ⟨x, hx, hfx⟩ := hivt (a - 1) a (f a - ε / 2) (by linarith) (by linarith) (by linarith)
    have := h x hx.2; linarith
  have hright : ∃ v > a, f v < f a + ε := by
    by_contra h; push_neg at h
    have hv := h (a + 1) (by linarith)
    obtain ⟨x, hx, hfx⟩ := hivt a (a + 1) (f a + ε / 2) (by linarith) (by linarith) (by linarith)
    have := h x hx.1; linarith
  obtain ⟨u, hu, hfu⟩ := hleft
  obtain ⟨v, hv, hfv⟩ := hright
  refine ⟨min (a - u) (v - a), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
  have h1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
  have e1 : f u ≤ f x := hf (by linarith)
  have e2 : f x ≤ f v := hf (by linarith)
  rw [abs_lt]; constructor <;> linarith [hf (show u ≤ a by linarith), hf (show a ≤ v by linarith)]

/-! ## Problems 9, 10, 11(a) -/

/-- Problem 9: the sup norm of a bounded function on `[0, 1]`. -/
def IsSupNorm (f : ℝ → ℝ) (M : ℝ) : Prop := IsLUB ((fun x => |f x|) '' Icc 0 1) M

theorem problem9_b {f g : ℝ → ℝ} {M N P : ℝ} (hf : IsSupNorm f M) (hg : IsSupNorm g N)
    (hfg : IsSupNorm (fun x => f x + g x) P) : P ≤ M + N := by
  refine hfg.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_add_le _ _).trans (add_le_add (hf.1 ⟨x, hx, rfl⟩) (hg.1 ⟨x, hx, rfl⟩))

theorem problem9_a {f : ℝ → ℝ} {M : ℝ} (c : ℝ) (hf : IsSupNorm f M) :
    IsSupNorm (fun x => c * f x) (|c| * M) := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; simp
    · simpa using hb ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hc' : 0 < |c| := abs_pos.mpr hc
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.1 ⟨x, hx, rfl⟩) hc'.le
  · have : M ≤ b / |c| := hf.2 (by
      rintro _ ⟨x, hx, rfl⟩
      rw [le_div_iff₀ hc', mul_comm]
      have := hb ⟨x, hx, rfl⟩; simpa [abs_mul] using this)
    rw [le_div_iff₀ hc', mul_comm] at this; exact this

theorem problem9_c {f g h : ℝ → ℝ} {A B C : ℝ} (h1 : IsSupNorm (fun x => h x - g x) A)
    (h2 : IsSupNorm (fun x => g x - f x) B) (h3 : IsSupNorm (fun x => h x - f x) C) : C ≤ A + B :=
  problem9_b h1 h2 (by simpa [sub_add_sub_cancel] using h3)

/-- Problem 10: division with remainder by `α > 0`. -/
theorem problem10 {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∃ k : ℤ, ∃ r, x = k * α + r ∧ 0 ≤ r ∧ r < α ∧
      ∀ k' : ℤ, ∀ r', x = k' * α + r' → 0 ≤ r' → r' < α → k' = k ∧ r' = r := by
  refine ⟨⌊x / α⌋, x - ⌊x / α⌋ * α, by ring, ?_, ?_, fun k' r' hx h0 h1 => ?_⟩
  · have := Int.floor_le (x / α); rw [le_div_iff₀ hα] at this; linarith
  · have := Int.lt_floor_add_one (x / α); rw [div_lt_iff₀ hα] at this; linarith
  · have hk : ⌊x / α⌋ = k' := by
      rw [Int.floor_eq_iff, le_div_iff₀ hα, div_lt_iff₀ hα]; constructor <;> nlinarith
    exact ⟨hk.symm, by rw [hk]; linarith⟩

/-- Problem 11(a): if `aₙ₊₁ ≤ aₙ/2`, the `aₙ` eventually drop below any `ε > 0`. -/
theorem problem11_a {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) (hhalf : ∀ n, a (n + 1) ≤ a n / 2) {ε : ℝ}
    (hε : 0 < ε) : ∃ n, a n < ε := by
  have hle : ∀ n, a n ≤ a 0 / 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc a (n + 1) ≤ a n / 2 := hhalf n
        _ ≤ a 0 / 2 ^ n / 2 := by linarith
        _ = a 0 / 2 ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨n, hn⟩ := exists_nat_gt (a 0 / ε)
  refine ⟨n, lt_of_le_of_lt (hle n) ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have : (n:ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_lt_iff₀ hε] at hn
  nlinarith

/-! ## Problems 12–14 -/

theorem problem12 {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) :
    (∀ y ∈ B, sSup A ≤ y) ∧ sSup A ≤ sInf B := by
  have ha : ∀ y ∈ B, sSup A ≤ y := fun y hy => csSup_le hA fun x hx => h x hx y hy
  exact ⟨ha, le_csInf hB ha⟩

theorem problem13 {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (hA' : BddAbove A)
    (hB' : BddAbove B) : sSup (A + B) = sSup A + sSup B :=
  csSup_add hA hA' hB hB'

/-- Problem 14(a): the **Nested Interval Theorem**. -/
theorem problem14_a {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) (ha : ∀ n, a n ≤ a (n + 1))
    (hb : ∀ n, b (n + 1) ≤ b n) : ∃ x, ∀ n, a n ≤ x ∧ x ≤ b n := by
  have hamono : Monotone a := monotone_nat_of_le_succ ha
  have hbanti : Antitone b := antitone_nat_of_succ_le hb
  have hbound : ∀ m n, a m ≤ b n := fun m n =>
    (hamono (le_max_left m n)).trans ((hab _).trans (hbanti (le_max_right m n)))
  refine ⟨sSup (range a), fun n => ⟨le_csSup ⟨b 0, ?_⟩ ⟨n, rfl⟩, csSup_le ⟨a 0, 0, rfl⟩ ?_⟩⟩
  · rintro _ ⟨m, rfl⟩; exact hbound m 0
  · rintro _ ⟨m, rfl⟩; exact hbound m n

/-- Problem 14(b): false for open intervals: `(0, 1/n)`. -/
theorem problem14_b : ¬ ∃ x : ℝ, ∀ n : ℕ, 0 < x ∧ x < 1 / (n + 1) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
  have ⟨h0, h1⟩ := hx n
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ h0] at hn
  nlinarith

/-! ## Problem 17: sets of the form `{x : x < α}` -/

theorem problem17_a (α : ℝ) :
    (∀ x ∈ {x : ℝ | x < α}, ∀ y, y < x → y ∈ {x : ℝ | x < α}) ∧ {x : ℝ | x < α}.Nonempty ∧
      {x : ℝ | x < α} ≠ univ ∧ ∀ x ∈ {x : ℝ | x < α}, ∃ x' ∈ {x : ℝ | x < α}, x < x' :=
  ⟨fun x hx y hy => lt_trans hy hx, ⟨α - 1, by simp⟩, fun h => by
    have : α ∈ {x : ℝ | x < α} := by rw [h]; trivial
    exact lt_irrefl α this,
    fun x hx => ⟨(x + α) / 2, by simp only [mem_setOf_eq] at hx ⊢; linarith,
      by simp only [mem_setOf_eq] at hx; linarith⟩⟩

theorem problem17_b {A : Set ℝ} (h1 : ∀ x ∈ A, ∀ y, y < x → y ∈ A) (h2 : A.Nonempty)
    (h3 : A ≠ univ) (h4 : ∀ x ∈ A, ∃ x' ∈ A, x < x') : A = {x | x < sSup A} := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ A := by
    by_contra h; push_neg at h; exact h3 (eq_univ_of_forall h)
  have hbdd : BddAbove A := ⟨z, fun x hx => by
    by_contra hlt; push_neg at hlt; exact hz (h1 x hx z hlt)⟩
  ext x
  constructor
  · intro hx
    obtain ⟨x', hx', hlt⟩ := h4 x hx
    exact lt_of_lt_of_le hlt (le_csSup hbdd hx')
  · intro hx
    obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup h2 hx
    exact h1 a ha x hxa

/-! ## Problem 20: the Rising Sun Lemma -/

/-- `x` is a **shadow point** of `f`. -/
def IsShadow (f : ℝ → ℝ) (x : ℝ) : Prop := ∃ y > x, f x < f y

theorem problem20 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ∀ x, ContinuousAtPoint f x)
    (hsh : ∀ x ∈ Ioo a b, IsShadow f x) (ha : ¬ IsShadow f a) (hb : ¬ IsShadow f b) :
    (∀ x ∈ Ioo a b, f x ≤ f b) ∧ f a ≤ f b ∧ f a = f b := by
  have hb' : ∀ y > b, f y ≤ f b := fun y hy => by
    by_contra h; push_neg at h; exact hb ⟨y, hy, h⟩
  -- (a)
  have part_a : ∀ x ∈ Ioo a b, f x ≤ f b := by
    intro x hx
    set A := {y | y ∈ Icc x b ∧ f x ≤ f y}
    have hne : A.Nonempty := ⟨x, ⟨le_rfl, hx.2.le⟩, le_rfl⟩
    have hbdd : BddAbove A := ⟨b, fun y hy => hy.1.2⟩
    set s := sSup A
    have hs : s ∈ Icc x b := ⟨le_csSup hbdd ⟨⟨le_rfl, hx.2.le⟩, le_rfl⟩, csSup_le hne fun y hy => hy.1.2⟩
    -- `f(s) ≥ f(x)`
    have hfs : f x ≤ f s := by
      by_contra hlt; push_neg at hlt
      obtain ⟨δ, hδ, hd⟩ := hc s (f x - f s) (by linarith)
      obtain ⟨w, hw, hsw⟩ := exists_lt_of_lt_csSup hne (show s - δ < s by linarith)
      have hws : w ≤ s := le_csSup hbdd hw
      have := hd w (by rw [abs_lt]; constructor <;> linarith)
      linarith [(abs_lt.mp this).2, hw.2]
    rcases eq_or_lt_of_le hs.2 with hsb | hsb
    · rw [← hsb]; exact hfs
    · -- `s` would be a shadow point, contradicting that `s` is the supremum
      exfalso
      obtain ⟨y, hy, hfy⟩ := hsh s ⟨by linarith [hx.1, hs.1], hsb⟩
      rcases le_or_gt y b with hyb | hyb
      · linarith [le_csSup hbdd (show y ∈ A from ⟨⟨by linarith [hs.1], hyb⟩, by linarith⟩)]
      · have := hb' y hyb
        have hbA : b ∈ A := ⟨⟨hx.2.le, le_rfl⟩, by linarith⟩
        linarith [le_csSup hbdd hbA]
  -- (b): by continuity at `a`
  have part_b : f a ≤ f b := by
    by_contra hlt; push_neg at hlt
    obtain ⟨δ, hδ, hd⟩ := hc a (f a - f b) (by linarith)
    set x := a + min (δ / 2) ((b - a) / 2)
    have hx1 : a < x := by have := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab)); linarith
    have hx2 : x < b := by have := min_le_right (δ / 2) ((b - a) / 2); linarith
    have := hd x (by rw [abs_of_pos (by linarith)]; have := min_le_left (δ / 2) ((b - a) / 2); linarith)
    linarith [(abs_lt.mp this).1, part_a x ⟨hx1, hx2⟩]
  -- (c): `a` is not a shadow point
  have : f b ≤ f a := by by_contra h; push_neg at h; exact ha ⟨b, hab, h⟩
  exact ⟨part_a, part_b, le_antisymm part_b this⟩

/-! ## Appendix: uniform continuity -/

/-- `f` is **uniformly continuous** on `A`. -/
def UniformlyContinuousOn' (f : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ A, |x - y| < δ → |f x - f y| < ε

/-- `f` is `ε`-good on `[a, x]`. -/
def EpsGood (f : ℝ → ℝ) (ε a x : ℝ) : Prop :=
  ∃ δ > 0, ∀ y ∈ Icc a x, ∀ z ∈ Icc a x, |y - z| < δ → |f y - f z| < ε

/-- The **Lemma**: `ε`-good on `[a, b]` and on `[b, c]` (with `f` continuous at
`b`) gives `ε`-good on `[a, c]`. -/
theorem appendix_lemma {f : ℝ → ℝ} {a b c ε : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcb : ContinuousAtPoint f b) (h1 : ∃ δ > 0, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |y - z| < δ → |f y - f z| < ε)
    (h2 : ∃ δ > 0, ∀ y ∈ Icc b c, ∀ z ∈ Icc b c, |y - z| < δ → |f y - f z| < ε) :
    ∃ δ > 0, ∀ y ∈ Icc a c, ∀ z ∈ Icc a c, |y - z| < δ → |f y - f z| < ε := by
  obtain ⟨δ₁, hδ₁, g₁⟩ := h1
  obtain ⟨δ₂, hδ₂, g₂⟩ := h2
  by_cases hε : 0 < ε
  swap
  · refine ⟨1, one_pos, fun y hy z hz hyz => ?_⟩
    exact absurd (lt_of_le_of_lt (abs_nonneg _) (g₁ a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩ (by simpa))) hε
  obtain ⟨δ₃, hδ₃, g₃⟩ := hcb (ε / 2) (by linarith)
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun y hy z hz hyz => ?_⟩
  have hd1 : |y - z| < δ₁ := lt_of_lt_of_le hyz (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |y - z| < δ₂ := lt_of_lt_of_le hyz (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd3 : |y - z| < δ₃ := lt_of_lt_of_le hyz (min_le_right _ _)
  -- both in `[a, b]`, both in `[b, c]`, or on opposite sides of `b`
  rcases le_total y b with hyb | hyb <;> rcases le_total z b with hzb | hzb
  · exact g₁ y ⟨hy.1, hyb⟩ z ⟨hz.1, hzb⟩ hd1
  · have e1 := g₃ y (by rw [abs_lt] at hd3 ⊢; constructor <;> linarith)
    have e2 := g₃ z (by rw [abs_lt] at hd3 ⊢; constructor <;> linarith)
    calc |f y - f z| = |(f y - f b) - (f z - f b)| := by ring_nf
      _ ≤ |f y - f b| + |f z - f b| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add e1 e2
      _ = ε := by ring
  · have e1 := g₃ y (by rw [abs_lt] at hd3 ⊢; constructor <;> linarith)
    have e2 := g₃ z (by rw [abs_lt] at hd3 ⊢; constructor <;> linarith)
    calc |f y - f z| = |(f y - f b) - (f z - f b)| := by ring_nf
      _ ≤ |f y - f b| + |f z - f b| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add e1 e2
      _ = ε := by ring
  · exact g₂ y ⟨hyb, hy.2⟩ z ⟨hzb, hz.2⟩ hd2

/-- **Theorem 1** of the Appendix: a function continuous on `[a, b]` is uniformly
continuous there.  Spivak's proof: the set of `x` for which `f` is `ε`-good on
`[a, x]` has supremum `b`, and contains it. -/
theorem appendix_theorem1 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b) :
    UniformlyContinuousOn' f (Icc a b) := by
  intro ε hε
  set A := {x | x ∈ Icc a b ∧ EpsGood f ε a x}
  have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, 1, one_pos, fun y hy z hz _ => by
    rw [show y = a by linarith [hy.1, hy.2], show z = a by linarith [hz.1, hz.2], sub_self,
      abs_zero]; exact hε⟩
  have hne : A.Nonempty := ⟨a, haA⟩
  have hbdd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  set α := sSup A
  have hα : α ∈ Icc a b := ⟨le_csSup hbdd haA, csSup_le hne fun x hx => hx.1.2⟩
  -- `ε`-good on intervals of the form `[x, y]` inside a small neighbourhood of `α`
  obtain ⟨δ₀, hδ₀, hd₀⟩ := hc α hα (ε / 2) (by linarith)
  have hnear : ∀ u v, α - δ₀ / 2 ≤ u → v ≤ α + δ₀ / 2 →
      ∃ δ > 0, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v, |y - z| < δ → |f y - f z| < ε := by
    intro u v hu hv
    refine ⟨1, one_pos, fun y hy z hz _ => ?_⟩
    have e1 := hd₀ y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
    have e2 := hd₀ z (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
    calc |f y - f z| = |(f y - f α) - (f z - f α)| := by ring_nf
      _ ≤ |f y - f α| + |f z - f α| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add e1 e2
      _ = ε := by ring
  -- some `x ∈ A` lies within `δ₀/2` of `α`
  have hxA : ∃ x ∈ A, α - δ₀ / 2 ≤ x := by
    rcases eq_or_lt_of_le hα.1 with h | h
    · exact ⟨a, haA, by rw [← h]; linarith⟩
    · obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup hne (show max a (α - δ₀ / 2) < α from
        max_lt h (by linarith))
      exact ⟨x, hx, le_trans (le_max_right _ _) hlt.le⟩
  obtain ⟨x, hx, hxα⟩ := hxA
  -- then `f` is `ε`-good on `[a, y]` for every `y ∈ [α, min(b, α + δ₀/2)]`
  have hgood : ∀ y, α ≤ y → y ≤ b → y ≤ α + δ₀ / 2 → EpsGood f ε a y := by
    intro y hy1 hy2 hy3
    have hxα' : x ≤ α := le_csSup hbdd hx
    exact appendix_lemma hx.1.1 (by linarith) (hc x hx.1) hx.2 (hnear x y hxα hy3)
  -- so `α = b` (else points beyond `α` would be in `A`), and `b ∈ A`
  have hαb : α = b := by
    by_contra hne'
    have hlt : α < b := lt_of_le_of_ne hα.2 hne'
    set y := min b (α + δ₀ / 2)
    have hy : y ∈ A := ⟨⟨by linarith [hα.1, lt_min hlt (show α < α + δ₀ / 2 by linarith)],
      min_le_left _ _⟩, hgood y (le_of_lt (lt_min hlt (by linarith))) (min_le_left _ _) (min_le_right _ _)⟩
    have := le_csSup hbdd hy
    have : α < y := lt_min hlt (by linarith)
    linarith
  obtain ⟨δ, hδ, hd⟩ := hgood b (by rw [hαb]) le_rfl (by linarith)
  exact ⟨δ, hδ, fun y hy z hz hyz => hd y hy z hz hyz⟩

/-- Appendix Problem 4: Theorem 7-2 (boundedness) from uniform continuity. -/
theorem appendix_problem4 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b) :
    ∃ N, ∀ x ∈ Icc a b, f x ≤ N := by
  obtain ⟨δ, hδ, hd⟩ := appendix_theorem1 hab hc 1 one_pos
  -- cover `[a, b]` by `n` steps of length `< δ`; each step changes `f` by `< 1`
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨|f a| + n + 1, fun x hx => ?_⟩
  -- the points `a + k(x − a)/(n+1)` march from `a` to `x` in steps `< δ`
  have hstep : (x - a) / (n + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith [hx.1, hx.2]
  have key : ∀ k : ℕ, k ≤ n + 1 → f (a + k * ((x - a) / (n + 1))) ≤ |f a| + k := by
    intro k; induction k with
    | zero => intro _; simp [le_abs_self]
    | succ k ih =>
      intro hk
      have hk' : (k:ℝ) + 1 ≤ n + 1 := by exact_mod_cast hk
      have hxa : 0 ≤ x - a := by linarith [hx.1]
      have hmem : ∀ j : ℝ, 0 ≤ j → j ≤ n + 1 → a + j * ((x - a) / (n + 1)) ∈ Icc a b := by
        intro j hj0 hj
        refine ⟨by have : 0 ≤ j * ((x - a) / (n + 1)) := by positivity
                   linarith, ?_⟩
        have : j * ((x - a) / (n + 1)) ≤ x - a := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith [hx.2]
      have e := hd (a + (k + 1 : ℕ) * ((x - a) / (n + 1))) (by push_cast; exact hmem _ (by positivity) hk')
        (a + k * ((x - a) / (n + 1))) (hmem _ (by positivity) (by linarith))
        (by push_cast; rw [show a + (k + 1) * ((x - a) / (n + 1)) - (a + k * ((x - a) / (n + 1))) =
          (x - a) / (n + 1) by ring, abs_of_nonneg (by positivity)]; exact hstep)
      have := ih (by omega)
      push_cast at e ⊢
      linarith [(abs_lt.mp e).2]
  have := key (n + 1) le_rfl
  push_cast at this
  rw [show a + (n + 1) * ((x - a) / (n + 1)) = x by field_simp; ring] at this
  linarith

/-- Appendix Problem 1: `x²` is not uniformly continuous on `[0, ∞)`, and
`sin(1/x)` is continuous and bounded but not uniformly continuous on `(0, 1]`. -/
theorem appendix_problem1 :
    ¬ UniformlyContinuousOn' (fun x => x ^ 2) (Ici 0) ∧
      ¬ UniformlyContinuousOn' (fun x => Real.sin (1 / x)) (Ioc 0 1) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
    set x := 1 / δ
    have := hd (x + δ / 2) (by simp only [mem_Ici]; positivity) x (by simp only [mem_Ici]; positivity)
      (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    simp only at this
    rw [abs_lt] at this
    have hxδ : x * δ = 1 := by simp only [x]; field_simp
    nlinarith [this.2]
  · intro h
    obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
    -- points `1/(π/2 + 2kπ)` and `1/(3π/2 + 2kπ)` where `sin(1/x) = 1` and `−1`
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hπ := Real.pi_gt_three
    have hk1 : (1:ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    set p := π / 2 + (k + 1 : ℕ) * (2 * π)
    set q := 3 * π / 2 + (k + 1 : ℕ) * (2 * π)
    have hp : 0 < p := by positivity
    have hq : 0 < q := by positivity
    have hpq : p < q := by simp only [p, q]; linarith
    have hkp : 1 / δ < p := by simp only [p]; push_cast; nlinarith
    have hdist : |1 / p - 1 / q| < δ := by
      rw [abs_of_pos (by rw [sub_pos]; exact one_div_lt_one_div_of_lt hp hpq)]
      calc 1 / p - 1 / q < 1 / p := by linarith [show 0 < 1 / q by positivity]
        _ < δ := by rw [div_lt_iff₀ hp]; rwa [div_lt_iff₀ hδ, mul_comm] at hkp
    have hp1 : 1 / p ≤ 1 := by rw [div_le_one hp]; simp only [p]; push_cast; nlinarith
    have hq1 : 1 / q ≤ 1 := by rw [div_le_one hq]; simp only [q]; push_cast; nlinarith
    have := hd (1 / p) ⟨by positivity, hp1⟩ (1 / q) ⟨by positivity, hq1⟩ hdist
    simp only [one_div_one_div] at this
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, Real.sin_add_nat_mul_two_pi,
      show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two] at this
    norm_num at this

/-- Appendix Problem 2(a): sums of uniformly continuous functions. -/
theorem appendix_problem2_a {f g : ℝ → ℝ} {A : Set ℝ} (hf : UniformlyContinuousOn' f A)
    (hg : UniformlyContinuousOn' g A) : UniformlyContinuousOn' (fun x => f x + g x) A := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ?_⟩
  have e1 := h₁ x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have e2 := h₂ x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
  calc |f x + g x - (f y + g y)| = |(f x - f y) + (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
    _ < ε := by linarith

/-- Appendix Problem 2(b): products of bounded uniformly continuous functions. -/
theorem appendix_problem2_b {f g : ℝ → ℝ} {A : Set ℝ} {M : ℝ} (hM : 0 < M)
    (hfb : ∀ x ∈ A, |f x| ≤ M) (hgb : ∀ x ∈ A, |g x| ≤ M)
    (hf : UniformlyContinuousOn' f A) (hg : UniformlyContinuousOn' g A) :
    UniformlyContinuousOn' (fun x => f x * g x) A := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / (2 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ?_⟩
  have e1 := h₁ x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have e2 := h₂ x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
  calc |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
    _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ M * |g x - g y| + M * |f x - f y| := by
        gcongr
        · exact hfb x hx
        · exact hgb y hy
    _ < M * (ε / (2 * M)) + M * (ε / (2 * M)) := by gcongr
    _ = ε := by field_simp; ring

/-- Appendix Problem 2(c): boundedness is needed: `x · x` on `[0, ∞)`. -/
theorem appendix_problem2_c :
    UniformlyContinuousOn' (fun x => x) (Ici 0) ∧ ¬ UniformlyContinuousOn' (fun x => x * x) (Ici 0) := by
  refine ⟨fun ε hε => ⟨ε, hε, fun x _ y _ h => h⟩, fun h => ?_⟩
  exact appendix_problem1.1 (by simpa [sq] using h)

/-- Appendix Problem 2(d): composites of uniformly continuous functions. -/
theorem appendix_problem2_d {f g : ℝ → ℝ} {A B : Set ℝ} (hf : UniformlyContinuousOn' f A)
    (hg : UniformlyContinuousOn' g B) (hmaps : ∀ x ∈ A, f x ∈ B) :
    UniformlyContinuousOn' (fun x => g (f x)) A := by
  intro ε hε
  obtain ⟨η, hη, hgη⟩ := hg ε hε
  obtain ⟨δ, hδ, hfδ⟩ := hf η hη
  exact ⟨δ, hδ, fun x hx y hy hxy => hgη _ (hmaps x hx) _ (hmaps y hy) (hfδ x hx y hy hxy)⟩

end Chapter08
end Spivak
