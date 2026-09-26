/-
# Spivak, *Calculus*, Chapter 7: the remaining problems
-/
import SpivakCalculus.Chapter06Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter07

open Chapter05 Chapter06 Set Real

/-! ## Tools -/

/-- A function continuous and nonvanishing on an interval keeps one sign there
(otherwise the Intermediate Value Theorem gives a zero). -/
theorem sign_const {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint f x) (hne : ∀ x ∈ I, f x ≠ 0) :
    (∀ x ∈ I, 0 < f x) ∨ (∀ x ∈ I, f x < 0) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := h
  have hfx' : f x < 0 := lt_of_le_of_ne hfx (hne x hx)
  have hfy' : 0 < f y := lt_of_le_of_ne hfy (Ne.symm (hne y hy))
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; linarith) with hxy | hxy
  · obtain ⟨z, hz, hfz⟩ := theorem4 hxy (fun t ht => hc t (hI.out hx hy ht)) ⟨hfx', hfy'⟩
    exact hne z (hI.out hx hy ⟨hz.1.le, hz.2.le⟩) hfz
  · obtain ⟨z, hz, hfz⟩ := theorem5 hxy (fun t ht => hc t (hI.out hy hx ht)) ⟨hfx', hfy'⟩
    exact hne z (hI.out hy hx ⟨hz.1.le, hz.2.le⟩) hfz

theorem contOn_of_cont {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : ContinuousOnIcc f a b :=
  fun x _ => Bridge.of_continuousAt hf.continuousAt

/-! ## Problem 1: bounds, maxima and minima -/

theorem problem1_i :
    (∀ x ∈ Ioo (-1:ℝ) 1, 0 ≤ x ^ 2 ∧ x ^ 2 ≤ 1) ∧ (∀ x ∈ Ioo (-1:ℝ) 1, (0:ℝ) ^ 2 ≤ x ^ 2) ∧
      ¬ ∃ y ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioo (-1:ℝ) 1, x ^ 2 ≤ y ^ 2 := by
  refine ⟨fun x hx => ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩, fun x _ => by simp; positivity,
    fun ⟨y, hy, h⟩ => ?_⟩
  have hya := abs_lt.mpr ⟨hy.1, hy.2⟩
  have := h ((|y| + 1) / 2) ⟨by linarith [abs_nonneg y], by linarith⟩
  nlinarith [sq_abs y, abs_nonneg y]

theorem problem1_ii :
    (∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ x ^ 3 ∧ x ^ 3 ≤ 1) ∧
      (¬ ∃ y ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioo (-1:ℝ) 1, x ^ 3 ≤ y ^ 3) ∧
      ¬ ∃ y ∈ Ioo (-1:ℝ) 1, ∀ x ∈ Ioo (-1:ℝ) 1, y ^ 3 ≤ x ^ 3 := by
  have hm := (Odd.strictMono_pow (R := ℝ) (show Odd 3 by decide))
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_⟩
  · have := hm.monotone hx.1.le; norm_num at this; exact this
  · have := hm.monotone hx.2.le; norm_num at this; exact this
  · have := h ((y + 1) / 2) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := hm (show y < (y + 1) / 2 by linarith [hy.2])
    simp only at this; linarith
  · have := h ((y - 1) / 2) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have := hm (show (y - 1) / 2 < y by linarith [hy.1])
    simp only at this; linarith

theorem problem1_iii_iv :
    (∀ x : ℝ, (0:ℝ) ^ 2 ≤ x ^ 2) ∧ (¬ ∃ M, ∀ x : ℝ, x ^ 2 ≤ M) ∧
      ¬ ∃ M, ∀ x ∈ Ici (0:ℝ), x ^ 2 ≤ M := by
  refine ⟨fun x => by simp; positivity, fun ⟨M, h⟩ => ?_, fun ⟨M, h⟩ => ?_⟩
  · have := h (|M| + 1); nlinarith [le_abs_self M, abs_nonneg M]
  · have := h (|M| + 1) (by simp only [mem_Ici]; positivity); nlinarith [le_abs_self M, abs_nonneg M]

/-- (vii): Thomae's function on `[0, 1]`: maximum `1` (at `0`), minimum `0`. -/
theorem problem1_vii :
    (∀ x, 0 ≤ thomae x ∧ thomae x ≤ 1) ∧ thomae 0 = 1 ∧ thomae (√2 / 2) = 0 ∧
      √2 / 2 ∈ Icc (0:ℝ) 1 := by
  have h2 : √2 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  refine ⟨fun x => ?_, by simpa using thomae_rat 0, ?_, ⟨by positivity, by linarith⟩⟩
  · by_cases h : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := h
      rw [thomae_rat]
      have : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
    · rw [thomae_irrat (fun ⟨q, hq⟩ => h ⟨q, hq⟩)]; norm_num
  · apply thomae_irrat
    have := irrational_sqrt_two.div_natCast (m := 2) (by norm_num)
    simpa using this

open Classical in
/-- (viii): `1` on the irrationals and `1/q` at `p/q`. -/
noncomputable def g1viii (x : ℝ) : ℝ := if Irrational x then 1 else thomae x

/-- (viii): bounded, maximum `1`, but no minimum. -/
theorem problem1_viii :
    (∀ x, 0 < g1viii x ∧ g1viii x ≤ 1) ∧ g1viii 0 = 1 ∧
      ¬ ∃ y ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, g1viii y ≤ g1viii x := by
  have hrat : ∀ q : ℚ, g1viii q = 1 / q.den := fun q => by
    simp [g1viii, thomae_rat, show ¬ Irrational (q : ℝ) from fun h => h ⟨q, rfl⟩]
  refine ⟨fun x => ?_, by simpa using hrat 0, fun ⟨y, hy, h⟩ => ?_⟩
  · by_cases h : Irrational x
    · simp [g1viii, h]
    · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = x := by
        by_contra hq; exact h (fun ⟨r, hr⟩ => hq ⟨r, hr⟩)
      rw [hrat]
      have : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  · -- a value smaller than `g(y)` always exists: `1/(q + 1)` at `x = 1/(q + 1)`
    by_cases hirr : Irrational y
    · have := h (1 / 2) ⟨by norm_num, by norm_num⟩
      have e : g1viii (1 / 2) = 1 / 2 := by
        have := hrat (1 / 2); push_cast at this; rw [this]; norm_num
      rw [e] at this; simp only [g1viii, if_pos hirr] at this; norm_num at this
    · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = y := by
        by_contra hq; exact hirr (fun ⟨r, hr⟩ => hq ⟨r, hr⟩)
      set m := q.den + 1
      have hm : ((1 / (m : ℚ)) : ℚ).den = m := by
        rw [one_div, Rat.inv_natCast_den, if_neg (by omega)]
      have := h (((1 / (m : ℚ)) : ℚ) : ℝ) ⟨by push_cast; positivity,
        by push_cast; rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ m by omega)⟩
      rw [hrat, hrat, hm] at this
      have hq : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
      rw [div_le_div_iff₀ hq (by positivity)] at this
      push_cast [m] at this
      linarith

open Classical in
/-- (ix): `1` on the irrationals and `−1/q` at `p/q`: maximum `1`, minimum `−1`. -/
noncomputable def g1ix (x : ℝ) : ℝ := if Irrational x then 1 else -thomae x

theorem problem1_ix :
    (∀ x, -1 ≤ g1ix x ∧ g1ix x ≤ 1) ∧ g1ix 0 = -1 ∧ g1ix (√2 / 2) = 1 := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · by_cases h : Irrational x
    · simp [g1ix, h]
    · simp only [g1ix, h, if_false]
      have := (problem1_vii.1 x)
      constructor <;> linarith [this.1, this.2]
  · simp only [g1ix, show ¬ Irrational (0:ℝ) from fun h => h ⟨0, by simp⟩, if_false]
    rw [problem1_vii.2.1]
  · have : Irrational (√2 / 2) := by
      have := irrational_sqrt_two.div_natCast (m := 2) (by norm_num); simpa using this
    simp [g1ix, this]

/-- (xi): `sin²(cos x + √(a + a²))` is continuous, so it has a maximum and a minimum
on `[0, a³]`. -/
theorem problem1_xi {a : ℝ} (ha : 0 ≤ a ^ 3) :
    (∃ y ∈ Icc (0:ℝ) (a ^ 3), ∀ x ∈ Icc (0:ℝ) (a ^ 3),
        Real.sin (Real.cos x + √(a + a ^ 2)) ^ 2 ≤ Real.sin (Real.cos y + √(a + a ^ 2)) ^ 2) ∧
      ∃ y ∈ Icc (0:ℝ) (a ^ 3), ∀ x ∈ Icc (0:ℝ) (a ^ 3),
        Real.sin (Real.cos y + √(a + a ^ 2)) ^ 2 ≤ Real.sin (Real.cos x + √(a + a ^ 2)) ^ 2 :=
  ⟨theorem3 ha (contOn_of_cont (by fun_prop) _ _), theorem7 ha (contOn_of_cont (by fun_prop) _ _)⟩

/-- (xii): `[x]` on `[0, a]` has maximum `[a]` and minimum `0`. -/
theorem problem1_xii {a : ℝ} (ha : 0 ≤ a) :
    ∀ x ∈ Icc (0:ℝ) a, (⌊(0:ℝ)⌋ : ℝ) ≤ ⌊x⌋ ∧ (⌊x⌋ : ℝ) ≤ ⌊a⌋ := by
  intro x hx
  exact ⟨by exact_mod_cast Int.floor_le_floor hx.1, by exact_mod_cast Int.floor_le_floor hx.2⟩

/-! ## Problems 2 and 3: locating roots -/

theorem problem2_i : ∃ x ∈ Ioo (-2:ℝ) (-1), x ^ 3 - x + 3 = 0 := by
  obtain ⟨x, hx, h⟩ := theorem1 (f := fun x => x ^ 3 - x + 3) (a := -2) (b := -1) (by norm_num)
    (contOn_of_cont (by fun_prop) _ _) (by norm_num) (by norm_num)
  exact ⟨x, hx, h⟩

theorem problem2_ii : ∃ x ∈ Ioo (-5:ℝ) (-4), x ^ 5 + 5 * x ^ 4 + 2 * x + 1 = 0 := by
  obtain ⟨x, hx, h⟩ := theorem1 (f := fun x => x ^ 5 + 5 * x ^ 4 + 2 * x + 1) (a := -5) (b := -4)
    (by norm_num) (contOn_of_cont (by fun_prop) _ _) (by norm_num) (by norm_num)
  exact ⟨x, hx, h⟩

theorem problem2_iii : ∃ x ∈ Ioo (-1:ℝ) 0, x ^ 5 + x + 1 = 0 := by
  obtain ⟨x, hx, h⟩ := theorem1 (f := fun x => x ^ 5 + x + 1) (a := -1) (b := 0) (by norm_num)
    (contOn_of_cont (by fun_prop) _ _) (by norm_num) (by norm_num)
  exact ⟨x, hx, h⟩

theorem problem2_iv : (1 / 2 : ℝ) ∈ Icc 0 1 ∧ 4 * (1 / 2 : ℝ) ^ 2 - 4 * (1 / 2) + 1 = 0 :=
  ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem problem3_i : ∃ x : ℝ, x ^ 179 + 163 / (1 + x ^ 2 + Real.sin x ^ 2) = 119 := by
  have hc : Continuous (fun x : ℝ => x ^ 179 + 163 / (1 + x ^ 2 + Real.sin x ^ 2)) := by
    refine (continuous_pow 179).add (continuous_const.div (by fun_prop) (fun x => by positivity))
  have h0 : (0:ℝ) ^ 179 + 163 / (1 + 0 ^ 2 + Real.sin 0 ^ 2) = 163 := by simp
  have hm2 : (fun x : ℝ => x ^ 179 + 163 / (1 + x ^ 2 + Real.sin x ^ 2)) (-2) < 119 := by
    show (-2:ℝ) ^ 179 + 163 / (1 + (-2) ^ 2 + Real.sin (-2) ^ 2) < 119
    have : 163 / (1 + (-2:ℝ) ^ 2 + Real.sin (-2) ^ 2) ≤ 163 :=
      div_le_self (by norm_num) (by nlinarith [sq_nonneg (Real.sin (-2))])
    norm_num at this ⊢; linarith
  obtain ⟨x, -, hx⟩ := theorem4 (by norm_num : (-2:ℝ) < 0) (contOn_of_cont hc _ _)
    ⟨hm2, by rw [h0]; norm_num⟩
  exact ⟨x, hx⟩

theorem problem3_ii : ∃ x : ℝ, Real.sin x = x - 1 := by
  obtain ⟨x, -, hx⟩ := theorem5 (f := fun x => Real.sin x - x + 1) (c := 0) Real.pi_pos
    (contOn_of_cont (by fun_prop) _ _)
    ⟨by show Real.sin π - π + 1 < 0; rw [Real.sin_pi]; linarith [Real.pi_gt_three],
      by show (0:ℝ) < Real.sin 0 - 0 + 1; simp⟩
  exact ⟨x, by linarith⟩

/-! ## Problem 4(a): degree `n`, exactly `k` roots -/

open Polynomial in
theorem problem4_a (k m : ℕ) :
    ((∏ i ∈ Finset.range k, (X - C (i:ℝ))) * (X ^ 2 + 1) ^ m).natDegree = k + 2 * m ∧
      ∀ x : ℝ, ((∏ i ∈ Finset.range k, (X - C (i:ℝ))) * (X ^ 2 + 1) ^ m).eval x = 0 ↔
        ∃ i < k, x = i := by
  have hq : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  constructor
  · rw [natDegree_mul (Monic.ne_zero (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)))
      (pow_ne_zero _ (by intro h; have := congrArg natDegree h; simp [hq] at this)),
      natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _), natDegree_pow, hq]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    ring
  · intro x
    rw [eval_mul, eval_prod, eval_pow]
    simp only [eval_add, eval_pow, eval_X, eval_one, eval_sub, eval_C]
    rw [mul_eq_zero, Finset.prod_eq_zero_iff]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Finset.mem_range.mp hi, by linarith⟩
      · exact absurd h (pow_ne_zero _ (by positivity))
    · rintro ⟨i, hi, rfl⟩
      exact Or.inl ⟨i, Finset.mem_range.mpr hi, sub_self _⟩

/-! ## Problems 6–9: continuous square roots -/

/-- Problem 6: the continuous solutions of `x² + f(x)² = 1` on `[−1, 1]` are
`±√(1 − x²)`. -/
theorem problem6 {f : ℝ → ℝ} (hc : ∀ x ∈ Icc (-1:ℝ) 1, ContinuousAtPoint f x)
    (heq : ∀ x ∈ Icc (-1:ℝ) 1, x ^ 2 + f x ^ 2 = 1) :
    (∀ x ∈ Icc (-1:ℝ) 1, f x = √(1 - x ^ 2)) ∨ (∀ x ∈ Icc (-1:ℝ) 1, f x = -√(1 - x ^ 2)) := by
  have hne : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≠ 0 := fun x hx h => by
    have := heq x ⟨hx.1.le, hx.2.le⟩; rw [h] at this; nlinarith [hx.1, hx.2]
  have hend : ∀ x ∈ Icc (-1:ℝ) 1, x ∉ Ioo (-1:ℝ) 1 → f x = 0 ∧ 1 - x ^ 2 = 0 := by
    intro x hx hnot
    have hx1 : x = -1 ∨ x = 1 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with h | h
      · left; linarith [hx.1]
      · right; linarith [hx.2]
    have hsq : 1 - x ^ 2 = 0 := by rcases hx1 with rfl | rfl <;> norm_num
    have := heq x hx
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith), hsq⟩
  rcases sign_const ordConnected_Ioo (fun x hx => hc x ⟨hx.1.le, hx.2.le⟩) hne with hpos | hneg
  · left
    intro x hx
    by_cases hxI : x ∈ Ioo (-1:ℝ) 1
    · rw [show 1 - x ^ 2 = f x ^ 2 by linarith [heq x hx], Real.sqrt_sq (hpos x hxI).le]
    · obtain ⟨h1, h2⟩ := hend x hx hxI; rw [h1, h2, Real.sqrt_zero]
  · right
    intro x hx
    by_cases hxI : x ∈ Ioo (-1:ℝ) 1
    · rw [show 1 - x ^ 2 = (-f x) ^ 2 by linarith [heq x hx], Real.sqrt_sq (by linarith [hneg x hxI])]
      ring
    · obtain ⟨h1, h2⟩ := hend x hx hxI; rw [h1, h2, Real.sqrt_zero, neg_zero]

/-- Problem 7: there are exactly four continuous functions with `f(x)² = x²`:
`x`, `−x`, `|x|`, `−|x|`. -/
theorem problem7 {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (heq : ∀ x, f x ^ 2 = x ^ 2) :
    f = (fun x => x) ∨ f = (fun x => -x) ∨ f = (fun x => |x|) ∨ f = (fun x => -|x|) := by
  have hsq : ∀ x, f x = x ∨ f x = -x := fun x => sq_eq_sq_iff_eq_or_eq_neg.mp (heq x)
  have hne : ∀ x, x ≠ 0 → f x ≠ 0 := fun x hx h => by
    have := heq x; rw [h] at this
    have h2 : x ^ 2 = 0 := by nlinarith
    exact hx (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
  have h0 : f 0 = 0 := by have := heq 0; simpa using this
  have hR := sign_const (I := Ioi 0) ordConnected_Ioi (fun x _ => hc x) (fun x hx => hne x (ne_of_gt hx))
  have hL := sign_const (I := Iio 0) ordConnected_Iio (fun x _ => hc x) (fun x hx => hne x (ne_of_lt hx))
  -- on each side, the sign fixes which square root `f` is
  have right : ∀ s : ℝ, (∀ x ∈ Ioi (0:ℝ), 0 < s * f x) → ∀ x > 0, f x = s⁻¹ * x ∨ True := fun _ _ _ _ => Or.inr trivial
  have fR : (∀ x > 0, f x = x) ∨ (∀ x > 0, f x = -x) := by
    rcases hR with h | h
    · left; intro x hx
      rcases hsq x with e | e
      · exact e
      · have := h x hx; rw [e] at this; linarith [show (0:ℝ) < x from hx]
    · right; intro x hx
      rcases hsq x with e | e
      · have := h x hx; rw [e] at this; linarith [show (0:ℝ) < x from hx]
      · exact e
  have fL : (∀ x < 0, f x = x) ∨ (∀ x < 0, f x = -x) := by
    rcases hL with h | h
    · right; intro x hx
      rcases hsq x with e | e
      · have := h x hx; rw [e] at this; linarith [show x < (0:ℝ) from hx]
      · exact e
    · left; intro x hx
      rcases hsq x with e | e
      · exact e
      · have := h x hx; rw [e] at this; linarith [show x < (0:ℝ) from hx]
  have ext : ∀ g : ℝ → ℝ, g 0 = 0 → (∀ x > 0, f x = g x) → (∀ x < 0, f x = g x) → f = g := by
    intro g hg0 hp hn
    funext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact hn x h
    · rw [h0, hg0]
    · exact hp x h
  rcases fR with hp | hp <;> rcases fL with hn | hn
  · left; exact ext _ rfl hp hn
  · right; right; left
    exact ext _ (by simp) (fun x hx => by rw [hp x hx, abs_of_pos hx])
      (fun x hx => by rw [hn x hx, abs_of_neg hx])
  · right; right; right
    exact ext _ (by simp) (fun x hx => by rw [hp x hx, abs_of_pos hx])
      (fun x hx => by rw [hn x hx, abs_of_neg hx, neg_neg])
  · right; left; exact ext _ (by simp) hp hn

/-- Problem 8: if `f² = g²` and `f` never vanishes (both continuous), then
`g = f` or `g = −f`. -/
theorem problem8 {f g : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x) (hg : ∀ x, ContinuousAtPoint g x)
    (heq : ∀ x, f x ^ 2 = g x ^ 2) (hne : ∀ x, f x ≠ 0) :
    (∀ x, f x = g x) ∨ (∀ x, f x = -g x) := by
  have hq : ∀ x, g x / f x = 1 ∨ g x / f x = -1 := fun x => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq x) with h | h
    · left; rw [h, div_self (by rw [← h]; exact hne x)]
    · right; rw [h]; field_simp [show g x ≠ 0 from fun h' => hne x (by rw [h, h', neg_zero])]
  have hqc : ∀ x ∈ (univ : Set ℝ), ContinuousAtPoint (fun x => g x / f x) x :=
    fun x _ => theorem1_div (hg x) (hf x) (hne x)
  rcases sign_const ordConnected_univ hqc (fun x _ => by rcases hq x with h | h <;> simp [h]) with
    hpos | hneg
  · left; intro x
    rcases hq x with h | h
    · rw [div_eq_one_iff_eq (hne x)] at h; exact h.symm
    · have : 0 < g x / f x := hpos x trivial; linarith
  · right; intro x
    rcases hq x with h | h
    · have : g x / f x < 0 := hneg x trivial; linarith
    · rw [div_eq_iff (hne x)] at h; linarith

/-- Problem 9(a): a continuous function vanishing only at `a` and positive on
both sides somewhere is positive everywhere else. -/
theorem problem9_a {f : ℝ → ℝ} {a : ℝ} (hc : ∀ x, ContinuousAtPoint f x)
    (hz : ∀ x, f x = 0 ↔ x = a) (hr : ∃ x > a, 0 < f x) (hl : ∃ x < a, 0 < f x) :
    ∀ x, x ≠ a → 0 < f x := by
  intro x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rcases sign_const (I := Iio a) ordConnected_Iio (fun y _ => hc y)
        (fun y hy => fun h0 => ne_of_lt hy ((hz y).mp h0)) with hp | hn
    · exact hp x h
    · obtain ⟨y, hy, hfy⟩ := hl; linarith [hn y hy]
  · rcases sign_const (I := Ioi a) ordConnected_Ioi (fun y _ => hc y)
        (fun y hy => fun h0 => ne_of_gt hy ((hz y).mp h0)) with hp | hn
    · exact hp x h
    · obtain ⟨y, hy, hfy⟩ := hr; linarith [hn y hy]

/-- Problem 9(b): if instead `f` is positive somewhere to the right and negative
somewhere to the left, it is positive to the right and negative to the left. -/
theorem problem9_b {f : ℝ → ℝ} {a : ℝ} (hc : ∀ x, ContinuousAtPoint f x)
    (hz : ∀ x, f x = 0 ↔ x = a) (hr : ∃ x > a, 0 < f x) (hl : ∃ x < a, f x < 0) :
    (∀ x > a, 0 < f x) ∧ ∀ x < a, f x < 0 := by
  constructor
  · intro x h
    rcases sign_const (I := Ioi a) ordConnected_Ioi (fun y _ => hc y)
        (fun y hy => fun h0 => ne_of_gt hy ((hz y).mp h0)) with hp | hn
    · exact hp x h
    · obtain ⟨y, hy, hfy⟩ := hr; linarith [hn y hy]
  · intro x h
    rcases sign_const (I := Iio a) ordConnected_Iio (fun y _ => hc y)
        (fun y hy => fun h0 => ne_of_lt hy ((hz y).mp h0)) with hp | hn
    · obtain ⟨y, hy, hfy⟩ := hl; linarith [hp y hy]
    · exact hn x h

/-- Problem 9(c): `x³ + x²y + xy² + y³ = (x + y)(x² + y²)` has the sign of `x + y`. -/
theorem problem9_c {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    (0 < x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 ↔ 0 < x + y) ∧
      (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 < 0 ↔ x + y < 0) := by
  have hq : 0 < x ^ 2 + y ^ 2 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  rw [show x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 = (x + y) * (x ^ 2 + y ^ 2) by ring]
  exact ⟨⟨fun h => pos_of_mul_pos_left h hq.le, fun h => mul_pos h hq⟩,
    ⟨fun h => neg_of_mul_neg_left h hq.le, fun h => mul_neg_of_neg_of_pos h hq⟩⟩

/-! ## Problem 12: the other diagonal -/

/-- (b): if `g(0) = 0, g(1) = 1` (or the reverse), `f` and `g` meet. -/
theorem problem12_b {f g : ℝ → ℝ} (hf : ContinuousOnIcc f 0 1) (hg : ContinuousOnIcc g 0 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1)
    (hends : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0)) : ∃ x ∈ Icc (0:ℝ) 1, f x = g x := by
  have h0 := hmaps 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hmaps 1 ⟨zero_le_one, le_rfl⟩
  have hd : ContinuousOnIcc (fun t => f t - g t) 0 1 := sub_continuousOnIcc hf hg
  -- `f − g` changes sign (weakly) between `0` and `1`
  have key : ∀ u v : ℝ, u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 → f u - g u ≤ 0 → 0 ≤ f v - g v →
      ∃ x ∈ Icc (0:ℝ) 1, f x = g x := by
    intro u v huv hu hv
    rcases eq_or_lt_of_le hu with hu | hu
    · exact ⟨u, by rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num, by linarith⟩
    rcases eq_or_lt_of_le hv with hv | hv
    · exact ⟨v, by rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num, by linarith⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨x, hx, hfx⟩ := theorem4 (f := fun t => f t - g t) (c := 0) one_pos hd ⟨hu, hv⟩
      exact ⟨x, ⟨hx.1.le, hx.2.le⟩, by linarith [hfx]⟩
    · obtain ⟨x, hx, hfx⟩ := theorem5 (f := fun t => f t - g t) (c := 0) one_pos hd ⟨hu, hv⟩
      exact ⟨x, ⟨hx.1.le, hx.2.le⟩, by linarith [hfx]⟩
  rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact key 1 0 (Or.inr ⟨rfl, rfl⟩) (by rw [e1]; linarith [h1.2]) (by rw [e0]; linarith [h0.1])
  · exact key 0 1 (Or.inl ⟨rfl, rfl⟩) (by rw [e0]; linarith [h0.2]) (by rw [e1]; linarith [h1.1])

/-- (a): `f` also meets the other diagonal `y = 1 − x`. -/
theorem problem12_a {f : ℝ → ℝ} (hf : ContinuousOnIcc f 0 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (0:ℝ) 1, f x = 1 - x :=
  problem12_b hf (contOn_of_cont (by fun_prop) _ _) hmaps (Or.inr ⟨by norm_num, by norm_num⟩)

/-! ## Problem 13(a): `sin(1/x)` has the intermediate value property -/

/-- `sin(1/x)` takes every value of `[−1, 1]` on `(0, ε)`. -/
theorem sin_inv_hits {c ε : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) (hε : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, Real.sin (1 / x) = c := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε + 1)
  have hasin := Real.neg_pi_div_two_le_arcsin c
  have hπ := Real.pi_gt_three
  set t := Real.arcsin c + k * (2 * π) with ht
  have hk1 : (1:ℝ) < k := by linarith [show 0 < 1 / ε by positivity]
  have htpos : 1 / ε < t := by rw [ht]; nlinarith
  have ht0 : 0 < t := lt_trans (by positivity) htpos
  refine ⟨1 / t, ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ ht0]; rwa [div_lt_iff₀ hε, mul_comm] at htpos
  · rw [one_div_one_div, ht, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hc.1 hc.2]

open Classical in
/-- `sin(1/x)` with the value `0` at `0`. -/
noncomputable def sinInv (x : ℝ) : ℝ := if x = 0 then 0 else Real.sin (1 / x)

/-- (a): `sinInv` is not continuous at `0`, but it takes every value between any
two of its values on `[−1, 1]`. -/
theorem problem13_a :
    ¬ ContinuousAtPoint sinInv 0 ∧
      ∀ u v, u < v → ∀ c, (sinInv u < c ∧ c < sinInv v) ∨ (sinInv v < c ∧ c < sinInv u) →
        ∃ x ∈ Ioo u v, sinInv x = c := by
  have hval : ∀ x, sinInv x ∈ Icc (-1:ℝ) 1 := fun x => by
    unfold sinInv; split_ifs
    · norm_num
    · exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  constructor
  · intro hc
    apply sin_inv_no_limit
    have h0 : sinInv 0 = 0 := by simp [sinInv]
    have hl := (continuousAtPoint_iff _ _).mp hc
    rw [h0] at hl
    refine ⟨0, Chapter05.problem11 one_pos (fun x hx0 _ => ?_) hl⟩
    have : x ≠ 0 := by rw [sub_zero] at hx0; exact abs_pos.mp hx0
    simp [sinInv, this]
  · intro u v huv c hcb
    have hc : c ∈ Icc (-1:ℝ) 1 := by
      rcases hcb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [(hval u).1], by linarith [(hval v).2]⟩
      · exact ⟨by linarith [(hval v).1], by linarith [(hval u).2]⟩
    -- continuity away from `0`
    have hcont : ∀ x, x ≠ 0 → ContinuousAtPoint sinInv x := by
      intro x hx
      have h1 : ContinuousAtPoint (fun y => Real.sin (1 / y)) x :=
        Bridge.of_continuousAt ((Real.continuous_sin.continuousAt).comp
          (continuousAt_const.div continuousAt_id hx))
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := h1 ε hε
      refine ⟨min δ |x|, lt_min hδ (abs_pos.mpr hx), fun y hy => ?_⟩
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [zero_sub, abs_neg] at hy; exact lt_irrefl _ (lt_of_lt_of_le hy (min_le_right _ _))
      simp only [sinInv, if_neg hy0, if_neg hx]
      exact hd y (lt_of_lt_of_le hy (min_le_left _ _))
    by_cases h0 : 0 < u ∨ v < 0
    · -- `0 ∉ [u, v]`: the Intermediate Value Theorem
      have hI : ∀ x ∈ Icc u v, x ≠ 0 := fun x hx h => by
        rcases h0 with h0 | h0 <;> [linarith [hx.1]; linarith [hx.2]]
      have hco : ContinuousOnIcc sinInv u v := fun x hx => hcont x (hI x hx)
      rcases hcb with h | h
      · obtain ⟨x, hx, hfx⟩ := theorem4 huv hco h; exact ⟨x, hx, hfx⟩
      · obtain ⟨x, hx, hfx⟩ := theorem5 huv hco h; exact ⟨x, hx, hfx⟩
    · push_neg at h0
      obtain ⟨hu, hv⟩ := h0
      rcases eq_or_lt_of_le hv with hv0 | hvpos
      · -- `v = 0`, so `u < 0`: use `x < 0` near `0`
        subst hv0
        obtain ⟨x, hx, hfx⟩ := sin_inv_hits (c := -c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
          (show 0 < -u by linarith)
        refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
        simp only [sinInv, if_neg (show -x ≠ 0 by linarith [hx.1])]
        rw [show 1 / -x = -(1 / x) by ring, Real.sin_neg, hfx, neg_neg]
      · obtain ⟨x, hx, hfx⟩ := sin_inv_hits hc hvpos
        refine ⟨x, ⟨by linarith [hx.1], hx.2⟩, ?_⟩
        simp only [sinInv, if_neg (show x ≠ 0 by linarith [hx.1])]
        exact hfx

/-! ## Problem 14: the maximum norm -/

/-- `M` is the maximum of `|f|` on `[0, 1]`. -/
def IsMaxNorm (f : ℝ → ℝ) (M : ℝ) : Prop :=
  (∃ x ∈ Icc (0:ℝ) 1, |f x| = M) ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M

/-- A continuous `f` on `[0, 1]` has a maximum norm. -/
theorem maxNorm_exists {f : ℝ → ℝ} (hf : ContinuousOnIcc f 0 1) : ∃ M, IsMaxNorm f M := by
  obtain ⟨y, hy, h⟩ := theorem3 zero_le_one (fun x hx => Chapter06.problem10_a (hf x hx))
  exact ⟨|f y|, ⟨y, hy, rfl⟩, h⟩

/-- (a): `‖cf‖ = |c|·‖f‖`. -/
theorem problem14_a_norm {f : ℝ → ℝ} {M : ℝ} (c : ℝ) (h : IsMaxNorm f M) :
    IsMaxNorm (fun x => c * f x) (|c| * M) := by
  obtain ⟨⟨y, hy, hM⟩, hle⟩ := h
  exact ⟨⟨y, hy, by rw [abs_mul, hM]⟩, fun x hx => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hle x hx) (abs_nonneg c)⟩

/-- (b): `‖f + g‖ ≤ ‖f‖ + ‖g‖`. -/
theorem problem14_b {f g : ℝ → ℝ} {M N P : ℝ} (hf : IsMaxNorm f M) (hg : IsMaxNorm g N)
    (hfg : IsMaxNorm (fun x => f x + g x) P) : P ≤ M + N := by
  obtain ⟨⟨y, hy, hP⟩, -⟩ := hfg
  rw [← hP]
  exact (abs_add_le _ _).trans (add_le_add (hf.2 y hy) (hg.2 y hy))

/-- ... with strict inequality for `f(x) = x`, `g(x) = −x`. -/
theorem problem14_b_strict :
    IsMaxNorm (fun x => x) 1 ∧ IsMaxNorm (fun x => -x) 1 ∧ IsMaxNorm (fun x => x + -x) 0 := by
  refine ⟨⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, fun x hx => ?_⟩,
    ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, fun x hx => ?_⟩, ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩,
      fun x _ => by simp⟩⟩
  · rw [abs_of_nonneg hx.1]; exact hx.2
  · rw [abs_neg, abs_of_nonneg hx.1]; exact hx.2

/-- (c): `‖h − f‖ ≤ ‖h − g‖ + ‖g − f‖`. -/
theorem problem14_c {f g h : ℝ → ℝ} {A B C : ℝ} (h1 : IsMaxNorm (fun x => h x - g x) A)
    (h2 : IsMaxNorm (fun x => g x - f x) B) (h3 : IsMaxNorm (fun x => h x - f x) C) :
    C ≤ A + B := by
  refine problem14_b h1 h2 ?_
  simpa [sub_add_sub_cancel] using h3

/-! ## Problems 15–17: extrema on the whole line -/

/-- Problem 15(a): if `φ(x)/xⁿ → 0` at `±∞` and `n` is odd, `xⁿ + φ(x) = 0` has a
solution. -/
theorem problem15_a {φ : ℝ → ℝ} {n : ℕ} (hn : Odd n) (hc : ∀ x, ContinuousAtPoint φ x)
    (htop : ApproachesAtTop (fun x => φ x / x ^ n) 0)
    (hbot : ApproachesAtBot (fun x => φ x / x ^ n) 0) : ∃ x, x ^ n + φ x = 0 := by
  obtain ⟨N₁, h₁⟩ := htop (1 / 2) (by norm_num)
  obtain ⟨N₂, h₂⟩ := hbot (1 / 2) (by norm_num)
  set R := max (max N₁ (-N₂)) 1 + 1 with hR
  have hR1 : 1 < R := by rw [hR]; linarith [le_max_right (max N₁ (-N₂)) 1]
  have hRN₁ : N₁ < R := by rw [hR]; linarith [le_max_left (max N₁ (-N₂)) 1, le_max_left N₁ (-N₂)]
  have hRN₂ : -R < N₂ := by
    have := le_max_right N₁ (-N₂); have := le_max_left (max N₁ (-N₂)) 1; rw [hR]; linarith
  have hRn : 0 < R ^ n := by positivity
  have e1 := h₁ R hRN₁
  have e2 := h₂ (-R) hRN₂
  rw [sub_zero, abs_div, abs_of_pos hRn, div_lt_iff₀ hRn] at e1
  rw [sub_zero, abs_div, hn.neg_pow, abs_neg, abs_of_pos hRn, div_lt_iff₀ hRn] at e2
  have hpos : 0 < R ^ n + φ R := by linarith [neg_abs_le (φ R)]
  have hneg : (-R) ^ n + φ (-R) < 0 := by rw [hn.neg_pow]; linarith [le_abs_self (φ (-R))]
  have hcont : ContinuousOnIcc (fun x => x ^ n + φ x) (-R) R := fun x _ =>
    theorem1_add (pow_continuous x n) (hc x)
  obtain ⟨x, -, hx⟩ := theorem1 (by linarith) hcont hneg hpos
  exact ⟨x, hx⟩

/-- Problem 15(b): if `n` is even (and positive), `xⁿ + φ(x)` has a minimum. -/
theorem problem15_b {φ : ℝ → ℝ} {n : ℕ} (hn : Even n) (hn0 : n ≠ 0)
    (hc : ∀ x, ContinuousAtPoint φ x)
    (htop : ApproachesAtTop (fun x => φ x / x ^ n) 0)
    (hbot : ApproachesAtBot (fun x => φ x / x ^ n) 0) :
    ∃ y, ∀ x, y ^ n + φ y ≤ x ^ n + φ x := by
  obtain ⟨N₁, h₁⟩ := htop (1 / 2) (by norm_num)
  obtain ⟨N₂, h₂⟩ := hbot (1 / 2) (by norm_num)
  set g : ℝ → ℝ := fun x => x ^ n + φ x with hg
  set R := max (max N₁ (-N₂)) (max 1 (2 * |g 0|)) + 1 with hR
  have hR1 : 1 < R := by
    have := le_max_left 1 (2 * |g 0|); have := le_max_right (max N₁ (-N₂)) (max 1 (2 * |g 0|))
    rw [hR]; linarith
  have hRg : 2 * |g 0| < R := by
    have := le_max_right 1 (2 * |g 0|); have := le_max_right (max N₁ (-N₂)) (max 1 (2 * |g 0|))
    rw [hR]; linarith
  -- for `|x| ≥ R`, `g(x) ≥ xⁿ/2 ≥ |x|/2 ≥ g(0)`
  have hout : ∀ x, R ≤ |x| → g 0 ≤ g x := by
    intro x hx
    have hx1 : 1 ≤ |x| := by linarith
    have hxn : x ^ n = |x| ^ n := (hn.pow_abs x).symm
    have hxn1 : |x| ≤ |x| ^ n := le_self_pow₀ hx1 hn0
    have hxpos : 0 < x ^ n := by rw [hxn]; positivity
    have hφ : |φ x / x ^ n| < 1 / 2 := by
      rcases le_or_gt 0 x with h | h
      · have := h₁ x (by
          have := le_max_left N₁ (-N₂); have := le_max_left (max N₁ (-N₂)) (max 1 (2 * |g 0|))
          rw [abs_of_nonneg h] at hx; linarith)
        simpa using this
      · have := h₂ x (by
          have := le_max_right N₁ (-N₂); have := le_max_left (max N₁ (-N₂)) (max 1 (2 * |g 0|))
          rw [abs_of_neg h] at hx; linarith)
        simpa using this
    rw [abs_div, abs_of_pos hxpos, div_lt_iff₀ hxpos] at hφ
    show g 0 ≤ x ^ n + φ x
    linarith [neg_abs_le (φ x), le_abs_self (g 0)]
  have hcont : ContinuousOnIcc g (-R) R := fun x _ => theorem1_add (pow_continuous x n) (hc x)
  obtain ⟨y, hy, hmin⟩ := theorem7 (by linarith) hcont
  refine ⟨y, fun x => ?_⟩
  show g y ≤ g x
  by_cases hx : |x| ≤ R
  · exact hmin x (abs_le.mp hx)
  · exact le_trans (hmin 0 ⟨by linarith, by linarith⟩) (hout x (le_of_lt (not_le.mp hx)))

/-- Problem 17: a positive continuous function tending to `0` at `±∞` takes a
maximum. -/
theorem problem17 {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (hpos : ∀ x, 0 < f x)
    (htop : ApproachesAtTop f 0) (hbot : ApproachesAtBot f 0) : ∃ y, ∀ x, f x ≤ f y := by
  obtain ⟨N₁, h₁⟩ := htop (f 0) (hpos 0)
  obtain ⟨N₂, h₂⟩ := hbot (f 0) (hpos 0)
  set R := max (max N₁ (-N₂)) 0 + 1 with hR
  have hR0 : 0 < R := by rw [hR]; linarith [le_max_right (max N₁ (-N₂)) 0]
  have hout : ∀ x, R ≤ |x| → f x ≤ f 0 := by
    intro x hx
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      have := h₁ x (by have := le_max_left N₁ (-N₂); have := le_max_left (max N₁ (-N₂)) 0; linarith)
      rw [sub_zero, abs_of_pos (hpos x)] at this; exact this.le
    · rw [abs_of_neg h] at hx
      have := h₂ x (by have := le_max_right N₁ (-N₂); have := le_max_left (max N₁ (-N₂)) 0; linarith)
      rw [sub_zero, abs_of_pos (hpos x)] at this; exact this.le
  obtain ⟨y, hy, hmax⟩ := theorem3 (by linarith : -R ≤ R) (fun x _ => hc x)
  refine ⟨y, fun x => ?_⟩
  by_cases hx : |x| ≤ R
  · exact hmax x (abs_le.mp hx)
  · exact le_trans (hout x (le_of_lt (not_le.mp hx))) (hmax 0 ⟨by linarith, by linarith⟩)

/-- Problem 16: for any polynomial `f`, `|f|` takes a minimum value. -/
theorem problem16 (c : ℝ) (n : ℕ) (a : ℕ → ℝ) :
    ∃ y, ∀ x, |c * (y ^ n + ∑ k ∈ Finset.range n, a k * y ^ k)| ≤
      |c * (x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k)| := by
  set p : ℝ → ℝ := fun x => x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k with hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun x => by simp⟩
  set S := ∑ k ∈ Finset.range n, |a k|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  -- `|p(x)| ≥ |x| − S` once `|x| ≥ max(1, S)`
  have hlow : ∀ x, 1 ≤ |x| → S ≤ |x| → |x| - S ≤ |p x| := by
    intro x hx hSx
    have hb := tail_bound a hn hx (x := x) rfl
    have hxn : |x ^ n| = |x| * |x| ^ (n - 1) := by
      rw [abs_pow, ← pow_succ']; congr 1; omega
    have hp1 : 1 ≤ |x| ^ (n - 1) := one_le_pow₀ hx
    have := abs_sub_abs_le_abs_sub (x ^ n) (-(∑ k ∈ Finset.range n, a k * x ^ k))
    rw [abs_neg, sub_neg_eq_add] at this
    show |x| - S ≤ |x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k|
    nlinarith [mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr hSx)]
  set R := S + 1 + |p 0| with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg (p 0)]
  have hout : ∀ x, R ≤ |x| → |p 0| ≤ |p x| := by
    intro x hx
    have := hlow x (by linarith) (by rw [hR] at hx; linarith [abs_nonneg (p 0)])
    rw [hR] at hx; linarith
  have hcont : ContinuousOnIcc (fun x => |p x|) (-R) R := fun x _ =>
    Chapter06.problem10_a (theorem1_add (pow_continuous x n) (poly_continuous a n x))
  obtain ⟨y, hy, hmin⟩ := theorem7 (by linarith) hcont
  refine ⟨y, fun x => ?_⟩
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  show |p y| ≤ |p x|
  by_cases hx : |x| ≤ R
  · exact hmin x (abs_le.mp hx)
  · exact le_trans (hmin 0 ⟨by linarith, by linarith⟩) (hout x (le_of_lt (not_le.mp hx)))

/-! ## Problem 18: the point of a graph nearest a point of the axis -/

/-- (a): on `[a, b]` there is a nearest point (we minimize the square of the
distance). -/
theorem problem18_a {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b) (x : ℝ) :
    ∃ y ∈ Icc a b, ∀ z ∈ Icc a b, (y - x) ^ 2 + f y ^ 2 ≤ (z - x) ^ 2 + f z ^ 2 :=
  theorem7 hab (fun z hz => theorem1_add (theorem1_mul (theorem1_add (id_continuous z)
    (const_continuous (-x) z)) (theorem1_add (id_continuous z) (const_continuous (-x) z)) |>
      fun h => by simpa [sq, sub_eq_add_neg] using h) (by simpa [sq] using theorem1_mul (hc z hz) (hc z hz)))

/-- (b): on `(0, 1)`, with `f = 0` and the point `(2, 0)`, there is none. -/
theorem problem18_b : ¬ ∃ y ∈ Ioo (0:ℝ) 1, ∀ z ∈ Ioo (0:ℝ) 1, (y - 2) ^ 2 + 0 ^ 2 ≤ (z - 2) ^ 2 + 0 ^ 2 := by
  rintro ⟨y, hy, h⟩
  have := h ((y + 1) / 2) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  nlinarith [hy.1, hy.2]

/-- (c): on all of `ℝ` there is a nearest point. -/
theorem problem18_c {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (x : ℝ) :
    ∃ y, ∀ z, (y - x) ^ 2 + f y ^ 2 ≤ (z - x) ^ 2 + f z ^ 2 := by
  set R := |f x| + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨y, hy, hmin⟩ := problem18_a (f := f) (a := x - R) (b := x + R) (by linarith [abs_nonneg (f x)])
    (fun z _ => hc z) x
  refine ⟨y, fun z => ?_⟩
  by_cases hz : z ∈ Icc (x - R) (x + R)
  · exact hmin z hz
  · have hfar : R < |z - x| := by
      simp only [mem_Icc, not_and_or, not_le] at hz
      rcases hz with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h1 := hmin x ⟨by linarith [abs_nonneg (f x)], by linarith [abs_nonneg (f x)]⟩
    have : f x ^ 2 < (z - x) ^ 2 := by
      rw [← sq_abs (z - x), ← sq_abs (f x)]
      nlinarith [abs_nonneg (f x)]
    nlinarith [sq_nonneg (f z)]

/-- (d): the minimum distance `g` satisfies `g(y) ≤ g(x) + |x − y|`, so it is
continuous.  (Distances are `√((z − x)² + f(z)²)`.) -/
theorem problem18_d {f g : ℝ → ℝ}
    (hg : ∀ x, (∃ z, g x = √((z - x) ^ 2 + f z ^ 2)) ∧ ∀ z, g x ≤ √((z - x) ^ 2 + f z ^ 2))
    (x y : ℝ) : g y ≤ g x + |x - y| ∧ ContinuousAtPoint g x := by
  have key : ∀ x y, g y ≤ g x + |x - y| := by
    intro x y
    obtain ⟨z, hz⟩ := (hg x).1
    refine le_trans ((hg y).2 z) ?_
    rw [hz]
    -- `√((z − y)² + w²) ≤ |x − y| + √((z − x)² + w²)`
    rw [Real.sqrt_le_left (by positivity)]
    have hs := Real.sq_sqrt (show 0 ≤ (z - x) ^ 2 + f z ^ 2 by positivity)
    have hs0 := Real.sqrt_nonneg ((z - x) ^ 2 + f z ^ 2)
    have hzx : |z - x| ≤ √((z - x) ^ 2 + f z ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (f z)])
    have h2 : (z - y) = (z - x) + (x - y) := by ring
    rw [h2, add_sq, add_sq]
    nlinarith [abs_mul_abs_self (x - y), abs_nonneg (x - y), le_abs_self (z - x), neg_abs_le (z - x),
      mul_le_mul_of_nonneg_left hzx (abs_nonneg (x - y)), abs_mul (z - x) (x - y),
      le_abs_self ((z - x) * (x - y)), sq_abs (x - y)]
  refine ⟨key x y, fun ε hε => ⟨ε, hε, fun z hz => ?_⟩⟩
  have h1 := key x z
  have h2 := key z x
  rw [abs_sub_comm] at h1
  rw [abs_lt]; constructor <;> linarith [abs_sub_comm z x]

/-- (e): the closest pair `(x₀, 0)`, `(x₁, f(x₁))` over `[a, b]`: take `x₀ = x₁`
where `|f|` is smallest. -/
theorem problem18_e {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b) :
    ∃ x₀ ∈ Icc a b, ∃ x₁ ∈ Icc a b, ∀ y₀ ∈ Icc a b, ∀ y₁ ∈ Icc a b,
      (x₁ - x₀) ^ 2 + f x₁ ^ 2 ≤ (y₁ - y₀) ^ 2 + f y₁ ^ 2 := by
  obtain ⟨y, hy, hmin⟩ := theorem7 hab (fun x hx => Chapter06.problem10_a (hc x hx))
  refine ⟨y, hy, y, hy, fun y₀ _ y₁ hy₁ => ?_⟩
  have := hmin y₁ hy₁
  rw [sub_self]
  nlinarith [sq_abs (f y), sq_abs (f y₁), abs_nonneg (f y), sq_nonneg (y₁ - y₀)]

/-! ## Problem 19: horizontal chords -/

/-- (a): if `f(0) = f(1)`, then `f(x) = f(x + 1/n)` for some `x`. -/
theorem problem19_a {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (hc : ContinuousOnIcc f 0 1)
    (hends : f 0 = f 1) : ∃ x ∈ Icc (0:ℝ) (1 - 1 / n), f x = f (x + 1 / n) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set g : ℝ → ℝ := fun x => f (x + 1 / n) - f x with hg
  have hsum := problem19_aux hn hends
  have hmem : ∀ k ∈ Finset.range n, (k:ℝ) / n ∈ Icc (0:ℝ) (1 - 1 / n) := by
    intro k hk
    have hk' : (k:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hnR]; rw [sub_mul, div_mul_cancel₀ _ hnR.ne']; linarith
  have hgc : ContinuousOnIcc g 0 (1 - 1 / n) := by
    intro x hx
    have h1 : x + 1 / n ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1, show 0 < 1 / (n:ℝ) by positivity],
      by linarith [hx.2]⟩
    have h2 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2, show 0 < 1 / (n:ℝ) by positivity]⟩
    have hshift : ContinuousAtPoint (fun t => f (t + 1 / n)) x :=
      Chapter06.theorem2 (theorem1_add (id_continuous x) (const_continuous _ x)) (hc _ h1)
    simpa [hg, sub_eq_add_neg] using theorem1_add hshift (theorem1_mul (const_continuous (-1) x) (hc x h2))
  -- the values `g(k/n)` sum to `0`, so one is `≥ 0` and one is `≤ 0`
  have hge : ∃ i ∈ Finset.range n, 0 ≤ g (i / n) := by
    by_contra h; push_neg at h
    have := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn⟩ h
    simp only [Finset.sum_const_zero] at this; simp only [hg] at this; linarith
  have hle : ∃ j ∈ Finset.range n, g (j / n) ≤ 0 := by
    by_contra h; push_neg at h
    have := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn⟩ h
    simp only [Finset.sum_const_zero] at this; simp only [hg] at this; linarith
  obtain ⟨i, hi, hgi⟩ := hge
  obtain ⟨j, hj, hgj⟩ := hle
  have hzero : ∃ x ∈ Icc (0:ℝ) (1 - 1 / n), g x = 0 := by
    rcases eq_or_lt_of_le hgi with h | h
    · exact ⟨_, hmem i hi, h.symm⟩
    rcases eq_or_lt_of_le hgj with h' | h'
    · exact ⟨_, hmem j hj, h'⟩
    have hij : (i:ℝ) / n ≠ j / n := fun e => by rw [e] at h; linarith
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨x, hx, hgx⟩ := theorem5 hlt (fun t ht => hgc t ⟨le_trans (hmem i hi).1 ht.1,
        le_trans ht.2 (hmem j hj).2⟩) ⟨h', h⟩
      exact ⟨x, ⟨le_trans (hmem i hi).1 hx.1.le, le_trans hx.2.le (hmem j hj).2⟩, hgx⟩
    · obtain ⟨x, hx, hgx⟩ := theorem4 hlt (fun t ht => hgc t ⟨le_trans (hmem j hj).1 ht.1,
        le_trans ht.2 (hmem i hi).2⟩) ⟨h', h⟩
      exact ⟨x, ⟨le_trans (hmem j hj).1 hx.1.le, le_trans hx.2.le (hmem i hi).2⟩, hgx⟩
  obtain ⟨x, hx, hgx⟩ := hzero
  exact ⟨x, hx, by simp only [hg] at hgx; linarith⟩

/-- (b): if `a` is not `1/n`, then `f(x) = sin²(πx/a) − x sin²(π/a)` has
`f(0) = f(1)` but `f(x) ≠ f(x + a)` for every `x`. -/
theorem problem19_b {a : ℝ} (ha0 : 0 < a) (hnot : ∀ n : ℕ, a ≠ 1 / n) :
    (fun x => Real.sin (π * x / a) ^ 2 - x * Real.sin (π / a) ^ 2) 0 =
        (fun x => Real.sin (π * x / a) ^ 2 - x * Real.sin (π / a) ^ 2) 1 ∧
      ∀ x, (fun x => Real.sin (π * x / a) ^ 2 - x * Real.sin (π / a) ^ 2) x ≠
        (fun x => Real.sin (π * x / a) ^ 2 - x * Real.sin (π / a) ^ 2) (x + a) := by
  have hs : Real.sin (π / a) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    have hk' : (k:ℝ) = 1 / a := by
      field_simp at hk ⊢; nlinarith [Real.pi_pos]
    have hkpos : 0 < k := by
      have : (0:ℝ) < k := by rw [hk']; positivity
      exact_mod_cast this
    apply hnot k.toNat
    rw [show ((k.toNat : ℕ) : ℝ) = (k:ℝ) by exact_mod_cast Int.toNat_of_nonneg hkpos.le, hk']
    field_simp
  refine ⟨by simp, fun x h => ?_⟩
  simp only at h
  rw [show π * (x + a) / a = π * x / a + π by field_simp, Real.sin_add_pi, neg_sq] at h
  have : a * Real.sin (π / a) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · linarith
  · exact hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)

end Chapter07
end Spivak
