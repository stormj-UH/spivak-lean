/-
# Spivak, *Calculus*, Chapter 5: the remaining problems

Problems of Chapter 5 not already in `Chapter05.lean`.  Limits of concrete
functions are computed with continuity from Mathlib, through `Spivak.Bridge`;
everything is stated with Spivak's definitions.
-/
import SpivakCalculus.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter05

open Chapter06 Set Real

/-! ## Tools -/

/-- A function continuous at `a` (in Mathlib's sense) approaches its value. -/
theorem limitOfContinuousAt {f : ℝ → ℝ} {a l : ℝ} (hc : ContinuousAt f a) (hl : f a = l) :
    ApproachesLimit f a l := by
  rw [← hl]; exact (continuousAtPoint_iff f a).mp (Bridge.of_continuousAt hc)

/-- Substitution `y = bx` in a limit at `0`. -/
theorem lim_comp_mul {F : ℝ → ℝ} {l b : ℝ} (hF : ApproachesLimit F 0 l) (hb : b ≠ 0) :
    ApproachesLimit (fun x => F (b * x)) 0 l := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hF ε hε
  have hb' : 0 < |b| := abs_pos.mpr hb
  refine ⟨δ / |b|, by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  refine hd (b * x) (by rw [sub_zero, abs_mul]; positivity) ?_
  rw [sub_zero, abs_mul]
  rwa [lt_div_iff₀ hb', mul_comm] at hx

/-- The `±1` function: `1` on the rationals, `−1` elsewhere. -/
noncomputable def signQ (x : ℝ) : ℝ := 2 * dirichlet x - 1

theorem dirichlet_no_limit_neg (a : ℝ) : ¬ ∃ l, ApproachesLimit (fun x => -dirichlet x) a l := by
  rintro ⟨l, hl⟩
  exact problem19 a ⟨-l, by simpa using theorem2_mul (const_approaches (-1) a) hl⟩

theorem signQ_no_limit (a : ℝ) : ¬ ∃ l, ApproachesLimit signQ a l := by
  rintro ⟨l, hl⟩
  refine problem19 a ⟨(l + 1) / 2, ?_⟩
  have := theorem2_mul (theorem2_add hl (const_approaches 1 a)) (const_approaches (1 / 2) a)
  refine problem11 one_pos (fun x _ _ => ?_) (by rwa [show (l + 1) * (1 / 2) = (l + 1) / 2 by ring] at this)
  simp only [signQ]; ring

theorem signQ_sq (x : ℝ) : signQ x * signQ x = 1 := by
  simp only [signQ, dirichlet]; split_ifs <;> norm_num

/-! ## Problem 3: finding `δ` -/

theorem problem3_i (a ε : ℝ) (hε : 0 < ε) :
    0 < min 1 (ε / (4 * (|a| + 1) ^ 3)) ∧ ∀ x, 0 < |x - a| →
      |x - a| < min 1 (ε / (4 * (|a| + 1) ^ 3)) → |x ^ 4 - a ^ 4| < ε := by
  set M := |a| + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨lt_min one_pos (by positivity), fun x hx0 hx => ?_⟩
  have hx1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - a| < ε / (4 * M ^ 3) := lt_of_lt_of_le hx (min_le_right _ _)
  have hxM : |x| ≤ M := by linarith [abs_sub_abs_le_abs_sub x a]
  have haM : |a| ≤ M := by linarith
  have h1 : |x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3| ≤
      |x| ^ 3 + |x| ^ 2 * |a| + |x| * |a| ^ 2 + |a| ^ 3 := by
    calc _ ≤ |x ^ 3 + x ^ 2 * a + x * a ^ 2| + |a ^ 3| := abs_add_le _ _
      _ ≤ |x ^ 3 + x ^ 2 * a| + |x * a ^ 2| + |a ^ 3| := by gcongr; exact abs_add_le _ _
      _ ≤ |x ^ 3| + |x ^ 2 * a| + |x * a ^ 2| + |a ^ 3| := by gcongr; exact abs_add_le _ _
      _ = _ := by simp [abs_mul, abs_pow]
  have h2 : |x| ^ 3 + |x| ^ 2 * |a| + |x| * |a| ^ 2 + |a| ^ 3 ≤ 4 * M ^ 3 := by
    calc _ ≤ M ^ 3 + M ^ 2 * M + M * M ^ 2 + M ^ 3 := by gcongr
      _ = 4 * M ^ 3 := by ring
  rw [show x ^ 4 - a ^ 4 = (x - a) * (x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3) by ring, abs_mul]
  calc |x - a| * |x ^ 3 + x ^ 2 * a + x * a ^ 2 + a ^ 3| ≤ |x - a| * (4 * M ^ 3) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ < ε / (4 * M ^ 3) * (4 * M ^ 3) := mul_lt_mul_of_pos_right hx2 (by positivity)
    _ = ε := by field_simp

theorem problem3_ii (ε : ℝ) (hε : 0 < ε) :
    0 < min (1 / 2) (ε / 2) ∧ ∀ x, 0 < |x - 1| → |x - 1| < min (1 / 2) (ε / 2) → |1 / x - 1| < ε := by
  refine ⟨lt_min (by norm_num) (by linarith), fun x hx0 hx => ?_⟩
  have hx1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have hx2 : |x - 1| < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  have hxpos : 1 / 2 < x := by linarith [hx1.1]
  rw [show 1 / x - 1 = -(x - 1) / x by field_simp; ring, abs_div, abs_neg,
    abs_of_pos (show (0:ℝ) < x by linarith), div_lt_iff₀ (show (0:ℝ) < x by linarith)]
  nlinarith [abs_nonneg (x - 1)]

theorem problem3_iii (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, 0 < |x - 1| → |x - 1| < δ → |x ^ 4 + 1 / x - 2| < ε := by
  obtain ⟨h1, h1'⟩ := problem3_i 1 (ε / 2) (by linarith)
  obtain ⟨h2, h2'⟩ := problem3_ii (ε / 2) (by linarith)
  refine ⟨_, lt_min h1 h2, fun x hx0 hx => ?_⟩
  have e1 := h1' x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := h2' x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  calc |x ^ 4 + 1 / x - 2| = |(x ^ 4 - 1 ^ 4) + (1 / x - 1)| := by ring_nf
    _ ≤ |x ^ 4 - 1 ^ 4| + |1 / x - 1| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add e1 e2
    _ = ε := by ring

theorem problem3_iv (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 0| → |x - 0| < ε → |x / (1 + Real.sin x ^ 2) - 0| < ε := by
  intro x _ hx
  rw [sub_zero] at hx ⊢
  rw [abs_div, abs_of_pos (show (0:ℝ) < 1 + Real.sin x ^ 2 by positivity),
    div_lt_iff₀ (show (0:ℝ) < 1 + Real.sin x ^ 2 by positivity)]
  nlinarith [sq_nonneg (Real.sin x), abs_nonneg x]

theorem problem3_v (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 0| → |x - 0| < ε ^ 2 → |√|x| - 0| < ε := by
  intro x _ hx
  rw [sub_zero] at hx ⊢
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc √|x| < √(ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hx
    _ = ε := Real.sqrt_sq hε.le

theorem problem3_vi (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 1| → |x - 1| < min 1 ε → |√x - 1| < ε := by
  intro x _ hx
  have hx1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have hxε : |x - 1| < ε := lt_of_lt_of_le hx (min_le_right _ _)
  have hxpos : 0 < x := by linarith [hx1.1]
  have hs : √x - 1 = (x - 1) / (√x + 1) := by
    have := Real.sq_sqrt hxpos.le
    field_simp; nlinarith
  rw [hs, abs_div, abs_of_pos (show (0:ℝ) < √x + 1 by positivity)]
  calc |x - 1| / (√x + 1) ≤ |x - 1| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by linarith [Real.sqrt_nonneg x])
    _ < ε := by rwa [div_one]

/-! ## Problem 6 -/

section Problem6

variable {f g : ℝ → ℝ}
  (hf : ∀ ε > 0, ∀ x, 0 < |x - 2| → |x - 2| < Real.sin (ε ^ 2 / 9) ^ 2 + ε → |f x - 2| < ε)
  (hg : ∀ ε > 0, ∀ x, 0 < |x - 2| → |x - 2| < ε ^ 2 → |g x - 4| < ε)
include hf hg

theorem problem6_i (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 2| → |x - 2| < min (Real.sin ((ε / 2) ^ 2 / 9) ^ 2 + ε / 2) ((ε / 2) ^ 2) →
      |f x + g x - 6| < ε := by
  intro x hx0 hx
  have e1 := hf (ε / 2) (by linarith) x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := hg (ε / 2) (by linarith) x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  calc |f x + g x - 6| = |(f x - 2) + (g x - 4)| := by ring_nf
    _ ≤ |f x - 2| + |g x - 4| := abs_add_le _ _
    _ < ε := by linarith

theorem problem6_ii (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 2| →
      |x - 2| < min (Real.sin (min 1 (ε / 8) ^ 2 / 9) ^ 2 + min 1 (ε / 8)) ((ε / 6) ^ 2) →
      |f x * g x - 8| < ε := by
  intro x hx0 hx
  have e1 := hf (min 1 (ε / 8)) (lt_min one_pos (by linarith)) x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := hg (ε / 6) (by linarith) x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  have hf1 : |f x - 2| < 1 := lt_of_lt_of_le e1 (min_le_left _ _)
  have hf2 : |f x - 2| < ε / 8 := lt_of_lt_of_le e1 (min_le_right _ _)
  have hfx : |f x| < 3 := by linarith [abs_sub_abs_le_abs_sub (f x) 2, abs_two (α := ℝ)]
  calc |f x * g x - 8| = |f x * (g x - 4) + 4 * (f x - 2)| := by ring_nf
    _ ≤ |f x| * |g x - 4| + 4 * |f x - 2| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    _ < ε := by nlinarith [abs_nonneg (f x), abs_nonneg (g x - 4)]

theorem problem6_iii (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 2| → |x - 2| < min 2 (8 * ε) ^ 2 → |1 / g x - 1 / 4| < ε := by
  intro x hx0 hx
  have e := hg (min 2 (8 * ε)) (lt_min two_pos (by linarith)) x hx0 hx
  have e1 := abs_lt.mp (lt_of_lt_of_le e (min_le_left _ _))
  have e2 : |g x - 4| < 8 * ε := lt_of_lt_of_le e (min_le_right _ _)
  have hgpos : 2 < g x := by linarith [e1.1]
  rw [show 1 / g x - 1 / 4 = -(g x - 4) / (4 * g x) by field_simp; ring, abs_div, abs_neg,
    abs_of_pos (show (0:ℝ) < 4 * g x by linarith), div_lt_iff₀ (show (0:ℝ) < 4 * g x by linarith)]
  nlinarith

theorem problem6_iv (ε : ℝ) (hε : 0 < ε) :
    ∀ x, 0 < |x - 2| → |x - 2| < min (Real.sin (ε ^ 2 / 9) ^ 2 + ε) (min 2 ε ^ 2) →
      |f x / g x - 1 / 2| < ε := by
  intro x hx0 hx
  have e1 := hf ε hε x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e := hg (min 2 ε) (lt_min two_pos hε) x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  have e2 := abs_lt.mp (lt_of_lt_of_le e (min_le_left _ _))
  have e3 : |g x - 4| < ε := lt_of_lt_of_le e (min_le_right _ _)
  have hgpos : 2 < g x := by linarith [e2.1]
  rw [show f x / g x - 1 / 2 = (2 * (f x - 2) - (g x - 4)) / (2 * g x) by field_simp; ring,
    abs_div, abs_of_pos (show (0:ℝ) < 2 * g x by linarith),
    div_lt_iff₀ (show (0:ℝ) < 2 * g x by linarith)]
  calc |2 * (f x - 2) - (g x - 4)| ≤ 2 * |f x - 2| + |g x - 4| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_two]
    _ < ε * (2 * g x) := by nlinarith

end Problem6

/-! ## Problems 7 and 8 -/

/-- Problem 7: halving `δ` need not halve the error. -/
theorem problem7 :
    (∀ x : ℝ, 0 < |x - 0| → |x - 0| < 1 → |(fun _ => (3:ℝ) / 4) x - 0| < 1) ∧
      ¬ ∀ x : ℝ, 0 < |x - 0| → |x - 0| < 1 / 2 → |(fun _ => (3:ℝ) / 4) x - 0| < 1 / 2 := by
  refine ⟨fun x _ _ => by norm_num, fun h => ?_⟩
  have := h (1 / 4) (by norm_num) (by norm_num)
  norm_num at this

/-- Problem 8(a): neither limit exists, yet the sum and the product have limits. -/
theorem problem8_a :
    (∃ f g : ℝ → ℝ, (¬ ∃ l, ApproachesLimit f 0 l) ∧ (¬ ∃ l, ApproachesLimit g 0 l) ∧
      ∃ l, ApproachesLimit (fun x => f x + g x) 0 l) ∧
    (∃ f g : ℝ → ℝ, (¬ ∃ l, ApproachesLimit f 0 l) ∧ (¬ ∃ l, ApproachesLimit g 0 l) ∧
      ∃ l, ApproachesLimit (fun x => f x * g x) 0 l) := by
  refine ⟨⟨dirichlet, fun x => -dirichlet x, problem19 0, dirichlet_no_limit_neg 0, 0, ?_⟩,
    ⟨signQ, signQ, signQ_no_limit 0, signQ_no_limit 0, 1, ?_⟩⟩
  · simpa using const_approaches (0:ℝ) 0
  · simpa [signQ_sq] using const_approaches (1:ℝ) 0

/-- (b): if `lim f` and `lim (f + g)` exist, so does `lim g`. -/
theorem problem8_b {f g : ℝ → ℝ} {a l m : ℝ} (hf : ApproachesLimit f a l)
    (hfg : ApproachesLimit (fun x => f x + g x) a m) : ApproachesLimit g a (m - l) := by
  have := theorem2_add hfg (theorem2_mul (const_approaches (-1) a) hf)
  refine problem11 one_pos (fun x _ _ => ?_) (by rwa [show m + -1 * l = m - l by ring] at this)
  ring

/-- (c): so `lim f` existing and `lim g` not existing rules out `lim (f + g)`. -/
theorem problem8_c {f g : ℝ → ℝ} {a : ℝ} (hf : ∃ l, ApproachesLimit f a l)
    (hg : ¬ ∃ m, ApproachesLimit g a m) : ¬ ∃ k, ApproachesLimit (fun x => f x + g x) a k := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := hf
  exact hg ⟨_, problem8_b hl hk⟩

/-- (d): but for products it does not follow: `f = 0`. -/
theorem problem8_d : ∃ f g : ℝ → ℝ, (∃ l, ApproachesLimit f 0 l) ∧
    (∃ l, ApproachesLimit (fun x => f x * g x) 0 l) ∧ ¬ ∃ l, ApproachesLimit g 0 l :=
  ⟨fun _ => 0, dirichlet, ⟨0, const_approaches 0 0⟩, ⟨0, by simpa using const_approaches (0:ℝ) 0⟩,
    problem19 0⟩

/-! ## Problem 14 -/

theorem problem14_a {f : ℝ → ℝ} {l b : ℝ} (hf : ApproachesLimit (fun x => f x / x) 0 l)
    (hb : b ≠ 0) : ApproachesLimit (fun x => f (b * x) / x) 0 (b * l) := by
  have := theorem2_mul (const_approaches b 0) (lim_comp_mul hf hb)
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show b * (f (b * x) / (b * x)) = f (b * x) / x
  field_simp

/-- (b): for `b = 0`, `f(0)/x` has a limit at `0` exactly when `f(0) = 0`. -/
theorem problem14_b (f : ℝ → ℝ) :
    (∃ l, ApproachesLimit (fun x => f (0 * x) / x) 0 l) ↔ f 0 = 0 := by
  constructor
  · rintro ⟨l, hl⟩
    by_contra h0
    refine problem17_a ⟨l / f 0, ?_⟩
    have := theorem2_mul hl (const_approaches (1 / f 0) 0)
    refine problem11 one_pos (fun x _ _ => ?_) (by rwa [mul_one_div] at this)
    simp only [zero_mul]; field_simp
  · intro h
    exact ⟨0, by simpa [h] using const_approaches (0:ℝ) 0⟩

/-- (c): `sin 2x / x → 2α`, from `sin 2x = 2 sin x cos x`. -/
theorem problem14_c {α : ℝ} (hα : ApproachesLimit (fun x => Real.sin x / x) 0 α) :
    ApproachesLimit (fun x => Real.sin (2 * x) / x) 0 (2 * α) := by
  have hcos := limitOfContinuousAt (f := Real.cos) (a := 0) (l := 1) (by fun_prop) (by simp)
  have := theorem2_mul (theorem2_mul (const_approaches 2 0) hcos) hα
  refine problem11 one_pos (fun x _ _ => ?_) (by rwa [show 2 * 1 * α = 2 * α by ring] at this)
  show 2 * Real.cos x * (Real.sin x / x) = Real.sin (2 * x) / x
  rw [Real.sin_two_mul]; ring

/-! ## Problems 18, 20, 23, 24 -/

/-- Problem 18: a function with a limit is bounded near the point. -/
theorem problem18 {f : ℝ → ℝ} {a l : ℝ} (hf : ApproachesLimit f a l) :
    ∃ δ > 0, ∃ M, ∀ x, 0 < |x - a| → |x - a| < δ → |f x| < M := by
  obtain ⟨δ, hδ, hd⟩ := hf 1 one_pos
  exact ⟨δ, hδ, |l| + 1, fun x hx0 hx => by
    linarith [hd x hx0 hx, abs_sub_abs_le_abs_sub (f x) l]⟩

open Classical in
/-- `x` on the rationals, `−x` on the irrationals. -/
noncomputable def ratNeg (x : ℝ) : ℝ := if (∃ q : ℚ, (q : ℝ) = x) then x else -x

/-- Problem 20: this function has no limit at any `a ≠ 0`. -/
theorem problem20 {a : ℝ} (ha : a ≠ 0) : ¬ ∃ l, ApproachesLimit ratNeg a l := by
  rintro ⟨l, hl⟩
  have ha' : 0 < |a| := abs_pos.mpr ha
  obtain ⟨δ, hδ, hd⟩ := hl (|a| / 2) (by positivity)
  set δ' := min δ (|a| / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ' by linarith)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ' by linarith)
  have hqv : ratNeg q = q := by simp only [ratNeg]; exact if_pos ⟨q, rfl⟩
  have hyv : ratNeg y = -y := by
    simp only [ratNeg]; exact if_neg (by rintro ⟨r, hr⟩; exact hyirr ⟨r, hr⟩)
  have hδδ : δ' ≤ δ := min_le_left _ _
  have e1 := hd q (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have e2 := hd y (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith)
  rw [hqv] at e1
  rw [hyv] at e2
  -- `q + y` is within `2δ' ≤ |a|` of `2a`, but `|q + y| = |(q − l) − (−y − l)| < |a|`
  have hsum : |(q:ℝ) + y| < |a| := by
    calc |(q:ℝ) + y| = |((q:ℝ) - l) - (-y - l)| := by ring_nf
      _ ≤ |(q:ℝ) - l| + |-y - l| := abs_sub _ _
      _ < |a| / 2 + |a| / 2 := add_lt_add e1 e2
      _ = |a| := by ring
  have hclose : |(q:ℝ) + y - 2 * a| ≤ |a| := by
    rw [abs_le]; constructor <;> linarith [min_le_right δ (|a| / 2)]
  have := abs_sub_abs_le_abs_sub (2 * a) ((q:ℝ) + y)
  rw [abs_sub_comm, abs_mul, abs_two] at this
  linarith

/-- Problem 23(a): if `lim f ≠ 0` and `lim g` does not exist, neither does
`lim fg`. -/
theorem problem23_a {f g : ℝ → ℝ} {a L : ℝ} (hf : ApproachesLimit f a L) (hL : L ≠ 0)
    (hg : ¬ ∃ m, ApproachesLimit g a m) : ¬ ∃ k, ApproachesLimit (fun x => f x * g x) a k := by
  rintro ⟨k, hk⟩
  -- `f ≠ 0` near `a`, so there `g = fg/f`
  obtain ⟨δ, hδ, hd⟩ := hf (|L| / 2) (by positivity)
  refine hg ⟨k / L, problem11 hδ (fun x hx0 hx => ?_) (theorem2_div hk hf hL)⟩
  have := hd x hx0 hx
  have hfx : f x ≠ 0 := fun h => by
    rw [h, zero_sub, abs_neg] at this; linarith [abs_pos.mpr hL]
  show f x * g x / f x = g x
  field_simp

/-- If `|f| → ∞` at `a`, then `1/f → 0`. -/
theorem inv_of_abs_infinity {f : ℝ → ℝ} {a : ℝ} (hf : ApproachesInfinity (fun x => |f x|) a) :
    ApproachesLimit (fun x => 1 / f x) a 0 := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf (1 / ε)
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have h := hd x hx0 hx
  have hpos : 0 < |f x| := lt_trans (by positivity) h
  show |1 / f x - 0| < ε
  rw [sub_zero, abs_div, abs_one, div_lt_iff₀ hpos]
  rwa [div_lt_iff₀ hε, mul_comm] at h

/-- Problem 23(b): the same conclusion if `|f| → ∞`. -/
theorem problem23_b {f g : ℝ → ℝ} {a : ℝ} (hf : ApproachesInfinity (fun x => |f x|) a)
    (hg : ¬ ∃ m, ApproachesLimit g a m) : ¬ ∃ k, ApproachesLimit (fun x => f x * g x) a k := by
  rintro ⟨k, hk⟩
  obtain ⟨δ, hδ, hd⟩ := hf 1
  refine hg ⟨k * 0, problem11 hδ (fun x hx0 hx => ?_) (theorem2_mul hk (inv_of_abs_infinity hf))⟩
  have hfx : f x ≠ 0 := fun h => by
    have : 1 < |f x| := hd x hx0 hx
    rw [h, abs_zero] at this; linarith
  show f x * g x * (1 / f x) = g x
  field_simp

/-- Problem 24: if `f = 1/n` on the finite set `Aₙ` (the `Aₙ` disjoint), and `0`
elsewhere, then `lim_{x→a} f(x) = 0` everywhere. -/
theorem problem24 {A : ℕ → Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, (∀ n, x ∉ A n) → f x = 0) (hf' : ∀ n, ∀ x ∈ A n, f x = 1 / (n + 1)) (a : ℝ) :
    ApproachesLimit f a 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  -- the finitely many points where `f ≥ ε`, other than `a`
  set S := ((Finset.range (N + 1)).biUnion A).erase a with hS
  have hdist : ∃ δ > 0, ∀ s ∈ S, δ ≤ |s - a| := by
    by_cases hne : S.Nonempty
    · refine ⟨S.inf' hne (fun s => |s - a|), ?_, fun s hs => Finset.inf'_le _ hs⟩
      show 0 < S.inf' hne (fun s => |s - a|)
      rw [Finset.lt_inf'_iff]
      intro s hs
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
    · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
  obtain ⟨δ, hδ, hδS⟩ := hdist
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have hxa : x ≠ a := sub_ne_zero.mp (abs_pos.mp hx0)
  rw [sub_zero]
  by_cases hin : ∃ n, x ∈ A n
  · obtain ⟨n, hn⟩ := hin
    have hnN : N < n := by
      by_contra hle
      push_neg at hle
      have : x ∈ S := Finset.mem_erase.mpr ⟨hxa, Finset.mem_biUnion.mpr
        ⟨n, Finset.mem_range.mpr (by omega), hn⟩⟩
      linarith [hδS x this]
    rw [hf' n x hn, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    have : (N:ℝ) < n := by exact_mod_cast hnN
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  · push_neg at hin
    rw [hf x hin, abs_zero]; exact hε

/-! ## Problems 26(b) and 31 -/

/-- Problem 26(b): the definition "for every `ε` there is `δ` such that
`|f(x) − l| < ε` implies `0 < |x − a| < δ`" is wrong: it fails for a constant
function, which certainly approaches its value. -/
theorem problem26_b :
    ApproachesLimit (fun _ => (0:ℝ)) 0 0 ∧
      ¬ ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |(fun _ => (0:ℝ)) x - 0| < ε → 0 < |x - 0| ∧ |x - 0| < δ := by
  refine ⟨const_approaches 0 0, fun h => ?_⟩
  obtain ⟨δ, -, hd⟩ := h 1 one_pos
  have := (hd 0 (by norm_num)).1
  simp at this

/-- Problem 31: a jump up at `a` makes `f` smaller just to the left than just to
the right. -/
theorem problem31 {f : ℝ → ℝ} {a L M : ℝ} (hL : ApproachesBelow f a L) (hM : ApproachesAbove f a M)
    (hLM : L < M) : ∃ δ > 0, ∀ x y, x < a → a < y → |x - a| < δ → |y - a| < δ → f x < f y := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hL ((M - L) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hM ((M - L) / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hx hy hxd hyd => ?_⟩
  have e1 := h₁ x (by linarith) (by
    rw [abs_of_neg (by linarith)] at hxd; linarith [min_le_left δ₁ δ₂])
  have e2 := h₂ y (by linarith) (by
    rw [abs_of_pos (by linarith)] at hyd; linarith [min_le_right δ₁ δ₂])
  linarith [(abs_lt.mp e1).2, (abs_lt.mp e2).1]

/-- ... but not conversely: `f(x) = x` has this property at `0` with equal
one-sided limits. -/
theorem problem31_converse_fails :
    (∀ x y : ℝ, x < 0 → 0 < y → x < y) ∧ ApproachesBelow (fun x => x) 0 0 ∧
      ApproachesAbove (fun x => x) 0 0 :=
  ⟨fun x y hx hy => by linarith, (problem29.mp (id_approaches 0)).2, (problem29.mp (id_approaches 0)).1⟩

/-! ## More tools: composition, and limits at `∞` -/

/-- Limits compose: if `g → 0` at `a` without taking the value `0` nearby, and
`F → L` at `0`, then `F ∘ g → L` at `a`. -/
theorem lim_comp_zero {F g : ℝ → ℝ} {a L δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hg : ApproachesLimit g a 0)
    (hne : ∀ x, 0 < |x - a| → |x - a| < δ₀ → g x ≠ 0) (hF : ApproachesLimit F 0 L) :
    ApproachesLimit (fun x => F (g x)) a L := by
  intro ε hε
  obtain ⟨η, hη, hFη⟩ := hF ε hε
  obtain ⟨δ, hδ, hgδ⟩ := hg η hη
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun x hx0 hx => ?_⟩
  have h1 := hgδ x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 := hne x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  exact hFη (g x) (by rw [sub_zero]; exact abs_pos.mpr h2) h1

/-- If `|f(x) − l| ≤ C/x` for large `x`, then `f → l` at `∞`. -/
theorem atTop_of_bound {f : ℝ → ℝ} {l C x₀ : ℝ} (hC : 0 ≤ C) (hx₀ : 0 ≤ x₀)
    (h : ∀ x, x₀ < x → |f x - l| ≤ C / x) : ApproachesAtTop f l := by
  intro ε hε
  refine ⟨max x₀ (C / ε), fun x hx => ?_⟩
  have hx1 : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : C / ε < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_le_of_lt hx₀ hx1
  refine lt_of_le_of_lt (h x hx1) ?_
  rw [div_lt_iff₀ hxpos]
  rw [div_lt_iff₀ hε] at hx2
  linarith

/-- A function unbounded above far out has no limit at `∞`. -/
theorem no_limit_of_unbounded {f : ℝ → ℝ} (h : ∀ N M, ∃ x, N < x ∧ M < f x) :
    ¬ ∃ l, ApproachesAtTop f l := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := hl 1 one_pos
  obtain ⟨x, hx, hfx⟩ := h N (l + 1)
  linarith [(abs_lt.mp (hN x hx)).2]

/-! ## Problem 1(iv), (v) -/

theorem problem1_iv (y : ℝ) (n : ℕ) :
    ApproachesLimit (fun x => (x ^ n - y ^ n) / (x - y)) y (n * y ^ (n - 1)) := by
  set P : ℝ → ℝ := fun x => ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) with hP
  have hPy : P y = n * y ^ (n - 1) := by
    simp only [hP]
    rw [Finset.sum_congr rfl (g := fun _ => y ^ (n - 1)) (fun i hi => by
      rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega)]
    simp
  have hc : ContinuousAt P y :=
    (continuous_finset_sum _ fun i _ => (continuous_pow i).mul continuous_const).continuousAt
  refine problem11 one_pos (fun x hx0 _ => ?_) (limitOfContinuousAt hc hPy)
  have hxy : x - y ≠ 0 := abs_pos.mp hx0
  rw [eq_div_iff hxy]
  exact geom_sum₂_mul x y n

theorem problem1_v (x : ℝ) (n : ℕ) :
    ApproachesLimit (fun y => (x ^ n - y ^ n) / (x - y)) x (n * x ^ (n - 1)) := by
  refine problem11 one_pos (fun y hy0 _ => ?_) (problem1_iv x n)
  have : y - x ≠ 0 := abs_pos.mp hy0
  have : x - y ≠ 0 := fun h => this (by linarith)
  field_simp; ring

/-! ## Problem 2 -/

theorem problem2_i : ApproachesLimit (fun x => (1 - √x) / (1 - x)) 1 (1 / 2) := by
  have hc : ContinuousAt (fun x : ℝ => 1 / (1 + √x)) 1 :=
    continuousAt_const.div (continuousAt_const.add Real.continuous_sqrt.continuousAt)
      (by positivity)
  refine problem11 one_pos (fun x hx0 hx => ?_) (limitOfContinuousAt hc (by norm_num))
  have hxpos : 0 < x := by linarith [(abs_lt.mp hx).1]
  have hx1 : 1 - x ≠ 0 := fun h => by
    rw [show x - 1 = -(1 - x) by ring, h, neg_zero, abs_zero] at hx0; exact lt_irrefl 0 hx0
  have hs := Real.sq_sqrt hxpos.le
  show 1 / (1 + √x) = (1 - √x) / (1 - x)
  rw [div_eq_div_iff (by positivity) hx1]
  linear_combination hs

theorem problem2_ii : ApproachesLimit (fun x => (1 - √(1 - x ^ 2)) / x) 0 0 := by
  have hc : ContinuousAt (fun x : ℝ => x / (1 + √(1 - x ^ 2))) 0 := by fun_prop (disch := positivity)
  refine problem11 one_pos (fun x hx0 hx => ?_) (limitOfContinuousAt hc (by simp))
  rw [sub_zero] at hx0 hx
  have hxne : x ≠ 0 := abs_pos.mp hx0
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_lt.mp hx, sq_abs x]
  have hs := Real.sq_sqrt h1
  show x / (1 + √(1 - x ^ 2)) = (1 - √(1 - x ^ 2)) / x
  rw [div_eq_div_iff (by positivity) hxne]
  linear_combination hs

theorem problem2_iii : ApproachesLimit (fun x => (1 - √(1 - x ^ 2)) / x ^ 2) 0 (1 / 2) := by
  have hc : ContinuousAt (fun x : ℝ => 1 / (1 + √(1 - x ^ 2))) 0 := by fun_prop (disch := positivity)
  refine problem11 one_pos (fun x hx0 hx => ?_) (limitOfContinuousAt hc (by norm_num))
  rw [sub_zero] at hx0 hx
  have hxne : x ≠ 0 := abs_pos.mp hx0
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [abs_lt.mp hx, sq_abs x]
  have hs := Real.sq_sqrt h1
  show 1 / (1 + √(1 - x ^ 2)) = (1 - √(1 - x ^ 2)) / x ^ 2
  rw [div_eq_div_iff (by positivity) (pow_ne_zero 2 hxne)]
  linear_combination hs

/-! ## Problems 4 and 27: the greatest-integer function -/

/-- Problem 4(i): `lim_{x→a} [x]` exists exactly when `a` is not an integer. -/
theorem problem4_i (a : ℝ) : (∃ l, ApproachesLimit (fun x => (⌊x⌋ : ℝ)) a l) ↔ ¬ ∃ n : ℤ, a = n := by
  constructor
  · rintro ⟨l, hl⟩ ⟨n, rfl⟩
    obtain ⟨δ, hδ, hd⟩ := hl (1 / 2) (by norm_num)
    set t := min (δ / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have e1 : |(⌊(n:ℝ) + t⌋ : ℝ) - l| < 1 / 2 := hd (n + t)
      (by rw [add_sub_cancel_left, abs_of_pos ht0]; exact ht0)
      (by rw [add_sub_cancel_left, abs_of_pos ht0]; exact htδ)
    have e2 : |(⌊(n:ℝ) - t⌋ : ℝ) - l| < 1 / 2 := hd (n - t)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact ht0)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact htδ)
    have f1 : ⌊(n:ℝ) + t⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have f2 : ⌊(n:ℝ) - t⌋ = n - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [f1] at e1
    rw [f2] at e2
    push_cast at e2
    linarith [(abs_lt.mp e1).1, (abs_lt.mp e1).2, (abs_lt.mp e2).1, (abs_lt.mp e2).2]
  · intro hn
    have hlt : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (fun h => hn ⟨_, h.symm⟩)
    have hgt : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
    refine ⟨⌊a⌋, fun ε hε => ⟨min (a - ⌊a⌋) (⌊a⌋ + 1 - a), lt_min (by linarith) (by linarith),
      fun x _ hx => ?_⟩⟩
    have h1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
    have : ⌊x⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    show |(⌊x⌋ : ℝ) - ⌊a⌋| < ε
    rw [this, sub_self, abs_zero]; exact hε

/-- Problem 27 for `[x]`: the limit from above is always `[a]`, and the limit
from below is `⌈a⌉ − 1` (which is `[a]` unless `a` is an integer). -/
theorem problem27_i (a : ℝ) :
    ApproachesAbove (fun x => (⌊x⌋ : ℝ)) a ⌊a⌋ ∧ ApproachesBelow (fun x => (⌊x⌋ : ℝ)) a (⌈a⌉ - 1) := by
  constructor
  · intro ε hε
    refine ⟨⌊a⌋ + 1 - a, by linarith [Int.lt_floor_add_one a], fun x h1 h2 => ?_⟩
    have : ⌊x⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le a], by linarith⟩
    show |(⌊x⌋ : ℝ) - ⌊a⌋| < ε
    rw [this, sub_self, abs_zero]; exact hε
  · intro ε hε
    refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun x h1 h2 => ?_⟩
    have : ⌊x⌋ = ⌈a⌉ - 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith, by push_cast; linarith [Int.le_ceil a]⟩
    show |(⌊x⌋ : ℝ) - (⌈a⌉ - 1)| < ε
    rw [this]; push_cast; rw [sub_self, abs_zero]; exact hε

theorem one_sub_cos (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  linarith


/-! ## Problem 15: limits in terms of `α = lim sin x / x` -/

section Problem15

variable {α : ℝ} (hα : ApproachesLimit (fun x => Real.sin x / x) 0 α)
include hα

theorem sin_mul_div (b : ℝ) (hb : b ≠ 0) :
    ApproachesLimit (fun x => Real.sin (b * x) / (b * x)) 0 α := lim_comp_mul hα hb

theorem problem15_i : ApproachesLimit (fun x => Real.sin (2 * x) / x) 0 (2 * α) :=
  problem14_c hα

theorem problem15_ii {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hα0 : α ≠ 0) :
    ApproachesLimit (fun x => Real.sin (a * x) / Real.sin (b * x)) 0 (a / b) := by
  have := theorem2_mul (const_approaches (a / b) 0)
    (theorem2_div (sin_mul_div hα a ha) (sin_mul_div hα b hb) hα0)
  rw [div_self hα0, mul_one] at this
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show a / b * (Real.sin (a * x) / (a * x) / (Real.sin (b * x) / (b * x))) =
    Real.sin (a * x) / Real.sin (b * x)
  by_cases hs : Real.sin (b * x) = 0
  · simp [hs]
  · field_simp

theorem problem15_iii : ApproachesLimit (fun x => Real.sin (2 * x) ^ 2 / x) 0 0 := by
  have hs := limitOfContinuousAt (f := fun x => Real.sin (2 * x)) (a := 0) (l := 0) (by fun_prop)
    (by simp)
  have := theorem2_mul hs (problem15_i hα)
  rw [zero_mul] at this
  refine problem11 one_pos (fun x _ _ => ?_) this
  show Real.sin (2 * x) * (Real.sin (2 * x) / x) = Real.sin (2 * x) ^ 2 / x
  ring

theorem problem15_iv : ApproachesLimit (fun x => Real.sin (2 * x) ^ 2 / x ^ 2) 0 (4 * α ^ 2) := by
  have := theorem2_mul (problem15_i hα) (problem15_i hα)
  rw [show 2 * α * (2 * α) = 4 * α ^ 2 by ring] at this
  refine problem11 one_pos (fun x _ _ => ?_) this
  show Real.sin (2 * x) / x * (Real.sin (2 * x) / x) = Real.sin (2 * x) ^ 2 / x ^ 2
  ring

theorem problem15_v : ApproachesLimit (fun x => (1 - Real.cos x) / x ^ 2) 0 (α ^ 2 / 2) := by
  have h := sin_mul_div hα (1 / 2) (by norm_num)
  have := theorem2_mul (const_approaches (1 / 2) 0) (theorem2_mul h h)
  rw [show 1 / 2 * (α * α) = α ^ 2 / 2 by ring] at this
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show 1 / 2 * (Real.sin (1 / 2 * x) / (1 / 2 * x) * (Real.sin (1 / 2 * x) / (1 / 2 * x))) =
    (1 - Real.cos x) / x ^ 2
  rw [one_sub_cos, show x / 2 = 1 / 2 * x by ring]
  field_simp

theorem problem15_vi : ApproachesLimit (fun x => (Real.tan x ^ 2 + 2 * x) / (x + x ^ 2)) 0 2 := by
  have hcos := limitOfContinuousAt (f := Real.cos) (a := 0) (l := 1) (by fun_prop) (by simp)
  have htan : ApproachesLimit (fun x => Real.tan x / x) 0 α := by
    have := theorem2_div hα hcos one_ne_zero
    rw [div_one] at this
    refine problem11 one_pos (fun x _ _ => ?_) this
    show Real.sin x / x / Real.cos x = Real.tan x / x
    rw [Real.tan_eq_sin_div_cos]; ring
  have htan0 : ApproachesLimit Real.tan 0 0 :=
    limitOfContinuousAt (Real.continuousAt_tan.mpr (by simp)) (by simp)
  have hnum := theorem2_add (theorem2_mul htan0 htan) (const_approaches 2 0)
  have hden := theorem2_add (const_approaches 1 0) (id_approaches 0)
  have := theorem2_div hnum hden (by norm_num)
  rw [show (0 * α + 2) / (1 + 0) = (2:ℝ) by ring] at this
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show (Real.tan x * (Real.tan x / x) + 2) / (1 + x) = (Real.tan x ^ 2 + 2 * x) / (x + x ^ 2)
  by_cases h1 : 1 + x = 0
  · have : x + x ^ 2 = 0 := by rw [show x + x ^ 2 = x * (1 + x) by ring, h1, mul_zero]
    rw [h1, this, div_zero, div_zero]
  · rw [div_eq_div_iff h1 (by rw [show x + x ^ 2 = x * (1 + x) by ring]; exact mul_ne_zero hx h1)]
    field_simp

theorem problem15_vii (hα0 : α ≠ 0) :
    ApproachesLimit (fun x => x * Real.sin x / (1 - Real.cos x)) 0 (2 / α) := by
  have := theorem2_div hα (problem15_v hα) (by positivity)
  rw [show α / (α ^ 2 / 2) = 2 / α by field_simp] at this
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show Real.sin x / x / ((1 - Real.cos x) / x ^ 2) = x * Real.sin x / (1 - Real.cos x)
  by_cases hc : 1 - Real.cos x = 0
  · simp [hc]
  · field_simp

theorem problem15_viii (x : ℝ) :
    ApproachesLimit (fun h => (Real.sin (x + h) - Real.sin x) / h) 0 (α * Real.cos x) := by
  -- `(cos h − 1)/h = −h · (1 − cos h)/h² → 0`
  have hc : ApproachesLimit (fun h => (Real.cos h - 1) / h) 0 0 := by
    have := theorem2_mul (theorem2_mul (const_approaches (-1) 0) (id_approaches 0)) (problem15_v hα)
    rw [show -1 * 0 * (α ^ 2 / 2) = (0:ℝ) by ring] at this
    refine problem11 one_pos (fun h hh0 _ => ?_) this
    rw [sub_zero] at hh0
    have hh : h ≠ 0 := abs_pos.mp hh0
    show -1 * h * ((1 - Real.cos h) / h ^ 2) = (Real.cos h - 1) / h
    field_simp; ring
  have := theorem2_add (theorem2_mul (const_approaches (Real.sin x) 0) hc)
    (theorem2_mul (const_approaches (Real.cos x) 0) hα)
  rw [show Real.sin x * 0 + Real.cos x * α = α * Real.cos x by ring] at this
  refine problem11 one_pos (fun h _ _ => ?_) this
  show Real.sin x * ((Real.cos h - 1) / h) + Real.cos x * (Real.sin h / h) =
    (Real.sin (x + h) - Real.sin x) / h
  rw [Real.sin_add]; ring

theorem problem15_ix : ApproachesLimit (fun x => Real.sin (x ^ 2 - 1) / (x - 1)) 1 (2 * α) := by
  have hu : ApproachesLimit (fun x : ℝ => x ^ 2 - 1) 1 0 :=
    limitOfContinuousAt (by fun_prop) (by norm_num)
  have hcomp := lim_comp_zero (δ₀ := 1) one_pos hu (fun x hx0 hx => by
    have hx1 : x - 1 ≠ 0 := abs_pos.mp hx0
    have hx2 : x + 1 ≠ 0 := by have := abs_lt.mp hx; intro h; linarith [this.1]
    rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; exact mul_ne_zero hx1 hx2) hα
  have hlin : ApproachesLimit (fun x : ℝ => x + 1) 1 2 := limitOfContinuousAt (by fun_prop) (by norm_num)
  have := theorem2_mul hlin hcomp
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  have hx1 : x - 1 ≠ 0 := abs_pos.mp hx0
  show (x + 1) * (Real.sin (x ^ 2 - 1) / (x ^ 2 - 1)) = Real.sin (x ^ 2 - 1) / (x - 1)
  by_cases h : x + 1 = 0
  · have : x ^ 2 - 1 = 0 := by rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, h, mul_zero]
    rw [h, this]; simp
  · rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
    field_simp

theorem problem15_x (hα1 : 1 + α ≠ 0) :
    ApproachesLimit (fun x => x ^ 2 * (3 + Real.sin x) / (x + Real.sin x) ^ 2) 0 (3 / (1 + α) ^ 2) := by
  have hs := limitOfContinuousAt (f := fun x => 3 + Real.sin x) (a := 0) (l := 3) (by fun_prop)
    (by simp)
  have hd := theorem2_add (const_approaches 1 0) hα
  have := theorem2_div hs (theorem2_mul hd hd) (mul_ne_zero hα1 hα1)
  rw [show (3:ℝ) / ((1 + α) * (1 + α)) = 3 / (1 + α) ^ 2 by ring] at this
  refine problem11 one_pos (fun x hx0 _ => ?_) this
  rw [sub_zero] at hx0
  have hx : x ≠ 0 := abs_pos.mp hx0
  show (3 + Real.sin x) / ((1 + Real.sin x / x) * (1 + Real.sin x / x)) =
    x ^ 2 * (3 + Real.sin x) / (x + Real.sin x) ^ 2
  rw [show (1 + Real.sin x / x) * (1 + Real.sin x / x) = (x + Real.sin x) ^ 2 / x ^ 2 by
    field_simp]
  by_cases h : x + Real.sin x = 0
  · simp [h]
  · field_simp

end Problem15

theorem problem15_xi :
    ApproachesLimit (fun x => (x ^ 2 - 1) ^ 3 * Real.sin (1 / (x - 1)) ^ 3) 1 0 := by
  have hu : ApproachesLimit (fun x : ℝ => (x ^ 2 - 1) ^ 3) 1 0 :=
    limitOfContinuousAt (by fun_prop) (by norm_num)
  refine problem21_b (M := 1) hu (fun x => ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)

/-! ## Problems 33 and 35: limits at `∞` -/

theorem problem33_i : ApproachesAtTop (fun x => (x + Real.sin x ^ 3) / (5 * x + 6)) (1 / 5) := by
  refine atTop_of_bound (C := 11 / 25) (x₀ := 0) (by norm_num) le_rfl (fun x hx => ?_)
  have hs : |Real.sin x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have hs' := abs_le.mp hs
  rw [show (x + Real.sin x ^ 3) / (5 * x + 6) - 1 / 5 = (5 * Real.sin x ^ 3 - 6) / (5 * (5 * x + 6)) by
    field_simp; ring, abs_div, abs_of_pos (show (0:ℝ) < 5 * (5 * x + 6) by positivity),
    div_le_div_iff₀ (by positivity) hx]
  have : |5 * Real.sin x ^ 3 - 6| ≤ 11 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (5 * Real.sin x ^ 3 - 6)]

theorem problem33_ii : ApproachesAtTop (fun x => x * Real.sin x / (x ^ 2 + 5)) 0 := by
  refine atTop_of_bound (C := 1) (x₀ := 0) zero_le_one le_rfl (fun x hx => ?_)
  rw [sub_zero, abs_div, abs_mul, abs_of_pos hx, abs_of_pos (by positivity : (0:ℝ) < x ^ 2 + 5),
    div_le_div_iff₀ (by positivity) hx]
  nlinarith [Real.abs_sin_le_one x, abs_nonneg (Real.sin x)]

theorem problem33_iii : ApproachesAtTop (fun x => √(x ^ 2 + x) - x) (1 / 2) := by
  refine atTop_of_bound (C := 1 / 8) (x₀ := 1) (by norm_num) zero_le_one (fun x hx => ?_)
  have hx0 : 0 < x := by linarith
  -- `x + 1/2 − 1/(8x) < √(x² + x) < x + 1/2`
  have hup : √(x ^ 2 + x) < x + 1 / 2 := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hlow : x + 1 / 2 - 1 / (8 * x) < √(x ^ 2 + x) := by
    rw [Real.lt_sqrt (by rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith)]
    have : (x + 1 / 2 - 1 / (8 * x)) ^ 2 = x ^ 2 + x - 1 / (8 * x) + 1 / (64 * x ^ 2) := by
      field_simp; ring
    rw [this]
    have : 1 / (64 * x ^ 2) < 1 / (8 * x) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  rw [abs_le]
  have e : 1 / 8 / x = 1 / (8 * x) := by field_simp
  rw [e]
  constructor <;> linarith [show (0:ℝ) < 1 / (8 * x) by positivity]

/-- Problem 33(iv): `x²(1 + sin² x)/(x + sin x)²` has no limit at `∞` — it is `1`
at the multiples of `π` and close to `2` at the points `π/2 + 2kπ`. -/
theorem problem33_iv :
    ¬ ∃ l, ApproachesAtTop (fun x => x ^ 2 * (1 + Real.sin x ^ 2) / (x + Real.sin x) ^ 2) l := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := hl (1 / 4) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max N 7)
  have hk0 : (7:ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hπ := Real.pi_gt_three
  -- at `x = kπ`
  have h1 : |(k * π) ^ 2 * (1 + Real.sin (k * π) ^ 2) / (k * π + Real.sin (k * π)) ^ 2 - l| < 1 / 4 :=
    hN (k * π) (by nlinarith [le_max_left N 7])
  rw [Real.sin_nat_mul_pi] at h1
  have hkπ : (k:ℝ) * π ≠ 0 := by positivity
  rw [show (k * π) ^ 2 * (1 + 0 ^ 2) / (k * π + 0) ^ 2 = (1:ℝ) by field_simp; ring] at h1
  -- at `x = π/2 + 2kπ`
  set y := π / 2 + k * (2 * π) with hy
  have hsin : Real.sin y = 1 := by rw [hy, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hy7 : 7 < y := by rw [hy]; nlinarith
  have h2 : |y ^ 2 * (1 + Real.sin y ^ 2) / (y + Real.sin y) ^ 2 - l| < 1 / 4 :=
    hN y (by rw [hy]; nlinarith [le_max_left N 7])
  rw [hsin] at h2
  have hval : 3 / 2 ≤ y ^ 2 * (1 + 1 ^ 2) / (y + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]

theorem problem35_i : ApproachesAtTop (fun x => Real.sin x / x) 0 := by
  refine atTop_of_bound (C := 1) (x₀ := 0) zero_le_one le_rfl (fun x hx => ?_)
  rw [sub_zero, abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hx.le

theorem problem35_ii {α : ℝ} (hα : ApproachesLimit (fun x => Real.sin x / x) 0 α) :
    ApproachesAtTop (fun x => x * Real.sin (1 / x)) α := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hα ε hε
  refine ⟨1 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have h : |Real.sin (1 / x) / (1 / x) - α| < ε := hd (1 / x) (by rw [sub_zero]; positivity) (by
    rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hx0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hx)
  rwa [show Real.sin (1 / x) / (1 / x) = x * Real.sin (1 / x) by field_simp] at h

/-! ## Problems 36–38 -/

/-- Problem 36(b). -/
theorem problem36_b {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAtTop f l ↔ ApproachesAtBot (fun x => f (-x)) l := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨-N, fun x hx => hN (-x) (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨-N, fun x hx => by simpa using hN (-x) (by linarith)⟩

/-- Problem 36(c): `lim_{x→0⁻} f(1/x) = lim_{x→−∞} f(x)`. -/
theorem problem36_c {f : ℝ → ℝ} {l : ℝ} (h : ApproachesAtBot f l) :
    ApproachesBelow (fun x => f (1 / x)) 0 l := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨1 / (|N| + 1), by positivity, fun x hx0 hx => ?_⟩
  rw [zero_sub] at hx0 hx
  have hxneg : x < 0 := by linarith
  refine hN (1 / x) ?_
  have : 1 / x < -(|N| + 1) := by
    rw [div_lt_iff_of_neg hxneg]
    rw [lt_div_iff₀ (by positivity)] at hx
    nlinarith
  linarith [neg_abs_le N]

/-- Problem 37(b): if `f > ε > 0` and `g → 0` (with `g ≠ 0` away from `a`), then
`f/|g| → ∞`. -/
theorem problem37_b {f g : ℝ → ℝ} {a ε : ℝ} (hε : 0 < ε) (hf : ∀ x, ε < f x)
    (hg : ApproachesLimit g a 0) (hg0 : ∀ x, x ≠ a → g x ≠ 0) :
    ApproachesInfinity (fun x => f x / |g x|) a := by
  intro N
  obtain ⟨δ, hδ, hd⟩ := hg (ε / (|N| + 1)) (by positivity)
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have hgx := hd x hx0 hx
  rw [sub_zero] at hgx
  have hpos : 0 < |g x| := abs_pos.mpr (hg0 x (sub_ne_zero.mp (abs_pos.mp hx0)))
  show N < f x / |g x|
  rw [lt_div_iff₀ hpos]
  rw [lt_div_iff₀ (by positivity)] at hgx
  nlinarith [le_abs_self N, hf x, abs_nonneg N]

/-- `lim_{x→∞} f(x) = ∞`. -/
def ApproachesInfinityAtTop (f : ℝ → ℝ) : Prop := ∀ N : ℝ, ∃ M : ℝ, ∀ x, M < x → N < f x

/-- Problem 38(c). -/
theorem problem38_c {f : ℝ → ℝ} :
    ApproachesInfinityAbove f 0 ↔ ApproachesInfinityAtTop (fun x => f (1 / x)) := by
  constructor
  · intro h N
    obtain ⟨δ, hδ, hd⟩ := h N
    refine ⟨1 / δ, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_trans (by positivity) hx
    refine hd (1 / x) (by rw [sub_zero]; positivity) ?_
    rw [sub_zero, div_lt_iff₀ hx0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hx
  · intro h N
    obtain ⟨M, hM⟩ := h N
    refine ⟨1 / (|M| + 1), by positivity, fun x hx0 hx => ?_⟩
    rw [sub_zero] at hx0 hx
    have := hM (1 / x) (by
      rw [lt_div_iff₀ hx0]
      rw [lt_div_iff₀ (by positivity)] at hx
      nlinarith [le_abs_self M, abs_nonneg M])
    simpa using this

/-! ## Problem 39 -/

theorem problem39_i : ¬ ∃ l, ApproachesAtTop (fun x => (x ^ 3 + 4 * x - 7) / (7 * x ^ 2 - x + 1)) l := by
  refine no_limit_of_unbounded (fun N M => ⟨max (max N 1) (14 * |M| + 14) + 1, by
    linarith [le_max_left (max N 1) (14 * |M| + 14), le_max_left N 1], ?_⟩)
  set x := max (max N 1) (14 * |M| + 14) + 1 with hx
  have hx1 : 1 < x := by linarith [le_max_left (max N 1) (14 * |M| + 14), le_max_right N 1]
  have hxM : 14 * |M| + 14 < x := by linarith [le_max_right (max N 1) (14 * |M| + 14)]
  have hden : 0 < 7 * x ^ 2 - x + 1 := by nlinarith
  rw [lt_div_iff₀ hden]
  nlinarith [le_abs_self M, abs_nonneg M]

theorem problem39_ii : ¬ ∃ l, ApproachesAtTop (fun x => x * (1 + Real.sin x ^ 2)) l := by
  refine no_limit_of_unbounded (fun N M => ⟨max (max N M) 0 + 1, ?_, ?_⟩)
  · linarith [le_max_left (max N M) 0, le_max_left N M]
  · show M < (max (max N M) 0 + 1) * (1 + Real.sin (max (max N M) 0 + 1) ^ 2)
    have h1 := sq_nonneg (Real.sin (max (max N M) 0 + 1))
    have h2 := le_max_right (max N M) 0
    have h3 := le_max_right N M
    have h4 := le_max_left (max N M) 0
    nlinarith

theorem problem39_iii : ¬ ∃ l, ApproachesAtTop (fun x => x * Real.sin x ^ 2) l := by
  refine no_limit_of_unbounded (fun N M => ?_)
  obtain ⟨k, hk⟩ := exists_nat_gt (max N M)
  refine ⟨π / 2 + k * (2 * π), ?_, ?_⟩
  · nlinarith [Real.pi_gt_three, le_max_left N M, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    nlinarith [Real.pi_gt_three, le_max_right N M, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem problem39_iv : ¬ ∃ l, ApproachesAtTop (fun x => x ^ 2 * Real.sin (1 / x)) l := by
  refine no_limit_of_unbounded (fun N M => ⟨max (max N 1) (|M| * π) + 1, by
    linarith [le_max_left (max N 1) (|M| * π), le_max_left N 1], ?_⟩)
  set x := max (max N 1) (|M| * π) + 1 with hx
  have hx1 : 1 < x := by linarith [le_max_left (max N 1) (|M| * π), le_max_right N 1]
  have hxM : |M| * π < x := by linarith [le_max_right (max N 1) (|M| * π)]
  have hπ := Real.pi_gt_three
  -- Jordan: `sin y ≥ (2/π) y` for `0 ≤ y ≤ π/2`
  have hj := Real.mul_le_sin (x := 1 / x) (by positivity)
    (by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith)
  have : 2 / π * x ≤ x ^ 2 * Real.sin (1 / x) := by
    calc 2 / π * x = x ^ 2 * (2 / π * (1 / x)) := by field_simp
      _ ≤ x ^ 2 * Real.sin (1 / x) := mul_le_mul_of_nonneg_left hj (by positivity)
  have h2 : M < 2 / π * x := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith [le_abs_self M, abs_nonneg M]
  linarith

theorem problem39_v : ApproachesAtTop (fun x => √(x ^ 2 + 2 * x) - x) 1 := by
  refine atTop_of_bound (C := 1 / 2) (x₀ := 1) (by norm_num) zero_le_one (fun x hx => ?_)
  have hx0 : 0 < x := by linarith
  have hup : √(x ^ 2 + 2 * x) < x + 1 := (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  have hlow : x + 1 - 1 / (2 * x) < √(x ^ 2 + 2 * x) := by
    rw [Real.lt_sqrt (by rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith)]
    have : (x + 1 - 1 / (2 * x)) ^ 2 = x ^ 2 + 2 * x + 1 - (x + 1) / x + 1 / (4 * x ^ 2) := by
      field_simp; ring
    rw [this]
    have h1 : (x + 1) / x = 1 + 1 / x := by field_simp
    have h2 : 1 / (4 * x ^ 2) < 1 / x := by
      rw [div_lt_div_iff₀ (by positivity) hx0]; nlinarith
    linarith
  rw [abs_le, show 1 / 2 / x = 1 / (2 * x) by field_simp]
  constructor <;> linarith [show (0:ℝ) < 1 / (2 * x) by positivity]

theorem problem39_vi : ¬ ∃ l, ApproachesAtTop (fun x => x * (√(x + 2) - √x)) l := by
  refine no_limit_of_unbounded (fun N M => ?_)
  set x := max (max N 2) ((|M| + 1) ^ 2) + 1 with hx
  have hx2 : 2 < x := by linarith [le_max_left (max N 2) ((|M| + 1) ^ 2), le_max_right N 2]
  have hxM : (|M| + 1) ^ 2 < x := by linarith [le_max_right (max N 2) ((|M| + 1) ^ 2)]
  refine ⟨x, by linarith [le_max_left (max N 2) ((|M| + 1) ^ 2), le_max_left N 2], ?_⟩
  -- `x(√(x+2) − √x) = 2x/(√(x+2) + √x) ≥ 2x/(2√(2x)) ≥ √x/2 ... > M`
  have hs1 := Real.sq_sqrt (show (0:ℝ) ≤ x + 2 by linarith)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ x by linarith)
  have hsx : |M| + 1 < √x := by
    rw [Real.lt_sqrt (by positivity)]; exact hxM
  have hsum : √(x + 2) + √x ≤ 2 * √x + 2 := by
    have : √(x + 2) ≤ √x + 2 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [Real.sqrt_nonneg x]
    linarith
  have hdiff : √(x + 2) - √x = 2 / (√(x + 2) + √x) := by
    have hpos : 0 < √(x + 2) + √x := by positivity
    field_simp; nlinarith
  rw [hdiff]
  have hpos : 0 < √(x + 2) + √x := by positivity
  rw [mul_div_assoc', lt_div_iff₀ hpos]
  nlinarith [le_abs_self M, abs_nonneg M, Real.sqrt_nonneg x]

theorem problem39_vii : ApproachesAtTop (fun x => √|x| / x) 0 := by
  intro ε hε
  refine ⟨1 / ε ^ 2, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  show |√|x| / x - 0| < ε
  rw [sub_zero, abs_of_pos hx0, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hx0,
    div_lt_iff₀ hx0]
  have hs := Real.sq_sqrt hx0.le
  have hsx : 1 / ε < √x := by
    rw [Real.lt_sqrt (by positivity), div_pow, one_pow]; exact hx
  have : 1 < ε * √x := by rwa [div_lt_iff₀ hε, mul_comm] at hsx
  nlinarith [Real.sqrt_nonneg x]

/-! ## Problem 40: the perimeter of a regular `n`-gon -/

/-- (a): each side of the regular `n`-gon inscribed in a circle of radius `r` has
length `2r sin(π/n)`. -/
theorem problem40_a {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    √((r - r * Real.cos (2 * π / n)) ^ 2 + (0 - r * Real.sin (2 * π / n)) ^ 2) =
      2 * r * Real.sin (π / n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 2 * π / n = 2 * (π / n) := by ring
  have hs : 0 ≤ Real.sin (π / n) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  rw [hθ, Real.cos_two_mul, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq (π / n)
  rw [show (r - r * (2 * Real.cos (π / n) ^ 2 - 1)) ^ 2 +
      (0 - r * (2 * Real.sin (π / n) * Real.cos (π / n))) ^ 2 = (2 * r * Real.sin (π / n)) ^ 2 by
    linear_combination (4 * r ^ 2 * Real.cos (π / n) ^ 2 - 4 * r ^ 2) * hsc]
  exact Real.sqrt_sq (by positivity)

/-- Substituting `y = 1/x`: a limit at `0` gives a limit at `∞`. -/
theorem atTop_of_lim_zero {F : ℝ → ℝ} {α : ℝ} (hF : ApproachesLimit F 0 α) :
    ApproachesAtTop (fun x => F (1 / x)) α := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hF ε hε
  refine ⟨1 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  exact hd (1 / x) (by rw [sub_zero]; positivity) (by
    rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hx0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hx)

theorem atTop_const_mul {f : ℝ → ℝ} {l : ℝ} (c : ℝ) (h : ApproachesAtTop f l) :
    ApproachesAtTop (fun x => c * f x) (c * l) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / (|c| + 1)) (by positivity)
  refine ⟨N, fun x hx => ?_⟩
  have := hN x hx
  rw [← mul_sub, abs_mul]
  rw [lt_div_iff₀ (by positivity)] at this
  nlinarith [abs_nonneg c, abs_nonneg (f x - l)]

/-- (b): as `n → ∞` the perimeter `2rn sin(π/n)` approaches `2πr · α`
(that is, `2πr`, since `α = 1`). -/
theorem problem40_b {α : ℝ} (hα : ApproachesLimit (fun x => Real.sin x / x) 0 α) (r : ℝ) :
    ApproachesAtTop (fun n => 2 * r * n * Real.sin (π / n)) (2 * π * r * α) := by
  have h := atTop_const_mul (2 * π * r) (atTop_of_lim_zero (lim_comp_mul hα Real.pi_ne_zero))
  have e : (fun n : ℝ => 2 * r * n * Real.sin (π / n)) =
      fun x => 2 * π * r * (Real.sin (π * (1 / x)) / (π * (1 / x))) := by
    funext x
    rcases eq_or_ne x 0 with h0 | h0
    · subst h0; simp
    · rw [show π * (1 / x) = π / x by ring]; field_simp
  rw [e]
  exact h

/-! ## Problems 17(b) and 30(ii), (iii) -/

/-- Problem 17(b): `1/(x − 1)` has no limit at `1`. -/
theorem problem17_b : ¬ ∃ l, ApproachesLimit (fun x => 1 / (x - 1)) 1 l := by
  rintro ⟨l, hl⟩
  refine problem17_a ⟨l, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := hl ε hε
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have := hd (x + 1) (by simpa using hx0) (by simpa using hx)
  simpa using this

/-- Problem 30(ii): `lim_{x→0} f(|x|) = lim_{x→0⁺} f(x)`. -/
theorem problem30_ii {f : ℝ → ℝ} {l : ℝ} :
    ApproachesLimit (fun x => f |x|) 0 l ↔ ApproachesAbove f 0 l := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x h1 h2 => by
      rw [sub_zero] at h1 h2
      have : |f |x| - l| < ε := hd x (by rw [sub_zero, abs_of_pos h1]; exact h1)
        (by rw [sub_zero, abs_of_pos h1]; exact h2)
      rwa [abs_of_pos h1] at this⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x h1 h2 => by
      rw [sub_zero] at h1 h2
      exact hd |x| (by rwa [sub_zero]) (by rwa [sub_zero])⟩

/-- Problem 30(iii): `lim_{x→0} f(x²) = lim_{x→0⁺} f(x)`. -/
theorem problem30_iii {f : ℝ → ℝ} {l : ℝ} :
    ApproachesLimit (fun x => f (x ^ 2)) 0 l ↔ ApproachesAbove f 0 l := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ ^ 2, by positivity, fun x h1 h2 => ?_⟩
    rw [sub_zero] at h1 h2
    have hs := Real.sq_sqrt h1.le
    have : |f (√x ^ 2) - l| < ε := hd (√x) (by rw [sub_zero, abs_of_pos (Real.sqrt_pos.mpr h1)]; exact Real.sqrt_pos.mpr h1)
      (by rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc √x < √(δ ^ 2) := Real.sqrt_lt_sqrt h1.le h2
            _ = δ := Real.sqrt_sq hδ.le)
    rwa [hs] at this
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨min 1 δ, lt_min one_pos hδ, fun x h1 h2 => ?_⟩
    rw [sub_zero] at h1 h2
    have hx1 : |x| < 1 := lt_of_lt_of_le h2 (min_le_left _ _)
    have hxδ : |x| < δ := lt_of_lt_of_le h2 (min_le_right _ _)
    refine hd (x ^ 2) (by rw [sub_zero]; exact pow_pos h1 2 |>.trans_eq (sq_abs x)) ?_
    rw [sub_zero, ← sq_abs]
    nlinarith [abs_nonneg x]

end Chapter05
end Spivak
