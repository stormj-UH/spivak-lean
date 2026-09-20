/-
# Spivak, *Calculus*, Chapter 6: Continuous Functions

> The function `f` is **continuous at `a`** if `lim_{x→a} f(x) = f(a)`.

We use Spivak's `ε`–`δ` form directly and prove his Theorem 1 (sums, products
and quotients) and Theorem 2 (composition).
-/
import SpivakCalculus.Chapter05

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter06

open Chapter05

/-- Spivak's definition of continuity at a point. -/
def ContinuousAtPoint (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε

/-- Continuity at `a` is exactly "`f` approaches `f a` near `a`". -/
theorem continuousAtPoint_iff (f : ℝ → ℝ) (a : ℝ) :
    ContinuousAtPoint f a ↔ ApproachesLimit f a (f a) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x _ hx => hd x hx⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rcases eq_or_ne x a with rfl | hne
    · simpa using hε
    · exact hd x (abs_pos.mpr (sub_ne_zero.mpr hne)) hx

theorem const_continuous (c a : ℝ) : ContinuousAtPoint (fun _ => c) a :=
  fun ε hε => ⟨1, one_pos, fun x _ => by simpa using hε⟩

theorem id_continuous (a : ℝ) : ContinuousAtPoint (fun x => x) a :=
  fun ε hε => ⟨ε, hε, fun x h => h⟩

/-! ## Theorem 1 (page 115) -/

theorem theorem1_add {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) : ContinuousAtPoint (fun x => f x + g x) a := by
  rw [continuousAtPoint_iff] at *
  exact theorem2_add hf hg

theorem theorem1_mul {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) : ContinuousAtPoint (fun x => f x * g x) a := by
  rw [continuousAtPoint_iff] at *
  exact theorem2_mul hf hg

theorem theorem1_div {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) (hga : g a ≠ 0) :
    ContinuousAtPoint (fun x => f x / g x) a := by
  rw [continuousAtPoint_iff] at *
  exact theorem2_div hf hg hga

/-! ## Theorem 2 (page 118): composition -/

theorem theorem2 {f g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAtPoint g a)
    (hf : ContinuousAtPoint f (g a)) : ContinuousAtPoint (f ∘ g) a := by
  intro ε hε
  obtain ⟨η, hη, hfd⟩ := hf ε hε
  obtain ⟨δ, hδ, hgd⟩ := hg η hη
  exact ⟨δ, hδ, fun x hx => hfd (g x) (hgd x hx)⟩

/-! ## Polynomials are continuous -/

theorem pow_continuous (a : ℝ) (n : ℕ) : ContinuousAtPoint (fun x => x ^ n) a := by
  induction n with
  | zero => simpa using const_continuous 1 a
  | succ k ih =>
    have := theorem1_mul ih (id_continuous a)
    simpa [pow_succ] using this

/-- Local sign: a function continuous at `a` with `f a > 0` is positive on a
neighbourhood of `a` (Spivak uses this repeatedly in Chapter 7). -/
theorem pos_nbhd {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hpos : 0 < f a) :
    ∃ δ > 0, ∀ x, |x - a| < δ → 0 < f x := by
  obtain ⟨δ, hδ, h⟩ := hc (f a) hpos
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := h x hx
  rw [abs_lt] at this
  linarith [this.1]

theorem neg_nbhd {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hneg : f a < 0) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f x < 0 := by
  obtain ⟨δ, hδ, h⟩ := hc (-f a) (by linarith)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := h x hx
  rw [abs_lt] at this
  linarith [this.2]

/-! ## Theorem 3 (page 117): continuity at a point controls a neighbourhood

This is `pos_nbhd`/`neg_nbhd` above, stated as Spivak numbers it. -/

theorem theorem3 {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hpos : 0 < f a) :
    ∃ δ > 0, ∀ x, |x - a| < δ → 0 < f x := pos_nbhd hc hpos

theorem theorem3' {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) (hneg : f a < 0) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f x < 0 := neg_nbhd hc hneg

/-! ## Problem 1: continuous extensions

`(x²−4)/(x−2)` extends continuously by `x+2`; `|x|/x` does not, because its
one-sided limits at `0` differ. -/

theorem problem1_i (x : ℝ) (hx : x ≠ 2) : (x ^ 2 - 4) / (x - 2) = x + 2 := by
  have h : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

theorem problem1_i_cont (a : ℝ) : ContinuousAtPoint (fun x => x + 2) a :=
  theorem1_add (id_continuous a) (const_continuous 2 a)

theorem problem1_ii : ¬ ∃ F : ℝ → ℝ, ContinuousAtPoint F 0 ∧ ∀ x ≠ (0:ℝ), F x = |x| / x := by
  rintro ⟨F, hF, hFx⟩
  obtain ⟨δ, hδ, hd⟩ := hF 1 one_pos
  have hp : F (δ / 2) = 1 := by
    rw [hFx _ (by positivity), abs_of_pos (by positivity), div_self (by positivity)]
  have hn : F (-(δ / 2)) = -1 := by
    have hne : -(δ / 2) ≠ 0 := by intro hc; linarith
    rw [hFx _ hne, abs_of_neg (show -(δ / 2) < 0 by linarith), neg_neg, div_neg,
      div_self (by positivity : (δ / 2 : ℝ) ≠ 0)]
  have e1 := hd (δ / 2) (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
  have e2 := hd (-(δ / 2)) (by
    rw [sub_zero, abs_of_neg (by linarith : -(δ / 2) < 0)]; linarith)
  rw [hp] at e1
  rw [hn] at e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e2.2]

/-! ## Problem 3 -/

theorem problem3_a {f : ℝ → ℝ} (h : ∀ x, |f x| ≤ |x|) : ContinuousAtPoint f 0 := by
  have h0 : f 0 = 0 := by
    have := h 0
    simp only [abs_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [h0, sub_zero]
  rw [sub_zero] at hx
  exact lt_of_le_of_lt (h x) hx

theorem problem3_c {f g : ℝ → ℝ} (hg : ContinuousAtPoint g 0) (hg0 : g 0 = 0)
    (h : ∀ x, |f x| ≤ |g x|) : ContinuousAtPoint f 0 := by
  have h0 : f 0 = 0 := by
    have := h 0
    rw [hg0, abs_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hg ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [h0, sub_zero]
  have := hd x hx
  rw [hg0, sub_zero] at this
  exact lt_of_le_of_lt (h x) this

/-! ## Problem 4: continuous nowhere, but `|f|` continuous everywhere -/

open Classical in
noncomputable def signRat : ℝ → ℝ := fun x => if (∃ q : ℚ, (q : ℝ) = x) then 1 else -1

theorem problem4_abs (x : ℝ) : |signRat x| = 1 := by
  simp only [signRat]
  by_cases h : ∃ q : ℚ, (q : ℝ) = x <;> simp [h]

theorem problem4_abs_continuous (a : ℝ) : ContinuousAtPoint (fun x => |signRat x|) a := by
  have : (fun x => |signRat x|) = fun _ : ℝ => (1:ℝ) := funext problem4_abs
  rw [this]
  exact const_continuous 1 a

theorem problem4_not_continuous (a : ℝ) : ¬ ContinuousAtPoint signRat a := by
  intro hc
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ by linarith)
  have hqv : signRat (q : ℝ) = 1 := by simp only [signRat]; exact if_pos ⟨q, rfl⟩
  have hyv : signRat y = -1 := by
    simp only [signRat]; exact if_neg (by rintro ⟨r, hr⟩; exact hyirr ⟨r, hr⟩)
  have e1 := hd (q : ℝ) (by rw [abs_of_pos (by linarith)]; linarith)
  have e2 := hd y (by rw [abs_of_pos (by linarith)]; linarith)
  rw [hqv] at e1
  rw [hyv] at e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e1.2, e2.1, e2.2]

/-! ## Problem 5: continuous at exactly one point -/

open Classical in
noncomputable def spike (a : ℝ) : ℝ → ℝ := fun x => if (∃ q : ℚ, (q : ℝ) = x) then x - a else 0

theorem problem5_continuous (a : ℝ) : ContinuousAtPoint (spike a) a := by
  have h0 : spike a a = 0 := by
    simp only [spike]
    by_cases h : ∃ q : ℚ, (q : ℝ) = a <;> simp [h]
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  rw [h0, sub_zero]
  have hb : |spike a x| ≤ |x - a| := by
    simp only [spike]
    by_cases h : ∃ q : ℚ, (q : ℝ) = x
    · simp [h]
    · simp [h, abs_nonneg]
  exact lt_of_le_of_lt hb hx

theorem problem5_not_continuous {a b : ℝ} (hab : b ≠ a) : ¬ ContinuousAtPoint (spike a) b := by
  intro hc
  have hba : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  set ε := |b - a| / 4 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨δ, hδ, hd⟩ := hc ε hεpos
  set r := min δ ε with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show b < b + r by linarith)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show b < b + r by linarith)
  have hqv : spike a (q : ℝ) = (q : ℝ) - a := by
    simp only [spike]; exact if_pos ⟨q, rfl⟩
  have hyv : spike a y = 0 := by
    simp only [spike]; exact if_neg (by rintro ⟨t, ht⟩; exact hyirr ⟨t, ht⟩)
  have e1 := hd (q : ℝ) (by
    rw [abs_of_pos (by linarith)]; linarith [min_le_left δ ε])
  have e2 := hd y (by rw [abs_of_pos (by linarith)]; linarith [min_le_left δ ε])
  rw [hqv] at e1
  rw [hyv] at e2
  have hqb : |(q : ℝ) - b| < ε := by
    rw [abs_of_pos (by linarith)]; linarith [min_le_right δ ε]
  have hqa : |(q : ℝ) - a| < 2 * ε := by
    calc |(q : ℝ) - a| = |((q : ℝ) - a - spike a b) + (spike a b - 0)| := by congr 1; ring
      _ ≤ |(q : ℝ) - a - spike a b| + |spike a b - 0| := abs_add_le _ _
      _ < ε + ε := add_lt_add e1 (by rw [abs_sub_comm]; exact e2)
      _ = 2 * ε := by ring
  have hlow : |b - a| - |(q : ℝ) - a| ≤ |(q : ℝ) - b| := by
    have h1 := abs_sub_abs_le_abs_sub (b - a) ((q : ℝ) - a)
    have h2 : |(b - a) - ((q : ℝ) - a)| = |(q : ℝ) - b| := by
      rw [abs_sub_comm]; congr 1; ring
    rwa [h2] at h1
  rw [hεdef] at hqa hqb
  linarith

/-! ## Problem 7: additive functions continuous at `0` are continuous -/

theorem problem7 {f : ℝ → ℝ} (hadd : ∀ x y, f (x + y) = f x + f y)
    (h0 : ContinuousAtPoint f 0) (a : ℝ) : ContinuousAtPoint f a := by
  have hf0 : f 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linarith
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h0 ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hsub : f x = f (x - a) + f a := by
    have := hadd (x - a) a
    rw [sub_add_cancel] at this
    exact this
  rw [hsub]
  have := hd (x - a) (by rw [sub_zero]; exact hx)
  rw [hf0, sub_zero] at this
  simpa using this

/-! ## Problem 8 -/

theorem problem8 {f : ℝ → ℝ} {a α : ℝ} (hc : ContinuousAtPoint f a) (hfa : f a = 0)
    (hα : α ≠ 0) : ∃ δ > 0, ∀ x, |x - a| < δ → f x + α ≠ 0 := by
  obtain ⟨δ, hδ, hd⟩ := hc (|α|) (abs_pos.mpr hα)
  refine ⟨δ, hδ, fun x hx hcon => ?_⟩
  have := hd x hx
  rw [hfa, sub_zero] at this
  have hfx : f x = -α := by linarith
  rw [hfx, abs_neg] at this
  exact lt_irrefl _ this

/-! ## Problem 10 -/

theorem problem10_a {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) :
    ContinuousAtPoint (fun x => |f x|) a := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hc ε hε
  exact ⟨δ, hδ, fun x hx => lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) (hd x hx)⟩

theorem problem10_c_max {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) : ContinuousAtPoint (fun x => max (f x) (g x)) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, by positivity, fun x hx => ?_⟩
  exact lt_of_le_of_lt (Chapter05.abs_max_sub_max_le _ _ _ _)
    (max_lt (h₁ x (lt_of_lt_of_le hx (min_le_left _ _)))
      (h₂ x (lt_of_lt_of_le hx (min_le_right _ _))))

theorem problem10_c_min {f g : ℝ → ℝ} {a : ℝ} (hf : ContinuousAtPoint f a)
    (hg : ContinuousAtPoint g a) : ContinuousAtPoint (fun x => min (f x) (g x)) a := by
  have hkey : ∀ u v : ℝ, min u v = -max (-u) (-v) := fun u v => by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_left (by linarith : -v ≤ -u), neg_neg]
    · rw [min_eq_right h, max_eq_right (by linarith : -u ≤ -v), neg_neg]
  simp only [hkey]
  have hnf : ContinuousAtPoint (fun x => -f x) a := by
    have := theorem1_mul (const_continuous (-1) a) hf
    have he : (fun t => (-1:ℝ) * f t) = fun t => -f t := by funext t; ring
    rwa [he] at this
  have hng : ContinuousAtPoint (fun x => -g x) a := by
    have := theorem1_mul (const_continuous (-1) a) hg
    have he : (fun t => (-1:ℝ) * g t) = fun t => -g t := by funext t; ring
    rwa [he] at this
  have hmax := problem10_c_max hnf hng
  have := theorem1_mul (const_continuous (-1) a) hmax
  have he : (fun t => (-1:ℝ) * max (-f t) (-g t)) = fun t => -max (-f t) (-g t) := by
    funext t; ring
  rwa [he] at this

/-- Part (b): every continuous `f` is a continuous even plus a continuous odd
function. -/
theorem problem10_b {f : ℝ → ℝ} (hc : ∀ a, ContinuousAtPoint f a) :
    ∃ E O : ℝ → ℝ, (∀ a, ContinuousAtPoint E a) ∧ (∀ a, ContinuousAtPoint O a) ∧
      (∀ x, E (-x) = E x) ∧ (∀ x, O (-x) = -O x) ∧ f = E + O := by
  have hneg : ∀ a : ℝ, ContinuousAtPoint (fun x => f (-x)) a := by
    intro a ε hε
    obtain ⟨δ, hδ, hd⟩ := hc (-a) ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    exact hd (-x) (by rw [show -x - -a = -(x - a) by ring, abs_neg]; exact hx)
  refine ⟨fun x => (f x + f (-x)) / 2, fun x => (f x - f (-x)) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have := theorem1_mul (theorem1_add (hc a) (hneg a)) (const_continuous (1/2) a)
    have he : (fun t => (f t + f (-t)) * (1/2)) = fun t => (f t + f (-t)) / 2 := by
      funext t; ring
    rwa [he] at this
  · intro a
    have hsub : ContinuousAtPoint (fun x => f x - f (-x)) a := by
      have h := theorem1_add (hc a) (theorem1_mul (const_continuous (-1) a) (hneg a))
      have he : (fun t => f t + (-1:ℝ) * f (-t)) = fun t => f t - f (-t) := by funext t; ring
      rwa [he] at h
    have := theorem1_mul hsub (const_continuous (1/2) a)
    have he : (fun t => (f t - f (-t)) * (1/2)) = fun t => (f t - f (-t)) / 2 := by
      funext t; ring
    rwa [he] at this
  · intro x; simp only [neg_neg]; ring
  · intro x; simp only [neg_neg]; ring
  · funext x; simp only [Pi.add_apply]; ring

/-- Part (d): every continuous `f` is a difference of two nonnegative
continuous functions, `f = max(f,0) − max(−f,0)`. -/
theorem problem10_d {f : ℝ → ℝ} (hc : ∀ a, ContinuousAtPoint f a) :
    ∃ g h : ℝ → ℝ, (∀ a, ContinuousAtPoint g a) ∧ (∀ a, ContinuousAtPoint h a) ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, 0 ≤ h x) ∧ ∀ x, f x = g x - h x := by
  have hneg : ∀ a : ℝ, ContinuousAtPoint (fun x => -f x) a := by
    intro a
    have := theorem1_mul (const_continuous (-1) a) (hc a)
    have he : (fun t => (-1:ℝ) * f t) = fun t => -f t := by funext t; ring
    rwa [he] at this
  refine ⟨fun x => max (f x) 0, fun x => max (-f x) 0, fun a => ?_, fun a => ?_,
    fun x => le_max_right _ _, fun x => le_max_right _ _, fun x => ?_⟩
  · exact problem10_c_max (hc a) (const_continuous 0 a)
  · exact problem10_c_max (hneg a) (const_continuous 0 a)
  · show f x = max (f x) 0 - max (-f x) 0
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

/-! ## Problem 14(a): pasting two continuous functions -/

theorem problem14_a {g h : ℝ → ℝ} {a : ℝ} (hg : ContinuousAtPoint g a)
    (hh : ContinuousAtPoint h a) (hmatch : g a = h a) :
    ContinuousAtPoint (fun x => if a ≤ x then g x else h x) a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hg ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hh ε hε
  refine ⟨min δ₁ δ₂, by positivity, fun x hx => ?_⟩
  show |(if a ≤ x then g x else h x) - (if a ≤ a then g a else h a)| < ε
  rw [if_pos (le_refl a)]
  by_cases hxa : a ≤ x
  · rw [if_pos hxa]
    exact h₁ x (lt_of_lt_of_le hx (min_le_left _ _))
  · rw [if_neg hxa, hmatch]
    exact h₂ x (lt_of_lt_of_le hx (min_le_right _ _))

/-! ## Problem 16(b): filling a removable discontinuity -/

theorem problem16_b {f : ℝ → ℝ} {a l : ℝ} (hlim : Chapter05.ApproachesLimit f a l) :
    ContinuousAtPoint (fun x => if x = a then l else f x) a := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hlim ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  show |(if x = a then l else f x) - (if a = a then l else f a)| < ε
  rw [if_pos rfl]
  by_cases hxa : x = a
  · rw [if_pos hxa, sub_self, abs_zero]; exact hε
  · rw [if_neg hxa]
    exact hd x (abs_pos.mpr (sub_ne_zero.mpr hxa)) hx


end Chapter06
end Spivak
