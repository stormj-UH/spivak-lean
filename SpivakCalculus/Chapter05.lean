/-
# Spivak, *Calculus*, Chapter 5: Limits

Spivak's definition (page 96):

> `f` approaches the limit `l` near `a` means: for every `ε > 0` there is some
> `δ > 0` such that, for all `x`, if `0 < |x − a| < δ`, then `|f x − l| < ε`.

We adopt exactly that definition rather than Mathlib's filter formulation, and
prove Spivak's Theorem 1 (uniqueness) and Theorem 2 (the limit laws) from it.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter05

/-- Spivak's definition: `f` approaches `l` near `a`. -/
def ApproachesLimit (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → |f x - l| < ε

notation:50 f " ⟶ " l " near " a => ApproachesLimit f a l

/-! ## Examples from the text -/

/-- Page 94: a constant function approaches its value. -/
theorem const_approaches (c a : ℝ) : ApproachesLimit (fun _ => c) a c :=
  fun ε hε => ⟨1, one_pos, fun x _ _ => by simpa using hε⟩

/-- Page 94: the identity. -/
theorem id_approaches (a : ℝ) : ApproachesLimit (fun x => x) a a :=
  fun ε hε => ⟨ε, hε, fun x _ h => h⟩

/-- Page 94–95: `f x = x²` approaches `a²` near `a`, with Spivak's `δ`. -/
theorem sq_approaches (a : ℝ) : ApproachesLimit (fun x => x ^ 2) a (a ^ 2) := by
  intro ε hε
  refine ⟨min 1 (ε / (2 * |a| + 1)), by positivity, fun x _ hx => ?_⟩
  have h1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - a| < ε / (2 * |a| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have hxb : |x| < 1 + |a| := by
    have := abs_sub_abs_le_abs_sub x a
    linarith
  have hxa : |x + a| < 2 * |a| + 1 := by
    have := abs_add_le x a
    linarith
  calc |x ^ 2 - a ^ 2| = |x - a| * |x + a| := by rw [← abs_mul]; congr 1; ring
    _ < (ε / (2 * |a| + 1)) * (2 * |a| + 1) := by
        apply mul_lt_mul'' h2 hxa (abs_nonneg _) (abs_nonneg _)
    _ = ε := by field_simp

/-- Page 92: `x·sin(1/x) → 0` near `0`, the example Spivak works through. -/
theorem x_mul_sin_inv_approaches : ApproachesLimit (fun x => x * Real.sin (1 / x)) 0 0 := by
  intro ε hε
  refine ⟨ε, hε, fun x _ hx => ?_⟩
  rw [sub_zero, abs_mul]
  rw [sub_zero] at hx
  calc |x| * |Real.sin (1 / x)| ≤ |x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |x| := mul_one _
    _ < ε := hx

/-- Page 93: `sin(1/x)` does not approach any limit near `0`.  Spivak's
argument: arbitrarily close to `0` the function takes both the value `1` and
the value `-1`, and no interval of length `1` contains both. -/
theorem sin_inv_no_limit : ¬ ∃ l : ℝ, ApproachesLimit (fun x => Real.sin (1 / x)) 0 l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, h⟩ := hl (1 / 2) (by norm_num)
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.pi * δ))
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hnn : 1 / δ < 2 * Real.pi * (n : ℝ) := by
    rw [div_lt_iff₀ hδ]
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith [hn, hπ, hδ]
  set t : ℝ := Real.pi / 2 + 2 * Real.pi * n with ht
  set u : ℝ := Real.pi / 2 + Real.pi + 2 * Real.pi * n with hu
  have htpos : 0 < t := by rw [ht]; positivity
  have hupos : 0 < u := by rw [hu]; positivity
  have hlt : ∀ s : ℝ, 1 / δ < s → 0 < s → |1 / s - 0| < δ := by
    intro s hs hs0
    rw [sub_zero, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ hs0]
    rw [div_lt_iff₀ hδ] at hs
    linarith
  have e1 := h (1 / t) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
    (hlt t (by rw [ht]; nlinarith [hπ, hn0]) htpos)
  have e2 := h (1 / u) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
    (hlt u (by rw [hu]; nlinarith [hπ, hn0]) hupos)
  have h1 : Real.sin (1 / (1 / t)) = 1 := by
    rw [one_div_one_div, ht,
      show Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + (n : ℕ) * (2 * Real.pi) by
        push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have h2 : Real.sin (1 / (1 / u)) = -1 := by
    rw [one_div_one_div, hu,
      show Real.pi / 2 + Real.pi + 2 * Real.pi * (n : ℝ)
        = (Real.pi / 2 + Real.pi) + (n : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  simp only [h1, h2] at e1 e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e1.2, e2.1, e2.2]

/-! ## Theorem 1 (page 98): limits are unique -/

theorem theorem1 {f : ℝ → ℝ} {a l m : ℝ} (hl : ApproachesLimit f a l)
    (hm : ApproachesLimit f a m) : l = m := by
  by_contra hne
  set ε := |l - m| / 2 with hε
  have hεpos : 0 < ε := by
    rw [hε]
    have : 0 < |l - m| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl ε hεpos
  obtain ⟨δ₂, hδ₂, h₂⟩ := hm ε hεpos
  set x := a + min δ₁ δ₂ / 2 with hx
  have hpos : 0 < min δ₁ δ₂ / 2 := by positivity
  have hxa : |x - a| = min δ₁ δ₂ / 2 := by
    rw [hx]; simp only [add_sub_cancel_left]; exact abs_of_pos hpos
  have e1 := h₁ x (by rw [hxa]; exact hpos)
    (by rw [hxa]; exact lt_of_lt_of_le (by linarith) (min_le_left _ _))
  have e2 := h₂ x (by rw [hxa]; exact hpos)
    (by rw [hxa]; exact lt_of_lt_of_le (by linarith) (min_le_right _ _))
  have : |l - m| ≤ |f x - l| + |f x - m| := by
    calc |l - m| = |(f x - m) - (f x - l)| := by congr 1; ring
      _ ≤ |f x - m| + |f x - l| := abs_sub _ _
      _ = |f x - l| + |f x - m| := by ring
  rw [hε] at e1 e2
  linarith

/-! ## Theorem 2 (page 102): the limit laws -/

theorem theorem2_add {f g : ℝ → ℝ} {a l m : ℝ} (hf : ApproachesLimit f a l)
    (hg : ApproachesLimit g a m) : ApproachesLimit (fun x => f x + g x) a (l + m) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, by positivity, fun x hx0 hx => ?_⟩
  have e1 := h₁ x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := h₂ x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  calc |f x + g x - (l + m)| = |(f x - l) + (g x - m)| := by congr 1; ring
    _ ≤ |f x - l| + |g x - m| := abs_add_le _ _
    _ < ε := by linarith

theorem theorem2_mul {f g : ℝ → ℝ} {a l m : ℝ} (hf : ApproachesLimit f a l)
    (hg : ApproachesLimit g a m) : ApproachesLimit (fun x => f x * g x) a (l * m) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (min (ε / (2 * (|m| + 1))) 1) (by positivity)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / (2 * (|l| + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, by positivity, fun x hx0 hx => ?_⟩
  have e1 := h₁ x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := h₂ x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  have e1a : |f x - l| < ε / (2 * (|m| + 1)) := lt_of_lt_of_le e1 (min_le_left _ _)
  have e1b : |f x - l| < 1 := lt_of_lt_of_le e1 (min_le_right _ _)
  have hfb : |f x| < |l| + 1 := by
    have := abs_sub_abs_le_abs_sub (f x) l
    linarith
  have key : |f x * g x - l * m| ≤ |f x| * |g x - m| + |m| * |f x - l| := by
    calc |f x * g x - l * m| = |f x * (g x - m) + m * (f x - l)| := by congr 1; ring
      _ ≤ |f x * (g x - m)| + |m * (f x - l)| := abs_add_le _ _
      _ = |f x| * |g x - m| + |m| * |f x - l| := by rw [abs_mul, abs_mul]
  have t1 : |f x| * |g x - m| < ε / 2 := by
    have s1 : |f x| * |g x - m| ≤ (|l| + 1) * |g x - m| :=
      mul_le_mul_of_nonneg_right hfb.le (abs_nonneg _)
    have s2 : (|l| + 1) * |g x - m| < (|l| + 1) * (ε / (2 * (|l| + 1))) :=
      mul_lt_mul_of_pos_left e2 (by positivity)
    have s3 : (|l| + 1) * (ε / (2 * (|l| + 1))) = ε / 2 := by field_simp
    linarith
  have t2 : |m| * |f x - l| ≤ ε / 2 := by
    have s1 : |m| * |f x - l| ≤ |m| * (ε / (2 * (|m| + 1))) :=
      mul_le_mul_of_nonneg_left e1a.le (abs_nonneg _)
    have s2 : |m| * (ε / (2 * (|m| + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg m, hε.le]
    linarith
  linarith

theorem theorem2_inv {g : ℝ → ℝ} {a m : ℝ} (hg : ApproachesLimit g a m) (hm : m ≠ 0) :
    ApproachesLimit (fun x => 1 / g x) a (1 / m) := by
  intro ε hε
  have hm0 : 0 < |m| := abs_pos.mpr hm
  obtain ⟨δ, hδ, h⟩ := hg (min (|m| / 2) (ε * |m| ^ 2 / 2)) (by positivity)
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have e := h x hx0 hx
  have e1 : |g x - m| < |m| / 2 := lt_of_lt_of_le e (min_le_left _ _)
  have e2 : |g x - m| < ε * |m| ^ 2 / 2 := lt_of_lt_of_le e (min_le_right _ _)
  have hgb : |m| / 2 < |g x| := by
    have := abs_sub_abs_le_abs_sub m (g x)
    rw [abs_sub_comm] at this
    linarith
  have hgne : g x ≠ 0 := by
    intro hc; rw [hc, abs_zero] at hgb; linarith
  have key : |1 / g x - 1 / m| = |g x - m| / (|g x| * |m|) := by
    rw [div_sub_div _ _ hgne hm, abs_div, abs_mul]
    congr 1
    rw [show (1:ℝ) * m - g x * 1 = -(g x - m) by ring, abs_neg]
  rw [key, div_lt_iff₀ (by positivity)]
  have hprod : |m| ^ 2 / 2 < |g x| * |m| := by nlinarith
  calc |g x - m| < ε * |m| ^ 2 / 2 := e2
    _ = ε * (|m| ^ 2 / 2) := by ring
    _ < ε * (|g x| * |m|) := mul_lt_mul_of_pos_left hprod hε

theorem theorem2_div {f g : ℝ → ℝ} {a l m : ℝ} (hf : ApproachesLimit f a l)
    (hg : ApproachesLimit g a m) (hm : m ≠ 0) :
    ApproachesLimit (fun x => f x / g x) a (l / m) := by
  simpa only [mul_one_div] using theorem2_mul hf (theorem2_inv hg hm)

/-! ## Other kinds of limit (pages 104–105) -/

/-- `lim_{x→a⁺} f(x) = l`. -/
def ApproachesAbove (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x - a → x - a < δ → |f x - l| < ε

/-- `lim_{x→a⁻} f(x) = l`. -/
def ApproachesBelow (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < a - x → a - x < δ → |f x - l| < ε

/-- `lim_{x→∞} f(x) = l`. -/
def ApproachesAtTop (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℝ, ∀ x, N < x → |f x - l| < ε

/-- `lim_{x→-∞} f(x) = l` (Problem 36). -/
def ApproachesAtBot (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℝ, ∀ x, x < N → |f x - l| < ε

/-- `lim_{x→a} f(x) = ∞` (Problem 37). -/
def ApproachesInfinity (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → N < f x

/-- `lim_{x→a⁺} f(x) = ∞` (Problem 38). -/
def ApproachesInfinityAbove (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < x - a → x - a < δ → N < f x

/-! ## Problem 1 -/

theorem problem1_i : ApproachesLimit (fun x => (x ^ 2 - 1) / (x + 1)) 1 0 := by
  intro ε hε
  refine ⟨min 1 ε, by positivity, fun x hx0 hx => ?_⟩
  have h1 : |x - 1| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - 1| < ε := lt_of_lt_of_le hx (min_le_right _ _)
  rw [abs_lt] at h1
  have hne : x + 1 ≠ 0 := by intro hc; linarith [h1.1, h1.2]
  show |(x ^ 2 - 1) / (x + 1) - 0| < ε
  rw [show (x ^ 2 - 1) / (x + 1) = x - 1 by field_simp; ring, sub_zero]
  exact h2

theorem problem1_ii : ApproachesLimit (fun x => (x ^ 3 - 8) / (x - 2)) 2 12 := by
  intro ε hε
  refine ⟨min 1 (ε / 7), by positivity, fun x hx0 hx => ?_⟩
  have h1 : |x - 2| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - 2| < ε / 7 := lt_of_lt_of_le hx (min_le_right _ _)
  have hne : x - 2 ≠ 0 := fun hc => by rw [hc, abs_zero] at hx0; exact lt_irrefl 0 hx0
  show |(x ^ 3 - 8) / (x - 2) - 12| < ε
  rw [show (x ^ 3 - 8) / (x - 2) = x ^ 2 + 2 * x + 4 by field_simp; ring,
    show x ^ 2 + 2 * x + 4 - 12 = (x - 2) * (x + 4) by ring, abs_mul]
  have hb : |x + 4| < 7 := by
    rw [abs_lt] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  calc |x - 2| * |x + 4| < (ε / 7) * 7 := mul_lt_mul'' h2 hb (abs_nonneg _) (abs_nonneg _)
    _ = ε := by ring

theorem problem1_iii : ApproachesLimit (fun x => (x ^ 3 - 8) / (x - 2)) 3 19 := by
  intro ε hε
  refine ⟨min (1 / 2) (ε / 9), by positivity, fun x hx0 hx => ?_⟩
  have h1 : |x - 3| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - 3| < ε / 9 := lt_of_lt_of_le hx (min_le_right _ _)
  have h1' := h1
  rw [abs_lt] at h1'
  have hne : x - 2 ≠ 0 := by intro hc; linarith [h1'.1]
  show |(x ^ 3 - 8) / (x - 2) - 19| < ε
  rw [show (x ^ 3 - 8) / (x - 2) = x ^ 2 + 2 * x + 4 by field_simp; ring,
    show x ^ 2 + 2 * x + 4 - 19 = (x - 3) * (x + 5) by ring, abs_mul]
  have hb : |x + 5| < 9 := by
    rw [abs_lt] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  calc |x - 3| * |x + 5| < (ε / 9) * 9 := mul_lt_mul'' h2 hb (abs_nonneg _) (abs_nonneg _)
    _ = ε := by ring

/-- Part (vi): `lim_{h→0} (√(a+h) − √a)/h = 1/(2√a)` for `a > 0`. -/
theorem problem1_vi {a : ℝ} (ha : 0 < a) :
    ApproachesLimit (fun h => (Real.sqrt (a + h) - Real.sqrt a) / h) 0
      (1 / (2 * Real.sqrt a)) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  intro ε hε
  refine ⟨min (a / 2) (ε * Real.sqrt a ^ 3), by positivity, fun h hh0 hh => ?_⟩
  have h1 : |h - 0| < a / 2 := lt_of_lt_of_le hh (min_le_left _ _)
  have h2 : |h - 0| < ε * Real.sqrt a ^ 3 := lt_of_lt_of_le hh (min_le_right _ _)
  rw [sub_zero] at h1 h2
  have hhne : h ≠ 0 := by
    intro hc; rw [hc, sub_zero, abs_zero] at hh0; exact lt_irrefl 0 hh0
  have hab : |h| < a / 2 := h1
  rw [abs_lt] at h1
  have hah : 0 < a + h := by linarith [h1.1]
  have hsah : 0 < Real.sqrt (a + h) := Real.sqrt_pos.mpr hah
  have hsqah : Real.sqrt (a + h) ^ 2 = a + h := Real.sq_sqrt hah.le
  have hden : 0 < Real.sqrt (a + h) + Real.sqrt a := by positivity
  have hkey : (Real.sqrt (a + h) - Real.sqrt a) / h
      = 1 / (Real.sqrt (a + h) + Real.sqrt a) := by
    rw [div_eq_div_iff hhne (ne_of_gt hden)]
    nlinarith [hsq, hsqah]
  show |(Real.sqrt (a + h) - Real.sqrt a) / h - 1 / (2 * Real.sqrt a)| < ε
  rw [hkey, div_sub_div _ _ (ne_of_gt hden) (by positivity), abs_div,
    abs_of_pos (by positivity :
      (0:ℝ) < (Real.sqrt (a + h) + Real.sqrt a) * (2 * Real.sqrt a)),
    div_lt_iff₀ (by positivity)]
  have hnum : |1 * (2 * Real.sqrt a) - (Real.sqrt (a + h) + Real.sqrt a) * 1|
      = |Real.sqrt a - Real.sqrt (a + h)| := by congr 1; ring
  rw [hnum, abs_sub_comm]
  -- `|√(a+h) − √a| · (√(a+h) + √a) = |h|`
  have hdiff : |Real.sqrt (a + h) - Real.sqrt a| * (Real.sqrt (a + h) + Real.sqrt a) = |h| := by
    rw [← abs_of_pos hden, ← abs_mul]
    congr 1
    nlinarith [hsq, hsqah]
  have hb : |Real.sqrt (a + h) - Real.sqrt a| * Real.sqrt a ≤ |h| := by
    calc |Real.sqrt (a + h) - Real.sqrt a| * Real.sqrt a
        ≤ |Real.sqrt (a + h) - Real.sqrt a| * (Real.sqrt (a + h) + Real.sqrt a) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |h| := hdiff
  nlinarith [hb, h2, hsa, hden, abs_nonneg (Real.sqrt (a + h) - Real.sqrt a), hab]

/-! ## Problem 9: translation -/

theorem problem9 {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔ ApproachesLimit (fun h => f (a + h)) 0 l := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
    show |f (a + x) - l| < ε
    rw [sub_zero] at hx0 hx
    exact hd (a + x) (by rw [add_sub_cancel_left]; exact hx0)
      (by rw [add_sub_cancel_left]; exact hx)
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
    have hd' := hd (x - a) (by rw [sub_zero]; exact hx0) (by rw [sub_zero]; exact hx)
    simpa [show a + (x - a) = x from by ring] using hd'

/-! ## Problem 10 -/

theorem problem10_a {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔ ApproachesLimit (fun x => f x - l) a 0 := by
  constructor <;> intro h ε hε <;> obtain ⟨δ, hδ, hd⟩ := h ε hε <;>
    refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  · show |f x - l - 0| < ε
    rw [sub_zero]; exact hd x hx0 hx
  · have := hd x hx0 hx
    rw [show f x - l - 0 = f x - l by ring] at this
    exact this

/-- Part (b): `lim_{x→0} f(x) = lim_{x→a} f(x−a)`. -/
theorem problem10_b {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f 0 l ↔ ApproachesLimit (fun x => f (x - a)) a l := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
    show |f (x - a) - l| < ε
    exact hd (x - a) (by rw [sub_zero]; exact hx0) (by rw [sub_zero]; exact hx)
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
    rw [sub_zero] at hx0 hx
    have hd' := hd (x + a) (by rw [add_sub_cancel_right]; exact hx0)
      (by rw [add_sub_cancel_right]; exact hx)
    simpa [show x + a - a = x from by ring] using hd'

/-! ## Problem 11: limits are a local property -/

theorem problem11 {f g : ℝ → ℝ} {a l : ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (heq : ∀ x, 0 < |x - a| → |x - a| < δ₀ → f x = g x) (hf : ApproachesLimit f a l) :
    ApproachesLimit g a l := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨min δ δ₀, by positivity, fun x hx0 hx => ?_⟩
  rw [← heq x hx0 (lt_of_lt_of_le hx (min_le_right _ _))]
  exact hd x hx0 (lt_of_lt_of_le hx (min_le_left _ _))

/-! ## Problem 12: limits preserve `≤` -/

theorem problem12_a {f g : ℝ → ℝ} {a l m : ℝ} (hle : ∀ x, f x ≤ g x)
    (hf : ApproachesLimit f a l) (hg : ApproachesLimit g a m) : l ≤ m := by
  by_contra hcon
  push Not at hcon
  set ε := (l - m) / 2 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hεpos
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg ε hεpos
  set x := a + min δ₁ δ₂ / 2 with hx
  have hpos : 0 < min δ₁ δ₂ / 2 := by positivity
  have hxa : |x - a| = min δ₁ δ₂ / 2 := by
    rw [hx]; simp only [add_sub_cancel_left]; exact abs_of_pos hpos
  have e1 := h₁ x (by rw [hxa]; exact hpos)
    (by rw [hxa]; exact lt_of_lt_of_le (by linarith) (min_le_left _ _))
  have e2 := h₂ x (by rw [hxa]; exact hpos)
    (by rw [hxa]; exact lt_of_lt_of_le (by linarith) (min_le_right _ _))
  rw [abs_lt] at e1 e2
  have := hle x
  rw [hεdef] at e1 e2
  linarith [e1.1, e2.2]

/-- Part (c): `f < g` everywhere does **not** force `lim f < lim g`.  The point
is that a limit ignores the value at the point itself. -/
theorem problem12_c : ∃ f g : ℝ → ℝ, (∀ x, f x < g x) ∧
    ApproachesLimit f 0 0 ∧ ApproachesLimit g 0 0 := by
  classical
  refine ⟨fun x => if x = 0 then -1 else -(x ^ 2), fun x => x ^ 2, fun x => ?_, ?_, ?_⟩
  · by_cases h : x = 0
    · simp only [h, if_pos]; norm_num
    · simp only [h, if_neg, not_false_eq_true]
      have : 0 < x ^ 2 := by positivity
      linarith
  · intro ε hε
    refine ⟨min 1 ε, by positivity, fun x hx0 hx => ?_⟩
    have hxne : x ≠ 0 := by
      intro hc; rw [hc, sub_zero, abs_zero] at hx0; exact lt_irrefl 0 hx0
    have h1 : |x - 0| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have h2 : |x - 0| < ε := lt_of_lt_of_le hx (min_le_right _ _)
    rw [sub_zero] at h1 h2
    show |(if x = 0 then -1 else -(x ^ 2)) - 0| < ε
    rw [if_neg hxne, sub_zero, abs_neg, abs_of_nonneg (sq_nonneg x), ← sq_abs x]
    nlinarith [abs_nonneg x, h1, h2]
  · intro ε hε
    refine ⟨min 1 ε, by positivity, fun x hx0 hx => ?_⟩
    have h1 : |x - 0| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have h2 : |x - 0| < ε := lt_of_lt_of_le hx (min_le_right _ _)
    rw [sub_zero] at h1 h2
    show |x ^ 2 - 0| < ε
    rw [sub_zero, abs_of_nonneg (sq_nonneg x), ← sq_abs x]
    nlinarith [abs_nonneg x, h1, h2]

/-! ## Problem 13: the squeeze theorem -/

theorem problem13 {f g h : ℝ → ℝ} {a l : ℝ} (hfg : ∀ x, f x ≤ g x) (hgh : ∀ x, g x ≤ h x)
    (hf : ApproachesLimit f a l) (hh : ApproachesLimit h a l) : ApproachesLimit g a l := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hh ε hε
  refine ⟨min δ₁ δ₂, by positivity, fun x hx0 hx => ?_⟩
  have e1 := h₁ x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := h₂ x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  rw [abs_lt] at e1 e2 ⊢
  exact ⟨by linarith [hfg x, e1.1], by linarith [hgh x, e2.2]⟩

/-! ## Problem 16 -/

theorem problem16_a {f : ℝ → ℝ} {a l : ℝ} (hf : ApproachesLimit f a l) :
    ApproachesLimit (fun x => |f x|) a (|l|) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) (hd x hx0 hx)

/-- The key estimate: `|max u v − max p q| ≤ max(|u−p|, |v−q|)`. -/
theorem abs_max_sub_max_le (u v p q : ℝ) : |max u v - max p q| ≤ max |u - p| |v - q| := by
  rw [abs_le]
  constructor
  · rcases max_cases p q with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [le_max_left u v, neg_abs_le (u - p), le_max_left |u - p| |v - q|]
    · linarith [le_max_right u v, neg_abs_le (v - q), le_max_right |u - p| |v - q|]
  · rcases max_cases u v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [le_max_left p q, le_abs_self (u - p), le_max_left |u - p| |v - q|]
    · linarith [le_max_right p q, le_abs_self (v - q), le_max_right |u - p| |v - q|]

theorem problem16_b_max {f g : ℝ → ℝ} {a l m : ℝ} (hf : ApproachesLimit f a l)
    (hg : ApproachesLimit g a m) :
    ApproachesLimit (fun x => max (f x) (g x)) a (max l m) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, by positivity, fun x hx0 hx => ?_⟩
  have e1 := h₁ x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  have e2 := h₂ x hx0 (lt_of_lt_of_le hx (min_le_right _ _))
  exact lt_of_le_of_lt (abs_max_sub_max_le _ _ _ _) (max_lt e1 e2)

/-! ## Problem 17: `1/x` has no limit at `0` -/

theorem problem17_a : ¬ ∃ l : ℝ, ApproachesLimit (fun x => 1 / x) 0 l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, hd⟩ := hl 1 one_pos
  -- pick `x` small enough that `1/x` exceeds `|l| + 1`
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) (|l| + 1))
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (le_max_left _ _ |>.trans' (by positivity)) hn
  set x := 1 / (n : ℝ) with hx
  have hxpos : 0 < x := by rw [hx]; positivity
  have hxδ : |x - 0| < δ := by
    rw [sub_zero, abs_of_pos hxpos, hx, div_lt_iff₀ hn0]
    have : 1 / δ < n := lt_of_le_of_lt (le_max_left _ _) hn
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hth := hd x (by rw [sub_zero, abs_of_pos hxpos]; exact hxpos) hxδ
  have : |(n : ℝ) - l| < 1 := by
    have he : (1 : ℝ) / x = (n : ℝ) := by rw [hx, one_div_one_div]
    simpa [he] using hth
  rw [abs_lt] at this
  have : (n : ℝ) < |l| + 1 := by linarith [this.2, le_abs_self l]
  have h2 : |l| + 1 < n := lt_of_le_of_lt (le_max_right _ _) hn
  linarith

/-! ## Problem 19: the Dirichlet function has no limit anywhere -/

open Classical in
noncomputable def dirichlet : ℝ → ℝ :=
  fun x => if (∃ q : ℚ, (q : ℝ) = x) then 1 else 0

theorem problem19 (a : ℝ) : ¬ ∃ l : ℝ, ApproachesLimit dirichlet a l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, hd⟩ := hl (1 / 4) (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ by linarith)
  have hqval : dirichlet (q : ℝ) = 1 := by
    simp only [dirichlet]; exact if_pos ⟨q, rfl⟩
  have hyval : dirichlet y = 0 := by
    simp only [dirichlet]; exact if_neg (by rintro ⟨r, hr⟩; exact hyirr ⟨r, hr⟩)
  have e1 := hd (q : ℝ) (by rw [abs_of_pos (by linarith)]; linarith) (by
    rw [abs_of_pos (by linarith)]; linarith)
  have e2 := hd y (by rw [abs_of_pos (by linarith)]; linarith) (by
    rw [abs_of_pos (by linarith)]; linarith)
  rw [hqval] at e1
  rw [hyval] at e2
  rw [abs_lt] at e1 e2
  linarith [e1.1, e1.2, e2.1, e2.2]

/-! ## Problem 21: bounded times vanishing -/

theorem problem21_b {g h : ℝ → ℝ} {a M : ℝ} (hg : ApproachesLimit g a 0)
    (hh : ∀ x, |h x| ≤ M) : ApproachesLimit (fun x => g x * h x) a 0 := by
  have hM : 0 ≤ M := le_trans (abs_nonneg (h a)) (hh a)
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hg (ε / (M + 1)) (by positivity)
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have e := hd x hx0 hx
  rw [sub_zero] at e ⊢
  rw [abs_mul]
  calc |g x| * |h x| ≤ |g x| * M := mul_le_mul_of_nonneg_left (hh x) (abs_nonneg _)
    _ ≤ (ε / (M + 1)) * M := mul_le_mul_of_nonneg_right e.le hM
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

theorem problem21_a {g : ℝ → ℝ} (hg : ApproachesLimit g 0 0) :
    ApproachesLimit (fun x => g x * Real.sin (1 / x)) 0 0 :=
  problem21_b hg (fun x => Real.abs_sin_le_one _)

/-! ## Problem 22 -/

theorem problem22 {f : ℝ → ℝ} (hf : ∃ l, ApproachesLimit f 0 l) {g : ℝ → ℝ}
    (hg : ¬ ∃ m, ApproachesLimit g 0 m) : ¬ ∃ k, ApproachesLimit (fun x => f x + g x) 0 k := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := hf
  refine hg ⟨k - l, ?_⟩
  have hcomb := theorem2_add hk (theorem2_mul (const_approaches (-1) 0) hl)
  have heq : ∀ x : ℝ, f x + g x + -1 * f x = g x := fun x => by ring
  simp only [heq] at hcomb
  simpa [sub_eq_add_neg] using hcomb

/-! ## Problems 25 and 26: variant definitions -/

/-- Problem 25(i): swapping the roles of the letters gives an equivalent
definition. -/
theorem problem25_i {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔
      ∀ δ > 0, ∃ ε > 0, ∀ x, 0 < |x - a| → |x - a| < ε → |f x - l| < δ :=
  Iff.rfl

/-- Problem 25(ii): `≤ δ` in the conclusion is equivalent. -/
theorem problem25_ii {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → |f x - l| ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x h1 h2 => (hd x h1 h2).le⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h (ε / 2) (by positivity)
    exact ⟨δ, hδ, fun x h1 h2 => lt_of_le_of_lt (hd x h1 h2) (by linarith)⟩

/-- Problem 26(a): quantifying `δ` before `ε` is *not* equivalent — the
condition becomes vacuous, since any `f` satisfies it with `ε` huge. -/
theorem problem26_a : ∃ f : ℝ → ℝ, ∃ a l : ℝ,
    (∀ δ > 0, ∃ ε > 0, ∀ x, 0 < |x - a| → |x - a| < δ → |f x - l| < ε) ∧
    ¬ ApproachesLimit f a l := by
  classical
  refine ⟨fun x => if x = 0 then 0 else 1, 0, 0, ?_, ?_⟩
  · intro δ hδ
    refine ⟨2, by norm_num, fun x hx0 hx => ?_⟩
    show |(if x = 0 then (0:ℝ) else 1) - 0| < 2
    by_cases h : x = 0 <;> simp only [h, if_pos, if_neg, not_false_eq_true] <;> norm_num
  · intro hc
    obtain ⟨δ, hδ, hd⟩ := hc (1 / 2) (by norm_num)
    have hne : δ / 2 ≠ 0 := by positivity
    have hth := hd (δ / 2) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
      (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
    have : |(1:ℝ) - 0| < 1 / 2 := by
      simpa only [if_neg hne] using hth
    norm_num at this

/-! ## Problems 29 and 30: one-sided limits -/

theorem problem29 {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔ (ApproachesAbove f a l ∧ ApproachesBelow f a l) := by
  constructor
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨δ, hδ, hd⟩ := h ε hε
      exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_pos h1]; exact h1)
        (by rw [abs_of_pos h1]; exact h2)⟩
    · obtain ⟨δ, hδ, hd⟩ := h ε hε
      exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)⟩
  · rintro ⟨hab, hbe⟩ ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := hab ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := hbe ε hε
    refine ⟨min δ₁ δ₂, by positivity, fun x hx0 hx => ?_⟩
    rcases lt_trichotomy x a with h | h | h
    · exact h₂ x (by linarith) (by
        rw [abs_of_neg (by linarith)] at hx; linarith [lt_of_lt_of_le hx (min_le_right δ₁ δ₂)])
    · rw [h, sub_self, abs_zero] at hx0; exact absurd hx0 (lt_irrefl 0)
    · exact h₁ x (by linarith) (by
        rw [abs_of_pos (by linarith)] at hx; linarith [lt_of_lt_of_le hx (min_le_left δ₁ δ₂)])

theorem problem30_i {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAbove f 0 l ↔ ApproachesBelow (fun x => f (-x)) 0 l := by
  constructor <;> intro h ε hε <;> obtain ⟨δ, hδ, hd⟩ := h ε hε <;>
    exact ⟨δ, hδ, fun x h1 h2 => by
      first
        | simpa using hd (-x) (by simpa using h1) (by simpa using h2)
        | simpa using hd (-x) (by simp; linarith) (by simp; linarith)⟩

/-! ## Problem 32–34: limits at infinity -/

theorem problem34 {f : ℝ → ℝ} {l : ℝ} (h : ApproachesAtTop f l) :
    ApproachesAbove (fun x => f (1 / x)) 0 l := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨1 / (max N 1), by positivity, fun x hx0 hx => ?_⟩
  show |f (1 / x) - l| < ε
  refine hN (1 / x) ?_
  rw [sub_zero] at hx0
  have hmax : (0:ℝ) < max N 1 := by positivity
  rw [sub_zero, lt_div_iff₀ hmax] at hx
  have : max N 1 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith
  linarith [le_max_left N 1]

/-- `1/x → 0` at `∞` (the one easy limit Spivak's hint to Problem 32 refers to). -/
theorem recip_atTop : ApproachesAtTop (fun x => 1 / x) 0 := by
  intro ε hε
  refine ⟨1 / ε, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hx0]
  rw [div_lt_iff₀ hε] at hx
  linarith

/-! ## Problems 37–38: infinite limits -/

theorem problem37_a : ApproachesInfinity (fun x => 1 / (x - 3) ^ 2) 3 := by
  intro N
  refine ⟨1 / (max N 1 + 1), by positivity, fun x hx0 hx => ?_⟩
  have hne : x - 3 ≠ 0 := fun hc => by rw [hc, abs_zero] at hx0; exact lt_irrefl 0 hx0
  have hsq : 0 < (x - 3) ^ 2 := by positivity
  rw [lt_div_iff₀ hsq]
  have hmax : (0:ℝ) < max N 1 + 1 := by positivity
  have habs : |x - 3| < 1 / (max N 1 + 1) := hx
  have : (x - 3) ^ 2 < (1 / (max N 1 + 1)) ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
  have hb : (1 / (max N 1 + 1)) ^ 2 ≤ 1 / (max N 1 + 1) := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hmax]
    nlinarith [le_max_right N 1]
  calc N * (x - 3) ^ 2 ≤ max N 1 * (x - 3) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hsq.le
    _ < max N 1 * (1 / (max N 1 + 1)) := by
        refine mul_lt_mul_of_pos_left (lt_of_lt_of_le this hb) ?_
        exact lt_of_lt_of_le one_pos (le_max_right _ _)
    _ < 1 := by rw [mul_one_div, div_lt_one hmax]; linarith

theorem problem38_b : ApproachesInfinityAbove (fun x => 1 / x) 0 := by
  intro N
  refine ⟨1 / (max N 1), by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  have hmax : (0:ℝ) < max N 1 := by positivity
  show N < 1 / x
  rw [lt_div_iff₀ hx0]
  rw [lt_div_iff₀ hmax] at hx
  nlinarith [le_max_left N 1, hx0, hx]

/-! ## Problem 41: the fallacious simplification

Spivak's "simpler proof" that `x² → a²` takes
`δ = min(√(a²+ε) − a, a − √(a²−ε))`, and then claims `|x−a| < δ` implies
`√(a²−ε) < x < √(a²+ε)`, hence `|x² − a²| < ε`.  These implications are all
valid (below, and `problem41_steps_valid` in `Chapter05Audit.lean`).  The fallacy is that
the argument uses the existence of the square roots `√(a² ± ε)`, which is proved
only in Chapter 7 (Theorem 7-8), from the Intermediate Value Theorem applied to the
continuous function `x²` — that is, from the very limit being proved. -/
theorem problem41 {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a ^ 2) {x : ℝ}
    (hx : |x - a| < min (Real.sqrt (a ^ 2 + ε) - a) (a - Real.sqrt (a ^ 2 - ε))) :
    Real.sqrt (a ^ 2 - ε) < x ∧ x < Real.sqrt (a ^ 2 + ε) := by
  rw [abs_lt] at hx
  refine ⟨?_, ?_⟩
  · have hm := min_le_right (Real.sqrt (a ^ 2 + ε) - a) (a - Real.sqrt (a ^ 2 - ε))
    linarith [hx.1]
  · have hm := min_le_left (Real.sqrt (a ^ 2 + ε) - a) (a - Real.sqrt (a ^ 2 - ε))
    linarith [hx.2]


end Chapter05
end Spivak
