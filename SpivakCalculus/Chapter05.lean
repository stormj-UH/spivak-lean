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

end Chapter05
end Spivak
