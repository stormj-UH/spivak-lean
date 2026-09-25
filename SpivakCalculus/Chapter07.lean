/-
# Spivak, *Calculus*, Chapter 7: Three Hard Theorems

The three theorems about continuous functions on a closed interval:

* **Theorem 1** (intermediate value): a continuous function changing sign on
  `[a,b]` has a zero inside.
* **Theorem 2** (boundedness): a continuous function on `[a,b]` is bounded above.
* **Theorem 3** (extreme value): it attains a maximum.

Spivak states them here and proves them in Chapter 8 from the least upper bound
property.  We do the same: each proof below is Spivak's, run off
`Real.exists_isLUB`, which is exactly his property P13.
-/
import SpivakCalculus.Chapter06

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter07

open Chapter06 Set

/-- Continuity on a closed interval, in Spivak's sense. -/
def ContinuousOnIcc (f : ℝ → ℝ) (a b : ℝ) : Prop := ∀ x ∈ Icc a b, ContinuousAtPoint f x

/-! ## Theorem 1: the intermediate value theorem -/

theorem theorem1 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x, x ∈ Ioo a b ∧ f x = 0 := by
  set A : Set ℝ := {x | x ∈ Icc a b ∧ f x < 0} with hA
  have haA : a ∈ A := ⟨⟨le_refl a, hab.le⟩, ha⟩
  have hne : A.Nonempty := ⟨a, haA⟩
  have hbdd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  obtain ⟨α, hub, hlub⟩ := Real.exists_isLUB hne hbdd
  have hαa : a ≤ α := hub haA
  have hαb : α ≤ b := hlub (fun x hx => hx.1.2)
  have hαmem : α ∈ Icc a b := ⟨hαa, hαb⟩
  have hc := hcont α hαmem
  -- `f α > 0` is impossible: then `α - δ` would be a smaller upper bound
  have hnotpos : ¬ (0 < f α) := by
    intro hpos
    obtain ⟨δ, hδ, hd⟩ := pos_nbhd hc hpos
    have hub' : α - δ ∈ upperBounds A := by
      intro x hx
      by_contra hcon
      push Not at hcon
      have hxα : x ≤ α := hub hx
      have : |x - α| < δ := by rw [abs_lt]; constructor <;> linarith
      exact absurd hx.2 (not_lt.mpr (hd x this).le)
    have := hlub hub'
    linarith
  -- `f α < 0` is impossible: then a point just to the right would be in `A`
  have hnotneg : ¬ (f α < 0) := by
    intro hneg
    obtain ⟨δ, hδ, hd⟩ := neg_nbhd hc hneg
    have hαltb : α < b := by
      rcases lt_or_eq_of_le hαb with h | h
      · exact h
      · rw [h] at hneg; linarith
    set x₀ := min (α + δ / 2) ((α + b) / 2) with hx₀
    have h1 : α < x₀ := by
      rw [hx₀]
      exact lt_min (by linarith) (by linarith)
    have h2 : x₀ < b := by
      rw [hx₀]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h3 : |x₀ - α| < δ := by
      rw [abs_of_pos (by linarith)]
      have : x₀ ≤ α + δ / 2 := by rw [hx₀]; exact min_le_left _ _
      linarith
    have : x₀ ∈ A := ⟨⟨by linarith, h2.le⟩, hd x₀ h3⟩
    have := hub this
    linarith
  have hfα : f α = 0 := le_antisymm (not_lt.mp hnotpos) (not_lt.mp hnotneg)
  refine ⟨α, ⟨?_, ?_⟩, hfα⟩
  · rcases lt_or_eq_of_le hαa with h | h
    · exact h
    · rw [← h] at hfα; linarith
  · rcases lt_or_eq_of_le hαb with h | h
    · exact h
    · rw [h] at hfα; linarith

/-- The general intermediate value theorem: a continuous function takes every
value between `f a` and `f b`. -/
theorem theorem1_general {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOnIcc f a b) (hc : f a < c ∧ c < f b) :
    ∃ x, x ∈ Ioo a b ∧ f x = c := by
  obtain ⟨x, hx, hfx⟩ := theorem1 (f := fun x => f x - c) hab
    (fun y hy => by
      have h := theorem1_add (hcont y hy) (const_continuous (-c) y)
      simpa only [sub_eq_add_neg] using h)
    (by simpa using hc.1) (by simpa using hc.2)
  exact ⟨x, hx, by linarith [hfx]⟩

/-! ## Theorem 2: a continuous function on `[a,b]` is bounded above -/

theorem theorem2 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ M, ∀ x ∈ Icc a b, f x ≤ M := by
  set A : Set ℝ := {x | x ∈ Icc a b ∧ ∃ M, ∀ y ∈ Icc a x, f y ≤ M} with hA
  have haA : a ∈ A := ⟨⟨le_refl a, hab⟩, f a, fun y hy => by
    have : y = a := le_antisymm hy.2 hy.1
    rw [this]⟩
  have hne : A.Nonempty := ⟨a, haA⟩
  have hbdd : BddAbove A := ⟨b, fun x hx => hx.1.2⟩
  obtain ⟨α, hub, hlub⟩ := Real.exists_isLUB hne hbdd
  have hαa : a ≤ α := hub haA
  have hαb : α ≤ b := hlub (fun x hx => hx.1.2)
  have hc := hcont α ⟨hαa, hαb⟩
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  -- there is a point of `A` within `δ` of `α`
  obtain ⟨x₀, hx₀A, hx₀⟩ : ∃ x₀ ∈ A, α - δ < x₀ := by
    by_contra hcon
    push Not at hcon
    have : α - δ ∈ upperBounds A := fun x hx => hcon x hx
    have := hlub this
    linarith
  obtain ⟨M₀, hM₀⟩ := hx₀A.2
  -- `f` is bounded on `[a, min b (α + δ/2)]`
  set β := min b (α + δ / 2) with hβ
  have hbound : ∀ y ∈ Icc a β, f y ≤ max M₀ (|f α| + 1) := by
    intro y hy
    rcases le_or_gt y x₀ with h | h
    · exact le_trans (hM₀ y ⟨hy.1, h⟩) (le_max_left _ _)
    · have hyα : |y - α| < δ := by
        rw [abs_lt]
        constructor
        · linarith [hx₀A.1.1, hx₀]
        · have : y ≤ α + δ / 2 := le_trans hy.2 (by rw [hβ]; exact min_le_right _ _)
          linarith
      have := hd y hyα
      rw [abs_lt] at this
      have : f y < f α + 1 := by linarith [this.2]
      have hfa : f α ≤ |f α| := le_abs_self _
      linarith [le_max_right M₀ (|f α| + 1)]
  -- hence `β ∈ A`, so `α = b` and the bound holds on all of `[a,b]`
  have hβmem : β ∈ A := ⟨⟨le_trans hαa (by rw [hβ]; exact le_min hαb (by linarith)),
    by rw [hβ]; exact min_le_left _ _⟩, _, hbound⟩
  have hβα : β ≤ α := hub hβmem
  have hαeqb : α = b := by
    by_contra hcon
    have hlt : α < b := lt_of_le_of_ne hαb hcon
    have : α < β := by
      rw [hβ]
      exact lt_min hlt (by linarith)
    linarith
  refine ⟨max M₀ (|f α| + 1), fun y hy => hbound y ⟨hy.1, ?_⟩⟩
  rw [hβ, hαeqb] at *
  exact le_min hy.2 (by linarith [hy.2])

/-! ## Theorem 3: the extreme value theorem -/

theorem theorem3 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ y ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f y := by
  obtain ⟨M₀, hM₀⟩ := theorem2 hab hcont
  set S : Set ℝ := f '' Icc a b with hS
  have hne : S.Nonempty := ⟨f a, a, ⟨le_refl a, hab⟩, rfl⟩
  have hbdd : BddAbove S := ⟨M₀, by rintro _ ⟨x, hx, rfl⟩; exact hM₀ x hx⟩
  obtain ⟨M, hub, hlub⟩ := Real.exists_isLUB hne hbdd
  by_cases hattained : ∃ y ∈ Icc a b, f y = M
  · obtain ⟨y, hy, hfy⟩ := hattained
    exact ⟨y, hy, fun x hx => by rw [hfy]; exact hub ⟨x, hx, rfl⟩⟩
  · exfalso
    push Not at hattained
    have hlt : ∀ x ∈ Icc a b, f x < M := fun x hx =>
      lt_of_le_of_ne (hub ⟨x, hx, rfl⟩) (hattained x hx)
    -- `g = 1/(M - f)` is continuous on `[a,b]`, hence bounded, which bounds `f`
    -- away from `M` and contradicts `M` being the least upper bound.
    set g : ℝ → ℝ := fun x => 1 / (M - f x) with hg
    have hgcont : ContinuousOnIcc g a b := by
      intro x hx
      have h1 : ContinuousAtPoint (fun t => M - f t) x := by
        have := theorem1_add (const_continuous M x)
          (theorem1_mul (const_continuous (-1) x) (hcont x hx))
        simpa [sub_eq_add_neg] using this
      have h2 : (fun t => M - f t) x ≠ 0 := by
        simp only []
        have := hlt x hx
        intro hc; linarith
      have := theorem1_div (const_continuous 1 x) h1 h2
      simpa [hg] using this
    obtain ⟨K, hK⟩ := theorem2 hab hgcont
    have hKpos : 0 < K := by
      have := hK a ⟨le_refl a, hab⟩
      have h1 : 0 < M - f a := by linarith [hlt a ⟨le_refl a, hab⟩]
      have : 0 < g a := by rw [hg]; positivity
      linarith
    have hbnd : ∀ x ∈ Icc a b, f x ≤ M - 1 / K := by
      intro x hx
      have h1 : 0 < M - f x := by linarith [hlt x hx]
      have h2 : 1 / (M - f x) ≤ K := hK x hx
      rw [div_le_iff₀ h1] at h2
      have h3 : 1 / K ≤ M - f x := by
        rw [div_le_iff₀ hKpos]
        nlinarith [h2]
      linarith
    have := hlub (fun z hz => by obtain ⟨x, hx, rfl⟩ := hz; exact hbnd x hx)
    have hKinv : 0 < 1 / K := by positivity
    linarith

/-! ## Helpers -/

theorem neg_continuousOnIcc {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOnIcc f a b) :
    ContinuousOnIcc (fun t => -f t) a b := by
  intro y hy
  have hc := theorem1_mul (const_continuous (-1) y) (hcont y hy)
  have he : (fun t => (-1 : ℝ) * f t) = fun t => -f t := by funext t; ring
  rwa [he] at hc

theorem sub_continuousOnIcc {f g : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOnIcc f a b)
    (hg : ContinuousOnIcc g a b) : ContinuousOnIcc (fun t => f t - g t) a b := by
  intro y hy
  have hc := theorem1_add (hf y hy) (theorem1_mul (const_continuous (-1) y) (hg y hy))
  have he : (fun t => f t + (-1 : ℝ) * g t) = fun t => f t - g t := by funext t; ring
  rwa [he] at hc

/-! ## Theorems 4–7: the easy consequences (page 122) -/

/-- **Theorem 4**: if `f(a) < c < f(b)` then `f` takes the value `c`. -/
theorem theorem4 {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hcont : ContinuousOnIcc f a b)
    (h : f a < c ∧ c < f b) : ∃ x, x ∈ Ioo a b ∧ f x = c := theorem1_general hab hcont h

/-- **Theorem 5**: the same with the inequalities reversed. -/
theorem theorem5 {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hcont : ContinuousOnIcc f a b)
    (h : f b < c ∧ c < f a) : ∃ x, x ∈ Ioo a b ∧ f x = c := by
  obtain ⟨x, hx, hfx⟩ := theorem1_general (f := fun t => -f t) (c := -c) hab
    (neg_continuousOnIcc hcont) ⟨by linarith [h.2], by linarith [h.1]⟩
  exact ⟨x, hx, by linarith [hfx]⟩

/-- **Theorem 6**: a continuous function on `[a,b]` is bounded below. -/
theorem theorem6 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ N, ∀ x ∈ Icc a b, N ≤ f x := by
  obtain ⟨M, hM⟩ := theorem2 hab (neg_continuousOnIcc hcont)
  exact ⟨-M, fun x hx => by linarith [hM x hx]⟩

/-- Theorems 2 and 6 together: `|f|` is bounded on `[a,b]`. -/
theorem abs_bounded {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ N, ∀ x ∈ Icc a b, |f x| ≤ N := by
  obtain ⟨M, hM⟩ := theorem2 hab hcont
  obtain ⟨N, hN⟩ := theorem6 hab hcont
  refine ⟨max |M| |N|, fun x hx => ?_⟩
  rw [abs_le]
  exact ⟨by linarith [hN x hx, neg_abs_le N, le_max_right |M| |N|],
    by linarith [hM x hx, le_abs_self M, le_max_left |M| |N|]⟩

/-- **Theorem 7**: a continuous function on `[a,b]` attains a minimum. -/
theorem theorem7 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIcc f a b) :
    ∃ y ∈ Icc a b, ∀ x ∈ Icc a b, f y ≤ f x := by
  obtain ⟨y, hy, hmax⟩ := theorem3 hab (neg_continuousOnIcc hcont)
  exact ⟨y, hy, fun x hx => by linarith [hmax x hx]⟩

/-! ## Theorem 8: every positive number has a square root -/

theorem theorem8 {α : ℝ} (hα : 0 < α) : ∃ x, 0 < x ∧ x ^ 2 = α := by
  set b := max α 1 with hb
  have hb1 : 1 ≤ b := le_max_right _ _
  have hbα : α ≤ b := le_max_left _ _
  have hcont : ContinuousOnIcc (fun t => t ^ 2) 0 (b + 1) := fun y _ => pow_continuous y 2
  obtain ⟨x, hx, hfx⟩ := theorem1_general (f := fun t => t ^ 2) (c := α) (by linarith) hcont
    ⟨by nlinarith, by nlinarith⟩
  exact ⟨x, hx.1, hfx⟩

/-! ## Theorem 9: an odd-degree equation has a root -/

/-- Polynomials are continuous. -/
theorem poly_continuous (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    ContinuousAtPoint (fun t => ∑ k ∈ Finset.range n, a k * t ^ k) x := by
  induction n with
  | zero => simpa using const_continuous 0 x
  | succ m ih =>
    have h := theorem1_add ih (theorem1_mul (const_continuous (a m) x) (pow_continuous x m))
    simpa [Finset.sum_range_succ] using h

/-- The tail of a monic polynomial is dominated once `|x|` exceeds the sum of
the absolute values of the other coefficients. -/
theorem tail_bound (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 1 ≤ R) {x : ℝ}
    (hx : |x| = R) :
    |∑ k ∈ Finset.range n, a k * x ^ k| ≤ (∑ k ∈ Finset.range n, |a k|) * R ^ (n - 1) := by
  calc |∑ k ∈ Finset.range n, a k * x ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, |a k| * R ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_pow, hx]
    _ ≤ ∑ k ∈ Finset.range n, |a k| * R ^ (n - 1) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR ?_) (abs_nonneg _)
        exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    _ = (∑ k ∈ Finset.range n, |a k|) * R ^ (n - 1) := by rw [← Finset.sum_mul]

theorem theorem9 {n : ℕ} (hn : Odd n) (a : ℕ → ℝ) :
    ∃ x : ℝ, x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k = 0 := by
  have hn1 : 1 ≤ n := hn.pos
  set S := ∑ k ∈ Finset.range n, |a k| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  set R := S + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hR0 : 0 < R := by linarith
  set f : ℝ → ℝ := fun t => t ^ n + ∑ k ∈ Finset.range n, a k * t ^ k with hf
  have hcont : ContinuousOnIcc f (-R) R := fun y _ => by
    have h := theorem1_add (pow_continuous y n) (poly_continuous a n y)
    simpa [hf] using h
  have hpowR : R ^ n = R * R ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hdom : S * R ^ (n - 1) < R ^ n := by
    have hp : (0:ℝ) < R ^ (n - 1) := by positivity
    rw [hpowR]; nlinarith
  have hposR : 0 < f R := by
    have hb := tail_bound a hn1 hR1 (x := R) (abs_of_pos hR0)
    have hl := neg_abs_le (∑ k ∈ Finset.range n, a k * R ^ k)
    simp only [hf]
    linarith
  have hnegR : f (-R) < 0 := by
    have habs : |(-R)| = R := by rw [abs_neg, abs_of_pos hR0]
    have hb := tail_bound a hn1 hR1 habs
    have hu : ∑ k ∈ Finset.range n, a k * (-R) ^ k ≤ S * R ^ (n - 1) :=
      le_trans (le_abs_self _) hb
    have hpow : (-R) ^ n = -(R ^ n) := hn.neg_pow R
    simp only [hf, hpow]
    linarith
  obtain ⟨x, _, hfx⟩ := theorem1 (f := f) (by linarith) hcont hnegR hposR
  exact ⟨x, hfx⟩

/-! ## Theorems 10 and 11: even-degree equations -/

/-- The key estimate: for `|x| ≥ 1`, `f(x) ≥ |x|^{n−1}(|x| − S)` when `n` is even,
where `S` is the sum of the absolute values of the lower coefficients. -/
theorem even_poly_lower {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) (a : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ |x|)
    (hS : ∑ k ∈ Finset.range n, |a k| ≤ |x|) :
    |x| - ∑ k ∈ Finset.range n, |a k| ≤ x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k := by
  set S := ∑ k ∈ Finset.range n, |a k|
  have hb := tail_bound a hn1 hx (x := x) rfl
  have hl := neg_abs_le (∑ k ∈ Finset.range n, a k * x ^ k)
  have hxn : x ^ n = |x| * |x| ^ (n - 1) := by
    rw [← hn.pow_abs, ← pow_succ']; congr 1; omega
  have hp1 : 1 ≤ |x| ^ (n - 1) := one_le_pow₀ hx
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  -- `x^n − S|x|^{n−1} = |x|^{n−1}(|x| − S) ≥ |x| − S`, as `|x| − S ≥ 0`
  nlinarith [mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr hS)]

/-- **Theorem 10**: an even-degree monic polynomial takes a minimum value. -/
theorem theorem10 {n : ℕ} (hn : Even n) (a : ℕ → ℝ) :
    ∃ y : ℝ, ∀ x : ℝ, y ^ n + ∑ k ∈ Finset.range n, a k * y ^ k ≤
      x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k := by
  set f : ℝ → ℝ := fun t => t ^ n + ∑ k ∈ Finset.range n, a k * t ^ k with hf
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨0, fun x => by simp⟩
  set S := ∑ k ∈ Finset.range n, |a k|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  set b := S + 1 + |f 0| with hb
  have hb1 : 1 ≤ b := by rw [hb]; linarith [abs_nonneg (f 0)]
  -- outside `[−b, b]`, `f(x) ≥ f(0)`
  have hout : ∀ x, b ≤ |x| → f 0 ≤ f x := by
    intro x hx
    have := even_poly_lower hn hn0 a (le_trans hb1 hx)
      (le_trans (by rw [hb]; linarith [abs_nonneg (f 0)]) hx)
    have : f 0 ≤ |f 0| := le_abs_self _
    simp only [hf] at *
    linarith
  have hcont : ContinuousOnIcc f (-b) b := fun y _ => by
    have h := theorem1_add (pow_continuous y n) (poly_continuous a n y)
    simpa [hf] using h
  obtain ⟨y, hy, hmin⟩ := theorem7 (by linarith) hcont
  refine ⟨y, fun x => ?_⟩
  show f y ≤ f x
  by_cases hx : |x| ≤ b
  · exact hmin x (abs_le.mp hx)
  · exact le_trans (hmin 0 ⟨by linarith, by linarith⟩) (hout x (le_of_lt (not_le.mp hx)))

/-- **Theorem 11**: for even `n` there is an `m` such that `f(x) = c` is solvable
exactly when `c ≥ m`. -/
theorem theorem11 {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (a : ℕ → ℝ) :
    ∃ m : ℝ, ∀ c : ℝ, (∃ x, x ^ n + ∑ k ∈ Finset.range n, a k * x ^ k = c) ↔ m ≤ c := by
  set f : ℝ → ℝ := fun t => t ^ n + ∑ k ∈ Finset.range n, a k * t ^ k with hf
  obtain ⟨y, hy⟩ := theorem10 hn a
  refine ⟨f y, fun c => ⟨fun ⟨x, hx⟩ => hx ▸ hy x, fun hc => ?_⟩⟩
  rcases eq_or_lt_of_le hc with h | h
  · exact ⟨y, h⟩
  set S := ∑ k ∈ Finset.range n, |a k|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  set b := max (y + 1) (S + |c| + 1) with hb
  have hby : y < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbig : c < f b := by
    have hbS : S + |c| + 1 ≤ |b| := by
      have hb0 : 0 ≤ b := by linarith [le_max_right (y + 1) (S + |c| + 1), abs_nonneg c]
      rw [abs_of_nonneg hb0]
      exact le_max_right _ _
    have hb1 : 1 ≤ |b| := by linarith [abs_nonneg c]
    have := even_poly_lower hn (Nat.one_le_iff_ne_zero.mpr hn0) a hb1 (by linarith [abs_nonneg c])
    simp only [hf]
    linarith [le_abs_self c]
  have hcont : ContinuousOnIcc f y b := fun z _ => by
    have h := theorem1_add (pow_continuous z n) (poly_continuous a n z)
    simpa [hf] using h
  obtain ⟨x, -, hx⟩ := theorem4 hby hcont ⟨h, hbig⟩
  exact ⟨x, hx⟩

/-! ## Problems -/

/-- Problem 5: a continuous function on `[a,b]` all of whose values are
rational is constant, because otherwise the intermediate value theorem would
force it to take an irrational value. -/
theorem problem5 {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOnIcc f a b)
    (hrat : ∀ x ∈ Icc a b, ∃ q : ℚ, f x = (q : ℝ)) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  by_contra hne
  have hax : a < x := by
    rcases lt_or_eq_of_le hx.1 with h | h
    · exact h
    · exact absurd (by rw [← h]) hne
  have hsub : ContinuousOnIcc f a x := fun y hy => hcont y ⟨hy.1, le_trans hy.2 hx.2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn h
    obtain ⟨z, hz, hfz⟩ := theorem5 (a := a) (b := x) (c := y) hax hsub ⟨hy1, hy2⟩
    obtain ⟨q, hq⟩ := hrat z ⟨hz.1.le, le_trans hz.2.le hx.2⟩
    exact hyirr ⟨q, by rw [← hq, hfz]⟩
  · obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn h
    obtain ⟨z, hz, hfz⟩ := theorem4 (a := a) (b := x) (c := y) hax hsub ⟨hy1, hy2⟩
    obtain ⟨q, hq⟩ := hrat z ⟨hz.1.le, le_trans hz.2.le hx.2⟩
    exact hyirr ⟨q, by rw [← hq, hfz]⟩

/-- Problem 10: if `f(a) < g(a)` and `g(b) < f(b)` then `f` and `g` cross. -/
theorem problem10 {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOnIcc f a b) (hg : ContinuousOnIcc g a b)
    (h1 : f a < g a) (h2 : g b < f b) : ∃ x ∈ Icc a b, f x = g x := by
  obtain ⟨x, hx, hfx⟩ := theorem1 (f := fun t => f t - g t) hab (sub_continuousOnIcc hf hg)
    (by linarith) (by linarith)
  exact ⟨x, ⟨hx.1.le, hx.2.le⟩, by linarith [hfx]⟩

/-- Problem 11: a continuous map of `[0,1]` into itself has a fixed point. -/
theorem problem11 {f : ℝ → ℝ} (hcont : ContinuousOnIcc f 0 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (0:ℝ) 1, f x = x := by
  by_cases h0 : f 0 = 0
  · exact ⟨0, ⟨le_refl 0, zero_le_one⟩, h0⟩
  by_cases h1 : f 1 = 1
  · exact ⟨1, ⟨zero_le_one, le_refl 1⟩, h1⟩
  have hf0 : 0 < f 0 := lt_of_le_of_ne (hmaps 0 ⟨le_refl 0, zero_le_one⟩).1 (Ne.symm h0)
  have hf1 : f 1 < 1 := lt_of_le_of_ne (hmaps 1 ⟨zero_le_one, le_refl 1⟩).2 h1
  have hid : ContinuousOnIcc (fun t : ℝ => t) 0 1 := fun y _ => id_continuous y
  obtain ⟨x, hx, hfx⟩ := theorem1 (f := fun t => t - f t) one_pos
    (sub_continuousOnIcc hid hcont) (by linarith) (by linarith)
  exact ⟨x, ⟨hx.1.le, hx.2.le⟩, by linarith [hfx]⟩

/-- Problem 14(a): `|c·f| ≤ |c|·M` whenever `M` bounds `|f|`. -/
theorem problem14_a {f : ℝ → ℝ} {c M : ℝ} (hM : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |c * f x| ≤ |c| * M := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)

/-- Problem 19(a), the telescoping identity the proof rests on: the `n`
differences `f(k/n + 1/n) − f(k/n)` sum to `f(1) − f(0) = 0`, so they cannot
all have the same strict sign. -/
theorem problem19_aux {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (hends : f 0 = f 1) :
    ∑ k ∈ Finset.range n, (f ((k : ℝ) / n + 1 / n) - f ((k : ℝ) / n)) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f ((k : ℝ) / n + 1 / n) - f ((k : ℝ) / n))
      = f ((m : ℝ) / n) - f ((0 : ℝ) / n) := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih,
        show ((j : ℝ) / n + 1 / n) = ((j : ℕ) + 1 : ℝ) / n by ring]
      push_cast
      ring
  rw [htel n, show ((n : ℝ) / n) = 1 by field_simp,
    show ((0 : ℝ) / n) = 0 by simp, hends, sub_self]


end Chapter07
end Spivak
