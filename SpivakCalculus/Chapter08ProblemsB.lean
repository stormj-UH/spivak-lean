/-
# Spivak, *Calculus*, Chapter 8: the remaining problems

This file completes the problems of Chapter 8 (and of its Appendix on uniform
continuity) not treated in `Chapter08Problems.lean`:

* Problem 1(iii), (vii): suprema and infima of two more sets;
* Problem 3(a): a second smallest zero need not exist;
* Problem 4(b): a maximal interval on which `f(a) < f < f(b)`;
* Problem 11(b)–(d): the method of exhaustion for the area of a circle;
* Problems 15, 16: bisection proofs of Theorems 7-1 and 7-2 (via a general
  bisection principle built on the Nested Interval Theorem, Problem 14(a));
* Problems 18, 19: almost upper/lower bounds, `lim sup` and `lim inf` of a set;
* Appendix Problems 1(a) (the remaining exponents), 1(c), 3.
-/
import SpivakCalculus.Chapter08Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter08

open Set Chapter05 Chapter06 Chapter07 Real

/-! ## Problem 1(iii), (vii) -/

/-- Problem 1(iii): `{x : x = 0 or √x = 1/n}` has greatest element `1` and least
element `0`. -/
theorem problem1_iii :
    IsGreatest {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n} 1 ∧
      IsLeast {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n} 0 := by
  have key : ∀ x : ℝ, ∀ n : ℕ, 0 < n → √x = 1 / n → 0 < x ∧ x ≤ 1 := by
    intro x n hn h
    have hs : 0 < √x := by rw [h]; positivity
    have hx : 0 < x := Real.sqrt_pos.mp hs
    have h1 : √x ≤ 1 := by
      rw [h, div_le_one (by positivity)]; exact_mod_cast hn
    refine ⟨hx, ?_⟩
    have := Real.sq_sqrt hx.le
    nlinarith [Real.sqrt_nonneg x]
  refine ⟨⟨Or.inr ⟨1, one_pos, by simp⟩, ?_⟩, ⟨Or.inl rfl, ?_⟩⟩
  · rintro x (rfl | ⟨n, hn, h⟩)
    · norm_num
    · exact (key x n hn h).2
  · rintro x (rfl | ⟨n, hn, h⟩)
    · exact le_rfl
    · exact (key x n hn h).1.le

/-- Problem 1(vii): `{x : x < 0 and x² + x − 1 < 0}` is the interval
`((−1 − √5)/2, 0)`: its supremum `0` and infimum `(−1 − √5)/2` are not attained. -/
theorem problem1_vii :
    {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} = Ioo ((-1 - √5) / 2) 0 ∧
      IsLUB {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} 0 ∧
      IsGLB {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} ((-1 - √5) / 2) ∧
      (0:ℝ) ∉ {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} ∧
      (-1 - √5) / 2 ∉ {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} := by
  have h5 : 1 < √5 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have heq : {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} = Ioo ((-1 - √5) / 2) 0 := by
    ext x
    have hvi := congrArg (x ∈ ·) problem1_vi
    simp only [mem_setOf_eq, mem_Ioo, eq_iff_iff] at hvi ⊢
    rw [hvi]
    constructor
    · rintro ⟨h0, h1, _⟩; exact ⟨h1, h0⟩
    · rintro ⟨h1, h0⟩; exact ⟨h0, h1, by linarith⟩
  have hlt : (-1 - √5) / 2 < 0 := by linarith
  rw [heq]
  exact ⟨rfl, isLUB_Ioo hlt, isGLB_Ioo hlt, fun h => lt_irrefl _ h.2, fun h => lt_irrefl _ h.1⟩

/-! ## Problem 3(a): no second smallest zero, in general -/

/-- The function `x` for `x ≤ 0`, `0` on `[0, 1]`, `x − 1` for `x ≥ 1`. -/
noncomputable def f3a (x : ℝ) : ℝ := max (min x 0) (x - 1)

/-- Problem 3(a): there need not be a second smallest zero: `f3a` is continuous on
`[−1, 2]`, `f3a(−1) < 0 < f3a(2)`, its smallest zero is `0`, but there is no
smallest zero `> 0` (the zeros form `[0, 1]`). -/
theorem problem3_a_no_second :
    ContinuousOnIcc f3a (-1) 2 ∧ f3a (-1) < 0 ∧ 0 < f3a 2 ∧ f3a 0 = 0 ∧
      (∀ w ∈ Icc (-1:ℝ) 2, f3a w = 0 → 0 ≤ w) ∧
      ¬ ∃ z ∈ Icc (-1:ℝ) 2, f3a z = 0 ∧ 0 < z ∧ ∀ w ∈ Icc (-1:ℝ) 2, f3a w = 0 → 0 < w → z ≤ w := by
  have hzero : ∀ w, f3a w = 0 ↔ 0 ≤ w ∧ w ≤ 1 := by
    intro w; unfold f3a
    constructor
    · intro h
      by_contra hc
      rcases not_and_or.mp hc with h1 | h1 <;> push_neg at h1
      · rw [min_eq_left h1.le, max_eq_left (by linarith)] at h; linarith
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)] at h; linarith
    · rintro ⟨h0, h1⟩
      rw [min_eq_right h0, max_eq_left (by linarith)]
  refine ⟨fun x _ => Bridge.of_continuousAt (by unfold f3a; fun_prop), by norm_num [f3a],
    by norm_num [f3a], by norm_num [f3a], fun w _ hw => ((hzero w).mp hw).1, ?_⟩
  rintro ⟨z, hz, hfz, hz0, hmin⟩
  have hz1 := ((hzero z).mp hfz).2
  have := hmin (z / 2) ⟨by linarith, by linarith⟩ ((hzero _).mpr ⟨by linarith, by linarith⟩)
    (by linarith)
  linarith

/-! ## Problem 4(b) -/

/-- Problem 4(b): if `f` is continuous on `[a, b]` and `f(a) < f(b)`, there are
`a ≤ c < d ≤ b` with `f(c) = f(a)`, `f(d) = f(b)` and `f(a) < f(x) < f(b)` on
`(c, d)`. -/
theorem problem4_b {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b)
    (hlt : f a < f b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ f c = f a ∧ f d = f b ∧
      ∀ x ∈ Ioo c d, f a < f x ∧ f x < f b := by
  -- `d`: the smallest point with `f = f(b)`
  obtain ⟨d, hd, hfd, hdmin⟩ := smallest_zero (f := fun x => f x - f b)
    (sub_continuousOnIcc hc (fun x _ => const_continuous _ x)) ⟨b, ⟨hab, le_rfl⟩, sub_self _⟩
  simp only [sub_eq_zero] at hfd hdmin
  -- `c`: the largest point of `[a, d]` with `f = f(a)`
  obtain ⟨c, hc', hfc, hcmax⟩ := largest_zero (f := fun x => f x - f a) (a := a) (b := d)
    (fun x hx => sub_continuousOnIcc hc (fun x _ => const_continuous _ x) x ⟨hx.1, hx.2.trans hd.2⟩)
    ⟨a, ⟨le_rfl, hd.1⟩, sub_self _⟩
  simp only [sub_eq_zero] at hfc hcmax
  have hcd : c < d := lt_of_le_of_ne hc'.2 (fun h => by rw [h, hfd] at hfc; linarith)
  refine ⟨c, d, hc'.1, hcd, hd.2, hfc, hfd, fun x hx => ?_⟩
  have hxI : x ∈ Icc a b := ⟨by linarith [hc'.1, hx.1], by linarith [hd.2, hx.2]⟩
  have hsub : ∀ u v, a ≤ u → v ≤ b → ContinuousOnIcc f u v :=
    fun u v hu hv y hy => hc y ⟨hu.trans hy.1, hy.2.trans hv⟩
  constructor
  · by_contra hle; push_neg at hle
    rcases lt_or_eq_of_le hle with hlt' | heq
    · -- `f` climbs from below `f(a)` at `x` to `f(b)` at `d`: another point with `f = f(a)`
      obtain ⟨y, hy, hfy⟩ := theorem4 hx.2 (hsub x d hxI.1 hd.2) ⟨hlt', by rw [hfd]; exact hlt⟩
      have := hcmax y ⟨by linarith [hc'.1, hx.1, hy.1], hy.2.le⟩ hfy
      linarith [hx.1, hy.1]
    · have := hcmax x ⟨hxI.1, hx.2.le⟩ heq
      linarith [hx.1]
  · by_contra hle; push_neg at hle
    rcases lt_or_eq_of_le hle with hlt' | heq
    · obtain ⟨y, hy, hfy⟩ := theorem4 hx.1 (hsub c x hc'.1 hxI.2) ⟨by rw [hfc]; exact hlt, hlt'⟩
      have := hdmin y ⟨by linarith [hc'.1, hy.1], by linarith [hy.2, hxI.2]⟩ hfy
      linarith [hy.2, hx.2]
    · have := hdmin x hxI heq.symm
      linarith [hx.2]

/-! ## Problems 15 and 16: bisection arguments -/

/-- The **bisection principle**: if a property of intervals `[c, d] ⊆ [a, b]`
holds for `[c, d]` whenever it holds for both halves, and holds for all short
intervals around each point, then it holds for `[a, b]`.  The proof bisects
repeatedly, keeping a half on which the property fails, and applies the Nested
Interval Theorem (Problem 14(a)). -/
theorem bisection {P : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (hsplit : ∀ c d, a ≤ c → c ≤ d → d ≤ b → P c ((c + d) / 2) → P ((c + d) / 2) d → P c d)
    (hloc : ∀ x ∈ Icc a b, ∃ δ > 0, ∀ c d, a ≤ c → c ≤ x → x ≤ d → d ≤ b → d - c < δ → P c d) :
    P a b := by
  classical
  by_contra hP
  let step : ℝ × ℝ → ℝ × ℝ := fun p =>
    if P p.1 ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)
  let I : ℕ → ℝ × ℝ := fun n => step^[n] (a, b)
  have hI : ∀ n, I (n + 1) = step (I n) := fun n => Function.iterate_succ_apply' step n (a, b)
  have inv : ∀ n, a ≤ (I n).1 ∧ (I n).1 ≤ (I n).2 ∧ (I n).2 ≤ b ∧
      (I n).2 - (I n).1 = (b - a) / 2 ^ n ∧ ¬ P (I n).1 (I n).2 := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hab, le_rfl, by simp [I], hP⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      rw [hI]
      simp only [step]
      split_ifs with hp
      · refine ⟨by linarith, by linarith, h3, by rw [pow_succ, ← div_div, ← h4]; ring, fun hq => h5 ?_⟩
        exact hsplit _ _ h1 h2 h3 hp hq
      · refine ⟨h1, by linarith, by linarith, by rw [pow_succ, ← div_div, ← h4]; ring, hp⟩
  have hmono1 : ∀ n, (I n).1 ≤ (I (n + 1)).1 := by
    intro n; rw [hI]; simp only [step]; split_ifs <;> simp <;> linarith [(inv n).2.1]
  have hmono2 : ∀ n, (I (n + 1)).2 ≤ (I n).2 := by
    intro n; rw [hI]; simp only [step]; split_ifs <;> simp <;> linarith [(inv n).2.1]
  obtain ⟨x, hx⟩ := problem14_a (a := fun n => (I n).1) (b := fun n => (I n).2)
    (fun n => (inv n).2.1) hmono1 hmono2
  have hxab : x ∈ Icc a b := ⟨(inv 0).1.trans (hx 0).1, (hx 0).2.trans (inv 0).2.2.1⟩
  obtain ⟨δ, hδ, hd⟩ := hloc x hxab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hlen : (b - a) / 2 ^ n < δ := by
    have h2n : (n:ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv n
  exact h5 (hd _ _ h1 (hx n).1 (hx n).2 h3 (by rw [h4]; exact hlen))

/-- Problem 15: Theorem 7-1 (the Intermediate Value Theorem) by bisection. -/
theorem problem15 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Icc a b, f x = 0 := by
  -- the property: "if `f(c) < 0 ≤ f(d)` then `f` has a zero in `[c, d]`"
  have := bisection (P := fun c d => f c < 0 → 0 ≤ f d → ∃ x ∈ Icc c d, f x = 0) hab
    (fun c d hac hcd hdb h1 h2 hfc hfd => by
      by_cases hm : 0 ≤ f ((c + d) / 2)
      · obtain ⟨x, hx, hfx⟩ := h1 hfc hm
        exact ⟨x, ⟨hx.1, by linarith [hx.2]⟩, hfx⟩
      · push_neg at hm
        obtain ⟨x, hx, hfx⟩ := h2 hm hfd
        exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, hfx⟩)
    (fun x hx => by
      rcases lt_trichotomy (f x) 0 with hneg | hzero | hpos
      · obtain ⟨δ, hδ, hd⟩ := hc x hx (-f x) (by linarith)
        refine ⟨δ, hδ, fun c d _ hcx hxd _ hlen _ hfd => absurd hfd ?_⟩
        have := hd d (by rw [abs_lt]; constructor <;> linarith)
        push_neg; linarith [(abs_lt.mp this).2]
      · exact ⟨1, one_pos, fun c d _ hcx hxd _ _ _ _ => ⟨x, ⟨hcx, hxd⟩, hzero⟩⟩
      · obtain ⟨δ, hδ, hd⟩ := hc x hx (f x) hpos
        refine ⟨δ, hδ, fun c d _ hcx hxd _ hlen hfc _ => absurd hfc ?_⟩
        have := hd c (by rw [abs_lt]; constructor <;> linarith)
        push_neg; linarith [(abs_lt.mp this).1])
  exact this ha hb.le

/-- Problem 16: Theorem 7-2 (boundedness) by bisection: a function continuous on
`[a, b]` is bounded there. -/
theorem problem16 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b) :
    ∃ M, ∀ x ∈ Icc a b, |f x| ≤ M :=
  bisection (P := fun c d => ∃ M, ∀ x ∈ Icc c d, |f x| ≤ M) hab
    (fun c d _ _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ => ⟨max M₁ M₂, fun x hx => by
      rcases le_total x ((c + d) / 2) with h | h
      · exact (h₁ x ⟨hx.1, h⟩).trans (le_max_left _ _)
      · exact (h₂ x ⟨h, hx.2⟩).trans (le_max_right _ _)⟩)
    (fun x hx => by
      obtain ⟨δ, hδ, hd⟩ := hc x hx 1 one_pos
      refine ⟨δ, hδ, fun c d _ hcx hxd _ hlen => ⟨|f x| + 1, fun y hy => ?_⟩⟩
      have := hd y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
      have := abs_sub_abs_le_abs_sub (f y) (f x)
      linarith)

/-! ## Problem 11(b)–(d): the method of exhaustion -/

/-- The area of the regular `n`-gon inscribed in a circle of radius `r`: `n`
isosceles triangles with apex angle `2π/n` and legs `r`. -/
noncomputable def polyArea (n : ℕ) (r : ℝ) : ℝ := (n:ℝ) / 2 * r ^ 2 * Real.sin (2 * π / n)

/-- The analytic content of Figure 7: for `0 < θ ≤ π/2`, the circular segment
cut off by a side of the polygon (area `θ − sin θ cos θ` for `r = 1`) is smaller
than the rectangle over that side (area `2 sin θ (1 − cos θ)`), i.e.
`θ < sin θ (2 − cos θ)`. -/
theorem segment_lt_rectangle {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    θ < Real.sin θ * (2 - Real.cos θ) := by
  let g : ℝ → ℝ := fun t => Real.sin t * (2 - Real.cos t) - t
  have hd : ∀ t, HasDerivAt g (Real.cos t * (2 - Real.cos t) + Real.sin t * Real.sin t - 1) t := by
    intro t
    have := ((Real.hasDerivAt_sin t).mul ((hasDerivAt_const t (2:ℝ)).sub
      (Real.hasDerivAt_cos t))).sub (hasDerivAt_id t)
    exact this.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hmono : StrictMonoOn g (Icc 0 (π / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) (fun t ht => ?_)
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    have hsc := Real.sin_sq_add_cos_sq t
    have hc1 : Real.cos t < 1 := by nlinarith [mul_pos hs hs]
    nlinarith [mul_pos hc (sub_pos.mpr hc1)]
  have := hmono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h0.le, h1⟩ h0
  simp only [g, Real.sin_zero, zero_mul, sub_zero] at this
  linarith

/-- The inscribed polygon's area is less than the circle's. -/
theorem polyArea_lt {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) : polyArea n r < π * r ^ 2 := by
  unfold polyArea
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := Real.sin_lt (show 0 < 2 * π / n by positivity)
  have h2 : (n:ℝ) / 2 * Real.sin (2 * π / n) < (n:ℝ) / 2 * (2 * π / n) :=
    mul_lt_mul_of_pos_left this (by positivity)
  rw [show (n:ℝ) / 2 * (2 * π / n) = π by field_simp] at h2
  nlinarith [pow_pos hr 2]

/-- Problem 11(b): doubling the number of sides more than halves the difference
between the area of the circle and that of the inscribed regular polygon. -/
theorem problem11_b {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    π * r ^ 2 - polyArea (2 * n) r < (π * r ^ 2 - polyArea n r) / 2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hθ := segment_lt_rectangle (θ := π / n) (by positivity)
    (by rw [div_le_div_iff₀ hn0 two_pos]; nlinarith [pi_pos])
  have e1 : polyArea (2 * n) r = n * r ^ 2 * Real.sin (π / n) := by
    unfold polyArea; push_cast
    rw [show 2 * π / (2 * (n:ℝ)) = π / n by field_simp]; ring
  have e2 : polyArea n r = n * r ^ 2 * (Real.sin (π / n) * Real.cos (π / n)) := by
    unfold polyArea
    rw [show 2 * π / (n:ℝ) = 2 * (π / n) by ring, Real.sin_two_mul]; ring
  rw [e1, e2]
  have key : π < n * (Real.sin (π / n) * (2 - Real.cos (π / n))) := by
    rwa [div_lt_iff₀ hn0, mul_comm] at hθ
  have hr2 : 0 < r ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left key hr2]

/-- Problem 11(c): there are inscribed regular polygons whose area is as close
as desired to that of the circle (via Problem 11(a)). -/
theorem problem11_c {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 3, 0 < π * r ^ 2 - polyArea n r ∧ π * r ^ 2 - polyArea n r < ε := by
  obtain ⟨k, hk⟩ := problem11_a (a := fun k => π * r ^ 2 - polyArea (4 * 2 ^ k) r)
    (fun k => sub_pos.mpr (polyArea_lt (by positivity) hr))
    (fun k => by
      have := problem11_b (n := 4 * 2 ^ k) (by have := Nat.one_le_two_pow (n := k); omega) hr
      rw [show 2 * (4 * 2 ^ k) = 4 * 2 ^ (k + 1) by ring] at this
      exact this.le) hε
  exact ⟨4 * 2 ^ k, by have := Nat.one_le_two_pow (n := k); omega,
    sub_pos.mpr (polyArea_lt (by positivity) hr), hk⟩

/-- Problem 11(d): the Greek argument.  Suppose `C t` is the area of a circle of
radius `t`, known only to exceed the area `P n t` of every inscribed regular
polygon and to be approximated arbitrarily well by them (Problem 11(c)), and
suppose polygons with the same number of sides have areas in the ratio of the
squares of their sides, i.e. of the radii: `P n r / P n s = r² / s²`.  Then the
circles' areas are in the ratio of the squares of the radii. -/
theorem problem11_d {P : ℕ → ℝ → ℝ} {C : ℝ → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hP : ∀ n, P n r * s ^ 2 = P n s * r ^ 2)
    (hin : ∀ n ≥ 3, ∀ t > 0, P n t ≤ C t)
    (hex : ∀ t > 0, ∀ ε > 0, ∃ n ≥ 3, C t - P n t < ε) :
    C r * s ^ 2 = C s * r ^ 2 := by
  -- if the ratio were larger (or smaller), inscribe a polygon closer than the gap
  have half : ∀ {r s : ℝ}, 0 < r → 0 < s → (∀ n, P n r * s ^ 2 = P n s * r ^ 2) →
      C r * s ^ 2 ≤ C s * r ^ 2 := by
    intro r s hr hs hP
    by_contra hlt; push_neg at hlt
    have hs2 : 0 < s ^ 2 := by positivity
    obtain ⟨n, hn, hclose⟩ := hex r hr ((C r * s ^ 2 - C s * r ^ 2) / s ^ 2)
      (div_pos (by linarith) hs2)
    rw [lt_div_iff₀ hs2] at hclose
    have := hin n hn s hs
    nlinarith [hP n, pow_pos hr 2]
  exact le_antisymm (half hr hs hP) (half hs hr (fun n => (hP n).symm))

/-- The concrete polygons and the circle area `π t²` satisfy the hypotheses of
Problem 11(d). -/
theorem problem11_d_instance :
    (∀ n r s, polyArea n r * s ^ 2 = polyArea n s * r ^ 2) ∧
      (∀ n ≥ 3, ∀ t > 0, polyArea n t ≤ π * t ^ 2) ∧
      (∀ t > 0, ∀ ε > 0, ∃ n ≥ 3, π * t ^ 2 - polyArea n t < ε) :=
  ⟨fun n r s => by unfold polyArea; ring, fun n hn t ht => (polyArea_lt (by omega) ht).le,
    fun t ht ε hε => let ⟨n, hn, _, h⟩ := problem11_c ht hε; ⟨n, hn, h⟩⟩

/-! ## Problems 18 and 19: almost upper bounds, `lim sup` and `lim inf` -/

/-- `x` is an **almost upper bound** for `A`: only finitely many `y ∈ A` have `y ≥ x`. -/
def AlmostUpperBound (A : Set ℝ) (x : ℝ) : Prop := {y | y ∈ A ∧ x ≤ y}.Finite

/-- `x` is an **almost lower bound** for `A`: only finitely many `y ∈ A` have `y ≤ x`. -/
def AlmostLowerBound (A : Set ℝ) (x : ℝ) : Prop := {y | y ∈ A ∧ y ≤ x}.Finite

/-- `lim sup A`: the infimum of the almost upper bounds (Problem 18(c)). -/
noncomputable def limSupSet (A : Set ℝ) : ℝ := sInf {x | AlmostUpperBound A x}

/-- `lim inf A`: the supremum of the almost lower bounds (Problem 18(d)). -/
noncomputable def limInfSet (A : Set ℝ) : ℝ := sSup {x | AlmostLowerBound A x}

theorem finite_of_seq {S : Set ℝ} (u : ℕ → ℝ) (N : ℕ) (h : ∀ y ∈ S, ∃ n < N, y = u n) :
    S.Finite :=
  ((Set.finite_Iio N).image u).subset (fun y hy => by
    obtain ⟨n, hn, rfl⟩ := h y hy; exact ⟨n, hn, rfl⟩)

theorem infinite_of_seq {S : Set ℝ} (hS : S.Finite) (u : ℕ → ℝ) (hu : Function.Injective u)
    (h : ∀ n, u n ∈ S) : False :=
  Set.infinite_of_injective_forall_mem hu h hS

theorem inj_recip (c : ℝ) : Function.Injective (fun n : ℕ => 1 / ((n:ℝ) + 1) + c) := by
  intro m n h
  simp only [add_left_inj, one_div, inv_inj, Nat.cast_inj] at h
  exact h

theorem aub_empty {A : Set ℝ} {x : ℝ} (h : ∀ y ∈ A, y < x) : AlmostUpperBound A x :=
  Set.finite_empty.subset (fun y hy => absurd hy.2 (not_le.mpr (h y hy.1)))

theorem alb_empty {A : Set ℝ} {x : ℝ} (h : ∀ y ∈ A, x < y) : AlmostLowerBound A x :=
  Set.finite_empty.subset (fun y hy => absurd hy.2 (not_le.mpr (h y hy.1)))

/-- Almost bounds of an open interval `(p, q)`: `[q, ∞)` and `(−∞, p]`. -/
theorem almost_Ioo {p q : ℝ} (hpq : p < q) :
    {x | AlmostUpperBound (Ioo p q) x} = Ici q ∧ {x | AlmostLowerBound (Ioo p q) x} = Iic p := by
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_Ici, mem_Iic] <;> constructor
  · intro h; by_contra hx; push_neg at hx
    exact (Set.Ioo_infinite (max_lt hx hpq)) (h.subset fun y hy =>
      ⟨⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩, (le_max_left _ _).trans hy.1.le⟩)
  · intro hx; exact aub_empty fun y hy => lt_of_lt_of_le hy.2 hx
  · intro h; by_contra hx; push_neg at hx
    exact (Set.Ioo_infinite (lt_min hpq hx)) (h.subset fun y hy =>
      ⟨⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩, hy.2.le.trans (min_le_right _ _)⟩)
  · intro hx; exact alb_empty fun y hy => lt_of_le_of_lt hx hy.1

/-- Problem 18(a), set (i) `{1/n}`: almost upper bounds `(0, ∞)`, almost lower
bounds `(−∞, 0]`. -/
theorem problem18_a_i :
    {x | AlmostUpperBound {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} x} = Ioi 0 ∧
      {x | AlmostLowerBound {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} x} = Iic 0 := by
  set A := {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n}
  have hmem : ∀ n : ℕ, 1 / ((n:ℝ) + 1) + 0 ∈ A := fun n => ⟨n + 1, by omega, by push_cast; ring⟩
  have hpos : ∀ y ∈ A, 0 < y := by
    rintro y ⟨n, hn, rfl⟩; exact one_div_pos.mpr (by exact_mod_cast hn)
  have hfin : ∀ x, 0 < x → AlmostUpperBound A x := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    refine finite_of_seq (fun n => 1 / n) N (fun y ⟨⟨n, hn, hy⟩, hxy⟩ => ⟨n, ?_, hy⟩)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [hy, le_div_iff₀ hn'] at hxy
    have : (n:ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    exact_mod_cast this.trans_lt hN
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_Ioi, mem_Iic] <;> constructor
  · intro h; by_contra hx; push_neg at hx
    exact infinite_of_seq h _ (inj_recip 0) (fun n => ⟨hmem n, hx.trans (hpos _ (hmem n)).le⟩)
  · exact hfin x
  · intro h; by_contra hx; push_neg at hx
    -- all but finitely many `1/n` are `≤ x`
    have hA : ¬ A.Finite := fun hA => infinite_of_seq hA _ (inj_recip 0) hmem
    exact hA (((hfin x hx).union h).subset fun y hy => by
      rcases le_total x y with h1 | h1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, h1⟩)
  · intro hx; exact alb_empty fun y hy => lt_of_le_of_lt hx (hpos y hy)

/-- Problem 18(a), set (ii) `{1/n : n ∈ ℤ, n ≠ 0}`: almost upper bounds `(0, ∞)`,
almost lower bounds `(−∞, 0)`. -/
theorem problem18_a_ii :
    {x | AlmostUpperBound {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n} x} = Ioi 0 ∧
      {x | AlmostLowerBound {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n} x} = Iio 0 := by
  set A := {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n}
  have hmemp : ∀ n : ℕ, 1 / ((n:ℝ) + 1) + 0 ∈ A := fun n => ⟨n + 1, by omega, by push_cast; ring⟩
  have hmemn : ∀ n : ℕ, -(1 / ((n:ℝ) + 1) + 0) ∈ A :=
    fun n => ⟨-(n + 1 : ℤ), by omega, by push_cast; rw [div_neg, add_zero]⟩
  have hneg_inj : Function.Injective (fun n : ℕ => -(1 / ((n:ℝ) + 1) + 0)) :=
    fun m n h => inj_recip 0 (neg_injective h)
  -- `1/n ≥ x > 0` forces `0 < n ≤ 1/x`
  have hfin : ∀ x, 0 < x → {y | y ∈ A ∧ x ≤ |y|}.Finite := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    have hsub : {y | y ∈ A ∧ x ≤ |y|} ⊆ (fun n : ℕ => (1:ℝ) / n) '' Iio N ∪
        (fun n : ℕ => -((1:ℝ) / n)) '' Iio N := by
      rintro y ⟨⟨n, hn, rfl⟩, hxy⟩
      have hna : (0:ℝ) < |(n:ℝ)| := by rw [abs_pos]; exact_mod_cast hn
      rw [abs_div, abs_one, le_div_iff₀ hna] at hxy
      have hle : |(n:ℝ)| ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
      have hlt : n.natAbs < N := by
        have : ((n.natAbs : ℤ) : ℝ) < N := by rw [Int.natCast_natAbs, Int.cast_abs]; linarith
        exact_mod_cast this
      rcases le_or_gt 0 n with h0 | h0
      · refine Set.mem_union_left _ ⟨n.natAbs, hlt, ?_⟩
        simp only; rw [show ((n.natAbs : ℕ) : ℝ) = n by
          rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h0]]
      · refine Set.mem_union_right _ ⟨n.natAbs, hlt, ?_⟩
        simp only; rw [show ((n.natAbs : ℕ) : ℝ) = -n by
          rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg h0, Int.cast_neg]]; ring
    exact (((Set.finite_Iio N).image _).union ((Set.finite_Iio N).image _)).subset hsub
  have hpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) + 0 := fun n => by positivity
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_Ioi, mem_Iio] <;> constructor
  · intro h; by_contra hx; push_neg at hx
    exact infinite_of_seq h _ (inj_recip 0) (fun n => ⟨hmemp n, hx.trans (hpos n).le⟩)
  · intro hx
    exact (hfin x hx).subset fun y hy => ⟨hy.1, hy.2.trans (le_abs_self y)⟩
  · intro h; by_contra hx; push_neg at hx
    exact infinite_of_seq h _ hneg_inj (fun n => ⟨hmemn n, by linarith [hpos n]⟩)
  · intro hx
    exact (hfin (-x) (by linarith)).subset fun y hy => ⟨hy.1, by
      rw [abs_of_neg (hy.2.trans_lt hx)]; linarith [hy.2]⟩

/-- Problem 18(a), set (iii) `{0} ∪ {1/n²}`: almost upper bounds `(0, ∞)`,
almost lower bounds `(−∞, 0]`. -/
theorem problem18_a_iii :
    {x | AlmostUpperBound {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n} x} = Ioi 0 ∧
      {x | AlmostLowerBound {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n} x} = Iic 0 := by
  set A := {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n}
  -- the elements are `0` and `1/n²`
  have hel : ∀ y ∈ A, y = 0 ∨ ∃ n : ℕ, 0 < n ∧ y = 1 / (n:ℝ) ^ 2 := by
    rintro y (rfl | ⟨n, hn, h⟩)
    · exact Or.inl rfl
    · right; refine ⟨n, hn, ?_⟩
      have hs : 0 < √y := by rw [h]; exact one_div_pos.mpr (by exact_mod_cast hn)
      rw [← Real.sq_sqrt (Real.sqrt_pos.mp hs).le, h]; ring
  have hnn : ∀ y ∈ A, 0 ≤ y := fun y hy => by
    rcases hel y hy with rfl | ⟨n, _, rfl⟩
    · exact le_rfl
    · positivity
  have hmem : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ^ 2 ∈ A := fun n => Or.inr ⟨n + 1, by omega, by
    push_cast; rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq (by positivity)]⟩
  have hinj : Function.Injective (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 2) := by
    intro m n h
    simp only [one_div, inv_inj] at h
    have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
    simpa using this
  have hfin : ∀ x, 0 < x → AlmostUpperBound A x := by
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    refine finite_of_seq (fun n => 1 / (n:ℝ) ^ 2) N (fun y ⟨hy, hxy⟩ => ?_)
    rcases hel y hy with rfl | ⟨n, hn, rfl⟩
    · linarith
    · refine ⟨n, ?_, rfl⟩
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity)] at hxy
      have : (n:ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx]; nlinarith
      exact_mod_cast this.trans_lt hN
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_Ioi, mem_Iic] <;> constructor
  · intro h; by_contra hx; push_neg at hx
    exact infinite_of_seq h _ hinj (fun n => ⟨hmem n, hx.trans (by positivity)⟩)
  · exact hfin x
  · intro h; by_contra hx; push_neg at hx
    have hA : ¬ A.Finite := fun hA => infinite_of_seq hA _ hinj hmem
    exact hA (((hfin x hx).union h).subset fun y hy => by
      rcases le_total x y with h1 | h1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, h1⟩)
  · intro hx
    exact (Set.finite_singleton (0:ℝ)).subset fun y hy =>
      le_antisymm (hy.2.trans hx) (hnn y hy.1)

/-- Problem 18(a), set (iv) `ℚ ∩ [0, 2]`: almost upper bounds `[2, ∞)`, almost
lower bounds `(−∞, 0]`. -/
theorem problem18_a_iv :
    {x | AlmostUpperBound {x : ℝ | 0 ≤ x ∧ x ≤ 2 ∧ ∃ q : ℚ, x = q} x} = Ici 2 ∧
      {x | AlmostLowerBound {x : ℝ | 0 ≤ x ∧ x ≤ 2 ∧ ∃ q : ℚ, x = q} x} = Iic 0 := by
  set A := {x : ℝ | 0 ≤ x ∧ x ≤ 2 ∧ ∃ q : ℚ, x = q}
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_Ici, mem_Iic] <;> constructor
  · intro h; by_contra hx; push_neg at hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hx (show (0:ℝ) < 2 by norm_num))
    have hq0 : (0:ℝ) ≤ q := (le_max_right _ _).trans hq1.le
    refine infinite_of_seq h (fun n => 1 / ((n:ℝ) + 1) * ((2 - q) / 2) + q)
      (fun m n h => inj_recip 0 (by
        have h' := add_right_cancel h
        have hne : (2 - (q:ℝ)) / 2 ≠ 0 := by linarith
        simpa using mul_right_cancel₀ hne h')) (fun n => ?_)
    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h0 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
    refine ⟨⟨by nlinarith, by nlinarith, (1 / ((n:ℚ) + 1) * ((2 - q) / 2) + q : ℚ), by push_cast; ring⟩,
      by nlinarith [le_max_left x 0]⟩
  · intro hx
    exact (Set.finite_singleton (2:ℝ)).subset fun y hy => le_antisymm hy.1.2.1 (hx.trans hy.2)
  · intro h; by_contra hx; push_neg at hx
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hx (show (0:ℝ) < 2 by norm_num))
    refine infinite_of_seq h (fun n => 1 / ((n:ℝ) + 1) * q + 0)
      (fun m n h => inj_recip 0 (by
        have h' := add_right_cancel h
        have hne : (q:ℝ) ≠ 0 := hq1.ne'
        simpa using mul_right_cancel₀ hne h')) (fun n => ?_)
    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h0 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
    refine ⟨⟨by nlinarith, by nlinarith [min_le_right x 2], (1 / ((n:ℚ) + 1) * q + 0 : ℚ),
      by push_cast; ring⟩, by nlinarith [min_le_left x 2]⟩
  · intro hx
    exact (Set.finite_singleton (0:ℝ)).subset fun y hy => le_antisymm (hy.2.trans hx) hy.1.1

/-- Problem 18(a), set (v) `ℝ`: there are no almost upper or lower bounds. -/
theorem problem18_a_v :
    {x | AlmostUpperBound {x : ℝ | 0 ≤ x ^ 2 + x + 1} x} = ∅ ∧
      {x | AlmostLowerBound {x : ℝ | 0 ≤ x ^ 2 + x + 1} x} = ∅ := by
  rw [problem1_v]
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
  · exact fun h => infinite_of_seq h (fun n => (n:ℝ) + x) (fun m n h => by simpa using h)
      (fun n => ⟨mem_univ _, by linarith [n.cast_nonneg (α := ℝ)]⟩)
  · exact fun h => infinite_of_seq h (fun n => x - n) (fun m n h => by simpa using h)
      (fun n => ⟨mem_univ _, by linarith [n.cast_nonneg (α := ℝ)]⟩)

/-- Problem 18(a), set (vi) `{x² + x − 1 < 0}`. -/
theorem problem18_a_vi :
    {x | AlmostUpperBound {x : ℝ | x ^ 2 + x - 1 < 0} x} = Ici ((-1 + √5) / 2) ∧
      {x | AlmostLowerBound {x : ℝ | x ^ 2 + x - 1 < 0} x} = Iic ((-1 - √5) / 2) := by
  rw [problem1_vi]
  exact almost_Ioo (by linarith [Real.sqrt_nonneg 5, show 0 < √5 by positivity])

/-- Problem 18(a), set (vii) `{x < 0, x² + x − 1 < 0}`. -/
theorem problem18_a_vii :
    {x | AlmostUpperBound {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} x} = Ici 0 ∧
      {x | AlmostLowerBound {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} x} = Iic ((-1 - √5) / 2) := by
  rw [problem1_vii.1]
  exact almost_Ioo (by linarith [show 0 < √5 by positivity])

/-- Problem 18(a), set (viii) `{1/n + (−1)ⁿ}`: almost upper bounds `(1, ∞)`,
almost lower bounds `(−∞, −1]`. -/
theorem problem18_a_viii :
    {x | AlmostUpperBound {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} x} = Ioi 1 ∧
      {x | AlmostLowerBound {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} x} = Iic (-1) := by
  set A := {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n}
  have hpar : ∀ n : ℕ, (-1:ℝ) ^ n = 1 ∨ (-1:ℝ) ^ n = -1 := fun n => by
    rcases Nat.even_or_odd n with h | h
    · left; exact h.neg_one_pow
    · right; exact h.neg_one_pow
  have hgt : ∀ y ∈ A, -1 < y := by
    rintro y ⟨n, hn, rfl⟩
    have : (0:ℝ) < 1 / n := one_div_pos.mpr (by exact_mod_cast hn)
    rcases hpar n with h | h <;> rw [h] <;> linarith
  constructor <;> ext x <;> simp only [mem_setOf_eq, mem_Ioi, mem_Iic] <;> constructor
  · intro h; by_contra hx; push_neg at hx
    -- the even terms `1 + 1/(2k+2)` are all `≥ x`
    refine infinite_of_seq h (fun k => 1 / ((k:ℝ) + 1) * (1 / 2) + 1)
      (fun m n h => inj_recip 0 (by simpa using add_right_cancel h)) (fun k => ⟨⟨2 * k + 2, by omega, ?_⟩,
        by linarith [show (0:ℝ) ≤ 1 / ((k:ℝ) + 1) * (1 / 2) by positivity]⟩)
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; push_cast; field_simp; ring
  · intro hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - 1))
    refine finite_of_seq (fun n => 1 / n + (-1) ^ n) N (fun y ⟨⟨n, hn, hy⟩, hxy⟩ => ⟨n, ?_, hy⟩)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rcases hpar n with h | h <;> rw [hy, h] at hxy
    · have : 1 / (x - 1) ≥ n := by
        rw [ge_iff_le, le_div_iff₀ (by linarith)]
        have : x - 1 ≤ 1 / n := by linarith
        rw [le_div_iff₀ hn'] at this; linarith
      exact_mod_cast this.trans_lt hN
    · have : (1:ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
      linarith
  · intro h; by_contra hx; push_neg at hx
    -- the odd terms `1/(2k+1) − 1` with `k ≥ M` are all `≤ x`
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (x + 1))
    have hx1 : 0 < x + 1 := by linarith
    have hM0 : (0:ℝ) < M := lt_trans (one_div_pos.mpr hx1) hM
    refine infinite_of_seq h (fun k => 1 / ((2 * ((k:ℝ) + M)) + 1) + (-1))
      (fun m n h => by
        have h' := add_right_cancel h
        simp only [one_div, inv_inj] at h'
        exact_mod_cast (show (m:ℝ) = n by linarith))
      (fun k => ⟨⟨2 * (k + M) + 1, by omega, ?_⟩, ?_⟩)
    · rw [pow_succ, pow_mul]; push_cast; ring
    · have hk : (0:ℝ) ≤ k := k.cast_nonneg
      have : 1 / ((2 * ((k:ℝ) + M)) + 1) ≤ 1 / M :=
        one_div_le_one_div_of_le hM0 (by linarith)
      have : 1 / (M:ℝ) < x + 1 := by
        rw [div_lt_iff₀ hM0]; rw [div_lt_iff₀ (by linarith)] at hM; linarith
      linarith
  · intro hx; exact alb_empty fun y hy => lt_of_le_of_lt hx (hgt y hy)

/-- Problem 18(b): for a bounded infinite set the almost upper bounds form a
nonempty set bounded below (and dually for almost lower bounds). -/
theorem problem18_b {A : Set ℝ} (hup : BddAbove A) (hlo : BddBelow A) (hinf : ¬ A.Finite) :
    ({x | AlmostUpperBound A x}.Nonempty ∧ BddBelow {x | AlmostUpperBound A x}) ∧
      ({x | AlmostLowerBound A x}.Nonempty ∧ BddAbove {x | AlmostLowerBound A x}) := by
  obtain ⟨u, hu⟩ := hup
  obtain ⟨l, hl⟩ := hlo
  refine ⟨⟨⟨u + 1, aub_empty fun y hy => by linarith [hu hy]⟩, ⟨l, fun x hx => ?_⟩⟩,
    ⟨⟨l - 1, alb_empty fun y hy => by linarith [hl hy]⟩, ⟨u, fun x hx => ?_⟩⟩⟩
  · by_contra hlt; push_neg at hlt
    exact hinf (hx.subset fun y hy => ⟨hy, hlt.le.trans (hl hy)⟩)
  · by_contra hlt; push_neg at hlt
    exact hinf (hx.subset fun y hy => ⟨hy, (hu hy).trans hlt.le⟩)

/-- Problem 18(c): `lim sup` of the sets of Problem 1 (set (v), `ℝ`, is unbounded
and has no almost upper bounds). -/
theorem problem18_c :
    limSupSet {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} = 0 ∧
      limSupSet {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n} = 0 ∧
      limSupSet {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n} = 0 ∧
      limSupSet {x : ℝ | 0 ≤ x ∧ x ≤ 2 ∧ ∃ q : ℚ, x = q} = 2 ∧
      limSupSet {x : ℝ | x ^ 2 + x - 1 < 0} = (-1 + √5) / 2 ∧
      limSupSet {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} = 0 ∧
      limSupSet {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} = 1 := by
  simp only [limSupSet]
  rw [problem18_a_i.1, problem18_a_ii.1, problem18_a_iii.1, problem18_a_iv.1, problem18_a_vi.1,
    problem18_a_vii.1, problem18_a_viii.1]
  simp only [csInf_Ioi, csInf_Ici, and_self]

/-- Problem 18(d): `lim inf` of the sets of Problem 1. -/
theorem problem18_d :
    limInfSet {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} = 0 ∧
      limInfSet {x : ℝ | ∃ n : ℤ, n ≠ 0 ∧ x = 1 / n} = 0 ∧
      limInfSet {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ √x = 1 / n} = 0 ∧
      limInfSet {x : ℝ | 0 ≤ x ∧ x ≤ 2 ∧ ∃ q : ℚ, x = q} = 0 ∧
      limInfSet {x : ℝ | x ^ 2 + x - 1 < 0} = (-1 - √5) / 2 ∧
      limInfSet {x : ℝ | x < 0 ∧ x ^ 2 + x - 1 < 0} = (-1 - √5) / 2 ∧
      limInfSet {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n + (-1) ^ n} = -1 := by
  simp only [limInfSet]
  rw [problem18_a_i.2, problem18_a_ii.2, problem18_a_iii.2, problem18_a_iv.2, problem18_a_vi.2,
    problem18_a_vii.2, problem18_a_viii.2]
  simp only [csSup_Iio, csSup_Iic, and_self]

/-- Every almost lower bound is `≤` every almost upper bound of an infinite set. -/
theorem alb_le_aub {A : Set ℝ} (hinf : ¬ A.Finite) {x y : ℝ} (hy : AlmostLowerBound A y)
    (hx : AlmostUpperBound A x) : y ≤ x := by
  by_contra hlt; push_neg at hlt
  exact hinf ((hx.union hy).subset fun z hz => by
    rcases le_total x z with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h.trans hlt.le⟩)

/-- Problem 19(a): `lim inf A ≤ lim sup A`. -/
theorem problem19_a {A : Set ℝ} (hup : BddAbove A) (hlo : BddBelow A) (hinf : ¬ A.Finite) :
    limInfSet A ≤ limSupSet A := by
  obtain ⟨⟨hne1, _⟩, ⟨hne2, _⟩⟩ := problem18_b hup hlo hinf
  exact csSup_le hne2 fun y hy => le_csInf hne1 fun x hx => alb_le_aub hinf hy hx

/-- Problem 19(b): `lim sup A ≤ sup A`. -/
theorem problem19_b {A : Set ℝ} (hup : BddAbove A) (hlo : BddBelow A) (hinf : ¬ A.Finite) :
    limSupSet A ≤ sSup A := by
  obtain ⟨⟨_, hbdd⟩, _⟩ := problem18_b hup hlo hinf
  refine csInf_le hbdd ((Set.finite_singleton (sSup A)).subset fun y hy =>
    le_antisymm (le_csSup hup hy.1) hy.2)

/-- Problem 19(c): if `lim sup A < sup A`, then `A` has a largest element. -/
theorem problem19_c {A : Set ℝ} (hup : BddAbove A) (hlo : BddBelow A) (hinf : ¬ A.Finite)
    (hlt : limSupSet A < sSup A) : ∃ m ∈ A, ∀ y ∈ A, y ≤ m := by
  obtain ⟨⟨hne, _⟩, _⟩ := problem18_b hup hlo hinf
  obtain ⟨x, hx, hxs⟩ := exists_lt_of_csInf_lt hne hlt
  have hAne : A.Nonempty := Set.Infinite.nonempty hinf
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hAne hxs
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id (show AlmostUpperBound A x from hx) ⟨y, hy, hxy.le⟩
  refine ⟨m, hm.1, fun z hz => ?_⟩
  rcases le_total x z with h | h
  · exact hmax z ⟨hz, h⟩
  · exact h.trans hm.2

/-- Problem 19(d): the analogues for `lim inf`: `inf A ≤ lim inf A`, and if
`inf A < lim inf A` then `A` has a least element. -/
theorem problem19_d {A : Set ℝ} (hup : BddAbove A) (hlo : BddBelow A) (hinf : ¬ A.Finite) :
    sInf A ≤ limInfSet A ∧ (sInf A < limInfSet A → ∃ m ∈ A, ∀ y ∈ A, m ≤ y) := by
  obtain ⟨_, ⟨hne, hbdd⟩⟩ := problem18_b hup hlo hinf
  refine ⟨le_csSup hbdd ((Set.finite_singleton (sInf A)).subset fun y hy =>
    le_antisymm hy.2 (csInf_le hlo hy.1)), fun hlt => ?_⟩
  obtain ⟨x, hx, hxs⟩ := exists_lt_of_lt_csSup hne hlt
  have hAne : A.Nonempty := Set.Infinite.nonempty hinf
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_csInf_lt hAne hxs
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id (show AlmostLowerBound A x from hx) ⟨y, hy, hxy.le⟩
  refine ⟨m, hm.1, fun z hz => ?_⟩
  rcases le_total z x with h | h
  · exact hmin z ⟨hz, h⟩
  · exact hm.2.trans h

/-! ## Appendix problems -/

/-- `y^p − x^p ≤ (y − x)^p` for `0 ≤ x ≤ y` and `0 ≤ p ≤ 1`. -/
theorem rpow_sub_le {p x y : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ p - x ^ p ≤ (y - x) ^ p := by
  have := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hxy) hx hp0 hp1
  rw [sub_add_cancel] at this; linarith

/-- `x^p` (`0 < p ≤ 1`) is uniformly continuous on `[0, ∞)`. -/
theorem uc_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    UniformlyContinuousOn' (fun x => x ^ p) (Ici 0) := by
  intro ε hε
  refine ⟨ε ^ (1 / p), by positivity, fun x hx y hy hxy => ?_⟩
  simp only [mem_Ici] at hx hy
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |x - y| < ε ^ (1 / p) → |x ^ p - y ^ p| < ε := by
    intro x y hx hle hxy
    have h1 := rpow_sub_le hp0.le hp1 hx hle
    have h2 : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx hle hp0.le
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy
    calc y ^ p - x ^ p ≤ (y - x) ^ p := h1
      _ < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow (by linarith) hxy hp0
      _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rcases le_total x y with hle | hle
  · exact key x y hx hle hxy
  · rw [abs_sub_comm] at hxy ⊢; exact key y x hy hle hxy

/-- Appendix Problem 1(a): `x^α` is uniformly continuous on `[0, ∞)` for
`α = 1/3, 1/2`, but not for `α = 2, 3`. -/
theorem appendix_problem1_a :
    UniformlyContinuousOn' (fun x => x ^ (1 / 3 : ℝ)) (Ici 0) ∧
      UniformlyContinuousOn' (fun x => x ^ (1 / 2 : ℝ)) (Ici 0) ∧
      ¬ UniformlyContinuousOn' (fun x => x ^ 2) (Ici 0) ∧
      ¬ UniformlyContinuousOn' (fun x => x ^ 3) (Ici 0) := by
  refine ⟨uc_rpow (by norm_num) (by norm_num), uc_rpow (by norm_num) (by norm_num),
    appendix_problem1.1, fun h => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  set x := 1 + 1 / δ
  have hxδ : x * δ = δ + 1 := by simp only [x]; field_simp
  have hx1 : 1 ≤ x := by simp only [x]; linarith [show 0 < 1 / δ by positivity]
  have := hd (x + δ / 2) (by simp only [mem_Ici]; positivity) x (by simp only [mem_Ici]; positivity)
    (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  simp only at this
  rw [abs_lt] at this
  have e : (x + δ / 2) ^ 3 - x ^ 3 = δ / 2 * (3 * x ^ 2 + 3 * x * (δ / 2) + (δ / 2) ^ 2) := by ring
  have : δ / 2 * (3 * x ^ 2) ≤ δ / 2 * (3 * x ^ 2 + 3 * x * (δ / 2) + (δ / 2) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith [sq_nonneg (δ / 2)]
  have : δ / 2 * (3 * x ^ 2) = 3 / 2 * x * (x * δ) := by ring
  nlinarith

/-- Appendix Problem 1(c): `sin(x²)` is continuous and bounded on `[0, ∞)` but not
uniformly continuous there. -/
theorem appendix_problem1_c :
    (∀ a, ContinuousAtPoint (fun x => Real.sin (x ^ 2)) a) ∧ (∀ x, |Real.sin (x ^ 2)| ≤ 1) ∧
      ¬ UniformlyContinuousOn' (fun x => Real.sin (x ^ 2)) (Ici 0) := by
  refine ⟨fun a => Bridge.of_continuousAt (by fun_prop), fun x => Real.abs_sin_le_one _,
    fun h => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  have hπ := Real.pi_gt_three
  obtain ⟨k, hk⟩ := exists_nat_gt ((π / δ) ^ 2)
  set p := √(π / 2 + k * (2 * π))
  set q := √(3 * π / 2 + k * (2 * π))
  have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
  have hp2 : p ^ 2 = π / 2 + k * (2 * π) := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = 3 * π / 2 + k * (2 * π) := Real.sq_sqrt (by positivity)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hpq : p < q := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hpbig : π / δ < p := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  have hdist : |q - p| < δ := by
    rw [abs_of_pos (by linarith)]
    have e : (q - p) * (q + p) = π := by nlinarith
    have : (q - p) * p < π := by nlinarith
    rw [div_lt_iff₀ hδ] at hpbig
    nlinarith
  have := hd q (by simp only [mem_Ici]; positivity) p (by simp only [mem_Ici]; positivity) hdist
  simp only at this
  rw [hp2, hq2, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two] at this
  norm_num at this

/-- Appendix Problem 3: Theorem 1 of the Appendix (continuous on `[a, b]` implies
uniformly continuous there) by a bisection argument, using the Lemma to combine
the two halves. -/
theorem appendix_problem3 {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOnIcc f a b) :
    UniformlyContinuousOn' f (Icc a b) := fun ε hε =>
  bisection (P := fun c d => ∃ δ > 0, ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, |y - z| < δ → |f y - f z| < ε)
    hab
    (fun c d hac hcd hdb h1 h2 => appendix_lemma (by linarith) (by linarith)
      (hc _ ⟨by linarith, by linarith⟩) h1 h2)
    (fun x hx => by
      obtain ⟨δ, hδ, hd⟩ := hc x hx (ε / 2) (by linarith)
      refine ⟨δ, hδ, fun c d _ hcx hxd _ hlen => ⟨1, one_pos, fun y hy z hz _ => ?_⟩⟩
      have e1 := hd y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
      have e2 := hd z (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
      calc |f y - f z| = |(f y - f x) - (f z - f x)| := by ring_nf
        _ ≤ |f y - f x| + |f z - f x| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add e1 e2
        _ = ε := by ring)

end Chapter08
end Spivak
