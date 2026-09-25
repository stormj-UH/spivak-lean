/-
# Spivak, *Calculus*, Chapter 5: the remaining problems

Problems of Chapter 5 not already in `Chapter05.lean` / `Chapter05Problems.lean`:

* 4(ii)–(vi) and 27(ii)–(vi): limits and one-sided limits of the functions of
  Problem 4-17 (`x − [x]`, `√(x − [x])`, `[x] + √(x − [x])`, `[1/x]`, `1/[1/x]`);
* 5 and 28 (and the descriptions of Problem 4-19): the functions defined by
  decimal expansions, with Spivak's convention (expansions ending in 9's) and
  with the other one (ending in 0's);
* 10(c), (d); 12(b); 16(b) for `min`; the converse of 22; 23(c); 25(iii), (iv);
  32; the converses in 34 and 36(c); 36(a); 38(a).
-/
import SpivakCalculus.Chapter05Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter05

open Set Real Filter Topology

/-! ## Problem 10(c), (d) -/

/-- A real cube root. -/
theorem exists_cube_root (y : ℝ) : ∃ x : ℝ, x ^ 3 = y := by
  have hroot : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / 3)) ^ 3 = t := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  rcases le_or_gt 0 y with h | h
  · exact ⟨_, hroot y h⟩
  · exact ⟨-((-y) ^ ((1 : ℝ) / 3)), by rw [neg_pow, hroot (-y) (by linarith)]; ring⟩

/-- Problem 10(c): `lim_{x→0} f(x) = lim_{x→0} f(x³)` (each exists iff the other
does, and then they are equal). -/
theorem problem10_c {f : ℝ → ℝ} {l : ℝ} :
    ApproachesLimit f 0 l ↔ ApproachesLimit (fun x => f (x ^ 3)) 0 l := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨min 1 δ, by positivity, fun x hx0 hx => ?_⟩
    rw [sub_zero] at hx0 hx
    have h1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have h2 : |x| < δ := lt_of_lt_of_le hx (min_le_right _ _)
    have hx3 : |x ^ 3| ≤ |x| := by
      rw [abs_pow]; nlinarith [abs_nonneg x, sq_nonneg |x|, mul_nonneg (abs_nonneg x) (abs_nonneg x)]
    exact hd (x ^ 3) (by rw [sub_zero, abs_pow]; positivity) (by rw [sub_zero]; linarith)
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ ^ 3, by positivity, fun y hy0 hy => ?_⟩
    rw [sub_zero] at hy0 hy
    obtain ⟨x, rfl⟩ := exists_cube_root y
    rw [abs_pow] at hy0 hy
    have hx0 : 0 < |x| := by
      rcases (abs_nonneg x).lt_or_eq with h | h
      · exact h
      · rw [← h] at hy0; simp at hy0
    have hxδ : |x| < δ := lt_of_pow_lt_pow_left₀ 3 hδ.le hy
    have := hd x (by rwa [sub_zero]) (by rwa [sub_zero])
    exact this

/-- Problem 10(d): `f(x) = 1` for `x > 0`, `0` otherwise: `lim_{x→0} f(x²)` exists
(it is `1`) but `lim_{x→0} f(x)` does not. -/
theorem problem10_d :
    let f : ℝ → ℝ := fun x => if 0 < x then 1 else 0
    ApproachesLimit (fun x => f (x ^ 2)) 0 1 ∧ ¬ ∃ l, ApproachesLimit f 0 l := by
  intro f
  refine ⟨fun ε hε => ⟨1, one_pos, fun x hx0 _ => ?_⟩, ?_⟩
  · rw [sub_zero] at hx0
    have : 0 < x ^ 2 := by rw [← sq_abs]; positivity
    simp [f, this, hε]
  · rintro ⟨l, hl⟩
    obtain ⟨δ, hδ, hd⟩ := hl (1 / 2) (by norm_num)
    have h1 := hd (δ / 2) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
      (by rw [sub_zero, abs_of_pos (by positivity)]; linarith)
    have h2 := hd (-(δ / 2)) (by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; positivity)
      (by rw [sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
    simp only [f, show (0:ℝ) < δ / 2 by positivity, if_true,
      show ¬ (0:ℝ) < -(δ / 2) by linarith, if_false] at h1 h2
    have := abs_sub_abs_le_abs_sub (1 - l) (0 - l)
    rw [abs_lt] at h1 h2; linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Problem 12(b) -/

/-- Problem 12(b): the hypothesis of 12(a) can be weakened to `f(x) ≤ g(x)` for
`x` near `a` (`0 < |x − a| < δ`). -/
theorem problem12_b {f g : ℝ → ℝ} {a l m δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hle : ∀ x, 0 < |x - a| → |x - a| < δ₀ → f x ≤ g x)
    (hf : ApproachesLimit f a l) (hg : ApproachesLimit g a m) : l ≤ m := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ((l - m) / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg ((l - m) / 2) (by linarith)
  set δ := min δ₀ (min δ₁ δ₂)
  have hδ : 0 < δ := by positivity
  have hx0 : 0 < |a + δ / 2 - a| := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; positivity
  have hxδ : |a + δ / 2 - a| < δ := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
  have e1 := h₁ _ hx0 (lt_of_lt_of_le hxδ (le_trans (min_le_right _ _) (min_le_left _ _)))
  have e2 := h₂ _ hx0 (lt_of_lt_of_le hxδ (le_trans (min_le_right _ _) (min_le_right _ _)))
  have e3 := hle _ hx0 (lt_of_lt_of_le hxδ (min_le_left _ _))
  rw [abs_lt] at e1 e2
  linarith [e1.1, e2.2]

/-! ## Problem 16(b) for `min` -/

/-- Problem 16(b), the `min` half: `lim min(f, g) = min(lim f, lim g)`. -/
theorem problem16_b_min {f g : ℝ → ℝ} {a l m : ℝ} (hf : ApproachesLimit f a l)
    (hg : ApproachesLimit g a m) : ApproachesLimit (fun x => min (f x) (g x)) a (min l m) := by
  have hf' := theorem2_mul (const_approaches (-1) a) hf
  have hg' := theorem2_mul (const_approaches (-1) a) hg
  have := theorem2_mul (const_approaches (-1) a) (problem16_b_max hf' hg')
  have e : ∀ u v : ℝ, min u v = -1 * max (-1 * u) (-1 * v) := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  convert this using 1
  · funext x; exact e _ _
  · exact e _ _

/-! ## Problem 23(c) -/

/-- Problem 23(c): if neither `lim_{x→0} f(x)` exists and is `≠ 0`, nor
`lim_{x→0} |f(x)| = ∞`, then there is a `g` without a limit at `0` for which
`lim_{x→0} f(x)g(x)` exists. -/
theorem problem23_c {f : ℝ → ℝ} (ha : ¬ ∃ L, L ≠ 0 ∧ ApproachesLimit f 0 L)
    (hb : ¬ ApproachesInfinity (fun x => |f x|) 0) :
    ∃ g : ℝ → ℝ, (¬ ∃ m, ApproachesLimit g 0 m) ∧ ∃ k, ApproachesLimit (fun x => f x * g x) 0 k := by
  by_cases H : ∃ ε > 0, ∃ δ > 0, ∀ x, 0 < |x| → |x| < δ → ε < |f x|
  · -- Case (1): `|f| > ε` near `0`; take `g = 1/f`
    obtain ⟨ε, hε, δ, hδ, hfε⟩ := H
    refine ⟨fun x => 1 / f x, ?_, 1, ?_⟩
    · rintro ⟨m, hm⟩
      by_cases hm0 : m = 0
      · subst hm0
        apply hb
        intro N
        obtain ⟨δ', hδ', hd⟩ := hm (1 / (|N| + 1)) (by positivity)
        refine ⟨min δ δ', lt_min hδ hδ', fun x hx0 hx => ?_⟩
        rw [sub_zero] at hx0 hx
        have hfx := hfε x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
        have := hd x (by rwa [sub_zero]) (by rw [sub_zero]; exact lt_of_lt_of_le hx (min_le_right _ _))
        rw [sub_zero, abs_div, abs_one] at this
        have hpos : 0 < |f x| := by linarith
        rw [div_lt_div_iff₀ hpos (by positivity), one_mul, one_mul] at this
        linarith [le_abs_self N]
      · apply ha
        refine ⟨1 / m, one_div_ne_zero hm0, ?_⟩
        have := theorem2_inv hm hm0
        refine problem11 hδ (fun x hx0 hx => ?_) this
        rw [sub_zero] at hx0 hx
        have : f x ≠ 0 := by
          have := hfε x hx0 hx; intro h; rw [h, abs_zero] at this; linarith
        simp [this]
    · refine problem11 hδ (fun x hx0 hx => ?_) (const_approaches 1 0)
      rw [sub_zero] at hx0 hx
      have : f x ≠ 0 := by
        have := hfε x hx0 hx; intro h; rw [h, abs_zero] at this; linarith
      simp [this]
  · -- Case (2): arbitrarily small `x` with `|f x|` arbitrarily small
    push_neg at H
    have H' : ∀ n : ℕ, ∃ x : ℝ, 0 < |x| ∧ |x| < 1 / (n + 1) ∧ |f x| ≤ 1 / (n + 1) :=
      fun n => H _ (by positivity) _ (by positivity)
    choose xs hxs0 hxs1 hxs2 using H'
    classical
    let S : Set ℝ := Set.range xs
    refine ⟨fun x => if x ∈ S then 1 else 0, ?_, 0, ?_⟩
    · rintro ⟨m, hm⟩
      obtain ⟨δ, hδ, hd⟩ := hm (1 / 2) (by norm_num)
      -- a point of `S` close to `0`
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have hxn : |xs n| < δ := by
        refine lt_trans (hxs1 n) ?_
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ] at hn; nlinarith
      have e1 := hd (xs n) (by rw [sub_zero]; exact hxs0 n) (by rwa [sub_zero])
      simp only [S, Set.mem_range, exists_apply_eq_apply, if_true] at e1
      -- a point outside the countable set `S` close to `0`
      have hdense : Dense Sᶜ := (Set.countable_range xs).dense_compl ℝ
      obtain ⟨y, hyS, hy⟩ := hdense.exists_mem_open isOpen_Ioo
        (show (Ioo 0 δ).Nonempty from ⟨δ / 2, by positivity, by linarith⟩)
      have e2 := hd y (by rw [sub_zero, abs_of_pos hy.1]; exact hy.1)
        (by rw [sub_zero, abs_of_pos hy.1]; exact hy.2)
      simp only [show y ∉ S from hyS, if_false] at e2
      rw [abs_lt] at e1 e2; linarith [e1.1, e2.2]
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hmin' : ∀ N : ℕ, ∃ δ > 0, ∀ n ≤ N, δ ≤ |xs n| := by
        intro N
        induction N with
        | zero => exact ⟨|xs 0|, hxs0 0, fun n hn => by rw [Nat.le_zero.mp hn]⟩
        | succ N ih =>
          obtain ⟨δ, hδ, h⟩ := ih
          refine ⟨min δ |xs (N + 1)|, lt_min hδ (hxs0 _), fun n hn => ?_⟩
          rcases Nat.lt_or_eq_of_le hn with h' | h'
          · exact le_trans (min_le_left _ _) (h n (Nat.lt_succ_iff.mp h'))
          · rw [h']; exact min_le_right _ _
      obtain ⟨δ, hδ, hδN⟩ := hmin' N
      refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
      rw [sub_zero] at hx0 hx
      by_cases hxS : x ∈ S
      · obtain ⟨n, rfl⟩ := hxS
        simp only [S, Set.mem_range, exists_apply_eq_apply, if_true, mul_one, sub_zero]
        have hnN : N < n := by
          by_contra h; push_neg at h; exact absurd (hδN n h) (not_le.mpr hx)
        refine lt_of_le_of_lt (hxs2 n) ?_
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hN
        have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hnN
        nlinarith
      · simp only [hxS, if_false, mul_zero, sub_zero, abs_zero]; exact hε

/-! ## Problem 22, the converse -/

/-- Problem 22, the "only if" direction: if `lim (f + g)` fails to exist whenever
`lim g` fails to exist, then `lim_{x→0} f(x)` exists (otherwise take `g = −f`). -/
theorem problem22_converse {f : ℝ → ℝ}
    (h : ∀ g : ℝ → ℝ, (¬ ∃ m, ApproachesLimit g 0 m) → ¬ ∃ k, ApproachesLimit (fun x => f x + g x) 0 k) :
    ∃ l, ApproachesLimit f 0 l := by
  by_contra hf
  apply h (fun x => -f x)
  · rintro ⟨m, hm⟩
    exact hf ⟨-m, by simpa using theorem2_mul (const_approaches (-1) 0) hm⟩
  · exact ⟨0, by simpa using const_approaches (0:ℝ) 0⟩

/-! ## Problem 25(iii), (iv) -/

/-- Problem 25(iii): `|f(x) − l| < 5δ` in place of `< δ` gives an equivalent
definition. -/
theorem problem25_iii {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔
      ∀ δ > 0, ∃ ε > 0, ∀ x, 0 < |x - a| → |x - a| < ε → |f x - l| < 5 * δ := by
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, hd⟩ := h δ hδ
    exact ⟨ε, hε, fun x h1 h2 => by linarith [hd x h1 h2]⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h (ε / 5) (by positivity)
    exact ⟨δ, hδ, fun x h1 h2 => by linarith [hd x h1 h2]⟩

/-- Problem 25(iv): `0 < |x − a| < ε/10` in place of `< ε` gives an equivalent
definition. -/
theorem problem25_iv {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔
      ∀ δ > 0, ∃ ε > 0, ∀ x, 0 < |x - a| → |x - a| < ε / 10 → |f x - l| < δ := by
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, hd⟩ := h δ hδ
    exact ⟨ε, hε, fun x h1 h2 => hd x h1 (by linarith)⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ / 10, by positivity, hd⟩

/-! ## Problems 34 and 36(c): the converses -/

/-- Problem 34, converse: `lim_{x→0⁺} f(1/x) = l` implies `lim_{x→∞} f(x) = l`. -/
theorem problem34_converse {f : ℝ → ℝ} {l : ℝ} (h : ApproachesAbove (fun x => f (1 / x)) 0 l) :
    ApproachesAtTop f l := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨1 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have := hd (1 / x) (by rw [sub_zero]; positivity) (by
    rw [sub_zero, div_lt_iff₀ hx0]; rw [div_lt_iff₀ hδ] at hx; linarith)
  simpa using this

/-- Problem 36(c), converse: `lim_{x→0⁻} f(1/x) = l` implies
`lim_{x→−∞} f(x) = l`. -/
theorem problem36_c_converse {f : ℝ → ℝ} {l : ℝ} (h : ApproachesBelow (fun x => f (1 / x)) 0 l) :
    ApproachesAtBot f l := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨-(1 / δ), fun x hx => ?_⟩
  have hx0 : x < 0 := lt_trans hx (by rw [neg_lt_zero]; positivity)
  have h1 : 1 / x < 0 := one_div_neg.mpr hx0
  have := hd (1 / x) (by rw [zero_sub]; linarith) (by
    rw [zero_sub, neg_lt]
    rw [lt_div_iff_of_neg hx0]
    have : 1 / δ < -x := by linarith
    rw [div_lt_iff₀ hδ] at this; linarith)
  simpa using this

/-! ## Problem 38(a) -/

/-- `lim_{x→a⁻} f(x) = ∞`. -/
def ApproachesInfinityBelow (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < a - x → a - x < δ → N < f x

/-- `lim_{x→a} f(x) = −∞`. -/
def ApproachesNegInfinity (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f x < N

/-- `lim_{x→−∞} f(x) = ∞`. -/
def ApproachesInfinityAtBot (f : ℝ → ℝ) : Prop := ∀ N : ℝ, ∃ M : ℝ, ∀ x, x < M → N < f x

/-- Problem 38(a): with the definitions of `lim_{x→a⁺} f(x) = ∞` and
`lim_{x→a⁻} f(x) = ∞`, `lim_{x→a} f(x) = ∞` holds exactly when both one-sided
statements do; and `lim f = −∞` means `lim (−f) = ∞`.  (Similarly one defines
the symbols with `x → ±∞`, e.g. `ApproachesInfinityAtTop`,
`ApproachesInfinityAtBot`.) -/
theorem problem38_a {f : ℝ → ℝ} {a : ℝ} :
    (ApproachesInfinity f a ↔ ApproachesInfinityAbove f a ∧ ApproachesInfinityBelow f a) ∧
      (ApproachesNegInfinity f a ↔ ApproachesInfinity (fun x => -f x) a) ∧
      (ApproachesInfinityAtBot f ↔ ApproachesInfinityAtTop (fun x => f (-x))) := by
  refine ⟨⟨fun h => ⟨fun N => ?_, fun N => ?_⟩, fun ⟨h1, h2⟩ N => ?_⟩, ⟨fun h N => ?_, fun h N => ?_⟩,
    ⟨fun h N => ?_, fun h N => ?_⟩⟩
  · obtain ⟨δ, hδ, hd⟩ := h N
    exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_pos h1]; exact h1) (by rw [abs_of_pos h1]; exact h2)⟩
  · obtain ⟨δ, hδ, hd⟩ := h N
    exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_sub_comm, abs_of_pos h1]; exact h1)
      (by rw [abs_sub_comm, abs_of_pos h1]; exact h2)⟩
  · obtain ⟨δ₁, hδ₁, hd₁⟩ := h1 N
    obtain ⟨δ₂, hδ₂, hd₂⟩ := h2 N
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx0 hx => ?_⟩
    rcases lt_or_gt_of_ne (abs_pos.mp hx0) with h | h
    · rw [abs_of_neg h] at hx
      exact hd₂ x (by linarith) (by linarith [min_le_right δ₁ δ₂])
    · rw [abs_of_pos h] at hx
      exact hd₁ x h (by linarith [min_le_left δ₁ δ₂])
  · obtain ⟨δ, hδ, hd⟩ := h (-N)
    exact ⟨δ, hδ, fun x h1 h2 => by linarith [hd x h1 h2]⟩
  · obtain ⟨δ, hδ, hd⟩ := h (-N)
    exact ⟨δ, hδ, fun x h1 h2 => by linarith [hd x h1 h2]⟩
  · obtain ⟨M, hM⟩ := h N
    exact ⟨-M, fun x hx => hM (-x) (by linarith)⟩
  · obtain ⟨M, hM⟩ := h N
    exact ⟨-M, fun x hx => by simpa using hM (-x) (by linarith)⟩

/-! ## Problems 32 and 36(a): rational functions at `±∞` -/

theorem atTop_iff_tendsto {f : ℝ → ℝ} {l : ℝ} : ApproachesAtTop f l ↔ Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun x hx => by rw [Real.dist_eq]; exact hN x (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => by rw [← Real.dist_eq]; exact hN x hx.le⟩

open Polynomial in
/-- Problem 32: for polynomials `p` (degree `n`, leading coefficient `aₙ ≠ 0`)
and `q` (degree `m`, leading coefficient `bₘ ≠ 0`), `lim_{x→∞} p(x)/q(x)` exists
iff `m ≥ n`; it is `aₙ/bₘ` when `m = n` and `0` when `m > n`. -/
theorem problem32 {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((∃ l, ApproachesAtTop (fun x => p.eval x / q.eval x) l) ↔ p.natDegree ≤ q.natDegree) ∧
      (p.natDegree = q.natDegree →
        ApproachesAtTop (fun x => p.eval x / q.eval x) (p.leadingCoeff / q.leadingCoeff)) ∧
      (p.natDegree < q.natDegree → ApproachesAtTop (fun x => p.eval x / q.eval x) 0) := by
  have heq : p.natDegree = q.natDegree →
      ApproachesAtTop (fun x => p.eval x / q.eval x) (p.leadingCoeff / q.leadingCoeff) := by
    intro h
    rw [atTop_iff_tendsto]
    exact Polynomial.div_tendsto_leadingCoeff_div_of_degree_eq p q
      (by rw [degree_eq_natDegree hp, degree_eq_natDegree hq, h])
  have hlt : p.natDegree < q.natDegree → ApproachesAtTop (fun x => p.eval x / q.eval x) 0 := by
    intro h
    rw [atTop_iff_tendsto]
    exact Polynomial.div_tendsto_zero_of_degree_lt p q
      (by rw [degree_eq_natDegree hp, degree_eq_natDegree hq]; exact_mod_cast h)
  refine ⟨⟨fun ⟨l, hl⟩ => ?_, fun h => ?_⟩, heq, hlt⟩
  · by_contra hgt
    push_neg at hgt
    have habs := Polynomial.abs_div_tendsto_atTop_of_degree_gt p q
      (by rw [degree_eq_natDegree hp, degree_eq_natDegree hq]; exact_mod_cast hgt) hq
    rw [atTop_iff_tendsto] at hl
    exact not_tendsto_nhds_of_tendsto_atTop habs _ (hl.abs)
  · rcases h.lt_or_eq with h | h
    · exact ⟨0, hlt h⟩
    · exact ⟨_, heq h⟩

open Polynomial in
/-- Problem 36(a): `lim_{x→−∞} p(x)/q(x)`: exactly as at `+∞` — it exists iff
`m ≥ n`, and is `aₙ/bₘ` for `m = n`, `0` for `m > n`. -/
theorem problem36_a {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((∃ l, ApproachesAtBot (fun x => p.eval x / q.eval x) l) ↔ p.natDegree ≤ q.natDegree) ∧
      (p.natDegree = q.natDegree →
        ApproachesAtBot (fun x => p.eval x / q.eval x) (p.leadingCoeff / q.leadingCoeff)) ∧
      (p.natDegree < q.natDegree → ApproachesAtBot (fun x => p.eval x / q.eval x) 0) := by
  -- reflect: `x ↦ −x` turns `p` into `p ∘ (−X)`
  have hX : (-X : ℝ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  have hXl : (-X : ℝ[X]).leadingCoeff = -1 := by rw [leadingCoeff_neg, leadingCoeff_X]
  have hlc : ∀ r : ℝ[X], (r.comp (-X)).leadingCoeff = r.leadingCoeff * (-1) ^ r.natDegree := by
    intro r; rw [leadingCoeff_comp (by rw [hX]; norm_num), hXl]
  have hnd : ∀ r : ℝ[X], (r.comp (-X)).natDegree = r.natDegree := by
    intro r; rw [natDegree_comp, hX, mul_one]
  have hne : ∀ r : ℝ[X], r ≠ 0 → r.comp (-X) ≠ 0 := by
    intro r hr h
    have := hlc r
    rw [h, leadingCoeff_zero] at this
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hr) (pow_ne_zero _ (by norm_num)) this.symm
  have key : ∀ l, ApproachesAtBot (fun x => p.eval x / q.eval x) l ↔
      ApproachesAtTop (fun x => (p.comp (-X)).eval x / (q.comp (-X)).eval x) l := by
    intro l
    rw [problem36_b]
    simp only [eval_comp, eval_neg, eval_X, neg_neg]
  obtain ⟨h1, h2, h3⟩ := problem32 (hne p hp) (hne q hq)
  rw [hnd, hnd] at h1 h2 h3
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · simp only [key]; exact h1
  · rw [key]
    have := h2 h
    rwa [hlc, hlc, h, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))] at this
  · rw [key]; exact h3 h

/-! ## One-sided limits: tools -/

theorem above_unique {f : ℝ → ℝ} {a L M : ℝ} (hL : ApproachesAbove f a L)
    (hM : ApproachesAbove f a M) : L = M := by
  by_contra hne
  have hpos : 0 < |L - M| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁, h₁⟩ := hL _ hpos
  obtain ⟨δ₂, hδ₂, h₂⟩ := hM _ hpos
  set x := a + min δ₁ δ₂ / 2
  have hx0 : 0 < x - a := by simp only [x]; have := lt_min hδ₁ hδ₂; linarith
  have e1 := h₁ x hx0 (by simp only [x]; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂])
  have e2 := h₂ x hx0 (by simp only [x]; linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂])
  have := abs_sub_le L (f x) M
  rw [abs_sub_comm L (f x)] at this
  linarith

theorem below_unique {f : ℝ → ℝ} {a L M : ℝ} (hL : ApproachesBelow f a L)
    (hM : ApproachesBelow f a M) : L = M := by
  by_contra hne
  have hpos : 0 < |L - M| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁, h₁⟩ := hL _ hpos
  obtain ⟨δ₂, hδ₂, h₂⟩ := hM _ hpos
  set x := a - min δ₁ δ₂ / 2
  have hx0 : 0 < a - x := by simp only [x]; have := lt_min hδ₁ hδ₂; linarith
  have e1 := h₁ x hx0 (by simp only [x]; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂])
  have e2 := h₂ x hx0 (by simp only [x]; linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂])
  have := abs_sub_le L (f x) M
  rw [abs_sub_comm L (f x)] at this
  linarith

/-- Given both one-sided limits, the limit exists iff they agree. -/
theorem lim_exists_iff {f : ℝ → ℝ} {a L M : ℝ} (hL : ApproachesAbove f a L)
    (hM : ApproachesBelow f a M) : (∃ l, ApproachesLimit f a l) ↔ L = M := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨h1, h2⟩ := problem29.mp hl
    rw [above_unique hL h1, below_unique hM h2]
  · rintro rfl; exact ⟨L, problem29.mpr ⟨hL, hM⟩⟩

theorem above_of_eq_cont {f g : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ x, a < x → x < a + δ → f x = g x) (hg : ContinuousAt g a) :
    ApproachesAbove f a (g a) := by
  intro ε hε
  obtain ⟨η, hη, hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη, fun x h1 h2 => ?_⟩
  rw [heq x (by linarith) (by linarith [min_le_left δ η])]
  have := hd (x := x) (by rw [Real.dist_eq, abs_of_pos h1]; linarith [min_le_right δ η])
  rwa [Real.dist_eq] at this

theorem below_of_eq_cont {f g : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ x, a - δ < x → x < a → f x = g x) (hg : ContinuousAt g a) :
    ApproachesBelow f a (g a) := by
  intro ε hε
  obtain ⟨η, hη, hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη, fun x h1 h2 => ?_⟩
  rw [heq x (by linarith [min_le_left δ η]) (by linarith)]
  have := hd (x := x) (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1]; linarith [min_le_right δ η])
  rwa [Real.dist_eq] at this

theorem floor_right {a x : ℝ} (h1 : a ≤ x) (h2 : x < ⌊a⌋ + 1) : ⌊x⌋ = ⌊a⌋ :=
  Int.floor_eq_iff.mpr ⟨le_trans (Int.floor_le a) h1, h2⟩

theorem floor_left {a x : ℝ} (h1 : (⌈a⌉ : ℝ) - 1 < x) (h2 : x < a) : ⌊x⌋ = ⌈a⌉ - 1 := by
  rw [Int.floor_eq_iff]; push_cast
  exact ⟨h1.le, by linarith [Int.le_ceil a]⟩

theorem ceil_sub_one_lt (a : ℝ) : (⌈a⌉ : ℝ) - 1 < a := by linarith [Int.ceil_lt_add_one a]

theorem ceil_eq_floor_add_one_iff (t : ℝ) : ⌈t⌉ = ⌊t⌋ + 1 ↔ ¬ ∃ n : ℤ, t = n := by
  constructor
  · rintro h ⟨n, rfl⟩; simp at h
  · intro h
    have hlt : (⌊t⌋ : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (fun e => h ⟨⌊t⌋, e.symm⟩)
    have h1 : ⌈t⌉ ≤ ⌊t⌋ + 1 := Int.ceil_le.mpr (by push_cast; linarith [Int.lt_floor_add_one t])
    have h2 : ⌊t⌋ < ⌈t⌉ := by
      have : (⌊t⌋ : ℝ) < ⌈t⌉ := lt_of_lt_of_le hlt (Int.le_ceil t)
      exact_mod_cast this
    omega

/-- Near `a ≠ 0`, to the right, `1/x` lies just below `1/a`. -/
theorem inv_right {a η : ℝ} (ha : a ≠ 0) (hη : 0 < η) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → 1 / a - η < 1 / x ∧ 1 / x < 1 / a := by
  have hc : ContinuousAt (fun x : ℝ => 1 / x) a := by fun_prop (disch := exact ha)
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨min δ₁ |a|, lt_min hδ₁ (abs_pos.mpr ha), fun x h1 h2 => ⟨?_, ?_⟩⟩
  · have := hd (x := x) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left δ₁ |a|])
    rw [Real.dist_eq, abs_lt] at this; linarith [this.1]
  · rcases lt_or_gt_of_ne ha with h | h
    · have hx : x < 0 := by
        have := min_le_right δ₁ |a|; rw [abs_of_neg h] at this h2; linarith
      exact one_div_lt_one_div_of_neg_of_lt hx h1
    · exact one_div_lt_one_div_of_lt h h1

/-- Near `a ≠ 0`, to the left, `1/x` lies just above `1/a`. -/
theorem inv_left {a η : ℝ} (ha : a ≠ 0) (hη : 0 < η) :
    ∃ δ > 0, ∀ x, a - δ < x → x < a → 1 / a < 1 / x ∧ 1 / x < 1 / a + η := by
  have hc : ContinuousAt (fun x : ℝ => 1 / x) a := by fun_prop (disch := exact ha)
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨min δ₁ |a|, lt_min hδ₁ (abs_pos.mpr ha), fun x h1 h2 => ⟨?_, ?_⟩⟩
  · rcases lt_or_gt_of_ne ha with h | h
    · exact one_div_lt_one_div_of_neg_of_lt h h2
    · have hx : 0 < x := by
        have := min_le_right δ₁ |a|; rw [abs_of_pos h] at this h1; linarith
      exact one_div_lt_one_div_of_lt hx h2
  · have hxa : dist x a < δ₁ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith [min_le_left δ₁ |a|]
    have := hd hxa
    rw [Real.dist_eq, abs_lt] at this; linarith [this.2]

/-! ## Problems 27 and 4: the functions of Problem 4-17 -/

/-- Problem 27(ii): `x − [x]` has right limit `a − [a]` and left limit
`a − ([a⁺] − 1)` (`= a − [a]` unless `a` is an integer, where it is `1`),
where `⌈a⌉` is the least integer `≥ a`. -/
theorem problem27_ii (a : ℝ) :
    ApproachesAbove (fun x => x - ⌊x⌋) a (a - ⌊a⌋) ∧
      ApproachesBelow (fun x => x - ⌊x⌋) a (a - (⌈a⌉ - 1)) := by
  constructor
  · exact above_of_eq_cont (g := fun x => x - ⌊a⌋) (δ := ⌊a⌋ + 1 - a) (by linarith [Int.lt_floor_add_one a])
      (fun x h1 h2 => by rw [floor_right h1.le (by linarith)]) (by fun_prop)
  · exact below_of_eq_cont (g := fun x => x - (⌈a⌉ - 1)) (δ := a - (⌈a⌉ - 1)) (by linarith [ceil_sub_one_lt a])
      (fun x h1 h2 => by rw [floor_left (by linarith) h2]; push_cast; ring) (by fun_prop)

/-- Problem 27(iii): `√(x − [x])` has right limit `√(a − [a])` and left limit
`√(a − (⌈a⌉ − 1))`. -/
theorem problem27_iii (a : ℝ) :
    ApproachesAbove (fun x => √(x - ⌊x⌋)) a (√(a - ⌊a⌋)) ∧
      ApproachesBelow (fun x => √(x - ⌊x⌋)) a (√(a - (⌈a⌉ - 1))) := by
  constructor
  · exact above_of_eq_cont (g := fun x => √(x - ⌊a⌋)) (δ := ⌊a⌋ + 1 - a) (by linarith [Int.lt_floor_add_one a])
      (fun x h1 h2 => by rw [floor_right h1.le (by linarith)]) (by fun_prop)
  · exact below_of_eq_cont (g := fun x => √(x - (⌈a⌉ - 1))) (δ := a - (⌈a⌉ - 1)) (by linarith [ceil_sub_one_lt a])
      (fun x h1 h2 => by rw [floor_left (by linarith) h2]; push_cast; ring_nf) (by fun_prop)

/-- Problem 27(iv): `[x] + √(x − [x])` has right limit `[a] + √(a − [a])` and
left limit `(⌈a⌉ − 1) + √(a − (⌈a⌉ − 1))`. -/
theorem problem27_iv (a : ℝ) :
    ApproachesAbove (fun x => ⌊x⌋ + √(x - ⌊x⌋)) a (⌊a⌋ + √(a - ⌊a⌋)) ∧
      ApproachesBelow (fun x => ⌊x⌋ + √(x - ⌊x⌋)) a ((⌈a⌉ - 1) + √(a - (⌈a⌉ - 1))) := by
  constructor
  · exact above_of_eq_cont (g := fun x => ⌊a⌋ + √(x - ⌊a⌋)) (δ := ⌊a⌋ + 1 - a) (by linarith [Int.lt_floor_add_one a])
      (fun x h1 h2 => by rw [floor_right h1.le (by linarith)]) (by fun_prop)
  · exact below_of_eq_cont (g := fun x => (⌈a⌉ - 1) + √(x - (⌈a⌉ - 1))) (δ := a - (⌈a⌉ - 1))
      (by linarith [ceil_sub_one_lt a])
      (fun x h1 h2 => by rw [floor_left (by linarith) h2]; push_cast; ring_nf) (by fun_prop)

theorem floor_inv_right {a : ℝ} (ha : a ≠ 0) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → ⌊1 / x⌋ = ⌈1 / a⌉ - 1 := by
  obtain ⟨δ, hδ, hd⟩ := inv_right ha (show 0 < 1 / a - (⌈1 / a⌉ - 1) by linarith [ceil_sub_one_lt (1 / a)])
  exact ⟨δ, hδ, fun x h1 h2 => floor_left (by linarith [(hd x h1 h2).1]) (hd x h1 h2).2⟩

theorem floor_inv_left {a : ℝ} (ha : a ≠ 0) :
    ∃ δ > 0, ∀ x, a - δ < x → x < a → ⌊1 / x⌋ = ⌊1 / a⌋ := by
  obtain ⟨δ, hδ, hd⟩ := inv_left ha (show 0 < ⌊1 / a⌋ + 1 - 1 / a by linarith [Int.lt_floor_add_one (1 / a)])
  exact ⟨δ, hδ, fun x h1 h2 => floor_right (hd x h1 h2).1.le (by linarith [(hd x h1 h2).2])⟩

/-- `[1/x]` is unbounded above near `0⁺`, so has no limit from the right. -/
theorem floor_inv_no_above : ¬ ∃ L, ApproachesAbove (fun x => (⌊1 / x⌋ : ℝ)) 0 L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL 1 one_pos
  set x := min (δ / 2) (1 / (|L| + 3))
  have hx0 : 0 < x := by positivity
  have hxδ : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx1 : |L| + 3 ≤ 1 / x := by
    rw [le_div_iff₀ hx0]; have := min_le_right (δ / 2) (1 / (|L| + 3))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have := hd x (by linarith) (by linarith)
  have hf : 1 / x - 1 < ⌊1 / x⌋ := Int.sub_one_lt_floor _
  rw [abs_lt] at this; linarith [le_abs_self L]

/-- `[1/x]` is unbounded below near `0⁻`, so has no limit from the left. -/
theorem floor_inv_no_below : ¬ ∃ L, ApproachesBelow (fun x => (⌊1 / x⌋ : ℝ)) 0 L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL 1 one_pos
  set x := -min (δ / 2) (1 / (|L| + 3))
  have hx0 : 0 < -x := by simp only [x, neg_neg]; positivity
  have hxδ : -x < δ := by
    simp only [x, neg_neg]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx1 : 1 / x ≤ -(|L| + 3) := by
    have hm := min_le_right (δ / 2) (1 / (|L| + 3))
    have hmpos : 0 < min (δ / 2) (1 / (|L| + 3)) := by positivity
    have h1m : |L| + 3 ≤ 1 / min (δ / 2) (1 / (|L| + 3)) := by
      rw [le_div_iff₀ hmpos]; rw [le_div_iff₀ (by positivity)] at hm; linarith
    have : 1 / x = -(1 / min (δ / 2) (1 / (|L| + 3))) := by simp only [x]; rw [div_neg]
    linarith
  have := hd x (by linarith) (by linarith)
  have hf : (⌊1 / x⌋ : ℝ) ≤ 1 / x := Int.floor_le _
  rw [abs_lt] at this; linarith [neg_abs_le L]

/-- Problem 27(v): for `a ≠ 0`, `[1/x]` has right limit `⌈1/a⌉ − 1` and left
limit `[1/a]` (it is locally constant on each side); at `0` neither one-sided
limit exists. -/
theorem problem27_v :
    (∀ a : ℝ, a ≠ 0 → ApproachesAbove (fun x => (⌊1 / x⌋ : ℝ)) a (⌈1 / a⌉ - 1) ∧
      ApproachesBelow (fun x => (⌊1 / x⌋ : ℝ)) a ⌊1 / a⌋) ∧
      (¬ ∃ L, ApproachesAbove (fun x => (⌊1 / x⌋ : ℝ)) 0 L) ∧
      ¬ ∃ L, ApproachesBelow (fun x => (⌊1 / x⌋ : ℝ)) 0 L := by
  refine ⟨fun a ha => ⟨?_, ?_⟩, floor_inv_no_above, floor_inv_no_below⟩
  · obtain ⟨δ, hδ, hd⟩ := floor_inv_right ha
    have := above_of_eq_cont (f := fun x => (⌊1 / x⌋ : ℝ)) (g := fun _ => ((⌈1 / a⌉ - 1 : ℤ) : ℝ)) hδ
      (fun x h1 h2 => by rw [hd x h1 h2]) continuousAt_const
    simpa using this
  · obtain ⟨δ, hδ, hd⟩ := floor_inv_left ha
    have := below_of_eq_cont (f := fun x => (⌊1 / x⌋ : ℝ)) (g := fun _ => ((⌊1 / a⌋ : ℤ) : ℝ)) hδ
      (fun x h1 h2 => by rw [hd x h1 h2]) continuousAt_const
    simpa using this

/-- `1/[1/x] → 0` as `x → 0`: `|1/[1/x]| ≤ 2|x|` for `0 < |x| < 1/2`. -/
theorem inv_floor_inv_zero : ApproachesLimit (fun x => 1 / (⌊1 / x⌋ : ℝ)) 0 0 := by
  intro ε hε
  refine ⟨min (1 / 2) (ε / 2), by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx ⊢
  have hx1 : |x| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x| < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  rcases lt_or_gt_of_ne (abs_pos.mp hx0) with h | h
  · -- `x < 0`
    rw [abs_of_neg h] at hx1 hx2
    have hi : 1 / x < 0 := one_div_neg.mpr h
    have hf : (⌊1 / x⌋ : ℝ) ≤ 1 / x := Int.floor_le _
    have hfneg : (⌊1 / x⌋ : ℝ) < 0 := lt_of_le_of_lt hf hi
    rw [abs_div, abs_one, abs_of_neg hfneg, div_lt_iff₀ (by linarith)]
    have : -(1 / x) ≤ -(⌊1 / x⌋ : ℝ) := by linarith
    have h2 : 1 ≤ -x * -(1 / x) := by rw [neg_mul_neg, mul_one_div_cancel h.ne]
    nlinarith
  · -- `x > 0`
    rw [abs_of_pos h] at hx1 hx2
    have hi : 2 < 1 / x := by rw [lt_div_iff₀ h]; linarith
    have hf : 1 / x - 1 < ⌊1 / x⌋ := Int.sub_one_lt_floor _
    have hfpos : (0 : ℝ) < ⌊1 / x⌋ := by linarith
    rw [abs_div, abs_one, abs_of_pos hfpos, div_lt_iff₀ hfpos]
    have h2 : x * (1 / x) = 1 := mul_one_div_cancel h.ne'
    nlinarith

/-- Problem 27(vi): for `a ≠ 0`, `1/[1/x]` has right limit `1/(⌈1/a⌉ − 1)` and
left limit `1/[1/a]`; at `0` it has limit `0` (from both sides).  (Spivak's
function is undefined for `x > 1`, where `[1/x] = 0`; there Lean's `1/0 = 0`
convention makes it `0`, so at `a = 1` only the left limit `1` is meaningful.) -/
theorem problem27_vi :
    (∀ a : ℝ, a ≠ 0 → ApproachesAbove (fun x => 1 / (⌊1 / x⌋ : ℝ)) a (1 / (⌈1 / a⌉ - 1)) ∧
      ApproachesBelow (fun x => 1 / (⌊1 / x⌋ : ℝ)) a (1 / ⌊1 / a⌋)) ∧
      ApproachesAbove (fun x => 1 / (⌊1 / x⌋ : ℝ)) 0 0 ∧
      ApproachesBelow (fun x => 1 / (⌊1 / x⌋ : ℝ)) 0 0 := by
  refine ⟨fun a ha => ⟨?_, ?_⟩, (problem29.mp inv_floor_inv_zero).1, (problem29.mp inv_floor_inv_zero).2⟩
  · obtain ⟨δ, hδ, hd⟩ := floor_inv_right ha
    have := above_of_eq_cont (f := fun x => 1 / (⌊1 / x⌋ : ℝ))
      (g := fun _ => 1 / ((⌈1 / a⌉ - 1 : ℤ) : ℝ)) hδ (fun x h1 h2 => by rw [hd x h1 h2]) continuousAt_const
    simpa using this
  · obtain ⟨δ, hδ, hd⟩ := floor_inv_left ha
    have := below_of_eq_cont (f := fun x => 1 / (⌊1 / x⌋ : ℝ))
      (g := fun _ => 1 / ((⌊1 / a⌋ : ℤ) : ℝ)) hδ (fun x h1 h2 => by rw [hd x h1 h2]) continuousAt_const
    simpa using this

/-- Problem 4(ii): `lim_{x→a} (x − [x])` exists iff `a` is not an integer. -/
theorem problem4_ii (a : ℝ) : (∃ l, ApproachesLimit (fun x => x - ⌊x⌋) a l) ↔ ¬ ∃ n : ℤ, a = n := by
  rw [lim_exists_iff (problem27_ii a).1 (problem27_ii a).2, ← ceil_eq_floor_add_one_iff]
  constructor
  · intro h; have : (⌈a⌉ : ℝ) = ⌊a⌋ + 1 := by linarith
    exact_mod_cast this
  · intro h; rw [h]; push_cast; ring

/-- Problem 4(iii): `lim_{x→a} √(x − [x])` exists iff `a` is not an integer. -/
theorem problem4_iii (a : ℝ) :
    (∃ l, ApproachesLimit (fun x => √(x - ⌊x⌋)) a l) ↔ ¬ ∃ n : ℤ, a = n := by
  rw [lim_exists_iff (problem27_iii a).1 (problem27_iii a).2, ← ceil_eq_floor_add_one_iff]
  have h1 : 0 ≤ a - ⌊a⌋ := by linarith [Int.floor_le a]
  have h2 : 0 ≤ a - (⌈a⌉ - 1) := by linarith [ceil_sub_one_lt a]
  rw [Real.sqrt_inj h1 h2]
  constructor
  · intro h; have : (⌈a⌉ : ℝ) = ⌊a⌋ + 1 := by linarith
    exact_mod_cast this
  · intro h; rw [h]; push_cast; ring

/-- Problem 4(iv): `lim_{x→a} ([x] + √(x − [x]))` exists for *every* `a` (the
function is continuous). -/
theorem problem4_iv (a : ℝ) : ∃ l, ApproachesLimit (fun x => ⌊x⌋ + √(x - ⌊x⌋)) a l := by
  rw [lim_exists_iff (problem27_iv a).1 (problem27_iv a).2]
  by_cases h : ∃ n : ℤ, a = n
  · obtain ⟨n, rfl⟩ := h
    simp
  · rw [(ceil_eq_floor_add_one_iff a).mpr h]; push_cast; ring_nf

/-- Problem 4(v): `lim_{x→a} [1/x]` exists iff `a ≠ 0` and `1/a` is not an
integer. -/
theorem problem4_v (a : ℝ) :
    (∃ l, ApproachesLimit (fun x => (⌊1 / x⌋ : ℝ)) a l) ↔ a ≠ 0 ∧ ¬ ∃ n : ℤ, 1 / a = n := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨fun ⟨l, hl⟩ => absurd ⟨l, (problem29.mp hl).1⟩ floor_inv_no_above, fun h => absurd rfl h.1⟩
  · rw [lim_exists_iff ((problem27_v).1 a ha).1 ((problem27_v).1 a ha).2, ← ceil_eq_floor_add_one_iff]
    simp only [ne_eq, ha, not_false_eq_true, true_and]
    constructor
    · intro h; have : (⌈1 / a⌉ : ℝ) = ⌊1 / a⌋ + 1 := by linarith
      exact_mod_cast this
    · intro h; rw [h]; push_cast; ring

/-- Problem 4(vi): `lim_{x→a} 1/[1/x]` exists at `a = 0` (it is `0`); for
`a ≠ 0, 1` it exists iff `1/a` is not an integer.  (For `a > 1` Spivak's function
is not defined near `a`; the statement is about Lean's total version.) -/
theorem problem4_vi :
    ApproachesLimit (fun x => 1 / (⌊1 / x⌋ : ℝ)) 0 0 ∧
      ∀ a : ℝ, a ≠ 0 → a ≠ 1 →
        ((∃ l, ApproachesLimit (fun x => 1 / (⌊1 / x⌋ : ℝ)) a l) ↔ ¬ ∃ n : ℤ, 1 / a = n) := by
  refine ⟨inv_floor_inv_zero, fun a ha ha1 => ?_⟩
  rw [lim_exists_iff ((problem27_vi).1 a ha).1 ((problem27_vi).1 a ha).2]
  constructor
  · rintro h ⟨n, hn⟩
    rw [hn] at h
    simp only [Int.ceil_intCast, Int.floor_intCast] at h
    have hn0 : (n : ℝ) ≠ 0 := by rw [← hn]; exact one_div_ne_zero ha
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      intro h1
      have : (n : ℝ) = 1 := by linarith
      rw [this] at hn; apply ha1; field_simp at hn; linarith
    push_cast at h
    rw [div_eq_div_iff hn1 hn0] at h
    linarith
  · intro h
    rw [(ceil_eq_floor_add_one_iff (1 / a)).mpr h]; push_cast; ring_nf

/-! ## Decimal expansions -/

/-- The `n`-th digit after the decimal point of `x`, with Spivak's convention
(terminating decimals are written ending in `9`'s): `(⌈10ⁿx⌉ − 1) mod 10`. -/
noncomputable def D9 (n : ℕ) (x : ℝ) : ℤ := (⌈(10 : ℝ) ^ n * x⌉ - 1) % 10

/-- The `n`-th digit with the other convention (decimals ending in `0`'s). -/
noncomputable def D0 (n : ℕ) (x : ℝ) : ℤ := ⌊(10 : ℝ) ^ n * x⌋ % 10

/-- `x` truncated after the `k`-th digit (Spivak's convention). -/
noncomputable def T9 (k : ℕ) (x : ℝ) : ℝ := (⌈(10 : ℝ) ^ k * x⌉ - 1) / 10 ^ k

/-- `x` truncated after the `k`-th digit (the other convention). -/
noncomputable def T0 (k : ℕ) (x : ℝ) : ℝ := ⌊(10 : ℝ) ^ k * x⌋ / 10 ^ k

theorem pow10_pos (n : ℕ) : (0 : ℝ) < 10 ^ n := by positivity

theorem T9_bounds (k : ℕ) (x : ℝ) : T9 k x < x ∧ x ≤ T9 k x + 1 / 10 ^ k := by
  have h := pow10_pos k
  have h1 := Int.ceil_lt_add_one ((10 : ℝ) ^ k * x)
  have h2 := Int.le_ceil ((10 : ℝ) ^ k * x)
  unfold T9
  constructor
  · rw [div_lt_iff₀ h]; push_cast; linarith
  · rw [← add_div, le_div_iff₀ h]; push_cast; linarith

theorem T0_bounds (k : ℕ) (x : ℝ) : T0 k x ≤ x ∧ x < T0 k x + 1 / 10 ^ k := by
  have h := pow10_pos k
  have h1 := Int.lt_floor_add_one ((10 : ℝ) ^ k * x)
  have h2 := Int.floor_le ((10 : ℝ) ^ k * x)
  unfold T0
  constructor
  · rw [div_le_iff₀ h]; linarith
  · rw [← add_div, lt_div_iff₀ h]; linarith

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_le_all (δs : ℕ → ℝ) (h : ∀ j, 0 < δs j) (N : ℕ) : ∃ δ > 0, ∀ j ≤ N, δ ≤ δs j := by
  induction N with
  | zero => exact ⟨δs 0, h 0, fun j hj => by rw [Nat.le_zero.mp hj]⟩
  | succ N ih =>
    obtain ⟨δ, hδ, hd⟩ := ih
    refine ⟨min δ (δs (N + 1)), lt_min hδ (h _), fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with h' | h'
    · exact le_trans (min_le_left _ _) (hd j (Nat.lt_succ_iff.mp h'))
    · rw [h']; exact min_le_right _ _

/-- Just to the right of `a`, the first `N` ceilings `⌈10ʲx⌉` are `⌊10ʲa⌋ + 1`. -/
theorem local_right_ceil (a : ℝ) (N : ℕ) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → ∀ j ≤ N, ⌈(10 : ℝ) ^ j * x⌉ = ⌊(10 : ℝ) ^ j * a⌋ + 1 := by
  obtain ⟨δ, hδ, hd⟩ := exists_le_all (fun j => (⌊(10 : ℝ) ^ j * a⌋ + 1 - 10 ^ j * a) / 10 ^ j)
    (fun j => div_pos (by linarith [Int.lt_floor_add_one ((10 : ℝ) ^ j * a)]) (pow10_pos j)) N
  refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
  have hj := hd j hj
  have hp := pow10_pos j
  rw [Int.ceil_eq_iff]; push_cast
  constructor
  · have : (10 : ℝ) ^ j * a < 10 ^ j * x := mul_lt_mul_of_pos_left h1 hp
    linarith [Int.floor_le ((10 : ℝ) ^ j * a)]
  · have : x - a < (⌊(10 : ℝ) ^ j * a⌋ + 1 - 10 ^ j * a) / 10 ^ j := by linarith
    rw [lt_div_iff₀ hp] at this; nlinarith

/-- Just to the left of `a` (and at `a`), `⌈10ʲx⌉ = ⌈10ʲa⌉` for `j ≤ N`. -/
theorem local_left_ceil (a : ℝ) (N : ℕ) :
    ∃ δ > 0, ∀ x, a - δ < x → x ≤ a → ∀ j ≤ N, ⌈(10 : ℝ) ^ j * x⌉ = ⌈(10 : ℝ) ^ j * a⌉ := by
  obtain ⟨δ, hδ, hd⟩ := exists_le_all (fun j => (10 ^ j * a - (⌈(10 : ℝ) ^ j * a⌉ - 1)) / 10 ^ j)
    (fun j => div_pos (by linarith [Int.ceil_lt_add_one ((10 : ℝ) ^ j * a)]) (pow10_pos j)) N
  refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
  have hj := hd j hj
  have hp := pow10_pos j
  rw [Int.ceil_eq_iff]
  constructor
  · have : a - x < (10 ^ j * a - (⌈(10 : ℝ) ^ j * a⌉ - 1)) / 10 ^ j := by linarith
    rw [lt_div_iff₀ hp] at this; nlinarith
  · have : (10 : ℝ) ^ j * x ≤ 10 ^ j * a := mul_le_mul_of_nonneg_left h2 hp.le
    linarith [Int.le_ceil ((10 : ℝ) ^ j * a)]

/-- Just to the right of `a` (and at `a`), `⌊10ʲx⌋ = ⌊10ʲa⌋` for `j ≤ N`. -/
theorem local_right_floor (a : ℝ) (N : ℕ) :
    ∃ δ > 0, ∀ x, a ≤ x → x < a + δ → ∀ j ≤ N, ⌊(10 : ℝ) ^ j * x⌋ = ⌊(10 : ℝ) ^ j * a⌋ := by
  obtain ⟨δ, hδ, hd⟩ := exists_le_all (fun j => (⌊(10 : ℝ) ^ j * a⌋ + 1 - 10 ^ j * a) / 10 ^ j)
    (fun j => div_pos (by linarith [Int.lt_floor_add_one ((10 : ℝ) ^ j * a)]) (pow10_pos j)) N
  refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
  have hj := hd j hj
  have hp := pow10_pos j
  rw [Int.floor_eq_iff]
  constructor
  · have : (10 : ℝ) ^ j * a ≤ 10 ^ j * x := mul_le_mul_of_nonneg_left h1 hp.le
    linarith [Int.floor_le ((10 : ℝ) ^ j * a)]
  · have : x - a < (⌊(10 : ℝ) ^ j * a⌋ + 1 - 10 ^ j * a) / 10 ^ j := by linarith
    rw [lt_div_iff₀ hp] at this; nlinarith

/-- Just to the left of `a`, `⌊10ʲx⌋ = ⌈10ʲa⌉ − 1` for `j ≤ N`. -/
theorem local_left_floor (a : ℝ) (N : ℕ) :
    ∃ δ > 0, ∀ x, a - δ < x → x < a → ∀ j ≤ N, ⌊(10 : ℝ) ^ j * x⌋ = ⌈(10 : ℝ) ^ j * a⌉ - 1 := by
  obtain ⟨δ, hδ, hd⟩ := exists_le_all (fun j => (10 ^ j * a - (⌈(10 : ℝ) ^ j * a⌉ - 1)) / 10 ^ j)
    (fun j => div_pos (by linarith [Int.ceil_lt_add_one ((10 : ℝ) ^ j * a)]) (pow10_pos j)) N
  refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
  have hj := hd j hj
  have hp := pow10_pos j
  rw [Int.floor_eq_iff]; push_cast
  constructor
  · have : a - x < (10 ^ j * a - (⌈(10 : ℝ) ^ j * a⌉ - 1)) / 10 ^ j := by linarith
    rw [lt_div_iff₀ hp] at this; nlinarith
  · have : (10 : ℝ) ^ j * x < 10 ^ j * a := mul_lt_mul_of_pos_left h2 hp
    linarith [Int.le_ceil ((10 : ℝ) ^ j * a)]

/-- The prefix lemma: for `x ∈ (K/10ᵐ, (K+1)/10ᵐ]` and `j ≤ m`,
`⌈10ʲx⌉ − 1 = K ÷ 10^(m−j)` — the first `j` digits of `x` are those of `K`. -/
theorem prefix_ceil {K : ℤ} {m j : ℕ} (hj : j ≤ m) {x : ℝ} (h1 : K / (10 : ℝ) ^ m < x)
    (h2 : x ≤ (K + 1) / 10 ^ m) : ⌈(10 : ℝ) ^ j * x⌉ - 1 = K / 10 ^ (m - j) := by
  have hP : (0 : ℤ) < 10 ^ (m - j) := by positivity
  set P : ℤ := 10 ^ (m - j)
  have hK := Int.mul_ediv_add_emod K P
  have hr0 := Int.emod_nonneg K hP.ne'
  have hrP := Int.emod_lt_of_pos K hP
  have hm : (10 : ℝ) ^ m = 10 ^ j * (P : ℝ) := by
    simp only [P]; push_cast; rw [← pow_add]; congr 1; omega
  have hpj := pow10_pos j
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  rw [hm] at h1 h2
  have e1 : (K : ℝ) / P < 10 ^ j * x := by
    rw [div_lt_iff₀ hPr]; rw [div_lt_iff₀ (by positivity)] at h1; linarith
  have e2 : 10 ^ j * x ≤ ((K : ℝ) + 1) / P := by
    rw [le_div_iff₀ hPr]; rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hKr : (K : ℝ) = P * (K / P : ℤ) + (K % P : ℤ) := by exact_mod_cast hK.symm
  have hq1 : ((K / P : ℤ) : ℝ) ≤ K / P := by
    rw [le_div_iff₀ hPr]; have : (0:ℝ) ≤ (K % P : ℤ) := by exact_mod_cast hr0
    nlinarith
  have hq2 : ((K : ℝ) + 1) / P ≤ ((K / P : ℤ) : ℝ) + 1 := by
    rw [div_le_iff₀ hPr]; have : ((K % P : ℤ) : ℝ) + 1 ≤ P := by exact_mod_cast hrP
    nlinarith
  have : ⌈(10 : ℝ) ^ j * x⌉ = K / P + 1 := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [this]; ring

/-- The prefix lemma, other convention: for `x ∈ [K/10ᵐ, (K+1)/10ᵐ)` and
`j ≤ m`, `⌊10ʲx⌋ = K ÷ 10^(m−j)`. -/
theorem prefix_floor {K : ℤ} {m j : ℕ} (hj : j ≤ m) {x : ℝ} (h1 : K / (10 : ℝ) ^ m ≤ x)
    (h2 : x < (K + 1) / 10 ^ m) : ⌊(10 : ℝ) ^ j * x⌋ = K / 10 ^ (m - j) := by
  have hP : (0 : ℤ) < 10 ^ (m - j) := by positivity
  set P : ℤ := 10 ^ (m - j)
  have hK := Int.mul_ediv_add_emod K P
  have hr0 := Int.emod_nonneg K hP.ne'
  have hrP := Int.emod_lt_of_pos K hP
  have hm : (10 : ℝ) ^ m = 10 ^ j * (P : ℝ) := by
    simp only [P]; push_cast; rw [← pow_add]; congr 1; omega
  have hpj := pow10_pos j
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  rw [hm] at h1 h2
  have e1 : (K : ℝ) / P ≤ 10 ^ j * x := by
    rw [div_le_iff₀ hPr]; rw [div_le_iff₀ (by positivity)] at h1; linarith
  have e2 : 10 ^ j * x < ((K : ℝ) + 1) / P := by
    rw [lt_div_iff₀ hPr]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
  have hKr : (K : ℝ) = P * (K / P : ℤ) + (K % P : ℤ) := by exact_mod_cast hK.symm
  have hq1 : ((K / P : ℤ) : ℝ) ≤ K / P := by
    rw [le_div_iff₀ hPr]; have : (0:ℝ) ≤ (K % P : ℤ) := by exact_mod_cast hr0
    nlinarith
  have hq2 : ((K : ℝ) + 1) / P ≤ ((K / P : ℤ) : ℝ) + 1 := by
    rw [div_le_iff₀ hPr]; have : ((K % P : ℤ) : ℝ) + 1 ≤ P := by exact_mod_cast hrP
    nlinarith
  rw [Int.floor_eq_iff]; constructor <;> linarith

/-- Digits after the `m`-th place of `(K + s)/10ᵐ` are those of `s`. -/
theorem shift_ceil (K : ℤ) (m j : ℕ) (s : ℝ) :
    ⌈(10 : ℝ) ^ (m + j) * ((K + s) / 10 ^ m)⌉ = 10 ^ j * K + ⌈(10 : ℝ) ^ j * s⌉ := by
  have : (10 : ℝ) ^ (m + j) * ((K + s) / 10 ^ m) = 10 ^ j * s + ((10 ^ j * K : ℤ) : ℝ) := by
    rw [pow_add]; field_simp; push_cast; ring
  rw [this, Int.ceil_add_intCast]; ring

theorem shift_floor (K : ℤ) (m j : ℕ) (s : ℝ) :
    ⌊(10 : ℝ) ^ (m + j) * ((K + s) / 10 ^ m)⌋ = 10 ^ j * K + ⌊(10 : ℝ) ^ j * s⌋ := by
  have : (10 : ℝ) ^ (m + j) * ((K + s) / 10 ^ m) = 10 ^ j * s + ((10 ^ j * K : ℤ) : ℝ) := by
    rw [pow_add]; field_simp; push_cast; ring
  rw [this, Int.floor_add_intCast]; ring

theorem shift_D9 (K : ℤ) (m j : ℕ) (hj : 1 ≤ j) (s : ℝ) :
    D9 (m + j) ((K + s) / 10 ^ m) = D9 j s := by
  unfold D9
  rw [shift_ceil]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ, show (10 : ℤ) ^ i * 10 * K + ⌈(10 : ℝ) ^ (i + 1) * s⌉ - 1 =
    (⌈(10 : ℝ) ^ (i + 1) * s⌉ - 1) + 10 * (10 ^ i * K) by ring, Int.add_mul_emod_self_left]

theorem shift_D0 (K : ℤ) (m j : ℕ) (hj : 1 ≤ j) (s : ℝ) :
    D0 (m + j) ((K + s) / 10 ^ m) = D0 j s := by
  unfold D0
  rw [shift_floor]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ, show (10 : ℤ) ^ i * 10 * K + ⌊(10 : ℝ) ^ (i + 1) * s⌋ =
    ⌊(10 : ℝ) ^ (i + 1) * s⌋ + 10 * (10 ^ i * K) by ring, Int.add_mul_emod_self_left]

/-- The repunits `1, 11, 111, …`. -/
def rep : ℕ → ℤ
  | 0 => 0
  | n + 1 => 10 * rep n + 1

theorem rep_spec (n : ℕ) : 9 * rep n = 10 ^ n - 1 := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep, pow_succ]; linarith

theorem rep_mod (n : ℕ) (hn : 1 ≤ n) : rep n % 10 = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  simp only [rep]; omega

/-- `10ʲ · (c/9) = c · rep j + c/9`. -/
theorem pow_mul_ninth (j : ℕ) (c : ℝ) : (10 : ℝ) ^ j * (c / 9) = c * (rep j : ℝ) + c / 9 := by
  have h : (9 : ℝ) * rep j = 10 ^ j - 1 := by exact_mod_cast rep_spec j
  linear_combination (-c / 9) * h

/-- Every digit of `c/9` (`c = 1, …, 8`) is `c`, in both conventions. -/
theorem digits_ninth (c : ℕ) (hc1 : 1 ≤ c) (hc8 : c ≤ 8) (j : ℕ) (hj : 1 ≤ j) :
    D9 j ((c : ℝ) / 9) = c ∧ D0 j ((c : ℝ) / 9) = c := by
  have hr := rep_mod j hj
  have hceil : ⌈(10 : ℝ) ^ j * ((c : ℝ) / 9)⌉ = c * rep j + 1 := by
    rw [pow_mul_ninth, Int.ceil_eq_iff]; push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have : (c : ℝ) ≤ 8 := by exact_mod_cast hc8
    constructor <;> linarith
  have hfloor : ⌊(10 : ℝ) ^ j * ((c : ℝ) / 9)⌋ = c * rep j := by
    rw [pow_mul_ninth, Int.floor_eq_iff]; push_cast
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have : (c : ℝ) ≤ 8 := by exact_mod_cast hc8
    constructor <;> linarith
  unfold D9 D0
  rw [hceil, hfloor]
  constructor
  · rw [add_sub_cancel_right]
    rw [Int.mul_emod, hr]; interval_cases c <;> norm_num
  · rw [Int.mul_emod, hr]; interval_cases c <;> norm_num

/-- Every open interval contains an interval `(K/10ᵐ, (K+1)/10ᵐ]`. -/
theorem exists_dec_interval {u v : ℝ} (h : u < v) :
    ∃ (m : ℕ) (K : ℤ), u < K / (10 : ℝ) ^ m ∧ (K + 1) / (10 : ℝ) ^ m < v := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / (v - u)) (by norm_num : (1 : ℝ) < 10)
  have hp := pow10_pos m
  have hvu : 0 < v - u := by linarith
  refine ⟨m, ⌊(10 : ℝ) ^ m * u⌋ + 1, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]; push_cast; linarith [Int.lt_floor_add_one ((10 : ℝ) ^ m * u)]
  · rw [div_lt_iff₀ hp]; push_cast
    rw [div_lt_iff₀ hvu] at hm
    linarith [Int.floor_le ((10 : ℝ) ^ m * u)]

/-! ### The functions of Problem 4-19 -/

/-- The positions (after the decimal point) of the digit `7`. -/
def sevens (d : ℕ → ℝ → ℤ) (x : ℝ) : Set ℕ := {n | 1 ≤ n ∧ d n x = 7}

open Classical in
/-- 4-19(iii): the number of `7`'s if finite, `0` otherwise. -/
noncomputable def cnt7 (d : ℕ → ℝ → ℤ) (x : ℝ) : ℝ :=
  if (sevens d x).Finite then ((sevens d x).ncard : ℝ) else 0

open Classical in
/-- 4-19(iv): `0` if there are finitely many `7`'s, `1` otherwise. -/
noncomputable def inf7 (d : ℕ → ℝ → ℤ) (x : ℝ) : ℝ := if (sevens d x).Finite then 0 else 1

open Classical in
/-- 4-19(v): replace all digits after the first `7` by `0`. -/
noncomputable def cut7 (d : ℕ → ℝ → ℤ) (t : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ n, 1 ≤ n ∧ d n x = 7 then t (Nat.find h) x else x

open Classical in
/-- 4-19(vi): the position of the first `1`, or `0` if there is none. -/
noncomputable def first1 (d : ℕ → ℝ → ℤ) (x : ℝ) : ℝ :=
  if h : ∃ n, 1 ≤ n ∧ d n x = 1 then (Nat.find h : ℝ) else 0

/-- The two conventions. -/
def Conv (d : ℕ → ℝ → ℤ) (t : ℕ → ℝ → ℝ) : Prop := (d = D9 ∧ t = T9) ∨ (d = D0 ∧ t = T0)

theorem conv_bound {d t} (hc : Conv d t) (k : ℕ) (x : ℝ) : |t k x - x| ≤ 1 / 10 ^ k := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := T9_bounds k x; rw [abs_le]; constructor <;> linarith
  · obtain ⟨h1, h2⟩ := T0_bounds k x; rw [abs_le]; constructor <;> linarith

/-- Just to the right of `a`, the first `N` digits (and truncations) of `x`, in
either convention, are those of `a` written with the `0`'s convention. -/
theorem loc_right {d t} (hc : Conv d t) (a : ℝ) (N : ℕ) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → ∀ j ≤ N, d j x = D0 j a ∧ t j x = T0 j a := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨δ, hδ, h⟩ := local_right_ceil a N
    refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
    have := h x h1 h2 j hj
    unfold D9 D0 T9 T0; rw [this]; push_cast; constructor <;> ring_nf
  · obtain ⟨δ, hδ, h⟩ := local_right_floor a N
    refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
    have := h x h1.le h2 j hj
    unfold D0 T0; rw [this]; exact ⟨rfl, rfl⟩

/-- Just to the left of `a`, the first `N` digits (and truncations) of `x`, in
either convention, are those of `a` written with Spivak's `9`'s convention. -/
theorem loc_left {d t} (hc : Conv d t) (a : ℝ) (N : ℕ) :
    ∃ δ > 0, ∀ x, a - δ < x → x < a → ∀ j ≤ N, d j x = D9 j a ∧ t j x = T9 j a := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨δ, hδ, h⟩ := local_left_ceil a N
    refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
    have := h x h1 h2.le j hj
    unfold D9 T9; rw [this]; exact ⟨rfl, rfl⟩
  · obtain ⟨δ, hδ, h⟩ := local_left_floor a N
    refine ⟨δ, hδ, fun x h1 h2 j hj => ?_⟩
    have := h x h1 h2 j hj
    unfold D0 D9 T0 T9; rw [this]; push_cast; exact ⟨rfl, rfl⟩

/-- The sample points `(K + c/9)/10ᵐ`: their first `m` digits are those of `K`,
all later digits are `c` (in both conventions). -/
theorem sample_digits {d t} (hc : Conv d t) (K : ℤ) (m c : ℕ) (hc1 : 1 ≤ c) (hc8 : c ≤ 8)
    (n : ℕ) (hn : 1 ≤ n) :
    d n ((K + (c : ℝ) / 9) / 10 ^ m) = if n ≤ m then (K / 10 ^ (m - n)) % 10 else c := by
  have hp := pow10_pos m
  have hc0 : (0 : ℝ) < c / 9 := by have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
                                   positivity
  have hc9 : (c : ℝ) / 9 < 1 := by
    have : (c : ℝ) ≤ 8 := by exact_mod_cast hc8
    linarith
  split_ifs with h
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold D9
      rw [prefix_ceil (K := K) h (by rw [div_lt_div_iff_of_pos_right hp]; linarith)
        (by rw [div_le_div_iff_of_pos_right hp]; linarith)]
    · unfold D0
      rw [prefix_floor (K := K) h (by rw [div_le_div_iff_of_pos_right hp]; linarith)
        (by rw [div_lt_div_iff_of_pos_right hp]; linarith)]
  · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [shift_D9 K m j (by omega), (digits_ninth c hc1 hc8 j (by omega)).1]
    · rw [shift_D0 K m j (by omega), (digits_ninth c hc1 hc8 j (by omega)).2]

theorem sample_mem {K : ℤ} {m c : ℕ} (hc1 : 1 ≤ c) (hc8 : c ≤ 8) :
    K / (10 : ℝ) ^ m < (K + (c : ℝ) / 9) / 10 ^ m ∧ (K + (c : ℝ) / 9) / 10 ^ m < (K + 1) / 10 ^ m := by
  have hp := pow10_pos m
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have : (c : ℝ) ≤ 8 := by exact_mod_cast hc8
  constructor
  · rw [div_lt_div_iff_of_pos_right hp]; linarith
  · rw [div_lt_div_iff_of_pos_right hp]; linarith

/-- The number of `7`'s among the first `m` digits of `K`'s prefix. -/
noncomputable def pc (K : ℤ) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun n => (K / 10 ^ (m - n)) % 10 = 7)).card

theorem sevens_sample_one {d t} (hc : Conv d t) (K : ℤ) (m : ℕ) :
    sevens d ((K + ((1 : ℕ) : ℝ) / 9) / 10 ^ m) =
      ↑((Finset.Icc 1 m).filter (fun n => (K / 10 ^ (m - n)) % 10 = 7)) := by
  ext n
  simp only [sevens, mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, h⟩
    rw [sample_digits hc K m 1 le_rfl (by norm_num) n hn] at h
    split_ifs at h with hnm
    · exact ⟨⟨hn, hnm⟩, h⟩
    · norm_num at h
  · rintro ⟨⟨hn, hnm⟩, h⟩
    refine ⟨hn, ?_⟩
    rw [sample_digits hc K m 1 le_rfl (by norm_num) n hn, if_pos hnm]; exact h

theorem cnt7_sample_one {d t} (hc : Conv d t) (K : ℤ) (m : ℕ) :
    cnt7 d ((K + ((1 : ℕ) : ℝ) / 9) / 10 ^ m) = pc K m ∧ inf7 d ((K + ((1 : ℕ) : ℝ) / 9) / 10 ^ m) = 0 := by
  have hs := sevens_sample_one hc K m
  have hfin : (sevens d ((K + ((1 : ℕ) : ℝ) / 9) / 10 ^ m)).Finite := by rw [hs]; exact Finset.finite_toSet _
  unfold cnt7 inf7
  rw [if_pos hfin, if_pos hfin, hs, Set.ncard_coe_finset]
  exact ⟨rfl, rfl⟩

theorem cnt7_sample_seven {d t} (hc : Conv d t) (K : ℤ) (m : ℕ) :
    cnt7 d ((K + ((7 : ℕ) : ℝ) / 9) / 10 ^ m) = 0 ∧ inf7 d ((K + ((7 : ℕ) : ℝ) / 9) / 10 ^ m) = 1 := by
  have hinf : ¬ (sevens d ((K + ((7 : ℕ) : ℝ) / 9) / 10 ^ m)).Finite := by
    intro hfin
    apply Set.Ioi_infinite m
    refine hfin.subset (fun n hn => ?_)
    simp only [mem_Ioi] at hn
    refine ⟨by omega, ?_⟩
    rw [sample_digits hc K m 7 (by norm_num) (by norm_num) n (by omega), if_neg (by omega)]; rfl
  unfold cnt7 inf7
  rw [if_neg hinf, if_neg hinf]; exact ⟨rfl, rfl⟩

theorem pc_step (K : ℤ) (m : ℕ) : pc (10 * K + 7) (m + 1) = pc K m + 1 := by
  unfold pc
  have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.filter_insert, if_pos (by simp), Finset.card_insert_of_notMem (by simp)]
  congr 2
  apply Finset.filter_congr
  intro n hn
  simp only [Finset.mem_Icc] at hn
  have : (10 * K + 7) / 10 ^ (m + 1 - n) = K / 10 ^ (m - n) := by
    rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ, mul_comm ((10 : ℤ) ^ (m - n)) 10,
      ← Int.ediv_ediv_of_nonneg (by norm_num)]
    congr 1; omega
  rw [this]

/-- Every interval contains intervals `(K/10ᵐ, (K+1)/10ᵐ]` whose prefix has at
least `M` sevens. -/
theorem many_sevens (M : ℕ) : ∀ u v : ℝ, u < v →
    ∃ (m : ℕ) (K : ℤ), u < K / (10 : ℝ) ^ m ∧ (K + 1) / (10 : ℝ) ^ m < v ∧ M ≤ pc K m := by
  induction M with
  | zero =>
    intro u v h
    obtain ⟨m, K, h1, h2⟩ := exists_dec_interval h
    exact ⟨m, K, h1, h2, Nat.zero_le _⟩
  | succ M ih =>
    intro u v h
    obtain ⟨m, K, h1, h2, h3⟩ := ih u v h
    have hp := pow10_pos m
    refine ⟨m + 1, 10 * K + 7, ?_, ?_, by rw [pc_step]; omega⟩
    · refine lt_of_lt_of_le h1 ?_
      rw [pow_succ, div_le_div_iff₀ hp (by positivity)]; push_cast; nlinarith
    · refine lt_of_le_of_lt ?_ h2
      rw [pow_succ, div_le_div_iff₀ (by positivity) hp]; push_cast; nlinarith

/-- 4-19(iii), (iv): in every open interval the number of `7`'s takes
arbitrarily large (finite) values, and there are points with infinitely many
`7`'s (so `cnt7 = 0`, `inf7 = 1`) and points with finitely many (`inf7 = 0`). -/
theorem sevens_everywhere {d t} (hc : Conv d t) {u v : ℝ} (h : u < v) :
    (∀ M : ℕ, ∃ x, u < x ∧ x < v ∧ (M : ℝ) ≤ cnt7 d x) ∧
      (∃ x, u < x ∧ x < v ∧ cnt7 d x = 0 ∧ inf7 d x = 1) ∧ (∃ x, u < x ∧ x < v ∧ inf7 d x = 0) := by
  refine ⟨fun M => ?_, ?_, ?_⟩
  · obtain ⟨m, K, h1, h2, h3⟩ := many_sevens M u v h
    obtain ⟨s1, s2⟩ := sample_mem (K := K) (m := m) (c := 1) le_rfl (by norm_num)
    refine ⟨_, lt_trans h1 s1, lt_trans s2 h2, ?_⟩
    rw [(cnt7_sample_one hc K m).1]; exact_mod_cast h3
  · obtain ⟨m, K, h1, h2⟩ := exists_dec_interval h
    obtain ⟨s1, s2⟩ := sample_mem (K := K) (m := m) (c := 7) (by norm_num) (by norm_num)
    exact ⟨_, lt_trans h1 s1, lt_trans s2 h2, cnt7_sample_seven hc K m⟩
  · obtain ⟨m, K, h1, h2⟩ := exists_dec_interval h
    obtain ⟨s1, s2⟩ := sample_mem (K := K) (m := m) (c := 1) le_rfl (by norm_num)
    exact ⟨_, lt_trans h1 s1, lt_trans s2 h2, (cnt7_sample_one hc K m).2⟩

/-- In every open interval there are points having a `1` among their digits. -/
theorem ones_everywhere {d t} (hc : Conv d t) {u v : ℝ} (h : u < v) :
    ∃ x, u < x ∧ x < v ∧ ∃ n, 1 ≤ n ∧ d n x = 1 := by
  obtain ⟨m, K, h1, h2⟩ := exists_dec_interval h
  obtain ⟨s1, s2⟩ := sample_mem (K := K) (m := m) (c := 1) le_rfl (by norm_num)
  refine ⟨_, lt_trans h1 s1, lt_trans s2 h2, m + 1, by omega, ?_⟩
  rw [sample_digits hc K m 1 le_rfl (by norm_num) (m + 1) (by omega), if_neg (by omega)]; rfl

/-! ### Pointwise facts -/

open Classical in
theorem cut7_eq {d t} {x : ℝ} {e : ℕ → ℤ} {N : ℕ} (hx : ∀ j ≤ N, d j x = e j)
    (he : ∃ k, 1 ≤ k ∧ e k = 7) (hN : Nat.find he ≤ N) : cut7 d t x = t (Nat.find he) x := by
  have hk := Nat.find_spec he
  have hex : ∃ k, 1 ≤ k ∧ d k x = 7 := ⟨Nat.find he, hk.1, by rw [hx _ hN]; exact hk.2⟩
  unfold cut7
  rw [dif_pos hex]
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨⟨hk.1, by rw [hx _ hN]; exact hk.2⟩, fun n hn ⟨h1, h2⟩ => ?_⟩
  exact Nat.find_min he hn ⟨h1, by rw [← hx n (by omega)]; exact h2⟩

open Classical in
theorem cut7_near {d t} (hc : Conv d t) {x : ℝ} {e : ℕ → ℤ} {N : ℕ} (hx : ∀ j ≤ N, d j x = e j)
    (he : ∀ k, 1 ≤ k → k ≤ N → e k ≠ 7) : |cut7 d t x - x| ≤ 1 / 10 ^ N := by
  unfold cut7
  split_ifs with h
  · have hk := Nat.find_spec h
    have hkN : N < Nat.find h := by
      by_contra hle; push_neg at hle
      exact he _ hk.1 hle (by rw [← hx _ hle]; exact hk.2)
    refine le_trans (conv_bound hc _ x) ?_
    apply one_div_le_one_div_of_le (pow10_pos N)
    exact pow_le_pow_right₀ (by norm_num) hkN.le
  · simp only [sub_self, abs_zero]; positivity

open Classical in
theorem first1_eq {d} {x : ℝ} {e : ℕ → ℤ} {N : ℕ} (hx : ∀ j ≤ N, d j x = e j)
    (he : ∃ k, 1 ≤ k ∧ e k = 1) (hN : Nat.find he ≤ N) : first1 d x = Nat.find he := by
  have hk := Nat.find_spec he
  have hex : ∃ k, 1 ≤ k ∧ d k x = 1 := ⟨Nat.find he, hk.1, by rw [hx _ hN]; exact hk.2⟩
  unfold first1
  rw [dif_pos hex]
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨⟨hk.1, by rw [hx _ hN]; exact hk.2⟩, fun n hn ⟨h1, h2⟩ => ?_⟩
  exact Nat.find_min he hn ⟨h1, by rw [← hx n (by omega)]; exact h2⟩

open Classical in
theorem first1_big {d} {x : ℝ} {e : ℕ → ℤ} {N : ℕ} (hx : ∀ j ≤ N, d j x = e j)
    (he : ∀ k, 1 ≤ k → k ≤ N → e k ≠ 1) (hx1 : ∃ k, 1 ≤ k ∧ d k x = 1) : (N : ℝ) < first1 d x := by
  unfold first1
  rw [dif_pos hx1]
  have hk := Nat.find_spec hx1
  have hkN : N < Nat.find hx1 := by
    by_contra hle; push_neg at hle
    exact he _ hk.1 hle (by rw [← hx _ hle]; exact hk.2)
  exact_mod_cast hkN

/-! ### One-sided limits -/

theorem no_above_of_unbounded {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ δ > 0, ∀ M : ℝ, ∃ x, a < x ∧ x < a + δ ∧ M ≤ f x) : ¬ ∃ L, ApproachesAbove f a L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL 1 one_pos
  obtain ⟨x, h1, h2, h3⟩ := h δ hδ (|L| + 1)
  have := hd x (by linarith) (by linarith)
  rw [abs_lt] at this; linarith [le_abs_self L]

theorem no_below_of_unbounded {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ δ > 0, ∀ M : ℝ, ∃ x, a - δ < x ∧ x < a ∧ M ≤ f x) : ¬ ∃ L, ApproachesBelow f a L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL 1 one_pos
  obtain ⟨x, h1, h2, h3⟩ := h δ hδ (|L| + 1)
  have := hd x (by linarith) (by linarith)
  rw [abs_lt] at this; linarith [le_abs_self L]

theorem no_above_of_two {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ δ > 0, (∃ x, a < x ∧ x < a + δ ∧ f x = 0) ∧ ∃ x, a < x ∧ x < a + δ ∧ f x = 1) :
    ¬ ∃ L, ApproachesAbove f a L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL (1 / 2) (by norm_num)
  obtain ⟨⟨x, h1, h2, h3⟩, ⟨y, h4, h5, h6⟩⟩ := h δ hδ
  have e1 := hd x (by linarith) (by linarith)
  have e2 := hd y (by linarith) (by linarith)
  rw [h3] at e1; rw [h6] at e2
  rw [abs_lt] at e1 e2; linarith [e1.1, e2.2]

theorem no_below_of_two {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ δ > 0, (∃ x, a - δ < x ∧ x < a ∧ f x = 0) ∧ ∃ x, a - δ < x ∧ x < a ∧ f x = 1) :
    ¬ ∃ L, ApproachesBelow f a L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL (1 / 2) (by norm_num)
  obtain ⟨⟨x, h1, h2, h3⟩, ⟨y, h4, h5, h6⟩⟩ := h δ hδ
  have e1 := hd x (by linarith) (by linarith)
  have e2 := hd y (by linarith) (by linarith)
  rw [h3] at e1; rw [h6] at e2
  rw [abs_lt] at e1 e2; linarith [e1.1, e2.2]

theorem above_of_eventually {f : ℝ → ℝ} {a L δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, a < x → x < a + δ → f x = L) : ApproachesAbove f a L := by
  intro ε hε
  exact ⟨δ, hδ, fun x h1 h2 => by rw [h x (by linarith) (by linarith), sub_self, abs_zero]; exact hε⟩

theorem below_of_eventually {f : ℝ → ℝ} {a L δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, a - δ < x → x < a → f x = L) : ApproachesBelow f a L := by
  intro ε hε
  exact ⟨δ, hδ, fun x h1 h2 => by rw [h x (by linarith) (by linarith), sub_self, abs_zero]; exact hε⟩

/-! ### Problems 5, 28 (and 4-19): digits -/

theorem digit_above {d t} (hc : Conv d t) (n : ℕ) (a : ℝ) :
    ApproachesAbove (fun x => (d n x : ℝ)) a (D0 n a) := by
  obtain ⟨δ, hδ, h⟩ := loc_right hc a n
  exact above_of_eventually hδ (fun x h1 h2 => by rw [(h x h1 h2 n le_rfl).1])

theorem digit_below {d t} (hc : Conv d t) (n : ℕ) (a : ℝ) :
    ApproachesBelow (fun x => (d n x : ℝ)) a (D9 n a) := by
  obtain ⟨δ, hδ, h⟩ := loc_left hc a n
  exact below_of_eventually hδ (fun x h1 h2 => by rw [(h x h1 h2 n le_rfl).1])

/-- The two conventions give the same `n`-th digit exactly when `10ⁿa` is not an
integer. -/
theorem D9_eq_D0_iff (n : ℕ) (a : ℝ) : D9 n a = D0 n a ↔ ¬ ∃ K : ℤ, (10 : ℝ) ^ n * a = K := by
  unfold D9 D0
  constructor
  · rintro h ⟨K, hK⟩
    rw [hK, Int.ceil_intCast, Int.floor_intCast] at h
    omega
  · intro h
    rw [(ceil_eq_floor_add_one_iff _).mpr h, add_sub_cancel_right]

theorem digit_lim_iff {d t} (hc : Conv d t) (n : ℕ) (a : ℝ) :
    (∃ l, ApproachesLimit (fun x => (d n x : ℝ)) a l) ↔ ¬ ∃ K : ℤ, (10 : ℝ) ^ n * a = K := by
  rw [lim_exists_iff (digit_above hc n a) (digit_below hc n a), ← D9_eq_D0_iff]
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; rw [h]

/-- Problem 5(a)(i): with Spivak's convention, the first digit `f(x)` has a
limit at `a` iff `10a` is not an integer (the jumps are at the points `k/10`). -/
theorem problem5_a_i (a : ℝ) :
    (∃ l, ApproachesLimit (fun x => (D9 1 x : ℝ)) a l) ↔ ¬ ∃ K : ℤ, 10 * a = K := by
  simpa using digit_lim_iff (Or.inl ⟨rfl, rfl⟩) 1 a

/-- Problem 5(a)(ii): the second digit has a limit at `a` iff `100a` is not an
integer. -/
theorem problem5_a_ii (a : ℝ) :
    (∃ l, ApproachesLimit (fun x => (D9 2 x : ℝ)) a l) ↔ ¬ ∃ K : ℤ, 100 * a = K := by
  have := digit_lim_iff (Or.inl ⟨rfl, rfl⟩) 2 a
  rwa [show (10 : ℝ) ^ 2 = 100 by norm_num] at this

/-- Problem 5(b)(i), (ii): the same answers with decimals ending in `0`'s. -/
theorem problem5_b_i_ii (a : ℝ) :
    ((∃ l, ApproachesLimit (fun x => (D0 1 x : ℝ)) a l) ↔ ¬ ∃ K : ℤ, 10 * a = K) ∧
      ((∃ l, ApproachesLimit (fun x => (D0 2 x : ℝ)) a l) ↔ ¬ ∃ K : ℤ, 100 * a = K) := by
  have h1 := digit_lim_iff (Or.inr ⟨rfl, rfl⟩) 1 a
  have h2 := digit_lim_iff (Or.inr ⟨rfl, rfl⟩) 2 a
  rw [pow_one] at h1
  rw [show (10 : ℝ) ^ 2 = 100 by norm_num] at h2
  exact ⟨h1, h2⟩

/-- Problem 28(a)(i), (ii) and 28(b)(i), (ii): the digit functions have both
one-sided limits everywhere, in either convention: from the right the digit of
`a` written with `0`'s, from the left the digit written with `9`'s. -/
theorem problem28_i_ii (n : ℕ) (a : ℝ) :
    (ApproachesAbove (fun x => (D9 n x : ℝ)) a (D0 n a) ∧
      ApproachesBelow (fun x => (D9 n x : ℝ)) a (D9 n a)) ∧
    (ApproachesAbove (fun x => (D0 n x : ℝ)) a (D0 n a) ∧
      ApproachesBelow (fun x => (D0 n x : ℝ)) a (D9 n a)) :=
  ⟨⟨digit_above (Or.inl ⟨rfl, rfl⟩) n a, digit_below (Or.inl ⟨rfl, rfl⟩) n a⟩,
    ⟨digit_above (Or.inr ⟨rfl, rfl⟩) n a, digit_below (Or.inr ⟨rfl, rfl⟩) n a⟩⟩

/-! ### Problems 5, 28: the number of `7`'s -/

theorem cnt7_no_one_sided {d t} (hc : Conv d t) (a : ℝ) :
    (¬ ∃ L, ApproachesAbove (cnt7 d) a L) ∧ ¬ ∃ L, ApproachesBelow (cnt7 d) a L := by
  constructor
  · refine no_above_of_unbounded (fun δ hδ M => ?_)
    obtain ⟨x, h1, h2, h3⟩ := (sevens_everywhere hc (show a < a + δ by linarith)).1 ⌈M⌉₊
    exact ⟨x, h1, h2, le_trans (Nat.le_ceil M) h3⟩
  · refine no_below_of_unbounded (fun δ hδ M => ?_)
    obtain ⟨x, h1, h2, h3⟩ := (sevens_everywhere hc (show a - δ < a by linarith)).1 ⌈M⌉₊
    exact ⟨x, h1, h2, le_trans (Nat.le_ceil M) h3⟩

theorem inf7_no_one_sided {d t} (hc : Conv d t) (a : ℝ) :
    (¬ ∃ L, ApproachesAbove (inf7 d) a L) ∧ ¬ ∃ L, ApproachesBelow (inf7 d) a L := by
  constructor
  · refine no_above_of_two (fun δ hδ => ?_)
    have h := sevens_everywhere hc (show a < a + δ by linarith)
    obtain ⟨x, h1, h2, -, h3⟩ := h.2.1
    obtain ⟨y, h4, h5, h6⟩ := h.2.2
    exact ⟨⟨y, h4, h5, h6⟩, ⟨x, h1, h2, h3⟩⟩
  · refine no_below_of_two (fun δ hδ => ?_)
    have h := sevens_everywhere hc (show a - δ < a by linarith)
    obtain ⟨x, h1, h2, -, h3⟩ := h.2.1
    obtain ⟨y, h4, h5, h6⟩ := h.2.2
    exact ⟨⟨y, h4, h5, h6⟩, ⟨x, h1, h2, h3⟩⟩

/-- Problems 5(a)(iii), (iv), 5(b)(iii), (iv), 28(a)(iii), (iv), 28(b)(iii),
(iv): the "number of `7`'s" function and the "infinitely many `7`'s" function
have no limit, and not even a one-sided limit, at any point — with either
convention. -/
theorem problem5_28_iii_iv {d t} (hc : Conv d t) (a : ℝ) :
    ((¬ ∃ L, ApproachesAbove (cnt7 d) a L) ∧ (¬ ∃ L, ApproachesBelow (cnt7 d) a L) ∧
      ¬ ∃ l, ApproachesLimit (cnt7 d) a l) ∧
    ((¬ ∃ L, ApproachesAbove (inf7 d) a L) ∧ (¬ ∃ L, ApproachesBelow (inf7 d) a L) ∧
      ¬ ∃ l, ApproachesLimit (inf7 d) a l) := by
  obtain ⟨c1, c2⟩ := cnt7_no_one_sided hc a
  obtain ⟨i1, i2⟩ := inf7_no_one_sided hc a
  exact ⟨⟨c1, c2, fun ⟨l, hl⟩ => c1 ⟨l, (problem29.mp hl).1⟩⟩,
    ⟨i1, i2, fun ⟨l, hl⟩ => i1 ⟨l, (problem29.mp hl).1⟩⟩⟩

/-! ### Problems 5, 28: cutting after the first `7` -/

open Classical in
theorem cut7_above {d t} (hc : Conv d t) (a : ℝ) : ApproachesAbove (cut7 d t) a (cut7 D0 T0 a) := by
  by_cases he : ∃ k, 1 ≤ k ∧ D0 k a = 7
  · obtain ⟨δ, hδ, h⟩ := loc_right hc a (Nat.find he)
    refine above_of_eventually hδ (fun x h1 h2 => ?_)
    rw [cut7_eq (e := fun j => D0 j a) (fun j hj => (h x h1 h2 j hj).1) he le_rfl,
      (h x h1 h2 _ le_rfl).2]
    unfold cut7; rw [dif_pos he]
  · have hv : cut7 D0 T0 a = a := by unfold cut7; rw [dif_neg he]
    rw [hv]
    push_neg at he
    intro ε hε
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 10)
    obtain ⟨δ, hδ, h⟩ := loc_right hc a N
    refine ⟨min δ (ε / 2), lt_min hδ (by positivity), fun x h1 h2 => ?_⟩
    have h3 := cut7_near hc (e := fun j => D0 j a) (fun j hj =>
      (h x (by linarith) (by linarith [min_le_left δ (ε / 2)]) j hj).1) (fun k hk _ => he k hk)
    have h4 : 1 / (10 : ℝ) ^ N < ε / 2 := by
      rw [div_lt_iff₀ (pow10_pos N)]; rw [div_lt_iff₀ hε] at hN; linarith
    have h5 : x - a < ε / 2 := by linarith [min_le_right δ (ε / 2)]
    calc |cut7 d t x - a| ≤ |cut7 d t x - x| + |x - a| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := by rw [abs_of_pos h1]; linarith
      _ = ε := by ring

open Classical in
theorem cut7_below {d t} (hc : Conv d t) (a : ℝ) : ApproachesBelow (cut7 d t) a (cut7 D9 T9 a) := by
  by_cases he : ∃ k, 1 ≤ k ∧ D9 k a = 7
  · obtain ⟨δ, hδ, h⟩ := loc_left hc a (Nat.find he)
    refine below_of_eventually hδ (fun x h1 h2 => ?_)
    rw [cut7_eq (e := fun j => D9 j a) (fun j hj => (h x h1 h2 j hj).1) he le_rfl,
      (h x h1 h2 _ le_rfl).2]
    unfold cut7; rw [dif_pos he]
  · have hv : cut7 D9 T9 a = a := by unfold cut7; rw [dif_neg he]
    rw [hv]
    push_neg at he
    intro ε hε
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / ε) (by norm_num : (1 : ℝ) < 10)
    obtain ⟨δ, hδ, h⟩ := loc_left hc a N
    refine ⟨min δ (ε / 2), lt_min hδ (by positivity), fun x h1 h2 => ?_⟩
    have h3 := cut7_near hc (e := fun j => D9 j a) (fun j hj =>
      (h x (by linarith [min_le_left δ (ε / 2)]) (by linarith) j hj).1) (fun k hk _ => he k hk)
    have h4 : 1 / (10 : ℝ) ^ N < ε / 2 := by
      rw [div_lt_iff₀ (pow10_pos N)]; rw [div_lt_iff₀ hε] at hN; linarith
    have h5 : a - x < ε / 2 := by linarith [min_le_right δ (ε / 2)]
    calc |cut7 d t x - a| ≤ |cut7 d t x - x| + |x - a| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := by rw [abs_sub_comm x a, abs_of_pos h1]; linarith
      _ = ε := by ring

/-- Problem 28(a)(v), 28(b)(v): the function "replace all digits after the
first `7` by `0`" has both one-sided limits at every point, in either
convention: from the left, its value computed from the expansion of `a` ending
in `9`'s; from the right, its value computed from the expansion ending in `0`'s. -/
theorem problem28_v (a : ℝ) :
    (ApproachesAbove (cut7 D9 T9) a (cut7 D0 T0 a) ∧ ApproachesBelow (cut7 D9 T9) a (cut7 D9 T9 a)) ∧
      (ApproachesAbove (cut7 D0 T0) a (cut7 D0 T0 a) ∧ ApproachesBelow (cut7 D0 T0) a (cut7 D9 T9 a)) :=
  ⟨⟨cut7_above (Or.inl ⟨rfl, rfl⟩) a, cut7_below (Or.inl ⟨rfl, rfl⟩) a⟩,
    ⟨cut7_above (Or.inr ⟨rfl, rfl⟩) a, cut7_below (Or.inr ⟨rfl, rfl⟩) a⟩⟩

/-- Problem 5(a)(v), 5(b)(v): in either convention the limit exists at `a`
exactly when the two expansions of `a` give the same value — in particular at
every `a` that is not a terminating decimal (`cut7_nonterminating`), but not
e.g. at `a = 0.08 = 0.0799…` (`cut7_example`). -/
theorem problem5_v (a : ℝ) :
    ((∃ l, ApproachesLimit (cut7 D9 T9) a l) ↔ cut7 D9 T9 a = cut7 D0 T0 a) ∧
      ((∃ l, ApproachesLimit (cut7 D0 T0) a l) ↔ cut7 D9 T9 a = cut7 D0 T0 a) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := problem28_v a
  rw [lim_exists_iff h1 h2, lim_exists_iff h3 h4]
  exact ⟨eq_comm, eq_comm⟩

/-- For a non-terminating decimal the two conventions agree. -/
theorem cut7_nonterminating {a : ℝ} (h : ∀ n : ℕ, ¬ ∃ K : ℤ, (10 : ℝ) ^ n * a = K) :
    cut7 D9 T9 a = cut7 D0 T0 a := by
  have hDa : ∀ n, D9 n a = D0 n a := fun n => (D9_eq_D0_iff n a).mpr (h n)
  have hTa : ∀ n, T9 n a = T0 n a := fun n => by
    unfold T9 T0; rw [(ceil_eq_floor_add_one_iff _).mpr (h n)]; push_cast; ring
  classical
  have hiff : ∀ n, (1 ≤ n ∧ D9 n a = 7) ↔ (1 ≤ n ∧ D0 n a = 7) := fun n => by rw [hDa]
  unfold cut7
  by_cases h9 : ∃ n, 1 ≤ n ∧ D9 n a = 7
  · have h0 : ∃ n, 1 ≤ n ∧ D0 n a = 7 := let ⟨n, hn⟩ := h9; ⟨n, (hiff n).mp hn⟩
    rw [dif_pos h9, dif_pos h0, hTa]
    congr 1
    exact le_antisymm (Nat.find_min' _ ((hiff _).mpr (Nat.find_spec h0)))
      (Nat.find_min' _ ((hiff _).mp (Nat.find_spec h9)))
  · have h0 : ¬ ∃ n, 1 ≤ n ∧ D0 n a = 7 := fun ⟨n, hn⟩ => h9 ⟨n, (hiff n).mpr hn⟩
    rw [dif_neg h9, dif_neg h0]

/-- At `a = 0.08` the two expansions `0.0799…` and `0.0800…` give `0.07` and
`0.08`, so by `problem5_v` the limit does not exist there. -/
theorem cut7_example : cut7 D9 T9 (8 / 100) = 7 / 100 ∧ cut7 D0 T0 (8 / 100) = 8 / 100 := by
  classical
  have h1 : D9 1 (8 / 100) = 0 := by
    unfold D9; norm_num
  have h2 : D9 2 (8 / 100) = 7 := by
    unfold D9; norm_num
  have he : ∃ n, 1 ≤ n ∧ D9 n (8 / 100) = 7 := ⟨2, by norm_num, h2⟩
  have hfind : Nat.find he = 2 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by norm_num, h2⟩, fun n hn ⟨hn1, hn7⟩ => ?_⟩
    interval_cases n; rw [h1] at hn7; norm_num at hn7
  have hD0 : ∀ n, 1 ≤ n → D0 n (8 / 100) ≠ 7 := by
    intro n hn
    unfold D0
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [show (10 : ℝ) ^ (k + 2) * (8 / 100) = ((8 * 10 ^ k : ℤ) : ℝ) by push_cast; ring,
        Int.floor_intCast]
      rcases k with _ | k
      · norm_num
      · rw [pow_succ]; omega
  constructor
  · unfold cut7; rw [dif_pos he, hfind]; unfold T9; norm_num
  · unfold cut7; rw [dif_neg (by push_neg; exact hD0)]

/-- Problem 5(a)(v): so the limit does not exist at `0.08`. -/
theorem cut7_no_limit_example : ¬ ∃ l, ApproachesLimit (cut7 D9 T9) (8 / 100) l := by
  rw [(problem5_v _).1, cut7_example.1, cut7_example.2]; norm_num

/-! ### Problems 5, 28: the position of the first `1` -/

open Classical in
theorem first1_above {d t} (hc : Conv d t) (a : ℝ) :
    ((∃ k, 1 ≤ k ∧ D0 k a = 1) → ApproachesAbove (first1 d) a (first1 D0 a)) ∧
      ((¬ ∃ k, 1 ≤ k ∧ D0 k a = 1) → ¬ ∃ L, ApproachesAbove (first1 d) a L) := by
  constructor
  · intro he
    obtain ⟨δ, hδ, h⟩ := loc_right hc a (Nat.find he)
    refine above_of_eventually hδ (fun x h1 h2 => ?_)
    rw [first1_eq (e := fun j => D0 j a) (fun j hj => (h x h1 h2 j hj).1) he le_rfl]
    unfold first1; rw [dif_pos he]
  · intro he
    push_neg at he
    refine no_above_of_unbounded (fun δ hδ M => ?_)
    obtain ⟨δ₁, hδ₁, h⟩ := loc_right hc a ⌈M⌉₊
    obtain ⟨x, h1, h2, hx1⟩ := ones_everywhere hc (show a < a + min δ δ₁ by
      linarith [lt_min hδ hδ₁])
    refine ⟨x, h1, by linarith [min_le_left δ δ₁], ?_⟩
    have := first1_big (e := fun j => D0 j a) (fun j hj =>
      (h x h1 (by linarith [min_le_right δ δ₁]) j hj).1) (fun k hk _ => he k hk) hx1
    linarith [Nat.le_ceil M]

open Classical in
theorem first1_below {d t} (hc : Conv d t) (a : ℝ) :
    ((∃ k, 1 ≤ k ∧ D9 k a = 1) → ApproachesBelow (first1 d) a (first1 D9 a)) ∧
      ((¬ ∃ k, 1 ≤ k ∧ D9 k a = 1) → ¬ ∃ L, ApproachesBelow (first1 d) a L) := by
  constructor
  · intro he
    obtain ⟨δ, hδ, h⟩ := loc_left hc a (Nat.find he)
    refine below_of_eventually hδ (fun x h1 h2 => ?_)
    rw [first1_eq (e := fun j => D9 j a) (fun j hj => (h x h1 h2 j hj).1) he le_rfl]
    unfold first1; rw [dif_pos he]
  · intro he
    push_neg at he
    refine no_below_of_unbounded (fun δ hδ M => ?_)
    obtain ⟨δ₁, hδ₁, h⟩ := loc_left hc a ⌈M⌉₊
    obtain ⟨x, h1, h2, hx1⟩ := ones_everywhere hc (show a - min δ δ₁ < a by
      linarith [lt_min hδ hδ₁])
    refine ⟨x, by linarith [min_le_left δ δ₁], h2, ?_⟩
    have := first1_big (e := fun j => D9 j a) (fun j hj =>
      (h x (by linarith [min_le_right δ δ₁]) h2 j hj).1) (fun k hk _ => he k hk) hx1
    linarith [Nat.le_ceil M]

/-- Problem 28(a)(vi), 28(b)(vi): in either convention, the "position of the
first `1`" function has a limit from the right at `a` iff the expansion of `a`
ending in `0`'s contains a `1` (and then the limit is that position), and a
limit from the left iff the expansion ending in `9`'s contains a `1`. -/
theorem problem28_vi {d t} (hc : Conv d t) (a : ℝ) :
    ((∃ L, ApproachesAbove (first1 d) a L) ↔ ∃ k, 1 ≤ k ∧ D0 k a = 1) ∧
      ((∃ L, ApproachesBelow (first1 d) a L) ↔ ∃ k, 1 ≤ k ∧ D9 k a = 1) ∧
      ((∃ k, 1 ≤ k ∧ D0 k a = 1) → ApproachesAbove (first1 d) a (first1 D0 a)) ∧
      ((∃ k, 1 ≤ k ∧ D9 k a = 1) → ApproachesBelow (first1 d) a (first1 D9 a)) := by
  obtain ⟨a1, a2⟩ := first1_above hc a
  obtain ⟨b1, b2⟩ := first1_below hc a
  refine ⟨⟨fun h => ?_, fun h => ⟨_, a1 h⟩⟩, ⟨fun h => ?_, fun h => ⟨_, b1 h⟩⟩, a1, b1⟩
  · by_contra hn; exact a2 hn h
  · by_contra hn; exact b2 hn h

/-- Problem 5(a)(vi), 5(b)(vi): in either convention, the limit exists at `a`
iff both expansions of `a` contain a `1` and the first `1` is in the same place
in both (for a non-terminating decimal the two expansions coincide, so the limit
exists iff the expansion contains a `1`). -/
theorem problem5_vi {d t} (hc : Conv d t) (a : ℝ) :
    (∃ l, ApproachesLimit (first1 d) a l) ↔
      (∃ k, 1 ≤ k ∧ D0 k a = 1) ∧ (∃ k, 1 ≤ k ∧ D9 k a = 1) ∧ first1 D0 a = first1 D9 a := by
  obtain ⟨h1, h2, h3, h4⟩ := problem28_vi hc a
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hA, hB⟩ := problem29.mp hl
    have e1 := h1.mp ⟨l, hA⟩
    have e2 := h2.mp ⟨l, hB⟩
    exact ⟨e1, e2, (above_unique (h3 e1) hA).trans (below_unique hB (h4 e2))⟩
  · rintro ⟨e1, e2, e3⟩
    exact (lim_exists_iff (h3 e1) (h4 e2)).mpr e3

/-! ### Problem 4-19: descriptions of the graphs -/

/-- Problem 4-19(i): the first digit is the step function with value
`K mod 10` on `(K/10, (K+1)/10]`. -/
theorem ch4_problem19_i (K : ℤ) (x : ℝ) (h1 : K / 10 < x) (h2 : x ≤ (K + 1) / 10) :
    D9 1 x = K % 10 := by
  unfold D9
  rw [prefix_ceil (K := K) (m := 1) (j := 1) le_rfl (by simpa using h1) (by simpa using h2)]
  simp

/-- Problem 4-19(ii): the second digit is the step function with value
`K mod 10` on `(K/100, (K+1)/100]`. -/
theorem ch4_problem19_ii (K : ℤ) (x : ℝ) (h1 : K / 100 < x) (h2 : x ≤ (K + 1) / 100) :
    D9 2 x = K % 10 := by
  unfold D9
  rw [prefix_ceil (K := K) (m := 2) (j := 2) le_rfl (by norm_num; linarith) (by norm_num; linarith)]
  simp

/-- Problem 4-19(iii), (iv): in every interval, the number of `7`'s takes
arbitrarily large values, and both "finitely many `7`'s" and "infinitely many
`7`'s" occur — the graphs cannot really be drawn. -/
theorem ch4_problem19_iii_iv {u v : ℝ} (h : u < v) :
    (∀ M : ℕ, ∃ x, u < x ∧ x < v ∧ (M : ℝ) ≤ cnt7 D9 x) ∧
      (∃ x, u < x ∧ x < v ∧ cnt7 D9 x = 0 ∧ inf7 D9 x = 1) ∧ (∃ x, u < x ∧ x < v ∧ inf7 D9 x = 0) :=
  sevens_everywhere (Or.inl ⟨rfl, rfl⟩) h

open Classical in
/-- Problem 4-19(v): the graph lies on or below the diagonal; `f(x) = x` exactly
when there is no `7`; if the first `7` is in the `k`-th place, then
`x − 10⁻ᵏ ≤ f(x) < x` (and `f` is constant, equal to the truncation, on the
interval of numbers sharing these `k` digits). -/
theorem ch4_problem19_v (x : ℝ) :
    cut7 D9 T9 x ≤ x ∧ (cut7 D9 T9 x = x ↔ ¬ ∃ n, 1 ≤ n ∧ D9 n x = 7) ∧
      ∀ h : ∃ n, 1 ≤ n ∧ D9 n x = 7, x - 1 / 10 ^ Nat.find h ≤ cut7 D9 T9 x ∧
        cut7 D9 T9 x = T9 (Nat.find h) x := by
  by_cases h : ∃ n, 1 ≤ n ∧ D9 n x = 7
  · have hv : cut7 D9 T9 x = T9 (Nat.find h) x := by unfold cut7; rw [dif_pos h]
    obtain ⟨b1, b2⟩ := T9_bounds (Nat.find h) x
    refine ⟨by rw [hv]; exact b1.le, ⟨fun e => absurd (hv ▸ e) b1.ne, fun hn => absurd h hn⟩,
      fun h' => ⟨by rw [hv]; linarith, hv⟩⟩
  · have hv : cut7 D9 T9 x = x := by unfold cut7; rw [dif_neg h]
    exact ⟨hv.le, ⟨fun _ => h, fun _ => hv⟩, fun h' => absurd h' h⟩

open Classical in
/-- Problem 4-19(vi): the graph is a union of horizontal pieces: if the first `1`
of `x` is in the `n`-th place, then every `y` sharing the first `n` digits of
`x` (i.e. `y ∈ (T₉ₙ(x), T₉ₙ(x) + 10⁻ⁿ]`, an interval containing `x`) has
`f(y) = n`; points with no `1` have `f = 0`, and near them `f` is unbounded on
any side from which the nearby expansions contain no `1` (`problem28_vi`). -/
theorem ch4_problem19_vi (x : ℝ) (h : ∃ n, 1 ≤ n ∧ D9 n x = 1) :
    T9 (Nat.find h) x < x ∧ x ≤ T9 (Nat.find h) x + 1 / 10 ^ Nat.find h ∧
      ∀ y, T9 (Nat.find h) x < y → y ≤ T9 (Nat.find h) x + 1 / 10 ^ Nat.find h →
        first1 D9 y = Nat.find h := by
  set n := Nat.find h
  obtain ⟨b1, b2⟩ := T9_bounds n x
  refine ⟨b1, b2, fun y hy1 hy2 => ?_⟩
  set K : ℤ := ⌈(10 : ℝ) ^ n * x⌉ - 1
  have hT : T9 n x = K / 10 ^ n := by unfold T9; simp only [K]; push_cast; ring
  have hx : ∀ j ≤ n, D9 j y = D9 j x := by
    intro j hj
    rw [hT] at hy1 hy2 b1 b2
    unfold D9
    rw [prefix_ceil (K := K) hj hy1 (by rw [← add_div] at hy2; exact hy2),
      prefix_ceil (K := K) hj b1 (by rw [← add_div] at b2; exact b2)]
  exact first1_eq (e := fun j => D9 j x) hx h le_rfl

theorem first1_nonneg (d : ℕ → ℝ → ℤ) (x : ℝ) : first1 d x = 0 ∨ 1 ≤ first1 d x := by
  classical
  unfold first1
  split_ifs with h
  · right; exact_mod_cast (Nat.find_spec h).1
  · left; rfl

end Chapter05
end Spivak
