/-
# Spivak, *Calculus*, Chapter 6: the remaining problems

This file completes the problems of Chapter 6 not treated in `Chapter06.lean` and
`Chapter06Problems.lean` (Problem 16(b) is `Chapter06.problem16_b`):

* Problem 2: the points of continuity of the functions of Problems 4-17
  (`[x]` was done in `problem2_floor`; here `x − [x]`, `√(x − [x])`,
  `[x] + √(x − [x])`, `[1/x]`, `1/[1/x]`) and of Problem 4-19 (functions defined
  through decimal expansions, with Spivak's convention that terminating decimals
  are written with trailing `9`s);
* Problem 16(e): a function all of whose discontinuities are removable is
  continuous at all but countably many points, hence not discontinuous
  everywhere.
-/
import SpivakCalculus.Chapter06Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter06

open Chapter05 Set

/-! ## Tools -/

/-- A function agreeing near `a` with a function continuous at `a` is continuous at `a`. -/
theorem cont_of_loc {f h : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (hh : ContinuousAtPoint h a)
    (heq : ∀ x, |x - a| < δ → f x = h x) : ContinuousAtPoint f a := by
  intro ε hε
  obtain ⟨δ', hδ', hd⟩ := hh ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun x hx => ?_⟩
  rw [heq x (lt_of_lt_of_le hx (min_le_left _ _)), heq a (by rw [sub_self, abs_zero]; exact hδ)]
  exact hd x (lt_of_lt_of_le hx (min_le_right _ _))

/-- A locally constant function is continuous. -/
theorem cont_of_loc_const {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ x, |x - a| < δ → f x = f a) : ContinuousAtPoint f a :=
  cont_of_loc hδ (const_continuous (f a) a) heq

/-- Pasting: `f` agrees with `h₁` just left of `a` and with `h₂` from `a` on. -/
theorem paste {f h₁ h₂ : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (h1 : ContinuousAtPoint h₁ a)
    (h2 : ContinuousAtPoint h₂ a) (e1 : h₁ a = f a) (e2 : h₂ a = f a)
    (hl : ∀ x, a - δ < x → x < a → f x = h₁ x) (hr : ∀ x, a ≤ x → x < a + δ → f x = h₂ x) :
    ContinuousAtPoint f a := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hd₁⟩ := h1 ε hε
  obtain ⟨δ₂, hδ₂, hd₂⟩ := h2 ε hε
  refine ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), fun x hx => ?_⟩
  have hxδ := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have hx1 : |x - a| < δ₁ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hx2 : |x - a| < δ₂ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  rcases lt_or_ge x a with h | h
  · rw [hl x (by linarith) h, ← e1]; exact hd₁ x hx1
  · rw [hr x h (by linarith), ← e2]; exact hd₂ x hx2

/-- If `|f x − f a| ≥ c > 0` for points `x` arbitrarily close to `a`, `f` is not
continuous at `a`. -/
theorem not_cont_near {f : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (h : ∀ δ > 0, ∃ x, |x - a| < δ ∧ c ≤ |f x - f a|) : ¬ ContinuousAtPoint f a := by
  intro hcont
  obtain ⟨δ, hδ, hd⟩ := hcont c hc
  obtain ⟨x, hx, hfx⟩ := h δ hδ
  linarith [hd x hx]

theorem not_cont_right {f : ℝ → ℝ} {a c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ x, a < x → x < a + δ → c ≤ |f x - f a|) : ¬ ContinuousAtPoint f a :=
  not_cont_near hc fun δ' hδ' => ⟨a + min δ δ' / 2, by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith [min_le_right δ δ', show 0 < min δ δ' from lt_min hδ hδ'],
    h _ (by linarith [show 0 < min δ δ' from lt_min hδ hδ'])
      (by linarith [min_le_left δ δ', show 0 < min δ δ' from lt_min hδ hδ'])⟩

theorem not_cont_left {f : ℝ → ℝ} {a c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ x, a - δ < x → x < a → c ≤ |f x - f a|) : ¬ ContinuousAtPoint f a :=
  not_cont_near hc fun δ' hδ' => ⟨a - min δ δ' / 2, by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith [min_le_right δ δ', show 0 < min δ δ' from lt_min hδ hδ'],
    h _ (by linarith [min_le_left δ δ', show 0 < min δ δ' from lt_min hδ hδ'])
      (by linarith [show 0 < min δ δ' from lt_min hδ hδ'])⟩

/-- A jump from the left: `f` agrees just left of `a` with `h₁`, continuous at `a`
with `h₁(a) ≠ f(a)`. -/
theorem not_cont_of_left {f h₁ : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (h1 : ContinuousAtPoint h₁ a)
    (hne : h₁ a ≠ f a) (hl : ∀ x, a - δ < x → x < a → f x = h₁ x) : ¬ ContinuousAtPoint f a := by
  have hc : 0 < |h₁ a - f a| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨δ', hδ', hd⟩ := h1 _ hc
  refine not_cont_left hc (lt_min hδ hδ') fun x hx1 hx2 => ?_
  have e := hd x (by rw [abs_lt]; constructor <;> linarith [min_le_right δ δ'])
  rw [hl x (by linarith [min_le_left δ δ']) hx2]
  have h3 := abs_sub_le (h₁ a) (h₁ x) (f a)
  rw [abs_sub_comm (h₁ a) (h₁ x)] at h3
  linarith

/-! ## Problem 2: the functions of Problem 4-17 -/

theorem floor_const_near {a : ℝ} (ha : ¬ ∃ n : ℤ, a = n) :
    ∃ δ > 0, ∀ x, |x - a| < δ → ⌊x⌋ = ⌊a⌋ := by
  have hlt : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (fun h => ha ⟨_, h.symm⟩)
  have hgt : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
  refine ⟨min (a - ⌊a⌋) (⌊a⌋ + 1 - a), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
  have h1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
  have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

theorem floor_left (n : ℤ) {x : ℝ} (h1 : (n:ℝ) - 1 < x) (h2 : x < n) : ⌊x⌋ = n - 1 :=
  Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem floor_right (n : ℤ) {x : ℝ} (h1 : (n:ℝ) ≤ x) (h2 : x < n + 1) : ⌊x⌋ = n :=
  Int.floor_eq_iff.mpr ⟨h1, h2⟩

theorem cont_mathlib {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : ContinuousAtPoint f a :=
  Bridge.of_continuousAt hf.continuousAt

/-- Problem 2, Problem 4-17(ii): `x − [x]` is continuous exactly at non-integers. -/
theorem problem2_frac (a : ℝ) :
    ContinuousAtPoint (fun x => x - ⌊x⌋) a ↔ ¬ ∃ n : ℤ, a = n := by
  constructor
  · rintro hc ⟨n, rfl⟩
    refine not_cont_of_left (h₁ := fun x => x - (n - 1)) one_pos (cont_mathlib (by fun_prop) _)
      (by simp) (fun x h1 h2 => ?_) hc
    rw [floor_left n h1 h2]; push_cast; ring
  · intro ha
    obtain ⟨δ, hδ, hd⟩ := floor_const_near ha
    exact cont_of_loc (h := fun x => x - ⌊a⌋) hδ (cont_mathlib (by fun_prop) _)
      (fun x hx => by rw [hd x hx])

/-- Problem 2, Problem 4-17(iii): `√(x − [x])` is continuous exactly at non-integers. -/
theorem problem2_sqrt_frac (a : ℝ) :
    ContinuousAtPoint (fun x => √(x - ⌊x⌋)) a ↔ ¬ ∃ n : ℤ, a = n := by
  constructor
  · rintro hc ⟨n, rfl⟩
    refine not_cont_of_left (h₁ := fun x => √(x - (n - 1))) one_pos (cont_mathlib (by fun_prop) _)
      (by simp) (fun x h1 h2 => ?_) hc
    rw [floor_left n h1 h2]; push_cast; ring_nf
  · intro ha
    obtain ⟨δ, hδ, hd⟩ := floor_const_near ha
    exact cont_of_loc (h := fun x => √(x - ⌊a⌋)) hδ (cont_mathlib (by fun_prop) _)
      (fun x hx => by rw [hd x hx])

/-- Problem 2, Problem 4-17(iv): `[x] + √(x − [x])` is continuous everywhere. -/
theorem problem2_floor_add_sqrt (a : ℝ) : ContinuousAtPoint (fun x => ⌊x⌋ + √(x - ⌊x⌋)) a := by
  by_cases ha : ∃ n : ℤ, a = n
  · obtain ⟨n, rfl⟩ := ha
    refine paste (h₁ := fun x => (n - 1) + √(x - (n - 1))) (h₂ := fun x => n + √(x - n)) one_pos
      (cont_mathlib (by fun_prop) _) (cont_mathlib (by fun_prop) _) (by simp) (by simp)
      (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
    · rw [floor_left n (by linarith) h2]; push_cast; ring_nf
    · rw [floor_right n h1 (by linarith)]
  · obtain ⟨δ, hδ, hd⟩ := floor_const_near ha
    exact cont_of_loc (h := fun x => ⌊a⌋ + √(x - ⌊a⌋)) hδ (cont_mathlib (by fun_prop) _)
      (fun x hx => by rw [hd x hx])

/-- `1/x` is within `η` of `1/a` near `a ≠ 0`, and on the same side of `0`. -/
theorem inv_near {a : ℝ} (ha : a ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x, |x - a| < δ → |1 / x - 1 / a| < η ∧ 0 < x * a := by
  obtain ⟨δ, hδ, hd⟩ := Bridge.of_continuousAt (f := fun x => 1 / x) (a := a)
    ((continuousAt_const.div continuousAt_id ha)) η hη
  have ha' : 0 < |a| := abs_pos.mpr ha
  refine ⟨min δ |a|, lt_min hδ ha', fun x hx => ⟨hd x (lt_of_lt_of_le hx (min_le_left _ _)), ?_⟩⟩
  have hx := lt_of_lt_of_le hx (min_le_right _ _)
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hx; rw [abs_lt] at hx
    nlinarith
  · rw [abs_of_pos h] at hx; rw [abs_lt] at hx
    nlinarith

/-- Just to the right of `a ≠ 0`, `1/x` is slightly *less* than `1/a`. -/
theorem inv_right {a x : ℝ} (hxa : a < x) (hsame : 0 < x * a) : 1 / x < 1 / a := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hsame
  have ha0 : a ≠ 0 := by rintro rfl; simp at hsame
  have : 1 / x - 1 / a < 0 := by
    rw [div_sub_div _ _ hx0 ha0]; exact div_neg_of_neg_of_pos (by linarith) hsame
  linarith

/-- Problem 2, Problem 4-17(v): `[1/x]` is continuous at `a ≠ 0` exactly when `1/a`
is not an integer (at `0` it is undefined, and has no limit). -/
theorem problem2_floor_inv {a : ℝ} (ha : a ≠ 0) :
    ContinuousAtPoint (fun x => (⌊1 / x⌋ : ℝ)) a ↔ ¬ ∃ n : ℤ, 1 / a = n := by
  constructor
  · rintro hc ⟨n, hn⟩
    obtain ⟨δ, hδ, hd⟩ := inv_near ha one_pos
    refine not_cont_right one_pos hδ (fun x h1 h2 => ?_) hc
    have ⟨e1, e2⟩ := hd x (by rw [abs_lt]; constructor <;> linarith)
    have hlt := inv_right h1 e2
    rw [hn] at e1 hlt
    have : ⌊1 / x⌋ = n - 1 := floor_left n (by linarith [(abs_lt.mp e1).1]) hlt
    rw [this, hn, Int.floor_intCast]; push_cast
    rw [show (n:ℝ) - 1 - n = -1 by ring]; norm_num
  · intro hn
    obtain ⟨η, hη, hη'⟩ := floor_const_near hn
    obtain ⟨δ, hδ, hd⟩ := inv_near ha hη
    exact cont_of_loc_const hδ (fun x hx => by rw [hη' _ (hd x hx).1])

/-- ... and `[1/x]` has no limit at `0`. -/
theorem problem2_floor_inv_zero : ¬ ∃ l, ApproachesLimit (fun x => (⌊1 / x⌋ : ℝ)) 0 l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, hd⟩ := hl 1 one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (max (|l| + 1) (1 / δ))
  have hN1 : |l| + 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 1 / δ < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN0 : (0:ℝ) < N := by linarith [abs_nonneg l]
  have := hd (1 / N) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
    (by rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hN0]
        rw [div_lt_iff₀ hδ] at hN2; linarith)
  simp only [one_div_one_div] at this
  rw [show ⌊(N:ℝ)⌋ = (N:ℤ) from Int.floor_natCast N] at this
  push_cast at this
  have := (abs_lt.mp this).2
  linarith [le_abs_self l]

/-- Problem 2, Problem 4-17(vi): `1/[1/x]` is continuous at `a ≠ 0` exactly when
`1/a` is not an integer.  (Spivak's domain also excludes `x > 1`, where `[1/x] = 0`;
there Lean's `1/0 = 0` makes the function locally constant.) -/
theorem problem2_inv_floor_inv {a : ℝ} (ha : a ≠ 0) :
    ContinuousAtPoint (fun x => 1 / (⌊1 / x⌋ : ℝ)) a ↔ ¬ ∃ n : ℤ, 1 / a = n := by
  constructor
  · rintro hc ⟨n, hn⟩
    have hn0 : (n:ℝ) ≠ 0 := by rw [← hn]; exact one_div_ne_zero ha
    have hne : 1 / ((n:ℝ) - 1) ≠ 1 / n := by
      by_cases h1 : (n:ℝ) - 1 = 0
      · rw [h1, div_zero]; exact (one_div_ne_zero hn0).symm
      · intro h
        rw [div_eq_div_iff h1 hn0] at h; linarith
    have hc0 : 0 < |1 / ((n:ℝ) - 1) - 1 / n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hd⟩ := inv_near ha one_pos
    refine not_cont_right hc0 hδ (fun x h1 h2 => ?_) hc
    have ⟨e1, e2⟩ := hd x (by rw [abs_lt]; constructor <;> linarith)
    have hlt := inv_right h1 e2
    rw [hn] at e1 hlt
    have : ⌊1 / x⌋ = n - 1 := floor_left n (by linarith [(abs_lt.mp e1).1]) hlt
    rw [this, hn, Int.floor_intCast]; push_cast; exact le_rfl
  · intro hn
    obtain ⟨η, hη, hη'⟩ := floor_const_near hn
    obtain ⟨δ, hδ, hd⟩ := inv_near ha hη
    exact cont_of_loc_const hδ (fun x hx => by rw [hη' _ (hd x hx).1])

/-- ... and at `0`, `1/[1/x]` approaches `0` (so it extends continuously there). -/
theorem problem2_inv_floor_inv_zero : ApproachesLimit (fun x => 1 / (⌊1 / x⌋ : ℝ)) 0 0 := by
  intro ε hε
  refine ⟨min (1 / 2) (ε / 2), by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx ⊢
  have hx1 : |x| < 1 / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x| < ε / 2 := lt_of_lt_of_le hx (min_le_right _ _)
  set y := 1 / x
  have hy : 2 < |y| := by
    simp only [y]; rw [abs_div, abs_one, lt_div_iff₀ hx0]; linarith
  -- `|[y]| ≥ |y|/2` when `|y| > 2`
  have hfl : |y| / 2 ≤ |(⌊y⌋ : ℝ)| := by
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h] at hy ⊢
      rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg h] at hy ⊢
      rw [abs_of_neg (by linarith)]; linarith
  have hpos : 0 < |(⌊y⌋ : ℝ)| := by linarith
  rw [abs_div, abs_one, div_lt_iff₀ hpos]
  have : |y| * |x| = 1 := by
    simp only [y]; rw [← abs_mul, one_div, inv_mul_cancel₀ (abs_pos.mp hx0), abs_one]
  nlinarith

/-! ## Problem 16(e) -/

/-- Problem 16(e): if `f` has a limit at every point (all its discontinuities are
removable), then `f` is continuous except at countably many points.  Indeed with
`g(x) = lim_{y→x} f(y)` (continuous by 16(d)), for each `ε > 0` the points where
`|f − g| ≥ ε` are isolated, hence countably many. -/
theorem problem16_e_countable {f : ℝ → ℝ} (hlim : ∀ x, ∃ l, ApproachesLimit f x l) :
    {x | ¬ ContinuousAtPoint f x}.Countable := by
  choose g hg using hlim
  have hgc : ∀ x, ContinuousAtPoint g x := problem16_d hg
  -- discontinuities are where `f ≠ g`
  have hsub : {x | ¬ ContinuousAtPoint f x} ⊆ ⋃ n : ℕ, {x | 1 / ((n:ℝ) + 1) ≤ |f x - g x|} := by
    intro x hx
    have hne : f x ≠ g x := fun h => hx ((continuousAtPoint_iff f x).mpr (h ▸ hg x))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |f x - g x|)
    have hpos : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    show 1 / ((n:ℝ) + 1) ≤ |f x - g x|
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n => ?_)
  set E := {x | 1 / ((n:ℝ) + 1) ≤ |f x - g x|}
  set ε := 1 / ((n:ℝ) + 1)
  have hε : 0 < ε := by positivity
  -- every point of `E` is isolated in `E`
  have hiso : ∀ a ∈ E, ∃ η > 0, ∀ y, 0 < |y - a| → |y - a| < η → y ∉ E := by
    intro a _
    obtain ⟨δ₁, hδ₁, h₁⟩ := hg a (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hgc a (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy0 hy hyE => ?_⟩
    have e1 := h₁ y hy0 (lt_of_lt_of_le hy (min_le_left _ _))
    have e2 := h₂ y (lt_of_lt_of_le hy (min_le_right _ _))
    have : |f y - g y| < ε := by
      calc |f y - g y| = |(f y - g a) - (g y - g a)| := by ring_nf
        _ ≤ |f y - g a| + |g y - g a| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add e1 e2
        _ = ε := by ring
    exact absurd hyE (not_le.mpr this)
  choose! η hηpos hη using hiso
  have hq : ∀ a ∈ E, ∃ q : ℚ, a < q ∧ (q : ℝ) < a + η a := fun a ha =>
    exists_rat_btwn (by linarith [hηpos a ha])
  choose! q hq using hq
  refine Set.MapsTo.countable_of_injOn (f := q) (t := univ) (fun _ _ => mem_univ _) ?_
    Set.countable_univ
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hq a ha; have h2 := hq b hb
    rw [hab] at h1
    exact hη a ha b (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
      (by rw [abs_of_pos (by linarith)]; linarith) hb
  · have h1 := hq a ha; have h2 := hq b hb
    rw [hab] at h1
    exact hη b hb a (abs_pos.mpr (sub_ne_zero.mpr hne))
      (by rw [abs_of_pos (by linarith)]; linarith) ha

/-- Problem 16(e): there is **no** function which is discontinuous at every point
and has only removable discontinuities. -/
theorem problem16_e :
    ¬ ∃ f : ℝ → ℝ, (∀ x, ∃ l, ApproachesLimit f x l) ∧ ∀ x, ¬ ContinuousAtPoint f x := by
  rintro ⟨f, hlim, hdisc⟩
  have h := problem16_e_countable hlim
  have : {x | ¬ ContinuousAtPoint f x} = univ := eq_univ_of_forall hdisc
  rw [this] at h
  exact Set.not_countable_univ h

/-! ## Problem 2: the functions of Problem 4-19 (decimal expansions)

We use Spivak's convention that a terminating decimal is written with trailing
`9`s (`0.24 = 0.23999…`).  Then the integer formed by the first `k` digits after
the decimal point (together with the integer part) is `D k x`, the largest
integer *strictly* less than `10ᵏ x`, and the `k`-th digit is
`D k x − 10 · D (k−1) x`.  (Problem 4-19 concerns numbers in `(0, 1)`, whose
expansion is `0.d₁d₂d₃…`; the formulas make sense for all `x`, and the
continuity statements below hold at every point.) -/

/-- The integer formed by the digits of `x` through the `k`-th decimal place
(expansions ending in `9`s): the largest integer `< 10ᵏ x`. -/
noncomputable def D (k : ℕ) (x : ℝ) : ℤ := ⌈(10:ℝ) ^ k * x⌉ - 1

/-- The `k`-th decimal digit of `x` (`k ≥ 1`). -/
noncomputable def digit (k : ℕ) (x : ℝ) : ℤ := D k x - 10 * D (k - 1) x

theorem D_spec (k : ℕ) (x : ℝ) : (D k x : ℝ) < 10 ^ k * x ∧ 10 ^ k * x ≤ D k x + 1 := by
  unfold D; push_cast
  exact ⟨by linarith [Int.ceil_lt_add_one ((10:ℝ) ^ k * x)], by linarith [Int.le_ceil ((10:ℝ) ^ k * x)]⟩

theorem D_eq {k : ℕ} {x : ℝ} {m : ℤ} (h1 : (m:ℝ) < 10 ^ k * x) (h2 : 10 ^ k * x ≤ m + 1) :
    D k x = m := by
  unfold D; rw [sub_eq_iff_eq_add, Int.ceil_eq_iff]; push_cast; constructor <;> linarith

theorem D_of_int {k : ℕ} {x : ℝ} {m : ℤ} (h : (10:ℝ) ^ k * x = m) : D k x = m - 1 :=
  D_eq (by push_cast; linarith) (by push_cast; linarith)

/-- An integer below `10ᵏ a`, scaled to the `K`-th place (`k ≤ K`), is at most `D K a`. -/
theorem mult_le {k K : ℕ} (hkK : k ≤ K) {z : ℤ} {a : ℝ} (h : (z:ℝ) < 10 ^ k * a) :
    z * 10 ^ (K - k) ≤ D K a := by
  have hK : (10:ℝ) ^ K = 10 ^ k * 10 ^ (K - k) := by rw [← pow_add, Nat.add_sub_cancel' hkK]
  have hlt : ((z * 10 ^ (K - k) : ℤ) : ℝ) < 10 ^ K * a := by
    push_cast; rw [hK]
    have : (0:ℝ) < 10 ^ (K - k) := by positivity
    nlinarith
  have := Int.lt_ceil.mpr hlt
  unfold D; omega

/-- If `x` and `a` agree through the `k`-th place, they agree through every earlier place. -/
theorem same_D {k i : ℕ} (hik : i ≤ k) {x a : ℝ} (h : D k x = D k a) : D i x = D i a := by
  have hk : (10:ℝ) ^ k = 10 ^ i * 10 ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  have ht : (0:ℝ) < 10 ^ (k - i) := by positivity
  obtain ⟨ha1, ha2⟩ := D_spec i a
  obtain ⟨hx1, hx2⟩ := D_spec k x
  obtain ⟨hA1, hA2⟩ := D_spec k a
  rw [h] at hx1 hx2
  apply D_eq
  · -- `D i a · 10^(k−i) ≤ D k a < 10^k x`
    have := mult_le hik ha1
    have hc : ((D i a * 10 ^ (k - i) : ℤ) : ℝ) ≤ D k a := by exact_mod_cast this
    push_cast at hc
    rw [hk] at hx1
    nlinarith
  · -- `D k a < 10^k a ≤ 10^(k−i)(D i a + 1)`, so `D k a + 1 ≤ 10^(k−i)(D i a + 1)`
    have h1 : (D k a : ℝ) < ((D i a + 1) * 10 ^ (k - i) : ℤ) := by
      push_cast; rw [hk] at hA1; nlinarith
    have h2 : D k a + 1 ≤ (D i a + 1) * 10 ^ (k - i) := by
      have := (Int.cast_lt (R := ℝ)).mp h1; omega
    have h3 : ((D k a + 1 : ℤ) : ℝ) ≤ ((D i a + 1) * 10 ^ (k - i) : ℤ) := by exact_mod_cast h2
    push_cast at h3
    rw [hk] at hx2
    nlinarith

/-- Agreement through the `k`-th place gives the same digits `1, …, k`. -/
theorem digits_agree {k : ℕ} {x a : ℝ} (h : D k x = D k a) :
    ∀ i ≤ k, digit i x = digit i a := fun i hi => by
  unfold digit; rw [same_D hi h, same_D (by omega : i - 1 ≤ k) h]

/-- `D k` is locally constant near a point where `10ᵏ a` is not an integer. -/
theorem loc_const_D {k : ℕ} {a : ℝ} (h : ¬ ∃ m : ℤ, (10:ℝ) ^ k * a = m) :
    ∃ δ > 0, ∀ x, |x - a| < δ → D k x = D k a := by
  obtain ⟨h1, h2⟩ := D_spec k a
  have h2' : 10 ^ k * a < (D k a : ℝ) + 1 := lt_of_le_of_ne h2 (fun e => h ⟨D k a + 1, by
    push_cast; exact e⟩)
  have hp : (0:ℝ) < 10 ^ k := by positivity
  refine ⟨min (10 ^ k * a - D k a) (D k a + 1 - 10 ^ k * a) / 10 ^ k,
    div_pos (lt_min (by linarith) (by linarith)) hp, fun x hx => D_eq ?_ ?_⟩
  all_goals
    have hx' : 10 ^ k * |x - a| < min (10 ^ k * a - D k a) (D k a + 1 - 10 ^ k * a) := by
      rwa [lt_div_iff₀ hp, mul_comm] at hx
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at hx'
    have h3 := abs_lt.mp (lt_of_lt_of_le hx' (min_le_left _ _))
    have h4 := abs_lt.mp (lt_of_lt_of_le hx' (min_le_right _ _))
  · nlinarith
  · nlinarith

/-- Just to the right of `a`, `D k x = [10ᵏ a]`. -/
theorem right_const_D (k : ℕ) (a : ℝ) :
    ∃ δ > 0, ∀ x, a < x → x < a + δ → D k x = ⌊(10:ℝ) ^ k * a⌋ := by
  have h1 := Int.floor_le ((10:ℝ) ^ k * a)
  have h2 := Int.lt_floor_add_one ((10:ℝ) ^ k * a)
  have hp : (0:ℝ) < 10 ^ k := by positivity
  refine ⟨(⌊(10:ℝ) ^ k * a⌋ + 1 - 10 ^ k * a) / 10 ^ k, div_pos (by linarith) hp,
    fun x hx1 hx2 => D_eq ?_ ?_⟩
  · have : 10 ^ k * a < 10 ^ k * x := mul_lt_mul_of_pos_left hx1 hp
    linarith
  · have := mul_lt_mul_of_pos_left hx2 hp
    have e : (10:ℝ) ^ k * (a + (⌊(10:ℝ) ^ k * a⌋ + 1 - 10 ^ k * a) / 10 ^ k) =
        ⌊(10:ℝ) ^ k * a⌋ + 1 := by field_simp; ring
    linarith

theorem near_of_D {K : ℕ} {x a : ℝ} (h : D K x = D K a) : |x - a| < 1 / 10 ^ K := by
  obtain ⟨h1, h2⟩ := D_spec K x
  obtain ⟨h3, h4⟩ := D_spec K a
  rw [h] at h1 h2
  have hp : (0:ℝ) < 10 ^ K := by positivity
  have h5 : |10 ^ K * x - 10 ^ K * a| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [lt_div_iff₀ hp]
  calc |x - a| * 10 ^ K = |10 ^ K * x - 10 ^ K * a| := by
        rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm]
    _ < 1 := h5

theorem small_pow {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, 1 / (10:ℝ) ^ K < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  refine ⟨K, ?_⟩
  have : (K:ℝ) < 10 ^ K := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 10)
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hδ] at hK
  nlinarith

theorem one_le_abs_int {z : ℤ} (hz : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz

/-- Problem 2, Problem 4-19(i)/(ii): the `n`-th digit is continuous at `a` exactly
when `10ⁿ a` is not an integer (i.e. `a` does not terminate at the `n`-th place). -/
theorem digit_cont {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    ContinuousAtPoint (fun x => (digit n x : ℝ)) a ↔ ¬ ∃ m : ℤ, (10:ℝ) ^ n * a = m := by
  constructor
  · rintro hc ⟨m, hm⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := right_const_D n a
    obtain ⟨δ₂, hδ₂, h₂⟩ := right_const_D (n - 1) a
    refine not_cont_right one_pos (lt_min hδ₁ hδ₂) (fun x hx1 hx2 => ?_) hc
    have e1 := h₁ x hx1 (by linarith [min_le_left δ₁ δ₂])
    have e2 := h₂ x hx1 (by linarith [min_le_right δ₁ δ₂])
    have e3 := D_of_int hm
    rw [hm, Int.floor_intCast] at e1
    rw [← Int.cast_sub]
    apply one_le_abs_int
    unfold digit; rw [e1, e2, e3]
    unfold D; omega
  · intro h
    obtain ⟨δ, hδ, hd⟩ := loc_const_D h
    exact cont_of_loc_const hδ fun x hx => by
      rw [digits_agree (hd x hx) n le_rfl]

/-- Problem 2, Problem 4-19(i): the first digit is continuous exactly where `10a`
is not an integer. -/
theorem problem2_digit1 (a : ℝ) :
    ContinuousAtPoint (fun x => (digit 1 x : ℝ)) a ↔ ¬ ∃ m : ℤ, 10 * a = m := by
  rw [digit_cont le_rfl]; norm_num

/-- Problem 2, Problem 4-19(ii): the second digit is continuous exactly where
`100a` is not an integer. -/
theorem problem2_digit2 (a : ℝ) :
    ContinuousAtPoint (fun x => (digit 2 x : ℝ)) a ↔ ¬ ∃ m : ℤ, 100 * a = m := by
  rw [digit_cont (by norm_num)]; norm_num

/-! ### Numbers with prescribed blocks of digits -/

/-- `rep j = 11…1` (`j` ones). -/
def rep : ℕ → ℤ
  | 0 => 0
  | j + 1 => 10 * rep j + 1

theorem rep_real (j : ℕ) : (rep j : ℝ) * 9 = 10 ^ j - 1 := by
  induction j with
  | zero => simp [rep]
  | succ j ih => simp only [rep]; push_cast; rw [pow_succ]; linarith

/-- If `10^(K+J) x` lies in `(N, N + 1]` with `N = P·10^J + c·(11…1)`, then the digits
in places `K+1, …, K+J` are all `c`: `D (K+j) x = P·10ʲ + c·(11…1)` for `j ≤ J`. -/
theorem block {K J : ℕ} {P c : ℤ} (hc0 : 0 ≤ c) (hc9 : c ≤ 9) {x : ℝ}
    (h1 : ((P * 10 ^ J + c * rep J : ℤ) : ℝ) < 10 ^ (K + J) * x)
    (h2 : 10 ^ (K + J) * x ≤ ((P * 10 ^ J + c * rep J : ℤ) : ℝ) + 1) :
    ∀ j ≤ J, D (K + j) x = P * 10 ^ j + c * rep j := by
  intro j hj
  obtain ⟨r, rfl⟩ : ∃ r, J = j + r := ⟨J - j, by omega⟩
  have hc0' : (0:ℝ) ≤ c := by exact_mod_cast hc0
  have hc9' : (c:ℝ) ≤ 9 := by exact_mod_cast hc9
  have hrj := rep_real j
  have hrjr := rep_real (j + r)
  set t : ℝ := 10 ^ r
  set u : ℝ := 10 ^ j
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hu : 0 < u := by positivity
  have hsplit : (10:ℝ) ^ (K + (j + r)) * x = t * (10 ^ (K + j) * x) := by
    rw [← add_assoc, pow_add]; ring
  set z := (10:ℝ) ^ (K + j) * x
  rw [hsplit] at h1 h2
  push_cast at h1 h2
  rw [pow_add] at h1 h2 hrjr
  apply D_eq
  · push_cast
    -- `t · N_j ≤ N < t z`
    have key : t * ((P:ℝ) * u + c * rep j) ≤ (P:ℝ) * (u * t) + c * rep (j + r) := by
      have : (rep (j + r) : ℝ) = (u * t - 1) / 9 := by linarith
      have : (rep j : ℝ) = (u - 1) / 9 := by linarith
      rw [‹(rep (j + r) : ℝ) = _›, ‹(rep j : ℝ) = _›]
      nlinarith [mul_nonneg hc0' (sub_nonneg.mpr ht)]
    by_contra hle; push_neg at hle
    nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0:ℝ) ≤ t)]
  · push_cast
    have key : (P:ℝ) * (u * t) + c * rep (j + r) + 1 ≤ t * ((P:ℝ) * u + c * rep j + 1) := by
      have : (rep (j + r) : ℝ) = (u * t - 1) / 9 := by linarith
      have : (rep j : ℝ) = (u - 1) / 9 := by linarith
      rw [‹(rep (j + r) : ℝ) = _›, ‹(rep j : ℝ) = _›]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 9 - c) (sub_nonneg.mpr ht)]
    by_contra hle; push_neg at hle
    nlinarith [mul_lt_mul_of_pos_left hle (by linarith : (0:ℝ) < t)]

theorem block_digit {K J : ℕ} {P c : ℤ} (hc0 : 0 ≤ c) (hc9 : c ≤ 9) {x : ℝ}
    (h1 : ((P * 10 ^ J + c * rep J : ℤ) : ℝ) < 10 ^ (K + J) * x)
    (h2 : 10 ^ (K + J) * x ≤ ((P * 10 ^ J + c * rep J : ℤ) : ℝ) + 1) :
    ∀ j, 1 ≤ j → j ≤ J → digit (K + j) x = c := by
  intro j hj1 hjJ
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 := block hc0 hc9 h1 h2 (i + 1) hjJ
  have e2 := block hc0 hc9 h1 h2 i (by omega)
  unfold digit
  rw [show K + (i + 1) - 1 = K + i by omega, e1, e2]
  simp only [rep]; ring

/-- If `10ᴸ x` is an integer, every digit after the `L`-th place is `9`. -/
theorem nine_after {L : ℕ} {x : ℝ} {Q : ℤ} (hQ : (10:ℝ) ^ L * x = Q) :
    ∀ k, L < k → digit k x = 9 := by
  intro k hk
  obtain ⟨s, rfl⟩ : ∃ s, k = L + 1 + s := ⟨k - L - 1, by omega⟩
  have e1 : (10:ℝ) ^ (L + 1 + s) * x = ((Q * 10 ^ (s + 1) : ℤ) : ℝ) := by
    push_cast; rw [← hQ]; ring
  have e2 : (10:ℝ) ^ (L + 1 + s - 1) * x = ((Q * 10 ^ s : ℤ) : ℝ) := by
    rw [show L + 1 + s - 1 = L + s by omega]; push_cast; rw [← hQ]; ring
  unfold digit; rw [D_of_int e1, D_of_int e2]; ring

/-- The point `0.(first K digits of a)77…7 999…` (`J` sevens). -/
noncomputable def pt7 (K J : ℕ) (a : ℝ) : ℝ :=
  ((D K a * 10 ^ J + 7 * rep J + 1 : ℤ) : ℝ) / 10 ^ (K + J)

theorem pt7_spec (K J : ℕ) (a : ℝ) :
    |pt7 K J a - a| < 1 / 10 ^ K ∧ (∀ j, 1 ≤ j → j ≤ J → digit (K + j) (pt7 K J a) = 7) ∧
      ∀ k, K + J < k → digit k (pt7 K J a) = 9 := by
  have hp : (0:ℝ) < 10 ^ (K + J) := by positivity
  have hval : (10:ℝ) ^ (K + J) * pt7 K J a = ((D K a * 10 ^ J + 7 * rep J + 1 : ℤ) : ℝ) := by
    unfold pt7; field_simp
  have h1 : ((D K a * 10 ^ J + 7 * rep J : ℤ) : ℝ) < 10 ^ (K + J) * pt7 K J a := by
    rw [hval]; push_cast; linarith
  have h2 : 10 ^ (K + J) * pt7 K J a ≤ ((D K a * 10 ^ J + 7 * rep J : ℤ) : ℝ) + 1 := by
    rw [hval]; push_cast; linarith
  refine ⟨near_of_D ?_, block_digit (by norm_num) (by norm_num) h1 h2, nine_after hval⟩
  have := block (by norm_num) (by norm_num) h1 h2 0 (Nat.zero_le _)
  simpa [rep] using this

/-- The point `0.(first K digits of a)777…` (sevens forever). -/
noncomputable def rep7 (K : ℕ) (a : ℝ) : ℝ := ((D K a : ℝ) + 7 / 9) / 10 ^ K

theorem rep7_spec (K : ℕ) (a : ℝ) :
    |rep7 K a - a| < 1 / 10 ^ K ∧ ∀ j, 1 ≤ j → digit (K + j) (rep7 K a) = 7 := by
  have hb : ∀ J : ℕ, ((D K a * 10 ^ J + 7 * rep J : ℤ) : ℝ) < 10 ^ (K + J) * rep7 K a ∧
      10 ^ (K + J) * rep7 K a ≤ ((D K a * 10 ^ J + 7 * rep J : ℤ) : ℝ) + 1 := by
    intro J
    have hr := rep_real J
    have : (10:ℝ) ^ (K + J) * rep7 K a = 10 ^ J * ((D K a : ℝ) + 7 / 9) := by
      unfold rep7; rw [pow_add]; field_simp
    rw [this]; push_cast
    have : (0:ℝ) < 10 ^ J := by positivity
    constructor <;> nlinarith
  refine ⟨near_of_D ?_, fun j hj => block_digit (J := j) (by norm_num) (by norm_num)
    (hb j).1 (hb j).2 j hj le_rfl⟩
  have := block (J := 0) (by norm_num) (by norm_num) (hb 0).1 (hb 0).2 0 le_rfl
  simpa [rep] using this

/-- The point `0.(first K digits of a)111…` (ones forever). -/
noncomputable def rep1 (K : ℕ) (a : ℝ) : ℝ := ((D K a : ℝ) + 1 / 9) / 10 ^ K

theorem rep1_spec (K : ℕ) (a : ℝ) :
    |rep1 K a - a| < 1 / 10 ^ K ∧ digit (K + 1) (rep1 K a) = 1 := by
  have hb : ∀ J : ℕ, ((D K a * 10 ^ J + 1 * rep J : ℤ) : ℝ) < 10 ^ (K + J) * rep1 K a ∧
      10 ^ (K + J) * rep1 K a ≤ ((D K a * 10 ^ J + 1 * rep J : ℤ) : ℝ) + 1 := by
    intro J
    have hr := rep_real J
    have : (10:ℝ) ^ (K + J) * rep1 K a = 10 ^ J * ((D K a : ℝ) + 1 / 9) := by
      unfold rep1; rw [pow_add]; field_simp
    rw [this]; push_cast
    have : (0:ℝ) < 10 ^ J := by positivity
    constructor <;> nlinarith
  refine ⟨near_of_D ?_, block_digit (J := 1) (by norm_num) (by norm_num) (hb 1).1 (hb 1).2 1
    le_rfl le_rfl⟩
  have := block (J := 0) (by norm_num) (by norm_num) (hb 0).1 (hb 0).2 0 le_rfl
  simpa [rep] using this

theorem not_cont_two {f : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (h : ∀ δ > 0, ∃ x y, |x - a| < δ ∧ |y - a| < δ ∧ c ≤ |f x - f y|) :
    ¬ ContinuousAtPoint f a := by
  intro hcont
  obtain ⟨δ, hδ, hd⟩ := hcont (c / 2) (by linarith)
  obtain ⟨x, y, hx, hy, hxy⟩ := h δ hδ
  have e1 := hd x hx
  have e2 := hd y hy
  have := abs_sub_le (f x) (f a) (f y)
  rw [abs_sub_comm (f a) (f y)] at this
  linarith

/-! ### Problem 4-19(iii), (iv): counting sevens -/

/-- The set of places holding a `7`. -/
def sevens (x : ℝ) : Set ℕ := {k | 1 ≤ k ∧ digit k x = 7}

/-- Problem 4-19(iii): the number of `7`s if finite, `0` otherwise
(`Set.ncard` is `0` on infinite sets). -/
noncomputable def count7 (x : ℝ) : ℝ := ((sevens x).ncard : ℝ)

theorem sevens_pt7 (K J : ℕ) (a : ℝ) :
    (sevens (pt7 K J a)).Finite ∧ J ≤ (sevens (pt7 K J a)).ncard ∧
      (sevens (pt7 K J a)).ncard ≤ K + J := by
  obtain ⟨_, h7, h9⟩ := pt7_spec K J a
  have hsub : sevens (pt7 K J a) ⊆ ↑(Finset.Icc 1 (K + J)) := by
    intro k ⟨hk1, hk⟩
    simp only [Finset.coe_Icc, mem_Icc]
    refine ⟨hk1, ?_⟩
    by_contra hlt; push_neg at hlt
    rw [h9 k hlt] at hk; norm_num at hk
  have hfin : (sevens (pt7 K J a)).Finite := (Finset.finite_toSet _).subset hsub
  have hsup : (↑(Finset.Icc (K + 1) (K + J)) : Set ℕ) ⊆ sevens (pt7 K J a) := by
    intro k hk
    simp only [Finset.coe_Icc, mem_Icc] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = K + j := ⟨k - K, by omega⟩
    exact ⟨by omega, h7 j (by omega) (by omega)⟩
  refine ⟨hfin, ?_, ?_⟩
  · have := Set.ncard_le_ncard hsup hfin
    rw [Set.ncard_coe_finset, Nat.card_Icc] at this; omega
  · have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Nat.card_Icc] at this; omega

/-- Problem 2, Problem 4-19(iii): the number of `7`s (if finite, else `0`) is
continuous nowhere: arbitrarily close to any `a` are points with at most `K + 1`
sevens and points with at least `K + 2` sevens. -/
theorem problem2_count7 (a : ℝ) : ¬ ContinuousAtPoint count7 a := by
  refine not_cont_two one_pos fun δ hδ => ?_
  obtain ⟨K, hK⟩ := small_pow hδ
  obtain ⟨_, h1, h1'⟩ := sevens_pt7 K 1 a
  obtain ⟨_, h2, h2'⟩ := sevens_pt7 K (K + 2) a
  refine ⟨pt7 K (K + 2) a, pt7 K 1 a, (pt7_spec K _ a).1.trans hK, (pt7_spec K _ a).1.trans hK, ?_⟩
  unfold count7
  have : ((sevens (pt7 K 1 a)).ncard : ℝ) + 1 ≤ (sevens (pt7 K (K + 2) a)).ncard := by
    exact_mod_cast (show (sevens (pt7 K 1 a)).ncard + 1 ≤ (sevens (pt7 K (K + 2) a)).ncard by omega)
  rw [abs_of_nonneg (by linarith)]; linarith

open Classical in
/-- Problem 4-19(iv): `0` if there are finitely many `7`s, `1` otherwise. -/
noncomputable def inf7 (x : ℝ) : ℝ := if (sevens x).Finite then 0 else 1

/-- Problem 2, Problem 4-19(iv): continuous nowhere (points with finitely many and
with infinitely many `7`s are found arbitrarily close to every point). -/
theorem problem2_inf7 (a : ℝ) : ¬ ContinuousAtPoint inf7 a := by
  refine not_cont_two one_pos fun δ hδ => ?_
  obtain ⟨K, hK⟩ := small_pow hδ
  obtain ⟨hn1, h7⟩ := rep7_spec K a
  have hinf : ¬ (sevens (rep7 K a)).Finite := by
    intro hfin
    obtain ⟨b, hb⟩ := hfin.bddAbove
    have := hb (show K + (b + 1) ∈ sevens (rep7 K a) from ⟨by omega, h7 (b + 1) (by omega)⟩)
    omega
  refine ⟨rep7 K a, pt7 K 1 a, hn1.trans hK, (pt7_spec K 1 a).1.trans hK, ?_⟩
  unfold inf7
  rw [if_neg hinf, if_pos (sevens_pt7 K 1 a).1]; norm_num

/-! ### Problem 4-19(v): cutting off after the first `7` -/

open Classical in
/-- Problem 4-19(v): replace all digits after the first `7` (if any) by `0`. -/
noncomputable def cut7 (x : ℝ) : ℝ :=
  if h : ∃ k, 1 ≤ k ∧ digit k x = 7 then (D (Nat.find h) x : ℝ) / 10 ^ (Nat.find h) else x

theorem find_eq {x : ℝ} {c : ℤ} {k : ℕ} (hk1 : 1 ≤ k) (hk : digit k x = c)
    (hmin : ∀ i, 1 ≤ i → i < k → digit i x ≠ c) (h : ∃ k, 1 ≤ k ∧ digit k x = c) :
    Nat.find h = k := by
  classical
  refine le_antisymm (Nat.find_min' h ⟨hk1, hk⟩) ?_
  by_contra hlt; push_neg at hlt
  exact hmin _ (Nat.find_spec h).1 hlt (Nat.find_spec h).2

/-- `D k x / 10ᵏ < x ≤ D k x / 10ᵏ + 1/10ᵏ`. -/
theorem trunc_spec (k : ℕ) (x : ℝ) :
    (D k x : ℝ) / 10 ^ k < x ∧ x ≤ (D k x : ℝ) / 10 ^ k + 1 / 10 ^ k := by
  obtain ⟨h1, h2⟩ := D_spec k x
  have hp : (0:ℝ) < 10 ^ k := by positivity
  constructor
  · rw [div_lt_iff₀ hp]; linarith
  · rw [← add_div, le_div_iff₀ hp]; linarith

/-- If `10^(k−1) a` were an integer, the `k`-th digit would be `9`. -/
theorem prev_not_int {k : ℕ} (hk : 1 ≤ k) {a : ℝ} {c : ℤ} (hc : digit k a = c) (hc9 : c ≠ 9) :
    ¬ ∃ m : ℤ, (10:ℝ) ^ (k - 1) * a = m := by
  rintro ⟨m, hm⟩
  exact hc9 (hc ▸ nine_after hm k (by omega))

/-- Problem 2, Problem 4-19(v): `cut7` is continuous at `a` except exactly when the
first `7` of `a` sits at a place `k` with `10ᵏ a` an integer (i.e. `a` ends
`…7999…`; there `cut7` jumps up by `10⁻ᵏ` to the right). -/
theorem problem2_cut7 (a : ℝ) :
    ContinuousAtPoint cut7 a ↔ ¬ ∃ k, 1 ≤ k ∧ digit k a = 7 ∧
      (∀ i, 1 ≤ i → i < k → digit i a ≠ 7) ∧ ∃ m : ℤ, (10:ℝ) ^ k * a = m := by
  classical
  constructor
  · rintro hc ⟨k, hk1, hk7, hmin, m, hm⟩
    have ha : ∃ k, 1 ≤ k ∧ digit k a = 7 := ⟨k, hk1, hk7⟩
    have hga : cut7 a = (D k a : ℝ) / 10 ^ k := by
      unfold cut7; rw [dif_pos ha, find_eq hk1 hk7 hmin ha]
    have hp : (0:ℝ) < 10 ^ k := by positivity
    obtain ⟨δ₁, hδ₁, h₁⟩ := right_const_D k a
    obtain ⟨δ₂, hδ₂, h₂⟩ := loc_const_D (prev_not_int hk1 hk7 (by norm_num))
    refine not_cont_right (c := 1 / 10 ^ k) (by positivity) (lt_min hδ₁ hδ₂)
      (fun x hx1 hx2 => ?_) hc
    have e1 := h₁ x hx1 (by linarith [min_le_left δ₁ δ₂])
    rw [hm, Int.floor_intCast] at e1
    have e2 := h₂ x (by rw [abs_lt]; constructor <;> linarith [min_le_right δ₁ δ₂])
    have hDa := D_of_int hm
    -- digits before `k` agree with those of `a`
    have hag := digits_agree e2
    -- `cut7 x ≥ a`
    have hge : a ≤ cut7 x := by
      unfold cut7
      split_ifs with hx
      · set j := Nat.find hx
        have hj := Nat.find_spec hx
        have hkj : k ≤ j := by
          by_contra hlt; push_neg at hlt
          exact hmin j hj.1 hlt (by rw [← hag j (by omega)]; exact hj.2)
        have := mult_le hkj (D_spec k x).1
        rw [e1] at this
        have hc : ((m * 10 ^ (j - k) : ℤ) : ℝ) ≤ D j x := by exact_mod_cast this
        push_cast at hc
        have hj' : (10:ℝ) ^ j = 10 ^ k * 10 ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hkj]
        rw [le_div_iff₀ (by positivity), hj']
        calc a * (10 ^ k * 10 ^ (j - k)) = (10 ^ k * a) * 10 ^ (j - k) := by ring
          _ = m * 10 ^ (j - k) := by rw [hm]
          _ ≤ D j x := hc
      · exact hx1.le
    rw [hga, hDa, abs_of_nonneg (by
      have : ((m - 1 : ℤ) : ℝ) / 10 ^ k < a := by
        rw [div_lt_iff₀ hp]; push_cast; linarith
      linarith)]
    have : ((m - 1 : ℤ) : ℝ) / 10 ^ k = a - 1 / 10 ^ k := by
      field_simp; push_cast; linarith
    linarith
  · intro hnot
    by_cases ha : ∃ k, 1 ≤ k ∧ digit k a = 7
    · -- the first `7` is at `k`, and `10ᵏ a` is not an integer: `cut7` is locally constant
      set k := Nat.find ha
      have hk := Nat.find_spec ha
      have hmin : ∀ i, 1 ≤ i → i < k → digit i a ≠ 7 := fun i hi hik h =>
        Nat.find_min ha hik ⟨hi, h⟩
      have hni : ¬ ∃ m : ℤ, (10:ℝ) ^ k * a = m := fun hm => hnot ⟨k, hk.1, hk.2, hmin, hm⟩
      obtain ⟨δ, hδ, hd⟩ := loc_const_D hni
      refine cont_of_loc_const hδ fun x hx => ?_
      have hag := digits_agree (hd x hx)
      have hx7 : ∃ k, 1 ≤ k ∧ digit k x = 7 := ⟨k, hk.1, by rw [hag k le_rfl]; exact hk.2⟩
      unfold cut7
      rw [dif_pos hx7, dif_pos ha, find_eq hk.1 (by rw [hag k le_rfl]; exact hk.2)
        (fun i hi hik => by rw [hag i hik.le]; exact hmin i hi hik) hx7, hd x hx]
    · -- no `7` at all: `cut7 a = a`, and `cut7 x` is close to `x`
      have hga : cut7 a = a := by unfold cut7; rw [dif_neg ha]
      intro ε hε
      obtain ⟨K, hK⟩ := small_pow (show 0 < ε / 2 by linarith)
      have hρ : 0 < a - D K a / 10 ^ K := by linarith [(trunc_spec K a).1]
      refine ⟨min (ε / 2) (a - D K a / 10 ^ K), lt_min (by linarith) hρ, fun x hx => ?_⟩
      have hx1 := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 := lt_of_lt_of_le hx (min_le_right _ _)
      rw [hga]
      unfold cut7
      split_ifs with hx7
      · set k := Nat.find hx7
        have hk := Nat.find_spec hx7
        obtain ⟨t1, t2⟩ := trunc_spec k x
        by_cases hkK : K < k
        · have : 1 / (10:ℝ) ^ k ≤ 1 / 10 ^ K :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hkK.le)
          rw [abs_lt] at hx1 ⊢; constructor <;> linarith
        · push_neg at hkK
          have hne : D k x ≠ D k a := fun h => ha ⟨k, hk.1, by
            rw [← digits_agree h k le_rfl]; exact hk.2⟩
          have hp : (0:ℝ) < 10 ^ k := by positivity
          obtain ⟨d1, d2⟩ := D_spec k x
          -- `a` lies outside `(D k x, D k x + 1]` at scale `10ᵏ`
          have hout : 10 ^ k * a ≤ D k x ∨ (D k x : ℝ) + 1 < 10 ^ k * a := by
            by_contra hc; push_neg at hc
            exact hne (D_eq hc.1 hc.2).symm
          rcases hout with h | h
          · have : a ≤ (D k x : ℝ) / 10 ^ k := by rw [le_div_iff₀ hp]; linarith
            rw [abs_lt] at hx1 ⊢; constructor <;> linarith
          · exfalso
            have hm := mult_le hkK (z := D k x + 1) (a := a) (by push_cast; exact h)
            have hc : ((D k x + 1 : ℤ) : ℝ) * 10 ^ (K - k) ≤ D K a := by exact_mod_cast hm
            push_cast at hc
            have hK' : (10:ℝ) ^ K = 10 ^ k * 10 ^ (K - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hkK]
            have hpK : (0:ℝ) < 10 ^ K := by positivity
            have hq : (0:ℝ) < 10 ^ (K - k) := by positivity
            -- `10^K x ≤ D K a`, yet `x > D K a / 10^K`
            have e1 : 10 ^ K * x ≤ D K a := by rw [hK']; nlinarith
            have e2 : (D K a : ℝ) / 10 ^ K < x := by
              rw [abs_lt] at hx2; linarith
            rw [div_lt_iff₀ hpK] at e2
            linarith
      · rw [abs_lt] at hx1 ⊢; constructor <;> linarith

/-! ### Problem 4-19(vi): the place of the first `1` -/

open Classical in
/-- Problem 4-19(vi): `0` if `1` never appears, `n` if the first `1` is in the `n`-th place. -/
noncomputable def first1 (x : ℝ) : ℝ :=
  if h : ∃ k, 1 ≤ k ∧ digit k x = 1 then (Nat.find h : ℝ) else 0

/-- Problem 2, Problem 4-19(vi): `first1` is continuous at `a` exactly when `a` has
a `1`, in the `k`-th place say, with `10ᵏ a` not an integer.  (Near a point
without `1`s there are points with a `1`; if `10ᵏ a` is an integer, just to the
right the `k`-th digit becomes `2`.) -/
theorem problem2_first1 (a : ℝ) :
    ContinuousAtPoint first1 a ↔ ∃ k, 1 ≤ k ∧ digit k a = 1 ∧
      (∀ i, 1 ≤ i → i < k → digit i a ≠ 1) ∧ ¬ ∃ m : ℤ, (10:ℝ) ^ k * a = m := by
  classical
  constructor
  · intro hc
    by_contra hnot
    by_cases ha : ∃ k, 1 ≤ k ∧ digit k a = 1
    · obtain ⟨k, hk, hmin⟩ : ∃ k, (1 ≤ k ∧ digit k a = 1) ∧
          ∀ i, 1 ≤ i → i < k → digit i a ≠ 1 :=
        ⟨Nat.find ha, Nat.find_spec ha, fun i hi hik h => Nat.find_min ha hik ⟨hi, h⟩⟩
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (10:ℝ) ^ k * a = m := by
        by_contra h; exact hnot ⟨k, hk.1, hk.2, hmin, h⟩
      have hfa : first1 a = k := by unfold first1; rw [dif_pos ha, find_eq hk.1 hk.2 hmin ha]
      obtain ⟨δ₁, hδ₁, h₁⟩ := right_const_D k a
      obtain ⟨δ₂, hδ₂, h₂⟩ := loc_const_D (prev_not_int hk.1 hk.2 (by norm_num))
      refine not_cont_right one_pos (lt_min hδ₁ hδ₂) (fun x hx1 hx2 => ?_) hc
      have e1 := h₁ x hx1 (by linarith [min_le_left δ₁ δ₂])
      rw [hm, Int.floor_intCast] at e1
      have e2 := h₂ x (by rw [abs_lt]; constructor <;> linarith [min_le_right δ₁ δ₂])
      have hag := digits_agree e2
      have hDa := D_of_int hm
      -- the `k`-th digit of `x` is one more than that of `a`, i.e. `2`
      have hdk : digit k x = 2 := by
        have h2 : D k a - 10 * D (k - 1) a = 1 := hk.2
        show D k x - 10 * D (k - 1) x = 2
        rw [e1, e2]; rw [hDa] at h2; omega
      rw [hfa]
      unfold first1
      split_ifs with hx
      · have hj := Nat.find_spec hx
        have hjk : Nat.find hx ≠ k := fun h => by
          have := hj.2; rw [h, hdk] at this; norm_num at this
        have hkj : k < Nat.find hx := by
          by_contra hle; push_neg at hle
          have hlt : Nat.find hx < k := lt_of_le_of_ne hle hjk
          exact hmin _ hj.1 hlt (by rw [← hag _ (by omega)]; exact hj.2)
        have : (k:ℝ) + 1 ≤ Nat.find hx := by exact_mod_cast hkj
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (1:ℝ) ≤ k := by exact_mod_cast hk.1
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; exact this
    · -- no `1`: nearby points with a `1` have `first1 ≥ 1`
      have hfa : first1 a = 0 := by unfold first1; rw [dif_neg ha]
      refine not_cont_near one_pos (fun δ hδ => ?_) hc
      obtain ⟨K, hK⟩ := small_pow hδ
      obtain ⟨hnear, h1⟩ := rep1_spec K a
      refine ⟨rep1 K a, hnear.trans hK, ?_⟩
      have hx : ∃ k, 1 ≤ k ∧ digit k (rep1 K a) = 1 := ⟨K + 1, by omega, h1⟩
      rw [hfa]; unfold first1; rw [dif_pos hx, sub_zero]
      have : (1:ℝ) ≤ Nat.find hx := by exact_mod_cast (Nat.find_spec hx).1
      rw [abs_of_pos (by linarith)]; exact this
  · rintro ⟨k, hk1, hk, hmin, hni⟩
    have ha : ∃ k, 1 ≤ k ∧ digit k a = 1 := ⟨k, hk1, hk⟩
    obtain ⟨δ, hδ, hd⟩ := loc_const_D hni
    refine cont_of_loc_const hδ fun x hx => ?_
    have hag := digits_agree (hd x hx)
    have hx1 : ∃ k, 1 ≤ k ∧ digit k x = 1 := ⟨k, hk1, by rw [hag k le_rfl]; exact hk⟩
    unfold first1
    rw [dif_pos hx1, dif_pos ha, find_eq hk1 (by rw [hag k le_rfl]; exact hk)
      (fun i hi hik => by rw [hag i hik.le]; exact hmin i hi hik) hx1, find_eq hk1 hk hmin ha]

end Chapter06
end Spivak
