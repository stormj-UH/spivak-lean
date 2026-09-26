/-
# Spivak, *Calculus*, Appendix to Chapter 11: the remaining problems

Completes the convexity problems begun in `Chapter11Appendix.lean` (convexity is
Spivak's strict notion `ConvexOnI`):

* Problem 1: regions of convexity/concavity and inflection points of the six functions
  of Problem 11-1 (including the double-starred (iv));
* Problem 2 (the inflection-point principle behind sketching `f` from `f'`; Figure 30
  is not reproduced), Problem 3 (two convex functions agreeing exactly on `ℤ`),
  5(c) (second-derivative proof), 7;
* Problem 6 (shape of a convex function, with and without differentiability),
  8(b, c) (midpoint convexity), 10 (one-sided derivatives), 11(b) (discontinuities on a
  closed interval), 12 (`WeaklyConvexOnI` and the weak forms of the theorems), 13
  (convex epigraph).

Auxiliary lemmas carry prefixes (`pD1_`, `pD2_`, `pE3_`) from the sections they were
written for.

**Corrections to Spivak:** in Problem 7, `x²` also fails positivity, so `x² + 1` is used
to isolate the "decreasing" hypothesis; in Problem 6(c) the monotone pieces must be taken
strictly left/right of `c` (with closed halves it fails without continuity).
-/
import SpivakCalculus.Chapter11Appendix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11
namespace Appendix

section Problem1

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 1: tools -/

/-- A point of inflection of `f` (on the domain `A`): `a ∈ A`, and the type of
convexity changes at `a` — on some `(a − δ, a)` the function is convex and on
`(a, a + δ)` concave, or the other way round. -/
def pD1_Inflection (f : ℝ → ℝ) (A : Set ℝ) (a : ℝ) : Prop :=
  a ∈ A ∧ ∃ δ > 0, (ConvexOnI f (Ioo (a - δ) a) ∧ ConcaveOnI f (Ioo a (a + δ))) ∨
    (ConcaveOnI f (Ioo (a - δ) a) ∧ ConvexOnI f (Ioo a (a + δ)))

/-- Convexity passes to subsets. -/
theorem pD1_cv_convex_sub {f : ℝ → ℝ} {I J : Set ℝ} (h : ConvexOnI f I) (hJ : J ⊆ I) :
    ConvexOnI f J :=
  fun a ha b hb x hax hxb => h a (hJ ha) b (hJ hb) x hax hxb

/-- Concavity passes to subsets. -/
theorem pD1_cv_concave_sub {f : ℝ → ℝ} {I J : Set ℝ} (h : ConcaveOnI f I) (hJ : J ⊆ I) :
    ConcaveOnI f J :=
  fun a ha b hb x hax hxb => h a (hJ ha) b (hJ hb) x hax hxb

/-- `f'' > 0` on an interval ⇒ `f` convex there (Theorem 2, with Mathlib derivatives). -/
theorem pD1_cv_convex {f f' f'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h1 : ∀ x ∈ I, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ I, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ I, 0 < f'' x) : ConvexOnI f I :=
  Appendix.theorem2 hI (fun x hx => Bridge.of_hasDerivAt (h1 x hx))
    (Appendix.strictMonoOn_of_deriv_pos hI (fun x hx => Bridge.of_hasDerivAt (h2 x hx)) hpos)

/-- `f'' < 0` on an interval ⇒ `f` concave there. -/
theorem pD1_cv_concave {f f' f'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (h1 : ∀ x ∈ I, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ I, HasDerivAt f' (f'' x) x)
    (hneg : ∀ x ∈ I, f'' x < 0) : ConcaveOnI f I :=
  concave_iff_neg_convex.mpr (pD1_cv_convex (f' := fun x => -f' x) (f'' := fun x => -f'' x) hI
    (fun x hx => (h1 x hx).neg) (fun x hx => (h2 x hx).neg) (fun x hx => by linarith [hneg x hx]))

/-- No function is both convex and concave on a nondegenerate interval. -/
theorem pD1_cv_not_both {f : ℝ → ℝ} {u v : ℝ} (huv : u < v) (h1 : ConvexOnI f (Ioo u v))
    (h2 : ConcaveOnI f (Ioo u v)) : False := by
  have ha : u + (v - u) / 4 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hb : v - (v - u) / 4 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have := h1 _ ha _ hb ((u + v) / 2) (by linarith) (by linarith)
  have := h2 _ ha _ hb ((u + v) / 2) (by linarith) (by linarith)
  linarith

/-- A point inside an open interval on which `f` is convex (or concave) is not a point
of inflection. -/
theorem pD1_cv_not_infl {f : ℝ → ℝ} {A I : Set ℝ} {x p q : ℝ} (hx : x ∈ Ioo p q)
    (hsub : Ioo p q ⊆ I) (h : ConvexOnI f I ∨ ConcaveOnI f I) : ¬ pD1_Inflection f A x := by
  rintro ⟨-, δ, hδ, hcase⟩
  obtain ⟨hpx, hxq⟩ := hx
  have hL1 : Ioo (max (x - δ) p) x ⊆ Ioo (x - δ) x := fun y hy =>
    ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2⟩
  have hL2 : Ioo (max (x - δ) p) x ⊆ I := fun y hy =>
    hsub ⟨lt_of_le_of_lt (le_max_right _ _) hy.1, by linarith [hy.2]⟩
  have hR1 : Ioo x (min (x + δ) q) ⊆ Ioo x (x + δ) := fun y hy =>
    ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
  have hR2 : Ioo x (min (x + δ) q) ⊆ I := fun y hy =>
    hsub ⟨by linarith [hy.1], lt_of_lt_of_le hy.2 (min_le_right _ _)⟩
  have hL : max (x - δ) p < x := max_lt (by linarith) hpx
  have hR : x < min (x + δ) q := lt_min (by linarith) hxq
  rcases h with h | h <;> rcases hcase with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact pD1_cv_not_both hR (pD1_cv_convex_sub h hR2) (pD1_cv_concave_sub hr hR1)
  · exact pD1_cv_not_both hL (pD1_cv_convex_sub h hL2) (pD1_cv_concave_sub hl hL1)
  · exact pD1_cv_not_both hL (pD1_cv_convex_sub hl hL1) (pD1_cv_concave_sub h hL2)
  · exact pD1_cv_not_both hR (pD1_cv_convex_sub hr hR1) (pD1_cv_concave_sub h hR2)

/-- A change of convexity type across `a ∈ A` gives a point of inflection. -/
theorem pD1_cv_infl_of {f : ℝ → ℝ} {A : Set ℝ} {a u v : ℝ} (ha : a ∈ A) (hu : u < a) (hv : a < v)
    (h : (ConvexOnI f (Ioo u a) ∧ ConcaveOnI f (Ioo a v)) ∨
      (ConcaveOnI f (Ioo u a) ∧ ConvexOnI f (Ioo a v))) : pD1_Inflection f A a := by
  refine ⟨ha, min (a - u) (v - a), lt_min (by linarith) (by linarith), ?_⟩
  have h1 : Ioo (a - min (a - u) (v - a)) a ⊆ Ioo u a := fun y hy =>
    ⟨by linarith [hy.1, min_le_left (a - u) (v - a)], hy.2⟩
  have h2 : Ioo a (a + min (a - u) (v - a)) ⊆ Ioo a v := fun y hy =>
    ⟨hy.1, by linarith [hy.2, min_le_right (a - u) (v - a)]⟩
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨pD1_cv_convex_sub hl h1, pD1_cv_concave_sub hr h2⟩
  · exact Or.inr ⟨pD1_cv_concave_sub hl h1, pD1_cv_convex_sub hr h2⟩

/-- `d² > 0` when `d ≠ 0`. -/
theorem pD1_cv_sq_pos {d : ℝ} (h : d ≠ 0) : 0 < d ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))

/-- The unique real root `α ∈ (−1, 0)` of `x⁵ + x + 1`. -/
theorem pD1_cv_root5 : ∃ α : ℝ, -1 < α ∧ α < 0 ∧ ∀ x : ℝ, (x ^ 5 + x + 1 < 0 ↔ x < α) ∧
    (x ^ 5 + x + 1 = 0 ↔ x = α) ∧ (0 < x ^ 5 + x + 1 ↔ α < x) := by
  have hmono : StrictMono (fun x : ℝ => x ^ 5 + x + 1) := fun u v huv => by
    have := Odd.strictMono_pow (R := ℝ) (show Odd 5 by decide) huv
    show u ^ 5 + u + 1 < v ^ 5 + v + 1
    linarith
  obtain ⟨α, ⟨h1, h2⟩, hα⟩ := intermediate_value_Ioo (show (-1:ℝ) ≤ 0 by norm_num)
    (f := fun x : ℝ => x ^ 5 + x + 1) (by fun_prop : Continuous _).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨by norm_num, by norm_num⟩)
  have hα' : α ^ 5 + α + 1 = 0 := hα
  refine ⟨α, h1, h2, fun x => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · exact hmono.lt_iff_lt.mp (show x ^ 5 + x + 1 < α ^ 5 + α + 1 by linarith)
  · have := hmono h
    simp only at this
    linarith
  · exact hmono.injective (show x ^ 5 + x + 1 = α ^ 5 + α + 1 by linarith)
  · rw [h]; exact hα'
  · exact hmono.lt_iff_lt.mp (show α ^ 5 + α + 1 < x ^ 5 + x + 1 by linarith)
  · have := hmono h
    simp only at this
    linarith

/-- `15x⁸ − 10x³ + 1` has exactly two real roots `r₁ ∈ (0, 3/4)` and `r₂ ∈ (4/5, 1)`;
it is positive outside `[r₁, r₂]` and negative inside. -/
theorem pD1_cv_g_roots : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < 3 / 4 ∧ 4 / 5 < r₂ ∧ r₂ < 1 ∧
    15 * r₁ ^ 8 - 10 * r₁ ^ 3 + 1 = 0 ∧ 15 * r₂ ^ 8 - 10 * r₂ ^ 3 + 1 = 0 ∧
    (∀ x : ℝ, x < r₁ → 0 < 15 * x ^ 8 - 10 * x ^ 3 + 1) ∧
    (∀ x : ℝ, r₁ < x → x < r₂ → 15 * x ^ 8 - 10 * x ^ 3 + 1 < 0) ∧
    (∀ x : ℝ, r₂ < x → 0 < 15 * x ^ 8 - 10 * x ^ 3 + 1) := by
  set g : ℝ → ℝ := fun x => 15 * x ^ 8 - 10 * x ^ 3 + 1 with hg
  have hgc : Continuous g := by fun_prop
  have hgd : ∀ x, HasDerivAt g (120 * x ^ 7 - 30 * x ^ 2) x := fun x => by
    have := (((hasDerivAt_pow 8 x).const_mul 15).sub ((hasDerivAt_pow 3 x).const_mul 10)).add_const 1
    exact this.congr_deriv (by norm_num <;> ring)
  -- `g' = 30x²(4x⁵ − 1)`: decreasing on `[0, 3/4]`, increasing on `[4/5, ∞)`
  have hanti : StrictAntiOn g (Icc 0 (3 / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      rw [(hgd x).deriv]
      have h5 : x ^ 5 < (3 / 4) ^ 5 := pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num)
      have hx2 : 0 < x ^ 2 := by have := hx.1; positivity
      rw [show 120 * x ^ 7 - 30 * x ^ 2 = 30 * x ^ 2 * (4 * x ^ 5 - 1) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) (by norm_num at h5; linarith)
  have hmono : StrictMonoOn g (Ici (4 / 5)) :=
    _root_.strictMonoOn_of_deriv_pos (convex_Ici _) hgc.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      have hx' : (4 / 5 : ℝ) < x := hx
      rw [(hgd x).deriv]
      have h5 : (4 / 5 : ℝ) ^ 5 < x ^ 5 := pow_lt_pow_left₀ hx' (by norm_num) (by norm_num)
      have hx2 : 0 < x ^ 2 := by positivity
      rw [show 120 * x ^ 7 - 30 * x ^ 2 = 30 * x ^ 2 * (4 * x ^ 5 - 1) by ring]
      exact mul_pos (by positivity) (by norm_num at h5; linarith)
  have hmid : ∀ x ∈ Icc (3 / 4 : ℝ) (4 / 5), g x < 0 := fun x hx => by
    have h8 : x ^ 8 ≤ (4 / 5) ^ 8 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 8
    have h3 : (3 / 4 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx.1 3
    show 15 * x ^ 8 - 10 * x ^ 3 + 1 < 0
    norm_num at h8 h3
    linarith
  have g34 := hmid (3 / 4) ⟨le_refl _, by norm_num⟩
  have g45 := hmid (4 / 5) ⟨by norm_num, le_refl _⟩
  obtain ⟨r₁, ⟨h1a, h1b⟩, hr₁⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 3 / 4 by norm_num)
    hgc.continuousOn (show (0:ℝ) ∈ Ioo (g (3 / 4)) (g 0) from ⟨g34, by simp [hg]⟩)
  obtain ⟨r₂, ⟨h2a, h2b⟩, hr₂⟩ := intermediate_value_Ioo (show (4 / 5 : ℝ) ≤ 1 by norm_num)
    hgc.continuousOn (show (0:ℝ) ∈ Ioo (g (4 / 5)) (g 1) from ⟨g45, by norm_num [hg]⟩)
  refine ⟨r₁, r₂, h1a, h1b, h2a, h2b, hr₁, hr₂, fun x hx => ?_, fun x hx1 hx2 => ?_,
    fun x hx => ?_⟩
  · rcases le_or_gt x 0 with h0 | h0
    · have : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
      have : 0 ≤ x ^ 8 := by positivity
      linarith
    · have := hanti ⟨h0.le, by linarith⟩ ⟨h1a.le, h1b.le⟩ hx
      change 0 < g x
      linarith
  · change g x < 0
    rcases le_or_gt x (3 / 4) with h | h
    · have := hanti ⟨h1a.le, h1b.le⟩ ⟨by linarith, h⟩ hx1
      linarith
    · rcases le_or_gt x (4 / 5) with h' | h'
      · exact hmid x ⟨h.le, h'⟩
      · have := hmono (show (4 / 5 : ℝ) ≤ x from h'.le) (show (4 / 5 : ℝ) ≤ r₂ from h2a.le) hx2
        linarith
  · have := hmono (show (4 / 5 : ℝ) ≤ r₂ from h2a.le) (show (4 / 5 : ℝ) ≤ x by linarith) hx
    change 0 < g x
    linarith

/-! ### First and second derivatives of the six functions -/

theorem pD1_cv_d_i (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (3 * x ^ 2 - 2 * x - 8) x := by
  have := (((hasDerivAt_pow 3 x).sub (hasDerivAt_pow 2 x)).sub
    ((hasDerivAt_id' x).const_mul 8)).add_const 1
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_dd_i (x : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x - 8) (6 * x - 2) x := by
  have := (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_id' x).const_mul 2)).sub_const 8
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_d_ii (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 5 + x + 1) (5 * x ^ 4 + 1) x := by
  have := ((hasDerivAt_pow 5 x).add (hasDerivAt_id' x)).add_const 1
  exact this.congr_deriv (by norm_num)

theorem pD1_cv_dd_ii (x : ℝ) : HasDerivAt (fun x : ℝ => 5 * x ^ 4 + 1) (20 * x ^ 3) x := by
  have := ((hasDerivAt_pow 4 x).const_mul 5).add_const 1
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_d_iii (x : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2)
      (12 * x ^ 3 - 24 * x ^ 2 + 12 * x) x := by
  have := (((hasDerivAt_pow 4 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 8)).add
    ((hasDerivAt_pow 2 x).const_mul 6)
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_dd_iii (x : ℝ) :
    HasDerivAt (fun x : ℝ => 12 * x ^ 3 - 24 * x ^ 2 + 12 * x) (36 * x ^ 2 - 48 * x + 12) x := by
  have := (((hasDerivAt_pow 3 x).const_mul 12).sub ((hasDerivAt_pow 2 x).const_mul 24)).add
    ((hasDerivAt_id' x).const_mul 12)
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_d_iv {x : ℝ} (hx : x ^ 5 + x + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (-(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2) x := by
  have := (hasDerivAt_const x (1:ℝ)).div (pD1_cv_d_ii x) hx
  exact this.congr_deriv (by ring)

theorem pD1_cv_dd_iv {x : ℝ} (hx : x ^ 5 + x + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => -(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2)
      (2 * (15 * x ^ 8 - 10 * x ^ 3 + 1) / (x ^ 5 + x + 1) ^ 3) x := by
  have hn : HasDerivAt (fun x : ℝ => -(5 * x ^ 4 + 1)) (-(20 * x ^ 3)) x := (pD1_cv_dd_ii x).neg
  have := hn.div ((pD1_cv_d_ii x).fun_pow 2) (pow_ne_zero 2 hx)
  refine this.congr_deriv ?_
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hx)) (pow_ne_zero 3 hx)]
  push_cast
  ring

theorem pD1_cv_d_v (x : ℝ) :
    HasDerivAt (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) ((1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2) x := by
  have := ((hasDerivAt_id' x).add_const 1).div ((hasDerivAt_pow 2 x).add_const 1)
    (by positivity)
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_dd_v (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2)
      (2 * (x - 1) * (x ^ 2 + 4 * x + 1) / (x ^ 2 + 1) ^ 3) x := by
  have hn : HasDerivAt (fun x : ℝ => 1 - 2 * x - x ^ 2) (-2 - 2 * x) x := by
    have := (((hasDerivAt_id' x).const_mul 2).const_sub 1).sub (hasDerivAt_pow 2 x)
    exact this.congr_deriv (by norm_num <;> ring)
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).add_const 1
    exact this.congr_deriv (by norm_num)
  have := hn.div (hd.fun_pow 2) (by positivity)
  refine this.congr_deriv ?_
  have : x ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem pD1_cv_d_vi {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => x / (x ^ 2 - 1)) (-(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2) x := by
  have := (hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).sub_const 1) hx
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_cv_dd_vi {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => -(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2)
      (2 * x * (x ^ 2 + 3) / (x ^ 2 - 1) ^ 3) x := by
  have hn : HasDerivAt (fun x : ℝ => -(x ^ 2 + 1)) (-(2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).add_const 1).neg
    exact this.congr_deriv (by norm_num)
  have hd : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * x) x := by
    have := (hasDerivAt_pow 2 x).sub_const 1
    exact this.congr_deriv (by norm_num)
  have := hn.div (hd.fun_pow 2) (pow_ne_zero 2 hx)
  refine this.congr_deriv ?_
  field_simp
  ring

/-- `d³ < 0` when `d < 0`. -/
theorem pD1_cv_cube_neg {d : ℝ} (h : d < 0) : d ^ 3 < 0 := by
  have := mul_neg_of_neg_of_pos h (pD1_cv_sq_pos h.ne)
  calc d ^ 3 = d * d ^ 2 := by ring
    _ < 0 := this

/-! ## Problem 1: convexity, concavity and inflection points of the functions of
Chapter 11, Problem 1

"Point of inflection" is formalized by `pD1_Inflection f A a`: `a` lies in the natural
domain `A` and the convexity type changes at `a`.  In each case we give the regions
of convexity/concavity (from the sign of `f''`, via Theorem 2) and prove that the
inflection points are exactly the ones listed. -/

/-- (i) The first and second derivatives of `x³ − x² − 8x + 1`. -/
theorem problem1_i_deriv (x : ℝ) :
    HasDerivAtPoint (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) x (3 * x ^ 2 - 2 * x - 8) ∧
      HasDerivAtPoint (fun x : ℝ => 3 * x ^ 2 - 2 * x - 8) x (6 * x - 2) :=
  ⟨Bridge.of_hasDerivAt (pD1_cv_d_i x), Bridge.of_hasDerivAt (pD1_cv_dd_i x)⟩

/-- (i) `x³ − x² − 8x + 1` is concave on `(−∞, 1/3)` and convex on `(1/3, ∞)`; its only
inflection point is `1/3`. -/
theorem problem1_i :
    ConcaveOnI (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Iio (1 / 3)) ∧
      ConvexOnI (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Ioi (1 / 3)) ∧
      ∀ x, pD1_Inflection (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) univ x ↔ x = 1 / 3 := by
  have hcc : ConcaveOnI (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Iio (1 / 3)) :=
    pD1_cv_concave ordConnected_Iio (fun x _ => pD1_cv_d_i x) (fun x _ => pD1_cv_dd_i x)
      fun x (hx : x < 1 / 3) => by linarith
  have hcv : ConvexOnI (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Ioi (1 / 3)) :=
    pD1_cv_convex ordConnected_Ioi (fun x _ => pD1_cv_d_i x) (fun x _ => pD1_cv_dd_i x)
      fun x (hx : 1 / 3 < x) => by linarith
  refine ⟨hcc, hcv, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact pD1_cv_not_infl (p := x - 1) (q := 1 / 3) ⟨by linarith, hx⟩ Ioo_subset_Iio_self
        (Or.inr hcc) h
    · exact pD1_cv_not_infl (p := 1 / 3) (q := x + 1) ⟨hx, by linarith⟩ Ioo_subset_Ioi_self
        (Or.inl hcv) h
  · subst h
    exact pD1_cv_infl_of (u := 0) (v := 1) (mem_univ _) (by norm_num) (by norm_num)
      (Or.inr ⟨pD1_cv_concave_sub hcc Ioo_subset_Iio_self,
        pD1_cv_convex_sub hcv Ioo_subset_Ioi_self⟩)

/-- (ii) The first and second derivatives of `x⁵ + x + 1`. -/
theorem problem1_ii_deriv (x : ℝ) :
    HasDerivAtPoint (fun x : ℝ => x ^ 5 + x + 1) x (5 * x ^ 4 + 1) ∧
      HasDerivAtPoint (fun x : ℝ => 5 * x ^ 4 + 1) x (20 * x ^ 3) :=
  ⟨Bridge.of_hasDerivAt (pD1_cv_d_ii x), Bridge.of_hasDerivAt (pD1_cv_dd_ii x)⟩

/-- (ii) `x⁵ + x + 1` is concave on `(−∞, 0)` and convex on `(0, ∞)`; its only inflection
point is `0`. -/
theorem problem1_ii :
    ConcaveOnI (fun x : ℝ => x ^ 5 + x + 1) (Iio 0) ∧
      ConvexOnI (fun x : ℝ => x ^ 5 + x + 1) (Ioi 0) ∧
      ∀ x, pD1_Inflection (fun x : ℝ => x ^ 5 + x + 1) univ x ↔ x = 0 := by
  have hcc : ConcaveOnI (fun x : ℝ => x ^ 5 + x + 1) (Iio 0) :=
    pD1_cv_concave ordConnected_Iio (fun x _ => pD1_cv_d_ii x) (fun x _ => pD1_cv_dd_ii x)
      fun x (hx : x < 0) => by linarith [pD1_cv_cube_neg hx]
  have hcv : ConvexOnI (fun x : ℝ => x ^ 5 + x + 1) (Ioi 0) :=
    pD1_cv_convex ordConnected_Ioi (fun x _ => pD1_cv_d_ii x) (fun x _ => pD1_cv_dd_ii x)
      fun x (hx : 0 < x) => by positivity
  refine ⟨hcc, hcv, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact pD1_cv_not_infl (p := x - 1) (q := 0) ⟨by linarith, hx⟩ Ioo_subset_Iio_self
        (Or.inr hcc) h
    · exact pD1_cv_not_infl (p := 0) (q := x + 1) ⟨hx, by linarith⟩ Ioo_subset_Ioi_self
        (Or.inl hcv) h
  · subst h
    exact pD1_cv_infl_of (u := -1) (v := 1) (mem_univ _) (by norm_num) (by norm_num)
      (Or.inr ⟨pD1_cv_concave_sub hcc Ioo_subset_Iio_self,
        pD1_cv_convex_sub hcv Ioo_subset_Ioi_self⟩)

/-- (iii) The first and second derivatives of `3x⁴ − 8x³ + 6x²`. -/
theorem problem1_iii_deriv (x : ℝ) :
    HasDerivAtPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) x
        (12 * x ^ 3 - 24 * x ^ 2 + 12 * x) ∧
      HasDerivAtPoint (fun x : ℝ => 12 * x ^ 3 - 24 * x ^ 2 + 12 * x) x
        (36 * x ^ 2 - 48 * x + 12) :=
  ⟨Bridge.of_hasDerivAt (pD1_cv_d_iii x), Bridge.of_hasDerivAt (pD1_cv_dd_iii x)⟩

/-- (iii) `3x⁴ − 8x³ + 6x²` (`f'' = 12(3x − 1)(x − 1)`) is convex on `(−∞, 1/3)`, concave
on `(1/3, 1)` and convex on `(1, ∞)`; its inflection points are `1/3` and `1`. -/
theorem problem1_iii :
    ConvexOnI (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Iio (1 / 3)) ∧
      ConcaveOnI (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Ioo (1 / 3) 1) ∧
      ConvexOnI (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Ioi 1) ∧
      ∀ x, pD1_Inflection (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) univ x ↔
        x = 1 / 3 ∨ x = 1 := by
  have h1 : ConvexOnI (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Iio (1 / 3)) :=
    pD1_cv_convex ordConnected_Iio (fun x _ => pD1_cv_d_iii x) (fun x _ => pD1_cv_dd_iii x)
      fun x (hx : x < 1 / 3) => by
        nlinarith [mul_pos (show (0:ℝ) < 1 - 3 * x by linarith) (show (0:ℝ) < 1 - x by linarith)]
  have h2 : ConcaveOnI (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Ioo (1 / 3) 1) :=
    pD1_cv_concave ordConnected_Ioo (fun x _ => pD1_cv_d_iii x) (fun x _ => pD1_cv_dd_iii x)
      fun x hx => by
        nlinarith [mul_pos (show (0:ℝ) < 3 * x - 1 by linarith [hx.1])
          (show (0:ℝ) < 1 - x by linarith [hx.2])]
  have h3 : ConvexOnI (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Ioi 1) :=
    pD1_cv_convex ordConnected_Ioi (fun x _ => pD1_cv_d_iii x) (fun x _ => pD1_cv_dd_iii x)
      fun x (hx : 1 < x) => by
        nlinarith [mul_pos (show (0:ℝ) < 3 * x - 1 by linarith) (show (0:ℝ) < x - 1 by linarith)]
  refine ⟨h1, h2, h3, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    push_neg at hx
    rcases lt_or_gt_of_ne hx.1 with hx1 | hx1
    · exact pD1_cv_not_infl (p := x - 1) (q := 1 / 3) ⟨by linarith, hx1⟩ Ioo_subset_Iio_self
        (Or.inl h1) h
    · rcases lt_or_gt_of_ne hx.2 with hx2 | hx2
      · exact pD1_cv_not_infl (p := 1 / 3) (q := 1) ⟨hx1, hx2⟩ subset_rfl (Or.inr h2) h
      · exact pD1_cv_not_infl (p := 1) (q := x + 1) ⟨hx2, by linarith⟩ Ioo_subset_Ioi_self
          (Or.inl h3) h
  · rcases h with h | h <;> subst h
    · exact pD1_cv_infl_of (u := 0) (v := 1) (mem_univ _) (by norm_num) (by norm_num)
        (Or.inl ⟨pD1_cv_convex_sub h1 Ioo_subset_Iio_self, h2⟩)
    · exact pD1_cv_infl_of (u := 1 / 3) (v := 2) (mem_univ _) (by norm_num) (by norm_num)
        (Or.inr ⟨h2, pD1_cv_convex_sub h3 Ioo_subset_Ioi_self⟩)

/-- (iv) The first and second derivatives of `1/(x⁵ + x + 1)` on its domain:
`f'' = 2(15x⁸ − 10x³ + 1)/(x⁵ + x + 1)³`. -/
theorem problem1_iv_deriv {x : ℝ} (hx : x ^ 5 + x + 1 ≠ 0) :
    HasDerivAtPoint (fun x : ℝ => 1 / (x ^ 5 + x + 1)) x
        (-(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2) ∧
      HasDerivAtPoint (fun x : ℝ => -(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2) x
        (2 * (15 * x ^ 8 - 10 * x ^ 3 + 1) / (x ^ 5 + x + 1) ^ 3) :=
  ⟨Bridge.of_hasDerivAt (pD1_cv_d_iv hx), Bridge.of_hasDerivAt (pD1_cv_dd_iv hx)⟩

/-- (iv) (Spivak's double-starred case.)  Let `α ∈ (−1, 0)` be the unique root of
`x⁵ + x + 1`, and `0 < r₁ < r₂ < 1` the two real roots of `15x⁸ − 10x³ + 1`.  Then
`1/(x⁵ + x + 1)` is concave on `(−∞, α)`, convex on `(α, r₁)`, concave on `(r₁, r₂)`,
convex on `(r₂, ∞)`, and its inflection points are exactly `r₁` and `r₂` (the change at
`α` is at the vertical asymptote, outside the domain). -/
theorem problem1_iv :
    ∃ α r₁ r₂ : ℝ, -1 < α ∧ α < 0 ∧ 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧
      (∀ x : ℝ, x ^ 5 + x + 1 = 0 ↔ x = α) ∧
      (∀ x : ℝ, 15 * x ^ 8 - 10 * x ^ 3 + 1 = 0 ↔ x = r₁ ∨ x = r₂) ∧
      ConcaveOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Iio α) ∧
      ConvexOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioo α r₁) ∧
      ConcaveOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioo r₁ r₂) ∧
      ConvexOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioi r₂) ∧
      ∀ x, pD1_Inflection (fun x : ℝ => 1 / (x ^ 5 + x + 1)) {x | x ^ 5 + x + 1 ≠ 0} x ↔
        x = r₁ ∨ x = r₂ := by
  obtain ⟨α, hα1, hα2, hα⟩ := pD1_cv_root5
  obtain ⟨r₁, r₂, h1a, h1b, h2a, h2b, hr₁, hr₂, gpos1, gneg, gpos2⟩ := pD1_cv_g_roots
  have hDpos : ∀ x, α < x → 0 < x ^ 5 + x + 1 := fun x hx => (hα x).2.2.mpr hx
  have hDneg : ∀ x, x < α → x ^ 5 + x + 1 < 0 := fun x hx => (hα x).1.mpr hx
  have c1 : ConcaveOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Iio α) :=
    pD1_cv_concave ordConnected_Iio (fun x (hx : x < α) => pD1_cv_d_iv (hDneg x hx).ne)
      (fun x (hx : x < α) => pD1_cv_dd_iv (hDneg x hx).ne) fun x (hx : x < α) =>
        div_neg_of_pos_of_neg (by linarith [gpos1 x (by linarith)])
          (pD1_cv_cube_neg (hDneg x hx))
  have c2 : ConvexOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioo α r₁) :=
    pD1_cv_convex ordConnected_Ioo (fun x hx => pD1_cv_d_iv (hDpos x hx.1).ne')
      (fun x hx => pD1_cv_dd_iv (hDpos x hx.1).ne') fun x hx =>
        div_pos (by linarith [gpos1 x hx.2]) (pow_pos (hDpos x hx.1) 3)
  have c3 : ConcaveOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioo r₁ r₂) :=
    pD1_cv_concave ordConnected_Ioo (fun x hx => pD1_cv_d_iv (hDpos x (by linarith [hx.1])).ne')
      (fun x hx => pD1_cv_dd_iv (hDpos x (by linarith [hx.1])).ne') fun x hx =>
        div_neg_of_neg_of_pos (by linarith [gneg x hx.1 hx.2])
          (pow_pos (hDpos x (by linarith [hx.1])) 3)
  have c4 : ConvexOnI (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioi r₂) :=
    pD1_cv_convex ordConnected_Ioi
      (fun x (hx : r₂ < x) => pD1_cv_d_iv (hDpos x (by linarith)).ne')
      (fun x (hx : r₂ < x) => pD1_cv_dd_iv (hDpos x (by linarith)).ne') fun x (hx : r₂ < x) =>
        div_pos (by linarith [gpos2 x hx]) (pow_pos (hDpos x (by linarith)) 3)
  refine ⟨α, r₁, r₂, hα1, hα2, h1a, by linarith, h2b, fun x => (hα x).2.1,
    fun x => ⟨fun h => ?_, fun h => ?_⟩, c1, c2, c3, c4, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    push_neg at hx
    rcases lt_or_gt_of_ne hx.1 with hx1 | hx1
    · linarith [gpos1 x hx1]
    · rcases lt_or_gt_of_ne hx.2 with hx2 | hx2
      · linarith [gneg x hx1 hx2]
      · linarith [gpos2 x hx2]
  · rcases h with h | h <;> rw [h] <;> assumption
  · by_contra hx
    push_neg at hx
    have hA : x ^ 5 + x + 1 ≠ 0 := h.1
    rcases lt_trichotomy x α with hxa | hxa | hxa
    · exact pD1_cv_not_infl (p := x - 1) (q := α) ⟨by linarith, hxa⟩ Ioo_subset_Iio_self
        (Or.inr c1) h
    · exact hA ((hα x).2.1.mpr hxa)
    · rcases lt_or_gt_of_ne hx.1 with hx1 | hx1
      · exact pD1_cv_not_infl (p := α) (q := r₁) ⟨hxa, hx1⟩ subset_rfl (Or.inl c2) h
      · rcases lt_or_gt_of_ne hx.2 with hx2 | hx2
        · exact pD1_cv_not_infl (p := r₁) (q := r₂) ⟨hx1, hx2⟩ subset_rfl (Or.inr c3) h
        · exact pD1_cv_not_infl (p := r₂) (q := x + 1) ⟨hx2, by linarith⟩ Ioo_subset_Ioi_self
            (Or.inl c4) h
  · rcases h with h | h <;> rw [h]
    · exact pD1_cv_infl_of (u := α) (v := r₂) (show _ ≠ _ from (hDpos _ (by linarith)).ne')
        (by linarith) (by linarith) (Or.inl ⟨c2, c3⟩)
    · exact pD1_cv_infl_of (u := r₁) (v := r₂ + 1) (show _ ≠ _ from (hDpos _ (by linarith)).ne')
        (by linarith) (by linarith) (Or.inr ⟨c3, pD1_cv_convex_sub c4 Ioo_subset_Ioi_self⟩)

/-- (v) The first and second derivatives of `(x + 1)/(x² + 1)`:
`f'' = 2(x − 1)(x² + 4x + 1)/(x² + 1)³`. -/
theorem problem1_v_deriv (x : ℝ) :
    HasDerivAtPoint (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) x
        ((1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2) ∧
      HasDerivAtPoint (fun x : ℝ => (1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2) x
        (2 * (x - 1) * (x ^ 2 + 4 * x + 1) / (x ^ 2 + 1) ^ 3) :=
  ⟨Bridge.of_hasDerivAt (pD1_cv_d_v x), Bridge.of_hasDerivAt (pD1_cv_dd_v x)⟩

/-- (v) `(x + 1)/(x² + 1)` is concave on `(−∞, −2 − √3)`, convex on `(−2 − √3, −2 + √3)`,
concave on `(−2 + √3, 1)`, convex on `(1, ∞)`; its inflection points are `−2 − √3`,
`−2 + √3` and `1`. -/
theorem problem1_v :
    ConcaveOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Iio (-2 - √3)) ∧
      ConvexOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ioo (-2 - √3) (-2 + √3)) ∧
      ConcaveOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ioo (-2 + √3) 1) ∧
      ConvexOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ioi 1) ∧
      ∀ x, pD1_Inflection (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) univ x ↔
        x = -2 - √3 ∨ x = -2 + √3 ∨ x = 1 := by
  have ht : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht1 : 1 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have ht2 : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have e : ∀ x : ℝ, 2 * (x - 1) * (x ^ 2 + 4 * x + 1) =
      2 * ((x - 1) * ((x + 2 - √3) * (x + 2 + √3))) := fun x => by
    linear_combination (2 * (x - 1)) * ht
  have c1 : ConcaveOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Iio (-2 - √3)) :=
    pD1_cv_concave ordConnected_Iio (fun x _ => pD1_cv_d_v x) (fun x _ => pD1_cv_dd_v x)
      fun x (hx : x < -2 - √3) => by
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        rw [e]
        have := mul_neg_of_neg_of_pos (show x - 1 < 0 by linarith)
          (mul_pos_of_neg_of_neg (show x + 2 - √3 < 0 by linarith)
            (show x + 2 + √3 < 0 by linarith))
        linarith
  have c2 : ConvexOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ioo (-2 - √3) (-2 + √3)) :=
    pD1_cv_convex ordConnected_Ioo (fun x _ => pD1_cv_d_v x) (fun x _ => pD1_cv_dd_v x)
      fun x hx => by
        refine div_pos ?_ (by positivity)
        rw [e]
        have := mul_pos_of_neg_of_neg (show x - 1 < 0 by linarith [hx.2])
          (mul_neg_of_neg_of_pos (show x + 2 - √3 < 0 by linarith [hx.2])
            (show 0 < x + 2 + √3 by linarith [hx.1]))
        linarith
  have c3 : ConcaveOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ioo (-2 + √3) 1) :=
    pD1_cv_concave ordConnected_Ioo (fun x _ => pD1_cv_d_v x) (fun x _ => pD1_cv_dd_v x)
      fun x hx => by
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        rw [e]
        have := mul_neg_of_neg_of_pos (show x - 1 < 0 by linarith [hx.2])
          (mul_pos (show 0 < x + 2 - √3 by linarith [hx.1])
            (show 0 < x + 2 + √3 by linarith [hx.1]))
        linarith
  have c4 : ConvexOnI (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ioi 1) :=
    pD1_cv_convex ordConnected_Ioi (fun x _ => pD1_cv_d_v x) (fun x _ => pD1_cv_dd_v x)
      fun x (hx : 1 < x) => by
        refine div_pos ?_ (by positivity)
        rw [e]
        have := mul_pos (show 0 < x - 1 by linarith)
          (mul_pos (show 0 < x + 2 - √3 by linarith) (show 0 < x + 2 + √3 by linarith))
        linarith
  refine ⟨c1, c2, c3, c4, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    push_neg at hx
    obtain ⟨hx1, hx2, hx3⟩ := hx
    rcases lt_or_gt_of_ne hx1 with h1 | h1
    · exact pD1_cv_not_infl (p := x - 1) (q := -2 - √3) ⟨by linarith, h1⟩ Ioo_subset_Iio_self
        (Or.inr c1) h
    · rcases lt_or_gt_of_ne hx2 with h2 | h2
      · exact pD1_cv_not_infl ⟨h1, h2⟩ subset_rfl (Or.inl c2) h
      · rcases lt_or_gt_of_ne hx3 with h3 | h3
        · exact pD1_cv_not_infl ⟨h2, h3⟩ subset_rfl (Or.inr c3) h
        · exact pD1_cv_not_infl (p := 1) (q := x + 1) ⟨h3, by linarith⟩ Ioo_subset_Ioi_self
            (Or.inl c4) h
  · rcases h with h | h | h <;> subst h
    · exact pD1_cv_infl_of (u := -3 - √3) (v := -2 + √3) (mem_univ _) (by linarith)
        (by linarith) (Or.inr ⟨pD1_cv_concave_sub c1 Ioo_subset_Iio_self, c2⟩)
    · exact pD1_cv_infl_of (u := -2 - √3) (v := 1) (mem_univ _) (by linarith)
        (by linarith) (Or.inl ⟨c2, c3⟩)
    · exact pD1_cv_infl_of (u := -2 + √3) (v := 2) (mem_univ _) (by linarith)
        (by linarith) (Or.inr ⟨c3, pD1_cv_convex_sub c4 Ioo_subset_Ioi_self⟩)

/-- (vi) The first and second derivatives of `x/(x² − 1)` on its domain:
`f'' = 2x(x² + 3)/(x² − 1)³`. -/
theorem problem1_vi_deriv {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) :
    HasDerivAtPoint (fun x : ℝ => x / (x ^ 2 - 1)) x (-(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2) ∧
      HasDerivAtPoint (fun x : ℝ => -(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2) x
        (2 * x * (x ^ 2 + 3) / (x ^ 2 - 1) ^ 3) :=
  ⟨Bridge.of_hasDerivAt (pD1_cv_d_vi hx), Bridge.of_hasDerivAt (pD1_cv_dd_vi hx)⟩

/-- (vi) `x/(x² − 1)` is concave on `(−∞, −1)`, convex on `(−1, 0)`, concave on `(0, 1)`,
convex on `(1, ∞)`; its only inflection point is `0` (the changes at `±1` happen at the
vertical asymptotes, outside the domain). -/
theorem problem1_vi :
    ConcaveOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Iio (-1)) ∧
      ConvexOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Ioo (-1) 0) ∧
      ConcaveOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Ioo 0 1) ∧
      ConvexOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Ioi 1) ∧
      ∀ x, pD1_Inflection (fun x : ℝ => x / (x ^ 2 - 1)) {x | x ^ 2 - 1 ≠ 0} x ↔ x = 0 := by
  have hbig : ∀ x : ℝ, 1 < |x| → 0 < x ^ 2 - 1 := fun x hx => by
    have := sq_abs x
    nlinarith [abs_nonneg x]
  have hsmall : ∀ x : ℝ, -1 < x → x < 1 → x ^ 2 - 1 < 0 := fun x h1 h2 => by nlinarith
  have hl : ∀ x : ℝ, x < -1 → 0 < x ^ 2 - 1 := fun x hx =>
    hbig x (by rw [abs_of_neg (by linarith)]; linarith)
  have hr : ∀ x : ℝ, 1 < x → 0 < x ^ 2 - 1 := fun x hx =>
    hbig x (by rw [abs_of_pos (by linarith)]; linarith)
  have c1 : ConcaveOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Iio (-1)) :=
    pD1_cv_concave ordConnected_Iio (fun x (hx : x < -1) => pD1_cv_d_vi (hl x hx).ne')
      (fun x (hx : x < -1) => pD1_cv_dd_vi (hl x hx).ne') fun x (hx : x < -1) =>
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity))
          (pow_pos (hl x hx) 3)
  have c2 : ConvexOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Ioo (-1) 0) :=
    pD1_cv_convex ordConnected_Ioo (fun x hx => pD1_cv_d_vi (hsmall x hx.1 (by linarith [hx.2])).ne)
      (fun x hx => pD1_cv_dd_vi (hsmall x hx.1 (by linarith [hx.2])).ne) fun x hx =>
        div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith [hx.2]) (by positivity))
          (pD1_cv_cube_neg (hsmall x hx.1 (by linarith [hx.2])))
  have c3 : ConcaveOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Ioo 0 1) :=
    pD1_cv_concave ordConnected_Ioo (fun x hx => pD1_cv_d_vi (hsmall x (by linarith [hx.1]) hx.2).ne)
      (fun x hx => pD1_cv_dd_vi (hsmall x (by linarith [hx.1]) hx.2).ne) fun x hx =>
        div_neg_of_pos_of_neg (mul_pos (by linarith [hx.1]) (by positivity))
          (pD1_cv_cube_neg (hsmall x (by linarith [hx.1]) hx.2))
  have c4 : ConvexOnI (fun x : ℝ => x / (x ^ 2 - 1)) (Ioi 1) :=
    pD1_cv_convex ordConnected_Ioi (fun x (hx : 1 < x) => pD1_cv_d_vi (hr x hx).ne')
      (fun x (hx : 1 < x) => pD1_cv_dd_vi (hr x hx).ne') fun x (hx : 1 < x) =>
        div_pos (mul_pos (by linarith) (by positivity)) (pow_pos (hr x hx) 3)
  refine ⟨c1, c2, c3, c4, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hx
    have hA : x ^ 2 - 1 ≠ 0 := h.1
    rcases lt_trichotomy x (-1) with h1 | h1 | h1
    · exact pD1_cv_not_infl (p := x - 1) (q := -1) ⟨by linarith, h1⟩ Ioo_subset_Iio_self
        (Or.inr c1) h
    · exact hA (by rw [h1]; norm_num)
    · rcases lt_or_gt_of_ne hx with h2 | h2
      · exact pD1_cv_not_infl ⟨h1, h2⟩ subset_rfl (Or.inl c2) h
      · rcases lt_trichotomy x 1 with h3 | h3 | h3
        · exact pD1_cv_not_infl ⟨h2, h3⟩ subset_rfl (Or.inr c3) h
        · exact hA (by rw [h3]; norm_num)
        · exact pD1_cv_not_infl (p := 1) (q := x + 1) ⟨h3, by linarith⟩ Ioo_subset_Ioi_self
            (Or.inl c4) h
  · subst h
    exact pD1_cv_infl_of (u := -1) (v := 1) (show (0:ℝ) ^ 2 - 1 ≠ 0 by norm_num) (by norm_num)
      (by norm_num) (Or.inl ⟨c2, c3⟩)

end Problem1

section Problems2to7

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 2 -/

/-- **Problem 2** (Figure 30 of Chapter 11, the graph of `f'`, is not reproduced
here).  This and `problem2_dual` are general lemmas; the problem itself, read off
Figure 30, is `Chapter11.Appendix.problem2_fig` in `ChapterFiguresB`, which supersedes
them. Reading the graph of `f` off the graph of `f'` uses Theorem 2 — where `f'`
increases `f` is convex, where `f'` decreases `f` is concave — together with the
*inflection-point* principle formalized here: if `f'` is increasing on
`(a − δ, a]` and decreasing on `[a, a + δ)`, then the tangent line at `a` crosses
the graph at `a`: the graph lies above the tangent line just to the left of `a`
and below it just to the right. -/
theorem problem2 {f f' : ℝ → ℝ} {a δ : ℝ}
    (hd : ∀ x ∈ Ioo (a - δ) (a + δ), HasDerivAtPoint f x (f' x))
    (hinc : StrictMonoOn f' (Ioc (a - δ) a)) (hdec : StrictAntiOn f' (Ico a (a + δ))) :
    (∀ x ∈ Ioo (a - δ) a, f' a * (x - a) + f a < f x) ∧
      (∀ x ∈ Ioo a (a + δ), f x < f' a * (x - a) + f a) := by
  constructor
  · intro x hx
    obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc hx.2
      (fun t ht => hd t ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.1, hx.2]⟩)
    have hlt : f' ξ < f' a := hinc ⟨by linarith [hξ.1, hx.1], hξ.2.le⟩
      ⟨by linarith [hx.1, hx.2], le_rfl⟩ hξ.2
    have := mul_lt_mul_of_pos_right hlt (sub_pos.mpr hx.2)
    linarith
  · intro x hx
    obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc hx.1
      (fun t ht => hd t ⟨by linarith [ht.1, hx.1, hx.2], by linarith [ht.2, hx.2]⟩)
    have hlt : f' ξ < f' a := hdec ⟨le_rfl, by linarith [hx.1, hx.2]⟩
      ⟨hξ.1.le, by linarith [hξ.2, hx.2]⟩ hξ.1
    have := mul_lt_mul_of_pos_right hlt (sub_pos.mpr hx.1)
    linarith

/-- **Problem 2**, the mirror case: if `f'` is decreasing on `(a − δ, a]` and
increasing on `[a, a + δ)`, the graph lies below the tangent line at `a` just to
the left of `a` and above it just to the right. -/
theorem problem2_dual {f f' : ℝ → ℝ} {a δ : ℝ}
    (hd : ∀ x ∈ Ioo (a - δ) (a + δ), HasDerivAtPoint f x (f' x))
    (hdec : StrictAntiOn f' (Ioc (a - δ) a)) (hinc : StrictMonoOn f' (Ico a (a + δ))) :
    (∀ x ∈ Ioo (a - δ) a, f x < f' a * (x - a) + f a) ∧
      (∀ x ∈ Ioo a (a + δ), f' a * (x - a) + f a < f x) := by
  have h := problem2 (f := fun x => -f x) (f' := fun x => -f' x) (a := a) (δ := δ)
    (fun x hx => neg_deriv (hd x hx))
    (fun u hu v hv huv => by simp only [neg_lt_neg_iff]; exact hdec hu hv huv)
    (fun u hu v hv huv => by simp only [neg_lt_neg_iff]; exact hinc hu hv huv)
  exact ⟨fun x hx => by linarith [h.1 x hx], fun x hx => by linarith [h.2 x hx]⟩

/-! ## Problem 3 -/

/-- Convexity from a positive second derivative on an interval. -/
theorem pE3_convex {f f' f'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hd2 : ∀ x ∈ I, HasDerivAtPoint f' x (f'' x))
    (hpos : ∀ x ∈ I, 0 < f'' x) : ConvexOnI f I :=
  theorem2 hI hd (strictMonoOn_of_deriv_pos hI hd2 hpos)

/-- Auxiliary lemma for Problem 3. -/
theorem pE3_g_deriv (x : ℝ) :
    HasDerivAtPoint (fun x => 10 * x ^ 2 + Real.sin (Real.pi * x) ^ 2) x
      (20 * x + 2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) := by
  have hl : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  have hs := hl.sin
  have h := ((hasDerivAt_pow 2 x).const_mul 10).add (hs.pow 2)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by push_cast; ring))

/-- Auxiliary lemma for Problem 3. -/
theorem pE3_g_deriv2 (x : ℝ) :
    HasDerivAtPoint (fun x => 20 * x + 2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) x
      (20 + 2 * Real.pi ^ 2 * (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)) := by
  have hl : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  have h := ((hasDerivAt_id' x).const_mul 20).add ((hl.sin.const_mul (2 * Real.pi)).mul hl.cos)
  refine Bridge.of_hasDerivAt ((h.congr_deriv (by ring)).congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall (fun y => by simp only [Pi.add_apply, Pi.mul_apply])

/-- `20 + 2π²(cos² − sin²) > 0`, since `π² < 10`. -/
theorem pE3_g_second_pos (x : ℝ) :
    0 < 20 + 2 * Real.pi ^ 2 * (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2) := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hs := Real.sin_sq_le_one (Real.pi * x)
  have hc := sq_nonneg (Real.cos (Real.pi * x))
  have hReal.pi2 : Real.pi ^ 2 < 10 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg Real.pi)]

/-- **Problem 3**, first function: `f(x) = 10x²` is convex on `ℝ`. -/
theorem problem3_f_convex : ConvexOnI (fun x => 10 * x ^ 2) univ :=
  pE3_convex (f' := fun x => 20 * x) (f'' := fun _ => 20) ordConnected_univ
    (fun x _ => Bridge.of_hasDerivAt
      (((hasDerivAt_pow 2 x).const_mul 10).congr_deriv (by push_cast; ring)))
    (fun x _ => Bridge.of_hasDerivAt
      (((hasDerivAt_id' x).const_mul 20).congr_deriv (by ring)))
    (fun _ _ => by norm_num)

/-- **Problem 3**, second function: `g(x) = 10x² + sin²(πx)` is convex on `ℝ`,
because `g''(x) = 20 + 2π² cos 2πx ≥ 20 − 2π² > 0`. -/
theorem problem3_g_convex : ConvexOnI (fun x => 10 * x ^ 2 + Real.sin (Real.pi * x) ^ 2) univ :=
  pE3_convex ordConnected_univ (fun x _ => pE3_g_deriv x) (fun x _ => pE3_g_deriv2 x)
    (fun x _ => pE3_g_second_pos x)

/-- **Problem 3**: the two convex functions agree exactly at the integers. -/
theorem problem3_eq_iff (x : ℝ) :
    10 * x ^ 2 = 10 * x ^ 2 + Real.sin (Real.pi * x) ^ 2 ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro h
    have h2 : Real.sin (Real.pi * x) = 0 := by
      have : Real.sin (Real.pi * x) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h2
    refine ⟨n, ?_⟩
    have := Real.pi_pos
    have : Real.pi * (n - x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  · rintro ⟨n, rfl⟩
    have : Real.sin (Real.pi * n) = 0 := by
      rw [mul_comm]; exact Real.sin_int_mul_pi n
    rw [this]; ring

/-- **Problem 3**: two convex functions `f` and `g` on `ℝ` with `f(x) = g(x)`
if and only if `x` is an integer. -/
theorem problem3 : ∃ f g : ℝ → ℝ, ConvexOnI f univ ∧ ConvexOnI g univ ∧
    ∀ x, f x = g x ↔ ∃ n : ℤ, x = n :=
  ⟨_, _, problem3_f_convex, problem3_g_convex, problem3_eq_iff⟩

/-! ## Problem 5(c) -/

/-- The second-derivative computation: `(f ∘ g)'' = f''(g) g'² + f'(g) g''`; if
this is positive on `I`, then `f ∘ g` is convex on `I`. -/
theorem pE3_comp_convex {f f' f'' g g' g'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, HasDerivAtPoint f (g x) (f' (g x)))
    (hf' : ∀ x ∈ I, HasDerivAtPoint f' (g x) (f'' (g x)))
    (hg : ∀ x ∈ I, HasDerivAtPoint g x (g' x)) (hg' : ∀ x ∈ I, HasDerivAtPoint g' x (g'' x))
    (hpos : ∀ x ∈ I, 0 < f'' (g x) * g' x ^ 2 + f' (g x) * g'' x) : ConvexOnI (f ∘ g) I := by
  refine pE3_convex (f' := fun x => f' (g x) * g' x)
    (f'' := fun x => f'' (g x) * g' x ^ 2 + f' (g x) * g'' x) hI
    (fun x hx => Chapter10.theorem9 (hg x hx) (hf x hx)) (fun x hx => ?_) hpos
  have h := Chapter10.theorem4 (Chapter10.theorem9 (hg x hx) (hf' x hx)) (hg' x hx)
  simp only [Function.comp_def] at h
  convert h using 1
  ring

/-- **Problem 5(c)**: a second-derivative proof of 5(a) for twice-differentiable
functions. Since Spivak's convexity is strict, a convex twice-differentiable
function need not have `f'' > 0` everywhere (e.g. `x⁴`), so we state the honest
second-derivative hypotheses: `f'' ≥ 0` and `f' > 0` (so `f` is convex-or-linear
and increasing) at the values of `g`, and `g'' > 0` on `I`. Then
`(f ∘ g)'' = f''(g) g'² + f'(g) g'' > 0`, so `f ∘ g` is convex on `I`. -/
theorem problem5_c {f f' f'' g g' g'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, HasDerivAtPoint f (g x) (f' (g x)))
    (hf' : ∀ x ∈ I, HasDerivAtPoint f' (g x) (f'' (g x)))
    (hg : ∀ x ∈ I, HasDerivAtPoint g x (g' x)) (hg' : ∀ x ∈ I, HasDerivAtPoint g' x (g'' x))
    (hf2 : ∀ x ∈ I, 0 ≤ f'' (g x)) (hf1 : ∀ x ∈ I, 0 < f' (g x))
    (hg2 : ∀ x ∈ I, 0 < g'' x) : ConvexOnI (f ∘ g) I :=
  pE3_comp_convex hI hf hf' hg hg' (fun x hx => by
    have := mul_nonneg (hf2 x hx) (sq_nonneg (g' x))
    have := mul_pos (hf1 x hx) (hg2 x hx)
    linarith)

/-- A nonzero real has positive square. -/
theorem pE3_sq_pos {t : ℝ} (h : t ≠ 0) : 0 < t ^ 2 := by positivity

/-- **Problem 5(c)**, the other way to get strictness: `f'' > 0`, `f' > 0`,
`g'' ≥ 0` and `g' ≠ 0` on `I`. -/
theorem problem5_c' {f f' f'' g g' g'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, HasDerivAtPoint f (g x) (f' (g x)))
    (hf' : ∀ x ∈ I, HasDerivAtPoint f' (g x) (f'' (g x)))
    (hg : ∀ x ∈ I, HasDerivAtPoint g x (g' x)) (hg' : ∀ x ∈ I, HasDerivAtPoint g' x (g'' x))
    (hf2 : ∀ x ∈ I, 0 < f'' (g x)) (hf1 : ∀ x ∈ I, 0 < f' (g x))
    (hg2 : ∀ x ∈ I, 0 ≤ g'' x) (hg1 : ∀ x ∈ I, g' x ≠ 0) : ConvexOnI (f ∘ g) I :=
  pE3_comp_convex hI hf hf' hg hg' (fun x hx => by
    have := mul_pos (hf2 x hx) (pE3_sq_pos (hg1 x hx))
    have := mul_nonneg (hf1 x hx).le (hg2 x hx)
    linarith)

/-! ## Problem 7 -/

/-- A derivative taking values of opposite signs at `a < b` vanishes in between
(Darboux's Theorem, `Chapter11.problem54_c`). -/
theorem pE3_zero_between {F F' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint F x (F' x)) (h : F' a * F' b < 0) :
    ∃ x ∈ Ioo a b, F' x = 0 := by
  by_cases ha : F' a < 0
  · have hb : 0 < F' b := by
      by_contra hb; push_neg at hb; nlinarith
    exact problem54_c hab hd ⟨ha, hb⟩
  · push_neg at ha
    have ha' : 0 < F' a := lt_of_le_of_ne ha (fun h0 => by rw [← h0] at h; simp at h)
    have hb : F' b < 0 := by
      by_contra hb; push_neg at hb; nlinarith
    obtain ⟨x, hx, hx0⟩ := problem54_c (f := fun t => -F t) (f' := fun t => -F' t) (c := 0) hab
      (fun x hx => neg_deriv (hd x hx)) ⟨by linarith, by linarith⟩
    exact ⟨x, hx, by linarith⟩

/-- **Problem 7**, with the weaker hypothesis that `f` is non-increasing on
`[0, ∞)`: if `f` is twice differentiable on `[0, ∞)` (two-sided derivatives, so
also at `0`), `f(x) > 0` for `x ≥ 0`, `f` is decreasing and `f'(0) = 0`, then
`f''(x) = 0` for some `x > 0`. -/
theorem problem7_antitone {f f' f'' : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAtPoint f x (f' x))
    (hd2 : ∀ x, 0 ≤ x → HasDerivAtPoint f' x (f'' x))
    (hpos : ∀ x, 0 ≤ x → 0 < f x) (hdec : AntitoneOn f (Ici 0)) (h0 : f' 0 = 0) :
    ∃ x > 0, f'' x = 0 := by
  by_contra hno
  push_neg at hno
  -- by Darboux's theorem, `f''` has constant sign on `(0, ∞)`
  have hsign : (∀ x > 0, 0 < f'' x) ∨ (∀ x > 0, f'' x < 0) := by
    by_contra hs
    push_neg at hs
    obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := hs
    have hx'' : f'' x < 0 := lt_of_le_of_ne hx' (hno x hx)
    have hy'' : 0 < f'' y := lt_of_le_of_ne hy' (Ne.symm (hno y hy))
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · obtain ⟨z, hz, hz0⟩ := pE3_zero_between hxy (fun t ht => hd2 t (by linarith [ht.1]))
        (by nlinarith)
      exact hno z (by linarith [hz.1]) hz0
    · subst hxy; linarith
    · obtain ⟨z, hz, hz0⟩ := pE3_zero_between hxy (fun t ht => hd2 t (by linarith [ht.1]))
        (by nlinarith)
      exact hno z (by linarith [hz.1]) hz0
  -- the sign of `f'` on `(0, ∞)` follows from `f'(0) = 0`
  have hf'sign : ∀ x > 0, ∃ ξ ∈ Ioo 0 x, f' x = f'' ξ * x := by
    intro x hx
    obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc hx (fun t ht => hd2 t ht.1)
    exact ⟨ξ, hξ, by rw [h0] at h; linarith⟩
  rcases hsign with hp | hn
  · -- `f'' > 0`: then `f' > 0` on `(0, ∞)`, so `f` is increasing there
    have hinc : StrictMonoOn f (Ioi 0) := strictMonoOn_of_deriv_pos ordConnected_Ioi
      (fun x hx => hd x (le_of_lt hx)) (fun x hx => by
        obtain ⟨ξ, hξ, h⟩ := hf'sign x hx
        rw [h]; exact mul_pos (hp ξ hξ.1) hx)
    have h12 := hinc (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
      (by norm_num)
    have h21 := hdec (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)
    linarith
  · -- `f'' < 0`: then `f'(t) ≤ f'(1) < 0` for `t ≥ 1`, and `f` eventually becomes negative
    have h1 : f' 1 < 0 := by
      obtain ⟨ξ, hξ, h⟩ := hf'sign 1 one_pos
      rw [h]; linarith [hn ξ hξ.1]
    have hle : ∀ t, 1 ≤ t → f' t ≤ f' 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht with h | h
      · rw [h]
      · obtain ⟨ξ, hξ, e⟩ := mvt_of_deriv_Icc h (fun s hs => hd2 s (by linarith [hs.1]))
        have := mul_neg_of_neg_of_pos (hn ξ (by linarith [hξ.1])) (sub_pos.mpr h)
        linarith
    set m := -f' 1 with hm
    have hm0 : 0 < m := by linarith
    have hf1 : 0 < f 1 := hpos 1 (by norm_num)
    set X := 2 + f 1 / m with hX
    have hX1 : 1 < X := by have : 0 < f 1 / m := div_pos hf1 hm0; linarith
    obtain ⟨η, hη, e⟩ := mvt_of_deriv_Icc hX1 (fun s hs => hd s (by linarith [hs.1]))
    have hη1 := hle η hη.1.le
    have hle2 : f' η * (X - 1) ≤ f' 1 * (X - 1) :=
      mul_le_mul_of_nonneg_right hη1 (by linarith)
    have hcalc : f' 1 * (X - 1) = -m - f 1 := by
      rw [hX, hm]
      have : f' 1 ≠ 0 := ne_of_lt h1
      field_simp
      ring
    have := hpos X (by linarith)
    linarith

/-- **Problem 7** (Spivak's statement, with "decreasing" in his strict sense):
if `f` is twice differentiable, `f(x) > 0` for `x ≥ 0`, `f` is decreasing and
`f'(0) = 0`, then `f''(x) = 0` for some `x > 0`. -/
theorem problem7 {f f' f'' : ℝ → ℝ}
    (hd : ∀ x, 0 ≤ x → HasDerivAtPoint f x (f' x))
    (hd2 : ∀ x, 0 ≤ x → HasDerivAtPoint f' x (f'' x))
    (hpos : ∀ x, 0 ≤ x → 0 < f x) (hdec : StrictAntiOn f (Ici 0)) (h0 : f' 0 = 0) :
    ∃ x > 0, f'' x = 0 :=
  problem7_antitone hd hd2 hpos hdec.antitoneOn h0

/-- **Problem 7**, Spivak's example: `f(x) = 1/(1 + x²)` satisfies the hypotheses
(`f''` vanishes at `1/√3`). -/
theorem problem7_example :
    (∀ x : ℝ, 0 ≤ x → 0 < 1 / (1 + x ^ 2)) ∧ StrictAntiOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Ici 0) ∧
      -(2 * 0) / (1 + (0:ℝ) ^ 2) ^ 2 = 0 ∧
      2 * (3 * (1 / √3) ^ 2 - 1) / (1 + (1 / √3) ^ 2) ^ 3 = 0 := by
  refine ⟨fun x _ => by positivity, fun a ha b hb hab => ?_, by norm_num, ?_⟩
  · have ha : (0:ℝ) ≤ a := ha
    show 1 / (1 + b ^ 2) < 1 / (1 + a ^ 2)
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : 3 * (1 / √3) ^ 2 - 1 = 0 := by rw [div_pow, h3]; norm_num
    rw [this]; simp

/-- **Problem 7**, first counterexample: `f(x) = 1 − x²` has `f'(0) = 0`, is
decreasing on `[0, ∞)`, and `f'' = −2` never vanishes — it fails only the
hypothesis `f(x) > 0` for `x ≥ 0`. -/
theorem problem7_counter1 :
    (∀ x, HasDerivAtPoint (fun x : ℝ => 1 - x ^ 2) x (-2 * x)) ∧
    (∀ x, HasDerivAtPoint (fun x : ℝ => -2 * x) x (-2)) ∧
    StrictAntiOn (fun x : ℝ => 1 - x ^ 2) (Ici 0) ∧ (-2 * (0:ℝ) = 0) ∧
    ¬ (∀ x : ℝ, 0 ≤ x → 0 < 1 - x ^ 2) ∧ ¬ (∃ x : ℝ, x > 0 ∧ (-2 : ℝ) = 0) := by
  refine ⟨fun x => ?_, fun x => ?_, fun a ha b hb hab => ?_, by ring, fun h => ?_, ?_⟩
  · simpa using sub_deriv (Chapter10.theorem1 1 x) (hasDeriv_sq x)
  · simpa using hasDeriv_linear (-2) 0 x
  · have ha : (0:ℝ) ≤ a := ha
    show 1 - b ^ 2 < 1 - a ^ 2
    nlinarith
  · have := h 1 (by norm_num); norm_num at this
  · rintro ⟨x, _, h⟩; norm_num at h

/-- **Problem 7**, second counterexample (corrected): `f(x) = x² + 1` is positive,
has `f'(0) = 0`, and `f'' = 2` never vanishes — it fails only the hypothesis that
`f` be decreasing.

**Correction to Spivak:** Spivak's `f(x) = x²` also fails the positivity
hypothesis (`f(0) = 0`), so it does not isolate the "decreasing" hypothesis;
`x² + 1` does. The facts about `x²` are recorded in `problem7_counter2_spivak`. -/
theorem problem7_counter2 :
    (∀ x, HasDerivAtPoint (fun x : ℝ => x ^ 2 + 1) x (2 * x)) ∧
    (∀ x, HasDerivAtPoint (fun x : ℝ => 2 * x) x 2) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < x ^ 2 + 1) ∧ (2 * (0:ℝ) = 0) ∧
    ¬ AntitoneOn (fun x : ℝ => x ^ 2 + 1) (Ici 0) ∧ ¬ (∃ x : ℝ, x > 0 ∧ (2 : ℝ) = 0) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x _ => by positivity, by ring, fun h => ?_, ?_⟩
  · simpa using Chapter10.theorem3 (hasDeriv_sq x) (Chapter10.theorem1 1 x)
  · simpa using hasDeriv_linear 2 0 x
  · have := h (show (0:ℝ) ∈ Ici 0 by norm_num) (show (1:ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    norm_num at this
  · rintro ⟨x, _, h⟩; norm_num at h

/-- **Problem 7**, Spivak's second counterexample `f(x) = x²`: `f'(0) = 0`,
`f'' = 2` never vanishes; it is not decreasing on `[0, ∞)` (and, as noted in
`problem7_counter2`, it is not positive at `0` either). -/
theorem problem7_counter2_spivak :
    (∀ x, HasDerivAtPoint (fun x : ℝ => x ^ 2) x (2 * x)) ∧ (2 * (0:ℝ) = 0) ∧
    ¬ AntitoneOn (fun x : ℝ => x ^ 2) (Ici 0) ∧ ¬ (∀ x : ℝ, 0 ≤ x → 0 < x ^ 2) ∧
    (∀ x : ℝ, x ≠ 0 → 0 < x ^ 2) := by
  refine ⟨hasDeriv_sq, by ring, fun h => ?_, fun h => ?_, fun x hx => by positivity⟩
  · have := h (show (0:ℝ) ∈ Ici 0 by norm_num) (show (1:ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    norm_num at this
  · have := h 0 le_rfl; norm_num at this

/-- Auxiliary lemma for Problem 7. -/
theorem pE3_recip_deriv {x : ℝ} (hx : -1 < x) :
    HasDerivAtPoint (fun x : ℝ => 1 / (x + 1)) x (-1 / (x + 1) ^ 2) := by
  have hne : x + 1 ≠ 0 := by linarith
  have h := Chapter10.theorem7 (g := fun x : ℝ => x + 1) (by
    simpa using Chapter10.theorem3 (Chapter10.theorem2 x) (Chapter10.theorem1 1 x)) hne
  exact h

/-- Auxiliary lemma for Problem 7. -/
theorem pE3_recip_deriv2 {x : ℝ} (hx : -1 < x) :
    HasDerivAtPoint (fun x : ℝ => -1 / (x + 1) ^ 2) x (2 / (x + 1) ^ 3) := by
  have hne : x + 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (x + 1) ^ 2) (2 * (x + 1)) x := by
    have := ((hasDerivAt_id' x).add_const 1).pow 2
    exact this.congr_deriv (by push_cast; ring)
  have h := (hasDerivAt_const x (-1:ℝ)).div h1 (pow_ne_zero 2 hne)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by field_simp; ring))

/-- **Problem 7**, third counterexample: `f(x) = 1/(x + 1)` (considered on
`x > −1`, which contains `[0, ∞)` with room for two-sided derivatives at `0`) is
twice differentiable there, positive and decreasing on `[0, ∞)`, and
`f''(x) = 2/(x + 1)³` never vanishes for `x > 0` — it fails only `f'(0) = 0`
(`f'(0) = −1`). -/
theorem problem7_counter3 :
    (∀ x : ℝ, -1 < x → HasDerivAtPoint (fun x : ℝ => 1 / (x + 1)) x (-1 / (x + 1) ^ 2)) ∧
    (∀ x : ℝ, -1 < x → HasDerivAtPoint (fun x : ℝ => -1 / (x + 1) ^ 2) x (2 / (x + 1) ^ 3)) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < 1 / (x + 1)) ∧ StrictAntiOn (fun x : ℝ => 1 / (x + 1)) (Ici 0) ∧
    (-1 / ((0:ℝ) + 1) ^ 2 = -1) ∧ ¬ (∃ x : ℝ, x > 0 ∧ 2 / (x + 1) ^ 3 = 0) := by
  refine ⟨fun x hx => pE3_recip_deriv hx, fun x hx => pE3_recip_deriv2 hx,
    fun x hx => by positivity, fun a ha b hb hab => ?_, by norm_num, ?_⟩
  · have ha : (0:ℝ) ≤ a := ha
    show 1 / (b + 1) < 1 / (a + 1)
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · rintro ⟨x, hx, h⟩
    have : 0 < 2 / (x + 1) ^ 3 := by positivity
    linarith

end Problems2to7

section TheoryProblems

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Tools for Problems 6–13 -/

/-- Convexity in multiplied-out ("determinant") form. -/
theorem pD2_smul {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) {u v w : ℝ} (hu : u ∈ I)
    (hw : w ∈ I) (huv : u < v) (hvw : v < w) :
    (f v - f u) * (w - u) < (f w - f u) * (v - u) := by
  have h := hf u hu w hw v huv hvw
  rwa [div_lt_div_iff₀ (by linarith) (by linarith)] at h

/-- The three-chord inequality: for `u < v < w`, slope(u,v) < slope(v,w). -/
theorem pD2_three {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) {u v w : ℝ} (hu : u ∈ I)
    (hw : w ∈ I) (huv : u < v) (hvw : v < w) :
    (f v - f u) / (v - u) < (f w - f v) / (w - v) :=
  lt_trans (hf u hu w hw v huv hvw) (chord_right hf hu hw huv hvw)

/-- Convexity on a set passes to subsets. -/
theorem pD2_convex_mono {f : ℝ → ℝ} {I J : Set ℝ} (hJI : J ⊆ I) (hf : ConvexOnI f I) :
    ConvexOnI f J := fun a ha b hb x h1 h2 => hf a (hJI ha) b (hJI hb) x h1 h2

/-! ## Problem 6 -/

/-- Spivak's hint for Problem 6(c), first half: if `a < b` and `f(a) < f(b)`, then `f`
is increasing to the right of `b`. -/
theorem pD2_mono_right {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a < b) (hfab : f a < f b) : StrictMonoOn f (I ∩ Ici b) := by
  intro x hx y hy hxy
  have hx1 : b ≤ x := hx.2
  have h1 : 0 < f x - f a := by
    rcases eq_or_lt_of_le hx1 with h | h
    · rw [← h]; linarith
    · have := pD2_smul hf ha hx.1 hab h
      by_contra hc
      push_neg at hc
      nlinarith [mul_pos (sub_pos.2 hfab) (sub_pos.2 (lt_trans hab h)),
        mul_nonpos_of_nonpos_of_nonneg hc (sub_pos.2 hab).le]
  have h2 := pD2_smul hf ha hy.1 (lt_of_lt_of_le hab hx1) hxy
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos h1 (sub_pos.2 hxy),
    mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 (lt_of_lt_of_le hab hx1)).le]

/-- Spivak's hint, second half: if `a < b` and `f(a) > f(b)`, then `f` is decreasing to
the left of `a`. -/
theorem pD2_anti_left {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a < b) (hfab : f b < f a) : StrictAntiOn f (I ∩ Iic a) := by
  intro x hx y hy hxy
  have hya : y ≤ a := hy.2
  have hyb : y < b := lt_of_le_of_lt hya hab
  have h1 : f b < f y := by
    rcases eq_or_lt_of_le hya with h | h
    · rw [h]; exact hfab
    · have := pD2_smul hf hy.1 hb h hab
      by_contra hc
      push_neg at hc
      nlinarith [mul_pos (sub_pos.2 hfab) (sub_pos.2 hyb),
        mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hab).le]
  have h2 := pD2_smul hf hx.1 hb hxy hyb
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hxy),
    mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hyb).le]

/-- At a minimum point the function decreases to the left and increases to the right
(closed halves). -/
theorem pD2_min_split {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {c : ℝ} (hc : c ∈ I) (hmin : ∀ x ∈ I, f c ≤ f x) :
    StrictAntiOn f (I ∩ Iic c) ∧ StrictMonoOn f (I ∩ Ici c) := by
  have hstrict : ∀ v ∈ I, v ≠ c → f c < f v := by
    intro v hv hvc
    refine lt_of_le_of_ne (hmin v hv) (fun h => ?_)
    have hm := problem8_a hI hf hc hv (Ne.symm hvc)
    have hmI : (c + v) / 2 ∈ I := by
      rcases le_total c v with h' | h'
      · exact hI.out hc hv ⟨by linarith, by linarith⟩
      · exact hI.out hv hc ⟨by linarith, by linarith⟩
    have := hmin _ hmI
    linarith
  constructor
  · intro u hu v hv huv
    have hvc : v ≤ c := hv.2
    rcases eq_or_lt_of_le hvc with h | h
    · rw [h]; exact hstrict u hu.1 (by linarith)
    · exact pD2_anti_left hf hv.1 hc h (hstrict v hv.1 h.ne) ⟨hu.1, mem_Iic.mpr huv.le⟩ ⟨hv.1, mem_Iic.mpr le_rfl⟩ huv
  · intro u hu v hv huv
    have hcu : c ≤ u := hu.2
    rcases eq_or_lt_of_le hcu with h | h
    · rw [← h]; exact hstrict v hv.1 (by linarith)
    · exact pD2_mono_right hf hc hu.1 h (hstrict u hu.1 h.ne') ⟨hu.1, mem_Ici.mpr le_rfl⟩ ⟨hv.1, mem_Ici.mpr huv.le⟩ huv

/-- **Problem 6(c)**: a convex function on an interval (no differentiability assumed) is
increasing, or decreasing, or there is a `c` in the interval such that `f` is decreasing
to the left of `c` and increasing to the right of `c`.  "To the left/right" means strictly
left/right: `c` itself need not belong to the monotone pieces, see
`problem6_c_closed_fails` (**Correction to Spivak**: with the closed halves `x ≤ c`,
`x ≥ c` the statement fails without continuity; with continuity it holds, see
`problem6_c_cont`). -/
theorem problem6_c {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I) :
    StrictMonoOn f I ∨ StrictAntiOn f I ∨
      ∃ c ∈ I, StrictAntiOn f (I ∩ Iio c) ∧ StrictMonoOn f (I ∩ Ioi c) := by
  by_cases hU : ∀ x ∈ I, ∃ a ∈ I, a < x ∧ f a < f x
  · left
    intro u hu v hv huv
    obtain ⟨a, ha, hau, hfa⟩ := hU u hu
    exact pD2_mono_right hf ha hu hau hfa ⟨hu, mem_Ici.mpr le_rfl⟩ ⟨hv, mem_Ici.mpr huv.le⟩ huv
  by_cases hD : ∀ x ∈ I, ∃ b ∈ I, x < b ∧ f b < f x
  · right; left
    intro u hu v hv huv
    obtain ⟨b, hb, hvb, hfb⟩ := hD v hv
    exact pD2_anti_left hf hv hb hvb hfb ⟨hu, mem_Iic.mpr huv.le⟩ ⟨hv, mem_Iic.mpr le_rfl⟩ huv
  right; right
  by_cases hmin : ∃ c ∈ I, (¬ ∃ a ∈ I, a < c ∧ f a < f c) ∧ (¬ ∃ b ∈ I, c < b ∧ f b < f c)
  · obtain ⟨c, hc, h1, h2⟩ := hmin
    push_neg at h1 h2
    have hm : ∀ x ∈ I, f c ≤ f x := by
      intro x hx
      rcases lt_trichotomy x c with h | h | h
      · exact h1 x hx h
      · rw [h]
      · exact h2 x hx h
    obtain ⟨hA, hM⟩ := pD2_min_split hI hf hc hm
    exact ⟨c, hc, fun u hu v hv huv => hA ⟨hu.1, mem_Iic.mpr (le_of_lt hu.2)⟩
      ⟨hv.1, mem_Iic.mpr (le_of_lt hv.2)⟩ huv,
      fun u hu v hv huv => hM ⟨hu.1, mem_Ici.mpr (le_of_lt hu.2)⟩
        ⟨hv.1, mem_Ici.mpr (le_of_lt hv.2)⟩ huv⟩
  push_neg at hU hD hmin
  obtain ⟨p, hp, hpU⟩ := hU
  obtain ⟨r, hr, hrD⟩ := hD
  -- every point is "rising from the left" (U) or "falling to the right" (D)
  have mem_or : ∀ x ∈ I, (∃ a ∈ I, a < x ∧ f a < f x) ∨ (∃ b ∈ I, x < b ∧ f b < f x) := by
    intro x hx
    by_contra hno
    push_neg at hno
    obtain ⟨b, hb, hxb, hfb⟩ := hmin x hx (fun a ha hax => hno.1 a ha hax)
    exact absurd hfb (not_lt.mpr (hno.2 b hb hxb))
  have hpD : ∃ b ∈ I, p < b ∧ f b < f p := by
    rcases mem_or p hp with ⟨a, ha, hap, hfa⟩ | h
    · exact absurd hfa (not_lt.mpr (hpU a ha hap))
    · exact h
  set S : Set ℝ := {x | x ∈ I ∧ ∃ b ∈ I, x < b ∧ f b < f x} with hS
  have hSr : ∀ d ∈ S, d < r := by
    intro d hd
    obtain ⟨hdI, b, hb, hdb, hfb⟩ := hd
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h] at hdb hfb
      exact absurd hfb (not_lt.mpr (hrD b hb hdb))
    · have := pD2_anti_left hf hdI hb hdb hfb ⟨hr, mem_Iic.mpr h.le⟩ ⟨hdI, mem_Iic.mpr le_rfl⟩ h
      exact absurd this (not_lt.mpr (hrD d hdI h))
  have hne : S.Nonempty := ⟨p, hp, hpD⟩
  have hbdd : BddAbove S := ⟨r, fun d hd => (hSr d hd).le⟩
  set c := sSup S with hc
  have hpc : p ≤ c := le_csSup hbdd ⟨hp, hpD⟩
  have hcr : c ≤ r := csSup_le hne (fun d hd => (hSr d hd).le)
  have hcI : c ∈ I := hI.out hp hr ⟨hpc, hcr⟩
  refine ⟨c, hcI, ?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨d, hd, hvd⟩ := exists_lt_of_lt_csSup hne hv.2
    obtain ⟨hdI, b, hb, hdb, hfb⟩ := hd
    exact pD2_anti_left hf hdI hb hdb hfb ⟨hu.1, mem_Iic.mpr (by linarith [mem_Iio.mp hv.2])⟩
      ⟨hv.1, mem_Iic.mpr hvd.le⟩ huv
  · intro u hu v hv huv
    have huS : u ∉ S := fun h => absurd (le_csSup hbdd h) (not_le.mpr hu.2)
    rcases mem_or u hu.1 with ⟨a, ha, hau, hfa⟩ | h
    · exact pD2_mono_right hf ha hu.1 hau hfa ⟨hu.1, mem_Ici.mpr le_rfl⟩ ⟨hv.1, mem_Ici.mpr huv.le⟩ huv
    · exact absurd ⟨hu.1, h⟩ huS

/-- Continuity at `c` closes the left piece. -/
theorem pD2_cont_left {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) {c u : ℝ} (hc : c ∈ I)
    (hu : u ∈ I) (huc : u < c) (hanti : StrictAntiOn f (I ∩ Iio c))
    (hcont : ContinuousAtPoint f c) : f c < f u := by
  have hwI : (u + c) / 2 ∈ I := hI.out hu hc ⟨by linarith, by linarith⟩
  have hzI : ((u + c) / 2 + c) / 2 ∈ I := hI.out hu hc ⟨by linarith, by linarith⟩
  have h1 : f ((u + c) / 2) < f u := hanti ⟨hu, huc⟩ ⟨hwI, by show _ < c; linarith⟩
    (by linarith)
  have h2 : f (((u + c) / 2 + c) / 2) < f ((u + c) / 2) :=
    hanti ⟨hwI, by show _ < c; linarith⟩ ⟨hzI, by show _ < c; linarith⟩ (by linarith)
  obtain ⟨δ, hδ, hδc⟩ := hcont (f ((u + c) / 2) - f (((u + c) / 2 + c) / 2)) (by linarith)
  have hm0 : 0 < min δ (c - ((u + c) / 2 + c) / 2) := lt_min hδ (by linarith)
  have hm1 := min_le_left δ (c - ((u + c) / 2 + c) / 2)
  have hm2 := min_le_right δ (c - ((u + c) / 2 + c) / 2)
  set z' := c - min δ (c - ((u + c) / 2 + c) / 2) / 2 with hz'
  have hz'I : z' ∈ I := hI.out hu hc ⟨by linarith, by linarith⟩
  have h3 : f z' < f (((u + c) / 2 + c) / 2) :=
    hanti ⟨hzI, by show _ < c; linarith⟩ ⟨hz'I, by show z' < c; linarith⟩ (by linarith)
  have h4 : |f z' - f c| < f ((u + c) / 2) - f (((u + c) / 2 + c) / 2) :=
    hδc z' (by rw [abs_lt]; constructor <;> linarith)
  linarith [(abs_lt.mp h4).1]

/-- Continuity at `c` closes the right piece. -/
theorem pD2_cont_right {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) {c v : ℝ} (hc : c ∈ I)
    (hv : v ∈ I) (hcv : c < v) (hmono : StrictMonoOn f (I ∩ Ioi c))
    (hcont : ContinuousAtPoint f c) : f c < f v := by
  have hwI : (c + v) / 2 ∈ I := hI.out hc hv ⟨by linarith, by linarith⟩
  have hzI : (c + (c + v) / 2) / 2 ∈ I := hI.out hc hv ⟨by linarith, by linarith⟩
  have h1 : f ((c + v) / 2) < f v := hmono ⟨hwI, by show c < _; linarith⟩ ⟨hv, hcv⟩
    (by linarith)
  have h2 : f ((c + (c + v) / 2) / 2) < f ((c + v) / 2) :=
    hmono ⟨hzI, by show c < _; linarith⟩ ⟨hwI, by show c < _; linarith⟩ (by linarith)
  obtain ⟨δ, hδ, hδc⟩ := hcont (f ((c + v) / 2) - f ((c + (c + v) / 2) / 2)) (by linarith)
  have hm0 : 0 < min δ ((c + (c + v) / 2) / 2 - c) := lt_min hδ (by linarith)
  have hm1 := min_le_left δ ((c + (c + v) / 2) / 2 - c)
  have hm2 := min_le_right δ ((c + (c + v) / 2) / 2 - c)
  set z' := c + min δ ((c + (c + v) / 2) / 2 - c) / 2 with hz'
  have hz'I : z' ∈ I := hI.out hc hv ⟨by linarith, by linarith⟩
  have h3 : f z' < f ((c + (c + v) / 2) / 2) :=
    hmono ⟨hz'I, by show c < z'; linarith⟩ ⟨hzI, by show c < _; linarith⟩ (by linarith)
  have h4 : |f z' - f c| < f ((c + v) / 2) - f ((c + (c + v) / 2) / 2) :=
    hδc z' (by rw [abs_lt]; constructor <;> linarith)
  linarith [(abs_lt.mp h4).1]

/-- Problem 6(c) for a convex function continuous at every point of the interval: now
the two pieces may be taken closed at `c`. -/
theorem problem6_c_cont {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    (hcont : ∀ x ∈ I, ContinuousAtPoint f x) :
    StrictMonoOn f I ∨ StrictAntiOn f I ∨
      ∃ c ∈ I, StrictAntiOn f (I ∩ Iic c) ∧ StrictMonoOn f (I ∩ Ici c) := by
  rcases problem6_c hI hf with h | h | ⟨c, hc, hA, hM⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ⟨c, hc, ?_, ?_⟩)
  · intro u hu v hv huv
    have hvc : v ≤ c := hv.2
    rcases eq_or_lt_of_le hvc with h | h
    · rw [h]; exact pD2_cont_left hI hc hu.1 (by linarith) hA (hcont c hc)
    · exact hA ⟨hu.1, mem_Iio.mpr (by linarith)⟩ ⟨hv.1, h⟩ huv
  · intro u hu v hv huv
    have hcu : c ≤ u := hu.2
    rcases eq_or_lt_of_le hcu with h | h
    · rw [← h]; exact pD2_cont_right hI hc hv.1 (by linarith) hM (hcont c hc)
    · exact hM ⟨hu.1, h⟩ ⟨hv.1, mem_Ioi.mpr (by linarith)⟩ huv

/-- **Problem 6(a)**: if `f` is differentiable and convex on an interval, then `f` is
increasing, or decreasing, or there is a `c` with `f` decreasing on the part of the
interval left of `c` and increasing on the part right of `c` (both including `c`). -/
theorem problem6_a {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    (hd : ∀ x ∈ I, DifferentiableAtPoint f x) :
    StrictMonoOn f I ∨ StrictAntiOn f I ∨
      ∃ c ∈ I, StrictAntiOn f (I ∩ Iic c) ∧ StrictMonoOn f (I ∩ Ici c) :=
  problem6_c_cont hI hf (fun x hx => Chapter09.theorem1 (hd x hx))

/-- A convex function with a jump at an endpoint: `f(0) = 1`, `f(x) = x²` otherwise. It
serves as the example for Problems 6(c) and 11(b). -/
noncomputable def pD2_jump (x : ℝ) : ℝ := if x = 0 then 1 else x ^ 2

theorem pD2_jump_convex : ConvexOnI pD2_jump (Icc 0 1) := by
  intro a ha b hb x hax hxb
  have ha0 : 0 ≤ a := ha.1
  have hx0 : x ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  simp only [pD2_jump, if_neg hx0, if_neg hb0]
  by_cases h : a = 0
  · subst h
    rw [if_pos rfl, sub_zero, sub_zero]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hxb) (show 0 < x * b + 1 by nlinarith)]
  · simp only [if_neg h]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hxb) (mul_pos (sub_pos.2 hax) (sub_pos.2 (lt_trans hax hxb)))]

/-- Problem 6(c), the closed-halves reading fails: `pD2_jump` is convex on `[0, 1]`, it
is neither increasing nor decreasing there, and there is no `c ∈ [0, 1]` with `f`
decreasing on `[0, c]` and increasing on `[c, 1]`. (It *is* increasing on `(0, 1]`, as
`problem6_c` promises with `c = 0`.) -/
theorem problem6_c_closed_fails :
    ConvexOnI pD2_jump (Icc 0 1) ∧ ¬ StrictMonoOn pD2_jump (Icc 0 1) ∧
      ¬ StrictAntiOn pD2_jump (Icc 0 1) ∧
      ¬ ∃ c ∈ Icc (0:ℝ) 1, StrictAntiOn pD2_jump (Icc 0 1 ∩ Iic c) ∧
        StrictMonoOn pD2_jump (Icc 0 1 ∩ Ici c) := by
  have e0 : pD2_jump 0 = 1 := by simp [pD2_jump]
  have ex : ∀ x : ℝ, x ≠ 0 → pD2_jump x = x ^ 2 := fun x hx => by simp [pD2_jump, hx]
  refine ⟨pD2_jump_convex, fun h => ?_, fun h => ?_, ?_⟩
  · have := h (a := 0) ⟨le_rfl, zero_le_one⟩ (b := 1 / 2) ⟨by norm_num, by norm_num⟩
      (by norm_num)
    rw [e0, ex _ (by norm_num)] at this; norm_num at this
  · have := h (a := 1 / 2) ⟨by norm_num, by norm_num⟩ (b := 1) ⟨zero_le_one, le_rfl⟩
      (by norm_num)
    rw [ex _ (by norm_num), ex _ (by norm_num)] at this; norm_num at this
  · rintro ⟨c, hc, hA, hM⟩
    rcases eq_or_lt_of_le hc.1 with h | h
    · subst h
      have := hM (a := 0) ⟨⟨le_rfl, zero_le_one⟩, mem_Ici.mpr le_rfl⟩ (b := 1 / 2)
        ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (by norm_num)
      rw [e0, ex _ (by norm_num)] at this; norm_num at this
    · have := hA (a := c / 2) ⟨⟨by linarith, by linarith [hc.2]⟩, mem_Iic.mpr (by linarith)⟩ (b := c)
        ⟨hc, mem_Iic.mpr le_rfl⟩ (by linarith)
      rw [ex _ (by linarith), ex _ (by linarith)] at this
      nlinarith

/-- `f' ≥ 0` at a point of an interval (with at least one other point) where an
increasing function is differentiable. -/
theorem pD2_deriv_nonneg {f : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hinc : StrictMonoOn f J) {t s d : ℝ} (ht : t ∈ J) (hs : s ∈ J) (hst : s ≠ t)
    (hd : HasDerivAtPoint f t d) : 0 ≤ d := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hq⟩ := hd (-d) (by linarith)
  have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
  have hk0 : 0 < min (1 / 2 : ℝ) (δ / (2 * |s - t|)) := lt_min (by norm_num) (by positivity)
  have hk1 := min_le_left (1 / 2 : ℝ) (δ / (2 * |s - t|))
  have hk2 := min_le_right (1 / 2 : ℝ) (δ / (2 * |s - t|))
  set k := min (1 / 2 : ℝ) (δ / (2 * |s - t|)) with hk
  have hk3 : k * (2 * |s - t|) ≤ δ := (le_div_iff₀ (by positivity)).mp hk2
  have habs : |k * (s - t)| = k * |s - t| := by rw [abs_mul, abs_of_pos hk0]
  have hmem : t + k * (s - t) ∈ J := by
    have := seg_mem hJ hs ht hk0.le (by linarith)
    rw [show k * s + (1 - k) * t = t + k * (s - t) by ring] at this
    exact this
  have hquot : 0 < (f (t + k * (s - t)) - f t) / (k * (s - t)) := by
    rcases lt_or_gt_of_ne hst with h | h
    · have h1 : k * (s - t) < 0 := mul_neg_of_pos_of_neg hk0 (by linarith)
      have h2 : f (t + k * (s - t)) < f t := hinc hmem ht (by linarith)
      exact div_pos_of_neg_of_neg (by linarith) h1
    · have h1 : 0 < k * (s - t) := mul_pos hk0 (by linarith)
      have h2 : f t < f (t + k * (s - t)) := hinc ht hmem (by linarith)
      exact div_pos (by linarith) h1
  have := hq (k * (s - t)) (by rw [sub_zero, habs]; positivity)
    (by rw [sub_zero, habs]; nlinarith)
  have h' : |(f (t + k * (s - t)) - f t) / (k * (s - t)) - d| < -d := this
  linarith [(abs_lt.mp h').2]

/-- **Problem 6(b)**: Problem 5(a) again, for differentiable `f` and `g`, now through
derivatives: `(f ∘ g)' = f'(g) · g'` is increasing, so `f ∘ g` is convex by Theorem 2.
The careful comparison of `f'(g(x))` and `f'(g(y))` for `x < y` splits on the order of
`g(x)` and `g(y)`; it uses `f' ≥ 0` (as `f` is increasing). -/
theorem problem6_b {f g f' g' : ℝ → ℝ} {I J : Set ℝ} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) (hmaps : ∀ x ∈ I, g x ∈ J) (hf : ConvexOnI f J)
    (hg : ConvexOnI g I) (hinc : StrictMonoOn f J)
    (hdf : ∀ y ∈ J, HasDerivAtPoint f y (f' y)) (hdg : ∀ x ∈ I, HasDerivAtPoint g x (g' x)) :
    ConvexOnI (fun x => f (g x)) I := by
  have hd : ∀ x ∈ I, HasDerivAtPoint (fun x => f (g x)) x (f' (g x) * g' x) := fun x hx => by
    have := Chapter10.theorem9 (hdg x hx) (hdf (g x) (hmaps x hx))
    simpa [Function.comp_def] using this
  refine theorem2 hI hd (fun x hx y hy hxy => ?_)
  show f' (g x) * g' x < f' (g y) * g' y
  have hp := deriv_lt_chord_right hI hg hx (hdg x hx) hy hxy
  have hq := chord_left_lt_deriv hI hg hy (hdg y hy) hx hxy
  have hgx := hmaps x hx
  have hgy := hmaps y hy
  rcases lt_trichotomy (g x) (g y) with h | h | h
  · have hAB := theorem1_deriv hJ hf hgx hgy h (hdf _ hgx) (hdf _ hgy)
    have hA := pD2_deriv_nonneg hJ hinc hgx hgy h.ne' (hdf _ hgx)
    have hS : 0 < (g y - g x) / (y - x) := div_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg hA (show 0 ≤ g' y - g' x by linarith),
      mul_pos (show 0 < f' (g y) - f' (g x) by linarith) (show 0 < g' y by linarith)]
  · -- `g(x) = g(y)`: then `f'(g(x)) > 0`, via the midpoint, where `g` is lower
    have hm := problem8_a hI hg hx hy hxy.ne
    have hmI : (x + y) / 2 ∈ I := hI.out hx hy ⟨by linarith, by linarith⟩
    have hgm := hmaps _ hmI
    have hlt : g ((x + y) / 2) < g x := by linarith
    have h1 := theorem1_deriv hJ hf hgm hgx hlt (hdf _ hgm) (hdf _ hgx)
    have h2 := pD2_deriv_nonneg hJ hinc hgm hgx hlt.ne' (hdf _ hgm)
    have hS : (g y - g x) / (y - x) = 0 := by rw [h, sub_self, zero_div]
    rw [← h]
    nlinarith [mul_pos (show 0 < f' (g x) by linarith) (show 0 < g' y - g' x by linarith)]
  · have hBA := theorem1_deriv hJ hf hgy hgx h (hdf _ hgy) (hdf _ hgx)
    have hB := pD2_deriv_nonneg hJ hinc hgy hgx h.ne' (hdf _ hgy)
    have hS : (g y - g x) / (y - x) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg hB (show 0 ≤ g' y - g' x by linarith),
      mul_pos (show 0 < f' (g x) - f' (g y) by linarith) (show 0 < -g' x by linarith)]

/-! ## Problem 8 -/

/-- **Problem 8(b)**: if `f` is midpoint convex, `f((x + y)/2) < (f(x) + f(y))/2`, then
`f(kx + (1 − k)y) < k f(x) + (1 − k) f(y)` for every dyadic `k = m/2ⁿ` in `(0, 1)`. -/
theorem problem8_b {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hmid : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → f ((x + y) / 2) < (f x + f y) / 2)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    ∀ n m : ℕ, 0 < m → m < 2 ^ n →
      f ((m / 2 ^ n : ℝ) * x + (1 - m / 2 ^ n) * y) < (m / 2 ^ n : ℝ) * f x + (1 - m / 2 ^ n) * f y := by
  intro n
  induction n with
  | zero => intro m h0 h1; simp at h1; omega
  | succ n ih =>
    have hpos : (0:ℝ) < 2 ^ n := by positivity
    have weak : ∀ m : ℕ, m ≤ 2 ^ n →
        f ((m / 2 ^ n : ℝ) * x + (1 - m / 2 ^ n) * y) ≤ (m / 2 ^ n : ℝ) * f x + (1 - m / 2 ^ n) * f y := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp
      rcases eq_or_lt_of_le hm with h' | h'
      · subst h'
        have : ((2 ^ n : ℕ) : ℝ) / 2 ^ n = 1 := by push_cast; exact div_self hpos.ne'
        rw [this]; simp
      · exact (ih m h h').le
    have mem : ∀ k : ℝ, 0 ≤ k → k ≤ 1 → k * x + (1 - k) * y ∈ I := fun k h0 h1 =>
      seg_mem hI hx hy h0 h1
    intro m h0 h1
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hj0 : 0 < j := by omega
      have hj1 : j < 2 ^ n := by rw [pow_succ] at h1; omega
      have e : ((2 * j : ℕ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
        push_cast; rw [pow_succ]; field_simp
      rw [e]; exact ih j hj0 hj1
    · have hj1 : j + 1 ≤ 2 ^ n := by rw [pow_succ] at h1; omega
      have hj1' : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast hj1
      have e : ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (n + 1) =
          ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 := by
        push_cast; rw [pow_succ]; field_simp; ring
      rw [e]
      have w1 := weak j (by omega)
      have w2 := weak (j + 1) hj1
      have hk1 : (0:ℝ) ≤ (j : ℝ) / 2 ^ n := by positivity
      have hk1' : (j : ℝ) / 2 ^ n ≤ 1 := by
        rw [div_le_one hpos]; push_cast at hj1'; linarith
      have hk2 : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) / 2 ^ n := by positivity
      have hk2' : ((j + 1 : ℕ) : ℝ) / 2 ^ n ≤ 1 := by rw [div_le_one hpos]; exact hj1'
      have hz1 := mem _ hk1 hk1'
      have hz2 := mem _ hk2 hk2'
      have hne : (j : ℝ) / 2 ^ n * x + (1 - (j : ℝ) / 2 ^ n) * y ≠
          ((j + 1 : ℕ) : ℝ) / 2 ^ n * x + (1 - ((j + 1 : ℕ) : ℝ) / 2 ^ n) * y := by
        intro h
        have h' : (x - y) * (1 / 2 ^ n) = 0 := by push_cast at h; field_simp at h ⊢; linarith
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact hxy (by linarith)
        · exact absurd h'' (by positivity)
      have := hmid _ hz1 _ hz2 hne
      have hz : ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2 * x +
          (1 - ((j : ℝ) / 2 ^ n + ((j + 1 : ℕ) : ℝ) / 2 ^ n) / 2) * y =
          ((j : ℝ) / 2 ^ n * x + (1 - (j : ℝ) / 2 ^ n) * y +
            (((j + 1 : ℕ) : ℝ) / 2 ^ n * x + (1 - ((j + 1 : ℕ) : ℝ) / 2 ^ n) * y)) / 2 := by ring
      rw [hz]
      linarith

/-- The weak form of Problem 8(b), for dyadic `k = m/2ⁿ ∈ [0, 1]`. -/
theorem pD2_dyadic_weak {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hmid : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → f ((x + y) / 2) < (f x + f y) / 2)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    f ((m / 2 ^ n : ℝ) * x + (1 - m / 2 ^ n) * y) ≤ (m / 2 ^ n : ℝ) * f x + (1 - m / 2 ^ n) * f y := by
  by_cases hxy : x = y
  · subst hxy
    rw [show (m / 2 ^ n : ℝ) * x + (1 - m / 2 ^ n) * x = x by ring]
    linarith
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  rcases eq_or_lt_of_le hm with h' | h'
  · subst h'
    have : ((2 ^ n : ℕ) : ℝ) / 2 ^ n = 1 := by push_cast; exact div_self (by positivity)
    rw [this]; simp
  · exact (problem8_b hI hmid hx hy hxy n m h h').le

/-- Dyadic rationals in `[0, 1]` approximate every `t ∈ [0, 1]`. -/
theorem pD2_dyadic_approx {t η : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hη : 0 < η) :
    ∃ n m : ℕ, m ≤ 2 ^ n ∧ |(m / 2 ^ n : ℝ) - t| < η := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
  have hpos : (0:ℝ) < 2 ^ n := by positivity
  refine ⟨n, ⌊t * 2 ^ n⌋₊, ?_, ?_⟩
  · have h1 : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
    have h2 : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast h2
  · have h1 : (⌊t * 2 ^ n⌋₊ : ℝ) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
    have h2 : t * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have e : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := by rw [div_pow, one_pow]
    rw [e] at hn
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hpos]; exact h1)]
    have : t - (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n < 1 / 2 ^ n := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos]; linarith
    linarith

/-- **Problem 8(c)**: a continuous midpoint-convex function is convex.  First the weak
inequality `f(tx + (1 − t)y) ≤ t f(x) + (1 − t) f(y)` follows for all `t ∈ [0, 1]` by
approximating `t` with dyadic rationals; then strictness comes from writing
`tx + (1 − t)y` as the midpoint of two distinct points of the segment. -/
theorem problem8_c {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hmid : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → f ((x + y) / 2) < (f x + f y) / 2)
    (hcont : ∀ x ∈ I, ContinuousAtPoint f x) : ConvexOnI f I := by
  have weak : ∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y := by
    intro x hx y hy t ht0 ht1
    by_contra hc
    push_neg at hc
    set gap := f (t * x + (1 - t) * y) - (t * f x + (1 - t) * f y) with hgap
    have hg : 0 < gap := by linarith
    obtain ⟨δ, hδ, hδc⟩ := hcont _ (seg_mem hI hx hy ht0 ht1) (gap / 2) (by linarith)
    have hA : 0 < δ / (|x - y| + 1) := by positivity
    have hB : 0 < gap / 2 / (|f x - f y| + 1) := by positivity
    obtain ⟨n, m, hm, hk⟩ := pD2_dyadic_approx ht0 ht1 (lt_min hA hB)
    set k : ℝ := m / 2 ^ n with hkdef
    have hk1 : |k - t| * (|x - y| + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hk (min_le_left _ _))
    have hk2 : |k - t| * (|f x - f y| + 1) < gap / 2 :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hk (min_le_right _ _))
    have hkt := abs_nonneg (k - t)
    have hdist : |k * x + (1 - k) * y - (t * x + (1 - t) * y)| < δ := by
      rw [show k * x + (1 - k) * y - (t * x + (1 - t) * y) = (k - t) * (x - y) by ring, abs_mul]
      nlinarith
    have h1 : |f (k * x + (1 - k) * y) - f (t * x + (1 - t) * y)| < gap / 2 := hδc _ hdist
    have h2 := pD2_dyadic_weak hI hmid hx hy n m hm
    have h3 : (k - t) * (f x - f y) ≤ |k - t| * |f x - f y| := by
      rw [← abs_mul]; exact le_abs_self _
    have h4 : |k - t| * |f x - f y| ≤ |k - t| * (|f x - f y| + 1) := by nlinarith
    have h5 : k * f x + (1 - k) * f y = t * f x + (1 - t) * f y + (k - t) * (f x - f y) := by ring
    linarith [(abs_lt.mp h1).1]
  rw [problem4 hI]
  intro x hx y hy hxy t ht0 ht1
  have hr0 : 0 < min t (1 - t) := lt_min ht0 (by linarith)
  have hr1 := min_le_left t (1 - t)
  have hr2 := min_le_right t (1 - t)
  set r := min t (1 - t)
  have hp := seg_mem hI hx hy (show 0 ≤ t - r by linarith) (show t - r ≤ 1 by linarith)
  have hq := seg_mem hI hx hy (show 0 ≤ t + r by linarith) (show t + r ≤ 1 by linarith)
  have hne : (t - r) * x + (1 - (t - r)) * y ≠ (t + r) * x + (1 - (t + r)) * y := by
    intro h
    have : 2 * r * (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact hxy (by linarith)
  have hm := hmid _ hp _ hq hne
  have w1 := weak x hx y hy (t - r) (by linarith) (by linarith)
  have w2 := weak x hx y hy (t + r) (by linarith) (by linarith)
  rw [show ((t - r) * x + (1 - (t - r)) * y + ((t + r) * x + (1 - (t + r)) * y)) / 2 =
    t * x + (1 - t) * y by ring] at hm
  linarith

/-! ## Problem 10 -/

/-- A right-hand limit at `0` of a function bounded above near `0⁺` obeys the bound. -/
theorem pD2_above_le {g : ℝ → ℝ} {R B η : ℝ} (hη : 0 < η) (hR : ApproachesAbove g 0 R)
    (hb : ∀ h, 0 < h → h < η → g h ≤ B) : R ≤ B := by
  by_contra hc
  push_neg at hc
  obtain ⟨δ, hδ, hq⟩ := hR (R - B) (by linarith)
  have h0 : 0 < min δ η / 2 := by have := lt_min hδ hη; linarith
  have h1 := min_le_left δ η
  have h2 := min_le_right δ η
  have := hq (min δ η / 2) (by linarith) (by linarith)
  have h3 := hb (min δ η / 2) h0 (by linarith)
  linarith [(abs_lt.mp this).1]

/-- ... and a lower bound. -/
theorem pD2_above_ge {g : ℝ → ℝ} {R B η : ℝ} (hη : 0 < η) (hR : ApproachesAbove g 0 R)
    (hb : ∀ h, 0 < h → h < η → B ≤ g h) : B ≤ R := by
  by_contra hc
  push_neg at hc
  obtain ⟨δ, hδ, hq⟩ := hR (B - R) (by linarith)
  have h0 : 0 < min δ η / 2 := by have := lt_min hδ hη; linarith
  have h1 := min_le_left δ η
  have h2 := min_le_right δ η
  have := hq (min δ η / 2) (by linarith) (by linarith)
  have h3 := hb (min δ η / 2) h0 (by linarith)
  linarith [(abs_lt.mp this).2]

/-- A left-hand limit at `0` of a function bounded above near `0⁻` obeys the bound. -/
theorem pD2_below_le {g : ℝ → ℝ} {L B η : ℝ} (hη : 0 < η) (hL : ApproachesBelow g 0 L)
    (hb : ∀ h, -η < h → h < 0 → g h ≤ B) : L ≤ B := by
  by_contra hc
  push_neg at hc
  obtain ⟨δ, hδ, hq⟩ := hL (L - B) (by linarith)
  have h0 : 0 < min δ η / 2 := by have := lt_min hδ hη; linarith
  have h1 := min_le_left δ η
  have h2 := min_le_right δ η
  have := hq (-(min δ η / 2)) (by linarith) (by linarith)
  have h3 := hb (-(min δ η / 2)) (by linarith) (by linarith)
  linarith [(abs_lt.mp this).1]

/-- ... and a lower bound. -/
theorem pD2_below_ge {g : ℝ → ℝ} {L B η : ℝ} (hη : 0 < η) (hL : ApproachesBelow g 0 L)
    (hb : ∀ h, -η < h → h < 0 → B ≤ g h) : B ≤ L := by
  by_contra hc
  push_neg at hc
  obtain ⟨δ, hδ, hq⟩ := hL (B - L) (by linarith)
  have h0 : 0 < min δ η / 2 := by have := lt_min hδ hη; linarith
  have h1 := min_le_left δ η
  have h2 := min_le_right δ η
  have := hq (-(min δ η / 2)) (by linarith) (by linarith)
  have h3 := hb (-(min δ η / 2)) (by linarith) (by linarith)
  linarith [(abs_lt.mp this).2]

/-- One-sided limits are unique. -/
theorem pD2_above_unique {g : ℝ → ℝ} {R R' : ℝ} (hR : ApproachesAbove g 0 R)
    (hR' : ApproachesAbove g 0 R') : R = R' := by
  by_contra hne
  have hpos : 0 < |R - R'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hq⟩ := hR (|R - R'| / 2) (by linarith)
  obtain ⟨δ', hδ', hq'⟩ := hR' (|R - R'| / 2) (by linarith)
  have h0 : 0 < min δ δ' / 2 := by have := lt_min hδ hδ'; linarith
  have h1 := min_le_left δ δ'
  have h2 := min_le_right δ δ'
  have a1 := hq (min δ δ' / 2) (by linarith) (by linarith)
  have a2 := hq' (min δ δ' / 2) (by linarith) (by linarith)
  have := abs_sub_le R (g (min δ δ' / 2)) R'
  rw [abs_sub_comm R (g (min δ δ' / 2))] at this
  linarith

/-- The difference quotient with `h < 0` is the slope of the chord from `a + h` to `a`. -/
theorem pD2_quot_left (f : ℝ → ℝ) (a h : ℝ) :
    (f (a + h) - f a) / h = (f a - f (a + h)) / (a - (a + h)) := by
  rw [show a - (a + h) = -h by ring, div_neg, ← neg_div, neg_sub]

section OpenInterval

variable {f : ℝ → ℝ} {p q : ℝ}

/-- `f'₊(a)` lies below every chord slope to the right of `a`. -/
theorem pD2_R_le (hf : ConvexOnI f (Ioo p q)) {a R : ℝ} (ha : a ∈ Ioo p q)
    (hR : ApproachesAbove (fun h => (f (a + h) - f a) / h) 0 R) {x : ℝ} (hx : x ∈ Ioo p q)
    (hax : a < x) : R ≤ (f x - f a) / (x - a) := by
  refine pD2_above_le (sub_pos.2 hax) hR (fun h h0 h1 => ?_)
  have := hf a ha x hx (a + h) (by linarith) (by linarith)
  rw [show a + h - a = h by ring] at this
  exact this.le

/-- `f'₊(a)` lies above every chord slope to the left of `a`. -/
theorem pD2_R_ge (hf : ConvexOnI f (Ioo p q)) {a R : ℝ} (ha : a ∈ Ioo p q)
    (hR : ApproachesAbove (fun h => (f (a + h) - f a) / h) 0 R) {u : ℝ} (hu : u ∈ Ioo p q)
    (hua : u < a) : (f a - f u) / (a - u) ≤ R := by
  refine pD2_above_ge (show 0 < q - a by linarith [ha.2]) hR (fun h h0 h1 => ?_)
  have := pD2_three hf hu (show a + h ∈ Ioo p q from ⟨by linarith [ha.1], by linarith⟩) hua
    (by linarith)
  rw [show a + h - a = h by ring] at this
  exact this.le

/-- `f'₋(a)` lies above every chord slope to the left of `a`. -/
theorem pD2_L_ge (hf : ConvexOnI f (Ioo p q)) {a L : ℝ} (ha : a ∈ Ioo p q)
    (hL : ApproachesBelow (fun h => (f (a + h) - f a) / h) 0 L) {u : ℝ} (hu : u ∈ Ioo p q)
    (hua : u < a) : (f a - f u) / (a - u) ≤ L := by
  refine pD2_below_ge (show 0 < a - u by linarith) hL (fun h h0 h1 => ?_)
  show _ ≤ (f (a + h) - f a) / h
  rw [pD2_quot_left]
  exact (chord_right hf hu ha (show u < a + h by linarith) (by linarith)).le

/-- `f'₋(a)` lies below every chord slope to the right of `a`. -/
theorem pD2_L_le (hf : ConvexOnI f (Ioo p q)) {a L : ℝ} (ha : a ∈ Ioo p q)
    (hL : ApproachesBelow (fun h => (f (a + h) - f a) / h) 0 L) {x : ℝ} (hx : x ∈ Ioo p q)
    (hax : a < x) : L ≤ (f x - f a) / (x - a) := by
  refine pD2_below_le (show 0 < a - p by linarith [ha.1]) hL (fun h h0 h1 => ?_)
  show (f (a + h) - f a) / h ≤ _
  rw [pD2_quot_left]
  have hmem : a + h ∈ Ioo p q := ⟨by linarith, by linarith [ha.2]⟩
  exact (pD2_three hf hmem hx (by linarith) hax).le

/-- **Problem 10(a)**, existence: for `f` convex on an open interval, the right-hand
derivative `f'₊(a) = lim_{h→0⁺} (f(a+h) − f(a))/h` and the left-hand derivative
`f'₋(a)` exist at every point.  (They are the infimum of the slopes of chords to the
right, and the supremum of the slopes of chords to the left.) -/
theorem problem10_a_exists (hf : ConvexOnI f (Ioo p q)) {a : ℝ} (ha : a ∈ Ioo p q) :
    (∃ R, ApproachesAbove (fun h => (f (a + h) - f a) / h) 0 R) ∧
      (∃ L, ApproachesBelow (fun h => (f (a + h) - f a) / h) 0 L) := by
  have hu : (p + a) / 2 ∈ Ioo p q := ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩
  have hw : (a + q) / 2 ∈ Ioo p q := ⟨by linarith [ha.1, ha.2], by linarith [ha.2]⟩
  constructor
  · set T := (fun x => (f x - f a) / (x - a)) '' Ioo a q with hT
    have hne : T.Nonempty := ⟨_, (a + q) / 2, ⟨by linarith [ha.2], by linarith [ha.2]⟩, rfl⟩
    have hbdd : BddBelow T := by
      refine ⟨(f a - f ((p + a) / 2)) / (a - (p + a) / 2), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (pD2_three hf hu (show x ∈ Ioo p q from ⟨by linarith [ha.1, hx.1], hx.2⟩)
        (by linarith [ha.1]) hx.1).le
    refine ⟨sInf T, fun ε hε => ?_⟩
    obtain ⟨_, ⟨x0, hx0, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (show sInf T < sInf T + ε by linarith)
    refine ⟨x0 - a, by linarith [hx0.1], fun h h0 h1 => ?_⟩
    rw [sub_zero] at h0 h1
    have hmem : (f (a + h) - f a) / h ∈ T :=
      ⟨a + h, ⟨by linarith, by linarith [hx0.2]⟩, by simp only [add_sub_cancel_left]⟩
    have h2 := csInf_le hbdd hmem
    have h3 := hf a ha x0 ⟨by linarith [ha.1, hx0.1], hx0.2⟩ (a + h) (by linarith) (by linarith)
    rw [show a + h - a = h by ring] at h3
    show |(f (a + h) - f a) / h - sInf T| < ε
    rw [abs_lt]; constructor <;> linarith
  · set T := (fun u => (f a - f u) / (a - u)) '' Ioo p a with hT
    have hne : T.Nonempty := ⟨_, (p + a) / 2, ⟨by linarith [ha.1], by linarith [ha.1]⟩, rfl⟩
    have hbdd : BddAbove T := by
      refine ⟨(f ((a + q) / 2) - f a) / ((a + q) / 2 - a), ?_⟩
      rintro _ ⟨u, hu', rfl⟩
      exact (pD2_three hf (show u ∈ Ioo p q from ⟨hu'.1, by linarith [ha.2, hu'.2]⟩) hw
        hu'.2 (by linarith [ha.2])).le
    refine ⟨sSup T, fun ε hε => ?_⟩
    obtain ⟨_, ⟨u0, hu0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
      (show sSup T - ε < sSup T by linarith)
    refine ⟨a - u0, by linarith [hu0.2], fun h h0 h1 => ?_⟩
    rw [zero_sub] at h0 h1
    have hmem : (f a - f (a + h)) / (a - (a + h)) ∈ T :=
      ⟨a + h, ⟨by linarith [hu0.1], by linarith⟩, rfl⟩
    have h2 := le_csSup hbdd hmem
    have h3 := chord_right hf (show u0 ∈ Ioo p q from ⟨hu0.1, by linarith [hu0.2, ha.2]⟩) ha
      (show u0 < a + h by linarith) (by linarith)
    show |(f (a + h) - f a) / h - sSup T| < ε
    rw [pD2_quot_left, abs_lt]; constructor <;> linarith

/-- **Problem 10(a)**: `f'₋(a) ≤ f'₊(a)`. -/
theorem problem10_a_left_le_right (hf : ConvexOnI f (Ioo p q)) {a R L : ℝ} (ha : a ∈ Ioo p q)
    (hR : ApproachesAbove (fun h => (f (a + h) - f a) / h) 0 R)
    (hL : ApproachesBelow (fun h => (f (a + h) - f a) / h) 0 L) : L ≤ R := by
  refine pD2_below_le (show 0 < a - p by linarith [ha.1]) hL (fun h h0 h1 => ?_)
  show (f (a + h) - f a) / h ≤ R
  rw [pD2_quot_left]
  exact pD2_R_ge hf ha hR ⟨by linarith, by linarith [ha.2]⟩ (by linarith)

/-- **Problem 10(a)**: for `a < b`, `f'₊(a) < f'₋(b)` (in fact strictly, since Spivak's
convexity is strict). -/
theorem problem10_a_right_lt_left (hf : ConvexOnI f (Ioo p q)) {a b Ra Lb : ℝ}
    (ha : a ∈ Ioo p q) (hb : b ∈ Ioo p q) (hab : a < b)
    (hR : ApproachesAbove (fun h => (f (a + h) - f a) / h) 0 Ra)
    (hL : ApproachesBelow (fun h => (f (b + h) - f b) / h) 0 Lb) : Ra < Lb := by
  have hm : (a + b) / 2 ∈ Ioo p q := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have h1 := pD2_R_le hf ha hR hm (by linarith)
  have h2 := pD2_three hf ha hb (show a < (a + b) / 2 by linarith) (by linarith)
  have h3 := pD2_L_ge hf hb hL hm (by linarith)
  linarith

/-- **Problem 10(a)**: `f'₊` is increasing. -/
theorem problem10_a_right_mono (hf : ConvexOnI f (Ioo p q)) {a b Ra Rb : ℝ}
    (ha : a ∈ Ioo p q) (hb : b ∈ Ioo p q) (hab : a < b)
    (hRa : ApproachesAbove (fun h => (f (a + h) - f a) / h) 0 Ra)
    (hRb : ApproachesAbove (fun h => (f (b + h) - f b) / h) 0 Rb) : Ra < Rb := by
  obtain ⟨Lb, hLb⟩ := (problem10_a_exists hf hb).2
  exact lt_of_lt_of_le (problem10_a_right_lt_left hf ha hb hab hRa hLb)
    (problem10_a_left_le_right hf hb hRb hLb)

/-- **Problem 10(a)**: `f'₋` is increasing. -/
theorem problem10_a_left_mono (hf : ConvexOnI f (Ioo p q)) {a b La Lb : ℝ}
    (ha : a ∈ Ioo p q) (hb : b ∈ Ioo p q) (hab : a < b)
    (hLa : ApproachesBelow (fun h => (f (a + h) - f a) / h) 0 La)
    (hLb : ApproachesBelow (fun h => (f (b + h) - f b) / h) 0 Lb) : La < Lb := by
  obtain ⟨Ra, hRa⟩ := (problem10_a_exists hf ha).1
  exact lt_of_le_of_lt (problem10_a_left_le_right hf ha hRa hLa)
    (problem10_a_right_lt_left hf ha hb hab hRa hLb)

/-- Chord slopes over two equal adjacent intervals average to the slope over the union. -/
theorem pD2_slope_split (f : ℝ → ℝ) {u v w : ℝ} (huv : u < v) (hvw : w - v = v - u) :
    (f v - f u) / (v - u) = 2 * ((f w - f u) / (w - u)) - (f w - f v) / (w - v) := by
  have h1 : v - u ≠ 0 := by linarith
  have h2 : w - u = 2 * (v - u) := by linarith
  rw [h2, hvw]
  field_simp
  ring

/-- **Problem 10(b)**: with `R = f'₊` and `L = f'₋` on the open interval, `f'₊(a) = f'₋(a)`
if and only if `f'₊` is continuous at `a`.  (Right-continuity of `f'₊` always holds; the
proof uses `f'₊(x) ≤ ` slope over `[x, 2x − a]` and `f'₊(x) ≥` slope over `[2x − a, x]`.) -/
theorem problem10_b (hf : ConvexOnI f (Ioo p q)) {R L : ℝ → ℝ}
    (hR : ∀ x ∈ Ioo p q, ApproachesAbove (fun h => (f (x + h) - f x) / h) 0 (R x))
    (hL : ∀ x ∈ Ioo p q, ApproachesBelow (fun h => (f (x + h) - f x) / h) 0 (L x))
    {a : ℝ} (ha : a ∈ Ioo p q) : R a = L a ↔ ContinuousAtPoint R a := by
  constructor
  · intro heq ε hε
    obtain ⟨δ1, hδ1, h1⟩ := hR a ha (ε / 2) (by linarith)
    obtain ⟨δ2, hδ2, h2⟩ := hL a ha (ε / 2) (by linarith)
    have hq0 : 0 < min (q - a) (a - p) := lt_min (by linarith [ha.2]) (by linarith [ha.1])
    have hd0 : 0 < min (min δ1 δ2) (min (q - a) (a - p)) / 2 := by
      have := lt_min (lt_min hδ1 hδ2) hq0; linarith
    refine ⟨min (min δ1 δ2) (min (q - a) (a - p)) / 2, hd0, fun x hx => ?_⟩
    have m1 := min_le_left (min δ1 δ2) (min (q - a) (a - p))
    have m2 := min_le_right (min δ1 δ2) (min (q - a) (a - p))
    have m3 := min_le_left δ1 δ2
    have m4 := min_le_right δ1 δ2
    have m5 := min_le_left (q - a) (a - p)
    have m6 := min_le_right (q - a) (a - p)
    have hx' := abs_lt.mp hx
    have hxI : x ∈ Ioo p q := ⟨by linarith, by linarith⟩
    rcases lt_trichotomy x a with h | h | h
    · -- left of `a`: `f'₊(x) ≥` slope over `[2x − a, x]`
      have hcI : 2 * x - a ∈ Ioo p q := ⟨by linarith, by linarith⟩
      have hlt := problem10_a_right_mono hf hxI ha h (hR x hxI) (hR a ha)
      have hge := pD2_R_ge hf hxI (hR x hxI) hcI (by linarith)
      have hsplit := pD2_slope_split f (show 2 * x - a < x by linarith)
        (show a - x = x - (2 * x - a) by ring)
      have hS1 := pD2_L_ge hf ha (hL a ha) hxI h
      have hq2 : |(f (a + (2 * x - a - a)) - f a) / (2 * x - a - a) - L a| < ε / 2 :=
        h2 (2 * x - a - a) (by linarith) (by linarith)
      have hq2' : |(f a - f (2 * x - a)) / (a - (2 * x - a)) - L a| < ε / 2 := by
        have e := pD2_quot_left f a (2 * x - a - a)
        rw [show a + (2 * x - a - a) = 2 * x - a by ring] at e hq2
        rw [← e]; exact hq2
      have := (abs_lt.mp hq2').1
      rw [abs_lt]; constructor <;> linarith
    · rw [h, sub_self, abs_zero]; exact hε
    · -- right of `a`: `f'₊(x) ≤` slope over `[x, 2x − a]`
      have hcI : 2 * x - a ∈ Ioo p q := ⟨by linarith, by linarith⟩
      have hlt := problem10_a_right_mono hf ha hxI h (hR a ha) (hR x hxI)
      have hle := pD2_R_le hf hxI (hR x hxI) hcI (by linarith)
      have hsplit := pD2_slope_split f (show a < x by linarith)
        (show 2 * x - a - x = x - a by ring)
      have hS1 := pD2_R_le hf ha (hR a ha) hxI h
      have hq1 := h1 (2 * x - a - a) (by linarith) (by linarith)
      have hq1' : |(f (2 * x - a) - f a) / (2 * x - a - a) - R a| < ε / 2 := by
        have e : a + (2 * x - a - a) = 2 * x - a := by ring
        have := hq1
        simp only [e] at this
        exact this
      have := (abs_lt.mp hq1').2
      rw [abs_lt]; constructor <;> linarith
  · intro hc
    have hle := problem10_a_left_le_right hf ha (hR a ha) (hL a ha)
    by_contra hne
    have hlt : L a < R a := lt_of_le_of_ne hle (Ne.symm hne)
    obtain ⟨δ, hδ, hδc⟩ := hc (R a - L a) (by linarith)
    have h0 : 0 < min δ (a - p) := lt_min hδ (by linarith [ha.1])
    have m1 := min_le_left δ (a - p)
    have m2 := min_le_right δ (a - p)
    have hbI : a - min δ (a - p) / 2 ∈ Ioo p q := ⟨by linarith, by linarith [ha.2]⟩
    have h1 := problem10_a_right_lt_left hf hbI ha (by linarith) (hR _ hbI) (hL a ha)
    have h2 := hδc (a - min δ (a - p) / 2)
      (by rw [show a - min δ (a - p) / 2 - a = -(min δ (a - p) / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]; linarith)
    linarith [(abs_lt.mp h2).1]

/-- Problem 10(b), the parenthetical remark: `f` is differentiable at `a` exactly when
`f'₊` is continuous at `a`. -/
theorem problem10_b_diff (hf : ConvexOnI f (Ioo p q)) {R L : ℝ → ℝ}
    (hR : ∀ x ∈ Ioo p q, ApproachesAbove (fun h => (f (x + h) - f x) / h) 0 (R x))
    (hL : ∀ x ∈ Ioo p q, ApproachesBelow (fun h => (f (x + h) - f x) / h) 0 (L x))
    {a : ℝ} (ha : a ∈ Ioo p q) : DifferentiableAtPoint f a ↔ ContinuousAtPoint R a := by
  rw [← problem10_b hf hR hL ha]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hA, hB⟩ := Chapter05.problem29.mp hd
    have e1 := pD2_above_unique (hR a ha) hA
    -- the left limit is unique too: reflect
    have e2 : L a = d := by
      by_contra hne
      have hpos : 0 < |L a - d| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨δ, hδ, hq⟩ := hL a ha (|L a - d| / 2) (by linarith)
      obtain ⟨δ', hδ', hq'⟩ := hB (|L a - d| / 2) (by linarith)
      have h0 : 0 < min δ δ' / 2 := by have := lt_min hδ hδ'; linarith
      have m1 := min_le_left δ δ'
      have m2 := min_le_right δ δ'
      have a1 := hq (-(min δ δ' / 2)) (by linarith) (by linarith)
      have a2 := hq' (-(min δ δ' / 2)) (by linarith) (by linarith)
      beta_reduce at a1 a2
      have := abs_sub_le (L a) ((f (a + -(min δ δ' / 2)) - f a) / -(min δ δ' / 2)) d
      rw [abs_sub_comm (L a) ((f (a + -(min δ δ' / 2)) - f a) / -(min δ δ' / 2))] at this
      linarith
    rw [e1, e2]
  · intro heq
    exact ⟨R a, Chapter05.problem29.mpr ⟨hR a ha, heq ▸ hL a ha⟩⟩

end OpenInterval

/-! ## Problem 11(b) -/

/-- Reflection `x ↦ −x` preserves convexity. -/
theorem pD2_reflect {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) :
    ConvexOnI (fun x => f (-x)) {x | -x ∈ I} := by
  intro u hu w hw x hux hxw
  have hu' : -u ∈ I := hu
  have hw' : -w ∈ I := hw
  have := pD2_smul hf hw' hu' (show -w < -x by linarith) (show -x < -u by linarith)
  show (f (-x) - f (-u)) / (x - u) < (f (-w) - f (-u)) / (w - u)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [this]

/-- The graph of a convex function on `[a, b]` has a left-hand limit `L` at `b`, and
`L ≤ f(b)`. -/
theorem pD2_right_limit {f : ℝ → ℝ} {a b : ℝ} (hf : ConvexOnI f (Icc a b)) (hab : a < b) :
    ∃ L, ApproachesBelow f b L ∧ L ≤ f b := by
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  set m := (a + b) / 2 with hmdef
  have hmb : m < b := by linarith
  set T := (fun x => (f x - f m) / (x - m)) '' Ioo m b with hT
  have hne : T.Nonempty := ⟨_, (m + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbdd : BddAbove T := by
    refine ⟨(f b - f m) / (b - m), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hf m hm b hb x hx.1 hx.2).le
  set sig := sSup T with hsig
  have hsigb : sig ≤ (f b - f m) / (b - m) := csSup_le hne (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hf m hm b hb x hx.1 hx.2).le)
  refine ⟨f m + sig * (b - m), fun ε hε => ?_, ?_⟩
  · have hε1 : 0 < ε / (2 * (b - m)) := by
      have : 0 < 2 * (b - m) := by linarith
      positivity
    obtain ⟨_, ⟨x0, hx0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
      (show sig - ε / (2 * (b - m)) < sig by linarith)
    have hε2 : 0 < ε / (2 * (|sig| + 1)) := by positivity
    refine ⟨min (b - x0) (ε / (2 * (|sig| + 1))), lt_min (by linarith [hx0.2]) hε2,
      fun x h0 h1 => ?_⟩
    have m1 := min_le_left (b - x0) (ε / (2 * (|sig| + 1)))
    have m2 := min_le_right (b - x0) (ε / (2 * (|sig| + 1)))
    have hx0x : x0 < x := by linarith
    have hxm : 0 < x - m := by linarith [hx0.1]
    have hxT : (f x - f m) / (x - m) ∈ T := ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
    have g1 := le_csSup hbdd hxT
    have g2 := hf m hm x ⟨by linarith, by linarith⟩ x0 hx0.1 hx0x
    have hfx : f x = f m + (f x - f m) / (x - m) * (x - m) := by
      rw [div_mul_cancel₀ _ hxm.ne']; ring
    set gx := (f x - f m) / (x - m)
    have hA1 : 0 ≤ (sig - gx) * (x - m) := mul_nonneg (by linarith) hxm.le
    have hA2 : (sig - gx) * (x - m) < ε / 2 := by
      have e : ε / (2 * (b - m)) * (b - m) = ε / 2 := by
        have : b - m ≠ 0 := by linarith
        field_simp
      calc (sig - gx) * (x - m) ≤ (sig - gx) * (b - m) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ < ε / (2 * (b - m)) * (b - m) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
        _ = ε / 2 := e
    have hB : |sig * (x - b)| < ε / 2 := by
      rw [abs_mul, abs_of_neg (show x - b < 0 by linarith)]
      have h3 : (b - x) * (2 * (|sig| + 1)) < ε := (lt_div_iff₀ (by positivity)).mp (by linarith)
      nlinarith [abs_nonneg sig]
    have e : f x - (f m + sig * (b - m)) = -((sig - gx) * (x - m)) + sig * (x - b) := by
      rw [hfx]; ring
    rw [e, abs_lt]
    constructor <;> linarith [neg_abs_le (sig * (x - b)), le_abs_self (sig * (x - b))]
  · have e : f b = f m + (f b - f m) / (b - m) * (b - m) := by
      rw [div_mul_cancel₀ _ (by linarith : b - m ≠ 0)]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hsigb (show 0 ≤ b - m by linarith)
    linarith

/-- The graph of a convex function on `[a, b]` has a right-hand limit `L` at `a`, and
`L ≤ f(a)` (by reflection). -/
theorem pD2_left_limit {f : ℝ → ℝ} {a b : ℝ} (hf : ConvexOnI f (Icc a b)) (hab : a < b) :
    ∃ L, ApproachesAbove f a L ∧ L ≤ f a := by
  have hset : {x : ℝ | -x ∈ Icc a b} = Icc (-b) (-a) := by
    ext x; simp only [mem_setOf_eq, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hg := pD2_reflect hf
  rw [hset] at hg
  obtain ⟨L, hL, hLe⟩ := pD2_right_limit hg (by linarith)
  refine ⟨L, fun ε hε => ?_, by simpa using hLe⟩
  obtain ⟨δ, hδ, h⟩ := hL ε hε
  refine ⟨δ, hδ, fun x h0 h1 => ?_⟩
  have := h (-x) (by linarith) (by linarith)
  simpa using this

/-- **Problem 11(b)**, the example: `f(0) = 1`, `f(x) = x²` for `0 < x ≤ 1` is convex on
the closed interval `[0, 1]` but not continuous at `0` (not even from the right). -/
theorem problem11_b_example :
    ConvexOnI pD2_jump (Icc 0 1) ∧ ¬ ApproachesAbove pD2_jump 0 (pD2_jump 0) ∧
      ¬ ContinuousAtPoint pD2_jump 0 := by
  have e0 : pD2_jump 0 = 1 := by simp [pD2_jump]
  have ex : ∀ x : ℝ, x ≠ 0 → pD2_jump x = x ^ 2 := fun x hx => by simp [pD2_jump, hx]
  refine ⟨pD2_jump_convex, fun h => ?_, fun h => ?_⟩
  · obtain ⟨δ, hδ, hq⟩ := h (1 / 2) (by norm_num)
    have h0 : 0 < min δ 1 / 2 := by have := lt_min hδ one_pos; linarith
    have m1 := min_le_left δ 1
    have m2 := min_le_right δ 1
    have := hq (min δ 1 / 2) (by linarith) (by linarith)
    rw [e0, ex _ h0.ne'] at this
    have h2 : (min δ 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [(abs_lt.mp this).1]
  · obtain ⟨δ, hδ, hq⟩ := h (1 / 2) (by norm_num)
    have h0 : 0 < min δ 1 / 2 := by have := lt_min hδ one_pos; linarith
    have m1 := min_le_left δ 1
    have m2 := min_le_right δ 1
    have := hq (min δ 1 / 2) (by rw [sub_zero, abs_of_pos h0]; linarith)
    rw [e0, ex _ h0.ne'] at this
    have h2 : (min δ 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [(abs_lt.mp this).1]

/-- **Problem 11(b)**, the possible discontinuities: a convex function on `[a, b]` is
continuous at every interior point (Problem 11(a)); at the endpoints the one-sided
limits exist, and the value there can only jump *up*: `f(b) ≥ lim_{x→b⁻} f(x)` and
`f(a) ≥ lim_{x→a⁺} f(x)`.  (So `f` is discontinuous at `b` exactly when `f(b)` exceeds
the left-hand limit; the converse, that any such upward jump keeps convexity, is
`problem11_b_converse`.) -/
theorem problem11_b {f : ℝ → ℝ} {a b : ℝ} (hf : ConvexOnI f (Icc a b)) (hab : a < b) :
    (∀ x ∈ Ioo a b, ContinuousAtPoint f x) ∧ (∃ L, ApproachesBelow f b L ∧ L ≤ f b) ∧
      (∃ L, ApproachesAbove f a L ∧ L ≤ f a) :=
  ⟨fun x hx => problem11_a (pD2_convex_mono Ioo_subset_Icc_self hf) hx,
    pD2_right_limit hf hab, pD2_left_limit hf hab⟩

/-- Adding a right endpoint `b` whose value is at least the left-hand limit keeps a
function convex. -/
theorem pD2_add_right_end {f : ℝ → ℝ} {J : Set ℝ} {b L : ℝ} (hf : ConvexOnI f J)
    (hJb : ∀ x ∈ J, x < b) (hclose : ∀ x ∈ J, ∀ y, x < y → y < b → y ∈ J)
    (hL : ApproachesBelow f b L) (hLb : L ≤ f b) : ConvexOnI f (insert b J) := by
  intro u hu w hw x hux hxw
  have huJ : u ∈ J := by
    rcases hu with h | h
    · rcases hw with h' | h'
      · subst h; subst h'; linarith
      · have := hJb w h'; subst h; linarith
    · exact h
  rcases hw with hwb | hwJ
  · subst hwb
    have hy0 : (x + w) / 2 ∈ J := hclose u huJ _ (by linarith) (by linarith)
    have h1 := hf u huJ _ hy0 x hux (by linarith)
    set σ := (f ((x + w) / 2) - f u) / ((x + w) / 2 - u) with hσ
    -- the chord slopes from `u` to points near `w` exceed `σ`, so their limit does too
    suffices h : σ ≤ (L - f u) / (w - u) by
      have : (L - f u) / (w - u) ≤ (f w - f u) / (w - u) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
    by_contra hc
    push_neg at hc
    rw [div_lt_iff₀ (by linarith)] at hc
    set ε := (σ * (w - u) - (L - f u)) / 2 with hε
    have hεpos : 0 < ε := by linarith
    obtain ⟨δ, hδ, hq⟩ := hL ε hεpos
    have hr : 0 < min (min δ (w - (x + w) / 2)) (ε / (|σ| + 1)) :=
      lt_min (lt_min hδ (by linarith)) (by positivity)
    have m1 := min_le_left (min δ (w - (x + w) / 2)) (ε / (|σ| + 1))
    have m2 := min_le_right (min δ (w - (x + w) / 2)) (ε / (|σ| + 1))
    have m3 := min_le_left δ (w - (x + w) / 2)
    have m4 := min_le_right δ (w - (x + w) / 2)
    set r := min (min δ (w - (x + w) / 2)) (ε / (|σ| + 1)) / 2 with hrdef
    have hyJ : w - r ∈ J := hclose u huJ _ (by linarith) (by linarith)
    have h2 := hf u huJ (w - r) hyJ ((x + w) / 2) (by linarith) (by linarith)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h2
    have h3 : σ * (w - r - u) < f (w - r) - f u := by
      rw [hσ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
    have h4 := hq (w - r) (by linarith) (by linarith)
    have h5 : r * (|σ| + 1) < ε := by
      have : r < ε / (|σ| + 1) := by linarith
      exact (lt_div_iff₀ (by positivity)).mp this
    have hr0 : 0 < r := by linarith
    have h6 : σ * r ≤ |σ| * r := mul_le_mul_of_nonneg_right (le_abs_self σ) hr0.le
    have h7 : σ * (w - r - u) = σ * (w - u) - σ * r := by ring
    linarith [(abs_lt.mp h4).2]
  · exact hf u huJ w hwJ x hux hxw

/-- **Problem 11(b)**, converse: any convex function on `(a, b)`, extended to `[a, b]` by
values at the endpoints that are at least the one-sided limits, is convex on `[a, b]`. -/
theorem problem11_b_converse {f : ℝ → ℝ} {a b L L' : ℝ} (hf : ConvexOnI f (Ioo a b))
    (hab : a < b) (hL : ApproachesBelow f b L) (hLb : L ≤ f b)
    (hL' : ApproachesAbove f a L') (hLa : L' ≤ f a) : ConvexOnI f (Icc a b) := by
  have h1 : ConvexOnI f (Ioc a b) := by
    have := pD2_add_right_end hf (fun x hx => hx.2) (fun x hx y hxy hyb => ⟨by linarith [hx.1], hyb⟩)
      hL hLb
    rwa [show insert b (Ioo a b) = Ioc a b from by
      ext x; simp only [mem_insert_iff, mem_Ioo, mem_Ioc]
      constructor
      · rintro (h | h)
        · subst h; exact ⟨hab, le_rfl⟩
        · exact ⟨h.1, h.2.le⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with h | h
        · left; exact h
        · right; exact ⟨h1, h⟩] at this
  have hg := pD2_reflect h1
  have hset : {x : ℝ | -x ∈ Ioc a b} = Ico (-b) (-a) := by
    ext x; simp only [mem_setOf_eq, mem_Ioc, mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hset] at hg
  have hLg : ApproachesBelow (fun x => f (-x)) (-a) L' := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hL' ε hε
    exact ⟨δ, hδ, fun x h0 h1 => h (-x) (by linarith) (by linarith)⟩
  have h2 := pD2_add_right_end hg (fun x hx => hx.2)
    (fun x hx y hxy hya => ⟨by linarith [hx.1], hya⟩) hLg (by simpa using hLa)
  have h3 := pD2_reflect h2
  have hset2 : {x : ℝ | -x ∈ insert (-a) (Ico (-b) (-a))} = Icc a b := by
    ext x; simp only [mem_setOf_eq, mem_insert_iff, mem_Ico, mem_Icc]
    constructor
    · rintro (h | h)
      · constructor <;> linarith
      · constructor <;> linarith [h.1, h.2]
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with h | h
      · left; rw [h]
      · right; constructor <;> linarith
  rw [hset2] at h3
  simpa using h3

/-! ## Problem 12: weakly convex functions -/

/-- **Problem 12**: `f` is *weakly convex* on `I` if the chord slopes satisfy `≤` instead
of `<` in Definition 2. -/
def WeaklyConvexOnI (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ x, a < x → x < b → (f x - f a) / (x - a) ≤ (f b - f a) / (b - a)

/-- Convex functions are weakly convex. -/
theorem pD2_weak_of_convex {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) :
    WeaklyConvexOnI f I := fun a ha b hb x h1 h2 => (hf a ha b hb x h1 h2).le

/-- Weak convexity in multiplied-out form. -/
theorem pD2_wmul {f : ℝ → ℝ} {I : Set ℝ} (hf : WeaklyConvexOnI f I) {u v w : ℝ} (hu : u ∈ I)
    (hw : w ∈ I) (huv : u < v) (hvw : v < w) :
    (f v - f u) * (w - u) ≤ (f w - f u) * (v - u) := by
  have h := hf u hu w hw v huv hvw
  rwa [div_le_div_iff₀ (by linarith) (by linarith)] at h

/-- Weak convexity from the multiplied-out form. -/
theorem pD2_of_wmul {f : ℝ → ℝ} {I : Set ℝ}
    (h : ∀ u ∈ I, ∀ w ∈ I, ∀ v, u < v → v < w → (f v - f u) * (w - u) ≤ (f w - f u) * (v - u)) :
    WeaklyConvexOnI f I := by
  intro a ha b hb x h1 h2
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  exact h a ha b hb x h1 h2

/-- The weak version of `chord_right`. -/
theorem pD2_wchord_right {f : ℝ → ℝ} {I : Set ℝ} (hf : WeaklyConvexOnI f I) {u v w : ℝ}
    (hu : u ∈ I) (hw : w ∈ I) (huv : u < v) (hvw : v < w) :
    (f w - f u) / (w - u) ≤ (f w - f v) / (w - v) := by
  have h := pD2_wmul hf hu hw huv hvw
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [h]

/-- **Problem 12(a)**: a weakly convex function is convex if and only if its graph contains
no straight line segment, i.e. there are no `a < b` in the interval with `f` agreeing on
`[a, b]` with the line through `(a, f(a))` and `(b, f(b))`. -/
theorem problem12_a {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hw : WeaklyConvexOnI f I) :
    ConvexOnI f I ↔ ¬ ∃ a ∈ I, ∃ b ∈ I, a < b ∧
      ∀ x ∈ Icc a b, f x = f a + (f b - f a) / (b - a) * (x - a) := by
  constructor
  · rintro hf ⟨a, ha, b, hb, hab, hlin⟩
    have := pD2_smul hf ha hb (show a < (a + b) / 2 by linarith) (by linarith)
    rw [hlin ((a + b) / 2) ⟨by linarith, by linarith⟩] at this
    have hba : b - a ≠ 0 := by linarith
    rw [show (f a + (f b - f a) / (b - a) * ((a + b) / 2 - a) - f a) * (b - a) =
      (f b - f a) * ((a + b) / 2 - a) by field_simp; ring] at this
    exact lt_irrefl _ this
  · intro hno a ha b hb x hax hxb
    by_contra hle
    push_neg at hle
    apply hno
    have hW := hw a ha b hb x hax hxb
    have hE : (f x - f a) * (b - a) = (f b - f a) * (x - a) := by
      have heq : (f x - f a) / (x - a) = (f b - f a) / (b - a) := le_antisymm hW hle
      rw [div_eq_div_iff (by linarith) (by linarith)] at heq
      linarith
    refine ⟨a, ha, b, hb, lt_trans hax hxb, fun y hy => ?_⟩
    have hba : b - a ≠ 0 := by linarith
    suffices hG : (f y - f a) * (b - a) = (f b - f a) * (y - a) by
      field_simp; linarith
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; ring
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · subst h'; ring
    have hyI : y ∈ I := hI.out ha hb ⟨hy.1, hy.2⟩
    have hW1 := pD2_wmul hw ha hb h h'
    apply le_antisymm hW1
    rcases lt_trichotomy y x with hyx | hyx | hyx
    · have hW2 := pD2_wmul hw hyI hb hyx hxb
      have key : ((f y - f a) * (b - a) - (f b - f a) * (y - a)) * (b - x) =
          ((f b - f y) * (x - y) - (f x - f y) * (b - y)) * (b - a) +
            (b - y) * ((f x - f a) * (b - a) - (f b - f a) * (x - a)) := by ring
      rw [hE, sub_self, mul_zero, add_zero] at key
      have : 0 ≤ ((f y - f a) * (b - a) - (f b - f a) * (y - a)) * (b - x) := by
        rw [key]; exact mul_nonneg (by linarith) (by linarith)
      nlinarith
    · subst hyx; exact hE.ge
    · have hW3 := pD2_wmul hw ha hyI hax hyx
      have key : ((f y - f a) * (b - a) - (f b - f a) * (y - a)) * (x - a) =
          (b - a) * ((f y - f a) * (x - a) - (f x - f a) * (y - a)) +
            (y - a) * ((f x - f a) * (b - a) - (f b - f a) * (x - a)) := by ring
      rw [hE, sub_self, mul_zero, add_zero] at key
      have : 0 ≤ ((f y - f a) * (b - a) - (f b - f a) * (y - a)) * (x - a) := by
        rw [key]; exact mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- **Problem 12(b)**, Problem 4 for weak convexity: `f` is weakly convex iff
`f(tx + (1 − t)y) ≤ t f(x) + (1 − t) f(y)` for all `x, y` in the interval and `t ∈ [0, 1]`. -/
theorem problem12_b_t {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    WeaklyConvexOnI f I ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ t, 0 ≤ t → t ≤ 1 →
      f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y := by
  constructor
  · intro hf x hx y hy t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]; simp
    rcases eq_or_lt_of_le ht1 with h' | h'
    · rw [h']; simp
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have hz1 : x < t * x + (1 - t) * y := by nlinarith
      have hz2 : t * x + (1 - t) * y < y := by nlinarith
      have := pD2_wmul hf hx hy hz1 hz2
      rw [show t * x + (1 - t) * y - x = (1 - t) * (y - x) by ring] at this
      by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_right hc (show 0 < y - x by linarith)]
    · subst hxy
      rw [show t * x + (1 - t) * x = x by ring]; linarith
    · have hz1 : y < t * x + (1 - t) * y := by nlinarith
      have hz2 : t * x + (1 - t) * y < x := by nlinarith
      have := pD2_wmul hf hy hx hz1 hz2
      rw [show t * x + (1 - t) * y - y = t * (x - y) by ring] at this
      by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_right hc (show 0 < x - y by linarith)]
  · intro h
    refine pD2_of_wmul (fun a ha b hb x hax hxb => ?_)
    have hba : 0 < b - a := by linarith
    set t := (b - x) / (b - a) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hba.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hba]; linarith
    have hx : t * a + (1 - t) * b = x := by rw [ht]; field_simp; ring
    have hxa : x - a = (1 - t) * (b - a) := by rw [ht]; field_simp; ring
    have := h a ha b hb t ht0 ht1
    rw [hx] at this
    rw [hxa]
    nlinarith [mul_le_mul_of_nonneg_right (show f x - f a ≤ (1 - t) * (f b - f a) by linarith)
      hba.le]

/-- **Problem 12(b)**, Theorem 1 for weak convexity: the graph lies on or above each
tangent line. -/
theorem problem12_b_thm1 {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hw : WeaklyConvexOnI f I) {a d : ℝ} (ha : a ∈ I) (hd : HasDerivAtPoint f a d) {x : ℝ}
    (hx : x ∈ I) : d * (x - a) + f a ≤ f x := by
  obtain ⟨hA, hB⟩ := Chapter05.problem29.mp hd
  rcases lt_trichotomy x a with h | h | h
  · have hle : (f a - f x) / (a - x) ≤ d := by
      refine pD2_below_ge (show 0 < a - x by linarith) hB (fun k hk0 hk1 => ?_)
      show _ ≤ (f (a + k) - f a) / k
      rw [pD2_quot_left]
      exact pD2_wchord_right hw hx ha (by linarith) (by linarith)
    rw [div_le_iff₀ (by linarith)] at hle
    linarith
  · rw [h]; simp
  · have hle : d ≤ (f x - f a) / (x - a) := by
      refine pD2_above_le (show 0 < x - a by linarith) hA (fun k hk0 hk1 => ?_)
      have := hw a ha x hx (a + k) (by linarith) (by linarith)
      rw [show a + k - a = k by ring] at this
      exact this
    rw [le_div_iff₀ (by linarith)] at hle
    linarith

/-- **Problem 12(b)**, Theorem 1 (second part) for weak convexity: `f'` is nondecreasing. -/
theorem problem12_b_thm1_deriv {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hw : WeaklyConvexOnI f I) {a b da db : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hda : HasDerivAtPoint f a da) (hdb : HasDerivAtPoint f b db) : da ≤ db := by
  have h1 := problem12_b_thm1 hI hw ha hda hb
  have h2 := problem12_b_thm1 hI hw hb hdb ha
  rcases eq_or_lt_of_le hab with h | h
  · subst h; exact le_of_eq (deriv_unique hda hdb)
  · nlinarith

/-- **Problem 12(b)**, Theorem 2 for weak convexity: if `f'` is nondecreasing, `f` is
weakly convex (two applications of the Mean Value Theorem). -/
theorem problem12_b_thm2 {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hmono : MonotoneOn f' I) :
    WeaklyConvexOnI f I := by
  refine pD2_of_wmul (fun a ha b hb x hax hxb => ?_)
  have hsub : Icc a b ⊆ I := hI.out ha hb
  obtain ⟨ξ₁, hξ₁, h1⟩ := mvt_of_deriv_Icc hax
    (fun t ht => hd t (hsub ⟨ht.1, le_trans ht.2 hxb.le⟩))
  obtain ⟨ξ₂, hξ₂, h2⟩ := mvt_of_deriv_Icc hxb
    (fun t ht => hd t (hsub ⟨le_trans hax.le ht.1, ht.2⟩))
  have hle : f' ξ₁ ≤ f' ξ₂ := hmono (hsub ⟨hξ₁.1.le, by linarith [hξ₁.2]⟩)
    (hsub ⟨by linarith [hξ₂.1], hξ₂.2.le⟩) (by linarith [hξ₁.2, hξ₂.1])
  have hfb : f b - f a = f' ξ₁ * (x - a) + f' ξ₂ * (b - x) := by linarith
  rw [h1, hfb]
  nlinarith [mul_le_mul_of_nonneg_right hle
    (mul_nonneg (show 0 ≤ x - a by linarith) (show 0 ≤ b - x by linarith))]

/-- **Problem 12(b)**, Theorem 3 for weak convexity: if the graph lies on or above each
tangent line, `f` is weakly convex. -/
theorem problem12_b_thm3 {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x))
    (habove : ∀ a ∈ I, ∀ x ∈ I, f' a * (x - a) + f a ≤ f x) : WeaklyConvexOnI f I := by
  refine problem12_b_thm2 hI hd (fun a ha b hb hab => ?_)
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  have h1 := habove a ha b hb
  have h2 := habove b hb a ha
  by_contra hc
  push_neg at hc
  nlinarith [mul_lt_mul_of_pos_right hc (sub_pos.2 h)]

/-- **Problem 12(b)**: for a differentiable function, weak convexity is equivalent to `f'`
being nondecreasing (Theorems 1 and 2 together). -/
theorem problem12_b_iff {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) :
    WeaklyConvexOnI f I ↔ MonotoneOn f' I :=
  ⟨fun hw a ha b hb hab => problem12_b_thm1_deriv hI hw ha hb hab (hd a ha) (hd b hb),
    problem12_b_thm2 hI hd⟩

/-! ## Problem 13 -/

/-- The set `A_f` of points on or above the graph of `f` (over the interval `I`). -/
def pD2_epi (f : ℝ → ℝ) (I : Set ℝ) : Set (ℝ × ℝ) := {P | P.1 ∈ I ∧ f P.1 ≤ P.2}

/-- **Problem 13**: the set of points on or above the graph of `f` is convex (it contains
the segment joining any two of its points) if and only if `f` is weakly convex. -/
theorem problem13 {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    (∀ P ∈ pD2_epi f I, ∀ Q ∈ pD2_epi f I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (t * P.1 + (1 - t) * Q.1, t * P.2 + (1 - t) * Q.2) ∈ pD2_epi f I) ↔
      WeaklyConvexOnI f I := by
  rw [problem12_b_t hI]
  constructor
  · intro h x hx y hy t ht0 ht1
    exact (h (x, f x) ⟨hx, le_rfl⟩ (y, f y) ⟨hy, le_rfl⟩ t ht0 ht1).2
  · rintro h ⟨x, u⟩ ⟨hx, hxu⟩ ⟨y, v⟩ ⟨hy, hyv⟩ t ht0 ht1
    refine ⟨seg_mem hI hx hy ht0 ht1, ?_⟩
    have := h x hx y hy t ht0 ht1
    show f (t * x + (1 - t) * y) ≤ t * u + (1 - t) * v
    nlinarith [mul_le_mul_of_nonneg_left hxu ht0,
      mul_le_mul_of_nonneg_left hyv (show 0 ≤ 1 - t by linarith)]

/-- Problem 13 in Mathlib's language of convex sets. -/
theorem problem13_convex {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    Convex ℝ (pD2_epi f I) ↔ WeaklyConvexOnI f I := by
  rw [← problem13 hI]
  constructor
  · intro h P hP Q hQ t ht0 ht1
    have := h hP hQ ht0 (show 0 ≤ 1 - t by linarith) (by ring)
    have e : t • P + (1 - t) • Q = (t * P.1 + (1 - t) * Q.1, t * P.2 + (1 - t) * Q.2) := by
      ext <;> simp
    rwa [e] at this
  · intro h P hP Q hQ s t hs ht hst
    have := h P hP Q hQ s hs (by linarith)
    rw [show 1 - s = t by linarith] at this
    have e : s • P + t • Q = (s * P.1 + t * Q.1, s * P.2 + t * Q.2) := by
      ext <;> simp
    rwa [e]

end TheoryProblems

end Appendix
end Chapter11
end Spivak
