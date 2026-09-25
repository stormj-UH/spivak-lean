/-
# Spivak, *Calculus*, Appendix to Chapter 11: Convexity and Concavity

Spivak's convexity is *strict*: the chord lies strictly above the graph.  An
interval is a set `I` with `I.OrdConnected` (it contains everything between two
of its points).  The "path" lemmas at the end of the tools section are the
device behind Theorem 4, and are reused for Theorem 2 of Chapter 12.
-/
import SpivakCalculus.Chapter11Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11
namespace Appendix

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Definitions -/

/-- **Definition 1**: on `I`, every chord lies above the graph. -/
def ChordsAbove (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ x, a < x → x < b → f x < (f b - f a) / (b - a) * (x - a) + f a

/-- **Definition 2**: `f` is convex on `I`. -/
def ConvexOnI (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ x, a < x → x < b → (f x - f a) / (x - a) < (f b - f a) / (b - a)

/-- `f` is concave on `I`. -/
def ConcaveOnI (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ x, a < x → x < b → (f b - f a) / (b - a) < (f x - f a) / (x - a)

/-- The two definitions agree. -/
theorem def1_iff_def2 {f : ℝ → ℝ} {I : Set ℝ} : ChordsAbove f I ↔ ConvexOnI f I := by
  constructor
  · intro h a ha b hb x hax hxb
    have := h a ha b hb x hax hxb
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · intro h a ha b hb x hax hxb
    have := h a ha b hb x hax hxb
    rw [div_lt_iff₀ (by linarith)] at this
    linarith

/-- The concave functions are the negatives of the convex ones. -/
theorem concave_iff_neg_convex {f : ℝ → ℝ} {I : Set ℝ} :
    ConcaveOnI f I ↔ ConvexOnI (fun x => -f x) I := by
  constructor
  · intro h a ha b hb x hax hxb
    have := h a ha b hb x hax hxb
    show (-f x - -f a) / (x - a) < (-f b - -f a) / (b - a)
    rw [show (-f x - -f a) / (x - a) = -((f x - f a) / (x - a)) by ring,
      show (-f b - -f a) / (b - a) = -((f b - f a) / (b - a)) by ring]
    linarith
  · intro h a ha b hb x hax hxb
    have : (-f x - -f a) / (x - a) < (-f b - -f a) / (b - a) := h a ha b hb x hax hxb
    rw [show (-f x - -f a) / (x - a) = -((f x - f a) / (x - a)) by ring,
      show (-f b - -f a) / (b - a) = -((f b - f a) / (b - a)) by ring] at this
    linarith

/-! ## Tools -/

/-- For `u < v < w`, the chord from `u` to `w` is less steep than the one from
`v` to `w` (the other half of the three-chord picture). -/
theorem chord_right {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOnI f I) {u v w : ℝ} (hu : u ∈ I)
    (hw : w ∈ I) (huv : u < v) (hvw : v < w) :
    (f w - f u) / (w - u) < (f w - f v) / (w - v) := by
  have h := hf u hu w hw v huv hvw
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

/-- `t x + (1 − t) y` lies in any interval containing `x` and `y`. -/
theorem seg_mem {I : Set ℝ} (hI : I.OrdConnected) {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * x + (1 - t) * y ∈ I := by
  rcases le_total x y with h | h
  · exact hI.out hx hy ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)]⟩
  · exact hI.out hy hx ⟨by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]⟩

/-- A differentiable function whose derivative is positive on an interval is
increasing there. -/
theorem strictMonoOn_of_deriv_pos {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hpos : ∀ x ∈ I, 0 < f' x) : StrictMonoOn f I := by
  intro u hu v hv huv
  obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc huv (fun t ht => hd t (hI.out hu hv ht))
  have := mul_pos (hpos ξ (hI.out hu hv ⟨hξ.1.le, hξ.2.le⟩)) (sub_pos.mpr huv)
  linarith

/-- `s` clamped into `[0, 1]`. -/
noncomputable def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  rw [clamp01, min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

/-- The point at time `t` on the segment from `p` to `q`. -/
theorem path_mem {I : Set ℝ} (hI : I.OrdConnected) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (s : ℝ) :
    (1 - clamp01 s) * p + clamp01 s * q ∈ I := by
  have h := seg_mem hI hq hp (clamp01_mem s).1 (clamp01_mem s).2
  rw [show clamp01 s * q + (1 - clamp01 s) * p = (1 - clamp01 s) * p + clamp01 s * q by ring] at h
  exact h

theorem continuousAt_path (p q s : ℝ) :
    ContinuousAt (fun s => (1 - clamp01 s) * p + clamp01 s * q) s :=
  ((continuous_const.sub continuous_clamp01).mul continuous_const
    |>.add (continuous_clamp01.mul continuous_const)).continuousAt

/-- A function continuous at every point of an interval, composed with a path in
that interval, is continuous. -/
theorem continuousAt_comp_path {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hfc : ∀ x ∈ I, ContinuousAt f x) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (s : ℝ) :
    ContinuousAt (fun s => f ((1 - clamp01 s) * p + clamp01 s * q)) s :=
  ContinuousAt.comp (g := f) (hfc _ (path_mem hI hp hq s)) (continuousAt_path p q s)

/-- A function of `t ∈ [0, 1]` that is continuous (after clamping) and never
zero keeps its sign, by the Intermediate Value Theorem. -/
theorem pos_of_path {φ : ℝ → ℝ} (hc : ∀ s, ContinuousAt (fun s => φ (clamp01 s)) s)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, φ t ≠ 0) (h0 : 0 < φ 0) : 0 < φ 1 := by
  by_contra h
  push_neg at h
  have h1 : φ 1 < 0 := lt_of_le_of_ne h (hne 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨t, ht, hψ⟩ := Chapter07.theorem5 (f := fun s => φ (clamp01 s)) (c := 0) zero_lt_one
    (fun s _ => Bridge.of_continuousAt (hc s))
    ⟨by rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; exact h1,
      by rw [clamp01_of_mem ⟨le_rfl, zero_le_one⟩]; exact h0⟩
  rw [clamp01_of_mem ⟨ht.1.le, ht.2.le⟩] at hψ
  exact hne t ⟨ht.1.le, ht.2.le⟩ hψ

/-! ## Theorem 1: a convex function lies above its tangent lines -/

/-- The chords to the right of `a` are steeper than the tangent at `a`. -/
theorem deriv_lt_chord_right {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {a d : ℝ} (ha : a ∈ I) (hd : HasDerivAtPoint f a d) {y : ℝ} (hy : y ∈ I) (hay : a < y) :
    d < (f y - f a) / (y - a) := by
  have ham : a < (a + y) / 2 := by linarith
  have hmy : (a + y) / 2 < y := by linarith
  have hmI : (a + y) / 2 ∈ I := hI.out ha hy ⟨ham.le, hmy.le⟩
  have h1 := hf a ha y hy _ ham hmy
  suffices d ≤ (f ((a + y) / 2) - f a) / ((a + y) / 2 - a) by linarith
  -- the chord slopes decrease as `h → 0⁺`, so their limit `d` is below each of them
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ, hδ, hq⟩ := hd (d - (f ((a + y) / 2) - f a) / ((a + y) / 2 - a)) (by linarith)
  have ht0 : 0 < min (δ / 2) (((a + y) / 2 - a) / 2) := lt_min (by linarith) (by linarith)
  set t := min (δ / 2) (((a + y) / 2 - a) / 2) with ht
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htm : a + t < (a + y) / 2 := by
    have := min_le_right (δ / 2) (((a + y) / 2 - a) / 2); linarith
  have q : |(f (a + t) - f a) / t - d| < d - (f ((a + y) / 2) - f a) / ((a + y) / 2 - a) :=
    hq t (by rw [sub_zero, abs_of_pos ht0]; exact ht0) (by rw [sub_zero, abs_of_pos ht0]; exact htδ)
  have h2 := hf a ha _ hmI (a + t) (by linarith) htm
  rw [show a + t - a = t by ring] at h2
  linarith [(abs_lt.mp q).1]

/-- ... and the chords to the left of `a` are less steep. -/
theorem chord_left_lt_deriv {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {a d : ℝ} (ha : a ∈ I) (hd : HasDerivAtPoint f a d) {y : ℝ} (hy : y ∈ I) (hya : y < a) :
    (f a - f y) / (a - y) < d := by
  have hym : y < (y + a) / 2 := by linarith
  have hma : (y + a) / 2 < a := by linarith
  have hmI : (y + a) / 2 ∈ I := hI.out hy ha ⟨hym.le, hma.le⟩
  have h1 := chord_right hf hy ha hym hma
  suffices (f a - f ((y + a) / 2)) / (a - (y + a) / 2) ≤ d by linarith
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ, hδ, hq⟩ := hd ((f a - f ((y + a) / 2)) / (a - (y + a) / 2) - d) (by linarith)
  have ht0 : 0 < min (δ / 2) ((a - (y + a) / 2) / 2) := lt_min (by linarith) (by linarith)
  set t := min (δ / 2) ((a - (y + a) / 2) / 2) with ht
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htm : (y + a) / 2 < a + -t := by
    have := min_le_right (δ / 2) ((a - (y + a) / 2) / 2); linarith
  have q : |(f (a + -t) - f a) / -t - d| < (f a - f ((y + a) / 2)) / (a - (y + a) / 2) - d :=
    hq (-t) (by rw [sub_zero, abs_neg, abs_of_pos ht0]; exact ht0)
      (by rw [sub_zero, abs_neg, abs_of_pos ht0]; exact htδ)
  rw [show (f (a + -t) - f a) / -t = (f a - f (a + -t)) / (a - (a + -t)) by
    rw [show a - (a + -t) = t by ring, div_neg, ← neg_div, neg_sub]] at q
  have h2 := chord_right hf hmI ha htm (by linarith)
  linarith [(abs_lt.mp q).2]

/-- **Theorem 1**, first part: the graph lies above the tangent line at `a`,
except at `a` itself. -/
theorem theorem1 {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {a d : ℝ} (ha : a ∈ I) (hd : HasDerivAtPoint f a d) {x : ℝ} (hx : x ∈ I) (hxa : x ≠ a) :
    d * (x - a) + f a < f x := by
  rcases lt_or_gt_of_ne hxa with h | h
  · have := chord_left_lt_deriv hI hf ha hd hx h
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  · have := deriv_lt_chord_right hI hf ha hd hx h
    rw [lt_div_iff₀ (by linarith)] at this
    linarith

/-- **Theorem 1**, second part: `f'` is increasing. -/
theorem theorem1_deriv {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {a b da db : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (hda : HasDerivAtPoint f a da)
    (hdb : HasDerivAtPoint f b db) : da < db :=
  lt_trans (deriv_lt_chord_right hI hf ha hda hb hab) (chord_left_lt_deriv hI hf hb hdb ha hab)

/-! ## The Lemma, and Theorems 2 and 3 -/

/-- **Lemma**: if `f'` is increasing, the graph lies below any horizontal chord.
(Proved with two applications of the Mean Value Theorem, one on each side of
`x`, rather than through the maximum as Spivak does.) -/
theorem lemma_horizontal {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hinc : StrictMonoOn f' I) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) (heq : f a = f b) {x : ℝ} (hx : x ∈ Ioo a b) :
    f x < f a := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  obtain ⟨ξ₁, hξ₁, h1⟩ := mvt_of_deriv_Icc hx.1
    (fun t ht => hd t (hsub ⟨ht.1, le_trans ht.2 hx.2.le⟩))
  obtain ⟨ξ₂, hξ₂, h2⟩ := mvt_of_deriv_Icc hx.2
    (fun t ht => hd t (hsub ⟨le_trans hx.1.le ht.1, ht.2⟩))
  have hlt : f' ξ₁ < f' ξ₂ := hinc (hsub ⟨hξ₁.1.le, by linarith [hξ₁.2, hx.2]⟩)
    (hsub ⟨by linarith [hx.1, hξ₂.1], hξ₂.2.le⟩) (by linarith [hξ₁.2, hξ₂.1])
  by_contra hge
  push_neg at hge
  have hp : 0 ≤ f' ξ₁ := by
    by_contra hn
    push_neg at hn
    have := mul_neg_of_neg_of_pos hn (sub_pos.mpr hx.1)
    linarith
  have hn : f' ξ₂ ≤ 0 := by
    by_contra hp'
    push_neg at hp'
    have := mul_pos hp' (sub_pos.mpr hx.2)
    linarith
  linarith

/-- **Theorem 2**: if `f'` is increasing, then `f` is convex. -/
theorem theorem2 {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hinc : StrictMonoOn f' I) : ConvexOnI f I := by
  intro a ha b hb x hax hxb
  have hba : b - a ≠ 0 := by linarith
  set s := (f b - f a) / (b - a) with hs
  -- `g(x) = f(x) − s(x − a)` has an increasing derivative and `g(a) = g(b)`
  have hg : ∀ y ∈ I, HasDerivAtPoint (fun t => f t - s * (t - a)) y (f' y - s) := fun y hy => by
    simpa using sub_deriv (hd y hy)
      (Chapter10.theorem5 s (sub_deriv (Chapter10.theorem2 y) (Chapter10.theorem1 a y)))
  have hginc : StrictMonoOn (fun y => f' y - s) I := fun u hu v hv huv => by
    show f' u - s < f' v - s
    linarith [hinc hu hv huv]
  have heq : f a - s * (a - a) = f b - s * (b - a) := by
    rw [sub_self, mul_zero, sub_zero, hs, div_mul_cancel₀ _ hba]; ring
  have := lemma_horizontal hI hg hginc ha hb (lt_trans hax hxb) heq ⟨hax, hxb⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Theorem 3**: if the graph lies above each tangent line (except at the point
of contact), then `f` is convex. -/
theorem theorem3 {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x))
    (habove : ∀ a ∈ I, ∀ x ∈ I, x ≠ a → f' a * (x - a) + f a < f x) : ConvexOnI f I := by
  refine theorem2 hI hd (fun a ha b hb hab => ?_)
  have h1 := habove a ha b hb (ne_of_gt hab)
  have h2 := habove b hb a ha (ne_of_lt hab)
  by_contra h
  push_neg at h
  have := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab.le)
  nlinarith

/-! ## Spivak's example: `f(x) = 1/(1 + x²)` -/

theorem example_deriv (x : ℝ) :
    HasDerivAtPoint (fun x => 1 / (1 + x ^ 2)) x (-(2 * x) / (1 + x ^ 2) ^ 2) := by
  have hg : HasDerivAtPoint (fun x : ℝ => 1 + x ^ 2) x (2 * x) := by
    simpa using Chapter10.theorem3 (hasDeriv_const 1 x) (hasDeriv_sq x)
  exact Chapter10.theorem7 hg (by positivity)

theorem example_deriv2 (x : ℝ) :
    HasDerivAtPoint (fun x => -(2 * x) / (1 + x ^ 2) ^ 2) x (2 * (3 * x ^ 2 - 1) / (1 + x ^ 2) ^ 3) := by
  have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) x :=
    (((hasDerivAt_id' x).const_mul 2).neg).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_add 1).fun_pow 2
    exact this.congr_deriv (by push_cast; ring)
  have h3 := h1.div h2 (by positivity)
  exact Bridge.of_hasDerivAt (h3.congr_deriv (by field_simp; ring))

/-- `1/(1 + x²)` is convex on `(1/√3, ∞)` ... -/
theorem example_convex : ConvexOnI (fun x => 1 / (1 + x ^ 2)) (Ioi (1 / √3)) := by
  refine theorem2 ordConnected_Ioi (fun x _ => example_deriv x) ?_
  refine strictMonoOn_of_deriv_pos ordConnected_Ioi (fun x _ => example_deriv2 x) (fun x hx => ?_)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx' : 1 / √3 < x := hx
  have hs : 0 < √3 := by positivity
  rw [div_lt_iff₀ hs] at hx'
  have : 1 < 3 * x ^ 2 := by nlinarith
  positivity

/-- ... and concave on `(−1/√3, 1/√3)`. -/
theorem example_concave : ConcaveOnI (fun x => 1 / (1 + x ^ 2)) (Ioo (-(1 / √3)) (1 / √3)) := by
  rw [concave_iff_neg_convex]
  refine theorem2 ordConnected_Ioo (fun x _ => neg_deriv (example_deriv x)) ?_
  refine strictMonoOn_of_deriv_pos ordConnected_Ioo (fun x _ => neg_deriv (example_deriv2 x))
    (fun x hx => ?_)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have h1 : -(1 / √3) < x := hx.1
  have h2 : x < 1 / √3 := hx.2
  have hsx : √3 * x < 1 := by rwa [lt_div_iff₀ hs, mul_comm] at h2
  have hsx' : -1 < √3 * x := by
    rw [neg_lt, lt_div_iff₀ hs] at h1; linarith
  have : 3 * x ^ 2 < 1 := by nlinarith
  have hd : 0 < (1 + x ^ 2) ^ 3 := by positivity
  show 0 < -(2 * (3 * x ^ 2 - 1) / (1 + x ^ 2) ^ 3)
  rw [neg_div', lt_div_iff₀ hd]
  linarith

/-! ## Theorem 4: meeting each tangent line once forces convex or concave -/

theorem theorem4 {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x))
    (honce : ∀ a ∈ I, ∀ x ∈ I, x ≠ a → f x ≠ f' a * (x - a) + f a) :
    ConvexOnI f I ∨ ConcaveOnI f I := by
  -- (1) no straight line meets the graph in three points
  have hno3 : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a < b → b < c →
      (f b - f a) / (b - a) ≠ (f c - f a) / (c - a) := by
    intro a ha b hb c hc hab hbc heq
    have hsub : Icc b c ⊆ I := hI.out hb hc
    have hgd : ∀ x ∈ Icc b c, HasDerivAtPoint (fun x => (f x - f a) / (x - a)) x
        (((x - a) * f' x - (f x - f a) * 1) / (x - a) ^ 2) := by
      intro x hx
      have h1 : HasDerivAtPoint (fun x => f x - f a) x (f' x) := by
        simpa using sub_deriv (hd x (hsub hx)) (hasDeriv_const (f a) x)
      have h2 : HasDerivAtPoint (fun x => x - a) x 1 := by
        simpa using sub_deriv (Chapter10.theorem2 x) (Chapter10.theorem1 a x)
      exact Chapter10.theorem8 h1 h2 (by linarith [hx.1])
    obtain ⟨x, hx, hx0⟩ := Chapter11.theorem3 hbc
      (fun y hy => Chapter09.theorem1 ⟨_, hgd y hy⟩) (fun y hy => hgd y ⟨hy.1.le, hy.2.le⟩) heq
    have hxa : x - a ≠ 0 := by linarith [hx.1]
    have h0 : ((x - a) * f' x - (f x - f a) * 1) / (x - a) ^ 2 = 0 := hx0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · -- the tangent line at `x` passes through `(a, f(a))`
      exact honce x (hsub ⟨hx.1.le, hx.2.le⟩) a ha (by linarith [hx.1]) (by linarith)
    · exact hxa (pow_eq_zero_iff two_ne_zero |>.mp h0)
  -- (2) so the sign of `G(u, v, w) = slope(u, v) − slope(u, w)` is the same for
  -- every ordered triple: move one triple to the other along straight lines
  set G : ℝ → ℝ → ℝ → ℝ := fun u v w => (f v - f u) / (v - u) - (f w - f u) / (w - u) with hG
  have hfc : ∀ x ∈ I, ContinuousAt f x := fun x hx => Bridge.to_continuousAt
    (Chapter09.theorem1 ⟨_, hd x hx⟩)
  have hsame : ∀ a₀ ∈ I, ∀ b₀ ∈ I, ∀ c₀ ∈ I, ∀ a₁ ∈ I, ∀ b₁ ∈ I, ∀ c₁ ∈ I,
      a₀ < b₀ → b₀ < c₀ → a₁ < b₁ → b₁ < c₁ → G a₀ b₀ c₀ < 0 → G a₁ b₁ c₁ < 0 := by
    intro a₀ ha₀ b₀ hb₀ c₀ hc₀ a₁ ha₁ b₁ hb₁ c₁ hc₁ h01 h02 h11 h12 hneg
    set P : ℝ → ℝ → ℝ → ℝ := fun p q t => (1 - t) * p + t * q
    have hord : ∀ t ∈ Icc (0:ℝ) 1, ∀ p₀ q₀ p₁ q₁ : ℝ, p₀ < q₀ → p₁ < q₁ →
        (1 - t) * p₀ + t * p₁ < (1 - t) * q₀ + t * q₁ := by
      intro t ht p₀ q₀ p₁ q₁ h0 h1
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.le), mul_pos h (sub_pos.mpr h1)]
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ I, ∀ q ∈ I, (1 - t) * p + t * q ∈ I := by
      intro t ht p hp q hq
      have := seg_mem hI hq hp ht.1 ht.2
      rw [show t * q + (1 - t) * p = (1 - t) * p + t * q by ring] at this
      exact this
    set φ : ℝ → ℝ := fun t => -G ((1 - t) * a₀ + t * a₁) ((1 - t) * b₀ + t * b₁)
      ((1 - t) * c₀ + t * c₁) with hφ
    have hφne : ∀ t ∈ Icc (0:ℝ) 1, φ t ≠ 0 := by
      intro t ht h
      have hab := hord t ht _ _ _ _ h01 h11
      have hbc := hord t ht _ _ _ _ h02 h12
      apply hno3 _ (hmem t ht _ ha₀ _ ha₁) _ (hmem t ht _ hb₀ _ hb₁) _ (hmem t ht _ hc₀ _ hc₁)
        hab hbc
      simp only [hφ, hG, neg_eq_zero, sub_eq_zero] at h
      exact h
    have hφc : ∀ s, ContinuousAt (fun s => φ (clamp01 s)) s := by
      intro s
      have hA := continuousAt_comp_path hI hfc ha₀ ha₁ s
      have hB := continuousAt_comp_path hI hfc hb₀ hb₁ s
      have hC := continuousAt_comp_path hI hfc hc₀ hc₁ s
      have pA := continuousAt_path a₀ a₁ s
      have pB := continuousAt_path b₀ b₁ s
      have pC := continuousAt_path c₀ c₁ s
      have hAB := hord _ (clamp01_mem s) _ _ _ _ h01 h11
      have hBC := hord _ (clamp01_mem s) _ _ _ _ h02 h12
      exact (((hB.sub hA).div (pB.sub pA) (by simp only [Pi.sub_apply]; linarith)).sub
        ((hC.sub hA).div (pC.sub pA) (by simp only [Pi.sub_apply]; linarith))).neg
    have e0 : φ 0 = -G a₀ b₀ c₀ := by simp only [hφ]; norm_num
    have e1 : φ 1 = -G a₁ b₁ c₁ := by simp only [hφ]; norm_num
    have h0 : 0 < φ 0 := by rw [e0]; linarith
    have h1 := pos_of_path hφc hφne h0
    rw [e1] at h1
    linarith
  by_cases hex : ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, a < b ∧ b < c ∧ G a b c < 0
  · left
    obtain ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, h01, h02, hneg⟩ := hex
    intro a ha b hb x hax hxb
    have hxI : x ∈ I := hI.out ha hb ⟨hax.le, hxb.le⟩
    have := hsame a₀ ha₀ b₀ hb₀ c₀ hc₀ a ha x hxI b hb h01 h02 hax hxb hneg
    simp only [hG] at this
    linarith
  · right
    push_neg at hex
    intro a ha b hb x hax hxb
    have hxI : x ∈ I := hI.out ha hb ⟨hax.le, hxb.le⟩
    have h1 := hex a ha x hxI b hb hax hxb
    have h2 := hno3 a ha x hxI b hb hax hxb
    simp only [hG] at h1
    exact lt_of_le_of_ne (by linarith) (Ne.symm h2)

/-! ## Problems -/

/-- Problem 4: convexity as `f(tx + (1−t)y) < t f(x) + (1−t) f(y)`. -/
theorem problem4 {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    ConvexOnI f I ↔ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ t, 0 < t → t < 1 →
      f (t * x + (1 - t) * y) < t * f x + (1 - t) * f y := by
  constructor
  · intro hf x hx y hy hxy t ht0 ht1
    rcases lt_or_gt_of_ne hxy with h | h
    · have hz1 : x < t * x + (1 - t) * y := by nlinarith
      have hz2 : t * x + (1 - t) * y < y := by nlinarith
      have := hf x hx y hy _ hz1 hz2
      rw [div_lt_div_iff₀ (by linarith) (by linarith),
        show t * x + (1 - t) * y - x = (1 - t) * (y - x) by ring] at this
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ y - x by linarith)]
    · have hz1 : y < t * x + (1 - t) * y := by nlinarith
      have hz2 : t * x + (1 - t) * y < x := by nlinarith
      have := hf y hy x hx _ hz1 hz2
      rw [div_lt_div_iff₀ (by linarith) (by linarith),
        show t * x + (1 - t) * y - y = t * (x - y) by ring] at this
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ x - y by linarith)]
  · intro h a ha b hb x hax hxb
    have hba : 0 < b - a := by linarith
    set t := (b - x) / (b - a) with ht
    have ht0 : 0 < t := div_pos (by linarith) hba
    have ht1 : t < 1 := by rw [ht, div_lt_one hba]; linarith
    have hx : t * a + (1 - t) * b = x := by rw [ht]; field_simp; ring
    have hxa : x - a = (1 - t) * (b - a) := by rw [ht]; field_simp; ring
    have := h a ha b hb (ne_of_lt (lt_trans hax hxb)) t ht0 ht1
    rw [hx] at this
    rw [div_lt_div_iff₀ (by linarith) hba, hxa]
    nlinarith [mul_lt_mul_of_pos_right (show f x - f a < (1 - t) * (f b - f a) by linarith) hba]

/-- The weak form of Problem 4, allowing `x = y` and `t ∈ [0, 1]`. -/
theorem convex_weak {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp
  rcases eq_or_lt_of_le h1 with h' | h'
  · rw [h']; simp
  by_cases hxy : x = y
  · rw [hxy, show t * y + (1 - t) * y = y by ring]; linarith
  · exact ((problem4 hI).mp hf x hx y hy hxy t h h').le

/-- Problem 5(a): if `f` and `g` are convex and `f` is increasing, `f ∘ g` is
convex. -/
theorem problem5_a {f g : ℝ → ℝ} {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hmaps : ∀ x ∈ I, g x ∈ J) (hf : ConvexOnI f J) (hg : ConvexOnI g I)
    (hinc : StrictMonoOn f J) : ConvexOnI (fun x => f (g x)) I := by
  rw [problem4 hI]
  intro x hx y hy hxy t ht0 ht1
  show f (g (t * x + (1 - t) * y)) < t * f (g x) + (1 - t) * f (g y)
  have h1 := (problem4 hI).mp hg x hx y hy hxy t ht0 ht1
  have hz := seg_mem hI hx hy ht0.le ht1.le
  have hw := seg_mem hJ (hmaps x hx) (hmaps y hy) ht0.le ht1.le
  have h2 := hinc (hmaps _ hz) hw h1
  by_cases hgxy : g x = g y
  · rw [hgxy, show t * g y + (1 - t) * g y = g y by ring] at h2
    rw [hgxy]
    linarith
  · have h3 := (problem4 hJ).mp hf (g x) (hmaps x hx) (g y) (hmaps y hy) hgxy t ht0 ht1
    linarith

/-- Problem 5(b): the other composition can fail.  `f(x) = x²` is convex and
increasing on `[0, ∞)`, `g(x) = (x − 1)²` is convex, but `g ∘ f = (x² − 1)²` is
not convex on `[0, ∞)`. -/
theorem problem5_b :
    ConvexOnI (fun x => x ^ 2) (Ici 0) ∧ StrictMonoOn (fun x : ℝ => x ^ 2) (Ici 0) ∧
      ConvexOnI (fun x => (x - 1) ^ 2) univ ∧ ¬ ConvexOnI (fun x => (x ^ 2 - 1) ^ 2) (Ici 0) := by
  have hsq : ∀ x y t : ℝ, x ≠ y → 0 < t → t < 1 →
      (t * x + (1 - t) * y) ^ 2 < t * x ^ 2 + (1 - t) * y ^ 2 := by
    intro x y t hxy ht0 ht1
    have h : 0 < (x - y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hxy)))
    nlinarith [mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) h]
  refine ⟨(problem4 ordConnected_Ici).mpr fun x _ y _ hxy t ht0 ht1 => hsq x y t hxy ht0 ht1,
    fun a ha b hb hab => ?_, (problem4 ordConnected_univ).mpr fun x _ y _ hxy t ht0 ht1 => ?_, ?_⟩
  · have ha' : 0 ≤ a := ha
    exact pow_lt_pow_left₀ hab ha' two_ne_zero
  · show (t * x + (1 - t) * y - 1) ^ 2 < t * (x - 1) ^ 2 + (1 - t) * (y - 1) ^ 2
    have := hsq (x - 1) (y - 1) t (by intro h; exact hxy (by linarith)) ht0 ht1
    rw [show t * (x - 1) + (1 - t) * (y - 1) = t * x + (1 - t) * y - 1 by ring] at this
    exact this
  · intro h
    have := h 0 (by simp) 1 (by simp) (1 / 2) (by norm_num) (by norm_num)
    norm_num at this

/-- Problem 8(a): a convex function is midpoint convex. -/
theorem problem8_a {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) : f ((x + y) / 2) < (f x + f y) / 2 := by
  have := (problem4 hI).mp hf x hx y hy hxy (1 / 2) (by norm_num) (by norm_num)
  rw [show 1 / 2 * x + (1 - 1 / 2) * y = (x + y) / 2 by ring] at this
  linarith

/-- Problem 9: **Jensen's inequality**, together with the fact (parts (a), (b))
that the weighted average stays in the interval.  The weights are positive and
sum to `1`; the proof is Spivak's induction on the number of points. -/
theorem problem9 {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I) :
    ∀ (n : ℕ) (p x : Fin (n + 1) → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, x i ∈ I) →
      (∑ i, p i * x i) ∈ I ∧ f (∑ i, p i * x i) ≤ ∑ i, p i * f (x i) := by
  intro n
  induction n with
  | zero =>
    intro p x hp hs hx
    rw [Fin.sum_univ_castSucc] at hs
    rw [Fin.sum_univ_castSucc (fun i => p i * x i), Fin.sum_univ_castSucc (fun i => p i * f (x i))]
    simp only [Fin.sum_univ_zero, zero_add] at hs ⊢
    rw [hs, one_mul, one_mul]
    exact ⟨hx _, le_rfl⟩
  | succ n ih =>
    intro p x hp hs hx
    rw [Fin.sum_univ_castSucc] at hs
    rw [Fin.sum_univ_castSucc (fun i => p i * x i), Fin.sum_univ_castSucc (fun i => p i * f (x i))]
    set t := ∑ i : Fin (n + 1), p i.castSucc with ht
    have htpos : 0 < t := Finset.sum_pos (fun i _ => hp _) Finset.univ_nonempty
    have htne : t ≠ 0 := htpos.ne'
    have hlast : p (Fin.last (n + 1)) = 1 - t := by linarith
    have ht1 : t < 1 := by linarith [hp (Fin.last (n + 1))]
    obtain ⟨hmem, hle⟩ := ih (fun i => p i.castSucc / t) (fun i => x i.castSucc)
      (fun i => div_pos (hp _) htpos) (by rw [← Finset.sum_div, div_self htne])
      (fun i => hx _)
    have hsum : ∑ i : Fin (n + 1), p i.castSucc * x i.castSucc =
        t * ∑ i : Fin (n + 1), p i.castSucc / t * x i.castSucc := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    have hsumf : ∑ i : Fin (n + 1), p i.castSucc * f (x i.castSucc) =
        t * ∑ i : Fin (n + 1), p i.castSucc / t * f (x i.castSucc) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    rw [hsum, hsumf, hlast]
    constructor
    · exact seg_mem hI hmem (hx _) htpos.le ht1.le
    · have h1 := convex_weak hI hf hmem (hx (Fin.last (n + 1))) htpos.le ht1.le
      nlinarith [mul_le_mul_of_nonneg_left hle htpos.le]

/-- Problem 11(a): a convex function on an open interval is continuous. -/
theorem problem11_a {f : ℝ → ℝ} {p q : ℝ} (hf : ConvexOnI f (Ioo p q)) {a : ℝ}
    (ha : a ∈ Ioo p q) : ContinuousAtPoint f a := by
  have hu : (p + a) / 2 ∈ Ioo p q := ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩
  have hw : (a + q) / 2 ∈ Ioo p q := ⟨by linarith [ha.1, ha.2], by linarith [ha.2]⟩
  have hua : (p + a) / 2 < a := by linarith [ha.1]
  have haw : a < (a + q) / 2 := by linarith [ha.2]
  set u := (p + a) / 2
  set w := (a + q) / 2
  have hmem : ∀ x, u < x → x < w → x ∈ Ioo p q := fun x h1 h2 =>
    ⟨by linarith [hu.1], by linarith [hw.2]⟩
  set L := (f a - f u) / (a - u)
  set R := (f w - f a) / (w - a)
  -- every chord through `a` inside `(u, w)` has slope between `L` and `R`
  have hright : ∀ x, a < x → x < w → L < (f x - f a) / (x - a) ∧ (f x - f a) / (x - a) < R := by
    intro x h1 h2
    have hxI := hmem x (by linarith) h2
    exact ⟨lt_trans (hf u hu x hxI a hua h1) (chord_right hf hu hxI hua h1), hf a ha w hw x h1 h2⟩
  have hleft : ∀ x, u < x → x < a → L < (f a - f x) / (a - x) ∧ (f a - f x) / (a - x) < R := by
    intro x h1 h2
    have hxI := hmem x h1 (by linarith)
    exact ⟨chord_right hf hu ha h1 h2, lt_trans (hf x hxI w hw a h2 haw) (chord_right hf hxI hw h2 haw)⟩
  set M := |L| + |R| + 1
  have hM : 0 < M := by positivity
  have hbound : ∀ s, L < s → s < R → |s| < M := fun s h1 h2 =>
    abs_lt.mpr ⟨by linarith [neg_abs_le L, abs_nonneg R], by linarith [le_abs_self R, abs_nonneg L]⟩
  intro ε hε
  refine ⟨min (min (a - u) (w - a)) (ε / M), lt_min (lt_min (by linarith) (by linarith)) (by positivity),
    fun x hx => ?_⟩
  have hx1 : |x - a| < a - u := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))
  have hx2 : |x - a| < w - a := lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))
  have hx3 : |x - a| < ε / M := lt_of_lt_of_le hx (min_le_right _ _)
  have hxb := abs_lt.mp hx1
  have hxb' := abs_lt.mp hx2
  rcases lt_trichotomy x a with h | h | h
  · obtain ⟨h1, h2⟩ := hleft x (by linarith) h
    have hs := hbound _ h1 h2
    have hax : 0 < a - x := by linarith
    rw [abs_sub_comm, show f a - f x = (f a - f x) / (a - x) * (a - x) by field_simp, abs_mul,
      abs_of_pos hax]
    rw [abs_sub_comm, abs_of_pos hax] at hx3
    calc |(f a - f x) / (a - x)| * (a - x) ≤ M * (a - x) := mul_le_mul_of_nonneg_right hs.le hax.le
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx3 hM
      _ = ε := by field_simp
  · rw [h, sub_self, abs_zero]; exact hε
  · obtain ⟨h1, h2⟩ := hright x h (by linarith)
    have hs := hbound _ h1 h2
    have hxa : 0 < x - a := by linarith
    rw [show f x - f a = (f x - f a) / (x - a) * (x - a) by field_simp, abs_mul, abs_of_pos hxa]
    rw [abs_of_pos hxa] at hx3
    calc |(f x - f a) / (x - a)| * (x - a) ≤ M * (x - a) := mul_le_mul_of_nonneg_right hs.le hxa.le
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hx3 hM
      _ = ε := by field_simp

end Appendix
end Chapter11
end Spivak
