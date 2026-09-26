/-
# Spivak, *Calculus*: problems that depend on figures (second batch)

Earlier formalizations of these problems were written without access to the figures
(guessing a reading, or proving only the general principle).  Here the problems are
formalized as the figures actually show them.

* **Problem 11-16** (Figure 27): the right angle with vertex `(x, 0)` on the horizontal
  diameter of the circle of radius `a`, one side vertical and the other along the diameter
  to the right; `A = √(a² − x²)`, `B = a − x`.  The greatest `A + B` is `(1 + √2)a`, attained
  exactly at `x = −a/√2` (`problem16_fig`).
* **Problem 11-19** (Figure 30, the graph of `f'`): for every `f` whose derivative has the
  sign pattern of the figure, `1` is the only local maximum point and `3` the only local
  minimum point (`problem19_fig`, `problem19_fig_two_four`); the hypotheses are consistent
  (`problem19_fig_example`, with `f' = (x − 1)(x − 3)(x − 2)²(x − 4)²`).
* **Appendix to Chapter 11, Problem 2** (sketch `f` from Figure 30): monotonicity,
  convexity/concavity intervals, *all* inflection points `m₁, 2, m₂, p, 4`, and the local
  extrema, for any `f` whose derivative has the shape of the figure (`problem2_fig`); the
  polynomial above realizes that shape (`problem2_fig_example`).
* **Appendix to Chapter 19, Problem 6** (Figure 14: the region under `y = cos x`,
  `0 ≤ x ≤ π/2`, revolved about the vertical axis): shells give `π² − 2π`
  (`problem6_a_fig`), the horizontal slices are discs of radius `arccos y`
  (`problem6_b_fig_slice`, `problem6_b_fig_slice3`) and discs give the same `π² − 2π`
  (`problem6_b_fig`, `problem6_fig_agree`).
-/
import SpivakCalculus.Chapter19Appendix
import SpivakCalculus.Chapter11AppendixB
import SpivakCalculus.Chapter11ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 16 (Figure 27) -/

/-- **Problem 16** (Figure 27).  The circle has radius `a` and centre the origin; the right
angle has its vertex at `(x, 0)` on the horizontal diameter, one side pointing straight up
and the other running along the diameter to the right.  The vertical side meets the circle
after length `A = √(a² − x²)` and the horizontal side after `B = a − x`.  The greatest
possible `A + B` over `−a ≤ x ≤ a` is `(1 + √2)a`: `x = −a/√2` is a maximum point of
`A + B` on `[−a, a]`, the value there is `(1 + √2)a`, and it is the only maximum point. -/
theorem problem16_fig {a : ℝ} (ha : 0 < a) :
    IsMaxPointOn (fun x => √(a ^ 2 - x ^ 2) + (a - x)) (Icc (-a) a) (-(a / √2)) ∧
    √(a ^ 2 - (-(a / √2)) ^ 2) + (a - -(a / √2)) = (1 + √2) * a ∧
    (∀ x ∈ Icc (-a) a, √(a ^ 2 - x ^ 2) + (a - x) = (1 + √2) * a → x = -(a / √2)) := by
  obtain ⟨hle, hval⟩ := problem16' ha
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  have hval' : √(a ^ 2 - (-(a / √2)) ^ 2) + (a - -(a / √2)) = (1 + √2) * a := by linarith
  have hmem : -(a / √2) ∈ Icc (-a) a := by
    have h1 : a / √2 ≤ a := div_le_self ha.le (by linarith [Real.one_lt_sqrt_two])
    have h0 : 0 ≤ a / √2 := by positivity
    constructor <;> linarith
  refine ⟨⟨hmem, fun y hy => ?_⟩, hval', fun x hx heq => ?_⟩
  · show √(a ^ 2 - y ^ 2) + (a - y) ≤ √(a ^ 2 - (-(a / √2)) ^ 2) + (a - -(a / √2))
    rw [hval']; linarith [hle y hy]
  · have hq : 0 ≤ a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq := Real.sq_sqrt hq
    have hr : √(a ^ 2 - x ^ 2) = √2 * a + x := by linarith
    rw [hr] at hsq
    have h0 : (a + √2 * x) ^ 2 = 0 := by nlinarith
    have h1 : a + √2 * x = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
    have : x = -a / √2 := by
      rw [eq_div_iff hs.ne']; linear_combination h1
    rw [this]; ring

/-! ## Problem 19 (Figure 30) -/

/-- The sign pattern of the graph of `f'` in Figure 30: positive on `(−∞, 1)`, zero at `1`,
negative on `(1, 2)`, touching `0` at `2`, negative on `(2, 3)`, zero at `3`, positive on
`(3, 4)`, touching `0` at `4`, positive on `(4, ∞)`. -/
def Fig30Sign (f' : ℝ → ℝ) : Prop :=
  (∀ x, x < 1 → 0 < f' x) ∧ f' 1 = 0 ∧ (∀ x ∈ Ioo 1 2, f' x < 0) ∧ f' 2 = 0 ∧
  (∀ x ∈ Ioo 2 3, f' x < 0) ∧ f' 3 = 0 ∧ (∀ x ∈ Ioo 3 4, 0 < f' x) ∧ f' 4 = 0 ∧
  (∀ x, 4 < x → 0 < f' x)

/-- `f' > 0` on `(p, q)` gives `f(p) < f(q)` (Mean Value Theorem). -/
theorem fig_lt_of_pos {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) {p q : ℝ}
    (hpq : p < q) (h : ∀ x ∈ Ioo p q, 0 < f' x) : f p < f q := by
  obtain ⟨ξ, hξ, e⟩ := mvt_of_deriv_Icc hpq (fun x _ => hd x)
  have := mul_pos (h ξ hξ) (sub_pos.mpr hpq)
  linarith

/-- The same with one exceptional point `c` where `f'` may vanish. -/
theorem fig_lt_of_pos' {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) {p q c : ℝ}
    (hpq : p < q) (h : ∀ x ∈ Ioo p q, x ≠ c → 0 < f' x) : f p < f q := by
  by_cases hc : c ∈ Ioo p q
  · have h1 : f p < f c :=
      fig_lt_of_pos hd hc.1 (fun x hx => h x ⟨hx.1, hx.2.trans hc.2⟩ (ne_of_lt hx.2))
    have h2 : f c < f q :=
      fig_lt_of_pos hd hc.2 (fun x hx => h x ⟨hc.1.trans hx.1, hx.2⟩ (ne_of_gt hx.1))
    exact h1.trans h2
  · exact fig_lt_of_pos hd hpq (fun x hx => h x hx (fun e => hc (e ▸ hx)))

/-- `f' < 0` on `(p, q)` except possibly at `c` gives `f(q) < f(p)`. -/
theorem fig_gt_of_neg' {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) {p q c : ℝ}
    (hpq : p < q) (h : ∀ x ∈ Ioo p q, x ≠ c → f' x < 0) : f q < f p := by
  have : -f p < -f q := fig_lt_of_pos' (f := fun x => -f x) (f' := fun x => -f' x)
    (fun x => neg_deriv (hd x)) hpq (fun x hx hxc => by linarith [h x hx hxc])
  linarith

/-- For `f'` as in Figure 30, `f` is increasing on `(−∞, 1]`, decreasing on `[1, 3]` and
increasing on `[3, ∞)`. -/
theorem fig30_monotone {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hs : Fig30Sign f') :
    (∀ p q, p < q → q ≤ 1 → f p < f q) ∧ (∀ p q, 1 ≤ p → p < q → q ≤ 3 → f q < f p) ∧
      (∀ p q, 3 ≤ p → p < q → f p < f q) := by
  obtain ⟨h1, -, h2, -, h3, -, h4, -, h5⟩ := hs
  refine ⟨fun p q hpq hq => fig_lt_of_pos hd hpq (fun x hx => h1 x (by linarith [hx.2])),
    fun p q hp hpq hq => fig_gt_of_neg' (c := 2) hd hpq (fun x hx hx2 => ?_),
    fun p q hp hpq => fig_lt_of_pos' (c := 4) hd hpq (fun x hx hx4 => ?_)⟩
  · rcases lt_or_gt_of_ne hx2 with h | h
    · exact h2 x ⟨by linarith [hx.1], h⟩
    · exact h3 x ⟨h, by linarith [hx.2]⟩
  · rcases lt_or_gt_of_ne hx4 with h | h
    · exact h4 x ⟨by linarith [hx.1], h⟩
    · exact h5 x h

/-- **Problem 19** (Figure 30 shows the graph of `f'`; find all local maximum and minimum
points of `f`).  For every `f` differentiable everywhere whose derivative has the sign
pattern of Figure 30, the local maximum points are exactly `{1}` and the local minimum
points exactly `{3}` (in particular `2` and `4` are neither). -/
theorem problem19_fig {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hs : Fig30Sign f') :
    {x | IsLocalMaxPoint f univ x} = {1} ∧ {x | IsLocalMinPoint f univ x} = {3} := by
  obtain ⟨A, B, C⟩ := fig30_monotone hd hs
  constructor
  · ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨δ, hδ, -, hmax⟩
      by_contra hx1
      rcases lt_or_gt_of_ne hx1 with h | h
      · have hp : 0 < min δ (1 - x) := lt_min hδ (by linarith)
        have m1 := min_le_left δ (1 - x)
        have m2 := min_le_right δ (1 - x)
        have e1 := hmax (x + min δ (1 - x) / 2) ⟨trivial, by linarith, by linarith⟩
        have e2 := A x (x + min δ (1 - x) / 2) (by linarith) (by linarith)
        linarith
      · rcases lt_or_ge x 3 with h3 | h3
        · have hp : 0 < min δ (x - 1) := lt_min hδ (by linarith)
          have m1 := min_le_left δ (x - 1)
          have m2 := min_le_right δ (x - 1)
          have e1 := hmax (x - min δ (x - 1) / 2) ⟨trivial, by linarith, by linarith⟩
          have e2 := B (x - min δ (x - 1) / 2) x (by linarith) (by linarith) h3.le
          linarith
        · have e1 := hmax (x + δ / 2) ⟨trivial, by linarith, by linarith⟩
          have e2 := C x (x + δ / 2) h3 (by linarith)
          linarith
    · rintro rfl
      refine ⟨1, one_pos, ⟨trivial, by norm_num, by norm_num⟩, fun y hy => ?_⟩
      rcases lt_trichotomy y 1 with h | h | h
      · exact (A y 1 h le_rfl).le
      · rw [h]
      · exact (B 1 y le_rfl h (by linarith [hy.2.2])).le
  · ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨δ, hδ, -, hmin⟩
      by_contra hx3
      rcases lt_or_gt_of_ne hx3 with h | h
      · rcases le_or_gt x 1 with h1 | h1
        · have e1 := hmin (x - δ / 2) ⟨trivial, by linarith, by linarith⟩
          have e2 := A (x - δ / 2) x (by linarith) h1
          linarith
        · have hp : 0 < min δ (3 - x) := lt_min hδ (by linarith)
          have m1 := min_le_left δ (3 - x)
          have m2 := min_le_right δ (3 - x)
          have e1 := hmin (x + min δ (3 - x) / 2) ⟨trivial, by linarith, by linarith⟩
          have e2 := B x (x + min δ (3 - x) / 2) h1.le (by linarith) (by linarith)
          linarith
      · have hp : 0 < min δ (x - 3) := lt_min hδ (by linarith)
        have m1 := min_le_left δ (x - 3)
        have m2 := min_le_right δ (x - 3)
        have e1 := hmin (x - min δ (x - 3) / 2) ⟨trivial, by linarith, by linarith⟩
        have e2 := C (x - min δ (x - 3) / 2) x (by linarith) (by linarith)
        linarith
    · rintro rfl
      refine ⟨1, one_pos, ⟨trivial, by norm_num, by norm_num⟩, fun y hy => ?_⟩
      rcases lt_trichotomy y 3 with h | h | h
      · exact (B y 3 (by linarith [hy.2.1]) h le_rfl).le
      · rw [h]
      · exact (C 3 y le_rfl h).le

/-- **Problem 19**, spelled out for the two remaining critical points: `2` and `4` (where the
graph of `f'` touches the axis) are neither local maximum nor local minimum points. -/
theorem problem19_fig_two_four {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hs : Fig30Sign f') :
    ¬ IsLocalMaxPoint f univ 2 ∧ ¬ IsLocalMinPoint f univ 2 ∧
      ¬ IsLocalMaxPoint f univ 4 ∧ ¬ IsLocalMinPoint f univ 4 := by
  obtain ⟨hM, hm⟩ := problem19_fig hd hs
  have k1 : ∀ x, IsLocalMaxPoint f univ x → x = 1 := fun x h => by
    have : x ∈ {x | IsLocalMaxPoint f univ x} := h
    rw [hM] at this; exact this
  have k3 : ∀ x, IsLocalMinPoint f univ x → x = 3 := fun x h => by
    have : x ∈ {x | IsLocalMinPoint f univ x} := h
    rw [hm] at this; exact this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := k1 2 h; norm_num at this
  · have := k3 2 h; norm_num at this
  · have := k1 4 h; norm_num at this
  · have := k3 4 h; norm_num at this

/-- A derivative with the shape of Figure 30: `(x − 1)(x − 3)(x − 2)²(x − 4)²`. -/
noncomputable def fig30Deriv (x : ℝ) : ℝ := (x - 1) * (x - 3) * (x - 2) ^ 2 * (x - 4) ^ 2

/-- A primitive of `fig30Deriv`. -/
noncomputable def fig30F (x : ℝ) : ℝ :=
  x ^ 7 / 7 - 8 / 3 * x ^ 6 + 103 / 5 * x ^ 5 - 85 * x ^ 4 + 604 / 3 * x ^ 3 - 272 * x ^ 2 +
    192 * x

theorem fig30F_hasDerivAt (x : ℝ) : HasDerivAt fig30F (fig30Deriv x) x := by
  have h := ((((((((hasDerivAt_pow 7 x).div_const 7).sub
    ((hasDerivAt_pow 6 x).const_mul (8 / 3))).add
    ((hasDerivAt_pow 5 x).const_mul (103 / 5))).sub ((hasDerivAt_pow 4 x).const_mul 85)).add
    ((hasDerivAt_pow 3 x).const_mul (604 / 3))).sub ((hasDerivAt_pow 2 x).const_mul 272)).add
    ((hasDerivAt_id' x).const_mul 192))
  refine h.congr_deriv ?_
  simp only [fig30Deriv]
  norm_num
  ring

theorem fig30F_deriv (x : ℝ) : HasDerivAtPoint fig30F x (fig30Deriv x) :=
  Bridge.of_hasDerivAt (fig30F_hasDerivAt x)

/-- The sign pattern of `fig30Deriv` is that of Figure 30. -/
theorem fig30Deriv_sign : Fig30Sign fig30Deriv := by
  have sq := fun (d : ℝ) (h : d ≠ 0) => Appendix.pD1_cv_sq_pos h
  refine ⟨fun x hx => ?_, by norm_num [fig30Deriv], fun x hx => ?_, by norm_num [fig30Deriv],
    fun x hx => ?_, by norm_num [fig30Deriv], fun x hx => ?_, by norm_num [fig30Deriv],
    fun x hx => ?_⟩
  · have hab : 0 < (x - 1) * (x - 3) := by nlinarith
    exact mul_pos (mul_pos hab (sq _ (by linarith))) (sq _ (by linarith))
  · have hab : (x - 1) * (x - 3) < 0 := by nlinarith [hx.1, hx.2]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hab (sq _ (by linarith [hx.2])))
      (sq _ (by linarith [hx.2]))
  · have hab : (x - 1) * (x - 3) < 0 := by nlinarith [hx.1, hx.2]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hab (sq _ (by linarith [hx.1])))
      (sq _ (by linarith [hx.2]))
  · have hab : 0 < (x - 1) * (x - 3) := by nlinarith [hx.1, hx.2]
    exact mul_pos (mul_pos hab (sq _ (by linarith [hx.1]))) (sq _ (by linarith [hx.2]))
  · have hab : 0 < (x - 1) * (x - 3) := by nlinarith
    exact mul_pos (mul_pos hab (sq _ (by linarith))) (sq _ (by linarith))

/-- **Problem 19**: the hypotheses are consistent — `f = fig30F` has derivative
`(x − 1)(x − 3)(x − 2)²(x − 4)²`, which has the sign pattern of Figure 30, and so its only
local maximum point is `1` and its only local minimum point is `3`. -/
theorem problem19_fig_example :
    (∀ x, HasDerivAtPoint fig30F x (fig30Deriv x)) ∧ Fig30Sign fig30Deriv ∧
      {x | IsLocalMaxPoint fig30F univ x} = {1} ∧ {x | IsLocalMinPoint fig30F univ x} = {3} :=
  ⟨fig30F_deriv, fig30Deriv_sign, problem19_fig fig30F_deriv fig30Deriv_sign⟩

/-! ## Appendix to Chapter 11, Problem 2 (sketch `f` from Figure 30) -/

namespace Appendix

/-- The shape of the graph of `f'` in Figure 30: decreasing on `(−∞, m₁]` to a minimum at
`m₁ ∈ (1, 2)`, increasing on `[m₁, 2]` (up to `0` at `2`), decreasing on `[2, m₂]` to a
minimum at `m₂ ∈ (2, 3)`, increasing on `[m₂, p]` to a maximum at `p ∈ (3, 4)`, decreasing
on `[p, 4]` (down to `0` at `4`), increasing on `[4, ∞)`. -/
def Fig30Shape (f' : ℝ → ℝ) (m₁ m₂ p : ℝ) : Prop :=
  m₁ ∈ Ioo 1 2 ∧ m₂ ∈ Ioo 2 3 ∧ p ∈ Ioo 3 4 ∧
  StrictAntiOn f' (Iic m₁) ∧ StrictMonoOn f' (Icc m₁ 2) ∧ StrictAntiOn f' (Icc 2 m₂) ∧
  StrictMonoOn f' (Icc m₂ p) ∧ StrictAntiOn f' (Icc p 4) ∧ StrictMonoOn f' (Ici 4)

/-- Theorem 2 for a decreasing derivative: `f` is concave. -/
theorem fig_concave {f f' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x, HasDerivAtPoint f x (f' x)) (h : StrictAntiOn f' I) : ConcaveOnI f I :=
  concave_iff_neg_convex.mpr (theorem2 (f' := fun x => -f' x) hI (fun x _ => neg_deriv (hd x))
    (fun u hu v hv huv => by show -f' u < -f' v; linarith [h hu hv huv]))

/-- **Problem 2** (Appendix to Chapter 11): "Figure 30 in Chapter 11 shows the graph of
`f'`.  Sketch the graph of `f`."  For every `f` differentiable everywhere whose derivative
has the sign pattern and the shape of Figure 30, the sketch is determined by:
* `f` is increasing on `(−∞, 1]`, decreasing on `[1, 3]`, increasing on `[3, ∞)`;
* `f` is concave on `(−∞, m₁]`, convex on `[m₁, 2]`, concave on `[2, m₂]`, convex on
  `[m₂, p]`, concave on `[p, 4]`, convex on `[4, ∞)` (Theorem 2 of the Appendix);
* the inflection points of `f` are exactly `m₁, 2, m₂, p, 4`;
* `1` is the only local maximum point and `3` the only local minimum point. -/
theorem problem2_fig {f f' : ℝ → ℝ} {m₁ m₂ p : ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hs : Fig30Sign f') (hsh : Fig30Shape f' m₁ m₂ p) :
    (StrictMonoOn f (Iic 1) ∧ StrictAntiOn f (Icc 1 3) ∧ StrictMonoOn f (Ici 3)) ∧
    (ConcaveOnI f (Iic m₁) ∧ ConvexOnI f (Icc m₁ 2) ∧ ConcaveOnI f (Icc 2 m₂) ∧
      ConvexOnI f (Icc m₂ p) ∧ ConcaveOnI f (Icc p 4) ∧ ConvexOnI f (Ici 4)) ∧
    {x | pD1_Inflection f univ x} = {m₁, 2, m₂, p, 4} ∧
    {x | IsLocalMaxPoint f univ x} = {1} ∧ {x | IsLocalMinPoint f univ x} = {3} := by
  obtain ⟨A, B, C⟩ := fig30_monotone hd hs
  obtain ⟨hm₁, hm₂, hp, s1, s2, s3, s4, s5, s6⟩ := hsh
  have c1 : ConcaveOnI f (Iic m₁) := fig_concave ordConnected_Iic hd s1
  have c2 : ConvexOnI f (Icc m₁ 2) := theorem2 ordConnected_Icc (fun x _ => hd x) s2
  have c3 : ConcaveOnI f (Icc 2 m₂) := fig_concave ordConnected_Icc hd s3
  have c4 : ConvexOnI f (Icc m₂ p) := theorem2 ordConnected_Icc (fun x _ => hd x) s4
  have c5 : ConcaveOnI f (Icc p 4) := fig_concave ordConnected_Icc hd s5
  have c6 : ConvexOnI f (Ici 4) := theorem2 ordConnected_Ici (fun x _ => hd x) s6
  have sIic : ∀ u, Ioo u m₁ ⊆ Iic m₁ := fun u y hy => le_of_lt hy.2
  have sIci : ∀ v : ℝ, Ioo (4:ℝ) v ⊆ Ici 4 := fun v y hy => le_of_lt hy.1
  refine ⟨⟨fun u hu v hv huv => A u v huv hv, fun u hu v hv huv => B u v hu.1 huv hv.2,
    fun u hu v hv huv => C u v hu huv⟩, ⟨c1, c2, c3, c4, c5, c6⟩, ?_,
    problem19_fig hd hs⟩
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hinf
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨n1, n2, n3, n4, n5⟩ := hne
    rcases lt_or_gt_of_ne n1 with h1 | h1
    · exact pD1_cv_not_infl (p := x - 1) (q := m₁) ⟨by linarith, h1⟩ (sIic _) (Or.inr c1) hinf
    rcases lt_or_gt_of_ne n2 with h2 | h2
    · exact pD1_cv_not_infl ⟨h1, h2⟩ Ioo_subset_Icc_self (Or.inl c2) hinf
    rcases lt_or_gt_of_ne n3 with h3 | h3
    · exact pD1_cv_not_infl ⟨h2, h3⟩ Ioo_subset_Icc_self (Or.inr c3) hinf
    rcases lt_or_gt_of_ne n4 with h4 | h4
    · exact pD1_cv_not_infl ⟨h3, h4⟩ Ioo_subset_Icc_self (Or.inl c4) hinf
    rcases lt_or_gt_of_ne n5 with h5 | h5
    · exact pD1_cv_not_infl ⟨h4, h5⟩ Ioo_subset_Icc_self (Or.inr c5) hinf
    · exact pD1_cv_not_infl (p := 4) (q := x + 1) ⟨h5, by linarith⟩ (sIci _) (Or.inl c6) hinf
  · rintro (h | h | h | h | h) <;> rw [h]
    · exact pD1_cv_infl_of trivial (show m₁ - 1 < m₁ by linarith) hm₁.2
        (Or.inr ⟨pD1_cv_concave_sub c1 (sIic _), pD1_cv_convex_sub c2 Ioo_subset_Icc_self⟩)
    · exact pD1_cv_infl_of trivial hm₁.2 hm₂.1
        (Or.inl ⟨pD1_cv_convex_sub c2 Ioo_subset_Icc_self,
          pD1_cv_concave_sub c3 Ioo_subset_Icc_self⟩)
    · exact pD1_cv_infl_of trivial hm₂.1 (show m₂ < p by linarith [hm₂.2, hp.1])
        (Or.inr ⟨pD1_cv_concave_sub c3 Ioo_subset_Icc_self,
          pD1_cv_convex_sub c4 Ioo_subset_Icc_self⟩)
    · exact pD1_cv_infl_of trivial (show m₂ < p by linarith [hm₂.2, hp.1]) hp.2
        (Or.inl ⟨pD1_cv_convex_sub c4 Ioo_subset_Icc_self,
          pD1_cv_concave_sub c5 Ioo_subset_Icc_self⟩)
    · exact pD1_cv_infl_of trivial hp.2 (show (4:ℝ) < 5 by norm_num)
        (Or.inr ⟨pD1_cv_concave_sub c5 Ioo_subset_Icc_self, pD1_cv_convex_sub c6 (sIci _)⟩)

/-- The cubic factor of `fig30Deriv'`. -/
noncomputable def fig30C (x : ℝ) : ℝ := 3 * x ^ 3 - 22 * x ^ 2 + 50 * x - 34

theorem fig30Deriv_hasDerivAt (x : ℝ) :
    HasDerivAt fig30Deriv (2 * (x - 2) * (x - 4) * fig30C x) x := by
  have h := ((((hasDerivAt_id' x).sub_const 1).mul ((hasDerivAt_id' x).sub_const 3)).mul
    (((hasDerivAt_id' x).sub_const 2).pow 2)).mul (((hasDerivAt_id' x).sub_const 4).pow 2)
  refine h.congr_deriv ?_
  simp only [fig30C]
  norm_num
  ring

/-- A function with derivative `f'` positive between any two points of `I` is increasing
on `I`. -/
theorem fig_strictMonoOn {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint g x (g' x)) {I : Set ℝ}
    (h : ∀ u ∈ I, ∀ v ∈ I, ∀ x ∈ Ioo u v, 0 < g' x) : StrictMonoOn g I :=
  fun u hu v hv huv => fig_lt_of_pos hd huv (h u hu v hv)

/-- ... and with negative derivative, decreasing. -/
theorem fig_strictAntiOn {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint g x (g' x)) {I : Set ℝ}
    (h : ∀ u ∈ I, ∀ v ∈ I, ∀ x ∈ Ioo u v, g' x < 0) : StrictAntiOn g I := by
  intro u hu v hv huv
  have : -g u < -g v := fig_lt_of_pos (f := fun x => -g x) (f' := fun x => -g' x)
    (fun x => neg_deriv (hd x)) huv (fun x hx => by linarith [h u hu v hv x hx])
  linarith

theorem fig_pos6 {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) : 0 < 6 * a * b * c * d * e :=
  mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) hc) hd) he

/-- The derivative `(x − 1)(x − 3)(x − 2)²(x − 4)²` has the shape of Figure 30: its
derivative `2(x − 2)(x − 4)(3x³ − 22x² + 50x − 34)` vanishes at `2`, `4` and at one point
of each of `(1, 2)`, `(2, 3)`, `(3, 4)`, with the signs of the figure. -/
theorem fig30Deriv_shape : ∃ m₁ m₂ p, Fig30Shape fig30Deriv m₁ m₂ p := by
  have hc : Continuous fig30C := by unfold fig30C; fun_prop
  obtain ⟨r1, hr1, e1⟩ := intermediate_value_Ioo (show (1:ℝ) ≤ 2 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Ioo (fig30C 1) (fig30C 2) by norm_num [fig30C])
  obtain ⟨r2, hr2, e2⟩ := intermediate_value_Ioo' (show (2:ℝ) ≤ 3 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Ioo (fig30C 3) (fig30C 2) by norm_num [fig30C])
  obtain ⟨r3, hr3, e3⟩ := intermediate_value_Ioo (show (3:ℝ) ≤ 4 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Ioo (fig30C 3) (fig30C 4) by norm_num [fig30C])
  simp only [fig30C] at e1 e2 e3
  obtain ⟨a1, b1⟩ := hr1
  obtain ⟨a2, b2⟩ := hr2
  obtain ⟨a3, b3⟩ := hr3
  -- factor the cubic through its three roots
  have hq2 : 3 * (r2 ^ 2 + r2 * r1 + r1 ^ 2) - 22 * (r2 + r1) + 50 = 0 := by
    have : (r2 - r1) * (3 * (r2 ^ 2 + r2 * r1 + r1 ^ 2) - 22 * (r2 + r1) + 50) = 0 := by
      linear_combination e2 - e1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by linarith)
    · exact h
  have hs3 : 3 * r3 = 22 - 3 * r1 - 3 * r2 := by
    have : (r3 - r1) * (r3 - r2) * (3 * r3 - (22 - 3 * r1 - 3 * r2)) = 0 := by
      linear_combination e3 - e1 - (r3 - r1) * hq2
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (by linarith)
      · exact absurd h (by linarith)
    · linarith
  have hfac : ∀ x, fig30C x = 3 * (x - r1) * (x - r2) * (x - r3) := fun x => by
    simp only [fig30C]
    linear_combination e1 + (x - r1) * hq2 + (x - r1) * (x - r2) * hs3
  have hd : ∀ x, HasDerivAtPoint fig30Deriv x (2 * (x - 2) * (x - 4) * fig30C x) :=
    fun x => Bridge.of_hasDerivAt (fig30Deriv_hasDerivAt x)
  refine ⟨r1, r2, r3, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fig_strictAntiOn hd (fun u hu v hv x hx => ?_)
    have hx1 : x < r1 := lt_of_lt_of_le hx.2 hv
    have := fig_pos6 (show 0 < 2 - x by linarith) (show 0 < 4 - x by linarith)
      (show 0 < r1 - x by linarith) (show 0 < r2 - x by linarith) (show 0 < r3 - x by linarith)
    rw [hfac]; nlinarith
  · refine fig_strictMonoOn hd (fun u hu v hv x hx => ?_)
    have hl : r1 < x := lt_of_le_of_lt hu.1 hx.1
    have hr : x < 2 := lt_of_lt_of_le hx.2 hv.2
    have := fig_pos6 (show 0 < 2 - x by linarith) (show 0 < 4 - x by linarith)
      (show 0 < x - r1 by linarith) (show 0 < r2 - x by linarith) (show 0 < r3 - x by linarith)
    rw [hfac]; nlinarith
  · refine fig_strictAntiOn hd (fun u hu v hv x hx => ?_)
    have hl : 2 < x := lt_of_le_of_lt hu.1 hx.1
    have hr : x < r2 := lt_of_lt_of_le hx.2 hv.2
    have := fig_pos6 (show 0 < x - 2 by linarith) (show 0 < 4 - x by linarith)
      (show 0 < x - r1 by linarith) (show 0 < r2 - x by linarith) (show 0 < r3 - x by linarith)
    rw [hfac]; nlinarith
  · refine fig_strictMonoOn hd (fun u hu v hv x hx => ?_)
    have hl : r2 < x := lt_of_le_of_lt hu.1 hx.1
    have hr : x < r3 := lt_of_lt_of_le hx.2 hv.2
    have := fig_pos6 (show 0 < x - 2 by linarith) (show 0 < 4 - x by linarith)
      (show 0 < x - r1 by linarith) (show 0 < x - r2 by linarith) (show 0 < r3 - x by linarith)
    rw [hfac]; nlinarith
  · refine fig_strictAntiOn hd (fun u hu v hv x hx => ?_)
    have hl : r3 < x := lt_of_le_of_lt hu.1 hx.1
    have hr : x < 4 := lt_of_lt_of_le hx.2 hv.2
    have := fig_pos6 (show 0 < x - 2 by linarith) (show 0 < 4 - x by linarith)
      (show 0 < x - r1 by linarith) (show 0 < x - r2 by linarith) (show 0 < x - r3 by linarith)
    rw [hfac]; nlinarith
  · refine fig_strictMonoOn hd (fun u hu v hv x hx => ?_)
    have hl : 4 < x := lt_of_le_of_lt hu hx.1
    have := fig_pos6 (show 0 < x - 2 by linarith) (show 0 < x - 4 by linarith)
      (show 0 < x - r1 by linarith) (show 0 < x - r2 by linarith) (show 0 < x - r3 by linarith)
    rw [hfac]; nlinarith

/-- **Problem 2**, a concrete instance of the sketch: for `f = fig30F`, whose derivative
`(x − 1)(x − 3)(x − 2)²(x − 4)²` has the sign pattern and shape of Figure 30 (with suitable
`m₁ ∈ (1, 2)`, `m₂ ∈ (2, 3)`, `p ∈ (3, 4)`), all the conclusions of `problem2_fig` hold. -/
theorem problem2_fig_example : ∃ m₁ ∈ Ioo (1:ℝ) 2, ∃ m₂ ∈ Ioo (2:ℝ) 3, ∃ p ∈ Ioo (3:ℝ) 4,
    Fig30Shape fig30Deriv m₁ m₂ p ∧
    (StrictMonoOn fig30F (Iic 1) ∧ StrictAntiOn fig30F (Icc 1 3) ∧ StrictMonoOn fig30F (Ici 3)) ∧
    (ConcaveOnI fig30F (Iic m₁) ∧ ConvexOnI fig30F (Icc m₁ 2) ∧ ConcaveOnI fig30F (Icc 2 m₂) ∧
      ConvexOnI fig30F (Icc m₂ p) ∧ ConcaveOnI fig30F (Icc p 4) ∧ ConvexOnI fig30F (Ici 4)) ∧
    {x | pD1_Inflection fig30F univ x} = {m₁, 2, m₂, p, 4} ∧
    {x | IsLocalMaxPoint fig30F univ x} = {1} ∧ {x | IsLocalMinPoint fig30F univ x} = {3} := by
  obtain ⟨m₁, m₂, p, hsh⟩ := fig30Deriv_shape
  exact ⟨m₁, hsh.1, m₂, hsh.2.1, p, hsh.2.2.1, hsh,
    problem2_fig fig30F_deriv fig30Deriv_sign hsh⟩

end Appendix

end Chapter11

/-! ## Appendix to Chapter 19, Problem 6 (Figure 14) -/

namespace Chapter19
namespace Appendix

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-- **Problem 6(a)** (Figure 14: the region under `y = cos x`, `0 ≤ x ≤ π/2`, revolved about
the vertical axis — a dome of height `1` over a disc of radius `π/2`).  By the shell method
the volume is `2π ∫₀^{π/2} x cos x dx = π² − 2π`. -/
theorem problem6_a_fig : 2 * π * integral (fun x => x * Real.cos x) 0 (π / 2) = π ^ 2 - 2 * π := by
  have := ftc_Ioo (F := fun x => x * Real.sin x + Real.cos x) (f := fun x => x * Real.cos x)
    (show (0:ℝ) < π / 2 by positivity) (by fun_prop) (fun x _ => by
      have := ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).add (Real.hasDerivAt_cos x)
      refine this.congr_deriv ?_; ring) (fun x _ => by fun_prop)
  rw [this.2]; simp; ring

/-- **Problem 6(b)**, the slices: at height `y ∈ [0, 1]`, a point at distance `r ∈ [0, π/2]`
from the axis lies in the solid (`y ≤ cos r`) iff `r ≤ arccos y`; so the horizontal slice is a
disc of radius `arccos y ∈ [0, π/2]`. -/
theorem problem6_b_fig_slice {r y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc 0 (π / 2)) :
    (y ≤ Real.cos r ↔ r ≤ arccos y) ∧ arccos y ∈ Icc 0 (π / 2) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, Real.arccos_nonneg y, Real.arccos_le_pi_div_two.mpr hy.1⟩
  · have := Real.arccos_le_arccos h
    rwa [Real.arccos_cos hr.1 (by linarith [hr.2, pi_pos])] at this
  · have := Real.cos_le_cos_of_nonneg_of_le_pi hr.1 (Real.arccos_le_pi y) h
    rwa [Real.cos_arccos (by linarith [hy.1]) hy.2] at this

/-- **Problem 6(b)**, the slices in space: a point `(u, v)` of the plane at height `y ∈ [0, 1]`
with `u² + v² ≤ (π/2)²` lies in the solid (`y ≤ cos √(u² + v²)`) iff it lies in the disc
`u² + v² ≤ (arccos y)²`. -/
theorem problem6_b_fig_slice3 {u v y : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (huv : u ^ 2 + v ^ 2 ≤ (π / 2) ^ 2) :
    y ≤ Real.cos √(u ^ 2 + v ^ 2) ↔ u ^ 2 + v ^ 2 ≤ arccos y ^ 2 := by
  have hr : √(u ^ 2 + v ^ 2) ∈ Icc 0 (π / 2) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_left (by positivity) |>.mpr huv⟩
  rw [(problem6_b_fig_slice hy hr).1, Real.sqrt_le_left (Real.arccos_nonneg y)]

/-- **Problem 6(b)**: by the disc method the volume is `π ∫₀¹ (arccos y)² dy`, which is again
`π² − 2π`. -/
theorem problem6_b_fig : π * integral (fun y => arccos y ^ 2) 0 1 = π ^ 2 - 2 * π := by
  have := ftc_Ioo (F := fun y => y * arccos y ^ 2 - 2 * √(1 - y ^ 2) * arccos y - 2 * y)
    (f := fun y => arccos y ^ 2) (by norm_num : (0:ℝ) < 1)
    (Continuous.continuousOn (by fun_prop))
    (fun y hy => by
      have hQ : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1 : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_sub 1
      have hA := Real.hasDerivAt_arccos (show y ≠ -1 by linarith [hy.1])
        (show y ≠ 1 by linarith [hy.2])
      have h := (((hasDerivAt_id' y).mul (hA.pow 2)).sub
        (((h1.sqrt hQ.ne').const_mul 2).mul hA)).sub ((hasDerivAt_id' y).const_mul 2)
      have hp := Real.sqrt_pos.2 hQ
      refine h.congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp
      ring)
    (fun y _ => by fun_prop)
  rw [this.2]; simp; ring

/-- **Problem 6**: the shell and disc computations agree. -/
theorem problem6_fig_agree :
    2 * π * integral (fun x => x * Real.cos x) 0 (π / 2) =
      π * integral (fun y => arccos y ^ 2) 0 1 := by
  rw [problem6_a_fig, problem6_b_fig]

end Appendix
end Chapter19

end Spivak
