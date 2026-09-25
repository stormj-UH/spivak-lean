/-
# Spivak, *Calculus*, Chapter 12: Problems

Problems that only ask for a description or a sketch (2, 16, 17), the Schwarzian
derivative (10), and the starred Problems 21, 24 and 26 are listed in
`PROGRESS.md` rather than formalized.
-/
import SpivakCalculus.Chapter12

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter12

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Chapter11 Chapter11.Appendix Set Real

/-! ## Problem 1: finding inverses -/

open Classical in
/-- (iii): `x` for rational `x`, `−x` for irrational `x` is its own inverse. -/
noncomputable def ratSign (x : ℝ) : ℝ := if Irrational x then -x else x

theorem problem1_iii (x : ℝ) : ratSign (ratSign x) = x := by
  by_cases h : Irrational x
  · simp [ratSign, h, irrational_neg_iff]
  · simp [ratSign, h]

/-- (viii): the inverse of `x/(1 − x²)` on `(−1, 1)` is `2y/(1 + √(1 + 4y²))`. -/
theorem problem1_viii :
    (∀ x ∈ Ioo (-1:ℝ) 1, 2 * (x / (1 - x ^ 2)) / (1 + √(1 + 4 * (x / (1 - x ^ 2)) ^ 2)) = x) ∧
      ∀ y : ℝ, 2 * y / (1 + √(1 + 4 * y ^ 2)) ∈ Ioo (-1:ℝ) 1 ∧
        (2 * y / (1 + √(1 + 4 * y ^ 2))) / (1 - (2 * y / (1 + √(1 + 4 * y ^ 2))) ^ 2) = y := by
  constructor
  · intro x hx
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hs : √(1 + 4 * (x / (1 - x ^ 2)) ^ 2) = (1 + x ^ 2) / (1 - x ^ 2) := by
      rw [show 1 + 4 * (x / (1 - x ^ 2)) ^ 2 = ((1 + x ^ 2) / (1 - x ^ 2)) ^ 2 by
        field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hs]
    field_simp
    ring
  · intro y
    set s := √(1 + 4 * y ^ 2) with hs
    have hs2 : s ^ 2 = 1 + 4 * y ^ 2 := Real.sq_sqrt (by positivity)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsy : |2 * y| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    have hden : 0 < 1 + s := by linarith
    have hy := abs_lt.mp hsy
    set q := 2 * y / (1 + s) with hqdef
    have hlo : -1 < q := by rw [hqdef, lt_div_iff₀ hden]; linarith
    have hhi : q < 1 := by rw [hqdef, div_lt_iff₀ hden]; linarith
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    have hq : q * (1 + s) = 2 * y := by rw [hqdef]; field_simp
    have h1 : (1 + s) ^ 2 - (2 * y) ^ 2 = 2 * (1 + s) := by nlinarith
    have key : q * (1 + s) ^ 2 = y * (1 - q ^ 2) * (1 + s) ^ 2 := by
      linear_combination ((1 + s) + y * (q * (1 + s) - 2 * y) + 4 * y ^ 2) * hq - y * h1
    have hq' : q = y * (1 - q ^ 2) := mul_right_cancel₀ (pow_ne_zero 2 hden.ne') key
    rw [div_eq_iff (by nlinarith)]
    exact hq'

/-! ## Problems 3 and 4 -/

/-- Problem 3: the inverse of an increasing function is increasing. -/
theorem problem3 {f g : ℝ → ℝ} (hf : StrictMono f) (hgf : ∀ x, g (f x) = x) :
    StrictMonoOn g (range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  rw [hgf, hgf]
  by_contra h
  push_neg at h
  exact absurd hxy (not_lt.mpr (hf.monotone h))

/-- ... and similarly for decreasing functions. -/
theorem problem3_anti {f g : ℝ → ℝ} (hf : StrictAnti f) (hgf : ∀ x, g (f x) = x) :
    StrictAntiOn g (range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  rw [hgf, hgf]
  by_contra h
  push_neg at h
  exact absurd hxy (not_lt.mpr (hf.antitone h))

/-- Problem 4: sums and composites of increasing functions are increasing;
products need not be. -/
theorem problem4 :
    (∀ f g : ℝ → ℝ, StrictMono f → StrictMono g → StrictMono (fun x => f x + g x)) ∧
      ¬ (∀ f g : ℝ → ℝ, StrictMono f → StrictMono g → StrictMono (fun x => f x * g x)) ∧
      (∀ f g : ℝ → ℝ, StrictMono f → StrictMono g → StrictMono (f ∘ g)) := by
  refine ⟨fun f g hf hg => hf.add hg, fun h => ?_, fun f g hf hg => hf.comp hg⟩
  have := h id id strictMono_id strictMono_id (show (-1:ℝ) < 0 by norm_num)
  norm_num at this

/-! ## Problem 5 -/

/-- (a) A composite of one-one functions is one-one, with inverse `g⁻¹ ∘ f⁻¹`. -/
theorem problem5_a {f g F G : ℝ → ℝ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : ∀ x, F (f x) = x) (hG : ∀ x, G (g x) = x) :
    Function.Injective (f ∘ g) ∧ ∀ x, (G ∘ F) ((f ∘ g) x) = x :=
  ⟨hf.comp hg, fun x => by simp [hF, hG]⟩

/-- (b) If `g = 1 + f`, then `g⁻¹(y) = f⁻¹(y − 1)`. -/
theorem problem5_b {f F : ℝ → ℝ} (hF : ∀ x, F (f x) = x) (x : ℝ) : F ((1 + f x) - 1) = x := by
  rw [add_sub_cancel_left, hF]

/-! ## Problem 6: Möbius transformations -/

/-- `(ax + b)/(cx + d)` is one-one on its domain exactly when `ad − bc ≠ 0`.
(The hypothesis `c ≠ 0 ∨ d ≠ 0` is needed: if `c = d = 0` the domain is empty
and the function is vacuously one-one.) -/
theorem problem6 {a b c d : ℝ} (hcd : c ≠ 0 ∨ d ≠ 0) :
    InjOn (fun x => (a * x + b) / (c * x + d)) {x | c * x + d ≠ 0} ↔ a * d - b * c ≠ 0 := by
  have key : ∀ x t, (a * x + b) * (c * t + d) - (a * t + b) * (c * x + d) =
      (a * d - b * c) * (x - t) := fun x t => by ring
  constructor
  · intro hinj hdet
    -- if `ad = bc`, `f` is constant on its domain, which has two points
    have hconst : ∀ x t, c * x + d ≠ 0 → c * t + d ≠ 0 →
        (a * x + b) / (c * x + d) = (a * t + b) / (c * t + d) := by
      intro x t hx ht
      rw [div_eq_div_iff hx ht]
      have := key x t
      rw [hdet, zero_mul] at this
      linarith
    by_cases hc : c = 0
    · have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr hc)
      have h1 : c * 0 + d ≠ 0 := by rw [hc]; simpa using hd
      have h2 : c * 1 + d ≠ 0 := by rw [hc]; simpa using hd
      have := hinj h1 h2 (hconst _ _ h1 h2)
      norm_num at this
    · have e1 : c * (-d / c + 1) + d = c := by rw [mul_add, mul_div_cancel₀ _ hc]; ring
      have e2 : c * (-d / c + 2) + d = 2 * c := by rw [mul_add, mul_div_cancel₀ _ hc]; ring
      have h1 : c * (-d / c + 1) + d ≠ 0 := by rw [e1]; exact hc
      have h2 : c * (-d / c + 2) + d ≠ 0 := by rw [e2]; exact mul_ne_zero two_ne_zero hc
      have := hinj h1 h2 (hconst _ _ h1 h2)
      linarith
  · intro hdet x hx t ht h
    have h' : (a * x + b) * (c * t + d) = (a * t + b) * (c * x + d) :=
      (div_eq_div_iff hx ht).mp h
    have : (a * d - b * c) * (x - t) = 0 := by rw [← key]; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hdet
    · linarith

/-- ... and then the inverse is `(dy − b)/(a − cy)`. -/
theorem problem6_inverse {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) {x : ℝ} (hx : c * x + d ≠ 0) :
    (d * ((a * x + b) / (c * x + d)) - b) / (a - c * ((a * x + b) / (c * x + d))) = x := by
  have e1 : a - c * ((a * x + b) / (c * x + d)) = (a * d - b * c) / (c * x + d) := by
    field_simp; ring
  have hAB : (a * x + b) / (c * x + d) * (c * x + d) = a * x + b := div_mul_cancel₀ _ hx
  have e2 : d * ((a * x + b) / (c * x + d)) - b = (a * d - b * c) * x / (c * x + d) := by
    rw [eq_div_iff hx]; linear_combination d * hAB
  rw [e1, e2]
  field_simp

/-! ## Problem 7: intervals of injectivity -/

theorem problem7_i :
    StrictMonoOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2) (Iic 0) ∧
      StrictAntiOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2) (Icc 0 2) ∧
      StrictMonoOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2) (Ici 2) := by
  have hd : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 3 - 3 * x ^ 2) x (3 * x * (x - 2)) :=
    fun x => Bridge.of_hasDerivAt (((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul 3)
      ).congr_deriv (by norm_num; ring))
  refine ⟨fun u hu v hv huv => ?_, fun u hu v hv huv => ?_, fun u hu v hv huv => ?_⟩
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd huv
    have hv' : v ≤ 0 := hv
    have : 0 < 3 * ξ * (ξ - 2) := by nlinarith [hξ.2]
    nlinarith [mul_pos this (sub_pos.mpr huv)]
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd huv
    have : 3 * ξ * (ξ - 2) < 0 := by nlinarith [hξ.1, hξ.2, hu.1, hv.2]
    nlinarith [mul_neg_of_neg_of_pos this (sub_pos.mpr huv)]
  · obtain ⟨ξ, hξ, h⟩ := mvt_global hd huv
    have hu' : 2 ≤ u := hu
    have : 0 < 3 * ξ * (ξ - 2) := by nlinarith [hξ.1]
    nlinarith [mul_pos this (sub_pos.mpr huv)]

theorem problem7_ii : StrictMono (fun x : ℝ => x ^ 5 + x) :=
  (Odd.strictMono_pow (by decide)).add strictMono_id

theorem problem7_iii :
    StrictMonoOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Iic 0) ∧
      StrictAntiOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Ici 0) := by
  constructor
  · intro u hu v hv huv
    have hu' : u ≤ 0 := hu
    have hv' : v ≤ 0 := hv
    show 1 / (1 + u ^ 2) < 1 / (1 + v ^ 2)
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · intro u hu v hv huv
    have hu' : 0 ≤ u := hu
    show 1 / (1 + v ^ 2) < 1 / (1 + u ^ 2)
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-! ## Problems 8 and 9 -/

/-- Problem 8: if `f' = (1 + x³)^{−1/2}`, then `g = f⁻¹` has `g' = √(1 + g³)`
(Theorem 5), and so `g'' = (3/2) g²`. -/
theorem problem8 {f g : ℝ → ℝ} {y η : ℝ} (hη : 0 < η)
    (hf : HasDerivAtPoint f (g y) ((1 + g y ^ 3) ^ (-(1 / 2 : ℝ))))
    (hgy : -1 < g y) (hfg : ∀ z, |z - y| < η → f (g z) = z) (hgc : ContinuousAtPoint g y) :
    HasDerivAtPoint g y (√(1 + g y ^ 3)) ∧
      HasDerivAtPoint (fun z => √(1 + g z ^ 3)) y (3 / 2 * g y ^ 2) := by
  have hu : 0 < 1 + g y ^ 3 := by
    have := (Odd.strictMono_pow (R := ℝ) (show Odd 3 by decide)) hgy
    norm_num at this
    linarith
  have hg : HasDerivAtPoint g y (√(1 + g y ^ 3)) := by
    have := theorem5 hη hfg rfl hgc hf (by positivity)
    rwa [Real.rpow_neg hu.le, one_div, inv_inv, ← Real.sqrt_eq_rpow] at this
  refine ⟨hg, ?_⟩
  have hcube : HasDerivAtPoint (fun z => g z ^ 3) y (3 * g y ^ 2 * √(1 + g y ^ 3)) :=
    Chapter10.theorem9 hg (hasDeriv_cube (g y))
  have hu' : HasDerivAtPoint (fun z => 1 + g z ^ 3) y (3 * g y ^ 2 * √(1 + g y ^ 3)) := by
    simpa using Chapter10.theorem3 (hasDeriv_const 1 y) hcube
  have hsqrt : HasDerivAtPoint Real.sqrt (1 + g y ^ 3) (1 / (2 * √(1 + g y ^ 3))) :=
    Bridge.of_hasDerivAt (Real.hasDerivAt_sqrt hu.ne')
  have := Chapter10.theorem9 hu' hsqrt
  have hs : 0 < √(1 + g y ^ 3) := Real.sqrt_pos.mpr hu
  rw [show 1 / (2 * √(1 + g y ^ 3)) * (3 * g y ^ 2 * √(1 + g y ^ 3)) = 3 / 2 * g y ^ 2 by
    field_simp] at this
  exact this

/-- Problem 9 (Spivak's "one-step proof"): if `f⁻¹` has a nonzero derivative,
Theorem 5 applied to `f⁻¹` shows that `f` is differentiable. -/
theorem problem9 {f g g' : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hgd : ∀ y ∈ J, HasDerivAtPoint g y (g' y)) (hg'0 : ∀ y ∈ J, g' y ≠ 0) (hinj : InjOn g J)
    (hfg : ∀ y ∈ J, f (g y) = y) {y η : ℝ} (hη : 0 < η) (hball : Icc (y - η) (y + η) ⊆ J) :
    HasDerivAtPoint f (g y) (1 / g' y) :=
  theorem5' hJ (fun z hz => Chapter09.theorem1 ⟨_, hgd z hz⟩) hinj hfg hη hball
    (hgd y (hball ⟨by linarith, by linarith⟩)) (hg'0 y (hball ⟨by linarith, by linarith⟩))

/-! ## Problem 11: a function defined implicitly by `y⁵ + y + x = 0` -/

theorem problem11 : ∃ f : ℝ → ℝ, (∀ x, f x ^ 5 + f x + x = 0) ∧
    ∀ x, HasDerivAtPoint f x (-1 / (5 * f x ^ 4 + 1)) := by
  have hstrict : StrictMono (fun y : ℝ => y ^ 5 + y) := problem7_ii
  -- every equation `y⁵ + y + x = 0` has a solution
  have hex : ∀ x : ℝ, ∃ y, y ^ 5 + y + x = 0 := by
    intro x
    set M := |x| + 1 with hM
    have hM0 : 0 < M := by positivity
    have hc : ContinuousOnIcc (fun y => y ^ 5 + y + x) (-M) M := fun y _ =>
      Bridge.of_continuousAt (by fun_prop)
    have h1 : (-M) ^ 5 + -M + x < 0 := by
      have : 0 ≤ M ^ 5 := by positivity
      have : (-M) ^ 5 = -M ^ 5 := by ring
      linarith [neg_abs_le x, le_abs_self x]
    have h2 : 0 < M ^ 5 + M + x := by
      have : 0 ≤ M ^ 5 := by positivity
      linarith [neg_abs_le x]
    obtain ⟨y, -, hy⟩ := Chapter07.theorem4 (by linarith) hc ⟨h1, h2⟩
    exact ⟨y, hy⟩
  choose f hf using hex
  refine ⟨f, hf, fun x => ?_⟩
  -- `f` is the inverse of `h(y) = −(y⁵ + y)`
  set h : ℝ → ℝ := fun y => -(y ^ 5 + y) with hh
  have hhf : ∀ x, h (f x) = x := fun x => by simp only [hh]; linarith [hf x]
  have hfh : ∀ y, f (h y) = y := fun y => hstrict.injective (by
    show f (h y) ^ 5 + f (h y) = y ^ 5 + y
    have := hf (h y); simp only [hh] at this; linarith)
  have hinj : InjOn h univ := fun u _ v _ huv => hstrict.injective (by
    have : -(u ^ 5 + u) = -(v ^ 5 + v) := huv
    show u ^ 5 + u = v ^ 5 + v; linarith)
  have hcont : ∀ y ∈ (univ : Set ℝ), ContinuousAtPoint h y := fun y _ =>
    Bridge.of_continuousAt (by fun_prop)
  have hc : ContinuousAtPoint f (h (f x)) :=
    theorem3 ordConnected_univ hcont hinj (fun y _ => hfh y) one_pos (subset_univ _)
  rw [hhf] at hc
  have hd : HasDerivAtPoint h (f x) (-(5 * f x ^ 4 + 1)) :=
    Bridge.of_hasDerivAt ((((hasDerivAt_pow 5 (f x)).add (hasDerivAt_id' (f x))).neg).congr_deriv
      (by norm_num))
  have := theorem5 (f := h) (g := f) (b := x) one_pos (fun y _ => hhf y) rfl hc hd
    (by nlinarith [pow_two_nonneg (f x ^ 2)])
  rwa [div_neg, ← neg_div] at this

/-! ## Problems 12–15: implicit differentiation -/

/-- Problem 12(a): the only continuous functions with `x² + f(x)² = 1` on
`(−1, 1)` are `√(1 − x²)` and `−√(1 − x²)`. -/
theorem problem12_a {f : ℝ → ℝ} (hc : ∀ x ∈ Ioo (-1:ℝ) 1, ContinuousAtPoint f x)
    (heq : ∀ x ∈ Ioo (-1:ℝ) 1, x ^ 2 + f x ^ 2 = 1) :
    (∀ x ∈ Ioo (-1:ℝ) 1, f x = √(1 - x ^ 2)) ∨ (∀ x ∈ Ioo (-1:ℝ) 1, f x = -√(1 - x ^ 2)) := by
  have hne : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≠ 0 := fun x hx h => by
    have := heq x hx; rw [h] at this; nlinarith [hx.1, hx.2]
  -- `f` never vanishes, so by the Intermediate Value Theorem it keeps one sign
  have hsign : ∀ x ∈ Ioo (-1:ℝ) 1, ∀ y ∈ Ioo (-1:ℝ) 1, 0 < f x → 0 < f y := by
    intro x hx y hy hfx
    by_contra hfy
    push_neg at hfy
    have hfy' : f y < 0 := lt_of_le_of_ne hfy (hne y hy)
    rcases lt_or_gt_of_ne (show x ≠ y by intro h; rw [h] at hfx; linarith) with hxy | hxy
    · obtain ⟨z, hz, hfz⟩ := Chapter07.theorem5 hxy
        (fun t ht => hc t ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩) ⟨hfy', hfx⟩
      exact hne z ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩ hfz
    · obtain ⟨z, hz, hfz⟩ := Chapter07.theorem4 hxy
        (fun t ht => hc t ⟨by linarith [hy.1, ht.1], by linarith [hx.2, ht.2]⟩) ⟨hfy', hfx⟩
      exact hne z ⟨by linarith [hy.1, hz.1], by linarith [hx.2, hz.2]⟩ hfz
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne (hne 0 h0) with hneg | hpos
  · right
    intro x hx
    have hfx : f x < 0 := by
      rcases lt_or_gt_of_ne (hne x hx) with h | h
      · exact h
      · have := hsign x hx 0 h0 h; linarith
    rw [show 1 - x ^ 2 = (-f x) ^ 2 by linarith [heq x hx], Real.sqrt_sq (by linarith)]
    ring
  · left
    intro x hx
    have hfx := hsign 0 h0 x hx hpos
    rw [show 1 - x ^ 2 = f x ^ 2 by linarith [heq x hx], Real.sqrt_sq hfx.le]

/-- Problem 12(b): no function satisfies `x² + f(x)² = −1`. -/
theorem problem12_b : ¬ ∃ f : ℝ → ℝ, ∀ x, x ^ 2 + f x ^ 2 = -1 := by
  rintro ⟨f, hf⟩
  nlinarith [hf 0, sq_nonneg (f 0)]

/-- A function equal to a constant near `x` has derivative `0` at `x`: the
basis of implicit differentiation. -/
theorem deriv_zero_of_eq_near {G : ℝ → ℝ} {x c η : ℝ} (hη : 0 < η)
    (h : ∀ y, |y - x| < η → G y = c) : HasDerivAtPoint G x 0 := by
  refine Chapter05.problem11 hη (fun t _ ht => ?_) (hasDeriv_const c x)
  rw [sub_zero] at ht
  show (c - c) / t = (G (x + t) - G x) / t
  rw [h (x + t) (by rwa [add_sub_cancel_left]), h x (by rw [sub_self, abs_zero]; exact hη)]

/-- Problem 13(a): differentiating `f(x)² + x² = 1` gives `f'(x) = −x/f(x)`. -/
theorem problem13_a {f : ℝ → ℝ} {x d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint f x d)
    (heq : ∀ y, |y - x| < η → f y ^ 2 + y ^ 2 = 1) (hfx : f x ≠ 0) : d = -x / f x := by
  have h1 : HasDerivAtPoint (fun y => f y ^ 2 + y ^ 2) x (2 * f x * d + 2 * x) :=
    Bridge.of_hasDerivAt ((((Bridge.to_hasDerivAt hd).fun_pow 2).add (hasDerivAt_pow 2 x)
      ).congr_deriv (by norm_num))
  have := deriv_unique h1 (deriv_zero_of_eq_near hη heq)
  rw [eq_div_iff hfx]
  linarith

/-- Problem 13(b): both solutions `±√(1 − x²)` do satisfy `f' = −x/f`. -/
theorem problem13_b {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAtPoint (fun x => √(1 - x ^ 2)) x (-x / √(1 - x ^ 2)) ∧
      HasDerivAtPoint (fun x => -√(1 - x ^ 2)) x (-x / -√(1 - x ^ 2)) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : 0 < √(1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have h : HasDerivAtPoint (fun x => √(1 - x ^ 2)) x (-x / √(1 - x ^ 2)) :=
    Bridge.of_hasDerivAt ((((hasDerivAt_pow 2 x).const_sub 1).sqrt hpos.ne').congr_deriv
      (by field_simp; norm_num))
  refine ⟨h, ?_⟩
  have := neg_deriv h
  rwa [show -(-x / √(1 - x ^ 2)) = -x / -√(1 - x ^ 2) by rw [div_neg]] at this

/-- Problem 14(b): on the curve `x³ + y³ = 7`, the branch through `(−1, 2)` has
slope `−1/4` there. -/
theorem problem14_b {f : ℝ → ℝ} {d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint f (-1) d)
    (heq : ∀ y, |y - -1| < η → y ^ 3 + f y ^ 3 = 7) (hf : f (-1) = 2) : d = -1 / 4 := by
  have h1 : HasDerivAtPoint (fun y => y ^ 3 + f y ^ 3) (-1) (3 * (-1) ^ 2 + 3 * f (-1) ^ 2 * d) :=
    Bridge.of_hasDerivAt (((hasDerivAt_pow 3 _).add ((Bridge.to_hasDerivAt hd).fun_pow 3)
      ).congr_deriv (by norm_num))
  have := deriv_unique h1 (deriv_zero_of_eq_near hη heq)
  rw [hf] at this
  norm_num at this
  linarith

/-- Problem 15: the tangent line to `3x³ + 4x²y − xy² + 2y³ = 4` at `(−1, 1)` is
horizontal (`y = 1`). -/
theorem problem15 {f : ℝ → ℝ} {d η : ℝ} (hη : 0 < η) (hd : HasDerivAtPoint f (-1) d)
    (heq : ∀ y, |y - -1| < η → 3 * y ^ 3 + 4 * y ^ 2 * f y - y * f y ^ 2 + 2 * f y ^ 3 = 4)
    (hf : f (-1) = 1) : d = 0 := by
  have F := Bridge.to_hasDerivAt hd
  have h1 : HasDerivAtPoint (fun y => 3 * y ^ 3 + 4 * y ^ 2 * f y - y * f y ^ 2 + 2 * f y ^ 3)
      (-1) _ :=
    Bridge.of_hasDerivAt (((((hasDerivAt_pow 3 (-1:ℝ)).const_mul 3).add
      (((hasDerivAt_pow 2 (-1:ℝ)).const_mul 4).mul F)).sub
      ((hasDerivAt_id' (-1:ℝ)).mul (F.fun_pow 2))).add ((F.fun_pow 3).const_mul 2))
  have := deriv_unique h1 (deriv_zero_of_eq_near hη heq)
  rw [hf] at this
  norm_num at this
  linarith

/-! ## Problems 18–20 -/

/-- Problem 18: if `F' = f` and `g = f⁻¹`, then `G(x) = x g(x) − F(g(x))` has
`G' = g`.  (Only `f(g(x)) = x` and the differentiability of `g` are used.) -/
theorem problem18 {f F g : ℝ → ℝ} {x e : ℝ} (hg : HasDerivAtPoint g x e)
    (hF : HasDerivAtPoint F (g x) (f (g x))) (hfg : f (g x) = x) :
    HasDerivAtPoint (fun x => x * g x - F (g x)) x (g x) := by
  have := sub_deriv (Chapter10.theorem4 (Chapter10.theorem2 x) hg) (Chapter10.theorem9 hg hF)
  rw [hfg, show 1 * g x + x * e - x * e = g x by ring] at this
  exact this

/-- Problem 19(i): if `h' = sin²(sin(x + 1))` and `h(0) = 3`, then
`(h⁻¹)'(3) = 1/sin²(sin 1)`. -/
theorem problem19_i {h g : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hd : ∀ x, HasDerivAtPoint h x (Real.sin (Real.sin (x + 1)) ^ 2))
    (hgf : ∀ y, |y - 3| < η → h (g y) = y) (hg3 : g 3 = 0) (hgc : ContinuousAtPoint g 3) :
    HasDerivAtPoint g 3 (1 / Real.sin (Real.sin 1) ^ 2) := by
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hs1' : Real.sin 1 < Real.pi := lt_of_le_of_lt (Real.sin_le_one 1) (by linarith [Real.pi_gt_three])
  have hss : 0 < Real.sin (Real.sin 1) := Real.sin_pos_of_pos_of_lt_pi hs1 hs1'
  have := theorem5 hη hgf hg3 hgc (hd 0) (by rw [zero_add]; positivity)
  rwa [zero_add] at this

/-- Problem 19(ii): for `β(x) = h(x + 1)`, `(β⁻¹)'(3)` is the same number. -/
theorem problem19_ii {h g : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hd : ∀ x, HasDerivAtPoint h x (Real.sin (Real.sin (x + 1)) ^ 2))
    (hgf : ∀ y, |y - 3| < η → h (g y + 1) = y) (hg3 : g 3 = -1) (hgc : ContinuousAtPoint g 3) :
    HasDerivAtPoint g 3 (1 / Real.sin (Real.sin 1) ^ 2) := by
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hs1' : Real.sin 1 < Real.pi := lt_of_le_of_lt (Real.sin_le_one 1) (by linarith [Real.pi_gt_three])
  have hss : 0 < Real.sin (Real.sin 1) := Real.sin_pos_of_pos_of_lt_pi hs1 hs1'
  have hβ : HasDerivAtPoint (fun x => h (x + 1)) (-1) (Real.sin (Real.sin 1) ^ 2) := by
    have hl : HasDerivAtPoint (fun x : ℝ => x + 1) (-1) 1 := by
      simpa using hasDeriv_linear 1 1 (-1)
    have := Chapter10.theorem9 hl (hd ((fun x : ℝ => x + 1) (-1)))
    norm_num at this
    exact this
  exact theorem5 (f := fun x => h (x + 1)) hη hgf hg3 hgc hβ (by positivity)

/-- Problem 20: `(f⁻¹)'' = −f''(f⁻¹)/[f'(f⁻¹)]³`: differentiate
`(f⁻¹)' = 1/f'(f⁻¹)`. -/
theorem problem20 {f' f'' g : ℝ → ℝ} {x e : ℝ} (hg : HasDerivAtPoint g x e)
    (hf' : HasDerivAtPoint f' (g x) (f'' (g x))) (hne : f' (g x) ≠ 0) (he : e = 1 / f' (g x)) :
    HasDerivAtPoint (fun y => 1 / f' (g y)) x (-f'' (g x) / f' (g x) ^ 3) := by
  have := Chapter10.theorem7 (Chapter10.theorem9 hg hf') hne
  rw [show -(f'' (g x) * e) / (f' ∘ g) x ^ 2 = -f'' (g x) / f' (g x) ^ 3 by
    rw [he, Function.comp_apply]; field_simp] at this
  exact this

/-! ## Problems 22, 23 and 25 -/

/-- Problem 22(a): an increasing and a decreasing function meet at most once. -/
theorem problem22_a {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictAnti g) {x y : ℝ}
    (hx : f x = g x) (hy : f y = g y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hf h; have := hg h; linarith
  · have := hf h; have := hg h; linarith

/-- Problem 22(b): continuous increasing `x` and `x + sin(πx)/(2π)` agree exactly
at the integers. -/
theorem problem22_b :
    StrictMono (fun x : ℝ => x + Real.sin (π * x) / (2 * π)) ∧
      Continuous (fun x : ℝ => x + Real.sin (π * x) / (2 * π)) ∧
      ∀ x : ℝ, x = x + Real.sin (π * x) / (2 * π) ↔ ∃ n : ℤ, x = n := by
  have hπ : 0 < π := Real.pi_pos
  refine ⟨?_, by fun_prop, fun x => ?_⟩
  · have hd : ∀ x : ℝ, HasDerivAtPoint (fun x => x + Real.sin (π * x) / (2 * π)) x
        (1 + Real.cos (π * x) / 2) := fun x =>
      Bridge.of_hasDerivAt (((hasDerivAt_id' x).add
        ((((hasDerivAt_id' x).const_mul π).sin).div_const (2 * π))).congr_deriv
        (by field_simp))
    intro u v huv
    obtain ⟨ξ, -, h⟩ := mvt_global hd huv
    have : 0 < 1 + Real.cos (π * ξ) / 2 := by linarith [Real.neg_one_le_cos (π * ξ)]
    nlinarith [mul_pos this (sub_pos.mpr huv)]
  · constructor
    · intro h
      have hs : Real.sin (π * x) = 0 := by
        have : Real.sin (π * x) / (2 * π) = 0 := by linarith
        rcases div_eq_zero_iff.mp this with h' | h'
        · exact h'
        · exact absurd h' (by positivity)
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
      exact ⟨n, by nlinarith [mul_left_cancel₀ hπ.ne' (show π * x = π * n by rw [← hn]; ring)]⟩
    · rintro ⟨n, rfl⟩
      rw [show π * (n:ℝ) = (n:ℝ) * π by ring, Real.sin_int_mul_pi, zero_div, add_zero]

/-- Problem 22(c): a continuous increasing and a continuous decreasing function
on `ℝ` that never meet. -/
theorem problem22_c :
    StrictMono (fun x => -Real.exp (-x)) ∧ StrictAnti (fun x => Real.exp (-x)) ∧
      ∀ x, -Real.exp (-x) ≠ Real.exp (-x) := by
  refine ⟨fun u v h => ?_, fun u v h => ?_, fun x h => ?_⟩
  · show -Real.exp (-u) < -Real.exp (-v)
    have := Real.exp_lt_exp.mpr (show -v < -u by linarith)
    linarith
  · exact Real.exp_lt_exp.mpr (show -v < -u by linarith)
  · have := Real.exp_pos (-x); linarith

/-- Problem 23(a): a continuous `f` with `f = f⁻¹` has a fixed point. -/
theorem problem23_a {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (hff : ∀ x, f (f x) = x) :
    ∃ x, f x = x := by
  by_cases h0 : f 0 = 0
  · exact ⟨0, h0⟩
  -- `f(x) − x` is `f(0)` at `0` and `−f(0)` at `f(0)`
  have hφ : ∀ a b, ContinuousOnIcc (fun t => f t - t) a b := fun a b t _ =>
    Chapter06.theorem1_add (hc t) (theorem1_mul (const_continuous (-1) t) (id_continuous t))
      |> fun h => by simpa [sub_eq_add_neg] using h
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · obtain ⟨x, -, hx⟩ := Chapter07.theorem5 (f := fun t => f t - t) (c := 0) hneg (hφ _ _)
      ⟨by show f 0 - 0 < 0; linarith, by show 0 < f (f 0) - f 0; rw [hff]; linarith⟩
    exact ⟨x, by linarith [hx]⟩
  · obtain ⟨x, -, hx⟩ := Chapter07.theorem5 (f := fun t => f t - t) (c := 0) hpos (hφ _ _)
      ⟨by show f (f 0) - f 0 < 0; rw [hff]; linarith, by show 0 < f 0 - 0; linarith⟩
    exact ⟨x, by linarith [hx]⟩

/-- Problem 23(b): `f(x) = −x` equals its own inverse and fixes only `0`. -/
theorem problem23_b : (∀ x : ℝ, -(-x) = x) ∧ ∀ x : ℝ, -x = x ↔ x = 0 :=
  ⟨fun x => neg_neg x, fun x => ⟨fun h => by linarith, fun h => by rw [h, neg_zero]⟩⟩

/-- Problem 23(c): an increasing `f` with `f = f⁻¹` is the identity. -/
theorem problem23_c {f : ℝ → ℝ} (hf : StrictMono f) (hff : ∀ x, f (f x) = x) (x : ℝ) : f x = x := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hf h; rw [hff] at this; linarith
  · have := hf h; rw [hff] at this; linarith

/-- Problem 25(a): nondecreasing but not increasing means constant on some
interval. -/
theorem problem25_a {f : ℝ → ℝ} (hmono : Monotone f) (hnot : ¬ StrictMono f) :
    ∃ a b, a < b ∧ ∀ x ∈ Icc a b, f x = f a := by
  simp only [StrictMono, not_forall, not_lt] at hnot
  obtain ⟨a, b, hab, hba⟩ := hnot
  refine ⟨a, b, hab, fun x hx => le_antisymm ?_ (hmono hx.1)⟩
  exact le_trans (hmono hx.2) hba

/-- Problem 25(b): a differentiable nondecreasing function has `f' ≥ 0`. -/
theorem problem25_b {f : ℝ → ℝ} (hmono : Monotone f) {x d : ℝ} (hd : HasDerivAtPoint f x d) :
    0 ≤ d := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hq⟩ := hd (-d) (by linarith)
  have q : |(f (x + δ / 2) - f x) / (δ / 2) - d| < -d :=
    hq (δ / 2) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
      (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
  have h1 : 0 ≤ (f (x + δ / 2) - f x) / (δ / 2) :=
    div_nonneg (sub_nonneg.mpr (hmono (by linarith))) (by linarith)
  linarith [(abs_lt.mp q).2]

/-- Problem 25(c): `f' ≥ 0` everywhere means nondecreasing. -/
theorem problem25_c {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hpos : ∀ x, 0 ≤ f' x) : Monotone f := by
  intro u v huv
  rcases eq_or_lt_of_le huv with h | h
  · rw [h]
  · obtain ⟨ξ, -, hξ⟩ := mvt_global hd h
    nlinarith [mul_nonneg (hpos ξ) (sub_nonneg.mpr huv)]

end Chapter12
end Spivak
