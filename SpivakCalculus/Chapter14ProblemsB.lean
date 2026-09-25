/-
# Spivak, *Calculus*, Chapter 14: Problems (continued)

The problems of Chapter 14 not covered in `Chapter14Problems`.  Integrals are
Spivak's (Darboux) integrals of Chapter 13 and derivatives are `HasDerivAtPoint`.

Besides the problems themselves this file develops a few general tools:

* the First Fundamental Theorem with an arbitrary base point (`ftc_at`, `F_deriv`)
  and the continuity of `x ↦ ∫ₐˣ f` (`F_cont`);
* one-sided difference quotients via the Mean Value Theorem, and a "corner"
  criterion for non-differentiability (`right_quot`, `left_quot`, `corner`);
* the lower/upper integral estimates of Chapter 14 used to show that functions
  which are small off a finite set have integral `0` (`upper_finite`), that
  modifying a function at the ends of an interval does not change its integral
  (`int_congr_Ioo`), and that bounded functions continuous except at one point
  are integrable (`integrable_of_cont_off`);
* Problem 13-21 (the integral of an inverse function), proved directly;
* improper integrals, defined through Spivak's limits `ApproachesAtTop`,
  `ApproachesAtBot`, `ApproachesAbove`, `ApproachesBelow` of Chapter 5 applied to
  Chapter 13 integrals (`ImpTop`, `ImpBot`, `ImpBoth`, `ImpLeft`, `ImpRight`).
-/
import SpivakCalculus.Chapter14Problems
import SpivakCalculus.Chapter12Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter14

open Set Chapter05 Chapter06 Chapter09 Chapter13 Filter Topology

/-! ## General tools -/

/-- The First Fundamental Theorem with an arbitrary base point `a ∈ [p, q]`. -/
theorem ftc_at {f : ℝ → ℝ} {p q a x : ℝ} (hf : Integrable f p q) (ha : a ∈ Icc p q)
    (hx : x ∈ Ioo p q) (hc : ContinuousAtPoint f x) :
    HasDerivAtPoint (fun y => integral f a y) x (f x) := by
  have hF := Chapter14.theorem1 hf hx hc
  have h := Chapter10.sub_deriv hF (Chapter10.theorem1 (integral f p a) x)
  rw [sub_zero] at h
  refine problem21_b (δ := min (x - p) (q - x)) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    (fun y hy => ?_) h
  have h1 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [abs_lt] at h1 h2
  have := integral_add_general hf ⟨le_rfl, (hx.1.trans hx.2).le⟩ ⟨by linarith, by linarith⟩ ha
    (a := p) (b := y) (c := a)
  show integral f p y - integral f p a = integral f a y
  linarith

/-- `f` is integrable on every closed interval. -/
def LocInt (f : ℝ → ℝ) : Prop := ∀ p q, p < q → Integrable f p q

theorem locInt_of_cont {f : ℝ → ℝ} (hf : Cont f) : LocInt f := fun _ _ h => integrable_of_cont hf h

/-- `F(x) = ∫ₐˣ f` has `F'(x) = f(x)` wherever `f` is continuous. -/
theorem F_deriv {f : ℝ → ℝ} (hf : LocInt f) (a : ℝ) {x : ℝ} (hc : ContinuousAtPoint f x) :
    HasDerivAtPoint (fun y => integral f a y) x (f x) :=
  ftc_at (hf (min a x - 1) (max a x + 1) (by linarith [min_le_left a x, le_max_left a x]))
    ⟨by linarith [min_le_left a x], by linarith [le_max_left a x]⟩
    ⟨by linarith [min_le_right a x], by linarith [le_max_right a x]⟩ hc

/-- `F(x) = ∫ₐˣ f` is continuous everywhere (Theorem 13-8). -/
theorem F_cont {f : ℝ → ℝ} (hf : LocInt f) (a x : ℝ) :
    ContinuousAtPoint (fun y => integral f a y) x := by
  have hpq : min a x - 1 < max a x + 1 := by linarith [min_le_left a x, le_max_left a x]
  have hI := hf _ _ hpq
  have haI : a ∈ Icc (min a x - 1) (max a x + 1) :=
    ⟨by linarith [min_le_left a x], by linarith [le_max_left a x]⟩
  have hxI : x ∈ Icc (min a x - 1) (max a x + 1) :=
    ⟨by linarith [min_le_right a x], by linarith [le_max_right a x]⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Chapter13.theorem8 hI x hxI ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun y hy => ?_⟩
  have hy1 : |y - x| < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [abs_lt] at hy2
  have hyI : y ∈ Icc (min a x - 1) (max a x + 1) :=
    ⟨by linarith [min_le_right a x], by linarith [le_max_right a x]⟩
  have e1 := integral_add_general hI ⟨le_rfl, hpq.le⟩ hyI haI
  have e2 := integral_add_general hI ⟨le_rfl, hpq.le⟩ hxI haI
  have h' := h y hyI hy1
  show |integral f a y - integral f a x| < ε
  have : integral f a y - integral f a x =
      integral f (min a x - 1) y - integral f (min a x - 1) x := by linarith
  rw [this]; exact h'

/-- A limit from the right agrees with the two-sided limit. -/
theorem above_unique {g : ℝ → ℝ} {d R : ℝ} (hd : ApproachesLimit g 0 d)
    (hR : ApproachesAbove g 0 R) : d = R := by
  by_contra hne
  have hε : 0 < |d - R| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨δ1, hδ1, h1⟩ := hd _ hε
  obtain ⟨δ2, hδ2, h2⟩ := hR _ hε
  have hpos : 0 < min δ1 δ2 / 2 := by positivity
  have a1 := h1 (min δ1 δ2 / 2) (by rw [sub_zero, abs_of_pos hpos]; exact hpos)
    (by rw [sub_zero, abs_of_pos hpos]; linarith [min_le_left δ1 δ2])
  have a2 := h2 (min δ1 δ2 / 2) (by linarith) (by linarith [min_le_right δ1 δ2])
  have := abs_sub_le d (g (min δ1 δ2 / 2)) R
  rw [abs_sub_comm d (g (min δ1 δ2 / 2))] at this
  linarith

/-- A limit from the left agrees with the two-sided limit. -/
theorem below_unique {g : ℝ → ℝ} {d L : ℝ} (hd : ApproachesLimit g 0 d)
    (hL : ApproachesBelow g 0 L) : d = L := by
  by_contra hne
  have hε : 0 < |d - L| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨δ1, hδ1, h1⟩ := hd _ hε
  obtain ⟨δ2, hδ2, h2⟩ := hL _ hε
  have hpos : 0 < min δ1 δ2 / 2 := by positivity
  have a1 := h1 (-(min δ1 δ2 / 2)) (by rw [sub_zero, abs_neg, abs_of_pos hpos]; exact hpos)
    (by rw [sub_zero, abs_neg, abs_of_pos hpos]; linarith [min_le_left δ1 δ2])
  have a2 := h2 (-(min δ1 δ2 / 2)) (by linarith) (by linarith [min_le_right δ1 δ2])
  have := abs_sub_le d (g (-(min δ1 δ2 / 2))) L
  rw [abs_sub_comm d (g (-(min δ1 δ2 / 2)))] at this
  linarith

/-- Right-hand difference quotients, by the Mean Value Theorem: if `F` is continuous,
`F' = d` just to the right of `c` and `d → R` from the right, then
`(F(c + h) - F(c))/h → R` as `h → 0⁺`. -/
theorem right_quot {F d : ℝ → ℝ} {c δ₀ R : ℝ} (hδ₀ : 0 < δ₀) (hF : ∀ y, ContinuousAtPoint F y)
    (hd : ∀ y, c < y → y < c + δ₀ → HasDerivAtPoint F y (d y)) (hR : ApproachesAbove d c R) :
    ApproachesAbove (fun h => (F (c + h) - F c) / h) 0 R := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hR ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun h' h1 h2 => ?_⟩
  rw [sub_zero] at h1 h2
  obtain ⟨ξ, hξ, e⟩ := Chapter11.theorem4 (show c < c + h' by linarith) (fun y _ => hF y)
    (fun y hy => hd y hy.1 (by linarith [hy.2, min_le_right δ δ₀]))
  have := h ξ (by linarith [hξ.1]) (by linarith [hξ.2, min_le_left δ δ₀])
  show |(F (c + h') - F c) / h' - R| < ε
  rwa [e, show c + h' - c = h' by ring] at this

/-- Left-hand difference quotients, by the Mean Value Theorem. -/
theorem left_quot {F d : ℝ → ℝ} {c δ₀ L : ℝ} (hδ₀ : 0 < δ₀) (hF : ∀ y, ContinuousAtPoint F y)
    (hd : ∀ y, c - δ₀ < y → y < c → HasDerivAtPoint F y (d y)) (hL : ApproachesBelow d c L) :
    ApproachesBelow (fun h => (F (c + h) - F c) / h) 0 L := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hL ε hε
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun h' h1 h2 => ?_⟩
  rw [zero_sub] at h1 h2
  obtain ⟨ξ, hξ, e⟩ := Chapter11.theorem4 (show c + h' < c by linarith) (fun y _ => hF y)
    (fun y hy => hd y (by linarith [hy.1, min_le_right δ δ₀]) hy.2)
  have := h ξ (by linarith [hξ.2]) (by linarith [hξ.1, min_le_left δ δ₀])
  show |(F (c + h') - F c) / h' - L| < ε
  have e2 : (F c - F (c + h')) / (c - (c + h')) = (F (c + h') - F c) / h' := by
    rw [show c - (c + h') = -h' by ring, div_neg, ← neg_div, neg_sub]
  rwa [e, e2] at this

/-- Different one-sided limits of the difference quotients rule out a derivative. -/
theorem not_diff_of_quot {F : ℝ → ℝ} {c L R : ℝ}
    (hR : ApproachesAbove (fun h => (F (c + h) - F c) / h) 0 R)
    (hL : ApproachesBelow (fun h => (F (c + h) - F c) / h) 0 L) (hne : L ≠ R) :
    ¬ DifferentiableAtPoint F c := by
  rintro ⟨d, hd⟩
  exact hne ((below_unique hd hL).symm.trans (above_unique hd hR))

theorem const_above (a R : ℝ) : ApproachesAbove (fun _ => R) a R :=
  fun ε hε => ⟨1, one_pos, fun x _ _ => by simpa using hε⟩

theorem const_below (a L : ℝ) : ApproachesBelow (fun _ => L) a L :=
  fun ε hε => ⟨1, one_pos, fun x _ _ => by simpa using hε⟩

/-- A corner: a continuous `F` with `F' = L` just left of `c` and `F' = R ≠ L` just
right of `c` is not differentiable at `c`. -/
theorem corner {F : ℝ → ℝ} {c δ L R : ℝ} (hδ : 0 < δ) (hF : ∀ y, ContinuousAtPoint F y)
    (hR : ∀ y, c < y → y < c + δ → HasDerivAtPoint F y R)
    (hL : ∀ y, c - δ < y → y < c → HasDerivAtPoint F y L) (hne : L ≠ R) :
    ¬ DifferentiableAtPoint F c :=
  not_diff_of_quot (right_quot (d := fun _ => R) hδ hF hR (const_above c R))
    (left_quot (d := fun _ => L) hδ hF hL (const_below c L)) hne

/-- A function constant near `x` is continuous at `x`. -/
theorem cont_of_locconst {f : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ) (h : ∀ y, |y - x| < δ → f y = f x) :
    ContinuousAtPoint f x :=
  fun ε hε => ⟨δ, hδ, fun y hy => by rw [h y hy, sub_self, abs_zero]; exact hε⟩

/-- A function with derivative `0` on an interval is constant there. -/
theorem const_on {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : ∀ x ∈ S, HasDerivAtPoint g x 0) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : g x = g y := by
  have key : ∀ u v, u ∈ S → v ∈ S → u ≤ v → g v = g u := fun u v hu hv huv =>
    Chapter11.corollary1 (f' := fun _ => 0) huv
      (fun t ht => Chapter09.theorem1 ⟨_, hg t (hS.out hu hv ht)⟩)
      (fun t ht => hg t (hS.out hu hv ⟨ht.1.le, ht.2.le⟩)) (fun _ _ => rfl)
  rcases le_total x y with h | h
  · exact (key x y hx hy h).symm
  · exact key y x hy hx h

/-- Functions with the same derivative on an interval differ by a constant there. -/
theorem same_deriv_on {g h d : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : ∀ x ∈ S, HasDerivAtPoint g x (d x)) (hh : ∀ x ∈ S, HasDerivAtPoint h x (d x))
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : g x - h x = g y - h y :=
  const_on (g := fun t => g t - h t) hS (fun t ht => by
    have := Chapter10.sub_deriv (hg t ht) (hh t ht); rwa [sub_self] at this) hx hy

/-- A positive derivative on an interval makes a function increasing there. -/
theorem strictMonoOn_of_deriv {f d : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hf : ∀ x ∈ S, HasDerivAtPoint f x (d x)) (hd : ∀ x ∈ S, 0 < d x) : StrictMonoOn f S :=
  fun u hu v hv huv => Chapter11.corollary3_increasing (a := u) (b := v)
    (fun t ht => Chapter09.theorem1 ⟨_, hf t (hS.out hu hv ht)⟩)
    (fun t ht => hf t (hS.out hu hv ⟨ht.1.le, ht.2.le⟩))
    (fun t ht => hd t (hS.out hu hv ⟨ht.1.le, ht.2.le⟩)) ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv

theorem strictMono_of_deriv {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (d x))
    (hd : ∀ x, 0 < d x) : StrictMono f := fun u v huv =>
  strictMonoOn_of_deriv (S := univ) ordConnected_univ (fun x _ => hf x) (fun x _ => hd x)
    (mem_univ u) (mem_univ v) huv

/-- The Second Fundamental Theorem, for `f` continuous everywhere, in either order. -/
theorem ftc2_all {f G : ℝ → ℝ} (hf : Cont f) (hG : ∀ x, HasDerivAtPoint G x (f x)) (a b : ℝ) :
    integral f a b = G b - G a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact corollary h (fun x _ => hf x) (fun x _ => hG x)
  · simp [integral_self]
  · rw [integral_swap, corollary h (fun x _ => hf x) (fun x _ => hG x)]; ring

/-- The Second Fundamental Theorem, for `f` integrable on every interval. -/
theorem ftc2_loc {f G : ℝ → ℝ} (hf : LocInt f) (hG : ∀ x, HasDerivAtPoint G x (f x)) (a b : ℝ) :
    integral f a b = G b - G a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Chapter14.theorem2 h (hf a b h) (fun x _ => hG x)
  · simp [integral_self]
  · rw [integral_swap, Chapter14.theorem2 h (hf b a h) (fun x _ => hG x)]; ring

theorem cont_add {f g : ℝ → ℝ} (hf : Cont f) (hg : Cont g) : Cont (fun x => f x + g x) :=
  fun x => Chapter06.theorem1_add (hf x) (hg x)

theorem cont_const (c : ℝ) : Cont (fun _ => c) := fun _ => Bridge.of_continuousAt continuousAt_const

theorem cont_cmul {f : ℝ → ℝ} (c : ℝ) (hf : Cont f) : Cont (fun x => c * f x) :=
  cont_mul (cont_const c) hf

theorem hasDeriv_one_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => 1 / x) x (-1 / x ^ 2) := by
  have h := Chapter10.theorem7 (Chapter10.theorem2 x) hx
  simpa using h

/-! ## Problem 1 -/

theorem cont_sin3 : Cont (fun t => Real.sin t ^ 3) := fun t => Bridge.of_continuousAt (by fun_prop)

/-- Problem 1(i): `d/dx ∫ₐ^{x³} sin³ t dt = sin³(x³) · 3x²`. -/
theorem problem1_i (a x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun t => Real.sin t ^ 3) a (x ^ 3)) x
      (Real.sin (x ^ 3) ^ 3 * (3 * x ^ 2)) := by
  have h := Chapter10.theorem9 (Chapter10.theorem6 x 3) (ftc_global cont_sin3 a (x ^ 3))
  simp only [Function.comp_def] at h
  convert h using 1
  norm_num

/-- Problem 1(ii): `d/dx ∫₃^{∫₁ˣ sin³} 1/(1 + sin⁶ t + t²) dt
= 1/(1 + sin⁶(∫₁ˣ sin³) + (∫₁ˣ sin³)²) · sin³ x`. -/
theorem problem1_ii (x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun t => 1 / (1 + Real.sin t ^ 6 + t ^ 2)) 3
      (integral (fun t => Real.sin t ^ 3) 1 x)) x
      (1 / (1 + Real.sin (integral (fun t => Real.sin t ^ 3) 1 x) ^ 6 +
        integral (fun t => Real.sin t ^ 3) 1 x ^ 2) * Real.sin x ^ 3) := by
  have hc : Cont (fun t => 1 / (1 + Real.sin t ^ 6 + t ^ 2)) := fun t =>
    Bridge.of_continuousAt (continuousAt_const.div (by fun_prop) (by positivity))
  have h := Chapter10.theorem9 (ftc_global cont_sin3 1 x) (ftc_global hc 3 _)
  simp only [Function.comp_def] at h
  exact h

/-- Problem 1(vi): `d/dx sin(∫₀ˣ sin(∫₀ʸ sin³ t dt) dy)
= cos(∫₀ˣ sin(∫₀ʸ sin³)) · sin(∫₀ˣ sin³)`. -/
theorem problem1_vi (x : ℝ) :
    HasDerivAtPoint
      (fun x => Real.sin (integral (fun y => Real.sin (integral (fun t => Real.sin t ^ 3) 0 y)) 0 x)) x
      (Real.cos (integral (fun y => Real.sin (integral (fun t => Real.sin t ^ 3) 0 y)) 0 x) *
        Real.sin (integral (fun t => Real.sin t ^ 3) 0 x)) := by
  have hc : Cont (fun y => Real.sin (integral (fun t => Real.sin t ^ 3) 0 y)) :=
    cont_of_deriv (fun y => Chapter10.sin_comp (ftc_global cont_sin3 0 y))
  exact Chapter10.sin_comp (ftc_global hc 0 x)

/-- Problem 1(vii): for `F(x) = ∫₁ˣ 1/t dt` (`x > 0`) and any inverse `g = F⁻¹`,
`(F⁻¹)'(F(x)) = x = F⁻¹(F(x))`, i.e. `(F⁻¹)' = F⁻¹`. -/
theorem problem1_vii {g : ℝ → ℝ} (hg : ∀ x, 0 < x → g (integral (fun t => 1 / t) 1 x) = x)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint g (integral (fun t => 1 / t) 1 x) (g (integral (fun t => 1 / t) 1 x)) := by
  rw [hg x hx]
  have hmono : StrictMonoOn (fun x => integral (fun t => 1 / t) 1 x) (Ioi 0) :=
    strictMonoOn_of_deriv ordConnected_Ioi (fun y hy => problem19_F hy)
      (fun y hy => by simp only [mem_Ioi] at hy; positivity)
  have h := Chapter12.theorem5' (I := Ioi 0) ordConnected_Ioi
    (fun y hy => Chapter09.theorem1 ⟨_, problem19_F hy⟩) hmono.injOn (fun y hy => hg y hy)
    (a := x) (η := x / 2) (by positivity) (fun y hy => by simp only [mem_Ioi]; linarith [hy.1])
    (problem19_F hx) (by positivity)
  rwa [one_div_one_div] at h

theorem cont_arcsin_integrand {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    ContinuousAtPoint (fun t => 1 / Real.sqrt (1 - t ^ 2)) t := by
  have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact Bridge.of_continuousAt (continuousAt_const.div (by fun_prop) (Real.sqrt_pos.mpr this).ne')

theorem deriv_arcsin_integral {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAtPoint (fun x => integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) 0 x) x
      (1 / Real.sqrt (1 - x ^ 2)) :=
  ftc_open (p := -1) (q := 1) (fun y hy => cont_arcsin_integrand hy) ⟨by norm_num, by norm_num⟩ hx

/-- Problem 1(viii): for `F(x) = ∫₀ˣ 1/√(1 - t²) dt` on `(-1, 1)` and any inverse
`g = F⁻¹`, `(F⁻¹)'(y) = √(1 - (F⁻¹(y))²)` at every `y = F(x)`. -/
theorem problem1_viii {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo (-1:ℝ) 1, g (integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) 0 x) = x)
    {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAtPoint g (integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) 0 x)
      (Real.sqrt (1 - g (integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) 0 x) ^ 2)) := by
  rw [hg x hx]
  have hpos : ∀ y ∈ Ioo (-1:ℝ) 1, 0 < 1 / Real.sqrt (1 - y ^ 2) := fun y hy => by
    have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    positivity
  have hmono : StrictMonoOn (fun x => integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) 0 x)
      (Ioo (-1) 1) :=
    strictMonoOn_of_deriv ordConnected_Ioo (fun y hy => deriv_arcsin_integral hy) hpos
  have hη : 0 < min (x + 1) (1 - x) / 2 := by
    have := lt_min (show 0 < x + 1 by linarith [hx.1]) (show 0 < 1 - x by linarith [hx.2])
    linarith
  have h := Chapter12.theorem5' (I := Ioo (-1) 1) ordConnected_Ioo
    (fun y hy => Chapter09.theorem1 ⟨_, deriv_arcsin_integral hy⟩) hmono.injOn
    (fun y hy => hg y hy) (a := x) (η := min (x + 1) (1 - x) / 2) hη
    (fun y hy => ⟨by linarith [hy.1, min_le_left (x + 1) (1 - x)],
      by linarith [hy.2, min_le_right (x + 1) (1 - x)]⟩)
    (deriv_arcsin_integral hx) (hpos x hx).ne'
  rwa [one_div_one_div] at h

/-! ## Problem 3(c) -/

/-- "`F'` exists near `c` and is continuous at `c`." -/
def DerivContAt (F : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ D : ℝ → ℝ, ∃ δ > 0, (∀ x, |x - c| < δ → HasDerivAtPoint F x (D x)) ∧ ContinuousAtPoint D c

/-- Problem 3(c) (true): if `f'` is continuous at `c ∈ (a, b)` (so `f'` exists near `c`),
then `F(x) = ∫ₐˣ f` has a derivative near `c` (namely `f`), continuous at `c`. -/
theorem problem3_c {f f' : ℝ → ℝ} {a b c δ : ℝ} (hf : Integrable f a b) (hc : c ∈ Ioo a b)
    (hδ : 0 < δ) (hd : ∀ x, |x - c| < δ → HasDerivAtPoint f x (f' x))
    (hf'c : ContinuousAtPoint f' c) : DerivContAt (fun x => integral f a x) c := by
  refine ⟨f, min δ (min (c - a) (b - c)),
    lt_min hδ (lt_min (by linarith [hc.1]) (by linarith [hc.2])),
    fun x hx => ?_, Chapter09.theorem1 ⟨_, hd c (by simpa using hδ)⟩⟩
  have h1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := lt_of_lt_of_le (lt_of_lt_of_le hx (min_le_right _ _)) (min_le_left _ _)
  have h3 := lt_of_lt_of_le (lt_of_lt_of_le hx (min_le_right _ _)) (min_le_right _ _)
  rw [abs_lt] at h2 h3
  exact Chapter14.theorem1 hf ⟨by linarith, by linarith⟩ (Chapter09.theorem1 ⟨_, hd x h1⟩)

/-! ## Problem 4 -/

theorem cont_inv_one_add_sq : Cont (fun t => 1 / (1 + t ^ 2)) := fun t =>
  Bridge.of_continuousAt (continuousAt_const.div (by fun_prop) (by positivity))

/-- Problem 4(i): the derivative of `∫₀ˣ 1/(1 + t²) dt + ∫₀^{1/x} 1/(1 + t²) dt` is `0` for
`x ≠ 0`. -/
theorem problem4_i_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => integral (fun t => 1 / (1 + t ^ 2)) 0 x +
      integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / x)) x 0 := by
  have h := Chapter10.theorem3 (ftc_global cont_inv_one_add_sq 0 x)
    (Chapter10.theorem9 (hasDeriv_one_div hx) (ftc_global cont_inv_one_add_sq 0 (1 / x)))
  simp only [Function.comp_def] at h
  convert h using 1
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  have h2 : x ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Problem 4(i): `∫₀ˣ 1/(1 + t²) dt + ∫₀^{1/x} 1/(1 + t²) dt` does not depend on `x`
(on `x > 0`, and separately on `x < 0`). -/
theorem problem4_i_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    integral (fun t => 1 / (1 + t ^ 2)) 0 x + integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / x) =
      integral (fun t => 1 / (1 + t ^ 2)) 0 y + integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / y) :=
  const_on (g := fun x => integral (fun t => 1 / (1 + t ^ 2)) 0 x +
      integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / x)) (S := Ioi 0) ordConnected_Ioi
    (fun z hz => problem4_i_deriv (ne_of_gt hz)) hx hy

/-- Problem 4(i), on `x < 0`. -/
theorem problem4_i_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    integral (fun t => 1 / (1 + t ^ 2)) 0 x + integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / x) =
      integral (fun t => 1 / (1 + t ^ 2)) 0 y + integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / y) :=
  const_on (g := fun x => integral (fun t => 1 / (1 + t ^ 2)) 0 x +
      integral (fun t => 1 / (1 + t ^ 2)) 0 (1 / x)) (S := Iio 0) ordConnected_Iio
    (fun z hz => problem4_i_deriv (ne_of_lt hz)) hx hy

theorem sin_cos_facts {z : ℝ} (hz : z ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin z ∧ Real.sin z < 1 ∧ 0 < Real.cos z ∧ Real.cos z < 1 := by
  have hs : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
  have hc : 0 < Real.cos z := Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
  have e := Real.sin_sq_add_cos_sq z
  exact ⟨hs, by nlinarith, hc, by nlinarith⟩

/-- Problem 4(ii): `∫_{-cos x}^{sin x} 1/√(1 - t²) dt` does not depend on `x`.
**Correction to Spivak:** at the endpoints `x = 0, π/2` of `[0, π/2]` the integral runs up
to `±1`, where `1/√(1 - t²)` is unbounded, so it is only an improper integral; the
statement is proved on the open interval `(0, π/2)`. -/
theorem problem4_ii {x y : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) (hy : y ∈ Ioo 0 (Real.pi / 2)) :
    integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) (-Real.cos x) (Real.sin x) =
      integral (fun t => 1 / Real.sqrt (1 - t ^ 2)) (-Real.cos y) (Real.sin y) := by
  set k : ℝ → ℝ := fun t => 1 / Real.sqrt (1 - t ^ 2) with hk
  have hsplit : ∀ z ∈ Ioo 0 (Real.pi / 2),
      integral k (-Real.cos z) (Real.sin z) = integral k 0 (Real.sin z) - integral k 0 (-Real.cos z) := by
    intro z hz
    obtain ⟨hs, hs1, hc, hc1⟩ := sin_cos_facts hz
    have hint : Integrable k (-Real.cos z) (Real.sin z) :=
      Chapter13.theorem3 (by linarith) (fun t ht => cont_arcsin_integrand
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have := integral_add_general hint ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      ⟨by linarith, by linarith⟩ (a := -Real.cos z) (b := Real.sin z) (c := 0)
    rw [integral_swap k (-Real.cos z) 0] at this
    linarith
  have hderiv : ∀ z ∈ Ioo 0 (Real.pi / 2),
      HasDerivAtPoint (fun z => integral k 0 (Real.sin z) - integral k 0 (-Real.cos z)) z 0 := by
    intro z hz
    obtain ⟨hs, hs1, hc, hc1⟩ := sin_cos_facts hz
    have d1 := Chapter10.theorem9 (Bridge.hasDeriv_sin z)
      (deriv_arcsin_integral (x := Real.sin z) ⟨by linarith, hs1⟩)
    have d2 := Chapter10.theorem9 (Chapter10.neg_deriv (Bridge.hasDeriv_cos z))
      (deriv_arcsin_integral (x := -Real.cos z) ⟨by linarith, by linarith⟩)
    have := Chapter10.sub_deriv d1 d2
    simp only [Function.comp_def] at this
    convert this using 1
    have e1 : 1 - Real.sin z ^ 2 = Real.cos z ^ 2 := by rw [Real.cos_sq']
    have e2 : 1 - (-Real.cos z) ^ 2 = Real.sin z ^ 2 := by rw [neg_sq, Real.sin_sq]
    rw [e1, e2, Real.sqrt_sq hc.le, Real.sqrt_sq hs.le, neg_neg]
    field_simp
    ring
  rw [hsplit x hx, hsplit y hy]
  exact const_on (g := fun z => integral k 0 (Real.sin z) - integral k 0 (-Real.cos z))
    ordConnected_Ioo hderiv hx hy

/-! ## Problem 5 -/

theorem sin_sin_gt (t : ℝ) : -1 < Real.sin (Real.sin t) := by
  have h1 := Real.neg_one_le_sin t
  have h2 := Real.sin_le_one t
  have hpi := Real.pi_gt_three
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -(Real.pi / 2)) (y := Real.sin t)
    (by linarith) (by linarith) (by linarith)
  rwa [Real.sin_neg, Real.sin_pi_div_two] at this

/-- Problem 5(i): for `f(x) = ∫₀ˣ (1 + sin(sin t)) dt`, `(f⁻¹)'(0) = 1`. -/
theorem problem5_i {g : ℝ → ℝ}
    (hg : ∀ x, g (integral (fun t => 1 + Real.sin (Real.sin t)) 0 x) = x) :
    HasDerivAtPoint g 0 1 := by
  have hc : Cont (fun t => 1 + Real.sin (Real.sin t)) := fun t => Bridge.of_continuousAt (by fun_prop)
  have hpos : ∀ t, 0 < 1 + Real.sin (Real.sin t) := fun t => by linarith [sin_sin_gt t]
  have hF := ftc_global hc 0
  have hmono := strictMono_of_deriv hF hpos
  have h := Chapter12.theorem5' (I := univ) ordConnected_univ
    (fun x _ => Chapter09.theorem1 ⟨_, hF x⟩) (fun u _ v _ h => hmono.injective h)
    (fun x _ => hg x) (a := 0) (η := 1) one_pos (subset_univ _) (hF 0) (hpos 0).ne'
  simpa [integral_self] using h

/-- Problem 5(ii): for `f(x) = ∫₁ˣ cos(cos t) dt`, `(f⁻¹)'(0) = 1/cos(cos 1)`. -/
theorem problem5_ii {g : ℝ → ℝ} (hg : ∀ x, g (integral (fun t => Real.cos (Real.cos t)) 1 x) = x) :
    HasDerivAtPoint g 0 (1 / Real.cos (Real.cos 1)) := by
  have hc : Cont (fun t => Real.cos (Real.cos t)) := fun t => Bridge.of_continuousAt (by fun_prop)
  have hpos : ∀ t, 0 < Real.cos (Real.cos t) := fun t => Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.neg_one_le_cos t, Real.pi_gt_three],
      by linarith [Real.cos_le_one t, Real.pi_gt_three]⟩
  have hF := ftc_global hc 1
  have hmono := strictMono_of_deriv hF hpos
  have h := Chapter12.theorem5' (I := univ) ordConnected_univ
    (fun x _ => Chapter09.theorem1 ⟨_, hF x⟩) (fun u _ v _ h => hmono.injective h)
    (fun x _ => hg x) (a := 1) (η := 1) one_pos (subset_univ _) (hF 1) (hpos 1).ne'
  simpa [integral_self] using h

/-! ## Problem 13 -/

/-- Problem 13: `∫₀ˣ f(u)(x - u)² du = 2 ∫₀ˣ (∫₀^{u₂} (∫₀^{u₁} f(t) dt) du₁) du₂`. -/
theorem problem13 {f : ℝ → ℝ} (hf : Cont f) (x : ℝ) :
    integral (fun u => f u * (x - u) ^ 2) 0 x =
      2 * integral (fun u₂ => integral (fun u₁ => integral f 0 u₁) 0 u₂) 0 x := by
  have huf : Cont (fun u => u * f u) := cont_mul cont_id hf
  have hu2f : Cont (fun u => u ^ 2 * f u) :=
    cont_mul (fun u => Bridge.of_continuousAt (by fun_prop)) hf
  have hL : ∀ y, integral (fun u => f u * (y - u) ^ 2) 0 y = y ^ 2 * integral f 0 y +
      (-2 * y) * integral (fun u => u * f u) 0 y + integral (fun u => u ^ 2 * f u) 0 y := by
    intro y
    have e : (fun u => f u * (y - u) ^ 2) =
        fun u => (y ^ 2 * f u + (-2 * y) * (u * f u)) + u ^ 2 * f u := by funext u; ring
    rw [e, integral_add_all (cont_add (cont_cmul _ hf) (cont_cmul _ huf)) hu2f,
      integral_add_all (cont_cmul _ hf) (cont_cmul _ huf), integral_mul_all hf, integral_mul_all huf]
  have h1 : ∀ y, integral (fun u => f u * (y - u)) 0 y =
      y * integral f 0 y + (-1) * integral (fun u => u * f u) 0 y := by
    intro y
    have e : (fun u => f u * (y - u)) = fun u => y * f u + (-1) * (u * f u) := by funext u; ring
    rw [e, integral_add_all (cont_cmul _ hf) (cont_cmul _ huf), integral_mul_all hf,
      integral_mul_all huf]
  have hI1 : Cont (fun u => integral f 0 u) := cont_of_deriv (ftc_global hf 0)
  have hI2 : Cont (fun u₂ => integral (fun u₁ => integral f 0 u₁) 0 u₂) :=
    cont_of_deriv (ftc_global hI1 0)
  have hdL : ∀ y, HasDerivAtPoint (fun y => y ^ 2 * integral f 0 y +
      (-2 * y) * integral (fun u => u * f u) 0 y + integral (fun u => u ^ 2 * f u) 0 y) y
      (2 * integral (fun u₁ => integral f 0 u₁) 0 y) := by
    intro y
    have d0 := Chapter10.theorem6 y 2
    rw [show (2:ℕ) - 1 = 1 by norm_num, pow_one] at d0
    have d1 := Chapter10.theorem4 d0 (ftc_global hf 0 y)
    have d2 := Chapter10.theorem4 (Chapter10.theorem5 (-2) (Chapter10.hasDeriv_id y))
      (ftc_global huf 0 y)
    have d3 := ftc_global hu2f 0 y
    have := Chapter10.theorem3 (Chapter10.theorem3 d1 d2) d3
    convert this using 1
    rw [← problem12 hf y, h1 y]
    push_cast; ring
  have hdR : ∀ y, HasDerivAtPoint
      (fun y => 2 * integral (fun u₂ => integral (fun u₁ => integral f 0 u₁) 0 u₂) 0 y) y
      (2 * integral (fun u₁ => integral f 0 u₁) 0 y) :=
    fun y => Chapter10.theorem5 2 (ftc_global hI2 0 y)
  have := Chapter11.corollary2_global hdL hdR x
  rw [hL x]
  simp only [integral_self] at this
  linarith

/-! ## Problem 14 -/

/-- Problem 14: a function `f` with `f''' (x) = 1/√(1 + sin² x)`:
`f(x) = ∫₀ˣ (∫₀ʸ (∫₀ᶻ 1/√(1 + sin² t) dt) dz) dy`. -/
theorem problem14 :
    let h := fun t => 1 / Real.sqrt (1 + Real.sin t ^ 2)
    HasDerivAtPoint (fun x => integral (fun y => integral (fun z => integral h 0 z) 0 y) 0 x) 0
        (integral (fun z => integral h 0 z) 0 0) ∧
      ∀ x, HasDerivAtPoint (fun x => integral (fun y => integral (fun z => integral h 0 z) 0 y) 0 x) x
          (integral (fun z => integral h 0 z) 0 x) ∧
        HasDerivAtPoint (fun y => integral (fun z => integral h 0 z) 0 y) x (integral h 0 x) ∧
        HasDerivAtPoint (fun z => integral h 0 z) x (h x) := by
  intro h
  have hc : Cont h := fun t => Bridge.of_continuousAt
    (continuousAt_const.div (by fun_prop) (by positivity))
  have c2 : Cont (fun z => integral h 0 z) := cont_of_deriv (ftc_global hc 0)
  have c1 : Cont (fun y => integral (fun z => integral h 0 z) 0 y) := cont_of_deriv (ftc_global c2 0)
  exact ⟨ftc_global c1 0 0, fun x => ⟨ftc_global c1 0 x, ftc_global c2 0 x, ftc_global hc 0 x⟩⟩

/-! ## Problem 15(b) -/

/-- Problem 15(b): `f(x) = ∫₀ˣ 1 = x` is not periodic although `f' = 1` is. -/
theorem problem15_b :
    (∀ x, HasDerivAtPoint (fun x => integral (fun _ => (1:ℝ)) 0 x) x 1) ∧
      (∀ x, (fun _ : ℝ => (1:ℝ)) (x + 1) = (fun _ : ℝ => (1:ℝ)) x) ∧
      ¬ ∃ a : ℝ, a ≠ 0 ∧ ∀ x, integral (fun _ => (1:ℝ)) 0 (x + a) = integral (fun _ => (1:ℝ)) 0 x := by
  have hval : ∀ x, integral (fun _ => (1:ℝ)) 0 x = x := fun x => by
    rw [ftc2_all (cont_const 1) (G := fun x => x) (fun x => Chapter10.hasDeriv_id x)]; ring
  refine ⟨fun x => ftc_global (cont_const 1) 0 x, fun _ => rfl, ?_⟩
  rintro ⟨a, ha, h⟩
  have := h 0
  rw [hval, hval] at this
  exact ha (by linarith)

/-! ## Problem 13-21: the integral of an inverse function -/

/-- **Problem 13-21.** If `f` is increasing on `[a, b]` and `g = f⁻¹` on `[f(a), f(b)]`, then
`∫_{f(a)}^{f(b)} f⁻¹ = b f(b) - a f(a) - ∫ₐᵇ f`.  (Proof: `Φ(x) = ∫ₐˣ f + ∫_{f(a)}^{f(x)} g -
(x f(x) - a f(a))` satisfies `|Φ(y) - Φ(x)| ≤ (y - x)(f(y) - f(x))`, so summing over a
uniform partition gives `|Φ(b) - Φ(a)| ≤ (b - a)(f(b) - f(a))/n` for every `n`.) -/
theorem problem13_21 {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) :
    integral g (f a) (f b) = b * f b - a * f a - integral f a b := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hfab : f a < f b := hmono haI hbI hab
  have hfI : ∀ x ∈ Icc a b, f x ∈ Icc (f a) (f b) := fun x hx =>
    ⟨hmono.monotoneOn haI hx hx.1, hmono.monotoneOn hx hbI hx.2⟩
  have hgf : ∀ x ∈ Icc a b, g (f x) = x := fun x hx =>
    hmono.injOn (hg _ (hfI x hx)).1 hx (hg _ (hfI x hx)).2
  have hgmono : MonotoneOn g (Icc (f a) (f b)) := by
    intro y₁ h₁ y₂ h₂ hle
    by_contra hlt
    push_neg at hlt
    have := hmono (hg y₂ h₂).1 (hg y₁ h₁).1 hlt
    rw [(hg y₁ h₁).2, (hg y₂ h₂).2] at this
    linarith
  have hfint : Integrable f a b := problem20_c hmono.monotoneOn hab
  have hgint : Integrable g (f a) (f b) := problem20_c hgmono hfab
  set Φ : ℝ → ℝ := fun x => integral f a x + integral g (f a) (f x) - (x * f x - a * f a) with hΦ
  have hstep : ∀ x y, a ≤ x → x < y → y ≤ b → |Φ y - Φ x| ≤ (y - x) * (f y - f x) := by
    intro x y hx hxy hy
    have hxI : x ∈ Icc a b := ⟨hx, by linarith⟩
    have hyI : y ∈ Icc a b := ⟨by linarith, hy⟩
    have hfxy : f x < f y := hmono hxI hyI hxy
    have e1 := integral_sub_integral hfint hx hxy hy
    have e2 := integral_sub_integral hgint (hfI x hxI).1 hfxy (hfI y hyI).2
    have b1 := theorem7 hxy (integrable_sub hfint hx hxy hy) (m := f x) (M := f y)
      (fun t ht => hmono.monotoneOn hxI ⟨hx.trans ht.1, ht.2.trans hy⟩ ht.1)
      (fun t ht => hmono.monotoneOn ⟨hx.trans ht.1, ht.2.trans hy⟩ hyI ht.2)
    have b2 := theorem7 hfxy (integrable_sub hgint (hfI x hxI).1 hfxy (hfI y hyI).2)
      (m := x) (M := y)
      (fun t ht => by
        rw [← hgf x hxI]
        exact hgmono (hfI x hxI) ⟨(hfI x hxI).1.trans ht.1, ht.2.trans (hfI y hyI).2⟩ ht.1)
      (fun t ht => by
        rw [← hgf y hyI]
        exact hgmono ⟨(hfI x hxI).1.trans ht.1, ht.2.trans (hfI y hyI).2⟩ (hfI y hyI) ht.2)
    have e3 : Φ y - Φ x = integral f x y + integral g (f x) (f y) - (y * f y - x * f x) := by
      simp only [hΦ]; linarith
    rw [e3, abs_le]
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
  have hmain : ∀ n : ℕ, 0 < n → |Φ b - Φ a| ≤ (b - a) / n * (f b - f a) := by
    intro n hn
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hh : 0 < (b - a) / n := div_pos (by linarith) hnR
    have hnh : (n:ℝ) * ((b - a) / n) = b - a := by field_simp
    have hind : ∀ k : ℕ, k ≤ n →
        |Φ (a + k * ((b - a) / n)) - Φ a| ≤ (b - a) / n * (f (a + k * ((b - a) / n)) - f a) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hkn : ((k:ℝ) + 1) ≤ n := by exact_mod_cast hk
        have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
        have hb' : a + ((k:ℝ) + 1) * ((b - a) / n) ≤ b := by nlinarith
        have hs := hstep (a + k * ((b - a) / n)) (a + ((k:ℝ) + 1) * ((b - a) / n))
          (by nlinarith) (by nlinarith) hb'
        push_cast
        have tri := abs_sub_le (Φ (a + ((k:ℝ) + 1) * ((b - a) / n))) (Φ (a + k * ((b - a) / n))) (Φ a)
        have e : a + ((k:ℝ) + 1) * ((b - a) / n) - (a + k * ((b - a) / n)) = (b - a) / n := by ring
        rw [e] at hs
        linarith
    have := hind n le_rfl
    have e : a + (n:ℝ) * ((b - a) / n) = b := by rw [hnh]; ring
    rwa [e] at this
  have hΦb : Φ b = Φ a := by
    by_contra hne
    have hpos : 0 < |Φ b - Φ a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) * (f b - f a) / |Φ b - Φ a|)
    have hn0 : 0 < n := by
      have : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
      exact_mod_cast this
    have hnR : (0:ℝ) < n := by exact_mod_cast hn0
    have := hmain n hn0
    rw [div_lt_iff₀ hpos] at hn
    rw [div_mul_eq_mul_div, le_div_iff₀ hnR] at this
    nlinarith
  have hΦa : Φ a = 0 := by simp [hΦ, integral_self]
  rw [hΦa] at hΦb
  simp only [hΦ] at hΦb
  linarith

/-! ## Problem 16 -/

/-- Problem 16: `∫₀ᵇ x^{1/n} dx = n/(n + 1) · b^{1 + 1/n}`, from the Second Fundamental
Theorem with `f(x) = n/(n + 1) · x^{1 + 1/n}`. -/
theorem problem16 {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    integral (fun x => x ^ ((n:ℝ)⁻¹)) 0 b = n / (n + 1) * b ^ (1 + (n:ℝ)⁻¹) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have key := corollary (f := fun x => x ^ ((n:ℝ)⁻¹))
    (g := fun x => (n:ℝ) / (n + 1) * x ^ (1 + (n:ℝ)⁻¹)) hb
    (fun x _ => Bridge.of_continuousAt (Real.continuousAt_rpow_const x _ (Or.inr (by positivity))))
    (fun x _ => by
      have h := (Real.hasDerivAt_rpow_const (x := x) (p := 1 + (n:ℝ)⁻¹)
        (Or.inr (by linarith [inv_nonneg.mpr hnR.le]))).const_mul ((n:ℝ) / (n + 1))
      refine Bridge.of_hasDerivAt (h.congr_deriv ?_)
      rw [show 1 + (n:ℝ)⁻¹ - 1 = (n:ℝ)⁻¹ by ring]
      field_simp)
  rw [key, Real.zero_rpow (by positivity)]
  ring

/-- Problem 16, checked with Problem 13-21: with `f(x) = xⁿ` on `[0, b^{1/n}]`,
`∫₀ᵇ x^{1/n} = b · b^{1/n} - ∫₀^{b^{1/n}} xⁿ`, and this is again `n/(n + 1) · b^{1 + 1/n}`. -/
theorem problem16_check {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    integral (fun x => x ^ ((n:ℝ)⁻¹)) 0 b =
        b * b ^ ((n:ℝ)⁻¹) - integral (fun x => x ^ n) 0 (b ^ ((n:ℝ)⁻¹)) ∧
      b * b ^ ((n:ℝ)⁻¹) - integral (fun x => x ^ n) 0 (b ^ ((n:ℝ)⁻¹)) =
        n / (n + 1) * b ^ (1 + (n:ℝ)⁻¹) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set B := b ^ ((n:ℝ)⁻¹) with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos hb _
  have hBn : B ^ n = b := Real.rpow_inv_natCast_pow hb.le hn0
  have hmono : StrictMonoOn (fun x : ℝ => x ^ n) (Icc 0 B) := fun u hu v hv huv =>
    pow_lt_pow_left₀ huv hu.1 hn0
  have h := problem13_21 (f := fun x : ℝ => x ^ n) (g := fun x => x ^ ((n:ℝ)⁻¹)) hB0 hmono
    (fun y hy => by
      simp only [zero_pow hn0, hBn] at hy
      refine ⟨⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_rpow hy.1 hy.2 (by positivity)⟩, ?_⟩
      exact Real.rpow_inv_natCast_pow hy.1 hn0)
  simp only [zero_pow hn0, hBn, zero_mul, sub_zero] at h
  refine ⟨by rw [h]; ring, ?_⟩
  have e : B ^ (n + 1) = b * B := by rw [pow_succ, hBn]
  have e2 : b ^ (1 + (n:ℝ)⁻¹) = b * B := by rw [Real.rpow_add hb, Real.rpow_one]
  rw [integral_pow n hB0, e, e2, zero_pow (Nat.succ_ne_zero n)]
  push_cast
  field_simp
  ring

/-! ## Problem 17 -/

/-- Problem 17 (Problem 12-18 from Problem 13-21 and the Fundamental Theorem): if `f` is
continuous and increasing with inverse `g` and `F' = f`, then `G(y) = y g(y) - F(g(y))`
has `G' = g`.  By 13-21, `G(y) - G(0) = ∫₀ʸ g`, and `g` is continuous. -/
theorem problem17 {f F g : ℝ → ℝ} (hf : Cont f) (hmono : StrictMono f) (hfg : ∀ y, f (g y) = y)
    (hF : ∀ x, HasDerivAtPoint F x (f x)) (y : ℝ) :
    HasDerivAtPoint (fun y => y * g y - F (g y)) y (g y) := by
  have hgf : ∀ x, g (f x) = x := fun x => hmono.injective (hfg (f x))
  have hgmono : StrictMono g := fun u v huv => by
    by_contra h
    push_neg at h
    have := hmono.monotone h
    rw [hfg, hfg] at this
    linarith
  have hgc : Cont g := fun y => by
    have := Chapter12.theorem3 (f := f) (g := g) (I := univ) ordConnected_univ (fun x _ => hf x)
      (fun u _ v _ h => hmono.injective h) (fun x _ => hgf x) (a := g y) (η := 1) one_pos
      (subset_univ _)
    rwa [hfg] at this
  have key : ∀ u v, u < v → integral g u v = (v * g v - F (g v)) - (u * g u - F (g u)) := by
    intro u v huv
    have h := problem13_21 (f := f) (g := g) (a := g u) (b := g v) (hgmono huv)
      (hmono.strictMonoOn _) (fun z hz => by
        rw [hfg, hfg] at hz
        exact ⟨⟨hgmono.monotone hz.1, hgmono.monotone hz.2⟩, hfg z⟩)
    rw [hfg, hfg] at h
    rw [h, ftc2_all hf hF]
    ring
  have hG : (fun y => y * g y - F (g y)) = fun y => (0 * g 0 - F (g 0)) + integral g 0 y := by
    funext y
    rcases lt_trichotomy 0 y with h | rfl | h
    · rw [key 0 y h]; ring
    · simp [integral_self]
    · rw [integral_swap, key y 0 h]; ring
  rw [hG]
  have := Chapter10.theorem3 (Chapter10.theorem1 (0 * g 0 - F (g 0)) y) (ftc_global hgc 0 y)
  rwa [zero_add] at this

/-! ## Lower and upper integrals: tools -/

theorem upper_add' {f : ℝ → ℝ} {a b c : ℝ} (h : BddOn f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    upperInt f a b = upperInt f a c + upperInt f c b := by
  rcases hac.lt_or_eq with hac | rfl
  · rcases hcb.lt_or_eq with hcb | rfl
    · exact (lowerInt_add h hac hcb).2
    · rw [(lowerInt_self (f := f) c).2, add_zero]
  · rw [(lowerInt_self (f := f) a).2, zero_add]

theorem lower_add' {f : ℝ → ℝ} {a b c : ℝ} (h : BddOn f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    lowerInt f a b = lowerInt f a c + lowerInt f c b := by
  rcases hac.lt_or_eq with hac | rfl
  · rcases hcb.lt_or_eq with hcb | rfl
    · exact (lowerInt_add h hac hcb).1
    · rw [(lowerInt_self (f := f) c).1, add_zero]
  · rw [(lowerInt_self (f := f) a).1, zero_add]

theorem upper_le {f : ℝ → ℝ} {a b M : ℝ} (h : BddOn f a b) (hab : a ≤ b)
    (hM : ∀ x ∈ Icc a b, f x ≤ M) : upperInt f a b ≤ M * (b - a) := by
  rcases hab.lt_or_eq with hab | rfl
  · obtain ⟨K, hK⟩ := h
    exact (lowerInt_bounds hab (m := -K) (fun x hx => by linarith [neg_abs_le (f x), hK x hx]) hM).2.2
  · rw [(lowerInt_self (f := f) a).2]; simp

theorem lower_ge {f : ℝ → ℝ} {a b m : ℝ} (h : BddOn f a b) (hab : a ≤ b)
    (hm : ∀ x ∈ Icc a b, m ≤ f x) : m * (b - a) ≤ lowerInt f a b := by
  rcases hab.lt_or_eq with hab | rfl
  · obtain ⟨K, hK⟩ := h
    exact (lowerInt_bounds hab hm (M := K) (fun x hx => by linarith [le_abs_self (f x), hK x hx])).1
  · rw [(lowerInt_self (f := f) a).1]; simp

theorem lower_le_upper' {f : ℝ → ℝ} {a b : ℝ} (h : BddOn f a b) (hab : a ≤ b) :
    lowerInt f a b ≤ upperInt f a b :=
  sSup_le_sInf h hab

theorem bdd_of_bounds {f : ℝ → ℝ} {a b m M : ℝ} (h : ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M) :
    BddOn f a b :=
  ⟨max |m| |M|, fun x hx => abs_le.mpr ⟨by linarith [(h x hx).1, neg_abs_le m, le_max_left |m| |M|],
    by linarith [(h x hx).2, le_abs_self M, le_max_right |m| |M|]⟩⟩

/-- A bound for the upper integral of a function which is `≤ ε` except at the points of a
finite set `K` (and `≤ B` everywhere): each point of `K` costs at most `2ηB`. -/
theorem upper_finite {f : ℝ → ℝ} {ε η B : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hB : 0 ≤ B)
    (K : Finset ℝ) : ∀ a b, a ≤ b → BddOn f a b → (∀ x ∈ Icc a b, f x ≤ B) →
      (∀ x ∈ Icc a b, x ∉ K → f x ≤ ε) →
      upperInt f a b ≤ ε * (b - a) + 2 * η * B * (K.filter (· ∈ Icc a b)).card := by
  induction K using Finset.induction_on with
  | empty =>
    intro a b hab hbdd hB' hε'
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    exact upper_le hbdd hab (fun x hx => hε' x hx (Finset.notMem_empty x))
  | insert k K hk ih =>
    intro a b hab hbdd hB' hε'
    by_cases hkI : k ∈ Icc a b
    · have hal : a ≤ max a (k - η) := le_max_left _ _
      have hlk : max a (k - η) ≤ k := max_le hkI.1 (by linarith)
      have hkr : k ≤ min b (k + η) := le_min hkI.2 (by linarith)
      have hrb : min b (k + η) ≤ b := min_le_left _ _
      have hrl : min b (k + η) - max a (k - η) ≤ 2 * η := by
        have := le_max_right a (k - η); have := min_le_right b (k + η); linarith
      have hsplit : upperInt f a b = upperInt f a (max a (k - η)) +
          upperInt f (max a (k - η)) (min b (k + η)) + upperInt f (min b (k + η)) b := by
        rw [upper_add' hbdd hal (hlk.trans (hkr.trans hrb)),
          upper_add' (bddOn_mono hbdd hal le_rfl) (hlk.trans hkr) hrb]
        ring
      have p1 : upperInt f a (max a (k - η)) ≤ ε * (max a (k - η) - a) +
          2 * η * B * (K.filter (· ∈ Icc a (max a (k - η)))).card := by
        rcases hal.lt_or_eq with hal' | hal'
        · have hl : max a (k - η) = k - η := by
            rcases le_total a (k - η) with h | h
            · exact max_eq_right h
            · exact absurd (max_eq_left h) (ne_of_gt hal')
          apply ih a _ hal (bddOn_mono hbdd le_rfl (hlk.trans (hkr.trans hrb)))
            (fun x hx => hB' x ⟨hx.1, hx.2.trans (hlk.trans (hkr.trans hrb))⟩)
          intro x hx hxK
          apply hε' x ⟨hx.1, hx.2.trans (hlk.trans (hkr.trans hrb))⟩
          rw [Finset.mem_insert]
          push_neg
          exact ⟨by rw [hl] at hx; linarith [hx.2], hxK⟩
        · rw [← hal', (lowerInt_self (f := f) a).2, sub_self, mul_zero, zero_add]
          exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hη.le) hB) (Nat.cast_nonneg _)
      have p3 : upperInt f (min b (k + η)) b ≤ ε * (b - min b (k + η)) +
          2 * η * B * (K.filter (· ∈ Icc (min b (k + η)) b)).card := by
        rcases hrb.lt_or_eq with hrb' | hrb'
        · have hr : min b (k + η) = k + η := by
            rcases le_total b (k + η) with h | h
            · exact absurd (min_eq_left h) (ne_of_lt hrb')
            · exact min_eq_right h
          apply ih _ b hrb (bddOn_mono hbdd (hal.trans (hlk.trans hkr)) le_rfl)
            (fun x hx => hB' x ⟨(hal.trans (hlk.trans hkr)).trans hx.1, hx.2⟩)
          intro x hx hxK
          apply hε' x ⟨(hal.trans (hlk.trans hkr)).trans hx.1, hx.2⟩
          rw [Finset.mem_insert]
          push_neg
          exact ⟨by rw [hr] at hx; linarith [hx.1], hxK⟩
        · rw [hrb', (lowerInt_self (f := f) b).2, sub_self, mul_zero, zero_add]
          exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hη.le) hB) (Nat.cast_nonneg _)
      have p2 : upperInt f (max a (k - η)) (min b (k + η)) ≤
          B * (min b (k + η) - max a (k - η)) :=
        upper_le (bddOn_mono hbdd hal hrb) (hlk.trans hkr)
          (fun x hx => hB' x ⟨hal.trans hx.1, hx.2.trans hrb⟩)
      have hcard : (K.filter (· ∈ Icc a (max a (k - η)))).card +
          (K.filter (· ∈ Icc (min b (k + η)) b)).card ≤ (K.filter (· ∈ Icc a b)).card := by
        rw [← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card
          intro x
          simp only [Finset.mem_union, Finset.mem_filter, mem_Icc]
          rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
          · exact ⟨hx, h1, by linarith⟩
          · exact ⟨hx, by linarith, h2⟩
        · rw [Finset.disjoint_left]
          intro x h1 h2
          simp only [Finset.mem_filter, mem_Icc] at h1 h2
          have : x = k := by linarith [h1.2.2, h2.2.1]
          exact hk (this ▸ h1.1)
      have hins : ((insert k K).filter (· ∈ Icc a b)).card = (K.filter (· ∈ Icc a b)).card + 1 := by
        rw [Finset.filter_insert, if_pos hkI, Finset.card_insert_of_notMem (by simp [hk])]
      rw [hins, hsplit]
      push_cast
      have hcard' : ((K.filter (· ∈ Icc a (max a (k - η)))).card : ℝ) +
          (K.filter (· ∈ Icc (min b (k + η)) b)).card ≤ (K.filter (· ∈ Icc a b)).card := by
        exact_mod_cast hcard
      have hm := mul_le_mul_of_nonneg_left hcard' (show 0 ≤ 2 * η * B by positivity)
      have hBr : (B - ε) * (min b (k + η) - max a (k - η)) ≤ 2 * η * B := by
        nlinarith [mul_nonneg hε (sub_nonneg.2 (hlk.trans hkr)), mul_le_mul_of_nonneg_left hrl hB]
      nlinarith
    · have hK' : ∀ x ∈ Icc a b, x ∉ K → f x ≤ ε := fun x hx hxK => hε' x hx (by
        rw [Finset.mem_insert]; push_neg; exact ⟨fun h => hkI (h ▸ hx), hxK⟩)
      have := ih a b hab hbdd hB' hK'
      rwa [Finset.filter_insert, if_neg hkI]

/-- If `0 ≤ f` and the upper integral is arbitrarily small, then `∫ₐᵇ f = 0`. -/
theorem integral_zero_crit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hbdd : BddOn f a b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hsmall : ∀ δ > 0, upperInt f a b ≤ δ) :
    Integrable f a b ∧ integral f a b = 0 := by
  have hl : 0 ≤ lowerInt f a b := by have := lower_ge hbdd hab.le h0; simpa using this
  have hlu := lower_le_upper' hbdd hab.le
  have hu : upperInt f a b ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    have := hsmall _ (half_pos hpos)
    linarith
  refine ⟨⟨hbdd, show lowerInt f a b = upperInt f a b by linarith⟩, ?_⟩
  rw [integral_of_lt hab]
  show lowerInt f a b = 0
  linarith

theorem eta_bound {δ c C : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hcC : c ≤ C) :
    2 * (δ / (4 * (C + 1))) * 1 * c ≤ δ / 2 := by
  have hC : 0 < C + 1 := by linarith
  have hq : 0 ≤ δ / (4 * (C + 1)) := by positivity
  calc 2 * (δ / (4 * (C + 1))) * 1 * c = δ / (4 * (C + 1)) * (2 * c) := by ring
    _ ≤ δ / (4 * (C + 1)) * (2 * (C + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hq; linarith
    _ = δ / 2 := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt (by linarith)) (by norm_num)]; ring

/-- A function with `0 ≤ f ≤ 1` which, for every `ε > 0`, is `≤ ε` off a finite set has
arbitrarily small upper integrals. -/
theorem upper_small {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hbdd : BddOn f a b)
    (h1 : ∀ x ∈ Icc a b, f x ≤ 1)
    (hK : ∀ ε > 0, ∃ K : Finset ℝ, ∀ x ∈ Icc a b, x ∉ K → f x ≤ ε) :
    ∀ δ > 0, upperInt f a b ≤ δ := by
  intro δ hδ
  have hba : 0 < b - a + 1 := by linarith
  obtain ⟨K, hK⟩ := hK (δ / (2 * (b - a + 1))) (div_pos hδ (by linarith))
  have hη : 0 < δ / (4 * ((K.card : ℝ) + 1)) := by positivity
  have := upper_finite (ε := δ / (2 * (b - a + 1))) (η := δ / (4 * ((K.card:ℝ) + 1))) (B := 1)
    (div_pos hδ (by linarith)).le hη zero_le_one K a b hab hbdd h1 hK
  have c1 : ((K.filter (· ∈ Icc a b)).card : ℝ) ≤ K.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have t1 : δ / (2 * (b - a + 1)) * (b - a) ≤ δ / 2 := by
    have hq : 0 ≤ δ / (2 * (b - a + 1)) := (div_pos hδ (by linarith)).le
    calc δ / (2 * (b - a + 1)) * (b - a) ≤ δ / (2 * (b - a + 1)) * (b - a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hq
      _ = δ / 2 := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt (by linarith)) (by norm_num)]; ring
  have t2 := eta_bound hδ (Nat.cast_nonneg _) c1
  linarith

theorem F_zero0 {f : ℝ → ℝ} (hpos : ∀ x, 0 < x → integral f 0 x = 0)
    (hneg : ∀ x, x < 0 → integral f x 0 = 0) (x : ℝ) : integral f 0 x = 0 := by
  rcases lt_trichotomy 0 x with h | rfl | h
  · exact hpos x h
  · exact integral_self f 0
  · rw [integral_swap, hneg x h, neg_zero]

theorem deriv_zero_iff {F : ℝ → ℝ} (hF : ∀ y, F y = 0) (x d : ℝ) :
    HasDerivAtPoint F x d ↔ d = 0 := by
  have e : F = fun _ => 0 := funext hF
  rw [e]
  constructor
  · intro h; exact deriv_unique h (hasDeriv_const 0 x)
  · rintro rfl; exact hasDeriv_const 0 x

/-! ## Problem 2: where is `F' = f` for `F(x) = ∫₀ˣ f`? -/

/-- Problem 2(i): `f = 0` on `(-∞, 1]`, `f = 1` on `(1, ∞)`. -/
noncomputable def f2i (x : ℝ) : ℝ := if x ≤ 1 then 0 else 1

/-- Problem 2(i): `F'(x) = f(x)` exactly for `x ≠ 1` (at `1`, `F` has a corner). -/
theorem problem2_i (x : ℝ) : HasDerivAtPoint (fun y => integral f2i 0 y) x (f2i x) ↔ x ≠ 1 := by
  have hmono : Monotone f2i := fun u v huv => by simp only [f2i]; split_ifs <;> linarith
  have hloc : LocInt f2i := fun p q h => problem20_c (hmono.monotoneOn _) h
  have hFc := F_cont hloc 0
  have hc : ∀ y, y ≠ 1 → ContinuousAtPoint f2i y := fun y hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · exact cont_of_locconst (δ := 1 - y) (by linarith) (fun z hz => by
        rw [abs_lt] at hz
        show (if z ≤ 1 then (0:ℝ) else 1) = if y ≤ 1 then 0 else 1
        rw [if_pos (by linarith), if_pos h.le])
    · exact cont_of_locconst (δ := y - 1) (by linarith) (fun z hz => by
        rw [abs_lt] at hz
        show (if z ≤ 1 then (0:ℝ) else 1) = if y ≤ 1 then 0 else 1
        rw [if_neg (by linarith), if_neg (by linarith)])
  constructor
  · rintro h rfl
    refine corner (c := 1) (δ := 1) one_pos hFc (L := 0) (R := 1) (fun y h1 h2 => ?_)
      (fun y h1 h2 => ?_) (by norm_num) ⟨_, h⟩
    · have := F_deriv hloc 0 (hc y (by linarith))
      rwa [show f2i y = 1 from if_neg (by linarith)] at this
    · have := F_deriv hloc 0 (hc y (by linarith))
      rwa [show f2i y = 0 from if_pos (by linarith)] at this
  · intro hx; exact F_deriv hloc 0 (hc x hx)

/-- Problem 2(ii): `f = 0` on `(-∞, 1)`, `f = 1` on `[1, ∞)`. -/
noncomputable def f2ii (x : ℝ) : ℝ := if x < 1 then 0 else 1

/-- Problem 2(ii): `F'(x) = f(x)` exactly for `x ≠ 1`. -/
theorem problem2_ii (x : ℝ) : HasDerivAtPoint (fun y => integral f2ii 0 y) x (f2ii x) ↔ x ≠ 1 := by
  have hmono : Monotone f2ii := fun u v huv => by simp only [f2ii]; split_ifs <;> linarith
  have hloc : LocInt f2ii := fun p q h => problem20_c (hmono.monotoneOn _) h
  have hFc := F_cont hloc 0
  have hc : ∀ y, y ≠ 1 → ContinuousAtPoint f2ii y := fun y hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · exact cont_of_locconst (δ := 1 - y) (by linarith) (fun z hz => by
        rw [abs_lt] at hz
        show (if z < 1 then (0:ℝ) else 1) = if y < 1 then 0 else 1
        rw [if_pos (by linarith), if_pos h])
    · exact cont_of_locconst (δ := y - 1) (by linarith) (fun z hz => by
        rw [abs_lt] at hz
        show (if z < 1 then (0:ℝ) else 1) = if y < 1 then 0 else 1
        rw [if_neg (by linarith), if_neg (by linarith)])
  constructor
  · rintro h rfl
    refine corner (c := 1) (δ := 1) one_pos hFc (L := 0) (R := 1) (fun y h1 h2 => ?_)
      (fun y h1 h2 => ?_) (by norm_num) ⟨_, h⟩
    · have := F_deriv hloc 0 (hc y (by linarith))
      rwa [show f2ii y = 1 from if_neg (by linarith)] at this
    · have := F_deriv hloc 0 (hc y (by linarith))
      rwa [show f2ii y = 0 from if_pos (by linarith)] at this
  · intro hx; exact F_deriv hloc 0 (hc x hx)

/-- Problem 2(iii): `f = 0` except `f(1) = 1`. -/
noncomputable def f2iii (x : ℝ) : ℝ := if x = 1 then 1 else 0

theorem f2iii_int {p q : ℝ} (hpq : p < q) : Integrable f2iii p q ∧ integral f2iii p q = 0 := by
  have hb : ∀ x, 0 ≤ f2iii x ∧ f2iii x ≤ 1 := fun x => by unfold f2iii; split_ifs <;> norm_num
  have hbdd : BddOn f2iii p q := bdd_of_bounds (fun x _ => hb x)
  refine integral_zero_crit hpq hbdd (fun x _ => (hb x).1)
    (upper_small hpq.le hbdd (fun x _ => (hb x).2) ?_)
  intro ε hε
  refine ⟨{1}, fun x _ hx => ?_⟩
  have : x ≠ 1 := by simpa using hx
  show (if x = 1 then (1:ℝ) else 0) ≤ ε
  rw [if_neg this]; exact hε.le

/-- Problem 2(iii): `F = 0`, so `F'(x) = f(x)` exactly for `x ≠ 1`. -/
theorem problem2_iii (x : ℝ) :
    HasDerivAtPoint (fun y => integral f2iii 0 y) x (f2iii x) ↔ x ≠ 1 := by
  rw [deriv_zero_iff (F_zero0 (fun y hy => (f2iii_int hy).2) (fun y hy => (f2iii_int hy).2))]
  unfold f2iii
  split_ifs with h <;> simp [h]

theorem thomae_bounds (x : ℝ) : 0 ≤ thomae x ∧ thomae x ≤ 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h
    rw [thomae_rat]
    have : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  · rw [thomae_irrat (fun ⟨q, hq⟩ => h ⟨q, hq⟩)]; norm_num

/-- For every `ε > 0`, Thomae's function is `≤ ε` except at finitely many points of `[a, b]`
(the rationals there with denominator `≤ 1/ε`). -/
theorem thomae_finite (a b ε : ℝ) (hε : 0 < ε) :
    ∃ K : Finset ℝ, ∀ x ∈ Icc a b, x ∉ K → thomae x ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hfin : Set.Finite {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ N ∧ a ≤ x ∧ x ≤ b} := by
    apply Set.Finite.subset ((Finset.range (N + 1)).finite_toSet.biUnion fun d _ =>
      (Finset.Icc ⌊a * d⌋ ⌈b * d⌉).finite_toSet.biUnion fun p _ =>
        Set.finite_singleton ((p : ℝ) / d))
    rintro x ⟨q, rfl, hq, ha, hb⟩
    have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    have hqd : (q : ℝ) = q.num / q.den := Rat.cast_def q
    refine Set.mem_biUnion (x := q.den) (by simp; omega) (Set.mem_biUnion (x := q.num) ?_ ?_)
    · simp only [Finset.coe_Icc, mem_Icc]
      constructor
      · have : a * q.den ≤ q.num := by rw [hqd] at ha; rwa [le_div_iff₀ hd] at ha
        have := Int.floor_mono this
        rwa [Int.floor_intCast] at this
      · have : (q.num : ℝ) ≤ b * q.den := by rw [hqd] at hb; rwa [div_le_iff₀ hd] at hb
        have := Int.ceil_mono this
        rwa [Int.ceil_intCast] at this
    · exact hqd
  refine ⟨hfin.toFinset, fun x hx hxK => ?_⟩
  by_cases hq : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := hq
    rw [thomae_rat]
    have hden : N < q.den := by
      by_contra h
      push_neg at h
      exact hxK (hfin.mem_toFinset.mpr ⟨q, rfl, h, hx.1, hx.2⟩)
    have hNd : (N:ℝ) < q.den := by exact_mod_cast hden
    have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    rw [div_le_iff₀ hd]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  · rw [thomae_irrat (fun ⟨q, hq'⟩ => hq ⟨q, hq'⟩)]; exact hε.le

theorem thomae_int {p q : ℝ} (hpq : p < q) : Integrable thomae p q ∧ integral thomae p q = 0 := by
  have hbdd : BddOn thomae p q := bdd_of_bounds (fun x _ => thomae_bounds x)
  exact integral_zero_crit hpq hbdd (fun x _ => (thomae_bounds x).1)
    (upper_small hpq.le hbdd (fun x _ => (thomae_bounds x).2) (fun ε hε => thomae_finite p q ε hε))

/-- Problem 2(iv) (Thomae's function): `F = 0`, so `F'(x) = f(x)` exactly at the
irrational `x`. -/
theorem problem2_iv (x : ℝ) :
    HasDerivAtPoint (fun y => integral thomae 0 y) x (thomae x) ↔ Irrational x := by
  rw [deriv_zero_iff (F_zero0 (fun y hy => (thomae_int hy).2) (fun y hy => (thomae_int hy).2))]
  constructor
  · intro h hq
    obtain ⟨q, rfl⟩ := hq
    rw [thomae_rat] at h
    have : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    have : (1:ℝ) / q.den ≠ 0 := by positivity
    exact this h
  · intro h; exact thomae_irrat h

/-- Problem 2(v): `f = 0` on `(-∞, 0]`, `f(x) = x` on `[0, ∞)`. -/
noncomputable def f2v (x : ℝ) : ℝ := if x ≤ 0 then 0 else x

/-- Problem 2(v): `f` is continuous, so `F'(x) = f(x)` for every `x`. -/
theorem problem2_v (x : ℝ) : HasDerivAtPoint (fun y => integral f2v 0 y) x (f2v x) := by
  have e : f2v = fun x => max x 0 := funext fun x => by
    simp only [f2v]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (by linarith)).symm
  have hc : Cont f2v := fun y => by
    rw [e]; exact Bridge.of_continuousAt (continuous_id.max continuous_const).continuousAt
  exact ftc_global hc 0 x

/-- Problem 2(vi): `f(x) = 1/[1/x]` for `0 < x ≤ 1`, `f = 0` otherwise. -/
noncomputable def f2vi (x : ℝ) : ℝ := if 0 < x ∧ x ≤ 1 then 1 / (⌊1 / x⌋ : ℝ) else 0

theorem f2vi_val {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (h1 : 1 / ((n:ℝ) + 1) < y) (h2 : y ≤ 1 / n) :
    f2vi y = 1 / n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := lt_of_le_of_lt (by positivity) h1
  have hy1 : y ≤ 1 := h2.trans (by rw [div_le_one (by linarith)]; exact hn')
  have hfl : ⌊1 / y⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ hy0]; rw [le_div_iff₀ (by linarith)] at h2; linarith
    · rw [div_lt_iff₀ hy0]; rw [div_lt_iff₀ (by linarith)] at h1; linarith
  simp only [f2vi, if_pos (show 0 < y ∧ y ≤ 1 from ⟨hy0, hy1⟩), hfl, Int.cast_natCast]

theorem floor_inv_ge_one {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : (1:ℝ) ≤ (⌊1 / x⌋ : ℝ) := by
  have : (1:ℤ) ≤ ⌊1 / x⌋ := Int.le_floor.mpr (by push_cast; rw [le_div_iff₀ h0]; linarith)
  exact_mod_cast this

theorem f2vi_nonneg (x : ℝ) : 0 ≤ f2vi x := by
  unfold f2vi
  split_ifs with h
  · exact div_nonneg zero_le_one (by linarith [floor_inv_ge_one h.1 h.2])
  · exact le_rfl

theorem f2vi_gt_one {x : ℝ} (hx : 1 < x) : f2vi x = 0 := by
  simp only [f2vi]; rw [if_neg (fun h => by linarith [h.2])]

theorem f2vi_nonpos {x : ℝ} (hx : x ≤ 0) : f2vi x = 0 := by
  simp only [f2vi]; rw [if_neg (fun h => by linarith [h.1])]

theorem f2vi_abs (x : ℝ) : |f2vi x| ≤ 2 * |x| := by
  unfold f2vi
  split_ifs with h
  · obtain ⟨h0, h1⟩ := h
    have hz : 1 ≤ 1 / x := by rw [le_div_iff₀ h0]; linarith
    have hfl1 := floor_inv_ge_one h0 h1
    have hfl2 : 1 / x - 1 < ⌊1 / x⌋ := by have := Int.lt_floor_add_one (1 / x); linarith
    have hfl : 1 / (2 * x) ≤ ⌊1 / x⌋ := by
      have e : 1 / (2 * x) = (1 / x) / 2 := by field_simp
      rw [e]
      rcases le_total (1 / x) 2 with h2 | h2 <;> linarith
    rw [abs_of_pos h0, abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hfl (show 0 ≤ 2 * x by linarith)
    rw [mul_one_div_cancel (ne_of_gt (by linarith))] at this
    linarith
  · rw [abs_zero]; positivity

theorem f2vi_mono : MonotoneOn f2vi (Iic 1) := by
  intro u hu v hv huv
  by_cases hu0 : 0 < u
  · have hv0 : 0 < v := by linarith
    have hu1 : u ≤ 1 := hu
    have hv1 : v ≤ 1 := hv
    simp only [f2vi, if_pos (show 0 < u ∧ u ≤ 1 from ⟨hu0, hu1⟩),
      if_pos (show 0 < v ∧ v ≤ 1 from ⟨hv0, hv1⟩)]
    have hfl : ⌊1 / v⌋ ≤ ⌊1 / u⌋ := Int.floor_mono (one_div_le_one_div_of_le hu0 huv)
    have h1 := floor_inv_ge_one hv0 hv1
    exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hfl)
  · rw [f2vi_nonpos (by linarith)]
    exact f2vi_nonneg v

theorem f2vi_anti : AntitoneOn f2vi (Ici 1) := by
  intro u hu v hv huv
  have hv' : (1:ℝ) ≤ v := hv
  have hu' : (1:ℝ) ≤ u := hu
  rcases hv'.lt_or_eq with hv1 | hv1
  · rw [f2vi_gt_one hv1]; exact f2vi_nonneg u
  · have : u = 1 := le_antisymm (huv.trans hv1.symm.le) hu'
    rw [this, ← hv1]

/-- A function increasing on `(-∞, 1]` and decreasing on `[1, ∞)` is integrable on every
interval. -/
theorem locInt_of_pieces {f : ℝ → ℝ} (hm : MonotoneOn f (Iic 1)) (ha : AntitoneOn f (Ici 1)) :
    LocInt f := by
  have hA : ∀ p q, 1 ≤ p → p < q → Integrable f p q := fun p q hp hpq => by
    have hneg : MonotoneOn (fun x => -f x) (Icc p q) := fun u hu v hv huv =>
      neg_le_neg (ha (show (1:ℝ) ≤ u by linarith [hu.1]) (show (1:ℝ) ≤ v by linarith [hv.1]) huv)
    have := integrable_smul hpq (problem20_c hneg hpq) (-1)
    exact integrable_congr (funext fun x => by simp) this
  have hM : ∀ p q, q ≤ 1 → p < q → Integrable f p q := fun p q hq hpq =>
    problem20_c (hm.mono fun x hx => show x ≤ 1 by linarith [hx.2]) hpq
  intro p q hpq
  rcases le_or_gt q 1 with hq | hq
  · exact hM p q hq hpq
  · rcases le_or_gt 1 p with hp | hp
    · exact hA p q hp hpq
    · exact theorem4_combine hp hq (hM p 1 le_rfl hp) (hA 1 q le_rfl hq)

theorem f2vi_eq_piece {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (h1 : 1 / ((n:ℝ) + 1) < y) (h2 : y < 1 / n) :
    ∀ z, |z - y| < min (y - 1 / ((n:ℝ) + 1)) (1 / n - y) → f2vi z = 1 / n := fun z hz => by
  have ha := lt_of_lt_of_le hz (min_le_left _ _)
  have hb := lt_of_lt_of_le hz (min_le_right _ _)
  rw [abs_lt] at ha hb
  exact f2vi_val hn (by linarith) (by linarith)

theorem f2vi_cont0 : ContinuousAtPoint f2vi 0 := by
  intro ε hε
  refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
  rw [f2vi_nonpos le_rfl, sub_zero]
  rw [sub_zero] at hy
  linarith [f2vi_abs y]

/-- `f` is continuous at every point not of the form `1/n`. -/
theorem f2vi_cont {x : ℝ} (hx : ¬ ∃ n : ℕ, 0 < n ∧ x = 1 / n) : ContinuousAtPoint f2vi x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · refine cont_of_locconst (δ := -x) (by linarith) (fun z hz => ?_)
    rw [abs_lt] at hz
    rw [f2vi_nonpos (by linarith), f2vi_nonpos h.le]
  · exact f2vi_cont0
  · rcases lt_or_ge 1 x with h1 | h1
    · refine cont_of_locconst (δ := x - 1) (by linarith) (fun z hz => ?_)
      rw [abs_lt] at hz
      rw [f2vi_gt_one (by linarith), f2vi_gt_one h1]
    · have hz : 1 ≤ 1 / x := by rw [le_div_iff₀ h]; linarith
      have hn1 : 1 ≤ ⌊1 / x⌋₊ := Nat.le_floor (by exact_mod_cast hz)
      have hle : (⌊1 / x⌋₊ : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
      have hlt : 1 / x < ⌊1 / x⌋₊ + 1 := Nat.lt_floor_add_one _
      have hne : (⌊1 / x⌋₊ : ℝ) ≠ 1 / x := fun he =>
        hx ⟨⌊1 / x⌋₊, by omega, by rw [he, one_div_one_div]⟩
      have hlt' : (⌊1 / x⌋₊ : ℝ) < 1 / x := lt_of_le_of_ne hle hne
      have hn' : (0:ℝ) < ⌊1 / x⌋₊ := by exact_mod_cast (show 0 < ⌊1 / x⌋₊ by omega)
      have hp1 : 1 / ((⌊1 / x⌋₊ : ℝ) + 1) < x := by
        rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ h] at hlt; linarith
      have hp2 : x < 1 / (⌊1 / x⌋₊ : ℝ) := by
        rw [lt_div_iff₀ hn']; rw [lt_div_iff₀ h] at hlt'; linarith
      exact cont_of_locconst (δ := min (x - 1 / ((⌊1 / x⌋₊ : ℝ) + 1)) (1 / (⌊1 / x⌋₊ : ℝ) - x))
        (lt_min (by linarith) (by linarith)) (fun z hz =>
        by rw [f2vi_eq_piece hn1 hp1 hp2 z hz, f2vi_eq_piece hn1 hp1 hp2 x
          (by rw [sub_self, abs_zero]; exact lt_min (by linarith) (by linarith))])

theorem comp_deriv_piece {h : ℝ → ℝ} (hloc : LocInt (fun x => h (f2vi x))) (a : ℝ) {n : ℕ}
    (hn : 1 ≤ n) {y : ℝ} (h1 : 1 / ((n:ℝ) + 1) < y) (h2 : y < 1 / n) :
    HasDerivAtPoint (fun t => integral (fun x => h (f2vi x)) a t) y (h (1 / n)) := by
  have hy : f2vi y = 1 / n := f2vi_eq_piece hn h1 h2 y
    (by rw [sub_self, abs_zero]; exact lt_min (by linarith) (by linarith))
  have hc : ContinuousAtPoint (fun x => h (f2vi x)) y :=
    cont_of_locconst (δ := min (y - 1 / ((n:ℝ) + 1)) (1 / n - y))
      (lt_min (by linarith) (by linarith)) (fun z hz => by
      show h (f2vi z) = h (f2vi y)
      rw [f2vi_eq_piece hn h1 h2 z hz, hy])
  have := F_deriv hloc a hc
  rwa [hy] at this

theorem comp_deriv_gt1 {h : ℝ → ℝ} (hloc : LocInt (fun x => h (f2vi x))) (a : ℝ) {y : ℝ}
    (hy : 1 < y) : HasDerivAtPoint (fun t => integral (fun x => h (f2vi x)) a t) y (h 0) := by
  have hc : ContinuousAtPoint (fun x => h (f2vi x)) y :=
    cont_of_locconst (δ := y - 1) (by linarith) (fun z hz => by
      rw [abs_lt] at hz
      show h (f2vi z) = h (f2vi y)
      rw [f2vi_gt_one (by linarith), f2vi_gt_one hy])
  have := F_deriv hloc a hc
  rwa [f2vi_gt_one hy] at this

/-- `x ↦ ∫ₐˣ h(f(x))` has a corner at every `1/n`, provided `h` is one-one on `[0, ∞)`. -/
theorem not_diff_comp {h : ℝ → ℝ} (hinj : ∀ u v, 0 ≤ u → 0 ≤ v → h u = h v → u = v)
    (hloc : LocInt (fun x => h (f2vi x))) (a : ℝ) {n : ℕ} (hn : 0 < n) :
    ¬ DifferentiableAtPoint (fun y => integral (fun x => h (f2vi x)) a y) (1 / n) := by
  have hF := F_cont hloc a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [show (1:ℝ) / ((0 + 1 : ℕ) : ℝ) = 1 by norm_num]
    refine corner (δ := 1 / 2) (by norm_num) hF (L := h (1 / ((1:ℕ):ℝ))) (R := h 0)
      (fun y h1 h2 => comp_deriv_gt1 hloc a h1) (fun y h1 h2 => ?_) ?_
    · exact comp_deriv_piece hloc a (n := 1) le_rfl (by norm_num; linarith) (by norm_num; linarith)
    · intro he
      have := hinj _ _ (by norm_num) le_rfl he
      norm_num at this
  · have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0:ℝ) < m := by linarith
    have e1 : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
    rw [e1]
    have key : 1 / ((m:ℝ) + 1) + (1 / ((m:ℝ) + 1) - 1 / ((m:ℝ) + 2)) ≤ 1 / m := by
      have e : 1 / ((m:ℝ) + 1) + (1 / ((m:ℝ) + 1) - 1 / ((m:ℝ) + 2)) =
          (m + 3) / ((m + 1) * (m + 2)) := by field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) hm0]
      nlinarith
    have hδ : 0 < 1 / ((m:ℝ) + 1) - 1 / ((m:ℝ) + 2) := by
      rw [sub_pos]; apply one_div_lt_one_div_of_lt <;> linarith
    refine corner (δ := 1 / ((m:ℝ) + 1) - 1 / ((m:ℝ) + 2)) hδ hF
      (L := h (1 / (((m + 1 : ℕ) : ℝ)))) (R := h (1 / m)) (fun y h1 h2 => ?_) (fun y h1 h2 => ?_) ?_
    · exact comp_deriv_piece hloc a (n := m) hm h1 (by linarith)
    · refine comp_deriv_piece hloc a (n := m + 1) (by omega) ?_ ?_
      · rw [e1, show (m:ℝ) + 1 + 1 = m + 2 by ring]; linarith
      · rw [e1]; exact h2
    · intro he
      have := hinj _ _ (by positivity) (by positivity) he
      rw [e1, div_eq_div_iff (by positivity) (by positivity)] at this
      linarith

/-- Problem 2(vi): `F'(x) = f(x)` exactly for `x` not of the form `1/n` (at `0`, `f` is
continuous; at each `1/n`, `F` has a corner). -/
theorem problem2_vi (x : ℝ) :
    HasDerivAtPoint (fun y => integral f2vi 0 y) x (f2vi x) ↔ ¬ ∃ n : ℕ, 0 < n ∧ x = 1 / n := by
  have hloc : LocInt f2vi := locInt_of_pieces f2vi_mono f2vi_anti
  constructor
  · rintro hd ⟨n, hn, rfl⟩
    exact not_diff_comp (h := fun u => u) (fun u v _ _ h => h) hloc 0 hn ⟨_, hd⟩
  · intro hx; exact F_deriv hloc 0 (f2vi_cont hx)

open Classical in
/-- Problem 2(viii): `f(1/n) = 1`, `f = 0` elsewhere. -/
noncomputable def f2viii (x : ℝ) : ℝ := if ∃ n : ℕ, 0 < n ∧ x = 1 / n then 1 else 0

theorem f2viii_bounds (x : ℝ) : 0 ≤ f2viii x ∧ f2viii x ≤ 1 := by
  unfold f2viii; split_ifs <;> norm_num

theorem f2viii_nonpos {x : ℝ} (hx : x ≤ 0) : f2viii x = 0 := by
  unfold f2viii
  rw [if_neg]
  rintro ⟨n, hn, rfl⟩
  have : (0:ℝ) < n := by exact_mod_cast hn
  have : 0 < 1 / (n:ℝ) := by positivity
  linarith

theorem f2viii_pos {x : ℝ} (hx : 0 < x) : Integrable f2viii 0 x ∧ integral f2viii 0 x = 0 := by
  have hbdd : BddOn f2viii 0 x := bdd_of_bounds (fun y _ => f2viii_bounds y)
  refine integral_zero_crit hx hbdd (fun y _ => (f2viii_bounds y).1) (fun δ hδ => ?_)
  have hs0 : 0 < min x (δ / 2) := lt_min hx (by linarith)
  have hsx : min x (δ / 2) ≤ x := min_le_left _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / min x (δ / 2))
  have hK : ∀ y ∈ Icc (min x (δ / 2)) x,
      y ∉ (Finset.range (N + 1)).image (fun n : ℕ => 1 / (n : ℝ)) → f2viii y ≤ 0 := by
    intro y hy hyK
    unfold f2viii
    rw [if_neg]
    rintro ⟨n, hn, rfl⟩
    apply hyK
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨n, ?_, rfl⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : min x (δ / 2) ≤ 1 / n := hy.1
    have : (n:ℝ) ≤ 1 / min x (δ / 2) := by
      rw [le_div_iff₀ hs0]; rw [le_div_iff₀ hn'] at h1; linarith
    have : (n:ℝ) < N := by linarith
    have : n < N := by exact_mod_cast this
    omega
  set K := (Finset.range (N + 1)).image (fun n : ℕ => 1 / (n : ℝ)) with hKdef
  have hη : 0 < δ / (4 * ((K.card : ℝ) + 1)) := by positivity
  have h2 := upper_finite (ε := 0) (η := δ / (4 * ((K.card:ℝ) + 1))) (B := 1) le_rfl hη
    zero_le_one K (min x (δ / 2)) x hsx (bddOn_mono hbdd hs0.le le_rfl)
    (fun y _ => (f2viii_bounds y).2) hK
  have h1 := upper_le (bddOn_mono hbdd le_rfl hsx) hs0.le (M := 1)
    (fun y _ => (f2viii_bounds y).2)
  have hsplit := upper_add' hbdd hs0.le hsx
  have c1 : ((K.filter (· ∈ Icc (min x (δ / 2)) x)).card : ℝ) ≤ K.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have t2 := eta_bound hδ (Nat.cast_nonneg _) c1
  have : min x (δ / 2) ≤ δ / 2 := min_le_right _ _
  linarith

theorem f2viii_neg {x : ℝ} (hx : x < 0) : Integrable f2viii x 0 ∧ integral f2viii x 0 = 0 := by
  have hbdd : BddOn f2viii x 0 := bdd_of_bounds (fun y _ => f2viii_bounds y)
  refine integral_zero_crit hx hbdd (fun y _ => (f2viii_bounds y).1) (fun δ hδ => ?_)
  have := upper_le hbdd hx.le (M := 0) (fun y hy => by rw [f2viii_nonpos hy.2])
  linarith

/-- Problem 2(viii): `F = 0`, so `F'(x) = f(x)` exactly for `x` not of the form `1/n`. -/
theorem problem2_viii (x : ℝ) :
    HasDerivAtPoint (fun y => integral f2viii 0 y) x (f2viii x) ↔ ¬ ∃ n : ℕ, 0 < n ∧ x = 1 / n := by
  rw [deriv_zero_iff (F_zero0 (fun y hy => (f2viii_pos hy).2) (fun y hy => (f2viii_neg hy).2))]
  unfold f2viii
  split_ifs with h
  · exact ⟨fun h1 => absurd h1 one_ne_zero, fun h2 => absurd h h2⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-! ## Problem 3(b) -/

theorem f3b_deriv0 : HasDerivAtPoint (fun x => f2vi x ^ 2) 0 0 := by
  intro ε hε
  refine ⟨ε / 4, by positivity, fun h hh0 hh => ?_⟩
  rw [sub_zero] at hh0 hh
  have e : (f2vi (0 + h) ^ 2 - f2vi 0 ^ 2) / h - 0 = f2vi h ^ 2 / h := by
    rw [zero_add, f2vi_nonpos le_rfl]; ring
  show |(f2vi (0 + h) ^ 2 - f2vi 0 ^ 2) / h - 0| < ε
  rw [e, abs_div, abs_pow, div_lt_iff₀ hh0]
  have hb := f2vi_abs h
  have : |f2vi h| ^ 2 ≤ (2 * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith

/-- Problem 3(b) (false): `f(x) = (1/[1/x])²` on `(0, 1]` (`0` elsewhere) is differentiable
at `0`, but `F(x) = ∫₋₁ˣ f` fails to be differentiable at every `1/n` (`n ≥ 2`), so `F'` is not
even defined near `0`. -/
theorem problem3_b : ¬ ∀ (f : ℝ → ℝ) (a b c : ℝ), Integrable f a b → c ∈ Ioo a b →
    DifferentiableAtPoint f c → DerivContAt (fun x => integral f a x) c := by
  intro H
  have hloc0 : LocInt f2vi := locInt_of_pieces f2vi_mono f2vi_anti
  have hloc : LocInt (fun x => f2vi x ^ 2) := fun p q hpq =>
    integrable_congr (funext fun x => (sq (f2vi x)).symm) (problem38 hpq (hloc0 p q hpq) (hloc0 p q hpq))
  obtain ⟨D, δ, hδ, hD, -⟩ := H (fun x => f2vi x ^ 2) (-1) 1 0 (hloc (-1) 1 (by norm_num))
    ⟨by norm_num, by norm_num⟩ ⟨0, f3b_deriv0⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hinj : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (fun u => u ^ 2) u = (fun u => u ^ 2) v → u = v :=
    fun u v hu hv he => by
      simp only at he
      nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  refine not_diff_comp (h := fun u => u ^ 2) hinj hloc (-1) (n := m + 1) (by omega)
    ⟨_, hD _ ?_⟩
  push_cast
  rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hδ] at hm
  nlinarith

/-! ## More integral tools: congruence, and one point of discontinuity -/

theorem sums_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) :
    lowerSums f a b = lowerSums g a b ∧ upperSums f a b = upperSums g a b := by
  have key : ∀ P, IsPartition P a b → lowerSum f P = lowerSum g P ∧ upperSum f P = upperSum g P := by
    intro P hP
    have himg : ∀ x y, a ≤ x → y ≤ b → f '' Icc x y = g '' Icc x y := fun x y hx hy =>
      Set.image_congr (fun z hz => h z ⟨hx.trans hz.1, hz.2.trans hy⟩)
    constructor
    · unfold lowerSum
      exact chainSum_congr_on (fun x y hx _ hy => by unfold infOn; rw [himg x y hx hy]) _
        (pts_pairwise P) (pts_sub hP)
    · unfold upperSum
      exact chainSum_congr_on (fun x y hx _ hy => by unfold supOn; rw [himg x y hx hy]) _
        (pts_pairwise P) (pts_sub hP)
  constructor
  · ext s
    simp only [lowerSums, mem_setOf_eq]
    constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).1⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).1.symm⟩
  · ext s
    simp only [upperSums, mem_setOf_eq]
    constructor
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).2⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hP, (key P hP).2.symm⟩

theorem lowerInt_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) :
    lowerInt f a b = lowerInt g a b ∧ upperInt f a b = upperInt g a b := by
  obtain ⟨h1, h2⟩ := sums_congr h
  exact ⟨by unfold lowerInt; rw [h1], by unfold upperInt; rw [h2]⟩

/-- The integral over `[a, b]` only depends on the values on `[a, b]`. -/
theorem integral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Icc a b, f x = g x) :
    integral f a b = integral g a b := by
  rw [integral_of_lt hab, integral_of_lt hab, (sums_congr h).1]

theorem eq_of_small {x y K c : ℝ} (hc : 0 < c) (h : ∀ η, 0 < η → η < c → |x - y| ≤ K * η) :
    x = y := by
  by_contra hne
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hK1 : 0 < |K| + 1 := by positivity
  have hη : 0 < min (c / 2) (|x - y| / (2 * (|K| + 1))) := lt_min (by linarith) (by positivity)
  have h1 := h _ hη (by linarith [min_le_left (c / 2) (|x - y| / (2 * (|K| + 1)))])
  have h2 : min (c / 2) (|x - y| / (2 * (|K| + 1))) ≤ |x - y| / (2 * (|K| + 1)) := min_le_right _ _
  have h3 : K * min (c / 2) (|x - y| / (2 * (|K| + 1))) ≤
      |K| * min (c / 2) (|x - y| / (2 * (|K| + 1))) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hη.le
  have h4 : |K| * min (c / 2) (|x - y| / (2 * (|K| + 1))) ≤ |x - y| / 2 := by
    calc |K| * min (c / 2) (|x - y| / (2 * (|K| + 1)))
        ≤ (|K| + 1) * (|x - y| / (2 * (|K| + 1))) :=
          mul_le_mul (by linarith) h2 hη.le hK1.le
      _ = |x - y| / 2 := by field_simp
  linarith

theorem piece_bound {f : ℝ → ℝ} {x y M : ℝ} (hxy : x ≤ y) (hM : ∀ t ∈ Icc x y, |f t| ≤ M) :
    |lowerInt f x y| ≤ M * (y - x) ∧ |upperInt f x y| ≤ M * (y - x) := by
  have hb : BddOn f x y := ⟨M, hM⟩
  have l1 := lower_ge hb hxy (m := -M) (fun t ht => by linarith [neg_abs_le (f t), hM t ht])
  have u1 := upper_le hb hxy (M := M) (fun t ht => by linarith [le_abs_self (f t), hM t ht])
  have lu := lower_le_upper' hb hxy
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Changing `f` at the endpoints (or anywhere outside `(a, b)`) changes neither
integrability nor `∫ₐᵇ f`. -/
theorem int_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Ioo a b, f x = g x)
    (hf : BddOn f a b) (hg : Integrable g a b) :
    Integrable f a b ∧ integral f a b = integral g a b := by
  obtain ⟨M₁, hM₁⟩ := hf
  obtain ⟨M₂, hM₂⟩ := hg.1
  have hf' : BddOn f a b := ⟨M₁, hM₁⟩
  have hM : ∀ t ∈ Icc a b, |f t| ≤ max M₁ M₂ ∧ |g t| ≤ max M₁ M₂ := fun t ht =>
    ⟨(hM₁ t ht).trans (le_max_left _ _), (hM₂ t ht).trans (le_max_right _ _)⟩
  have key : ∀ η, 0 < η → η < (b - a) / 2 →
      |lowerInt f a b - lowerInt g a b| ≤ 4 * max M₁ M₂ * η ∧
        |upperInt f a b - upperInt g a b| ≤ 4 * max M₁ M₂ * η := by
    intro η hη hηc
    have ha1 : a ≤ a + η := by linarith
    have ha2 : a + η ≤ b - η := by linarith
    have ha3 : b - η ≤ b := by linarith
    have hsub : ∀ φ : ℝ → ℝ, BddOn φ a b → lowerInt φ a b = lowerInt φ a (a + η) +
        lowerInt φ (a + η) (b - η) + lowerInt φ (b - η) b ∧ upperInt φ a b = upperInt φ a (a + η) +
        upperInt φ (a + η) (b - η) + upperInt φ (b - η) b := fun φ hφ => by
      constructor
      · rw [lower_add' hφ ha1 (by linarith), lower_add' (bddOn_mono hφ ha1 le_rfl) ha2 ha3]; ring
      · rw [upper_add' hφ ha1 (by linarith), upper_add' (bddOn_mono hφ ha1 le_rfl) ha2 ha3]; ring
    obtain ⟨lf, uf⟩ := hsub f hf'
    obtain ⟨lg, ug⟩ := hsub g hg.1
    obtain ⟨cl, cu⟩ := lowerInt_congr (a := a + η) (b := b - η) (f := f) (g := g)
      (fun x hx => h x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have pf1 := piece_bound ha1 (fun t ht => (hM t ⟨ht.1, by linarith [ht.2]⟩).1)
    have pg1 := piece_bound ha1 (fun t ht => (hM t ⟨ht.1, by linarith [ht.2]⟩).2)
    have pf3 := piece_bound ha3 (fun t ht => (hM t ⟨by linarith [ht.1], ht.2⟩).1)
    have pg3 := piece_bound ha3 (fun t ht => (hM t ⟨by linarith [ht.1], ht.2⟩).2)
    rw [lf, lg, uf, ug, cl, cu]
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith [abs_le.mp pf1.1, abs_le.mp pf1.2, abs_le.mp pg1.1, abs_le.mp pg1.2,
        abs_le.mp pf3.1, abs_le.mp pf3.2, abs_le.mp pg3.1, abs_le.mp pg3.2]
  have hL : lowerInt f a b = lowerInt g a b :=
    eq_of_small (c := (b - a) / 2) (by linarith) (fun η hη hηc => (key η hη hηc).1)
  have hU : upperInt f a b = upperInt g a b :=
    eq_of_small (c := (b - a) / 2) (by linarith) (fun η hη hηc => (key η hη hηc).2)
  have hgE : lowerInt g a b = upperInt g a b := hg.2
  refine ⟨⟨hf', show lowerInt f a b = upperInt f a b by rw [hL, hU, hgE]⟩, ?_⟩
  rw [integral_of_lt hab, integral_of_lt hab]
  exact hL

theorem gap_zero {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hc : x < y → ∀ t ∈ Icc x y, ContinuousAtPoint f t) : upperInt f x y = lowerInt f x y := by
  rcases hxy.lt_or_eq with h | rfl
  · exact (Chapter13.theorem3 h (hc h)).2.symm
  · rw [(lowerInt_self (f := f) x).1, (lowerInt_self (f := f) x).2]

/-- A bounded function continuous at every point of `[a, b]` but one is integrable. -/
theorem integrable_of_cont_off {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbdd : BddOn f a b)
    (hc : ∀ x ∈ Icc a b, x ≠ c → ContinuousAtPoint f x) : Integrable f a b := by
  by_cases hcI : c ∈ Icc a b
  · obtain ⟨M, hM⟩ := hbdd
    have hb : BddOn f a b := ⟨M, hM⟩
    have gap : ∀ η, 0 < η → upperInt f a b - lowerInt f a b ≤ 4 * M * η := by
      intro η hη
      have hal : a ≤ max a (c - η) := le_max_left _ _
      have hlk : max a (c - η) ≤ c := max_le hcI.1 (by linarith)
      have hkr : c ≤ min b (c + η) := le_min hcI.2 (by linarith)
      have hrb : min b (c + η) ≤ b := min_le_left _ _
      have hrl : min b (c + η) - max a (c - η) ≤ 2 * η := by
        have := le_max_right a (c - η); have := min_le_right b (c + η); linarith
      have g1 : upperInt f a (max a (c - η)) = lowerInt f a (max a (c - η)) :=
        gap_zero hal (fun h t ht => hc t ⟨ht.1, ht.2.trans (hlk.trans (hkr.trans hrb))⟩ (by
          intro htc
          have hl : max a (c - η) = c - η := by
            rcases le_total a (c - η) with h' | h'
            · exact max_eq_right h'
            · exact absurd (max_eq_left h') (ne_of_gt h)
          have := ht.2; rw [hl, htc] at this; linarith))
      have g3 : upperInt f (min b (c + η)) b = lowerInt f (min b (c + η)) b :=
        gap_zero hrb (fun h t ht => hc t ⟨(hal.trans (hlk.trans hkr)).trans ht.1, ht.2⟩ (by
          intro htc
          have hr : min b (c + η) = c + η := by
            rcases le_total b (c + η) with h' | h'
            · exact absurd (min_eq_left h') (ne_of_lt h)
            · exact min_eq_right h'
          have := ht.1; rw [hr, htc] at this; linarith))
      have p2 := piece_bound (hlk.trans hkr) (f := f) (M := M)
        (fun t ht => hM t ⟨hal.trans ht.1, ht.2.trans hrb⟩)
      rw [upper_add' hb hal (hlk.trans (hkr.trans hrb)),
        upper_add' (bddOn_mono hb hal le_rfl) (hlk.trans hkr) hrb,
        lower_add' hb hal (hlk.trans (hkr.trans hrb)),
        lower_add' (bddOn_mono hb hal le_rfl) (hlk.trans hkr) hrb, g1, g3]
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
      nlinarith [abs_le.mp p2.1, abs_le.mp p2.2]
    have hlu := lower_le_upper' hb hab.le
    have hle : upperInt f a b ≤ lowerInt f a b := by
      by_contra hlt
      push_neg at hlt
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
      have := gap ((upperInt f a b - lowerInt f a b) / (8 * (M + 1))) (by
        apply div_pos (by linarith) (by positivity))
      have e : 4 * M * ((upperInt f a b - lowerInt f a b) / (8 * (M + 1))) ≤
          (upperInt f a b - lowerInt f a b) / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    exact ⟨hb, show lowerInt f a b = upperInt f a b by linarith⟩
  · exact Chapter13.theorem3 hab (fun x hx => hc x hx (fun h => hcI (h ▸ hx)))

/-! ## Problem 6 -/

/-- Problem 6(i): `g(t) = 2 + 1/t` (with any value at `0`; here `1/0 = 0`) satisfies
`∫₀ˣ t g(t) dt = x + x²`; `t g(t)` is `1 + 2t` except at `t = 0`. -/
theorem problem6_i (x : ℝ) : integral (fun t => t * (2 + 1 / t)) 0 x = x + x ^ 2 := by
  have hpc : Cont (fun t => 1 + 2 * t) := fun t => Bridge.of_continuousAt (by fun_prop)
  have hpd : ∀ t, HasDerivAtPoint (fun t => t + t ^ 2) t (1 + 2 * t) := fun t =>
    Bridge.of_hasDerivAt (((hasDerivAt_id' t).add (hasDerivAt_pow 2 t)).congr_deriv (by norm_num))
  have hpoly := ftc2_all hpc hpd
  have hbdd : ∀ a b, BddOn (fun t => t * (2 + 1 / t)) a b := fun a b =>
    ⟨2 * (|a| + |b|) + 1, fun t ht => by
      have hta : |t| ≤ |a| + |b| := abs_le.mpr ⟨by linarith [ht.1, neg_abs_le a, abs_nonneg b],
        by linarith [ht.2, le_abs_self b, abs_nonneg a]⟩
      show |t * (2 + 1 / t)| ≤ 2 * (|a| + |b|) + 1
      by_cases h0 : t = 0
      · rw [h0]; simp; positivity
      · have e : t * (2 + 1 / t) = 2 * t + 1 := by rw [mul_add, mul_one_div_cancel h0]; ring
        rw [e]
        calc |2 * t + 1| ≤ |2 * t| + |1| := abs_add_le _ _
          _ = 2 * |t| + 1 := by rw [abs_mul]; norm_num
          _ ≤ 2 * (|a| + |b|) + 1 := by linarith⟩
  have heqt : ∀ t : ℝ, t ≠ 0 → t * (2 + 1 / t) = 1 + 2 * t := fun t ht => by
    rw [mul_add, mul_one_div_cancel ht]; ring
  rcases lt_trichotomy 0 x with h | rfl | h
  · have := int_congr_Ioo h (fun t ht => heqt t (ne_of_gt ht.1)) (hbdd 0 x) (integrable_of_cont hpc h)
    rw [this.2, hpoly]; ring
  · simp [integral_self]
  · have := int_congr_Ioo h (fun t ht => heqt t (ne_of_lt ht.2)) (hbdd x 0) (integrable_of_cont hpc h)
    rw [integral_swap, this.2, hpoly]; ring

/-- Problem 6(ii). **Correction to Spivak:** there is no `g` with
`∫₀^{x²} t g(t) dt = x + x²` for all `x`, since the left side is even in `x`. -/
theorem problem6_ii : ¬ ∃ g : ℝ → ℝ, ∀ x, integral (fun t => t * g t) 0 (x ^ 2) = x + x ^ 2 := by
  rintro ⟨g, hg⟩
  have h1 := hg 1
  have h2 := hg (-1)
  norm_num at h1 h2
  linarith

/-- Problem 6(ii), even for `x ≥ 0` only: if `t g(t)` is integrable on `[0, 1]` then
`|∫₀^{x²} t g| ≤ M x²`, which is incompatible with `x + x²` for small `x`.  (Formally
differentiating would give `g(y) = (1 + 2√y)/(2y√y)`, for which `t g(t)` is unbounded.) -/
theorem problem6_ii' : ¬ ∃ g : ℝ → ℝ, Integrable (fun t => t * g t) 0 1 ∧
    ∀ x ∈ Icc (0:ℝ) 1, integral (fun t => t * g t) 0 (x ^ 2) = x + x ^ 2 := by
  rintro ⟨g, hint, hg⟩
  obtain ⟨M, hM⟩ := hint.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hx0 : (0:ℝ) < 1 / (M + 2) := by positivity
  have hx1 : 1 / (M + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hx2 : (1 / (M + 2)) ^ 2 ≤ 1 := by nlinarith
  have hb := integral_abs_le hint hM le_rfl (by positivity : (0:ℝ) < (1 / (M + 2)) ^ 2) hx2
  rw [hg _ ⟨hx0.le, hx1⟩, sub_zero] at hb
  have h3 : 1 / (M + 2) + (1 / (M + 2)) ^ 2 ≤ M * (1 / (M + 2)) ^ 2 := le_trans (le_abs_self _) hb
  have hMx : M * (1 / (M + 2)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  nlinarith

/-! ## Problem 7 -/

theorem hasDeriv_maxsq (a x : ℝ) :
    HasDerivAtPoint (fun x => max (x - a) 0 ^ 2) x (2 * max (x - a) 0) := by
  rcases lt_trichotomy x a with h | h | h
  · rw [max_eq_right (by linarith : x - a ≤ 0), mul_zero]
    exact problem21_b (f := fun _ => (0:ℝ)) (δ := a - x) (by linarith) (fun y hy => by
      rw [abs_lt] at hy
      show (0:ℝ) = max (y - a) 0 ^ 2
      rw [max_eq_right (by linarith)]; ring) (hasDeriv_const 0 x)
  · rw [h]
    intro ε hε
    refine ⟨ε, hε, fun t ht0 ht => ?_⟩
    rw [sub_zero] at ht0 ht
    have e : (max (a + t - a) 0 ^ 2 - max (a - a) 0 ^ 2) / t - 2 * max (a - a) 0 =
        max t 0 ^ 2 / t := by
      rw [add_sub_cancel_left, sub_self, max_self]; ring
    show |(max (a + t - a) 0 ^ 2 - max (a - a) 0 ^ 2) / t - 2 * max (a - a) 0| < ε
    rw [e]
    have : |max t 0 ^ 2 / t| ≤ |t| := by
      rcases le_or_gt t 0 with hn | hp
      · rw [max_eq_right hn]; simp
      · rw [max_eq_left hp.le, sq, mul_div_assoc, div_self hp.ne', mul_one]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ x - a)]
    have hd : HasDerivAtPoint (fun y => (y - a) ^ 2) x (2 * (x - a)) :=
      Bridge.of_hasDerivAt ((((hasDerivAt_id' x).sub_const a).pow 2).congr_deriv (by norm_num))
    exact problem21_b (δ := x - a) (by linarith) (fun y hy => by
      rw [abs_lt] at hy
      show (y - a) ^ 2 = max (y - a) 0 ^ 2
      rw [max_eq_left (by linarith)]) hd

theorem hasDeriv_minsq (b x : ℝ) :
    HasDerivAtPoint (fun x => min (x - b) 0 ^ 2) x (2 * min (x - b) 0) := by
  rcases lt_trichotomy x b with h | h | h
  · rw [min_eq_left (by linarith : x - b ≤ 0)]
    have hd : HasDerivAtPoint (fun y => (y - b) ^ 2) x (2 * (x - b)) :=
      Bridge.of_hasDerivAt ((((hasDerivAt_id' x).sub_const b).pow 2).congr_deriv (by norm_num))
    exact problem21_b (δ := b - x) (by linarith) (fun y hy => by
      rw [abs_lt] at hy
      show (y - b) ^ 2 = min (y - b) 0 ^ 2
      rw [min_eq_left (by linarith)]) hd
  · rw [h]
    intro ε hε
    refine ⟨ε, hε, fun t ht0 ht => ?_⟩
    rw [sub_zero] at ht0 ht
    have e : (min (b + t - b) 0 ^ 2 - min (b - b) 0 ^ 2) / t - 2 * min (b - b) 0 =
        min t 0 ^ 2 / t := by
      rw [add_sub_cancel_left, sub_self, min_self]; ring
    show |(min (b + t - b) 0 ^ 2 - min (b - b) 0 ^ 2) / t - 2 * min (b - b) 0| < ε
    rw [e]
    have : |min t 0 ^ 2 / t| ≤ |t| := by
      rcases le_or_gt 0 t with hn | hp
      · rw [min_eq_right hn]; simp
      · rw [min_eq_left hp.le, sq, mul_div_assoc, div_self hp.ne, mul_one]
    linarith
  · rw [min_eq_right (by linarith : 0 ≤ x - b), mul_zero]
    exact problem21_b (f := fun _ => (0:ℝ)) (δ := x - b) (by linarith) (fun y hy => by
      rw [abs_lt] at hy
      show (0:ℝ) = min (y - b) 0 ^ 2
      rw [min_eq_right (by linarith)]; ring) (hasDeriv_const 0 x)

/-- The solutions of Problem 7: `f = 0`; `f(x) = max(x - a, 0)/2`; `f(x) = min(x - b, 0)/2`;
or `f(x) = (max(x - a, 0) + min(x - b, 0))/2` with `b ≤ a` (slope `1/2` except on
the interval `[b, a]` where `f = 0`). -/
def P7sol (f : ℝ → ℝ) : Prop :=
  (∀ x, f x = 0) ∨ (∃ a, ∀ x, f x = max (x - a) 0 / 2) ∨ (∃ b, ∀ x, f x = min (x - b) 0 / 2) ∨
    ∃ a b, b ≤ a ∧ ∀ x, f x = (max (x - a) 0 + min (x - b) 0) / 2

theorem p7_deriv {f : ℝ → ℝ} (hf : Cont f) {C : ℝ} (hC : ∀ x, integral f 0 x = f x ^ 2 + C)
    {t : ℝ} (ht : f t ≠ 0) : HasDerivAtPoint f t (1 / 2) := by
  have hG : ∀ x, HasDerivAt (fun y => integral f 0 y - C) (f x) x := fun x =>
    (Bridge.to_hasDerivAt (ftc_global hf 0 x)).sub_const C
  have hsq : ∀ y, integral f 0 y - C = f y ^ 2 := fun y => by rw [hC y]; ring
  have hs0 : integral f 0 t - C ≠ 0 := by rw [hsq t]; exact pow_ne_zero 2 ht
  obtain ⟨δ, hδ, hδf⟩ := hf t (|f t|) (abs_pos.mpr ht)
  have hd := (hG t).sqrt hs0
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hloc : ∀ y, |y - t| < δ → -Real.sqrt (integral f 0 y - C) = f y := fun y hy => by
      have h1 := hδf y hy
      rw [abs_of_neg hneg, abs_lt] at h1
      have hfy : f y < 0 := by linarith [h1.2]
      rw [hsq y, Real.sqrt_sq_eq_abs, abs_of_neg hfy, neg_neg]
    refine problem21_b hδ hloc (Bridge.of_hasDerivAt (hd.neg.congr_deriv ?_))
    rw [hsq t, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    field_simp
  · have hloc : ∀ y, |y - t| < δ → Real.sqrt (integral f 0 y - C) = f y := fun y hy => by
      have h1 := hδf y hy
      rw [abs_of_pos hpos, abs_lt] at h1
      have hfy : 0 < f y := by linarith [h1.1]
      rw [hsq y, Real.sqrt_sq hfy.le]
    refine problem21_b hδ hloc (Bridge.of_hasDerivAt (hd.congr_deriv ?_))
    rw [hsq t, Real.sqrt_sq hpos.le]
    field_simp

theorem mvt_half {f : ℝ → ℝ} (hf : Cont f) {u v : ℝ} (huv : u < v)
    (hd : ∀ t ∈ Ioo u v, HasDerivAtPoint f t (1 / 2)) : f v = f u + (v - u) / 2 := by
  obtain ⟨ξ, _, e⟩ := Chapter11.theorem4 (f' := fun _ => 1 / 2) huv (fun y _ => hf y) hd
  have : v - u ≠ 0 := by linarith
  rw [eq_div_iff this] at e
  linarith

theorem p7_right {f : ℝ → ℝ} (hf : Cont f) (hd : ∀ t, f t ≠ 0 → HasDerivAtPoint f t (1 / 2))
    {x₀ : ℝ} (h0 : 0 < f x₀) : ∀ x, x₀ ≤ x → f x = f x₀ + (x - x₀) / 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => Bridge.to_continuousAt (hf x)
  have hposall : ∀ x, x₀ ≤ x → 0 < f x := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x₁, hx₁, hfx₁⟩ := hcon
    have hSc : IsClosed (Icc x₀ x₁ ∩ {t | f t ≤ 0}) :=
      isClosed_Icc.inter (isClosed_le hcont continuous_const)
    have hSne : (Icc x₀ x₁ ∩ {t | f t ≤ 0}).Nonempty := ⟨x₁, ⟨hx₁, le_rfl⟩, hfx₁⟩
    have hSb : BddBelow (Icc x₀ x₁ ∩ {t | f t ≤ 0}) := ⟨x₀, fun t ht => ht.1.1⟩
    have hz := hSc.csInf_mem hSne hSb
    have hfz : f (sInf (Icc x₀ x₁ ∩ {t | f t ≤ 0})) ≤ 0 := hz.2
    have hzx : x₀ < sInf (Icc x₀ x₁ ∩ {t | f t ≤ 0}) :=
      lt_of_le_of_ne hz.1.1 (fun h => by rw [← h] at hfz; linarith)
    have hbelow : ∀ t, x₀ ≤ t → t < sInf (Icc x₀ x₁ ∩ {t | f t ≤ 0}) → 0 < f t :=
      fun t ht1 ht2 => by
        by_contra hneg
        push_neg at hneg
        have : sInf (Icc x₀ x₁ ∩ {t | f t ≤ 0}) ≤ t :=
          csInf_le hSb ⟨⟨ht1, by linarith [hz.1.2]⟩, hneg⟩
        linarith
    have := mvt_half hf hzx (fun t ht => hd t (hbelow t ht.1.le ht.2).ne')
    linarith
  intro x hx
  rcases hx.lt_or_eq with h | h
  · exact mvt_half hf h (fun t ht => hd t (hposall t ht.1.le).ne')
  · rw [h]; ring

theorem p7_back {f : ℝ → ℝ} (hf : Cont f) (hd : ∀ t, f t ≠ 0 → HasDerivAtPoint f t (1 / 2))
    {x : ℝ} (hx : 0 < f x) : ∀ y, x - 2 * f x < y → y ≤ x → f y = (y - (x - 2 * f x)) / 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => Bridge.to_continuousAt (hf x)
  intro y hy1 hy2
  by_cases hfy : 0 < f y
  · have := p7_right hf hd hfy x hy2; linarith
  · push_neg at hfy
    exfalso
    have hSc : IsClosed (Icc y x ∩ {t | f t ≤ 0}) :=
      isClosed_Icc.inter (isClosed_le hcont continuous_const)
    have hSne : (Icc y x ∩ {t | f t ≤ 0}).Nonempty := ⟨y, ⟨le_rfl, hy2⟩, hfy⟩
    have hSb : BddAbove (Icc y x ∩ {t | f t ≤ 0}) := ⟨x, fun t ht => ht.1.2⟩
    have hz := hSc.csSup_mem hSne hSb
    have hfz : f (sSup (Icc y x ∩ {t | f t ≤ 0})) ≤ 0 := hz.2
    have hzx : sSup (Icc y x ∩ {t | f t ≤ 0}) < x :=
      lt_of_le_of_ne hz.1.2 (fun h => by rw [h] at hfz; linarith)
    have habove : ∀ t, sSup (Icc y x ∩ {t | f t ≤ 0}) < t → t ≤ x →
        f t = (t - (x - 2 * f x)) / 2 := fun t ht1 ht2 => by
      have hft : 0 < f t := by
        by_contra hneg
        push_neg at hneg
        have : t ≤ sSup (Icc y x ∩ {t | f t ≤ 0}) :=
          le_csSup hSb ⟨⟨by linarith [hz.1.1], ht2⟩, hneg⟩
        linarith
      have := p7_right hf hd hft x ht2
      linarith
    have hza : x - 2 * f x < sSup (Icc y x ∩ {t | f t ≤ 0}) := lt_of_lt_of_le hy1 hz.1.1
    obtain ⟨δ, hδ, hδf⟩ := hf (sSup (Icc y x ∩ {t | f t ≤ 0}))
      ((sSup (Icc y x ∩ {t | f t ≤ 0}) - (x - 2 * f x)) / 2) (by linarith)
    have ht1 : sSup (Icc y x ∩ {t | f t ≤ 0}) <
        min (sSup (Icc y x ∩ {t | f t ≤ 0}) + δ / 2) x := lt_min (by linarith) hzx
    have ht2 : min (sSup (Icc y x ∩ {t | f t ≤ 0}) + δ / 2) x ≤ x := min_le_right _ _
    have ht3 : |min (sSup (Icc y x ∩ {t | f t ≤ 0}) + δ / 2) x - sSup (Icc y x ∩ {t | f t ≤ 0})| < δ := by
      rw [abs_of_pos (by linarith)]
      linarith [min_le_left (sSup (Icc y x ∩ {t | f t ≤ 0}) + δ / 2) x]
    have := hδf _ ht3
    rw [habove _ ht1 ht2, abs_lt] at this
    linarith [this.2]

theorem p7_reflect {f : ℝ → ℝ} (hf : Cont f) (hd : ∀ t, f t ≠ 0 → HasDerivAtPoint f t (1 / 2)) :
    Cont (fun s => -f (-s)) ∧ ∀ t, -f (-t) ≠ 0 → HasDerivAtPoint (fun s => -f (-s)) t (1 / 2) := by
  constructor
  · intro s
    exact Bridge.of_continuousAt ((Bridge.to_continuousAt (hf (-s))).comp continuousAt_neg).neg
  · intro t ht
    have h1 := hd (-t) (fun h => ht (by rw [h, neg_zero]))
    have h2 := Chapter10.neg_deriv (Chapter10.theorem9 (Bridge.of_hasDerivAt (hasDerivAt_neg t)) h1)
    simp only [Function.comp_def] at h2
    rwa [show -(1 / 2 * -1 : ℝ) = 1 / 2 by ring] at h2

theorem p7_pos {f : ℝ → ℝ} (hf : Cont f) (hd : ∀ t, f t ≠ 0 → HasDerivAtPoint f t (1 / 2))
    {x₀ : ℝ} (h0 : 0 < f x₀) :
    (∀ y, x₀ - 2 * f x₀ < y → f y = (y - (x₀ - 2 * f x₀)) / 2) ∧
      (∀ y, y ≤ x₀ - 2 * f x₀ → f y ≤ 0) := by
  constructor
  · intro y hy
    rcases le_total x₀ y with h | h
    · have := p7_right hf hd h0 y h; linarith
    · exact p7_back hf hd h0 y hy h
  · intro y hy
    by_contra hpos
    push_neg at hpos
    have := p7_right hf hd hpos x₀ (by linarith)
    linarith

theorem p7_neg {f : ℝ → ℝ} (hf : Cont f) (hd : ∀ t, f t ≠ 0 → HasDerivAtPoint f t (1 / 2))
    {x₀ : ℝ} (h0 : f x₀ < 0) :
    (∀ y, y < x₀ - 2 * f x₀ → f y = (y - (x₀ - 2 * f x₀)) / 2) ∧
      (∀ y, x₀ - 2 * f x₀ ≤ y → 0 ≤ f y) := by
  obtain ⟨hg, hgd⟩ := p7_reflect hf hd
  have hg0 : 0 < -f (-(-x₀)) := by rw [neg_neg]; linarith
  obtain ⟨h1, h2⟩ := p7_pos hg hgd hg0
  constructor
  · intro y hy
    have := h1 (-y) (by simp only [neg_neg]; linarith)
    simp only [neg_neg] at this
    linarith
  · intro y hy
    have := h2 (-y) (by simp only [neg_neg]; linarith)
    simp only [neg_neg] at this
    linarith

/-- Problem 7: the continuous `f` with `∫₀ˣ f = f(x)² + C` for some constant `C` are exactly
the functions of `P7sol` (`0`, or pieces of slope `1/2` joined by a zero stretch).
(Differentiating, `f = 2ff'`, so `f' = 1/2` wherever `f ≠ 0`.) -/
theorem problem7 {f : ℝ → ℝ} (hf : Cont f) :
    (∃ C, ∀ x, integral f 0 x = f x ^ 2 + C) ↔ P7sol f := by
  constructor
  · rintro ⟨C, hC⟩
    have hd : ∀ t, f t ≠ 0 → HasDerivAtPoint f t (1 / 2) := fun t ht => p7_deriv hf hC ht
    by_cases hP : ∃ x, 0 < f x <;> by_cases hN : ∃ x, f x < 0
    · obtain ⟨x₁, h1⟩ := hP
      obtain ⟨x₂, h2⟩ := hN
      obtain ⟨hp1, hp2⟩ := p7_pos hf hd h1
      obtain ⟨hn1, hn2⟩ := p7_neg hf hd h2
      have hba : x₂ - 2 * f x₂ ≤ x₁ - 2 * f x₁ := by
        by_contra hlt
        push_neg at hlt
        have e1 := hp1 (((x₁ - 2 * f x₁) + (x₂ - 2 * f x₂)) / 2) (by linarith)
        have e2 := hn1 (((x₁ - 2 * f x₁) + (x₂ - 2 * f x₂)) / 2) (by linarith)
        linarith
      refine Or.inr (Or.inr (Or.inr ⟨x₁ - 2 * f x₁, x₂ - 2 * f x₂, hba, fun x => ?_⟩))
      rcases lt_or_ge (x₁ - 2 * f x₁) x with h | h
      · rw [hp1 x h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
      · rcases lt_or_ge x (x₂ - 2 * f x₂) with h' | h'
        · rw [hn1 x h', max_eq_right (by linarith), min_eq_left (by linarith)]; ring
        · have e3 := hp2 x h
          have e4 := hn2 x h'
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          linarith
    · obtain ⟨x₁, h1⟩ := hP
      obtain ⟨hp1, hp2⟩ := p7_pos hf hd h1
      push_neg at hN
      refine Or.inr (Or.inl ⟨x₁ - 2 * f x₁, fun x => ?_⟩)
      rcases lt_or_ge (x₁ - 2 * f x₁) x with h | h
      · rw [hp1 x h, max_eq_left (by linarith)]
      · rw [max_eq_right (by linarith)]
        have := hp2 x h
        have := hN x
        linarith
    · obtain ⟨x₂, h2⟩ := hN
      obtain ⟨hn1, hn2⟩ := p7_neg hf hd h2
      push_neg at hP
      refine Or.inr (Or.inr (Or.inl ⟨x₂ - 2 * f x₂, fun x => ?_⟩))
      rcases lt_or_ge x (x₂ - 2 * f x₂) with h | h
      · rw [hn1 x h, min_eq_left (by linarith)]
      · rw [min_eq_right (by linarith)]
        have := hn2 x h
        have := hP x
        linarith
    · push_neg at hP hN
      exact Or.inl fun x => le_antisymm (hP x) (hN x)
  · intro hsol
    refine ⟨-(f 0 ^ 2), fun x => ?_⟩
    have hderiv : ∀ x, HasDerivAtPoint (fun x => f x ^ 2) x (f x) := by
      rcases hsol with h | ⟨a, h⟩ | ⟨b, h⟩ | ⟨a, b, hba, h⟩
      · intro x
        have e : (fun x => f x ^ 2) = fun _ => 0 := funext fun y => by rw [h y]; ring
        rw [e, h x]; exact hasDeriv_const 0 x
      · intro x
        have e : (fun x => f x ^ 2) = fun x => (1 / 4) * max (x - a) 0 ^ 2 :=
          funext fun y => by rw [h y]; ring
        rw [e, h x]
        have := Chapter10.theorem5 (1 / 4) (hasDeriv_maxsq a x)
        convert this using 1; ring
      · intro x
        have e : (fun x => f x ^ 2) = fun x => (1 / 4) * min (x - b) 0 ^ 2 :=
          funext fun y => by rw [h y]; ring
        rw [e, h x]
        have := Chapter10.theorem5 (1 / 4) (hasDeriv_minsq b x)
        convert this using 1; ring
      · intro x
        have e : (fun x => f x ^ 2) =
            fun x => (1 / 4) * max (x - a) 0 ^ 2 + (1 / 4) * min (x - b) 0 ^ 2 :=
          funext fun y => by
            rw [h y]
            have : max (y - a) 0 * min (y - b) 0 = 0 := by
              rcases le_total y a with h1 | h1
              · rw [max_eq_right (by linarith), zero_mul]
              · rw [min_eq_right (by linarith), mul_zero]
            linear_combination (1 / 2) * this
        rw [e, h x]
        have := Chapter10.theorem3 (Chapter10.theorem5 (1 / 4) (hasDeriv_maxsq a x))
          (Chapter10.theorem5 (1 / 4) (hasDeriv_minsq b x))
        convert this using 1; ring
    rw [ftc2_all hf hderiv 0 x]
    ring

/-! ## Problem 9 -/

/-- Problem 9: `f(x) = cos(1/x)` for `x ≠ 0`, `f(0) = 0`. -/
noncomputable def f9 (x : ℝ) : ℝ := if x = 0 then 0 else Real.cos (1 / x)

theorem cont_of_eq_near {f g : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ) (hg : ContinuousAtPoint g x)
    (h : ∀ y, |y - x| < δ → f y = g y) : ContinuousAtPoint f x := by
  intro ε hε
  obtain ⟨δ', hδ', h'⟩ := hg ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun y hy => ?_⟩
  rw [h y (lt_of_lt_of_le hy (min_le_left _ _)), h x (by simpa using hδ)]
  exact h' y (lt_of_lt_of_le hy (min_le_right _ _))

/-- Problem 9 (answer: yes).  `F(x) = ∫₀ˣ f` is differentiable at `0` with `F'(0) = 0`,
although `f` is not continuous at `0`: with `g(x) = x² sin(1/x)` (page 177),
`f = k - g'` for the continuous `k(x) = 2x sin(1/x)`, so `F = ∫₀ˣ k - g`. -/
theorem problem9 : HasDerivAtPoint (fun x => integral f9 0 x) 0 0 := by
  -- `k(x) = 2x sin(1/x)` is continuous
  have hk : Cont (fun x => 2 * x * Real.sin (1 / x)) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      intro ε hε
      refine ⟨ε / 2, by linarith, fun y hy => ?_⟩
      simp only [mul_zero, zero_mul, sub_zero] at hy ⊢
      rw [abs_mul, abs_mul]
      have := Real.abs_sin_le_one (1 / y)
      have : |(2:ℝ)| = 2 := by norm_num
      nlinarith [abs_nonneg y, abs_nonneg (Real.sin (1 / y))]
    · exact Bridge.of_continuousAt ((continuousAt_const.mul continuousAt_id).mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx)))
  -- `g(x) = x² sin(1/x)` has `g' = k - f`
  have hg : ∀ x, HasDerivAtPoint (fun x => x ^ 2 * Real.sin (1 / x)) x
      (2 * x * Real.sin (1 / x) - f9 x) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have e : (fun x => if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)) =
          fun x => x ^ 2 * Real.sin (1 / x) := funext fun y => by
        split_ifs with h
        · rw [h]; simp
        · rfl
      have := Chapter09.xsqsin_differentiable
      rw [e] at this
      simpa [f9] using this
    · have := Chapter10.xsqsin_deriv_ne_zero hx Bridge.hasDeriv_sin
      simpa [f9, hx] using this
  -- `f` is integrable on every interval
  have hloc : LocInt f9 := by
    intro p q hpq
    refine integrable_of_cont_off (c := 0) hpq ⟨1, fun x _ => ?_⟩ (fun x _ hx => ?_)
    · simp only [f9]; split_ifs
      · simp
      · exact Real.abs_cos_le_one _
    · refine cont_of_eq_near (g := fun x => Real.cos (1 / x)) (δ := |x|) (abs_pos.mpr hx)
        (Bridge.of_continuousAt (Real.continuous_cos.continuousAt.comp
          (continuousAt_const.div continuousAt_id hx))) (fun y hy => ?_)
      have hy0 : y ≠ 0 := by
        intro h; rw [h, zero_sub, abs_neg] at hy; linarith
      simp [f9, hy0]
  -- `H = ∫₀ˣ k - g` is an antiderivative of `f` everywhere
  have hH : ∀ x, HasDerivAtPoint (fun x => integral (fun x => 2 * x * Real.sin (1 / x)) 0 x -
      x ^ 2 * Real.sin (1 / x)) x (f9 x) := fun x => by
    have := Chapter10.sub_deriv (ftc_global hk 0 x) (hg x)
    rwa [sub_sub_cancel] at this
  have hF : (fun x => integral f9 0 x) = fun x =>
      (integral (fun x => 2 * x * Real.sin (1 / x)) 0 x - x ^ 2 * Real.sin (1 / x)) -
      (integral (fun x => 2 * x * Real.sin (1 / x)) 0 0 - 0 ^ 2 * Real.sin (1 / 0)) :=
    funext fun x => ftc2_loc hloc hH 0 x
  rw [hF]
  have := Chapter10.sub_deriv (hH 0) (Chapter10.theorem1
    (integral (fun x => 2 * x * Real.sin (1 / x)) 0 0 - 0 ^ 2 * Real.sin (1 / 0)) 0)
  simpa [f9] using this

/-! ## Problem 10 -/

/-- Problem 10(i), via Problem 13-23: `1/(7√2) ≤ ∫₀¹ x⁶/√(1 + x²) dx ≤ 1/7`. -/
theorem problem10_i :
    1 / (7 * Real.sqrt 2) ≤ integral (fun x => x ^ 6 / Real.sqrt (1 + x ^ 2)) 0 1 ∧
      integral (fun x => x ^ 6 / Real.sqrt (1 + x ^ 2)) 0 1 ≤ 1 / 7 := by
  have hc : Chapter07.ContinuousOnIcc (fun x => 1 / Real.sqrt (1 + x ^ 2)) 0 1 := fun x _ =>
    Bridge.of_continuousAt (continuousAt_const.div (by fun_prop) (by positivity))
  obtain ⟨hint, hval⟩ := Chapter13.integral_pow 6 le_rfl one_pos
  obtain ⟨ξ, hξ, h⟩ := Chapter13.problem23_c one_pos hc hint (fun x hx => by positivity)
  have e : (fun x => x ^ 6 / Real.sqrt (1 + x ^ 2)) =
      fun x => 1 / Real.sqrt (1 + x ^ 2) * x ^ 6 := funext fun x => by ring
  rw [e, h, hval]
  have hs1 : 1 ≤ Real.sqrt (1 + ξ ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + ξ ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at this
  have hs2 : Real.sqrt (1 + ξ ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2])
  have hs0 : 0 < Real.sqrt (1 + ξ ^ 2) := by linarith
  have h7 : (1:ℝ) ^ (6 + 1) / ((6:ℕ) + 1) - 0 ^ (6 + 1) / ((6:ℕ) + 1) = 1 / 7 := by norm_num
  rw [h7]
  have hinv1 : 1 / Real.sqrt 2 ≤ 1 / Real.sqrt (1 + ξ ^ 2) := one_div_le_one_div_of_le hs0 hs2
  have hinv2 : 1 / Real.sqrt (1 + ξ ^ 2) ≤ 1 := by rw [div_le_one hs0]; exact hs1
  constructor
  · calc 1 / (7 * Real.sqrt 2) = 1 / Real.sqrt 2 * (1 / 7) := by ring
      _ ≤ 1 / Real.sqrt (1 + ξ ^ 2) * (1 / 7) := by linarith
  · linarith

/-- Problem 10(ii), via Problem 13-23: `3/8 ≤ ∫₀^{1/2} √((1 - x)/(1 + x)) dx ≤ √3/4`
(write the integrand as `(1 - x) · 1/√(1 - x²)`). -/
theorem problem10_ii :
    3 / 8 ≤ integral (fun x => Real.sqrt ((1 - x) / (1 + x))) 0 (1 / 2) ∧
      integral (fun x => Real.sqrt ((1 - x) / (1 + x))) 0 (1 / 2) ≤ Real.sqrt 3 / 4 := by
  have hc : Chapter07.ContinuousOnIcc (fun x => 1 / Real.sqrt (1 - x ^ 2)) 0 (1 / 2) :=
    fun x hx => cont_arcsin_integrand ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgc : Cont (fun x => 1 - x) := fun x => Bridge.of_continuousAt (by fun_prop)
  have hgval : integral (fun x => 1 - x) 0 (1 / 2) = 3 / 8 := by
    rw [ftc2_all hgc (G := fun x => x - x ^ 2 / 2) (fun x => Bridge.of_hasDerivAt
      (((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)))]
    norm_num
  obtain ⟨ξ, hξ, h⟩ := Chapter13.problem23_c (by norm_num) hc (integrable_of_cont hgc (by norm_num))
    (fun x hx => by linarith [hx.2])
  have e : integral (fun x => Real.sqrt ((1 - x) / (1 + x))) 0 (1 / 2) =
      integral (fun x => 1 / Real.sqrt (1 - x ^ 2) * (1 - x)) 0 (1 / 2) := by
    apply integral_congr_Icc (by norm_num)
    intro x hx
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.sqrt_mul h1.le, Real.sqrt_div h1.le]
    have s1 : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1
    have s2 : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr h2
    have s3 : Real.sqrt (1 - x) * Real.sqrt (1 - x) = 1 - x := Real.mul_self_sqrt h1.le
    field_simp
    nlinarith [Real.sq_sqrt h1.le, s3]
  rw [e, h, hgval]
  have hξ2 : ξ ^ 2 ≤ 1 / 4 := by nlinarith [hξ.1, hξ.2]
  have hs0 : 0 < Real.sqrt (1 - ξ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs1 : Real.sqrt (1 - ξ ^ 2) ≤ 1 := by
    have := Real.sqrt_le_sqrt (show 1 - ξ ^ 2 ≤ (1:ℝ) by nlinarith)
    rwa [Real.sqrt_one] at this
  have hsq : Real.sqrt (1 - ξ ^ 2) ^ 2 = 1 - ξ ^ 2 := Real.sq_sqrt (by nlinarith)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs0]; nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hs0 (by norm_num)]
    nlinarith [mul_pos h30 hs0, sq_nonneg (Real.sqrt 3 * Real.sqrt (1 - ξ ^ 2) - 3 / 2)]

/-! ## Problem 18 -/

/-- Problem 18(b): if `C₁` is `y = xᵐ` and `C` is `y = c xᵐ` (`c > 1`), then `C` bisects `C₁`
and `C₂ : y = k xᵐ` with `k = mᵐ c^{m+1}/((m - 1)c + 1)ᵐ`: for every point `(x, c xᵐ)` of `C`
the area `A = ∫₀ˣ (c tᵐ - tᵐ) dt` between `C` and `C₁` equals the area
`B = ∫₀^{c xᵐ} ((s/c)^{1/m} - (s/k)^{1/m}) ds` between `C₂` and `C`. -/
theorem problem18_b {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 1 < c) {x : ℝ} (hx : 0 ≤ x) :
    integral (fun t => c * t ^ m - t ^ m) 0 x =
      integral (fun s => (s / c) ^ ((m:ℝ)⁻¹) -
        (s / ((m:ℝ) ^ m * c ^ (m + 1) / (((m:ℝ) - 1) * c + 1) ^ m)) ^ ((m:ℝ)⁻¹)) 0 (c * x ^ m) := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc0 : 0 < c := by linarith
  -- the left side
  have hA : integral (fun t => c * t ^ m - t ^ m) 0 x = (c - 1) * x ^ (m + 1) / (m + 1) := by
    rw [ftc2_all (G := fun t => (c - 1) * t ^ (m + 1) / (m + 1))
      (fun t => Bridge.of_continuousAt (by fun_prop)) (fun t => Bridge.of_hasDerivAt
        ((((hasDerivAt_pow (m + 1) t).const_mul (c - 1)).div_const ((m:ℝ) + 1)).congr_deriv
          (by push_cast; field_simp)))]
    simp
  rw [hA]
  set u := c ^ ((m:ℝ)⁻¹) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hc0 _
  have hum : u ^ m = c := Real.rpow_inv_natCast_pow hc0.le hm0
  set D := ((m:ℝ) - 1) * c + 1 with hD
  have hD0 : 0 < D := by nlinarith
  set κ := (m:ℝ) * c * u / D with hκ
  have hκ0 : 0 < κ := by positivity
  have hk : (m:ℝ) ^ m * c ^ (m + 1) / D ^ m = κ ^ m := by
    rw [hκ, div_pow, mul_pow, mul_pow, hum, pow_succ]
    ring
  rw [hk]
  set α := 1 / u - 1 / κ with hα
  -- the integrand is `α s^{1/m}` on `[0, ∞)`
  have hint : ∀ s, 0 ≤ s → (s / c) ^ ((m:ℝ)⁻¹) - (s / κ ^ m) ^ ((m:ℝ)⁻¹) = α * s ^ ((m:ℝ)⁻¹) := by
    intro s hs
    rw [Real.div_rpow hs hc0.le, Real.div_rpow hs (by positivity),
      Real.pow_rpow_inv_natCast hκ0.le hm0, ← hu, hα]
    ring
  rcases hx.lt_or_eq with hx0 | rfl
  · have hY : 0 < c * x ^ m := by positivity
    rw [corollary (f := fun s => (s / c) ^ ((m:ℝ)⁻¹) - (s / κ ^ m) ^ ((m:ℝ)⁻¹))
      (g := fun s => α * ((m:ℝ) / (m + 1)) * s ^ (1 + (m:ℝ)⁻¹)) hY
      (fun s hs => Bridge.of_continuousAt (ContinuousAt.sub
        ((continuousAt_id.div_const c).rpow_const (Or.inr (by positivity)))
        ((continuousAt_id.div_const (κ ^ m)).rpow_const (Or.inr (by positivity)))))
      (fun s hs => by
        rw [hint s hs.1]
        refine Bridge.of_hasDerivAt (((Real.hasDerivAt_rpow_const (x := s) (p := 1 + (m:ℝ)⁻¹)
          (Or.inr (by linarith [inv_nonneg.mpr (show (0:ℝ) ≤ m by positivity)]))).const_mul
            (α * ((m:ℝ) / (m + 1)))).congr_deriv ?_)
        rw [show 1 + (m:ℝ)⁻¹ - 1 = (m:ℝ)⁻¹ by ring]
        field_simp)]
    rw [Real.zero_rpow (by positivity), Real.rpow_add hY, Real.rpow_one,
      Real.mul_rpow hc0.le (by positivity), Real.pow_rpow_inv_natCast hx hm0, ← hu, hα, hκ]
    field_simp
    ring
  · simp [integral_self, zero_pow hm0]

/-- Problem 18(a): `C₁ : y = x²`, `C : y = 2x²`; then `C₂ : y = (32/9) x²`. -/
theorem problem18_a {x : ℝ} (hx : 0 ≤ x) :
    integral (fun t => 2 * t ^ 2 - t ^ 2) 0 x =
      integral (fun s => Real.sqrt (s / 2) - Real.sqrt (s / (32 / 9))) 0 (2 * x ^ 2) := by
  rw [problem18_b (m := 2) (by norm_num) (c := 2) (by norm_num) hx]
  congr 1
  funext s
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  norm_num

/-! ## Problem 20 -/

/-- Problem 20: the Intermediate Value Theorem from the Fundamental Theorem and Darboux's
Theorem: extend `f` continuously by constants, so `F(x) = ∫ₐˣ f` has `F' = f` everywhere,
and `F'` has the intermediate value property. -/
theorem problem20 {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hf : Chapter07.ContinuousOnIcc f a b)
    (hc : f a < c ∧ c < f b) : ∃ x ∈ Ioo a b, f x = c := by
  have hclamp : ∀ x y : ℝ, |max a (min y b) - max a (min x b)| ≤ |y - x| := fun x y => by
    rw [abs_le]
    have h1 := neg_abs_le (y - x)
    have h2 := le_abs_self (y - x)
    constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith)
  have hFc : Cont (fun x => f (max a (min x b))) := fun x ε hε => by
    have hxI : max a (min x b) ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
    obtain ⟨δ, hδ, h⟩ := hf _ hxI ε hε
    exact ⟨δ, hδ, fun y hy => h _ (lt_of_le_of_lt (hclamp x y) hy)⟩
  have hFa : f (max a (min a b)) = f a := by rw [min_eq_left hab.le, max_self]
  have hFb : f (max a (min b b)) = f b := by rw [min_self, max_eq_right hab.le]
  obtain ⟨x, hx, hFx⟩ := Chapter11.problem54_c (f := fun y => integral (fun x => f (max a (min x b))) a y)
    (f' := fun x => f (max a (min x b))) hab (fun x _ => ftc_global hFc a x)
    ⟨by rw [hFa]; exact hc.1, by rw [hFb]; exact hc.2⟩
  refine ⟨x, hx, ?_⟩
  have e : max a (min x b) = x := by rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
  simpa [e] using hFx

/-! ## Problem 23(c), (d), (e) -/

/-- A continuous function that never vanishes on an open interval keeps one sign there. -/
theorem sign_const {h : ℝ → ℝ} {p q : ℝ} (hc : ∀ x ∈ Ioo p q, ContinuousAtPoint h x)
    (hne : ∀ x ∈ Ioo p q, h x ≠ 0) :
    (∀ x ∈ Ioo p q, 0 < h x) ∨ (∀ x ∈ Ioo p q, h x < 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩ := hcon
  have h1' : h x₁ < 0 := lt_of_le_of_ne h1 (hne x₁ hx₁)
  have h2' : 0 < h x₂ := lt_of_le_of_ne h2 (hne x₂ hx₂).symm
  rcases lt_or_gt_of_ne (show x₁ ≠ x₂ by rintro rfl; linarith) with hlt | hlt
  · obtain ⟨z, hz, hz0⟩ := Chapter07.theorem4 hlt
      (fun t ht => hc t ⟨by linarith [hx₁.1, ht.1], by linarith [hx₂.2, ht.2]⟩) ⟨h1', h2'⟩
    exact hne z ⟨by linarith [hx₁.1, hz.1], by linarith [hx₂.2, hz.2]⟩ hz0
  · obtain ⟨z, hz, hz0⟩ := Chapter07.theorem5 hlt
      (fun t ht => hc t ⟨by linarith [hx₂.1, ht.1], by linarith [hx₁.2, ht.2]⟩) ⟨h1', h2'⟩
    exact hne z ⟨by linarith [hx₂.1, hz.1], by linarith [hx₁.2, hz.2]⟩ hz0

theorem deriv_of_eq_on {u v : ℝ → ℝ} {p q x d : ℝ} (hx : x ∈ Ioo p q)
    (h : ∀ t ∈ Ioo p q, u t = v t) (hv : HasDerivAtPoint v x d) : HasDerivAtPoint u x d :=
  problem21_b (δ := min (x - p) (q - x)) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    (fun t ht => by
      have h1 := lt_of_lt_of_le ht (min_le_left _ _)
      have h2 := lt_of_lt_of_le ht (min_le_right _ _)
      rw [abs_lt] at h1 h2
      exact (h t ⟨by linarith, by linarith⟩).symm) hv

theorem p23c_Q {y y' : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hy : ∀ x ∈ S, HasDerivAtPoint y x (y' x)) (hode : ∀ x ∈ S, (1 + y x) * y' x = 1 + x ^ 2)
    {x z : ℝ} (hx : x ∈ S) (hz : z ∈ S) :
    (1 + y x) ^ 2 - (2 * x + 2 / 3 * x ^ 3) = (1 + y z) ^ 2 - (2 * z + 2 / 3 * z ^ 3) := by
  have := const_on (g := fun x => (1 + y x) * (1 + y x) - (2 * x + 2 / 3 * (x * x * x))) hS
    (fun t ht => by
      have hy1 : HasDerivAt (fun x => 1 + y x) (y' t) t := (Bridge.to_hasDerivAt (hy t ht)).const_add 1
      have hid := hasDerivAt_id' t
      refine Bridge.of_hasDerivAt (((hy1.mul hy1).sub ((hid.const_mul 2).add
        (((hid.mul hid).mul hid).const_mul (2 / 3)))).congr_deriv ?_)
      try simp only [Pi.mul_apply]
      linear_combination 2 * hode t ht) hx hz
  try simp only at this
  linear_combination this

/-- Problem 23(c): on an interval, `y' = (1 + x²)/(1 + y)` iff `y + y²/2 = x + x³/3 + c`,
i.e. iff `y = -1 ± √(1 + 2x + 2x³/3 + 2c)` with the radicand positive. -/
theorem problem23_c {y y' : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hy : ∀ x ∈ Ioo p q, HasDerivAtPoint y x (y' x)) :
    (∀ x ∈ Ioo p q, 1 + y x ≠ 0 ∧ y' x = (1 + x ^ 2) / (1 + y x)) ↔
      ∃ c : ℝ, (∀ x ∈ Ioo p q, 0 < 1 + 2 * x + 2 * x ^ 3 / 3 + 2 * c) ∧
        ((∀ x ∈ Ioo p q, y x = -1 + Real.sqrt (1 + 2 * x + 2 * x ^ 3 / 3 + 2 * c)) ∨
          (∀ x ∈ Ioo p q, y x = -1 - Real.sqrt (1 + 2 * x + 2 * x ^ 3 / 3 + 2 * c))) := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  constructor
  · intro h
    have hode : ∀ x ∈ Ioo p q, (1 + y x) * y' x = 1 + x ^ 2 := fun x hx => by
      have h0 := (h x hx).1
      rw [(h x hx).2]; field_simp
    set c := ((1 + y ((p + q) / 2)) ^ 2 - (2 * ((p + q) / 2) + 2 / 3 * ((p + q) / 2) ^ 3) - 1) / 2
    have hsq : ∀ x ∈ Ioo p q, (1 + y x) ^ 2 = 1 + 2 * x + 2 * x ^ 3 / 3 + 2 * c := fun x hx => by
      have := p23c_Q ordConnected_Ioo hy hode hx hm
      simp only [c]; linarith
    refine ⟨c, fun x hx => by
      rw [← hsq x hx]; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (h x hx).1)), ?_⟩
    have hcont : ∀ x ∈ Ioo p q, ContinuousAtPoint (fun x => 1 + y x) x := fun x hx =>
      Chapter09.theorem1 ⟨_, Chapter10.theorem3 (Chapter10.theorem1 1 x) (hy x hx)⟩
    rcases sign_const hcont (fun x hx => (h x hx).1) with hp | hn
    · left; intro x hx; rw [← hsq x hx, Real.sqrt_sq (hp x hx).le]; ring
    · right; intro x hx; rw [← hsq x hx, Real.sqrt_sq_eq_abs, abs_of_neg (hn x hx)]; ring
  · rintro ⟨c, hpos, hform⟩ x hx
    have hsq : ∀ t ∈ Ioo p q, (1 + y t) ^ 2 = 1 + 2 * t + 2 * t ^ 3 / 3 + 2 * c := by
      rcases hform with hf | hf <;> intro t ht <;> rw [hf t ht] <;>
        linear_combination Real.sq_sqrt (hpos t ht).le
    have hne : 1 + y x ≠ 0 := fun h0 => by
      have := hsq x hx; rw [h0] at this; nlinarith [hpos x hx]
    have d1 : HasDerivAtPoint (fun t => (1 + y t) ^ 2) x (2 * (1 + y x) * y' x) :=
      Bridge.of_hasDerivAt ((((Bridge.to_hasDerivAt (hy x hx)).const_add 1).pow 2).congr_deriv
        (by norm_num))
    have d2 : HasDerivAtPoint (fun t => (1 + y t) ^ 2) x (2 + 2 * x ^ 2) :=
      deriv_of_eq_on hx hsq (Bridge.of_hasDerivAt
        (((((hasDerivAt_id' x).const_mul 2).const_add 1).add
          (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add_const (2 * c) |>.congr_deriv
            (by norm_num <;> ring)))
    have := deriv_unique d1 d2
    exact ⟨hne, by rw [eq_div_iff hne]; linarith⟩

/-- Problem 23(c): no solution of `y' = (1 + x²)/(1 + y)` has all of `ℝ` as its domain. -/
theorem problem23_c_no_global : ¬ ∃ y y' : ℝ → ℝ, (∀ x, HasDerivAtPoint y x (y' x)) ∧
    ∀ x, (1 + y x) * y' x = 1 + x ^ 2 := by
  rintro ⟨y, y', hy, hode⟩
  have hQ := fun x => p23c_Q (S := univ) ordConnected_univ (fun x _ => hy x) (fun x _ => hode x)
    (mem_univ x) (mem_univ 0)
  have h := hQ (-(|(1 + y 0) ^ 2 - (2 * 0 + 2 / 3 * 0 ^ 3)| + 3))
  generalize hK : (1 + y 0) ^ 2 - (2 * 0 + 2 / 3 * 0 ^ 3) = K at h
  have hM : 3 ≤ |K| + 3 := by linarith [abs_nonneg K]
  have hsq9 : 9 ≤ (|K| + 3) ^ 2 := by nlinarith [abs_nonneg K]
  have hM3 : 9 * (|K| + 3) ≤ (|K| + 3) ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq9 (by linarith : (0:ℝ) ≤ |K| + 3)]
  nlinarith [sq_nonneg (1 + y (-(|K| + 3))), le_abs_self K, abs_nonneg K]

/-- Problem 23(d): `y' = -1/(1 + 5y⁴)` iff `y⁵ + y + x` is constant. -/
theorem problem23_d {y y' : ℝ → ℝ} (hy : ∀ x, HasDerivAtPoint y x (y' x)) :
    (∀ x, y' x = -1 / (1 + 5 * y x ^ 4)) ↔ ∃ c, ∀ x, y x ^ 5 + y x + x = c := by
  have hpos : ∀ x, 0 < 1 + 5 * y x ^ 4 := fun x => by positivity
  have key := problem23 (g := fun t => 1 + 5 * t ^ 4) (G := fun t => t + t ^ 5)
    (f := fun _ => -1) (F := fun x => -x)
    (fun t => Bridge.of_hasDerivAt (((hasDerivAt_id' t).add (hasDerivAt_pow 5 t)).congr_deriv
      (by norm_num)))
    (fun x => Bridge.of_hasDerivAt (hasDerivAt_neg x)) hy
  constructor
  · intro h
    obtain ⟨c, hc⟩ := key.mp (fun x => by
      have h0 := (hpos x).ne'
      show (1 + 5 * y x ^ 4) * y' x = -1
      rw [h x]; field_simp)
    exact ⟨c, fun x => by have h' : y x + y x ^ 5 = -x + c := hc x; linarith⟩
  · rintro ⟨c, hc⟩ x
    have : (1 + 5 * y x ^ 4) * y' x = -1 :=
      key.mpr ⟨c, fun x => show y x + y x ^ 5 = -x + c by linarith [hc x]⟩ x
    rw [eq_div_iff (hpos x).ne']
    linarith

/-- Problem 23(d): solutions exist (Problem 12-11), one for each constant `c`. -/
theorem problem23_d_exists (c : ℝ) : ∃ y : ℝ → ℝ, (∀ x, y x ^ 5 + y x + x = c) ∧
    ∀ x, HasDerivAtPoint y x (-1 / (1 + 5 * y x ^ 4)) := by
  obtain ⟨f, hf, hfd⟩ := Chapter12.problem11
  refine ⟨fun x => f (x + -c), fun x => by have := hf (x + -c); try simp only; linarith, fun x => ?_⟩
  have := problem8_a (-c) (hfd (x + -c))
  try simp only
  rwa [show 5 * f (x + -c) ^ 4 + 1 = 1 + 5 * f (x + -c) ^ 4 by ring] at this

/-- Problem 23(e): on an interval, `y y' = -x` iff `y = √(c - x²)` or `y = -√(c - x²)` with
`x² < c`. -/
theorem problem23_e {y y' : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hy : ∀ x ∈ Ioo p q, HasDerivAtPoint y x (y' x)) :
    (∀ x ∈ Ioo p q, y x * y' x = -x) ↔ ∃ c, (∀ x ∈ Ioo p q, x ^ 2 < c) ∧
      ((∀ x ∈ Ioo p q, y x = Real.sqrt (c - x ^ 2)) ∨
        (∀ x ∈ Ioo p q, y x = -Real.sqrt (c - x ^ 2))) := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  constructor
  · intro hode
    have hQ : ∀ x ∈ Ioo p q, x ^ 2 + y x ^ 2 = ((p + q) / 2) ^ 2 + y ((p + q) / 2) ^ 2 :=
      fun x hx => by
        have := const_on (g := fun x => x * x + y x * y x) ordConnected_Ioo (fun t ht => by
          have hy1 := Bridge.to_hasDerivAt (hy t ht)
          have hid := hasDerivAt_id' t
          refine Bridge.of_hasDerivAt (((hid.mul hid).add (hy1.mul hy1)).congr_deriv ?_)
          try simp only [Pi.mul_apply]
          linear_combination 2 * hode t ht) hx hm
        try simp only at this
        linear_combination this
    have hne : ∀ x ∈ Ioo p q, y x ≠ 0 := by
      intro x hx h0
      have hx0 : x = 0 := by have := hode x hx; rw [h0, zero_mul] at this; linarith
      have hc0 : ((p + q) / 2) ^ 2 + y ((p + q) / 2) ^ 2 = 0 := by
        have := hQ x hx; rw [h0, hx0] at this; linarith
      have e1 := hQ ((3 * p + q) / 4) ⟨by linarith, by linarith⟩
      have e2 := hQ ((p + 3 * q) / 4) ⟨by linarith, by linarith⟩
      rw [hc0] at e1 e2
      nlinarith [sq_nonneg (y ((3 * p + q) / 4)), sq_nonneg (y ((p + 3 * q) / 4)),
        sq_nonneg ((3 * p + q) / 4 + (p + 3 * q) / 4), mul_pos (sub_pos.2 hpq) (sub_pos.2 hpq)]
    refine ⟨((p + q) / 2) ^ 2 + y ((p + q) / 2) ^ 2, fun x hx => by
      rw [← hQ x hx]
      have := lt_of_le_of_ne (sq_nonneg (y x)) (Ne.symm (pow_ne_zero 2 (hne x hx)))
      linarith, ?_⟩
    have hcont : ∀ x ∈ Ioo p q, ContinuousAtPoint y x := fun x hx => Chapter09.theorem1 ⟨_, hy x hx⟩
    rcases sign_const hcont hne with hp | hn
    · left; intro x hx
      rw [← hQ x hx, show x ^ 2 + y x ^ 2 - x ^ 2 = y x ^ 2 by ring, Real.sqrt_sq (hp x hx).le]
    · right; intro x hx
      rw [← hQ x hx, show x ^ 2 + y x ^ 2 - x ^ 2 = y x ^ 2 by ring, Real.sqrt_sq_eq_abs,
        abs_of_neg (hn x hx), neg_neg]
  · rintro ⟨c, hpos, hform⟩ x hx
    have hsq : ∀ t ∈ Ioo p q, y t ^ 2 = c - t ^ 2 := by
      rcases hform with hf | hf <;> intro t ht <;> rw [hf t ht] <;>
        linear_combination Real.sq_sqrt (sub_nonneg.2 (hpos t ht).le)
    have d1 : HasDerivAtPoint (fun t => y t ^ 2) x (2 * y x * y' x) :=
      Bridge.of_hasDerivAt (((Bridge.to_hasDerivAt (hy x hx)).pow 2).congr_deriv (by norm_num))
    have d2 : HasDerivAtPoint (fun t => y t ^ 2) x (-(2 * x)) :=
      deriv_of_eq_on hx hsq (Bridge.of_hasDerivAt (((hasDerivAt_pow 2 x).const_sub c).congr_deriv
        (by norm_num)))
    have := deriv_unique d1 d2
    linarith

/-- Problem 23(e): the solution with `y(0) = -1` is `y = -√(1 - x²)`, on (a subinterval of)
`(-1, 1)`. -/
theorem problem23_e_ivp {y y' : ℝ → ℝ} {p q : ℝ} (hp : p < 0) (hq : 0 < q)
    (hy : ∀ x ∈ Ioo p q, HasDerivAtPoint y x (y' x)) (hode : ∀ x ∈ Ioo p q, y x * y' x = -x)
    (h0 : y 0 = -1) :
    Ioo p q ⊆ Ioo (-1) 1 ∧ ∀ x ∈ Ioo p q, y x = -Real.sqrt (1 - x ^ 2) := by
  obtain ⟨c, hpos, hform⟩ := (problem23_e (by linarith) hy).mp hode
  have h0I : (0:ℝ) ∈ Ioo p q := ⟨hp, hq⟩
  have hc : c = 1 := by
    rcases hform with hf | hf
    · have := hf 0 h0I; rw [h0] at this; linarith [Real.sqrt_nonneg (c - 0 ^ 2)]
    · have := hf 0 h0I
      rw [h0] at this
      have hs : Real.sqrt (c - 0 ^ 2) = 1 := by linarith
      have := Real.sq_sqrt (show (0:ℝ) ≤ c - 0 ^ 2 by linarith [hpos 0 h0I])
      rw [hs] at this
      linarith
  subst hc
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := hpos x hx
    exact ⟨by nlinarith, by nlinarith⟩
  · rcases hform with hf | hf
    · have := hf 0 h0I; rw [h0] at this; linarith [Real.sqrt_nonneg (1 - 0 ^ 2)]
    · exact hf x hx

/-- Problem 23(e): `y(x) = -√(1 - x²)` does satisfy `y y' = -x` on `(-1, 1)`, with `y(0) = -1`. -/
theorem problem23_e_sol : (-Real.sqrt (1 - 0 ^ 2) = (-1:ℝ)) ∧ ∀ x ∈ Ioo (-1:ℝ) 1,
    HasDerivAtPoint (fun x => -Real.sqrt (1 - x ^ 2)) x (x / Real.sqrt (1 - x ^ 2)) ∧
      -Real.sqrt (1 - x ^ 2) * (x / Real.sqrt (1 - x ^ 2)) = -x := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  refine ⟨Bridge.of_hasDerivAt
    ((((hasDerivAt_pow 2 x).const_sub 1).sqrt h1.ne').neg.congr_deriv ?_), ?_⟩
  · field_simp
    ring
  · field_simp

/-! ## Problem 24: vanishing Schwarzian derivative -/

/-- If `f' = (ad - bc)/(cx + d)²` on an interval, then `f(x) = (a'x + b')/(cx + d)` there,
with `a'd - b'c = ad - bc`. -/
theorem mobius_of_deriv {f : ℝ → ℝ} {p q a b c d : ℝ} (hpq : p < q) (hdet : a * d - b * c ≠ 0)
    (hcd : ∀ x ∈ Ioo p q, c * x + d ≠ 0)
    (hf : ∀ x ∈ Ioo p q, HasDerivAtPoint f x ((a * d - b * c) / (c * x + d) ^ 2)) :
    ∃ a' b', a' * d - b' * c ≠ 0 ∧ ∀ x ∈ Ioo p q, f x = (a' * x + b') / (c * x + d) := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  refine ⟨a + (f ((p + q) / 2) - (a * ((p + q) / 2) + b) / (c * ((p + q) / 2) + d)) * c,
    b + (f ((p + q) / 2) - (a * ((p + q) / 2) + b) / (c * ((p + q) / 2) + d)) * d, ?_,
    fun x hx => ?_⟩
  · intro h; apply hdet; linear_combination h
  · have := same_deriv_on (g := f) (h := fun x => (a * x + b) / (c * x + d))
      (d := fun x => (a * d - b * c) / (c * x + d) ^ 2) ordConnected_Ioo hf
      (fun x hx => (Chapter10.problem17_b hdet (hcd x hx)).1) hx hm
    try simp only at this
    have h0 := hcd x hx
    have e : f x = (a * x + b) / (c * x + d) +
        (f ((p + q) / 2) - (a * ((p + q) / 2) + b) / (c * ((p + q) / 2) + d)) := by linarith
    rw [e]
    generalize f ((p + q) / 2) - (a * ((p + q) / 2) + b) / (c * ((p + q) / 2) + d) = δ
    rw [div_add' _ _ _ h0]
    congr 1
    ring

theorem schwarz_f3 {f1 f2 f3 : ℝ} (h0 : f1 ≠ 0) (hS : Chapter10.schwarzian f1 f2 f3 = 0) :
    f3 = 3 / 2 * f2 ^ 2 / f1 := by
  unfold Chapter10.schwarzian at hS
  have : f3 / f1 = 3 / 2 * (f2 / f1) ^ 2 := by linarith
  calc f3 = f3 / f1 * f1 := (div_mul_cancel₀ _ h0).symm
    _ = 3 / 2 * (f2 / f1) ^ 2 * f1 := by rw [this]
    _ = 3 / 2 * f2 ^ 2 / f1 := by field_simp

/-- Problem 24(a): if `f` has Schwarzian derivative `f'''/f' - (3/2)(f''/f')² = 0` on an
interval (with `f' ≠ 0`), then `f''²/f'³` is constant there. -/
theorem problem24_a {f f1 f2 f3 : ℝ → ℝ} {p q : ℝ}
    (h1 : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (f1 x))
    (h2 : ∀ x ∈ Ioo p q, HasDerivAtPoint f1 x (f2 x))
    (h3 : ∀ x ∈ Ioo p q, HasDerivAtPoint f2 x (f3 x)) (hne : ∀ x ∈ Ioo p q, f1 x ≠ 0)
    (hS : ∀ x ∈ Ioo p q, Chapter10.schwarzian (f1 x) (f2 x) (f3 x) = 0) :
    ∃ K, ∀ x ∈ Ioo p q, f2 x ^ 2 / f1 x ^ 3 = K := by
  by_cases hpq : p < q
  · have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
    refine ⟨f2 ((p + q) / 2) ^ 2 / f1 ((p + q) / 2) ^ 3,
      fun x hx => const_on (g := fun x => f2 x ^ 2 / f1 x ^ 3) ordConnected_Ioo
        (fun t ht => ?_) hx hm⟩
    have h0 := hne t ht
    have e3 := schwarz_f3 h0 (hS t ht)
    have d := Chapter10.theorem8 (Chapter10.pow_comp 2 (h3 t ht)) (Chapter10.pow_comp 3 (h2 t ht))
      (pow_ne_zero 3 h0)
    convert d using 1
    simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, pow_one]
    rw [e3]
    field_simp
    ring
  · exact ⟨0, fun x hx => absurd (hx.1.trans hx.2) hpq⟩

/-- Problem 24(b): a function with vanishing Schwarzian derivative on an interval is a
Möbius transformation `(ax + b)/(cx + d)` there.  (With `v = 1/f'`, the Schwarzian condition
and (a) give `v'' = K/2` and `v'² = Kv`, so `v` is `K(x + e)²/4` or constant.) -/
theorem problem24_b {f f1 f2 f3 : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (h1 : ∀ x ∈ Ioo p q, HasDerivAtPoint f x (f1 x))
    (h2 : ∀ x ∈ Ioo p q, HasDerivAtPoint f1 x (f2 x))
    (h3 : ∀ x ∈ Ioo p q, HasDerivAtPoint f2 x (f3 x)) (hne : ∀ x ∈ Ioo p q, f1 x ≠ 0)
    (hS : ∀ x ∈ Ioo p q, Chapter10.schwarzian (f1 x) (f2 x) (f3 x) = 0) :
    ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      ∀ x ∈ Ioo p q, c * x + d ≠ 0 ∧ f x = (a * x + b) / (c * x + d) := by
  obtain ⟨K, hK⟩ := problem24_a h1 h2 h3 hne hS
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have hf2 : ∀ t ∈ Ioo p q, f2 t ^ 2 = K * f1 t ^ 3 := fun t ht => by
    have := hK t ht
    rwa [div_eq_iff (pow_ne_zero 3 (hne t ht))] at this
  have hv : ∀ t ∈ Ioo p q, HasDerivAtPoint (fun x => 1 / f1 x) t (-f2 t / f1 t ^ 2) :=
    fun t ht => Chapter10.theorem7 (h2 t ht) (hne t ht)
  have hw : ∀ t ∈ Ioo p q, HasDerivAtPoint (fun x => -f2 x / f1 x ^ 2) t (K / 2) := fun t ht => by
    have h0 := hne t ht
    have e3 := schwarz_f3 h0 (hS t ht)
    have d := Chapter10.theorem8 (Chapter10.neg_deriv (h3 t ht)) (Chapter10.pow_comp 2 (h2 t ht))
      (pow_ne_zero 2 h0)
    convert d using 1
    simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
    rw [e3, ← hK t ht]
    field_simp
    ring
  have hlin : ∀ t ∈ Ioo p q, HasDerivAtPoint (fun x => K / 2 * x) t (K / 2) := fun t _ => by
    have := Chapter10.theorem5 (K / 2) (Chapter10.hasDeriv_id t); rwa [mul_one] at this
  have hwlin : ∀ t ∈ Ioo p q, -f2 t / f1 t ^ 2 = K / 2 * t +
      (-f2 ((p + q) / 2) / f1 ((p + q) / 2) ^ 2 - K / 2 * ((p + q) / 2)) := fun t ht => by
    have := same_deriv_on (d := fun _ => K / 2) ordConnected_Ioo hw hlin ht hm
    try simp only at this
    linarith
  set β := -f2 ((p + q) / 2) / f1 ((p + q) / 2) ^ 2 - K / 2 * ((p + q) / 2) with hβdef
  have hquad : ∀ t ∈ Ioo p q, HasDerivAtPoint (fun x => K / 4 * x ^ 2 + β * x) t (K / 2 * t + β) :=
    fun t _ => Bridge.of_hasDerivAt ((((hasDerivAt_pow 2 t).const_mul (K / 4)).add
      ((hasDerivAt_id' t).const_mul β)).congr_deriv (by norm_num <;> ring))
  have hv' : ∀ t ∈ Ioo p q, HasDerivAtPoint (fun x => 1 / f1 x) t (K / 2 * t + β) :=
    fun t ht => by rw [← hwlin t ht]; exact hv t ht
  have hvq : ∀ t ∈ Ioo p q, 1 / f1 t = K / 4 * t ^ 2 + β * t +
      (1 / f1 ((p + q) / 2) - (K / 4 * ((p + q) / 2) ^ 2 + β * ((p + q) / 2))) := fun t ht => by
    have := same_deriv_on (d := fun t => K / 2 * t + β) ordConnected_Ioo hv' hquad ht hm
    try simp only at this
    linarith
  set γ := 1 / f1 ((p + q) / 2) - (K / 4 * ((p + q) / 2) ^ 2 + β * ((p + q) / 2)) with hγdef
  have hid : ∀ t ∈ Ioo p q, (K / 2 * t + β) ^ 2 = K * (1 / f1 t) := fun t ht => by
    have h0 := hne t ht
    rw [← hwlin t ht, div_pow, neg_sq, hf2 t ht]
    field_simp
  have hβγ : β ^ 2 = K * γ := by
    have e1 := hid _ hm
    rw [hvq _ hm] at e1
    linear_combination e1
  by_cases hK0 : K = 0
  · have hβ : β = 0 := (pow_eq_zero_iff two_ne_zero).mp (by rw [hβγ, hK0, zero_mul])
    have hγ : γ ≠ 0 := by
      intro hγ0
      have := hvq _ hm
      rw [hK0, hβ, hγ0] at this
      simp only [zero_div, zero_mul, add_zero, one_div, inv_eq_zero] at this
      exact hne _ hm this
    have hf1 : ∀ t ∈ Ioo p q, f1 t = 1 / γ := fun t ht => by
      have := hvq t ht
      rw [hK0, hβ] at this
      simp only [zero_div, zero_mul, add_zero, zero_add] at this
      rw [← this, one_div_one_div]
    obtain ⟨a', b', hdet', hf⟩ := mobius_of_deriv (a := 1 / γ) (b := 0) (c := 0) (d := 1) hpq
      (by simp [hγ]) (fun x _ => by norm_num) (fun x hx => by
        rw [show (1 / γ * 1 - 0 * 0) / (0 * x + 1) ^ 2 = f1 x by rw [hf1 x hx]; ring]
        exact h1 x hx)
    exact ⟨a', b', 0, 1, hdet', fun x hx => ⟨by norm_num, hf x hx⟩⟩
  · have hγ' : γ = β ^ 2 / K := by rw [eq_div_iff hK0, hβγ]; ring
    have hv2 : ∀ t ∈ Ioo p q, 1 / f1 t = K / 4 * (t + 2 * β / K) ^ 2 := fun t ht => by
      rw [hvq t ht, hγ']
      field_simp
      ring
    have hne2 : ∀ t ∈ Ioo p q, 1 * t + 2 * β / K ≠ 0 := fun t ht h0 => by
      have := hv2 t ht
      rw [show t + 2 * β / K = 0 by linarith] at this
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_div,
        inv_eq_zero] at this
      exact hne t ht this
    obtain ⟨a', b', hdet', hf⟩ := mobius_of_deriv (a := 0) (b := -4 / K) (c := 1) (d := 2 * β / K)
      hpq (by
        rw [show 0 * (2 * β / K) - -4 / K * 1 = 4 / K by ring]
        exact div_ne_zero (by norm_num) hK0) hne2 (fun x hx => by
        have e : f1 x = 1 / (K / 4 * (x + 2 * β / K) ^ 2) := by rw [← hv2 x hx, one_div_one_div]
        have h0 := hne2 x hx
        rw [show (0 * (2 * β / K) - -4 / K * 1) / (1 * x + 2 * β / K) ^ 2 = f1 x by
          rw [e]; field_simp; ring]
        exact h1 x hx)
    exact ⟨a', b', 1, 2 * β / K, hdet', fun x hx => ⟨hne2 x hx, hf x hx⟩⟩

/-! ## Improper integrals (Problems 25–30)

All improper integrals are limits, in the sense of Chapter 5, of Chapter 13 integrals. -/

/-- `∫ₐ^∞ f = l` (Problem 25): `f` is integrable on every `[a, N]` and
`lim_{N→∞} ∫ₐᴺ f = l`. -/
def ImpTop (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  (∀ N, a < N → Integrable f a N) ∧ ApproachesAtTop (fun N => integral f a N) l

/-- `∫_{-∞}^a f = l` (Problem 27): `lim_{N→-∞} ∫_Nᵃ f = l`. -/
def ImpBot (f : ℝ → ℝ) (a l : ℝ) : Prop :=
  (∀ N, N < a → Integrable f N a) ∧ ApproachesAtBot (fun N => integral f N a) l

/-- `∫_{-∞}^∞ f = l` (Problem 27): `∫₀^∞ f` and `∫_{-∞}^0 f` both exist, with sum `l`. -/
def ImpBoth (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∃ l₁ l₂, ImpTop f 0 l₁ ∧ ImpBot f 0 l₂ ∧ l = l₁ + l₂

/-- `∫ₐᵇ f = l`, improper at `a` (Problem 28): `lim_{ε→a⁺} ∫_εᵇ f = l`. -/
def ImpLeft (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  (∀ ε, a < ε → ε < b → Integrable f ε b) ∧ ApproachesAbove (fun ε => integral f ε b) a l

/-- `∫ₐᵇ f = l`, improper at `b` (Problem 28(d, e)): `lim_{ε→b⁻} ∫ₐ^ε f = l`. -/
def ImpRight (f : ℝ → ℝ) (a b l : ℝ) : Prop :=
  (∀ ε, a < ε → ε < b → Integrable f a ε) ∧ ApproachesBelow (fun ε => integral f a ε) b l

/-- `∫₀^∞ f = l` with improper behaviour at both ends (Problems 26(iii), 30):
`∫₀¹ f` (improper at `0`) and `∫₁^∞ f` both exist, with sum `l`. -/
def ImpZeroTop (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∃ l₁ l₂, ImpLeft f 0 1 l₁ ∧ ImpTop f 1 l₂ ∧ l = l₁ + l₂

theorem atTop_of_tendsto {f : ℝ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l)) :
    ApproachesAtTop f l := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

theorem atBot_of_tendsto {f : ℝ → ℝ} {l : ℝ} (h : Tendsto f atBot (𝓝 l)) :
    ApproachesAtBot f l := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp h) ε hε)
  exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

theorem above_of_contAt {g : ℝ → ℝ} {a : ℝ} (h : ContinuousAt g a) : ApproachesAbove g a (g a) := by
  intro ε hε
  obtain ⟨δ, hδ, h'⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  have := h' (show dist x a < δ by rw [Real.dist_eq, abs_of_pos h1]; exact h2)
  rwa [Real.dist_eq] at this

theorem below_of_contAt {g : ℝ → ℝ} {a : ℝ} (h : ContinuousAt g a) : ApproachesBelow g a (g a) := by
  intro ε hε
  obtain ⟨δ, hδ, h'⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  have := h' (show dist x a < δ by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  rwa [Real.dist_eq] at this

theorem above_congr {f g : ℝ → ℝ} {a l δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, a < x → x < a + δ → f x = g x) (hg : ApproachesAbove g a l) : ApproachesAbove f a l := by
  intro ε hε
  obtain ⟨δ', hδ', h'⟩ := hg ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun x h1 h2 => ?_⟩
  rw [h x (by linarith) (by linarith [min_le_left δ δ'])]
  exact h' x h1 (by linarith [min_le_right δ δ'])

theorem below_congr {f g : ℝ → ℝ} {a l δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, a - δ < x → x < a → f x = g x) (hg : ApproachesBelow g a l) : ApproachesBelow f a l := by
  intro ε hε
  obtain ⟨δ', hδ', h'⟩ := hg ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun x h1 h2 => ?_⟩
  rw [h x (by linarith [min_le_left δ δ']) (by linarith)]
  exact h' x h1 (by linarith [min_le_right δ δ'])

theorem atTop_congr {f g : ℝ → ℝ} {l N₀ : ℝ} (h : ∀ x, N₀ < x → f x = g x)
    (hg : ApproachesAtTop g l) : ApproachesAtTop f l := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  exact ⟨max N N₀, fun x hx => by
    rw [h x (lt_of_le_of_lt (le_max_right _ _) hx)]; exact hN x (lt_of_le_of_lt (le_max_left _ _) hx)⟩

theorem atBot_congr {f g : ℝ → ℝ} {l N₀ : ℝ} (h : ∀ x, x < N₀ → f x = g x)
    (hg : ApproachesAtBot g l) : ApproachesAtBot f l := by
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  exact ⟨min N N₀, fun x hx => by
    rw [h x (lt_of_lt_of_le hx (min_le_right _ _))]; exact hN x (lt_of_lt_of_le hx (min_le_left _ _))⟩

/-- A function bounded below by a function tending to `∞` has no limit at `∞`. -/
theorem not_atTop_of_ge {F h : ℝ → ℝ} {N₀ : ℝ} (hge : ∀ x, N₀ < x → h x ≤ F x)
    (hh : Tendsto h atTop atTop) : ¬ ∃ l, ApproachesAtTop F l := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := hl 1 one_pos
  obtain ⟨x, hx1, hx2⟩ :=
    ((hh.eventually (eventually_gt_atTop (l + 1))).and (eventually_gt_atTop (max N N₀))).exists
  have h1 := hN x (lt_of_le_of_lt (le_max_left _ _) hx2)
  have h2 := hge x (lt_of_le_of_lt (le_max_right _ _) hx2)
  rw [abs_lt] at h1
  linarith [h1.2]

/-- A function bounded below, just right of `a`, by a function tending to `∞` has no
limit from the right at `a`. -/
theorem not_above_of_ge {F h : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ x, a < x → x < a + δ → h x ≤ F x) (hh : Tendsto h (𝓝[>] a) atTop) :
    ¬ ∃ l, ApproachesAbove F a l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ', hδ', h'⟩ := hl 1 one_pos
  have hev : ∀ᶠ x in 𝓝[>] a, x < a + min δ δ' :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith [lt_min hδ hδ']))
  have hpos : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    ((hh.eventually (eventually_gt_atTop (l + 1))).and (hev.and hpos)).exists
  have h1 := h' x (by linarith) (by linarith [min_le_right δ δ'])
  have h2 := hge x hx3 (by linarith [min_le_left δ δ'])
  rw [abs_lt] at h1
  linarith [h1.2]

/-- A nondecreasing function bounded above has a limit at `∞`. -/
theorem atTop_of_mono_bdd {G : ℝ → ℝ} {a B : ℝ} (hmono : ∀ x y, a < x → x ≤ y → G x ≤ G y)
    (hbdd : ∀ x, a < x → G x ≤ B) : ∃ l, ApproachesAtTop G l := by
  have hne : (G '' Ioi a).Nonempty := ⟨G (a + 1), a + 1, by simp, rfl⟩
  have hb : BddAbove (G '' Ioi a) := ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hbdd x hx⟩
  refine ⟨sSup (G '' Ioi a), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup hne (show sSup (G '' Ioi a) - ε < sSup (G '' Ioi a) by linarith)
  refine ⟨x₀, fun x hx => ?_⟩
  have hxa : a < x := lt_trans hx₀ hx
  have h1 := le_csSup hb ⟨x, hxa, rfl⟩
  have h2 := hmono x₀ x hx₀ hx.le
  rw [abs_lt]
  constructor <;> linarith

theorem int_mono_right {φ : ℝ → ℝ} {a x y : ℝ} (hφ : Integrable φ a y)
    (h0 : ∀ t ∈ Icc a y, 0 ≤ φ t) (hax : a ≤ x) (hxy : x ≤ y) : integral φ a x ≤ integral φ a y := by
  rcases hxy.lt_or_eq with h | rfl
  · have e := integral_sub_integral hφ hax h le_rfl
    have := problem13_a h (integrable_sub hφ hax h le_rfl)
      (fun t ht => h0 t ⟨hax.trans ht.1, ht.2⟩)
    linarith
  · exact le_rfl

/-- The comparison test (Problem 25(c), with any base point). -/
theorem comparison {f g : ℝ → ℝ} {a l : ℝ} (hf : ImpTop f a l) (hg0 : ∀ x, a ≤ x → 0 ≤ g x)
    (hgf : ∀ x, a ≤ x → g x ≤ f x) (hgi : ∀ N, a < N → Integrable g a N) :
    ∃ l', ImpTop g a l' := by
  have hf0 : ∀ x, a ≤ x → 0 ≤ f x := fun x hx => (hg0 x hx).trans (hgf x hx)
  have hFm : ∀ x y, a < x → x ≤ y → integral f a x ≤ integral f a y := fun x y hx hxy =>
    int_mono_right (hf.1 y (lt_of_lt_of_le hx hxy)) (fun t ht => hf0 t ht.1) hx.le hxy
  have hFl : ∀ N, a < N → integral f a N ≤ l := by
    intro N hN
    by_contra hlt
    push_neg at hlt
    obtain ⟨N₁, hN₁⟩ := hf.2 _ (sub_pos.mpr hlt)
    have h1 := hN₁ (max N₁ N + 1) (by linarith [le_max_left N₁ N])
    have h2 := hFm N (max N₁ N + 1) hN (by linarith [le_max_right N₁ N])
    rw [abs_lt] at h1
    linarith [h1.2]
  obtain ⟨l', hl'⟩ := atTop_of_mono_bdd (G := fun N => integral g a N) (a := a) (B := l)
    (fun x y hx hxy => int_mono_right (hgi y (lt_of_lt_of_le hx hxy)) (fun t ht => hg0 t ht.1)
      hx.le hxy)
    (fun x hx => (problem13_b hx (hf.1 x hx) (hgi x hx) (fun t ht => hgf t ht.1)).trans (hFl x hx))
  exact ⟨l', hgi, hl'⟩

/-- Moving the base point of `∫ₐ^∞`. -/
theorem impTop_shift {f : ℝ → ℝ} {a b l : ℝ} (hab : a < b) (hf : Integrable f a b)
    (h : ImpTop f b l) : ImpTop f a (integral f a b + l) := by
  have hint : ∀ N, a < N → Integrable f a N := fun N hN => by
    rcases le_or_gt N b with h' | h'
    · exact integrable_sub hf le_rfl hN h'
    · exact theorem4_combine hab h' hf (h.1 N h')
  refine ⟨hint, atTop_congr (N₀ := b) (fun N hN => ?_) (g := fun N => integral f a b + integral f b N)
    ?_⟩
  · exact (theorem4_restrict hab hN (hint N (hab.trans hN))).2.2
  · intro ε hε
    obtain ⟨N, hN⟩ := h.2 ε hε
    exact ⟨N, fun x hx => by
      have := hN x hx
      show |integral f a b + integral f b x - (integral f a b + l)| < ε
      rwa [add_sub_add_left_eq_sub]⟩

theorem cont_rpow_pos {r x : ℝ} (hx : 0 < x) : ContinuousAtPoint (fun x => x ^ r) x :=
  Bridge.of_continuousAt (Real.continuousAt_rpow_const x r (Or.inl hx.ne'))

/-- `∫ₐᵇ x^r dx = (b^{r+1} - a^{r+1})/(r + 1)` for `0 < a < b`, `r ≠ -1`. -/
theorem integral_rpow {r a b : ℝ} (hr : r ≠ -1) (ha : 0 < a) (hab : a < b) :
    integral (fun x => x ^ r) a b = b ^ (r + 1) / (r + 1) - a ^ (r + 1) / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := fun h => hr (by linarith)
  exact corollary (g := fun x => x ^ (r + 1) / (r + 1)) hab
    (fun x hx => cont_rpow_pos (by linarith [hx.1]))
    (fun x hx => Bridge.of_hasDerivAt (((Real.hasDerivAt_rpow_const
      (Or.inl (show x ≠ 0 by linarith [hx.1]))).div_const (r + 1)).congr_deriv (by
        rw [show r + 1 - 1 = r by ring]; field_simp)))

/-- `∫ₐᵇ 1/x dx = log b - log a` for `0 < a < b`. -/
theorem integral_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    integral (fun x => 1 / x) a b = Real.log b - Real.log a :=
  corollary (g := Real.log) hab
    (fun x hx => Bridge.of_continuousAt (continuousAt_const.div continuousAt_id
      (show x ≠ 0 by linarith [hx.1])))
    (fun x hx => Bridge.of_hasDerivAt ((Real.hasDerivAt_log (show x ≠ 0 by linarith [hx.1])).congr_deriv
      (one_div x).symm))

theorem integrable_rpow {r a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Integrable (fun x => x ^ r) a b :=
  Chapter13.theorem3 hab (fun x hx => cont_rpow_pos (by linarith [hx.1]))

theorem integrable_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) : Integrable (fun x => 1 / x) a b :=
  Chapter13.theorem3 hab (contOn_inv ha)

/-! ### Problem 25 -/

/-- Problem 25(a), for real `r < -1`: `∫₁^∞ x^r dx = -1/(r + 1)`. -/
theorem problem25_a' {r : ℝ} (hr : r < -1) : ImpTop (fun x => x ^ r) 1 (-1 / (r + 1)) := by
  refine ⟨fun N hN => integrable_rpow one_pos hN, ?_⟩
  refine atTop_congr (N₀ := 1) (g := fun N => N ^ (r + 1) / (r + 1) - 1 / (r + 1))
    (fun N hN => by rw [integral_rpow hr.ne one_pos hN, Real.one_rpow]) (atTop_of_tendsto ?_)
  have h := tendsto_rpow_neg_atTop (y := -(r + 1)) (by linarith)
  rw [neg_neg] at h
  have := (h.div_const (r + 1)).sub_const (1 / (r + 1))
  convert this using 2
  ring

/-- Problem 25(b): `∫₁^∞ 1/x dx` does not exist (`∫₁ᴺ 1/x = log N → ∞`). -/
theorem problem25_b : ¬ ∃ l, ImpTop (fun x => 1 / x) 1 l := by
  rintro ⟨l, -, hl⟩
  refine not_atTop_of_ge (N₀ := 1) (h := Real.log) (fun x hx => ?_) Real.tendsto_log_atTop ⟨l, hl⟩
  rw [integral_inv one_pos hx, Real.log_one, sub_zero]

/-- Problem 25(c): the comparison test. -/
theorem problem25_c {f g : ℝ → ℝ} {l : ℝ} (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) (hf : ImpTop f 0 l)
    (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) (hgf : ∀ x, 0 ≤ x → g x ≤ f x)
    (hgi : ∀ N, 0 < N → Integrable g 0 N) : ∃ l', ImpTop g 0 l' :=
  comparison hf hg0 hgf hgi

/-- Problem 25(d): `∫₀^∞ 1/(1 + x²) dx` exists; indeed `∫₀ᴺ 1/(1 + x²) = arctan N → π/2`. -/
theorem problem25_d : ImpTop (fun x => 1 / (1 + x ^ 2)) 0 (Real.pi / 2) := by
  have hval : ∀ a b, integral (fun x => 1 / (1 + x ^ 2)) a b = Real.arctan b - Real.arctan a :=
    ftc2_all cont_inv_one_add_sq (fun x => Bridge.of_hasDerivAt (Real.hasDerivAt_arctan x))
  refine ⟨fun N hN => integrable_of_cont cont_inv_one_add_sq hN,
    atTop_congr (N₀ := 0) (g := Real.arctan) (fun N _ => by rw [hval, Real.arctan_zero, sub_zero])
      (atTop_of_tendsto (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds))⟩

/-! ### Problem 26 -/

theorem sqrt_cube {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ 3) = x ^ ((3:ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Problem 26(i): `∫₀^∞ 1/√(1 + x³) dx` exists (compare with `x^{-3/2}` on `[1, ∞)`). -/
theorem problem26_i : ∃ l, ImpTop (fun x => 1 / Real.sqrt (1 + x ^ 3)) 0 l := by
  have hc : ∀ x, 0 ≤ x → ContinuousAtPoint (fun x => 1 / Real.sqrt (1 + x ^ 3)) x := fun x hx =>
    Bridge.of_continuousAt (continuousAt_const.div (by fun_prop)
      (Real.sqrt_pos.mpr (by positivity)).ne')
  have hint : ∀ a b, 0 ≤ a → a < b → Integrable (fun x => 1 / Real.sqrt (1 + x ^ 3)) a b :=
    fun a b ha hab => Chapter13.theorem3 hab (fun x hx => hc x (ha.trans hx.1))
  obtain ⟨l', hl'⟩ := comparison (problem25_a' (r := -(3 / 2)) (by norm_num))
    (fun x hx => by positivity)
    (fun x hx => by
      have hx0 : 0 < x := by linarith
      rw [Real.rpow_neg hx0.le, ← sqrt_cube hx0.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith)))
    (fun N hN => hint 1 N zero_le_one hN)
  exact ⟨_, impTop_shift one_pos (hint 0 1 le_rfl one_pos) hl'⟩

/-- Problem 26(ii): `∫₀^∞ x/(1 + x^{3/2}) dx` does not exist: on `[1, ∞)` the integrand is
at least `1/(2√x)`, whose integral `√N - 1` is unbounded. -/
theorem problem26_ii : ¬ ∃ l, ImpTop (fun x => x / (1 + x ^ ((3:ℝ) / 2))) 0 l := by
  rintro ⟨l, hint, hl⟩
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ x / (1 + x ^ ((3:ℝ) / 2)) := fun x hx =>
    div_nonneg hx (by positivity)
  have hlow : ∀ x : ℝ, 1 ≤ x → 1 / (2 * Real.sqrt x) ≤ x / (1 + x ^ ((3:ℝ) / 2)) := fun x hx => by
    have hx0 : 0 < x := by linarith
    have hs : 1 ≤ Real.sqrt x := by
      have := Real.sqrt_le_sqrt hx; rwa [Real.sqrt_one] at this
    have e : x ^ ((3:ℝ) / 2) = x * Real.sqrt x := by
      rw [← sqrt_cube hx0.le, show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hx0.le]
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ x * Real.sqrt x := by nlinarith
    have hsq := Real.mul_self_sqrt hx0.le
    nlinarith
  have hsqrt : ∀ N, 1 < N → integral (fun x => 1 / (2 * Real.sqrt x)) 1 N = Real.sqrt N - 1 :=
    fun N hN => by
      rw [corollary (f := fun x => 1 / (2 * Real.sqrt x)) (g := Real.sqrt) hN (fun x hx => Bridge.of_continuousAt
          (continuousAt_const.div (by fun_prop) (by
            have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1]); positivity)))
        (fun x hx => Bridge.of_hasDerivAt (Real.hasDerivAt_sqrt (by linarith [hx.1]))),
        Real.sqrt_one]
  refine not_atTop_of_ge (N₀ := 1) (h := fun N => Real.sqrt N - 1) (fun N hN => ?_)
    (tendsto_atTop_add_const_right _ _ Real.tendsto_sqrt_atTop) ⟨l, hl⟩
  have hI := hint N (by linarith)
  have hsplit := (theorem4_restrict one_pos hN hI).2.2
  have h01 := problem13_a one_pos (integrable_sub hI le_rfl one_pos hN.le)
    (fun t ht => hpos t ht.1)
  have hcmp := problem13_b (g := fun x => 1 / (2 * Real.sqrt x)) hN
    (integrable_sub hI zero_le_one hN le_rfl)
    (Chapter13.theorem3 hN (fun x hx => Bridge.of_continuousAt (continuousAt_const.div (by fun_prop)
      (by have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith [hx.1]); positivity))))
    (fun t ht => hlow t ht.1)
  rw [hsqrt N hN] at hcmp
  show Real.sqrt N - 1 ≤ integral (fun x => x / (1 + x ^ ((3:ℝ) / 2))) 0 N
  linarith

/-- Problem 26(iii): `∫₀^∞ 1/(x√(1 + x)) dx` does not exist: already the part near `0`
diverges, since `∫_ε¹ 1/(x√(1 + x)) ≥ -log ε/√2`.  (Near `0` the integrand is unbounded,
so `∫₀^∞` must be read as `∫₀¹ + ∫₁^∞`, as in `ImpZeroTop`.) -/
theorem problem26_iii : ¬ ∃ l, ImpZeroTop (fun x => 1 / (x * Real.sqrt (1 + x))) l := by
  rintro ⟨l, l₁, l₂, ⟨hint, hl₁⟩, -, -⟩
  have h2 : 0 < Real.sqrt 2 := by positivity
  refine not_above_of_ge (a := 0) (δ := 1) one_pos
    (h := fun ε => -Real.log ε / Real.sqrt 2) (fun ε hε hε1 => ?_) ?_ ⟨l₁, hl₁⟩
  · rw [zero_add] at hε1
    have hlow := problem13_b hε1 (hint ε hε hε1)
      (integrable_smul hε1 (integrable_inv hε hε1) (1 / Real.sqrt 2))
      (fun x hx => by
        have hx0 : 0 < x := by linarith [hx.1]
        have hs : Real.sqrt (1 + x) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith [hx.2])
        have hs0 : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
        show 1 / Real.sqrt 2 * (1 / x) ≤ 1 / (x * Real.sqrt (1 + x))
        rw [one_div_mul_one_div, mul_comm (Real.sqrt 2)]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs hx0.le))
    rw [(theorem6 hε1 (integrable_inv hε hε1) _).2, integral_inv hε hε1, Real.log_one] at hlow
    show -Real.log ε / Real.sqrt 2 ≤ integral (fun x => 1 / (x * Real.sqrt (1 + x))) ε 1
    have e : 1 / Real.sqrt 2 * (0 - Real.log ε) = -Real.log ε / Real.sqrt 2 := by ring
    linarith
  · exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const h2

/-! ### Problem 27 -/

/-- Problem 27(a): `∫_{-∞}^∞ 1/(1 + x²) dx` exists (and equals `π`). -/
theorem problem27_a : ImpBoth (fun x => 1 / (1 + x ^ 2)) Real.pi := by
  have hval : ∀ a b, integral (fun x => 1 / (1 + x ^ 2)) a b = Real.arctan b - Real.arctan a :=
    ftc2_all cont_inv_one_add_sq (fun x => Bridge.of_hasDerivAt (Real.hasDerivAt_arctan x))
  refine ⟨Real.pi / 2, Real.pi / 2, problem25_d, ⟨fun N hN => integrable_of_cont cont_inv_one_add_sq hN,
    atBot_congr (N₀ := 0) (g := fun N => -Real.arctan N)
      (fun N _ => by rw [hval, Real.arctan_zero, zero_sub]) (atBot_of_tendsto ?_)⟩, by ring⟩
  have := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).neg
  rwa [neg_neg] at this

/-- Problem 27(b): `∫_{-∞}^∞ x dx` does not exist (`∫₀ᴺ x = N²/2 → ∞`), although
`∫_{-N}^N x dx = 0 → 0`. -/
theorem problem27_b : (¬ ∃ l, ImpBoth (fun x => x) l) ∧
    ApproachesAtTop (fun N => integral (fun x => x) (-N) N) 0 := by
  constructor
  · rintro ⟨l, l₁, l₂, ⟨-, h1⟩, -, -⟩
    refine not_atTop_of_ge (N₀ := 0) (h := fun N => N ^ 2 / 2) (fun N hN => ?_)
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos) ⟨l₁, h1⟩
    rw [(integral_id hN).2]; simp
  · refine atTop_congr (N₀ := 0) (g := fun _ => 0) (fun N hN => ?_)
      (fun ε hε => ⟨0, fun x _ => by simpa using hε⟩)
    rw [(integral_id (show -N < N by linarith)).2]; ring

/-- Problem 27(c), the generalization: if `∫_{-∞}^∞ f` exists, then `∫_{v(N)}^{u(N)} f` tends to
it whenever `u(N) → ∞` and `v(N) → -∞`. -/
theorem problem27_c_general {f : ℝ → ℝ} {l : ℝ} (hf : ImpBoth f l) {u v : ℝ → ℝ}
    (hu : ∀ M, ∃ N₀, ∀ N, N₀ < N → M < u N) (hv : ∀ M, ∃ N₀, ∀ N, N₀ < N → v N < M) :
    ApproachesAtTop (fun N => integral f (v N) (u N)) l := by
  obtain ⟨l₁, l₂, ⟨ht, hlt⟩, ⟨hb, hlb⟩, rfl⟩ := hf
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlt (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hlb (ε / 2) (by linarith)
  obtain ⟨N₃, hN₃⟩ := hu (max N₁ 0)
  obtain ⟨N₄, hN₄⟩ := hv (min N₂ 0)
  refine ⟨max N₃ N₄, fun N hN => ?_⟩
  have hu' := hN₃ N (lt_of_le_of_lt (le_max_left _ _) hN)
  have hv' := hN₄ N (lt_of_le_of_lt (le_max_right _ _) hN)
  have hu0 : 0 < u N := lt_of_le_of_lt (le_max_right _ _) hu'
  have hv0 : v N < 0 := lt_of_lt_of_le hv' (min_le_right _ _)
  have hsplit := (theorem4_restrict hv0 hu0 (theorem4_combine hv0 hu0 (hb _ hv0) (ht _ hu0))).2.2
  have e1 := hN₁ (u N) (lt_of_le_of_lt (le_max_left _ _) hu')
  have e2 := hN₂ (v N) (lt_of_lt_of_le hv' (min_le_left _ _))
  show |integral f (v N) (u N) - (l₁ + l₂)| < ε
  rw [hsplit]
  rw [abs_lt] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- Problem 27(c): `lim ∫_{-N}^N f`, `lim ∫_{-N}^{N+1} f`, `lim ∫_{-N}^{N²} f` and
`lim ∫_{-N}^{2N} f` all exist and equal `∫_{-∞}^∞ f`. -/
theorem problem27_c {f : ℝ → ℝ} {l : ℝ} (hf : ImpBoth f l) :
    ApproachesAtTop (fun N => integral f (-N) N) l ∧
      ApproachesAtTop (fun N => integral f (-N) (N + 1)) l ∧
      ApproachesAtTop (fun N => integral f (-N) (N ^ 2)) l ∧
      ApproachesAtTop (fun N => integral f (-N) (2 * N)) l := by
  have hv : ∀ M, ∃ N₀, ∀ N : ℝ, N₀ < N → -N < M := fun M => ⟨-M, fun N hN => by linarith⟩
  refine ⟨problem27_c_general hf (u := fun N => N) (fun M => ⟨M, fun N hN => hN⟩) hv,
    problem27_c_general hf (u := fun N => N + 1) (fun M => ⟨M, fun N hN => by linarith⟩) hv,
    problem27_c_general hf (u := fun N => N ^ 2) (fun M => ⟨|M| + 1, fun N hN => ?_⟩) hv,
    problem27_c_general hf (u := fun N => 2 * N) (fun M => ⟨|M|, fun N hN => ?_⟩) hv⟩
  · have := le_abs_self M; nlinarith [abs_nonneg M]
  · have := le_abs_self M; have := abs_nonneg M; show M < 2 * N; linarith

/-! ### Problem 28 -/

/-- Problem 28(a): `∫₀ᵃ 1/√x dx = lim_{ε→0⁺} ∫_εᵃ 1/√x dx = 2√a`. -/
theorem problem28_a {a : ℝ} (ha : 0 < a) :
    ImpLeft (fun x => 1 / Real.sqrt x) 0 a (2 * Real.sqrt a) := by
  have hval : ∀ ε, 0 < ε → ε < a → integral (fun x => 1 / Real.sqrt x) ε a =
      2 * Real.sqrt a - 2 * Real.sqrt ε := fun ε hε hεa =>
    corollary (g := fun x => 2 * Real.sqrt x) hεa
      (fun x hx => Bridge.of_continuousAt (continuousAt_const.div (by fun_prop)
        (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'))
      (fun x hx => Bridge.of_hasDerivAt (((Real.hasDerivAt_sqrt
        (show x ≠ 0 by linarith [hx.1])).const_mul 2).congr_deriv (by
          have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
          field_simp)))
  refine ⟨fun ε hε hεa => Chapter13.theorem3 hεa (fun x hx => Bridge.of_continuousAt
    (continuousAt_const.div (by fun_prop) (Real.sqrt_pos.mpr (by linarith [hx.1])).ne')), ?_⟩
  refine above_congr (δ := a) ha (g := fun ε => 2 * Real.sqrt a - 2 * Real.sqrt ε)
    (fun ε hε hεa => hval ε (by linarith) (by linarith)) ?_
  have := above_of_contAt (g := fun ε => 2 * Real.sqrt a - 2 * Real.sqrt ε) (a := 0) (by fun_prop)
  simpa using this

/-- Problem 28(b): `∫₀ᵃ x^r dx = a^{r+1}/(r + 1)` for `-1 < r < 0`. -/
theorem problem28_b {a r : ℝ} (ha : 0 < a) (hr1 : -1 < r) (hr0 : r < 0) :
    ImpLeft (fun x => x ^ r) 0 a (a ^ (r + 1) / (r + 1)) := by
  refine ⟨fun ε hε hεa => integrable_rpow hε hεa, ?_⟩
  refine above_congr (δ := a) ha (g := fun ε => a ^ (r + 1) / (r + 1) - ε ^ (r + 1) / (r + 1))
    (fun ε hε hεa => integral_rpow (by linarith) hε (by linarith)) ?_
  have := above_of_contAt (g := fun ε => a ^ (r + 1) / (r + 1) - ε ^ (r + 1) / (r + 1)) (a := 0)
    (continuousAt_const.sub ((Real.continuousAt_rpow_const 0 (r + 1)
      (Or.inr (by linarith))).div_const _))
  rwa [Real.zero_rpow (by linarith), zero_div, sub_zero] at this

/-- Problem 28(c): `∫₀ᵃ x⁻¹ dx` does not make sense even as a limit
(`∫_εᵃ x⁻¹ = log a - log ε → ∞`). -/
theorem problem28_c {a : ℝ} (ha : 0 < a) : ¬ ∃ l, ImpLeft (fun x => x⁻¹) 0 a l := by
  rintro ⟨l, -, hl⟩
  refine not_above_of_ge (a := 0) (δ := a) ha (h := fun ε => Real.log a - Real.log ε)
    (fun ε hε hεa => ?_) ?_ ⟨l, hl⟩
  · rw [zero_add] at hεa
    have := integral_inv hε hεa
    simp only [one_div] at this
    rw [this]
  · have := tendsto_atTop_add_const_right _ (Real.log a)
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    refine this.congr (fun ε => ?_)
    simp only [Function.comp_apply]
    ring

/-- Problem 28(d): define `∫ₐ⁰ |x|^r dx = lim_{ε→0⁻} ∫ₐ^ε |x|^r dx` (`a < 0`); for `-1 < r < 0` it
equals `|a|^{r+1}/(r + 1)`. -/
theorem problem28_d {a r : ℝ} (ha : a < 0) (hr1 : -1 < r) (hr0 : r < 0) :
    ImpRight (fun x => |x| ^ r) a 0 (|a| ^ (r + 1) / (r + 1)) := by
  have hr1' : r + 1 ≠ 0 := by linarith
  have hd : ∀ x, x < 0 → HasDerivAtPoint (fun x => -((-x) ^ (r + 1)) / (r + 1)) x (|x| ^ r) :=
    fun x hx => Bridge.of_hasDerivAt (((((hasDerivAt_neg x).rpow_const
      (Or.inl (show -x ≠ 0 by linarith))).neg).div_const (r + 1)).congr_deriv (by
        rw [abs_of_neg hx, show r + 1 - 1 = r by ring]; field_simp))
  have hc : ∀ x, x < 0 → ContinuousAtPoint (fun x => |x| ^ r) x := fun x hx =>
    Bridge.of_continuousAt ((Real.continuousAt_rpow_const _ r (Or.inl (by
      rw [abs_ne_zero]; linarith))).comp continuous_abs.continuousAt)
  have hval : ∀ ε, a < ε → ε < 0 → integral (fun x => |x| ^ r) a ε =
      -((-ε) ^ (r + 1)) / (r + 1) - -((-a) ^ (r + 1)) / (r + 1) := fun ε hε hε0 =>
    corollary hε (fun x hx => hc x (by linarith [hx.2])) (fun x hx => hd x (by linarith [hx.2]))
  refine ⟨fun ε hε hε0 => Chapter13.theorem3 hε (fun x hx => hc x (by linarith [hx.2])), ?_⟩
  refine below_congr (δ := -a) (by linarith)
    (g := fun ε => -((-ε) ^ (r + 1)) / (r + 1) - -((-a) ^ (r + 1)) / (r + 1))
    (fun ε hε hε0 => hval ε (by linarith) hε0) ?_
  have := below_of_contAt (g := fun ε => -((-ε) ^ (r + 1)) / (r + 1) - -((-a) ^ (r + 1)) / (r + 1))
    (a := 0) ((((Real.continuousAt_rpow_const _ (r + 1) (Or.inr (by linarith))).comp
      continuousAt_neg).neg.div_const _).sub continuousAt_const)
  simp only [neg_zero, Real.zero_rpow hr1', zero_div, zero_sub, neg_div, neg_neg] at this
  rw [abs_of_neg ha]
  exact below_congr one_pos (fun ε _ _ => by ring) this

/-- Problem 28(e): `∫₋₁¹ (1 - x²)^{-1/2} dx` is defined as `∫₋₁⁰ + ∫₀¹`, each improper at the
end point; both limits exist (each is `π/2`, as `∫ = arcsin`). -/
theorem problem28_e :
    ImpLeft (fun x => 1 / Real.sqrt (1 - x ^ 2)) (-1) 0 (Real.pi / 2) ∧
      ImpRight (fun x => 1 / Real.sqrt (1 - x ^ 2)) 0 1 (Real.pi / 2) := by
  have hval : ∀ a b, -1 < a → a < b → b < 1 →
      integral (fun x => 1 / Real.sqrt (1 - x ^ 2)) a b = Real.arcsin b - Real.arcsin a :=
    fun a b ha hab hb => corollary hab
      (fun x hx => cont_arcsin_integrand ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx => Bridge.of_hasDerivAt (Real.hasDerivAt_arcsin (by linarith [hx.1])
        (by linarith [hx.2])))
  have hint : ∀ a b, -1 < a → a < b → b < 1 → Integrable (fun x => 1 / Real.sqrt (1 - x ^ 2)) a b :=
    fun a b ha hab hb => Chapter13.theorem3 hab
      (fun x hx => cont_arcsin_integrand ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  constructor
  · refine ⟨fun ε hε hε0 => hint ε 0 hε hε0 (by norm_num), ?_⟩
    refine above_congr (δ := 1) one_pos (g := fun ε => -Real.arcsin ε)
      (fun ε hε hε0 => by rw [hval ε 0 hε (by linarith) (by norm_num), Real.arcsin_zero, zero_sub])
      ?_
    have := above_of_contAt (g := fun ε => -Real.arcsin ε) (a := -1)
      Real.continuous_arcsin.continuousAt.neg
    simpa [Real.arcsin_neg_one] using this
  · refine ⟨fun ε hε hε1 => hint 0 ε (by norm_num) hε hε1, ?_⟩
    refine below_congr (δ := 1) one_pos (g := Real.arcsin)
      (fun ε hε hε1 => by rw [hval 0 ε (by norm_num) (by linarith) hε1, Real.arcsin_zero, sub_zero])
      ?_
    have := below_of_contAt (a := 1) Real.continuous_arcsin.continuousAt
    rwa [Real.arcsin_one] at this

/-! ### Problem 29 -/

/-- Problem 29(a): if `f` is continuous on `[0, 1]`, then `lim_{x→0⁺} x ∫ₓ¹ f(t)/t dt = 0`
(since `|∫ₓ¹ f(t)/t dt| ≤ M log(1/x)` and `x log x → 0`). -/
theorem problem29_a {f : ℝ → ℝ} (hf : Chapter07.ContinuousOnIcc f 0 1) :
    ApproachesAbove (fun x => x * integral (fun t => f t / t) x 1) 0 0 := by
  obtain ⟨M, hM⟩ := bddOn_of_cont zero_le_one hf
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hbound : ∀ x, 0 < x → x < 1 → |integral (fun t => f t / t) x 1| ≤ M * -Real.log x := by
    intro x hx hx1
    have hint : Integrable (fun t => f t / t) x 1 := Chapter13.theorem3 hx1 (fun t ht =>
      Bridge.of_continuousAt ((Bridge.to_continuousAt (hf t ⟨by linarith [ht.1], ht.2⟩)).div
        continuousAt_id (by linarith [ht.1])))
    have hi := integrable_inv hx hx1
    have hup := problem13_b hx1 (integrable_smul hx1 hi M) hint (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      show f t / t ≤ M * (1 / t)
      rw [mul_one_div, div_le_div_iff_of_pos_right ht0]
      exact (le_abs_self _).trans (hM t ⟨ht0.le, ht.2⟩))
    have hlo := problem13_b hx1 hint (integrable_smul hx1 hi (-M)) (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      show -M * (1 / t) ≤ f t / t
      rw [mul_one_div, div_le_div_iff_of_pos_right ht0]
      linarith [neg_abs_le (f t), hM t ⟨ht0.le, ht.2⟩])
    rw [(theorem6 hx1 hi M).2, integral_inv hx hx1, Real.log_one] at hup
    rw [(theorem6 hx1 hi (-M)).2, integral_inv hx hx1, Real.log_one] at hlo
    rw [abs_le]
    constructor <;> linarith
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Bridge.of_continuousAt (Real.continuous_mul_log.continuousAt (x := 0))
    (ε / (M + 1)) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun x h1 h2 => ?_⟩
  rw [sub_zero] at h1 h2
  have hx1 : x < 1 := lt_of_lt_of_le h2 (min_le_right _ _)
  have hxl : |x * Real.log x - 0 * Real.log 0| < ε / (M + 1) :=
    hδ' x (by rw [sub_zero, abs_of_pos h1]; exact lt_of_lt_of_le h2 (min_le_left _ _))
  rw [zero_mul, sub_zero] at hxl
  have hb := hbound x h1 hx1
  show |x * integral (fun t => f t / t) x 1 - 0| < ε
  rw [sub_zero, abs_mul, abs_of_pos h1]
  have hlog : Real.log x < 0 := Real.log_neg h1 hx1
  have e : |x * Real.log x| = x * -Real.log x := by
    rw [abs_of_neg (mul_neg_of_pos_of_neg h1 hlog)]; ring
  rw [e] at hxl
  have : x * |integral (fun t => f t / t) x 1| ≤ M * (x * -Real.log x) := by
    have := mul_le_mul_of_nonneg_left hb h1.le; linarith
  have : M * (x * -Real.log x) ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hxl.le hM0
  have : M * (ε / (M + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- Problem 29(b): if `f` is integrable on `[0, 1]` and `f(x) → L` as `x → 0⁺`, then
`lim_{x→0⁺} x ∫ₓ¹ f(t)/t² dt = L`. -/
theorem problem29_b {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f 0 1) (hL : ApproachesAbove f 0 L) :
    ApproachesAbove (fun x => x * integral (fun t => f t / t ^ 2) x 1) 0 L := by
  obtain ⟨M, hM⟩ := hf.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hψc : ∀ a b, 0 < a → a < b → Integrable (fun t => 1 / t ^ 2) a b := fun a b ha hab =>
    Chapter13.theorem3 hab (fun t ht => Bridge.of_continuousAt (continuousAt_const.div (by fun_prop)
      (by have : 0 < t := (by linarith [ht.1]); positivity)))
  have hφi : ∀ a b, 0 < a → a < b → b ≤ 1 → Integrable (fun t => f t / t ^ 2) a b :=
    fun a b ha hab hb => integrable_congr (funext fun t => by ring)
      (problem38 hab (integrable_sub hf ha.le hab hb) (hψc a b ha hab))
  have hψv : ∀ a b, 0 < a → a < b → integral (fun t => 1 / t ^ 2) a b = 1 / a - 1 / b :=
    fun a b ha hab => by
      rw [corollary (f := fun t => 1 / t ^ 2) (g := fun t => -(1 / t)) hab
        (fun t ht => Bridge.of_continuousAt (continuousAt_const.div (by fun_prop)
          (by have : 0 < t := (by linarith [ht.1]); positivity)))
        (fun t ht => by
          have h := Chapter10.neg_deriv (hasDeriv_one_div (show t ≠ 0 by linarith [ht.1]))
          convert h using 1; ring)]
      ring
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hL (ε / 4) (by linarith)
  set d := min (δ₁ / 2) (1 / 2) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdδ : d < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hC : |integral (fun t => f t / t ^ 2) d 1| ≤ M / d ^ 2 * (1 - d) :=
    integral_abs_le (hφi d 1 hd0 hd1 le_rfl) (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 2), div_le_div_iff₀ (by positivity)
        (by positivity)]
      have h1 := hM t ⟨ht0.le, ht.2⟩
      have h2 : d ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hd0.le ht.1 2
      nlinarith [abs_nonneg (f t)]) le_rfl hd1 le_rfl
  set C := M / d ^ 2 with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min d (min (ε / (4 * (C + 1))) (ε * d / (4 * (|L| + 1)))),
    lt_min hd0 (lt_min (by positivity) (by positivity)), fun x h1 h2 => ?_⟩
  rw [sub_zero] at h1 h2
  have hxd : x < d := lt_of_lt_of_le h2 (min_le_left _ _)
  have hxC : x < ε / (4 * (C + 1)) :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have hxL : x < ε * d / (4 * (|L| + 1)) :=
    lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  -- split `∫ₓ¹ = ∫ₓᵈ + ∫ᵈ¹` and `∫ₓᵈ f/t² = L ∫ₓᵈ 1/t² + ∫ₓᵈ (f - L)/t²`
  have hsplit := (theorem4_restrict hxd hd1 (hφi x 1 h1 (by linarith) le_rfl)).2.2
  have hχ : integral (fun t => (f t - L) / t ^ 2) x d =
      integral (fun t => f t / t ^ 2) x d - L * integral (fun t => 1 / t ^ 2) x d := by
    have e : (fun t => (f t - L) / t ^ 2) = fun t => f t / t ^ 2 - L * (1 / t ^ 2) := by
      funext t; ring
    rw [e, integral_sub_fun hxd (hφi x d h1 hxd hd1.le) (integrable_smul hxd (hψc x d h1 hxd) L),
      (theorem6 hxd (hψc x d h1 hxd) L).2]
  have hχi : Integrable (fun t => (f t - L) / t ^ 2) x d := integrable_congr
    (funext fun t => by ring) (integrable_sub_fun hxd (hφi x d h1 hxd hd1.le)
      (integrable_smul hxd (hψc x d h1 hxd) L))
  have hRb : |integral (fun t => (f t - L) / t ^ 2) x d| ≤
      ε / 4 * integral (fun t => 1 / t ^ 2) x d := by
    have hup := problem13_b hxd (integrable_smul hxd (hψc x d h1 hxd) (ε / 4)) hχi (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have := hδ₁' t (by linarith) (by linarith [ht.2])
      rw [abs_lt] at this
      show (f t - L) / t ^ 2 ≤ ε / 4 * (1 / t ^ 2)
      rw [mul_one_div, div_le_div_iff_of_pos_right (by positivity)]; linarith)
    have hlo := problem13_b hxd hχi (integrable_smul hxd (hψc x d h1 hxd) (-(ε / 4))) (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have := hδ₁' t (by linarith) (by linarith [ht.2])
      rw [abs_lt] at this
      show -(ε / 4) * (1 / t ^ 2) ≤ (f t - L) / t ^ 2
      rw [mul_one_div, div_le_div_iff_of_pos_right (by positivity)]; linarith)
    rw [(theorem6 hxd (hψc x d h1 hxd) _).2] at hup hlo
    rw [abs_le]; constructor <;> linarith
  rw [hψv x d h1 hxd] at hχ hRb
  -- assemble
  show |x * integral (fun t => f t / t ^ 2) x 1 - L| < ε
  have hxJ : x * (1 / x - 1 / d) = 1 - x / d := by field_simp
  have key : x * integral (fun t => f t / t ^ 2) x 1 - L =
      -(L * (x / d)) + x * integral (fun t => (f t - L) / t ^ 2) x d +
        x * integral (fun t => f t / t ^ 2) d 1 := by
    rw [hsplit, hχ]; linear_combination L * hxJ
  rw [key]
  have t1 : |L * (x / d)| < ε / 4 := by
    rw [abs_mul, abs_of_pos (div_pos h1 hd0)]
    rw [lt_div_iff₀ (by positivity)] at hxL
    rw [mul_div_assoc', div_lt_iff₀ hd0]
    nlinarith [abs_nonneg L]
  have t2 : |x * integral (fun t => (f t - L) / t ^ 2) x d| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos h1]
    have := mul_le_mul_of_nonneg_left hRb h1.le
    have e2 : x * (ε / 4 * (1 / x - 1 / d)) = ε / 4 * (1 - x / d) := by
      rw [← hxJ]; ring
    have : 0 < x / d := div_pos h1 hd0
    nlinarith
  have t3 : |x * integral (fun t => f t / t ^ 2) d 1| < ε / 4 := by
    rw [abs_mul, abs_of_pos h1]
    rw [lt_div_iff₀ (by positivity)] at hxC
    have hC' : |integral (fun t => f t / t ^ 2) d 1| ≤ C := by
      have : C * (1 - d) ≤ C := by nlinarith
      linarith
    nlinarith [abs_nonneg (integral (fun t => f t / t ^ 2) d 1)]
  calc |-(L * (x / d)) + x * integral (fun t => (f t - L) / t ^ 2) x d +
        x * integral (fun t => f t / t ^ 2) d 1|
      ≤ |-(L * (x / d))| + |x * integral (fun t => (f t - L) / t ^ 2) x d| +
        |x * integral (fun t => f t / t ^ 2) d 1| := abs_add_three _ _ _
    _ < ε := by rw [abs_neg]; linarith

/-! ### Problem 30 -/

/-- Problem 30(a): `f(x) = 1/√x` on `(0, 1]`, `f(x) = 1/x²` on `[1, ∞)`. -/
noncomputable def f30 (x : ℝ) : ℝ := if x ≤ 1 then 1 / Real.sqrt x else 1 / x ^ 2

theorem integrable_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x)
    (hg : Integrable g a b) : Integrable f a b := by
  obtain ⟨M, hM⟩ := hg.1
  refine ⟨⟨M, fun x hx => by rw [h x hx]; exact hM x hx⟩, ?_⟩
  rw [(sums_congr h).1, (sums_congr h).2]
  exact hg.2

/-- Problem 30(a): `∫₀^∞ f = ∫₀¹ 1/√x dx + ∫₁^∞ 1/x² dx = 2 + 1 = 3`. -/
theorem problem30_a : ImpLeft f30 0 1 2 ∧ ImpTop f30 1 1 ∧ ImpZeroTop f30 3 := by
  have hl : ImpLeft f30 0 1 2 := by
    obtain ⟨hi, hlim⟩ := problem28_a one_pos
    have heq : ∀ ε, 0 < ε → ∀ x ∈ Icc ε 1, f30 x = 1 / Real.sqrt x := fun ε _ x hx => by
      simp only [f30, if_pos hx.2]
    refine ⟨fun ε hε hε1 => integrable_congr_Icc (heq ε hε) (hi ε hε hε1), ?_⟩
    rw [Real.sqrt_one, mul_one] at hlim
    exact above_congr (δ := 1) one_pos (fun ε hε hε1 => integral_congr_Icc (by linarith)
      (heq ε (by linarith))) hlim
  have ht : ImpTop f30 1 1 := by
    have heq : ∀ N, ∀ x ∈ Icc 1 N, f30 x = x ^ (-2 : ℝ) := fun N x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      rw [Real.rpow_neg hx0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← one_div]
      simp only [f30]
      rcases hx.1.lt_or_eq with h | h
      · rw [if_neg (by linarith)]
      · rw [if_pos h.ge, ← h]; norm_num
    obtain ⟨hi, hlim⟩ := problem25_a' (r := -2) (by norm_num)
    refine ⟨fun N hN => integrable_congr_Icc (heq N) (hi N hN), ?_⟩
    rw [show (-1:ℝ) / (-2 + 1) = 1 by norm_num] at hlim
    exact atTop_congr (N₀ := 1) (fun N hN => integral_congr_Icc hN (heq N)) hlim
  exact ⟨hl, ht, 2, 1, hl, ht, by norm_num⟩

/-- Problem 30(b): `∫₀^∞ x^r dx` never makes sense: for `r < -1` the part `∫₀¹` diverges
(`x^r ≥ 1/x` on `(0, 1]`), for `r ≥ -1` the part `∫₁^∞` diverges (`x^r ≥ 1/x` on `[1, ∞)`);
for `r = -1` both do. -/
theorem problem30_b (r : ℝ) : ¬ ∃ l, ImpZeroTop (fun x => x ^ r) l := by
  rintro ⟨l, l₁, l₂, ⟨-, hl₁⟩, ⟨-, hl₂⟩, -⟩
  rcases le_or_gt (-1) r with hr | hr
  · refine not_atTop_of_ge (N₀ := 1) (h := Real.log) (fun N hN => ?_) Real.tendsto_log_atTop
      ⟨l₂, hl₂⟩
    have := problem13_b hN (integrable_rpow one_pos hN) (integrable_inv one_pos hN) (fun x hx => by
      have := Real.rpow_le_rpow_of_exponent_le hx.1 hr
      rwa [Real.rpow_neg_one, ← one_div] at this)
    rw [integral_inv one_pos hN, Real.log_one, sub_zero] at this
    exact this
  · refine not_above_of_ge (a := 0) (δ := 1) one_pos (h := fun ε => -Real.log ε)
      (fun ε hε hε1 => ?_) (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero) ⟨l₁, hl₁⟩
    rw [zero_add] at hε1
    have := problem13_b hε1 (integrable_rpow hε hε1) (integrable_inv hε hε1) (fun x hx => by
      have := Real.rpow_le_rpow_of_exponent_ge (show 0 < x by linarith [hx.1]) hx.2 hr.le
      rwa [Real.rpow_neg_one, ← one_div] at this)
    rw [integral_inv hε hε1, Real.log_one, zero_sub] at this
    exact this

end Chapter14
end Spivak
