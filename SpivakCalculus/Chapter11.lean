/-
# Spivak, *Calculus*, Chapter 11: Significance of the Derivative

The chapter that makes the derivative pay: interior extrema have vanishing
derivative (Theorems 1 and 2), Rolle's Theorem (Theorem 3), the Mean Value
Theorem (Theorem 4), and the three corollaries that finally let us deduce
properties of `f` from properties of `f'`.  The second half gives the
second-derivative test (Theorems 5 and 6), the theorem that a derivative with a
limit is continuous there (Theorem 7), the Cauchy Mean Value Theorem
(Theorem 8), and l'Hôpital's Rule (Theorem 9).
-/
import SpivakCalculus.Chapter07
import SpivakCalculus.Chapter10

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-- Spivak's definition: `x` is a maximum point for `f` on `A`. -/
def IsMaxPointOn (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : Prop := x ∈ A ∧ ∀ y ∈ A, f y ≤ f x

/-- `x` is a minimum point for `f` on `A`. -/
def IsMinPointOn (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : Prop := x ∈ A ∧ ∀ y ∈ A, f x ≤ f y

/-- `x` is a **local** maximum point: a maximum on some neighbourhood. -/
def IsLocalMaxPoint (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : Prop :=
  ∃ δ > 0, IsMaxPointOn f (A ∩ Ioo (x - δ) (x + δ)) x

/-- `x` is a **critical point** of `f` if the derivative there is `0`. -/
def IsCriticalPoint (f : ℝ → ℝ) (x : ℝ) : Prop := HasDerivAtPoint f x 0

/-! ## Theorem 1: an interior extremum has vanishing derivative -/

theorem theorem1_max {f : ℝ → ℝ} {a b x d : ℝ} (hx : x ∈ Ioo a b)
    (hmax : ∀ y ∈ Ioo a b, f y ≤ f x) (hd : HasDerivAtPoint f x d) : d = 0 := by
  obtain ⟨hxa, hxb⟩ := hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- `d < 0`: take `h < 0`, where the quotient is `≥ 0`
    obtain ⟨δ, hδ, hq⟩ := hd (-d) (by linarith)
    set h := -(min (δ / 2) ((x - a) / 2)) with hhdef
    have hmin : 0 < min (δ / 2) ((x - a) / 2) := by
      refine lt_min (by linarith) (by linarith)
    have hhneg : h < 0 := by rw [hhdef]; linarith
    have hh0 : 0 < |h - 0| := by rw [sub_zero, abs_of_neg hhneg]; linarith
    have hhδ : |h - 0| < δ := by
      rw [sub_zero, abs_of_neg hhneg, hhdef, neg_neg]
      linarith [min_le_left (δ / 2) ((x - a) / 2)]
    have hmem : x + h ∈ Ioo a b := by
      constructor
      · rw [hhdef]; linarith [min_le_right (δ / 2) ((x - a) / 2)]
      · linarith
    have hnum : f (x + h) - f x ≤ 0 := by linarith [hmax (x + h) hmem]
    have hquot : 0 ≤ (f (x + h) - f x) / h := by
      have hd2 := div_nonneg (neg_nonneg.mpr hnum) (neg_nonneg.mpr hhneg.le)
      rwa [neg_div_neg_eq] at hd2
    have := hq h hh0 hhδ
    simp only [] at this
    rw [abs_lt] at this
    linarith [this.2]
  · -- `d > 0`: take `h > 0`, where the quotient is `≤ 0`
    obtain ⟨δ, hδ, hq⟩ := hd d hpos
    set h := min (δ / 2) ((b - x) / 2) with hhdef
    have hhpos : 0 < h := by rw [hhdef]; exact lt_min (by linarith) (by linarith)
    have hh0 : 0 < |h - 0| := by rw [sub_zero, abs_of_pos hhpos]; exact hhpos
    have hhδ : |h - 0| < δ := by
      rw [sub_zero, abs_of_pos hhpos, hhdef]
      linarith [min_le_left (δ / 2) ((b - x) / 2)]
    have hmem : x + h ∈ Ioo a b := by
      constructor
      · linarith
      · rw [hhdef]; linarith [min_le_right (δ / 2) ((b - x) / 2)]
    have hnum : f (x + h) - f x ≤ 0 := by linarith [hmax (x + h) hmem]
    have hquot : (f (x + h) - f x) / h ≤ 0 := by
      have hd2 := div_nonneg (neg_nonneg.mpr hnum) hhpos.le
      rw [neg_div] at hd2
      linarith
    have := hq h hh0 hhδ
    simp only [] at this
    rw [abs_lt] at this
    linarith [this.1]

theorem theorem1_min {f : ℝ → ℝ} {a b x d : ℝ} (hx : x ∈ Ioo a b)
    (hmin : ∀ y ∈ Ioo a b, f x ≤ f y) (hd : HasDerivAtPoint f x d) : d = 0 := by
  have hneg := theorem1_max (f := fun t => -f t) hx (fun y hy => by
    linarith [hmin y hy]) (neg_deriv hd)
  linarith

/-! ## Theorem 2: the same for a *local* extremum -/

theorem theorem2 {f : ℝ → ℝ} {a b x d : ℝ} (hx : x ∈ Ioo a b)
    (hloc : IsLocalMaxPoint f (Ioo a b) x) (hd : HasDerivAtPoint f x d) : d = 0 := by
  obtain ⟨δ, hδ, hmem, hmax⟩ := hloc
  refine theorem1_max (a := max a (x - δ)) (b := min b (x + δ)) ⟨?_, ?_⟩ ?_ hd
  · exact max_lt hx.1 (by linarith)
  · exact lt_min hx.2 (by linarith)
  · intro y hy
    refine hmax y ⟨⟨lt_of_le_of_lt (le_max_left a (x - δ)) hy.1,
      lt_of_lt_of_le hy.2 (min_le_left b (x + δ))⟩, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_right a (x - δ)) hy.1
    · exact lt_of_lt_of_le hy.2 (min_le_right b (x + δ))

/-- The converse of Theorem 2 fails: `f(x) = x³` has `f'(0) = 0` but no local
extremum anywhere. -/
theorem cube_critical_not_extremum :
    HasDerivAtPoint (fun x : ℝ => x ^ 3) 0 0 ∧
      ∀ δ > (0:ℝ), ∃ u v : ℝ, |u| < δ ∧ |v| < δ ∧ u ^ 3 < 0 ∧ 0 < v ^ 3 := by
  constructor
  · have := hasDeriv_cube 0
    simpa using this
  · intro δ hδ
    refine ⟨-(δ / 2), δ / 2, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
    · nlinarith [pow_pos (show (0:ℝ) < δ / 2 by linarith) 3]
    · nlinarith [pow_pos (show (0:ℝ) < δ / 2 by linarith) 3]

/-! ## Theorem 3: Rolle's Theorem -/

theorem theorem3 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOnIcc f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hends : f a = f b) : ∃ x ∈ Ioo a b, f' x = 0 := by
  obtain ⟨M, hM, hMmax⟩ := Chapter07.theorem3 hab.le hcont
  obtain ⟨m, hm, hmmin⟩ := Chapter07.theorem7 hab.le hcont
  by_cases hMint : M ∈ Ioo a b
  · exact ⟨M, hMint, theorem1_max hMint (fun y hy => hMmax y ⟨hy.1.le, hy.2.le⟩)
      (hderiv M hMint)⟩
  by_cases hmint : m ∈ Ioo a b
  · exact ⟨m, hmint, theorem1_min hmint (fun y hy => hmmin y ⟨hy.1.le, hy.2.le⟩)
      (hderiv m hmint)⟩
  -- both extrema are at the endpoints, so `f` is constant
  · have hMe : f M = f a := by
      rcases lt_or_eq_of_le hM.1 with h | h
      · rcases lt_or_eq_of_le hM.2 with h' | h'
        · exact absurd ⟨h, h'⟩ hMint
        · rw [h', hends]
      · rw [← h]
    have hme : f m = f a := by
      rcases lt_or_eq_of_le hm.1 with h | h
      · rcases lt_or_eq_of_le hm.2 with h' | h'
        · exact absurd ⟨h, h'⟩ hmint
        · rw [h', hends]
      · rw [← h]
    set c := (a + b) / 2 with hc
    have hcmem : c ∈ Ioo a b := ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
    refine ⟨c, hcmem, theorem1_max hcmem (fun y hy => ?_) (hderiv c hcmem)⟩
    have h1 : f y ≤ f M := hMmax y ⟨hy.1.le, hy.2.le⟩
    have h2 : f m ≤ f c := hmmin c ⟨hcmem.1.le, hcmem.2.le⟩
    rw [hMe] at h1
    rw [hme] at h2
    linarith

/-! ## Theorem 4: the Mean Value Theorem -/

theorem theorem4 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOnIcc f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) := by
  set s := (f b - f a) / (b - a) with hs
  set g : ℝ → ℝ := fun t => f t - s * (t - a) with hg
  have hgcont : ContinuousOnIcc g a b := by
    intro y hy
    have hlin : ContinuousAtPoint (fun t : ℝ => s * (t - a)) y := by
      have h := theorem1_mul (const_continuous s y)
        (theorem1_add (id_continuous y) (const_continuous (-a) y))
      have he : (fun t : ℝ => s * (t + -a)) = fun t : ℝ => s * (t - a) := by
        funext t; ring
      rwa [he] at h
    have h := Chapter06.theorem1_add (hcont y hy)
      (theorem1_mul (const_continuous (-1) y) hlin)
    have he : (fun t => f t + (-1 : ℝ) * (s * (t - a))) = g := by
      funext t; rw [hg]; ring
    rwa [he] at h
  have hgderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (f' x - s) := by
    intro x hx
    have hlin : HasDerivAtPoint (fun t : ℝ => s * (t - a)) x s := by
      have h := theorem5 s (sub_deriv (Chapter10.theorem2 x) (Chapter10.theorem1 a x))
      have he : (fun t : ℝ => s * (t - a)) = fun t : ℝ => s * (t - a) := rfl
      simpa using h
    have h := sub_deriv (hderiv x hx) hlin
    have he : (fun t => f t - s * (t - a)) = g := by funext t; rw [hg]
    rwa [he] at h
  have hends : g a = g b := by
    rw [hg]
    simp only [sub_self, mul_zero, sub_zero]
    rw [hs, div_mul_cancel₀]
    · ring
    · exact sub_ne_zero.mpr (ne_of_gt hab)
  obtain ⟨x, hx, hgx⟩ := theorem3 (f' := fun t => f' t - s) hab hgcont hgderiv hends
  exact ⟨x, hx, by linarith [hgx]⟩

/-! ## Corollary 1: vanishing derivative means constant -/

theorem corollary1 {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOnIcc f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hzero : ∀ x ∈ Ioo a b, f' x = 0) : f b = f a := by
  rcases lt_or_eq_of_le hab with h | h
  · obtain ⟨x, hx, hfx⟩ := theorem4 h hcont hderiv
    rw [hzero x hx] at hfx
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
    field_simp at hfx
    linarith
  · rw [h]

/-! ## Corollary 2: equal derivatives differ by a constant -/

theorem corollary2 {f g f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOnIcc f a b) (hgc : ContinuousOnIcc g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (f' x)) :
    f b - g b = f a - g a := by
  have hdiff : ContinuousOnIcc (fun t => f t - g t) a b := sub_continuousOnIcc hfc hgc
  have hdd : ∀ x ∈ Ioo a b, HasDerivAtPoint (fun t => f t - g t) x ((fun _ => (0:ℝ)) x) := by
    intro x hx
    have h := sub_deriv (hfd x hx) (hgd x hx)
    simpa using h
  have := corollary1 hab hdiff hdd (fun x _ => rfl)
  simpa using this

/-! ## Corollary 3: the sign of the derivative controls monotonicity -/

theorem corollary3_increasing {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOnIcc f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : u < v) : f u < f v := by
  have hsub : ContinuousOnIcc f u v := fun y hy =>
    hcont y ⟨le_trans hu.1 hy.1, le_trans hy.2 hv.2⟩
  have hsubd : ∀ x ∈ Ioo u v, HasDerivAtPoint f x (f' x) := fun x hx =>
    hderiv x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
  obtain ⟨x, hx, hfx⟩ := theorem4 huv hsub hsubd
  have hxpos : 0 < f' x :=
    hpos x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
  rw [hfx] at hxpos
  have hvu : 0 < v - u := by linarith
  rw [lt_div_iff₀ hvu] at hxpos
  linarith

theorem corollary3_decreasing {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOnIcc f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hneg : ∀ x ∈ Ioo a b, f' x < 0) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : u < v) : f v < f u := by
  have hnc : ContinuousOnIcc (fun t => -f t) a b := neg_continuousOnIcc hcont
  have hnd : ∀ x ∈ Ioo a b, HasDerivAtPoint (fun t => -f t) x ((fun t => -f' t) x) :=
    fun x hx => neg_deriv (hderiv x hx)
  have h := corollary3_increasing hnc hnd (fun x hx => by linarith [hneg x hx]) hu hv huv
  linarith

/-- The converse of Corollary 3 fails: `x³` is increasing but its derivative
vanishes at `0`. -/
theorem corollary3_converse_fails :
    (∀ u v : ℝ, u < v → u ^ 3 < v ^ 3) ∧ HasDerivAtPoint (fun x : ℝ => x ^ 3) 0 0 := by
  refine ⟨fun u v huv => ?_, by simpa using hasDeriv_cube 0⟩
  exact Odd.strictMono_pow (by decide) huv

/-! ## Tools for the second half of the chapter -/

/-- `x` is a **local** minimum point. -/
def IsLocalMinPoint (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : Prop :=
  ∃ δ > 0, IsMinPointOn f (A ∩ Ioo (x - δ) (x + δ)) x

theorem abs_sub_lt_of_mem_Ioo {x a δ : ℝ} (h : x ∈ Ioo (a - δ) (a + δ)) : |x - a| < δ :=
  abs_sub_lt_iff.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The Mean Value Theorem for a function differentiable at every point of
`[u, v]`, endpoints included, so that continuity comes for free. -/
theorem mvt_of_deriv_Icc {f f' : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hd : ∀ x ∈ Icc u v, HasDerivAtPoint f x (f' x)) :
    ∃ ξ ∈ Ioo u v, f v - f u = f' ξ * (v - u) := by
  obtain ⟨ξ, hξ, hfξ⟩ := Chapter11.theorem4 huv
    (fun x hx => Chapter09.theorem1 ⟨_, hd x hx⟩) (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  refine ⟨ξ, hξ, ?_⟩
  rw [hfξ, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt huv))]

/-- If `F` is continuous at `a` and differentiable at every other point near
`a`, it is continuous on any closed interval near `a`. -/
theorem contOn_of_near {F F' : ℝ → ℝ} {a δ₀ u v : ℝ} (hc : ContinuousAtPoint F a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint F x (F' x))
    (hsub : Icc u v ⊆ Ioo (a - δ₀) (a + δ₀)) : ContinuousOnIcc F u v := by
  intro x hx
  by_cases hxa : x = a
  · rw [hxa]; exact hc
  · exact Chapter09.theorem1
      ⟨F' x, hd x (abs_pos.mpr (sub_ne_zero.mpr hxa)) (abs_sub_lt_of_mem_Ioo (hsub hx))⟩

/-- ... and differentiable on its interior, provided `a` is not inside. -/
theorem derivOn_of_near {F F' : ℝ → ℝ} {a δ₀ u v : ℝ}
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint F x (F' x))
    (hsub : Icc u v ⊆ Ioo (a - δ₀) (a + δ₀)) (hint : a ∉ Ioo u v) :
    ∀ x ∈ Ioo u v, HasDerivAtPoint F x (F' x) := by
  intro x hx
  have hxa : x ≠ a := fun h => hint (by rw [← h]; exact hx)
  exact hd x (abs_pos.mpr (sub_ne_zero.mpr hxa))
    (abs_sub_lt_of_mem_Ioo (hsub ⟨hx.1.le, hx.2.le⟩))

/-! ## Theorem 5: the second-derivative test -/

/-- The proof of Theorem 5 actually shows more than the statement: when
`f'(a) = 0 < f''(a)`, the value `f(a)` is *strictly* below every nearby value.
The strict form is what Theorem 6 needs. -/
theorem theorem5_strict_min {f f' : ℝ → ℝ} {a d δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hderiv : ∀ x ∈ Ioo (a - δ₀) (a + δ₀), HasDerivAtPoint f x (f' x))
    (hcrit : f' a = 0) (h2 : HasDerivAtPoint f' a d) (hd : 0 < d) :
    ∃ δ > 0, ∀ y, 0 < |y - a| → |y - a| < δ → f a < f y := by
  obtain ⟨δ₁, hδ₁, hq⟩ := h2 d hd
  -- Spivak: `f'(a + h)/h` is positive for small `h`
  have hsign : ∀ t, 0 < |t - a| → |t - a| < δ₁ → 0 < f' t / (t - a) := by
    intro t ht0 ht
    have h : |(f' (a + (t - a)) - f' a) / (t - a) - d| < d :=
      hq (t - a) (by rwa [sub_zero]) (by rwa [sub_zero])
    rw [show a + (t - a) = t by ring, hcrit, sub_zero] at h
    linarith [(abs_lt.mp h).1]
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy0 hy => ?_⟩
  have hy₀ : |y - a| < δ₀ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy₁ : |y - a| < δ₁ := lt_of_lt_of_le hy (min_le_right _ _)
  have hya : y ≠ a := sub_ne_zero.mp (abs_pos.mp hy0)
  rcases lt_or_gt_of_ne hya with hlt | hgt
  · -- to the left of `a`, `f'` is negative, so `f` decreases towards `a`
    rw [abs_of_neg (by linarith)] at hy₀ hy₁
    obtain ⟨ξ, hξ, hfξ⟩ := mvt_of_deriv_Icc hlt
      (fun x hx => hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hs := hsign ξ (by rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.2])
      (by rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.1])
    have hξa : ξ - a < 0 := by linarith [hξ.2]
    have hf'ξ : f' ξ < 0 := by
      have := mul_neg_of_pos_of_neg hs hξa
      rwa [div_mul_cancel₀ _ (ne_of_lt hξa)] at this
    have := mul_neg_of_neg_of_pos hf'ξ (show 0 < a - y by linarith)
    linarith
  · -- to the right of `a`, `f'` is positive, so `f` increases away from `a`
    rw [abs_of_pos (by linarith)] at hy₀ hy₁
    obtain ⟨ξ, hξ, hfξ⟩ := mvt_of_deriv_Icc hgt
      (fun x hx => hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hs := hsign ξ (by rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.1])
      (by rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2])
    have hξa : 0 < ξ - a := by linarith [hξ.1]
    have hf'ξ : 0 < f' ξ := by
      have := mul_pos hs hξa
      rwa [div_mul_cancel₀ _ (ne_of_gt hξa)] at this
    have := mul_pos hf'ξ (show 0 < y - a by linarith)
    linarith

theorem theorem5_strict_max {f f' : ℝ → ℝ} {a d δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hderiv : ∀ x ∈ Ioo (a - δ₀) (a + δ₀), HasDerivAtPoint f x (f' x))
    (hcrit : f' a = 0) (h2 : HasDerivAtPoint f' a d) (hd : d < 0) :
    ∃ δ > 0, ∀ y, 0 < |y - a| → |y - a| < δ → f y < f a := by
  obtain ⟨δ, hδ, h⟩ := theorem5_strict_min (f := fun t => -f t) (f' := fun t => -f' t)
    (d := -d) hδ₀ (fun x hx => neg_deriv (hderiv x hx))
    (show -f' a = 0 by rw [hcrit, neg_zero]) (neg_deriv h2) (by linarith)
  exact ⟨δ, hδ, fun y hy0 hy => neg_lt_neg_iff.mp (h y hy0 hy)⟩

/-- **Theorem 5**, as Spivak states it: if `f'(a) = 0` and `f''(a) > 0` then
`f` has a local minimum at `a`. -/
theorem theorem5_min {f f' : ℝ → ℝ} {a d δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hderiv : ∀ x ∈ Ioo (a - δ₀) (a + δ₀), HasDerivAtPoint f x (f' x))
    (hcrit : f' a = 0) (h2 : HasDerivAtPoint f' a d) (hd : 0 < d) :
    IsLocalMinPoint f univ a := by
  obtain ⟨δ, hδ, h⟩ := theorem5_strict_min hδ₀ hderiv hcrit h2 hd
  refine ⟨δ, hδ, ⟨trivial, ⟨by linarith, by linarith⟩⟩, fun y hy => ?_⟩
  by_cases hya : y = a
  · subst hya; exact le_refl _
  · exact (h y (abs_pos.mpr (sub_ne_zero.mpr hya)) (abs_sub_lt_of_mem_Ioo hy.2)).le

/-- ... and if `f''(a) < 0`, a local maximum. -/
theorem theorem5_max {f f' : ℝ → ℝ} {a d δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hderiv : ∀ x ∈ Ioo (a - δ₀) (a + δ₀), HasDerivAtPoint f x (f' x))
    (hcrit : f' a = 0) (h2 : HasDerivAtPoint f' a d) (hd : d < 0) :
    IsLocalMaxPoint f univ a := by
  obtain ⟨δ, hδ, h⟩ := theorem5_strict_max hδ₀ hderiv hcrit h2 hd
  refine ⟨δ, hδ, ⟨trivial, ⟨by linarith, by linarith⟩⟩, fun y hy => ?_⟩
  by_cases hya : y = a
  · subst hya; exact le_refl _
  · exact (h y (abs_pos.mpr (sub_ne_zero.mpr hya)) (abs_sub_lt_of_mem_Ioo hy.2)).le

/-- Spivak's example: for `f(x) = x³ − x`, with `f'(x) = 3x² − 1` and
`f''(x) = 6x`, the critical point `−1/√3` is a local maximum and `1/√3` a local
minimum. -/
theorem theorem5_example :
    IsLocalMaxPoint (fun x : ℝ => x ^ 3 - x) univ (-(1 / Real.sqrt 3)) ∧
      IsLocalMinPoint (fun x : ℝ => x ^ 3 - x) univ (1 / Real.sqrt 3) := by
  have hder : ∀ x : ℝ, HasDerivAtPoint (fun x : ℝ => x ^ 3 - x) x (3 * x ^ 2 - 1) :=
    fun x => sub_deriv (hasDeriv_cube x) (Chapter10.theorem2 x)
  have hder2 : ∀ a : ℝ, HasDerivAtPoint (fun x : ℝ => 3 * x ^ 2 - 1) a (6 * a) := by
    intro a
    have h := sub_deriv (Chapter10.theorem5 3 (hasDeriv_sq a)) (Chapter10.theorem1 1 a)
    have he : (3:ℝ) * (2 * a) - 0 = 6 * a := by ring
    rw [he] at h
    exact h
  have hpos : 0 < 1 / Real.sqrt 3 := by positivity
  have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · refine theorem5_max (f' := fun x => 3 * x ^ 2 - 1) one_pos (fun x _ => hder x) ?_
      (hder2 _) (by linarith)
    show 3 * (-(1 / Real.sqrt 3)) ^ 2 - 1 = 0
    rw [neg_sq, hsq]; norm_num
  · refine theorem5_min (f' := fun x => 3 * x ^ 2 - 1) one_pos (fun x _ => hder x) ?_
      (hder2 _) (by linarith)
    show 3 * (1 / Real.sqrt 3) ^ 2 - 1 = 0
    rw [hsq]; norm_num

/-! ## Theorem 6: the partial converse -/

/-- **Theorem 6**: at a local minimum, `f''(a) ≥ 0`.  Spivak argues that if
`f''(a) < 0` then `a` would also be a local maximum, so `f` would be constant
near `a` and `f''(a) = 0`.  The strict form of Theorem 5 shortens this: `a`
would be a *strict* local maximum, which a local minimum cannot be. -/
theorem theorem6_min {f f' : ℝ → ℝ} {a d δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hderiv : ∀ x ∈ Ioo (a - δ₀) (a + δ₀), HasDerivAtPoint f x (f' x))
    (h2 : HasDerivAtPoint f' a d) (hmin : IsLocalMinPoint f univ a) : 0 ≤ d := by
  obtain ⟨r, hr, -, hr'⟩ := hmin
  have hm0 : 0 < min r δ₀ := lt_min hr hδ₀
  have hmr : min r δ₀ ≤ r := min_le_left _ _
  have hmδ : min r δ₀ ≤ δ₀ := min_le_right _ _
  -- `a` is an interior minimum, so `f'(a) = 0` by Theorem 1
  have hcrit : f' a = 0 :=
    Chapter11.theorem1_min (a := a - min r δ₀) (b := a + min r δ₀)
      ⟨by linarith, by linarith⟩
      (fun y hy => hr' y ⟨trivial, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
      (hderiv a ⟨by linarith, by linarith⟩)
  by_contra hneg
  obtain ⟨δ, hδ, hmax⟩ := theorem5_strict_max hδ₀ hderiv hcrit h2 (lt_of_not_ge hneg)
  have hs : 0 < min δ r := lt_min hδ hr
  have hsδ : min δ r ≤ δ := min_le_left _ _
  have hsr : min δ r ≤ r := min_le_right _ _
  have hdist : |a + min δ r / 2 - a| = min δ r / 2 := by
    rw [show a + min δ r / 2 - a = min δ r / 2 by ring, abs_of_pos (by linarith)]
  have h1 := hmax (a + min δ r / 2) (by rw [hdist]; linarith) (by rw [hdist]; linarith)
  have h2' := hr' (a + min δ r / 2) ⟨trivial, ⟨by linarith, by linarith⟩⟩
  linarith

/-- ... and at a local maximum, `f''(a) ≤ 0`. -/
theorem theorem6_max {f f' : ℝ → ℝ} {a d δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hderiv : ∀ x ∈ Ioo (a - δ₀) (a + δ₀), HasDerivAtPoint f x (f' x))
    (h2 : HasDerivAtPoint f' a d) (hmax : IsLocalMaxPoint f univ a) : d ≤ 0 := by
  have hmin : IsLocalMinPoint (fun t => -f t) univ a := by
    obtain ⟨r, hr, hmem, hr'⟩ := hmax
    exact ⟨r, hr, hmem, fun y hy => neg_le_neg (hr' y hy)⟩
  have := theorem6_min (f := fun t => -f t) (f' := fun t => -f' t) hδ₀
    (fun x hx => neg_deriv (hderiv x hx)) (neg_deriv h2) hmin
  linarith

/-! ## Theorem 7: a derivative with a limit takes that limit as its value -/

/-- **Theorem 7**: if `f` is continuous at `a`, differentiable near `a` (except
perhaps at `a`), and `lim_{x→a} f'(x) = L`, then `f'(a)` exists and equals `L`.
This supplies the "rigorous `ε`–`δ` argument" Spivak leaves to the reader. -/
theorem theorem7 {f f' : ℝ → ℝ} {a L δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hc : ContinuousAtPoint f a)
    (hderiv : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint f x (f' x))
    (hlim : ApproachesLimit f' a L) : HasDerivAtPoint f a L := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hl⟩ := hlim ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun h hh0 hh => ?_⟩
  rw [sub_zero] at hh0 hh
  have hh₀ : |h| < δ₀ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₁ : |h| < δ₁ := lt_of_lt_of_le hh (min_le_right _ _)
  have hne : h ≠ 0 := abs_pos.mp hh0
  show |(f (a + h) - f a) / h - L| < ε
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- `h < 0`: the Mean Value Theorem on `[a + h, a]` gives `α_h`
    rw [abs_of_neg hneg] at hh₀ hh₁
    have hsub : Icc (a + h) a ⊆ Ioo (a - δ₀) (a + δ₀) :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint : a ∉ Ioo (a + h) a := fun hm => lt_irrefl a hm.2
    obtain ⟨ξ, hξ, hfξ⟩ := Chapter11.theorem4 (by linarith)
      (contOn_of_near hc hderiv hsub) (derivOn_of_near hderiv hsub hint)
    have hq : (f (a + h) - f a) / h = f' ξ := by
      rw [hfξ, show a - (a + h) = -h by ring, div_neg, ← neg_div, neg_sub]
    rw [hq]
    refine hl ξ ?_ ?_
    · rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.2]
    · rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.1]
  · -- `h > 0`: the Mean Value Theorem on `[a, a + h]`
    rw [abs_of_pos hpos] at hh₀ hh₁
    have hsub : Icc a (a + h) ⊆ Ioo (a - δ₀) (a + δ₀) :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint : a ∉ Ioo a (a + h) := fun hm => lt_irrefl a hm.1
    obtain ⟨ξ, hξ, hfξ⟩ := Chapter11.theorem4 (by linarith)
      (contOn_of_near hc hderiv hsub) (derivOn_of_near hderiv hsub hint)
    have hq : (f (a + h) - f a) / h = f' ξ := by
      rw [hfξ, show a + h - a = h by ring]
    rw [hq]
    refine hl ξ ?_ ?_
    · rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.1]
    · rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2]

/-! ## Theorem 8: the Cauchy Mean Value Theorem -/

theorem theorem8 {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIcc f a b) (hgc : ContinuousOnIcc g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (g' x)) :
    ∃ x ∈ Ioo a b, (f b - f a) * g' x = (g b - g a) * f' x := by
  -- Spivak's `h(x) = f(x)[g(b) − g(a)] − g(x)[f(b) − f(a)]`, and Rolle
  have hc : ContinuousOnIcc (fun x => (g b - g a) * f x - (f b - f a) * g x) a b :=
    sub_continuousOnIcc
      (fun y hy => theorem1_mul (const_continuous (g b - g a) y) (hfc y hy))
      (fun y hy => theorem1_mul (const_continuous (f b - f a) y) (hgc y hy))
  have hd : ∀ x ∈ Ioo a b, HasDerivAtPoint
      (fun x => (g b - g a) * f x - (f b - f a) * g x) x
      ((fun x => (g b - g a) * f' x - (f b - f a) * g' x) x) := fun x hx =>
    sub_deriv (Chapter10.theorem5 _ (hfd x hx)) (Chapter10.theorem5 _ (hgd x hx))
  obtain ⟨x, hx, hx0⟩ := Chapter11.theorem3 hab hc hd
    (show (g b - g a) * f a - (f b - f a) * g a = (g b - g a) * f b - (f b - f a) * g b by ring)
  have hx0' : (g b - g a) * f' x - (f b - f a) * g' x = 0 := hx0
  exact ⟨x, hx, by linear_combination -hx0'⟩

/-- Taking `g(x) = x` recovers the Mean Value Theorem, as Spivak notes. -/
theorem theorem8_gives_mvt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIcc f a b) (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) := by
  obtain ⟨x, hx, h⟩ := theorem8 (g := fun x => x) (g' := fun _ => 1) hab hfc
    (fun y _ => id_continuous y) hfd (fun y _ => Chapter10.theorem2 y)
  have h' : (f b - f a) * 1 = (b - a) * f' x := h
  refine ⟨x, hx, ?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))]
  linear_combination -h'

/-! ## Theorem 9: l'Hôpital's Rule -/

/-- Spivak's device in the proof of l'Hôpital's Rule: redefine `f(a) = 0`. -/
noncomputable def redefineAt (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ := fun x => if x = a then 0 else f x

theorem redefineAt_self (f : ℝ → ℝ) (a : ℝ) : redefineAt f a a = 0 := by
  simp [redefineAt]

theorem redefineAt_of_ne (f : ℝ → ℝ) {a x : ℝ} (h : x ≠ a) : redefineAt f a x = f x := by
  simp [redefineAt, h]

/-- If `f → 0` at `a`, the redefined function is continuous at `a`. -/
theorem redefineAt_continuous {f : ℝ → ℝ} {a : ℝ} (hf : ApproachesLimit f a 0) :
    ContinuousAtPoint (redefineAt f a) a := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [redefineAt_self]
  by_cases hxa : x = a
  · rw [hxa, redefineAt_self, sub_zero, abs_zero]; exact hε
  · rw [redefineAt_of_ne f hxa]; exact hd x (abs_pos.mpr (sub_ne_zero.mpr hxa)) hx

/-- Changing `f` at `a` does not change its derivative anywhere else. -/
theorem redefineAt_deriv {f : ℝ → ℝ} {a x d : ℝ} (hx : 0 < |x - a|)
    (hf : HasDerivAtPoint f x d) : HasDerivAtPoint (redefineAt f a) x d := by
  refine Chapter05.problem11 hx (fun h hh0 hh => ?_) hf
  rw [sub_zero] at hh
  have hxa : x ≠ a := sub_ne_zero.mp (abs_pos.mp hx)
  have hxha : x + h ≠ a := by
    intro heq
    have : |x - a| = |h| := by rw [show x - a = -h by linarith, abs_neg]
    linarith
  show (f (x + h) - f x) / h = (redefineAt f a (x + h) - redefineAt f a x) / h
  rw [redefineAt_of_ne f hxha, redefineAt_of_ne f hxa]

/-- **Theorem 9 (l'Hôpital's Rule)**: if `f → 0` and `g → 0` at `a`, and
`f'/g'` has a limit at `a`, then so does `f/g`, and the limits agree.

The two "implicit assumptions" Spivak extracts from the hypothesis — that `f'`
and `g'` exist near `a`, and `g' ≠ 0` there — are stated explicitly, since the
quotient `f'/g'` of arbitrary functions carries no such information in Lean. -/
theorem theorem9 {f g f' g' : ℝ → ℝ} {a L δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesLimit f a 0) (hg0 : ApproachesLimit g a 0)
    (hfd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < |x - a| → |x - a| < δ₀ → g' x ≠ 0)
    (hlim : ApproachesLimit (fun x => f' x / g' x) a L) :
    ApproachesLimit (fun x => f x / g x) a L := by
  have hFc := redefineAt_continuous hf0
  have hGc := redefineAt_continuous hg0
  have hFd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint (redefineAt f a) x (f' x) :=
    fun x h1 h2 => redefineAt_deriv h1 (hfd x h1 h2)
  have hGd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint (redefineAt g a) x (g' x) :=
    fun x h1 h2 => redefineAt_deriv h1 (hgd x h1 h2)
  -- For `x` near `a`, the Cauchy Mean Value Theorem on the interval between `a`
  -- and `x` gives `α_x` strictly between them with `f(x)/g(x) = f'(α_x)/g'(α_x)`.
  have key : ∀ x, 0 < |x - a| → |x - a| < δ₀ →
      ∃ ξ, 0 < |ξ - a| ∧ |ξ - a| < |x - a| ∧ f x / g x = f' ξ / g' ξ := by
    intro x hx0 hx
    have hxa : x ≠ a := sub_ne_zero.mp (abs_pos.mp hx0)
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hx
      have hsub : Icc x a ⊆ Ioo (a - δ₀) (a + δ₀) :=
        fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hint : a ∉ Ioo x a := fun hm => lt_irrefl a hm.2
      have hFc' := contOn_of_near hFc hFd hsub
      have hGc' := contOn_of_near hGc hGd hsub
      have hFd' := derivOn_of_near hFd hsub hint
      have hGd' := derivOn_of_near hGd hsub hint
      -- `g(x) ≠ 0`, or Rolle's Theorem would give a zero of `g'`
      have hgx : g x ≠ 0 := by
        intro hgx0
        obtain ⟨η, hη, hη0⟩ := Chapter11.theorem3 hlt hGc' hGd'
          (by rw [redefineAt_of_ne g hxa, redefineAt_self, hgx0])
        exact hg' η (by rw [abs_of_neg (by linarith [hη.2])]; linarith [hη.2])
          (by rw [abs_of_neg (by linarith [hη.2])]; linarith [hη.1]) hη0
      obtain ⟨ξ, hξ, hC⟩ := Chapter11.theorem8 hlt hFc' hGc' hFd' hGd'
      rw [redefineAt_self, redefineAt_self, redefineAt_of_ne f hxa,
        redefineAt_of_ne g hxa] at hC
      have hξ0 : 0 < |ξ - a| := by rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.2]
      have hξδ : |ξ - a| < δ₀ := by rw [abs_of_neg (by linarith [hξ.2])]; linarith [hξ.1]
      refine ⟨ξ, hξ0, ?_, ?_⟩
      · rw [abs_of_neg (by linarith [hξ.2]), abs_of_neg (by linarith)]; linarith [hξ.1]
      · rw [div_eq_div_iff hgx (hg' ξ hξ0 hξδ)]
        linear_combination -hC
    · rw [abs_of_pos (by linarith)] at hx
      have hsub : Icc a x ⊆ Ioo (a - δ₀) (a + δ₀) :=
        fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hint : a ∉ Ioo a x := fun hm => lt_irrefl a hm.1
      have hFc' := contOn_of_near hFc hFd hsub
      have hGc' := contOn_of_near hGc hGd hsub
      have hFd' := derivOn_of_near hFd hsub hint
      have hGd' := derivOn_of_near hGd hsub hint
      have hgx : g x ≠ 0 := by
        intro hgx0
        obtain ⟨η, hη, hη0⟩ := Chapter11.theorem3 hgt hGc' hGd'
          (by rw [redefineAt_self, redefineAt_of_ne g hxa, hgx0])
        exact hg' η (by rw [abs_of_pos (by linarith [hη.1])]; linarith [hη.1])
          (by rw [abs_of_pos (by linarith [hη.1])]; linarith [hη.2]) hη0
      obtain ⟨ξ, hξ, hC⟩ := Chapter11.theorem8 hgt hFc' hGc' hFd' hGd'
      rw [redefineAt_self, redefineAt_self, redefineAt_of_ne f hxa,
        redefineAt_of_ne g hxa] at hC
      have hξ0 : 0 < |ξ - a| := by rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.1]
      have hξδ : |ξ - a| < δ₀ := by rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2]
      refine ⟨ξ, hξ0, ?_, ?_⟩
      · rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]; linarith [hξ.2]
      · rw [div_eq_div_iff hgx (hg' ξ hξ0 hξδ)]
        linear_combination hC
  intro ε hε
  obtain ⟨δ₁, hδ₁, hl⟩ := hlim ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx0 hx => ?_⟩
  obtain ⟨ξ, hξ0, hξx, hq⟩ := key x hx0 (lt_of_lt_of_le hx (min_le_left _ _))
  show |f x / g x - L| < ε
  rw [hq]
  exact hl ξ hξ0 (lt_trans hξx (lt_of_lt_of_le hx (min_le_right _ _)))

end Chapter11
end Spivak
