/-
# Spivak, *Calculus*, Chapter 11: Significance of the Derivative

The chapter that makes the derivative pay: interior extrema have vanishing
derivative (Theorems 1 and 2), Rolle's Theorem (Theorem 3), the Mean Value
Theorem (Theorem 4), and the three corollaries that finally let us deduce
properties of `f` from properties of `f'`.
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

end Chapter11
end Spivak
