/-
# Spivak, *Calculus*, Chapter 12: Inverse Functions

Theorem 1 (`f⁻¹` is a function exactly when `f` is one-one), Theorem 2 (a
continuous one-one function on an interval is increasing or decreasing),
Theorem 3 (its inverse is continuous), Theorems 4 and 5 (where the inverse is,
and is not, differentiable, and the formula `(f⁻¹)'(b) = 1/f'(f⁻¹(b))`), and the
derivative of `x^{1/n}`.

An inverse is represented by any `g` with `g (f x) = x` on the interval; the
theorems then say what such a `g` must be like.
-/
import SpivakCalculus.Chapter11Appendix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter12

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Chapter11 Chapter11.Appendix Set

/-! ## Theorem 1 -/

/-- Spivak's `f⁻¹`: the collection of pairs `(a, b)` for which `(b, a)` is in `f`. -/
def inverseRel (f : ℝ → ℝ) (a b : ℝ) : Prop := f b = a

/-- A collection of pairs is a function when no first coordinate has two partners. -/
def IsFunctionRel (R : ℝ → ℝ → Prop) : Prop := ∀ a b c, R a b → R a c → b = c

/-- **Theorem 1**: `f⁻¹` is a function if and only if `f` is one-one. -/
theorem theorem1 (f : ℝ → ℝ) : IsFunctionRel (inverseRel f) ↔ Function.Injective f := by
  constructor
  · intro h b c hbc
    exact h (f b) b c rfl hbc.symm
  · intro h a b c hb hc
    exact h (hb.trans hc.symm)

/-- Spivak's one-one function that is neither increasing nor decreasing:
the identity with `3` and `5` exchanged. -/
noncomputable def swap35 (x : ℝ) : ℝ := if x = 3 then 5 else if x = 5 then 3 else x

theorem swap35_injective : Function.Injective swap35 := by
  intro x y h
  unfold swap35 at h
  split_ifs at h <;> simp_all <;> linarith

theorem swap35_not_monotone : ¬ StrictMono swap35 ∧ ¬ StrictAnti swap35 := by
  constructor
  · intro h
    have := h (show (3:ℝ) < 4 by norm_num)
    norm_num [swap35] at this
  · intro h
    have := h (show (0:ℝ) < 1 by norm_num)
    norm_num [swap35] at this

/-! ## Theorem 2 -/

/-- Moving `a₀ < b₀` to `a₁ < b₁` along straight lines keeps them in order. -/
theorem path_lt {a₀ b₀ a₁ b₁ t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h0 : a₀ < b₀) (h1 : a₁ < b₁) :
    (1 - t) * a₀ + t * a₁ < (1 - t) * b₀ + t * b₁ := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.le), mul_pos h (sub_pos.mpr h1)]

theorem seg_mem' {I : Set ℝ} (hI : I.OrdConnected) {t p q : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : p ∈ I) (hq : q ∈ I) : (1 - t) * p + t * q ∈ I := by
  have := seg_mem hI hq hp ht.1 ht.2
  rwa [show t * q + (1 - t) * p = (1 - t) * p + t * q by ring] at this

/-- **Theorem 2**: a continuous one-one function on an interval is either
increasing or decreasing.  Spivak's proof: if `f(a₀) < f(b₀)`, slide `(a₀, b₀)`
to any other `(a₁, b₁)`; `f(y_t) − f(x_t)` never vanishes, so by the
Intermediate Value Theorem it keeps its sign. -/
theorem theorem2 {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint f x) (hinj : InjOn f I) :
    StrictMonoOn f I ∨ StrictAntiOn f I := by
  have hfc : ∀ x ∈ I, ContinuousAt f x := fun x hx => Bridge.to_continuousAt (hc x hx)
  by_cases hex : ∃ a₀ ∈ I, ∃ b₀ ∈ I, a₀ < b₀ ∧ f a₀ < f b₀
  · left
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀, hf₀⟩ := hex
    intro a₁ ha₁ b₁ hb₁ hab₁
    set φ : ℝ → ℝ := fun t => f ((1 - t) * b₀ + t * b₁) - f ((1 - t) * a₀ + t * a₁) with hφ
    have hne : ∀ t ∈ Icc (0:ℝ) 1, φ t ≠ 0 := by
      intro t ht h
      have hlt := path_lt ht hab₀ hab₁
      have := hinj (seg_mem' hI ht hb₀ hb₁) (seg_mem' hI ht ha₀ ha₁) (sub_eq_zero.mp h)
      linarith
    have hcφ : ∀ s, ContinuousAt (fun s => φ (clamp01 s)) s := fun s =>
      (continuousAt_comp_path hI hfc hb₀ hb₁ s).sub (continuousAt_comp_path hI hfc ha₀ ha₁ s)
    have e0 : φ 0 = f b₀ - f a₀ := by simp only [hφ]; norm_num
    have e1 : φ 1 = f b₁ - f a₁ := by simp only [hφ]; norm_num
    have h1 := pos_of_path hcφ hne (by rw [e0]; linarith)
    rw [e1] at h1
    linarith
  · right
    push_neg at hex
    intro a ha b hb hab
    exact lt_of_le_of_ne (hex a ha b hb hab) (fun h => ne_of_lt hab (hinj hb ha h).symm)

/-! ## Theorem 3 -/

/-- A continuous one-one function on an interval takes every value near `f(a)`
at points near `a` (the Intermediate Value Theorem, using Theorem 2 to know
which side is which). -/
theorem hits_nbhd {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint f x) (hinj : InjOn f I) {a ε : ℝ} (hε : 0 < ε)
    (hball : Icc (a - ε) (a + ε) ⊆ I) :
    ∃ δ > 0, ∀ y, |y - f a| < δ → ∃ t, |t - a| < ε ∧ f t = y := by
  have hcont : ContinuousOnIcc f (a - ε) (a + ε) := fun x hx => hc x (hball hx)
  have hl : a - ε ∈ I := hball ⟨le_rfl, by linarith⟩
  have hr : a + ε ∈ I := hball ⟨by linarith, le_rfl⟩
  have ha : a ∈ I := hball ⟨by linarith, by linarith⟩
  rcases theorem2 hI hc hinj with hmono | hanti
  · have h1 : f (a - ε) < f a := hmono hl ha (by linarith)
    have h2 : f a < f (a + ε) := hmono ha hr (by linarith)
    refine ⟨min (f a - f (a - ε)) (f (a + ε) - f a), lt_min (by linarith) (by linarith),
      fun y hy => ?_⟩
    have hy1 := abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))
    have hy2 := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))
    obtain ⟨t, ht, hft⟩ := Chapter07.theorem4 (by linarith) hcont ⟨by linarith, by linarith⟩
    exact ⟨t, abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩, hft⟩
  · have h1 : f a < f (a - ε) := hanti hl ha (by linarith)
    have h2 : f (a + ε) < f a := hanti ha hr (by linarith)
    refine ⟨min (f (a - ε) - f a) (f a - f (a + ε)), lt_min (by linarith) (by linarith),
      fun y hy => ?_⟩
    have hy1 := abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))
    have hy2 := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))
    obtain ⟨t, ht, hft⟩ := Chapter07.theorem5 (by linarith) hcont ⟨by linarith, by linarith⟩
    exact ⟨t, abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩, hft⟩

/-- **Theorem 3**: if `f` is continuous and one-one on an interval, then `f⁻¹` is
continuous (at every `f(a)` with `a` inside the interval). -/
theorem theorem3 {f g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint f x) (hinj : InjOn f I) (hgf : ∀ x ∈ I, g (f x) = x)
    {a η : ℝ} (hη : 0 < η) (hball : Icc (a - η) (a + η) ⊆ I) : ContinuousAtPoint g (f a) := by
  intro ε hε
  have hε' : 0 < min ε η := lt_min hε hη
  have hball' : Icc (a - min ε η) (a + min ε η) ⊆ I := fun x hx =>
    hball ⟨by linarith [hx.1, min_le_right ε η], by linarith [hx.2, min_le_right ε η]⟩
  obtain ⟨δ, hδ, hhit⟩ := hits_nbhd hI hc hinj hε' hball'
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hhit y hy
  have htI : t ∈ I := hball' ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
  rw [hgf t htI, hgf a (hball ⟨by linarith, by linarith⟩)]
  exact lt_of_lt_of_le ht (min_le_left _ _)

/-! ## Theorem 4 -/

/-- **Theorem 4**: if `f'(f⁻¹(b)) = 0`, then `f⁻¹` is not differentiable at `b`. -/
theorem theorem4 {f g : ℝ → ℝ} {b η : ℝ} (hη : 0 < η) (hfg : ∀ y, |y - b| < η → f (g y) = y)
    (hd : HasDerivAtPoint f (g b) 0) : ¬ DifferentiableAtPoint g b := by
  rintro ⟨e, he⟩
  have hc := Chapter10.theorem9 he hd
  -- but `f ∘ g` is the identity near `b`, whose derivative is `1`
  have hid : HasDerivAtPoint (f ∘ g) b 1 := by
    refine Chapter05.problem11 hη (fun h _ hh => ?_) (Chapter10.theorem2 b)
    rw [sub_zero] at hh
    show ((b + h) - b) / h = (f (g (b + h)) - f (g b)) / h
    rw [hfg (b + h) (by rwa [add_sub_cancel_left]), hfg b (by rw [sub_self, abs_zero]; exact hη)]
  have := deriv_unique hc hid
  simp at this

/-- Spivak's example: the cube root is not differentiable at `0`. -/
theorem theorem4_example {g : ℝ → ℝ} (hg : ∀ y, g y ^ 3 = y) : ¬ DifferentiableAtPoint g 0 := by
  have hg0 : g 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp (hg 0)
  refine theorem4 (f := fun x => x ^ 3) one_pos (fun y _ => hg y) ?_
  rw [hg0]
  simpa using hasDeriv_cube 0

/-! ## Theorem 5 -/

/-- **Theorem 5**, in the form its proof uses: if `g` inverts `f` near `b = f(a)`,
`g` is continuous at `b`, and `f'(a) ≠ 0`, then `g'(b) = 1/f'(a)`. -/
theorem theorem5 {f g : ℝ → ℝ} {a b d η : ℝ} (hη : 0 < η)
    (hfg : ∀ y, |y - b| < η → f (g y) = y) (hgb : g b = a) (hgc : ContinuousAtPoint g b)
    (hd : HasDerivAtPoint f a d) (hd0 : d ≠ 0) : HasDerivAtPoint g b (1 / d) := by
  have hfa : f a = b := by rw [← hgb]; exact hfg b (by rw [sub_self, abs_zero]; exact hη)
  -- `k/(f(a+k) − f(a)) → 1/d` as `k → 0`
  have hinv : ApproachesLimit (fun k => k / (f (a + k) - f a)) 0 (1 / d) := by
    refine Chapter05.problem11 one_pos (fun k _ _ => ?_) (Chapter05.theorem2_inv hd hd0)
    show 1 / ((f (a + k) - f a) / k) = k / (f (a + k) - f a)
    rw [one_div_div]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hq⟩ := hinv ε hε
  obtain ⟨δ₂, hδ₂, hgδ⟩ := hgc δ₁ hδ₁
  refine ⟨min δ₂ η, lt_min hδ₂ hη, fun h hh0 hh => ?_⟩
  rw [sub_zero] at hh0 hh
  have hhη : |b + h - b| < η := by
    rw [add_sub_cancel_left]; exact lt_of_lt_of_le hh (min_le_right _ _)
  -- write `b + h = f(a + k)` with `k = g(b + h) − a`
  have hfk : f (a + (g (b + h) - a)) = b + h := by
    rw [show a + (g (b + h) - a) = g (b + h) by ring, hfg (b + h) hhη]
  have hk0 : g (b + h) - a ≠ 0 := by
    intro h0
    rw [h0, add_zero, hfa] at hfk
    exact (abs_pos.mp hh0) (by linarith)
  have hkδ : |g (b + h) - a| < δ₁ := by
    have := hgδ (b + h) (by rw [add_sub_cancel_left]; exact lt_of_lt_of_le hh (min_le_left _ _))
    rwa [hgb] at this
  have hk : |(g (b + h) - a) / (f (a + (g (b + h) - a)) - f a) - 1 / d| < ε :=
    hq _ (by rw [sub_zero]; exact abs_pos.mpr hk0) (by rwa [sub_zero])
  rw [hfk, hfa, add_sub_cancel_left] at hk
  show |(g (b + h) - g b) / h - 1 / d| < ε
  rwa [hgb]

/-- **Theorem 5**, as Spivak states it: for `f` continuous and one-one on an
interval and differentiable at an interior point `a` with `f'(a) ≠ 0`, the
inverse is differentiable at `f(a)` with derivative `1/f'(a)`. -/
theorem theorem5' {f g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ∀ x ∈ I, ContinuousAtPoint f x) (hinj : InjOn f I) (hgf : ∀ x ∈ I, g (f x) = x)
    {a η d : ℝ} (hη : 0 < η) (hball : Icc (a - η) (a + η) ⊆ I)
    (hd : HasDerivAtPoint f a d) (hd0 : d ≠ 0) : HasDerivAtPoint g (f a) (1 / d) := by
  obtain ⟨δ, hδ, hhit⟩ := hits_nbhd hI hc hinj hη hball
  refine theorem5 hδ (fun y hy => ?_) (hgf a (hball ⟨by linarith, by linarith⟩))
    (theorem3 hI hc hinj hgf hη hball) hd hd0
  obtain ⟨t, ht, rfl⟩ := hhit y hy
  rw [hgf t (hball ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩)]

/-! ## The derivative of `x^{1/n}` -/

/-- By Theorem 5, `(x^{1/n})' = (1/n) x^{1/n − 1}` for `x > 0`. -/
theorem root_deriv {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAtPoint (fun x => x ^ ((n:ℝ)⁻¹)) x ((n:ℝ)⁻¹ * x ^ ((n:ℝ)⁻¹ - 1)) := by
  set r := x ^ ((n:ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx _
  have hrn : r ^ n = x := Real.rpow_inv_natCast_pow hx.le hn
  have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : HasDerivAtPoint (fun x => x ^ ((n:ℝ)⁻¹)) (r ^ n) (1 / (n * r ^ (n - 1))) :=
    theorem5' (f := fun y => y ^ n) (I := Ioi 0) ordConnected_Ioi
      (fun y _ => pow_continuous y n)
      (fun u hu v hv h => (pow_left_inj₀ (le_of_lt hu) (le_of_lt hv) hn).mp h)
      (fun y hy => Real.pow_rpow_inv_natCast (le_of_lt hy) hn) (a := r) (η := r / 2)
      (by positivity) (fun y hy => show 0 < y by linarith [hy.1]) (Chapter10.theorem6 r n)
      (mul_ne_zero hnR (pow_ne_zero _ hr0.ne'))
  rw [hrn] at h
  convert h using 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Real.rpow_sub_one hx.ne', ← hr, ← hrn, Nat.succ_sub_one, pow_succ]
  field_simp

end Chapter12
end Spivak
