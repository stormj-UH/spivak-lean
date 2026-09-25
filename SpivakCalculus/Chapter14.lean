/-
# Spivak, *Calculus*, Chapter 14: The Fundamental Theorem of Calculus

Integrals are the Darboux integrals of Chapter 13 and derivatives are Spivak's
`HasDerivAtPoint`.  Both of Spivak's arguments rest on the same estimate: if
`Φ(y) - Φ(x)` lies between `m(y - x)` and `M(y - x)` whenever `m ≤ f ≤ M` on
`[x, y]`, then `Φ'(c) = f(c)` at every point where `f` is continuous
(`deriv_of_bounds`).  It gives Theorem 1 for `F(x) = ∫ₐˣ f`, and, applied to the
lower and upper integrals, Spivak's second proof that continuous functions are
integrable.
-/
import SpivakCalculus.Chapter13Problems
import SpivakCalculus.Chapter11Problems
import SpivakCalculus.Chapter10Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter14

open Set Chapter05 Chapter06 Chapter09 Chapter13

/-! ## The basic estimate -/

/-- If `Φ(y) - Φ(x)` is bounded by the bounds of `f` on `[x, y]`, the difference
quotients of `Φ` at `c` approach `f(c)` from within `[a, b]` when `f` is
continuous at `c`. -/
theorem quotient_estimate {Φ f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Icc a b) (hcont : ContinuousAtPoint f c)
    (hb : ∀ x y m M, a ≤ x → x < y → y ≤ b → (∀ t ∈ Icc x y, m ≤ f t ∧ f t ≤ M) →
      m * (y - x) ≤ Φ y - Φ x ∧ Φ y - Φ x ≤ M * (y - x)) :
    ∀ ε > 0, ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ → c + h ∈ Icc a b →
      |(Φ (c + h) - Φ c) / h - f c| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hcont (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun h hh0 hhδ hch => ?_⟩
  have hnear : ∀ t, |t - c| ≤ |h| → f c - ε / 2 ≤ f t ∧ f t ≤ f c + ε / 2 := fun t ht => by
    have := hd t (lt_of_le_of_lt ht hhδ)
    rw [abs_lt] at this; constructor <;> linarith
  have key : |(Φ (c + h) - Φ c) - f c * h| ≤ ε / 2 * |h| := by
    rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · have hb' := hb (c + h) c (f c - ε / 2) (f c + ε / 2) hch.1 (by linarith) hc.2
        (fun t ht => hnear t (by
          rw [abs_of_neg hneg, abs_le]; constructor <;> linarith [ht.1, ht.2]))
      rw [abs_of_neg hneg, abs_le]
      constructor <;> nlinarith [hb'.1, hb'.2]
    · have hb' := hb c (c + h) (f c - ε / 2) (f c + ε / 2) hc.1 (by linarith) hch.2
        (fun t ht => hnear t (by
          rw [abs_of_pos hpos, abs_le]; constructor <;> linarith [ht.1, ht.2]))
      rw [abs_of_pos hpos, abs_le]
      constructor <;> nlinarith [hb'.1, hb'.2]
  have hpos : 0 < |h| := abs_pos.mpr hh0
  have e : (Φ (c + h) - Φ c) / h - f c = ((Φ (c + h) - Φ c) - f c * h) / h := by
    field_simp
  rw [e, abs_div, div_lt_iff₀ hpos]
  nlinarith

/-- At interior points the estimate gives a (two-sided) derivative. -/
theorem deriv_of_bounds {Φ f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Ioo a b) (hcont : ContinuousAtPoint f c)
    (hb : ∀ x y m M, a ≤ x → x < y → y ≤ b → (∀ t ∈ Icc x y, m ≤ f t ∧ f t ≤ M) →
      m * (y - x) ≤ Φ y - Φ x ∧ Φ y - Φ x ≤ M * (y - x)) :
    HasDerivAtPoint Φ c (f c) := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := quotient_estimate ⟨hc.1.le, hc.2.le⟩ hcont hb ε hε
  refine ⟨min δ (min (c - a) (b - c)), lt_min hδ (lt_min (by linarith [hc.1]) (by linarith [hc.2])),
    fun h h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
  have h3 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h4 := lt_of_lt_of_le h2 (min_le_right _ _)
  rw [abs_lt] at h3 h4
  exact hq h (abs_pos.mp h0) (lt_of_lt_of_le h1 (min_le_left _ _))
    ⟨by linarith, by linarith⟩

/-! ## Theorem 1: the First Fundamental Theorem -/

/-- `F(y) - F(x) = ∫ₓʸ f` satisfies the bounds of Theorem 13-7. -/
theorem integral_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : Integrable f a b) :
    ∀ x y m M, a ≤ x → x < y → y ≤ b → (∀ t ∈ Icc x y, m ≤ f t ∧ f t ≤ M) →
      m * (y - x) ≤ integral f a y - integral f a x ∧ integral f a y - integral f a x ≤ M * (y - x) := by
  intro x y m M hx hxy hy hmM
  rw [integral_sub_integral hf hx hxy hy]
  exact theorem7 hxy (integrable_sub hf hx hxy hy) (fun t ht => (hmM t ht).1)
    (fun t ht => (hmM t ht).2)

/-- **Theorem 1 (the First Fundamental Theorem of Calculus).** If `f` is integrable on
`[a, b]` and continuous at `c ∈ (a, b)`, then `F(x) = ∫ₐˣ f` is differentiable at `c`
and `F'(c) = f(c)`. -/
theorem theorem1 {f : ℝ → ℝ} {a b c : ℝ} (hf : Integrable f a b) (hc : c ∈ Ioo a b)
    (hcont : ContinuousAtPoint f c) : HasDerivAtPoint (fun x => integral f a x) c (f c) :=
  deriv_of_bounds hc hcont (integral_bounds hf)

/-- Theorem 1 at the endpoints: the right-hand derivative at `a`… -/
theorem theorem1_left_end {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hcont : ContinuousAtPoint f a) :
    ApproachesAbove (fun h => (integral f a (a + h) - integral f a a) / h) 0 (f a) := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := quotient_estimate ⟨le_rfl, hab.le⟩ hcont (integral_bounds hf) ε hε
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun h h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  exact hq h h0.ne' (by rw [abs_of_pos h0]; exact lt_of_lt_of_le h1 (min_le_left _ _))
    ⟨by linarith, by linarith [lt_of_lt_of_le h1 (min_le_right _ _)]⟩

/-- … and the left-hand derivative at `b`. -/
theorem theorem1_right_end {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hcont : ContinuousAtPoint f b) :
    ApproachesBelow (fun h => (integral f a (b + h) - integral f a b) / h) 0 (f b) := by
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := quotient_estimate ⟨hab.le, le_rfl⟩ hcont (integral_bounds hf) ε hε
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun h h0 h1 => ?_⟩
  rw [zero_sub] at h0 h1
  exact hq h (by linarith) (by rw [abs_of_neg (by linarith)]; exact lt_of_lt_of_le h1 (min_le_left _ _))
    ⟨by linarith [lt_of_lt_of_le h1 (min_le_right _ _)], by linarith⟩

/-- Varying the lower limit: `G(x) = ∫ₓᵇ f` has `G'(c) = -f(c)`. -/
theorem theorem1_lower {f : ℝ → ℝ} {a b c : ℝ} (hf : Integrable f a b) (hc : c ∈ Ioo a b)
    (hcont : ContinuousAtPoint f c) : HasDerivAtPoint (fun x => integral f x b) c (-f c) := by
  have hF := theorem1 hf hc hcont
  have h := Chapter10.sub_deriv (Chapter10.theorem1 (integral f a b) c) hF
  rw [zero_sub] at h
  refine problem21_b (δ := min (c - a) (b - c)) (lt_min (by linarith [hc.1]) (by linarith [hc.2]))
    (fun x hx => ?_) h
  have h1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := lt_of_lt_of_le hx (min_le_right _ _)
  rw [abs_lt] at h1 h2
  have := (theorem4_restrict (show a < x by linarith) (show x < b by linarith) hf).2.2
  show integral f a b - integral f a x = integral f x b
  linarith

/-- Composition with the Chain Rule: `d/dx ∫ₐ^{C(x)} f = f(C(x)) · C'(x)`. -/
theorem chain_upper {f C : ℝ → ℝ} {a b x dC : ℝ} (hf : Integrable f a b) (hCx : C x ∈ Ioo a b)
    (hcont : ContinuousAtPoint f (C x)) (hC : HasDerivAtPoint C x dC) :
    HasDerivAtPoint (fun x => integral f a (C x)) x (f (C x) * dC) :=
  Chapter10.theorem9 hC (theorem1 hf hCx hcont)

/-- … and `d/dx ∫_{C(x)}^b f = -f(C(x)) · C'(x)`. -/
theorem chain_lower {f C : ℝ → ℝ} {a b x dC : ℝ} (hf : Integrable f a b) (hCx : C x ∈ Ioo a b)
    (hcont : ContinuousAtPoint f (C x)) (hC : HasDerivAtPoint C x dC) :
    HasDerivAtPoint (fun x => integral f (C x) b) x (-f (C x) * dC) :=
  Chapter10.theorem9 hC (theorem1_lower hf hCx hcont)

/-! ## Theorem 2: the Second Fundamental Theorem -/

/-- **Theorem 2 (the Second Fundamental Theorem of Calculus).** If `f` is integrable on
`[a, b]` and `f = g'` there, then `∫ₐᵇ f = g(b) - g(a)`. -/
theorem theorem2 {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (f x)) : integral f a b = g b - g a := by
  symm
  apply integral_unique hf hab
  intro P hP
  have htel := chainSum_telescope g (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
    (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  -- the Mean Value Theorem on each `[tᵢ₋₁, tᵢ]`
  have hmvt : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ ξ ∈ Icc x y, g y - g x = f ξ * (y - x) :=
    fun x y hx hxy hy => by
      obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_of_deriv_Icc hxy
        (fun t ht => hg t ⟨hx.trans ht.1, ht.2.trans hy⟩)
      exact ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, h⟩
  constructor
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := hmvt x y hx hxy hy
    rw [h]
    exact mul_le_mul_of_nonneg_right (infOn_le hf.1 hx hy hξ) (by linarith)
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := hmvt x y hx hxy hy
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_supOn hf.1 hx hy hξ) (by linarith)

/-- **Corollary to Theorem 1.** If `f` is continuous on `[a, b]` and `f = g'`, then
`∫ₐᵇ f = g(b) - g(a)`. -/
theorem corollary {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hg : ∀ x ∈ Icc a b, HasDerivAtPoint g x (f x)) : integral f a b = g b - g a :=
  theorem2 hab (Chapter13.theorem3 hab hc) hg

/-! ## The examples of the text -/

/-- `∫ₐᵇ xⁿ dx = (bⁿ⁺¹ - aⁿ⁺¹)/(n + 1)`, now for all `a < b`. -/
theorem integral_pow (n : ℕ) {a b : ℝ} (hab : a < b) :
    integral (fun x => x ^ n) a b = b ^ (n + 1) / (n + 1) - a ^ (n + 1) / (n + 1) := by
  apply corollary hab (Chapter07.contOn_of_cont (continuous_pow n) a b)
  intro x _
  have h := Chapter10.theorem5 (1 / (n + 1 : ℝ)) (Chapter10.theorem6 x (n + 1))
  have e : (fun y : ℝ => 1 / (n + 1 : ℝ) * y ^ (n + 1)) = fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1) := by
    funext y; ring
  rw [e] at h
  convert h using 1
  push_cast
  field_simp

/-- `∫ₐᵇ x⁻ⁿ dx = (b⁻ⁿ⁺¹ - a⁻ⁿ⁺¹)/(-n + 1)` when `n ≠ 1` and `0 ∉ [a, b]`. -/
theorem integral_zpow {n : ℕ} (hn : n ≠ 1) {a b : ℝ} (hab : a < b) (h0 : (0:ℝ) ∉ Icc a b) :
    integral (fun x => x ^ (-(n : ℤ))) a b =
      b ^ (-(n : ℤ) + 1) / (-(n : ℝ) + 1) - a ^ (-(n : ℤ) + 1) / (-(n : ℝ) + 1) := by
  have hne : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have hn' : (-(n : ℝ) + 1) ≠ 0 := by
    intro h
    have : (n : ℝ) = 1 := by linarith
    exact hn (by exact_mod_cast this)
  apply corollary hab (fun x hx => Bridge.of_continuousAt
    (continuousAt_zpow₀ _ _ (Or.inl (hne x hx))))
  intro x hx
  have h := Chapter10.theorem5 (1 / (-(n : ℝ) + 1)) (Chapter10.hasDeriv_zpow (hne x hx) (-(n : ℤ) + 1))
  have e : (fun y => 1 / (-(n : ℝ) + 1) * y ^ (-(n : ℤ) + 1)) =
      fun y => y ^ (-(n : ℤ) + 1) / (-(n : ℝ) + 1) := by funext y; ring
  rw [e] at h
  convert h using 1
  push_cast
  rw [show -(n : ℤ) + 1 - 1 = -(n : ℤ) by ring]
  field_simp

/-- The area between `x²` and `x³` on `[0, 1]` is `1/12`. -/
theorem area_sq_cube :
    integral (fun x => x ^ 2 - x ^ 3) 0 1 = 1 / 12 := by
  have h2 := Chapter13.integral_pow 2 le_rfl one_pos
  have h3 := Chapter13.integral_pow 3 le_rfl one_pos
  rw [integral_sub_fun one_pos h2.1 h3.1, h2.2, h3.2]
  norm_num

/-- The area bounded by `x³` on `[a, b]` with `a < 0 < b` is `a⁴/4 + b⁴/4`, not `∫ₐᵇ x³`. -/
theorem area_cube {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    -integral (fun x => x ^ 3) a 0 + integral (fun x => x ^ 3) 0 b = a ^ 4 / 4 + b ^ 4 / 4 := by
  rw [integral_pow 3 ha, integral_pow 3 hb]
  norm_num

/-! ## Lower and upper integrals, and a second proof of Theorem 13-3 -/

/-- The lower integral `𝐋∫ₐᵇ f = sup L(f, P)`. -/
noncomputable def lowerInt (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (lowerSums f a b)

/-- The upper integral `𝐔∫ₐᵇ f = inf U(f, P)`. -/
noncomputable def upperInt (f : ℝ → ℝ) (a b : ℝ) : ℝ := sInf (upperSums f a b)

section LowerUpper
variable {f : ℝ → ℝ} {a b c : ℝ}

/-- Joining partitions of `[a, c]` and `[c, b]` adds the sums. -/
theorem sums_union {P₁ P₂ : Finset ℝ} (hP₁ : IsPartition P₁ a c) (hP₂ : IsPartition P₂ c b) :
    IsPartition (P₁ ∪ P₂) a b ∧
      lowerSum f (P₁ ∪ P₂) = lowerSum f P₁ + lowerSum f P₂ ∧
      upperSum f (P₁ ∪ P₂) = upperSum f P₁ + upperSum f P₂ := by
  have hac : a ≤ c := (hP₁.sub a hP₁.left).2
  have hcb : c ≤ b := (hP₂.sub b hP₂.right).1
  have hP : IsPartition (P₁ ∪ P₂) a b :=
    ⟨Finset.mem_union_left _ hP₁.left, Finset.mem_union_right _ hP₂.right, fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨(hP₁.sub x h).1, (hP₁.sub x h).2.trans hcb⟩
      · exact ⟨hac.trans (hP₂.sub x h).1, (hP₂.sub x h).2⟩⟩
  have hc : c ∈ P₁ ∪ P₂ := Finset.mem_union_left _ hP₁.right
  have e1 : (P₁ ∪ P₂).filter (· ≤ c) = P₁ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxc⟩
      · exact h
      · rw [le_antisymm hxc (hP₂.sub x h).1]; exact hP₁.right
    · intro h; exact ⟨Or.inl h, (hP₁.sub x h).2⟩
  have e2 : (P₁ ∪ P₂).filter (c ≤ ·) = P₂ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxc⟩
      · rw [le_antisymm (hP₁.sub x h).2 hxc]; exact hP₂.left
      · exact h
    · intro h; exact ⟨Or.inr h, (hP₂.sub x h).1⟩
  refine ⟨hP, ?_, ?_⟩
  · unfold lowerSum; rw [chainSum_split_partition _ hc, e1, e2]
  · unfold upperSum; rw [chainSum_split_partition _ hc, e1, e2]

theorem lowerInt_self (a : ℝ) : lowerInt f a a = 0 ∧ upperInt f a a = 0 := by
  have hsum : ∀ P, IsPartition P a a → lowerSum f P = 0 ∧ upperSum f P = 0 := by
    intro P hP
    have hPa : P = {a} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hP.left, fun x hx => le_antisymm (hP.sub x hx).2 (hP.sub x hx).1⟩
    have : pts P = [a] := pts_eq_of (by simp) (by rw [hPa]; rfl)
    unfold lowerSum upperSum; rw [this]; simp
  have hL : lowerSums f a a = {0} := by
    ext s; simp only [lowerSums, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩; exact (hsum P hP).1
    · rintro rfl; exact ⟨{a}, by simpa using isPartition_pair (le_refl a), (hsum _ (by
        simpa using isPartition_pair (le_refl a))).1.symm⟩
  have hU : upperSums f a a = {0} := by
    ext s; simp only [upperSums, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩; exact (hsum P hP).2
    · rintro rfl; exact ⟨{a}, by simpa using isPartition_pair (le_refl a), (hsum _ (by
        simpa using isPartition_pair (le_refl a))).2.symm⟩
  simp [lowerInt, upperInt, hL, hU]

/-- `𝐋∫ₐᵇ f = 𝐋∫ₐᶜ f + 𝐋∫ᶜᵇ f` and likewise for upper integrals. -/
theorem lowerInt_add (h : BddOn f a b) (hac : a < c) (hcb : c < b) :
    lowerInt f a b = lowerInt f a c + lowerInt f c b ∧
      upperInt f a b = upperInt f a c + upperInt f c b := by
  have h1 := bddOn_mono h le_rfl hcb.le
  have h2 := bddOn_mono h hac.le le_rfl
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  constructor
  · apply le_antisymm
    · apply csSup_le (lowerSums_nonempty (hac.trans hcb).le)
      rintro _ ⟨P, hP, rfl⟩
      have hQ := isPartition_insert hP hcI
      have hin := Finset.mem_insert_self c P
      have := (lemma_refine h hP hQ (Finset.subset_insert c P)).1
      have hs : lowerSum f (insert c P) = lowerSum f ((insert c P).filter (· ≤ c)) +
          lowerSum f ((insert c P).filter (c ≤ ·)) := chainSum_split_partition _ hin
      have := lower_le_sSup h1 hac.le (isPartition_filter_le hQ hin)
      have := lower_le_sSup h2 hcb.le (isPartition_filter_ge hQ hin)
      unfold lowerInt; linarith
    · have key : ∀ s₁ ∈ lowerSums f a c, ∀ s₂ ∈ lowerSums f c b, s₁ + s₂ ≤ lowerInt f a b := by
        rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩
        obtain ⟨hP, hl, -⟩ := sums_union (f := f) hP₁ hP₂
        rw [← hl]; exact lower_le_sSup h (hac.trans hcb).le hP
      have : ∀ s₁ ∈ lowerSums f a c, lowerInt f c b ≤ lowerInt f a b - s₁ := fun s₁ hs₁ =>
        csSup_le (lowerSums_nonempty hcb.le) fun s₂ hs₂ => by linarith [key s₁ hs₁ s₂ hs₂]
      have : lowerInt f a c ≤ lowerInt f a b - lowerInt f c b :=
        csSup_le (lowerSums_nonempty hac.le) fun s₁ hs₁ => by linarith [this s₁ hs₁]
      linarith
  · apply le_antisymm
    · have key : ∀ s₁ ∈ upperSums f a c, ∀ s₂ ∈ upperSums f c b, upperInt f a b ≤ s₁ + s₂ := by
        rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩
        obtain ⟨hP, -, hu⟩ := sums_union (f := f) hP₁ hP₂
        rw [← hu]; exact sInf_le_upper h (hac.trans hcb).le hP
      have : ∀ s₁ ∈ upperSums f a c, upperInt f a b - s₁ ≤ upperInt f c b := fun s₁ hs₁ =>
        le_csInf (upperSums_nonempty hcb.le) fun s₂ hs₂ => by linarith [key s₁ hs₁ s₂ hs₂]
      have : upperInt f a b - upperInt f c b ≤ upperInt f a c :=
        le_csInf (upperSums_nonempty hac.le) fun s₁ hs₁ => by linarith [this s₁ hs₁]
      linarith
    · apply le_csInf (upperSums_nonempty (hac.trans hcb).le)
      rintro _ ⟨P, hP, rfl⟩
      have hQ := isPartition_insert hP hcI
      have hin := Finset.mem_insert_self c P
      have := (lemma_refine h hP hQ (Finset.subset_insert c P)).2
      have hs : upperSum f (insert c P) = upperSum f ((insert c P).filter (· ≤ c)) +
          upperSum f ((insert c P).filter (c ≤ ·)) := chainSum_split_partition _ hin
      have := sInf_le_upper h1 hac.le (isPartition_filter_le hQ hin)
      have := sInf_le_upper h2 hcb.le (isPartition_filter_ge hQ hin)
      unfold upperInt; linarith

/-- `m(b - a) ≤ 𝐋∫ₐᵇ f ≤ 𝐔∫ₐᵇ f ≤ M(b - a)`. -/
theorem lowerInt_bounds {m M : ℝ} (hab : a < b) (hm : ∀ x ∈ Icc a b, m ≤ f x)
    (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b - a) ≤ lowerInt f a b ∧ lowerInt f a b ≤ upperInt f a b ∧
      upperInt f a b ≤ M * (b - a) := by
  have hbdd : BddOn f a b := ⟨max |m| |M|, fun x hx => abs_le.mpr
    ⟨by linarith [hm x hx, neg_abs_le m, le_max_left |m| |M|],
     by linarith [hM x hx, le_abs_self M, le_max_right |m| |M|]⟩⟩
  have hP := isPartition_pair hab.le
  refine ⟨le_trans ?_ (lower_le_sSup hbdd hab.le hP), sSup_le_sInf hbdd hab.le,
    le_trans (sInf_le_upper hbdd hab.le hP) ?_⟩
  · unfold lowerSum
    rw [← chainSum_width hP m]
    exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (le_infOn hxy.le fun z hz => hm z ⟨hx.trans hz.1, hz.2.trans hy⟩) (by linarith))
      _ (pts_pairwise _) (pts_sub hP)
  · unfold upperSum
    rw [← chainSum_width hP M]
    exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (supOn_le hxy.le fun z hz => hM z ⟨hx.trans hz.1, hz.2.trans hy⟩) (by linarith))
      _ (pts_pairwise _) (pts_sub hP)

/-- `𝐋(y) - 𝐋(x) = 𝐋∫ₓʸ f` for `𝐋(x) = 𝐋∫ₐˣ f`, and likewise for `𝐔`. -/
theorem lowerInt_sub (h : BddOn f a b) {x y : ℝ} (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) :
    lowerInt f a y - lowerInt f a x = lowerInt f x y ∧
      upperInt f a y - upperInt f a x = upperInt f x y := by
  rcases hx.lt_or_eq with hax | hax
  · obtain ⟨h1, h2⟩ := lowerInt_add (bddOn_mono h le_rfl hy) hax hxy
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := lowerInt_self (f := f) a
    rw [← hax, h1, h2]; simp

/-- **Theorem 13-3, second proof.** A function continuous on `[a, b]` is integrable:
`𝐋(x) = 𝐋∫ₐˣ f` and `𝐔(x) = 𝐔∫ₐˣ f` both have derivative `f`, so they differ by a
constant, which is `𝐔(a) - 𝐋(a) = 0`. -/
theorem theorem13_3' (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b) : Integrable f a b := by
  have hbdd := bddOn_of_cont hab.le hc
  obtain ⟨K, hK⟩ := hbdd
  -- the bounds that drive `deriv_of_bounds`
  have hbL : ∀ x y m M, a ≤ x → x < y → y ≤ b → (∀ t ∈ Icc x y, m ≤ f t ∧ f t ≤ M) →
      m * (y - x) ≤ lowerInt f a y - lowerInt f a x ∧ lowerInt f a y - lowerInt f a x ≤ M * (y - x) :=
    fun x y m M hx hxy hy hmM => by
      rw [(lowerInt_sub ⟨K, hK⟩ hx hxy hy).1]
      have := lowerInt_bounds hxy (fun t ht => (hmM t ht).1) (fun t ht => (hmM t ht).2)
      exact ⟨this.1, this.2.1.trans this.2.2⟩
  have hbU : ∀ x y m M, a ≤ x → x < y → y ≤ b → (∀ t ∈ Icc x y, m ≤ f t ∧ f t ≤ M) →
      m * (y - x) ≤ upperInt f a y - upperInt f a x ∧ upperInt f a y - upperInt f a x ≤ M * (y - x) :=
    fun x y m M hx hxy hy hmM => by
      rw [(lowerInt_sub ⟨K, hK⟩ hx hxy hy).2]
      have := lowerInt_bounds hxy (fun t ht => (hmM t ht).1) (fun t ht => (hmM t ht).2)
      exact ⟨this.1.trans this.2.1, this.2.2⟩
  set D := fun x => upperInt f a (max a (min x b)) - lowerInt f a (max a (min x b)) with hD
  -- `D` is continuous on `[a, b]` (the integrals are Lipschitz) …
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |(upperInt f a y - lowerInt f a y) - (upperInt f a x - lowerInt f a x)| ≤ 2 * K * |y - x| := by
    have one : ∀ x y, a ≤ x → x < y → y ≤ b →
        |(upperInt f a y - lowerInt f a y) - (upperInt f a x - lowerInt f a x)| ≤ 2 * K * (y - x) :=
      fun x y hx hxy hy => by
        have bd : ∀ t ∈ Icc x y, -K ≤ f t ∧ f t ≤ K := fun t ht => by
          have := hK t ⟨hx.trans ht.1, ht.2.trans hy⟩
          exact ⟨by linarith [neg_abs_le (f t)], (le_abs_self _).trans this⟩
        have l := hbL x y (-K) K hx hxy hy bd
        have u := hbU x y (-K) K hx hxy hy bd
        rw [abs_le]; constructor <;> nlinarith [l.1, l.2, u.1, u.2]
    intro x hx y hy
    rcases lt_trichotomy x y with h | rfl | h
    · rw [abs_of_pos (sub_pos.mpr h)]; exact one x y hx.1 h hy.2
    · simp
    · rw [abs_sub_comm, abs_of_neg (sub_neg.mpr h), neg_sub]; exact one y x hy.1 h hx.2
  have hcontD : Chapter07.ContinuousOnIcc D a b := by
    apply clamp_continuous (F := fun y => upperInt f a y - lowerInt f a y) hab.le
    intro c hc' ε hε
    refine ⟨ε / (2 * K + 1), by
      have : 0 ≤ K := (abs_nonneg _).trans (hK a ⟨le_rfl, hab.le⟩)
      positivity, fun x hx hxc => ?_⟩
    have : 0 ≤ K := (abs_nonneg _).trans (hK a ⟨le_rfl, hab.le⟩)
    calc _ ≤ 2 * K * |x - c| := hlip c hc' x hx
      _ ≤ 2 * K * (ε / (2 * K + 1)) := by gcongr
      _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  -- … with derivative `0` on `(a, b)`
  have hderivD : ∀ x ∈ Ioo a b, HasDerivAtPoint D x 0 := by
    intro x hx
    have hL := deriv_of_bounds hx (hc x ⟨hx.1.le, hx.2.le⟩) hbL
    have hU := deriv_of_bounds hx (hc x ⟨hx.1.le, hx.2.le⟩) hbU
    have h := Chapter10.sub_deriv hU hL
    rw [sub_self] at h
    refine problem21_b (δ := min (x - a) (b - x)) (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
      (fun y hy => ?_) h
    have h1 := lt_of_lt_of_le hy (min_le_left _ _)
    have h2 := lt_of_lt_of_le hy (min_le_right _ _)
    rw [abs_lt] at h1 h2
    simp only [hD, min_eq_left (show y ≤ b by linarith), max_eq_right (show a ≤ y by linarith)]
  have hDab := Chapter11.corollary1 hab.le hcontD hderivD (fun _ _ => rfl)
  have hDa : D a = 0 := by
    simp only [hD, min_eq_left hab.le, max_eq_right le_rfl]
    rw [(lowerInt_self a).1, (lowerInt_self a).2, sub_self]
  have hDb : upperInt f a b = lowerInt f a b := by
    have : D b = 0 := hDab.trans hDa
    simp only [hD, min_self, max_eq_right hab.le] at this
    linarith
  exact ⟨⟨K, hK⟩, hDb.symm⟩

end LowerUpper

end Chapter14
end Spivak
