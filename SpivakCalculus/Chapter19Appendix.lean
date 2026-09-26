/-
# Spivak, *Calculus*, Appendix to Chapter 19: The Cosmopolitan Integral

This appendix derives, with "a little fudging" from elementary geometry, integral
formulas for volumes of solids of revolution (the *disc* and *shell* methods), the
lateral areas of pyramids, cones and frusta, and the area of a surface of revolution
`2π ∫ₐᵇ f √(1 + f'²)`.  Volumes and areas are not defined in the book, so we formalize
the *analytic* content of every step:

* `disc_sums_eq`: the disc sums `π ∑ mᵢ² Δtᵢ`, `π ∑ Mᵢ² Δtᵢ` are `π L(f², P)`, `π U(f², P)`
  (for `f ≥ 0`), and `disc_method`: `π ∫ₐᵇ f²` is the *unique* number between all of them.
* `shell_lower_le`, `shell_method`: the shell sums `π ∑ mᵢ (tᵢ² - tᵢ₋₁²)`,
  `π ∑ Mᵢ (tᵢ² - tᵢ₋₁²)` bracket `2π ∫ₐᵇ x f(x) dx`, which is the unique such number;
  `shell_sums_tendsto`: (for continuous `f`) the sums `∑ mᵢ tᵢ Δtᵢ`, `∑ mᵢ tᵢ₋₁ Δtᵢ`, … are
  within `ε` of `∫ₐᵇ x f(x) dx` once the mesh is small (Problem 1 of the Appendix to
  Chapter 13, proved here for continuous `f`).
* `pyramid_area`, `cone_area_limit`, `frustum_area`: the elementary area formulas.
* `frustum_term_eq`, `frustum_term_mvt`, `surface_sums_tendsto`: the frusta inscribed in a
  surface of revolution have total area tending to `2π ∫ₐᵇ f √(1 + f'²)`.

The problems (1–13) are then computed with Spivak's integral.  To evaluate the
integrals we prove `integral_eq_intervalIntegral`: for functions integrable in both
senses, Spivak's (Darboux) integral equals Mathlib's interval integral, which gives
access to Mathlib's FTC with derivatives only on the *open* interval and its change of
variables formula.  `integral_congr_Ioo` shows that changing a function at the two end
points changes neither integrability nor the integral.
-/
import SpivakCalculus.Chapter19

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter19
namespace Appendix

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real MeasureTheory

/-! ## Tools: Spivak's integral and Mathlib's interval integral -/

/-- For `f` integrable in Spivak's sense and in Mathlib's, the two integrals agree:
Mathlib's `∫ₓʸ f` lies between `mᵢ(y - x)` and `Mᵢ(y - x)` and is additive, so it is a
number between all lower and upper sums. -/
theorem integral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hi : IntervalIntegrable f volume a b) : integral f a b = ∫ x in a..b, f x := by
  symm
  apply integral_unique hf hab
  intro P hP
  have htel := chainSum_telescope (fun t => ∫ x in a..t, f x) (pts P) a b (pts_pairwise P)
    (mem_pts.mpr hP.left) (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  simp only [intervalIntegral.integral_same, sub_zero] at htel
  have hsub : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y := fun x y hx hxy hy =>
    hi.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hdiff : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      (∫ t in a..y, f t) - (∫ t in a..x, f t) = ∫ t in x..y, f t := fun x y hx hxy hy =>
    intervalIntegral.integral_interval_sub_left (hsub a y le_rfl (hx.trans hxy) hy)
      (hsub a x le_rfl hx (hxy.trans hy))
  constructor
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    show infOn f x y * (y - x) ≤ (∫ t in a..y, f t) - ∫ t in a..x, f t
    rw [hdiff x y hx hxy.le hy]
    have := intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const
      (hsub x y hx hxy.le hy) (fun z hz => infOn_le hf.1 hx hy hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    show (∫ t in a..y, f t) - (∫ t in a..x, f t) ≤ supOn f x y * (y - x)
    rw [hdiff x y hx hxy.le hy]
    have := intervalIntegral.integral_mono_on hxy.le (hsub x y hx hxy.le hy)
      intervalIntegrable_const (fun z hz => le_supOn hf.1 hx hy hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- A function continuous at every point of `[a, b]` is integrable, and its integral is
Mathlib's interval integral. -/
theorem int_of_contAt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ∀ x ∈ Icc a b, ContinuousAt f x) :
    Integrable f a b ∧ integral f a b = ∫ x in a..b, f x := by
  have hint : Integrable f a b := Chapter13.theorem3 hab (fun x hx => Bridge.of_continuousAt (hc x hx))
  refine ⟨hint, integral_eq_intervalIntegral hab hint ?_⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab.le]
  exact fun x hx => (hc x hx).continuousWithinAt

/-- The same for a function continuous everywhere. -/
theorem int_of_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous f) :
    Integrable f a b ∧ integral f a b = ∫ x in a..b, f x :=
  int_of_contAt hab (fun x _ => hc.continuousAt)

/-! ## Changing a function at the end points -/

/-- The partition `{p, p + η, q - η, q}`. -/
noncomputable def part4 (p q η : ℝ) : Finset ℝ := [p, p + η, q - η, q].toFinset

theorem part4_spec {p q η : ℝ} (hη : 0 < η) (h : p + η < q - η) :
    IsPartition (part4 p q η) p q ∧ pts (part4 p q η) = [p, p + η, q - η, q] := by
  have hl : [p, p + η, q - η, q].Pairwise (· < ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    constructorm* _ ∧ _
    all_goals first | linarith | exact fun _ h => h.elim
  refine ⟨⟨?_, ?_, ?_⟩, pts_eq_of hl ?_⟩
  · simp [part4]
  · simp [part4]
  · intro x hx
    simp only [part4, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  · rw [part4, List.toFinset_val, List.Nodup.dedup (hl.imp ne_of_lt)]

/-- A bounded function vanishing on `(p, q)` is integrable on `[p, q]` with integral `0`. -/
theorem zero_on_Ioo {d : ℝ → ℝ} {p q B : ℝ} (hpq : p < q) (hB : ∀ x ∈ Icc p q, |d x| ≤ B)
    (h0 : ∀ x ∈ Ioo p q, d x = 0) : Integrable d p q ∧ integral d p q = 0 := by
  have hbdd : BddOn d p q := ⟨B, hB⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB p ⟨le_rfl, hpq.le⟩)
  -- the sums over `part4 p q η` are within `2Bη` of `0`
  have key : ∀ η, 0 < η → p + η < q - η →
      -(2 * B * η) ≤ lowerSum d (part4 p q η) ∧ upperSum d (part4 p q η) ≤ 2 * B * η := by
    intro η hη h
    obtain ⟨hP, hpts⟩ := part4_spec hη h
    have hmid := infOn_of_const (f := d) (c := 0) (x := p + η) (y := q - η) h.le
      (fun z hz => h0 z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have i1 : -B ≤ infOn d p (p + η) := le_infOn (by linarith) (fun z hz =>
      (abs_le.mp (hB z ⟨hz.1, by linarith [hz.2]⟩)).1)
    have i3 : -B ≤ infOn d (q - η) q := le_infOn (by linarith) (fun z hz =>
      (abs_le.mp (hB z ⟨by linarith [hz.1], hz.2⟩)).1)
    have s1 : supOn d p (p + η) ≤ B := supOn_le (by linarith) (fun z hz =>
      (abs_le.mp (hB z ⟨hz.1, by linarith [hz.2]⟩)).2)
    have s3 : supOn d (q - η) q ≤ B := supOn_le (by linarith) (fun z hz =>
      (abs_le.mp (hB z ⟨by linarith [hz.1], hz.2⟩)).2)
    unfold lowerSum upperSum
    rw [hpts]
    simp only [chainSum_cons_cons, chainSum_single, hmid.1, hmid.2]
    constructor <;> nlinarith
  have hsmall : ∀ ε > 0, ∃ η, 0 < η ∧ p + η < q - η ∧ 4 * B * η < ε := by
    intro ε hε
    refine ⟨min ((q - p) / 4) (ε / (4 * B + 4)), lt_min (by linarith) (by positivity), ?_, ?_⟩
    · have := min_le_left ((q - p) / 4) (ε / (4 * B + 4)); linarith
    · have h1 := min_le_right ((q - p) / 4) (ε / (4 * B + 4))
      have h2 : 0 < min ((q - p) / 4) (ε / (4 * B + 4)) := lt_min (by linarith) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 4 * B + 4 by linarith)
      rw [mul_div_cancel₀ _ (show (4 * B + 4 : ℝ) ≠ 0 by linarith)] at h3
      nlinarith
  have hint : Integrable d p q := by
    refine (Chapter13.theorem2 hbdd hpq.le).mpr fun ε hε => ?_
    obtain ⟨η, hη, h, hlt⟩ := hsmall ε hε
    obtain ⟨k1, k2⟩ := key η hη h
    exact ⟨_, (part4_spec hη h).1, by linarith⟩
  refine ⟨hint, ?_⟩
  by_contra hne
  obtain ⟨η, hη, h, hlt⟩ := hsmall |integral d p q| (abs_pos.mpr hne)
  obtain ⟨k1, k2⟩ := key η hη h
  have l1 := lower_le_integral hint hpq (part4_spec hη h).1
  have l2 := integral_le_upper hint hpq (part4_spec hη h).1
  have : |integral d p q| ≤ 2 * B * η := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Changing an integrable function at the end points of `[p, q]` changes neither its
integrability nor its integral. -/
theorem integral_congr_Ioo {g h : ℝ → ℝ} {p q : ℝ} (hpq : p < q) (hh : Integrable h p q)
    (heq : ∀ x ∈ Ioo p q, g x = h x) : Integrable g p q ∧ integral g p q = integral h p q := by
  obtain ⟨M, hM⟩ := hh.1
  have hd := zero_on_Ioo (d := fun x => g x - h x) (B := |g p - h p| + |g q - h q|) hpq
    (fun x hx => by
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · linarith [abs_nonneg (g q - h q)]
      rcases eq_or_lt_of_le hx.2 with rfl | h2
      · linarith [abs_nonneg (g p - h p)]
      rw [heq x ⟨h1, h2⟩, sub_self, abs_zero]; positivity)
    (fun x hx => by simp [heq x hx])
  have e : g = fun x => h x + (g x - h x) := by funext x; ring
  have := Chapter13.theorem5 hpq hh hd.1
  rw [hd.2, add_zero, ← e] at this
  exact this

/-! ## Mesh estimates -/

theorem meshLT_mono {δ δ' : ℝ} (h : δ ≤ δ') : ∀ l : List ℝ, MeshLT δ l → MeshLT δ' l
  | x :: y :: r, hm => ⟨lt_of_lt_of_le hm.1 h, meshLT_mono h (y :: r) hm.2⟩
  | [x], _ => trivial
  | [], _ => trivial

/-- If `|φ(x, y) - ψ(x, y)| ≤ c (y - x)` on every short interval, the sums over a
partition of small mesh differ by at most `c (b - a)`. -/
theorem chain_close {φ ψ : ℝ → ℝ → ℝ} {a b δ c : ℝ} {P : Finset ℝ} (hP : IsPartition P a b)
    (hm : MeshLT δ (pts P))
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → y - x < δ → |φ x y - ψ x y| ≤ c * (y - x)) :
    |chainSum φ (pts P) - chainSum ψ (pts P)| ≤ c * (b - a) := by
  have e : chainSum (fun x y => φ x y - ψ x y) (pts P) = chainSum φ (pts P) - chainSum ψ (pts P) := by
    rw [show (fun x y => φ x y - ψ x y) = fun x y => φ x y + -ψ x y from by funext x y; ring,
      chainSum_add, chainSum_neg]; ring
  rw [← e, abs_le]
  constructor
  · have := chainSum_le_mesh (φ := fun x y => -c * (y - x)) (ψ := fun x y => φ x y - ψ x y)
      (fun x y hx hxy hy hd => by have := abs_le.mp (h x y hx hxy hy hd); linarith) _
      (pts_pairwise P) (pts_sub hP) hm
    rw [chainSum_width hP] at this; linarith
  · have := chainSum_le_mesh (φ := fun x y => φ x y - ψ x y) (ψ := fun x y => c * (y - x))
      (fun x y hx hxy hy hd => by have := abs_le.mp (h x y hx hxy hy hd); linarith) _
      (pts_pairwise P) (pts_sub hP) hm
    rw [chainSum_width hP] at this; linarith

/-- Uniform continuity makes `mᵢ` and `Mᵢ` close to `f(tᵢ₋₁)` on short intervals. -/
theorem inf_sup_near {f : ℝ → ℝ} {a b η δ : ℝ} (hbdd : BddOn f a b)
    (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| < δ → |f x - f y| < η)
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) (hd : y - x < δ) :
    |infOn f x y - f x| ≤ η ∧ |supOn f x y - f x| ≤ η := by
  have hz : ∀ z ∈ Icc x y, |f x - f z| < η := fun z hz =>
    hu x ⟨hx, hxy.trans hy⟩ z ⟨hx.trans hz.1, hz.2.trans hy⟩
      (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  have i1 := infOn_le hbdd hx hy (show x ∈ Icc x y from ⟨le_rfl, hxy⟩)
  have i2 : f x - η ≤ infOn f x y := le_infOn hxy (fun z hz' => by
    have := abs_lt.mp (hz z hz'); linarith)
  have s1 := le_supOn hbdd hx hy (show x ∈ Icc x y from ⟨le_rfl, hxy⟩)
  have s2 : supOn f x y ≤ f x + η := supOn_le hxy (fun z hz' => by
    have := abs_lt.mp (hz z hz'); linarith)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-! ## The disc method -/

/-- For `f ≥ 0` on `[x, y]`, `inf f² = (inf f)²` and `sup f² = (sup f)²`. -/
theorem inf_sup_sq {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hb : BddBelow (f '' Icc x y))
    (hbA : BddAbove (f '' Icc x y)) (h0 : ∀ z ∈ Icc x y, 0 ≤ f z) :
    infOn (fun t => f t ^ 2) x y = infOn f x y ^ 2 ∧
      supOn (fun t => f t ^ 2) x y = supOn f x y ^ 2 := by
  set g : ℝ → ℝ := fun t => max t 0 ^ 2 with hgdef
  have hg : Monotone g := fun u v huv =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max huv le_rfl) 2
  have hgc : Continuous g := by rw [hgdef]; fun_prop
  have himg : (fun t => f t ^ 2) '' Icc x y = g '' (f '' Icc x y) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro z hz
    simp [g, max_eq_left (h0 z hz)]
  have hne : (f '' Icc x y).Nonempty := img_nonempty hxy
  have hm0 : 0 ≤ infOn f x y := le_infOn hxy h0
  have hM0 : 0 ≤ supOn f x y := hm0.trans (csInf_le_csSup hne hb hbA)
  constructor
  · unfold infOn at hm0 ⊢
    rw [himg, ← hg.map_csInf_of_continuousAt hgc.continuousAt hne hb]
    simp [g, max_eq_left hm0]
  · unfold supOn at hM0 ⊢
    rw [himg, ← hg.map_csSup_of_continuousAt hgc.continuousAt hne hbA]
    simp [g, max_eq_left hM0]

/-- The disc sums `π ∑ mᵢ² (tᵢ - tᵢ₋₁)` and `π ∑ Mᵢ² (tᵢ - tᵢ₋₁)` (volumes of discs inside and
containing the solid) are `π L(f², P)` and `π U(f², P)` when `f ≥ 0`. -/
theorem disc_sums_eq {f : ℝ → ℝ} {a b : ℝ} (hbdd : BddOn f a b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    {P : Finset ℝ} (hP : IsPartition P a b) :
    π * chainSum (fun x y => infOn f x y ^ 2 * (y - x)) (pts P) =
        π * lowerSum (fun x => f x ^ 2) P ∧
      π * chainSum (fun x y => supOn f x y ^ 2 * (y - x)) (pts P) =
        π * upperSum (fun x => f x ^ 2) P := by
  unfold lowerSum upperSum
  constructor <;> congr 1 <;> apply chainSum_congr_on _ _ (pts_pairwise P) (pts_sub hP) <;>
    intro x y hx hxy hy
  · rw [(inf_sup_sq hxy.le (bddBelow_img hbdd hx hy) (bddAbove_img hbdd hx hy)
      (fun z hz => h0 z ⟨hx.trans hz.1, hz.2.trans hy⟩)).1]
  · rw [(inf_sup_sq hxy.le (bddBelow_img hbdd hx hy) (bddAbove_img hbdd hx hy)
      (fun z hz => h0 z ⟨hx.trans hz.1, hz.2.trans hy⟩)).2]

theorem integrable_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    Integrable (fun x => f x ^ 2) a b :=
  integrable_congr (by funext x; ring) (problem38 hab hf hf)

/-- **The disc method.** For `f ≥ 0` integrable on `[a, b]`, `π ∫ₐᵇ f²` is the unique number
lying between all the disc sums; so it is the volume of the solid of revolution. -/
theorem disc_method {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) (V : ℝ) :
    (∀ P, IsPartition P a b → π * chainSum (fun x y => infOn f x y ^ 2 * (y - x)) (pts P) ≤ V ∧
        V ≤ π * chainSum (fun x y => supOn f x y ^ 2 * (y - x)) (pts P)) ↔
      V = π * integral (fun x => f x ^ 2) a b := by
  have hf2 := integrable_sq hab hf
  constructor
  · intro h
    have := integral_unique hf2 hab (x := V / π) (fun P hP => by
      obtain ⟨e1, e2⟩ := disc_sums_eq hf.1 h0 hP
      obtain ⟨h1, h2⟩ := h P hP
      rw [e1] at h1; rw [e2] at h2
      constructor
      · rw [le_div_iff₀ pi_pos]; linarith
      · rw [div_le_iff₀ pi_pos]; linarith)
    rw [← this]; field_simp
  · rintro rfl P hP
    obtain ⟨e1, e2⟩ := disc_sums_eq hf.1 h0 hP
    rw [e1, e2]
    exact ⟨mul_le_mul_of_nonneg_left (lower_le_integral hf2 hab hP) pi_pos.le,
      mul_le_mul_of_nonneg_left (integral_le_upper hf2 hab hP) pi_pos.le⟩

/-! ## The shell method -/

/-- The inner shell sum `π ∑ mᵢ (tᵢ² - tᵢ₋₁²)`. -/
noncomputable def shellLower (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  π * chainSum (fun x y => infOn f x y * (y ^ 2 - x ^ 2)) (pts P)

/-- The outer shell sum `π ∑ Mᵢ (tᵢ² - tᵢ₋₁²)`. -/
noncomputable def shellUpper (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  π * chainSum (fun x y => supOn f x y * (y ^ 2 - x ^ 2)) (pts P)

/-- `π ∑ mᵢ (tᵢ² - tᵢ₋₁²) = π ∑ mᵢ (tᵢ + tᵢ₋₁)(tᵢ - tᵢ₋₁)`, and likewise for `Mᵢ`. -/
theorem shell_rewrite (f : ℝ → ℝ) (P : Finset ℝ) :
    shellLower f P = π * chainSum (fun x y => infOn f x y * (y + x) * (y - x)) (pts P) ∧
      shellUpper f P = π * chainSum (fun x y => supOn f x y * (y + x) * (y - x)) (pts P) := by
  constructor
  · unfold shellLower; congr 1; exact chainSum_congr (fun x y => by ring) _
  · unfold shellUpper; congr 1; exact chainSum_congr (fun x y => by ring) _

/-- `∫ₓʸ t f(t) dt = ∫ₐʸ - ∫ₐˣ`, as a telescoping sum over any partition. -/
theorem telescope_integral {g : ℝ → ℝ} {a b : ℝ} (hg : Integrable g a b) {P : Finset ℝ}
    (hP : IsPartition P a b) :
    chainSum (fun x y => integral g x y) (pts P) = integral g a b := by
  have hab : a ≤ b := (hP.sub a hP.left).2
  have htel := chainSum_telescope (fun t => integral g a t) (pts P) a b (pts_pairwise P)
    (mem_pts.mpr hP.left) (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  rw [integral_self, sub_zero] at htel
  rw [← htel]
  apply chainSum_congr_on _ _ (pts_pairwise P) (pts_sub hP)
  intro x y hx hxy hy
  have := integral_add_general hg ⟨le_rfl, hab⟩ ⟨hx, hxy.le.trans hy⟩ ⟨hx, hxy.le.trans hy⟩
  have h2 := integral_add_general hg ⟨le_rfl, hab⟩ ⟨hx.trans hxy.le, hy⟩ ⟨hx, hxy.le.trans hy⟩
  linarith

/-- The shell sums bracket `2π ∫ₐᵇ x f(x) dx` (for `0 ≤ a`): the shell with base
`[tᵢ₋₁, tᵢ]` and height `mᵢ` has volume `π mᵢ (tᵢ² - tᵢ₋₁²) = 2π ∫ mᵢ t dt ≤ 2π ∫ t f(t) dt`. -/
theorem shell_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hf : Integrable f a b)
    {P : Finset ℝ} (hP : IsPartition P a b) :
    shellLower f P ≤ 2 * π * integral (fun x => x * f x) a b ∧
      2 * π * integral (fun x => x * f x) a b ≤ shellUpper f P := by
  have hg : Integrable (fun x => x * f x) a b := problem38 hab (integral_id hab).1 hf
  have htel := telescope_integral hg hP
  unfold shellLower shellUpper
  rw [← htel, show 2 * π * chainSum (fun x y => integral (fun x => x * f x) x y) (pts P) =
    π * chainSum (fun x y => 2 * integral (fun x => x * f x) x y) (pts P) by rw [chainSum_mul]; ring]
  constructor <;> apply mul_le_mul_of_nonneg_left _ pi_pos.le <;>
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP) <;> intro x y hx hxy hy
  · have hsub := integrable_sub hg hx hxy hy
    obtain ⟨hi, hv⟩ := theorem6 hxy (integral_id hxy).1 (infOn f x y)
    have := Chapter13.problem13_b hxy hsub hi (fun t ht => by
      have := infOn_le hf.1 hx hy ht
      have ht0 : 0 ≤ t := ha.trans (hx.trans ht.1)
      nlinarith)
    rw [hv, (integral_id hxy).2] at this
    linarith
  · have hsub := integrable_sub hg hx hxy hy
    obtain ⟨hi, hv⟩ := theorem6 hxy (integral_id hxy).1 (supOn f x y)
    have := Chapter13.problem13_b hxy hi hsub (fun t ht => by
      have := le_supOn hf.1 hx hy ht
      have ht0 : 0 ≤ t := ha.trans (hx.trans ht.1)
      nlinarith)
    rw [hv, (integral_id hxy).2] at this
    linarith

/-- **The shell method.** For `0 ≤ a` and `f` integrable, `2π ∫ₐᵇ x f(x) dx` is the unique
number lying between all the shell sums (the outer and inner sums differ by at most
`2πb (U(f, P) - L(f, P))`). -/
theorem shell_method {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hf : Integrable f a b)
    (V : ℝ) :
    (∀ P, IsPartition P a b → shellLower f P ≤ V ∧ V ≤ shellUpper f P) ↔
      V = 2 * π * integral (fun x => x * f x) a b := by
  constructor
  · intro h
    set I := 2 * π * integral (fun x => x * f x) a b
    have hb : 0 < b := by linarith
    by_contra hne
    have hpos : 0 < |V - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨P, hP, hgap⟩ := (Chapter13.theorem2 hf.1 hab.le).mp hf (|V - I| / (2 * π * b))
      (by positivity)
    have hshell : shellUpper f P - shellLower f P ≤ 2 * π * b * (upperSum f P - lowerSum f P) := by
      unfold shellUpper shellLower
      rw [gap_eq, ← mul_sub]
      have e : chainSum (fun x y => supOn f x y * (y ^ 2 - x ^ 2)) (pts P) -
          chainSum (fun x y => infOn f x y * (y ^ 2 - x ^ 2)) (pts P) =
          chainSum (fun x y => (supOn f x y - infOn f x y) * (y ^ 2 - x ^ 2)) (pts P) := by
        rw [show (fun x y => (supOn f x y - infOn f x y) * (y ^ 2 - x ^ 2)) = fun x y =>
          supOn f x y * (y ^ 2 - x ^ 2) + -(infOn f x y * (y ^ 2 - x ^ 2)) from by
            funext x y; ring, chainSum_add, chainSum_neg]; ring
      rw [e, show 2 * π * b * chainSum (fun x y => (supOn f x y - infOn f x y) * (y - x)) (pts P) =
        π * chainSum (fun x y => 2 * b * ((supOn f x y - infOn f x y) * (y - x))) (pts P) by
          rw [chainSum_mul]; ring]
      apply mul_le_mul_of_nonneg_left _ pi_pos.le
      apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
      intro x y hx hxy hy
      have h1 := infOn_le_supOn hf.1 hx hxy.le hy
      have h2 : (y ^ 2 - x ^ 2) ≤ 2 * b * (y - x) := by nlinarith
      nlinarith
    obtain ⟨b1, b2⟩ := shell_bounds hab ha hf hP
    obtain ⟨c1, c2⟩ := h P hP
    have : 2 * π * b * (upperSum f P - lowerSum f P) < |V - I| := by
      rw [lt_div_iff₀ (by positivity)] at hgap; linarith
    have : |V - I| ≤ shellUpper f P - shellLower f P := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rintro rfl P hP
    exact shell_bounds hab ha hf hP

/-- **Problem 1 of the Appendix to Chapter 13**, as used for the shell method (for
continuous `f`): the sums `∑ mᵢ sᵢ (tᵢ - tᵢ₋₁)` and `∑ Mᵢ sᵢ (tᵢ - tᵢ₋₁)`, for any
`sᵢ ∈ [tᵢ₋₁, tᵢ]` (e.g. `sᵢ = tᵢ` or `sᵢ = tᵢ₋₁`), are as close as desired to
`∫ₐᵇ x f(x) dx` once the lengths `tᵢ - tᵢ₋₁` are small enough. -/
theorem shell_sums_tendsto {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter07.ContinuousOnIcc f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ s : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → s x y ∈ Icc x y) →
        |chainSum (fun x y => infOn f x y * s x y * (y - x)) (pts P) -
            integral (fun x => x * f x) a b| < ε ∧
        |chainSum (fun x y => supOn f x y * s x y * (y - x)) (pts P) -
            integral (fun x => x * f x) a b| < ε := by
  intro ε hε
  have hbdd := bddOn_of_cont hab.le hc
  obtain ⟨K, hK⟩ := hbdd
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a ⟨le_rfl, hab.le⟩)
  set C := |a| + |b| with hC
  have hC0 : 0 ≤ C := by positivity
  have hgc : Chapter07.ContinuousOnIcc (fun x => x * f x) a b := fun x hx =>
    Chapter06.theorem1_mul (Bridge.of_continuousAt continuousAt_id) (hc x hx)
  have hba : 0 < b - a := by linarith
  set e := ε / (4 * (b - a)) with he_def
  have he : 0 < e := by positivity
  obtain ⟨δ1, hδ1, hR⟩ := riemann_sums hab hgc (ε / 2) (by linarith)
  obtain ⟨δ2, hδ2, hu⟩ := Chapter08.appendix_theorem1 hab.le hc (e / (C + 1)) (by positivity)
  set δ := min δ1 (min δ2 (e / (K + 1))) with hδ_def
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 (by positivity))
  refine ⟨δ, hδ, fun P hP hm s hs => ?_⟩
  have hR' := hR P hP (meshLT_mono (min_le_left _ _) _ hm) (fun x y => x)
    (fun x y hxy => ⟨le_rfl, hxy⟩)
  have key : ∀ c : ℝ → ℝ → ℝ, (∀ x y, a ≤ x → x < y → y ≤ b → y - x < δ →
      |c x y - f x| ≤ e / (C + 1)) →
      |chainSum (fun x y => c x y * s x y * (y - x)) (pts P) - integral (fun x => x * f x) a b| < ε := by
    intro c hcl
    have hcl2 := chain_close (c := 2 * e) hP hm (φ := fun x y => c x y * s x y * (y - x))
      (ψ := fun x y => x * f x * (y - x)) (fun x y hx hxy hy hd => by
        rw [show c x y * s x y * (y - x) - x * f x * (y - x) =
          ((c x y - f x) * s x y + f x * (s x y - x)) * (y - x) by ring, abs_mul,
          abs_of_pos (sub_pos.2 hxy)]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have hsxy := hs x y hxy.le
        have h1 : |s x y| ≤ C := abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b, hsxy.1],
          by linarith [le_abs_self b, abs_nonneg a, hsxy.2]⟩
        have h2 : |s x y - x| ≤ y - x := abs_le.mpr ⟨by linarith [hsxy.1], by linarith [hsxy.2]⟩
        have h3 : |f x| ≤ K := hK x ⟨hx, hxy.le.trans hy⟩
        have h4 := hcl x y hx hxy hy hd
        have hd' : y - x < e / (K + 1) :=
          lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))
        have t1 : |c x y - f x| * |s x y| ≤ e := by
          calc |c x y - f x| * |s x y| ≤ e / (C + 1) * C :=
                mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
            _ ≤ e / (C + 1) * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = e := by field_simp
        have t2 : |f x| * |s x y - x| ≤ e := by
          calc |f x| * |s x y - x| ≤ K * (y - x) :=
                mul_le_mul h3 h2 (abs_nonneg _) hK0
            _ ≤ (K + 1) * (e / (K + 1)) := by nlinarith
            _ = e := by field_simp
        calc |(c x y - f x) * s x y + f x * (s x y - x)|
            ≤ |(c x y - f x) * s x y| + |f x * (s x y - x)| := abs_add_le _ _
          _ = |c x y - f x| * |s x y| + |f x| * |s x y - x| := by rw [abs_mul, abs_mul]
          _ ≤ 2 * e := by linarith)
    have : 2 * e * (b - a) = ε / 2 := by rw [he_def]; field_simp; ring
    have hR'' : |chainSum (fun x y => x * f x * (y - x)) (pts P) -
        integral (fun x => x * f x) a b| < ε / 2 := hR'
    calc _ = |(chainSum (fun x y => c x y * s x y * (y - x)) (pts P) -
            chainSum (fun x y => x * f x * (y - x)) (pts P)) +
          (chainSum (fun x y => x * f x * (y - x)) (pts P) - integral (fun x => x * f x) a b)| := by
            ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  have hnear := fun x y (hx : a ≤ x) (hxy : x < y) (hy : y ≤ b) (hd : y - x < δ) =>
    inf_sup_near (f := f) ⟨K, hK⟩ (fun x hx y hy hxy => hu x hx y hy hxy) hx hxy.le hy
      (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨key (infOn f) (fun x y hx hxy hy hd => (hnear x y hx hxy hy hd).1),
    key (supOn f) (fun x y hx hxy hy hd => (hnear x y hx hxy hy hd).2)⟩

/-- Consequently the shell sums themselves tend to `2π ∫ₐᵇ x f(x) dx` as the mesh tends to `0`
(for continuous `f`). -/
theorem shell_sums_limit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter07.ContinuousOnIcc f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      |shellLower f P - 2 * π * integral (fun x => x * f x) a b| < ε ∧
      |shellUpper f P - 2 * π * integral (fun x => x * f x) a b| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := shell_sums_tendsto hab hc (ε / (2 * π)) (by positivity)
  refine ⟨δ, hδ, fun P hP hm => ?_⟩
  obtain ⟨l1, u1⟩ := h P hP hm (fun x y => y) (fun x y hxy => ⟨hxy, le_rfl⟩)
  obtain ⟨l2, u2⟩ := h P hP hm (fun x y => x) (fun x y hxy => ⟨le_rfl, hxy⟩)
  obtain ⟨e1, e2⟩ := shell_rewrite f P
  set I := integral (fun x => x * f x) a b
  have split : ∀ c : ℝ → ℝ → ℝ, chainSum (fun x y => c x y * (y + x) * (y - x)) (pts P) =
      chainSum (fun x y => c x y * y * (y - x)) (pts P) +
        chainSum (fun x y => c x y * x * (y - x)) (pts P) := fun c => by
    rw [← chainSum_add]; exact chainSum_congr (fun x y => by ring) _
  have fin : ∀ A B : ℝ, |A - I| < ε / (2 * π) → |B - I| < ε / (2 * π) →
      |π * (A + B) - 2 * π * I| < ε := by
    intro A B hA hB
    rw [show π * (A + B) - 2 * π * I = π * ((A - I) + (B - I)) by ring, abs_mul, abs_of_pos pi_pos]
    have := abs_add_le (A - I) (B - I)
    calc π * |A - I + (B - I)| ≤ π * (|A - I| + |B - I|) := mul_le_mul_of_nonneg_left this pi_pos.le
      _ < π * (ε / (2 * π) + ε / (2 * π)) := by gcongr
      _ = ε := by field_simp; ring
  rw [e1, e2, split, split]
  exact ⟨fin _ _ l1 l2, fin _ _ u1 u2⟩

/-! ## Pyramids, cones and frusta -/

/-- A right pyramid whose `n` lateral faces are triangles with base `l` and altitude `s` has
lateral area `n · ½ l s = ½ p s`, `p = n l` the perimeter of the base. -/
theorem pyramid_area (n : ℕ) (l s : ℝ) : (n : ℝ) * (1 / 2 * l * s) = 1 / 2 * (n * l) * s := by ring

/-- The cone of radius `r` and height `h`: inscribe the pyramid whose base is the regular
`n`-gon inscribed in the base circle.  Its sides have length `2r sin(π/n)` and its faces
have slant height `√(h² + (r cos(π/n))²)`; as `n → ∞` the lateral areas `½ p s` tend to
`π r s` with `s = √(h² + r²)` the slant height of the cone, i.e. `½ (2πr) s`. -/
theorem cone_area_limit (r h : ℝ) :
    Filter.Tendsto (fun n : ℕ => 1 / 2 * (n * (2 * r * Real.sin (π / n))) *
        √(h ^ 2 + (r * Real.cos (π / n)) ^ 2)) Filter.atTop
      (nhds (π * r * √(h ^ 2 + r ^ 2))) := by
  set φ : ℝ → ℝ := fun t => 1 / 2 * (2 * r * π * sinc t) * √(h ^ 2 + (r * Real.cos t) ^ 2) with hφ
  have hc : Continuous φ := by
    rw [hφ]; exact ((continuous_const.mul (continuous_const.mul continuous_sinc)).mul
      (Real.continuous_sqrt.comp (continuous_const.add
        ((continuous_const.mul Real.continuous_cos).pow 2))))
  have hlim := (hc.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat π)
  have h0 : φ 0 = π * r * √(h ^ 2 + r ^ 2) := by
    simp only [φ, sinc_zero, Real.cos_zero, mul_one]; ring
  rw [h0] at hlim
  refine hlim.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, φ, sinc_of_ne_zero (show π / (n : ℝ) ≠ 0 by positivity)]
  field_simp

/-- `½ (2πr) s = π r s`. -/
theorem cone_area (r s : ℝ) : 1 / 2 * (2 * π * r) * s = π * r * s := by ring

/-- The frustum of a cone with radii `r₁ < r₂` and slant height `s`: completing it to a cone
with extra slant height `s₁`, similar triangles give `s₁/r₁ = (s₁ + s)/r₂`, so
`s₁ = r₁ s/(r₂ - r₁)`, `s₁ + s = r₂ s/(r₂ - r₁)`, and the lateral area is
`π r₂ (s₁ + s) - π r₁ s₁ = π s (r₁ + r₂)`. -/
theorem frustum_area {r₁ r₂ s s₁ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂)
    (hs : s₁ / r₁ = (s₁ + s) / r₂) :
    s₁ = r₁ * s / (r₂ - r₁) ∧ s₁ + s = r₂ * s / (r₂ - r₁) ∧
      π * r₂ * (s₁ + s) - π * r₁ * s₁ = π * s * (r₁ + r₂) := by
  have h₂ : 0 < r₂ := by linarith
  have hd : r₂ - r₁ ≠ 0 := by linarith
  rw [div_eq_div_iff h₁.ne' h₂.ne'] at hs
  have e1 : s₁ = r₁ * s / (r₂ - r₁) := by
    rw [eq_div_iff hd]; linarith
  refine ⟨e1, ?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e1]; field_simp; ring

/-! ## Surfaces of revolution -/

/-- `|√(1 + u²) - √(1 + v²)| ≤ |u - v|`. -/
theorem sqrt_one_add_sq_lip (u v : ℝ) : |√(1 + u ^ 2) - √(1 + v ^ 2)| ≤ |u - v| := by
  set s := √(1 + u ^ 2)
  set t := √(1 + v ^ 2)
  have hs : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : |u| ≤ s := Real.abs_le_sqrt (by linarith)
  have ht1 : |v| ≤ t := Real.abs_le_sqrt (by linarith)
  have hs0 : 1 ≤ s := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have key : |s - t| * (s + t) = |u - v| * |u + v| := by
    rw [← abs_of_pos (show 0 < s + t by linarith), ← abs_mul, ← abs_mul]
    congr 1; nlinarith
  have huv : |u + v| ≤ s + t := (abs_add_le u v).trans (by linarith)
  have : |s - t| * (s + t) ≤ |u - v| * (s + t) := by
    rw [key]; exact mul_le_mul_of_nonneg_left huv (abs_nonneg _)
  exact le_of_mul_le_mul_right this (by linarith)

/-- The total lateral area `π ∑ (f(tᵢ₋₁) + f(tᵢ)) √((tᵢ - tᵢ₋₁)² + (f(tᵢ) - f(tᵢ₋₁))²)` of the
frusta inscribed in the surface obtained by revolving the graph of `f`. -/
noncomputable def frustaArea (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  π * chainSum (fun x y => (f x + f y) * √((y - x) ^ 2 + (f y - f x) ^ 2)) (pts P)

/-- `√(Δt² + Δf²) = √(1 + (Δf/Δt)²) Δt`. -/
theorem frustum_term_eq {x y : ℝ} (hxy : x < y) (u v : ℝ) :
    √((y - x) ^ 2 + (v - u) ^ 2) = √(1 + ((v - u) / (y - x)) ^ 2) * (y - x) := by
  have hd : 0 < y - x := sub_pos.2 hxy
  rw [← Real.sqrt_sq hd.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
  congr 1; field_simp

/-- By the Mean Value Theorem each frustum term is `(f(tᵢ₋₁) + f(tᵢ)) √(1 + f'(xᵢ)²) Δtᵢ` for
some `xᵢ ∈ (tᵢ₋₁, tᵢ)`. -/
theorem frustum_term_mvt {f f' : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hd : ∀ t ∈ Icc x y, HasDerivAtPoint f t (f' t)) :
    ∃ ξ ∈ Ioo x y, (f x + f y) * √((y - x) ^ 2 + (f y - f x) ^ 2) =
      (f x + f y) * √(1 + f' ξ ^ 2) * (y - x) := by
  obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_of_deriv_Icc hxy hd
  refine ⟨ξ, hξ, ?_⟩
  rw [frustum_term_eq hxy, h, mul_div_assoc, div_self (sub_pos.2 hxy).ne', mul_one]; ring

/-- **The area of a surface of revolution.** If `f` has a continuous derivative on `[a, b]`,
the areas of the inscribed frusta tend to `2π ∫ₐᵇ f(x) √(1 + f'(x)²) dx` as the mesh of the
partition tends to `0` (via Problem 1 of the Appendix to Chapter 13). -/
theorem surface_sums_tendsto {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc' : Chapter07.ContinuousOnIcc f' a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      |frustaArea f P - 2 * π * integral (fun x => f x * √(1 + f' x ^ 2)) a b| < ε := by
  intro ε hε
  have hfc : Chapter07.ContinuousOnIcc f a b := fun x hx => Chapter09.theorem1 ⟨_, hd x hx⟩
  set g : ℝ → ℝ := fun x => f x * √(1 + f' x ^ 2) with hg
  have hgc : Chapter07.ContinuousOnIcc g a b := fun x hx => Bridge.of_continuousAt
    ((Bridge.to_continuousAt (hfc x hx)).mul
      (((Bridge.to_continuousAt (hc' x hx)).pow 2).const_add 1).sqrt)
  obtain ⟨K, hK⟩ := bddOn_of_cont hab.le hfc
  obtain ⟨K', hK'⟩ := bddOn_of_cont hab.le hc'
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a ⟨le_rfl, hab.le⟩)
  have hK'0 : 0 ≤ K' := (abs_nonneg _).trans (hK' a ⟨le_rfl, hab.le⟩)
  have hba : 0 < b - a := by linarith
  set e := ε / (2 * π * (b - a)) with he_def
  have he : 0 < e := by positivity
  set η := e / (1 + K' + 2 * K) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨δ1, hδ1, hR⟩ := riemann_sums hab hgc (ε / (4 * π)) (by positivity)
  obtain ⟨δ2, hδ2, hu⟩ := Chapter08.appendix_theorem1 hab.le hfc η hη
  obtain ⟨δ3, hδ3, hu'⟩ := Chapter08.appendix_theorem1 hab.le hc' η hη
  set δ := min δ1 (min δ2 δ3)
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  refine ⟨δ, hδ, fun P hP hm => ?_⟩
  have hR' : |chainSum (fun x y => g x * (y - x)) (pts P) - integral g a b| < ε / (4 * π) :=
    hR P hP (meshLT_mono (min_le_left _ _) _ hm) (fun x y => x) (fun x y hxy => ⟨le_rfl, hxy⟩)
  have hclose := chain_close (c := π * e) hP hm
    (φ := fun x y => π * ((f x + f y) * √((y - x) ^ 2 + (f y - f x) ^ 2)))
    (ψ := fun x y => 2 * π * (g x * (y - x))) (fun x y hx hxy hy hδxy => by
      have hsub : ∀ t ∈ Icc x y, HasDerivAtPoint f t (f' t) := fun t ht =>
        hd t ⟨hx.trans ht.1, ht.2.trans hy⟩
      obtain ⟨ξ, hξ, hξe⟩ := frustum_term_mvt hxy hsub
      have hxI : x ∈ Icc a b := ⟨hx, hxy.le.trans hy⟩
      have hyI : y ∈ Icc a b := ⟨hx.trans hxy.le, hy⟩
      have hξI : ξ ∈ Icc a b := ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩
      have d2 : y - x < δ2 := lt_of_lt_of_le hδxy ((min_le_right _ _).trans (min_le_left _ _))
      have d3 : y - x < δ3 := lt_of_lt_of_le hδxy ((min_le_right _ _).trans (min_le_right _ _))
      have hfy : |f y - f x| ≤ η := (hu y hyI x hxI (by rw [abs_of_pos (by linarith)]; exact d2)).le
      have hf'ξ : |f' ξ - f' x| ≤ η := (hu' ξ hξI x hxI (by
        rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2])).le
      have hS : √(1 + f' ξ ^ 2) ≤ 1 + K' := by
        have := sqrt_one_add_sq_lip (f' ξ) 0
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          Real.sqrt_one, sub_zero] at this
        have := (abs_le.mp this).2
        linarith [hK' ξ hξI]
      have hS0 : 0 ≤ √(1 + f' ξ ^ 2) := Real.sqrt_nonneg _
      have hlip := (sqrt_one_add_sq_lip (f' ξ) (f' x)).trans hf'ξ
      have hfx := hK x hxI
      rw [hξe]
      simp only [g]
      rw [show π * ((f x + f y) * √(1 + f' ξ ^ 2) * (y - x)) -
          2 * π * (f x * √(1 + f' x ^ 2) * (y - x)) =
          π * (((f y - f x) * √(1 + f' ξ ^ 2) + 2 * f x * (√(1 + f' ξ ^ 2) - √(1 + f' x ^ 2))) *
            (y - x)) by ring,
        abs_mul, abs_of_pos pi_pos, abs_mul, abs_of_pos (sub_pos.2 hxy), mul_assoc π e]
      apply mul_le_mul_of_nonneg_left _ pi_pos.le
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      calc |(f y - f x) * √(1 + f' ξ ^ 2) + 2 * f x * (√(1 + f' ξ ^ 2) - √(1 + f' x ^ 2))|
          ≤ |f y - f x| * √(1 + f' ξ ^ 2) + 2 * |f x| * |√(1 + f' ξ ^ 2) - √(1 + f' x ^ 2)| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hS0, abs_two]
        _ ≤ η * (1 + K') + 2 * K * η := by
            gcongr
        _ = e := by rw [hη_def]; field_simp)
  have hsum1 : chainSum (fun x y => π * ((f x + f y) * √((y - x) ^ 2 + (f y - f x) ^ 2))) (pts P) =
      frustaArea f P := by rw [chainSum_mul]; rfl
  have hsum2 : chainSum (fun x y => 2 * π * (g x * (y - x))) (pts P) =
      2 * π * chainSum (fun x y => g x * (y - x)) (pts P) := chainSum_mul _ _ _
  rw [hsum1, hsum2] at hclose
  have e1 : π * e * (b - a) = ε / 2 := by rw [he_def]; field_simp
  have e2 : |2 * π * chainSum (fun x y => g x * (y - x)) (pts P) - 2 * π * integral g a b| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc 2 * π * |chainSum (fun x y => g x * (y - x)) (pts P) - integral g a b|
        < 2 * π * (ε / (4 * π)) := by gcongr
      _ = ε / 2 := by field_simp; ring
  calc |frustaArea f P - 2 * π * integral g a b|
      = |(frustaArea f P - 2 * π * chainSum (fun x y => g x * (y - x)) (pts P)) +
          (2 * π * chainSum (fun x y => g x * (y - x)) (pts P) - 2 * π * integral g a b)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith

/-! ## Tools for evaluating the integrals of the problems -/

/-- The Fundamental Theorem with a primitive on the *open* interval: if `F` is continuous on
`[a, b]` with `F' = f` on `(a, b)`, and `f` is continuous at each point of `[a, b]`, then `f` is
integrable and `∫ₐᵇ f = F(b) - F(a)`. -/
theorem ftc_Ioo {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hf : ∀ x ∈ Icc a b, ContinuousAt f x) :
    Integrable f a b ∧ integral f a b = F b - F a := by
  obtain ⟨hi, he⟩ := int_of_contAt hab hf
  refine ⟨hi, he.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF hd ?_)⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab.le]
  exact fun x hx => (hf x hx).continuousWithinAt

/-- `(u √(A² - u²) + A² arcsin(u/A))' = 2 √(A² - u²)` for `|u| < A`. -/
theorem hasDeriv_semi {A u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo (-A) A) :
    HasDerivAt (fun u => u * √(A ^ 2 - u ^ 2) + A ^ 2 * arcsin (u / A)) (2 * √(A ^ 2 - u ^ 2)) u := by
  have hQ : 0 < A ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h1 : HasDerivAt (fun u => A ^ 2 - u ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub (A ^ 2)
  have hu1 : u / A ≠ -1 := by
    intro h; rw [div_eq_iff hA.ne'] at h; linarith [hu.1]
  have hu2 : u / A ≠ 1 := by
    intro h; rw [div_eq_iff hA.ne'] at h; linarith [hu.2]
  have h5 : HasDerivAt (fun u => u * √(A ^ 2 - u ^ 2) + A ^ 2 * arcsin (u / A)) _ u :=
    ((hasDerivAt_id' u).mul (h1.sqrt hQ.ne')).add
      (((Real.hasDerivAt_arcsin hu1 hu2).comp u ((hasDerivAt_id' u).div_const A)).const_mul (A ^ 2))
  have hs : √(1 - (u / A) ^ 2) = √(A ^ 2 - u ^ 2) / A := by
    rw [show 1 - (u / A) ^ 2 = (A ^ 2 - u ^ 2) / A ^ 2 by field_simp, Real.sqrt_div hQ.le,
      Real.sqrt_sq hA.le]
  have hq := Real.sq_sqrt hQ.le
  have hp := Real.sqrt_pos.2 hQ
  convert h5 using 1
  rw [hs]
  field_simp
  linear_combination hq

/-- `((A² - u²) √(A² - u²))' = -3u √(A² - u²)` for `|u| < A`. -/
theorem hasDeriv_cap {A u : ℝ} (hQ : 0 < A ^ 2 - u ^ 2) :
    HasDerivAt (fun u => (A ^ 2 - u ^ 2) * √(A ^ 2 - u ^ 2)) (-3 * u * √(A ^ 2 - u ^ 2)) u := by
  have h1 : HasDerivAt (fun u => A ^ 2 - u ^ 2) (-(2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_sub (A ^ 2)
  have h2 : HasDerivAt (fun u => (A ^ 2 - u ^ 2) * √(A ^ 2 - u ^ 2)) _ u := h1.mul (h1.sqrt hQ.ne')
  have hq := Real.sq_sqrt hQ.le
  have hp := Real.sqrt_pos.2 hQ
  convert h2 using 1
  field_simp
  linear_combination (-u) * hq

/-- `(u √(A² + u²) + A² arsinh(u/A))' = 2 √(A² + u²)`. -/
theorem hasDeriv_hyp {A u : ℝ} (hA : 0 < A) :
    HasDerivAt (fun u => u * √(A ^ 2 + u ^ 2) + A ^ 2 * arsinh (u / A)) (2 * √(A ^ 2 + u ^ 2)) u := by
  have hQ : 0 < A ^ 2 + u ^ 2 := by positivity
  have h1 : HasDerivAt (fun u => A ^ 2 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (A ^ 2)
  have h5 : HasDerivAt (fun u => u * √(A ^ 2 + u ^ 2) + A ^ 2 * arsinh (u / A)) _ u :=
    ((hasDerivAt_id' u).mul (h1.sqrt hQ.ne')).add
    ((((hasDerivAt_id' u).div_const A).arsinh).const_mul (A ^ 2))
  have hs : √(1 + (u / A) ^ 2) = √(A ^ 2 + u ^ 2) / A := by
    rw [show 1 + (u / A) ^ 2 = (A ^ 2 + u ^ 2) / A ^ 2 by field_simp, Real.sqrt_div hQ.le,
      Real.sqrt_sq hA.le]
  have hq := Real.sq_sqrt hQ.le
  have hp := Real.sqrt_pos.2 hQ
  convert h5 using 1
  rw [hs, smul_eq_mul]
  field_simp
  linear_combination hq

/-- A point `(x, y)` lies in the disc of radius `a` iff `|y| ≤ √(a² - x²)`: the chord of the
disc at abscissa `x` has length `2√(a² - x²)`. -/
theorem disc_chord {a x y : ℝ} : x ^ 2 + y ^ 2 ≤ a ^ 2 ↔ x ^ 2 ≤ a ^ 2 ∧ |y| ≤ √(a ^ 2 - x ^ 2) := by
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg y], Real.abs_le_sqrt (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have := (Real.le_sqrt (abs_nonneg y) (by linarith)).mp h2
    rw [sq_abs] at this; linarith

/-! ## Problem 1 -/

/-- Problem 1: the region is bounded by `y = x²` below and `y = x` above for `0 ≤ x ≤ 1`
(the curves meet at `0` and `1`). -/
theorem problem1_region {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : x ^ 2 ≤ x ∧ (x ^ 2 = x ↔ x = 0 ∨ x = 1) := by
  refine ⟨by nlinarith [hx.1, hx.2], ⟨fun h => ?_, ?_⟩⟩
  · have : x * (x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Problem 1(a): revolving the region around the horizontal axis (washers: outer radius `x`,
inner radius `x²`) gives volume `π ∫₀¹ (x² - x⁴) dx = 2π/15`. -/
theorem problem1_a : π * integral (fun x => x ^ 2 - (x ^ 2) ^ 2) 0 1 = 2 * π / 15 := by
  have := ftc_Ioo (F := fun x => x ^ 3 / 3 - x ^ 5 / 5) (f := fun x => x ^ 2 - (x ^ 2) ^ 2)
    (by norm_num : (0:ℝ) < 1) (by fun_prop) (fun x _ => by
      have := ((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 5 x).div_const 5)
      refine this.congr_deriv ?_; push_cast; ring) (fun x _ => by fun_prop)
  rw [this.2]; ring

/-- Problem 1(b): revolving it around the vertical axis (shells of height `x - x²`) gives
volume `2π ∫₀¹ x (x - x²) dx = π/6`. -/
theorem problem1_b : 2 * π * integral (fun x => x * (x - x ^ 2)) 0 1 = π / 6 := by
  have := ftc_Ioo (F := fun x => x ^ 3 / 3 - x ^ 4 / 4) (f := fun x => x * (x - x ^ 2))
    (by norm_num : (0:ℝ) < 1) (by fun_prop) (fun x _ => by
      have := ((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 4)
      refine this.congr_deriv ?_; push_cast; ring) (fun x _ => by fun_prop)
  rw [this.2]; ring

/-! ## Problem 2 -/

/-- Problem 2: the sphere of radius `r` (revolve `f(x) = √(r² - x²)`, `-r ≤ x ≤ r`) has
volume `π ∫₋ᵣʳ f² = 4πr³/3`. -/
theorem problem2 {r : ℝ} (hr : 0 < r) :
    π * integral (fun x => √(r ^ 2 - x ^ 2) ^ 2) (-r) r = 4 / 3 * π * r ^ 3 := by
  have := ftc_Ioo (F := fun x => r ^ 2 * x - x ^ 3 / 3) (f := fun x => √(r ^ 2 - x ^ 2) ^ 2)
    (by linarith : -r < r) (by fun_prop) (fun x hx => by
      rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
      have := ((hasDerivAt_id' x).const_mul (r ^ 2)).sub ((hasDerivAt_pow 3 x).div_const 3)
      refine this.congr_deriv ?_; simp) (fun x _ => by fun_prop)
  rw [this.2]; ring

/-! ## Problem 3 -/

/-- Problem 3: the ellipsoid of revolution `x²/a² + y²/b² ≤ 1` (revolve
`f(x) = b √(1 - x²/a²)`) has volume `π ∫₋ₐᵃ f² = 4πab²/3`. -/
theorem problem3 {a b : ℝ} (ha : 0 < a) :
    π * integral (fun x => (b * √(1 - x ^ 2 / a ^ 2)) ^ 2) (-a) a = 4 / 3 * π * a * b ^ 2 := by
  have := ftc_Ioo (F := fun x => b ^ 2 * (x - x ^ 3 / (3 * a ^ 2)))
    (f := fun x => (b * √(1 - x ^ 2 / a ^ 2)) ^ 2)
    (by linarith : -a < a) (by fun_prop) (fun x hx => by
      have hx2 : x ^ 2 ≤ a ^ 2 := by nlinarith [hx.1, hx.2]
      rw [mul_pow, Real.sq_sqrt (by rw [sub_nonneg, div_le_one (by positivity)]; exact hx2)]
      have := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const (3 * a ^ 2)))).const_mul (b ^ 2)
      refine this.congr_deriv ?_
      field_simp; ring) (fun x _ => by fun_prop)
  rw [this.2]; field_simp; ring

/-! ## Problem 4 -/

/-- Problem 4: the torus obtained by rotating the disc `(x - a)² + y² ≤ b²` (`a > b > 0`)
around the vertical axis.  The shell at radius `x` has height `2√(b² - (x - a)²)`, so the
volume is `2π ∫_{a-b}^{a+b} x · 2√(b² - (x - a)²) dx = 2π²ab²`. -/
theorem problem4 {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    2 * π * integral (fun x => x * (2 * √(b ^ 2 - (x - a) ^ 2))) (a - b) (a + b) =
      2 * π ^ 2 * a * b ^ 2 := by
  set F : ℝ → ℝ := fun x => -(2 / 3) * ((b ^ 2 - (x - a) ^ 2) * √(b ^ 2 - (x - a) ^ 2)) +
    a * ((x - a) * √(b ^ 2 - (x - a) ^ 2) + b ^ 2 * arcsin ((x - a) / b)) with hF
  have := ftc_Ioo (F := F) (f := fun x => x * (2 * √(b ^ 2 - (x - a) ^ 2)))
    (by linarith : a - b < a + b) (by rw [hF]; exact Continuous.continuousOn (by fun_prop))
    (fun x hx => by
      have hu : x - a ∈ Ioo (-b) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hQ : 0 < b ^ 2 - (x - a) ^ 2 := by nlinarith [hu.1, hu.2]
      have h1 := (hasDeriv_cap hQ).comp_sub_const x a
      have h2 := (hasDeriv_semi hb hu).comp_sub_const x a
      have := (h1.const_mul (-(2 / 3))).add (h2.const_mul a)
      refine this.congr_deriv ?_; ring)
    (fun x _ => by fun_prop)
  rw [this.2]
  simp only [hF, add_sub_cancel_left, show a - b - a = -b by ring, neg_sq, sub_self,
    Real.sqrt_zero, mul_zero, zero_mul, zero_add, neg_div, div_self hb.ne', arcsin_one,
    arcsin_neg]
  ring

/-! ## Problem 5 -/

/-- Problem 5: a hole of radius `a` bored through the center of a sphere of radius `2a`.
The remaining solid consists of the shells at radius `x ∈ [a, 2a]` of height
`2√(4a² - x²)`, so its volume is `2π ∫ₐ^{2a} x · 2√(4a² - x²) dx = 4√3 πa³`. -/
theorem problem5 {a : ℝ} (ha : 0 < a) :
    2 * π * integral (fun x => x * (2 * √((2 * a) ^ 2 - x ^ 2))) a (2 * a) =
      4 * √3 * π * a ^ 3 := by
  have := ftc_Ioo (F := fun x => -(2 / 3) * (((2 * a) ^ 2 - x ^ 2) * √((2 * a) ^ 2 - x ^ 2)))
    (f := fun x => x * (2 * √((2 * a) ^ 2 - x ^ 2))) (by linarith : a < 2 * a)
    (Continuous.continuousOn (by fun_prop))
    (fun x hx => by
      have hQ : 0 < (2 * a) ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have := (hasDeriv_cap hQ).const_mul (-(2 / 3))
      refine this.congr_deriv ?_; ring)
    (fun x _ => by fun_prop)
  rw [this.2]
  have e : √((2 * a) ^ 2 - a ^ 2) = √3 * a := by
    rw [show (2 * a) ^ 2 - a ^ 2 = 3 * a ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq ha.le]
  simp only [sub_self, Real.sqrt_zero, mul_zero, e]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf

/-! ## Problem 6 -/

/-- Problem 6 (Figure 14, which the text extraction does not reproduce, is taken to be the
region under `y = sin x`, `0 ≤ x ≤ π`, revolved around the vertical axis).  (a) By the shell method the volume is `2π ∫₀^π x sin x dx = 2π²`.

**Superseded:** this was a wrong reading of the figure. Figure 14 is the region under `cos x`
on `[0, π/2]` revolved around the vertical axis; the problem is done correctly as
`problem6_a_fig` / `problem6_b_fig` in `ChapterFiguresB.lean`. This theorem is kept only as a
(true) computation. -/
theorem problem6_a : 2 * π * integral (fun x => x * Real.sin x) 0 π = 2 * π ^ 2 := by
  have := ftc_Ioo (F := fun x => Real.sin x - x * Real.cos x) (f := fun x => x * Real.sin x)
    pi_pos (by fun_prop) (fun x _ => by
      have := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))
      refine this.congr_deriv ?_; simp) (fun x _ => by fun_prop)
  rw [this.2]; simp; ring

/-- (Superseded wrong reading of Figure 14 — see `problem6_a_fig` / `problem6_b_fig` in
`ChapterFiguresB.lean`, where the region is under `cos x` on `[0, π/2]`.)
Problem 6(b): the horizontal slice at height `y ∈ [0, 1]` is the set of `x ∈ [0, π]` with
`y ≤ sin x`, i.e. `arcsin y ≤ x ≤ π - arcsin y` — a washer with radii `π - arcsin y` and
`arcsin y`. -/
theorem problem6_b_slice {x y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc 0 π) :
    y ≤ Real.sin x ↔ arcsin y ≤ x ∧ x ≤ π - arcsin y := by
  have hyI : y ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have ha0 : 0 ≤ arcsin y := Real.arcsin_nonneg.mpr hy.1
  have ha1 : arcsin y ≤ π / 2 := Real.arcsin_le_pi_div_two y
  rcases le_total x (π / 2) with h | h
  · rw [← Real.arcsin_le_iff_le_sin hyI ⟨by linarith [hx.1, pi_pos], h⟩]
    constructor
    · intro h1; exact ⟨h1, by linarith⟩
    · exact fun h1 => h1.1
  · rw [← Real.sin_pi_sub, ← Real.arcsin_le_iff_le_sin hyI ⟨by linarith [hx.2, pi_pos], by linarith⟩]
    constructor
    · intro h1; exact ⟨by linarith, by linarith⟩
    · intro h1; linarith [h1.2]

/-- Problem 6(b): so the disc (washer) method gives the more complicated integral
`π ∫₀¹ [(π - arcsin y)² - (arcsin y)²] dy`, which is again `2π²`.

**Superseded:** this was a wrong reading of the figure. Figure 14 is the region under `cos x`
on `[0, π/2]` revolved around the vertical axis; the problem is done correctly as
`problem6_a_fig` / `problem6_b_fig` in `ChapterFiguresB.lean`. This theorem is kept only as a
(true) computation. -/
theorem problem6_b :
    π * integral (fun y => (π - arcsin y) ^ 2 - arcsin y ^ 2) 0 1 = 2 * π ^ 2 := by
  have := ftc_Ioo (F := fun y => π ^ 2 * y - 2 * π * (y * arcsin y + √(1 - y ^ 2)))
    (f := fun y => (π - arcsin y) ^ 2 - arcsin y ^ 2) (by norm_num : (0:ℝ) < 1)
    (Continuous.continuousOn (by fun_prop))
    (fun y hy => by
      have hQ : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1 : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * y)) y := by
        simpa using (hasDerivAt_pow 2 y).const_sub 1
      have h2 := (hasDerivAt_id' y).mul (Real.hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2]))
      have h3 := ((hasDerivAt_id' y).const_mul (π ^ 2)).sub ((h2.add (h1.sqrt hQ.ne')).const_mul (2 * π))
      have hp := Real.sqrt_pos.2 hQ
      refine h3.congr_deriv ?_
      field_simp; ring)
    (fun y _ => by fun_prop)
  rw [this.2]; simp; ring

/-! ## Problem 7 -/

/-- The inverse of a strictly increasing function mapping `[a, b]` onto `[f a, f b]` is
continuous on `[f a, f b]`. -/
theorem inv_continuousOn {f g : ℝ → ℝ} {a b : ℝ} (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) :
    ContinuousOn g (Icc (f a) (f b)) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hgy, hfgy⟩ := hg y hy
  set x₀ := g y
  set x₁ := max a (x₀ - ε / 2)
  set x₂ := min b (x₀ + ε / 2)
  have hx₁ : x₁ ∈ Icc a b := ⟨le_max_left _ _, max_le (hgy.1.trans hgy.2) (by linarith [hgy.2])⟩
  have hx₂ : x₂ ∈ Icc a b := ⟨le_min (hgy.1.trans hgy.2) (by linarith [hgy.1]), min_le_left _ _⟩
  -- below: either `x₁ < x₀` (then `f x₁ < y`) or `x₁ = x₀ = a`
  have hlow : ∃ δ₁ > 0, ∀ z ∈ Icc (f a) (f b), y - δ₁ < z → x₀ - ε / 2 ≤ g z := by
    by_cases h : x₁ < x₀
    · have hf1 : f x₁ < y := hfgy ▸ hmono hx₁ hgy h
      refine ⟨y - f x₁, by linarith, fun z hz hzy => ?_⟩
      obtain ⟨hgz, hfgz⟩ := hg z hz
      by_contra hlt
      push_neg at hlt
      have : g z < x₁ := lt_of_lt_of_le hlt (le_max_right _ _)
      have := hmono hgz hx₁ this
      rw [hfgz] at this; linarith
    · refine ⟨1, one_pos, fun z hz _ => ?_⟩
      have : x₀ - ε / 2 ≤ a := by
        have := le_max_right a (x₀ - ε / 2)
        have h2 : x₁ ≤ x₀ := max_le hgy.1 (by linarith)
        have : x₁ = x₀ := le_antisymm h2 (not_lt.mp h)
        by_contra hc; push_neg at hc
        have : x₁ = x₀ - ε / 2 := max_eq_right hc.le
        linarith
      exact this.trans (hg z hz).1.1
  have hhigh : ∃ δ₂ > 0, ∀ z ∈ Icc (f a) (f b), z < y + δ₂ → g z ≤ x₀ + ε / 2 := by
    by_cases h : x₀ < x₂
    · have hf2 : y < f x₂ := hfgy ▸ hmono hgy hx₂ h
      refine ⟨f x₂ - y, by linarith, fun z hz hzy => ?_⟩
      obtain ⟨hgz, hfgz⟩ := hg z hz
      by_contra hlt
      push_neg at hlt
      have : x₂ < g z := lt_of_le_of_lt (min_le_right _ _) hlt
      have := hmono hx₂ hgz this
      rw [hfgz] at this; linarith
    · refine ⟨1, one_pos, fun z hz _ => ?_⟩
      have : b ≤ x₀ + ε / 2 := by
        have h2 : x₀ ≤ x₂ := le_min hgy.2 (by linarith)
        by_contra hc; push_neg at hc
        have h3 : x₂ = x₀ + ε / 2 := min_eq_right hc.le
        have h4 : x₂ = x₀ := le_antisymm (not_lt.mp h) h2
        linarith
      exact (hg z hz).1.2.trans this
  obtain ⟨δ₁, hδ₁, h₁⟩ := hlow
  obtain ⟨δ₂, hδ₂, h₂⟩ := hhigh
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hzd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hzd
  have l1 := h₁ z hz (by linarith [min_le_left δ₁ δ₂])
  have l2 := h₂ z hz (by linarith [min_le_right δ₁ δ₂])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Problem 7.** If `f` is increasing (one-one) with a continuous derivative on `[a, b]` and
`g = f⁻¹` on `[f(a), f(b)]`, then comparing the disc and shell methods,
`π b f(b)² - π a f(a)² - π ∫ₐᵇ f² = 2π ∫_{f(a)}^{f(b)} y f⁻¹(y) dy`.  (Proof: substituting
`y = f(x)` gives `∫ y f⁻¹(y) dy = ∫ x f(x) f'(x) dx`, and `(x f(x)²/2)' = f²/2 + x f f'` — the
integration by parts behind the formula for `∫ f⁻¹` of Problem 19-15.) -/
theorem problem7 {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc' : Chapter07.ContinuousOnIcc f' a b)
    (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b ∧ f (g y) = y) :
    π * b * f b ^ 2 - π * a * f a ^ 2 - π * integral (fun x => f x ^ 2) a b =
      2 * π * integral (fun y => y * g y) (f a) (f b) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hfab : f a < f b := hmono haI hbI hab
  have hfI : ∀ x ∈ Icc a b, f x ∈ Icc (f a) (f b) := fun x hx =>
    ⟨hmono.monotoneOn haI hx hx.1, hmono.monotoneOn hx hbI hx.2⟩
  have hgf : ∀ x ∈ Icc a b, g (f x) = x := fun x hx =>
    hmono.injOn (hg _ (hfI x hx)).1 hx (hg _ (hfI x hx)).2
  have hfc : Chapter07.ContinuousOnIcc f a b := fun x hx => Chapter09.theorem1 ⟨_, hd x hx⟩
  -- the right side as a Mathlib integral
  have hgc := inv_continuousOn hmono hg
  have hGc : ContinuousOn (fun y => y * g y) (Icc (f a) (f b)) := continuousOn_id.mul hgc
  have hgmono : MonotoneOn g (Icc (f a) (f b)) := fun u hu v hv huv => by
    by_contra h; push_neg at h
    have := hmono.monotoneOn (hg v hv).1 (hg u hu).1 h.le
    rw [(hg u hu).2, (hg v hv).2] at this
    rcases eq_or_lt_of_le huv with rfl | huv'
    · exact lt_irrefl _ h
    · linarith
  have hGint : Integrable (fun y => y * g y) (f a) (f b) :=
    problem38 hfab (integral_id hfab).1 (problem20_c hgmono hfab)
  have hR : integral (fun y => y * g y) (f a) (f b) = ∫ y in (f a)..(f b), y * g y :=
    integral_eq_intervalIntegral hfab hGint
      (hGc.intervalIntegrable_of_Icc hfab.le)
  -- change of variables `y = f(x)`
  have hsubst := intervalIntegral.integral_comp_mul_deriv' (f := f) (f' := f')
    (g := fun y => y * g y) (a := a) (b := b)
    (fun x hx => Bridge.to_hasDerivAt (hd x (by rwa [uIcc_of_le hab.le] at hx)))
    (fun x hx => (Bridge.to_continuousAt (hc' x (by rwa [uIcc_of_le hab.le] at hx))).continuousWithinAt)
    (hGc.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact hfI x (by rwa [uIcc_of_le hab.le] at hx)))
  have hL : (∫ x in a..b, ((fun y => y * g y) ∘ f) x * f' x) = ∫ x in a..b, x * f x * f' x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    simp only [Function.comp, hgf x hx]; ring
  have hcont3 : ∀ x ∈ Icc a b, ContinuousAt (fun x => x * f x * f' x) x := fun x hx =>
    (continuousAt_id.mul (Bridge.to_continuousAt (hfc x hx))).mul (Bridge.to_continuousAt (hc' x hx))
  obtain ⟨h3int, h3eq⟩ := int_of_contAt hab hcont3
  -- `(x f(x)²/2)' = f(x)²/2 + x f(x) f'(x)`
  have hcont2 : ∀ x ∈ Icc a b, ContinuousAt (fun x => f x ^ 2 / 2) x := fun x hx =>
    ((Bridge.to_continuousAt (hfc x hx)).pow 2).div_const 2
  obtain ⟨h2int, -⟩ := int_of_contAt hab hcont2
  have hsum : integral (fun x => f x ^ 2 / 2 + x * f x * f' x) a b = b * f b ^ 2 / 2 - a * f a ^ 2 / 2 := by
    have := Chapter14.corollary (f := fun x => f x ^ 2 / 2 + x * f x * f' x)
      (g := fun x => x * f x ^ 2 / 2) hab
      (fun x hx => Bridge.of_continuousAt ((hcont2 x hx).add (hcont3 x hx)))
      (fun x hx => Bridge.of_hasDerivAt (by
        have := ((hasDerivAt_id' x).mul ((Bridge.to_hasDerivAt (hd x hx)).pow 2)).div_const 2
        refine this.congr_deriv ?_; simp; ring))
    rw [this]
  rw [(Chapter13.theorem5 hab h2int h3int).2] at hsum
  have hhalf := (Chapter13.theorem6 hab (integrable_sq hab (Chapter13.theorem3 hab hfc)) (1 / 2)).2
  rw [show (fun x => f x ^ 2 / 2) = fun x => 1 / 2 * f x ^ 2 by funext x; ring, hhalf] at hsum
  rw [hR, ← hsubst, hL, ← h3eq]
  linear_combination (-2 * π) * hsum

/-! ## Problem 8 -/

/-- `∫₋ₐᵃ (a² - x²) dx = 4a³/3`. -/
theorem integral_cap {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => a ^ 2 - x ^ 2) (-a) a ∧ integral (fun x => a ^ 2 - x ^ 2) (-a) a = 4 / 3 * a ^ 3 := by
  have := ftc_Ioo (F := fun x => a ^ 2 * x - x ^ 3 / 3) (f := fun x => a ^ 2 - x ^ 2)
    (by linarith : -a < a) (by fun_prop) (fun x _ => by
      have := ((hasDerivAt_id' x).const_mul (a ^ 2)).sub ((hasDerivAt_pow 3 x).div_const 3)
      refine this.congr_deriv ?_; simp) (fun x _ => by fun_prop)
  exact ⟨this.1, by rw [this.2]; ring⟩

/-- On `[-a, a]`, `(2√(a² - x²))² = 4(a² - x²)`, so the integrals agree. -/
theorem integral_chord_sq {a c : ℝ} (ha : 0 < a) :
    integral (fun x => c * (2 * √(a ^ 2 - x ^ 2)) ^ 2) (-a) a = c * (16 / 3 * a ^ 3) := by
  have hcap := integral_cap ha
  have h := (Chapter13.theorem6 (by linarith : -a < a) hcap.1 (4 * c))
  have e := integral_congr_Ioo (g := fun x => c * (2 * √(a ^ 2 - x ^ 2)) ^ 2)
    (by linarith : -a < a) h.1 (fun x hx => by
      show c * (2 * √(a ^ 2 - x ^ 2)) ^ 2 = 4 * c * (a ^ 2 - x ^ 2)
      rw [mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]; ring)
  rw [e.2, h.2, hcap.2]; ring

/-- Problem 8(a): the solid over the disc of radius `a` whose sections perpendicular to the
diameter `AB` are squares.  The section at `x` is a square on the chord of length
`2√(a² - x²)` (`disc_chord`), so the volume is `∫₋ₐᵃ (2√(a² - x²))² dx = 16a³/3`. -/
theorem problem8_a {a : ℝ} (ha : 0 < a) :
    integral (fun x => (2 * √(a ^ 2 - x ^ 2)) ^ 2) (-a) a = 16 / 3 * a ^ 3 := by
  have := integral_chord_sq (c := 1) ha
  simpa using this

/-- Problem 8(b): with equilateral triangles (area `(√3/4) s²` on a side `s`) the volume is
`∫₋ₐᵃ (√3/4)(2√(a² - x²))² dx = 4√3 a³/3`. -/
theorem problem8_b {a : ℝ} (ha : 0 < a) :
    integral (fun x => √3 / 4 * (2 * √(a ^ 2 - x ^ 2)) ^ 2) (-a) a = 4 * √3 / 3 * a ^ 3 := by
  rw [integral_chord_sq ha]; ring

/-- Area of the equilateral triangle of side `s`: base `s`, altitude `(√3/2) s`. -/
theorem equilateral_area (s : ℝ) : 1 / 2 * s * (√3 / 2 * s) = √3 / 4 * s ^ 2 := by ring

/-! ## Problem 9 -/

/-- Problem 9: a pyramid of height `h` with base of area `A`.  The section at distance `y` from
the apex is similar to the base with ratio `y/h`, of area `A (y/h)²`, so the volume is
`∫₀ʰ A (y/h)² dy = Ah/3`. -/
theorem problem9 {A h : ℝ} (hh : 0 < h) : integral (fun y => A * (y / h) ^ 2) 0 h = A * h / 3 := by
  have := ftc_Ioo (F := fun y => A * y ^ 3 / (3 * h ^ 2)) (f := fun y => A * (y / h) ^ 2) hh
    (by fun_prop) (fun y _ => by
      have := ((hasDerivAt_pow 3 y).const_mul A).div_const (3 * h ^ 2)
      refine this.congr_deriv ?_; field_simp; ring) (fun y _ => by fun_prop)
  rw [this.2]; field_simp; ring

/-! ## Problem 10 -/

/-- Problem 10: the intersection of the solid cylinders `x² + z² ≤ r²` and `y² + z² ≤ r²`.
Its section by the horizontal plane at height `z` is the square
`|x|, |y| ≤ √(r² - z²)` (empty for `|z| > r`). -/
theorem problem10_section {r x y z : ℝ} :
    (x ^ 2 + z ^ 2 ≤ r ^ 2 ∧ y ^ 2 + z ^ 2 ≤ r ^ 2) ↔
      z ^ 2 ≤ r ^ 2 ∧ |x| ≤ √(r ^ 2 - z ^ 2) ∧ |y| ≤ √(r ^ 2 - z ^ 2) := by
  rw [show x ^ 2 + z ^ 2 = z ^ 2 + x ^ 2 by ring, show y ^ 2 + z ^ 2 = z ^ 2 + y ^ 2 by ring,
    disc_chord, disc_chord]
  tauto

/-- Problem 10: hence the volume is `∫₋ᵣʳ (2√(r² - z²))² dz = 16r³/3`. -/
theorem problem10 {r : ℝ} (hr : 0 < r) :
    integral (fun z => (2 * √(r ^ 2 - z ^ 2)) ^ 2) (-r) r = 16 / 3 * r ^ 3 :=
  problem8_a hr

/-! ## Problem 11 -/

/-- The upper semicircle `f(x) = √(r² - x²)` and its derivative `f'(x) = -x/√(r² - x²)`. -/
noncomputable def sphereF (r x : ℝ) : ℝ := √(r ^ 2 - x ^ 2)
noncomputable def sphereF' (r x : ℝ) : ℝ := -x / √(r ^ 2 - x ^ 2)

theorem sphereF_deriv {r x : ℝ} (hx : x ∈ Ioo (-r) r) :
    HasDerivAtPoint (sphereF r) x (sphereF' r x) := by
  have hQ : 0 < r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun u => r ^ 2 - u ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (r ^ 2)
  apply Bridge.of_hasDerivAt
  show HasDerivAt (fun u => √(r ^ 2 - u ^ 2)) (-x / √(r ^ 2 - x ^ 2)) x
  refine (h1.sqrt hQ.ne').congr_deriv ?_
  field_simp

/-- On `(-r, r)`, `f √(1 + f'²) = r`. -/
theorem sphere_integrand {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (-r) r) :
    sphereF r x * √(1 + sphereF' r x ^ 2) = r := by
  have hQ : 0 < r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  unfold sphereF sphereF'
  rw [← Real.sqrt_mul hQ.le, div_pow, Real.sq_sqrt hQ.le]
  rw [show (r ^ 2 - x ^ 2) * (1 + (-x) ^ 2 / (r ^ 2 - x ^ 2)) = r ^ 2 by field_simp; ring,
    Real.sqrt_sq hr.le]

/-- Problem 11(b): the zone of the sphere between two parallel planes at distance `h = d - c`
has area `2π ∫_c^d f √(1 + f'²) = 2πrh`, whatever the position of the planes. -/
theorem problem11_b {r c d : ℝ} (hr : 0 < r) (hc : -r ≤ c) (hcd : c < d) (hd : d ≤ r) :
    2 * π * integral (fun x => sphereF r x * √(1 + sphereF' r x ^ 2)) c d = 2 * π * r * (d - c) := by
  have hk := integral_const hcd r
  have e := integral_congr_Ioo (g := fun x => sphereF r x * √(1 + sphereF' r x ^ 2)) hcd hk.1
    (fun x hx => sphere_integrand hr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [e.2, hk.2]; ring

/-- Problem 11(a): the sphere of radius `r` has surface area `4πr²`. -/
theorem problem11_a {r : ℝ} (hr : 0 < r) :
    2 * π * integral (fun x => sphereF r x * √(1 + sphereF' r x ^ 2)) (-r) r = 4 * π * r ^ 2 := by
  rw [problem11_b hr le_rfl (by linarith) le_rfl]; ring

/-! ## Problem 12 -/

/-- The ellipse `x²/a² + y²/b² = 1`: `f(x) = b√(1 - x²/a²)`, `f'(x) = -(bx/a²)/√(1 - x²/a²)`. -/
noncomputable def ellF (a b x : ℝ) : ℝ := b * √(1 - x ^ 2 / a ^ 2)
noncomputable def ellF' (a b x : ℝ) : ℝ := -(b * x / a ^ 2) / √(1 - x ^ 2 / a ^ 2)

theorem ellF_deriv {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    HasDerivAtPoint (ellF a b) x (ellF' a b x) := by
  have hW : 0 < 1 - x ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun u => 1 - u ^ 2 / a ^ 2) (-(2 * x / a ^ 2)) x := by
    have := ((hasDerivAt_pow 2 x).div_const (a ^ 2)).const_sub 1
    refine this.congr_deriv ?_; norm_num
  apply Bridge.of_hasDerivAt
  show HasDerivAt (fun u => b * √(1 - u ^ 2 / a ^ 2)) (-(b * x / a ^ 2) / √(1 - x ^ 2 / a ^ 2)) x
  refine ((h1.sqrt hW.ne').const_mul b).congr_deriv ?_
  field_simp

/-- On `(-a, a)`, `f √(1 + f'²) = (b/a²) √(a⁴ - (a² - b²) x²)`. -/
theorem ell_integrand {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (-a) a) :
    ellF a b x * √(1 + ellF' a b x ^ 2) = b / a ^ 2 * √(a ^ 4 - (a ^ 2 - b ^ 2) * x ^ 2) := by
  have hW : 0 < 1 - x ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith [hx.1, hx.2]
  have hs := Real.sq_sqrt hW.le
  have hp := Real.sqrt_pos.2 hW
  have hne : a ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  unfold ellF ellF'
  rw [← Real.sqrt_sq (show 0 ≤ b * √(1 - x ^ 2 / a ^ 2) by positivity),
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (show 0 ≤ b / a ^ 2 by positivity),
    ← Real.sqrt_mul (by positivity)]
  congr 1
  rw [mul_pow, div_pow, div_pow, hs]
  field_simp
  ring

/-- The ellipsoid integrand is continuous. -/
theorem ell_cont (a b c : ℝ) : Continuous (fun x : ℝ => b / a ^ 2 * √(a ^ 4 - c * x ^ 2)) := by
  fun_prop

/-- Problem 12(a), prolate case `0 < b < a`: with eccentricity `e = √(a² - b²)/a`, the
ellipsoid of revolution has area `2πb² + 2πab·arcsin(e)/e`. -/
theorem problem12_a_prolate {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    2 * π * integral (fun x => ellF a b x * √(1 + ellF' a b x ^ 2)) (-a) a =
      2 * π * b ^ 2 + 2 * π * a * b * (arcsin (√(a ^ 2 - b ^ 2) / a) / (√(a ^ 2 - b ^ 2) / a)) := by
  have ha : 0 < a := hb.trans hba
  obtain ⟨k, hk⟩ : ∃ k, k = √(a ^ 2 - b ^ 2) := ⟨_, rfl⟩
  rw [← hk]
  have hk2 : k ^ 2 = a ^ 2 - b ^ 2 := by rw [hk]; exact Real.sq_sqrt (by nlinarith)
  have hk0 : 0 < k := by rw [hk]; exact Real.sqrt_pos.2 (by nlinarith)
  have hka : k < a := by nlinarith
  obtain ⟨A, hAd⟩ : ∃ A, A = a ^ 2 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAd]; positivity
  have hmain := ftc_Ioo
    (F := fun x => b / a ^ 2 * ((k * x * √(A ^ 2 - (k * x) ^ 2) + A ^ 2 * arcsin (k * x / A)) / (2 * k)))
    (f := fun x => b / a ^ 2 * √(a ^ 4 - (a ^ 2 - b ^ 2) * x ^ 2)) (by linarith : -a < a)
    (Continuous.continuousOn (by fun_prop))
    (fun x hx => by
      have hu : k * x ∈ Ioo (-A) A := by
        rw [hAd]; constructor <;> nlinarith [hx.1, hx.2, mul_lt_mul_of_pos_left hka hk0]
      have h0 : HasDerivAt (fun x => k * x * √(A ^ 2 - (k * x) ^ 2) + A ^ 2 * arcsin (k * x / A)) _ x :=
        (hasDeriv_semi hA hu).comp x ((hasDerivAt_id' x).const_mul k)
      refine ((h0.div_const (2 * k)).const_mul (b / a ^ 2)).congr_deriv ?_
      rw [show a ^ 4 - (a ^ 2 - b ^ 2) * x ^ 2 = A ^ 2 - (k * x) ^ 2 by rw [hAd, mul_pow, hk2]; ring]
      field_simp)
    (fun x _ => (ell_cont a b _).continuousAt)
  have e := integral_congr_Ioo (g := fun x => ellF a b x * √(1 + ellF' a b x ^ 2))
    (by linarith : -a < a) hmain.1 (fun x hx => ell_integrand ha hb hx)
  rw [e.2, hmain.2]
  have hsq : √(A ^ 2 - (k * a) ^ 2) = a * b := by
    rw [show A ^ 2 - (k * a) ^ 2 = (a * b) ^ 2 by rw [hAd, mul_pow, hk2]; ring,
      Real.sqrt_sq (by positivity)]
  have hsq' : √(A ^ 2 - (k * -a) ^ 2) = a * b := by rw [show (k * -a) ^ 2 = (k * a) ^ 2 by ring, hsq]
  have harc : arcsin (k * a / A) = arcsin (k / a) := by congr 1; rw [hAd]; field_simp
  rw [hsq, hsq', show k * -a / A = -(k * a / A) by ring, arcsin_neg, harc, hAd]
  field_simp
  ring

/-- Problem 12(a), oblate case `0 < a < b`: with `e = √(b² - a²)/a`, the area is
`2πb² + 2πab·arsinh(e)/e` (`arsinh e = log(e + √(1 + e²))`). -/
theorem problem12_a_oblate {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 * π * integral (fun x => ellF a b x * √(1 + ellF' a b x ^ 2)) (-a) a =
      2 * π * b ^ 2 + 2 * π * a * b * (arsinh (√(b ^ 2 - a ^ 2) / a) / (√(b ^ 2 - a ^ 2) / a)) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨k, hk⟩ : ∃ k, k = √(b ^ 2 - a ^ 2) := ⟨_, rfl⟩
  rw [← hk]
  have hk2 : k ^ 2 = b ^ 2 - a ^ 2 := by rw [hk]; exact Real.sq_sqrt (by nlinarith)
  have hk0 : 0 < k := by rw [hk]; exact Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨A, hAd⟩ : ∃ A, A = a ^ 2 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAd]; positivity
  have hmain := ftc_Ioo
    (F := fun x => b / a ^ 2 * ((k * x * √(A ^ 2 + (k * x) ^ 2) + A ^ 2 * arsinh (k * x / A)) / (2 * k)))
    (f := fun x => b / a ^ 2 * √(a ^ 4 - (a ^ 2 - b ^ 2) * x ^ 2)) (by linarith : -a < a)
    (Continuous.continuousOn (continuous_const.mul ((((continuous_const.mul continuous_id).mul
      (by fun_prop)).add (continuous_const.mul (Real.continuous_arsinh.comp (by fun_prop)))).div_const _)))
    (fun x hx => by
      have h0 : HasDerivAt (fun x => k * x * √(A ^ 2 + (k * x) ^ 2) + A ^ 2 * arsinh (k * x / A)) _ x :=
        (hasDeriv_hyp hA (u := k * x)).comp x ((hasDerivAt_id' x).const_mul k)
      refine ((h0.div_const (2 * k)).const_mul (b / a ^ 2)).congr_deriv ?_
      rw [show a ^ 4 - (a ^ 2 - b ^ 2) * x ^ 2 = A ^ 2 + (k * x) ^ 2 by rw [hAd, mul_pow, hk2]; ring]
      field_simp)
    (fun x _ => (ell_cont a b _).continuousAt)
  have e := integral_congr_Ioo (g := fun x => ellF a b x * √(1 + ellF' a b x ^ 2))
    (by linarith : -a < a) hmain.1 (fun x hx => ell_integrand ha hb hx)
  rw [e.2, hmain.2]
  have hsq : √(A ^ 2 + (k * a) ^ 2) = a * b := by
    rw [show A ^ 2 + (k * a) ^ 2 = (a * b) ^ 2 by rw [hAd, mul_pow, hk2]; ring,
      Real.sqrt_sq (by positivity)]
  have hsq' : √(A ^ 2 + (k * -a) ^ 2) = a * b := by rw [show (k * -a) ^ 2 = (k * a) ^ 2 by ring, hsq]
  have harc : arsinh (k * a / A) = arsinh (k / a) := by congr 1; rw [hAd]; field_simp
  rw [hsq, hsq', show k * -a / A = -(k * a / A) by ring, arsinh_neg, harc, hAd]
  field_simp
  ring

/-- Problem 12(a), the case `a = b`: the sphere, of area `4πa²`. -/
theorem problem12_a_sphere {a : ℝ} (ha : 0 < a) :
    2 * π * integral (fun x => ellF a a x * √(1 + ellF' a a x ^ 2)) (-a) a = 4 * π * a ^ 2 := by
  have hk := integral_const (by linarith : -a < a) a
  have e := integral_congr_Ioo (g := fun x => ellF a a x * √(1 + ellF' a a x ^ 2))
    (by linarith : -a < a) hk.1 (fun x hx => by
      rw [ell_integrand ha ha hx, sub_self, zero_mul, sub_zero,
        show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      field_simp)
  rw [e.2, hk.2]; ring

/-- The torus of Problem 4, rotated about the horizontal axis instead: the circle
`x² + (y - a)² = b²` consists of the graphs of `a ± √(b² - x²)`. -/
noncomputable def torusUp (a b x : ℝ) : ℝ := a + √(b ^ 2 - x ^ 2)
noncomputable def torusDown (a b x : ℝ) : ℝ := a - √(b ^ 2 - x ^ 2)

theorem torus_derivs {a b x : ℝ} (hx : x ∈ Ioo (-b) b) :
    HasDerivAtPoint (torusUp a b) x (-x / √(b ^ 2 - x ^ 2)) ∧
      HasDerivAtPoint (torusDown a b) x (x / √(b ^ 2 - x ^ 2)) := by
  have h := sphereF_deriv hx
  have hu := Chapter10.theorem3 (hasDeriv_const a x) h
  have hd := Chapter10.sub_deriv (hasDeriv_const a x) h
  unfold sphereF' at hu hd
  rw [zero_add] at hu
  rw [zero_sub, neg_div, neg_neg] at hd
  exact ⟨hu, hd⟩

/-- The torus surface integrand `f₊ √(1 + f₊'²) + f₋ √(1 + f₋'²)`. -/
noncomputable def torusIntegrand (a b x : ℝ) : ℝ :=
  torusUp a b x * √(1 + (-x / √(b ^ 2 - x ^ 2)) ^ 2) +
    torusDown a b x * √(1 + (x / √(b ^ 2 - x ^ 2)) ^ 2)

theorem torus_integrand_eq {a b x : ℝ} (hb : 0 < b) (hx : x ∈ Ioo (-b) b) :
    torusIntegrand a b x = 2 * a * b / √(b ^ 2 - x ^ 2) := by
  have hQ : 0 < b ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hp := Real.sqrt_pos.2 hQ
  have hs : √(1 + (x / √(b ^ 2 - x ^ 2)) ^ 2) = b / √(b ^ 2 - x ^ 2) := by
    rw [div_pow, Real.sq_sqrt hQ.le,
      show 1 + x ^ 2 / (b ^ 2 - x ^ 2) = b ^ 2 / (b ^ 2 - x ^ 2) by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  unfold torusIntegrand torusUp torusDown
  rw [neg_div, neg_sq, hs]
  field_simp; ring

/-- Problem 12(b): the surface area of the torus.  The integrand `2ab/√(b² - x²)` is unbounded,
so the area is the improper integral
`lim_{c → b⁻} 2π ∫₋꜀ᶜ (f₊ √(1 + f₊'²) + f₋ √(1 + f₋'²)) = 4π²ab`. -/
theorem problem12_b {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    ApproachesBelow (fun c => 2 * π * integral (torusIntegrand a b) (-c) c) b (4 * π ^ 2 * a * b) := by
  -- for `0 < c < b` the integral is `8πab arcsin(c/b)`
  have hval : ∀ c, 0 < c → c < b →
      2 * π * integral (torusIntegrand a b) (-c) c = 8 * π * a * b * arcsin (c / b) := by
    intro c hc hcb
    have hmain := ftc_Ioo (F := fun x => 2 * a * b * arcsin (x / b))
      (f := fun x => 2 * a * b / √(b ^ 2 - x ^ 2)) (by linarith : -c < c)
      (Continuous.continuousOn (by fun_prop))
      (fun x hx => by
        have hx' : x ∈ Ioo (-b) b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hQ : 0 < b ^ 2 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        have hu1 : x / b ≠ -1 := by intro h; rw [div_eq_iff hb.ne'] at h; linarith [hx'.1]
        have hu2 : x / b ≠ 1 := by intro h; rw [div_eq_iff hb.ne'] at h; linarith [hx'.2]
        have := ((Real.hasDerivAt_arcsin hu1 hu2).comp x ((hasDerivAt_id' x).div_const b)).const_mul (2 * a * b)
        refine this.congr_deriv ?_
        have hs : √(1 - (x / b) ^ 2) = √(b ^ 2 - x ^ 2) / b := by
          rw [show 1 - (x / b) ^ 2 = (b ^ 2 - x ^ 2) / b ^ 2 by field_simp, Real.sqrt_div hQ.le,
            Real.sqrt_sq hb.le]
        rw [hs]
        have hp := Real.sqrt_pos.2 hQ
        field_simp)
      (fun x hx => by
        have hQ : 0 < b ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact continuousAt_const.div (by fun_prop) (Real.sqrt_pos.2 hQ).ne')
    have e := integral_congr_Ioo (g := torusIntegrand a b) (by linarith : -c < c) hmain.1
      (fun x hx => torus_integrand_eq hb ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [e.2, hmain.2, neg_div, arcsin_neg]; ring
  intro ε hε
  have hcont : ContinuousAt (fun c => 8 * π * a * b * arcsin (c / b)) b := by fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min δ b, lt_min hδ hb, fun c h1 h2 => ?_⟩
  have hcb : c < b := by linarith
  have hc : 0 < c := by linarith [min_le_right δ b]
  show |2 * π * integral (torusIntegrand a b) (-c) c - 4 * π ^ 2 * a * b| < ε
  rw [hval c hc hcb]
  have := h (x := c) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left δ b])
  rw [Real.dist_eq, div_self hb.ne', arcsin_one] at this
  convert this using 2; ring

/-! ## Problem 13 -/

/-- `∫₁ᴺ (1/x)² dx = 1 - 1/N`. -/
theorem integral_inv_sq {N : ℝ} (hN : 1 < N) :
    Integrable (fun x => (1 / x) ^ 2) 1 N ∧ integral (fun x => (1 / x) ^ 2) 1 N = 1 - 1 / N := by
  have := ftc_Ioo (F := fun x => -x⁻¹) (f := fun x => (1 / x) ^ 2) hN
    (fun x hx => (continuousAt_id.inv₀ (by linarith [hx.1] : x ≠ 0)).neg.continuousWithinAt)
    (fun x hx => by
      have hx0 : x ≠ 0 := by linarith [hx.1]
      refine (hasDerivAt_inv hx0).neg.congr_deriv ?_
      field_simp)
    (fun x hx => (continuousAt_const.div continuousAt_id (by linarith [hx.1] : x ≠ 0)).pow 2)
  exact ⟨this.1, by rw [this.2]; ring⟩

/-- Problem 13(a): the "infinite trumpet" (revolve `f(x) = 1/x`, `x ≥ 1`) has finite volume:
`lim_{N→∞} π ∫₁ᴺ (1/x)² dx = π`. -/
theorem problem13_a : ApproachesAtTop (fun N => π * integral (fun x => (1 / x) ^ 2) 1 N) π := by
  intro ε hε
  refine ⟨max 1 (π / ε), fun N hN => ?_⟩
  have hN1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNe : π / ε < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN0 : 0 < N := by linarith
  show |π * integral (fun x => (1 / x) ^ 2) 1 N - π| < ε
  rw [(integral_inv_sq hN1).2, show π * (1 - 1 / N) - π = -(π / N) by ring, abs_neg,
    abs_of_pos (by positivity), div_lt_iff₀ hN0]
  rw [div_lt_iff₀ hε] at hNe; linarith

/-- `(1/x)' = -1/x²`. -/
theorem inv_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAtPoint (fun x => 1 / x) x (-1 / x ^ 2) := by
  apply Bridge.of_hasDerivAt
  simp only [one_div]
  refine (hasDerivAt_inv hx).congr_deriv ?_
  ring

/-- Problem 13(b): the surface area `2π ∫₁ᴺ (1/x) √(1 + (-1/x²)²) dx ≥ 2π ∫₁ᴺ dx/x = 2π log N`
is unbounded as `N → ∞`. -/
theorem problem13_b :
    ApproachesInfinityAtTop (fun N => 2 * π * integral (fun x => 1 / x * √(1 + (-1 / x ^ 2) ^ 2)) 1 N) := by
  intro M
  refine ⟨max 1 (Real.exp (M / (2 * π))), fun N hN => ?_⟩
  have hN1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNe : Real.exp (M / (2 * π)) < N := lt_of_le_of_lt (le_max_right _ _) hN
  show M < 2 * π * integral (fun x => 1 / x * √(1 + (-1 / x ^ 2) ^ 2)) 1 N
  have hc1 : ∀ x ∈ Icc 1 N, ContinuousAt (fun x : ℝ => 1 / x) x := fun x hx =>
    continuousAt_const.div continuousAt_id (by linarith [hx.1])
  have hi1 := (int_of_contAt hN1 hc1).1
  have hi2 := (int_of_contAt (f := fun x => 1 / x * √(1 + (-1 / x ^ 2) ^ 2)) hN1 (fun x hx => by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (continuousAt_const.div continuousAt_id hx0).mul ((((continuousAt_const.div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hx0)).pow 2).const_add 1).sqrt))).1
  have hle := Chapter13.problem13_b hN1 hi2 hi1 (fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have : 1 ≤ √(1 + (-1 / x ^ 2) ^ 2) := by
      rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (-1 / x ^ 2)])
    have h1x : 0 < 1 / x := by positivity
    nlinarith)
  have hlog : integral (fun x => 1 / x) 1 N = Real.log N := Chapter18.logS_eq (by linarith)
  rw [hlog] at hle
  have : M / (2 * π) < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hNe
  rw [div_lt_iff₀ (by positivity)] at this
  nlinarith [pi_pos]

/-- Problem 13(c): how can a finite amount of paint coat an infinite surface?  It cannot, if
"coating" means a layer of some fixed thickness `t > 0`: such a layer on the trumpet from `1` to
`N` has volume `π ∫₁ᴺ ((1/x + t)² - (1/x)²) dx ≥ π t² (N - 1)`, which is unbounded; and inside the
trumpet there is no room for a layer of thickness `t` beyond `x = 1/t`, where the radius `1/x`
is already `< t`.  The finite amount of paint filling the trumpet is spread ever thinner. -/
theorem problem13_c {t : ℝ} (ht : 0 < t) :
    ApproachesInfinityAtTop (fun N => π * integral (fun x => (1 / x + t) ^ 2 - (1 / x) ^ 2) 1 N) ∧
      ∀ x, 1 / t < x → 1 / x < t := by
  constructor
  · intro M
    refine ⟨max 1 (1 + M / (π * t ^ 2)), fun N hN => ?_⟩
    have hN1 : 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hNM : 1 + M / (π * t ^ 2) < N := lt_of_le_of_lt (le_max_right _ _) hN
    show M < π * integral (fun x => (1 / x + t) ^ 2 - (1 / x) ^ 2) 1 N
    have hc : ∀ x ∈ Icc 1 N, ContinuousAt (fun x : ℝ => (1 / x + t) ^ 2 - (1 / x) ^ 2) x := fun x hx =>
      have h := continuousAt_const.div continuousAt_id (show x ≠ 0 by linarith [hx.1])
      ((h.add continuousAt_const).pow 2).sub (h.pow 2)
    have hi := (int_of_contAt hN1 hc).1
    have hk := integral_const hN1 (t ^ 2)
    have hle := Chapter13.problem13_b hN1 hi hk.1 (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      have : 0 < 1 / x := by positivity
      nlinarith)
    rw [hk.2] at hle
    have : M < π * (t ^ 2 * (N - 1)) := by
      have h2 : M / (π * t ^ 2) < N - 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h2; linarith
    have := mul_le_mul_of_nonneg_left hle pi_pos.le
    linarith
  · intro x hx
    have hx0 : 0 < x := lt_trans (by positivity) hx
    rw [div_lt_iff₀ hx0]
    rw [div_lt_iff₀ ht] at hx; linarith

end Appendix
end Chapter19
end Spivak
