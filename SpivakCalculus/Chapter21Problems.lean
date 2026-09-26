/-
# Spivak, *Calculus*, Chapter 21: Problems

* **Algebraic numbers.**  `Algebraic x` is Spivak's definition (`aₙxⁿ + ⋯ + a₀ = 0` for
  integers `aᵢ`, not all `0`); `algebraic_iff` identifies it with Mathlib's
  `IsAlgebraic ℤ x`.
* Problem 1: `√α`, `α + r`, `αr` are algebraic (`problem1_a`, `problem1_b_add`,
  `problem1_b_mul`).
* Problem 2: explicit quartic equations (`problem2_i`, `problem2_ii`, `problem2_ii'`).
* Problem 3: Liouville's inequality (`problem3_a`, `problem3_b`, `problem3_c`,
  `problem3_c_const`).
* Problem 4: `0.110001000…` (ones in the `n!`-th places) is transcendental (`problem4`).
* Problem 5: countable sets (`SeqCountable`, Spivak's "can be arranged in a sequence").
* Problem 6: Cantor's diagonal argument (`problem6`, `problem6_uncountable`).
* Problem 7: discontinuities of a nondecreasing function (`problem7_a`, `problem7_b`).
* Problem 8: functions all of whose points are local maxima (`problem8_a/b/c`).
-/
import SpivakCalculus.Chapter21

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter21

open Set Chapter05 Chapter06 Chapter09 Chapter11 Real Polynomial Filter Topology
open scoped Nat

/-! ## Algebraic numbers -/

/-- Spivak's definition: `x` is **algebraic** if it satisfies an equation
`aₙxⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀ = 0` with integers `aᵢ` not all `0`. -/
def Algebraic (x : ℝ) : Prop :=
  ∃ (n : ℕ) (a : ℕ → ℤ), (∃ i ≤ n, a i ≠ 0) ∧ ∑ i ∈ Finset.range (n + 1), (a i : ℝ) * x ^ i = 0

/-- Spivak's "algebraic" is Mathlib's `IsAlgebraic ℤ`. -/
theorem algebraic_iff {x : ℝ} : Algebraic x ↔ IsAlgebraic ℤ x := by
  constructor
  · rintro ⟨n, a, ⟨i, hi, hai⟩, hsum⟩
    refine ⟨∑ j ∈ Finset.range (n + 1), C (a j) * X ^ j, ?_, ?_⟩
    · intro h
      have := congrArg (fun q => coeff q i) h
      simp only [finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_ite_eq] at this
      rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))] at this
      exact hai this
    · simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, algebraMap_int_eq, eq_intCast,
        map_intCast]
      exact hsum
  · rintro ⟨q, hq, hqx⟩
    refine ⟨q.natDegree, q.coeff, ⟨q.natDegree, le_rfl, leadingCoeff_ne_zero.mpr hq⟩, ?_⟩
    rw [← hqx, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul]

theorem isAlgebraic_int_iff_rat {x : ℝ} : IsAlgebraic ℤ x ↔ IsAlgebraic ℚ x := by
  constructor
  · rintro ⟨q, hq, hqx⟩
    refine ⟨q.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr hq, ?_⟩
    rw [aeval_map_algebraMap]; exact hqx
  · intro h; exact exists_int_poly_of_isAlgebraic h

theorem comp_ne_zero_of {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]} (hp : p ≠ 0)
    (hq : q.natDegree ≠ 0) : p.comp q ≠ 0 := by
  intro h
  rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
  · exact hp h
  · exact hq (by rw [h, natDegree_C])

/-! ## Problem 1 -/

/-- Problem 1(a): if `α > 0` is algebraic, so is `√α`. -/
theorem problem1_a {α : ℝ} (hα : 0 < α) (h : Algebraic α) : Algebraic (√α) := by
  rw [algebraic_iff] at *
  obtain ⟨q, hq, hqα⟩ := h
  refine ⟨q.comp (X ^ 2), comp_ne_zero_of hq (by simp), ?_⟩
  rw [aeval_comp]; simp [Real.sq_sqrt hα.le, hqα]

/-- Problem 1(b): if `α` is algebraic and `r` rational, `α + r` is algebraic. -/
theorem problem1_b_add {α : ℝ} (h : Algebraic α) (r : ℚ) : Algebraic (α + r) := by
  rw [algebraic_iff, isAlgebraic_int_iff_rat] at *
  obtain ⟨q, hq, hqα⟩ := h
  refine ⟨q.comp (X - C r), comp_ne_zero_of hq (by rw [natDegree_X_sub_C]; norm_num), ?_⟩
  rw [aeval_comp]; simp [hqα]

/-- Problem 1(b): if `α` is algebraic and `r` rational, `αr` is algebraic. -/
theorem problem1_b_mul {α : ℝ} (h : Algebraic α) (r : ℚ) : Algebraic (α * r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [algebraic_iff]; exact ⟨X, X_ne_zero, by simp⟩
  rw [algebraic_iff, isAlgebraic_int_iff_rat] at *
  obtain ⟨q, hq, hqα⟩ := h
  refine ⟨q.comp (C r⁻¹ * X), comp_ne_zero_of hq
    (by rw [natDegree_C_mul (inv_ne_zero hr), natDegree_X]; norm_num), ?_⟩
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have : aeval (α * (r : ℝ)) (C r⁻¹ * X) = α := by
    simp only [map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_inv]
    field_simp
  rw [aeval_comp, this, hqα]

/-- The remark after Problem 1: sums and products of algebraic numbers are algebraic
(this is Mathlib's general theorem, which Spivak says is too difficult to prove here). -/
theorem problem1_remark {α β : ℝ} (hα : Algebraic α) (hβ : Algebraic β) :
    Algebraic (α + β) ∧ Algebraic (α * β) := by
  rw [algebraic_iff] at hα hβ
  exact ⟨algebraic_iff.mpr (hα.add hβ), algebraic_iff.mpr (hα.mul hβ)⟩

/-! ## Problem 2 -/

theorem algebraic_of_quartic {x : ℝ} (c₂ c₀ : ℤ) (h : x ^ 4 + c₂ * x ^ 2 + c₀ = 0) :
    Algebraic x := by
  refine ⟨4, fun i => if i = 4 then 1 else if i = 2 then c₂ else if i = 0 then c₀ else 0,
    ⟨4, le_rfl, by simp⟩, ?_⟩
  simp [Finset.sum_range_succ]
  linarith

/-- Problem 2: `√2 + √3` satisfies `x⁴ - 10x² + 1 = 0`, so it is algebraic. -/
theorem problem2_i : (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 ∧ Algebraic (√2 + √3) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx2 : (√2 + √3) ^ 2 = 5 + 2 * (√2 * √3) := by linear_combination h2 + h3
  have hab : (√2 * √3) ^ 2 = 6 := by rw [mul_pow, h2, h3]; norm_num
  have e : (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 := by
    rw [show (√2 + √3) ^ 4 = ((√2 + √3) ^ 2) ^ 2 by ring, hx2]
    linear_combination 4 * hab
  exact ⟨e, algebraic_of_quartic (-10) 1 (by push_cast; linarith)⟩

/-- Problem 2: `√2 (1 + √3)` satisfies `x⁴ - 16x² + 16 = 0`, so it is algebraic. -/
theorem problem2_ii :
    (√2 * (1 + √3)) ^ 4 - 16 * (√2 * (1 + √3)) ^ 2 + 16 = 0 ∧ Algebraic (√2 * (1 + √3)) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx2 : (√2 * (1 + √3)) ^ 2 = 8 + 4 * √3 := by linear_combination (1 + √3) ^ 2 * h2 + 2 * h3
  have e : (√2 * (1 + √3)) ^ 4 - 16 * (√2 * (1 + √3)) ^ 2 + 16 = 0 := by
    rw [show (√2 * (1 + √3)) ^ 4 = ((√2 * (1 + √3)) ^ 2) ^ 2 by ring, hx2]
    linear_combination 16 * h3
  exact ⟨e, algebraic_of_quartic (-16) 16 (by push_cast; linarith)⟩

/-- An extra: `√2 · √(1 + √3) = √(2(1 + √3))` satisfies `x⁴ - 4x² - 8 = 0`.  (The printed
Problem 2 is `√2(1 + √3)`, which is `problem2_ii`; this variant was added when the OCR text was
ambiguous.) -/
theorem problem2_ii' :
    (√2 * √(1 + √3)) ^ 4 - 4 * (√2 * √(1 + √3)) ^ 2 - 8 = 0 ∧ Algebraic (√2 * √(1 + √3)) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : √(1 + √3) ^ 2 = 1 + √3 := Real.sq_sqrt (by positivity)
  have hx2 : (√2 * √(1 + √3)) ^ 2 = 2 * (1 + √3) := by rw [mul_pow, h2, hc]
  have e : (√2 * √(1 + √3)) ^ 4 - 4 * (√2 * √(1 + √3)) ^ 2 - 8 = 0 := by
    rw [show (√2 * √(1 + √3)) ^ 4 = ((√2 * √(1 + √3)) ^ 2) ^ 2 by ring, hx2]
    linear_combination 4 * h3
  exact ⟨e, algebraic_of_quartic (-4) (-8) (by push_cast; linarith)⟩

/-! ## Problem 3: Liouville's inequality -/

/-- Problem 3(a): if the irrational algebraic `α` satisfies `f(α) = 0` and no polynomial
equation of lower degree, then `f(p/q) ≠ 0` for every rational `p/q`. -/
theorem problem3_a {α : ℝ} (hirr : Irrational α) {f : ℤ[X]} (hf0 : f ≠ 0) (hfα : aeval α f = 0)
    (hmin : ∀ g : ℤ[X], g ≠ 0 → aeval α g = 0 → f.natDegree ≤ g.natDegree) (r : ℚ) :
    aeval (r : ℝ) f ≠ 0 := by
  intro hr
  set fQ : ℚ[X] := f.map (algebraMap ℤ ℚ) with hfQ
  have hfQ0 : fQ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr hf0
  have hdeg : fQ.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have hroot : fQ.IsRoot r := by
    have h1 : (algebraMap ℚ ℝ) (aeval r f) = 0 := by
      rw [← aeval_algebraMap_apply]; simpa using hr
    have h2 : aeval r f = 0 := (algebraMap ℚ ℝ).injective (by rw [h1, map_zero])
    rw [IsRoot, hfQ, eval_map_algebraMap]; exact h2
  set g := fQ /ₘ (X - C r)
  have hfac : (X - C r) * g = fQ := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hg0 : g ≠ 0 := by
    intro h; rw [h, mul_zero] at hfac; exact hfQ0 hfac.symm
  have hgdeg : g.natDegree = f.natDegree - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, hdeg]
  have hgα : aeval α g = 0 := by
    have h : aeval α fQ = 0 := by rw [hfQ, aeval_map_algebraMap]; exact hfα
    rw [← hfac, map_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · exfalso
      simp only [map_sub, aeval_X, aeval_C, eq_ratCast] at h
      exact hirr ⟨r, by linarith⟩
    · exact h
  obtain ⟨b, hb, hbmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  set g' := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  have hsmul : b • g = C (b : ℚ) * g := by rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
  have hg'deg : g'.natDegree = g.natDegree := by
    have := natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int g'
    rw [hbmap, hsmul, natDegree_C_mul hbQ] at this
    exact this.symm
  have hg'0 : g' ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero, hsmul] at hbmap
    exact (mul_ne_zero (C_ne_zero.mpr hbQ) hg0) hbmap.symm
  have hg'α : aeval α g' = 0 := by
    rw [← aeval_map_algebraMap ℚ α g', hbmap, hsmul, map_mul, hgα, mul_zero]
  have hdeg1 : 1 ≤ f.natDegree := by
    by_contra h
    have h0 : f.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h0] at hfα hf0
    rw [aeval_C] at hfα
    simp at hfα
    exact hf0 (by rw [hfα, C_0])
  have := hmin g' hg'0 hg'α
  omega

/-- Problem 3(b): if `f(p/q) ≠ 0` (`q > 0`) then `|f(p/q)| ≥ 1/qⁿ`, `n` the degree of `f`. -/
theorem problem3_b (f : ℤ[X]) (p q : ℤ) (hq : 0 < q) (hne : aeval ((p : ℝ) / q) f ≠ 0) :
    1 / (q : ℝ) ^ f.natDegree ≤ |aeval ((p : ℝ) / q) f| := by
  set n := f.natDegree
  set N : ℤ := ∑ i ∈ Finset.range (n + 1), f.coeff i * p ^ i * q ^ (n - i) with hNdef
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hN : (N : ℝ) = (q : ℝ) ^ n * aeval ((p : ℝ) / q) f := by
    rw [aeval_eq_sum_range, Finset.mul_sum, hNdef]; push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [zsmul_eq_mul, div_pow]
    have : (q : ℝ) ^ n = (q : ℝ) ^ (n - i) * (q : ℝ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this]; field_simp
  have hN0 : N ≠ 0 := by
    intro h; apply hne
    have : (q : ℝ) ^ n * aeval ((p : ℝ) / q) f = 0 := by rw [← hN, h]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have h1 : (1:ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
  rw [hN, abs_mul, abs_of_pos (by positivity)] at h1
  rw [div_le_iff₀ (by positivity), mul_comm]; exact h1

/-- Spivak's `M = sup{|f'(x)| : |x - α| < 1}`. -/
noncomputable def derivSup (f : ℤ[X]) (α : ℝ) : ℝ :=
  sSup ((fun x => |aeval x (derivative f)|) '' Ioo (α - 1) (α + 1))

/-- The derivative of `x ↦ f(x)` is `f'(x)` (Spivak's derivative). -/
theorem hasDeriv_aeval (f : ℤ[X]) (x : ℝ) :
    HasDerivAtPoint (fun x => aeval x f) x (aeval x (derivative f)) :=
  Bridge.of_hasDerivAt (Polynomial.hasDerivAt_aeval f x)

theorem continuous_aeval' (f : ℤ[X]) : Continuous fun x : ℝ => aeval x f :=
  continuous_iff_continuousAt.mpr fun x => (Polynomial.hasDerivAt_aeval f x).continuousAt

theorem derivSup_bdd (f : ℤ[X]) (α : ℝ) :
    BddAbove ((fun x => |aeval x (derivative f)|) '' Ioo (α - 1) (α + 1)) :=
  (isCompact_Icc.bddAbove_image (f := fun x : ℝ => |aeval x (derivative f)|)
    (K := Icc (α - 1) (α + 1))
    (continuous_abs.comp (continuous_aeval' _)).continuousOn).mono
    (image_mono Ioo_subset_Icc_self)

theorem derivSup_nonneg (f : ℤ[X]) (α : ℝ) : 0 ≤ derivSup f α :=
  (abs_nonneg _).trans (le_csSup (derivSup_bdd f α) ⟨α, ⟨by linarith, by linarith⟩, rfl⟩)

/-- The Mean Value Theorem step of Problem 3(c): `1/qⁿ ≤ |f(p/q)| ≤ M|α - p/q|`. -/
theorem problem3_c_core {f : ℤ[X]} {α : ℝ} (hfα : aeval α f = 0) (p q : ℤ) (hq : 0 < q)
    (hne : aeval ((p : ℝ) / q) f ≠ 0) (h1 : |α - p / q| < 1) :
    1 / (q : ℝ) ^ f.natDegree ≤ derivSup f α * |α - p / q| := by
  have hmem : (p : ℝ) / q ∈ Ioo (α - 1) (α + 1) := by
    rw [abs_lt] at h1; constructor <;> linarith
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => aeval x f) (f' := fun x => aeval x (derivative f))
    (s := Ioo (α - 1) (α + 1)) (C := derivSup f α)
    (fun x _ => (Polynomial.hasDerivAt_aeval f x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact le_csSup (derivSup_bdd f α) ⟨x, hx, rfl⟩)
    (convex_Ioo _ _) (x := α) (y := (p : ℝ) / q) ⟨by linarith, by linarith⟩ hmem
  simp only [Real.norm_eq_abs, hfα, sub_zero] at hMVT
  rw [abs_sub_comm] at hMVT
  exact (problem3_b f p q hq hne).trans hMVT

/-- Problem 3(c): if `|α - p/q| < 1` then `|α - p/q| ≥ 1/(Mqⁿ)`.

**Correction to Spivak:** Spivak writes `>`; the argument gives `≥` (the supremum `M`
may be attained).  Strict inequality holds with any smaller constant
(`problem3_c_const`). -/
theorem problem3_c {f : ℤ[X]} {α : ℝ} (hfα : aeval α f = 0) (p q : ℤ) (hq : 0 < q)
    (hne : aeval ((p : ℝ) / q) f ≠ 0) (h1 : |α - p / q| < 1) :
    1 / (derivSup f α * (q : ℝ) ^ f.natDegree) ≤ |α - p / q| := by
  have h := problem3_c_core hfα p q hq hne h1
  rcases (derivSup_nonneg f α).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have hq' : (0:ℝ) < (q : ℝ) ^ f.natDegree := by positivity
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hq'] at h
    nlinarith

/-- The conclusion of Problem 3: for an irrational algebraic `α` of degree `n` there is a
`c > 0` with `|α - p/q| > c/qⁿ` for all rational `p/q`.

**Correction to Spivak:** the constant must be *smaller* than `1` and `1/M` (Spivak's
`c = max(1, 1/M)` should be a minimum); we take `c = 1/(2(M + 1))`. -/
theorem problem3_c_const {α : ℝ} (hirr : Irrational α) {f : ℤ[X]} (hf0 : f ≠ 0)
    (hfα : aeval α f = 0) (hmin : ∀ g : ℤ[X], g ≠ 0 → aeval α g = 0 → f.natDegree ≤ g.natDegree) :
    ∃ c > 0, ∀ p q : ℤ, 0 < q → c / (q : ℝ) ^ f.natDegree < |α - p / q| := by
  set M := derivSup f α
  have hM := derivSup_nonneg f α
  refine ⟨1 / (2 * (M + 1)), by positivity, fun p q hq => ?_⟩
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqn : (1:ℝ) ≤ (q : ℝ) ^ f.natDegree := one_le_pow₀ hq1
  have hne : aeval ((p : ℝ) / q) f ≠ 0 := by
    have := problem3_a hirr hf0 hfα hmin ((p : ℚ) / q)
    push_cast at this; exact this
  have hc1 : 1 / (2 * (M + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rcases lt_or_ge |α - p / q| 1 with h1 | h1
  · have h := problem3_c_core hfα p q hq hne h1
    have hqpos : (0:ℝ) < (q : ℝ) ^ f.natDegree := by positivity
    rw [div_le_iff₀ hqpos] at h
    have hA : 0 ≤ |α - p / q| * (q : ℝ) ^ f.natDegree := by positivity
    have hD : 1 ≤ (M + 1) * (|α - p / q| * (q : ℝ) ^ f.natDegree) := by nlinarith
    rw [div_lt_iff₀ hqpos, div_lt_iff₀ (by positivity)]
    nlinarith
  · calc 1 / (2 * (M + 1)) / (q : ℝ) ^ f.natDegree ≤ 1 / (2 * (M + 1)) :=
          div_le_self (by positivity) hqn
      _ < 1 := hc1
      _ ≤ _ := h1

/-! ## Problem 4: a Liouville number -/

/-- Spivak's number `α = 0.110001000000000000000001000…`, with a `1` in the `n!`-th
decimal place for each `n ≥ 1` and `0` elsewhere: `α = Σ_{n ≥ 1} 10^{-n!}`. -/
noncomputable def liouvilleα : ℝ := ∑' n : ℕ, (1 / 10 : ℝ) ^ (n + 1)!

theorem lsummable_shift (m : ℕ) : Summable fun n : ℕ => (1 / 10 : ℝ) ^ (n + m + 1)! :=
  Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show n ≤ (n + m + 1)! from le_trans (by omega) (Nat.self_le_factorial _)))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem lsummable : Summable fun n : ℕ => (1 / 10 : ℝ) ^ (n + 1)! := by
  simpa using lsummable_shift 0

theorem fact_add_le (m n : ℕ) : (m + 1)! + n ≤ (n + m + 1)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + m + 1 = (n + m + 1) + 1 by ring, Nat.factorial_succ (n + m + 1)]
    have := Nat.factorial_pos (n + m + 1)
    nlinarith

/-- The tail `Σ_{n > m} 10^{-n!}`. -/
noncomputable def ltail (m : ℕ) : ℝ := ∑' n : ℕ, (1 / 10 : ℝ) ^ (n + m + 1)!

theorem ltail_pos (m : ℕ) : 0 < ltail m :=
  (lsummable_shift m).tsum_pos (fun n => by positivity) 0 (by positivity)

theorem ltail_le (m : ℕ) : ltail m ≤ 2 * (1 / 10 : ℝ) ^ (m + 1)! := by
  have hg : Summable fun n : ℕ => (1 / 10 : ℝ) ^ (m + 1)! * (1 / 10 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h0 := pow_nonneg (show (0:ℝ) ≤ 1 / 10 by norm_num) (m + 1)!
  calc ltail m ≤ ∑' n : ℕ, (1 / 10 : ℝ) ^ (m + 1)! * (1 / 10 : ℝ) ^ n :=
        (lsummable_shift m).tsum_le_tsum (fun n => by
          rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (fact_add_le m n)) hg
    _ = (1 / 10 : ℝ) ^ (m + 1)! * (10 / 9) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ ≤ 2 * (1 / 10 : ℝ) ^ (m + 1)! := by nlinarith

/-- The numerator of the partial sum: `Σ_{n ≤ m} 10^{-n!} = N_m / 10^{m!}`. -/
def lnum (m : ℕ) : ℕ := ∑ n ∈ Finset.range m, 10 ^ ((m)! - (n + 1)!)

theorem lpartial (m : ℕ) :
    ∑ n ∈ Finset.range m, (1 / 10 : ℝ) ^ (n + 1)! = (lnum m : ℝ) / 10 ^ (m)! := by
  rw [lnum, eq_div_iff (by positivity), Finset.sum_mul]; push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : (n + 1)! ≤ (m)! := Nat.factorial_le (Finset.mem_range.mp hn)
  rw [show (10:ℝ) ^ (m)! = 10 ^ ((m)! - (n + 1)!) * 10 ^ (n + 1)! by
    rw [← pow_add, Nat.sub_add_cancel h]]
  rw [one_div_pow]; field_simp

theorem lα_sub (m : ℕ) : liouvilleα - (lnum m : ℝ) / 10 ^ (m)! = ltail m := by
  have := lsummable.sum_add_tsum_nat_add m
  rw [liouvilleα, ← this, lpartial]; simp only [ltail]; ring

/-- The approximations `N_m/10^{m!}` are too good for any Liouville inequality
`|α - p/q| ≥ c/q^d`. -/
theorem liouville_contra {c : ℝ} (hc : 0 < c) (d : ℕ)
    (h : ∀ m, c / ((10:ℝ) ^ (m)!) ^ d ≤ ltail m) : False := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / c) (by norm_num : (1:ℝ) < 10)
  set m := max k d
  set Q : ℝ := 10 ^ (m)!
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hQk : (10:ℝ) ^ k ≤ Q :=
    pow_le_pow_right₀ (by norm_num) (le_trans (le_max_left k d) (Nat.self_le_factorial m))
  have h1 := (h m).trans (ltail_le m)
  have hpow : (1 / 10 : ℝ) ^ (m + 1)! = 1 / Q ^ (m + 1) := by
    rw [Nat.factorial_succ, one_div_pow, mul_comm, pow_mul]
  rw [hpow] at h1
  have hQd : 0 < Q ^ d := by positivity
  have hQm : Q ^ (m + 1) = Q ^ d * Q ^ (m + 1 - d) := by
    rw [← pow_add]; congr 1; omega
  have hQm' : Q ≤ Q ^ (m + 1 - d) := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ (m + 1 - d) := pow_le_pow_right₀ hQ1 (by omega)
  have h2 : (2:ℝ) * (1 / Q ^ (m + 1)) ≤ 2 / (Q ^ d * Q) := by
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [hQm]; exact mul_le_mul_of_nonneg_left hQm' hQd.le
  have h3 := h1.trans h2
  rw [div_le_div_iff₀ hQd (by positivity)] at h3
  have h4 : c * Q ≤ 2 := by
    by_contra hcon; push_neg at hcon
    have := mul_lt_mul_of_pos_right hcon hQd
    nlinarith
  have h5 : 2 / c < Q := hk.trans_le hQk
  rw [div_lt_iff₀ hc] at h5
  linarith

/-- Problem 4: `α = 0.110001000…` is not algebraic (for each `n`, `α` satisfies no
equation of degree `n`), using Problem 3. -/
theorem problem4 : ¬ Algebraic liouvilleα := by
  rw [algebraic_iff]
  intro halg
  classical
  have hex : ∃ d, ∃ g : ℤ[X], g ≠ 0 ∧ aeval liouvilleα g = 0 ∧ g.natDegree = d := by
    obtain ⟨g, hg, hg'⟩ := halg; exact ⟨_, g, hg, hg', rfl⟩
  obtain ⟨f, hf0, hfα, hfd⟩ := Nat.find_spec hex
  have hmin : ∀ g : ℤ[X], g ≠ 0 → aeval liouvilleα g = 0 → f.natDegree ≤ g.natDegree := by
    intro g hg hgα; rw [hfd]; exact Nat.find_min' hex ⟨g, hg, hgα, rfl⟩
  by_cases hirr : Irrational liouvilleα
  · obtain ⟨c, hc, hcb⟩ := problem3_c_const hirr hf0 hfα hmin
    refine liouville_contra hc f.natDegree fun m => ?_
    have := hcb (lnum m) (10 ^ (m)!) (by positivity)
    push_cast at this
    rw [lα_sub, abs_of_pos (ltail_pos m)] at this
    exact this.le
  · simp only [Irrational, not_not] at hirr
    obtain ⟨r, hr⟩ := hirr
    refine liouville_contra (c := 1 / r.den) (by positivity) 1 fun m => ?_
    have hQ : (0:ℝ) < 10 ^ (m)! := by positivity
    set K : ℤ := r.num * 10 ^ (m)! - lnum m * r.den with hKdef
    have hK : (K : ℝ) = ltail m * r.den * 10 ^ (m)! := by
      rw [← lα_sub, ← hr, Rat.cast_def, hKdef]; push_cast; field_simp
    have hKpos : 0 < K := by
      have : (0:ℝ) < K := by rw [hK]; have := ltail_pos m; positivity
      exact_mod_cast this
    have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hKpos
    rw [pow_one, div_div, div_le_iff₀ (by positivity)]
    rw [hK] at hK1; linarith

/-- Problem 4, in Mathlib's language: `α` is transcendental. -/
theorem problem4' : Transcendental ℤ liouvilleα := fun h => problem4 (algebraic_iff.mpr h)

/-! ## Problem 5: countable sets -/

/-- Spivak's definition: a set `A` is **countable** if its elements can be arranged in a
sequence `a₁, a₂, a₃, …` (repetitions allowed; the empty set, which has no such sequence,
is also counted as countable). -/
def SeqCountable {X : Type*} (A : Set X) : Prop := A = ∅ ∨ ∃ a : ℕ → X, A = range a

/-- Spivak's "countable" is Mathlib's `Set.Countable`. -/
theorem seqCountable_iff {X : Type*} {A : Set X} : SeqCountable A ↔ A.Countable := by
  constructor
  · rintro (rfl | ⟨a, rfl⟩)
    · exact countable_empty
    · exact countable_range a
  · intro h
    rcases A.eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    · exact Or.inr (h.exists_eq_range hne)

theorem SeqCountable.mono {X : Type*} {A B : Set X} (h : A ⊆ B) (hB : SeqCountable B) :
    SeqCountable A := seqCountable_iff.mpr ((seqCountable_iff.mp hB).mono h)

/-- The text: `ℕ` is countable, and so is the set `2, 4, 6, 8, …` of even numbers. -/
theorem text_nat : SeqCountable (univ : Set ℕ) ∧ SeqCountable {n : ℕ | 0 < n ∧ Even n} := by
  refine ⟨Or.inr ⟨id, range_id.symm⟩, Or.inr ⟨fun n => 2 * (n + 1), ?_⟩⟩
  ext m; constructor
  · rintro ⟨hm, k, rfl⟩
    exact ⟨k - 1, by show 2 * (k - 1 + 1) = k + k; omega⟩
  · rintro ⟨n, rfl⟩
    exact ⟨by show 0 < 2 * (n + 1); omega, n + 1, by ring⟩

/-- The enumeration `0, 1, -1, 2, -2, 3, -3, …` of `ℤ`. -/
def zEnum (n : ℕ) : ℤ := if n % 2 = 1 then ((n / 2 : ℕ) : ℤ) + 1 else -((n / 2 : ℕ) : ℤ)

theorem zEnum_surj : Function.Surjective zEnum := by
  intro z
  rcases le_or_gt z 0 with h | h
  · refine ⟨2 * z.natAbs, ?_⟩
    rw [zEnum, if_neg (by omega), show 2 * z.natAbs / 2 = z.natAbs by omega]
    omega
  · refine ⟨2 * (z.natAbs - 1) + 1, ?_⟩
    rw [zEnum, if_pos (by omega), show (2 * (z.natAbs - 1) + 1) / 2 = z.natAbs - 1 by omega]
    omega

/-- The text: `ℤ` is countable. -/
theorem text_int : SeqCountable (univ : Set ℤ) := Or.inr ⟨zEnum, (range_eq_univ.mpr zEnum_surj).symm⟩

/-- Problem 5(a): if `A` and `B` are countable, so is `A ∪ B` (interleave the sequences,
the trick that worked for `ℤ`). -/
theorem problem5_a {X : Type*} {A B : Set X} (hA : SeqCountable A) (hB : SeqCountable B) :
    SeqCountable (A ∪ B) := by
  rcases hA with rfl | ⟨a, rfl⟩
  · simpa using hB
  rcases hB with rfl | ⟨b, rfl⟩
  · rw [union_empty]; exact Or.inr ⟨a, rfl⟩
  refine Or.inr ⟨fun n => if n % 2 = 0 then a (n / 2) else b (n / 2), ?_⟩
  ext x; constructor
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨2 * k, ?_⟩
      show (if 2 * k % 2 = 0 then a (2 * k / 2) else b (2 * k / 2)) = a k
      rw [if_pos (by omega), show 2 * k / 2 = k by omega]
    · refine ⟨2 * k + 1, ?_⟩
      show (if (2 * k + 1) % 2 = 0 then a ((2 * k + 1) / 2) else b ((2 * k + 1) / 2)) = b k
      rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
  · rintro ⟨n, rfl⟩
    by_cases h : n % 2 = 0
    · left; exact ⟨n / 2, by simp only [h, if_true]⟩
    · right; exact ⟨n / 2, by simp only [h, if_false]⟩

/-- Problem 5(b): the set of positive rational numbers is countable (enumerated along
the pairs `(m, n)` of natural numbers, `m/n`). -/
theorem problem5_b : SeqCountable {x : ℝ | ∃ q : ℚ, 0 < q ∧ x = q} := by
  refine Or.inr ⟨fun k => (((Nat.unpair k).1 + 1 : ℕ) : ℝ) / (((Nat.unpair k).2 + 1 : ℕ) : ℝ), ?_⟩
  ext x; constructor
  · rintro ⟨q, hq, rfl⟩
    have hnum : 0 < q.num := Rat.num_pos.mpr hq
    refine ⟨Nat.pair (q.num.toNat - 1) (q.den - 1), ?_⟩
    simp only [Nat.unpair_pair]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q.num.toNat), Nat.sub_add_cancel q.den_pos,
      Rat.cast_def]
    have : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [this]
  · rintro ⟨k, rfl⟩
    exact ⟨((Nat.unpair k).1 + 1 : ℚ) / ((Nat.unpair k).2 + 1), by positivity, by push_cast; ring⟩

/-- Pairing two sequences exhausting `X` and `Y` gives one exhausting `X × Y`. -/
theorem surj_prod {X Y : Type*} {a : ℕ → X} {b : ℕ → Y} (ha : Function.Surjective a)
    (hb : Function.Surjective b) :
    Function.Surjective (fun k => (a (Nat.unpair k).1, b (Nat.unpair k).2)) := by
  rintro ⟨x, y⟩
  obtain ⟨i, rfl⟩ := ha x
  obtain ⟨j, rfl⟩ := hb y
  exact ⟨Nat.pair i j, by simp [Nat.unpair_pair]⟩

/-- Problem 5(c): the set of all pairs `(m, n)` of integers is countable. -/
theorem problem5_c : SeqCountable (univ : Set (ℤ × ℤ)) :=
  Or.inr ⟨_, (range_eq_univ.mpr (surj_prod zEnum_surj zEnum_surj)).symm⟩

/-- Problem 5(d): a countable union `A₁ ∪ A₂ ∪ A₃ ∪ ⋯` of countable sets is countable. -/
theorem problem5_d {X : Type*} (A : ℕ → Set X) (h : ∀ i, SeqCountable (A i)) :
    SeqCountable (⋃ i, A i) := by
  classical
  rcases (⋃ i, A i).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · exact Or.inl h0
  have hs : ∀ i, ∃ s : ℕ → X, A i ⊆ range s ∧ range s ⊆ insert x0 (A i) := by
    intro i
    rcases h i with h' | ⟨a, ha⟩
    · refine ⟨fun _ => x0, by rw [h']; exact empty_subset _, ?_⟩
      rintro _ ⟨_, rfl⟩; exact mem_insert _ _
    · exact ⟨a, ha.le, by rw [ha]; exact subset_insert _ _⟩
  choose s hs1 hs2 using hs
  refine Or.inr ⟨fun k => s (Nat.unpair k).1 (Nat.unpair k).2, ?_⟩
  ext x; constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, rfl⟩ := hs1 i hi
    exact ⟨Nat.pair i j, by simp [Nat.unpair_pair]⟩
  · rintro ⟨k, rfl⟩
    show s (Nat.unpair k).1 (Nat.unpair k).2 ∈ ⋃ i, A i
    rcases hs2 (Nat.unpair k).1 ⟨(Nat.unpair k).2, rfl⟩ with h | h
    · rw [h]; exact hx0
    · exact mem_iUnion.mpr ⟨_, h⟩

/-- Problem 5(e): the set of all triples `(l, m, n)` of integers is countable (a triple is
a number `l` and a pair `(m, n)`). -/
theorem problem5_e : SeqCountable (univ : Set (ℤ × ℤ × ℤ)) :=
  Or.inr ⟨_, (range_eq_univ.mpr (surj_prod zEnum_surj (surj_prod zEnum_surj zEnum_surj))).symm⟩

theorem tuples_surj (n : ℕ) : ∃ a : ℕ → (Fin n → ℤ), Function.Surjective a := by
  induction n with
  | zero => exact ⟨fun _ => fun i => i.elim0, fun x => ⟨0, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun k => Fin.cons (zEnum (Nat.unpair k).1) (a (Nat.unpair k).2), fun x => ?_⟩
    obtain ⟨k, hk⟩ := surj_prod zEnum_surj ha (x 0, Fin.tail x)
    refine ⟨k, ?_⟩
    simp only [Prod.mk.injEq] at hk
    show Fin.cons (zEnum (Nat.unpair k).1) (a (Nat.unpair k).2) = x
    rw [hk.1, hk.2, Fin.cons_self_tail]

/-- Problem 5(f): the set of all `n`-tuples `(a₁, …, aₙ)` of integers is countable
(by induction on `n`). -/
theorem problem5_f (n : ℕ) : SeqCountable (univ : Set (Fin n → ℤ)) := by
  obtain ⟨a, ha⟩ := tuples_surj n
  exact Or.inr ⟨a, (range_eq_univ.mpr ha).symm⟩

/-- The set of roots of all integer polynomial functions of degree `n`. -/
def rootsDeg (n : ℕ) : Set ℝ := {x | ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree = n ∧ aeval x f = 0}

/-- A nonzero polynomial of degree `n` has at most `n` roots. -/
theorem roots_card_le (f : ℤ[X]) : (f.aroots ℝ).toFinset.card ≤ f.natDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem roots_finite (f : ℤ[X]) : {x : ℝ | f ≠ 0 ∧ aeval x f = 0}.Finite := by
  refine (Finset.finite_toSet (f.aroots ℝ).toFinset).subset fun x hx => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
  exact hx

/-- Problem 5(g): the set of all roots of polynomial functions of degree `n` with integer
coefficients is countable (the polynomials form a sequence by (f), each has at most `n`
roots). -/
theorem problem5_g (n : ℕ) : SeqCountable (rootsDeg n) := by
  obtain ⟨a, ha⟩ := tuples_surj (n + 1)
  let P : (Fin (n + 1) → ℤ) → ℤ[X] := fun c => ∑ i : Fin (n + 1), C (c i) * X ^ (i : ℕ)
  rw [seqCountable_iff]
  refine Countable.mono ?_ (countable_iUnion fun k => (roots_finite (P (a k))).countable)
  rintro x ⟨f, hf0, hfn, hfx⟩
  obtain ⟨k, hk⟩ := ha (fun i => f.coeff i)
  have hP : P (a k) = f := by
    simp only [P, hk]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (n + 1)]
    conv_rhs => rw [as_sum_range' f (n + 1) (by omega)]
    exact Finset.sum_congr rfl fun i _ => C_mul_X_pow_eq_monomial
  exact mem_iUnion.mpr ⟨k, by rw [hP]; exact ⟨hf0, hfx⟩⟩

/-- Problem 5(h): the set of all algebraic numbers is countable. -/
theorem problem5_h : SeqCountable {x : ℝ | Algebraic x} := by
  refine (problem5_d rootsDeg problem5_g).mono fun x hx => ?_
  obtain ⟨f, hf0, hfx⟩ := algebraic_iff.mp hx
  exact mem_iUnion.mpr ⟨f.natDegree, f, hf0, rfl, hfx⟩

/-! ## Problem 6: the real numbers between 0 and 1 are not countable -/

/-- The decimal `0.d₁d₂d₃…` (here `d k` is the `(k+1)`-st digit). -/
noncomputable def decimal (d : ℕ → ℕ) : ℝ := ∑' k, (d k : ℝ) / 10 ^ (k + 1)

theorem decimal_summable {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 9) :
    Summable fun k => (d k : ℝ) / 10 ^ (k + 1) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 10) (by norm_num)).mul_left (9 / 10))
  have : (d k : ℝ) ≤ 9 := by exact_mod_cast hd k
  calc (d k : ℝ) / 10 ^ (k + 1) ≤ 9 / 10 ^ (k + 1) := by gcongr
    _ = 9 / 10 * (1 / 10) ^ k := by rw [one_div_pow, pow_succ]; field_simp

/-- Two decimals whose digits first differ in place `j`, one of them using only the
digits `5` and `6`, are different numbers. -/
theorem decimal_ne {d e : ℕ → ℕ} (hd : ∀ k, d k ≤ 9) (he : ∀ k, e k = 5 ∨ e k = 6) (j : ℕ)
    (hj : d j ≠ e j) (hlt : ∀ k < j, d k = e k) : decimal d ≠ decimal e := by
  have he9 : ∀ k, e k ≤ 9 := fun k => by rcases he k with h | h <;> omega
  set t : ℕ → ℝ := fun k => (e k : ℝ) / 10 ^ (k + 1) - (d k : ℝ) / 10 ^ (k + 1) with ht
  have hts : Summable t := (decimal_summable he9).sub (decimal_summable hd)
  have hdiff : decimal e - decimal d = ∑' k, t k := by
    rw [decimal, decimal, ← (decimal_summable he9).tsum_sub (decimal_summable hd)]
  have hsplit := hts.sum_add_tsum_nat_add (j + 1)
  have hhead : ∑ k ∈ Finset.range (j + 1), t k = t j := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
      simp only [ht, hlt k (Finset.mem_range.mp hk), sub_self]), zero_add]
  -- the bound for each later term
  have hterm : ∀ k, |t k| ≤ 6 / 10 ^ (k + 1) := by
    intro k
    have hd' : (d k : ℝ) ≤ 9 := by exact_mod_cast hd k
    have hd0 : (0:ℝ) ≤ d k := by positivity
    have h56 : (5:ℝ) ≤ e k ∧ (e k : ℝ) ≤ 6 := by
      rcases he k with h | h <;> rw [h] <;> norm_num
    simp only [ht]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 10 ^ (k + 1))]
    gcongr
    rw [abs_le]; constructor <;> linarith [h56.1, h56.2]
  set u : ℝ := 1 / 10 ^ (j + 1) with hu
  have hg : Summable fun k : ℕ => 6 / 10 ^ (j + 2) * (1 / 10 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail : |∑' k, t (k + (j + 1))| ≤ 2 / 3 * u := by
    have habs : Summable fun k => |t (k + (j + 1))| :=
      Summable.of_nonneg_of_le (fun k => abs_nonneg _)
        (fun k => (hterm _).trans (le_of_eq (by
          rw [one_div_pow, show k + (j + 1) + 1 = k + (j + 2) by ring, pow_add]; field_simp))) hg
    calc |∑' k, t (k + (j + 1))| ≤ ∑' k, |t (k + (j + 1))| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k => t (k + (j + 1)))
            (by simpa [Real.norm_eq_abs] using habs)
      _ ≤ ∑' k : ℕ, 6 / 10 ^ (j + 2) * (1 / 10 : ℝ) ^ k :=
          habs.tsum_le_tsum (fun k => (hterm _).trans (le_of_eq (by
          rw [one_div_pow, show k + (j + 1) + 1 = k + (j + 2) by ring, pow_add]; field_simp))) hg
      _ = 2 / 3 * u := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hu]; ring
  have hjt : u ≤ |t j| := by
    have h1 : (1:ℝ) ≤ |(e j : ℝ) - d j| := by
      have : ((e j : ℤ) - d j) ≠ 0 := by omega
      have := Int.one_le_abs this
      exact_mod_cast this
    simp only [ht, hu]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 10 ^ (j + 1))]
    gcongr
  have hu0 : 0 < u := by positivity
  intro heq
  have h0 : t j + ∑' k, t (k + (j + 1)) = 0 := by
    rw [← hhead, hsplit, ← hdiff, heq, sub_self]
  have : |t j| = |∑' k, t (k + (j + 1))| := by
    rw [show t j = -∑' k, t (k + (j + 1)) by linarith, abs_neg]
  linarith

/-- The diagonal decimal: `āₙₙ = 5` if `aₙₙ ≠ 5` and `āₙₙ = 6` if `aₙₙ = 5`. -/
def diag (a : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := if a n n = 5 then 6 else 5

/-- Problem 6: if `α₁ = 0.a₁₁a₁₂…`, `α₂ = 0.a₂₁a₂₂…`, … is any list of decimals, the
decimal `0.ā₁₁ā₂₂ā₃₃…` is not in the list. -/
theorem problem6 (a : ℕ → ℕ → ℕ) (ha : ∀ i j, a i j ≤ 9) (i : ℕ) :
    decimal (diag a) ≠ decimal (a i) := by
  classical
  have hex : ∃ j, a i j ≠ diag a j := ⟨i, by unfold diag; split_ifs with h <;> omega⟩
  exact (decimal_ne (ha i) (fun k => by unfold diag; split_ifs <;> simp) (Nat.find hex)
    (Nat.find_spec hex) (fun k hk => not_not.mp (Nat.find_min hex hk))).symm

/-- `0.999… = 1`. -/
theorem decimal_nines : decimal (fun _ => 9) = 1 := by
  rw [decimal]
  have : (fun k : ℕ => ((9 : ℕ) : ℝ) / 10 ^ (k + 1)) = fun k => 9 / 10 * (1 / 10 : ℝ) ^ k := by
    funext k; push_cast; rw [one_div_pow, pow_succ]; field_simp
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Every `x ∈ [0, 1)` has a decimal expansion, with digits
`d_{k+1} = ⌊10^{k+1}x⌋ - 10⌊10^k x⌋`. -/
theorem exists_decimal {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∃ d : ℕ → ℕ, (∀ k, d k ≤ 9) ∧ decimal d = x := by
  set D : ℕ → ℤ := fun k => ⌊(10:ℝ) ^ (k + 1) * x⌋ - 10 * ⌊(10:ℝ) ^ k * x⌋ with hD
  have hDb : ∀ k, 0 ≤ D k ∧ D k ≤ 9 := by
    intro k
    have hy : (10:ℝ) ^ (k + 1) * x = 10 * ((10:ℝ) ^ k * x) := by ring
    have a1 : 10 * ⌊(10:ℝ) ^ k * x⌋ ≤ ⌊(10:ℝ) ^ (k + 1) * x⌋ := Int.le_floor.mpr (by
      rw [hy]; push_cast; linarith [Int.floor_le ((10:ℝ) ^ k * x)])
    have a2 : ⌊(10:ℝ) ^ (k + 1) * x⌋ < 10 * ⌊(10:ℝ) ^ k * x⌋ + 10 := Int.floor_lt.mpr (by
      rw [hy]; push_cast; linarith [Int.lt_floor_add_one ((10:ℝ) ^ k * x)])
    simp only [hD]; omega
  refine ⟨fun k => (D k).toNat, fun k => by show (D k).toNat ≤ 9; have := hDb k; omega, ?_⟩
  have hcast : ∀ k, (((D k).toNat : ℕ) : ℝ) = (D k : ℝ) := fun k => by
    have := hDb k; exact_mod_cast Int.toNat_of_nonneg this.1
  have hfl0 : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  have hpartial : ∀ n, ∑ k ∈ Finset.range n, (((D k).toNat : ℕ) : ℝ) / 10 ^ (k + 1) =
      (⌊(10:ℝ) ^ n * x⌋ : ℝ) / 10 ^ n := by
    intro n
    induction n with
    | zero => simp [hfl0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hcast, hD]
      push_cast
      field_simp
      ring
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  simp only [hpartial]
  have hlow : Tendsto (fun n : ℕ => x - (1 / 10 : ℝ) ^ n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 10) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hp : (0:ℝ) < 10 ^ n := by positivity
    have := Int.lt_floor_add_one ((10:ℝ) ^ n * x)
    rw [le_div_iff₀ hp, sub_mul, one_div_pow, one_div_mul_cancel hp.ne']
    have : x * 10 ^ n = 10 ^ n * x := mul_comm _ _
    linarith
  · have hp : (0:ℝ) < 10 ^ n := by positivity
    have := Int.floor_le ((10:ℝ) ^ n * x)
    rw [div_le_iff₀ hp]; linarith

/-- Every `x ∈ [0, 1]` has a decimal expansion (`1 = 0.999…`). -/
theorem exists_decimal' {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ d : ℕ → ℕ, (∀ k, d k ≤ 9) ∧ decimal d = x := by
  rcases hx.2.lt_or_eq with h | h
  · exact exists_decimal hx.1 h
  · exact ⟨fun _ => 9, fun _ => le_rfl, by rw [decimal_nines, h]⟩

/-- Problem 6: the set of real numbers between `0` and `1` is not countable. -/
theorem problem6_uncountable : ¬ SeqCountable (Icc (0:ℝ) 1) := by
  rintro (h | ⟨α, hα⟩)
  · have : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [h] at this; exact this
  have hmem : ∀ i, α i ∈ Icc (0:ℝ) 1 := fun i => hα ▸ mem_range_self i
  choose a ha haeq using fun i => exists_decimal' (hmem i)
  have hdiag9 : ∀ k, diag a k ≤ 9 := fun k => by unfold diag; split_ifs <;> omega
  have hβ : decimal (diag a) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact tsum_nonneg fun k => by positivity
    · rw [← decimal_nines]
      exact (decimal_summable hdiag9).tsum_le_tsum (fun k => by
        have : ((diag a k : ℕ) : ℝ) ≤ ((9 : ℕ) : ℝ) := by exact_mod_cast hdiag9 k
        gcongr) (decimal_summable fun _ => le_rfl)
  rw [hα] at hβ
  obtain ⟨i, hi⟩ := hβ
  exact problem6 a ha i (by rw [haeq i, hi])

/-- The summary after Problem 6: the set of transcendental numbers is not countable. -/
theorem transcendental_uncountable : ¬ SeqCountable {x : ℝ | ¬ Algebraic x} := by
  intro h
  have hall : SeqCountable (univ : Set ℝ) := by
    have := problem5_a problem5_h h
    rwa [show {x : ℝ | Algebraic x} ∪ {x | ¬ Algebraic x} = univ by ext x; simp [em]] at this
  exact problem6_uncountable (hall.mono (subset_univ _))

/-! ## Problem 7: discontinuities of a nondecreasing function -/

/-- `lim_{x→a⁻} f(x)` for `f` nondecreasing on `[0, 1]`: `sup{f(x) : 0 < x < a}`. -/
noncomputable def leftLim (f : ℝ → ℝ) (a : ℝ) : ℝ := sSup (f '' Ioo 0 a)

/-- `lim_{x→a⁺} f(x)` for `f` nondecreasing on `[0, 1]`: `inf{f(x) : a < x < 1}`. -/
noncomputable def rightLim (f : ℝ → ℝ) (a : ℝ) : ℝ := sInf (f '' Ioo a 1)

section Problem7

variable {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 1))
include hf

theorem le_leftLim {a x : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo 0 a) : f x ≤ leftLim f a := by
  have hb : BddAbove (f '' Ioo 0 a) := by
    refine ⟨f a, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hf ⟨hy.1.le, by linarith [hy.2, ha.2]⟩ ⟨ha.1.le, ha.2.le⟩ hy.2.le
  exact le_csSup hb ⟨x, hx, rfl⟩

theorem leftLim_le {a y : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc a 1) : leftLim f a ≤ f y :=
  csSup_le ⟨f (a / 2), a / 2, ⟨by linarith [ha.1], by linarith [ha.1]⟩, rfl⟩ (by
    rintro _ ⟨x, hx, rfl⟩
    exact hf ⟨hx.1.le, by linarith [hx.2, hy.1, hy.2]⟩ ⟨by linarith [ha.1, hy.1], hy.2⟩
      (by linarith [hx.2, hy.1]))

theorem rightLim_le {a x : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo a 1) : rightLim f a ≤ f x := by
  have hb : BddBelow (f '' Ioo a 1) := by
    refine ⟨f a, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hf ⟨ha.1.le, ha.2.le⟩ ⟨by linarith [hy.1, ha.1], hy.2.le⟩ hy.1.le
  exact csInf_le hb ⟨x, hx, rfl⟩

theorem le_rightLim {a y : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc 0 a) : f y ≤ rightLim f a :=
  le_csInf ⟨f ((a + 1) / 2), (a + 1) / 2, ⟨by linarith [ha.2], by linarith [ha.2]⟩, rfl⟩ (by
    rintro _ ⟨x, hx, rfl⟩
    exact hf ⟨hy.1, by linarith [hy.2, ha.2]⟩ ⟨by linarith [hx.1, hy.1, ha.1], hx.2.le⟩
      (by linarith [hx.1, hy.2]))

/-- Problem 8-8 for `f` on `[0, 1]`: `leftLim f a` is Spivak's `lim_{x→a⁻} f(x)`. -/
theorem leftLim_spec {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : ApproachesBelow f a (leftLim f a) := by
  intro ε hε
  have hne : (f '' Ioo 0 a).Nonempty := ⟨f (a / 2), a / 2, ⟨by linarith [ha.1], by linarith [ha.1]⟩, rfl⟩
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
    (show leftLim f a - ε < leftLim f a by linarith)
  refine ⟨a - x₀, by linarith [hx₀.2], fun x h1 h2 => ?_⟩
  have hxI : x ∈ Ioo 0 a := ⟨by linarith [hx₀.1], by linarith⟩
  have hle := le_leftLim hf ha hxI
  have hge : f x₀ ≤ f x := hf ⟨hx₀.1.le, by linarith [hx₀.2, ha.2]⟩
    ⟨hxI.1.le, by linarith [ha.2]⟩ (by linarith)
  rw [abs_lt]; constructor <;> linarith

/-- Problem 8-8 for `f` on `[0, 1]`: `rightLim f a` is Spivak's `lim_{x→a⁺} f(x)`. -/
theorem rightLim_spec {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : ApproachesAbove f a (rightLim f a) := by
  intro ε hε
  have hne : (f '' Ioo a 1).Nonempty :=
    ⟨f ((a + 1) / 2), (a + 1) / 2, ⟨by linarith [ha.2], by linarith [ha.2]⟩, rfl⟩
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show rightLim f a < rightLim f a + ε by linarith)
  refine ⟨x₀ - a, by linarith [hx₀.1], fun x h1 h2 => ?_⟩
  have hxI : x ∈ Ioo a 1 := ⟨by linarith, by linarith [hx₀.2]⟩
  have hge := rightLim_le hf ha hxI
  have hle : f x ≤ f x₀ := hf ⟨by linarith [ha.1, hxI.1], hxI.2.le⟩
    ⟨by linarith [ha.1, hx₀.1], hx₀.2.le⟩ (by linarith)
  rw [abs_lt]; constructor <;> linarith

omit hf in
theorem below_unique {g : ℝ → ℝ} {a l l' : ℝ} (h : ApproachesBelow g a l)
    (h' : ApproachesBelow g a l') : l = l' := by
  by_contra hne
  have hε : 0 < |l - l'| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨δ, hδ, hd⟩ := h _ hε
  obtain ⟨δ', hδ', hd'⟩ := h' _ hε
  have h1 := hd (a - min δ δ' / 2) (by have := lt_min hδ hδ'; linarith)
    (by linarith [min_le_left δ δ', lt_min hδ hδ'])
  have h2 := hd' (a - min δ δ' / 2) (by have := lt_min hδ hδ'; linarith)
    (by linarith [min_le_right δ δ', lt_min hδ hδ'])
  have := abs_sub_le l (g (a - min δ δ' / 2)) l'
  rw [abs_sub_comm] at h1
  linarith

omit hf in
theorem above_unique {g : ℝ → ℝ} {a l l' : ℝ} (h : ApproachesAbove g a l)
    (h' : ApproachesAbove g a l') : l = l' := by
  by_contra hne
  have hε : 0 < |l - l'| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨δ, hδ, hd⟩ := h _ hε
  obtain ⟨δ', hδ', hd'⟩ := h' _ hε
  have h1 := hd (a + min δ δ' / 2) (by have := lt_min hδ hδ'; linarith)
    (by linarith [min_le_left δ δ', lt_min hδ hδ'])
  have h2 := hd' (a + min δ δ' / 2) (by have := lt_min hδ hδ'; linarith)
    (by linarith [min_le_right δ δ', lt_min hδ hδ'])
  have := abs_sub_le l (g (a + min δ δ' / 2)) l'
  rw [abs_sub_comm] at h1
  linarith

/-- The jumps at finitely many points of `(0, c)` add up to at most `f(c) - f(0)`. -/
theorem jump_sum (F : Finset ℝ) : (∀ a ∈ F, a ∈ Ioo (0:ℝ) 1) → ∀ c ∈ Icc (0:ℝ) 1,
    (∀ a ∈ F, a < c) → ∑ a ∈ F, (rightLim f a - leftLim f a) ≤ f c - f 0 := by
  induction F using Finset.induction_on_max with
  | empty =>
    intro _ c hc _
    simp only [Finset.sum_empty, sub_nonneg]
    exact hf ⟨le_rfl, zero_le_one⟩ hc hc.1
  | insert a s hs ih =>
    intro hF c hc hac
    have ha : a ∈ Ioo (0:ℝ) 1 := hF a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hs a h)
    rw [Finset.sum_insert has]
    -- a point `x` between the elements of `s` and `a`
    set b := (insert 0 s).max' ⟨0, Finset.mem_insert_self 0 s⟩
    have hb0 : 0 ≤ b := Finset.le_max' _ 0 (Finset.mem_insert_self 0 s)
    have hba : b < a := by
      obtain h | h := Finset.mem_insert.mp (Finset.max'_mem (insert 0 s) ⟨0, Finset.mem_insert_self 0 s⟩)
      · rw [show b = 0 from h]; exact ha.1
      · exact hs _ h
    set x := (b + a) / 2
    have hxI : x ∈ Ioo 0 a := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
    have hsx : ∀ y ∈ s, y < x := fun y hy => by
      have : y ≤ b := Finset.le_max' (insert 0 s) y (Finset.mem_insert_of_mem hy)
      simp only [x]; linarith
    have h1 := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy)) x
      ⟨hxI.1.le, by linarith [hxI.2, ha.2]⟩ hsx
    have h2 := le_leftLim hf ha hxI
    have hc' : a < c := hac a (Finset.mem_insert_self a s)
    have h3 : rightLim f a ≤ f ((a + c) / 2) :=
      rightLim_le hf ha ⟨by linarith, by linarith [hc.2, ha.2]⟩
    have h4 : f ((a + c) / 2) ≤ f c := hf ⟨by linarith [ha.1], by linarith [hc.2]⟩ hc (by linarith)
    linarith

/-- Problem 7(a): for `ε > 0` there are only finitely many `a` with
`lim_{x→a⁺} f(x) - lim_{x→a⁻} f(x) > ε`; in fact at most `[f(1) - f(0)]/ε` of them. -/
theorem problem7_a {ε : ℝ} (hε : 0 < ε) :
    (∀ F : Finset ℝ, (∀ a ∈ F, a ∈ Ioo (0:ℝ) 1 ∧ ε < rightLim f a - leftLim f a) →
      (F.card : ℝ) ≤ (f 1 - f 0) / ε) ∧
    {a ∈ Ioo (0:ℝ) 1 | ε < rightLim f a - leftLim f a}.Finite := by
  have hcard : ∀ F : Finset ℝ, (∀ a ∈ F, a ∈ Ioo (0:ℝ) 1 ∧ ε < rightLim f a - leftLim f a) →
      (F.card : ℝ) ≤ (f 1 - f 0) / ε := by
    intro F hF
    have hs := jump_sum hf F (fun a ha => (hF a ha).1) 1 ⟨zero_le_one, le_rfl⟩
      (fun a ha => (hF a ha).1.2)
    have hle : F.card • ε ≤ ∑ a ∈ F, (rightLim f a - leftLim f a) :=
      Finset.card_nsmul_le_sum _ _ _ fun a ha => (hF a ha).2.le
    rw [nsmul_eq_mul] at hle
    rw [le_div_iff₀ hε]; linarith
  refine ⟨hcard, ?_⟩
  by_contra hinf
  obtain ⟨F, hFs, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈(f 1 - f 0) / ε⌉₊ + 1)
  have := hcard F fun a ha => hFs ha
  rw [hFc] at this
  push_cast at this
  linarith [Nat.le_ceil ((f 1 - f 0) / ε)]

/-- Problem 7(a), with the one-sided limits taken literally as Spivak's limits of
Chapter 5. -/
theorem problem7_a' {ε : ℝ} (hε : 0 < ε) :
    {a ∈ Ioo (0:ℝ) 1 | ∃ l r, ApproachesBelow f a l ∧ ApproachesAbove f a r ∧ ε < r - l}.Finite := by
  refine (problem7_a hf hε).2.subset ?_
  rintro a ⟨ha, l, r, hl, hr, hlr⟩
  refine ⟨ha, ?_⟩
  rw [below_unique (leftLim_spec hf ha) hl, above_unique (rightLim_spec hf ha) hr]
  exact hlr

/-- If the two one-sided limits agree, `f` is continuous at `a`. -/
theorem cont_of_jump_zero {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (h : rightLim f a ≤ leftLim f a) : ContinuousAtPoint f a := by
  have hL : leftLim f a ≤ f a := leftLim_le hf ha ⟨le_rfl, ha.2.le⟩
  have hR : f a ≤ rightLim f a := le_rightLim hf ha ⟨ha.1.le, le_rfl⟩
  have e1 : leftLim f a = f a := by linarith
  have e2 : rightLim f a = f a := by linarith
  have hb := leftLim_spec hf ha
  have ht := rightLim_spec hf ha
  rw [e1] at hb; rw [e2] at ht
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hb ε hε
  obtain ⟨δ', hδ', hd'⟩ := ht ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun x hx => ?_⟩
  rcases lt_trichotomy x a with h | rfl | h
  · rw [abs_lt] at hx
    exact hd x (by linarith) (by linarith [min_le_left δ δ'])
  · simpa using hε
  · rw [abs_lt] at hx
    exact hd' x (by linarith) (by linarith [min_le_right δ δ'])

/-- Problem 7(b): the set of points of `(0, 1)` at which `f` is discontinuous is
countable (each discontinuity has a jump `> 1/n` for some `n`). -/
theorem problem7_b : SeqCountable {a ∈ Ioo (0:ℝ) 1 | ¬ ContinuousAtPoint f a} := by
  rw [seqCountable_iff]
  refine (countable_iUnion fun n : ℕ =>
    (problem7_a hf (ε := 1 / (n + 1)) (by positivity)).2.countable).mono ?_
  rintro a ⟨ha, hnc⟩
  have hpos : 0 < rightLim f a - leftLim f a := by
    by_contra h; push_neg at h
    exact hnc (cont_of_jump_zero hf ha (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact mem_iUnion.mpr ⟨n, ha, hn⟩

/-- Problem 7(b), for the whole interval `[0, 1]` (the end points add at most two points). -/
theorem problem7_b' : SeqCountable {a ∈ Icc (0:ℝ) 1 | ¬ ContinuousAtPoint f a} := by
  have h := seqCountable_iff.mp (problem7_b hf)
  rw [seqCountable_iff]
  refine ((h.union (countable_singleton (0:ℝ))).union (countable_singleton (1:ℝ))).mono ?_
  rintro a ⟨ha, hnc⟩
  rcases ha.1.lt_or_eq with h0 | h0
  · rcases ha.2.lt_or_eq with h1 | h1
    · exact Or.inl (Or.inl ⟨⟨h0, h1⟩, hnc⟩)
    · exact Or.inr h1
  · exact Or.inl (Or.inr h0.symm)

end Problem7

/-! ## Problem 8: functions all of whose points are local maxima -/

/-- The values of `f` at its local maximum points (relative to `A`) form a countable set:
for each such `x` choose rationals `aₓ < x < bₓ` with `x` a maximum point on `(aₓ, bₓ)`;
then `f(x)` is *the* maximum value of `f` on `(aₓ, bₓ)`, and there are only countably many
such intervals. -/
theorem localMax_values (f : ℝ → ℝ) (A : Set ℝ) :
    {v | ∃ x, IsLocalMaxPoint f A x ∧ f x = v}.Countable := by
  have hsub : {v | ∃ x, IsLocalMaxPoint f A x ∧ f x = v} ⊆
      ⋃ rs : ℚ × ℚ, {v | ∃ x, IsMaxPointOn f (A ∩ Ioo (rs.1 : ℝ) rs.2) x ∧ f x = v} := by
    rintro v ⟨x, ⟨δ, hδ, ⟨hxA, _⟩, hmax⟩, rfl⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    exact mem_iUnion.mpr ⟨(r, s), x, ⟨⟨hxA, hr2, hs1⟩, fun y hy =>
      hmax y ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩, rfl⟩
  refine (countable_iUnion fun rs => Set.Subsingleton.countable ?_).mono hsub
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

/-- The same for local minimum points. -/
theorem localMin_values (f : ℝ → ℝ) (A : Set ℝ) :
    {v | ∃ x, IsLocalMinPoint f A x ∧ f x = v}.Countable := by
  have hsub : {v | ∃ x, IsLocalMinPoint f A x ∧ f x = v} ⊆
      ⋃ rs : ℚ × ℚ, {v | ∃ x, IsMinPointOn f (A ∩ Ioo (rs.1 : ℝ) rs.2) x ∧ f x = v} := by
    rintro v ⟨x, ⟨δ, hδ, ⟨hxA, _⟩, hmin⟩, rfl⟩
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    exact mem_iUnion.mpr ⟨(r, s), x, ⟨⟨hxA, hr2, hs1⟩, fun y hy =>
      hmin y ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩, rfl⟩
  refine (countable_iUnion fun rs => Set.Subsingleton.countable ?_).mono hsub
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Problem 8(a): if every point is a local maximum point for `f` (no continuity assumed),
then `f` takes on only a countable set of values. -/
theorem problem8_a {f : ℝ → ℝ} (h : ∀ x, IsLocalMaxPoint f univ x) : SeqCountable (range f) :=
  seqCountable_iff.mpr ((localMax_values f univ).mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, h x, rfl⟩))

/-- A function continuous on `[a, b]` taking only countably many values there is constant:
otherwise by the Intermediate Value Theorem it would take every value of an interval,
and an interval of positive length is not countable. -/
theorem const_of_countable {f : ℝ → ℝ} {a b : ℝ} (hc : Chapter07.ContinuousOnIcc f a b)
    (hcount : (f '' Icc a b).Countable) : ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  by_contra hne
  have hcon : ContinuousOn f (uIcc a x) := by
    rw [uIcc_of_le hx.1]
    exact fun y hy => (Bridge.to_continuousAt (hc y ⟨hy.1, hy.2.trans hx.2⟩)).continuousWithinAt
  have hsub : uIcc (f a) (f x) ⊆ f '' Icc a b :=
    (intermediate_value_uIcc hcon).trans
      (image_mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2))
  have hIoo : (Ioo (f a ⊓ f x) (f a ⊔ f x)).Countable :=
    hcount.mono (Ioo_subset_Icc_self.trans hsub)
  have h0 := hIoo.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  have := inf_lt_sup.mpr (Ne.symm hne)
  linarith

/-- Problem 8(b): Problem 11-66(a) as a corollary: if `f` is continuous on `[a, b]` and
every point of `[a, b]` is a local maximum point, `f` is constant on `[a, b]`. -/
theorem problem8_b {f : ℝ → ℝ} {a b : ℝ} (hc : Chapter07.ContinuousOnIcc f a b)
    (h : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  const_of_countable hc ((localMax_values f (Icc a b)).mono
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h x hx, rfl⟩))

/-- Problem 8(b), the version for local minimum points. -/
theorem problem8_b_min {f : ℝ → ℝ} {a b : ℝ} (hc : Chapter07.ContinuousOnIcc f a b)
    (h : ∀ x ∈ Icc a b, IsLocalMinPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  const_of_countable hc ((localMin_values f (Icc a b)).mono
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h x hx, rfl⟩))

/-- Problem 8(c): Problem 11-66(b) similarly: if `f` is continuous on `[a, b]` and every
point is either a local maximum or a local minimum point, `f` is constant. -/
theorem problem8_c {f : ℝ → ℝ} {a b : ℝ} (hc : Chapter07.ContinuousOnIcc f a b)
    (h : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x ∨ IsLocalMinPoint f (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a := by
  refine const_of_countable hc (((localMax_values f (Icc a b)).union
    (localMin_values f (Icc a b))).mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  rcases h x hx with h | h
  · exact Or.inl ⟨x, h, rfl⟩
  · exact Or.inr ⟨x, h, rfl⟩

/-- Problem 8(c), on the whole line: a continuous function every point of which is a local
maximum or a local minimum point is constant. -/
theorem problem8_c' {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x)
    (h : ∀ x, IsLocalMaxPoint f univ x ∨ IsLocalMinPoint f univ x) (x y : ℝ) : f x = f y := by
  have hcount : (range f).Countable := ((localMax_values f univ).union
    (localMin_values f univ)).mono (by
      rintro _ ⟨z, rfl⟩
      rcases h z with h | h
      · exact Or.inl ⟨z, h, rfl⟩
      · exact Or.inr ⟨z, h, rfl⟩)
  have key := const_of_countable (a := min x y) (b := max x y) (fun z _ => hc z)
    (hcount.mono (image_subset_range _ _))
  rw [key x ⟨min_le_left x y, le_max_left x y⟩, key y ⟨min_le_right x y, le_max_right x y⟩]

end Chapter21
end Spivak
