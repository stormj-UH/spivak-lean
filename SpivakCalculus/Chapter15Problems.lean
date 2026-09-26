/-
# Spivak, *Calculus*, Chapter 15: Problems

All 33 problems of Chapter 15, every part.

**Conventions.** Chapter 15 constructs Spivak's `π`, `sin`, `cos` (`piS`, `sinS`, `cosS`) and
proves `piS_eq : piS = π`, `sinS_eq : sinS = Real.sin`, `cosS_eq : cosS = Real.cos`. We therefore
state the problems with `Real.sin`, `Real.cos`, `Real.tan`, `Real.arcsin`, `Real.arccos`,
`Real.arctan` (Spivak's functions, by those lemmas) and freely use their Mathlib properties.
Derivatives are Spivak's `HasDerivAtPoint`, integrals Chapter 13's `integral`, limits
Chapter 5's `ApproachesLimit`, `ApproachesAtTop`, …; the addition formulas are taken from
Spivak's Theorem 5 (`sin_add'`, `problem6`).

Tools proved first: Spivak's limits are Mathlib's filter limits (`approaches_iff_tendsto`,
`atTop_iff_tendsto`, …); for continuous `f` the Darboux integral is the interval integral
(`integral_eq_intervalIntegral`) so the Second Fundamental Theorem holds in any order of the
limits (`ftc2`); and l'Hôpital's Rule (Theorem 11-9) at `0` in a convenient form (`lh0`).

Notes on the text (the OCR is garbled in places):
* 1(iv) is read as `arcsin (1/√(1 + x²))`; 1(ii) is differentiable only where
  `arctan (arccos x) < 1`, which is made a hypothesis.
* 4(d): `tan (x + kπ) - (x + kπ) = (tan x - x) - kπ`, so the graph on `(kπ - π/2, kπ + π/2)`
  is the one on `(-π/2, π/2)` translated by `(kπ, -kπ)`.
* 29(c): on `(kπ - π/2, kπ + π/2)` we take `cos x = (-1)ᵏ/√(1 + tan² x)` (the printed text is
  illegible here; with the sign omitted the function would be `|cos|`, for which `cos'' = -cos`
  fails at the points `kπ + π/2`).
* 32(b): the conclusion is
  `[φ₁'(b)φ₂(b) - φ₁'(a)φ₂(a)] - [φ₁(b)φ₂'(b) - φ₁(a)φ₂'(a)] > 0`
  (`(φ₁'φ₂ - φ₁φ₂')' = φ₁''φ₂ - φ₁φ₂''`); we also need `g₁`, `g₂` continuous.
-/
import SpivakCalculus.Chapter15

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter15

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real Filter Topology

/-! ## Tools: Spivak's limits and integrals versus Mathlib's -/

/-- Spivak's limit is Mathlib's punctured-neighbourhood limit. -/
theorem approaches_iff_tendsto {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesLimit f a l ↔ Tendsto f (𝓝[≠] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx hxa => by
      rw [Real.dist_eq] at hxa ⊢
      exact hd x (abs_pos.mpr (sub_ne_zero.mpr hx)) hxa⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun x h0 hxa => by
      have := hd (x := x) (sub_ne_zero.mp (abs_pos.mp h0)) (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at this⟩

/-- Spivak's `lim_{x→∞}` is Mathlib's `atTop` limit. -/
theorem atTop_iff_tendsto {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAtTop f l ↔ Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N + 1, fun x hx => ?_⟩
    rw [Real.dist_eq]; exact hN x (by linarith)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

theorem atBot_iff_tendsto {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAtBot f l ↔ Tendsto f atBot (𝓝 l) := by
  rw [atBot_basis.tendsto_iff Metric.nhds_basis_ball]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N - 1, trivial, fun x hx => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]; exact hN x (by linarith [show x ≤ N - 1 from hx])
  · intro h ε hε
    obtain ⟨N, -, hN⟩ := h ε hε
    exact ⟨N, fun x hx => by
      have := hN x (show x ≤ N from hx.le); rwa [Metric.mem_ball, Real.dist_eq] at this⟩

theorem approachesBelow_iff_tendsto {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesBelow f a l ↔ Tendsto f (𝓝[<] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxa => ?_⟩
    have hx' : x < a := hx
    rw [Real.dist_eq] at hxa ⊢
    rw [abs_of_neg (by linarith)] at hxa
    exact hd x (by linarith) (by linarith)
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x h0 hxa => ?_⟩
    have := hd (x := x) (show x < a by linarith) (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    rwa [Real.dist_eq] at this

theorem approachesAbove_iff_tendsto {f : ℝ → ℝ} {a l : ℝ} :
    ApproachesAbove f a l ↔ Tendsto f (𝓝[>] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxa => ?_⟩
    have hx' : a < x := hx
    rw [Real.dist_eq] at hxa ⊢
    rw [abs_of_pos (by linarith)] at hxa
    exact hd x (by linarith) (by linarith)
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun x h0 hxa => ?_⟩
    have := hd (x := x) (show a < x by linarith) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rwa [Real.dist_eq] at this

/-- A function continuous at `a` approaches its value there. -/
theorem lim_of_cont {f : ℝ → ℝ} {a l : ℝ} (hc : ContinuousAt f a) (hl : f a = l) :
    ApproachesLimit f a l :=
  approaches_iff_tendsto.mpr (hl ▸ hc.tendsto.mono_left nhdsWithin_le_nhds)

theorem cont_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : Cont f :=
  fun x => Bridge.of_continuousAt hf.continuousAt

/-- For continuous `f`, Spivak's (Darboux) integral is Mathlib's interval integral. -/
theorem integral_eq_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    integral f a b = ∫ x in a..b, f x := by
  have key : ∀ a b : ℝ, a < b → integral f a b = ∫ x in a..b, f x := by
    intro a b hab
    have := Chapter14.corollary hab (fun x _ => Bridge.of_continuousAt hf.continuousAt)
      (g := fun u => ∫ x in a..u, f x)
      (fun x _ => Bridge.of_hasDerivAt (hf.integral_hasStrictDerivAt a x).hasDerivAt)
    rw [this]; simp
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a b h
  · simp [integral_self]
  · rw [integral_swap, key b a h, intervalIntegral.integral_symm, neg_neg]

/-- The Second Fundamental Theorem, in any order of the limits, for continuous `f`. -/
theorem ftc2 {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (a b : ℝ) :
    integral f a b = F b - F a := by
  rw [integral_eq_intervalIntegral hf]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (hf.intervalIntegrable a b)

/-- l'Hôpital's Rule at `0` (Theorem 11-9) in the form used repeatedly below. -/
theorem lh0 {f g f' g' : ℝ → ℝ} {L δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hfd : ∀ x, HasDerivAt f (f' x) x)
    (hgd : ∀ x, HasDerivAt g (g' x) x) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hg' : ∀ x, x ≠ 0 → |x| < δ₀ → g' x ≠ 0)
    (hlim : ApproachesLimit (fun x => f' x / g' x) 0 L) :
    ApproachesLimit (fun x => f x / g x) 0 L :=
  Chapter11.theorem9 hδ₀ (lim_of_cont (hfd 0).continuousAt hf0) (lim_of_cont (hgd 0).continuousAt hg0)
    (fun x _ _ => Bridge.of_hasDerivAt (hfd x)) (fun x _ _ => Bridge.of_hasDerivAt (hgd x))
    (fun x h0 h => hg' x (by simpa using (abs_pos.mp h0)) (by simpa using h)) hlim

/-! ## Problem 1 -/

/-- Problem 1(i): `(arctan ∘ arctan ∘ arctan)'`. -/
theorem problem1_i (x : ℝ) :
    HasDerivAtPoint (fun x => arctan (arctan (arctan x))) x
      (1 / (1 + arctan (arctan x) ^ 2) * (1 / (1 + arctan x ^ 2) * (1 / (1 + x ^ 2)))) :=
  Bridge.of_hasDerivAt ((hasDerivAt_arctan _).comp x ((hasDerivAt_arctan _).comp x (hasDerivAt_arctan x)))

/-- Problem 1(ii): `(arcsin ∘ arctan ∘ arccos)'`, where it is defined: this needs
`-1 < x < 1` and `arctan (arccos x) < 1` (i.e. `arccos x < tan 1`). -/
theorem problem1_ii {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (h1 : arctan (arccos x) < 1) :
    HasDerivAtPoint (fun x => arcsin (arctan (arccos x))) x
      (1 / √(1 - arctan (arccos x) ^ 2) * (1 / (1 + arccos x ^ 2) * -(1 / √(1 - x ^ 2)))) := by
  have hpos : 0 < arctan (arccos x) := by
    rw [← arctan_zero]; exact arctan_strictMono (arccos_pos.mpr hx.2)
  have h3 : HasDerivAt arccos (-(1 / √(1 - x ^ 2))) x :=
    hasDerivAt_arccos (show -1 < x from hx.1).ne' hx.2.ne
  have h2 := (hasDerivAt_arctan (arccos x)).comp x h3
  have h1' : HasDerivAt arcsin (1 / √(1 - arctan (arccos x) ^ 2)) (arctan (arccos x)) :=
    hasDerivAt_arcsin (show -1 < arctan (arccos x) by linarith).ne' h1.ne
  exact Bridge.of_hasDerivAt (HasDerivAt.comp (h := fun x => arctan (arccos x)) x h1' h2)

/-- Problem 1(iii): `(arctan (tan x · arctan x))'`, for `cos x ≠ 0`. -/
theorem problem1_iii {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAtPoint (fun x => arctan (tan x * arctan x)) x
      (1 / (1 + (tan x * arctan x) ^ 2) *
        (1 / cos x ^ 2 * arctan x + tan x * (1 / (1 + x ^ 2)))) :=
  Bridge.of_hasDerivAt ((hasDerivAt_arctan _).comp x ((hasDerivAt_tan hx).mul (hasDerivAt_arctan x)))

/-- Problem 1(iv): `f(x) = arcsin (1/√(1 + x²))` has `f'(x) = -1/(1 + x²)` for `x > 0`
and `f'(x) = 1/(1 + x²)` for `x < 0`; in one formula, `-(x/|x|)/(1 + x²)`. -/
theorem problem1_iv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => arcsin (1 / √(1 + x ^ 2))) x (-(x / |x|) / (1 + x ^ 2)) := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr h1
  have hss : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1.le
  have hx2 : 0 < x ^ 2 := by positivity
  have hs1 : 1 < √(1 + x ^ 2) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hlt : (√(1 + x ^ 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
  have hgt : -1 < (√(1 + x ^ 2))⁻¹ := by linarith [inv_pos.mpr hs]
  have hsq : HasDerivAt (fun x => 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hc := (hasDerivAt_arcsin hgt.ne' hlt.ne).comp x ((hsq.sqrt h1.ne').inv hs.ne')
  have e : (fun x => arcsin (1 / √(1 + x ^ 2))) = arcsin ∘ (fun x => (√(1 + x ^ 2))⁻¹) := by
    funext y; simp [Function.comp, one_div]
  rw [e]
  refine Bridge.of_hasDerivAt (hc.congr_deriv ?_)
  have hq : 1 - ((√(1 + x ^ 2))⁻¹) ^ 2 = x ^ 2 / (1 + x ^ 2) := by
    rw [inv_pow, hss]; field_simp; ring
  rw [hq, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs, hss]
  have ha : 0 < |x| := abs_pos.mpr hx
  field_simp

/-! ## Problem 2: limits by l'Hôpital's Rule -/

theorem hd_lin (c x : ℝ) : HasDerivAt (fun x => c * x) c x := by
  simpa using (hasDerivAt_id x).const_mul c

theorem hd_sq (c x : ℝ) : HasDerivAt (fun x => c * x ^ 2) (2 * c * x) x := by
  exact ((hasDerivAt_pow 2 x).const_mul c).congr_deriv (by simp; ring)

theorem hd_cube (c x : ℝ) : HasDerivAt (fun x => c * x ^ 3) (3 * c * x ^ 2) x := by
  exact ((hasDerivAt_pow 3 x).const_mul c).congr_deriv (by simp; ring)

theorem hd_four (c x : ℝ) : HasDerivAt (fun x => c * x ^ 4) (4 * c * x ^ 3) x := by
  exact ((hasDerivAt_pow 4 x).const_mul c).congr_deriv (by simp; ring)

theorem hd_sin_poly (x : ℝ) : HasDerivAt (fun x => sin x - x + x ^ 3 / 6) (cos x - 1 + x ^ 2 / 2) x := by
  exact (((hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv
    (by simp; ring)

theorem hd_cos_poly (x : ℝ) : HasDerivAt (fun x => cos x - 1 + x ^ 2 / 2) (x - sin x) x := by
  exact (((hasDerivAt_cos x).sub_const 1).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
    (by simp; ring)

theorem hd_x_sub_sin (x : ℝ) : HasDerivAt (fun x => x - sin x) (1 - cos x) x :=
  (hasDerivAt_id x).sub (hasDerivAt_sin x)

theorem hd_one_sub_cos (x : ℝ) : HasDerivAt (fun x => 1 - cos x) (sin x) x := by
  simpa using (hasDerivAt_cos x).const_sub 1

theorem ne_pow {c : ℝ} (hc : c ≠ 0) (n : ℕ) : ∀ x : ℝ, x ≠ 0 → |x| < 1 → c * x ^ n ≠ 0 :=
  fun x hx _ => mul_ne_zero hc (pow_ne_zero n hx)

/-- `(1 - cos x)/(c x) → 0`. -/
theorem lim_one_sub_cos {c : ℝ} (hc : c ≠ 0) :
    ApproachesLimit (fun x => (1 - cos x) / (c * x)) 0 0 :=
  lh0 (f' := sin) (g' := fun _ => c) one_pos hd_one_sub_cos (hd_lin c) (by simp) (by simp)
    (fun _ _ _ => hc) (lim_of_cont (continuous_sin.div_const c).continuousAt (by simp))

/-- `(x - sin x)/(c x²) → 0`. -/
theorem lim_x_sub_sin {c : ℝ} (hc : c ≠ 0) :
    ApproachesLimit (fun x => (x - sin x) / (c * x ^ 2)) 0 0 :=
  lh0 (f' := fun x => 1 - cos x) (g' := fun x => 2 * c * x) one_pos hd_x_sub_sin (hd_sq c)
    (by simp) (by simp) (fun x hx _ => mul_ne_zero (by simpa using hc) hx)
    (lim_one_sub_cos (c := 2 * c) (by simpa using hc))

/-- `(cos x - 1 + x²/2)/(c x³) → 0`. -/
theorem lim_cos_poly3 {c : ℝ} (hc : c ≠ 0) :
    ApproachesLimit (fun x => (cos x - 1 + x ^ 2 / 2) / (c * x ^ 3)) 0 0 :=
  lh0 (f' := fun x => x - sin x) (g' := fun x => 3 * c * x ^ 2) one_pos hd_cos_poly (hd_cube c)
    (by simp) (by simp) (fun x hx _ => mul_ne_zero (by simpa using hc) (pow_ne_zero 2 hx))
    (lim_x_sub_sin (c := 3 * c) (by simpa using hc))

/-- `(x - sin x)/(c x) → 0`. -/
theorem lim_x_sub_sin_lin {c : ℝ} (hc : c ≠ 0) :
    ApproachesLimit (fun x => (x - sin x) / (c * x)) 0 0 :=
  lh0 (f' := fun x => 1 - cos x) (g' := fun _ => c) one_pos hd_x_sub_sin (hd_lin c) (by simp) (by simp)
    (fun _ _ _ => hc) (lim_of_cont (by fun_prop) (by simp))

/-- Problem 2(i): `(sin x - x + x³/6)/x³ → 0`. -/
theorem problem2_i : ApproachesLimit (fun x => (sin x - x + x ^ 3 / 6) / x ^ 3) 0 0 := by
  have h : ApproachesLimit (fun x => (cos x - 1 + x ^ 2 / 2) / (3 * 1 * x ^ 2)) 0 0 :=
    lh0 (f' := fun x => x - sin x) (g' := fun x => 2 * (3 * 1) * x) one_pos hd_cos_poly
      (hd_sq (3 * 1)) (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) hx)
      (lim_x_sub_sin_lin (c := 2 * (3 * 1)) (by norm_num))
  have := lh0 (f' := fun x => cos x - 1 + x ^ 2 / 2) (g' := fun x => 3 * 1 * x ^ 2) one_pos
    hd_sin_poly (hd_cube 1) (by simp) (by simp)
    (fun x hx _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) h
  simpa using this

/-- Problem 2(ii): `(sin x - x + x³/6)/x⁴ → 0`. -/
theorem problem2_ii : ApproachesLimit (fun x => (sin x - x + x ^ 3 / 6) / x ^ 4) 0 0 := by
  have := lh0 (f' := fun x => cos x - 1 + x ^ 2 / 2) (g' := fun x => 4 * 1 * x ^ 3) one_pos
    hd_sin_poly (hd_four 1) (by simp) (by simp)
    (fun x hx _ => mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) (lim_cos_poly3 (c := 4 * 1) (by norm_num))
  simpa using this

/-- Problem 2(iii): `(cos x - 1 + x²/2)/x² → 0`. -/
theorem problem2_iii : ApproachesLimit (fun x => (cos x - 1 + x ^ 2 / 2) / x ^ 2) 0 0 := by
  have := lh0 (f' := fun x => x - sin x) (g' := fun x => 2 * 1 * x) one_pos hd_cos_poly (hd_sq 1)
    (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) hx) (lim_x_sub_sin_lin (c := 2 * 1) (by norm_num))
  simpa using this

/-- Problem 2(iv): `(cos x - 1 + x²/2)/x⁴ → 1/24`. -/
theorem problem2_iv : ApproachesLimit (fun x => (cos x - 1 + x ^ 2 / 2) / x ^ 4) 0 (1 / 24) := by
  have h4 : ApproachesLimit (fun x => sin x / (2 * (3 * (4 * 1)) * x)) 0 (1 / 24) :=
    lh0 (f' := cos) (g' := fun _ => 2 * (3 * (4 * 1))) one_pos hasDerivAt_sin (hd_lin _) (by simp)
      (by simp) (fun _ _ _ => by norm_num)
      (lim_of_cont (continuous_cos.div_const _).continuousAt (by norm_num))
  have h3 : ApproachesLimit (fun x => (1 - cos x) / (3 * (4 * 1) * x ^ 2)) 0 (1 / 24) :=
    lh0 (f' := sin) (g' := fun x => 2 * (3 * (4 * 1)) * x) one_pos hd_one_sub_cos (hd_sq _)
      (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) hx) h4
  have h2 : ApproachesLimit (fun x => (x - sin x) / (4 * 1 * x ^ 3)) 0 (1 / 24) :=
    lh0 (f' := fun x => 1 - cos x) (g' := fun x => 3 * (4 * 1) * x ^ 2) one_pos hd_x_sub_sin
      (hd_cube _) (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) h3
  have := lh0 (f' := fun x => x - sin x) (g' := fun x => 4 * 1 * x ^ 3) one_pos hd_cos_poly
    (hd_four 1) (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) (pow_ne_zero 3 hx)) h2
  simpa using this

/-- Problem 2(v): `(arctan x - x + x³/3)/x³ → 0`. -/
theorem problem2_v : ApproachesLimit (fun x => (arctan x - x + x ^ 3 / 3) / x ^ 3) 0 0 := by
  have hd : ∀ x, HasDerivAt (fun x => arctan x - x + x ^ 3 / 3) (1 / (1 + x ^ 2) - 1 + x ^ 2) x := by
    intro x
    exact (((hasDerivAt_arctan x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
      (by simp)
  have h : ApproachesLimit (fun x => (1 / (1 + x ^ 2) - 1 + x ^ 2) / (3 * 1 * x ^ 2)) 0 0 := by
    refine Chapter05.problem11 one_pos (fun x hx _ => ?_) (lim_of_cont (f := fun x => x ^ 2 / (3 * (1 + x ^ 2)))
      (by fun_prop (disch := positivity)) (by simp))
    have hx : x ≠ 0 := by simpa using abs_pos.mp hx
    have : 0 < 1 + x ^ 2 := by positivity
    field_simp
    ring
  have := lh0 (f' := fun x => 1 / (1 + x ^ 2) - 1 + x ^ 2) (g' := fun x => 3 * 1 * x ^ 2) one_pos
    hd (hd_cube 1) (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) h
  simpa using this

/-- Problem 2(vi): `1/x - 1/sin x → 0`. -/
theorem problem2_vi : ApproachesLimit (fun x => 1 / x - 1 / sin x) 0 0 := by
  -- for `0 < |x| < 1/2`: `cos x ≥ 7/8` and `|x sin x| ≤ x² ≤ 1/4`
  have hcos : ∀ x : ℝ, |x| < 1 / 2 → 7 / 8 ≤ cos x := fun x hx => by
    have := one_sub_sq_div_two_le_cos (x := x)
    have : x ^ 2 < 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
    linarith
  have hxs : ∀ x : ℝ, |x * sin x| ≤ x ^ 2 := fun x => by
    rw [abs_mul, ← sq_abs x, sq]; exact mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg x)
  have hsin : ∀ x : ℝ, x ≠ 0 → |x| < 1 / 2 → sin x ≠ 0 := fun x hx h => by
    intro h0
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h0
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hx hk.symm
    have : π ≤ |x| := by
      rw [← hk, abs_mul, abs_of_pos pi_pos]
      have : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [pi_pos]
    linarith [pi_gt_three]
  have hd2 : ∀ x, HasDerivAt (fun x => sin x + x * cos x) (2 * cos x - x * sin x) x := fun x => by
    exact ((hasDerivAt_sin x).add ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv (by ring)
  have hd1 : ∀ x, HasDerivAt (fun x => x * sin x) (sin x + x * cos x) x := fun x => by
    exact ((hasDerivAt_id' x).mul (hasDerivAt_sin x)).congr_deriv (by ring)
  have hd3 : ∀ x, HasDerivAt (fun x => cos x - 1) (-sin x) x := fun x => (hasDerivAt_cos x).sub_const 1
  have h2 : ApproachesLimit (fun x => (cos x - 1) / (sin x + x * cos x)) 0 0 :=
    lh0 (f' := fun x => -sin x) (g' := fun x => 2 * cos x - x * sin x) (by norm_num : (0:ℝ) < 1 / 2)
      hd3 hd2 (by simp) (by simp)
      (fun x _ hx => ne_of_gt (by
        have := hcos x hx; have := hxs x; rw [abs_le] at this
        have : x ^ 2 < 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
        linarith))
      (lim_of_cont (by fun_prop (disch := norm_num)) (by simp))
  have h1 : ApproachesLimit (fun x => (sin x - x) / (x * sin x)) 0 0 :=
    lh0 (f' := fun x => cos x - 1) (g' := fun x => sin x + x * cos x) (by norm_num : (0:ℝ) < 1 / 2)
      (fun x => (hasDerivAt_sin x).sub (hasDerivAt_id x)) hd1 (by simp) (by simp)
      (fun x hx hx2 => by
        -- `sin x + x cos x` has the sign of `x`
        have hc := hcos x hx2
        rcases lt_or_gt_of_ne hx with h | h
        · have : sin x < 0 := sin_neg_of_neg_of_neg_pi_lt h (by linarith [abs_lt.mp hx2, pi_gt_three])
          exact ne_of_lt (by nlinarith)
        · have : 0 < sin x := sin_pos_of_pos_of_lt_pi h (by linarith [abs_lt.mp hx2, pi_gt_three])
          exact ne_of_gt (by nlinarith))
      h2
  refine Chapter05.problem11 (by norm_num : (0:ℝ) < 1 / 2) (fun x hx0 hx => ?_) h1
  have hx0 : x ≠ 0 := by simpa using abs_pos.mp hx0
  have hs := hsin x hx0 (by simpa using hx)
  field_simp

/-! ## Problem 3 -/

/-- The function of Problem 3: `sin x / x`, with value `1` at `0`. -/
noncomputable def sinc (x : ℝ) : ℝ := if x = 0 then 1 else sin x / x

/-- Its derivative: `(x cos x - sin x)/x²`, and `0` at `0`. -/
noncomputable def sinc' (x : ℝ) : ℝ := if x = 0 then 0 else (x * cos x - sin x) / x ^ 2

theorem sinc_zero : sinc 0 = 1 := by simp [sinc]
theorem sinc_of_ne {x : ℝ} (hx : x ≠ 0) : sinc x = sin x / x := by simp [sinc, hx]
theorem sinc'_zero : sinc' 0 = 0 := by simp [sinc']
theorem sinc'_of_ne {x : ℝ} (hx : x ≠ 0) : sinc' x = (x * cos x - sin x) / x ^ 2 := by simp [sinc', hx]

/-- Problem 3(a): `f'(0) = 0`. -/
theorem problem3_a : HasDerivAtPoint sinc 0 0 := by
  refine Chapter05.problem11 one_pos (fun h hh _ => ?_) (lim_x_sub_sin (c := -1) (by norm_num))
  have hh : h ≠ 0 := by simpa using abs_pos.mp hh
  show (h - sin h) / (-1 * h ^ 2) = (sinc (0 + h) - sinc 0) / h
  rw [zero_add, sinc_zero, sinc_of_ne hh]
  field_simp
  ring

/-- `f' = sinc'` everywhere. -/
theorem hasDeriv_sinc (x : ℝ) : HasDerivAtPoint sinc x (sinc' x) := by
  by_cases hx : x = 0
  · subst hx; rw [sinc'_zero]; exact problem3_a
  · have hd := (hasDerivAt_sin x).div (hasDerivAt_id' x) hx
    have heq : (fun y => sin y / y) =ᶠ[𝓝 x] sinc := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      rw [sinc_of_ne hy]
    refine Bridge.of_hasDerivAt ((hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_)
    rw [sinc'_of_ne hx]; ring

/-- Problem 3(b): `f''(0) = -1/3`. -/
theorem problem3_b : HasSecondDerivAtPoint sinc sinc' 0 (-1 / 3) := by
  refine ⟨hasDeriv_sinc, ?_⟩
  -- `(x cos x - sin x)/x³ → -1/3`, by l'Hôpital's Rule three times
  have h3 : ApproachesLimit (fun x => -(sin x + x * cos x) / (2 * (3 * 1) * x)) 0 (-1 / 3) :=
    lh0 (f' := fun x => -(cos x + (cos x - x * sin x))) (g' := fun _ => 2 * (3 * 1)) one_pos
      (fun x => ((hasDerivAt_sin x).add ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).neg.congr_deriv
        (by ring))
      (hd_lin _) (by simp) (by simp) (fun _ _ _ => by norm_num)
      (lim_of_cont (by fun_prop) (by norm_num))
  have h2 : ApproachesLimit (fun x => -(x * sin x) / (3 * 1 * x ^ 2)) 0 (-1 / 3) :=
    lh0 (f' := fun x => -(sin x + x * cos x)) (g' := fun x => 2 * (3 * 1) * x) one_pos
      (fun x => ((hasDerivAt_id' x).mul (hasDerivAt_sin x)).neg.congr_deriv (by ring))
      (hd_sq _) (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) hx) h3
  have h1 : ApproachesLimit (fun x => (x * cos x - sin x) / (1 * x ^ 3)) 0 (-1 / 3) :=
    lh0 (f' := fun x => -(x * sin x)) (g' := fun x => 3 * 1 * x ^ 2) one_pos
      (fun x => (((hasDerivAt_id' x).mul (hasDerivAt_cos x)).sub (hasDerivAt_sin x)).congr_deriv
        (by ring))
      (hd_cube _) (by simp) (by simp) (fun x hx _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) h2
  refine Chapter05.problem11 one_pos (fun h hh _ => ?_) h1
  have hh : h ≠ 0 := by simpa using abs_pos.mp hh
  show (h * cos h - sin h) / (1 * h ^ 3) = (sinc' (0 + h) - sinc' 0) / h
  rw [zero_add, sinc'_zero, sinc'_of_ne hh]
  field_simp
  ring

/-! ## Problem 4: the analytic content of the graphs -/

/-- `|sin x - sin y| < |x - y|` for `x ≠ y` (this is Problem 25, needed already here). -/
theorem abs_sin_sub_lt {x y : ℝ} (hxy : x ≠ y) : |sin x - sin y| < |x - y| := by
  rw [sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 : |sin ((x - y) / 2)| < |(x - y) / 2| :=
    abs_sin_lt_abs (div_ne_zero (sub_ne_zero.mpr hxy) two_ne_zero)
  have h2 : |cos ((x + y) / 2)| ≤ 1 := abs_cos_le_one _
  rw [abs_div, abs_two] at h1
  nlinarith [abs_nonneg (sin ((x - y) / 2)), abs_nonneg (cos ((x + y) / 2))]

/-- Problem 4(a): `f(x) = sin 2x` has period `π`, derivative `2 cos 2x`, zeros exactly at
the multiples of `π/2`, maxima `1` at `π/4 + kπ` and minima `-1` at `3π/4 + kπ`. -/
theorem problem4_a :
    (∀ x, sin (2 * (x + π)) = sin (2 * x)) ∧
    (∀ x, HasDerivAtPoint (fun x => sin (2 * x)) x (2 * cos (2 * x))) ∧
    (∀ x, sin (2 * x) = 0 ↔ ∃ k : ℤ, x = k * π / 2) ∧
    (∀ k : ℤ, sin (2 * (π / 4 + k * π)) = 1 ∧ sin (2 * (3 * π / 4 + k * π)) = -1) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [show 2 * (x + π) = 2 * x + ((1:ℤ):ℝ) * (2 * π) by push_cast; ring, sin_add_int_mul_two_pi]
  · exact Bridge.of_hasDerivAt (((hasDerivAt_id' x).const_mul 2).sin.congr_deriv (by ring))
  · rw [sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by linarith⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  · rw [show 2 * (π / 4 + k * π) = π / 2 + (k:ℝ) * (2 * π) by ring, sin_add_int_mul_two_pi,
      sin_pi_div_two]
  · rw [show 2 * (3 * π / 4 + k * π) = -(π / 2) + ((k + 1 : ℤ):ℝ) * (2 * π) by push_cast; ring,
      sin_add_int_mul_two_pi, sin_neg, sin_pi_div_two]

/-- Problem 4(b): `f(x) = sin (x²)` is even, `f'(x) = cos(x²)·2x` (so `f'(0) = 0`), its zeros
are the `x` with `x² = kπ`, and it takes the value `1` at `√(π/2 + 2kπ)`. -/
theorem problem4_b :
    (∀ x, sin ((-x) ^ 2) = sin (x ^ 2)) ∧
    (∀ x, HasDerivAtPoint (fun x => sin (x ^ 2)) x (cos (x ^ 2) * (2 * x))) ∧
    HasDerivAtPoint (fun x => sin (x ^ 2)) 0 0 ∧
    (∀ x, sin (x ^ 2) = 0 ↔ ∃ k : ℕ, x ^ 2 = k * π) ∧
    (∀ k : ℕ, sin (√(π / 2 + 2 * k * π) ^ 2) = 1) := by
  have hd : ∀ x, HasDerivAtPoint (fun x => sin (x ^ 2)) x (cos (x ^ 2) * (2 * x)) := fun x =>
    Bridge.of_hasDerivAt ((hasDerivAt_pow 2 x).sin.congr_deriv (by norm_num))
  refine ⟨fun x => by rw [neg_sq], hd, by simpa using hd 0, fun x => ?_, fun k => ?_⟩
  · rw [sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      have h0 : (0:ℤ) ≤ n := by
        have : (0:ℝ) ≤ n := by
          by_contra h; push_neg at h; nlinarith [pi_pos, sq_nonneg x]
        exact_mod_cast this
      have h1 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      exact ⟨n.toNat, by rw [h1, hn]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by push_cast; linarith⟩
  · rw [Real.sq_sqrt (by positivity), show π / 2 + 2 * k * π = π / 2 + ((k:ℤ):ℝ) * (2 * π) by
      push_cast; ring, sin_add_int_mul_two_pi, sin_pi_div_two]

/-- The roots `(-1 ± √33)/8` of `4c² + c - 2`. -/
noncomputable def c₁ : ℝ := (-1 + √33) / 8
noncomputable def c₂ : ℝ := (-1 - √33) / 8

theorem sqrt33_sq : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
theorem five_lt_sqrt33 : 5 < √33 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
theorem sqrt33_lt_six : √33 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem c₁_mem : c₁ ∈ Ioo (-1:ℝ) 1 := by
  unfold c₁; constructor <;> linarith [five_lt_sqrt33, sqrt33_lt_six]
theorem c₂_mem : c₂ ∈ Ioo (-1:ℝ) 1 := by
  unfold c₂; constructor <;> linarith [five_lt_sqrt33, sqrt33_lt_six]

/-- On `[0, 2π]`, `cos x = c` exactly at `arccos c` and `2π - arccos c`. -/
theorem cos_eq_iff_on {c x : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) (hx : x ∈ Icc 0 (2 * π)) :
    cos x = c ↔ x = arccos c ∨ x = 2 * π - arccos c := by
  have e : ∀ t, cos (2 * π - t) = cos t := fun t => by
    rw [show 2 * π - t = -t + ((1:ℤ):ℝ) * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi, cos_neg]
  constructor
  · rintro rfl
    rcases le_total x π with h | h
    · exact Or.inl (arccos_cos hx.1 h).symm
    · right
      have := arccos_cos (x := 2 * π - x) (by linarith [hx.2]) (by linarith)
      rw [e] at this; linarith
  · rintro (rfl | rfl)
    · exact cos_arccos hc.1 hc.2
    · rw [e]; exact cos_arccos hc.1 hc.2

theorem sin_arccos_pos {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < sin (arccos c) := by
  rw [sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [hc.1, hc.2])

/-- Problem 4(c): `f(x) = sin x + sin 2x`. `f'(x) = cos x + 2 cos 2x` vanishes exactly when
`cos x = (-1 ± √33)/8`, i.e. at four points of `[0, 2π]`, and `f'' = -sin x (1 + 8 cos x)`
is negative (local max), positive (local min), positive (min), negative (max) there. -/
theorem problem4_c :
    (∀ x, HasDerivAtPoint (fun x => sin x + sin (2 * x)) x (cos x + 2 * cos (2 * x))) ∧
    (∀ x, HasDerivAtPoint (fun x => cos x + 2 * cos (2 * x)) x (-sin x * (1 + 8 * cos x))) ∧
    (∀ x, cos x + 2 * cos (2 * x) = 0 ↔ cos x = c₁ ∨ cos x = c₂) ∧
    (∀ x ∈ Icc 0 (2 * π), cos x + 2 * cos (2 * x) = 0 ↔
      x = arccos c₁ ∨ x = 2 * π - arccos c₁ ∨ x = arccos c₂ ∨ x = 2 * π - arccos c₂) ∧
    -sin (arccos c₁) * (1 + 8 * cos (arccos c₁)) < 0 ∧
    0 < -sin (2 * π - arccos c₁) * (1 + 8 * cos (2 * π - arccos c₁)) ∧
    0 < -sin (arccos c₂) * (1 + 8 * cos (arccos c₂)) ∧
    -sin (2 * π - arccos c₂) * (1 + 8 * cos (2 * π - arccos c₂)) < 0 := by
  have hs := sqrt33_sq
  have hcrit : ∀ x, cos x + 2 * cos (2 * x) = 0 ↔ cos x = c₁ ∨ cos x = c₂ := fun x => by
    rw [cos_two_mul]
    constructor
    · intro h
      have : (cos x - c₁) * (cos x - c₂) = 0 := by
        unfold c₁ c₂; linear_combination (1 / 4) * h + (-1 / 64) * hs
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h]
      · unfold c₁; linear_combination (1 / 16) * hs
      · unfold c₂; linear_combination (1 / 16) * hs
  have e1 : ∀ t, cos (2 * π - t) = cos t := fun t => by
    rw [show 2 * π - t = -t + ((1:ℤ):ℝ) * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi, cos_neg]
  have e2 : ∀ t, sin (2 * π - t) = -sin t := fun t => by
    rw [show 2 * π - t = -t + ((1:ℤ):ℝ) * (2 * π) by push_cast; ring, sin_add_int_mul_two_pi, sin_neg]
  have m1 := c₁_mem
  have m2 := c₂_mem
  have hc1 : cos (arccos c₁) = c₁ := cos_arccos m1.1.le m1.2.le
  have hc2 : cos (arccos c₂) = c₂ := cos_arccos m2.1.le m2.2.le
  have p1 := sin_arccos_pos m1
  have p2 := sin_arccos_pos m2
  have q1 : 1 + 8 * c₁ = √33 := by unfold c₁; ring
  have q2 : 1 + 8 * c₂ = -√33 := by unfold c₂; ring
  have h5 := five_lt_sqrt33
  refine ⟨fun x => ?_, fun x => ?_, hcrit, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · exact Bridge.of_hasDerivAt ((hasDerivAt_sin x).add
      (((hasDerivAt_id' x).const_mul 2).sin.congr_deriv (by ring)))
  · exact Bridge.of_hasDerivAt (((hasDerivAt_cos x).add
      ((((hasDerivAt_id' x).const_mul 2).cos).const_mul 2)).congr_deriv (by rw [sin_two_mul]; ring))
  · rw [hcrit, cos_eq_iff_on ⟨m1.1.le, m1.2.le⟩ hx, cos_eq_iff_on ⟨m2.1.le, m2.2.le⟩ hx]; tauto
  · rw [hc1, q1]; nlinarith
  · rw [e1, e2, hc1, q1]; nlinarith
  · rw [hc2, q2]; nlinarith
  · rw [e1, e2, hc2, q2]; nlinarith

/-- `tan x - x`. -/
noncomputable def tanSub (x : ℝ) : ℝ := tan x - x

theorem hasDerivAt_tanSub {x : ℝ} (hx : cos x ≠ 0) : HasDerivAt tanSub (tan x ^ 2) x := by
  refine ((hasDerivAt_tan hx).sub (hasDerivAt_id' x)).congr_deriv ?_
  rw [tan_eq_sin_div_cos]
  have := Real.sin_sq_add_cos_sq x
  field_simp
  linarith

theorem tanSub_neg (x : ℝ) : tanSub (-x) = -tanSub x := by simp [tanSub, tan_neg]; ring

theorem tanSub_strictMonoOn_nonneg : StrictMonoOn tanSub (Ico 0 (π / 2)) := by
  have hcos : ∀ x ∈ Ico 0 (π / 2), cos x ≠ 0 := fun x hx =>
    (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 (π / 2))
  · exact fun x hx => (hasDerivAt_tanSub (hcos x hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_tanSub (hcos x ⟨hx.1.le, hx.2⟩)).deriv]
    exact pow_pos (tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2) 2

theorem tanSub_strictMonoOn : StrictMonoOn tanSub (Ioo (-(π / 2)) (π / 2)) := by
  intro u hu v hv huv
  have h0 : tanSub 0 = 0 := by simp [tanSub]
  have m := tanSub_strictMonoOn_nonneg
  rcases le_total 0 u with h | h
  · exact m ⟨h, hu.2⟩ ⟨h.trans huv.le, hv.2⟩ huv
  rcases le_total v 0 with h' | h'
  · have := m ⟨neg_nonneg.mpr h', by linarith [hv.1]⟩ ⟨neg_nonneg.mpr h, by linarith [hu.1]⟩
      (neg_lt_neg huv)
    rw [tanSub_neg, tanSub_neg] at this; linarith
  · have h1 : tanSub 0 ≤ tanSub v := by
      rcases h'.lt_or_eq with h' | h'
      · exact (m ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h'.le, hv.2⟩ h').le
      · rw [h']
    rcases h.lt_or_eq with h | h
    · have h2 : tanSub 0 < tanSub (-u) :=
        m ⟨le_rfl, by linarith [pi_pos]⟩ ⟨by linarith, by linarith [hu.1]⟩ (by linarith)
      rw [tanSub_neg] at h2; linarith
    · subst h; exact m ⟨le_rfl, hu.2⟩ ⟨h', hv.2⟩ huv

/-- Problem 4(d): `f(x) = tan x - x` has `f' = tan² ≥ 0`, is odd and increasing on
`(-π/2, π/2)`, unbounded there, and on `(kπ - π/2, kπ + π/2)` it is the same graph moved
(down) by `kπ`, because `tan` has period `π`. -/
theorem problem4_d :
    (∀ x, cos x ≠ 0 → HasDerivAtPoint tanSub x (tan x ^ 2)) ∧
    StrictMonoOn tanSub (Ioo (-(π / 2)) (π / 2)) ∧
    (∀ x, tanSub (-x) = -tanSub x) ∧
    (∀ (k : ℤ) x, tanSub (x + k * π) = tanSub x - k * π) ∧
    (∀ N, ∃ x ∈ Ioo 0 (π / 2), N < tanSub x) := by
  refine ⟨fun x hx => Bridge.of_hasDerivAt (hasDerivAt_tanSub hx), tanSub_strictMonoOn, tanSub_neg,
    fun k x => by simp only [tanSub, tan_add_int_mul_pi]; ring, fun N => ?_⟩
  set M := |N| + 2
  have hM : 0 < M := by positivity
  refine ⟨arctan M, ⟨by rw [← arctan_zero]; exact arctan_strictMono hM, arctan_lt_pi_div_two M⟩, ?_⟩
  simp only [tanSub, tan_arctan]
  have := arctan_lt_pi_div_two M
  have := pi_le_four
  have := le_abs_self N
  linarith

/-- Problem 4(e): `f(x) = sin x - x` has `f' = cos - 1 ≤ 0`, vanishing only at the `2kπ`;
it is decreasing, convex on `[(2k-1)π, 2kπ]` and concave on `[2kπ, (2k+1)π]`. -/
theorem problem4_e :
    (∀ x, HasDerivAtPoint (fun x => sin x - x) x (cos x - 1)) ∧
    (∀ x, cos x - 1 = 0 ↔ ∃ k : ℤ, x = k * (2 * π)) ∧
    StrictAnti (fun x => sin x - x) ∧
    (∀ k : ℤ, Chapter11.Appendix.ConvexOnI (fun x => sin x - x) (Icc ((2 * k - 1) * π) (2 * k * π))) ∧
    (∀ k : ℤ, Chapter11.Appendix.ConcaveOnI (fun x => sin x - x) (Icc (2 * k * π) ((2 * k + 1) * π))) := by
  have hd : ∀ x, HasDerivAtPoint (fun x => sin x - x) x (cos x - 1) := fun x =>
    Bridge.of_hasDerivAt ((hasDerivAt_sin x).sub (hasDerivAt_id' x))
  have e : ∀ (k : ℤ) t, cos t = cos (t - 2 * k * π) := fun k t => by
    rw [show t - 2 * k * π = t + ((-k : ℤ):ℝ) * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi]
  refine ⟨hd, fun x => ?_, fun u v huv => ?_, fun k => ?_, fun k => ?_⟩
  · rw [sub_eq_zero, cos_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, hn.symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, hk.symm⟩
  · have := abs_sin_sub_lt huv.ne'
    rw [abs_of_pos (sub_pos.mpr huv)] at this
    have := le_abs_self (sin v - sin u)
    show sin v - v < sin u - u
    linarith
  · refine Chapter11.Appendix.theorem2 ordConnected_Icc (fun x _ => hd x) (fun u hu v hv huv => ?_)
    show cos u - 1 < cos v - 1
    rw [e k u, e k v, ← cos_neg (u - _), ← cos_neg (v - _)]
    have := strictAntiOn_cos (a := -(v - 2 * k * π)) (b := -(u - 2 * k * π))
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
    linarith
  · rw [Chapter11.Appendix.concave_iff_neg_convex]
    refine Chapter11.Appendix.theorem2 (f' := fun x => -(cos x - 1)) ordConnected_Icc
      (fun x _ => by simpa using Chapter10.neg_deriv (hd x)) (fun u hu v hv huv => ?_)
    show -(cos u - 1) < -(cos v - 1)
    rw [e k u, e k v]
    have := strictAntiOn_cos (a := u - 2 * k * π) (b := v - 2 * k * π)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)
    linarith

/-- Problem 4(f): `f(x) = sin x / x` (`f(0) = 1`) is even and continuous, `|f(x)| ≤ 1/|x|`
so `f → 0` at `∞`; `f'(x) = 0` (for `x ≠ 0`) exactly when `tan x = x`, and — by part (d) —
there is exactly one such `x` in each `(kπ, kπ + π/2)`, `k ≥ 1`. -/
theorem problem4_f :
    (∀ x, sinc (-x) = sinc x) ∧ (∀ x, ContinuousAtPoint sinc x) ∧
    (∀ x, x ≠ 0 → |sinc x| ≤ 1 / |x|) ∧ ApproachesAtTop sinc 0 ∧
    (∀ x, x ≠ 0 → (sinc' x = 0 ↔ cos x ≠ 0 ∧ tan x = x)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃! x, x ∈ Ioo (k * π) (k * π + π / 2) ∧ tan x = x) := by
  refine ⟨fun x => ?_, fun x => Chapter09.theorem1 ⟨_, hasDeriv_sinc x⟩, fun x hx => ?_, ?_,
    fun x hx => ?_, fun k hk => ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    · rw [sinc_of_ne hx, sinc_of_ne (neg_ne_zero.mpr hx), sin_neg, neg_div_neg_eq]
  · rw [sinc_of_ne hx, abs_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one x) (abs_nonneg x)
  · intro ε hε
    refine ⟨1 / ε, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_trans (by positivity) hx
    rw [sub_zero, sinc_of_ne hx0.ne', abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
    have := abs_sin_le_one x
    have : 1 < ε * x := by rwa [div_lt_iff₀ hε, mul_comm] at hx
    linarith
  · rw [sinc'_of_ne hx, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hx), sub_eq_zero]
    constructor
    · intro h
      have hc : cos x ≠ 0 := by
        intro hc; rw [hc, mul_zero] at h
        have := Real.sin_sq_add_cos_sq x; rw [← h, hc] at this; norm_num at this
      exact ⟨hc, by rw [tan_eq_sin_div_cos, ← h]; field_simp⟩
    · rintro ⟨hc, ht⟩
      rw [tan_eq_sin_div_cos, div_eq_iff hc] at ht; linarith
  · -- existence by the Intermediate Value Theorem, uniqueness since `tan x - x` increases
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hpi := pi_pos
    set b := k * π + arctan (k * π + π)
    have ha1 : 0 < arctan (k * π + π) := by
      rw [← arctan_zero]; exact arctan_strictMono (by positivity)
    have ha2 := arctan_lt_pi_div_two (k * π + π)
    have hcos : ∀ x ∈ Ioo (k * π - π / 2) (k * π + π / 2), cos x ≠ 0 := fun x hx => by
      have := cos_add_int_mul_pi (x - k * π) k
      rw [show x - k * π + ((k:ℤ):ℝ) * π = x by push_cast; ring] at this
      rw [this]
      exact mul_ne_zero (zpow_ne_zero _ (by norm_num))
        (cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
    have hshift : ∀ x, tanSub (x + k * π) = tanSub x - k * π := fun x => by
      have := tan_add_int_mul_pi x k; push_cast at this; simp only [tanSub, this]; ring
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Icc (k * π) b, tanSub x = 0 := by
      have hc : ContinuousOn tanSub (Icc (k * π) b) := fun y hy =>
        (hasDerivAt_tanSub (hcos y ⟨by linarith [hy.1], by linarith [hy.2]⟩)).continuousAt.continuousWithinAt
      have hle : k * π ≤ b := by simp only [b]; linarith
      have h1 : tanSub (k * π) ≤ 0 := by
        have := hshift 0; rw [zero_add] at this; rw [this]
        have : tanSub 0 = 0 := by simp [tanSub]
        rw [this]; nlinarith
      have h2 : 0 ≤ tanSub b := by
        simp only [b]
        rw [add_comm, hshift]; simp only [tanSub, tan_arctan]; linarith
      exact intermediate_value_Icc hle hc ⟨h1, h2⟩
    have hsub : ∀ y ∈ Ioo (k * π) (k * π + π / 2), y - k * π ∈ Ioo (-(π / 2)) (π / 2) := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hinj : ∀ y ∈ Ioo (k * π) (k * π + π / 2), ∀ z ∈ Ioo (k * π) (k * π + π / 2),
        tanSub y = tanSub z → y = z := fun y hy z hz h => by
      have e1 := hshift (y - k * π); have e2 := hshift (z - k * π)
      rw [sub_add_cancel] at e1 e2
      have : tanSub (y - k * π) = tanSub (z - k * π) := by linarith
      have := tanSub_strictMonoOn.injOn (hsub y hy) (hsub z hz) this
      linarith
    have hxI : x ∈ Ioo (k * π) (k * π + π / 2) := by
      refine ⟨lt_of_le_of_ne hx.1 ?_, by linarith [hx.2]⟩
      rintro rfl
      have := hshift 0; rw [zero_add, hx0] at this; simp [tanSub] at this
      have : 0 < (k:ℝ) * π := by positivity
      linarith
    refine ⟨x, ⟨hxI, by simp only [tanSub] at hx0; linarith⟩, fun y ⟨hy, hty⟩ => ?_⟩
    exact hinj y hy x hxI (by simp only [tanSub] at hx0 ⊢; rw [hty]; linarith)

/-- Problem 4(g): `f(x) = x sin x` is even, vanishes exactly at the `kπ`, satisfies
`|f(x)| ≤ |x|`, touches the line `y = x` at `π/2 + 2kπ`, and `f'(x) = sin x + x cos x`. -/
theorem problem4_g :
    (∀ x, (-x) * sin (-x) = x * sin x) ∧ (∀ x, x * sin x = 0 ↔ ∃ k : ℤ, x = k * π) ∧
    (∀ x, |x * sin x| ≤ |x|) ∧ (∀ k : ℤ, (π / 2 + 2 * k * π) * sin (π / 2 + 2 * k * π) = π / 2 + 2 * k * π) ∧
    (∀ x, HasDerivAtPoint (fun x => x * sin x) x (sin x + x * cos x)) := by
  refine ⟨fun x => by rw [sin_neg]; ring, fun x => ?_, fun x => ?_, fun k => ?_, fun x => ?_⟩
  · rw [mul_eq_zero, sin_eq_zero_iff]
    constructor
    · rintro (rfl | ⟨n, hn⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨n, hn.symm⟩
    · rintro ⟨k, hk⟩; exact Or.inr ⟨k, hk.symm⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (abs_sin_le_one x)
  · rw [show π / 2 + 2 * k * π = π / 2 + (k:ℝ) * (2 * π) by ring, sin_add_int_mul_two_pi,
      sin_pi_div_two, mul_one]
  · exact Bridge.of_hasDerivAt (((hasDerivAt_id' x).mul (hasDerivAt_sin x)).congr_deriv (by ring))

/-! ## Problem 5: the hyperbolic spiral `r = a/θ` -/

/-- Problem 5: the hyperbolic spiral `r = a/θ` (`a > 0`) is the curve
`(a cos θ/θ, a sin θ/θ)`. As `θ → 0⁺` its height tends to `a` (the line `y = a` is an
asymptote) while `x → ∞`; as `θ → ∞` it spirals into the origin. -/
theorem problem5 {a : ℝ} (ha : 0 < a) :
    ApproachesLimit (fun θ => a * sin θ / θ) 0 a ∧
    ApproachesInfinityAbove (fun θ => a * cos θ / θ) 0 ∧
    ApproachesAtTop (fun θ => a * cos θ / θ) 0 ∧ ApproachesAtTop (fun θ => a * sin θ / θ) 0 := by
  have hsd := Chapter11.sin_div_limit
  refine ⟨?_, fun N => ?_, ?_, ?_⟩
  · have := theorem2_mul (const_approaches a 0) hsd
    rw [mul_one] at this
    exact Chapter05.problem11 one_pos (fun x _ _ => by ring) this
  · refine ⟨min 1 (a / (2 * (|N| + 1))), by positivity, fun θ h0 hθ => ?_⟩
    rw [sub_zero] at h0 hθ
    have h1 : θ < 1 := hθ.trans_le (min_le_left _ _)
    have h2 : θ < a / (2 * (|N| + 1)) := hθ.trans_le (min_le_right _ _)
    have hc : 1 / 2 ≤ cos θ := by
      have := one_sub_sq_div_two_le_cos (x := θ); nlinarith
    rw [lt_div_iff₀ (by positivity)] at h2
    rw [lt_div_iff₀ h0]
    have := le_abs_self N
    nlinarith [abs_nonneg N]
  · intro ε hε
    refine ⟨a / ε + 1, fun θ hθ => ?_⟩
    have hθ0 : 0 < θ := by have : 0 < a / ε := (by positivity); linarith
    rw [sub_zero, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hθ0, div_lt_iff₀ hθ0]
    have := abs_cos_le_one θ
    have : a < ε * θ := by
      have : a / ε < θ := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at this
    nlinarith
  · intro ε hε
    refine ⟨a / ε + 1, fun θ hθ => ?_⟩
    have hθ0 : 0 < θ := by have : 0 < a / ε := (by positivity); linarith
    rw [sub_zero, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hθ0, div_lt_iff₀ hθ0]
    have := abs_sin_le_one θ
    have : a < ε * θ := by
      have : a / ε < θ := by linarith
      rwa [div_lt_iff₀ hε, mul_comm] at this
    nlinarith

/-! ## Problems 6 and 7: the addition formulas and their consequences -/

/-- Spivak's addition formula for `sin` (Theorem 5), for `Real.sin = sinS`. -/
theorem sin_add' (x y : ℝ) : sin (x + y) = sin x * cos y + cos x * sin y := by
  have := (theorem5 x y).1; rwa [sinS_eq, cosS_eq] at this

/-- Problem 6: the addition formula for `cos` (the second half of Theorem 5, proved there
by Theorem 4 applied to `x ↦ cos(x + y)`). -/
theorem problem6 (x y : ℝ) : cos (x + y) = cos x * cos y - sin x * sin y := by
  have := (theorem5 x y).2; rwa [sinS_eq, cosS_eq] at this

/-- Problem 7(a): the double and triple angle formulas. -/
theorem problem7_a (x : ℝ) :
    sin (2 * x) = 2 * sin x * cos x ∧ cos (2 * x) = cos x ^ 2 - sin x ^ 2 ∧
      sin (3 * x) = 3 * sin x - 4 * sin x ^ 3 ∧ cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x := by
  have hp := Real.sin_sq_add_cos_sq x
  have h2s : sin (2 * x) = 2 * sin x * cos x := by rw [two_mul, sin_add']; ring
  have h2c : cos (2 * x) = cos x ^ 2 - sin x ^ 2 := by rw [two_mul, problem6]; ring
  refine ⟨h2s, h2c, ?_, ?_⟩
  · rw [show 3 * x = 2 * x + x by ring, sin_add', h2s, h2c]
    linear_combination (3 * sin x) * hp
  · rw [show 3 * x = 2 * x + x by ring, problem6, h2s, h2c]
    linear_combination (-3 * cos x) * hp

/-- Problem 7(b): `sin π/4 = cos π/4 = √2/2`, `tan π/4 = 1`, `sin π/6 = 1/2`,
`cos π/6 = √3/2`, from the formulas of part (a) (and `cos π/2 = 0`, `sin π/2 = 1`, and the
positivity of `sin` and `cos` on `(0, π/2)`). -/
theorem problem7_b :
    sin (π / 4) = √2 / 2 ∧ cos (π / 4) = √2 / 2 ∧ tan (π / 4) = 1 ∧
      sin (π / 6) = 1 / 2 ∧ cos (π / 6) = √3 / 2 := by
  have hpi := pi_pos
  have s4 : 0 < sin (π / 4) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have c4 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s6 : 0 < sin (π / 6) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have c6 : 0 < cos (π / 6) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have p4 := Real.sin_sq_add_cos_sq (π / 4)
  have p6 := Real.sin_sq_add_cos_sq (π / 6)
  have h4 := (problem7_a (π / 4)).2.1
  rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two] at h4
  have h6 := (problem7_a (π / 6)).2.2.1
  rw [show 3 * (π / 6) = π / 2 by ring, sin_pi_div_two] at h6
  have r2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have r3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : sin (π / 4) = √2 / 2 := (sq_eq_sq₀ s4.le (by positivity)).mp (by nlinarith)
  have hc : cos (π / 4) = √2 / 2 := (sq_eq_sq₀ c4.le (by positivity)).mp (by nlinarith)
  -- `4s³ - 3s + 1 = (s + 1)(2s - 1)² = 0`
  have hs6 : sin (π / 6) = 1 / 2 := by
    have : (sin (π / 6) + 1) * (2 * sin (π / 6) - 1) ^ 2 = 0 := by linear_combination h6
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h; linarith
  refine ⟨hs, hc, by rw [tan_eq_sin_div_cos, hs, hc, div_self (by positivity)], hs6, ?_⟩
  exact (sq_eq_sq₀ c6.le (by positivity)).mp (by rw [hs6] at p6; nlinarith)

/-! ## Problem 8 -/

/-- Problem 8(a): `A sin(x + B) = a sin x + b cos x` with `a = A cos B`, `b = A sin B`. -/
theorem problem8_a (A B x : ℝ) : A * sin (x + B) = A * cos B * sin x + A * sin B * cos x := by
  rw [sin_add']; ring

/-- Every point of the unit circle is `(cos θ, sin θ)` (the heart of Problem 22). -/
theorem exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ θ, cos θ = a ∧ sin θ = b := by
  have ha : a ∈ Icc (-1:ℝ) 1 := ⟨by nlinarith [sq_nonneg b, sq_nonneg (a + 1)], by
    nlinarith [sq_nonneg b, sq_nonneg (a - 1)]⟩
  have hs : √(1 - a ^ 2) = |b| := by rw [show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 b with hb | hb
  · exact ⟨arccos a, cos_arccos ha.1 ha.2, by rw [sin_arccos, hs, abs_of_nonneg hb]⟩
  · exact ⟨-arccos a, by rw [cos_neg, cos_arccos ha.1 ha.2], by
      rw [sin_neg, sin_arccos, hs, abs_of_nonpos hb, neg_neg]⟩

/-- Problem 8(b): conversely `a sin x + b cos x = A sin(x + B)` for suitable `A`, `B`
(namely `A = √(a² + b²)`, `(cos B, sin B) = (a/A, b/A)`). -/
theorem problem8_b (a b : ℝ) : ∃ A B, ∀ x, a * sin x + b * cos x = A * sin (x + B) := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, 0, fun x => by simp [ha, hb]⟩
  · set R := √(a ^ 2 + b ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
    have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨θ, hc, hs⟩ := exists_angle (a := a / R) (b := b / R) (by
      rw [div_pow, div_pow, hR2]; field_simp)
    refine ⟨R, θ, fun x => ?_⟩
    rw [problem8_a, hc, hs]; field_simp

/-- Problem 8(c): `√3 sin x + cos x = 2 sin(x + π/6)`; so its graph is that of `sin`,
stretched by `2` and moved left by `π/6`: it has maximum `2` at `π/3` and period `2π`. -/
theorem problem8_c :
    (∀ x, √3 * sin x + cos x = 2 * sin (x + π / 6)) ∧ √3 * sin (π / 3) + cos (π / 3) = 2 ∧
      (∀ x, √3 * sin x + cos x ≤ 2) := by
  have h7 := problem7_b
  have key : ∀ x, √3 * sin x + cos x = 2 * sin (x + π / 6) := fun x => by
    rw [problem8_a, h7.2.2.2.1, h7.2.2.2.2]; ring
  refine ⟨key, ?_, fun x => ?_⟩
  · rw [key, show π / 3 + π / 6 = π / 2 by ring, sin_pi_div_two]; ring
  · rw [key]; linarith [sin_le_one (x + π / 6)]

/-! ## Problem 9 -/

/-- Problem 9(a): `tan(x + y) = (tan x + tan y)/(1 - tan x tan y)` when none of `x`, `y`,
`x + y` is of the form `kπ + π/2`. -/
theorem problem9_a {x y : ℝ} (hx : ∀ k : ℤ, x ≠ k * π + π / 2) (hy : ∀ k : ℤ, y ≠ k * π + π / 2)
    (hxy : ∀ k : ℤ, x + y ≠ k * π + π / 2) :
    tan (x + y) = (tan x + tan y) / (1 - tan x * tan y) := by
  have cx := cosS_ne_zero hx; have cy := cosS_ne_zero hy; have cxy := cosS_ne_zero hxy
  rw [cosS_eq] at cx cy cxy
  have hden : cos x * cos y - sin x * sin y ≠ 0 := by rwa [← problem6]
  have e : 1 - tan x * tan y = (cos x * cos y - sin x * sin y) / (cos x * cos y) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp
  rw [e, tan_eq_sin_div_cos (x + y), sin_add', problem6, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp

/-- Problem 9(b): `arctan x + arctan y = arctan ((x + y)/(1 - xy))` provided `xy < 1`.
(If `xy > 1` the formula is off by `π` or `-π`, according as `x > 0` or `x < 0`.) -/
theorem problem9_b :
    (∀ x y : ℝ, x * y < 1 → arctan x + arctan y = arctan ((x + y) / (1 - x * y))) ∧
    (∀ x y : ℝ, 1 < x * y → 0 < x → arctan x + arctan y = arctan ((x + y) / (1 - x * y)) + π) ∧
    (∀ x y : ℝ, 1 < x * y → x < 0 → arctan x + arctan y = arctan ((x + y) / (1 - x * y)) - π) :=
  ⟨fun _ _ h => arctan_add h, fun _ _ h h' => arctan_add_eq_add_pi h h',
    fun _ _ h h' => arctan_add_eq_sub_pi h h'⟩

/-! ## Problem 10 -/

theorem arcsin_add_le {α β : ℝ} (hα : α ∈ Icc (-1:ℝ) 1) (hβ : β ∈ Icc (-1:ℝ) 1)
    (h : α * β ≤ 0 ∨ α ^ 2 + β ^ 2 ≤ 1) : arcsin α + arcsin β ≤ π / 2 := by
  have hu := arcsin_le_pi_div_two α
  have hv := arcsin_le_pi_div_two β
  rcases le_total α 0 with ha | ha
  · have : arcsin α ≤ 0 := arcsin_nonpos.mpr ha
    linarith
  rcases le_total β 0 with hb | hb
  · have : arcsin β ≤ 0 := arcsin_nonpos.mpr hb
    linarith
  have h2 : α ^ 2 + β ^ 2 ≤ 1 := by
    rcases h with h | h
    · have : α * β = 0 := le_antisymm h (mul_nonneg ha hb)
      rcases mul_eq_zero.mp this with h0 | h0 <;> subst h0 <;> nlinarith [hα.2, hβ.2]
    · exact h
  have hu0 : 0 ≤ arcsin α := arcsin_nonneg.mpr ha
  -- `β ≤ √(1 - α²) = cos (arcsin α) = sin (π/2 - arcsin α)`
  have hb' : β ≤ sin (π / 2 - arcsin α) := by
    rw [sin_pi_div_two_sub, cos_arcsin]
    calc β = √(β ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ √(1 - α ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have := arcsin_le_arcsin hb'
  rw [arcsin_sin (by linarith) (by linarith)] at this
  linarith

/-- Problem 10: `arcsin α + arcsin β = arcsin (α√(1 - β²) + β√(1 - α²))`, provided
`α, β ∈ [-1, 1]` and either `αβ ≤ 0` or `α² + β² ≤ 1` (exactly the condition that
`arcsin α + arcsin β ∈ [-π/2, π/2]`); without the restriction it fails, e.g. for
`α = β = 1`. -/
theorem problem10 :
    (∀ α β : ℝ, α ∈ Icc (-1:ℝ) 1 → β ∈ Icc (-1:ℝ) 1 → (α * β ≤ 0 ∨ α ^ 2 + β ^ 2 ≤ 1) →
      arcsin α + arcsin β = arcsin (α * √(1 - β ^ 2) + β * √(1 - α ^ 2))) ∧
    arcsin 1 + arcsin 1 ≠ arcsin (1 * √(1 - 1 ^ 2) + 1 * √(1 - 1 ^ 2)) := by
  refine ⟨fun α β hα hβ h => ?_, ?_⟩
  · have hup := arcsin_add_le hα hβ h
    have hlow := arcsin_add_le (α := -α) (β := -β) ⟨by linarith [hα.2], by linarith [hα.1]⟩
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩ (by rcases h with h | h <;> [left; right] <;> nlinarith)
    rw [arcsin_neg, arcsin_neg] at hlow
    have e : α * √(1 - β ^ 2) + β * √(1 - α ^ 2) = sin (arcsin α + arcsin β) := by
      rw [sin_add', sin_arcsin hα.1 hα.2, sin_arcsin hβ.1 hβ.2, cos_arcsin, cos_arcsin]; ring
    rw [e, arcsin_sin (by linarith) hup]
  · simp

/-! ## Problem 11 -/

/-- Problem 11: the product formulas. -/
theorem problem11 (m n x : ℝ) :
    sin (m * x) * sin (n * x) = 1 / 2 * (cos ((m - n) * x) - cos ((m + n) * x)) ∧
    sin (m * x) * cos (n * x) = 1 / 2 * (sin ((m + n) * x) + sin ((m - n) * x)) ∧
    cos (m * x) * cos (n * x) = 1 / 2 * (cos ((m + n) * x) + cos ((m - n) * x)) := by
  simp only [sub_mul, add_mul, cos_sub, sin_sub, problem6, sin_add']
  refine ⟨by ring, by ring, by ring⟩

/-! ## Problem 14 -/

theorem sin_add_add_sub (a b : ℝ) : sin (a + b) + sin (a - b) = 2 * sin a * cos b := by
  rw [sin_add', sin_sub]; ring

/-- Problem 14(a): `sin x + sin y = 2 sin((x+y)/2) cos((x-y)/2)`, and so
`sin x - sin y = 2 cos((x+y)/2) sin((x-y)/2)`. -/
theorem problem14_a (x y : ℝ) :
    sin x + sin y = 2 * sin ((x + y) / 2) * cos ((x - y) / 2) ∧
      sin x - sin y = 2 * cos ((x + y) / 2) * sin ((x - y) / 2) := by
  constructor
  · have := sin_add_add_sub ((x + y) / 2) ((x - y) / 2)
    rwa [show (x + y) / 2 + (x - y) / 2 = x by ring, show (x + y) / 2 - (x - y) / 2 = y by ring] at this
  · have := sin_add_add_sub ((x - y) / 2) ((x + y) / 2)
    rw [show (x - y) / 2 + (x + y) / 2 = x by ring, show (x - y) / 2 - (x + y) / 2 = -y by ring,
      sin_neg] at this
    linarith

/-- Problem 14(b): `cos x + cos y = 2 cos((x+y)/2) cos((x-y)/2)` and
`cos x - cos y = -2 sin((x+y)/2) sin((x-y)/2)`. -/
theorem problem14_b (x y : ℝ) :
    cos x + cos y = 2 * cos ((x + y) / 2) * cos ((x - y) / 2) ∧
      cos x - cos y = -2 * sin ((x + y) / 2) * sin ((x - y) / 2) := by
  have hx : x = (x + y) / 2 + (x - y) / 2 := by ring
  have hy : y = (x + y) / 2 - (x - y) / 2 := by ring
  set a := (x + y) / 2
  set b := (x - y) / 2
  rw [hx, hy, problem6, cos_sub]
  constructor <;> ring

/-! ## Problem 15 -/

/-- Problem 15(a): `sin² x = (1 - cos 2x)/2` and `cos² x = (1 + cos 2x)/2`. -/
theorem problem15_a (x : ℝ) : sin x ^ 2 = (1 - cos (2 * x)) / 2 ∧ cos x ^ 2 = (1 + cos (2 * x)) / 2 := by
  have h := (problem7_a x).2.1
  have hp := Real.sin_sq_add_cos_sq x
  constructor <;> linarith

/-- Problem 15(b): the half-angle formulas, for `0 ≤ x ≤ π/2`. -/
theorem problem15_b {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    cos (x / 2) = √((1 + cos x) / 2) ∧ sin (x / 2) = √((1 - cos x) / 2) := by
  have hpi := pi_pos
  have hc : 0 ≤ cos (x / 2) := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le
  have hs : 0 ≤ sin (x / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h := problem15_a (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [← h.1, ← h.2, Real.sqrt_sq hc, Real.sqrt_sq hs]
  exact ⟨rfl, rfl⟩

/-- Problem 15(c): `∫ₐᵇ sin² = (b - a)/2 - (sin 2b - sin 2a)/4` and
`∫ₐᵇ cos² = (b - a)/2 + (sin 2b - sin 2a)/4`. -/
theorem problem15_c (a b : ℝ) :
    integral (fun x => sin x ^ 2) a b = (b - a) / 2 - (sin (2 * b) - sin (2 * a)) / 4 ∧
    integral (fun x => cos x ^ 2) a b = (b - a) / 2 + (sin (2 * b) - sin (2 * a)) / 4 := by
  have hd : ∀ x, HasDerivAt (fun x => sin (2 * x)) (2 * cos (2 * x)) x := fun x =>
    ((hasDerivAt_id' x).const_mul 2).sin.congr_deriv (by ring)
  constructor
  · rw [ftc2 (F := fun x => x / 2 - sin (2 * x) / 4) (fun x => ((hasDerivAt_id' x).div_const 2).sub
      ((hd x).div_const 4) |>.congr_deriv (by rw [(problem15_a x).1]; ring)) (by fun_prop)]
    ring
  · rw [ftc2 (F := fun x => x / 2 + sin (2 * x) / 4) (fun x => ((hasDerivAt_id' x).div_const 2).add
      ((hd x).div_const 4) |>.congr_deriv (by rw [(problem15_a x).2]; ring)) (by fun_prop)]
    ring

/-- Problem 15(d): `f = sin²` has period `π`, `0 ≤ f ≤ 1`, `f' = sin 2x`, zeros at the `kπ`
and maxima `1` at `π/2 + kπ`; its graph is the cosine curve `(1 - cos 2x)/2`. -/
theorem problem15_d :
    (∀ x, sin (x + π) ^ 2 = sin x ^ 2) ∧ (∀ x, 0 ≤ sin x ^ 2 ∧ sin x ^ 2 ≤ 1) ∧
    (∀ x, HasDerivAtPoint (fun x => sin x ^ 2) x (sin (2 * x))) ∧
    (∀ k : ℤ, sin (k * π) ^ 2 = 0 ∧ sin (π / 2 + k * π) ^ 2 = 1) := by
  refine ⟨fun x => by rw [sin_add_pi, neg_sq], fun x => ⟨sq_nonneg _, ?_⟩, fun x => ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [sq_le_one_iff_abs_le_one]; exact abs_sin_le_one x
  · exact Bridge.of_hasDerivAt (((hasDerivAt_sin x).pow 2).congr_deriv (by rw [sin_two_mul]; simp))
  · rw [sin_int_mul_pi]; ring
  · rw [sin_add_int_mul_pi, sin_pi_div_two, mul_one, ← zpow_natCast, ← zpow_mul]
    rw [show (k * ((2:ℕ):ℤ)) = 2 * k by push_cast; ring, zpow_mul]; simp

/-! ## Problems 16–18 -/

/-- Problem 16: `sin (arctan x) = x/√(1 + x²)` and `cos (arctan x) = 1/√(1 + x²)`. -/
theorem problem16 (x : ℝ) : sin (arctan x) = x / √(1 + x ^ 2) ∧ cos (arctan x) = 1 / √(1 + x ^ 2) := by
  -- `y = arctan x` has `cos y > 0` and `tan y = x`, so `cos y = 1/√(1 + x²)`, `sin y = x cos y`
  have hc : 0 < cos (arctan x) := cos_arctan_pos x
  have ht : sin (arctan x) = x * cos (arctan x) := by
    have := tan_arctan x; rw [tan_eq_sin_div_cos, div_eq_iff hc.ne'] at this; exact this
  have hp := Real.sin_sq_add_cos_sq (arctan x)
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr h1
  have hss : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1.le
  have hcos : cos (arctan x) = 1 / √(1 + x ^ 2) := by
    rw [ht] at hp
    have : (cos (arctan x) * √(1 + x ^ 2)) ^ 2 = 1 ^ 2 := by rw [mul_pow, hss]; linarith
    have := (sq_eq_sq₀ (by positivity) zero_le_one).mp this
    field_simp; linarith
  refine ⟨by rw [ht, hcos]; ring, hcos⟩

/-- Problem 17: if `x = tan (u/2)` then `sin u = 2x/(1 + x²)` and `cos u = (1 - x²)/(1 + x²)`. -/
theorem problem17 {u x : ℝ} (hc : cos (u / 2) ≠ 0) (hx : x = tan (u / 2)) :
    sin u = 2 * x / (1 + x ^ 2) ∧ cos u = (1 - x ^ 2) / (1 + x ^ 2) := by
  have hu : u = 2 * (u / 2) := by ring
  have h7 := problem7_a (u / 2)
  have hp := Real.sin_sq_add_cos_sq (u / 2)
  rw [hx, tan_eq_sin_div_cos]
  have h1 : 1 + (sin (u / 2) / cos (u / 2)) ^ 2 = 1 / cos (u / 2) ^ 2 := by
    field_simp; linarith
  rw [h1]
  constructor
  · conv_lhs => rw [hu, h7.1]
    field_simp
  · conv_lhs => rw [hu, h7.2.1]
    field_simp

/-- Problem 18(a): `sin (x + π/2) = cos x`. -/
theorem problem18_a (x : ℝ) : sin (x + π / 2) = cos x := by
  rw [sin_add', cos_pi_div_two, sin_pi_div_two]; ring

/-- Problem 18(b): `arcsin (cos x) = π/2 - |x|` for `-π ≤ x ≤ π`, and
`arccos (sin x) = π/2 - x` on `[-π/2, π/2]`, `= x - π/2` on `[π/2, 3π/2]`
(both extended with period `2π`). -/
theorem problem18_b :
    (∀ x ∈ Icc (-π) π, arcsin (cos x) = π / 2 - |x|) ∧
    (∀ x ∈ Icc (-(π / 2)) (π / 2), arccos (sin x) = π / 2 - x) ∧
    (∀ x ∈ Icc (π / 2) (3 * π / 2), arccos (sin x) = x - π / 2) ∧
    (∀ (k : ℤ) x, arcsin (cos (x + k * (2 * π))) = arcsin (cos x) ∧
      arccos (sin (x + k * (2 * π))) = arccos (sin x)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun k x => ?_⟩
  · rw [← cos_abs, ← sin_pi_div_two_sub]
    exact arcsin_sin (by linarith [le_abs_self x, neg_abs_le x, abs_le.mpr ⟨hx.1, hx.2⟩])
      (by linarith [abs_nonneg x])
  · rw [← cos_pi_div_two_sub]; exact arccos_cos (by linarith [hx.2]) (by linarith [hx.1])
  · rw [← cos_sub_pi_div_two]; exact arccos_cos (by linarith [hx.1]) (by linarith [hx.2])
  · rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩

/-! ## Problems 19–21 -/

/-- Problem 19(a): `∫₀¹ 1/(1 + t²) dt = π/4` (not `45`!). -/
theorem problem19_a : integral (fun t => 1 / (1 + t ^ 2)) 0 1 = π / 4 := by
  rw [ftc2 (F := arctan) hasDerivAt_arctan (by fun_prop (disch := intro x; positivity)),
    arctan_one, arctan_zero, sub_zero]

/-- Problem 19(b): `∫₀^∞ 1/(1 + t²) dt = π/2`, i.e. `∫₀ᴺ → π/2` as `N → ∞`. -/
theorem problem19_b : ApproachesAtTop (fun N => integral (fun t => 1 / (1 + t ^ 2)) 0 N) (π / 2) := by
  have e : (fun N => integral (fun t => 1 / (1 + t ^ 2)) 0 N) = arctan := by
    funext N
    rw [ftc2 (F := arctan) hasDerivAt_arctan (by fun_prop (disch := intro x; positivity)),
      arctan_zero, sub_zero]
  rw [e, atTop_iff_tendsto]
  exact tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

/-- If `f(y)/y → L` as `y → 0`, then `x f(1/x) → L` as `x → ∞`. -/
theorem atTop_of_recip {f : ℝ → ℝ} {L : ℝ} (h : ApproachesLimit (fun y => f y / y) 0 L) :
    ApproachesAtTop (fun x => x * f (1 / x)) L := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨1 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have hy : 0 < 1 / x := by positivity
  have hyδ : 1 / x < δ := by rw [div_lt_iff₀ hx0]; rwa [div_lt_iff₀ hδ, mul_comm] at hx
  have := hd (1 / x) (by rw [sub_zero, abs_of_pos hy]; exact hy) (by rw [sub_zero, abs_of_pos hy]; exact hyδ)
  simp only at this
  rwa [div_div_eq_mul_div, div_one, mul_comm] at this

/-- Problem 20: `lim_{x→∞} x sin(1/x) = 1`. -/
theorem problem20 : ApproachesAtTop (fun x => x * sin (1 / x)) 1 :=
  atTop_of_recip Chapter11.sin_div_limit

/-- The degree-cosine `cos° x = cos(πx/180)`. -/
noncomputable def cosDeg (x : ℝ) : ℝ := cosS (π * x / 180)

/-- Problem 21(a): `(sin°)' = (π/180) cos°` and `(cos°)' = -(π/180) sin°`. -/
theorem problem21_a (x : ℝ) :
    HasDerivAtPoint sinDeg x (π / 180 * cosDeg x) ∧ HasDerivAtPoint cosDeg x (-(π / 180) * sinDeg x) := by
  refine ⟨hasDeriv_sinDeg x, ?_⟩
  have hl : HasDerivAtPoint (fun x => π * x / 180) x (π / 180) := by
    have := hasDeriv_linear (π / 180) 0 x
    convert this using 1; funext y; ring
  have := Chapter10.theorem9 hl (hasDeriv_cosS (π * x / 180))
  have e : -(π / 180) * sinDeg x = -sinS (π * x / 180) * (π / 180) := by simp only [sinDeg]; ring
  rw [e]
  exact this

/-- Problem 21(b): `sin° x / x → π/180` as `x → 0`, and `x sin°(1/x) → π/180` as `x → ∞`. -/
theorem problem21_b :
    ApproachesLimit (fun x => sinDeg x / x) 0 (π / 180) ∧
      ApproachesAtTop (fun x => x * sinDeg (1 / x)) (π / 180) := by
  -- `sin° x / x` is the difference quotient of `sin°` at `0`
  have h0 : sinDeg 0 = 0 := by simp [sinDeg, sinS_zero]
  have hd := hasDeriv_sinDeg 0
  rw [mul_zero, zero_div, cosS_zero, mul_one] at hd
  have h : ApproachesLimit (fun x => sinDeg x / x) 0 (π / 180) :=
    Chapter05.problem11 one_pos (fun x _ _ => by simp only [zero_add, h0, sub_zero]) hd
  exact ⟨h, atTop_of_recip h⟩

/-! ## Problem 22 -/

/-- Problem 22: every point `(a, b)` of the unit circle is `(cos θ, sin θ)` for some `θ`,
and hence for infinitely many `θ` (all `θ + 2kπ`). -/
theorem problem22 {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (∃ θ, cos θ = a ∧ sin θ = b) ∧ {θ | cos θ = a ∧ sin θ = b}.Infinite := by
  obtain ⟨θ, hc, hs⟩ := exists_angle h
  refine ⟨⟨θ, hc, hs⟩, Set.infinite_of_injective_forall_mem (f := fun k : ℤ => θ + k * (2 * π))
    (fun k l hkl => ?_) (fun k => ⟨by simp [cos_add_int_mul_two_pi, hc],
      by simp [sin_add_int_mul_two_pi, hs]⟩)⟩
  have : (k : ℝ) * (2 * π) = l * (2 * π) := by simpa using hkl
  have := mul_right_cancel₀ (by positivity) this
  exact_mod_cast this

/-! ## Problem 12: orthogonality -/

theorem sin_natSub_mul_pi (m n : ℕ) : sin ((m - n : ℝ) * π) = 0 := by
  have := sin_int_mul_pi ((m : ℤ) - n); push_cast at this; exact this

theorem sin_natAdd_mul_pi (m n : ℕ) : sin ((m + n : ℝ) * π) = 0 := by
  have := sin_nat_mul_pi (m + n); push_cast at this; exact this

/-- `∫₋ₐᵃ f = 0` for a continuous odd function. -/
theorem integral_odd {f : ℝ → ℝ} (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) (a : ℝ) :
    integral f (-a) a = 0 := by
  rw [integral_eq_intervalIntegral hf]
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  simp only [hodd, intervalIntegral.integral_neg, neg_neg] at h
  linarith

theorem hasDerivAt_sin_mul (k x : ℝ) : HasDerivAt (fun x => sin (k * x)) (cos (k * x) * k) x :=
  ((hasDerivAt_id' x).const_mul k).sin.congr_deriv (by ring)

/-- Problem 12: for natural numbers `m, n ≥ 1`,
`∫₋ππ sin mx sin nx = ∫₋ππ cos mx cos nx = 0` (`m ≠ n`), `= π` (`m = n`), and
`∫₋ππ sin mx cos nx = 0`. -/
theorem problem12 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    integral (fun x => sin (m * x) * sin (n * x)) (-π) π = (if m = n then π else 0) ∧
    integral (fun x => cos (m * x) * cos (n * x)) (-π) π = (if m = n then π else 0) ∧
    integral (fun x => sin (m * x) * cos (n * x)) (-π) π = 0 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, integral_odd (by fun_prop) (fun x => by simp [mul_neg, sin_neg, cos_neg]) π⟩
  · split_ifs with h
    · subst h
      rw [ftc2 (F := fun x => x / 2 - sin ((2 * m) * x) / (4 * m))
        (fun x => ((hasDerivAt_id' x).div_const 2).sub ((hasDerivAt_sin_mul (2 * m) x).div_const (4 * m))
          |>.congr_deriv (by
            rw [show sin (m * x) * sin (m * x) = sin (m * x) ^ 2 by ring, (problem15_a (m * x)).1,
              show 2 * (m * x) = 2 * m * x by ring]; field_simp; ring)) (by fun_prop)]
      rw [show (2 * m : ℝ) * π = ((2 * m : ℕ) : ℝ) * π by push_cast; ring, mul_neg,
        show (2 * m : ℝ) * π = ((2 * m : ℕ) : ℝ) * π by push_cast; ring, sin_neg, sin_nat_mul_pi]
      ring
    · have hmn : (m - n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      have hmn' : (m + n : ℝ) ≠ 0 := by positivity
      rw [ftc2 (F := fun x => (sin ((m - n) * x) / (m - n) - sin ((m + n) * x) / (m + n)) / 2)
        (fun x => (((hasDerivAt_sin_mul _ x).div_const _).sub ((hasDerivAt_sin_mul _ x).div_const _)).div_const 2
          |>.congr_deriv (by rw [(problem11 m n x).1]; field_simp)) (by fun_prop)]
      simp only [mul_neg, sin_neg, sin_natSub_mul_pi, sin_natAdd_mul_pi]
      ring
  · split_ifs with h
    · subst h
      rw [ftc2 (F := fun x => x / 2 + sin ((2 * m) * x) / (4 * m))
        (fun x => ((hasDerivAt_id' x).div_const 2).add ((hasDerivAt_sin_mul (2 * m) x).div_const (4 * m))
          |>.congr_deriv (by
            rw [show cos (m * x) * cos (m * x) = cos (m * x) ^ 2 by ring, (problem15_a (m * x)).2,
              show 2 * (m * x) = 2 * m * x by ring]; field_simp; ring)) (by fun_prop)]
      rw [show (2 * m : ℝ) * π = ((2 * m : ℕ) : ℝ) * π by push_cast; ring, mul_neg,
        show (2 * m : ℝ) * π = ((2 * m : ℕ) : ℝ) * π by push_cast; ring, sin_neg, sin_nat_mul_pi]
      ring
    · have hmn : (m - n : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      have hmn' : (m + n : ℝ) ≠ 0 := by positivity
      rw [ftc2 (F := fun x => (sin ((m + n) * x) / (m + n) + sin ((m - n) * x) / (m - n)) / 2)
        (fun x => (((hasDerivAt_sin_mul _ x).div_const _).add ((hasDerivAt_sin_mul _ x).div_const _)).div_const 2
          |>.congr_deriv (by rw [(problem11 m n x).2.2]; field_simp)) (by fun_prop)]
      simp only [mul_neg, sin_neg, sin_natSub_mul_pi, sin_natAdd_mul_pi]
      ring

/-! ## Problem 23 -/

/-- `sin (c - t) = sin (c + t)` when `c = kπ + π/2`. -/
theorem sin_symm_about {k : ℤ} (t : ℝ) :
    sin (k * π + π / 2 - t) = sin (k * π + π / 2 + t) := by
  rw [show k * π + π / 2 - t = (π / 2 - t) + k * π by ring,
    show k * π + π / 2 + t = (π / 2 + t) + k * π by ring, sin_add_int_mul_pi, sin_add_int_mul_pi,
    sin_pi_div_two_sub, sin_add, sin_pi_div_two, cos_pi_div_two]
  ring

/-- There is a point of the form `kπ + π/2` in `(a, a + π]`. -/
theorem exists_crit (a : ℝ) : ∃ k : ℤ, a < k * π + π / 2 ∧ k * π + π / 2 ≤ a + π := by
  have hpi := pi_pos
  set y := (a - π / 2) / π
  refine ⟨⌊y⌋ + 1, ?_, ?_⟩
  · have := Int.lt_floor_add_one y
    have : a - π / 2 < (⌊y⌋ + 1 : ℝ) * π := by
      rw [← div_lt_iff₀ hpi]; exact_mod_cast this
    push_cast; linarith
  · have := Int.floor_le y
    have : (⌊y⌋ : ℝ) * π ≤ a - π / 2 := by rw [← le_div_iff₀ hpi]; exact this
    push_cast; linarith

/-- `sin` is not one-one on `[a, b]` if some `kπ + π/2` lies strictly inside. -/
theorem not_injOn_of_crit {a b : ℝ} {k : ℤ} (h1 : a < k * π + π / 2) (h2 : k * π + π / 2 < b) :
    ¬ InjOn sin (Icc a b) := by
  intro hinj
  set c := k * π + π / 2 with hc
  set t := min (c - a) (b - c)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ c - a := min_le_left _ _
  have ht2 : t ≤ b - c := min_le_right _ _
  have h := sin_symm_about (k := k) t
  rw [← hc] at h
  have := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  linarith

/-- `sin` is one-one on each `[kπ - π/2, kπ + π/2]`. -/
theorem sin_injOn (k : ℤ) : InjOn sin (Icc (k * π - π / 2) (k * π + π / 2)) := by
  intro u hu v hv h
  rw [show u = (u - k * π) + k * π by ring, show v = (v - k * π) + k * π by ring,
    sin_add_int_mul_pi, sin_add_int_mul_pi] at h
  have h' := mul_left_cancel₀ (zpow_ne_zero k (by norm_num : (-1:ℝ) ≠ 0)) h
  have := congrArg arcsin h'
  rw [arcsin_sin (by linarith [hu.1]) (by linarith [hu.2]),
    arcsin_sin (by linarith [hv.1]) (by linarith [hv.2])] at this
  linarith

/-- Problem 23(a): `π` is the maximum length of an interval on which `sin` is one-one; the
intervals of length `π` on which it is one-one are exactly `[2kπ - π/2, 2kπ + π/2]` and
`[2kπ + π/2, 2(k+1)π - π/2]`. -/
theorem problem23_a :
    (∀ a b, a ≤ b → InjOn sin (Icc a b) → b - a ≤ π) ∧
    (∀ a, InjOn sin (Icc a (a + π)) →
      ∃ k : ℤ, a = 2 * k * π - π / 2 ∨ a = 2 * k * π + π / 2) ∧
    (∀ k : ℤ, InjOn sin (Icc (2 * k * π - π / 2) (2 * k * π + π / 2)) ∧
      InjOn sin (Icc (2 * k * π + π / 2) (2 * (k + 1) * π - π / 2))) := by
  refine ⟨fun a b hab hinj => ?_, fun a hinj => ?_, fun k => ⟨?_, ?_⟩⟩
  · by_contra h; push_neg at h
    obtain ⟨k, hk1, hk2⟩ := exists_crit a
    exact not_injOn_of_crit hk1 (by linarith) hinj
  · obtain ⟨k, hk1, hk2⟩ := exists_crit a
    rcases hk2.lt_or_eq with hk2 | hk2
    · exact absurd hinj (not_injOn_of_crit hk1 hk2)
    · -- `a = (k - 1)π + π/2`
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' (k - 1)
      · refine ⟨j, Or.inr ?_⟩
        have : ((k - 1 : ℤ) : ℝ) = 2 * j := by rw [hj]; push_cast; ring
        push_cast at this
        have : (k : ℝ) * π = (2 * j + 1) * π := by rw [show (k:ℝ) = 2 * j + 1 by linarith]
        linarith
      · refine ⟨j + 1, Or.inl ?_⟩
        have : ((k - 1 : ℤ) : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
        push_cast at this ⊢
        have : (k : ℝ) * π = (2 * j + 2) * π := by rw [show (k:ℝ) = 2 * j + 2 by linarith]
        linarith
  · have := sin_injOn (2 * k); push_cast at this; exact this
  · have := sin_injOn (2 * k + 1); push_cast at this
    rwa [show (2 * k + 1) * π - π / 2 = 2 * k * π + π / 2 by ring,
      show (2 * k + 1) * π + π / 2 = 2 * (k + 1) * π - π / 2 by ring] at this

/-- Problem 23(b): the inverse of `g = sin` on `(2kπ - π/2, 2kπ + π/2)` is
`g⁻¹(x) = arcsin x + 2kπ`, and `(g⁻¹)'(x) = 1/√(1 - x²)`. -/
theorem problem23_b (k : ℤ) :
    (∀ y ∈ Ioo (2 * k * π - π / 2) (2 * k * π + π / 2), arcsin (sin y) + 2 * k * π = y) ∧
    (∀ x ∈ Ioo (-1:ℝ) 1, arcsin x + 2 * k * π ∈ Ioo (2 * k * π - π / 2) (2 * k * π + π / 2) ∧
      sin (arcsin x + 2 * k * π) = x) ∧
    (∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAtPoint (fun x => arcsin x + 2 * k * π) x (1 / √(1 - x ^ 2))) := by
  have e : ∀ y : ℝ, sin y = sin (y - 2 * k * π) := fun y => by
    rw [show y - 2 * k * π = y + ((-k : ℤ):ℝ) * (2 * π) by push_cast; ring, sin_add_int_mul_two_pi]
  refine ⟨fun y hy => ?_, fun x hx => ⟨⟨?_, ?_⟩, ?_⟩, fun x hx => ?_⟩
  · rw [e, arcsin_sin (by linarith [hy.1]) (by linarith [hy.2])]; ring
  · linarith [neg_pi_div_two_lt_arcsin.mpr hx.1]
  · linarith [arcsin_lt_pi_div_two.mpr hx.2]
  · rw [e, add_sub_cancel_right, sin_arcsin hx.1.le hx.2.le]
  · exact Bridge.of_hasDerivAt ((Bridge.to_hasDerivAt (theorem3_arcsin hx)).add_const _)

/-! ## Problem 24 -/

/-- Problem 24: for `f = sec` on `[0, π]` (where defined, i.e. `x ≠ π/2`), the domain of
`f⁻¹` is `(-∞, -1] ∪ [1, ∞)`, `f⁻¹(y) = arccos (1/y)`; `f⁻¹` is increasing on each piece,
`f⁻¹(1) = 0`, `f⁻¹(-1) = π`, and `f⁻¹(y) → π/2` as `y → ±∞`. -/
theorem problem24 :
    {y | ∃ x ∈ Icc 0 π, cos x ≠ 0 ∧ 1 / cos x = y} = {y | y ≤ -1 ∨ 1 ≤ y} ∧
    (∀ x ∈ Icc 0 π, cos x ≠ 0 → arccos (1 / (1 / cos x)) = x) ∧
    (∀ y, (y ≤ -1 ∨ 1 ≤ y) → arccos (1 / y) ∈ Icc 0 π ∧ cos (arccos (1 / y)) ≠ 0 ∧
      1 / cos (arccos (1 / y)) = y) ∧
    StrictMonoOn (fun y => arccos (1 / y)) (Ici 1) ∧ StrictMonoOn (fun y => arccos (1 / y)) (Iic (-1)) ∧
    arccos (1 / 1) = 0 ∧ arccos (1 / (-1)) = π ∧
    ApproachesAtTop (fun y => arccos (1 / y)) (π / 2) ∧ ApproachesAtBot (fun y => arccos (1 / y)) (π / 2) := by
  have hinv : ∀ y, (y ≤ -1 ∨ 1 ≤ y) → 1 / y ∈ Icc (-1:ℝ) 1 ∧ 1 / y ≠ 0 := fun y hy => by
    rcases hy with hy | hy
    · have : y < 0 := by linarith
      refine ⟨⟨?_, ?_⟩, one_div_ne_zero (by linarith)⟩
      · rw [le_div_iff_of_neg this]; linarith
      · have : 1 / y < 0 := by rw [one_div]; exact inv_lt_zero.mpr this
        linarith
    · have : 0 < y := by linarith
      refine ⟨⟨?_, ?_⟩, by positivity⟩
      · have : 0 < 1 / y := by positivity
        linarith
      · rw [div_le_iff₀ this]; linarith
  have hback : ∀ y, (y ≤ -1 ∨ 1 ≤ y) → arccos (1 / y) ∈ Icc 0 π ∧ cos (arccos (1 / y)) ≠ 0 ∧
      1 / cos (arccos (1 / y)) = y := fun y hy => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hinv y hy
    refine ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, ?_, ?_⟩ <;> rw [cos_arccos h1 h2]
    · exact h3
    · field_simp
  refine ⟨?_, fun x hx hc => by rw [one_div_one_div, arccos_cos hx.1 hx.2], hback, ?_, ?_, by simp,
    by simp, ?_, ?_⟩
  · ext y
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨x, -, hc, rfl⟩
      have h1 := neg_one_le_cos x
      have h2 := cos_le_one x
      rcases lt_or_gt_of_ne hc with h | h
      · left; rw [div_le_iff_of_neg h]; linarith
      · right; rw [le_div_iff₀ h]; linarith
    · intro hy
      obtain ⟨h1, h2, h3⟩ := hback y hy
      exact ⟨_, h1, h2, h3⟩
  · intro u hu v hv huv
    have hu' := hinv u (Or.inr hu); have hv' := hinv v (Or.inr hv)
    have hu0 : (0:ℝ) < u := by linarith [show (1:ℝ) ≤ u from hu]
    exact strictAntiOn_arccos hv'.1 hu'.1 (one_div_lt_one_div_of_lt hu0 huv)
  · intro u hu v hv huv
    have hu' := hinv u (Or.inl hu); have hv' := hinv v (Or.inl hv)
    have hv0 : v < 0 := by linarith [show v ≤ -1 from hv]
    exact strictAntiOn_arccos hv'.1 hu'.1 (one_div_lt_one_div_of_neg_of_lt hv0 huv)
  · rw [atTop_iff_tendsto]
    have := (continuous_arccos.tendsto 0).comp tendsto_inv_atTop_zero
    rw [arccos_zero] at this
    simpa [Function.comp_def, one_div] using this
  · rw [atBot_iff_tendsto]
    have := (continuous_arccos.tendsto 0).comp tendsto_inv_atBot_zero
    rw [arccos_zero] at this
    simpa [Function.comp_def, one_div] using this

/-! ## Problem 25 -/

/-- Problem 25: `|sin x - sin y| < |x - y|` for `x ≠ y`. (By the Mean Value Theorem
`|sin x - sin y| ≤ |x - y|`; here we use `sin x - sin y = 2 sin((x-y)/2) cos((x+y)/2)` and
`|sin t| < |t|` for `t ≠ 0`.) -/
theorem problem25 {x y : ℝ} (hxy : x ≠ y) : |sin x - sin y| < |x - y| := abs_sin_sub_lt hxy

/-! ## Problem 27: the classical approach -/

/-- Problem 27(a): for `0 < x < π/4`, `(sin x)/2 < x/2 < (sin x)/(2 cos x)` (the areas of
the triangle `OAB`, the sector, and the triangle `OCB`). -/
theorem problem27_a {x : ℝ} (hx : 0 < x) (hx' : x < π / 4) :
    sin x / 2 < x / 2 ∧ x / 2 < sin x / (2 * cos x) := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  refine ⟨by linarith [sin_lt hx], ?_⟩
  have := lt_tan hx (by linarith)
  rw [tan_eq_sin_div_cos] at this
  rw [show sin x / (2 * cos x) = sin x / cos x / 2 by field_simp]
  linarith

theorem sin_div_bounds {x : ℝ} (hx : 0 < |x|) (hx' : |x| < π / 4) :
    cos x < sin x / x ∧ sin x / x < 1 := by
  -- reduce to `x > 0`: both sides are even
  have key : ∀ x : ℝ, 0 < x → x < π / 4 → cos x < sin x / x ∧ sin x / x < 1 := fun x hx hx' => by
    obtain ⟨h1, h2⟩ := problem27_a hx hx'
    have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    constructor
    · rw [lt_div_iff₀ hx]
      rw [lt_div_iff₀ (by positivity)] at h2; nlinarith
    · rw [div_lt_one hx]; linarith
  rcases lt_or_gt_of_ne (abs_pos.mp hx) with h | h
  · rw [abs_of_neg h] at hx'
    have := key (-x) (by linarith) hx'
    rwa [cos_neg, sin_neg, neg_div_neg_eq] at this
  · rw [abs_of_pos h] at hx'
    exact key x h hx'

/-- Problem 27(b): `cos x < sin x / x < 1` for `0 < |x| < π/4`, and so, by squeezing,
`sin x / x → 1` as `x → 0`. -/
theorem problem27_b :
    (∀ x, 0 < |x| → |x| < π / 4 → cos x < sin x / x ∧ sin x / x < 1) ∧
      ApproachesLimit (fun x => sin x / x) 0 1 := by
  refine ⟨fun x h1 h2 => sin_div_bounds h1 h2, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := lim_of_cont (f := cos) (a := 0) continuous_cos.continuousAt cos_zero ε hε
  refine ⟨min δ (π / 4), lt_min hδ (by positivity), fun x h0 hx => ?_⟩
  have hx1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 := lt_of_lt_of_le hx (min_le_right _ _)
  rw [sub_zero] at h0 hx1 hx2
  obtain ⟨b1, b2⟩ := sin_div_bounds h0 hx2
  have := hd x (by rwa [sub_zero]) (by rwa [sub_zero])
  rw [abs_lt] at this ⊢
  constructor <;> linarith

/-- Problem 27(c): `(1 - cos x)/x → 0`, from part (b):
`(1 - cos x)/x = (sin x / x) · (sin x / (1 + cos x))`. -/
theorem problem27_c : ApproachesLimit (fun x => (1 - cos x) / x) 0 0 := by
  have h2 : ApproachesLimit (fun x => sin x / (1 + cos x)) 0 0 :=
    lim_of_cont (continuous_sin.continuousAt.div (continuous_const.add continuous_cos).continuousAt
      (by norm_num)) (by simp)
  have := theorem2_mul problem27_b.2 h2
  rw [mul_zero] at this
  refine Chapter05.problem11 one_pos (fun x hx0 hx => ?_) this
  have hx0 : x ≠ 0 := by simpa using abs_pos.mp hx0
  rw [sub_zero] at hx
  have hc : 0 < 1 + cos x := by
    have := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [(abs_lt.mp hx).1, pi_gt_three],
      by linarith [(abs_lt.mp hx).2, pi_gt_three]⟩
    linarith
  have hp := Real.sin_sq_add_cos_sq x
  field_simp
  nlinarith

/-- Problem 27(d): `sin' = cos`, directly from the definition of the derivative, using
parts (b), (c) and the addition formula:
`(sin(x+h) - sin x)/h = sin x · (cos h - 1)/h + cos x · (sin h)/h`. -/
theorem problem27_d (x : ℝ) : HasDerivAtPoint sin x (cos x) := by
  have hc : ApproachesLimit (fun h => (cos h - 1) / h) 0 0 := by
    have := theorem2_mul (const_approaches (-1) 0) problem27_c
    rw [mul_zero] at this
    exact Chapter05.problem11 one_pos (fun h _ _ => by ring) this
  have := theorem2_add (theorem2_mul (const_approaches (sin x) 0) hc)
    (theorem2_mul (const_approaches (cos x) 0) problem27_b.2)
  rw [mul_zero, zero_add, mul_one] at this
  refine Chapter05.problem11 one_pos (fun h _ _ => ?_) this
  show sin x * ((cos h - 1) / h) + cos x * (sin h / h) = (sin (x + h) - sin x) / h
  rw [sin_add']; ring

/-! ## Problem 31: `sin` is not algebraic over the rational functions -/

/-- The multiples of `π` form an infinite set. -/
theorem infinite_mul_pi : {x : ℝ | ∃ k : ℕ, x = k * π}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℝ) * π)
    (fun k l h => by exact_mod_cast mul_right_cancel₀ pi_pos.ne' h) (fun k => ⟨k, rfl⟩)

theorem infinite_sin_one : {x : ℝ | ∃ k : ℕ, x = π / 2 + k * (2 * π)}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => π / 2 + (k : ℝ) * (2 * π))
    (fun k l h => by
      have : (k : ℝ) * (2 * π) = l * (2 * π) := by simpa using h
      exact_mod_cast mul_right_cancel₀ (by positivity) this) (fun k => ⟨k, rfl⟩)

/-- Problem 31(a): `sin` is not a rational function: there are no polynomials `p`, `q ≠ 0`
with `sin x = p(x)/q(x)` wherever `q(x) ≠ 0`. (`sin` has infinitely many zeros.) -/
theorem problem31_a :
    ¬ ∃ p q : Polynomial ℝ, q ≠ 0 ∧ ∀ x, q.eval x ≠ 0 → sin x = p.eval x / q.eval x := by
  rintro ⟨p, q, hq, h⟩
  have hfin := Polynomial.finite_setOf_isRoot hq
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (infinite_mul_pi.diff hfin).mono ?_
    rintro x ⟨⟨k, rfl⟩, hx⟩
    have hx : q.eval (k * π) ≠ 0 := hx
    have := h _ hx
    rw [sin_nat_mul_pi, eq_div_iff hx, zero_mul] at this
    exact this.symm
  obtain ⟨x, ⟨k, rfl⟩, hx⟩ := (infinite_sin_one.diff hfin).nonempty
  have := h _ hx
  rw [hp, Polynomial.eval_zero, zero_div, sin_add_nat_mul_two_pi, sin_pi_div_two] at this
  exact one_ne_zero this

/-- A continuous function vanishing off a countable set vanishes everywhere. -/
theorem eq_zero_of_countable {g : ℝ → ℝ} (hg : Continuous g) {S : Set ℝ} (hS : S.Countable)
    (h : ∀ x, x ∉ S → g x = 0) : ∀ x, g x = 0 := by
  have := Continuous.ext_on (hS.dense_compl ℝ) hg continuous_const (fun x hx => h x hx)
  exact fun x => congrFun this x

/-- The key lemma of Problem 31(b): if polynomials `P₀, …, Pₙ` satisfy
`∑ Pᵢ(x) (sin x)ⁱ = 0` for all `x`, then all `Pᵢ = 0`. -/
theorem sin_alg_indep : ∀ (n : ℕ) (P : ℕ → Polynomial ℝ),
    (∀ x, ∑ i ∈ Finset.range (n + 1), (P i).eval x * sin x ^ i = 0) → ∀ i ≤ n, P i = 0 := by
  have hroots : ∀ Q : Polynomial ℝ, (∀ k : ℕ, Q.eval (k * π) = 0) → Q = 0 := fun Q h =>
    Polynomial.eq_zero_of_infinite_isRoot _ (infinite_mul_pi.mono (by rintro x ⟨k, rfl⟩; exact h k))
  intro n
  induction n with
  | zero =>
    intro P h i hi
    obtain rfl : i = 0 := by omega
    exact hroots _ (fun k => by simpa using h (k * π))
  | succ n ih =>
    intro P h
    -- `P₀ = 0`: evaluate at the zeros of `sin`
    have h0 : P 0 = 0 := hroots _ (fun k => by
      have := h (k * π)
      rw [Finset.sum_range_succ'] at this
      simpa [sin_nat_mul_pi] using this)
    -- the remaining factor vanishes wherever `sin x ≠ 0`, hence everywhere
    set g := fun x => ∑ i ∈ Finset.range (n + 1), (P (i + 1)).eval x * sin x ^ i
    have hg : ∀ x, g x = 0 := by
      refine eq_zero_of_countable (S := Set.range (fun k : ℤ => (k : ℝ) * π))
        (continuous_finset_sum _ fun i _ => (Polynomial.continuous _).mul (continuous_sin.pow i))
        (Set.countable_range _) (fun x hx => ?_)
      have hs : sin x ≠ 0 := fun hs => hx (by
        obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hs; exact ⟨k, hk⟩)
      have := h x
      rw [Finset.sum_range_succ', h0] at this
      simp only [Polynomial.eval_zero, zero_mul, add_zero, pow_succ] at this
      have e : ∑ i ∈ Finset.range (n + 1), Polynomial.eval x (P (i + 1)) * (sin x ^ i * sin x) =
          sin x * g x := by
        simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e] at this
      exact (mul_eq_zero.mp this).resolve_left hs
    have := ih (fun i => P (i + 1)) hg
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact this i (by omega)

/-- Problem 31(b): `sin` is not defined implicitly by an algebraic equation: there are no
rational functions `fᵢ = pᵢ/qᵢ` (`qᵢ ≠ 0`) with
`(sin x)ⁿ + fₙ₋₁(x)(sin x)ⁿ⁻¹ + ⋯ + f₀(x) = 0` for all `x` (where the `fᵢ` are defined). -/
theorem problem31_b :
    ¬ ∃ n ≥ 1, ∃ p q : ℕ → Polynomial ℝ, (∀ i, q i ≠ 0) ∧
      ∀ x, (∀ i < n, (q i).eval x ≠ 0) →
        sin x ^ n + ∑ i ∈ Finset.range n, (p i).eval x / (q i).eval x * sin x ^ i = 0 := by
  rintro ⟨n, hn, p, q, hq, h⟩
  classical
  set Q := ∏ j ∈ Finset.range n, q j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hq j
  set R := fun i => ∏ j ∈ (Finset.range n).erase i, q j
  set P : ℕ → Polynomial ℝ := fun i => if i = n then Q else p i * R i
  have hE : ∀ x, ∑ i ∈ Finset.range (n + 1), (P i).eval x * sin x ^ i = 0 := by
    refine eq_zero_of_countable (S := {x | Q.IsRoot x})
      (continuous_finset_sum _ fun i _ => (Polynomial.continuous _).mul (continuous_sin.pow i))
      (Polynomial.finite_setOf_isRoot hQ).countable (fun x hx => ?_)
    have hQx : Q.eval x ≠ 0 := hx
    have hqx : ∀ i < n, (q i).eval x ≠ 0 := fun i hi h0 => hQx (by
      simp only [Q, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) h0)
    have := h x hqx
    rw [Finset.sum_range_succ]
    have e1 : (P n).eval x = Q.eval x := by simp [P]
    have e2 : ∀ i ∈ Finset.range n, (P i).eval x * sin x ^ i =
        Q.eval x * ((p i).eval x / (q i).eval x * sin x ^ i) := fun i hi => by
      have hin : i ≠ n := (Finset.mem_range.mp hi).ne
      have hmul : (q i).eval x * (R i).eval x = Q.eval x := by
        simp only [R, Q, Polynomial.eval_prod]
        exact Finset.mul_prod_erase _ (fun j => (q j).eval x) hi
      simp only [P, if_neg hin, Polynomial.eval_mul]
      rw [← hmul]
      field_simp [hqx i (Finset.mem_range.mp hi)]
    rw [Finset.sum_congr rfl e2, e1, ← Finset.mul_sum, ← mul_add, add_comm]
    rw [this, mul_zero]
  have := sin_alg_indep n P hE n le_rfl
  simp only [P, if_pos rfl] at this
  exact hQ this

/-! ## Problem 33 (a)–(c) -/

/-- Problem 33(a): `sin(k + ½)x - sin(k - ½)x = 2 sin(x/2) cos kx`. -/
theorem problem33_a (k x : ℝ) : sin ((k + 1 / 2) * x) - sin ((k - 1 / 2) * x) = 2 * sin (x / 2) * cos (k * x) := by
  rw [(problem14_a _ _).2]
  rw [show ((k + 1 / 2) * x + (k - 1 / 2) * x) / 2 = k * x by ring,
    show ((k + 1 / 2) * x - (k - 1 / 2) * x) / 2 = x / 2 by ring]
  ring

/-- Problem 33(b): `½ + cos x + cos 2x + ⋯ + cos nx = sin(n + ½)x / (2 sin(x/2))`. -/
theorem problem33_b (n : ℕ) {x : ℝ} (hx : sin (x / 2) ≠ 0) :
    1 / 2 + ∑ k ∈ Finset.range n, cos ((k + 1 : ℕ) * x) = sin ((n + 1 / 2) * x) / (2 * sin (x / 2)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hx)]
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, zero_add]
    ring_nf
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have a := problem33_a ((n:ℝ) + 1) x
    rw [show (n:ℝ) + 1 - 1 / 2 = n + 1 / 2 by ring] at a
    push_cast at ih ⊢
    linear_combination ih - a

/-- Problem 33(c): `sin x + sin 2x + ⋯ + sin nx = sin((n+1)x/2) sin(nx/2) / sin(x/2)`. -/
theorem problem33_c (n : ℕ) {x : ℝ} (hx : sin (x / 2) ≠ 0) :
    ∑ k ∈ Finset.range n, sin ((k + 1 : ℕ) * x) = sin ((n + 1) * x / 2) * sin (n * x / 2) / sin (x / 2) := by
  rw [eq_div_iff hx]
  -- `2 sin(x/2) sin kx = cos(k - ½)x - cos(k + ½)x`, which telescopes
  have step : ∀ k : ℝ, 2 * sin (x / 2) * sin (k * x) = cos ((k - 1 / 2) * x) - cos ((k + 1 / 2) * x) := by
    intro k
    rw [(problem14_b _ _).2, show ((k - 1 / 2) * x + (k + 1 / 2) * x) / 2 = k * x by ring,
      show ((k - 1 / 2) * x - (k + 1 / 2) * x) / 2 = -(x / 2) by ring, sin_neg]
    ring
  have tel : ∀ n : ℕ, 2 * sin (x / 2) * ∑ k ∈ Finset.range n, sin ((k + 1 : ℕ) * x) =
      cos (x / 2) - cos ((n + 1 / 2) * x) := by
    intro n
    induction n with
    | zero => simp; ring_nf
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, step]
      push_cast
      ring_nf
  have := tel n
  have e : cos (x / 2) - cos ((n + 1 / 2) * x) = 2 * (sin ((n + 1) * x / 2) * sin (n * x / 2)) := by
    rw [(problem14_b _ _).2, show (x / 2 + (n + 1 / 2) * x) / 2 = (n + 1) * x / 2 by ring,
      show (x / 2 - (n + 1 / 2) * x) / 2 = -(n * x / 2) by ring, sin_neg]
    ring
  rw [e] at this
  linarith

/-! ## Problem 13: best approximation by trigonometric polynomials -/

theorem neg_pi_lt_pi : -π < π := by linarith [pi_pos]

theorem integrable_cont_pi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g (-π) π :=
  integrable_of_cont (cont_of_continuous hg) neg_pi_lt_pi

theorem I_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    integral (fun x => f x + g x) a b = integral f a b + integral g a b :=
  integral_add_all (cont_of_continuous hf) (cont_of_continuous hg) a b

theorem I_mul {f : ℝ → ℝ} (hf : Continuous f) (c a b : ℝ) :
    integral (fun x => c * f x) a b = c * integral f a b :=
  integral_mul_all (cont_of_continuous hf) c a b

theorem I_sum (s : Finset ℕ) {F : ℕ → ℝ → ℝ} (hF : ∀ i, Continuous (F i)) (a b : ℝ) :
    integral (fun x => ∑ i ∈ s, F i x) a b = ∑ i ∈ s, integral (F i) a b := by
  rw [integral_eq_intervalIntegral (continuous_finset_sum _ fun i _ => hF i),
    intervalIntegral.integral_finset_sum (fun i _ => (hF i).intervalIntegrable a b)]
  exact Finset.sum_congr rfl fun i _ => (integral_eq_intervalIntegral (hF i) a b).symm

/-- Linearity over finite sums for integrable functions. -/
theorem integrable_finset_sum {a b : ℝ} (hab : a < b) (s : Finset ℕ) {F : ℕ → ℝ → ℝ}
    (hF : ∀ i, Integrable (F i) a b) :
    Integrable (fun x => ∑ i ∈ s, F i x) a b ∧
      integral (fun x => ∑ i ∈ s, F i x) a b = ∑ i ∈ s, integral (F i) a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := integral_const hab 0
    simp only [zero_mul] at this
    exact this
  | insert i s hi ih =>
    have e : (fun x => ∑ j ∈ insert i s, F j x) = fun x => F i x + ∑ j ∈ s, F j x := by
      funext x; rw [Finset.sum_insert hi]
    rw [e, Finset.sum_insert hi]
    have := Chapter13.theorem5 hab (hF i) ih.1
    exact ⟨this.1, by rw [this.2, ih.2]⟩

theorem integral_cos_nat {m : ℕ} (hm : 1 ≤ m) : integral (fun x => cos (m * x)) (-π) π = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [ftc2 (F := fun x => sin (m * x) / m) (fun x => ((hasDerivAt_sin_mul m x).div_const m).congr_deriv
    (by field_simp)) (by fun_prop)]
  simp [mul_neg, sin_neg, sin_nat_mul_pi]

theorem integral_sin_nat (m : ℕ) : integral (fun x => sin (m * x)) (-π) π = 0 :=
  integral_odd (by fun_prop) (fun x => by rw [mul_neg, sin_neg]) π

theorem ortho {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : n ≠ m) :
    integral (fun x => cos (n * x) * cos (m * x)) (-π) π = 0 ∧
    integral (fun x => cos (n * x) * sin (m * x)) (-π) π = 0 ∧
    integral (fun x => sin (n * x) * cos (m * x)) (-π) π = 0 ∧
    integral (fun x => sin (n * x) * sin (m * x)) (-π) π = 0 := by
  have h1 := problem12 hn hm
  have h2 := problem12 hm hn
  rw [if_neg hmn] at h1
  refine ⟨h1.2.1, ?_, h1.2.2, h1.1⟩
  rw [← h2.2.2]; congr 1; funext x; ring

theorem same {m : ℕ} (hm : 1 ≤ m) :
    integral (fun x => cos (m * x) * cos (m * x)) (-π) π = π ∧
    integral (fun x => cos (m * x) * sin (m * x)) (-π) π = 0 ∧
    integral (fun x => sin (m * x) * sin (m * x)) (-π) π = π := by
  have h := problem12 hm hm
  rw [if_pos rfl] at h
  refine ⟨h.2.1, ?_, h.1⟩
  rw [← h.2.2]; congr 1; funext x; ring

/-- `aₙ = (1/π) ∫₋ππ f(x) cos nx dx`. -/
noncomputable def fourierA (f : ℝ → ℝ) (n : ℕ) : ℝ := 1 / π * integral (fun x => f x * cos (n * x)) (-π) π

/-- `bₙ = (1/π) ∫₋ππ f(x) sin nx dx`. -/
noncomputable def fourierB (f : ℝ → ℝ) (n : ℕ) : ℝ := 1 / π * integral (fun x => f x * sin (n * x)) (-π) π

theorem integral_f_cos (f : ℝ → ℝ) (n : ℕ) :
    integral (fun x => f x * cos (n * x)) (-π) π = π * fourierA f n := by
  simp only [fourierA]; field_simp

theorem integral_f_sin (f : ℝ → ℝ) (n : ℕ) :
    integral (fun x => f x * sin (n * x)) (-π) π = π * fourierB f n := by
  simp only [fourierB]; field_simp

/-- `∫(f - g)² = ∫f² - 2∫fg + ∫g²`. -/
theorem sq_expand {f g : ℝ → ℝ} (hf : Integrable f (-π) π) (hg : Continuous g) :
    integral (fun x => (f x - g x) ^ 2) (-π) π = integral (fun x => f x ^ 2) (-π) π
      - 2 * integral (fun x => f x * g x) (-π) π + integral (fun x => g x ^ 2) (-π) π := by
  have h := neg_pi_lt_pi
  have i1 : Integrable (fun x => f x ^ 2) (-π) π :=
    integrable_congr (funext fun x => (sq (f x)).symm) (problem38 h hf hf)
  have i2 : Integrable (fun x => f x * g x) (-π) π := problem38 h hf (integrable_cont_pi hg)
  have i3 : Integrable (fun x => g x ^ 2) (-π) π := integrable_cont_pi (by fun_prop)
  have j2 := theorem6 h i2 (-2)
  have j12 := Chapter13.theorem5 h i1 j2.1
  have j := Chapter13.theorem5 h j12.1 i3
  have e : (fun x => (f x - g x) ^ 2) = fun x => (f x ^ 2 + -2 * (f x * g x)) + g x ^ 2 := by
    funext x; ring
  rw [e, j.2, j12.2, j2.2]; ring

/-- Problem 13(a): for `f` integrable on `[-π, π]`, `∫₋ππ (f(x) - a cos nx)² dx` is smallest
for `a = (1/π)∫₋ππ f(x) cos nx dx`, and `∫₋ππ (f(x) - a sin nx)² dx` for
`a = (1/π)∫₋ππ f(x) sin nx dx` (`n ≥ 1`). -/
theorem problem13_a {f : ℝ → ℝ} (hf : Integrable f (-π) π) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    integral (fun x => (f x - fourierA f n * cos (n * x)) ^ 2) (-π) π ≤
      integral (fun x => (f x - a * cos (n * x)) ^ 2) (-π) π ∧
    integral (fun x => (f x - fourierB f n * sin (n * x)) ^ 2) (-π) π ≤
      integral (fun x => (f x - a * sin (n * x)) ^ 2) (-π) π := by
  have h := neg_pi_lt_pi
  have hpi := pi_pos
  -- bring `a` outside: a quadratic in `a`
  have quad : ∀ φ : ℝ → ℝ, Continuous φ → integral (fun x => φ x * φ x) (-π) π = π → ∀ a : ℝ,
      integral (fun x => (f x - a * φ x) ^ 2) (-π) π =
        integral (fun x => f x ^ 2) (-π) π - 2 * a * integral (fun x => f x * φ x) (-π) π + a ^ 2 * π := by
    intro φ hφ hφφ a
    rw [sq_expand hf (by fun_prop : Continuous fun x => a * φ x)]
    have i2 : Integrable (fun x => f x * φ x) (-π) π := problem38 h hf (integrable_cont_pi hφ)
    have e1 : (fun x => f x * (a * φ x)) = fun x => a * (f x * φ x) := by funext x; ring
    have e2 : (fun x => (a * φ x) ^ 2) = fun x => a ^ 2 * (φ x * φ x) := by funext x; ring
    rw [e1, e2, (theorem6 h i2 a).2, (theorem6 h (integrable_cont_pi (by fun_prop)) (a ^ 2)).2, hφφ]
    ring
  have hs := same hn
  constructor
  · rw [quad (fun x => cos (n * x)) (by fun_prop) hs.1, quad (fun x => cos (n * x)) (by fun_prop) hs.1,
      integral_f_cos]
    nlinarith [sq_nonneg (a - fourierA f n)]
  · rw [quad (fun x => sin (n * x)) (by fun_prop) hs.2.2, quad (fun x => sin (n * x)) (by fun_prop) hs.2.2,
      integral_f_sin]
    nlinarith [sq_nonneg (a - fourierB f n)]

/-- The trigonometric polynomial `c₀/2 + ∑_{n=1}^N (cₙ cos nx + dₙ sin nx)`. -/
noncomputable def trigPoly (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  c₀ / 2 + ∑ n ∈ Finset.Icc 1 N, (c n * cos (n * x) + d n * sin (n * x))

theorem continuous_trigPoly (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) : Continuous (trigPoly c₀ c d N) := by
  unfold trigPoly
  exact continuous_const.add (continuous_finset_sum _ fun n _ => by fun_prop)

theorem trigPoly_succ (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPoly c₀ c d (N + 1) x =
      trigPoly c₀ c d N x + (c (N + 1) * cos ((N + 1 : ℕ) * x) + d (N + 1) * sin ((N + 1 : ℕ) * x)) := by
  simp only [trigPoly]; rw [Finset.sum_Icc_succ_top (by omega)]; ring

/-- `∫ T_N(x) (p cos mx + q sin mx) dx = 0` for `m > N`. -/
theorem integral_trigPoly_mul (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) {m : ℕ} (hm : N < m) (p q : ℝ) :
    integral (fun x => trigPoly c₀ c d N x * (p * cos (m * x) + q * sin (m * x))) (-π) π = 0 := by
  have hm1 : 1 ≤ m := by omega
  have e : (fun x => trigPoly c₀ c d N x * (p * cos (m * x) + q * sin (m * x))) =
      fun x => ((c₀ / 2 * p) * cos (m * x) + (c₀ / 2 * q) * sin (m * x)) +
        ∑ n ∈ Finset.Icc 1 N, (((c n * p) * (cos (n * x) * cos (m * x)) +
          (c n * q) * (cos (n * x) * sin (m * x))) + ((d n * p) * (sin (n * x) * cos (m * x)) +
          (d n * q) * (sin (n * x) * sin (m * x)))) := by
    funext x
    simp only [trigPoly, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun n _ => by ring
  rw [e, I_add (by fun_prop) (continuous_finset_sum _ fun n _ => by fun_prop),
    I_sum _ (fun n => by fun_prop), I_add (by fun_prop) (by fun_prop), I_mul (by fun_prop),
    I_mul (by fun_prop), integral_cos_nat hm1, integral_sin_nat]
  rw [Finset.sum_eq_zero]
  · ring
  intro n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnm : n ≠ m := by have := (Finset.mem_Icc.mp hn).2; omega
  obtain ⟨o1, o2, o3, o4⟩ := ortho hm1 hn1 hnm
  rw [I_add (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop),
    I_add (by fun_prop) (by fun_prop), I_mul (by fun_prop), I_mul (by fun_prop), I_mul (by fun_prop),
    I_mul (by fun_prop), o1, o2, o3, o4]
  ring

/-- `∫ T_N² = π(c₀²/2 + ∑(cₙ² + dₙ²))`. -/
theorem integral_trigPoly_sq (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    integral (fun x => trigPoly c₀ c d N x ^ 2) (-π) π =
      π * (c₀ ^ 2 / 2 + ∑ n ∈ Finset.Icc 1 N, (c n ^ 2 + d n ^ 2)) := by
  induction N with
  | zero =>
    have e : (fun x => trigPoly c₀ c d 0 x ^ 2) = fun _ => (c₀ / 2) ^ 2 := by
      funext x; simp [trigPoly]
    rw [e, (integral_const neg_pi_lt_pi _).2]
    simp; ring
  | succ N ih =>
    have hc := continuous_trigPoly c₀ c d N
    set m := N + 1
    have hm1 : 1 ≤ m := by omega
    have e : (fun x => trigPoly c₀ c d (N + 1) x ^ 2) = fun x => (trigPoly c₀ c d N x ^ 2 +
        2 * (trigPoly c₀ c d N x * (c m * cos (m * x) + d m * sin (m * x)))) +
        ((c m ^ 2) * (cos (m * x) * cos (m * x)) + (2 * c m * d m) * (cos (m * x) * sin (m * x)) +
          (d m ^ 2) * (sin (m * x) * sin (m * x))) := by
      funext x; rw [trigPoly_succ]; ring
    obtain ⟨s1, s2, s3⟩ := same hm1
    rw [e, I_add (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop),
      I_mul (by fun_prop), integral_trigPoly_mul c₀ c d N (by omega), ih,
      I_add (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop),
      I_mul (by fun_prop), I_mul (by fun_prop), I_mul (by fun_prop), s1, s2, s3,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- `∫ f T_N = π(a₀c₀/2 + ∑(aₙcₙ + bₙdₙ))`. -/
theorem integral_f_trigPoly {f : ℝ → ℝ} (hf : Integrable f (-π) π) (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    integral (fun x => f x * trigPoly c₀ c d N x) (-π) π =
      π * (fourierA f 0 * c₀ / 2 + ∑ n ∈ Finset.Icc 1 N, (fourierA f n * c n + fourierB f n * d n)) := by
  have h := neg_pi_lt_pi
  have hfc : ∀ n : ℕ, Integrable (fun x => f x * cos (n * x)) (-π) π := fun n =>
    problem38 h hf (integrable_cont_pi (by fun_prop))
  have hfs : ∀ n : ℕ, Integrable (fun x => f x * sin (n * x)) (-π) π := fun n =>
    problem38 h hf (integrable_cont_pi (by fun_prop))
  set F : ℕ → ℝ → ℝ := fun n x => c n * (f x * cos (n * x)) + d n * (f x * sin (n * x))
  have hF : ∀ n, Integrable (F n) (-π) π := fun n =>
    (Chapter13.theorem5 h (theorem6 h (hfc n) (c n)).1 (theorem6 h (hfs n) (d n)).1).1
  have hF' : ∀ n, integral (F n) (-π) π = c n * (π * fourierA f n) + d n * (π * fourierB f n) := fun n => by
    rw [(Chapter13.theorem5 h (theorem6 h (hfc n) (c n)).1 (theorem6 h (hfs n) (d n)).1).2,
      (theorem6 h (hfc n) (c n)).2, (theorem6 h (hfs n) (d n)).2, integral_f_cos, integral_f_sin]
  have hS := integrable_finset_sum h (Finset.Icc 1 N) hF
  have e : (fun x => f x * trigPoly c₀ c d N x) =
      fun x => c₀ / 2 * f x + ∑ n ∈ Finset.Icc 1 N, F n x := by
    funext x; simp only [trigPoly, F, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun n _ => by ring
  have hf0 : integral f (-π) π = π * fourierA f 0 := by
    rw [← integral_f_cos]; congr 1; funext x; simp
  rw [e, (Chapter13.theorem5 h (theorem6 h hf (c₀ / 2)).1 hS.1).2, (theorem6 h hf (c₀ / 2)).2, hS.2,
    Finset.sum_congr rfl fun n _ => hF' n, hf0]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun n _ => by ring

/-- Problem 13(b): for any `cᵢ`, `dᵢ`,
`∫(f - [c₀/2 + ∑ (cₙ cos nx + dₙ sin nx)])² = ∫f² - 2π(a₀c₀/2 + ∑(aₙcₙ + bₙdₙ)) + π(c₀²/2 + ∑(cₙ² + dₙ²))`
`= ∫f² - π(a₀²/2 + ∑(aₙ² + bₙ²)) + π((c₀/√2 - a₀/√2)² + ∑((cₙ - aₙ)² + (dₙ - bₙ)²))`. -/
theorem problem13_b {f : ℝ → ℝ} (hf : Integrable f (-π) π) (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    integral (fun x => (f x - trigPoly c₀ c d N x) ^ 2) (-π) π =
      integral (fun x => f x ^ 2) (-π) π
        - 2 * π * (fourierA f 0 * c₀ / 2 + ∑ n ∈ Finset.Icc 1 N, (fourierA f n * c n + fourierB f n * d n))
        + π * (c₀ ^ 2 / 2 + ∑ n ∈ Finset.Icc 1 N, (c n ^ 2 + d n ^ 2)) ∧
    integral (fun x => (f x - trigPoly c₀ c d N x) ^ 2) (-π) π =
      integral (fun x => f x ^ 2) (-π) π
        - π * (fourierA f 0 ^ 2 / 2 + ∑ n ∈ Finset.Icc 1 N, (fourierA f n ^ 2 + fourierB f n ^ 2))
        + π * ((c₀ / √2 - fourierA f 0 / √2) ^ 2 +
          ∑ n ∈ Finset.Icc 1 N, ((c n - fourierA f n) ^ 2 + (d n - fourierB f n) ^ 2)) := by
  have h1 : integral (fun x => (f x - trigPoly c₀ c d N x) ^ 2) (-π) π =
      integral (fun x => f x ^ 2) (-π) π
        - 2 * π * (fourierA f 0 * c₀ / 2 + ∑ n ∈ Finset.Icc 1 N, (fourierA f n * c n + fourierB f n * d n))
        + π * (c₀ ^ 2 / 2 + ∑ n ∈ Finset.Icc 1 N, (c n ^ 2 + d n ^ 2)) := by
    rw [sq_expand hf (continuous_trigPoly c₀ c d N), integral_f_trigPoly hf, integral_trigPoly_sq]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have hs : (c₀ / √2 - fourierA f 0 / √2) ^ 2 = (c₀ - fourierA f 0) ^ 2 / 2 := by
    rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num)]
  have key : ∑ n ∈ Finset.Icc 1 N, ((c n - fourierA f n) ^ 2 + (d n - fourierB f n) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, (c n ^ 2 + d n ^ 2)
        - 2 * ∑ n ∈ Finset.Icc 1 N, (fourierA f n * c n + fourierB f n * d n)
        + ∑ n ∈ Finset.Icc 1 N, (fourierA f n ^ 2 + fourierB f n ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hs, key]
  ring

/-- Problem 13(b), conclusion: among all trigonometric polynomials of degree `≤ N`, the one
with the Fourier coefficients `aₙ`, `bₙ` of `f` has the closest fit to `f` on `[-π, π]`. -/
theorem problem13_b_min {f : ℝ → ℝ} (hf : Integrable f (-π) π) (c₀ : ℝ) (c d : ℕ → ℝ) (N : ℕ) :
    integral (fun x => (f x - trigPoly (fourierA f 0) (fourierA f) (fourierB f) N x) ^ 2) (-π) π ≤
      integral (fun x => (f x - trigPoly c₀ c d N x) ^ 2) (-π) π := by
  rw [(problem13_b hf _ _ _ N).2, (problem13_b hf c₀ c d N).2]
  simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Finset.sum_const_zero, mul_zero]
  have : 0 ≤ (c₀ / √2 - fourierA f 0 / √2) ^ 2 +
      ∑ n ∈ Finset.Icc 1 N, ((c n - fourierA f n) ^ 2 + (d n - fourierB f n) ^ 2) :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun n _ => by positivity)
  nlinarith [pi_pos]

/-! ## Problem 26: the Riemann–Lebesgue Lemma -/

theorem hasDerivAt_neg_cos_div {l : ℝ} (hl : l ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => -cos (l * x) / l) (sin (l * x)) x :=
  (((hasDerivAt_id' x).const_mul l).cos.neg.div_const l).congr_deriv (by field_simp)

theorem integral_sin_mul {l : ℝ} (hl : l ≠ 0) (c d : ℝ) :
    integral (fun x => sin (l * x)) c d = (cos (l * c) - cos (l * d)) / l := by
  rw [ftc2 (hasDerivAt_neg_cos_div hl) (by fun_prop)]; ring

theorem abs_integral_sin_mul {l : ℝ} (hl : 0 < l) (c d : ℝ) :
    |integral (fun x => sin (l * x)) c d| ≤ 2 / l := by
  rw [integral_sin_mul hl.ne', abs_div, abs_of_pos hl]
  gcongr
  have := abs_sub (cos (l * c)) (cos (l * d))
  linarith [abs_cos_le_one (l * c), abs_cos_le_one (l * d)]

/-- Problem 26(a): `∫_c^d sin λx dx = (cos λc - cos λd)/λ → 0` as `λ → ∞`. -/
theorem problem26_a (c d : ℝ) : ApproachesAtTop (fun l => integral (fun x => sin (l * x)) c d) 0 := by
  intro ε hε
  refine ⟨2 / ε, fun l hl => ?_⟩
  have hl0 : 0 < l := lt_trans (by positivity) hl
  rw [sub_zero]
  refine lt_of_le_of_lt (abs_integral_sin_mul hl0 c d) ?_
  rw [div_lt_iff₀ hl0]; rwa [div_lt_iff₀ hε, mul_comm] at hl

theorem chainSum_abs_le {φ ψ : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → |φ x y| ≤ ψ x y) (l : List ℝ)
    (hl : l.Pairwise (· < ·)) (hS : ∀ x ∈ l, x ∈ Icc a b) : |chainSum φ l| ≤ chainSum ψ l := by
  rw [abs_le]
  constructor
  · have := chainSum_le (φ := fun x y => -φ x y) (ψ := ψ) (fun x y hx hxy hy =>
      (neg_le_abs _).trans (h x y hx hxy hy)) l hl hS
    rw [chainSum_neg] at this; linarith
  · exact chainSum_le (fun x y hx hxy hy => (le_abs_self _).trans (h x y hx hxy hy)) l hl hS

theorem chainSum_const_le {c : ℝ} (hc : 0 ≤ c) : ∀ l : List ℝ, chainSum (fun _ _ => c) l ≤ c * l.length
  | [] => by simp
  | [x] => by simp; positivity
  | x :: y :: r => by
    have := chainSum_const_le hc (y :: r)
    simp only [chainSum_cons_cons, List.length_cons] at this ⊢
    push_cast at this ⊢
    linarith

/-- Problem 26(c): the **Riemann–Lebesgue Lemma**: `∫ₐᵇ f(x) sin λx dx → 0` as `λ → ∞` for
every `f` integrable on `[a, b]`. (On each piece `[tᵢ₋₁, tᵢ]` of a partition with
`U - L < ε`, `f = mᵢ + (f - mᵢ)` where `0 ≤ f - mᵢ ≤ Mᵢ - mᵢ`; the step function `mᵢ`
contributes at most `|mᵢ| · 2/λ` by part (a), the rest at most `(Mᵢ - mᵢ)(tᵢ - tᵢ₋₁)`.) -/
theorem problem26_c {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    ApproachesAtTop (fun l => integral (fun x => f x * sin (l * x)) a b) 0 := by
  intro ε hε
  obtain ⟨B, hB⟩ := hf.1
  obtain ⟨P, hP, hgap⟩ := (Chapter13.theorem2 hf.1 hab.le).mp hf (ε / 2) (by positivity)
  set K := ((pts P).length : ℝ)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, hab.le⟩)
  refine ⟨4 * (B + 1) * (K + 1) / ε, fun l hl => ?_⟩
  have hl0 : 0 < l := lt_trans (by positivity) hl
  have hsinI : ∀ x y, x < y → Integrable (fun t => sin (l * t)) x y := fun x y hxy =>
    integrable_of_cont (cont_of_continuous (by fun_prop)) hxy
  have hprod : Integrable (fun x => f x * sin (l * x)) a b := problem38 hab hf (hsinI a b hab)
  set g := fun t => integral (fun x => f x * sin (l * x)) a t
  have htel := chainSum_telescope g (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
    (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  have hga : g a = 0 := integral_self _ _
  -- the estimate on one piece
  have hpiece : ∀ x y, a ≤ x → x < y → y ≤ b →
      |g y - g x| ≤ (fun x y => 2 * B / l + (supOn f x y - infOn f x y) * (y - x)) x y := by
    intro x y hax hxy hyb
    rw [show g y - g x = integral (fun x => f x * sin (l * x)) x y from
      integral_sub_integral hprod hax hxy hyb]
    set m := infOn f x y
    set M := supOn f x y
    have hfxy := integrable_sub hf hax hxy hyb
    have hm1 : -B ≤ m := le_infOn hxy.le fun z hz =>
      (neg_le_of_abs_le (hB z ⟨hax.trans hz.1, hz.2.trans hyb⟩))
    have hm2 : m ≤ B := (infOn_le hf.1 hax hyb ⟨le_rfl, hxy.le⟩).trans (le_of_abs_le (hB x ⟨hax, hxy.le.trans hyb⟩))
    have hfm : ∀ t ∈ Icc x y, m ≤ f t ∧ f t ≤ M := fun t ht =>
      ⟨infOn_le hf.1 hax hyb ht, le_supOn hf.1 hax hyb ht⟩
    have i1 := (theorem6 hxy (hsinI x y hxy) m)
    have hdiff : Integrable (fun t => f t - m) x y :=
      integrable_sub_fun hxy hfxy (integral_const hxy m).1
    have i2 := problem38 hxy hdiff (hsinI x y hxy)
    have e : (fun t => f t * sin (l * t)) = fun t => m * sin (l * t) + (f t - m) * sin (l * t) := by
      funext t; ring
    rw [e, (Chapter13.theorem5 hxy i1.1 i2).2, i1.2]
    have b1 : |m * integral (fun t => sin (l * t)) x y| ≤ B * (2 / l) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨hm1, hm2⟩) (abs_integral_sin_mul hl0 x y) (abs_nonneg _) hB0
    have b2 : |integral (fun t => (f t - m) * sin (l * t)) x y| ≤ (M - m) * (y - x) :=
      integral_abs_le i2 (fun t ht => by
        rw [abs_mul]
        have := hfm t ht
        rw [abs_of_nonneg (by linarith)]
        calc (f t - m) * |sin (l * t)| ≤ (f t - m) * 1 :=
              mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by linarith)
          _ ≤ M - m := by linarith) le_rfl hxy le_rfl
    have := abs_add_le (m * integral (fun t => sin (l * t)) x y)
      (integral (fun t => (f t - m) * sin (l * t)) x y)
    show _ ≤ 2 * B / l + (M - m) * (y - x)
    have : B * (2 / l) = 2 * B / l := by ring
    linarith
  have hsum := chainSum_abs_le hpiece (pts P) (pts_pairwise P) (fun z hz => pts_sub hP z hz)
  rw [htel, hga, sub_zero, chainSum_add, ← gap_eq] at hsum
  have hc := chainSum_const_le (c := 2 * B / l) (by positivity) (pts P)
  -- `2B/λ · K < ε/2`
  have hsmall : 2 * B / l * K < ε / 2 := by
    rw [div_lt_iff₀ hε] at hl
    rw [div_mul_eq_mul_div, div_lt_iff₀ hl0]
    have hK : 0 ≤ K := Nat.cast_nonneg _
    nlinarith
  rw [sub_zero]
  show |g b| < ε
  linarith

/-- A step function on `[a, b]` (Problem 13-26): constant on each open interval
`(tᵢ₋₁, tᵢ)` of some partition. -/
def IsStepFn (s : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ P, IsPartition P a b ∧ (pts P).IsChain (fun x y => ∃ c, ∀ t ∈ Ioo x y, s t = c)

/-- A function which is constant on `(x, y)` is integrable on `[x, y]`. -/
theorem integrable_of_const_Ioo {s : ℝ → ℝ} {x y c : ℝ} (hxy : x < y) (hc : ∀ t ∈ Ioo x y, s t = c) :
    Integrable s x y := by
  set B := max (max |s x| |s y|) |c|
  have hbdB : ∀ t ∈ Icc x y, |s t| ≤ B := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · rw [← h1]; exact (le_max_left _ _).trans (le_max_left _ _)
    rcases eq_or_lt_of_le ht.2 with h2 | h2
    · rw [h2]; exact (le_max_right _ _).trans (le_max_left _ _)
    rw [hc t ⟨h1, h2⟩]; exact le_max_right _ _
  have hB : BddOn s x y := ⟨B, hbdB⟩
  refine ⟨hB, ?_⟩
  show lowerInt s x y = upperInt s x y
  have hB0 : 0 ≤ B := (abs_nonneg c).trans (le_max_right _ _)
  have hbd : ∀ t ∈ Icc x y, -B ≤ s t ∧ s t ≤ B := fun t ht => abs_le.mp (hbdB t ht)
  -- `U - L ≤ 4Bη` for every small `η`
  have key : ∀ η, 0 < η → η < (y - x) / 2 → upperInt s x y - lowerInt s x y ≤ 4 * B * η := by
    intro η hη hη'
    have hb1 := bddOn_mono hB (le_of_lt (by linarith : x < x + η)) le_rfl
    obtain ⟨e1, e2⟩ := lowerInt_add hB (by linarith : x < x + η) (by linarith : x + η < y)
    obtain ⟨e3, e4⟩ := lowerInt_add hb1 (by linarith : x + η < y - η) (by linarith : y - η < y)
    have k1 := lowerInt_bounds (f := s) (m := -B) (M := B) (by linarith : x < x + η)
      (fun t ht => (hbd t ⟨ht.1, by linarith [ht.2]⟩).1) (fun t ht => (hbd t ⟨ht.1, by linarith [ht.2]⟩).2)
    have k2 := lowerInt_bounds (f := s) (m := c) (M := c) (by linarith : x + η < y - η)
      (fun t ht => (hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm.le)
      (fun t ht => (hc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).le)
    have k3 := lowerInt_bounds (f := s) (m := -B) (M := B) (by linarith : y - η < y)
      (fun t ht => (hbd t ⟨by linarith [ht.1], ht.2⟩).1) (fun t ht => (hbd t ⟨by linarith [ht.1], ht.2⟩).2)
    rw [e2, e4, e1, e3]
    nlinarith
  have hLU : lowerInt s x y ≤ upperInt s x y :=
    (lowerInt_bounds (m := -B) (M := B) hxy (fun t ht => (hbd t ht).1) (fun t ht => (hbd t ht).2)).2.1
  by_contra hne
  have hd : 0 < upperInt s x y - lowerInt s x y := by
    rcases lt_or_eq_of_le hLU with h | h
    · linarith
    · exact absurd h hne
  set η := min ((y - x) / 4) ((upperInt s x y - lowerInt s x y) / (8 * (B + 1)))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : η ≤ (y - x) / 4 := min_le_left _ _
  have hη2 : η ≤ (upperInt s x y - lowerInt s x y) / (8 * (B + 1)) := min_le_right _ _
  have := key η hη (by linarith)
  rw [le_div_iff₀ (by positivity)] at hη2
  nlinarith

/-- Integrability over `[u, v]` from integrability over consecutive pieces. -/
theorem integrable_of_chain {s : ℝ → ℝ} {R : ℝ → ℝ → Prop}
    (hR : ∀ x y, x < y → R x y → Integrable s x y) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → l.IsChain R → ∀ u ∈ l, ∀ v ∈ l, u < v → Integrable s u v := by
  intro l
  induction l with
  | nil => intro _ _ u hu; simp at hu
  | cons x r ih =>
    intro hl hc u hu v hv huv
    have hxr : ∀ z ∈ r, x < z := fun z hz => List.rel_of_pairwise_cons hl hz
    cases r with
    | nil =>
      simp at hu hv; subst hu; subst hv; exact absurd huv (lt_irrefl _)
    | cons y r' =>
      rw [List.isChain_cons_cons] at hc
      have ih' := ih hl.of_cons hc.2
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd huv (lt_irrefl _)
        · have hxy := hxr y (by simp)
          rcases List.mem_cons.mp hv' with rfl | hv''
          · exact hR u v hxy hc.1
          · have hyv : y < v := List.rel_of_pairwise_cons hl.of_cons hv''
            exact theorem4_combine hxy hyv (hR u y hxy hc.1) (ih' y (by simp) v hv' hyv)
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd (hxr u hu') (not_lt.mpr huv.le)
        · exact ih' u hu' v hv' huv

/-- Step functions are integrable. -/
theorem IsStepFn.integrable {s : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hs : IsStepFn s a b) :
    Integrable s a b := by
  obtain ⟨P, hP, hc⟩ := hs
  exact integrable_of_chain (fun x y hxy ⟨c, hc⟩ => integrable_of_const_Ioo hxy hc) (pts P)
    (pts_pairwise P) hc a (mem_pts.mpr hP.left) b (mem_pts.mpr hP.right) hab

/-- Problem 26(b): for a step function `s` on `[a, b]`, `∫ₐᵇ s(x) sin λx dx → 0`
(on each `(tᵢ₋₁, tᵢ)` it is part (a), times a constant). -/
theorem problem26_b {s : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hs : IsStepFn s a b) :
    ApproachesAtTop (fun l => integral (fun x => s x * sin (l * x)) a b) 0 :=
  problem26_c hab (hs.integrable hab)

/-! ## Problem 33(d): `∫ sin` and `∫ cos` from Riemann sums -/

theorem meshLT_map {δ : ℝ} {t : ℕ → ℝ} (ht : ∀ i, t (i + 1) - t i < δ) :
    ∀ m k : ℕ, MeshLT δ ((List.range' k m).map t) := by
  intro m
  induction m with
  | zero => intro k; simp [MeshLT]
  | succ m ih =>
    intro k
    cases m with
    | zero => simp [MeshLT]
    | succ m =>
      have e : (List.range' k (m + 1 + 1)).map t = t k :: (List.range' (k + 1) (m + 1)).map t := by
        simp [List.range'_succ]
      have e2 : (List.range' (k + 1) (m + 1)).map t = t (k + 1) :: (List.range' (k + 1 + 1) m).map t := by
        simp [List.range'_succ]
      rw [e, e2]
      refine ⟨ht k, ?_⟩
      rw [← e2]; exact ih (k + 1)

theorem meshLT_unif {a b δ : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (h : (b - a) / n < δ) :
    MeshLT δ (pts (unifPart a b n)) := by
  rw [pts_unifPart hab hn, List.range_eq_range']
  exact meshLT_map (fun i => by push_cast; ring_nf; ring_nf at h ⊢; linarith) _ _

/-- If the right-endpoint Riemann sums over equal partitions tend to `L`, then `∫ₐᵇ f = L`
(for continuous `f`). -/
theorem integral_of_right_sums {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b) (hc : Continuous f)
    (hS : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f (a + (i + 1 : ℕ) * ((b - a) / n)) * ((b - a) / n))
      atTop (𝓝 L)) : integral f a b = L := by
  by_contra hne
  set ε := |integral f a b - L| / 2
  have hε : 0 < ε := by have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
  obtain ⟨δ, hδ, hR⟩ := riemann_sums hab (fun x _ => Bridge.of_continuousAt hc.continuousAt) ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hS ε hε
  set n := max N (⌈(b - a) / δ⌉₊ + 1)
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmesh : (b - a) / n < δ := by
    have h1 : (b - a) / δ < n := by
      have h2 : ((⌈(b - a) / δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
      calc (b - a) / δ ≤ ⌈(b - a) / δ⌉₊ := Nat.le_ceil _
        _ < (⌈(b - a) / δ⌉₊ + 1 : ℕ) := by push_cast; linarith
        _ ≤ n := h2
    rw [div_lt_iff₀ hn']; rw [div_lt_iff₀ hδ] at h1; linarith
  have h1 := hR (unifPart a b n) (isPartition_unif hab hn) (meshLT_unif hab hn hmesh) (fun _ y => y)
    (fun x y h => ⟨h, le_rfl⟩)
  rw [chainSum_unif _ hab hn] at h1
  have e : ∑ i ∈ Finset.range n, f (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / n)) *
      (a + ((i + 1 : ℕ) : ℝ) * ((b - a) / n) - (a + (i : ℝ) * ((b - a) / n))) =
      ∑ i ∈ Finset.range n, f (a + (i + 1 : ℕ) * ((b - a) / n)) * ((b - a) / n) :=
    Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e] at h1
  have h2 := hN n (le_max_left _ _)
  rw [Real.dist_eq] at h2
  have := abs_sub_le (integral f a b) (∑ i ∈ Finset.range n, f (a + (i + 1 : ℕ) * ((b - a) / n)) * ((b - a) / n)) L
  rw [abs_sub_comm] at h1
  simp only [ε] at h1 h2
  linarith

/-- `t / sin t → 1` as `t → 0`. -/
theorem tendsto_div_sin : Tendsto (fun t => t / sin t) (𝓝[≠] 0) (𝓝 1) := by
  have := (approaches_iff_tendsto.mp Chapter11.sin_div_limit).inv₀ one_ne_zero
  simpa [inv_div] using this

/-- `b/(2n) → 0` through nonzero values. -/
theorem tendsto_half_div {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => b / (2 * n)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have := tendsto_const_div_atTop_nhds_zero_nat (b / 2)
    refine this.congr fun n => ?_
    ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    exact (by positivity : (0:ℝ) < b / (2 * n)).ne'

/-- Problem 33(d): `∫₀ᵇ sin = 1 - cos b` and `∫₀ᵇ cos = sin b`, computed from Riemann sums
over equal partitions using the formulas of parts (b) and (c). -/
theorem problem33_d {b : ℝ} (hb : 0 < b) :
    integral sin 0 b = 1 - cos b ∧ integral cos 0 b = sin b := by
  have hpi := pi_pos
  -- eventually `0 < b/(2n) < π`
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 0 < b / (2 * n) ∧ b / (2 * n) < π := by
    filter_upwards [eventually_ge_atTop (⌈b / π⌉₊ + 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn1
    refine ⟨hn1, by positivity, ?_⟩
    have h1 : b / π < n := by
      have := Nat.le_ceil (b / π)
      have h2 : ((⌈b / π⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2; linarith
    rw [div_lt_iff₀ hpi] at h1
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hts := tendsto_div_sin.comp (tendsto_half_div hb)
  have htz : Tendsto (fun n : ℕ => b / (2 * n)) atTop (𝓝 0) := (tendsto_half_div hb).mono_right nhdsWithin_le_nhds
  constructor
  · refine integral_of_right_sums hb continuous_sin ?_
    have hlim : Tendsto (fun n : ℕ => 2 * ((b / (2 * n)) / sin (b / (2 * n))) * sin (b / 2 + b / (2 * n)) *
        sin (b / 2)) atTop (𝓝 (2 * 1 * sin (b / 2 + 0) * sin (b / 2))) :=
      ((hts.const_mul 2).mul ((continuous_sin.tendsto _).comp (htz.const_add (b / 2)))).mul_const _
    rw [add_zero, mul_one, show 2 * sin (b / 2) * sin (b / 2) = 1 - cos b by
      have := (problem15_a (b / 2)).1; rw [show 2 * (b / 2) = b by ring] at this; linarith] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev] with n ⟨hn1, ht0, htπ⟩
    have hn' : (n:ℝ) ≠ 0 := by have : (0:ℝ) < n := by exact_mod_cast hn1
                               exact this.ne'
    have hs : sin (b / n / 2) ≠ 0 := by
      rw [show b / n / 2 = b / (2 * n) by ring]; exact (sin_pos_of_pos_of_lt_pi ht0 htπ).ne'
    have e := problem33_c n hs
    simp only [sub_zero, zero_add]
    rw [← Finset.sum_mul, e]
    rw [show (n + 1 : ℝ) * (b / n) / 2 = b / 2 + b / (2 * n) by field_simp <;> ring,
      show (n : ℝ) * (b / n) / 2 = b / 2 by field_simp <;> ring, show b / n / 2 = b / (2 * n) by ring] at *
    field_simp
    all_goals ring
  · refine integral_of_right_sums hb continuous_cos ?_
    have hlim : Tendsto (fun n : ℕ => ((b / (2 * n)) / sin (b / (2 * n))) * sin (b + b / (2 * n)) -
        b / (2 * n)) atTop (𝓝 (1 * sin (b + 0) - 0)) :=
      (hts.mul ((continuous_sin.tendsto _).comp (htz.const_add b))).sub htz
    rw [add_zero, one_mul, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev] with n ⟨hn1, ht0, htπ⟩
    have hn' : (n:ℝ) ≠ 0 := by have : (0:ℝ) < n := by exact_mod_cast hn1
                               exact this.ne'
    have hs : sin (b / n / 2) ≠ 0 := by
      rw [show b / n / 2 = b / (2 * n) by ring]; exact (sin_pos_of_pos_of_lt_pi ht0 htπ).ne'
    have e := problem33_b n hs
    simp only [sub_zero, zero_add]
    rw [← Finset.sum_mul, show ∑ i ∈ Finset.range n, cos ((i + 1 : ℕ) * (b / n)) =
      sin ((n + 1 / 2) * (b / n)) / (2 * sin (b / n / 2)) - 1 / 2 by linarith]
    rw [show ((n:ℝ) + 1 / 2) * (b / n) = b + b / (2 * n) by field_simp <;> ring,
      show b / n / 2 = b / (2 * n) by ring]
    have hs' : sin (b / (2 * n)) ≠ 0 := by rwa [show b / n / 2 = b / (2 * n) by ring] at hs
    field_simp
    all_goals ring

/-! ## Problem 29: the trigonometric functions from `α(x) = ∫₀ˣ 1/(1 + t²)` -/

/-- `α(x) = ∫₀ˣ (1 + t²)⁻¹ dt`. -/
noncomputable def alpha (x : ℝ) : ℝ := integral (fun t => 1 / (1 + t ^ 2)) 0 x

theorem cont_inv_one_add_sq : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) := by
  fun_prop (disch := intro x; positivity)

/-- `α = arctan` (both have derivative `1/(1 + x²)` and vanish at `0`). -/
theorem alpha_eq : alpha = arctan := funext fun x => by
  rw [alpha, ftc2 hasDerivAt_arctan cont_inv_one_add_sq, arctan_zero, sub_zero]

/-- Problem 29(a): `α` is odd and increasing, `lim_{x→∞} α(x)` and `lim_{x→-∞} α(x)` exist and
are negatives of each other; with `π = 2 lim_{x→∞} α(x)`, `α` maps onto `(-π/2, π/2)`, so `α⁻¹`
is defined there. -/
theorem problem29_a :
    (∀ x, alpha (-x) = -alpha x) ∧ StrictMono alpha ∧ ApproachesAtTop alpha (π / 2) ∧
      ApproachesAtBot alpha (-(π / 2)) ∧ Set.range alpha = Ioo (-(π / 2)) (π / 2) := by
  rw [alpha_eq]
  refine ⟨arctan_neg, arctan_strictMono, ?_, ?_, range_arctan⟩
  · rw [atTop_iff_tendsto]; exact tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  · rw [atBot_iff_tendsto]; exact tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds

/-- `α⁻¹`, on `(-π/2, π/2)`. -/
noncomputable def alphaInv (x : ℝ) : ℝ := Function.invFun alpha x

theorem alphaInv_eq {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : alphaInv x = tan x := by
  have hinj : Function.Injective alpha := problem29_a.2.1.injective
  apply hinj
  have h := Function.invFun_eq (f := alpha) ⟨tan x, by rw [alpha_eq, arctan_tan hx.1 hx.2]⟩
  rw [alphaInv, h, alpha_eq, arctan_tan hx.1 hx.2]

theorem alpha_alphaInv {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) : alpha (alphaInv x) = x := by
  rw [alphaInv_eq hx, alpha_eq, arctan_tan hx.1 hx.2]

/-- Problem 29(b): `(α⁻¹)'(x) = 1 + [α⁻¹(x)]²`. -/
theorem problem29_b {x : ℝ} (hx : x ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAtPoint alphaInv x (1 + alphaInv x ^ 2) := by
  have hc : cos x ≠ 0 := (cos_pos_of_mem_Ioo hx).ne'
  set δ := min (x + π / 2) (π / 2 - x)
  have hδ : 0 < δ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  refine Chapter09.problem21_b hδ (fun y hy => ?_) (Bridge.of_hasDerivAt ((hasDerivAt_tan hc).congr_deriv ?_))
  · rw [abs_lt] at hy
    have h1 : δ ≤ x + π / 2 := min_le_left _ _
    have h2 : δ ≤ π / 2 - x := min_le_right _ _
    exact (alphaInv_eq ⟨by linarith, by linarith⟩).symm
  · rw [alphaInv_eq hx, tan_eq_sin_div_cos]
    have := Real.sin_sq_add_cos_sq x
    field_simp
    linarith

/-- Problem 29(c)'s `tan`: `tan x = α⁻¹(x')` where `x = kπ + x'`, `x' ∈ (-π/2, π/2)`
(`k = round (x/π)`). -/
noncomputable def tanA (x : ℝ) : ℝ := alphaInv (x - π * round (x / π))

open Classical in
/-- Problem 29(c)'s `cos`: `(-1)ᵏ/√(1 + tan² x)` on `(kπ - π/2, kπ + π/2)` and `0` at the
points `kπ + π/2`. -/
noncomputable def cosA (x : ℝ) : ℝ :=
  if ∃ k : ℤ, x = k * π + π / 2 then 0 else (-1 : ℝ) ^ (round (x / π)) / √(1 + tanA x ^ 2)

theorem reduce_mem {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k * π + π / 2) :
    x - π * round (x / π) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hpi := pi_pos
  have h := abs_sub_round (x / π)
  rw [abs_le] at h
  have h1 : -(π / 2) ≤ x - π * round (x / π) := by
    have := mul_le_mul_of_nonneg_left h.1 hpi.le
    rw [mul_sub, mul_div_cancel₀ _ hpi.ne'] at this; linarith
  have h2 : x - π * round (x / π) ≤ π / 2 := by
    have := mul_le_mul_of_nonneg_left h.2 hpi.le
    rw [mul_sub, mul_div_cancel₀ _ hpi.ne'] at this; linarith
  refine ⟨lt_of_le_of_ne h1 fun h' => hx ⟨round (x / π) - 1, by push_cast; linarith⟩,
    lt_of_le_of_ne h2 fun h' => hx ⟨round (x / π), by linarith⟩⟩

theorem tanA_eq {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k * π + π / 2) : tanA x = tan x := by
  rw [tanA, alphaInv_eq (reduce_mem hx), sub_eq_add_neg, show -(π * round (x / π)) =
    ((-round (x / π) : ℤ) : ℝ) * π by push_cast; ring, tan_add_int_mul_pi]

/-- The functions of Problem 29(c) are the usual ones: `cosA = cos`. -/
theorem cosA_eq : cosA = cos := by
  funext x
  by_cases hx : ∃ k : ℤ, x = k * π + π / 2
  · rw [cosA, if_pos hx]
    obtain ⟨k, rfl⟩ := hx
    exact (cos_eq_zero_iff.mpr ⟨k, by ring⟩).symm
  · rw [cosA, if_neg hx]
    set k := round (x / π)
    set x' := x - π * k
    have hm := reduce_mem hx
    have hc : 0 < cos x' := cos_pos_of_mem_Ioo hm
    have ht : tanA x = tan x' := by rw [tanA, alphaInv_eq hm]
    have hsq : √(1 + tan x' ^ 2) = 1 / cos x' := by
      rw [show (1 + tan x' ^ 2) = (cos x' ^ 2)⁻¹ by rw [← inv_one_add_tan_sq hc.ne', inv_inv],
        Real.sqrt_inv, Real.sqrt_sq hc.le, one_div]
    rw [ht, hsq, show x = x' + (k:ℝ) * π by simp only [x']; ring, cos_add_int_mul_pi]
    field_simp

/-- Problem 29(c): `cos'(x) = -tan x cos x` (for `x` not of the form `kπ + π/2`) and
`cos'' = -cos` everywhere.

**Correction to Spivak:** the book (3rd ed., p. 318) defines `cos x = 1/√(1 + tan² x)` for
all `x` not of the form `kπ ± π/2`; taken literally that is `|cos x|`, which is not
differentiable at the points `kπ + π/2`, so `cos'' = -cos` would fail there. We use the
intended definition `cosA x = (-1)ᵏ/√(1 + tan² x)` on `(kπ - π/2, kπ + π/2)` (see `cosA`). -/
theorem problem29_c :
    (∀ x, (¬ ∃ k : ℤ, x = k * π + π / 2) → HasDerivAtPoint cosA x (-tanA x * cosA x)) ∧
    ∃ cosA' : ℝ → ℝ, (∀ x, HasDerivAtPoint cosA x (cosA' x)) ∧ ∀ x, HasDerivAtPoint cosA' x (-cosA x) := by
  refine ⟨fun x hx => ?_, fun x => -sin x, fun x => ?_, fun x => ?_⟩
  · rw [tanA_eq hx, cosA_eq, tan_eq_sin_div_cos]
    have hc : cos x ≠ 0 := fun h => hx (by
      obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp h; exact ⟨k, by rw [hk]; ring⟩)
    rw [show -(sin x / cos x) * cos x = -sin x by field_simp]
    exact Bridge.hasDeriv_cos x
  · rw [cosA_eq]; exact Bridge.hasDeriv_cos x
  · rw [cosA_eq]; exact Bridge.of_hasDerivAt (hasDerivAt_sin x).neg

/-! ## Problem 30: the trigonometric functions from `y'' + y = 0` -/

section Problem30
variable {y y₁ s c : ℝ → ℝ}

/-- Problem 30(a): if `y'' + y = 0`, then `y² + (y')²` is constant; so if `y` is not
always `0`, then `y(0) ≠ 0` or `y'(0) ≠ 0`. -/
theorem problem30_a (h0 : ∀ x, HasDerivAtPoint y x (y₁ x)) (h1 : ∀ x, HasDerivAtPoint y₁ x (-y x)) :
    (∀ x, y x ^ 2 + y₁ x ^ 2 = y 0 ^ 2 + y₁ 0 ^ 2) ∧ ((∃ x, y x ≠ 0) → y 0 ≠ 0 ∨ y₁ 0 ≠ 0) := by
  have hE : ∀ x, HasDerivAtPoint (fun x => y x ^ 2 + y₁ x ^ 2) x 0 := fun x => by
    have := Chapter10.theorem3 (Chapter10.pow_comp 2 (h0 x)) (Chapter10.pow_comp 2 (h1 x))
    convert this using 1; push_cast; ring
  have hc : ∀ x, y x ^ 2 + y₁ x ^ 2 = y 0 ^ 2 + y₁ 0 ^ 2 := fun x =>
    Chapter11.const_of_deriv_zero hE x 0
  refine ⟨hc, fun ⟨x, hx⟩ => ?_⟩
  by_contra h; push_neg at h
  have := hc x
  rw [h.1, h.2] at this
  have : y x ^ 2 = 0 := by nlinarith [sq_nonneg (y x), sq_nonneg (y₁ x)]
  exact hx (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- Problem 30(b): there is `s` with `s'' + s = 0`, `s(0) = 0`, `s'(0) = 1`
(namely `s = (y'(0) y - y(0) y')/(y(0)² + y'(0)²)`). -/
theorem problem30_b (h0 : ∀ x, HasDerivAtPoint y x (y₁ x)) (h1 : ∀ x, HasDerivAtPoint y₁ x (-y x))
    (hne : ∃ x, y x ≠ 0) :
    ∃ s s₁ : ℝ → ℝ, (∀ x, HasDerivAtPoint s x (s₁ x)) ∧ (∀ x, HasDerivAtPoint s₁ x (-s x)) ∧
      s 0 = 0 ∧ s₁ 0 = 1 := by
  set D := y 0 ^ 2 + y₁ 0 ^ 2
  have hD : D ≠ 0 := by
    rcases (problem30_a h0 h1).2 hne with h | h <;> positivity
  refine ⟨fun x => (y₁ 0 * y x - y 0 * y₁ x) / D, fun x => (y₁ 0 * y₁ x + y 0 * y x) / D,
    fun x => ?_, fun x => ?_, by simp only; ring, by
      show (y₁ 0 * y₁ 0 + y 0 * y 0) / D = 1
      rw [div_eq_one_iff_eq hD]; simp only [D]; ring⟩
  · have := Chapter10.theorem5 (1 / D) (Chapter10.sub_deriv (Chapter10.theorem5 (y₁ 0) (h0 x))
      (Chapter10.theorem5 (y 0) (h1 x)))
    convert this using 1
    · funext t; ring
    · ring
  · have := Chapter10.theorem5 (1 / D) (Chapter10.theorem3 (Chapter10.theorem5 (y₁ 0) (h1 x))
      (Chapter10.theorem5 (y 0) (h0 x)))
    convert this using 1
    · funext t; ring
    · ring

variable (hs : ∀ x, HasDerivAtPoint s x (c x)) (hc : ∀ x, HasDerivAtPoint c x (-s x))
  (hs0 : s 0 = 0) (hc0 : c 0 = 1)
include hs hc hs0 hc0

theorem cont_c : Continuous c :=
  continuous_iff_continuousAt.mpr fun x => (Bridge.to_hasDerivAt (hc x)).continuousAt

theorem sq_add_sq (x : ℝ) : s x ^ 2 + c x ^ 2 = 1 := by
  have := (problem30_a hs hc).1 x; rw [hs0, hc0] at this; linarith

/-- The addition formulas for `s = sin`, `c = cos` defined by Problem 30. -/
theorem add_formulas (x y : ℝ) : s (x + y) = s x * c y + c x * s y ∧
    c (x + y) = c x * c y - s x * s y := by
  set f := fun x => s (x + y) - s x * c y - c x * s y
  set g := fun x => c (x + y) - c x * c y + s x * s y
  have hf : ∀ x, HasDerivAtPoint f x (g x) := fun x => by
    have := Chapter10.sub_deriv (Chapter10.sub_deriv (Chapter09.problem8_a y (hs (x + y)))
      (Chapter10.theorem4 (hs x) (Chapter10.theorem1 (c y) x)))
      (Chapter10.theorem4 (hc x) (Chapter10.theorem1 (s y) x))
    convert this using 1; simp only [g]; ring
  have hg : ∀ x, HasDerivAtPoint g x (-f x) := fun x => by
    have := Chapter10.theorem3 (Chapter10.sub_deriv (Chapter09.problem8_a y (hc (x + y)))
      (Chapter10.theorem4 (hc x) (Chapter10.theorem1 (c y) x)))
      (Chapter10.theorem4 (hs x) (Chapter10.theorem1 (s y) x))
    convert this using 1; simp only [f]; ring
  have hf0 : f 0 = 0 := by simp only [f, zero_add, hs0, hc0]; ring
  have hg0 : g 0 = 0 := by simp only [g, zero_add, hs0, hc0]; ring
  have h1 := lemma_ode hf hg (fun x => by ring) hf0 hg0 x
  have h2 := lemma_ode hg (f₂ := fun x => -g x) (fun x => by simpa using Chapter10.neg_deriv (hf x))
    (fun x => by ring) hg0 (by simp [hf0]) x
  simp only [f, g] at h1 h2
  constructor <;> linarith

/-- Problem 30(c): `c = s'` cannot be positive for all `x > 0` (if it were, `s` would
increase and `c` would decrease at least linearly); so there is a smallest `x₀ > 0` with
`c(x₀) = 0`, and we define `π = 2x₀`. -/
theorem problem30_c : ¬ (∀ x > 0, 0 < c x) ∧
    ∃ x₀ > 0, c x₀ = 0 ∧ ∀ x ∈ Ioo 0 x₀, 0 < c x := by
  have hnot : ¬ (∀ x > 0, 0 < c x) := by
    intro hpos
    obtain ⟨ξ, hξ, h1⟩ := Chapter11.mvt_global hs (show (0:ℝ) < 1 by norm_num)
    have hs1 : 0 < s 1 := by rw [hs0] at h1; have := hpos ξ hξ.1; nlinarith
    -- `s` increases on `[1, ∞)`
    have hinc : ∀ t > 1, s 1 < s t := fun t ht => by
      obtain ⟨η, hη, h⟩ := Chapter11.mvt_global hs ht
      have := hpos η (by linarith [hη.1]); nlinarith
    set x := 2 + c 1 / s 1
    have hx : 1 < x := by have : 0 < c 1 / s 1 := div_pos (hpos 1 one_pos) hs1; simp only [x]; linarith
    obtain ⟨η, hη, h⟩ := Chapter11.mvt_global hc hx
    have := hinc η hη.1
    have hcx := hpos x (by linarith)
    have : c x - c 1 ≤ -s 1 * (x - 1) := by rw [h]; nlinarith [hη.1]
    have e : s 1 * (x - 1) = s 1 + c 1 := by simp only [x]; field_simp; ring
    nlinarith
  refine ⟨hnot, ?_⟩
  push_neg at hnot
  obtain ⟨x₁, hx₁, hcx₁⟩ := hnot
  have hcc := cont_c hs hc hs0 hc0
  set S := Icc 0 x₁ ∩ c ⁻¹' {0}
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_singleton.preimage hcc)
  have hSne : S.Nonempty := by
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx₁.le hcc.continuousOn ⟨hcx₁, by rw [hc0]; norm_num⟩
    exact ⟨z, hz, hz0⟩
  have hSb : BddBelow S := ⟨0, fun z hz => hz.1.1⟩
  obtain ⟨⟨h0, -⟩, hz⟩ := hSc.csInf_mem hSne hSb
  have hz : c (sInf S) = 0 := hz
  have hpos0 : 0 < sInf S := lt_of_le_of_ne h0 (fun h => by rw [← h, hc0] at hz; norm_num at hz)
  refine ⟨sInf S, hpos0, hz, fun x hx => ?_⟩
  by_contra hneg; push_neg at hneg
  have hle1 : sInf S ≤ x₁ := (hSc.csInf_mem hSne hSb).1.2
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx.1.le hcc.continuousOn ⟨hneg, by rw [hc0]; norm_num⟩
  have hzS : z ∈ S := ⟨⟨hz.1, by linarith [hz.2, hx.2]⟩, hz0⟩
  have := csInf_le hSb hzS
  linarith [hz.2, hx.2]

/-- Problem 30(d)–(f): with `x₀` the smallest positive zero of `c` and `π = 2x₀`:
`s(π/2) = 1`; `c π = -1`, `s π = 0`, `c 2π = 1`, `s 2π = 0`; and `s`, `c` have period `2π`. -/
theorem problem30_def {x₀ : ℝ} (hx₀ : 0 < x₀) (hcx₀ : c x₀ = 0) (hpos : ∀ x ∈ Ioo 0 x₀, 0 < c x) :
    s x₀ = 1 ∧ (c (2 * x₀) = -1 ∧ s (2 * x₀) = 0 ∧ c (4 * x₀) = 1 ∧ s (4 * x₀) = 0) ∧
      ∀ x, s (x + 4 * x₀) = s x ∧ c (x + 4 * x₀) = c x := by
  have hsq := sq_add_sq hs hc hs0 hc0
  have hadd := add_formulas hs hc hs0 hc0
  have hs1 : s x₀ = 1 := by
    obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_global hs hx₀
    rw [hs0] at h
    have : 0 < s x₀ := by rw [sub_zero] at h; rw [h]; exact mul_pos (hpos ξ hξ) (by linarith)
    have h2 := hsq x₀; rw [hcx₀] at h2
    nlinarith
  have h2c : c (2 * x₀) = -1 := by rw [two_mul, (hadd x₀ x₀).2, hcx₀, hs1]; ring
  have h2s : s (2 * x₀) = 0 := by rw [two_mul, (hadd x₀ x₀).1, hcx₀]; ring
  have h4c : c (4 * x₀) = 1 := by
    rw [show 4 * x₀ = 2 * x₀ + 2 * x₀ by ring, (hadd _ _).2, h2c, h2s]; ring
  have h4s : s (4 * x₀) = 0 := by
    rw [show 4 * x₀ = 2 * x₀ + 2 * x₀ by ring, (hadd _ _).1, h2c, h2s]; ring
  refine ⟨hs1, ⟨h2c, h2s, h4c, h4s⟩, fun x => ⟨?_, ?_⟩⟩
  · rw [(hadd x _).1, h4c, h4s]; ring
  · rw [(hadd x _).2, h4c, h4s]; ring

end Problem30

/-! ## Problem 32: the Sturm Comparison Theorem -/

/-- A continuous function without zeros on `(a, b)` has constant sign there. -/
theorem const_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ x ∈ Ioo a b, f x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < f x) ∨ (∀ x ∈ Ioo a b, f x < 0) := by
  by_cases hab : a < b
  · set m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x < 0 → 0 < f y → False := fun x hx y hy h1 h2 => by
      obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (a := x) (b := y) hf.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨h1.le, h2.le⟩))
      have : z ∈ Ioo a b := by
        rcases le_total x y with hxy | hxy
        · rw [uIcc_of_le hxy] at hz; exact ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hy.2]⟩
        · rw [uIcc_of_ge hxy] at hz; exact ⟨by linarith [hz.1, hy.1], by linarith [hz.2, hx.2]⟩
      exact h z this hz0
    rcases lt_or_gt_of_ne (h m hm) with hneg | hpos
    · exact Or.inr fun x hx => lt_of_le_of_ne (not_lt.mp fun hp => key m hm x hx hneg hp) (h x hx)
    · exact Or.inl fun x hx => lt_of_le_of_ne' (not_lt.mp fun hn => key x hx m hm hn hpos) (h x hx)
  · left; intro x hx; exact absurd (hx.1.trans hx.2) hab

/-- If `f(a) = 0` and `f > 0` just to the right of `a`, then `f'(a) ≥ 0`. -/
theorem deriv_nonneg_of_left {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hd : HasDerivAtPoint f a d)
    (hfa : f a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < f x) : 0 ≤ d := by
  by_contra hneg; push_neg at hneg
  obtain ⟨δ, hδ, h⟩ := hd (-d) (by linarith)
  set t := min (δ / 2) ((b - a) / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have h1 : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2 : t < b - a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have := h t (by rw [sub_zero, abs_of_pos ht]; exact ht) (by rw [sub_zero, abs_of_pos ht]; exact h1)
  have hp := hpos (a + t) ⟨by linarith, by linarith⟩
  have : (f (a + t) - f a) / t - d < -d := (abs_lt.mp this).2
  rw [hfa, sub_zero] at this
  have : 0 < f (a + t) / t := div_pos hp ht
  linarith

/-- If `f(b) = 0` and `f > 0` just to the left of `b`, then `f'(b) ≤ 0`. -/
theorem deriv_nonpos_of_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b) (hd : HasDerivAtPoint f b d)
    (hfb : f b = 0) (hpos : ∀ x ∈ Ioo a b, 0 < f x) : d ≤ 0 := by
  by_contra hp; push_neg at hp
  obtain ⟨δ, hδ, h⟩ := hd d hp
  set t := min (δ / 2) ((b - a) / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have h1 : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2 : t < b - a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have := h (-t) (by rw [sub_zero, abs_neg, abs_of_pos ht]; exact ht)
    (by rw [sub_zero, abs_neg, abs_of_pos ht]; exact h1)
  have hq := hpos (b + -t) ⟨by linarith, by linarith⟩
  have : -d < (f (b + -t) - f b) / -t - d := (abs_lt.mp this).1
  rw [hfb, sub_zero] at this
  have : f (b + -t) / -t < 0 := div_neg_of_pos_of_neg hq (by linarith)
  linarith

section Problem32
variable {φ₁ φ₂ ψ₁ ψ₂ g₁ g₂ : ℝ → ℝ}
  (h₁ : ∀ x, HasDerivAtPoint φ₁ x (ψ₁ x)) (h₁' : ∀ x, HasDerivAtPoint ψ₁ x (-g₁ x * φ₁ x))
  (h₂ : ∀ x, HasDerivAtPoint φ₂ x (ψ₂ x)) (h₂' : ∀ x, HasDerivAtPoint ψ₂ x (-g₂ x * φ₂ x))

/-- Problem 32(a): if `φ₁'' + g₁φ₁ = 0` and `φ₂'' + g₂φ₂ = 0`, then
`φ₁''φ₂ - φ₂''φ₁ - (g₂ - g₁)φ₁φ₂ = 0`. -/
theorem problem32_a (x : ℝ) :
    (-g₁ x * φ₁ x) * φ₂ x - (-g₂ x * φ₂ x) * φ₁ x - (g₂ x - g₁ x) * φ₁ x * φ₂ x = 0 := by ring

include h₁ h₁' h₂ h₂'

theorem cont_of_all {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAtPoint f x (f' x)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (Bridge.to_hasDerivAt (h x)).continuousAt

omit h₁ h₁' h₂ h₂' in
theorem cont_of_all' {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAtPoint f x (f' x)) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (Bridge.to_hasDerivAt (h x)).continuousAt

/-- Problem 32(b): if moreover `g₁ < g₂` (on `(a, b)`; `≤` on `[a, b]`) and `φ₁, φ₂ > 0`
on `(a, b)`, then `∫ₐᵇ (φ₁''φ₂ - φ₂''φ₁) > 0`, and so
`[φ₁'(b)φ₂(b) - φ₁'(a)φ₂(a)] - [φ₁(b)φ₂'(b) - φ₁(a)φ₂'(a)] > 0`.

**Correction to Spivak:** the book (3rd ed., p. 319) prints a `+` between the two brackets;
since `(φ₁'φ₂ - φ₁φ₂')' = φ₁''φ₂ - φ₂''φ₁`, the correct sign is `-` (checked against the page
image, not an OCR artifact). -/
theorem problem32_b (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {a b : ℝ} (hab : a < b)
    (hle : ∀ x ∈ Icc a b, g₁ x ≤ g₂ x) (hlt : ∀ x ∈ Ioo a b, g₁ x < g₂ x)
    (hp₁ : ∀ x ∈ Ioo a b, 0 < φ₁ x) (hp₂ : ∀ x ∈ Ioo a b, 0 < φ₂ x) :
    0 < integral (fun x => (-g₁ x * φ₁ x) * φ₂ x - (-g₂ x * φ₂ x) * φ₁ x) a b ∧
      0 < (ψ₁ b * φ₂ b - ψ₁ a * φ₂ a) - (φ₁ b * ψ₂ b - φ₁ a * ψ₂ a) := by
  have c₁ := cont_of_all' h₁; have c₂ := cont_of_all' h₂
  have d₁ := cont_of_all' h₁'; have d₂ := cont_of_all' h₂'
  -- `φ₁, φ₂ ≥ 0` on `[a, b]`, by continuity
  have hnn : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ x ∈ Ioo a b, 0 < φ x) → ∀ x ∈ Icc a b, 0 ≤ φ x :=
    fun {φ} hφ hp => by
      have : Ioo a b ⊆ {x | 0 ≤ φ x} := fun x hx => (hp x hx).le
      have := (isClosed_le continuous_const hφ).closure_subset_iff.mpr this
      rwa [closure_Ioo hab.ne] at this
  have hcont : Continuous (fun x => (-g₁ x * φ₁ x) * φ₂ x - (-g₂ x * φ₂ x) * φ₁ x) := by fun_prop
  have hI : 0 < integral (fun x => (-g₁ x * φ₁ x) * φ₂ x - (-g₂ x * φ₂ x) * φ₁ x) a b := by
    set m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    refine Chapter13.problem31_b hab (integrable_of_cont (cont_of_continuous hcont) hab) (fun x hx => ?_)
      (Ioo_subset_Icc_self hm) (cont_of_continuous hcont m) ?_
    · have := hle x hx; have := hnn c₁ hp₁ x hx; have := hnn c₂ hp₂ x hx
      have e := problem32_a (φ₁ := φ₁) (φ₂ := φ₂) (g₁ := g₁) (g₂ := g₂) x
      have : 0 ≤ (g₂ x - g₁ x) * φ₁ x * φ₂ x := by
        apply mul_nonneg (mul_nonneg _ _) <;> linarith
      linarith
    · have := hlt m hm; have := hp₁ m hm; have := hp₂ m hm
      have e := problem32_a (φ₁ := φ₁) (φ₂ := φ₂) (g₁ := g₁) (g₂ := g₂) m
      have : 0 < (g₂ m - g₁ m) * φ₁ m * φ₂ m := by
        apply mul_pos (mul_pos _ _) <;> linarith
      linarith
  refine ⟨hI, ?_⟩
  rw [ftc2 (F := fun x => ψ₁ x * φ₂ x - φ₁ x * ψ₂ x) (fun x => ?_) hcont] at hI
  · linarith
  · exact ((Bridge.to_hasDerivAt (h₁' x)).mul (Bridge.to_hasDerivAt (h₂ x)) |>.sub
      ((Bridge.to_hasDerivAt (h₁ x)).mul (Bridge.to_hasDerivAt (h₂' x)))).congr_deriv (by ring)

/-- Problem 32(c): in that case we cannot have `φ₁(a) = φ₁(b) = 0` (then `φ₁'(a) ≥ 0 ≥ φ₁'(b)`). -/
theorem problem32_c (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {a b : ℝ} (hab : a < b)
    (hle : ∀ x ∈ Icc a b, g₁ x ≤ g₂ x) (hlt : ∀ x ∈ Ioo a b, g₁ x < g₂ x)
    (hp₁ : ∀ x ∈ Ioo a b, 0 < φ₁ x) (hp₂ : ∀ x ∈ Ioo a b, 0 < φ₂ x) :
    ¬ (φ₁ a = 0 ∧ φ₁ b = 0) := by
  rintro ⟨ha, hb⟩
  have := (problem32_b h₁ h₁' h₂ h₂' hg₁ hg₂ hab hle hlt hp₁ hp₂).2
  rw [ha, hb] at this
  have hda := deriv_nonneg_of_left hab (h₁ a) ha hp₁
  have hdb := deriv_nonpos_of_right hab (h₁ b) hb hp₁
  have c₂ := cont_of_all' h₂
  have hnn : ∀ x ∈ Icc a b, 0 ≤ φ₂ x := by
    have : Ioo a b ⊆ {x | 0 ≤ φ₂ x} := fun x hx => (hp₂ x hx).le
    have := (isClosed_le continuous_const c₂).closure_subset_iff.mpr this
    rwa [closure_Ioo hab.ne] at this
  have := hnn a ⟨le_rfl, hab.le⟩; have := hnn b ⟨hab.le, le_rfl⟩
  nlinarith

omit h₁ h₁' h₂ h₂' in
/-- Problem 32(d): `φ₁(a) = φ₁(b) = 0` is also impossible when `φ₁`, `φ₂` have any constant
signs on `(a, b)` (replace `φᵢ` by `-φᵢ`, which satisfies the same equation). -/
theorem problem32_d (h₁ : ∀ x, HasDerivAtPoint φ₁ x (ψ₁ x)) (h₁' : ∀ x, HasDerivAtPoint ψ₁ x (-g₁ x * φ₁ x))
    (h₂ : ∀ x, HasDerivAtPoint φ₂ x (ψ₂ x)) (h₂' : ∀ x, HasDerivAtPoint ψ₂ x (-g₂ x * φ₂ x))
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {a b : ℝ} (hab : a < b)
    (hle : ∀ x ∈ Icc a b, g₁ x ≤ g₂ x) (hlt : ∀ x ∈ Ioo a b, g₁ x < g₂ x)
    (hs₁ : (∀ x ∈ Ioo a b, 0 < φ₁ x) ∨ (∀ x ∈ Ioo a b, φ₁ x < 0))
    (hs₂ : (∀ x ∈ Ioo a b, 0 < φ₂ x) ∨ (∀ x ∈ Ioo a b, φ₂ x < 0)) :
    ¬ (φ₁ a = 0 ∧ φ₁ b = 0) := by
  -- the negated solutions
  have n₁ : ∀ x, HasDerivAtPoint (fun x => -φ₁ x) x (-ψ₁ x) := fun x => Chapter10.neg_deriv (h₁ x)
  have n₁' : ∀ x, HasDerivAtPoint (fun x => -ψ₁ x) x (-g₁ x * -φ₁ x) := fun x => by
    have := Chapter10.neg_deriv (h₁' x); convert this using 1; ring
  have n₂ : ∀ x, HasDerivAtPoint (fun x => -φ₂ x) x (-ψ₂ x) := fun x => Chapter10.neg_deriv (h₂ x)
  have n₂' : ∀ x, HasDerivAtPoint (fun x => -ψ₂ x) x (-g₂ x * -φ₂ x) := fun x => by
    have := Chapter10.neg_deriv (h₂' x); convert this using 1; ring
  rintro ⟨ha, hb⟩
  rcases hs₁ with p₁ | p₁ <;> rcases hs₂ with p₂ | p₂
  · exact problem32_c h₁ h₁' h₂ h₂' hg₁ hg₂ hab hle hlt p₁ p₂ ⟨ha, hb⟩
  · exact problem32_c h₁ h₁' n₂ n₂' hg₁ hg₂ hab hle hlt p₁ (fun x hx => by simp [p₂ x hx]) ⟨ha, hb⟩
  · exact problem32_c n₁ n₁' h₂ h₂' hg₁ hg₂ hab hle hlt (fun x hx => by simp [p₁ x hx]) p₂
      ⟨by simp [ha], by simp [hb]⟩
  · exact problem32_c n₁ n₁' n₂ n₂' hg₁ hg₂ hab hle hlt (fun x hx => by simp [p₁ x hx])
      (fun x hx => by simp [p₂ x hx]) ⟨by simp [ha], by simp [hb]⟩

/-- **Sturm Comparison Theorem** (the net result of Problem 32): if `a`, `b` are zeros of `φ₁`
with no zero in between, then `φ₂` has a zero in `(a, b)`. -/
theorem sturm (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) {a b : ℝ} (hab : a < b)
    (hle : ∀ x ∈ Icc a b, g₁ x ≤ g₂ x) (hlt : ∀ x ∈ Ioo a b, g₁ x < g₂ x)
    (ha : φ₁ a = 0) (hb : φ₁ b = 0) (hne : ∀ x ∈ Ioo a b, φ₁ x ≠ 0) : ∃ x ∈ Ioo a b, φ₂ x = 0 := by
  by_contra h; push_neg at h
  exact problem32_d h₁ h₁' h₂ h₂' hg₁ hg₂ hab hle hlt (const_sign (cont_of_all' h₁) hne)
    (const_sign (cont_of_all' h₂) h) ⟨ha, hb⟩

end Problem32

/-- Problem 32, the example: any solution of `y'' + (x + 1)y = 0` has a zero in every
interval `(c, c + π)` with `c ≥ 0` (compare with `sin (x - c)`, a solution of `y'' + y = 0`). -/
theorem problem32_example {y y₁ : ℝ → ℝ} (h : ∀ x, HasDerivAtPoint y x (y₁ x))
    (h' : ∀ x, HasDerivAtPoint y₁ x (-(x + 1) * y x)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ x ∈ Ioo c (c + π), y x = 0 := by
  have hpi := pi_pos
  refine sturm (φ₁ := fun x => sin (x - c)) (ψ₁ := fun x => cos (x - c)) (g₁ := fun _ => 1)
    (g₂ := fun x => x + 1) (fun x => ?_) (fun x => ?_) h h' continuous_const (by fun_prop)
    (by linarith) (fun x hx => by linarith [hx.1]) (fun x hx => by linarith [hx.1])
    (by simp) (by simp) (fun x hx => (sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne')
  · exact Bridge.of_hasDerivAt (((hasDerivAt_id' x).sub_const c).sin.congr_deriv (by ring))
  · exact Bridge.of_hasDerivAt (((hasDerivAt_id' x).sub_const c).cos.congr_deriv (by ring))

/-! ## Problem 28: the trigonometric functions from arc length -/

/-- The length of the polygon inscribed in the graph of `f` along the partition `P`. -/
noncomputable def polyLength (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  chainSum (fun x y => √((y - x) ^ 2 + (f y - f x) ^ 2)) (pts P)

/-- The length of the graph of `f` on `[a, b]` (Problem 13-25): the supremum of the lengths
of the inscribed polygons. -/
noncomputable def arcLength (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup {ℓ | ∃ P, IsPartition P a b ∧ ℓ = polyLength f P}

/-- A chord of the unit circle: from `(x, √(1-x²))` to `(y, √(1-y²))` it has length
`2 sin((arccos x - arccos y)/2)`. -/
theorem chord_eq {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hxy : x ≤ y) :
    √((y - x) ^ 2 + (s y - s x) ^ 2) = 2 * sin ((arccos x - arccos y) / 2) := by
  set u := arccos x
  set v := arccos y
  have hux : cos u = x := cos_arccos hx.1 hx.2
  have hvy : cos v = y := cos_arccos hy.1 hy.2
  have hsu : s x = sin u := (sin_arccos x).symm
  have hsv : s y = sin v := (sin_arccos y).symm
  have hvu : v ≤ u := arccos_le_arccos hxy
  have hu : u ≤ π := arccos_le_pi x
  have hv : 0 ≤ v := arccos_nonneg y
  have key : (y - x) ^ 2 + (s y - s x) ^ 2 = (2 * sin ((u - v) / 2)) ^ 2 := by
    rw [hsu, hsv, ← hux, ← hvy]
    have pu := Real.sin_sq_add_cos_sq u
    have pv := Real.sin_sq_add_cos_sq v
    have h1 := cos_sub u v
    have h2 : cos (u - v) = 1 - 2 * sin ((u - v) / 2) ^ 2 := by
      have := (problem15_a ((u - v) / 2)).1
      rw [show 2 * ((u - v) / 2) = u - v by ring] at this; linarith
    linear_combination pu + pv + 2 * h1 - 2 * h2
  rw [key, Real.sqrt_sq]
  have : 0 ≤ sin ((u - v) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

theorem chord_le {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hxy : x ≤ y) :
    √((y - x) ^ 2 + (s y - s x) ^ 2) ≤ arccos x - arccos y := by
  rw [chord_eq hx hy hxy]
  have := sin_le (x := (arccos x - arccos y) / 2) (by linarith [arccos_le_arccos hxy])
  linarith

theorem chord_ge {x y η : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (hxy : x ≤ y)
    (hη : arccos x - arccos y ≤ η) :
    (1 - η ^ 2 / 24) * (arccos x - arccos y) ≤ √((y - x) ^ 2 + (s y - s x) ^ 2) := by
  rw [chord_eq hx hy hxy]
  set w := (arccos x - arccos y) / 2
  have hw : 0 ≤ w := by simp only [w]; linarith [arccos_le_arccos hxy]
  rcases hw.lt_or_eq with hw | hw
  · have := sin_gt_sub_cube hw
    have h2 : (2 * w) ^ 2 ≤ η ^ 2 := by
      apply pow_le_pow_left₀ (by linarith) (by simp only [w]; linarith)
    have : (1 - η ^ 2 / 24) * (2 * w) ≤ 2 * w - (2 * w) ^ 3 / 24 := by nlinarith
    rw [show arccos x - arccos y = 2 * w by simp only [w]; ring]
    nlinarith
  · rw [show arccos x - arccos y = 2 * w by simp only [w]; ring, ← hw]; simp

/-- The length of the unit circle's arc over `[a, b] ⊆ [-1, 1]` is `arccos a - arccos b`. -/
theorem arcLength_s {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    arcLength s a b = arccos a - arccos b := by
  set S := {ℓ | ∃ P, IsPartition P a b ∧ ℓ = polyLength s P}
  set Θ := arccos a - arccos b
  have hΘ : 0 ≤ Θ := by simp only [Θ]; linarith [arccos_le_arccos hab.le]
  have hmem : ∀ z ∈ Icc a b, z ∈ Icc (-1:ℝ) 1 := fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
  have hup : ∀ P, IsPartition P a b → polyLength s P ≤ Θ := fun P hP => by
    have h := chainSum_le (φ := fun x y => √((y - x) ^ 2 + (s y - s x) ^ 2))
      (ψ := fun x y => (-arccos y) - (-arccos x)) (a := a) (b := b)
      (fun x y hx hxy hy => by
        have := chord_le (hmem x ⟨hx, by linarith⟩) (hmem y ⟨by linarith, hy⟩) hxy.le
        linarith) (pts P) (pts_pairwise P) (pts_sub hP)
    rw [chainSum_telescope (fun t => -arccos t) (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
      (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)] at h
    unfold polyLength; simp only [Θ]; linarith
  have hne : S.Nonempty := ⟨_, _, isPartition_unif hab one_pos, rfl⟩
  have hbdd : BddAbove S := ⟨Θ, by rintro _ ⟨P, hP, rfl⟩; exact hup P hP⟩
  apply le_antisymm (csSup_le hne (by rintro _ ⟨P, hP, rfl⟩; exact hup P hP))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := min 1 (24 * ε / (Θ + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ 24 * ε / (Θ + 1) := min_le_right _ _
  obtain ⟨δ, hδ, hu⟩ := Chapter08.appendix_theorem1 hab.le
    (fun x _ => Bridge.of_continuousAt continuous_arccos.continuousAt) η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by have := sub_pos.mpr hab; positivity) hn
    exact_mod_cast this
  have hmesh : (b - a) / n < δ := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn']; rw [div_lt_iff₀ hδ] at hn; linarith
  set P := unifPart a b n
  have hP := isPartition_unif hab hn0
  have hlow := chainSum_le_mesh (φ := fun x y => (1 - η ^ 2 / 24) * ((-arccos y) - (-arccos x)))
    (ψ := fun x y => √((y - x) ^ 2 + (s y - s x) ^ 2)) (a := a) (b := b) (δ := δ)
    (fun x y hx hxy hy hd => by
      have := chord_ge (η := η) (hmem x ⟨hx, by linarith⟩) (hmem y ⟨by linarith, hy⟩) hxy.le (by
        have := hu x ⟨hx, by linarith⟩ y ⟨by linarith, hy⟩ (by rw [abs_lt]; constructor <;> linarith)
        rw [abs_lt] at this; linarith)
      linarith) (pts P) (pts_pairwise P) (pts_sub hP) (meshLT_unif hab hn0 hmesh)
  rw [chainSum_mul, chainSum_telescope (fun t => -arccos t) (pts P) a b (pts_pairwise P)
    (mem_pts.mpr hP.left) (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)] at hlow
  have hle : polyLength s P ≤ sSup S := le_csSup hbdd ⟨P, hP, rfl⟩
  unfold polyLength at hle
  -- `Θ η²/24 ≤ ε`
  have hsmall : Θ * (η ^ 2 / 24) ≤ ε := by
    have : η ^ 2 ≤ η := by nlinarith
    have h3 : Θ * η ≤ 24 * ε := by
      rw [le_div_iff₀ (by positivity)] at hη2; nlinarith
    nlinarith
  simp only [Θ] at hsmall ⊢
  nlinarith

theorem arcLength_self (f : ℝ → ℝ) (a : ℝ) : arcLength f a a = 0 := by
  have hS : {ℓ | ∃ P, IsPartition P a a ∧ ℓ = polyLength f P} = {0} := by
    ext ℓ
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩
      have hPa : P = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hP.left, fun x hx => le_antisymm (hP.sub x hx).2 (hP.sub x hx).1⟩
      have : pts P = [a] := pts_eq_of (by simp) (by rw [hPa]; rfl)
      unfold polyLength; rw [this]; simp
    · rintro rfl
      refine ⟨{a}, ?_, ?_⟩
      · exact ⟨Finset.mem_singleton_self a, Finset.mem_singleton_self a, fun x hx => by
          rw [Finset.mem_singleton.mp hx]; exact ⟨le_rfl, le_rfl⟩⟩
      · have : pts ({a} : Finset ℝ) = [a] := pts_eq_of (by simp) rfl
        unfold polyLength; rw [this]; simp
  rw [arcLength, hS, csSup_singleton]

/-- `L(x)`, the length of the graph of `√(1 - t²)` on `[x, 1]`. -/
noncomputable def Llen (x : ℝ) : ℝ := arcLength s x 1

theorem Llen_eq {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : Llen x = arccos x := by
  rcases hx.2.lt_or_eq with h | h
  · rw [Llen, arcLength_s hx.1 h le_rfl, arccos_one, sub_zero]
  · rw [h, Llen, arcLength_self, arccos_one]

/-- Problem 28(a): `L(x) = ∫ₓ¹ 1/√(1 - t²) dt` (an improper integral: the limit of `∫ₓʸ` as
`y → 1⁻`), for `-1 < x < 1`. -/
theorem problem28_a {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ApproachesBelow (fun y => integral (fun t => 1 / √(1 - t ^ 2)) x y) 1 (Llen x) := by
  rw [Llen_eq ⟨hx.1.le, hx.2.le⟩, approachesBelow_iff_tendsto]
  have hlim : Tendsto (fun y => arcsin y - arcsin x) (𝓝[<] 1) (𝓝 (arccos x)) := by
    have := ((continuous_arcsin.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))).sub_const (arcsin x)
    rwa [arcsin_one, ← arccos_eq_pi_div_two_sub_arcsin] at this
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
  have hsub : ∀ t ∈ Icc x y, t ∈ Ioo (-1:ℝ) 1 := fun t ht =>
    ⟨by linarith [hx.1, ht.1], by linarith [hy.2, ht.2]⟩
  symm
  exact Chapter14.corollary hy.1 (fun t ht => Bridge.of_continuousAt (continuousAt_const.div
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
      (Real.sqrt_pos.mpr (by nlinarith [(hsub t ht).1, (hsub t ht).2])).ne'))
    (fun t ht => theorem3_arcsin (hsub t ht))

/-- Problem 28(b): `L'(x) = -1/√(1 - x²)` for `-1 < x < 1`. -/
theorem problem28_b {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAtPoint Llen x (-1 / √(1 - x ^ 2)) := by
  set δ := min (x + 1) (1 - x)
  have hδ : 0 < δ := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  refine Chapter09.problem21_b hδ (fun y hy => ?_) (theorem3_arccos hx)
  rw [abs_lt] at hy
  have := min_le_left (x + 1) (1 - x); have := min_le_right (x + 1) (1 - x)
  exact (Llen_eq ⟨by linarith, by linarith⟩).symm

open Classical in
/-- Problem 28(c)'s `cos`: for `0 ≤ x ≤ π`, the `y ∈ [-1, 1]` with `L(y) = x`. -/
noncomputable def cosL (x : ℝ) : ℝ := if h : ∃ y ∈ Icc (-1:ℝ) 1, Llen y = x then h.choose else 0

/-- Problem 28(c)'s `sin`: `√(1 - cos²)`. -/
noncomputable def sinL (x : ℝ) : ℝ := √(1 - cosL x ^ 2)

theorem cosL_eq {x : ℝ} (hx : x ∈ Icc 0 π) : cosL x = cos x := by
  have hex : ∃ y ∈ Icc (-1:ℝ) 1, Llen y = x :=
    ⟨cos x, ⟨neg_one_le_cos x, cos_le_one x⟩, by rw [Llen_eq ⟨neg_one_le_cos x, cos_le_one x⟩,
      arccos_cos hx.1 hx.2]⟩
  rw [cosL, dif_pos hex]
  obtain ⟨hmem, hL⟩ := hex.choose_spec
  rw [Llen_eq hmem] at hL
  have hc := cos_arccos hmem.1 hmem.2
  rw [hL] at hc
  exact hc.symm

theorem sinL_eq {x : ℝ} (hx : x ∈ Icc 0 π) : sinL x = sin x := by
  rw [sinL, cosL_eq hx, ← sin_sq, Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]

/-- Problem 28(c): with `π = L(-1)`, `L(cos x) = x` and `sin = √(1 - cos²)`, we have
`cos' = -sin` and `sin' = cos` on `(0, π)`. -/
theorem problem28_c :
    Llen (-1) = π ∧ (∀ x ∈ Icc 0 (Llen (-1)), cosL x ∈ Icc (-1:ℝ) 1 ∧ Llen (cosL x) = x) ∧
    ∀ x ∈ Ioo 0 (Llen (-1)), HasDerivAtPoint cosL x (-sinL x) ∧ HasDerivAtPoint sinL x (cosL x) := by
  have hL : Llen (-1) = π := by rw [Llen_eq ⟨le_rfl, by norm_num⟩, arccos_neg_one]
  refine ⟨hL, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hL] at hx
    rw [cosL_eq hx, Llen_eq ⟨neg_one_le_cos x, cos_le_one x⟩, arccos_cos hx.1 hx.2]
    exact ⟨⟨neg_one_le_cos x, cos_le_one x⟩, rfl⟩
  · rw [hL] at hx
    set δ := min x (π - x)
    have hδ : 0 < δ := lt_min hx.1 (by linarith [hx.2])
    have hnear : ∀ y, |y - x| < δ → y ∈ Icc 0 π := fun y hy => by
      rw [abs_lt] at hy
      have := min_le_left x (π - x); have := min_le_right x (π - x)
      exact ⟨by linarith, by linarith⟩
    have hxI : x ∈ Icc 0 π := ⟨hx.1.le, hx.2.le⟩
    rw [sinL_eq hxI, cosL_eq hxI]
    exact ⟨Chapter09.problem21_b hδ (fun y hy => (cosL_eq (hnear y hy)).symm) (Bridge.hasDeriv_cos x),
      Chapter09.problem21_b hδ (fun y hy => (sinL_eq (hnear y hy)).symm) (Bridge.hasDeriv_sin x)⟩

end Chapter15
end Spivak
