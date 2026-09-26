/-
# Spivak, *Calculus*, Chapter 26: Complex Functions

We work with complex-valued functions on Mathlib's `ℂ`, which Chapter 25 identified with
Spivak's own complex numbers `ℂₛ` through the norm-preserving ring isomorphism
`Chapter25.SpivakComplex.toC`; the link is recorded explicitly (`sLim_iff`, `fta_spivak`).

* **Definitions** (ε–δ, with the complex absolute value): `Lim f a l` (`lim_{z→a} f(z) = l`,
  for functions between normed groups, so it covers functions `ℂ → ℂ`, `ℂ → ℝ`, `ℝ → ℂ`
  and agrees with Chapter 5 on `ℝ → ℝ`), `ContAt`, `ContOn` (continuity on a domain), and the
  complex derivative `CHasDeriv f a d`.  Bridges to Mathlib's filters are proved.
* The limit rules (`lim c = c`, `lim z = a`, sums, products, reciprocals) with Spivak's
  Chapter 5 inequalities; **Theorem 1** (limits via real and imaginary parts); the limits of
  `Re`, `Im`, `z̄`, `|z|`, `e^y sin x + i x³ cos y`; continuity of polynomials.
* The argument function `θ` (values in `[0, 2π)`), its discontinuity at every nonnegative
  real, the variant `θ'` (values in `[π/2, 5π/2)`) discontinuous at every `ai`, `a ≥ 0`; the
  square-root function `√|z| (cos θ/2 + i sin θ/2)`; the impossibility of a continuous
  square root (indeed of a continuous `n`-th root, `n ≥ 2`) on the unit circle, with
  Spivak's `(∗)`; hence every choice of argument function is discontinuous somewhere.
* Closed rectangles `[a, b] × [c, d]`: the Bolzano–Weierstrass theorem, boundedness of
  continuous functions and the maximum/minimum theorem (proved along the lines of
  Problem 5), and "attaining the minimum modulus".
* **Theorem 2 (the Fundamental Theorem of Algebra)** with Spivak's proof: `|f(z)| ≥ |z|ⁿ/2`
  for `|z| ≥ M`, `|f|` attains a global minimum, and a nonzero minimum can be decreased
  using an `m`-th root from Theorem 25-2.
* Complex derivatives: constants, `z`, sums, products, `1/g`, the chain rule, `zⁿ`, and the
  non-differentiability of `z̄`.
-/
import SpivakCalculus.Chapter25Problems
import SpivakCalculus.Chapter22
import SpivakCalculus.Chapter11Problems
import SpivakCalculus.Bridge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter26

open Filter Topology

noncomputable section

/-! ## Limits and continuity -/

section Defs
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- **Definition.** `lim_{z→a} f(z) = l`: for every (real) `ε > 0` there is a (real) `δ > 0`
such that, for all `z`, if `0 < |z − a| < δ` then `|f(z) − l| < ε`.  (Stated for functions
between normed groups, so that it applies to complex functions, real-valued functions on `ℂ`
and complex-valued functions on `ℝ`.) -/
def Lim (f : E → F) (a : E) (l : F) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < δ → ‖f z - l‖ < ε

/-- **Definition.** `f` is continuous at `a` if `lim_{z→a} f(z) = f(a)`. -/
def ContAt (f : E → F) (a : E) : Prop := Lim f a (f a)

/-- **Definition.** `f` is continuous on its domain `S` (only points of `S` are considered). -/
def ContOn (f : E → F) (S : Set E) : Prop :=
  ∀ a ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S, ‖z - a‖ < δ → ‖f z - f a‖ < ε

theorem contAt_iff {f : E → F} {a : E} :
    ContAt f a ↔ ∀ ε > 0, ∃ δ > 0, ∀ z, ‖z - a‖ < δ → ‖f z - f a‖ < ε := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun z hz => ?_⟩
    by_cases hza : z = a
    · subst hza; simpa using hε
    · exact hd z (norm_pos_iff.mpr (sub_ne_zero.mpr hza)) hz
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun z _ hz => hd z hz⟩

/-- Bridge: Spivak's limit is Mathlib's limit along the punctured neighbourhood filter. -/
theorem lim_iff_tendsto {f : E → F} {a : E} {l : F} :
    Lim f a l ↔ Tendsto f (𝓝[≠] a) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [dist_eq_norm, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun {z} hz hzd => hd z (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hzd⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    exact ⟨δ, hδ, fun z hz hzd => hd (sub_ne_zero.mp (norm_pos_iff.mp hz)) hzd⟩

/-- Bridge: continuity at a point agrees with Mathlib's `ContinuousAt`. -/
theorem contAt_iff_continuousAt {f : E → F} {a : E} : ContAt f a ↔ ContinuousAt f a := by
  rw [contAt_iff, Metric.continuousAt_iff]
  simp only [dist_eq_norm]

/-- Bridge: continuity on a domain agrees with Mathlib's `ContinuousOn`. -/
theorem contOn_iff_continuousOn {f : E → F} {S : Set E} : ContOn f S ↔ ContinuousOn f S := by
  rw [Metric.continuousOn_iff]
  simp only [dist_eq_norm]
  rfl

theorem ContAt.continuousAt {f : E → F} {a : E} (h : ContAt f a) : ContinuousAt f a :=
  contAt_iff_continuousAt.mp h

theorem ContinuousAt.contAt' {f : E → F} {a : E} (h : ContinuousAt f a) : ContAt f a :=
  contAt_iff_continuousAt.mpr h

/-- On `ℝ → ℝ`, `Lim` is Spivak's Chapter 5 limit. -/
theorem lim_iff_approachesLimit {f : ℝ → ℝ} {a l : ℝ} :
    Lim f a l ↔ Chapter05.ApproachesLimit f a l := by
  simp only [Lim, Chapter05.ApproachesLimit, Real.norm_eq_abs]

/-- Continuity everywhere gives continuity on any domain. -/
theorem ContOn.of_contAt {f : E → F} {S : Set E} (h : ∀ a ∈ S, ContAt f a) : ContOn f S := by
  intro a ha ε hε
  obtain ⟨δ, hδ, hd⟩ := contAt_iff.mp (h a ha) ε hε
  exact ⟨δ, hδ, fun z _ hz => hd z hz⟩

theorem ContOn.mono {f : E → F} {S T : Set E} (h : ContOn f S) (hTS : T ⊆ S) : ContOn f T :=
  fun a ha ε hε => by
    obtain ⟨δ, hδ, hd⟩ := h a (hTS ha) ε hε
    exact ⟨δ, hδ, fun z hz => hd z (hTS hz)⟩

/-- `lim_{z→a} c = c`. -/
theorem lim_const (a : E) (c : F) : Lim (fun _ => c) a c :=
  fun ε hε => ⟨1, one_pos, fun z _ _ => by simpa using hε⟩

/-- `lim_{z→a} z = a`. -/
theorem lim_id (a : E) : Lim (fun z => z) a a :=
  fun ε hε => ⟨ε, hε, fun z _ hz => hz⟩

/-- Spivak's first Chapter 5 inequality, for any normed group: it only uses
`|z + w| ≤ |z| + |w|`. -/
theorem add_close {x x₀ y y₀ : F} {ε : ℝ} (hx : ‖x - x₀‖ < ε / 2) (hy : ‖y - y₀‖ < ε / 2) :
    ‖(x + y) - (x₀ + y₀)‖ < ε := by
  have : (x + y) - (x₀ + y₀) = (x - x₀) + (y - y₀) := by abel
  rw [this]
  calc ‖(x - x₀) + (y - y₀)‖ ≤ ‖x - x₀‖ + ‖y - y₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx hy
    _ = ε := by ring

/-- `lim [f(z) + g(z)] = lim f(z) + lim g(z)`. -/
theorem lim_add {f g : E → F} {a : E} {l m : F} (hf : Lim f a l) (hg : Lim g a m) :
    Lim (fun z => f z + g z) a (l + m) := by
  intro ε hε
  obtain ⟨δ₁, h₁, hd₁⟩ := hf (ε / 2) (by linarith)
  obtain ⟨δ₂, h₂, hd₂⟩ := hg (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun z hz hzd => ?_⟩
  exact add_close (hd₁ z hz (lt_of_lt_of_le hzd (min_le_left _ _)))
    (hd₂ z hz (lt_of_lt_of_le hzd (min_le_right _ _)))

theorem lim_neg {f : E → F} {a : E} {l : F} (hf : Lim f a l) : Lim (fun z => -f z) a (-l) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨δ, hδ, fun z hz hzd => ?_⟩
  rw [show -f z - -l = -(f z - l) by abel, norm_neg]; exact hd z hz hzd

theorem lim_sub {f g : E → F} {a : E} {l m : F} (hf : Lim f a l) (hg : Lim g a m) :
    Lim (fun z => f z - g z) a (l - m) := by
  simpa [sub_eq_add_neg] using lim_add hf (lim_neg hg)

/-- Limits are unique (the deleted neighbourhoods are nonempty when `E` is `ℝ` or `ℂ`). -/
theorem lim_unique {f : E → F} {a : E} {l m : F} (hne : ∀ δ > 0, ∃ z, 0 < ‖z - a‖ ∧ ‖z - a‖ < δ)
    (hl : Lim f a l) (hm : Lim f a m) : l = m := by
  by_contra hlm
  have hpos : 0 < ‖l - m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hlm)
  obtain ⟨δ₁, h₁, hd₁⟩ := hl (‖l - m‖ / 2) (by linarith)
  obtain ⟨δ₂, h₂, hd₂⟩ := hm (‖l - m‖ / 2) (by linarith)
  obtain ⟨z, hz, hzd⟩ := hne (min δ₁ δ₂) (lt_min h₁ h₂)
  have a1 := hd₁ z hz (lt_of_lt_of_le hzd (min_le_left _ _))
  have a2 := hd₂ z hz (lt_of_lt_of_le hzd (min_le_right _ _))
  have : ‖l - m‖ ≤ ‖f z - l‖ + ‖f z - m‖ := by
    calc ‖l - m‖ = ‖(f z - m) - (f z - l)‖ := by congr 1; abel
      _ ≤ ‖f z - m‖ + ‖f z - l‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  linarith

/-- If `f` and `g` agree on a deleted neighbourhood of `a`, they have the same limits. -/
theorem lim_congr {f g : E → F} {a : E} {l : F} {η : ℝ} (hη : 0 < η)
    (h : ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < η → f z = g z) (hf : Lim f a l) : Lim g a l := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨min δ η, lt_min hδ hη, fun z hz hzd => ?_⟩
  rw [← h z hz (lt_of_lt_of_le hzd (min_le_right _ _))]
  exact hd z hz (lt_of_lt_of_le hzd (min_le_left _ _))

/-- Composition with a function continuous at the limit. -/
theorem lim_comp {g : E → F} {h : F → G} {a : E} {b : F} (hg : Lim g a b) (hh : ContAt h b) :
    Lim (fun z => h (g z)) a (h b) := by
  intro ε hε
  obtain ⟨η, hη, hd⟩ := contAt_iff.mp hh ε hε
  obtain ⟨δ, hδ, hd'⟩ := hg η hη
  exact ⟨δ, hδ, fun z hz hzd => hd (g z) (hd' z hz hzd)⟩

theorem ContAt.comp' {g : E → F} {h : F → G} {a : E} (hg : ContAt g a) (hh : ContAt h (g a)) :
    ContAt (fun z => h (g z)) a :=
  lim_comp hg hh

theorem contAt_const (a : E) (c : F) : ContAt (fun _ => c) a := lim_const a c
theorem contAt_id (a : E) : ContAt (fun z => z) a := lim_id a

theorem ContAt.add' {f g : E → F} {a : E} (hf : ContAt f a) (hg : ContAt g a) :
    ContAt (fun z => f z + g z) a := lim_add hf hg

theorem ContAt.sub' {f g : E → F} {a : E} (hf : ContAt f a) (hg : ContAt g a) :
    ContAt (fun z => f z - g z) a := lim_sub hf hg

end Defs

section Field
variable {E K : Type*} [NormedAddCommGroup E] [NormedField K]

/-- Spivak's second Chapter 5 inequality (in any normed field, e.g. `ℂ`):
if `|x − x₀| < min(1, ε/(2(|y₀| + 1)))` and `|y − y₀| < ε/(2(|x₀| + 1))`, then
`|xy − x₀y₀| < ε`. -/
theorem mul_close {x x₀ y y₀ : K} {ε : ℝ} (hε : 0 < ε)
    (hx : ‖x - x₀‖ < min 1 (ε / (2 * (‖y₀‖ + 1)))) (hy : ‖y - y₀‖ < ε / (2 * (‖x₀‖ + 1))) :
    ‖x * y - x₀ * y₀‖ < ε := by
  have hx1 : ‖x - x₀‖ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : ‖x - x₀‖ < ε / (2 * (‖y₀‖ + 1)) := lt_of_lt_of_le hx (min_le_right _ _)
  have hxn : ‖x‖ < 1 + ‖x₀‖ := by
    have := norm_le_insert' x x₀
    have : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have e : x * y - x₀ * y₀ = x * (y - y₀) + y₀ * (x - x₀) := by ring
  have hy0 : 0 ≤ ‖y₀‖ := norm_nonneg _
  have hx0 : 0 ≤ ‖x₀‖ := norm_nonneg _
  have t1 : ‖x‖ * ‖y - y₀‖ ≤ (1 + ‖x₀‖) * (ε / (2 * (‖x₀‖ + 1))) :=
    mul_le_mul hxn.le hy.le (norm_nonneg _) (by linarith)
  have t1' : (1 + ‖x₀‖) * (ε / (2 * (‖x₀‖ + 1))) = ε / 2 := by field_simp; ring
  have t2 : ‖y₀‖ * ‖x - x₀‖ ≤ ‖y₀‖ * (ε / (2 * (‖y₀‖ + 1))) :=
    mul_le_mul_of_nonneg_left hx2.le hy0
  have t2' : ‖y₀‖ * (ε / (2 * (‖y₀‖ + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have t0 : ‖x‖ * ‖y - y₀‖ < ε / 2 ∨ ‖x‖ * ‖y - y₀‖ ≤ ε / 2 := Or.inr (t1'.symm ▸ t1)
  calc ‖x * y - x₀ * y₀‖ = ‖x * (y - y₀) + y₀ * (x - x₀)‖ := by rw [e]
    _ ≤ ‖x * (y - y₀)‖ + ‖y₀ * (x - x₀)‖ := norm_add_le _ _
    _ = ‖x‖ * ‖y - y₀‖ + ‖y₀‖ * ‖x - x₀‖ := by rw [norm_mul, norm_mul]
    _ < ε / 2 + ε / 2 := by
        rcases t0 with h | h <;> linarith
    _ = ε := by ring

/-- `lim f(z) · g(z) = lim f(z) · lim g(z)`. -/
theorem lim_mul {f g : E → K} {a : E} {l m : K} (hf : Lim f a l) (hg : Lim g a m) :
    Lim (fun z => f z * g z) a (l * m) := by
  intro ε hε
  obtain ⟨δ₁, h₁, hd₁⟩ := hf (min 1 (ε / (2 * (‖m‖ + 1)))) (lt_min one_pos (by positivity))
  obtain ⟨δ₂, h₂, hd₂⟩ := hg (ε / (2 * (‖l‖ + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun z hz hzd => ?_⟩
  exact mul_close hε (hd₁ z hz (lt_of_lt_of_le hzd (min_le_left _ _)))
    (hd₂ z hz (lt_of_lt_of_le hzd (min_le_right _ _)))

/-- Spivak's third Chapter 5 inequality: if `y₀ ≠ 0` and
`|y − y₀| < min(|y₀|/2, ε|y₀|²/2)`, then `y ≠ 0` and `|1/y − 1/y₀| < ε`. -/
theorem inv_close {y y₀ : K} {ε : ℝ} (hε : 0 < ε) (hy₀ : y₀ ≠ 0)
    (hy : ‖y - y₀‖ < min (‖y₀‖ / 2) (ε * ‖y₀‖ ^ 2 / 2)) : y ≠ 0 ∧ ‖1 / y - 1 / y₀‖ < ε := by
  have hn : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  have h1 : ‖y - y₀‖ < ‖y₀‖ / 2 := lt_of_lt_of_le hy (min_le_left _ _)
  have h2 : ‖y - y₀‖ < ε * ‖y₀‖ ^ 2 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyn : ‖y₀‖ / 2 < ‖y‖ := by
    have : ‖y₀‖ ≤ ‖y₀ - y‖ + ‖y‖ := by
      calc ‖y₀‖ = ‖(y₀ - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev] at this; linarith
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hyn; linarith
  refine ⟨hy0, ?_⟩
  have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have e : 1 / y - 1 / y₀ = (y₀ - y) / (y * y₀) := by field_simp
  rw [e, norm_div, norm_mul, norm_sub_rev, div_lt_iff₀ (by positivity)]
  have : ε * (‖y₀‖ / 2 * ‖y₀‖) ≤ ε * (‖y‖ * ‖y₀‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyn.le hn.le) hε.le
  nlinarith

/-- `lim 1/g(z) = 1/lim g(z)` if `lim g(z) ≠ 0`. -/
theorem lim_inv {g : E → K} {a : E} {m : K} (hg : Lim g a m) (hm : m ≠ 0) :
    Lim (fun z => 1 / g z) a (1 / m) := by
  intro ε hε
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  obtain ⟨δ, hδ, hd⟩ := hg (min (‖m‖ / 2) (ε * ‖m‖ ^ 2 / 2)) (lt_min (by linarith) (by positivity))
  exact ⟨δ, hδ, fun z hz hzd => (inv_close hε hm (hd z hz hzd)).2⟩

theorem lim_div {f g : E → K} {a : E} {l m : K} (hf : Lim f a l) (hg : Lim g a m) (hm : m ≠ 0) :
    Lim (fun z => f z / g z) a (l / m) := by
  have := lim_mul hf (lim_inv hg hm)
  simpa [div_eq_mul_inv] using this

theorem lim_const_mul (c : K) {f : E → K} {a : E} {l : K} (hf : Lim f a l) :
    Lim (fun z => c * f z) a (c * l) := lim_mul (lim_const a c) hf

theorem lim_pow {f : E → K} {a : E} {l : K} (hf : Lim f a l) (n : ℕ) :
    Lim (fun z => f z ^ n) a (l ^ n) := by
  induction n with
  | zero => simpa using lim_const a (1 : K)
  | succ n ih => simpa [pow_succ] using lim_mul ih hf

theorem lim_sum {ι : Type*} (s : Finset ι) {f : ι → E → K} {a : E} {l : ι → K}
    (h : ∀ i ∈ s, Lim (f i) a (l i)) : Lim (fun z => ∑ i ∈ s, f i z) a (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lim_const a (0 : K)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact lim_add (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ContAt.mul' {f g : E → K} {a : E} (hf : ContAt f a) (hg : ContAt g a) :
    ContAt (fun z => f z * g z) a := lim_mul hf hg

theorem ContAt.pow' {f : E → K} {a : E} (hf : ContAt f a) (n : ℕ) :
    ContAt (fun z => f z ^ n) a := lim_pow hf n

end Field

/-! ## Theorem 1 and its consequences -/

section Thm1
variable {E : Type*} [NormedAddCommGroup E]

theorem norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- **Theorem 1.** Let `f(z) = u(z) + i v(z)` with `u, v` real-valued and `l = α + iβ`.  Then
`lim_{z→a} f(z) = l` iff `lim u(z) = α` and `lim v(z) = β`. -/
theorem theorem1 {f : E → ℂ} {u v : E → ℝ} (hf : ∀ z, f z = u z + v z * Complex.I) {a : E}
    {α β : ℝ} : Lim f a (α + β * Complex.I) ↔ Lim u a α ∧ Lim v a β := by
  have key : ∀ z, f z - (α + β * Complex.I) = ((u z - α : ℝ) : ℂ) + ((v z - β : ℝ) : ℂ) * Complex.I := by
    intro z; rw [hf z]; push_cast; ring
  have hre : ∀ z, (f z - (α + β * Complex.I)).re = u z - α := by
    intro z; rw [key z]; simp
  have him : ∀ z, (f z - (α + β * Complex.I)).im = v z - β := by
    intro z; rw [key z]; simp
  constructor
  · intro h
    -- `[u(z) − α]² + [v(z) − β]² < ε²`, so each square is `< ε²`
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, hd⟩ := h ε hε
      refine ⟨δ, hδ, fun z hz hzd => ?_⟩
      have h1 := hd z hz hzd
      have h2 : ‖f z - (α + β * Complex.I)‖ ^ 2 < ε ^ 2 := by
        exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
      rw [norm_sq_re_im, hre, him] at h2
      rw [Real.norm_eq_abs]
      exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (v z - β)]) hε.le
    · intro ε hε
      obtain ⟨δ, hδ, hd⟩ := h ε hε
      refine ⟨δ, hδ, fun z hz hzd => ?_⟩
      have h1 := hd z hz hzd
      have h2 : ‖f z - (α + β * Complex.I)‖ ^ 2 < ε ^ 2 := by
        exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
      rw [norm_sq_re_im, hre, him] at h2
      rw [Real.norm_eq_abs]
      exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (u z - α)]) hε.le
  · rintro ⟨hu, hv⟩ ε hε
    obtain ⟨δ₁, h₁, hd₁⟩ := hu (ε / 2) (by linarith)
    obtain ⟨δ₂, h₂, hd₂⟩ := hv (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun z hz hzd => ?_⟩
    have a1 := hd₁ z hz (lt_of_lt_of_le hzd (min_le_left _ _))
    have a2 := hd₂ z hz (lt_of_lt_of_le hzd (min_le_right _ _))
    rw [key z]
    calc ‖((u z - α : ℝ) : ℂ) + ((v z - β : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((u z - α : ℝ) : ℂ)‖ + ‖((v z - β : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = ‖u z - α‖ + ‖Complex.I‖ * ‖v z - β‖ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, mul_comm]
      _ < ε / 2 + 1 * (ε / 2) := by rw [Complex.norm_I]; linarith
      _ = ε := by ring

/-- Theorem 1 in the form `lim f = l ⟺ lim Re f = Re l ∧ lim Im f = Im l`. -/
theorem theorem1' {f : E → ℂ} {a : E} {l : ℂ} :
    Lim f a l ↔ Lim (fun z => (f z).re) a l.re ∧ Lim (fun z => (f z).im) a l.im := by
  have := theorem1 (f := f) (u := fun z => (f z).re) (v := fun z => (f z).im)
    (fun z => (Complex.re_add_im (f z)).symm) (a := a) (α := l.re) (β := l.im)
  rwa [Complex.re_add_im] at this

theorem ContAt.re' {f : E → ℂ} {a : E} (h : ContAt f a) : ContAt (fun z => (f z).re) a :=
  (theorem1'.mp h).1

theorem ContAt.im' {f : E → ℂ} {a : E} (h : ContAt f a) : ContAt (fun z => (f z).im) a :=
  (theorem1'.mp h).2

/-- A complex function is continuous iff its real and imaginary parts are. -/
theorem contAt_iff_re_im {f : E → ℂ} {a : E} :
    ContAt f a ↔ ContAt (fun z => (f z).re) a ∧ ContAt (fun z => (f z).im) a := theorem1'

end Thm1

/-- `lim_{z→a} Re(z) = Re(a)` (Theorem 1 applied to `lim z = a`). -/
theorem lim_re (a : ℂ) : Lim (fun z : ℂ => z.re) a a.re := (theorem1'.mp (lim_id a)).1

/-- `lim_{z→a} Im(z) = Im(a)`. -/
theorem lim_im (a : ℂ) : Lim (fun z : ℂ => z.im) a a.im := (theorem1'.mp (lim_id a)).2

/-- Real functions continuous in Mathlib's sense are continuous in Spivak's sense. -/
theorem contAt_real {g : ℝ → ℝ} {b : ℝ} (h : ContinuousAt g b) : ContAt g b :=
  contAt_iff_continuousAt.mpr h

/-- `lim_{z→a} sin(Re z) = sin(Re a)`, using the continuity of `sin`. -/
theorem lim_sin_re (a : ℂ) : Lim (fun z : ℂ => Real.sin z.re) a (Real.sin a.re) :=
  lim_comp (lim_re a) (contAt_real Real.continuous_sin.continuousAt)

/-- `lim_{z→a} z̄ = ā`. -/
theorem lim_conj (a : ℂ) : Lim (fun z : ℂ => (starRingEnd ℂ) z) a ((starRingEnd ℂ) a) := by
  have h := (theorem1 (f := fun z : ℂ => (starRingEnd ℂ) z) (u := fun z => z.re)
    (v := fun z => -z.im) (fun z => by apply Complex.ext <;> simp) (a := a) (α := a.re)
    (β := -a.im)).mpr ⟨lim_re a, lim_neg (lim_im a)⟩
  have e : ((a.re : ℂ) + ((-a.im : ℝ) : ℂ) * Complex.I) = (starRingEnd ℂ) a := by
    apply Complex.ext <;> simp
  rwa [e] at h

/-- `lim_{z→a} |z| = |a|`, since `|z| = √(Re(z)² + Im(z)²)`. -/
theorem lim_norm (a : ℂ) : Lim (fun z : ℂ => ‖z‖) a ‖a‖ := by
  have h1 : Lim (fun z : ℂ => z.re ^ 2 + z.im ^ 2) a (a.re ^ 2 + a.im ^ 2) :=
    lim_add (lim_pow (lim_re a) 2) (lim_pow (lim_im a) 2)
  have h2 := lim_comp h1 (contAt_real (b := a.re ^ 2 + a.im ^ 2)
    Real.continuous_sqrt.continuousAt)
  have e : ∀ w : ℂ, ‖w‖ = √(w.re ^ 2 + w.im ^ 2) := fun w => by
    rw [← norm_sq_re_im, Real.sqrt_sq (norm_nonneg _)]
  simp only [← e] at h2
  exact h2

/-- The text's example: `lim_{(x+iy)→a+bi} e^y sin x + i x³ cos y = e^b sin a + i a³ cos b`. -/
def exampleFn (z : ℂ) : ℂ :=
  ((Real.exp z.im * Real.sin z.re : ℝ) : ℂ) + ((z.re ^ 3 * Real.cos z.im : ℝ) : ℂ) * Complex.I

theorem lim_exampleFn (a b : ℝ) :
    Lim exampleFn (a + b * Complex.I)
      ((Real.exp b * Real.sin a : ℝ) + (a ^ 3 * Real.cos b : ℝ) * Complex.I) := by
  set w : ℂ := a + b * Complex.I
  have hwr : w.re = a := by simp [w]
  have hwi : w.im = b := by simp [w]
  refine (theorem1 (u := fun z : ℂ => Real.exp z.im * Real.sin z.re)
    (v := fun z : ℂ => z.re ^ 3 * Real.cos z.im) (fun z => rfl)).mpr ⟨?_, ?_⟩
  · have := lim_mul (lim_comp (lim_im w) (contAt_real Real.continuous_exp.continuousAt))
      (lim_comp (lim_re w) (contAt_real Real.continuous_sin.continuousAt))
    rwa [hwr, hwi] at this
  · have := lim_mul (lim_pow (lim_re w) 3)
      (lim_comp (lim_im w) (contAt_real Real.continuous_cos.continuousAt))
    rwa [hwr, hwi] at this

/-! ### Continuous functions -/

theorem contAt_re (a : ℂ) : ContAt (fun z : ℂ => z.re) a := lim_re a
theorem contAt_im (a : ℂ) : ContAt (fun z : ℂ => z.im) a := lim_im a
/-- `f(z) = z̄` is continuous. -/
theorem contAt_conj (a : ℂ) : ContAt (fun z : ℂ => (starRingEnd ℂ) z) a := lim_conj a
/-- `f(z) = |z|` is continuous. -/
theorem contAt_norm (a : ℂ) : ContAt (fun z : ℂ => ‖z‖) a := lim_norm a
/-- `f(x + iy) = e^y sin x + i x³ cos y` is continuous. -/
theorem contAt_exampleFn (a : ℂ) : ContAt exampleFn a := by
  have := lim_exampleFn a.re a.im
  rw [Complex.re_add_im] at this
  exact this

/-- Polynomial functions `f(z) = aₙzⁿ + ⋯ + a₀` are continuous. -/
theorem contAt_poly (c : ℕ → ℂ) (n : ℕ) (a : ℂ) :
    ContAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), c k * z ^ k) a :=
  lim_sum _ fun k _ => lim_const_mul (c k) (lim_pow (lim_id a) k)

/-- The monic polynomial `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀` is continuous. -/
theorem contAt_monic (n : ℕ) (c : ℕ → ℂ) (a : ℂ) :
    ContAt (fun z : ℂ => z ^ n + ∑ k ∈ Finset.range n, c k * z ^ k) a :=
  lim_add (lim_pow (lim_id a) n) (lim_sum _ fun k _ => lim_const_mul (c k) (lim_pow (lim_id a) k))

/-! ### The link with Spivak's `ℂₛ` -/

open Chapter25 in
/-- The limit notion on Spivak's own complex numbers `ℂₛ` (Chapter 25). -/
def SLim (f : ℂₛ → ℂₛ) (a l : ℂₛ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < δ → ‖f z - l‖ < ε

open Chapter25 Chapter25.SpivakComplex in
theorem toC_dist (z w : ℂₛ) : ‖toC z - toC w‖ = ‖z - w‖ := by
  rw [← map_sub, toC_norm]

open Chapter25 Chapter25.SpivakComplex in
/-- The link: a limit on `ℂₛ` is the same as the limit of the transported function on `ℂ`
(`toC : ℂₛ ≃+* ℂ` preserves absolute values). -/
theorem sLim_iff (f : ℂₛ → ℂₛ) (a l : ℂₛ) :
    SLim f a l ↔ Lim (fun z => toC (f (toC.symm z))) (toC a) (toC l) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun z hz hzd => ?_⟩
    have e : z = toC (toC.symm z) := (toC.apply_symm_apply z).symm
    rw [e, toC_dist] at hz hzd
    rw [toC_dist]; exact hd _ hz hzd
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun z hz hzd => ?_⟩
    rw [← toC_dist] at hz hzd ⊢
    have := hd (toC z) hz hzd
    simp only [RingEquiv.symm_apply_apply] at this
    exact this

/-! ## Complex derivatives -/

/-- **Definition.** `f` is differentiable at `a` with `f'(a) = d` if
`lim_{z→0} (f(a + z) − f(a))/z = d`. -/
def CHasDeriv (f : ℂ → ℂ) (a d : ℂ) : Prop := Lim (fun z => (f (a + z) - f a) / z) 0 d

def CDifferentiableAt (f : ℂ → ℂ) (a : ℂ) : Prop := ∃ d, CHasDeriv f a d

/-- Bridge: Spivak's complex derivative is Mathlib's `HasDerivAt`. -/
theorem cHasDeriv_iff {f : ℂ → ℂ} {a d : ℂ} : CHasDeriv f a d ↔ HasDerivAt f d a := by
  rw [hasDerivAt_iff_tendsto_slope_zero, CHasDeriv, lim_iff_tendsto]
  simp only [smul_eq_mul, div_eq_inv_mul]

/-- The deleted neighbourhoods of a complex number are nonempty. -/
theorem exists_near (a : ℂ) : ∀ δ > 0, ∃ z : ℂ, 0 < ‖z - a‖ ∧ ‖z - a‖ < δ := by
  intro δ hδ
  refine ⟨a + ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩ <;>
    simp [Complex.norm_real, abs_of_pos hδ] <;> linarith

theorem cHasDeriv_unique {f : ℂ → ℂ} {a d₁ d₂ : ℂ} (h₁ : CHasDeriv f a d₁)
    (h₂ : CHasDeriv f a d₂) : d₁ = d₂ :=
  lim_unique (exists_near 0) h₁ h₂

/-- `lim_{h→0} f(a + h) = f(a)` when `f` is differentiable at `a`. -/
theorem lim_shift_of_deriv {f : ℂ → ℂ} {a d : ℂ} (h : CHasDeriv f a d) :
    Lim (fun z => f (a + z)) 0 (f a) := by
  have h1 : Lim (fun z => (f (a + z) - f a) / z * z + f a) 0 (d * 0 + f a) :=
    lim_add (lim_mul h (lim_id 0)) (lim_const 0 (f a))
  rw [mul_zero, zero_add] at h1
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h1 ε hε
  refine ⟨δ, hδ, fun z hz hzd => ?_⟩
  have hz0 : z ≠ 0 := by rw [sub_zero] at hz; exact norm_pos_iff.mp hz
  have := hd z hz hzd
  simp only at this ⊢
  rwa [div_mul_cancel₀ _ hz0, sub_add_cancel] at this

/-- A function differentiable at `a` is continuous at `a` (Problem 8). -/
theorem contAt_of_hasDeriv {f : ℂ → ℂ} {a d : ℂ} (h : CHasDeriv f a d) : ContAt f a := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := lim_shift_of_deriv h ε hε
  refine ⟨δ, hδ, fun z hz hzd => ?_⟩
  have := hd (z - a) (by rwa [sub_zero]) (by rwa [sub_zero])
  simp only at this
  rwa [add_sub_cancel] at this

/-- `f'(a) = 0` if `f(z) = c`. -/
theorem cHasDeriv_const (c a : ℂ) : CHasDeriv (fun _ => c) a 0 := by
  simpa [CHasDeriv] using lim_const (0 : ℂ) (0 : ℂ)

/-- `f'(a) = 1` if `f(z) = z`. -/
theorem cHasDeriv_id (a : ℂ) : CHasDeriv (fun z => z) a 1 := by
  refine lim_congr one_pos (fun z hz _ => ?_) (lim_const 0 (1 : ℂ))
  have hz0 : z ≠ 0 := by rw [sub_zero] at hz; exact norm_pos_iff.mp hz
  simp [hz0]

/-- `(f + g)'(a) = f'(a) + g'(a)`. -/
theorem cHasDeriv_add {f g : ℂ → ℂ} {a d e : ℂ} (hf : CHasDeriv f a d) (hg : CHasDeriv g a e) :
    CHasDeriv (fun z => f z + g z) a (d + e) := by
  have := lim_add hf hg
  unfold CHasDeriv
  convert this using 2 with z
  ring

theorem cHasDeriv_neg {f : ℂ → ℂ} {a d : ℂ} (hf : CHasDeriv f a d) :
    CHasDeriv (fun z => -f z) a (-d) := by
  have := lim_neg hf
  unfold CHasDeriv
  convert this using 2 with z
  ring

theorem cHasDeriv_sub {f g : ℂ → ℂ} {a d e : ℂ} (hf : CHasDeriv f a d) (hg : CHasDeriv g a e) :
    CHasDeriv (fun z => f z - g z) a (d - e) := by
  simpa [sub_eq_add_neg] using cHasDeriv_add hf (cHasDeriv_neg hg)

/-- `(f · g)'(a) = f'(a) g(a) + f(a) g'(a)`. -/
theorem cHasDeriv_mul {f g : ℂ → ℂ} {a d e : ℂ} (hf : CHasDeriv f a d) (hg : CHasDeriv g a e) :
    CHasDeriv (fun z => f z * g z) a (d * g a + f a * e) := by
  have := lim_add (lim_mul (lim_shift_of_deriv hf) hg) (lim_mul (lim_const 0 (g a)) hf)
  have hfun : (fun z => (f (a + z) * g (a + z) - f a * g a) / z) =
      fun z => f (a + z) * ((g (a + z) - g a) / z) + g a * ((f (a + z) - f a) / z) := by
    funext z; ring
  unfold CHasDeriv
  rw [hfun, show d * g a + f a * e = f a * e + g a * d by ring]
  exact this

theorem cHasDeriv_const_mul (c : ℂ) {f : ℂ → ℂ} {a d : ℂ} (hf : CHasDeriv f a d) :
    CHasDeriv (fun z => c * f z) a (c * d) := by
  simpa using cHasDeriv_mul (cHasDeriv_const c a) hf

/-- `(1/g)'(a) = −g'(a)/[g(a)]²` if `g(a) ≠ 0`. -/
theorem cHasDeriv_inv {g : ℂ → ℂ} {a e : ℂ} (hg : CHasDeriv g a e) (ha : g a ≠ 0) :
    CHasDeriv (fun z => 1 / g z) a (-e / g a ^ 2) := by
  have hc := lim_shift_of_deriv hg
  obtain ⟨η, hη, hnear⟩ := hc ‖g a‖ (norm_pos_iff.mpr ha)
  have hl := lim_mul (lim_neg hg) (lim_inv (lim_mul (lim_const 0 (g a)) hc) (mul_ne_zero ha ha))
  have e1 : -e * (1 / (g a * g a)) = -e / g a ^ 2 := by ring
  rw [e1] at hl
  refine lim_congr hη (fun z hz hzd => ?_) hl
  have hz0 : z ≠ 0 := by rw [sub_zero] at hz; exact norm_pos_iff.mp hz
  have hgz : g (a + z) ≠ 0 := by
    intro h0
    have := hnear z hz hzd
    simp only at this
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  field_simp
  ring

/-- The quotient rule. -/
theorem cHasDeriv_div {f g : ℂ → ℂ} {a d e : ℂ} (hf : CHasDeriv f a d) (hg : CHasDeriv g a e)
    (ha : g a ≠ 0) : CHasDeriv (fun z => f z / g z) a ((d * g a - f a * e) / g a ^ 2) := by
  have := cHasDeriv_mul hf (cHasDeriv_inv hg ha)
  simp only [mul_one_div] at this
  convert this using 1
  field_simp
  ring

/-- **The chain rule** `(f ∘ g)'(a) = f'(g(a)) · g'(a)`, with Spivak's auxiliary function `φ`. -/
theorem cHasDeriv_comp {f g : ℂ → ℂ} {a d e : ℂ} (hf : CHasDeriv f (g a) d)
    (hg : CHasDeriv g a e) : CHasDeriv (fun z => f (g z)) a (d * e) := by
  classical
  -- `φ(h) = [f(g(a+h)) − f(g(a))]/[g(a+h) − g(a)]` if `g(a+h) ≠ g(a)`, and `f'(g(a))` otherwise
  let φ : ℂ → ℂ := fun h =>
    if g (a + h) - g a = 0 then d else (f (g (a + h)) - f (g a)) / (g (a + h) - g a)
  have hφ : Lim φ 0 d := by
    intro ε hε
    obtain ⟨δ', hδ', hd'⟩ := hf ε hε
    obtain ⟨δ, hδ, hd⟩ := lim_shift_of_deriv hg δ' hδ'
    refine ⟨δ, hδ, fun z hz hzd => ?_⟩
    simp only [φ]
    split_ifs with h0
    · simpa using hε
    · have := hd' (g (a + z) - g a) (by rwa [sub_zero, norm_pos_iff]) (by
        rw [sub_zero]; exact hd z hz hzd)
      simp only at this
      rwa [add_sub_cancel] at this
  have := lim_mul hφ hg
  unfold CHasDeriv
  refine lim_congr one_pos (fun z hz _ => ?_) this
  have hz0 : z ≠ 0 := by rw [sub_zero] at hz; exact norm_pos_iff.mp hz
  simp only [φ]
  split_ifs with h0
  · simp [sub_eq_zero.mp h0]
  · field_simp

/-- If `f(z) = zⁿ`, then `f'(z) = n zⁿ⁻¹`. -/
theorem cHasDeriv_pow (n : ℕ) (a : ℂ) : CHasDeriv (fun z => z ^ n) a (n * a ^ (n - 1)) := by
  induction n with
  | zero => simpa using cHasDeriv_const 1 a
  | succ n ih =>
    have := cHasDeriv_mul ih (cHasDeriv_id a)
    simp only [← pow_succ] at this
    convert this using 1
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring

/-- `f(z) = z̄` is not differentiable at `0`: the difference quotient `(x − iy)/(x + iy)` is `1`
on the real axis and `−1` on the imaginary axis. -/
theorem conj_not_differentiable : ¬ CDifferentiableAt (fun z => (starRingEnd ℂ) z) 0 := by
  rintro ⟨d, hd⟩
  obtain ⟨δ, hδ, h⟩ := hd 1 one_pos
  set t : ℝ := δ / 2 with ht_def
  have ht : 0 < t := by positivity
  have htδ : t < δ := by rw [ht_def]; linarith
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have htI : ‖(t : ℂ) * Complex.I‖ = t := by rw [norm_mul, Complex.norm_I, mul_one, htn]
  have h1 := h (t : ℂ) (by rw [sub_zero, htn]; exact ht) (by rw [sub_zero, htn]; exact htδ)
  have h2 := h ((t : ℂ) * Complex.I) (by rw [sub_zero, htI]; exact ht)
    (by rw [sub_zero, htI]; exact htδ)
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have q1 : ((starRingEnd ℂ) (0 + (t : ℂ)) - (starRingEnd ℂ) 0) / (t : ℂ) = 1 := by
    simp [Complex.conj_ofReal, ht0]
  have q2 : ((starRingEnd ℂ) (0 + (t : ℂ) * Complex.I) - (starRingEnd ℂ) 0) / ((t : ℂ) * Complex.I)
      = -1 := by
    simp [Complex.conj_ofReal]; field_simp
  simp only at h1 h2
  rw [q1] at h1; rw [q2] at h2
  have : ‖(2 : ℂ)‖ < 2 := by
    calc ‖(2 : ℂ)‖ = ‖(1 - d) - (-1 - d)‖ := by congr 1; ring
      _ ≤ ‖1 - d‖ + ‖-1 - d‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add h1 h2
      _ = 2 := by norm_num
  norm_num at this

/-! ## The argument function and square roots -/

open Real in
/-- `cos θ + i sin θ` as an element of `ℂ`. -/
def ccis (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem ccis_eq (θ : ℝ) : ccis θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [ccis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

@[simp] theorem ccis_re (θ : ℝ) : (ccis θ).re = Real.cos θ := by
  rw [ccis_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

@[simp] theorem ccis_im (θ : ℝ) : (ccis θ).im = Real.sin θ := by
  rw [ccis_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

theorem norm_ccis (θ : ℝ) : ‖ccis θ‖ = 1 := by
  rw [ccis, Complex.norm_exp_ofReal_mul_I]

theorem ccis_ne_zero (θ : ℝ) : ccis θ ≠ 0 := Complex.exp_ne_zero _

theorem ccis_zero : ccis 0 = 1 := by simp [ccis]

theorem ccis_add (θ φ : ℝ) : ccis (θ + φ) = ccis θ * ccis φ := by
  rw [ccis, ccis, ccis, ← Complex.exp_add]; push_cast; ring_nf

/-- De Moivre on `ℂ`: `(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ`. -/
theorem ccis_pow (θ : ℝ) (n : ℕ) : ccis θ ^ n = ccis (n * θ) := by
  rw [ccis, ccis, ← Complex.exp_nat_mul]; push_cast; ring_nf

theorem ccis_two_pi : ccis (2 * Real.pi) = 1 := by
  rw [ccis_eq]; simp

theorem continuous_ccis : Continuous ccis := by
  unfold ccis; fun_prop

/-- **Definition.** `θ` is an argument of `z`: `z ≠ 0` and `z = |z|(cos θ + i sin θ)`. -/
def IsArgC (z : ℂ) (θ : ℝ) : Prop := z ≠ 0 ∧ z = (‖z‖ : ℂ) * ccis θ

open Chapter25 Chapter25.SpivakComplex in
/-- The link with Chapter 25's arguments on `ℂₛ`. -/
theorem isArgC_iff_isArg (w : ℂₛ) (θ : ℝ) : IsArgC (toC w) θ ↔ IsArg w θ := by
  have hc : toC (cis θ) = ccis θ := by rw [toC_cis]; rfl
  unfold IsArgC IsArg
  rw [toC_norm]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun hw => h0 (by rw [hw, map_zero]), toC.injective ?_⟩
    rw [map_mul, toC_ofReal, hc]; exact h
  · rintro ⟨h0, h⟩
    refine ⟨fun hw => h0 (toC.injective (by rw [hw, map_zero])), ?_⟩
    conv_lhs => rw [h]
    rw [map_mul, toC_ofReal, hc]

/-- Any complex-valued function can be written `f = u + iv` with `u, v` real-valued. -/
theorem decomp (f : ℂ → ℂ) : ∃ u v : ℂ → ℝ, ∀ z, f z = u z + v z * Complex.I :=
  ⟨fun z => (f z).re, fun z => (f z).im, fun z => (Complex.re_add_im _).symm⟩

/-- Figure 2: `|z|` is constant on circles around `0`, `Re` on vertical lines, `Im` on
horizontal lines, and `f(z) = z²` wraps the circle of radius `r` twice around the circle of
radius `r²`: `(r(cos θ + i sin θ))² = r²(cos 2θ + i sin 2θ)`. -/
theorem figure2 (r θ : ℝ) :
    ‖(r : ℂ) * ccis θ‖ = |r| ∧ ((r : ℂ) * ccis θ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * ccis (2 * θ) ∧
    (∀ y y' x : ℝ, ((x : ℂ) + y * Complex.I).re = ((x : ℂ) + y' * Complex.I).re) ∧
    (∀ x x' y : ℝ, ((x : ℂ) + y * Complex.I).im = ((x' : ℂ) + y * Complex.I).im) := by
  refine ⟨?_, ?_, fun y y' x => by simp, fun x x' y => by simp⟩
  · rw [norm_mul, norm_ccis, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [mul_pow, ccis_pow]; push_cast; ring_nf

/-- **The argument function** `θ(z)`: the unique argument with `0 ≤ θ(z) < 2π`. -/
def theta (z : ℂ) : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem theta_mem (z : ℂ) : 0 ≤ theta z ∧ theta z < 2 * Real.pi := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  unfold theta
  split_ifs with h <;> constructor <;> linarith [Real.pi_pos]

theorem ccis_theta (z : ℂ) : ccis (theta z) = ccis z.arg := by
  unfold theta
  split_ifs
  · rfl
  · rw [ccis_add, ccis_two_pi, mul_one]

theorem isArgC_theta {z : ℂ} (hz : z ≠ 0) : IsArgC z (theta z) := by
  refine ⟨hz, ?_⟩
  rw [ccis_theta, ccis, Complex.norm_mul_exp_arg_mul_I]

/-- Uniqueness: there is just one argument in `[0, 2π)`. -/
theorem theta_unique {z : ℂ} {θ : ℝ} (h : IsArgC z θ) (h0 : 0 ≤ θ) (h1 : θ < 2 * Real.pi) :
    θ = theta z := by
  have hz := h.1
  have harg : z.arg = toIocMod Real.two_pi_pos (-Real.pi) θ := by
    rw [h.2, Complex.arg_real_mul _ (norm_pos_iff.mpr hz), ccis, Complex.arg_exp_mul_I]
  by_cases hθ : θ ≤ Real.pi
  · have : toIocMod Real.two_pi_pos (-Real.pi) θ = θ :=
      (toIocMod_eq_self _).mpr ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [this] at harg
    unfold theta; rw [if_pos (by rw [harg]; exact h0), harg]
  · have : toIocMod Real.two_pi_pos (-Real.pi) θ = θ - 2 * Real.pi := by
      rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring, toIocMod_add_right,
        (toIocMod_eq_self _).mpr ⟨by linarith, by linarith⟩]
      ring
    rw [this] at harg
    unfold theta; rw [if_neg (by rw [harg]; linarith), harg]; ring

theorem theta_pos_real {x : ℝ} (hx : 0 < x) : theta x = 0 := by
  unfold theta; rw [Complex.arg_ofReal_of_nonneg hx.le, if_pos le_rfl]

theorem theta_lower {z : ℂ} (hz : z.im < 0) : Real.pi < theta z := by
  have h := Complex.arg_neg_iff.mpr hz
  have := Complex.neg_pi_lt_arg z
  unfold theta; rw [if_neg (by linarith)]; linarith

/-- The argument function `θ` is discontinuous at every nonnegative real number `a`; in fact
`lim_{z→a} θ(z)` does not exist (near `a` there are points with `θ = 0` and points with
`θ > π`).  At `0`, which is not in the domain of `θ`, no value makes `θ` continuous. -/
theorem theta_no_limit {a : ℝ} (ha : 0 ≤ a) : ¬ ∃ l, Lim theta (a : ℂ) l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, hd⟩ := hl (Real.pi / 2) (by linarith [Real.pi_pos])
  set t := δ / 2 with ht
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by linarith
  have n1 : ‖((a + t : ℝ) : ℂ) - a‖ = t := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; simp [abs_of_pos ht0]
  have n2 : ‖((a : ℂ) - t * Complex.I) - a‖ = t := by
    rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0]
  have h1 := hd _ (by rw [n1]; exact ht0) (by rw [n1]; exact htδ)
  have h2 := hd _ (by rw [n2]; exact ht0) (by rw [n2]; exact htδ)
  rw [theta_pos_real (by linarith), Real.norm_eq_abs] at h1
  have hlow : Real.pi < theta ((a : ℂ) - t * Complex.I) := theta_lower (by simp; exact ht0)
  rw [Real.norm_eq_abs] at h2
  have := abs_lt.mp h1; have := abs_lt.mp h2
  linarith

theorem theta_discontinuous {a : ℝ} (ha : 0 ≤ a) : ¬ ContAt theta (a : ℂ) :=
  fun h => theta_no_limit ha ⟨_, h⟩

/-- The redefined argument `θ'(z)`, the unique argument with `π/2 ≤ θ'(z) < 5π/2`. -/
def theta' (z : ℂ) : ℝ := if Real.pi / 2 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem theta'_mem (z : ℂ) : Real.pi / 2 ≤ theta' z ∧ theta' z < 5 * Real.pi / 2 := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  unfold theta'
  split_ifs with h <;> constructor <;> linarith [Real.pi_pos]

theorem isArgC_theta' {z : ℂ} (hz : z ≠ 0) : IsArgC z (theta' z) := by
  refine ⟨hz, ?_⟩
  have : ccis (theta' z) = ccis z.arg := by
    unfold theta'; split_ifs
    · rfl
    · rw [ccis_add, ccis_two_pi, mul_one]
  rw [this, ccis, Complex.norm_mul_exp_arg_mul_I]

/-- `θ'` is discontinuous at `ai` for every nonnegative real `a`. -/
theorem theta'_no_limit {a : ℝ} (ha : 0 ≤ a) : ¬ ∃ l, Lim theta' ((a : ℂ) * Complex.I) l := by
  rintro ⟨l, hl⟩
  obtain ⟨δ, hδ, hd⟩ := hl (Real.pi / 2) (by linarith [Real.pi_pos])
  set t := δ / 2 with ht
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by linarith
  have n1 : ‖((a + t : ℝ) : ℂ) * Complex.I - a * Complex.I‖ = t := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]; simp [abs_of_pos ht0]
  have n2 : ‖((a : ℂ) * Complex.I + t) - a * Complex.I‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have h1 := hd _ (by rw [n1]; exact ht0) (by rw [n1]; exact htδ)
  have h2 := hd _ (by rw [n2]; exact ht0) (by rw [n2]; exact htδ)
  have v1 : theta' (((a + t : ℝ) : ℂ) * Complex.I) = Real.pi / 2 := by
    unfold theta'
    rw [Complex.arg_real_mul _ (by linarith), Complex.arg_I, if_pos le_rfl]
  have v2 : 2 * Real.pi ≤ theta' ((a : ℂ) * Complex.I + t) := by
    set w : ℂ := (a : ℂ) * Complex.I + t
    have hre : 0 < w.re := by simp [w]; exact ht0
    have him : 0 ≤ w.im := by simp [w]; exact ha
    have hlt : w.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hnn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr him
    unfold theta'; rw [if_neg (by linarith)]; linarith
  rw [v1, Real.norm_eq_abs] at h1
  rw [Real.norm_eq_abs] at h2
  have := abs_lt.mp h1; have := abs_lt.mp h2
  linarith [Real.pi_pos]

/-- The square-root function `f(z) = √|z| (cos(θ(z)/2) + i sin(θ(z)/2))` (so `f(0) = 0`). -/
def sqrtFn (z : ℂ) : ℂ := (√‖z‖ : ℂ) * ccis (theta z / 2)

/-- `(f(z))² = z`. -/
theorem sqrtFn_sq (z : ℂ) : sqrtFn z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [sqrtFn, hz]
  · rw [sqrtFn, mul_pow, ccis_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
    have := (isArgC_theta hz).2
    push_cast
    rw [show (2 : ℝ) * (theta z / 2) = theta z by ring]
    exact this.symm

/-- The unit circle `{z : |z| = 1}`. -/
def unitCircle : Set ℂ := {z | ‖z‖ = 1}

theorem ccis_mem (θ : ℝ) : ccis θ ∈ unitCircle := norm_ccis θ

/-- The roots of unity form a discrete set. -/
theorem isDiscrete_roots (n : ℕ) (hn : 0 < n) : IsDiscrete {w : ℂ | w ^ n = 1} := by
  apply Set.Finite.isDiscrete
  apply ((Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet).subset
  intro w hw
  simpa [Polynomial.mem_nthRoots hn] using hw

/-- Spivak's `(∗)`, for `n`-th roots: if `f` is continuous on the unit circle and
`(f(z))ⁿ = z` there, then `f(cos θ + i sin θ) = f(1) · (cos(θ/n) + i sin(θ/n))` for
`0 ≤ θ ≤ 2π`.  (The least-upper-bound argument "left to you" is the connectedness of
`[0, 2π]`: the quotient of the two sides is continuous with values among the `n`-th roots
of `1`.) -/
theorem star_nth {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} (hf : ContOn f unitCircle)
    (hroot : ∀ z ∈ unitCircle, f z ^ n = z) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    f (ccis θ) = f 1 * ccis (θ / n) := by
  have h1 : f 1 ^ n = 1 := hroot 1 (by simp [unitCircle])
  have hf1 : f 1 ≠ 0 := fun h => by rw [h, zero_pow hn.ne'] at h1; exact zero_ne_one h1
  let g : ℝ → ℂ := fun t => f (ccis t) / (f 1 * ccis (t / n))
  have hgc : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) := by
    apply ContinuousOn.div
    · exact (contOn_iff_continuousOn.mp hf).comp continuous_ccis.continuousOn
        (fun t _ => ccis_mem t)
    · exact (continuous_const.mul (continuous_ccis.comp (by fun_prop))).continuousOn
    · intro t _; exact mul_ne_zero hf1 (ccis_ne_zero _)
  have hmaps : Set.MapsTo g (Set.Icc 0 (2 * Real.pi)) {w : ℂ | w ^ n = 1} := by
    intro t _
    simp only [Set.mem_setOf_eq, g, div_pow, mul_pow, h1, one_mul, ccis_pow]
    rw [hroot _ (ccis_mem t), mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
    exact div_self (ccis_ne_zero t)
  have hconst := isPreconnected_Icc.constant_of_mapsTo (isDiscrete_roots n hn) hgc hmaps
    (x := 0) (y := θ) ⟨le_rfl, by positivity⟩ hθ
  have hg0 : g 0 = 1 := by simp [g, ccis_zero, hf1]
  rw [hg0] at hconst
  have := hconst.symm
  simp only [g] at this
  rw [div_eq_one_iff_eq (mul_ne_zero hf1 (ccis_ne_zero _))] at this
  exact this

/-- Spivak's `(∗)` for square roots, normalized by `f(1) = 1`. -/
theorem star {f : ℂ → ℂ} (hf : ContOn f unitCircle) (hroot : ∀ z ∈ unitCircle, f z ^ 2 = z)
    (h1 : f 1 = 1) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 2 * Real.pi) :
    f (ccis θ) = ccis (θ / 2) := by
  have := star_nth two_pos hf hroot ⟨hθ, hθ'.le⟩
  rw [h1, one_mul] at this; exact_mod_cast this

/-- It is impossible to find a continuous `f` with `(f(z))ⁿ = z` (`n ≥ 2`) even just for all
`z` with `|z| = 1`.  (For `n = 2`: `(∗)` forces `f(cos θ + i sin θ) → cos π + i sin π = −1`
as `θ → 2π`, although `f(1) = 1`.) -/
theorem no_continuous_root {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ f : ℂ → ℂ, ContOn f unitCircle ∧ ∀ z ∈ unitCircle, f z ^ n = z := by
  rintro ⟨f, hf, hroot⟩
  have hn0 : 0 < n := by omega
  have h1 : f 1 ^ n = 1 := hroot 1 (by simp [unitCircle])
  have hf1 : f 1 ≠ 0 := fun h => by rw [h, zero_pow hn0.ne'] at h1; exact zero_ne_one h1
  have h := star_nth hn0 hf hroot ⟨by positivity, le_rfl⟩ (θ := 2 * Real.pi)
  rw [ccis_two_pi] at h
  have hc : ccis (2 * Real.pi / n) = 1 := by
    have := h.symm
    rwa [mul_eq_left₀ hf1] at this
  have hre := congrArg Complex.re hc
  rw [ccis_re, Complex.one_re] at hre
  -- but `0 < 2π/n < 2π`, so `cos(2π/n) < 1`
  have hpos : 0 < 2 * Real.pi / n := by positivity
  have hlt : 2 * Real.pi / n < 2 * Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    nlinarith [Real.pi_pos]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hre
  have hk1 : (0 : ℝ) < k := by
    by_contra hk0; push Not at hk0
    nlinarith [Real.pi_pos]
  have hk2 : (k : ℝ) < 1 := by
    by_contra hk0; push Not at hk0
    nlinarith [Real.pi_pos]
  have : (0 : ℤ) < k := by exact_mod_cast hk1
  have : k < (1 : ℤ) := by exact_mod_cast hk2
  omega

/-- In particular the square-root function `f` above is discontinuous (on the unit circle). -/
theorem sqrtFn_discontinuous : ¬ ContOn sqrtFn unitCircle :=
  fun h => no_continuous_root le_rfl ⟨sqrtFn, h, fun z _ => sqrtFn_sq z⟩

/-- No matter how the argument function is redefined, some discontinuities always occur: a
function `θ̃` assigning to each `z ≠ 0` an argument of `z` cannot be continuous on
`{z : z ≠ 0}` (not even on the unit circle), since `cos(θ̃/2) + i sin(θ̃/2)` would then be a
continuous square root there. -/
theorem arg_function_discontinuous (θ : ℂ → ℝ) (hθ : ∀ z, z ≠ 0 → IsArgC z (θ z)) :
    ¬ ContOn θ unitCircle := by
  intro h
  apply no_continuous_root (le_refl 2)
  refine ⟨fun z => ccis (θ z / 2), ?_, fun z hz => ?_⟩
  · rw [contOn_iff_continuousOn] at h ⊢
    exact continuous_ccis.comp_continuousOn (h.div_const 2)
  · have hz0 : z ≠ 0 := fun h0 => by simp [unitCircle, h0] at hz
    rw [ccis_pow]
    have := (hθ z hz0).2
    have hz1 : ‖z‖ = 1 := hz
    rw [hz1] at this
    push_cast at this ⊢
    rw [show (2 : ℝ) * (θ z / 2) = θ z by ring]
    rw [one_mul] at this; exact this.symm

theorem arg_function_discontinuous' (θ : ℂ → ℝ) (hθ : ∀ z, z ≠ 0 → IsArgC z (θ z)) :
    ¬ ContOn θ {z | z ≠ 0} := fun h =>
  arg_function_discontinuous θ hθ (h.mono fun z hz h0 => by simp [unitCircle, h0] at hz)

/-! ## Continuous functions on closed rectangles

The text states these facts without proof ("proofs are outlined in Problem 5"); we prove them
here along the lines of Problem 5: a two-dimensional Bolzano–Weierstrass theorem (obtained from
the one-dimensional one of Chapter 22, applied to real and then imaginary parts), boundedness
(as in Problem 22-31), and the maximum/minimum (with the trick of Theorem 7-3). -/

/-- The closed rectangle `[a, b] × [c, d] = {x + iy : a ≤ x ≤ b, c ≤ y ≤ d}`. -/
def Rect (a b c d : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

/-- Convergence of a sequence of complex numbers (ε–N, as in Chapter 22). -/
def CSeqLim (s : ℕ → ℂ) (w : ℂ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n, N < n → ‖s n - w‖ < ε

theorem seqLim_subseq {x : ℕ → ℝ} {l : ℝ} (h : Chapter22.SeqLim x l) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Chapter22.SeqLim (x ∘ φ) l := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => hN (φ n) (lt_of_lt_of_le hn (hφ.id_le n))⟩

theorem seqLim_ge {x : ℕ → ℝ} {l a : ℝ} (h : Chapter22.SeqLim x l) (hx : ∀ n, a ≤ x n) :
    a ≤ l := by
  by_contra hl; push Not at hl
  obtain ⟨N, hN⟩ := h (a - l) (by linarith)
  have := hN (N + 1) (by omega)
  have := (abs_lt.mp this).2
  linarith [hx (N + 1)]

theorem seqLim_le {x : ℕ → ℝ} {l b : ℝ} (h : Chapter22.SeqLim x l) (hx : ∀ n, x n ≤ b) :
    l ≤ b := by
  by_contra hl; push Not at hl
  obtain ⟨N, hN⟩ := h (l - b) (by linarith)
  have := hN (N + 1) (by omega)
  have := (abs_lt.mp this).1
  linarith [hx (N + 1)]

theorem cSeqLim_of_re_im {s : ℕ → ℂ} {w : ℂ} (hre : Chapter22.SeqLim (fun n => (s n).re) w.re)
    (him : Chapter22.SeqLim (fun n => (s n).im) w.im) : CSeqLim s w := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hre (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := him (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have a1 := h₁ n (lt_of_le_of_lt (le_max_left _ _) hn)
  have a2 := h₂ n (lt_of_le_of_lt (le_max_right _ _) hn)
  calc ‖s n - w‖ ≤ |(s n - w).re| + |(s n - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < ε / 2 + ε / 2 := by simp only [Complex.sub_re, Complex.sub_im]; linarith
    _ = ε := by ring

/-- **Bolzano–Weierstrass for rectangles** (sequential form): every sequence in
`[a, b] × [c, d]` has a subsequence converging to a point of `[a, b] × [c, d]`. -/
theorem rect_bw {a b c d : ℝ} {s : ℕ → ℂ} (hs : ∀ n, s n ∈ Rect a b c d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w ∈ Rect a b c d, CSeqLim (s ∘ φ) w := by
  have hbx : ∃ M, ∀ n, |(s n).re| ≤ M :=
    ⟨|a| + |b|, fun n => by
      obtain ⟨h1, h2, -, -⟩ := hs n
      rw [abs_le]; constructor <;> linarith [abs_nonneg a, abs_nonneg b, neg_abs_le a,
        le_abs_self b]⟩
  obtain ⟨φ₁, hφ₁, x, hx⟩ := Chapter22.bolzano_weierstrass hbx
  have hby : ∃ M, ∀ n, |(s (φ₁ n)).im| ≤ M :=
    ⟨|c| + |d|, fun n => by
      obtain ⟨-, -, h1, h2⟩ := hs (φ₁ n)
      rw [abs_le]; constructor <;> linarith [abs_nonneg c, abs_nonneg d, neg_abs_le c,
        le_abs_self d]⟩
  obtain ⟨φ₂, hφ₂, y, hy⟩ := Chapter22.bolzano_weierstrass hby
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ⟨x, y⟩, ?_, ?_⟩
  · have hx' := seqLim_subseq hx hφ₂
    refine ⟨seqLim_ge hx' fun n => (hs _).1, seqLim_le hx' fun n => (hs _).2.1,
      seqLim_ge hy fun n => (hs _).2.2.1, seqLim_le hy fun n => (hs _).2.2.2⟩
  · exact cSeqLim_of_re_im (seqLim_subseq hx hφ₂) hy

/-- A function continuous on a set maps convergent sequences in the set to convergent
sequences. -/
theorem ContOn.seq {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {S : Set ℂ}
    (hf : ContOn f S) {s : ℕ → ℂ} (hs : ∀ n, s n ∈ S) {w : ℂ} (hw : w ∈ S) (h : CSeqLim s w) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n, N < n → ‖f (s n) - f w‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf w hw ε hε
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨N, fun n hn => hd (s n) (hs n) (hN n hn)⟩

/-- Composition of a function continuous on `S` with one continuous at the values. -/
theorem ContOn.comp_contAt {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : ℂ → F} {h : F → G} {S : Set ℂ} (hf : ContOn f S) (hh : ∀ z ∈ S, ContAt h (f z)) :
    ContOn (fun z => h (f z)) S := by
  intro a ha ε hε
  obtain ⟨η, hη, hd⟩ := contAt_iff.mp (hh a ha) ε hε
  obtain ⟨δ, hδ, hd'⟩ := hf a ha η hη
  exact ⟨δ, hδ, fun z hz hzd => hd _ (hd' z hz hzd)⟩

/-- A continuous function on `[a, b] × [c, d]` is bounded there (Problem 5(b)). -/
theorem rect_bounded {F : Type*} [NormedAddCommGroup F] {a b c d : ℝ} {f : ℂ → F}
    (hf : ContOn f (Rect a b c d)) : ∃ M, ∀ z ∈ Rect a b c d, ‖f z‖ ≤ M := by
  by_contra hno
  push Not at hno
  choose s hs hlarge using fun n : ℕ => hno n
  obtain ⟨φ, hφ, w, hw, hlim⟩ := rect_bw hs
  obtain ⟨N, hN⟩ := hf.seq (fun n => hs (φ n)) hw hlim 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (‖f w‖ + 1 + N)
  have h1 := hN k (by exact_mod_cast (show (N : ℝ) < k by linarith [norm_nonneg (f w)]))
  have h2 := hlarge (φ k)
  have h3 : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.id_le k
  have h4 : ‖f (s (φ k))‖ ≤ ‖f (s (φ k)) - f w‖ + ‖f w‖ := norm_le_norm_sub_add _ _
  linarith [norm_nonneg (f w)]

theorem rect_nonempty {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) : (⟨a, c⟩ : ℂ) ∈ Rect a b c d :=
  ⟨le_rfl, hab, le_rfl, hcd⟩

/-- A real-valued continuous function on `[a, b] × [c, d]` takes on a maximum value there
(Problem 5(c), with the trick of Theorem 7-3). -/
theorem rect_max {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℝ}
    (hf : ContOn f (Rect a b c d)) : ∃ z₀ ∈ Rect a b c d, ∀ z ∈ Rect a b c d, f z ≤ f z₀ := by
  set R := Rect a b c d
  obtain ⟨M, hM⟩ := rect_bounded hf
  have hbdd : BddAbove (f '' R) :=
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (le_abs_self _).trans (hM z hz)⟩
  have hne : (f '' R).Nonempty := ⟨_, _, rect_nonempty hab hcd, rfl⟩
  set α := sSup (f '' R)
  have hle : ∀ z ∈ R, f z ≤ α := fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ z ∈ R, f z < α := fun z hz => by
    rcases (hle z hz).lt_or_eq with h | h
    · exact h
    · obtain ⟨w, hw, hw'⟩ := hno z hz; rw [h] at hw'; exact absurd (hle w hw) (not_le.mpr hw')
  -- `g = 1/(α − f)` is continuous on `R`, hence bounded, which is impossible
  have hg : ContOn (fun z => 1 / (α - f z)) R := by
    apply hf.comp_contAt (h := fun t => 1 / (α - t))
    intro z hz
    apply contAt_real
    have : α - f z ≠ 0 := by linarith [hlt z hz]
    fun_prop (disch := assumption)
  obtain ⟨K, hK⟩ := rect_bounded hg
  have hKpos : 0 < K := by
    have := hK _ (rect_nonempty hab hcd)
    have h0 : 0 < 1 / (α - f ⟨a, c⟩) := by
      have := hlt _ (rect_nonempty hab hcd); positivity
    rw [Real.norm_eq_abs, abs_of_pos h0] at this; linarith
  have hbound : ∀ z ∈ R, f z ≤ α - 1 / K := by
    intro z hz
    have h1 := hK z hz
    have hp : 0 < α - f z := by linarith [hlt z hz]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
    rw [div_le_iff₀ hp] at h1
    have : 1 / K ≤ α - f z := by rw [div_le_iff₀ hKpos]; linarith
    linarith
  have : α ≤ α - 1 / K := csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hbound z hz)
  have : 0 < 1 / K := by positivity
  linarith

/-- ... and a minimum value. -/
theorem rect_min {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℝ}
    (hf : ContOn f (Rect a b c d)) : ∃ z₀ ∈ Rect a b c d, ∀ z ∈ Rect a b c d, f z₀ ≤ f z := by
  have hneg : ContOn (fun z => -f z) (Rect a b c d) :=
    hf.comp_contAt (h := fun t => -t) fun z _ => contAt_real (by fun_prop)
  obtain ⟨z₀, hz₀, h⟩ := rect_max hab hcd hneg
  exact ⟨z₀, hz₀, fun z hz => by linarith [h z hz]⟩

/-- A continuous complex function on `[a, b] × [c, d]` attains its minimum modulus. -/
theorem rect_min_modulus {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℂ}
    (hf : ContOn f (Rect a b c d)) :
    ∃ z₀ ∈ Rect a b c d, ∀ z ∈ Rect a b c d, ‖f z₀‖ ≤ ‖f z‖ :=
  rect_min hab hcd (hf.comp_contAt fun z _ => contAt_norm (f z))

/-- ... and its maximum modulus. -/
theorem rect_max_modulus {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℂ}
    (hf : ContOn f (Rect a b c d)) :
    ∃ z₀ ∈ Rect a b c d, ∀ z ∈ Rect a b c d, ‖f z‖ ≤ ‖f z₀‖ :=
  rect_max hab hcd (hf.comp_contAt fun z _ => contAt_norm (f z))

/-! ## Theorem 2: the Fundamental Theorem of Algebra -/

/-- `f(z) = zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀`. -/
def monicPoly (n : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ := z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k

theorem contAt_monicPoly (n : ℕ) (a : ℕ → ℂ) (w : ℂ) : ContAt (monicPoly n a) w :=
  contAt_monic n a w

/-- Step 1 of the proof: with `M = max(1, 2n(|aₙ₋₁| + ⋯ + |a₀|))` (Spivak uses the maximum of
the `2n|aₖ|`; the sum only makes `M` larger), `|f(z)| ≥ |z|ⁿ/2` for `|z| ≥ M`. -/
theorem fta_large {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ) {z : ℂ}
    (hz : max 1 (2 * n * ∑ k ∈ Finset.range n, ‖a k‖) ≤ ‖z‖) :
    ‖z‖ ^ n / 2 ≤ ‖monicPoly n a z‖ := by
  set S := ∑ k ∈ Finset.range n, ‖a k‖
  have h1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have h2 : 2 * n * S ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- `|aₙ₋₁zⁿ⁻¹ + ⋯ + a₀| ≤ (|aₙ₋₁| + ⋯ + |a₀|)|z|ⁿ⁻¹ ≤ |z|ⁿ/2`
  have hsum : ‖∑ k ∈ Finset.range n, a k * z ^ k‖ ≤ S * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, a k * z ^ k‖ ≤ ∑ k ∈ Finset.range n, ‖a k * z ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖a k‖ * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul, norm_pow]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact pow_le_pow_right₀ h1 (by have := Finset.mem_range.mp hk; omega)
      _ = S * ‖z‖ ^ (n - 1) := by rw [Finset.sum_mul]
  have hzn : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 ≤ ‖z‖ ^ (n - 1) := by positivity
  have h3 : S * ‖z‖ ^ (n - 1) ≤ ‖z‖ ^ n / 2 := by
    rw [hzn]
    have : 2 * S ≤ ‖z‖ := by nlinarith
    nlinarith
  have h4 : ‖z ^ n‖ ≤ ‖monicPoly n a z‖ + ‖∑ k ∈ Finset.range n, a k * z ^ k‖ := by
    unfold monicPoly
    calc ‖z ^ n‖ = ‖(z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k) -
          ∑ k ∈ Finset.range n, a k * z ^ k‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  rw [norm_pow] at h4
  linarith

/-- Step 2: `|f|` attains its minimum value on the whole complex plane. -/
theorem fta_min {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ) :
    ∃ z₀, ∀ z, ‖monicPoly n a z₀‖ ≤ ‖monicPoly n a z‖ := by
  set f := monicPoly n a
  set M := max 1 (2 * n * ∑ k ∈ Finset.range n, ‖a k‖)
  set R := max M (2 * ‖f 0‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hRM : M ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  -- (2): if `|z| ≥ R` then `|f(z)| ≥ |f(0)|`
  have hfar : ∀ z, R ≤ ‖z‖ → ‖f 0‖ ≤ ‖f z‖ := by
    intro z hz
    have h1 := fta_large hn a (le_trans hRM hz)
    have hz1 : 1 ≤ ‖z‖ := by linarith
    have : ‖z‖ ≤ ‖z‖ ^ n := by
      calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz1 hn
    have : 2 * ‖f 0‖ ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    linarith
  have hcont : ContOn f (Rect (-R) R (-R) R) := ContOn.of_contAt fun w _ => contAt_monicPoly n a w
  obtain ⟨z₀, hz₀, hmin⟩ := rect_min_modulus (by linarith) (by linarith) hcont
  have h0 : (0 : ℂ) ∈ Rect (-R) R (-R) R := ⟨by simp; linarith, by simp; linarith,
    by simp; linarith, by simp; linarith⟩
  refine ⟨z₀, fun z => ?_⟩
  by_cases hz : z ∈ Rect (-R) R (-R) R
  · exact hmin z hz
  · -- outside the rectangle, `|z| > R`
    have hzR : R ≤ ‖z‖ := by
      simp only [Rect, Set.mem_setOf_eq, not_and_or, not_le] at hz
      have hre := Complex.abs_re_le_norm z
      have him := Complex.abs_im_le_norm z
      rcases hz with h | h | h | h
      · linarith [neg_abs_le z.re]
      · linarith [le_abs_self z.re]
      · linarith [neg_abs_le z.im]
      · linarith [le_abs_self z.im]
    exact le_trans (hmin 0 h0) (hfar z hzR)

/-- Step 3 (the heart of the proof, stated for any polynomial `g(z) = Σ cₖ zᵏ`): if
`g(0) = α ≠ 0`, `m ≥ 1` is the smallest positive power with `cₘ = β ≠ 0`, and `γᵐ = −α/β`,
then `|g(γz)| < |α|` for suitable small positive real `z`.  (Spivak writes
`|g(γz)| = |α| · |1 − zᵐ + zᵐ (dₘ₊₁/α · z + ⋯)|`; we estimate the same quantity as
`|α|(1 − zᵐ) + zᵐ⁺¹ Σ |cₖ||γ|ᵏ`.) -/
theorem decrease {N : ℕ} (c : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N)
    (hzero : ∀ k, 1 ≤ k → k < m → c k = 0) (hβ : c m ≠ 0) (hα : c 0 ≠ 0) {γ : ℂ}
    (hγ : γ ^ m = -c 0 / c m) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖∑ k ∈ Finset.range (N + 1), c k * (γ * t) ^ k‖ < ‖c 0‖ := by
  classical
  set α := c 0
  set β := c m
  set K := ∑ k ∈ Finset.range (N + 1), ‖c k‖ * ‖γ‖ ^ k
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => by positivity
  have hαp : 0 < ‖α‖ := norm_pos_iff.mpr hα
  set t : ℝ := min (1 / 2) (‖α‖ / (2 * (K + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htK : t * K < ‖α‖ := by
    have : t ≤ ‖α‖ / (2 * (K + 1)) := min_le_right _ _
    calc t * K ≤ ‖α‖ / (2 * (K + 1)) * K := mul_le_mul_of_nonneg_right this hK
      _ < ‖α‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨t, ht0, ht1, ?_⟩
  set w : ℂ := γ * t
  -- split `g(w) = α + βwᵐ + Σ_{k > m} cₖwᵏ`
  have hsplit : ∀ k ∈ Finset.range (N + 1), c k * w ^ k =
      (if k = 0 then α else 0) + (if k = m then β * w ^ m else 0) +
        (if m < k then c k * w ^ k else 0) := by
    intro k _
    by_cases h0 : k = 0
    · subst h0; simp [show ¬ (0 = m) by omega, show ¬ (m < 0) by omega, α]
    · by_cases hkm : k = m
      · subst hkm; simp [h0, β]
      · by_cases hlt : m < k
        · simp [h0, hkm, hlt]
        · have : c k = 0 := hzero k (by omega) (by omega)
          simp [h0, hkm, hlt, this]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' , Finset.sum_ite_eq']
  simp only [Finset.mem_range, show 0 < N + 1 by omega, if_true, show m < N + 1 by omega]
  -- `βwᵐ = β γᵐ tᵐ = −α tᵐ`
  have hw : β * w ^ m = -α * (t : ℂ) ^ m := by
    rw [mul_pow, hγ]; field_simp
  rw [hw]
  set T := ∑ k ∈ Finset.range (N + 1), if m < k then c k * w ^ k else 0
  have hT : ‖T‖ ≤ t ^ (m + 1) * K := by
    calc ‖T‖ ≤ ∑ k ∈ Finset.range (N + 1), ‖if m < k then c k * w ^ k else 0‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1), t ^ (m + 1) * (‖c k‖ * ‖γ‖ ^ k) := by
          apply Finset.sum_le_sum
          intro k _
          split_ifs with hk
          · rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos ht0, mul_pow]
            have : t ^ k ≤ t ^ (m + 1) := pow_le_pow_of_le_one ht0.le ht1.le hk
            have hp : 0 ≤ ‖c k‖ * ‖γ‖ ^ k := by positivity
            nlinarith
          · simp only [norm_zero]; positivity
      _ = t ^ (m + 1) * K := by rw [Finset.mul_sum]
  have htm : 0 < t ^ m := pow_pos ht0 m
  have htm1 : t ^ m < 1 := pow_lt_one₀ ht0.le ht1 (by omega)
  have e1 : α + -α * (t : ℂ) ^ m = α * ((1 - t ^ m : ℝ) : ℂ) := by push_cast; ring
  have e2 : ‖α * ((1 - t ^ m : ℝ) : ℂ)‖ = ‖α‖ * (1 - t ^ m) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  calc ‖α + -α * (t : ℂ) ^ m + T‖ ≤ ‖α + -α * (t : ℂ) ^ m‖ + ‖T‖ := norm_add_le _ _
    _ ≤ ‖α‖ * (1 - t ^ m) + t ^ (m + 1) * K := by rw [e1, e2]; linarith
    _ = ‖α‖ - t ^ m * (‖α‖ - t * K) := by ring
    _ < ‖α‖ := by nlinarith

/-- `m`-th roots exist (Theorem 25-2, transported from `ℂₛ` to `ℂ`). -/
theorem exists_root (w : ℂ) {m : ℕ} (hm : 0 < m) : ∃ γ : ℂ, γ ^ m = w := by
  obtain ⟨z, hz⟩ := Chapter25.SpivakComplex.exists_pow_eq (Chapter25.SpivakComplex.toC.symm w) hm
  refine ⟨Chapter25.SpivakComplex.toC z, ?_⟩
  rw [← map_pow, hz, RingEquiv.apply_symm_apply]

open Polynomial in
/-- The polynomial `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀` as an element of `ℂ[X]` (used only for the
bookkeeping of re-expanding `f(z + z₀)` in powers of `z`). -/
def monicP (n : ℕ) (a : ℕ → ℂ) : ℂ[X] := X ^ n + ∑ k ∈ Finset.range n, C (a k) * X ^ k

open Polynomial in
theorem monicP_monic (n : ℕ) (a : ℕ → ℂ) : (monicP n a).Monic := by
  apply monic_X_pow_add
  rw [Finset.sum_range (fun k => C (a k) * X ^ k)]
  exact degree_sum_fin_lt (fun i : Fin n => a i)

open Polynomial in
theorem monicP_natDegree (n : ℕ) (a : ℕ → ℂ) : (monicP n a).natDegree = n := by
  have h := monicP_monic n a
  unfold monicP at h ⊢
  have hs : (∑ k ∈ Finset.range n, C (a k) * X ^ k : ℂ[X]).degree < n := by
    rw [Finset.sum_range (fun k => C (a k) * X ^ k)]
    exact degree_sum_fin_lt (fun i : Fin n => a i)
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

open Polynomial in
theorem monicP_eval (n : ℕ) (a : ℕ → ℂ) (z : ℂ) : (monicP n a).eval z = monicPoly n a z := by
  simp [monicP, monicPoly, eval_finsetSum]

open Polynomial in
/-- `g(z) = f(z + z₀)` is again a polynomial function of degree `n`:
`g(z) = c₀ + c₁z + ⋯ + cₙzⁿ` with `cₙ = 1`. -/
theorem shift_expansion (n : ℕ) (a : ℕ → ℂ) (z₀ : ℂ) :
    ∃ c : ℕ → ℂ, c n = 1 ∧ ∀ z, monicPoly n a (z + z₀) = ∑ k ∈ Finset.range (n + 1), c k * z ^ k := by
  set Q := (monicP n a).comp (X + C z₀)
  have hQm : Q.Monic := (monicP_monic n a).comp (monic_X_add_C z₀) (by rw [natDegree_X_add_C]; simp)
  have hQd : Q.natDegree = n := by
    rw [natDegree_comp, monicP_natDegree, natDegree_X_add_C, mul_one]
  refine ⟨Q.coeff, ?_, fun z => ?_⟩
  · have := hQm.leadingCoeff; rwa [leadingCoeff, hQd] at this
  · have := eval_eq_sum_range (p := Q) z
    rw [hQd] at this
    rw [← this, ← monicP_eval]
    simp [Q, eval_comp]

/-- **Theorem 2 (The Fundamental Theorem of Algebra).** Let `a₀, …, aₙ₋₁` be any complex
numbers (`n ≥ 1`).  Then there is a complex number `z` with
`zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀ = 0`.  (Spivak's proof; Mathlib's `Complex.isAlgClosed` is not
used.) -/
theorem theorem2 {n : ℕ} (hn : 0 < n) (a : ℕ → ℂ) :
    ∃ z : ℂ, z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k = 0 := by
  classical
  obtain ⟨z₀, hz₀⟩ := fta_min hn a
  refine ⟨z₀, ?_⟩
  show monicPoly n a z₀ = 0
  obtain ⟨c, hcn, hg⟩ := shift_expansion n a z₀
  -- `g(z) = f(z + z₀)` has its minimum absolute value at `0`
  have hg0 : c 0 = monicPoly n a z₀ := by
    have := hg 0
    rw [zero_add] at this
    rw [this, Finset.sum_range_succ']
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, pow_zero, mul_one, zero_add]
  by_contra hne
  have hα : c 0 ≠ 0 := by rw [hg0]; exact hne
  -- `m` = the smallest positive power of `z` occurring in `g`
  have hex : ∃ k, 1 ≤ k ∧ c k ≠ 0 := ⟨n, hn, by rw [hcn]; exact one_ne_zero⟩
  set m := Nat.find hex
  have hm : 1 ≤ m ∧ c m ≠ 0 := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex ⟨hn, by rw [hcn]; exact one_ne_zero⟩
  have hzero : ∀ k, 1 ≤ k → k < m → c k = 0 := by
    intro k hk hkm
    by_contra h
    exact Nat.find_min hex hkm ⟨hk, h⟩
  -- Theorem 25-2: `γᵐ = −α/β`
  obtain ⟨γ, hγ⟩ := exists_root (-c 0 / c m) (by omega : 0 < m)
  obtain ⟨t, -, -, ht⟩ := decrease c hm.1 hmn hzero hm.2 hα hγ
  rw [← hg, hg0] at ht
  exact absurd (hz₀ _) (not_le.mpr ht)

open Chapter25 Chapter25.SpivakComplex in
/-- The Fundamental Theorem of Algebra for Spivak's `ℂₛ`, deduced from `theorem2` through the
isomorphism `toC` (this gives a proof of Chapter 25's statement that does not go through
Mathlib's algebraic closedness of `ℂ`). -/
theorem fta_spivak {n : ℕ} (hn : 0 < n) (a : ℕ → ℂₛ) :
    ∃ z : ℂₛ, z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k = 0 := by
  obtain ⟨z, hz⟩ := theorem2 hn (fun k => toC (a k))
  refine ⟨toC.symm z, toC.injective ?_⟩
  rw [map_zero, ← hz, map_add, map_sum, map_pow, RingEquiv.apply_symm_apply]
  simp only [map_mul, map_pow, RingEquiv.apply_symm_apply]

/-- Cross-check with Mathlib: the statement agrees with Chapter 25's (which was proved via
Mathlib's `IsAlgClosed`). -/
theorem theorem2_crosscheck {n : ℕ} (hn : 0 < n) (a : ℕ → Chapter25.SpivakComplex) :
    (∃ z : Chapter25.SpivakComplex, z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k = 0) :=
  Chapter25.SpivakComplex.fundamental_theorem_of_algebra hn a

end

end Chapter26
end Spivak
