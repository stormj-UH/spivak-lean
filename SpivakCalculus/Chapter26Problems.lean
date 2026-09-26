/-
# Spivak, *Calculus*, Chapter 26: Problems

All problems of Chapter 26, every part, stated with the ε–δ notions of `Chapter26`
(`Lim`, `ContAt`, `ContOn`, `CHasDeriv`) and, for real functions of a real variable, with
Chapter 9's `HasDerivAtPoint`.

1. continuity of `x ↦ x + iy`, `y ↦ x + iy` and of the restrictions of a continuous `f`;
2. the intermediate value property on rectangles for real-valued `f`, and its failure for
   complex-valued `f` (even for points of the segment);
3. factorization of complex polynomials into linear factors, and of real ones into real linear
   and quadratic factors (via Problem 25-7);
4. sums of squares of real polynomials;
5. Bolzano–Weierstrass in the plane, boundedness, maximum and minimum on rectangles;
6. an elementary (trigonometry-free) proof that `zⁿ = c` is solvable;
7. the logarithmic derivative of `∏(z − zₐ)^{mₐ}` and the Gauss–Lucas theorem;
8. differentiable ⇒ continuous;
9. the Cauchy–Riemann relations and `f' = 0 ⇒ f` constant;
10. the higher derivatives of `1/(1 + x²)` and of `arctan` at `0`.
-/
import SpivakCalculus.Chapter26

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter26

open Filter Topology

noncomputable section

/-! ## Problem 1 -/

/-- Problem 1(a): for fixed real `y`, `α(x) = x + iy` is continuous (a complex-valued function
on `ℝ`); this is immediate from Theorem 1. -/
theorem problem1_a_alpha (y x₀ : ℝ) : ContAt (fun x : ℝ => (x : ℂ) + y * Complex.I) x₀ :=
  (theorem1 (u := fun x : ℝ => x) (v := fun _ => y) (fun x => rfl)).mpr
    ⟨lim_id x₀, lim_const x₀ y⟩

/-- Problem 1(a): similarly `β(y) = x + iy` is continuous. -/
theorem problem1_a_beta (x y₀ : ℝ) : ContAt (fun y : ℝ => (x : ℂ) + y * Complex.I) y₀ :=
  (theorem1 (u := fun _ : ℝ => x) (v := fun y => y) (fun y => rfl)).mpr
    ⟨lim_const y₀ x, lim_id y₀⟩

/-- Problem 1(b): if `f` is continuous on `ℂ`, then `g(x) = f(x + iy)` is continuous. -/
theorem problem1_b_g {f : ℂ → ℂ} (hf : ∀ z, ContAt f z) (y x₀ : ℝ) :
    ContAt (fun x : ℝ => f (x + y * Complex.I)) x₀ :=
  (problem1_a_alpha y x₀).comp' (hf _)

/-- Problem 1(b): and `h(y) = f(x + iy)` is continuous. -/
theorem problem1_b_h {f : ℂ → ℂ} (hf : ∀ z, ContAt f z) (x y₀ : ℝ) :
    ContAt (fun y : ℝ => f (x + y * Complex.I)) y₀ :=
  (problem1_a_beta x y₀).comp' (hf _)

/-! ## Problem 2 -/

theorem rect_convex {a b c d : ℝ} {z w : ℂ} (hz : z ∈ Rect a b c d) (hw : w ∈ Rect a b c d)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t : ℂ) * z + (1 - t : ℝ) * w ∈ Rect a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨k1, k2, k3, k4⟩ := hw
  obtain ⟨t0, t1⟩ := ht
  simp only [Rect, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Problem 2(a): a continuous real-valued function on `[a, b] × [c, d]` takes every value
between `f(z)` and `f(w)` (use `g(t) = f(tz + (1 − t)w)`, `t ∈ [0, 1]`). -/
theorem problem2_a {a b c d : ℝ} {f : ℂ → ℝ} (hf : ContOn f (Rect a b c d)) {z w : ℂ}
    (hz : z ∈ Rect a b c d) (hw : w ∈ Rect a b c d) {y : ℝ} (hy : y ∈ Set.uIcc (f z) (f w)) :
    ∃ p ∈ Rect a b c d, f p = y := by
  set g : ℝ → ℝ := fun t => f ((t : ℂ) * z + (1 - t : ℝ) * w)
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    apply (contOn_iff_continuousOn.mp hf).comp (by fun_prop)
    intro t ht; exact rect_convex hz hw ht
  have h1 : g 1 = f z := by simp [g]
  have h0 : g 0 = f w := by simp [g]
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  rw [← h1, ← h0, Set.uIcc_comm] at hy
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (hu ▸ hg) hy
  exact ⟨_, rect_convex hz hw (hu ▸ ht), rfl⟩

/-- Problem 2(b): for complex-valued `f` this fails, even for the values on the segment from
`f(z)` to `f(w)`: `f(x + iy) = cos πx + i sin πx` on `[0, 1] × [0, 1]` has `f(0) = 1`,
`f(1) = −1`, but never takes the value `0 = ½f(0) + ½f(1)` (since `|f| = 1`). -/
theorem problem2_b : ∃ (f : ℂ → ℂ) (z w : ℂ), ContOn f (Rect 0 1 0 1) ∧ z ∈ Rect 0 1 0 1 ∧
    w ∈ Rect 0 1 0 1 ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Rect 0 1 0 1, f p ≠ (t : ℂ) * f z + (1 - t : ℝ) * f w := by
  refine ⟨fun z => ccis (Real.pi * z.re), 0, 1, ?_, ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩,
    ⟨by simp, by simp, le_rfl, zero_le_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [contOn_iff_continuousOn]
    exact (continuous_ccis.comp (by fun_prop)).continuousOn
  · intro p _ h
    have e : ((1 / 2 : ℝ) : ℂ) * ccis (Real.pi * (0 : ℂ).re) +
        ((1 - 1 / 2 : ℝ) : ℂ) * ccis (Real.pi * (1 : ℂ).re) = 0 := by
      rw [ccis_eq, ccis_eq]; simp; ring
    simp only at h
    rw [e] at h
    exact ccis_ne_zero _ h

/-! ## Problem 5 -/

/-- Problem 5(a), **two-dimensional Bolzano–Weierstrass**: an infinite subset `A` of
`[a, b] × [c, d]` has a limit point in `[a, b] × [c, d]`.  (We use the sequential form
`rect_bw`, obtained from Chapter 22's Bolzano–Weierstrass theorem applied first to real and
then to imaginary parts, in place of the hint's alternating bisection.) -/
theorem problem5_a {a b c d : ℝ} {A : Set ℂ} (hA : A ⊆ Rect a b c d) (hinf : A.Infinite) :
    ∃ z ∈ Rect a b c d, ∀ ε > 0, ∃ p ∈ A, ‖z - p‖ < ε ∧ z ≠ p := by
  let e := hinf.natEmbedding
  set s : ℕ → ℂ := fun n => (e n : ℂ)
  have hs : ∀ n, s n ∈ Rect a b c d := fun n => hA (e n).2
  have hinj : Function.Injective s := fun m n h => e.injective (Subtype.ext h)
  obtain ⟨φ, hφ, w, hw, hlim⟩ := rect_bw hs
  refine ⟨w, hw, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  -- among the two distinct points `s(φ(N+1))`, `s(φ(N+2))`, at most one equals `w`
  by_cases h1 : w = s (φ (N + 1))
  · refine ⟨s (φ (N + 2)), (e _).2, ?_, ?_⟩
    · rw [norm_sub_rev]; exact hN (N + 2) (by omega)
    · rw [h1]; intro h; exact absurd (hφ.injective (hinj h)) (by omega)
  · exact ⟨s (φ (N + 1)), (e _).2, by rw [norm_sub_rev]; exact hN (N + 1) (by omega), h1⟩

/-- Problem 5(b): a continuous (complex-valued) function on `[a, b] × [c, d]` is bounded
there (imitating Problem 22-31). -/
theorem problem5_b {a b c d : ℝ} {f : ℂ → ℂ} (hf : ContOn f (Rect a b c d)) :
    ∃ M, ∀ z ∈ Rect a b c d, ‖f z‖ ≤ M :=
  rect_bounded hf

/-- Problem 5(c): a real-valued continuous function on `[a, b] × [c, d]` takes on a maximum and
a minimum value there (the trick of Theorem 7-3). -/
theorem problem5_c {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℝ}
    (hf : ContOn f (Rect a b c d)) :
    (∃ z₀ ∈ Rect a b c d, ∀ z ∈ Rect a b c d, f z ≤ f z₀) ∧
    (∃ z₁ ∈ Rect a b c d, ∀ z ∈ Rect a b c d, f z₁ ≤ f z) :=
  ⟨rect_max hab hcd hf, rect_min hab hcd hf⟩

/-! ## Problem 8 -/

/-- Problem 8: if `f` is differentiable at `z`, then `f` is continuous at `z`. -/
theorem problem8 {f : ℂ → ℂ} {z : ℂ} (h : CDifferentiableAt f z) : ContAt f z := by
  obtain ⟨d, hd⟩ := h
  exact contAt_of_hasDeriv hd

/-! ## Problem 9 -/

/-- Restricting a limit at `0` to real `t`. -/
theorem lim_restrict_real {F : ℂ → ℂ} {d : ℂ} (h : Lim F 0 d) :
    Lim (fun t : ℝ => F t) 0 d := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have e : ‖(t : ℂ) - 0‖ = ‖t - 0‖ := by simp [Complex.norm_real]
  exact hd t (by rw [e]; exact ht) (by rw [e]; exact htd)

/-- Restricting a limit at `0` to imaginary `ti`. -/
theorem lim_restrict_imag {F : ℂ → ℂ} {d : ℂ} (h : Lim F 0 d) :
    Lim (fun t : ℝ => F (t * Complex.I)) 0 d := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have e : ‖(t : ℂ) * Complex.I - 0‖ = ‖t - 0‖ := by
    simp [Complex.norm_real]
  exact hd _ (by rw [e]; exact ht) (by rw [e]; exact htd)

/-- Problem 9(a): let `f = u + iv`.  For fixed `y₀`, with `g(x) = u(x + iy₀)` and
`h(x) = v(x + iy₀)`: if `f'(x₀ + iy₀) = α + iβ`, then `g'(x₀) = α` and `h'(x₀) = β`. -/
theorem problem9_a {f : ℂ → ℂ} {x₀ y₀ α β : ℝ}
    (hf : CHasDeriv f (x₀ + y₀ * Complex.I) (α + β * Complex.I)) :
    Chapter09.HasDerivAtPoint (fun x : ℝ => (f (x + y₀ * Complex.I)).re) x₀ α ∧
    Chapter09.HasDerivAtPoint (fun x : ℝ => (f (x + y₀ * Complex.I)).im) x₀ β := by
  set z₀ : ℂ := x₀ + y₀ * Complex.I
  have hr := theorem1'.mp (lim_restrict_real hf)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hr
  have e : ∀ t : ℝ, (((x₀ + t : ℝ) : ℂ) + y₀ * Complex.I) = z₀ + t := by
    intro t; push_cast; ring
  constructor
  · rw [Chapter09.HasDerivAtPoint, ← lim_iff_approachesLimit]
    convert hr.1 using 2 with t
    · rw [e, Complex.div_ofReal_re, Complex.sub_re]
    · ring
  · rw [Chapter09.HasDerivAtPoint, ← lim_iff_approachesLimit]
    convert hr.2 using 2 with t
    · rw [e, Complex.div_ofReal_im, Complex.sub_im]
    · ring

/-- Problem 9(b): with `k(y) = u(x₀ + iy)` and `l(y) = v(x₀ + iy)`, `l'(y₀) = α` and
`k'(y₀) = −β`. -/
theorem problem9_b {f : ℂ → ℂ} {x₀ y₀ α β : ℝ}
    (hf : CHasDeriv f (x₀ + y₀ * Complex.I) (α + β * Complex.I)) :
    Chapter09.HasDerivAtPoint (fun y : ℝ => (f (x₀ + y * Complex.I)).re) y₀ (-β) ∧
    Chapter09.HasDerivAtPoint (fun y : ℝ => (f (x₀ + y * Complex.I)).im) y₀ α := by
  set z₀ : ℂ := x₀ + y₀ * Complex.I
  -- `(f(z₀ + ti) − f(z₀))/t = i · (f(z₀ + ti) − f(z₀))/(ti) → i(α + iβ) = −β + iα`
  have h1 := lim_const_mul Complex.I (lim_restrict_imag hf)
  have e : ∀ t : ℝ, ((x₀ : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) = z₀ + t * Complex.I := by
    intro t; push_cast; ring
  have q : ∀ t : ℝ, t ≠ 0 → Complex.I * ((f (z₀ + t * Complex.I) - f z₀) / (t * Complex.I)) =
      (f (z₀ + t * Complex.I) - f z₀) / t := by
    intro t ht
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    field_simp
  have h2 : Lim (fun t : ℝ => (f (z₀ + t * Complex.I) - f z₀) / t) 0
      ((-β : ℝ) + (α : ℝ) * Complex.I) := by
    have hv : Complex.I * ((α : ℂ) + (β : ℂ) * Complex.I) = ((-β : ℝ) : ℂ) + (α : ℝ) * Complex.I := by
      push_cast; linear_combination (β : ℂ) * Complex.I_sq
    rw [hv] at h1
    exact lim_congr one_pos (fun t ht _ => q t (by simpa using ht)) h1
  have hr := theorem1'.mp h2
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hr
  constructor
  · rw [Chapter09.HasDerivAtPoint, ← lim_iff_approachesLimit]
    convert hr.1 using 2 with t
    · rw [e, Complex.div_ofReal_re, Complex.sub_re]
    · ring
  · rw [Chapter09.HasDerivAtPoint, ← lim_iff_approachesLimit]
    convert hr.2 using 2 with t
    · rw [e, Complex.div_ofReal_im, Complex.sub_im]
    · ring

/-- Problem 9(c): if `f'(z) = 0` for all `z`, then `f` is constant. -/
theorem problem9_c {f : ℂ → ℂ} (hf : ∀ z, CHasDeriv f z 0) (z w : ℂ) : f z = f w := by
  have h0 : ∀ x y : ℝ, CHasDeriv f (x + y * Complex.I) ((0 : ℝ) + (0 : ℝ) * Complex.I) := by
    intro x y; simpa using hf (x + y * Complex.I)
  -- along horizontal lines `u, v` are constant (9(a)); along vertical lines too (9(b))
  have hx : ∀ y x x' : ℝ, f (x + y * Complex.I) = f (x' + y * Complex.I) := by
    intro y x x'
    have hu := Chapter11.const_of_deriv_zero (f := fun x : ℝ => (f (x + y * Complex.I)).re)
      (fun x => (problem9_a (h0 x y)).1) x x'
    have hv := Chapter11.const_of_deriv_zero (f := fun x : ℝ => (f (x + y * Complex.I)).im)
      (fun x => (problem9_a (h0 x y)).2) x x'
    exact Complex.ext hu hv
  have hy : ∀ x y y' : ℝ, f (x + y * Complex.I) = f (x + y' * Complex.I) := by
    intro x y y'
    have hu := Chapter11.const_of_deriv_zero (f := fun y : ℝ => (f (x + y * Complex.I)).re)
      (fun y => by simpa using (problem9_b (h0 x y)).1) y y'
    have hv := Chapter11.const_of_deriv_zero (f := fun y : ℝ => (f (x + y * Complex.I)).im)
      (fun y => (problem9_b (h0 x y)).2) y y'
    exact Complex.ext hu hv
  have key : ∀ u : ℂ, f u = f 0 := by
    intro u
    rw [← Complex.re_add_im u, hx u.im u.re 0, hy 0 u.im 0]
    simp
  rw [key z, key w]

/-! ## Problem 3 -/

section Problem3
open Polynomial

/-- `Xⁿ + aₙ₋₁Xⁿ⁻¹ + ⋯ + a₀` is monic of degree `n` (over any nontrivial commutative ring). -/
theorem monic_form {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (a : ℕ → R) :
    (X ^ n + ∑ k ∈ Finset.range n, C (a k) * X ^ k : R[X]).Monic ∧
    (X ^ n + ∑ k ∈ Finset.range n, C (a k) * X ^ k : R[X]).natDegree = n := by
  have hs : (∑ k ∈ Finset.range n, C (a k) * X ^ k : R[X]).degree < n := by
    rw [Finset.sum_range (fun k => C (a k) * X ^ k)]
    exact degree_sum_fin_lt (fun i : Fin n => a i)
  refine ⟨monic_X_pow_add hs, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

/-- A monic complex polynomial with a root found by Theorem 2. -/
theorem monic_root {P : ℂ[X]} (hm : P.Monic) (hd : 0 < P.natDegree) : ∃ r, P.IsRoot r := by
  obtain ⟨r, hr⟩ := theorem2 hd (fun k => P.coeff k)
  refine ⟨r, ?_⟩
  have h := hm.as_sum
  show P.eval r = 0
  rw [h]; simpa [eval_finsetSum] using hr

/-- Every monic complex polynomial of degree `n` is `(z − z₁)⋯(z − zₙ)`. -/
theorem monic_factor : ∀ (n : ℕ) (P : ℂ[X]), P.Monic → P.natDegree = n →
    ∃ zs : Fin n → ℂ, ∀ z, P.eval z = ∏ i, (z - zs i)
  | 0, P, hm, hd => ⟨Fin.elim0, fun z => by rw [eq_one_of_monic_natDegree_zero hm hd]; simp⟩
  | n + 1, P, hm, hd => by
    obtain ⟨r, hr⟩ := monic_root hm (by omega)
    set Q := P /ₘ (X - C r)
    have hPQ : (X - C r) * Q = P := mul_divByMonic_eq_iff_isRoot.mpr hr
    have hQm : Q.Monic := (monic_X_sub_C r).of_mul_monic_left (by rw [hPQ]; exact hm)
    have hQd : Q.natDegree = n := by
      have := (monic_X_sub_C r).natDegree_mul hQm
      rw [hPQ, hd, natDegree_X_sub_C] at this; omega
    obtain ⟨zs, hzs⟩ := monic_factor n Q hQm hQd
    refine ⟨Fin.cons r zs, fun z => ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hzs, ← hPQ, eval_mul]; simp

/-- Problem 3(a): if `a₀, …, aₙ₋₁` are any complex numbers, there are complex numbers
`z₁, …, zₙ` (not necessarily distinct) with `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀ = ∏ᵢ (z − zᵢ)`. -/
theorem problem3_a (n : ℕ) (a : ℕ → ℂ) :
    ∃ zs : Fin n → ℂ, ∀ z : ℂ, z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k = ∏ i, (z - zs i) := by
  obtain ⟨zs, h⟩ := monic_factor n (monicP n a) (monicP_monic n a) (monicP_natDegree n a)
  exact ⟨zs, fun z => by rw [← h, monicP_eval]; rfl⟩

/-- The real quadratic `X² − 2aX + (a² + b²)` of Problem 25-7(b). -/
def quad (a b : ℝ) : ℝ[X] := X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2)

theorem quad_monic (a b : ℝ) : (quad a b).Monic := by unfold quad; monicity!

theorem quad_natDegree (a b : ℝ) : (quad a b).natDegree = 2 := by unfold quad; compute_degree!

theorem quad_eval (a b x : ℝ) : (quad a b).eval x = (x - a) ^ 2 + b ^ 2 := by
  simp [quad]; ring

/-- A monic real polynomial of positive degree has a real root or is divisible by a real
quadratic `X² − 2aX + (a² + b²)`, `b ≠ 0`: take a complex root (Theorem 2) and, if it is not
real, apply Problem 25-7(b). -/
theorem real_root_or_quad {P : ℝ[X]} (hm : P.Monic) (hd : 0 < P.natDegree) :
    (∃ x, P.IsRoot x) ∨ ∃ a b, b ≠ 0 ∧ quad a b ∣ P := by
  set n := P.natDegree
  obtain ⟨z, hz⟩ := theorem2 hd (fun k => (P.coeff k : ℂ))
  have hsum := hm.as_sum
  by_cases him : z.im = 0
  · left
    refine ⟨z.re, ?_⟩
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    show P.eval z.re = 0
    have : ((P.eval z.re : ℝ) : ℂ) = 0 := by
      rw [hsum]; rw [hz'] at hz; simpa [eval_finsetSum] using hz
    exact_mod_cast this
  · right
    refine ⟨z.re, z.im, him, ?_⟩
    have hroot : Chapter25.rpoly n (fun k => P.coeff k) ⟨z.re, z.im⟩ = 0 := by
      apply Chapter25.SpivakComplex.toC.injective
      rw [map_zero, ← hz]
      simp only [Chapter25.rpoly, map_add, map_sum, map_mul, map_pow,
        Chapter25.SpivakComplex.toC_ofReal]
      congr 2
    have := Chapter25.problem7_b n (fun k => P.coeff k) him hroot
    have e : Chapter25.rpolyP n (fun k => P.coeff k) = P := by
      rw [Chapter25.rpolyP]; exact hsum.symm
    rwa [e] at this

/-- Problem 3(b): if `a₀, …, aₙ₋₁` are real, then `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀` is a product of
linear factors `z + a` and quadratic factors `z² + az + b` with real coefficients. -/
theorem real_factor : ∀ (n : ℕ) (P : ℝ[X]), P.Monic → P.natDegree = n →
    ∃ (L : List ℝ) (Q : List (ℝ × ℝ)),
      P = (L.map fun a => X + C a).prod * (Q.map fun q => X ^ 2 + C q.1 * X + C q.2).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hm hd
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact ⟨[], [], by rw [eq_one_of_monic_natDegree_zero hm (hd.trans h0)]; simp⟩
    · rcases real_root_or_quad hm (hd ▸ hpos) with ⟨x, hx⟩ | ⟨a, b, hb, hdvd⟩
      · set Q := P /ₘ (X - C x)
        have hPQ : (X - C x) * Q = P := mul_divByMonic_eq_iff_isRoot.mpr hx
        have hQm : Q.Monic := (monic_X_sub_C x).of_mul_monic_left (by rw [hPQ]; exact hm)
        have hQd : Q.natDegree = n - 1 := by
          have := (monic_X_sub_C x).natDegree_mul hQm
          rw [hPQ, hd, natDegree_X_sub_C] at this; omega
        obtain ⟨L, Qs, h⟩ := ih (n - 1) (by omega) Q hQm hQd
        refine ⟨(-x) :: L, Qs, ?_⟩
        rw [List.map_cons, List.prod_cons, ← hPQ, h]
        simp only [map_neg, ← sub_eq_add_neg]; ring
      · obtain ⟨Q, hPQ⟩ := hdvd
        have hQm : Q.Monic := (quad_monic a b).of_mul_monic_left (by rw [← hPQ]; exact hm)
        have hQd : Q.natDegree = n - 2 := by
          have := (quad_monic a b).natDegree_mul hQm
          rw [← hPQ, hd, quad_natDegree] at this; omega
        obtain ⟨L, Qs, h⟩ := ih (n - 2) (by omega) Q hQm hQd
        refine ⟨L, (-(2 * a), a ^ 2 + b ^ 2) :: Qs, ?_⟩
        rw [List.map_cons, List.prod_cons, hPQ, h, quad]
        simp only [map_neg, neg_mul, ← sub_eq_add_neg]; ring

theorem problem3_b (n : ℕ) (a : ℕ → ℝ) :
    ∃ (L : List ℝ) (Q : List (ℝ × ℝ)),
      (X ^ n + ∑ k ∈ Finset.range n, C (a k) * X ^ k : ℝ[X]) =
        (L.map fun a => X + C a).prod * (Q.map fun q => X ^ 2 + C q.1 * X + C q.2).prod :=
  real_factor n _ (monic_form n a).1 (monic_form n a).2

end Problem3

/-! ## Problem 4 -/

section Problem4
open Polynomial

/-- A real polynomial is a *sum of squares* if it is `h₁² + ⋯ + hₘ²` with real `hᵢ`. -/
def IsSOS (f : ℝ[X]) : Prop := ∃ (m : ℕ) (h : Fin m → ℝ[X]), f = ∑ i, h i ^ 2

/-- Problem 4(a): a sum of squares `f` has `f(x) ≥ 0` for all `x`. -/
theorem problem4_a {f : ℝ[X]} (hf : IsSOS f) (x : ℝ) : 0 ≤ f.eval x := by
  obtain ⟨m, h, rfl⟩ := hf
  rw [eval_finset_sum]
  exact Finset.sum_nonneg fun i _ => by rw [eval_pow]; positivity

/-- Problem 4(b): if `f` and `g` are sums of squares, so is `f · g`
(`(Σ hᵢ²)(Σ kⱼ²) = Σ (hᵢkⱼ)²`). -/
theorem problem4_b {f g : ℝ[X]} (hf : IsSOS f) (hg : IsSOS g) : IsSOS (f * g) := by
  obtain ⟨m, h, rfl⟩ := hf
  obtain ⟨n, k, rfl⟩ := hg
  refine ⟨m * n, fun i => h (finProdFinEquiv.symm i).1 * k (finProdFinEquiv.symm i).2, ?_⟩
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type'
    (f := fun i j => h i ^ 2 * k j ^ 2)]
  rw [← Equiv.sum_comp finProdFinEquiv.symm]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_pow]

theorem isSOS_sq (p : ℝ[X]) : IsSOS (p ^ 2) := ⟨1, fun _ => p, by simp⟩

theorem isSOS_const {c : ℝ} (hc : 0 ≤ c) : IsSOS (C c) :=
  ⟨1, fun _ => C √c, by simp [← C_pow, Real.sq_sqrt hc]⟩

theorem isSOS_zero : IsSOS 0 := ⟨0, Fin.elim0, by simp⟩

theorem isSOS_quad (a b : ℝ) : IsSOS (quad a b) :=
  ⟨2, ![X - C a, C b], by
    simp only [quad, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring⟩

/-- If a polynomial is positive at `r`, it is positive near `r`. -/
theorem pos_near (P : ℝ[X]) {r : ℝ} (h : 0 < P.eval r) :
    ∃ ε > 0, ∀ y, |y - r| < ε → 0 < P.eval y := by
  have := (P.continuous.continuousAt (x := r)).eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, hd⟩ := Metric.eventually_nhds_iff.mp this
  exact ⟨ε, hε, fun y hy => hd (by rwa [Real.dist_eq])⟩

/-- The key step: a root `r` of a polynomial `f ≥ 0` has even multiplicity;
`f = (X − r)² h` with `h ≥ 0`. -/
theorem double_root {f : ℝ[X]} (hf : ∀ x, 0 ≤ f.eval x) {r : ℝ} (hr : f.IsRoot r) :
    ∃ h : ℝ[X], f = (X - C r) ^ 2 * h ∧ ∀ x, 0 ≤ h.eval x := by
  set f₁ := f /ₘ (X - C r)
  have hf₁ : (X - C r) * f₁ = f := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hev : ∀ x, f.eval x = (x - r) * f₁.eval x := fun x => by
    rw [← hf₁, eval_mul]; simp
  -- `f₁(r) = 0`, otherwise `f` changes sign at `r`
  have h1 : f₁.IsRoot r := by
    show f₁.eval r = 0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨ε, hε, hd⟩ := pos_near (-f₁) (by rw [eval_neg]; linarith)
      have := hd (r + ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      rw [eval_neg] at this
      have := hf (r + ε / 2); rw [hev] at this; nlinarith
    · obtain ⟨ε, hε, hd⟩ := pos_near f₁ hpos
      have := hd (r - ε / 2) (by rw [abs_of_neg (by linarith)]; linarith)
      have := hf (r - ε / 2); rw [hev] at this; nlinarith
  set h := f₁ /ₘ (X - C r)
  have hh : (X - C r) * h = f₁ := mul_divByMonic_eq_iff_isRoot.mpr h1
  have hfe : f = (X - C r) ^ 2 * h := by rw [← hf₁, ← hh]; ring
  have hev2 : ∀ x, f.eval x = (x - r) ^ 2 * h.eval x := fun x => by
    rw [hfe, eval_mul]; simp
  have away : ∀ y, y ≠ r → 0 ≤ h.eval y := fun y hy => by
    have h1 := hf y
    rw [hev2] at h1
    have : 0 < (y - r) ^ 2 := by have := sub_ne_zero.mpr hy; positivity
    by_contra hn; push Not at hn; nlinarith
  refine ⟨h, hfe, fun x => ?_⟩
  by_cases hx : x = r
  · subst hx
    by_contra hneg
    push Not at hneg
    obtain ⟨ε, hε, hd⟩ := pos_near (-h) (by rw [eval_neg]; linarith)
    have hy := hd (x + ε / 2) (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    rw [eval_neg] at hy
    have := away (x + ε / 2) (by intro h'; linarith)
    linarith
  · exact away x hx

theorem natDegree_lt_of_mul {q h : ℝ[X]} (hq : 1 ≤ q.natDegree) (hh : h ≠ 0) (hq0 : q ≠ 0) :
    h.natDegree < (q * h).natDegree := by
  rw [natDegree_mul hq0 hh]; omega

/-- Problem 4(c): if `f(x) ≥ 0` for all `x`, then `f` is a sum of squares.  (Real roots have
even multiplicity (`double_root`); if there is no real root, a complex root gives a positive
quadratic factor by Problem 3(b)/25-7.) -/
theorem problem4_c : ∀ (n : ℕ) (f : ℝ[X]), f.natDegree = n → (∀ x, 0 ≤ f.eval x) → IsSOS f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hd hf
    by_cases hf0 : f = 0
    · rw [hf0]; exact isSOS_zero
    by_cases hroot : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := hroot
      obtain ⟨h, hfe, hh⟩ := double_root hf hr
      have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [hfe, h0, mul_zero])
      have hq0 : (X - C r) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero r)
      have hlt : h.natDegree < n := by
        rw [← hd, hfe]
        exact natDegree_lt_of_mul (by rw [natDegree_pow, natDegree_X_sub_C]; norm_num) hh0 hq0
      rw [hfe]
      exact problem4_b (isSOS_sq _) (ih _ hlt h rfl hh)
    · push Not at hroot
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [eq_C_of_natDegree_eq_zero (hd.trans h0)]
        apply isSOS_const
        have := hf 0
        rwa [eq_C_of_natDegree_eq_zero (hd.trans h0), eval_C] at this
      · -- normalize: `g = f / lc(f)` is monic
        set c := f.leadingCoeff
        have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hf0
        set g := C c⁻¹ * f
        have hgm : g.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc)
        have hgd : g.natDegree = n := by rw [natDegree_C_mul (inv_ne_zero hc), hd]
        have hfg : f = C c * g := by
          simp only [g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
        rcases real_root_or_quad hgm (by omega) with ⟨x, hx⟩ | ⟨a, b, hb, hdvd⟩
        · exfalso; apply hroot x
          rw [hfg, IsRoot, eval_mul, hx.eq_zero, mul_zero]
        · obtain ⟨k, hk⟩ := hdvd
          set h := C c * k
          have hfe : f = quad a b * h := by rw [hfg, hk]; ring
          have hq : ∀ x, 0 < (quad a b).eval x := fun x => by
            rw [quad_eval]; have := sq_pos_of_ne_zero hb; positivity
          have hh : ∀ x, 0 ≤ h.eval x := by
            intro x
            have h1 := hf x
            rw [hfe, eval_mul] at h1
            by_contra hn; push Not at hn; nlinarith [hq x]
          have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [hfe, h0, mul_zero])
          have hlt : h.natDegree < n := by
            rw [← hd, hfe]
            exact natDegree_lt_of_mul (by rw [quad_natDegree]; norm_num) hh0
              (quad_monic a b).ne_zero
          rw [hfe]
          exact problem4_b (isSOS_quad a b) (ih _ hlt h rfl hh)

/-- The hint of Problem 4(c): if `f ≥ 0` and `f = (X − a)ᵏ g` with `g(a) ≠ 0`, then `k` is
even ... -/
theorem problem4_c_even : ∀ (k : ℕ) {f g : ℝ[X]} {a : ℝ}, (∀ x, 0 ≤ f.eval x) →
    f = (X - C a) ^ k * g → g.eval a ≠ 0 → Even k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f g a hf hfe hg
    rcases k with _ | _ | j
    · exact ⟨0, rfl⟩
    · exfalso
      obtain ⟨h, hh, -⟩ := double_root hf (show f.IsRoot a by rw [IsRoot, hfe]; simp)
      rw [hfe, pow_one, pow_two, mul_assoc] at hh
      have := mul_left_cancel₀ (X_sub_C_ne_zero a) hh
      apply hg; rw [this]; simp
    · obtain ⟨h, hh, hpos⟩ := double_root hf (show f.IsRoot a by rw [IsRoot, hfe]; simp)
      rw [hfe, show j + 1 + 1 = 2 + j by omega, pow_add, mul_assoc] at hh
      have := mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero a)) hh
      have hj := ih j (by omega) (f := h) (g := g) (a := a) hpos this.symm hg
      rw [show j + 1 + 1 = j + 2 by omega]
      exact hj.add even_two

/-- ... and `g > 0` wherever the other factor has no root: if `f = p · g ≥ 0` where `p ≥ 0`
vanishes only at finitely many points and `g` has no real root, then `g(x) > 0` for all `x`. -/
theorem problem4_c_pos {f p g : ℝ[X]} (hf : ∀ x, 0 ≤ f.eval x) (hfe : f = p * g)
    (hp0 : p ≠ 0) (hp : ∀ x, 0 ≤ p.eval x) (hg : ∀ x, g.eval x ≠ 0) (x : ℝ) : 0 < g.eval x := by
  rcases lt_or_gt_of_ne (hg x) with hneg | hpos
  · exfalso
    obtain ⟨ε, hε, hd⟩ := pos_near (-g) (by rw [eval_neg]; linarith)
    -- `p` has only finitely many roots, so some `y` near `x` has `p(y) > 0`
    have hfin : {y | p.IsRoot y}.Finite := by
      apply (p.roots.toFinset.finite_toSet).subset
      intro y hy; simpa [mem_roots hp0] using hy
    obtain ⟨y, hy, hyr⟩ := (Set.Ioo_infinite (show x < x + ε by linarith)).exists_notMem_finset
      hfin.toFinset
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, IsRoot] at hyr
    have hpy : 0 < p.eval y := lt_of_le_of_ne (hp y) (Ne.symm hyr)
    have hgy := hd y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
    rw [eval_neg] at hgy
    have := hf y
    rw [hfe, eval_mul] at this
    nlinarith
  · exact hpos

end Problem4

/-! ## Problem 6: an elementary proof that `zⁿ = c` is solvable -/

/-- The explicit square root of Problem 6(a):
`√((|c| + Re c)/2) + i · sgn(Im c) · √((|c| − Re c)/2)`. -/
def sqrtExplicit (c : ℂ) : ℂ :=
  ⟨√((‖c‖ + c.re) / 2), (if 0 ≤ c.im then 1 else -1) * √((‖c‖ - c.re) / 2)⟩

/-- Problem 6(a): an explicit computation shows that `z² − c = 0` has a solution for every
complex `c`. -/
theorem problem6_a (c : ℂ) : sqrtExplicit c ^ 2 = c := by
  have hre := Complex.abs_re_le_norm c
  have hA : 0 ≤ (‖c‖ + c.re) / 2 := by linarith [neg_abs_le c.re]
  have hB : 0 ≤ (‖c‖ - c.re) / 2 := by linarith [le_abs_self c.re]
  have hn := norm_sq_re_im c
  set σ : ℝ := if 0 ≤ c.im then 1 else -1
  have hσ : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσim : σ * |c.im| = c.im := by
    simp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hAB : √((‖c‖ + c.re) / 2) * √((‖c‖ - c.re) / 2) = |c.im| / 2 := by
    rw [← Real.sqrt_mul hA, show (‖c‖ + c.re) / 2 * ((‖c‖ - c.re) / 2) = (c.im / 2) ^ 2 by
      nlinarith, Real.sqrt_sq_eq_abs, abs_div, abs_two]
  apply Complex.ext
  · simp only [sqrtExplicit, sq, Complex.mul_re]
    have h1 := Real.mul_self_sqrt hA
    have h2 := Real.mul_self_sqrt hB
    have : σ * √((‖c‖ - c.re) / 2) * (σ * √((‖c‖ - c.re) / 2)) =
        (σ * σ) * (√((‖c‖ - c.re) / 2) * √((‖c‖ - c.re) / 2)) := by ring
    rw [this, hσ, h1, h2]; ring
  · simp only [sqrtExplicit, sq, Complex.mul_im]
    have : √((‖c‖ + c.re) / 2) * (σ * √((‖c‖ - c.re) / 2)) +
        σ * √((‖c‖ - c.re) / 2) * √((‖c‖ + c.re) / 2) =
        2 * σ * (√((‖c‖ + c.re) / 2) * √((‖c‖ - c.re) / 2)) := by ring
    rw [this, hAB]; linear_combination hσim

/-- Problem 6(b): the solution of `zⁿ − c = 0` reduces to the case of odd `n` (write
`n = 2k` and take a square root of a solution of `wᵏ = c`). -/
theorem problem6_b (hsq : ∀ c : ℂ, ∃ z, z ^ 2 = c)
    (hodd : ∀ m : ℕ, Odd m → ∀ c : ℂ, ∃ z, z ^ m = c) :
    ∀ n : ℕ, 0 < n → ∀ c : ℂ, ∃ z, z ^ n = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn c
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
    · obtain ⟨w, hw⟩ := ih k (by omega) (by omega) c
      obtain ⟨z, hz⟩ := hsq w
      exact ⟨z, by rw [hk, ← two_mul, pow_mul, hz, hw]⟩
    · exact hodd n ho c

/-- The coefficients of `g(z) = (z + z₀)ⁿ − c = Σ cₖ zᵏ`. -/
def shiftCoeff (n : ℕ) (c z₀ : ℂ) (k : ℕ) : ℂ :=
  z₀ ^ (n - k) * (n.choose k : ℂ) - if k = 0 then c else 0

theorem shiftCoeff_sum (n : ℕ) (c z₀ w : ℂ) :
    ∑ k ∈ Finset.range (n + 1), shiftCoeff n c z₀ k * w ^ k = (w + z₀) ^ n - c := by
  rw [add_pow]
  simp only [shiftCoeff, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0]
  simp only [Finset.mem_range, show 0 < n + 1 by omega, if_true, pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Problem 6(c): if the minimum absolute value of `f(z) = zⁿ − c` occurs at `z₀ ≠ 0`, then
the integer `m` of the proof of Theorem 2 is `1` (the coefficient of `z` in
`g(z) = f(z + z₀)` is `n z₀ⁿ⁻¹ ≠ 0`), so `γ = −α/β` needs no root extraction, and the rest of
the proof shows `f(z₀) = 0`. -/
theorem problem6_c {n : ℕ} (hn : 0 < n) {c z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hmin : ∀ z, ‖z₀ ^ n - c‖ ≤ ‖z ^ n - c‖) :
    shiftCoeff n c z₀ 1 = n * z₀ ^ (n - 1) ∧ shiftCoeff n c z₀ 1 ≠ 0 ∧ z₀ ^ n = c := by
  have h1 : shiftCoeff n c z₀ 1 = n * z₀ ^ (n - 1) := by simp [shiftCoeff]; ring
  have hβ : shiftCoeff n c z₀ 1 ≠ 0 := by
    rw [h1]; exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hz₀)
  refine ⟨h1, hβ, ?_⟩
  by_contra hne
  have hα : shiftCoeff n c z₀ 0 ≠ 0 := by simp [shiftCoeff]; exact sub_ne_zero.mpr hne
  obtain ⟨t, -, -, ht⟩ := decrease (N := n) (shiftCoeff n c z₀) le_rfl hn
    (fun k hk hk1 => by omega) hβ hα (γ := -shiftCoeff n c z₀ 0 / shiftCoeff n c z₀ 1)
    (by rw [pow_one])
  rw [shiftCoeff_sum] at ht
  have h0 : shiftCoeff n c z₀ 0 = z₀ ^ n - c := by simp [shiftCoeff]
  rw [h0] at ht
  exact absurd (hmin _) (not_le.mpr ht)

/-- For odd `n`, `(δi)ⁿ = ±δⁿ i`, and `(−δi)ⁿ = −(δi)ⁿ`: the four points `±δ, ±δi` go under
`f(z) = zⁿ − c` into `−c ± δⁿ` and `−c ± δⁿ i`. -/
theorem problem6_d_images {n : ℕ} (hn : Odd n) (c : ℂ) (δ : ℝ) :
    (δ : ℂ) ^ n - c = -c + ((δ ^ n : ℝ) : ℂ) ∧ (-(δ : ℂ)) ^ n - c = -c - ((δ ^ n : ℝ) : ℂ) ∧
    (((δ : ℂ) * Complex.I) ^ n - c = -c + ((δ ^ n : ℝ) : ℂ) * Complex.I ∧
      (-((δ : ℂ) * Complex.I)) ^ n - c = -c - ((δ ^ n : ℝ) : ℂ) * Complex.I ∨
     ((δ : ℂ) * Complex.I) ^ n - c = -c - ((δ ^ n : ℝ) : ℂ) * Complex.I ∧
      (-((δ : ℂ) * Complex.I)) ^ n - c = -c + ((δ ^ n : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨k, rfl⟩ := hn
  have hI : Complex.I ^ (2 * k + 1) = (-1) ^ k * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
  refine ⟨by push_cast; ring, by rw [Odd.neg_pow ⟨k, rfl⟩]; push_cast; ring, ?_⟩
  rw [Odd.neg_pow ⟨k, rfl⟩, mul_pow, hI]
  rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h]
  · left; push_cast; constructor <;> ring
  · right; push_cast; constructor <;> ring

/-- Problem 6(d): if `n` is odd and `c ≠ 0`, then for small `δ > 0` one of `±δ, ±δi` gives
`|f| = |zⁿ − c|` smaller than `|f(0)| = |−c|`; so the minimum of `|f|` is not at `0`. -/
theorem problem6_d {n : ℕ} (hn : Odd n) {c : ℂ} (hc : c ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ z ∈ ({(δ : ℂ), -(δ : ℂ), (δ : ℂ) * Complex.I, -((δ : ℂ) * Complex.I)} :
      Set ℂ), ‖z ^ n - c‖ < ‖(0 : ℂ) ^ n - c‖ := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [zero_pow hn0, zero_sub, norm_neg]
  have lt_of_sq : ∀ w : ℂ, ‖w‖ ^ 2 < ‖c‖ ^ 2 → ‖w‖ < ‖c‖ :=
    fun w h => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  have hc2 := norm_sq_re_im c
  by_cases hre : c.re ≠ 0
  · set δ := min 1 |c.re|
    have hδ : 0 < δ := lt_min one_pos (abs_pos.mpr hre)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    set t := δ ^ n
    have ht : 0 < t := pow_pos hδ n
    have htδ : t ≤ |c.re| := by
      calc t ≤ δ := pow_le_of_le_one hδ.le hδ1 hn0
        _ ≤ |c.re| := min_le_right _ _
    obtain ⟨e1, e2, -⟩ := problem6_d_images hn c δ
    refine ⟨δ, hδ, ?_⟩
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · refine ⟨-(δ : ℂ), by simp, lt_of_sq _ ?_⟩
      rw [e2, norm_sq_re_im, hc2]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_im,
        Complex.neg_im, Complex.ofReal_im]
      rw [abs_of_neg hneg] at htδ
      nlinarith
    · refine ⟨(δ : ℂ), by simp, lt_of_sq _ ?_⟩
      rw [e1, norm_sq_re_im, hc2]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.add_im,
        Complex.neg_im, Complex.ofReal_im]
      rw [abs_of_pos hpos] at htδ
      nlinarith
  · push Not at hre
    have him : c.im ≠ 0 := by
      intro h; exact hc (Complex.ext hre h)
    set δ := min 1 |c.im|
    have hδ : 0 < δ := lt_min one_pos (abs_pos.mpr him)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    set t := δ ^ n
    have ht : 0 < t := pow_pos hδ n
    have htδ : t ≤ |c.im| := by
      calc t ≤ δ := pow_le_of_le_one hδ.le hδ1 hn0
        _ ≤ |c.im| := min_le_right _ _
    obtain ⟨-, -, e3⟩ := problem6_d_images hn c δ
    refine ⟨δ, hδ, ?_⟩
    -- `|−c ± t i|² = Re(c)² + (Im(c) ∓ t)²`; pick the sign of `Im c`
    have plus : ‖-c + (t : ℂ) * Complex.I‖ ^ 2 = c.re ^ 2 + (c.im - t) ^ 2 := by
      rw [norm_sq_re_im]; simp; ring
    have minus : ‖-c - (t : ℂ) * Complex.I‖ ^ 2 = c.re ^ 2 + (c.im + t) ^ 2 := by
      rw [norm_sq_re_im]; simp; ring
    have hp : 0 < c.im → ‖-c + (t : ℂ) * Complex.I‖ < ‖c‖ := fun h => by
      apply lt_of_sq; rw [plus, hc2]; rw [abs_of_pos h] at htδ; nlinarith
    have hm : c.im < 0 → ‖-c - (t : ℂ) * Complex.I‖ < ‖c‖ := fun h => by
      apply lt_of_sq; rw [minus, hc2]; rw [abs_of_neg h] at htδ; nlinarith
    rcases e3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases lt_or_gt_of_ne him with h | h
    · exact ⟨-((δ : ℂ) * Complex.I), by simp, by rw [a2]; exact hm h⟩
    · exact ⟨(δ : ℂ) * Complex.I, by simp, by rw [a1]; exact hp h⟩
    · exact ⟨(δ : ℂ) * Complex.I, by simp, by rw [a1]; exact hm h⟩
    · exact ⟨-((δ : ℂ) * Complex.I), by simp, by rw [a2]; exact hp h⟩

/-- Problem 6: the elementary proof.  Every equation `zⁿ = c` (`n ≥ 1`) has a solution, proved
from (a)–(d) and the minimum theorem for rectangles (via `fta_min`), without Theorem 25-2 or
trigonometric functions. -/
theorem problem6 : ∀ n : ℕ, 0 < n → ∀ c : ℂ, ∃ z, z ^ n = c := by
  apply problem6_b (fun c => ⟨_, problem6_a c⟩)
  intro n hn c
  have hn0 : 0 < n := by obtain ⟨k, rfl⟩ := hn; omega
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, zero_pow hn0.ne']⟩
  set a : ℕ → ℂ := fun k => if k = 0 then -c else 0
  have hf : ∀ z, monicPoly n a z = z ^ n - c := by
    intro z
    simp only [monicPoly, a, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hn0,
      if_true, pow_zero, mul_one]
    ring
  obtain ⟨z₀, hz₀⟩ := fta_min hn0 a
  simp only [hf] at hz₀
  by_cases h0 : z₀ = 0
  · exfalso
    obtain ⟨δ, -, z, -, hz⟩ := problem6_d hn hc
    rw [← h0] at hz
    exact absurd (hz₀ z) (not_le.mpr hz)
  · exact ⟨z₀, (problem6_c hn0 h0 hz₀).2.2⟩

/-! ## Problem 7 -/

section Problem7
variable {ι : Type*} [DecidableEq ι]

/-- `f(z) = (z − z₁)^{m₁} ⋯ (z − z_k)^{m_k}`. -/
def prodPoly (s : Finset ι) (zs : ι → ℂ) (m : ι → ℕ) (z : ℂ) : ℂ := ∏ α ∈ s, (z - zs α) ^ m α

/-- The derivative of `(z − w)ᵐ` is `(z − w)ᵐ · m (z − w)⁻¹` for `z ≠ w`. -/
theorem cHasDeriv_factor (w : ℂ) (m : ℕ) {z : ℂ} (hz : z ≠ w) :
    CHasDeriv (fun u => (u - w) ^ m) z ((z - w) ^ m * (m * (z - w)⁻¹)) := by
  have h := cHasDeriv_comp (f := fun u => u ^ m) (g := fun u => u - w)
    (cHasDeriv_pow m (z - w)) (cHasDeriv_sub (cHasDeriv_id z) (cHasDeriv_const w z))
  convert h using 1
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hz
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]; field_simp; ring

/-- Problem 7(a): `f'(z) = (z − z₁)^{m₁} ⋯ (z − z_k)^{m_k} · Σₐ mₐ (z − zₐ)⁻¹` (for `z` different
from all `zₐ`). -/
theorem problem7_a (s : Finset ι) (zs : ι → ℂ) (m : ι → ℕ) {z : ℂ} (hz : ∀ α ∈ s, z ≠ zs α) :
    CHasDeriv (prodPoly s zs m) z (prodPoly s zs m z * ∑ α ∈ s, (m α : ℂ) * (z - zs α)⁻¹) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : prodPoly (∅ : Finset ι) zs m = fun _ => 1 := by funext u; simp [prodPoly]
    rw [e]; simpa using cHasDeriv_const 1 z
  | insert j s hj ih =>
    have ih' := ih fun α hα => hz α (Finset.mem_insert_of_mem hα)
    have hfun : prodPoly (insert j s) zs m = fun u => (u - zs j) ^ m j * prodPoly s zs m u := by
      funext u; simp [prodPoly, Finset.prod_insert hj]
    rw [hfun]
    have := cHasDeriv_mul (cHasDeriv_factor (zs j) (m j) (hz j (Finset.mem_insert_self _ _))) ih'
    convert this using 1
    rw [Finset.sum_insert hj]; ring

/-- Problem 7(b): let `g(z) = Σₐ mₐ (z − zₐ)⁻¹` (all `mₐ ≥ 1`).  If `g(z) = 0`, then
`z₁, …, z_k` cannot all lie (strictly) on the same side of a straight line through `z`; the
line through `z` in the direction `u ≠ 0` has the sides `Im((w − z)/u) > 0` and `< 0`.  (Uses
Problem 25-11.) -/
theorem problem7_b (s : Finset ι) (hs : s.Nonempty) (zs : ι → ℂ) (m : ι → ℕ)
    (hm : ∀ α ∈ s, 1 ≤ m α) {z : ℂ} (hg : ∑ α ∈ s, (m α : ℂ) * (z - zs α)⁻¹ = 0) :
    ¬ ∃ u : ℂ, u ≠ 0 ∧ ∀ α ∈ s, 0 < ((zs α - z) / u).im := by
  rintro ⟨u, hu, hside⟩
  open Chapter25 Chapter25.SpivakComplex in
  -- transport to `ℂₛ` and apply Problem 25-11(b) to `wₐ = zₐ − z`
  have h11 := Chapter25.problem11_b s hs (fun α => toC.symm (zs α - z)) (u := toC.symm u)
    (fun h => hu (by simpa using congrArg toC h)) (fun α hα => by
      have := hside α hα
      show 0 < (toC (toC.symm (zs α - z) / toC.symm u)).im
      rwa [map_div₀, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])
  set v : ℂ := -(starRingEnd ℂ) u
  have hv : v ≠ 0 := by simpa [v] using hu
  have hinv : ∀ α ∈ s, 0 < ((zs α - z)⁻¹ / v).im := by
    intro α hα
    have := h11.1 α hα
    have e : (toC.symm (zs α - z))⁻¹ / -Chapter25.SpivakComplex.conj (toC.symm u) =
        toC.symm ((zs α - z)⁻¹ / v) := by
      apply Chapter25.SpivakComplex.toC.injective
      simp only [map_div₀, map_inv₀, map_neg, Chapter25.SpivakComplex.toC_conj,
        RingEquiv.apply_symm_apply, v]
    rw [e] at this
    exact this
  have hpos : 0 < (∑ α ∈ s, (m α : ℂ) * (zs α - z)⁻¹ / v).im := by
    rw [Complex.im_sum]
    apply Finset.sum_pos _ hs
    intro α hα
    rw [mul_div_assoc, ← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    have := hm α hα
    have : (0 : ℝ) < m α := by exact_mod_cast this
    exact mul_pos this (hinv α hα)
  have hzero : ∑ α ∈ s, (m α : ℂ) * (zs α - z)⁻¹ = 0 := by
    have : ∑ α ∈ s, (m α : ℂ) * (zs α - z)⁻¹ = -∑ α ∈ s, (m α : ℂ) * (z - zs α)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← neg_sub z (zs α), inv_neg, mul_neg]
    rw [this, hg, neg_zero]
  rw [← Finset.sum_div, hzero, zero_div, Complex.zero_im] at hpos
  exact lt_irrefl _ hpos

/-- The fact quoted in Problem 7(c): if `P` is not in the convex hull of a finite set `A`, then
all of `A` lies strictly on one side of some straight line through `P` (by the separation
theorem). -/
theorem separation {A : Set ℂ} (hA : A.Finite) {P : ℂ} (hP : P ∉ convexHull ℝ A) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ a ∈ A, 0 < ((a - P) / u).im := by
  obtain ⟨f, u₀, hfP, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ A)
    (hA.isCompact_convexHull ℝ).isClosed hP
  have hlin : ∀ w : ℂ, f w = w.re * f 1 + w.im * f Complex.I := by
    intro w
    have e : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  by_cases hne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    set u : ℂ := ⟨f Complex.I, -f 1⟩
    have hu : u ≠ 0 := by
      intro h
      have h1 : f Complex.I = 0 := congrArg Complex.re h
      have h2 : f 1 = 0 := by
        have := congrArg Complex.im h
        change -f 1 = (0 : ℂ).im at this
        rw [Complex.zero_im] at this; linarith
      have := hfb a₀ (subset_convexHull ℝ A ha₀)
      have hP' := hfP
      rw [hlin, h1, h2] at this hP'
      simp at this hP'; linarith
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
    refine ⟨u, hu, fun a ha => ?_⟩
    have hfa := hfb a (subset_convexHull ℝ A ha)
    rw [Complex.div_im]
    have : f (a - P) = f a - f P := map_sub f a P
    rw [hlin] at this
    simp only [u] at hn ⊢
    rw [← sub_div, div_pos_iff_of_pos_right hn]
    simp only [Complex.sub_re, Complex.sub_im] at this ⊢
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, one_ne_zero, by simp [hne]⟩

/-- Problem 7(c): the roots of `f'(z) = 0` lie in the convex hull of `{z₁, …, z_k}` (the
Gauss–Lucas theorem; `k ≥ 1`, all `mₐ ≥ 1`). -/
theorem problem7_c (s : Finset ι) (hs : s.Nonempty) (zs : ι → ℂ) (m : ι → ℕ)
    (hm : ∀ α ∈ s, 1 ≤ m α) {z : ℂ} (hd : CHasDeriv (prodPoly s zs m) z 0) :
    z ∈ convexHull ℝ (zs '' s) := by
  by_contra hz
  have hnot : ∀ α ∈ s, z ≠ zs α := fun α hα h =>
    hz (subset_convexHull ℝ _ ⟨α, hα, h.symm⟩)
  have hf0 : prodPoly s zs m z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α hα => pow_ne_zero _ (sub_ne_zero.mpr (hnot α hα))
  have huniq := cHasDeriv_unique hd (problem7_a s zs m hnot)
  have hg : ∑ α ∈ s, (m α : ℂ) * (z - zs α)⁻¹ = 0 :=
    (mul_eq_zero.mp huniq.symm).resolve_left hf0
  obtain ⟨u, hu, hside⟩ := separation ((s.finite_toSet).image zs) hz
  exact problem7_b s hs zs m hm hg ⟨u, hu, fun α hα => hside _ ⟨α, hα, rfl⟩⟩

end Problem7

/-! ## Problem 10 -/

/-- `(-1)ᵏ k!/(2i) · [(w − i)^{−(k+1)} − (w + i)^{−(k+1)}]`. -/
def E10 (k : ℕ) (w : ℂ) : ℂ :=
  (-1) ^ k * (k.factorial : ℂ) / (2 * Complex.I) *
    ((w - Complex.I) ^ (-((k : ℤ) + 1)) - (w + Complex.I) ^ (-((k : ℤ) + 1)))

/-- The claimed `f⁽ᵏ⁾(x)` for `f(x) = 1/(1 + x²)` (the real part of `E10 k x`, which is real). -/
def F10 (k : ℕ) (x : ℝ) : ℝ := (E10 k x).re

theorem E10_real (k : ℕ) (x : ℝ) :
    E10 k x = (((-1) ^ k * (k.factorial : ℝ) * (((x : ℂ) - Complex.I) ^ (-((k : ℤ) + 1))).im : ℝ) : ℂ) := by
  have hc : (starRingEnd ℂ) (((x : ℂ) - Complex.I) ^ (-((k : ℤ) + 1))) =
      ((x : ℂ) + Complex.I) ^ (-((k : ℤ) + 1)) := by
    rw [map_zpow₀, map_sub, Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add]
  unfold E10
  rw [← hc, Complex.sub_conj]
  push_cast
  field_simp

/-- The closed form `f⁽ᵏ⁾(x) = (−1)ᵏ k! · Im((x − i)^{−(k+1)})`. -/
theorem F10_eq (k : ℕ) (x : ℝ) :
    F10 k x = (-1) ^ k * (k.factorial : ℝ) * (((x : ℂ) - Complex.I) ^ (-((k : ℤ) + 1))).im := by
  rw [F10, E10_real, Complex.ofReal_re]

theorem F10_zero (x : ℝ) : F10 0 x = 1 / (1 + x ^ 2) := by
  rw [F10_eq]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, CharP.cast_eq_zero, zero_add,
    zpow_neg, zpow_one, Complex.inv_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im,
    Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.I_re]
  ring

theorem hasDerivAt_E10 (k : ℕ) {w : ℂ} (h1 : w - Complex.I ≠ 0) (h2 : w + Complex.I ≠ 0) :
    HasDerivAt (E10 k) (E10 (k + 1) w) w := by
  have d1 := (hasDerivAt_zpow (-((k : ℤ) + 1)) (w - Complex.I) (Or.inl h1)).comp w
    ((hasDerivAt_id w).sub_const Complex.I)
  have d2 := (hasDerivAt_zpow (-((k : ℤ) + 1)) (w + Complex.I) (Or.inl h2)).comp w
    ((hasDerivAt_id w).add_const Complex.I)
  have := (d1.sub d2).const_mul ((-1) ^ k * (k.factorial : ℂ) / (2 * Complex.I))
  have hfun : (fun y => (-1) ^ k * (k.factorial : ℂ) / (2 * Complex.I) *
      (((fun x : ℂ => x ^ (-((k : ℤ) + 1))) ∘ fun x => id x - Complex.I) -
        (fun x : ℂ => x ^ (-((k : ℤ) + 1))) ∘ fun x => id x + Complex.I) y) = E10 k := by
    funext y; simp [E10, Function.comp_def]
  rw [hfun] at this
  refine this.congr_deriv ?_
  unfold E10
  push_cast [Nat.factorial_succ]
  rw [show -((k : ℤ) + 1) - 1 = -(((k : ℤ) + 1) + 1) by ring]
  ring

/-- Problem 10(a): using `f(x) = 1/(1 + x²) = (1/2i)[1/(x − i) − 1/(x + i)]`, the `k`-th
derivative is `f⁽ᵏ⁾(x) = (−1)ᵏ k!/(2i) · [(x − i)^{−(k+1)} − (x + i)^{−(k+1)}]` (a real number,
equal to `(−1)ᵏ k! Im((x − i)^{−(k+1)})`).  Stated as: `F10 0 = f` and `F10 (k+1)` is the
derivative of `F10 k` everywhere (the derivative is computed from the complex derivative via
Problem 9(a)). -/
theorem problem10_a :
    (∀ x, F10 0 x = 1 / (1 + x ^ 2)) ∧
    (∀ k x, Chapter09.HasDerivAtPoint (F10 k) x (F10 (k + 1) x)) ∧
    (∀ k (x : ℝ), (F10 k x : ℂ) = (-1) ^ k * (k.factorial : ℂ) / (2 * Complex.I) *
      (((x : ℂ) - Complex.I) ^ (-((k : ℤ) + 1)) - ((x : ℂ) + Complex.I) ^ (-((k : ℤ) + 1)))) := by
  refine ⟨F10_zero, fun k x => ?_, fun k x => ?_⟩
  · have h1 : (x : ℂ) - Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this
    have h2 : (x : ℂ) + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this
    have hd := cHasDeriv_iff.mpr (hasDerivAt_E10 k h1 h2)
    rw [← Complex.re_add_im (E10 (k + 1) x),
      show (x : ℂ) = (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I by simp] at hd
    have := (problem9_a hd).1
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this
  · rw [F10, E10_real, Complex.ofReal_re, ← E10_real]; rfl

/-- `arctan⁽ᵏ⁾`: `arctan`, then `f, f', f'', …`. -/
def arctanD : ℕ → ℝ → ℝ
  | 0 => Real.arctan
  | k + 1 => F10 k

theorem arctanD_deriv (k : ℕ) (x : ℝ) :
    Chapter09.HasDerivAtPoint (arctanD k) x (arctanD (k + 1) x) := by
  rcases k with _ | k
  · simp only [arctanD, F10_zero]
    exact Bridge.of_hasDerivAt (Real.hasDerivAt_arctan x)
  · exact problem10_a.2.1 k x

/-- Problem 10(b): `arctan⁽²ʲ⁾(0) = 0` and `arctan⁽²ʲ⁺¹⁾(0) = (−1)ʲ (2j)!`. -/
theorem problem10_b (j : ℕ) :
    arctanD (2 * j) 0 = 0 ∧ arctanD (2 * j + 1) 0 = (-1) ^ j * ((2 * j).factorial : ℝ) := by
  have key : ∀ k : ℕ, (((0 : ℝ) : ℂ) - Complex.I) ^ (-((k : ℤ) + 1)) = Complex.I ^ (k + 1) := by
    intro k
    rw [Complex.ofReal_zero, zero_sub, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, ← inv_pow, inv_neg, Complex.inv_I, neg_neg]
  have hI : ∀ i : ℕ, Complex.I ^ (2 * i) = ((-1 : ℝ) ^ i : ℝ) := by
    intro i; rw [pow_mul, Complex.I_sq]; push_cast; ring
  constructor
  · rcases j with _ | j
    · simp [arctanD]
    · show F10 (2 * j + 1) 0 = 0
      rw [F10_eq, key, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, hI, Complex.ofReal_im,
        mul_zero]
  · show F10 (2 * j) 0 = _
    rw [F10_eq, key, pow_succ, hI, Complex.im_ofReal_mul, Complex.I_im, mul_one, pow_mul]
    norm_num; ring

end

end Chapter26
end Spivak
