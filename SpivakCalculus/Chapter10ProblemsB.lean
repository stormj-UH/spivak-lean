/-
# Spivak, *Calculus*, Chapter 10: Problems (second file)

The problems of Chapter 10 not in `Chapter10Problems`:

* Problem 2 (i)–(xviii): the derivative drill, each answer stated with Spivak's
  `HasDerivAtPoint` (computed through the Bridge with Mathlib's derivative calculus).
* Problem 9: the two particles (the distance changes at the rate `83/14`).
* Problem 19: `(f ∘ g)⁽ⁿ⁾(a)` exists when `f⁽ⁿ⁾(g(a))` and `g⁽ⁿ⁾(a)` do, with Spivak's
  pointwise notion of "the `n`-th derivative exists" (`NthDerivExists`).
* Problem 20(c): no `aₙxⁿ + ⋯ + a₀ + b₁/x + ⋯ + b_m/x^m` has derivative `1/x`.
* Problem 21(a), (d): polynomials whose derivatives have exactly `k` zeros.
* Problem 24(a), (b): Hermite interpolation.
* Problem 25(c): Rolle's theorem for polynomials at multiple roots (Spivak's hint).
* Problems 31, 32: `x^{2n} sin(1/x)` and `x^{2n+1} sin(1/x)`.
* Problem 33: the Leibnizian chain rule `dz/dx = dz/dy · dy/dx` in four cases.
-/
import SpivakCalculus.Chapter10Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter10

open Chapter05 Chapter06 Chapter09 Real

/-- Normalizes the derivative produced by Mathlib's calculus to the stated answer. -/
macro "dsolve" : tactic =>
  `(tactic| first | ring | (norm_num; done) | (norm_num; ring) | (field_simp; ring) |
    (norm_num; field_simp; ring))

/-! ## Problem 2: the drill -/

theorem problem2_i (x : ℝ) :
    HasDerivAtPoint (fun x => sin ((x + 1) ^ 2 * (x + 2))) x
      (cos ((x + 1) ^ 2 * (x + 2)) * (2 * (x + 1) * (x + 2) + (x + 1) ^ 2)) := by
  have h := ((((hasDerivAt_id' x).add_const 1).fun_pow 2).fun_mul ((hasDerivAt_id' x).add_const 2)).sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_ii (x : ℝ) :
    HasDerivAtPoint (fun x => sin (x ^ 2 + sin x) ^ 3) x
      (3 * sin (x ^ 2 + sin x) ^ 2 * cos (x ^ 2 + sin x) * (2 * x + cos x)) := by
  have h := (((hasDerivAt_pow 2 x).fun_add (hasDerivAt_sin x)).sin).fun_pow 3
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_iii (x : ℝ) :
    HasDerivAtPoint (fun x => sin ((x + sin x) ^ 2) ^ 2) x
      (2 * sin ((x + sin x) ^ 2) * cos ((x + sin x) ^ 2) * (2 * (x + sin x) * (1 + cos x))) := by
  have h := ((((hasDerivAt_id' x).fun_add (hasDerivAt_sin x)).fun_pow 2).sin).fun_pow 2
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_iv {x : ℝ} (hx : cos (x ^ 3) ≠ 0) :
    HasDerivAtPoint (fun x => sin (x ^ 3 / cos (x ^ 3))) x
      (cos (x ^ 3 / cos (x ^ 3)) *
        ((3 * x ^ 2 * cos (x ^ 3) + x ^ 3 * sin (x ^ 3) * (3 * x ^ 2)) / cos (x ^ 3) ^ 2)) := by
  have h := ((hasDerivAt_pow 3 x).fun_div ((hasDerivAt_pow 3 x).cos) hx).sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_v (x : ℝ) :
    HasDerivAtPoint (fun x => sin (x * sin x) + sin (sin (x ^ 2))) x
      (cos (x * sin x) * (sin x + x * cos x) + cos (sin (x ^ 2)) * cos (x ^ 2) * (2 * x)) := by
  have h := (((hasDerivAt_id' x).fun_mul (hasDerivAt_sin x)).sin).fun_add
    (((hasDerivAt_pow 2 x).sin).sin)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_vi (x : ℝ) :
    HasDerivAtPoint (fun x => cos x ^ (31 ^ 2)) x
      ((31 ^ 2 : ℝ) * cos x ^ (31 ^ 2 - 1) * -sin x) := by
  have h := (hasDerivAt_cos x).fun_pow (31 ^ 2)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by push_cast; ring))

theorem problem2_vii (x : ℝ) :
    HasDerivAtPoint (fun x => sin x ^ 2 * sin (x ^ 2) * sin (x ^ 2) ^ 2) x
      (2 * sin x * cos x * sin (x ^ 2) * sin (x ^ 2) ^ 2
        + sin x ^ 2 * (cos (x ^ 2) * (2 * x)) * sin (x ^ 2) ^ 2
        + sin x ^ 2 * sin (x ^ 2) * (2 * sin (x ^ 2) * cos (x ^ 2) * (2 * x))) := by
  have h := (((hasDerivAt_sin x).fun_pow 2).fun_mul (hasDerivAt_pow 2 x).sin).fun_mul
    (((hasDerivAt_pow 2 x).sin).fun_pow 2)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_viii (x : ℝ) :
    HasDerivAtPoint (fun x => sin (sin (sin x) ^ 2) ^ 3) x
      (3 * sin (sin (sin x) ^ 2) ^ 2 * cos (sin (sin x) ^ 2) *
        (2 * sin (sin x) * cos (sin x) * cos x)) := by
  have h := ((((hasDerivAt_sin x).sin).fun_pow 2).sin).fun_pow 3
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_ix (x : ℝ) :
    HasDerivAtPoint (fun x => (x + sin x ^ 5) ^ 6) x
      (6 * (x + sin x ^ 5) ^ 5 * (1 + 5 * sin x ^ 4 * cos x)) := by
  have h := ((hasDerivAt_id' x).fun_add ((hasDerivAt_sin x).fun_pow 5)).fun_pow 6
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_x (x : ℝ) :
    HasDerivAtPoint (fun x => sin (sin (sin (sin (sin x))))) x
      (cos (sin (sin (sin (sin x)))) * cos (sin (sin (sin x))) * cos (sin (sin x)) *
        cos (sin x) * cos x) := by
  have h := (((((hasDerivAt_sin x).sin).sin).sin).sin)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xi (x : ℝ) :
    HasDerivAtPoint (fun x => sin ((sin (x ^ 7) ^ 7 + 1) ^ 7)) x
      (cos ((sin (x ^ 7) ^ 7 + 1) ^ 7) * (7 * (sin (x ^ 7) ^ 7 + 1) ^ 6 *
        (7 * sin (x ^ 7) ^ 6 * cos (x ^ 7) * (7 * x ^ 6)))) := by
  have h := (((((hasDerivAt_pow 7 x).sin).fun_pow 7).add_const 1).fun_pow 7).sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xii (x : ℝ) :
    HasDerivAtPoint (fun x => (((x ^ 2 + x) ^ 3 + x) ^ 4 + x) ^ 5) x
      (5 * (((x ^ 2 + x) ^ 3 + x) ^ 4 + x) ^ 4 *
        (4 * ((x ^ 2 + x) ^ 3 + x) ^ 3 * (3 * (x ^ 2 + x) ^ 2 * (2 * x + 1) + 1) + 1)) := by
  have h := ((((((hasDerivAt_pow 2 x).fun_add (hasDerivAt_id' x)).fun_pow 3).fun_add
    (hasDerivAt_id' x)).fun_pow 4).fun_add (hasDerivAt_id' x)).fun_pow 5
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xiii (x : ℝ) :
    HasDerivAtPoint (fun x => sin (x ^ 2 + sin (x ^ 2 + sin (x ^ 2)))) x
      (cos (x ^ 2 + sin (x ^ 2 + sin (x ^ 2))) *
        (2 * x + cos (x ^ 2 + sin (x ^ 2)) * (2 * x + cos (x ^ 2) * (2 * x)))) := by
  have h := ((hasDerivAt_pow 2 x).fun_add (((hasDerivAt_pow 2 x).fun_add
    ((hasDerivAt_pow 2 x).sin)).sin)).sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xiv (x : ℝ) :
    HasDerivAtPoint (fun x => sin (6 * cos (6 * sin (6 * cos (6 * x))))) x
      (cos (6 * cos (6 * sin (6 * cos (6 * x)))) * (6 * -sin (6 * sin (6 * cos (6 * x)))) *
        (6 * cos (6 * cos (6 * x))) * (6 * -sin (6 * x)) * 6) := by
  have h := (((((((((hasDerivAt_id' x).const_mul 6).cos).const_mul 6).sin).const_mul 6).cos).const_mul 6).sin)
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xv {x : ℝ} (hx : 1 + sin x ≠ 0) :
    HasDerivAtPoint (fun x => sin (x ^ 2) * sin x ^ 2 / (1 + sin x)) x
      (((cos (x ^ 2) * (2 * x) * sin x ^ 2 + sin (x ^ 2) * (2 * sin x * cos x)) * (1 + sin x)
        - sin (x ^ 2) * sin x ^ 2 * cos x) / (1 + sin x) ^ 2) := by
  have h := (((hasDerivAt_pow 2 x).sin).fun_mul ((hasDerivAt_sin x).fun_pow 2)).fun_div
    ((hasDerivAt_const x (1:ℝ)).fun_add (hasDerivAt_sin x)) hx
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xvi {x : ℝ} (h1 : x + sin x ≠ 0) (h2 : x - 2 / (x + sin x) ≠ 0) :
    HasDerivAtPoint (fun x => 1 / (x - 2 / (x + sin x))) x
      (-(1 + 2 * (1 + cos x) / (x + sin x) ^ 2) / (x - 2 / (x + sin x)) ^ 2) := by
  have h := (hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).fun_sub
    ((hasDerivAt_const x (2:ℝ)).fun_div ((hasDerivAt_id' x).fun_add (hasDerivAt_sin x)) h1)) h2
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xvii {x : ℝ} (h1 : sin x ≠ 0) (h2 : sin (x ^ 3 / sin x) ≠ 0) :
    HasDerivAtPoint (fun x => sin (x ^ 3 / sin (x ^ 3 / sin x))) x
      (cos (x ^ 3 / sin (x ^ 3 / sin x)) *
        ((3 * x ^ 2 * sin (x ^ 3 / sin x) - x ^ 3 * (cos (x ^ 3 / sin x) *
            ((3 * x ^ 2 * sin x - x ^ 3 * cos x) / sin x ^ 2))) / sin (x ^ 3 / sin x) ^ 2)) := by
  have h := ((hasDerivAt_pow 3 x).fun_div (((hasDerivAt_pow 3 x).fun_div (hasDerivAt_sin x) h1).sin) h2).sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

theorem problem2_xviii {x : ℝ} (h1 : x - sin x ≠ 0) (h2 : x - sin (x / (x - sin x)) ≠ 0) :
    HasDerivAtPoint (fun x => sin (x / (x - sin (x / (x - sin x))))) x
      (cos (x / (x - sin (x / (x - sin x)))) *
        (((x - sin (x / (x - sin x))) - x * (1 - cos (x / (x - sin x)) *
            (((x - sin x) - x * (1 - cos x)) / (x - sin x) ^ 2))) /
          (x - sin (x / (x - sin x))) ^ 2)) := by
  have h := ((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).fun_sub
    (((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).fun_sub (hasDerivAt_sin x)) h1).sin)) h2).sin
  exact Bridge.of_hasDerivAt (h.congr_deriv (by dsolve))

/-! ## Problem 9: two particles -/

/-- Problem 9: `A = (a(t), 0)` on the positive horizontal axis; `B` on the graph of
`y = −√3 x` (`x ≤ 0`) at distance `b(t)` from the origin, i.e. `B = (−b/2, √3 b/2)`.
With `a = 5`, `a' = 3`, `b = 3`, `b' = 4`, the distance `|AB|` is `7` and changes at
the rate `83/14`.  (The book prints `f(x) = −√(3x)` with the radical over `3x`, which is
undefined for `x < 0`; the intended curve is the line `y = −√3·x`, `x ≤ 0`.) -/
theorem problem9 {a b : ℝ → ℝ} {t : ℝ} (ha : HasDerivAtPoint a t 3) (hb : HasDerivAtPoint b t 4)
    (ha5 : a t = 5) (hb3 : b t = 3) :
    (∀ s, b s * √3 / 2 = -√3 * (-b s / 2)) ∧
      (∀ s, (a s - -b s / 2) ^ 2 + (0 - b s * √3 / 2) ^ 2 = (a s + b s / 2) ^ 2 + (b s * √3 / 2) ^ 2) ∧
      √((a t + b t / 2) ^ 2 + (b t * √3 / 2) ^ 2) = 7 ∧
      HasDerivAtPoint (fun s => √((a s + b s / 2) ^ 2 + (b s * √3 / 2) ^ 2)) t (83 / 14) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hin : (a t + b t / 2) ^ 2 + (b t * √3 / 2) ^ 2 = 49 := by
    rw [ha5, hb3]; nlinarith [h3]
  have h49 : √(49:ℝ) = 7 := by
    rw [show (49:ℝ) = 7 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  refine ⟨fun s => by ring, fun s => by ring, by rw [hin, h49], ?_⟩
  have A := Bridge.to_hasDerivAt ha
  have B := Bridge.to_hasDerivAt hb
  have hI := ((A.fun_add (B.div_const 2)).fun_pow 2).fun_add (((B.mul_const √3).div_const 2).fun_pow 2)
  have h := hI.sqrt (by rw [hin]; norm_num)
  refine Bridge.of_hasDerivAt (h.congr_deriv ?_)
  rw [hin, h49, ha5, hb3]
  norm_num
  nlinarith [h3]

/-! ## Problem 33: the Chain Rule in Leibnizian notation -/

/-- Problem 33: the Chain Rule in the form `dz/dx = dz/dy · dy/dx`.
(i) `z = sin y`, `y = x + x²`. -/
theorem problem33_i (x : ℝ) :
    let y := x + x ^ 2
    HasDerivAtPoint sin y (cos y) ∧ HasDerivAtPoint (fun x => x + x ^ 2) x (1 + 2 * x) ∧
      HasDerivAtPoint (fun x => sin (x + x ^ 2)) x (cos y * (1 + 2 * x)) :=
  ⟨Bridge.hasDeriv_sin _, theorem3 (hasDeriv_id x) (hasDeriv_sq x), problem1_i x⟩

/-- (ii) `z = sin y`, `y = cos x`: `dz/dx = cos y · (−sin x) = cos(cos x)·(−sin x)`. -/
theorem problem33_ii (x : ℝ) :
    let y := cos x
    HasDerivAtPoint sin y (cos y) ∧ HasDerivAtPoint cos x (-sin x) ∧
      HasDerivAtPoint (fun x => sin (cos x)) x (cos y * -sin x) :=
  ⟨Bridge.hasDeriv_sin _, Bridge.hasDeriv_cos x, problem1_iii x⟩

/-- (iii) `z = cos u`, `u = sin x`: `dz/dx = −sin u · cos x = −sin(sin x) cos x`. -/
theorem problem33_iii (x : ℝ) :
    let u := sin x
    HasDerivAtPoint cos u (-sin u) ∧ HasDerivAtPoint sin x (cos x) ∧
      HasDerivAtPoint (fun x => cos (sin x)) x (-sin u * cos x) :=
  ⟨Bridge.hasDeriv_cos _, Bridge.hasDeriv_sin x, cos_comp (hasDeriv_sin' x)⟩

/-- (iv) `z = sin v`, `v = cos u`, `u = sin x`:
`dz/dx = dz/dv · dv/du · du/dx = cos v · (−sin u) · cos x`, as in Problem 1(viii). -/
theorem problem33_iv (x : ℝ) :
    let u := sin x
    let v := cos u
    HasDerivAtPoint sin v (cos v) ∧ HasDerivAtPoint cos u (-sin u) ∧
      HasDerivAtPoint sin x (cos x) ∧
      HasDerivAtPoint (fun x => sin (cos (sin x))) x (cos v * (-sin u * cos x)) :=
  ⟨Bridge.hasDeriv_sin _, Bridge.hasDeriv_cos _, Bridge.hasDeriv_sin x, problem1_viii x⟩

/-! ## Problem 20(c): no antiderivative of `1/x` of this form -/

open Polynomial in
/-- The heart of Problem 20(c): `P(x) + Q(x)/x^{k+1}` with `Q` having no `x^{k+1}`
term cannot have derivative `1/x` at every `x ≠ 0`. -/
theorem no_log_antideriv (P Q : ℝ[X]) (k : ℕ) (hQ : Q.coeff (k + 1) = 0) :
    ¬ ∀ x : ℝ, x ≠ 0 → HasDerivAtPoint (fun x => P.eval x + Q.eval x / x ^ (k + 1)) x (1 / x) := by
  intro h
  set R : ℝ[X] := X ^ (2 * k + 3) * derivative P + X ^ (k + 2) * derivative Q
    - C ((k : ℝ) + 1) * X ^ (k + 1) * Q - X ^ (2 * k + 2) with hR
  have hroot : ∀ x : ℝ, x ≠ 0 → R.eval x = 0 := by
    intro x hx
    have hd := theorem3 (Chapter09.polynomial_hasDeriv P x)
      (theorem8 (Chapter09.polynomial_hasDeriv Q x) (theorem6 x (k + 1)) (pow_ne_zero _ hx))
    have e := deriv_unique hd (h x hx)
    simp only [Nat.add_sub_cancel] at e
    have hxk : x ^ (k + 1) ≠ 0 := pow_ne_zero _ hx
    simp only [hR, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    field_simp at e
    push_cast at e
    linear_combination e
  have hR0 : R = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.Ioi 0) _ (Set.Ioi_infinite 0)
    intro x hx
    exact hroot x (ne_of_gt hx)
  have hc := congrArg (fun p => Polynomial.coeff p (2 * k + 2)) hR0
  simp only [hR, coeff_sub, coeff_add, coeff_zero] at hc
  rw [coeff_X_pow_mul', coeff_X_pow_mul', mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_derivative] at hc
  have e1 : ¬ (2 * k + 3 ≤ 2 * k + 2) := by omega
  have e2 : 2 * k + 2 - (k + 2) = k := by omega
  have e3 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  rw [if_neg e1, if_pos (by omega), if_pos (by omega), e2, e3, coeff_derivative, hQ] at hc
  norm_num at hc

/-- Problem 20(c): there is no function
`f(x) = aₙxⁿ + ⋯ + a₀ + b₁/x + ⋯ + b_m/x^m` with `f'(x) = 1/x` (for all `x ≠ 0`). -/
theorem problem20_c (n m : ℕ) (a b : ℕ → ℝ) :
    ¬ ∀ x : ℝ, x ≠ 0 → HasDerivAtPoint
      (fun x => ∑ i ∈ Finset.range (n + 1), a i * x ^ i + ∑ j ∈ Finset.Icc 1 m, b j / x ^ j) x (1 / x) := by
  classical
  intro h
  set P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i
  set Q : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 m, Polynomial.C (b j) * Polynomial.X ^ (m + 1 - j)
  have hQ : Q.coeff (m + 1) = 0 := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := (Finset.mem_Icc.mp hj).1
    rw [if_neg (by omega)]
  refine no_log_antideriv P Q m hQ fun x hx => ?_
  refine Chapter09.problem21_b (δ := |x|) (abs_pos.mpr hx) (fun y hy => ?_) (h x hx)
  have hy0 : y ≠ 0 := by
    intro hy0; rw [hy0, zero_sub, abs_neg] at hy; exact lt_irrefl _ hy
  simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm := Finset.mem_Icc.mp hj
  rw [show y ^ (m + 1) = y ^ (m + 1 - j) * y ^ j by rw [← pow_add]; congr 1; omega]
  field_simp

/-! ## Problem 21(a), (d): critical points of polynomials -/

open Polynomial in
/-- Every polynomial `q` has an antiderivative `∑ cᵢ xⁱ` of degree `deg q + 1`
(Problem 20(a) in coefficient form). -/
theorem poly_antideriv (q : ℝ[X]) :
    ∃ c : ℕ → ℝ, c (q.natDegree + 1) = q.leadingCoeff / (q.natDegree + 1) ∧
      ∀ x, HasDerivAtPoint (fun x => ∑ i ∈ Finset.range (q.natDegree + 2), c i * x ^ i) x
        (q.eval x) := by
  refine ⟨fun i => if i = 0 then 0 else q.coeff (i - 1) / i, ?_, fun x => ?_⟩
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Polynomial.leadingCoeff]
    push_cast; rfl
  · have h := problem20_a q.coeff q.natDegree 0 x
    rw [← Polynomial.eval_eq_sum_range] at h
    convert h using 1
    funext y
    rw [Finset.sum_range_succ', add_zero]
    simp only [if_pos, Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false, pow_zero, mul_one]
    push_cast
    rw [add_zero]

open Polynomial in
/-- Problem 21(d): if `n − k` is odd (and `k < n`), there is a polynomial function of
degree `n` whose derivative vanishes at exactly `k` numbers: take an antiderivative of
`(x − 1)(x − 2)⋯(x − k)·(x² + 1)^{(n−1−k)/2}`. -/
theorem problem21_d {n k : ℕ} (hkn : k < n) (hodd : Odd (n - k)) :
    ∃ c : ℕ → ℝ, c n ≠ 0 ∧ ∃ f' : ℝ → ℝ,
      (∀ x, HasDerivAtPoint (fun x => ∑ i ∈ Finset.range (n + 1), c i * x ^ i) x (f' x)) ∧
      ∃ S : Finset ℝ, S.card = k ∧ ∀ x, f' x = 0 ↔ x ∈ S := by
  obtain ⟨m, hm⟩ := hodd
  set q : ℝ[X] := (∏ j ∈ Finset.range k, (X - C ((j : ℝ) + 1))) * (X ^ 2 + C 1) ^ m with hq
  have hmon1 : (∏ j ∈ Finset.range k, (X - C ((j : ℝ) + 1))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hmon2 : (X ^ 2 + C (1:ℝ)).Monic := monic_X_pow_add_C _ (by norm_num)
  have hdeg : q.natDegree + 1 = n := by
    rw [hq, hmon1.natDegree_mul (hmon2.pow m), natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      hmon2.natDegree_pow, natDegree_X_pow_add_C]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hlead : q.leadingCoeff = 1 := (hmon1.mul (hmon2.pow m)).leadingCoeff
  obtain ⟨c, hc, hd⟩ := poly_antideriv q
  refine ⟨c, ?_, fun x => q.eval x, ?_, ?_⟩
  · rw [← hdeg, hc, hlead]; positivity
  · intro x; have := hd x; rwa [show q.natDegree + 2 = n + 1 by omega] at this
  · refine ⟨(Finset.range k).image (fun j : ℕ => (j : ℝ) + 1), ?_, fun x => ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
    · have h2 : (x ^ 2 + 1) ^ m ≠ 0 := by positivity
      simp only [hq, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_add,
        Finset.mem_image, Finset.mem_range]
      rw [mul_eq_zero, or_iff_left h2, Finset.prod_eq_zero_iff]
      simp only [sub_eq_zero]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.mp hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- Problem 21(a): for `n ≥ 1` there is a polynomial function of degree `n` whose
derivative vanishes at precisely `n − 1` numbers (the case `k = n − 1` of (d)). -/
theorem problem21_a {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℕ → ℝ, c n ≠ 0 ∧ ∃ f' : ℝ → ℝ,
      (∀ x, HasDerivAtPoint (fun x => ∑ i ∈ Finset.range (n + 1), c i * x ^ i) x (f' x)) ∧
      ∃ S : Finset ℝ, S.card = n - 1 ∧ ∀ x, f' x = 0 ↔ x ∈ S :=
  problem21_d (by omega) (by rw [show n - (n - 1) = 1 by omega]; exact odd_one)

/-! ## Problem 24: Hermite interpolation -/

open Polynomial in
/-- A double root of `g` is a root of `g` and of `g'`. -/
theorem double_root_eval {g h : ℝ[X]} {r : ℝ} (hg : g = (X - C r) ^ 2 * h) :
    g.eval r = 0 ∧ g.derivative.eval r = 0 := by
  subst hg
  constructor
  · simp
  · simp [derivative_mul, derivative_pow]

open Polynomial in
/-- Problem 24(a): given distinct `x₁, …, xₙ`, an index `i` and numbers `a`, `b`, there is
a polynomial function of degree `≤ 2n − 1` with `f(xⱼ) = f'(xⱼ) = 0` for `j ≠ i`,
`f(xᵢ) = a` and `f'(xᵢ) = b`.  (Take `g = ∏_{j ≠ i} (x − xⱼ)²` and
`f = g·(α + β(x − xᵢ))`, using Problem 22.) -/
theorem problem24_a {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (i : Fin n) (a b : ℝ) :
    ∃ f : ℝ[X], f.natDegree ≤ 2 * n - 1 ∧
      (∀ j, j ≠ i → f.eval (x j) = 0 ∧ HasDerivAtPoint (fun t => f.eval t) (x j) 0) ∧
      f.eval (x i) = a ∧ HasDerivAtPoint (fun t => f.eval t) (x i) b := by
  classical
  set g : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (x j)) ^ 2 with hg
  have hgi : g.eval (x i) ≠ 0 := by
    rw [hg, eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hji (hx h).symm)
  set α := a / g.eval (x i)
  set β := (b - g.derivative.eval (x i) * α) / g.eval (x i)
  set f : ℝ[X] := g * (C α + C β * (X - C (x i))) with hf
  have hgdeg : g.natDegree ≤ 2 * (n - 1) := by
    rw [hg]
    refine (natDegree_prod_le _ _).trans ?_
    have h2 : ∀ j ∈ Finset.univ.erase i, ((X - C (x j)) ^ 2).natDegree = 2 := fun j _ => by
      rw [natDegree_pow, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine ⟨f, ?_, fun j hji => ?_, ?_, ?_⟩
  · rw [hf]
    refine (natDegree_mul_le).trans ?_
    have : (C α + C β * (X - C (x i))).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_sub_C]
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact i.elim0)
    omega
  · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    obtain ⟨e0, e1⟩ := double_root_eval (r := x j)
      (h := (∏ k ∈ (Finset.univ.erase i).erase j, (X - C (x k)) ^ 2) * (C α + C β * (X - C (x i))))
      (g := f) (by rw [hf, hg, ← Finset.mul_prod_erase _ _ hj]; ring)
    refine ⟨e0, ?_⟩
    have := Chapter09.polynomial_hasDeriv f (x j)
    rwa [e1] at this
  · simp only [hf, eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero, α]
    field_simp
  · have := Chapter09.polynomial_hasDeriv f (x i)
    convert this using 1
    simp only [hf, derivative_mul, derivative_add, derivative_C, derivative_sub, derivative_X,
      eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero, zero_add,
      mul_one, eval_one, eval_zero, β, α]
    field_simp
    ring

open Polynomial in
/-- Problem 24(b): there is a polynomial function of degree `≤ 2n − 1` with
`f(xᵢ) = aᵢ` and `f'(xᵢ) = bᵢ` for all `i` (sum the polynomials of (a)). -/
theorem problem24_b {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (a b : Fin n → ℝ) :
    ∃ f : ℝ[X], f.natDegree ≤ 2 * n - 1 ∧
      ∀ i, f.eval (x i) = a i ∧ HasDerivAtPoint (fun t => f.eval t) (x i) (b i) := by
  classical
  choose F hdeg hoff hval hder using fun i => problem24_a x hx i (a i) (b i)
  refine ⟨∑ i, F i, ?_, fun i => ⟨?_, ?_⟩⟩
  · refine (natDegree_sum_le_of_forall_le _ _ fun i _ => hdeg i)
  · rw [eval_finsetSum, Finset.sum_eq_single i (fun j _ hji => (hoff j i hji.symm).1)
      (fun h => absurd (Finset.mem_univ i) h), hval]
  · have hd : ∀ j, HasDerivAtPoint (fun t => (F j).eval t) (x i) (if j = i then b i else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa using hder j
      · simpa [hji] using (hoff j i (Ne.symm hji)).2
    have := hasDeriv_finset_sum Finset.univ (fun j _ => hd j)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    convert this using 1
    funext t
    rw [eval_finsetSum]

/-! ## Problem 25(c): Rolle's theorem at multiple roots -/

open Polynomial in
/-- Problem 25(c): Rolle's theorem for polynomials even at multiple roots.  If
`f = (x − a)^m (x − b)^n g` with `m, n ≥ 1`, `g(a), g(b) ≠ 0` and no root of `f` in
`(a, b)`, then `f'` vanishes somewhere in `(a, b)`.  Following Spivak's hint,
`h = f'/((x − a)^{m−1}(x − b)^{n−1}) = m(x − b)g + n(x − a)g + (x − a)(x − b)g'` has
`h(a) = m(a − b)g(a)` and `h(b) = n(b − a)g(b)` of opposite signs. -/
theorem problem25_c {g : ℝ[X]} {a b : ℝ} {m n : ℕ} (hab : a < b) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hga : g.eval a ≠ 0) (hgb : g.eval b ≠ 0)
    (hcons : ∀ x ∈ Set.Ioo a b, ((X - C a) ^ m * (X - C b) ^ n * g).eval x ≠ 0) :
    ∃ x ∈ Set.Ioo a b, ((X - C a) ^ m * (X - C b) ^ n * g).derivative.eval x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcont : ∀ p : ℝ[X], Chapter07.ContinuousOnIcc (fun x => p.eval x) a b :=
    fun p => Chapter07.contOn_of_cont p.continuous a b
  have hsame : 0 < g.eval a * g.eval b := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨x, hx, h0⟩ := ivt_sign hab (hcont g) (lt_of_le_of_ne hneg (mul_ne_zero hga hgb))
    exact hcons x hx (by simp [h0])
  set h : ℝ[X] := C ((m : ℝ) + 1) * (X - C b) * g + C ((n : ℝ) + 1) * (X - C a) * g
    + (X - C a) * (X - C b) * derivative g with hh
  have hfac : ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1) * g).derivative
      = (X - C a) ^ m * (X - C b) ^ n * h := by
    simp only [hh, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    push_cast
    ring
  have hha : h.eval a = ((m : ℝ) + 1) * (a - b) * g.eval a := by simp [hh]
  have hhb : h.eval b = ((n : ℝ) + 1) * (b - a) * g.eval b := by simp [hh]
  obtain ⟨x, hx, hx0⟩ := ivt_sign hab (hcont h) (by
    rw [hha, hhb]
    have h1 : 0 < ((m : ℝ) + 1) * ((n : ℝ) + 1) * (b - a) ^ 2 := by
      have : 0 < b - a := by linarith
      positivity
    nlinarith [mul_pos h1 hsame])
  refine ⟨x, hx, ?_⟩
  rw [hfac, eval_mul, hx0, mul_zero]

/-! ## Problem 19: the `n`-th derivative of a composite -/

/-- `NthDerivExists n f a`: Spivak's "`f⁽ⁿ⁾(a)` exists".  For `n = 1` this is
differentiability at `a`; for `n + 2` it means that `f'` exists on an interval around
`a` and `(f')⁽ⁿ⁺¹⁾(a)` exists. -/
def NthDerivExists : ℕ → (ℝ → ℝ) → ℝ → Prop
  | 0, _, _ => True
  | 1, f, a => DifferentiableAtPoint f a
  | n + 2, f, a => ∃ f' : ℝ → ℝ, ∃ δ > 0,
      (∀ x, |x - a| < δ → HasDerivAtPoint f x (f' x)) ∧ NthDerivExists (n + 1) f' a

theorem nthDeriv_mono : ∀ (n : ℕ) {f : ℝ → ℝ} {a : ℝ},
    NthDerivExists (n + 1) f a → NthDerivExists n f a
  | 0, _, _, _ => trivial
  | 1, f, a, ⟨f', δ, hδ, hd, _⟩ => ⟨f' a, hd a (by simpa using hδ)⟩
  | n + 2, f, a, ⟨f', δ, hδ, hd, h⟩ => ⟨f', δ, hδ, hd, nthDeriv_mono (n + 1) h⟩

theorem nthDeriv_add : ∀ (n : ℕ) {f g : ℝ → ℝ} {a : ℝ},
    NthDerivExists n f a → NthDerivExists n g a → NthDerivExists n (fun x => f x + g x) a
  | 0, _, _, _, _, _ => trivial
  | 1, f, g, a, ⟨df, hf⟩, ⟨dg, hg⟩ => ⟨df + dg, theorem3 hf hg⟩
  | n + 2, f, g, a, ⟨f', δ₁, hδ₁, hf, hf'⟩, ⟨g', δ₂, hδ₂, hg, hg'⟩ =>
    ⟨fun x => f' x + g' x, min δ₁ δ₂, lt_min hδ₁ hδ₂,
      fun x hx => theorem3 (hf x (lt_of_lt_of_le hx (min_le_left _ _)))
        (hg x (lt_of_lt_of_le hx (min_le_right _ _))),
      nthDeriv_add (n + 1) hf' hg'⟩

theorem nthDeriv_mul : ∀ (n : ℕ) {f g : ℝ → ℝ} {a : ℝ},
    NthDerivExists n f a → NthDerivExists n g a → NthDerivExists n (fun x => f x * g x) a
  | 0, _, _, _, _, _ => trivial
  | 1, f, g, a, ⟨df, hf⟩, ⟨dg, hg⟩ => ⟨_, theorem4 hf hg⟩
  | n + 2, f, g, a, hF, hG => by
    obtain ⟨f', δ₁, hδ₁, hf, hf'⟩ := hF
    obtain ⟨g', δ₂, hδ₂, hg, hg'⟩ := hG
    have hF1 : NthDerivExists (n + 1) f a := nthDeriv_mono (n + 1) ⟨f', δ₁, hδ₁, hf, hf'⟩
    have hG1 : NthDerivExists (n + 1) g a := nthDeriv_mono (n + 1) ⟨g', δ₂, hδ₂, hg, hg'⟩
    exact ⟨fun x => f' x * g x + f x * g' x, min δ₁ δ₂, lt_min hδ₁ hδ₂,
      fun x hx => theorem4 (hf x (lt_of_lt_of_le hx (min_le_left _ _)))
        (hg x (lt_of_lt_of_le hx (min_le_right _ _))),
      nthDeriv_add (n + 1) (nthDeriv_mul (n + 1) hf' hG1) (nthDeriv_mul (n + 1) hF1 hg')⟩

/-- Problem 19: if `f⁽ⁿ⁾(g(a))` and `g⁽ⁿ⁾(a)` exist, then `(f ∘ g)⁽ⁿ⁾(a)` exists.  The
induction is on the stronger assertion that sums and products preserve the existence of
`n`-th derivatives (`nthDeriv_add`, `nthDeriv_mul`): `(f ∘ g)' = (f' ∘ g)·g'`, and
`f' ∘ g` and `g'` have `n − 1` derivatives at `a` by induction. -/
theorem problem19 : ∀ (n : ℕ) {f g : ℝ → ℝ} {a : ℝ},
    NthDerivExists n f (g a) → NthDerivExists n g a → NthDerivExists n (fun x => f (g x)) a
  | 0, _, _, _, _, _ => trivial
  | 1, f, g, a, ⟨df, hf⟩, ⟨dg, hg⟩ => ⟨_, theorem9 hg hf⟩
  | n + 2, f, g, a, hF, hG => by
    obtain ⟨f', δ₁, hδ₁, hf, hf'⟩ := hF
    obtain ⟨g', δ₂, hδ₂, hg, hg'⟩ := hG
    have hG1 : NthDerivExists (n + 1) g a := nthDeriv_mono (n + 1) ⟨g', δ₂, hδ₂, hg, hg'⟩
    have hgc : ContinuousAtPoint g a := Chapter09.theorem1 ⟨g' a, hg a (by simpa using hδ₂)⟩
    obtain ⟨δ₃, hδ₃, hc⟩ := hgc δ₁ hδ₁
    refine ⟨fun x => f' (g x) * g' x, min δ₂ δ₃, lt_min hδ₂ hδ₃, fun x hx => ?_,
      nthDeriv_mul (n + 1) (problem19 (n + 1) hf' hG1) hg'⟩
    have h1 := hg x (lt_of_lt_of_le hx (min_le_left _ _))
    have h2 := hf (g x) (hc x (lt_of_lt_of_le hx (min_le_right _ _)))
    have := theorem9 h1 h2
    simp only [Function.comp_def] at this
    exact this

open Polynomial Filter Topology

/-! ## Problems 31 and 32: `x^{2n} sin(1/x)` and `x^{2n+1} sin(1/x)`

For `x ≠ 0` every derivative of these functions has the form
`P(x) sin(1/x) + Q(x) cos(1/x)` with polynomials `P`, `Q`; at `0` it is `0`.
`oscT P Q` is this function.  If `P` and `Q` are divisible by `x²` then `oscT P Q` is
differentiable everywhere, with derivative `oscT P₁ Q₁` where
`P₁ = P' + Q/x²`, `Q₁ = Q' − P/x²` (`oscStep`).  Each step lowers the least power of `x`
present by `2`, and the coefficients of that least power rotate: `(A, B) ↦ (B, −A)`.
So after `n` steps `x^{2n}` has become a function whose `x⁰`-coefficients `(A, B)` satisfy
`A² + B² = 1`, which oscillates near `0` (the basic difficulty of `sin(1/x)`). -/

/-- `P(x) sin(1/x) + Q(x) cos(1/x)` for `x ≠ 0`, and `0` at `0`. -/
noncomputable def oscT (P Q : ℝ[X]) (x : ℝ) : ℝ :=
  if x = 0 then 0 else P.eval x * sin (1 / x) + Q.eval x * cos (1 / x)

/-- The pair of polynomials describing the derivative. -/
noncomputable def oscStep (PQ : ℝ[X] × ℝ[X]) : ℝ[X] × ℝ[X] :=
  (derivative PQ.1 + PQ.2.divX.divX, derivative PQ.2 - PQ.1.divX.divX)

theorem eval_eq_sq_mul_divX_divX {P : ℝ[X]} (h0 : P.coeff 0 = 0) (h1 : P.coeff 1 = 0) (x : ℝ) :
    P.eval x = x ^ 2 * P.divX.divX.eval x := by
  have e1 := divX_mul_X_add P
  have e2 := divX_mul_X_add P.divX
  rw [h0, C_0, add_zero] at e1
  rw [coeff_divX, zero_add, h1, C_0, add_zero] at e2
  conv_lhs => rw [← e1, ← e2]
  simp only [eval_mul, eval_X]
  ring

theorem eval_eq_mul_divX {P : ℝ[X]} (h0 : P.coeff 0 = 0) (x : ℝ) :
    P.eval x = x * P.divX.eval x := by
  have e1 := divX_mul_X_add P
  rw [h0, C_0, add_zero] at e1
  conv_lhs => rw [← e1]
  simp only [eval_mul, eval_X]
  ring

/-- If `x² ∣ P, Q`, then `oscT P Q` has derivative `oscT (oscStep (P, Q))` everywhere. -/
theorem oscT_hasDeriv {P Q : ℝ[X]} (hP0 : P.coeff 0 = 0) (hP1 : P.coeff 1 = 0)
    (hQ0 : Q.coeff 0 = 0) (hQ1 : Q.coeff 1 = 0) (x : ℝ) :
    HasDerivAtPoint (oscT P Q) x (oscT (oscStep (P, Q)).1 (oscStep (P, Q)).2 x) := by
  by_cases hx : x = 0
  · subst hx
    have hval : oscT (oscStep (P, Q)).1 (oscStep (P, Q)).2 0 = 0 := by simp [oscT]
    rw [hval]
    set k : ℝ → ℝ := fun y => y * (|P.divX.divX.eval y| + |Q.divX.divX.eval y|) with hk
    have hkc : ContinuousAtPoint k 0 := Bridge.of_continuousAt (by rw [hk]; fun_prop)
    have hg := problem26 hkc
    have hk0 : k 0 = 0 := by simp [hk]
    rw [hk0] at hg
    refine Chapter09.problem15_b (g := fun y => y * k y) (fun y => ?_) (by simp) hg
    by_cases hy : y = 0
    · simp [oscT, hy]
    · simp only [oscT, hy, if_false, hk]
      rw [eval_eq_sq_mul_divX_divX hP0 hP1, eval_eq_sq_mul_divX_divX hQ0 hQ1]
      have hs := Real.abs_sin_le_one (1 / y)
      have hc := Real.abs_cos_le_one (1 / y)
      rw [show y * (y * (|P.divX.divX.eval y| + |Q.divX.divX.eval y|))
          = y ^ 2 * (|P.divX.divX.eval y| + |Q.divX.divX.eval y|) by ring,
        show y ^ 2 * P.divX.divX.eval y * sin (1 / y) + y ^ 2 * Q.divX.divX.eval y * cos (1 / y)
          = y ^ 2 * (P.divX.divX.eval y * sin (1 / y) + Q.divX.divX.eval y * cos (1 / y)) by ring,
        abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ |P.divX.divX.eval y| + |Q.divX.divX.eval y|)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg y)
      calc |P.divX.divX.eval y * sin (1 / y) + Q.divX.divX.eval y * cos (1 / y)|
          ≤ |P.divX.divX.eval y * sin (1 / y)| + |Q.divX.divX.eval y * cos (1 / y)| :=
            abs_add_le _ _
        _ ≤ |P.divX.divX.eval y| * 1 + |Q.divX.divX.eval y| * 1 := by
            rw [abs_mul, abs_mul]
            gcongr
        _ = _ := by ring
  · have hinv : HasDerivAt (fun y : ℝ => 1 / y) (-1 / x ^ 2) x := by
      have := (hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx
      exact this.congr_deriv (by ring)
    have h := ((P.hasDerivAt x).fun_mul hinv.sin).fun_add ((Q.hasDerivAt x).fun_mul hinv.cos)
    have hloc : ∀ y, |y - x| < |x| →
        (fun y => P.eval y * sin (1 / y) + Q.eval y * cos (1 / y)) y = oscT P Q y := by
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [zero_sub, abs_neg] at hy; exact lt_irrefl _ hy
      simp [oscT, hy0]
    refine Chapter09.problem21_b (abs_pos.mpr hx) hloc (Bridge.of_hasDerivAt (h.congr_deriv ?_))
    simp only [oscT, hx, if_false, oscStep, eval_add, eval_sub]
    rw [eval_eq_sq_mul_divX_divX hP0 hP1 x, eval_eq_sq_mul_divX_divX hQ0 hQ1 x]
    field_simp
    ring

/-- `P(x) sin(1/x) + Q(x) cos(1/x)` has no limit at `0` unless `P(0) = Q(0) = 0`. -/
theorem osc_no_limit {P Q : ℝ[X]} (hPQ : P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0) :
    ¬ ∃ l, ApproachesLimit (fun x => P.eval x * sin (1 / x) + Q.eval x * cos (1 / x)) 0 l := by
  rintro ⟨l, hl⟩
  set G := fun x => P.eval x * sin (1 / x) + Q.eval x * cos (1 / x) with hG
  have hT : Tendsto G (𝓝[≠] 0) (𝓝 l) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hl ε hε
    refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
    rw [Real.dist_eq] at hxd ⊢
    exact h x (by rw [sub_zero]; exact abs_pos.mpr hx) hxd
  have hπ := Real.pi_pos
  -- along `1/(c + 2πk)`, `G` tends to `P(0) sin c + Q(0) cos c`
  have key : ∀ c : ℝ, 0 < c → l = P.eval 0 * sin c + Q.eval 0 * cos c := by
    intro c hc
    set u : ℕ → ℝ := fun k => 1 / (c + k * (2 * Real.pi)) with hu
    have hpos : ∀ k : ℕ, 0 < c + k * (2 * Real.pi) := fun k => by positivity
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have : Tendsto (fun k : ℕ => c + k * (2 * Real.pi)) atTop atTop :=
        tendsto_atTop_add_const_left _ _
          (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
      have := this.inv_tendsto_atTop
      simp only [hu, one_div]
      exact this
    have hu' : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu0, Eventually.of_forall fun k => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hu]; exact (one_div_pos.mpr (hpos k)).ne'⟩
    have h1 : Tendsto (G ∘ u) atTop (𝓝 l) := hT.comp hu'
    have hGu : G ∘ u = fun k => P.eval (u k) * sin c + Q.eval (u k) * cos c := by
      funext k
      simp only [Function.comp, hG, hu, one_div_one_div]
      rw [Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
    have h2 : Tendsto (fun k => P.eval (u k) * sin c + Q.eval (u k) * cos c) atTop
        (𝓝 (P.eval 0 * sin c + Q.eval 0 * cos c)) :=
      (((P.continuous.tendsto 0).comp hu0).mul_const _).add
        (((Q.continuous.tendsto 0).comp hu0).mul_const _)
    rw [hGu] at h1
    exact tendsto_nhds_unique h1 h2
  have k1 := key (Real.pi / 2) (by positivity)
  have k2 := key (Real.pi / 2 + Real.pi) (by positivity)
  have k3 := key Real.pi hπ
  have k4 := key (2 * Real.pi) (by positivity)
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two] at k1
  rw [Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two, Real.cos_pi_div_two] at k2
  rw [Real.sin_pi, Real.cos_pi] at k3
  rw [Real.sin_two_pi, Real.cos_two_pi] at k4
  rcases hPQ with h | h
  · apply h; linarith
  · apply h; linarith
theorem oscStep_coeff (P Q : ℝ[X]) (i : ℕ) :
    (oscStep (P, Q)).1.coeff i = P.coeff (i + 1) * ((i : ℝ) + 1) + Q.coeff (i + 2) ∧
      (oscStep (P, Q)).2.coeff i = Q.coeff (i + 1) * ((i : ℝ) + 1) - P.coeff (i + 2) := by
  constructor <;> simp only [oscStep, coeff_add, coeff_sub, coeff_derivative, coeff_divX]

/-- One step lowers the vanishing order by `2` and rotates the leading coefficients. -/
theorem oscStep_low {P Q : ℝ[X]} {L : ℕ} (hP : ∀ i < L + 2, P.coeff i = 0)
    (hQ : ∀ i < L + 2, Q.coeff i = 0) :
    (∀ i < L, (oscStep (P, Q)).1.coeff i = 0) ∧ (∀ i < L, (oscStep (P, Q)).2.coeff i = 0) ∧
      (oscStep (P, Q)).1.coeff L = Q.coeff (L + 2) ∧
      (oscStep (P, Q)).2.coeff L = -P.coeff (L + 2) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [(oscStep_coeff P Q i).1, hP (i + 1) (by omega), hQ (i + 2) (by omega)]; ring
  · rw [(oscStep_coeff P Q i).2, hP (i + 2) (by omega), hQ (i + 1) (by omega)]; ring
  · rw [(oscStep_coeff P Q L).1, hP (L + 1) (by omega)]; ring
  · rw [(oscStep_coeff P Q L).2, hQ (L + 1) (by omega)]; ring

/-- The invariant: after `k` steps (`2k ≤ N`), everything below `x^{N−2k}` vanishes and
the `x^{N−2k}`-coefficients `(A, B)` have `A² + B² = 1`. -/
theorem oscIter_inv {P Q : ℝ[X]} {N : ℕ} (hP : ∀ i < N, P.coeff i = 0)
    (hQ : ∀ i < N, Q.coeff i = 0) (h1 : P.coeff N ^ 2 + Q.coeff N ^ 2 = 1) :
    ∀ k, 2 * k ≤ N →
      (∀ i < N - 2 * k, (oscStep^[k] (P, Q)).1.coeff i = 0) ∧
      (∀ i < N - 2 * k, (oscStep^[k] (P, Q)).2.coeff i = 0) ∧
      (oscStep^[k] (P, Q)).1.coeff (N - 2 * k) ^ 2 + (oscStep^[k] (P, Q)).2.coeff (N - 2 * k) ^ 2 = 1
  | 0, _ => by simpa using ⟨hP, hQ, h1⟩
  | k + 1, hk => by
    obtain ⟨ihP, ihQ, ih1⟩ := oscIter_inv hP hQ h1 k (by omega)
    have e : N - 2 * k = N - 2 * (k + 1) + 2 := by omega
    rw [e] at ihP ihQ ih1
    rw [Function.iterate_succ_apply']
    obtain ⟨a, b, c, d⟩ := oscStep_low ihP ihQ
    refine ⟨a, b, ?_⟩
    rw [c, d]; linarith

/-- The successive derivatives of `oscT P Q`, as long as the vanishing order is `≥ 2`. -/
theorem oscIter_chain {P Q : ℝ[X]} {N : ℕ} (hP : ∀ i < N, P.coeff i = 0)
    (hQ : ∀ i < N, Q.coeff i = 0) (h1 : P.coeff N ^ 2 + Q.coeff N ^ 2 = 1) (k : ℕ)
    (hk : 2 * k + 2 ≤ N) (x : ℝ) :
    HasDerivAtPoint (oscT (oscStep^[k] (P, Q)).1 (oscStep^[k] (P, Q)).2) x
      (oscT (oscStep^[k + 1] (P, Q)).1 (oscStep^[k + 1] (P, Q)).2 x) := by
  obtain ⟨hP', hQ', -⟩ := oscIter_inv hP hQ h1 k (by omega)
  rw [Function.iterate_succ_apply']
  exact oscT_hasDeriv (hP' 0 (by omega)) (hP' 1 (by omega)) (hQ' 0 (by omega)) (hQ' 1 (by omega)) x

theorem oscT_xpow (m : ℕ) :
    oscT (X ^ m) 0 = fun x => if x = 0 then 0 else x ^ m * sin (1 / x) := by
  funext x; simp [oscT]

theorem xpow_low (m : ℕ) :
    (∀ i < m, (X ^ m : ℝ[X]).coeff i = 0) ∧ (∀ i < m, (0 : ℝ[X]).coeff i = 0) ∧
      (X ^ m : ℝ[X]).coeff m ^ 2 + (0 : ℝ[X]).coeff m ^ 2 = 1 := by
  refine ⟨fun i hi => ?_, fun i _ => coeff_zero i, by simp⟩
  rw [coeff_X_pow, if_neg (by omega)]

/-- Problem 31: for `f(x) = x^{2n} sin(1/x)` (`f(0) = 0`), the derivatives
`f', …, f⁽ⁿ⁾` exist everywhere (in particular at `0`), and `f⁽ⁿ⁾` is not continuous
at `0`.  Here `F k` is `f⁽ᵏ⁾`. -/
theorem problem31 (n : ℕ) :
    ∃ F : ℕ → ℝ → ℝ, F 0 = (fun x => if x = 0 then 0 else x ^ (2 * n) * sin (1 / x)) ∧
      (∀ k < n, ∀ x, HasDerivAtPoint (F k) x (F (k + 1) x)) ∧ ¬ ContinuousAtPoint (F n) 0 := by
  obtain ⟨hP, hQ, h1⟩ := xpow_low (2 * n)
  refine ⟨fun k => oscT (oscStep^[k] (X ^ (2 * n), 0)).1 (oscStep^[k] (X ^ (2 * n), 0)).2,
    by simp [oscT_xpow], fun k hk x => oscIter_chain hP hQ h1 k (by omega) x, ?_⟩
  obtain ⟨-, -, hn⟩ := oscIter_inv hP hQ h1 n le_rfl
  set P := (oscStep^[n] (X ^ (2 * n), (0 : ℝ[X]))).1
  set Q := (oscStep^[n] (X ^ (2 * n), (0 : ℝ[X]))).2
  rw [Nat.sub_self, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at hn
  have hPQ : P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0 := by
    by_contra h; push_neg at h; rw [h.1, h.2] at hn; norm_num at hn
  intro hc
  apply osc_no_limit hPQ
  refine ⟨0, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ, hδ, fun x hx0 hx => ?_⟩
  have hx0' : x ≠ 0 := by rw [sub_zero] at hx0; exact abs_pos.mp hx0
  have := h x hx
  simpa [oscT, hx0'] using this

/-- Problem 32: for `f(x) = x^{2n+1} sin(1/x)` (`f(0) = 0`), the derivatives
`f', …, f⁽ⁿ⁾` exist everywhere, `f⁽ⁿ⁾` is continuous at `0`, but `f⁽ⁿ⁾` is not
differentiable at `0`. -/
theorem problem32 (n : ℕ) :
    ∃ F : ℕ → ℝ → ℝ, F 0 = (fun x => if x = 0 then 0 else x ^ (2 * n + 1) * sin (1 / x)) ∧
      (∀ k < n, ∀ x, HasDerivAtPoint (F k) x (F (k + 1) x)) ∧ ContinuousAtPoint (F n) 0 ∧
      ¬ DifferentiableAtPoint (F n) 0 := by
  obtain ⟨hP, hQ, h1⟩ := xpow_low (2 * n + 1)
  refine ⟨fun k => oscT (oscStep^[k] (X ^ (2 * n + 1), 0)).1 (oscStep^[k] (X ^ (2 * n + 1), 0)).2,
    by simp [oscT_xpow], fun k hk x => oscIter_chain hP hQ h1 k (by omega) x, ?_⟩
  obtain ⟨hP', hQ', hn⟩ := oscIter_inv hP hQ h1 n (by omega)
  set P := (oscStep^[n] (X ^ (2 * n + 1), (0 : ℝ[X]))).1
  set Q := (oscStep^[n] (X ^ (2 * n + 1), (0 : ℝ[X]))).2
  rw [show 2 * n + 1 - 2 * n = 1 by omega] at hP' hQ' hn
  have hP0 : P.coeff 0 = 0 := hP' 0 (by omega)
  have hQ0 : Q.coeff 0 = 0 := hQ' 0 (by omega)
  have hval : ∀ x, x ≠ 0 → oscT P Q x =
      x * (P.divX.eval x * sin (1 / x) + Q.divX.eval x * cos (1 / x)) := by
    intro x hx
    simp only [oscT, hx, if_false]
    rw [eval_eq_mul_divX hP0, eval_eq_mul_divX hQ0]; ring
  refine ⟨?_, ?_⟩
  · -- continuity: `|f⁽ⁿ⁾(x)| ≤ |x| (|P₁(x)| + |Q₁(x)|)`
    show ContinuousAtPoint (oscT P Q) 0
    apply Bridge.of_continuousAt
    have h0 : oscT P Q 0 = 0 := by simp [oscT]
    rw [ContinuousAt, h0]
    have hb : Tendsto (fun x : ℝ => |x| * (|P.divX.eval x| + |Q.divX.eval x|)) (𝓝 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun x : ℝ => |x| * (|P.divX.eval x| + |Q.divX.eval x|))
        ).tendsto 0
      simpa using this
    refine squeeze_zero_norm (fun x => ?_) hb
    by_cases hx : x = 0
    · subst hx; simp [h0]
    · rw [Real.norm_eq_abs, hval x hx, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
      calc |P.divX.eval x * sin (1 / x) + Q.divX.eval x * cos (1 / x)|
          ≤ |P.divX.eval x * sin (1 / x)| + |Q.divX.eval x * cos (1 / x)| := abs_add_le _ _
        _ ≤ |P.divX.eval x| * 1 + |Q.divX.eval x| * 1 := by
            rw [abs_mul, abs_mul]
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = _ := by ring
  · -- non-differentiability: the difference quotient is `P₁(h) sin(1/h) + Q₁(h) cos(1/h)`
    rintro ⟨d, hd⟩
    change HasDerivAtPoint (oscT P Q) 0 d at hd
    have hPQ : P.divX.eval 0 ≠ 0 ∨ Q.divX.eval 0 ≠ 0 := by
      rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_divX, coeff_divX]
      by_contra h; push_neg at h; rw [h.1, h.2] at hn; norm_num at hn
    apply osc_no_limit hPQ
    refine ⟨d, Chapter05.problem11 one_pos (fun h hh0 _ => ?_) hd⟩
    have hh : h ≠ 0 := by rw [sub_zero] at hh0; exact abs_pos.mp hh0
    show (oscT P Q (0 + h) - oscT P Q 0) / h = _
    rw [zero_add, hval h hh]
    simp only [oscT, if_true, sub_zero]
    field_simp

end Chapter10
end Spivak
