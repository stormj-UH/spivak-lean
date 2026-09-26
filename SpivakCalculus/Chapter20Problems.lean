/-
# Spivak, *Calculus*, Chapter 20: Approximation by Polynomial Functions (Problems)

All problems of Chapter 20.  Higher derivatives are derivative sequences `F : ℕ → ℝ → ℝ`
(`F 0 = f`, `(F k)' = F (k+1)` in Spivak's sense), on all of `ℝ` (`DerivSeq`) or near a
point (`DerivSeqNear`); "the Taylor polynomial of `f`" is stated for *every* derivative
sequence of `f`, which is legitimate since higher derivatives are unique
(`derivSeqNear_unique`, `taylor_eq_of`).

* Problem 1: ten Taylor polynomials (`problem1_i` … `problem1_x`).
* Problem 2: rewriting polynomials in powers of `x - 3` and why (`problem2_why`).
* Problems 3–4: explicit sums approximating `sin 1, sin 2, sin ½, e, e², sin 10, e¹⁰,
  arctan(1/10)` with proved error bounds (including errors `10^{-10¹⁰}`, `10⁻¹⁰⁰⁰`).
* Problem 5: approximate solutions of `x² = cos x` and `2x² = x sin x + cos² x`.
* Problem 6: Machin-type formulas for `π/4` and `π = 3.14159…`.
* Problem 7: the binomial series: Taylor polynomial, Cauchy and Lagrange remainders, signs.
* Problem 8: Taylor coefficients of `f + g`, `fg` (Leibniz), `f'`, `∫ₐˣ f`, `∫₀ˣ f`.
* Problem 9: `sin(x²)` and in general `g(xⁿ)`.
* Problems 10–14: remainder estimates; the inductive proof of Theorem 1; Theorem 1 from
  Taylor's Theorem; Cauchy/Lagrange from the integral form.
* Problem 15: Landau's inequality `|f'| ≤ 2√(M₀M₂)` and its consequences at `∞`.
* Problem 16: the Schwarz second derivative.
* Problems 17–19: the tangent line for `f'' > 0`; `f'' = f`; uniqueness for
  `f⁽ⁿ⁾ = ∑ aⱼf⁽ʲ⁾` with the exponential solutions.
* Problems 20–21: Schwarz second derivative `0` implies linear; `x⁴ sin(1/x²)`, and the
  condition `(∗)` with continuous `m` implies `f'' = m`.
-/
import SpivakCalculus.Chapter20Text
import SpivakCalculus.Chapter18Problems
import SpivakCalculus.Chapter15Problems
import SpivakCalculus.Chapter11Problems
import SpivakCalculus.Chapter13Problems
import SpivakCalculus.Chapter14Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter20

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real MeasureTheory Finset

/-! ## Tools -/

/-- `F` is a derivative sequence up to order `n` on `(a - δ, a + δ)`: `F 0 = f` and
`(F k)' = F (k + 1)` there for `k < n`. -/
def DerivSeqNear (F : ℕ → ℝ → ℝ) (n : ℕ) (a δ : ℝ) : Prop :=
  ∀ k < n, ∀ x, |x - a| < δ → HasDerivAtPoint (F k) x (F (k + 1) x)

theorem DerivSeqNear.mono {F : ℕ → ℝ → ℝ} {n : ℕ} {a δ δ' : ℝ} (h : DerivSeqNear F n a δ)
    (hδ : δ' ≤ δ) : DerivSeqNear F n a δ' :=
  fun k hk x hx => h k hk x (lt_of_lt_of_le hx hδ)

theorem DerivSeq.near {F : ℕ → ℝ → ℝ} (hF : DerivSeq F) (n : ℕ) (a δ : ℝ) : DerivSeqNear F n a δ :=
  fun k _ x _ => hF k x

/-- Higher derivatives are unique: two derivative sequences of the same function agree. -/
theorem derivSeqNear_unique {F G : ℕ → ℝ → ℝ} {n : ℕ} {a δ : ℝ}
    (hF : DerivSeqNear F n a δ) (hG : DerivSeqNear G n a δ)
    (h0 : ∀ x, |x - a| < δ → F 0 x = G 0 x) : ∀ k ≤ n, ∀ x, |x - a| < δ → F k x = G k x := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ k ih =>
    intro hk x hx
    have hfg := ih (by omega)
    have hr : 0 < δ - |x - a| := by linarith
    have h2 : HasDerivAtPoint (F k) x (G (k + 1) x) :=
      problem21_b hr (fun y hy => (hfg y (by
        have := abs_sub_le y x a; linarith)).symm) (hG k (by omega) x hx)
    exact deriv_unique (hF k (by omega) x hx) h2

theorem derivSeq_unique {F G : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hG : DerivSeq G) (h0 : F 0 = G 0) :
    F = G := by
  funext k x
  exact derivSeqNear_unique (hF.near k x 1) (hG.near k x 1) (fun y _ => by rw [h0]) k le_rfl x
    (by simp)

/-- The Taylor polynomial depends only on the function near `a`. -/
theorem taylor_eq_of {F G : ℕ → ℝ → ℝ} {n : ℕ} {a δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hF : DerivSeqNear F n a δ) (hG : DerivSeqNear G n a δ')
    (h0 : ∀ x, |x - a| < δ → F 0 x = G 0 x) : taylor F n a = taylor G n a := by
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  funext x
  simp only [taylor]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [derivSeqNear_unique (hF.mono (min_le_left _ _)) (hG.mono (min_le_right _ _))
    (fun y hy => h0 y (lt_of_lt_of_le hy (min_le_left _ _))) k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) a (by simpa using hm)]

/-- If `|f(x) - Σ bᵢ(x-a)ⁱ| ≤ C|x - a|ᵐ⁺²` near `a`, then `Σ bᵢ(x-a)ⁱ` is the Taylor
polynomial of degree `m + 1` (the Corollary to Theorem 3). -/
theorem taylor_of_bound {F : ℕ → ℝ → ℝ} {m : ℕ} {a δ C : ℝ} (hδ : 0 < δ)
    (hF : DerivSeqNear F (m + 1) a δ) (b : ℕ → ℝ)
    (hb : ∀ x, |x - a| < δ → |F 0 x - polyA b (m + 1) a x| ≤ C * |x - a| ^ (m + 1 + 1)) :
    taylor F (m + 1) a = polyA b (m + 1) a := by
  have hc := corollary hδ (fun k hk x hx => hF k (by omega) x hx) (hF m (by omega) a (by simpa using hδ)) b
    (equalUpTo_of_bound hδ hb)
  funext x
  simp only [taylor, polyA]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-! ## Problem 1 -/

/-- The derivatives of `e^{eˣ}`. -/
noncomputable def expExpD : ℕ → ℝ → ℝ
  | 0 => fun x => exp (exp x)
  | 1 => fun x => exp x * exp (exp x)
  | 2 => fun x => (exp x + exp x ^ 2) * exp (exp x)
  | _ => fun x => (exp x + 3 * exp x ^ 2 + exp x ^ 3) * exp (exp x)

theorem expExpD_deriv : DerivSeqNear expExpD 3 0 1 := by
  intro k hk x _
  apply Bridge.of_hasDerivAt
  have h1 := Real.hasDerivAt_exp x
  have h2 := h1.exp
  have h3 : HasDerivAt (fun x => exp x ^ 2) (2 * exp x * exp x) x :=
    (h1.pow 2).congr_deriv (by norm_num)
  interval_cases k
  · show HasDerivAt (fun x => exp (exp x)) (exp x * exp (exp x)) x
    exact h2.congr_deriv (by ring)
  · show HasDerivAt (fun x => exp x * exp (exp x)) ((exp x + exp x ^ 2) * exp (exp x)) x
    exact (h1.mul h2).congr_deriv (by ring)
  · show HasDerivAt (fun x => (exp x + exp x ^ 2) * exp (exp x))
      ((exp x + 3 * exp x ^ 2 + exp x ^ 3) * exp (exp x)) x
    exact ((h1.add h3).mul h2).congr_deriv (by simp only [Pi.add_apply]; ring)

/-- Problem 1(i): the Taylor polynomial of degree 3 at 0 of `f(x) = e^{eˣ}` is
`e(1 + x + x² + 5x³/6)`. -/
theorem problem1_i {F : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hF : DerivSeqNear F 3 0 δ)
    (h0 : ∀ x, |x - 0| < δ → F 0 x = exp (exp x)) (x : ℝ) :
    taylor F 3 0 x = exp 1 * (1 + x + x ^ 2 + 5 / 6 * x ^ 3) := by
  rw [taylor_eq_of hδ one_pos hF expExpD_deriv h0]
  simp [taylor, Finset.sum_range_succ, expExpD, Nat.factorial]
  ring

/-- The derivatives of `e^{sin x}`. -/
noncomputable def expSinD : ℕ → ℝ → ℝ
  | 0 => fun x => exp (sin x)
  | 1 => fun x => cos x * exp (sin x)
  | 2 => fun x => (cos x ^ 2 - sin x) * exp (sin x)
  | _ => fun x => (cos x ^ 3 - 3 * sin x * cos x - cos x) * exp (sin x)

theorem expSinD_deriv : DerivSeqNear expSinD 3 0 1 := by
  intro k hk x _
  apply Bridge.of_hasDerivAt
  have hs := Real.hasDerivAt_sin x
  have hc := Real.hasDerivAt_cos x
  have h2 := hs.exp
  have h3 : HasDerivAt (fun x => cos x ^ 2) (2 * cos x * -sin x) x :=
    (hc.pow 2).congr_deriv (by norm_num)
  interval_cases k
  · show HasDerivAt (fun x => exp (sin x)) (cos x * exp (sin x)) x
    exact h2.congr_deriv (by ring)
  · show HasDerivAt (fun x => cos x * exp (sin x)) ((cos x ^ 2 - sin x) * exp (sin x)) x
    exact (hc.mul h2).congr_deriv (by ring)
  · show HasDerivAt (fun x => (cos x ^ 2 - sin x) * exp (sin x))
      ((cos x ^ 3 - 3 * sin x * cos x - cos x) * exp (sin x)) x
    exact ((h3.sub hs).mul h2).congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- Problem 1(ii): the Taylor polynomial of degree 3 at 0 of `f(x) = e^{sin x}` is
`1 + x + x²/2`. -/
theorem problem1_ii {F : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hF : DerivSeqNear F 3 0 δ)
    (h0 : ∀ x, |x - 0| < δ → F 0 x = exp (sin x)) (x : ℝ) :
    taylor F 3 0 x = 1 + x + x ^ 2 / 2 := by
  rw [taylor_eq_of hδ one_pos hF expSinD_deriv h0]
  simp [taylor, Finset.sum_range_succ, expSinD, Nat.factorial]
  ring

theorem sinD_even_pi2 (i : ℕ) : sinD (2 * i) (π / 2) = (-1) ^ i := by
  simp only [sinD]; push_cast
  rw [show π / 2 + 2 * (i : ℝ) * (π / 2) = i * π + π / 2 by ring, Real.sin_add_pi_div_two,
    Real.cos_nat_mul_pi]

theorem sinD_odd_pi2 (i : ℕ) : sinD (2 * i + 1) (π / 2) = 0 := by
  simp only [sinD]
  rw [show π / 2 + ((2 * i + 1 : ℕ) : ℝ) * (π / 2) = ((i + 1 : ℕ) : ℝ) * π by push_cast; ring,
    Real.sin_nat_mul_pi]

/-- Problem 1(iii): the Taylor polynomial of degree `2n` of `sin` at `π/2` is
`∑_{i ≤ n} (-1)ⁱ (x - π/2)²ⁱ/(2i)!`. -/
theorem problem1_iii {F : ℕ → ℝ → ℝ} {δ : ℝ} (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F (2 * n) (π / 2) δ) (h0 : ∀ x, |x - π / 2| < δ → F 0 x = sin x) (x : ℝ) :
    taylor F (2 * n) (π / 2) x =
      ∑ i ∈ range (n + 1), (-1) ^ i * (x - π / 2) ^ (2 * i) / (2 * i).factorial := by
  rw [taylor_eq_of hδ one_pos hF (sinD_deriv.near _ _ _) (fun y hy => by rw [h0 y hy, sinD_zero]),
    taylor_even sinD_even_pi2 sinD_odd_pi2]

theorem cosD_even_pi (i : ℕ) : cosD (2 * i) π = (-1) ^ (i + 1) := by
  simp only [cosD]
  rw [show π + ((2 * i : ℕ) : ℝ) * (π / 2) = ((i + 1 : ℕ) : ℝ) * π by push_cast; ring,
    Real.cos_nat_mul_pi]

theorem cosD_odd_pi (i : ℕ) : cosD (2 * i + 1) π = 0 := by
  simp only [cosD]
  rw [show π + ((2 * i + 1 : ℕ) : ℝ) * (π / 2) = ((i + 1 : ℕ) : ℝ) * π + π / 2 by push_cast; ring,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

/-- Problem 1(iv): the Taylor polynomial of degree `2n` of `cos` at `π` is
`∑_{i ≤ n} (-1)ⁱ⁺¹ (x - π)²ⁱ/(2i)!`. -/
theorem problem1_iv {F : ℕ → ℝ → ℝ} {δ : ℝ} (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F (2 * n) π δ) (h0 : ∀ x, |x - π| < δ → F 0 x = cos x) (x : ℝ) :
    taylor F (2 * n) π x =
      ∑ i ∈ range (n + 1), (-1) ^ (i + 1) * (x - π) ^ (2 * i) / (2 * i).factorial := by
  rw [taylor_eq_of hδ one_pos hF (cosD_deriv.near _ _ _) (fun y hy => by rw [h0 y hy, cosD_zero]),
    taylor_even cosD_even_pi cosD_odd_pi]

/-- Problem 1(v): the Taylor polynomial of degree `n` of `exp` at `1` is
`∑_{k ≤ n} e (x - 1)ᵏ/k!`. -/
theorem problem1_v {F : ℕ → ℝ → ℝ} {δ : ℝ} (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F n 1 δ) (h0 : ∀ x, |x - 1| < δ → F 0 x = exp x) (x : ℝ) :
    taylor F n 1 x = ∑ k ∈ range (n + 1), exp 1 * (x - 1) ^ k / k.factorial := by
  rw [taylor_eq_of hδ one_pos hF (expD_deriv.near _ _ _) (fun y hy => h0 y hy)]
  simp only [taylor, expD]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Problem 1(vi): the Taylor polynomial of degree `n` of `log` at `2` is
`log 2 + ∑_{k=1}^{n} (-1)ᵏ⁻¹ (x - 2)ᵏ/(k 2ᵏ)`. -/
theorem problem1_vi {F : ℕ → ℝ → ℝ} {δ : ℝ} (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F n 2 δ) (h0 : ∀ x, |x - 2| < δ → F 0 x = Real.log x) (x : ℝ) :
    taylor F n 2 x = Real.log 2 +
      ∑ k ∈ range n, (-1) ^ k * (x - 2) ^ (k + 1) / ((k + 1) * 2 ^ (k + 1)) := by
  have hL : DerivSeqNear logD n 2 2 := fun k _ y hy =>
    logD_deriv k (by have := (abs_lt.mp hy).1; linarith)
  rw [taylor_eq_of hδ two_pos hF hL (fun y hy => h0 y hy), taylor, Finset.sum_range_succ']
  simp only [logD, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-- The derivatives of `x⁵ + x³ + x`. -/
noncomputable def quinticD : ℕ → ℝ → ℝ
  | 0 => fun x => x ^ 5 + x ^ 3 + x
  | 1 => fun x => 5 * x ^ 4 + 3 * x ^ 2 + 1
  | 2 => fun x => 20 * x ^ 3 + 6 * x
  | 3 => fun x => 60 * x ^ 2 + 6
  | _ => fun x => 120 * x

theorem quinticD_deriv (a δ : ℝ) : DerivSeqNear quinticD 4 a δ := by
  intro k hk x _
  apply Bridge.of_hasDerivAt
  have p1 := hasDerivAt_id' x
  have p2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  have p3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
  have p4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := (hasDerivAt_pow 4 x).congr_deriv (by norm_num)
  have p5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * x ^ 4) x := (hasDerivAt_pow 5 x).congr_deriv (by norm_num)
  interval_cases k
  · show HasDerivAt (fun x => x ^ 5 + x ^ 3 + x) (5 * x ^ 4 + 3 * x ^ 2 + 1) x
    exact (p5.add p3).add p1
  · show HasDerivAt (fun x => 5 * x ^ 4 + 3 * x ^ 2 + 1) (20 * x ^ 3 + 6 * x) x
    exact (((p4.const_mul 5).add (p2.const_mul 3)).add_const 1).congr_deriv (by ring)
  · show HasDerivAt (fun x => 20 * x ^ 3 + 6 * x) (60 * x ^ 2 + 6) x
    exact ((p3.const_mul 20).add (p1.const_mul 6)).congr_deriv (by ring)
  · show HasDerivAt (fun x => 60 * x ^ 2 + 6) (120 * x) x
    exact ((p2.const_mul 60).add_const 6).congr_deriv (by ring)

/-- Problem 1(vii): the Taylor polynomial of degree 4 at 0 of `x⁵ + x³ + x` is `x³ + x`. -/
theorem problem1_vii {F : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hF : DerivSeqNear F 4 0 δ)
    (h0 : ∀ x, |x - 0| < δ → F 0 x = x ^ 5 + x ^ 3 + x) (x : ℝ) :
    taylor F 4 0 x = x ^ 3 + x := by
  rw [taylor_eq_of hδ one_pos hF (quinticD_deriv 0 1) h0]
  simp [taylor, Finset.sum_range_succ, quinticD, Nat.factorial]
  ring

/-- Problem 1(viii): the Taylor polynomial of degree 4 at 1 of `x⁵ + x³ + x` is
`3 + 9(x-1) + 13(x-1)² + 11(x-1)³ + 5(x-1)⁴`. -/
theorem problem1_viii {F : ℕ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hF : DerivSeqNear F 4 1 δ)
    (h0 : ∀ x, |x - 1| < δ → F 0 x = x ^ 5 + x ^ 3 + x) (x : ℝ) :
    taylor F 4 1 x = 3 + 9 * (x - 1) + 13 * (x - 1) ^ 2 + 11 * (x - 1) ^ 3 + 5 * (x - 1) ^ 4 := by
  rw [taylor_eq_of hδ one_pos hF (quinticD_deriv 1 1) h0]
  simp [taylor, Finset.sum_range_succ, quinticD, Nat.factorial]
  ring

/-- The coefficients `1, 0, -1, 0, 1, …` of `1 - x² + x⁴ - ⋯`. -/
noncomputable def invSqCoeff (k : ℕ) : ℝ := if k % 2 = 0 then (-1) ^ (k / 2) else 0

theorem polyA_invSq (n : ℕ) (x : ℝ) :
    polyA invSqCoeff (2 * n + 1) 0 x = ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) := by
  rw [polyA, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sum_range_two_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [invSqCoeff, show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega,
    show 2 * i / 2 = i by omega, sub_zero]
  simp

/-- Problem 1(ix): the Taylor polynomial of degree `2n+1` at 0 of `1/(1+x²)` is
`1 - x² + x⁴ - ⋯ + (-1)ⁿx²ⁿ` (by the Corollary, from the division identity). -/
theorem problem1_ix {F : ℕ → ℝ → ℝ} {δ : ℝ} (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F (2 * n + 1) 0 δ) (h0 : ∀ x, |x - 0| < δ → F 0 x = 1 / (1 + x ^ 2))
    (x : ℝ) : taylor F (2 * n + 1) 0 x = ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (2 * i) := by
  rw [taylor_of_bound (C := 1) hδ hF invSqCoeff (fun y hy => ?_), polyA_invSq]
  rw [h0 y hy, polyA_invSq, arctan_div_identity n y, add_sub_cancel_left, sub_zero, abs_div,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul,
    abs_of_pos (show (0:ℝ) < 1 + y ^ 2 by positivity), abs_pow,
    show 2 * n + 1 + 1 = 2 * n + 2 by ring]
  exact div_le_self (by positivity) (by nlinarith [sq_nonneg y])

/-- Problem 1(x): the Taylor polynomial of degree `n` at 0 of `1/(1+x)` is
`1 - x + x² - ⋯ + (-1)ⁿxⁿ`. -/
theorem problem1_x {F : ℕ → ℝ → ℝ} {δ : ℝ} (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F n 0 δ) (h0 : ∀ x, |x - 0| < δ → F 0 x = 1 / (1 + x))
    (x : ℝ) : taylor F n 0 x = ∑ k ∈ range (n + 1), (-1) ^ k * x ^ k := by
  cases n with
  | zero => simp [taylor_zero, h0 0 (by simpa using hδ)]
  | succ m =>
    have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
    have hp : polyA (fun k => (-1) ^ k) (m + 1) 0 = fun x => ∑ k ∈ range (m + 1 + 1), (-1) ^ k * x ^ k := by
      funext y; simp [polyA]
    rw [taylor_of_bound (C := 2) hδ' (hF.mono (min_le_left _ _)) (fun k => (-1) ^ k) (fun y hy => ?_), hp]
    have hy1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
    rw [sub_zero] at hy2 ⊢
    have hlt := abs_lt.mp hy2
    have h1y : (0:ℝ) < 1 + y := by linarith
    rw [h0 y hy1, hp]
    show |1 / (1 + y) - ∑ k ∈ range (m + 1 + 1), (-1) ^ k * y ^ k| ≤ 2 * |y| ^ (m + 1 + 1)
    rw [log_div_identity (m + 1 + 1) h1y.ne', add_sub_cancel_left, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos h1y, div_le_iff₀ h1y]
    have : 0 ≤ |y| ^ (m + 1 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2 * (1 + y) by linarith) this]

/-! ## Problem 2 -/

/-- The derivative sequence of `p(x) = ∑_{i ≤ n} cᵢ xⁱ`:
`p⁽ᵏ⁾(x) = ∑ cᵢ · i(i-1)⋯(i-k+1) · xⁱ⁻ᵏ`. -/
noncomputable def polyD (c : ℕ → ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), c i * (i.descFactorial k : ℝ) * x ^ (i - k)

theorem polyD_deriv (c : ℕ → ℝ) (n : ℕ) : DerivSeq (polyD c n) := by
  intro k x
  apply Bridge.of_hasDerivAt
  have h := HasDerivAt.fun_sum (u := range (n + 1))
    (A := fun i y => c i * (i.descFactorial k : ℝ) * y ^ (i - k))
    (A' := fun i => c i * (i.descFactorial k : ℝ) * (((i - k : ℕ) : ℝ) * x ^ (i - k - 1)))
    (x := x) (fun i _ => (hasDerivAt_pow (i - k) x).const_mul _)
  refine h.congr_deriv ?_
  simp only [polyD]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.descFactorial_succ, Nat.sub_sub]; push_cast; ring

theorem polyD_zero (c : ℕ → ℝ) (n : ℕ) : polyD c n 0 = fun x => ∑ i ∈ range (n + 1), c i * x ^ i := by
  funext x; simp [polyD]

theorem polyD_top (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : polyD c n (n + 1) x = 0 := by
  simp only [polyD]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by simpa [Nat.lt_succ_iff] using hi)]
  simp

/-- Problem 2 ("Why?"): a polynomial of degree `≤ n` equals its own Taylor polynomial of
degree `n` at any point `a` (its `(n+1)`st derivative is `0`, so the remainder vanishes).
So to write it as a polynomial in `x - 3` one computes `P_{n,3}`. -/
theorem problem2_why {F : ℕ → ℝ → ℝ} (c : ℕ → ℝ) (n : ℕ) (hF : DerivSeq F)
    (h0 : F 0 = fun x => ∑ i ∈ range (n + 1), c i * x ^ i) (a x : ℝ) :
    taylor F n a x = ∑ i ∈ range (n + 1), c i * x ^ i := by
  have hFP : F = polyD c n := derivSeq_unique hF (polyD_deriv c n) (by rw [h0, polyD_zero])
  subst hFP
  have h := remainder_bound (F := polyD c n) (n := n) (a := a) (x := x) (M := 0)
    (polyD_deriv c n).on (fun t _ => by rw [polyD_top]; simp)
  rw [zero_mul, zero_div] at h
  have h' : remainder (polyD c n) n a x = 0 := abs_nonpos_iff.mp h
  rw [remainder, sub_eq_zero, polyD_zero] at h'
  exact h'.symm

/-- Problem 2(i): `x² - 4x - 9 = (x-3)² + 2(x-3) - 12`, which is `P_{2,3}`. -/
theorem problem2_i {F : ℕ → ℝ → ℝ} (hF : DerivSeq F) (h0 : F 0 = fun x => x ^ 2 - 4 * x - 9) (x : ℝ) :
    taylor F 2 3 x = (x - 3) ^ 2 + 2 * (x - 3) - 12 ∧
      x ^ 2 - 4 * x - 9 = (x - 3) ^ 2 + 2 * (x - 3) - 12 := by
  have h := problem2_why (fun i => ([-9, -4, 1] : List ℝ).getD i 0) 2 hF
    (by rw [h0]; funext y; simp [Finset.sum_range_succ]; ring) 3 x
  simp [Finset.sum_range_succ] at h
  exact ⟨by rw [h]; ring, by ring⟩

/-- Problem 2(ii): `x⁴ - 12x³ + 44x² + 2x + 1 = (x-3)⁴ - 10(x-3)² + 50(x-3) + 160`. -/
theorem problem2_ii {F : ℕ → ℝ → ℝ} (hF : DerivSeq F)
    (h0 : F 0 = fun x => x ^ 4 - 12 * x ^ 3 + 44 * x ^ 2 + 2 * x + 1) (x : ℝ) :
    taylor F 4 3 x = (x - 3) ^ 4 - 10 * (x - 3) ^ 2 + 50 * (x - 3) + 160 ∧
      x ^ 4 - 12 * x ^ 3 + 44 * x ^ 2 + 2 * x + 1 =
        (x - 3) ^ 4 - 10 * (x - 3) ^ 2 + 50 * (x - 3) + 160 := by
  have h := problem2_why (fun i => ([1, 2, 44, -12, 1] : List ℝ).getD i 0) 4 hF
    (by rw [h0]; funext y; simp [Finset.sum_range_succ]; ring) 3 x
  simp [Finset.sum_range_succ] at h
  exact ⟨by rw [h]; ring, by ring⟩

/-- Problem 2(iii): `x⁵ = (x-3)⁵ + 15(x-3)⁴ + 90(x-3)³ + 270(x-3)² + 405(x-3) + 243`. -/
theorem problem2_iii {F : ℕ → ℝ → ℝ} (hF : DerivSeq F) (h0 : F 0 = fun x => x ^ 5) (x : ℝ) :
    taylor F 5 3 x = (x - 3) ^ 5 + 15 * (x - 3) ^ 4 + 90 * (x - 3) ^ 3 + 270 * (x - 3) ^ 2 +
        405 * (x - 3) + 243 ∧
      x ^ 5 = (x - 3) ^ 5 + 15 * (x - 3) ^ 4 + 90 * (x - 3) ^ 3 + 270 * (x - 3) ^ 2 +
        405 * (x - 3) + 243 := by
  have h := problem2_why (fun i => if i = 5 then 1 else 0) 5 hF
    (by rw [h0]; funext y; simp [Finset.sum_range_succ]) 3 x
  simp [Finset.sum_range_succ] at h
  exact ⟨by rw [h]; ring, by ring⟩

/-- Problem 2(iv): `ax² + bx + c = a(x-3)² + (6a+b)(x-3) + (9a+3b+c)`. -/
theorem problem2_iv {F : ℕ → ℝ → ℝ} (a b c : ℝ) (hF : DerivSeq F)
    (h0 : F 0 = fun x => a * x ^ 2 + b * x + c) (x : ℝ) :
    taylor F 2 3 x = a * (x - 3) ^ 2 + (6 * a + b) * (x - 3) + (9 * a + 3 * b + c) ∧
      a * x ^ 2 + b * x + c = a * (x - 3) ^ 2 + (6 * a + b) * (x - 3) + (9 * a + 3 * b + c) := by
  have h := problem2_why (fun i => ([c, b, a] : List ℝ).getD i 0) 2 hF
    (by rw [h0]; funext y; simp [Finset.sum_range_succ]; ring) 3 x
  simp [Finset.sum_range_succ] at h
  exact ⟨by rw [h]; ring, by ring⟩


/-! ## Problem 3 -/

/-- Problem 3(i): `sin 1 = ∑_{i ≤ 8} (-1)ⁱ/(2i+1)!` with error `< 10⁻¹⁷` (`19! > 10¹⁷`). -/
theorem problem3_i :
    |sin 1 - ∑ i ∈ range 9, (-1) ^ i / ((2 * i + 1).factorial : ℝ)| < 1 / 10 ^ 17 := by
  have h := sin_error' 8 1
  simp only [one_pow, mul_one, abs_one] at h
  refine lt_of_le_of_lt h ?_
  norm_num [Nat.factorial]

/-- Problem 3(ii): `sin 2 = ∑_{i ≤ 9} (-1)ⁱ2²ⁱ⁺¹/(2i+1)!` with error `< 10⁻¹²`. -/
theorem problem3_ii :
    |sin 2 - ∑ i ∈ range 10, (-1) ^ i * (2:ℝ) ^ (2 * i + 1) / (2 * i + 1).factorial| < 1 / 10 ^ 12 := by
  refine lt_of_le_of_lt (sin_error 9 2) ?_
  norm_num [Nat.factorial]

/-- Problem 3(iii): `sin(1/2) = ∑_{i ≤ 8} (-1)ⁱ(1/2)²ⁱ⁺¹/(2i+1)!` with error `< 10⁻²⁰`. -/
theorem problem3_iii :
    |sin (1 / 2) - ∑ i ∈ range 9, (-1) ^ i * (1 / 2 : ℝ) ^ (2 * i + 1) / (2 * i + 1).factorial| <
      1 / 10 ^ 20 := by
  refine lt_of_le_of_lt (sin_error 8 (1 / 2)) ?_
  norm_num [Nat.factorial]

/-- Problem 3(iv): `e = ∑_{k ≤ 7} 1/k!` with error `< 10⁻⁴`. -/
theorem problem3_iv : |exp 1 - ∑ k ∈ range 8, 1 / (k.factorial : ℝ)| < 1 / 10 ^ 4 := by
  obtain ⟨h0, h1⟩ := exp_remainder_three 7 one_pos
  simp only [one_pow, Real.rpow_one] at h0 h1
  rw [abs_of_pos h0]
  refine lt_of_lt_of_le h1 ?_
  norm_num [Nat.factorial]

/-- Problem 3(v): `e² = ∑_{k ≤ 13} 2ᵏ/k!` with error `< 10⁻⁵`.
**Correction to Spivak (answer section):** p. 647 gives `∑_{i=0}^{11} 2ⁱ/i!`, justified by
`3²·2ⁿ⁺¹/(n+1)! < 10⁻⁵ for n + 1 ≥ 12`.  That inequality is false at `n + 1 = 12`
(`9·2¹²/12! ≈ 7.7·10⁻⁵`), and indeed `∑_{i=0}^{11} 2ⁱ/i!` misses `e²` by about `1.01·10⁻⁵`, so
eleven is not enough; Spivak's own estimate first works at `n + 1 = 14`, i.e. `∑_{k ≤ 13}`. -/
theorem problem3_v : |exp 2 - ∑ k ∈ range 14, (2:ℝ) ^ k / k.factorial| < 1 / 10 ^ 5 := by
  obtain ⟨h0, h1⟩ := exp_remainder_three 13 two_pos
  rw [show (3:ℝ) ^ (2:ℝ) = 9 by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num]
    at h1
  rw [abs_of_pos h0]
  refine lt_of_lt_of_le h1 ?_
  norm_num [Nat.factorial]

/-! ## Problem 4 -/

/-- `(2K)! ≥ Kᴷ`. -/
theorem pow_self_le_factorial_two_mul (K : ℕ) : (K : ℝ) ^ K ≤ ((2 * K).factorial : ℝ) := by
  have h1 : K ^ K ≤ (K + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ K) K
  have h2 : (K + 1) ^ K ≤ K.factorial * (K + 1) ^ K :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos K)
  have h3 : K.factorial * (K + 1) ^ K ≤ (K + K).factorial := Nat.factorial_mul_pow_le_factorial
  rw [two_mul]
  exact_mod_cast h1.trans (h2.trans h3)

/-- `|sin 1 - ∑_{i < K} (-1)ⁱ/(2i+1)!| ≤ 1/Kᴷ`. -/
theorem sin_one_error_pow (K : ℕ) (hK : 1 ≤ K) :
    |sin 1 - ∑ i ∈ range K, (-1) ^ i / ((2 * i + 1).factorial : ℝ)| ≤ 1 / (K : ℝ) ^ K := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have h := sin_error n 1
  simp only [one_pow, mul_one, abs_one] at h
  refine h.trans ?_
  rw [show 2 * n + 2 = 2 * (n + 1) by ring]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast pow_self_le_factorial_two_mul (n + 1))

/-- Problem 4(i): `sin 1 = ∑_{i < 10¹⁰} (-1)ⁱ/(2i+1)!` with error `< 10^{-10¹⁰}`,
since `(2·10¹⁰)! ≥ (10¹⁰)^{10¹⁰} = 10^{10¹¹}`. -/
theorem problem4_i :
    |sin 1 - ∑ i ∈ range (10 ^ 10), (-1) ^ i / ((2 * i + 1).factorial : ℝ)| < 1 / 10 ^ (10 ^ 10) := by
  generalize hN : (10 ^ 10 : ℕ) = N
  have hN1 : 1 ≤ N := by rw [← hN]; exact Nat.one_le_pow _ _ (by norm_num)
  have hlt : N < 10 * N := by omega
  refine lt_of_le_of_lt (sin_one_error_pow N hN1) ?_
  apply one_div_lt_one_div_of_lt (by positivity)
  have e : ((N : ℕ) : ℝ) = (10 : ℝ) ^ (10 : ℕ) := by rw [← hN]; push_cast; ring
  rw [e, ← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- Problem 4(ii): `e = ∑_{k < 2000} 1/k!` with error `< 10⁻¹⁰⁰⁰`
(the remainder is `< 3/2000! ≤ 3/1000¹⁰⁰⁰`). -/
theorem problem4_ii : |exp 1 - ∑ k ∈ range 2000, 1 / (k.factorial : ℝ)| < 1 / 10 ^ 1000 := by
  obtain ⟨h0, h1⟩ := exp_remainder_three 1999 one_pos
  simp only [one_pow, Real.rpow_one, show 1999 + 1 = 2000 from rfl] at h0 h1
  rw [abs_of_pos h0]
  refine lt_of_lt_of_le h1 ?_
  have hf := pow_self_le_factorial_two_mul 1000
  rw [show 2 * 1000 = 2000 from rfl] at hf
  have hp : (0:ℝ) < (1000 : ℕ) ^ 1000 := by positivity
  rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : ((1000 : ℕ) : ℝ) ^ 1000 = 10 ^ 1000 * 10 ^ 2000 := by
    push_cast; rw [← pow_add, show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_mul]
  have h3 : (3 : ℝ) ≤ 10 ^ 2000 := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 10) (by norm_num))
  calc 3 * 10 ^ 1000 ≤ (10 : ℝ) ^ 1000 * 10 ^ 2000 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((1000 : ℕ) : ℝ) ^ 1000 := e.symm
    _ ≤ (Nat.factorial 2000 : ℝ) := hf
    _ = 1 * (Nat.factorial 2000 : ℝ) := (one_mul _).symm

/-- Problem 4(iii): `sin 10 = ∑_{i ≤ 29} (-1)ⁱ10²ⁱ⁺¹/(2i+1)!` with error `< 10⁻²⁰`
(`10⁶⁰/60! < 10⁻²⁰`). -/
theorem problem4_iii :
    |sin 10 - ∑ i ∈ range 30, (-1) ^ i * (10:ℝ) ^ (2 * i + 1) / (2 * i + 1).factorial| < 1 / 10 ^ 20 := by
  refine lt_of_le_of_lt (sin_error 29 10) ?_
  norm_num [Nat.factorial]

/-- Problem 4(iv): `e¹⁰ = ∑_{k ≤ 79} 10ᵏ/k!` with error `< 10⁻³⁰`
(`3¹⁰·10⁸⁰/80! < 10⁻³⁰`). -/
theorem problem4_iv : |exp 10 - ∑ k ∈ range 80, (10:ℝ) ^ k / k.factorial| < 1 / 10 ^ 30 := by
  obtain ⟨h0, h1⟩ := exp_remainder_three 79 (show (0:ℝ) < 10 by norm_num)
  rw [show (3:ℝ) ^ (10:ℝ) = 3 ^ 10 by rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]]
    at h1
  rw [abs_of_pos h0]
  refine lt_of_lt_of_le h1 ?_
  norm_num [Nat.factorial]

/-- Problem 4(v): `arctan(1/10) = ∑_{i ≤ 5·10⁹} (-1)ⁱ(1/10)²ⁱ⁺¹/(2i+1)` with error
`< 10^{-10¹⁰}` (the remainder is `≤ (1/10)^{10¹⁰+3}/(10¹⁰+3)`). -/
theorem problem4_v :
    |arctan (1 / 10) - ∑ i ∈ range (5 * 10 ^ 9 + 1), (-1) ^ i * (1 / 10 : ℝ) ^ (2 * i + 1) / (2 * i + 1)| <
      1 / 10 ^ (10 ^ 10) := by
  generalize hM : (5 * 10 ^ 9 : ℕ) = M
  have hMN : 10 ^ 10 < 2 * M + 3 := by rw [← hM]; norm_num
  generalize hN : (10 ^ 10 : ℕ) = N at hMN
  have h := arctan_error M (1 / 10)
  rw [abs_of_pos (show (0:ℝ) < 1 / 10 by norm_num)] at h
  refine lt_of_le_of_lt h ?_
  have hp : (0:ℝ) < (1 / 10) ^ (2 * M + 3) := by positivity
  calc (1 / 10 : ℝ) ^ (2 * M + 3) / (2 * M + 3) ≤ (1 / 10) ^ (2 * M + 3) :=
        div_le_self hp.le (by have : (0:ℝ) ≤ M := M.cast_nonneg; linarith)
    _ < (1 / 10) ^ N := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hMN
    _ = 1 / 10 ^ N := by rw [div_pow, one_pow]

/-! ## Problem 5 -/

/-- Problem 5(a): the two solutions `±c` of `x² = cos x` (Problem 11-38) are approximately
`±√(2/3)`: by `cos x = 1 - x²/2 + R`, `|R| ≤ x⁴/4!`, every solution has
`|x² - 2/3| ≤ x⁴/36 < 1/70`, hence `||x| - √(2/3)| < 1/50`. -/
theorem problem5_a : (∃ c > 0, ∀ x : ℝ, x ^ 2 - cos x = 0 ↔ x = c ∨ x = -c) ∧
    ∀ x : ℝ, x ^ 2 = cos x →
      |x ^ 2 - 2 / 3| ≤ x ^ 4 / 36 ∧ |x ^ 2 - 2 / 3| < 1 / 70 ∧ |(|x| - √(2 / 3))| < 1 / 50 := by
  refine ⟨Chapter11.problem38_a, fun x hx => ?_⟩
  have hc := cos_error' 1 x
  simp [Finset.sum_range_succ, Nat.factorial] at hc
  -- `hc : |cos x - (1 - x²/2)| ≤ |x|⁴/24`
  have hx4 : |x| ^ 4 = x ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have hx2 : x ^ 2 ≤ 1 := by rw [hx]; exact cos_le_one x
  have hA : |x ^ 2 - 2 / 3| ≤ x ^ 4 / 36 := by
    have e : x ^ 2 - 2 / 3 = 2 / 3 * (cos x - (1 - x ^ 2 / 2)) := by rw [← hx]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 / 3)]
    have : |cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
      rw [← hx4]; convert hc using 2; ring
    linarith
  have hu : x ^ 2 ≤ 25 / 36 := by
    have := (abs_le.mp hA).2
    nlinarith [sq_nonneg (x ^ 2)]
  have hB : |x ^ 2 - 2 / 3| < 1 / 70 := by
    have h4 : x ^ 4 ≤ (25 / 36) ^ 2 := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hu 2
    calc |x ^ 2 - 2 / 3| ≤ x ^ 4 / 36 := hA
      _ ≤ (25 / 36) ^ 2 / 36 := by gcongr
      _ < 1 / 70 := by norm_num
  refine ⟨hA, hB, ?_⟩
  set s := √(2 / 3)
  have hs2 : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hs : 4 / 5 < s := by
    rw [show (4 / 5 : ℝ) = √((4 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod : (|x| - s) * (|x| + s) = x ^ 2 - 2 / 3 := by
    rw [← hs2, ← sq_abs x]; ring
  have hpos : 4 / 5 < |x| + s := by linarith [abs_nonneg x]
  rw [show |x| - s = (x ^ 2 - 2 / 3) / (|x| + s) by rw [← hprod]; field_simp, abs_div,
    abs_of_pos (by linarith : (0:ℝ) < |x| + s), div_lt_iff₀ (by linarith)]
  nlinarith

/-- Problem 5(b): the equation `2x² = x sin x + cos² x` has solutions (a positive `x₀` and
`-x₀`: the equation is even), and by `sin x = x + R`, `|R| ≤ |x|³/6`, every solution has
`|x² - 1/2| ≤ (x⁴/6 + x⁶/36)/2 < 1/25`: the solutions are approximately `±1/√2`. -/
theorem problem5_b :
    (∃ x₀ ∈ Ioo (0:ℝ) 1, 2 * x₀ ^ 2 = x₀ * sin x₀ + cos x₀ ^ 2) ∧
    (∀ x : ℝ, 2 * x ^ 2 = x * sin x + cos x ^ 2 → 2 * (-x) ^ 2 = -x * sin (-x) + cos (-x) ^ 2) ∧
    ∀ x : ℝ, 2 * x ^ 2 = x * sin x + cos x ^ 2 →
      |x ^ 2 - 1 / 2| ≤ (x ^ 4 / 6 + x ^ 6 / 36) / 2 ∧ |x ^ 2 - 1 / 2| < 1 / 25 := by
  refine ⟨?_, fun x hx => by simp [sin_neg, cos_neg]; linarith, fun x hx => ?_⟩
  · -- the intermediate value theorem for `g(x) = 2x² - x sin x - cos² x`
    have hg : ContinuousOn (fun x : ℝ => 2 * x ^ 2 - x * sin x - cos x ^ 2) (Icc 0 1) := by fun_prop
    have h0 : (fun x : ℝ => 2 * x ^ 2 - x * sin x - cos x ^ 2) 0 = -1 := by simp
    have h1 : 0 < (fun x : ℝ => 2 * x ^ 2 - x * sin x - cos x ^ 2) 1 := by
      simp only
      have := sin_le_one 1
      have := sin_sq_add_cos_sq (1:ℝ)
      nlinarith [sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])]
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (zero_le_one) hg ⟨by norm_num, h1.le⟩
    simp only at hc0
    refine ⟨c, ⟨?_, ?_⟩, by linarith⟩
    · rcases hc.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hc0; simp at hc0
    · rcases hc.2.lt_or_eq with h | h
      · exact h
      · rw [h] at hc0; linarith
  · have hs := sin_error' 0 x
    simp at hs
    -- `hs : |sin x - x| ≤ |x|³/6`
    set r := sin x - x with hr
    have hsx : |sin x| ≤ |x| := abs_sin_le_abs
    have hsq : sin x ^ 2 ≤ x ^ 2 := by rw [← sq_abs (sin x), ← sq_abs x]; gcongr
    have hcs := sin_sq_add_cos_sq x
    have hxs : x * sin x ≤ x ^ 2 := by
      have := abs_mul x (sin x) ▸ le_abs_self (x * sin x)
      nlinarith [abs_nonneg x, sq_abs x]
    have hx1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin x)]
    have key : x ^ 2 - 1 / 2 = -(x * r + r ^ 2) / 2 := by
      have : sin x = x + r := by rw [hr]; ring
      rw [this] at hx hcs
      nlinarith
    have hr3 : |r| ≤ |x| ^ 3 / 6 := by rw [hr]; exact hs
    have hxr : |x * r + r ^ 2| ≤ x ^ 4 / 6 + x ^ 6 / 36 := by
      have hr0 : 0 ≤ |r| := abs_nonneg r
      have hx0 : 0 ≤ |x| := abs_nonneg x
      calc |x * r + r ^ 2| ≤ |x| * |r| + |r| ^ 2 := by
            rw [← abs_mul, ← sq_abs r]; exact (abs_add_le _ _).trans (by rw [abs_pow, sq_abs])
        _ ≤ |x| * (|x| ^ 3 / 6) + (|x| ^ 3 / 6) ^ 2 := by gcongr
        _ = x ^ 4 / 6 + x ^ 6 / 36 := by
          rw [show x ^ 4 = |x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)],
            show x ^ 6 = |x| ^ 6 by rw [pow_abs, abs_of_nonneg (by positivity)]]; ring
    have hA : |x ^ 2 - 1 / 2| ≤ (x ^ 4 / 6 + x ^ 6 / 36) / 2 := by
      rw [key, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr
    refine ⟨hA, ?_⟩
    set u := x ^ 2 with hu
    have h4 : x ^ 4 = u ^ 2 := by rw [hu]; ring
    have h6 : x ^ 6 = u ^ 3 := by rw [hu]; ring
    rw [h4, h6] at hA
    have hu0 : 0 ≤ u := by positivity
    -- first pass: `u ≤ 1` gives `u ≤ 1/2 + 7/72`
    have hu1 : u ≤ 43 / 72 := by
      have := (abs_le.mp hA).2
      nlinarith [pow_le_one₀ hu0 hx1 (n := 2), pow_le_one₀ hu0 hx1 (n := 3)]
    -- second pass
    have h2 : u ^ 2 ≤ (43 / 72) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
    have h3 : u ^ 3 ≤ (43 / 72) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
    calc |u - 1 / 2| ≤ (u ^ 2 / 6 + u ^ 3 / 36) / 2 := hA
      _ ≤ ((43 / 72) ^ 2 / 6 + (43 / 72) ^ 3 / 36) / 2 := by gcongr
      _ < 1 / 25 := by norm_num

/-! ## Problem 6 -/

/-- Problem 6(a): `π/4 = arctan(1/2) + arctan(1/3) = 4 arctan(1/5) - arctan(1/239)`,
using Problem 15-9 (`arctan x + arctan y = arctan((x+y)/(1-xy))` for `xy < 1`). -/
theorem problem6_a : π / 4 = arctan (1 / 2) + arctan (1 / 3) ∧
    π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239) := by
  have add := Chapter15.problem9_b.1
  constructor
  · rw [add _ _ (by norm_num)]; norm_num
  · have h2 : 2 * arctan (1 / 5) = arctan (5 / 12) := by
      rw [two_mul, add _ _ (by norm_num)]; norm_num
    have h4 : 4 * arctan (1 / 5) = arctan (120 / 119) := by
      rw [show (4:ℝ) * arctan (1 / 5) = 2 * arctan (1 / 5) + 2 * arctan (1 / 5) by ring, h2,
        add _ _ (by norm_num)]; norm_num
    rw [h4, sub_eq_add_neg, ← arctan_neg, add _ _ (by norm_num)]
    norm_num

/-- Problem 6(b): `π = 3.14159…`, from `π = 16 arctan(1/5) - 4 arctan(1/239)` and the
estimates `|arctan x - P_{2n+1}(x)| ≤ |x|²ⁿ⁺³/(2n+3)` with `n = 4` and `n = 0`. -/
theorem problem6_b : 3.14159 < π ∧ π < 3.14160 := by
  have hπ : π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239) := by
    have := problem6_a.2; linarith
  have h1 := abs_le.mp (arctan_error 4 (1 / 5))
  have h2 := abs_le.mp (arctan_error 0 (1 / 239))
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> rw [hπ] <;> norm_num <;> linarith [h1.1, h1.2, h2.1, h2.2]


/-! ## Problem 7: the binomial series -/

/-- The binomial coefficient `(α choose n) = α(α-1)⋯(α-n+1)/n!`. -/
noncomputable def gbinom (α : ℝ) (n : ℕ) : ℝ := (∏ j ∈ range n, (α - j)) / n.factorial

/-- The derivatives of `(1 + x)^α`: `α(α-1)⋯(α-k+1)(1+x)^{α-k}`. -/
noncomputable def binD (α : ℝ) (k : ℕ) (x : ℝ) : ℝ := (∏ j ∈ range k, (α - j)) * (1 + x) ^ (α - k)

theorem binD_deriv (α : ℝ) (k : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAtPoint (binD α k) x (binD α (k + 1) x) := by
  apply Bridge.of_hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
  have h := (h1.rpow_const (p := α - k) (Or.inl (by linarith : (0:ℝ) < 1 + x).ne')).const_mul
    (∏ j ∈ range k, (α - j))
  refine h.congr_deriv ?_
  simp only [binD, prod_range_succ]
  push_cast
  rw [show α - ((k : ℝ) + 1) = α - k - 1 by ring]
  ring

theorem binD_zero_fn (α x : ℝ) : binD α 0 x = (1 + x) ^ α := by simp [binD]

theorem binD_at_zero (α : ℝ) (k : ℕ) : binD α k 0 = ∏ j ∈ range k, (α - j) := by simp [binD]

theorem binD_near (α : ℝ) (n : ℕ) : DerivSeqNear (binD α) n 0 1 := fun k _ y hy =>
  binD_deriv α k (by have := (abs_lt.mp hy).1; linarith)

theorem remainder_binD (α : ℝ) (n : ℕ) (x : ℝ) :
    remainder (binD α) n 0 x = (1 + x) ^ α - ∑ k ∈ range (n + 1), gbinom α k * x ^ k := by
  simp only [remainder, taylor, binD_zero_fn, binD_at_zero, gbinom, sub_zero]

/-- Problem 7 (Taylor polynomial): the Taylor polynomial of degree `n` at `0` of
`f(x) = (1+x)^α` is `∑_{k ≤ n} (α choose k) xᵏ`. -/
theorem problem7_taylor {F : ℕ → ℝ → ℝ} {δ : ℝ} (α : ℝ) (n : ℕ) (hδ : 0 < δ)
    (hF : DerivSeqNear F n 0 δ) (h0 : ∀ x, |x - 0| < δ → F 0 x = (1 + x) ^ α) (x : ℝ) :
    taylor F n 0 x = ∑ k ∈ range (n + 1), gbinom α k * x ^ k := by
  rw [taylor_eq_of hδ one_pos hF (binD_near α n) (fun y hy => by rw [h0 y hy, binD_zero_fn])]
  simp only [taylor, binD_at_zero, gbinom, sub_zero]

theorem binD_on (α : ℝ) (n : ℕ) {x : ℝ} (hx : -1 < x) :
    ∀ k ≤ n, ∀ t ∈ uIcc 0 x, HasDerivAtPoint (binD α k) t (binD α (k + 1) t) :=
  fun k _ t ht => binD_deriv α k (mem_uIcc_gt hx ht)

/-- Problem 7 (Cauchy form): for `x > -1`, for some `t` between `0` and `x`,
`R_{n,0}(x) = α(α-1)⋯(α-n)/n! · x(x-t)ⁿ(1+t)^{α-n-1}
           = α(α-1)⋯(α-n)/n! · x(1+t)^{α-1}((x-t)/(1+t))ⁿ
           = (n+1)(α choose n+1) · x(1+t)^{α-1}((x-t)/(1+t))ⁿ`. -/
theorem problem7_cauchy (α : ℝ) (n : ℕ) {x : ℝ} (hx : -1 < x) :
    ∃ t ∈ uIcc 0 x,
      (1 + x) ^ α - ∑ k ∈ range (n + 1), gbinom α k * x ^ k =
        (∏ j ∈ range (n + 1), (α - j)) / n.factorial * x * (x - t) ^ n * (1 + t) ^ (α - n - 1) ∧
      (∏ j ∈ range (n + 1), (α - j)) / n.factorial * x * (x - t) ^ n * (1 + t) ^ (α - n - 1) =
        (∏ j ∈ range (n + 1), (α - j)) / n.factorial * x * (1 + t) ^ (α - 1) * ((x - t) / (1 + t)) ^ n ∧
      (∏ j ∈ range (n + 1), (α - j)) / n.factorial * x * (1 + t) ^ (α - 1) * ((x - t) / (1 + t)) ^ n =
        (n + 1) * gbinom α (n + 1) * x * (1 + t) ^ (α - 1) * ((x - t) / (1 + t)) ^ n := by
  obtain ⟨t, ht, h⟩ := cauchy_uIcc (binD_on α n hx)
  have ht1 : 0 < 1 + t := by linarith [mem_uIcc_gt hx ht]
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · rw [← remainder_binD, h]
    simp only [binD, sub_zero]
    rw [show α - ((n + 1 : ℕ) : ℝ) = α - n - 1 by push_cast; ring]
    ring
  · have e1 : (1 + t) ^ (α - 1) = (1 + t) ^ (α - n - 1) * (1 + t) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht1]; congr 1; ring
    rw [e1, div_pow]
    field_simp
  · simp only [gbinom]
    rw [Nat.factorial_succ]; push_cast
    field_simp

/-- Problem 7 (Lagrange form): for `x > -1`, for some `t` between `0` and `x`,
`R_{n,0}(x) = α(α-1)⋯(α-n)/(n+1)! · xⁿ⁺¹(1+t)^{α-n-1} = (α choose n+1) xⁿ⁺¹(1+t)^{α-n-1}`. -/
theorem problem7_lagrange (α : ℝ) (n : ℕ) {x : ℝ} (hx : -1 < x) :
    ∃ t ∈ uIcc 0 x,
      (1 + x) ^ α - ∑ k ∈ range (n + 1), gbinom α k * x ^ k =
        (∏ j ∈ range (n + 1), (α - j)) / (n + 1).factorial * x ^ (n + 1) * (1 + t) ^ (α - n - 1) ∧
      (∏ j ∈ range (n + 1), (α - j)) / (n + 1).factorial * x ^ (n + 1) * (1 + t) ^ (α - n - 1) =
        gbinom α (n + 1) * x ^ (n + 1) * (1 + t) ^ (α - n - 1) := by
  obtain ⟨t, ht, h⟩ := lagrange_uIcc (binD_on α n hx)
  refine ⟨t, ht, ?_, rfl⟩
  rw [← remainder_binD, h]
  simp only [binD, sub_zero]
  rw [show α - ((n + 1 : ℕ) : ℝ) = α - n - 1 by push_cast; ring]
  ring

/-- Problem 7 (remarks): if `α` is not an integer, `(α choose n) ≠ 0`, and the signs of
`(α choose n)` alternate for `n > α`. -/
theorem problem7_signs (α : ℝ) (hα : ∀ k : ℤ, α ≠ k) :
    (∀ n, gbinom α n ≠ 0) ∧ ∀ n : ℕ, α < n → gbinom α (n + 1) * gbinom α n < 0 := by
  have hne : ∀ n, gbinom α n ≠ 0 := by
    intro n
    apply div_ne_zero _ (by positivity)
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact sub_ne_zero.mpr (by exact_mod_cast hα j)
  refine ⟨hne, fun n hn => ?_⟩
  have e : gbinom α (n + 1) = gbinom α n * ((α - n) / (n + 1)) := by
    simp only [gbinom, prod_range_succ, Nat.factorial_succ]; push_cast
    field_simp
  rw [e, mul_comm, ← mul_assoc]
  have hq : (α - n) / (n + 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (hne n)) hq

/-! ## Problem 8 -/

/-- Problem 8(i): the Taylor coefficients of `f + g` are `aᵢ + bᵢ`. -/
theorem problem8_i {F G H : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hG : DerivSeq G) (hH : DerivSeq H)
    (h0 : H 0 = fun x => F 0 x + G 0 x) (a : ℝ) (i : ℕ) :
    H i a / i.factorial = F i a / i.factorial + G i a / i.factorial := by
  have e : H = fun k x => F k x + G k x :=
    derivSeq_unique hH (fun k x => Chapter10.theorem3 (hF k x) (hG k x)) h0
  rw [e, add_div]

/-- The Leibniz derivative sequence of `fg`: `(fg)⁽ᵏ⁾ = ∑_j (k choose j) f⁽ʲ⁾ g⁽ᵏ⁻ʲ⁾`. -/
noncomputable def leibnizD (F G : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (F j x * G (k - j) x)

theorem leibnizD_deriv {F G : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hG : DerivSeq G) :
    DerivSeq (leibnizD F G) := by
  intro k x
  apply Bridge.of_hasDerivAt
  have h := HasDerivAt.fun_sum (u := range (k + 1)) (x := x)
    (A := fun j y => (k.choose j : ℝ) * (F j y * G (k - j) y))
    (A' := fun j => (k.choose j : ℝ) * (F (j + 1) x * G (k - j) x + F j x * G (k - j + 1) x))
    (fun j _ => ((Bridge.to_hasDerivAt (hF j x)).mul (Bridge.to_hasDerivAt (hG (k - j) x))).const_mul _)
  refine h.congr_deriv ?_
  have hs := Finset.sum_choose_succ_mul (fun i j => F i x * G j x) k
  simp only [leibnizD]
  rw [show k + 1 + 1 = k + 2 by ring, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k - j + 1 = k + 1 - j by omega]
  ring

theorem leibnizD_zero (F G : ℕ → ℝ → ℝ) : leibnizD F G 0 = fun x => F 0 x * G 0 x := by
  funext x; simp [leibnizD]

/-- Problem 8(ii): the Taylor coefficients of `fg` are `cᵢ = ∑_{j ≤ i} aⱼ b_{i-j}`. -/
theorem problem8_ii {F G H : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hG : DerivSeq G) (hH : DerivSeq H)
    (h0 : H 0 = fun x => F 0 x * G 0 x) (a : ℝ) (i : ℕ) :
    H i a / i.factorial =
      ∑ j ∈ range (i + 1), (F j a / j.factorial) * (G (i - j) a / (i - j).factorial) := by
  have e : H = leibnizD F G := derivSeq_unique hH (leibnizD_deriv hF hG) (by rw [h0, leibnizD_zero])
  rw [e, leibnizD, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hc := Nat.choose_mul_factorial_mul_factorial hji
  have hc' : (i.factorial : ℝ) = (i.choose j : ℝ) * j.factorial * (i - j).factorial := by
    exact_mod_cast hc.symm
  have hpos : (0 : ℝ) < i.choose j := by exact_mod_cast Nat.choose_pos hji
  rw [hc']
  field_simp

/-- Problem 8(iii): the Taylor coefficients of `f'` are `cᵢ = (i+1) a_{i+1}`.
**Correction to Spivak (answer section):** p. 647 prints `cᵢ = (i + 1)aᵢ`; the index must be
`i + 1`, since `cᵢ = f⁽ⁱ⁺¹⁾(a)/i! = (i+1)·f⁽ⁱ⁺¹⁾(a)/(i+1)! = (i+1)a_{i+1}`. -/
theorem problem8_iii {F H : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hH : DerivSeq H) (h0 : H 0 = F 1)
    (a : ℝ) (i : ℕ) :
    H i a / i.factorial = (i + 1) * (F (i + 1) a / (i + 1).factorial) := by
  have e : H = shift F := derivSeq_unique hH (fun k x => hF (k + 1) x) (by rw [h0]; rfl)
  rw [e, shift, Nat.factorial_succ]; push_cast
  field_simp

/-- The derivative sequence of `x ↦ ∫_b^x f`: `h, f, f', f'', …`. -/
noncomputable def intD (F : ℕ → ℝ → ℝ) (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => integral (F 0) b x
  | k + 1 => F k

theorem intD_deriv {F : ℕ → ℝ → ℝ} (hF : DerivSeq F) (b : ℝ) : DerivSeq (intD F b) := by
  intro k x
  cases k with
  | zero => exact ftc_global (fun y => Chapter09.theorem1 ⟨_, hF 0 y⟩) b x
  | succ k => exact hF k x

/-- Problem 8(iv): for `h(x) = ∫ₐˣ f`, the Taylor coefficients at `a` are `c₀ = 0` and
`cᵢ = a_{i-1}/i` for `i ≥ 1`. -/
theorem problem8_iv {F H : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hH : DerivSeq H) (a : ℝ)
    (h0 : H 0 = fun x => integral (F 0) a x) :
    H 0 a / (0 : ℕ).factorial = 0 ∧
      ∀ i : ℕ, H (i + 1) a / (i + 1).factorial = (F i a / i.factorial) / (i + 1) := by
  have e : H = intD F a := derivSeq_unique hH (intD_deriv hF a) h0
  subst e
  refine ⟨by simp [intD, integral_self], fun i => ?_⟩
  simp only [intD]
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-- Problem 8(v): for `k(x) = ∫₀ˣ f`, the Taylor coefficients at `a` are `c₀ = ∫₀ᵃ f` and
`cᵢ = a_{i-1}/i` for `i ≥ 1`. -/
theorem problem8_v {F H : ℕ → ℝ → ℝ} (hF : DerivSeq F) (hH : DerivSeq H) (a : ℝ)
    (h0 : H 0 = fun x => integral (F 0) 0 x) :
    H 0 a / (0 : ℕ).factorial = integral (F 0) 0 a ∧
      ∀ i : ℕ, H (i + 1) a / (i + 1).factorial = (F i a / i.factorial) / (i + 1) := by
  have e : H = intD F 0 := derivSeq_unique hH (intD_deriv hF 0) h0
  subst e
  refine ⟨by simp [intD], fun i => ?_⟩
  simp only [intD]
  rw [Nat.factorial_succ]; push_cast
  field_simp

/-! ## Problem 9 -/

theorem sum_dvd_reindex (n m : ℕ) (hn : 0 < n) (d : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ range (n * m + 1), (if n ∣ k then d (k / n) else 0) * x ^ k =
      ∑ j ∈ range (m + 1), d j * x ^ (n * j) := by
  have e : ∑ k ∈ range (n * m + 1), (if n ∣ k then d (k / n) else 0) * x ^ k =
      ∑ k ∈ (range (n * m + 1)).filter (fun k => n ∣ k), d (k / n) * x ^ k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [e]
  symm
  refine Finset.sum_nbij' (fun j => n * j) (fun k => k / n) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hj ⊢
    exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp hj)), dvd_mul_right n j⟩
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hk ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_of_le_mul (Nat.lt_succ_iff.mp hk.1))
  · intro j _; simp [Nat.mul_div_cancel_left j hn]
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro j _; simp [Nat.mul_div_cancel_left j hn]

theorem smooth_comp_pow {g : ℝ → ℝ} (hg : Smooth g) (n : ℕ) : Smooth (fun x => g (x ^ n)) :=
  fun N => (hg N).comp (contDiff_id.pow n)

/-- The key step of Problem 9 (the hint): if `g - P_{m,0,g} = o(yᵐ)` then
`g(xⁿ) - P_{m,0,g}(xⁿ) = o(x^{nm})`, and `P_{m,0,g}(xⁿ)` is a polynomial of degree `nm`,
so by the Corollary it is the Taylor polynomial of `f(x) = g(xⁿ)` of degree `nm`. -/
theorem comp_pow_taylor {g : ℝ → ℝ} (hg : Smooth g) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∀ k ≤ n * (m + 1), (if n ∣ k then iteratedDeriv (k / n) g 0 / (k / n).factorial else 0) =
      iteratedDeriv k (fun x => g (x ^ n)) 0 / k.factorial) ∧
    ∀ x, taylor (fun k => iteratedDeriv k (fun x => g (x ^ n))) (n * (m + 1)) 0 x =
      taylor (fun k => iteratedDeriv k g) (m + 1) 0 (x ^ n) := by
  set c : ℕ → ℝ := fun k => if n ∣ k then iteratedDeriv (k / n) g 0 / (k / n).factorial else 0
  set Gd : ℕ → ℝ → ℝ := fun k => iteratedDeriv k g
  obtain ⟨M, hM⟩ : ∃ M, n * (m + 1) = M + 1 := ⟨n * (m + 1) - 1, by
    have : 1 ≤ n * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity); omega⟩
  have hpoly : ∀ x, polyA c (M + 1) 0 x = taylor Gd (m + 1) 0 (x ^ n) := by
    intro x
    rw [polyA, ← hM]
    simp only [sub_zero, c]
    rw [sum_dvd_reindex n (m + 1) hn (fun j => iteratedDeriv j g 0 / j.factorial) x]
    simp only [taylor, Gd, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
  have h1 := theorem1 m Gd 0 1 one_pos (fun k _ x _ => derivSeq_iteratedDeriv hg k x)
    (derivSeq_iteratedDeriv hg m 0)
  have hEq : EqualUpTo (fun x => g (x ^ n)) (polyA c (M + 1) 0) (M + 1) 0 := by
    intro ε hε
    obtain ⟨η, hη, hh⟩ := h1 ε hε
    refine ⟨min 1 η, lt_min one_pos hη, fun x hx0 hx => ?_⟩
    rw [sub_zero] at hx0 hx
    have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hxη : |x| < η := lt_of_lt_of_le hx (min_le_right _ _)
    have hy0 : 0 < |x ^ n - 0| := by rw [sub_zero, abs_pow]; positivity
    have hyη : |x ^ n - 0| < η := by
      rw [sub_zero, abs_pow]
      exact lt_of_le_of_lt (pow_le_of_le_one (abs_nonneg x) hx1.le hn.ne') hxη
    have := hh (x ^ n) hy0 hyη
    show |(g (x ^ n) - polyA c (M + 1) 0 x) / (x - 0) ^ (M + 1) - 0| < ε
    rw [hpoly, ← hM, sub_zero, pow_mul]
    simpa [Gd] using this
  have hc := corollary_smooth (smooth_comp_pow hg n) (a := 0) (m := M) c hEq
  refine ⟨fun k hk => hc k (by omega), fun x => ?_⟩
  rw [← hpoly, hM, taylor_eq_polyA]
  simp only [polyA]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Problem 9(c): if `f(x) = g(xⁿ)` (`n ≥ 1`, `g` smooth), then `f⁽ᵏ⁾(0) = 0` unless `n ∣ k`,
and `f⁽ⁿʲ⁾(0) = (nj)!/j! · g⁽ʲ⁾(0)`. -/
theorem problem9_c {g : ℝ → ℝ} (hg : Smooth g) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    iteratedDeriv k (fun x => g (x ^ n)) 0 =
      if n ∣ k then (k.factorial : ℝ) / (k / n).factorial * iteratedDeriv (k / n) g 0 else 0 := by
  have h := (comp_pow_taylor hg hn k).1 k (by nlinarith)
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  split_ifs at h ⊢ with hd
  · rw [eq_div_iff hk] at h; rw [← h]; field_simp
  · exact ((div_eq_zero_iff.mp h.symm).resolve_right hk)

theorem iteratedDeriv_sin_eq : (fun k => iteratedDeriv k Real.sin) = sinD :=
  derivSeq_unique (derivSeq_iteratedDeriv fun n => Real.contDiff_sin) sinD_deriv
    (by rw [sinD_zero]; exact iteratedDeriv_zero)

/-- Problem 9(a): the Taylor polynomial of degree `4n+2` at `0` of `f(x) = sin(x²)` is
`x² - x⁶/3! + x¹⁰/5! - ⋯ + (-1)ⁿx⁴ⁿ⁺²/(2n+1)!`. -/
theorem problem9_a (n : ℕ) (x : ℝ) :
    taylor (fun k => iteratedDeriv k (fun x => Real.sin (x ^ 2))) (4 * n + 2) 0 x =
      ∑ i ∈ range (n + 1), (-1) ^ i * x ^ (4 * i + 2) / (2 * i + 1).factorial := by
  have h := (comp_pow_taylor (g := Real.sin) (fun n => Real.contDiff_sin) (n := 2) two_pos (2 * n)).2 x
  rw [show 2 * (2 * n + 1) = 4 * n + 2 by ring, iteratedDeriv_sin_eq, taylor_sin] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, show 2 * (2 * i + 1) = 4 * i + 2 by ring]

/-- Problem 9(b): `f⁽ᵏ⁾(0)` for `f(x) = sin(x²)`: it is `(-1)ʲ(4j+2)!/(2j+1)!` for
`k = 4j + 2`, and `0` otherwise. -/
theorem problem9_b (k : ℕ) :
    iteratedDeriv k (fun x => Real.sin (x ^ 2)) 0 =
      if k % 4 = 2 then (-1) ^ (k / 4) * (k.factorial : ℝ) / (k / 2).factorial else 0 := by
  rw [problem9_c (g := Real.sin) (fun n => Real.contDiff_sin) two_pos k]
  have hs : ∀ j, iteratedDeriv j Real.sin 0 = sinD j 0 := fun j => by rw [← iteratedDeriv_sin_eq]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [if_pos (by omega), if_neg (by omega), hs, show (4 * q + 0) / 2 = 2 * q by omega, sinD_even,
      mul_zero]
  · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_pos (by omega), if_pos (by omega), hs, show (4 * q + 2) / 2 = 2 * q + 1 by omega,
      show (4 * q + 2) / 4 = q by omega, sinD_odd]
    ring
  · rw [if_neg (by omega), if_neg (by omega)]


/-! ## Problem 10 -/

/-- Problem 10: for `x ≤ 0`, `|∫₀ˣ eᵗ(x-t)ⁿ/n! dt| ≤ |x|ⁿ⁺¹/(n+1)!` (the integral is the
remainder, estimated with `eᵗ ≤ 1` for `t ≤ 0`). -/
theorem problem10 (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    |integral (fun t => exp t / n.factorial * (x - t) ^ n) 0 x| ≤ |x| ^ (n + 1) / (n + 1).factorial := by
  have h := integral_form (F := expD) (n := n) (a := 0) (x := x) expD_deriv.on
    (fun t _ => Chapter09.theorem1 ⟨_, expD_deriv _ t⟩)
  have hb := remainder_bound (F := expD) (n := n) (a := 0) (x := x) (M := 1) expD_deriv.on
    (fun t ht => by
      rw [uIcc_of_ge hx] at ht
      simp only [expD]; rw [abs_of_pos (exp_pos t)]; exact Real.exp_le_one_iff.mpr ht.2)
  rw [h] at hb
  simpa [expD] using hb

/-! ## Problem 11 -/

/-- Problem 11: for `-1 < x ≤ 0`, `|∫₀ˣ tⁿ/(1+t) dt| ≤ |x|ⁿ⁺¹/((1+x)(n+1))`. -/
theorem problem11 (n : ℕ) {x : ℝ} (hx1 : -1 < x) (hx : x ≤ 0) :
    |integral (fun t => t ^ n / (1 + t)) 0 x| ≤ |x| ^ (n + 1) / ((1 + x) * (n + 1)) := by
  rw [sint_eq_on (cont_log_rem n hx1), intervalIntegral.integral_symm, abs_neg]
  have h1x : 0 < 1 + x := by linarith
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => t ^ n / (1 + t)) (g := fun t => (-t) ^ n / (1 + x)) hx
    (Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonpos ht.2, abs_of_pos (by linarith [ht.1])]
      exact div_le_div_of_nonneg_left (pow_nonneg (by linarith [ht.2]) n) h1x
        (by linarith [ht.1]))
    (((continuous_neg.pow n).div_const _).intervalIntegrable _ _)
  refine hb.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_neg (fun t : ℝ => t ^ n), neg_zero, _root_.integral_pow, abs_of_nonpos hx]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp
  field_simp

/-! ## Problem 12 -/

/-- If `φ' ≤ 0` on `(p, q)` then `φ(q) ≤ φ(p)`. -/
theorem le_of_deriv_nonpos {φ φ' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hd : ∀ t ∈ Icc p q, HasDerivAtPoint φ t (φ' t)) (hn : ∀ t ∈ Ioo p q, φ' t ≤ 0) :
    φ q ≤ φ p := by
  rcases hpq.lt_or_eq with h | rfl
  · obtain ⟨ξ, hξ, e⟩ := Chapter11.mvt_of_deriv_Icc h hd
    have := mul_nonpos_of_nonpos_of_nonneg (hn ξ hξ) (by linarith : (0:ℝ) ≤ q - p)
    linarith
  · exact le_rfl

theorem hasDeriv_pow_sub (M a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAtPoint (fun t => M / (n + 1) * (t - a) ^ (n + 1)) t (M * (t - a) ^ n) := by
  apply Bridge.of_hasDerivAt
  have := (((hasDerivAt_id' t).sub_const a).pow (n + 1)).const_mul (M / (n + 1))
  refine this.congr_deriv ?_
  simp only [Nat.add_sub_cancel, mul_one]; push_cast
  field_simp

theorem hasDeriv_sub_pow (M a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAtPoint (fun t => M / (n + 1) * (a - t) ^ (n + 1)) t (-(M * (a - t) ^ n)) := by
  apply Bridge.of_hasDerivAt
  have := (((hasDerivAt_id' t).const_sub a).pow (n + 1)).const_mul (M / (n + 1))
  refine this.congr_deriv ?_
  simp only [Nat.add_sub_cancel]; push_cast
  field_simp

/-- Problem 12(a), in a slightly stronger form (the bound on `g'` is only needed for
`x ≠ a`): if `|g'(x)| ≤ M|x - a|ⁿ` for `0 < |x - a| < δ` (and `g` is differentiable on
`|x - a| < δ`), then `|g(x) - g(a)| ≤ M|x - a|ⁿ⁺¹/(n+1)` for `|x - a| < δ`. -/
theorem growth_bound {g g' : ℝ → ℝ} {a δ M : ℝ} {n : ℕ}
    (hd : ∀ x, |x - a| < δ → HasDerivAtPoint g x (g' x))
    (hb : ∀ x, 0 < |x - a| → |x - a| < δ → |g' x| ≤ M * |x - a| ^ n) :
    ∀ x, |x - a| < δ → |g x - g a| ≤ M * |x - a| ^ (n + 1) / (n + 1) := by
  intro x hx
  have hn1 : (0:ℝ) < n + 1 := by positivity
  rcases le_total a x with hax | hxa
  · have hin : ∀ t ∈ Icc a x, |t - a| < δ := fun t ht => lt_of_le_of_lt (by
      rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]; linarith [ht.2]) hx
    have hbt : ∀ t ∈ Ioo a x, |g' t| ≤ M * (t - a) ^ n := fun t ht => by
      have := hb t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]) (hin t (Ioo_subset_Icc_self ht))
      rwa [abs_of_pos (by linarith [ht.1] : 0 < t - a)] at this
    have h1 := le_of_deriv_nonpos (φ := fun t => g t - g a - M / (n + 1) * (t - a) ^ (n + 1))
      (φ' := fun t => g' t - 0 - M * (t - a) ^ n) hax
      (fun t ht => Chapter10.sub_deriv (Chapter10.sub_deriv (hd t (hin t ht)) (hasDeriv_const _ t))
        (hasDeriv_pow_sub M a n t))
      (fun t ht => by have := hbt t ht; have := le_abs_self (g' t); linarith)
    have h2 := le_of_deriv_nonpos (φ := fun t => -(g t - g a) - M / (n + 1) * (t - a) ^ (n + 1))
      (φ' := fun t => -(g' t - 0) - M * (t - a) ^ n) hax
      (fun t ht => Chapter10.sub_deriv (Chapter10.neg_deriv
        (Chapter10.sub_deriv (hd t (hin t ht)) (hasDeriv_const _ t))) (hasDeriv_pow_sub M a n t))
      (fun t ht => by have := hbt t ht; have := neg_abs_le (g' t); linarith)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero, neg_zero] at h1 h2
    rw [abs_of_nonneg (by linarith : 0 ≤ x - a), abs_le]
    constructor
    · have : M * (x - a) ^ (n + 1) / (n + 1) = M / (n + 1) * (x - a) ^ (n + 1) := by ring
      linarith
    · have : M * (x - a) ^ (n + 1) / (n + 1) = M / (n + 1) * (x - a) ^ (n + 1) := by ring
      linarith
  · have hin : ∀ t ∈ Icc x a, |t - a| < δ := fun t ht => lt_of_le_of_lt (by
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]; linarith [ht.1]) hx
    have hbt : ∀ t ∈ Ioo x a, |g' t| ≤ M * (a - t) ^ n := fun t ht => by
      have := hb t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]) (hin t (Ioo_subset_Icc_self ht))
      rwa [abs_of_neg (by linarith [ht.2] : t - a < 0), neg_sub] at this
    have h1 := le_of_deriv_nonpos (φ := fun t => g t - g a + M / (n + 1) * (a - t) ^ (n + 1))
      (φ' := fun t => g' t - 0 + -(M * (a - t) ^ n)) hxa
      (fun t ht => Chapter10.theorem3 (Chapter10.sub_deriv (hd t (hin t ht)) (hasDeriv_const _ t))
        (hasDeriv_sub_pow M a n t))
      (fun t ht => by have := hbt t ht; have := le_abs_self (g' t); linarith)
    have h2 := le_of_deriv_nonpos (φ := fun t => -(g t - g a) + M / (n + 1) * (a - t) ^ (n + 1))
      (φ' := fun t => -(g' t - 0) + -(M * (a - t) ^ n)) hxa
      (fun t ht => Chapter10.theorem3 (Chapter10.neg_deriv
        (Chapter10.sub_deriv (hd t (hin t ht)) (hasDeriv_const _ t))) (hasDeriv_sub_pow M a n t))
      (fun t ht => by have := hbt t ht; have := neg_abs_le (g' t); linarith)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero, neg_zero] at h1 h2
    rw [abs_of_nonpos (by linarith : x - a ≤ 0), abs_le, neg_sub]
    have : M * (a - x) ^ (n + 1) / (n + 1) = M / (n + 1) * (a - x) ^ (n + 1) := by ring
    constructor <;> linarith

/-- Problem 12(a): if `|g'(x)| ≤ M|x - a|ⁿ` for `|x - a| < δ`, then
`|g(x) - g(a)| ≤ M|x - a|ⁿ⁺¹/(n+1)` for `|x - a| < δ`. -/
theorem problem12_a {g g' : ℝ → ℝ} {a δ M : ℝ} {n : ℕ}
    (hd : ∀ x, |x - a| < δ → HasDerivAtPoint g x (g' x))
    (hb : ∀ x, |x - a| < δ → |g' x| ≤ M * |x - a| ^ n) :
    ∀ x, |x - a| < δ → |g x - g a| ≤ M * |x - a| ^ (n + 1) / (n + 1) :=
  growth_bound hd fun x _ hx => hb x hx

/-- Problem 12(b): if `g'(x)/(x - a)ⁿ → 0` then `g(x)/(x - a)ⁿ⁺¹ → 0`.
**Correction to Spivak:** this needs `g(a) = 0` (and `g` differentiable near `a`, as in the
application to `g = f - P_{n,a}`); see `problem12_b_counterexample`. -/
theorem problem12_b {g g' : ℝ → ℝ} {a δ : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hd : ∀ x, |x - a| < δ → HasDerivAtPoint g x (g' x)) (hg0 : g a = 0)
    (hlim : ApproachesLimit (fun x => g' x / (x - a) ^ n) a 0) :
    ApproachesLimit (fun x => g x / (x - a) ^ (n + 1)) a 0 := by
  intro ε hε
  obtain ⟨η, hη, hh⟩ := hlim (ε / 2) (by positivity)
  refine ⟨min δ η, lt_min hδ hη, fun x hx0 hx => ?_⟩
  have hb : ∀ y, 0 < |y - a| → |y - a| < min δ η → |g' y| ≤ ε / 2 * |y - a| ^ n := by
    intro y hy0 hy
    have := hh y hy0 (lt_of_lt_of_le hy (min_le_right _ _))
    simp only [sub_zero, abs_div, abs_pow] at this
    rw [div_lt_iff₀ (pow_pos hy0 n)] at this
    exact this.le
  have h := growth_bound (fun y hy => hd y (lt_of_lt_of_le hy (min_le_left _ _))) hb x hx
  rw [hg0, sub_zero] at h
  show |g x / (x - a) ^ (n + 1) - 0| < ε
  rw [sub_zero, abs_div, abs_pow, div_lt_iff₀ (pow_pos hx0 _)]
  have hn : (1:ℝ) ≤ n + 1 := by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith
  have hp : 0 < |x - a| ^ (n + 1) := pow_pos hx0 _
  calc |g x| ≤ ε / 2 * |x - a| ^ (n + 1) / (n + 1) := h
    _ ≤ ε / 2 * |x - a| ^ (n + 1) := div_le_self (by positivity) hn
    _ < ε * |x - a| ^ (n + 1) := by nlinarith

/-- Without `g(a) = 0`, Problem 12(b) fails: `g = 1` has `g'(x)/x⁰ = 0 → 0`, but
`g(x)/x` does not approach `0`. -/
theorem problem12_b_counterexample :
    ApproachesLimit (fun x => (0 : ℝ) / (x - 0) ^ 0) 0 0 ∧
      ¬ ApproachesLimit (fun x => (1 : ℝ) / (x - 0) ^ (0 + 1)) 0 0 := by
  refine ⟨fun ε hε => ⟨1, one_pos, fun x _ _ => by simpa using hε⟩, fun h => ?_⟩
  obtain ⟨δ, hδ, hh⟩ := h 1 one_pos
  set x := min (δ / 2) (1 / 2)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := min_le_right _ _
  have := hh x (by rw [sub_zero, abs_of_pos hx0]; exact hx0)
    (by rw [sub_zero, abs_of_pos hx0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simp only [sub_zero, zero_add, pow_one] at this
  rw [abs_of_pos (by positivity)] at this
  rw [div_lt_one hx0] at this
  linarith

/-- Problem 12(c): if `g = f - P_{n,a,f}` then `g' = f' - P_{n-1,a,f'}`. -/
theorem problem12_c (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) (hF : HasDerivAtPoint (F 0) x (F 1 x)) :
    HasDerivAtPoint (fun y => F 0 y - taylor F (n + 1) a y) x (F 1 x - taylor (shift F) n a x) :=
  Chapter10.sub_deriv hF (hasDeriv_taylor F n a x)

/-- Problem 12(d): an inductive proof of Theorem 1 from parts (b) and (c), without
l'Hôpital's Rule. -/
theorem problem12_d : ∀ (m : ℕ) (F : ℕ → ℝ → ℝ) (a δ : ℝ), 0 < δ →
    (∀ k, k + 1 < m + 1 → ∀ x, |x - a| < δ → HasDerivAtPoint (F k) x (F (k + 1) x)) →
    HasDerivAtPoint (F m) a (F (m + 1) a) →
    ApproachesLimit (fun x => (F 0 x - taylor F (m + 1) a x) / (x - a) ^ (m + 1)) a 0 := by
  intro m
  induction m with
  | zero =>
    intro F a δ hδ _ hd
    have h := problem21_a.mp hd
    intro ε hε
    obtain ⟨η, hη, hh⟩ := h ε hε
    refine ⟨η, hη, fun x h0 h1 => ?_⟩
    have := hh x h0 h1
    have hne : x - a ≠ 0 := fun h => by rw [h, abs_zero] at h0; exact lt_irrefl 0 h0
    have e : (F 0 x - taylor F (0 + 1) a x) / (x - a) ^ (0 + 1) - 0 =
        (F 0 x - F 0 a) / (x - a) - F 1 a := by
      simp [taylor, Finset.sum_range_succ]; field_simp; ring
    show |(F 0 x - taylor F (0 + 1) a x) / (x - a) ^ (0 + 1) - 0| < ε
    rw [e]; exact this
  | succ m ih =>
    intro F a δ hδ hF hd
    -- `g = f - P_{m+2,a,f}` has `g' = f' - P_{m+1,a,f'}` (part (c)), and `g(a) = 0`
    have hIH := ih (shift F) a δ hδ (fun k hk x hx => hF (k + 1) (by omega) x hx) hd
    have hg : ∀ x, |x - a| < δ → HasDerivAtPoint (fun y => F 0 y - taylor F (m + 1 + 1) a y) x
        (F 1 x - taylor (shift F) (m + 1) a x) :=
      fun x hx => problem12_c F (m + 1) a x (hF 0 (by omega) x hx)
    have hg0 : F 0 a - taylor F (m + 1 + 1) a a = 0 := by rw [taylor_at, sub_self]
    exact problem12_b (g := fun y => F 0 y - taylor F (m + 1 + 1) a y) hδ hg hg0 hIH

/-! ## Problem 13 -/

/-- Problem 13: Theorem 1 as a corollary of Taylor's Theorem (Lagrange form), assuming one
more derivative: if `f', …, f⁽ⁿ⁺¹⁾` exist near `a`, then
`(f(x) - P_{n,a}(x))/(x - a)ⁿ = (f⁽ⁿ⁾(t) - f⁽ⁿ⁾(a))/n! → 0`. -/
theorem problem13 {F : ℕ → ℝ → ℝ} {a δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ∀ k ≤ m + 1, ∀ x, |x - a| < δ → HasDerivAtPoint (F k) x (F (k + 1) x)) :
    ApproachesLimit (fun x => (F 0 x - taylor F (m + 1) a x) / (x - a) ^ (m + 1)) a 0 := by
  have hc : ContinuousAtPoint (F (m + 1)) a :=
    Chapter09.theorem1 ⟨_, hF (m + 1) le_rfl a (by simpa using hδ)⟩
  intro ε hε
  have hfac : (0:ℝ) < (m + 1).factorial := by positivity
  obtain ⟨η, hη, hh⟩ := hc (ε * (m + 1).factorial) (by positivity)
  refine ⟨min δ η, lt_min hδ hη, fun x hx0 hx => ?_⟩
  have hxδ := lt_of_lt_of_le hx (min_le_left _ _)
  have hxη := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨t, ht, h⟩ := lagrange_uIcc (F := F) (n := m) (a := a) (x := x)
    (fun k hk t ht => hF k (by omega) t (lt_of_le_of_lt (abs_sub_left_of_mem_uIcc ht) hxδ))
  have hta : |t - a| < η := lt_of_le_of_lt (abs_sub_left_of_mem_uIcc ht) hxη
  have e : (F 0 x - taylor F (m + 1) a x) / (x - a) ^ (m + 1) - 0 =
      (F (m + 1) t - F (m + 1) a) / (m + 1).factorial := by
    have hne : (x - a) ^ (m + 1) ≠ 0 := pow_ne_zero _ (abs_pos.mp hx0)
    rw [taylor_succ, sub_add_eq_sub_sub, show F 0 x - taylor F m a x = remainder F m a x from rfl, h]
    field_simp
    ring
  show |(F 0 x - taylor F (m + 1) a x) / (x - a) ^ (m + 1) - 0| < ε
  rw [e, abs_div, Nat.abs_cast, div_lt_iff₀ hfac]
  exact hh t hta

/-! ## Problem 14 -/

/-- Problem 14: the Cauchy and Lagrange forms of the remainder deduced from the integral
form with the mean value theorems for integrals (Problem 13-23); the catch is that
`f⁽ⁿ⁺¹⁾` must be continuous on `[a, x]`. -/
theorem problem14 {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F k) t (F (k + 1) t))
    (hc : Chapter07.ContinuousOnIcc (F (n + 1)) a x) :
    (∃ t ∈ Icc a x, remainder F n a x = F (n + 1) t / n.factorial * (x - t) ^ n * (x - a)) ∧
    (∃ t ∈ Icc a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1)) := by
  have hI := (theorem4 hax hF).2.2 (Chapter13.theorem3 hax hc)
  have hcg : Chapter07.ContinuousOnIcc (fun t => (x - t) ^ n / n.factorial) a x := fun t _ =>
    Bridge.of_continuousAt (((continuousAt_const.sub continuousAt_id).pow n).div_const _)
  constructor
  · -- Problem 13-23(b): `∫ₐˣ h = (x - a) h(ξ)`
    have hch : Chapter07.ContinuousOnIcc (fun t => F (n + 1) t / n.factorial * (x - t) ^ n) a x :=
      fun t ht => Bridge.of_continuousAt (((Bridge.to_continuousAt (hc t ht)).div_const _).mul
        ((continuousAt_const.sub continuousAt_id).pow n))
    obtain ⟨ξ, hξ, h⟩ := problem23_b hax hch
    exact ⟨ξ, hξ, by rw [hI, h]; ring⟩
  · -- Problem 13-23(c) with the weight `g(t) = (x - t)ⁿ/n! ≥ 0`
    obtain ⟨ξ, hξ, h⟩ := problem23_c hax hc (Chapter13.theorem3 hax hcg)
      (fun t ht => div_nonneg (pow_nonneg (by linarith [ht.2]) n) (by positivity))
    have hg : integral (fun t => (x - t) ^ n / n.factorial) a x = (x - a) ^ (n + 1) / (n + 1).factorial := by
      rw [sint_eq (by fun_prop), intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n), sub_self, _root_.integral_pow,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring
    refine ⟨ξ, hξ, ?_⟩
    rw [hI, show (fun t => F (n + 1) t / n.factorial * (x - t) ^ n) =
      fun t => F (n + 1) t * ((x - t) ^ n / n.factorial) by funext t; ring, h, hg]
    ring


/-- The derivative sequence `f, f', f'', f'', …` (only the first three entries matter). -/
noncomputable def seq3 (f f' f'' : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | 1 => f'
  | _ => f''

/-- The derivative sequence `f, f', f'', f''', f''', …`. -/
noncomputable def seq4 (f f' f'' f''' : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | 1 => f'
  | 2 => f''
  | _ => f'''

/-! ## Problem 15 -/

/-- Problem 15(a), on any half-line `(c, ∞)`: if `|f| ≤ M₀` and `|f''| ≤ M₂` there, then
`|f'(x)| ≤ 2M₀/h + hM₂/2` for all `h > 0`. -/
theorem landau_step {f f' f'' : ℝ → ℝ} {c M0 M2 : ℝ}
    (h1 : ∀ x, c < x → HasDerivAtPoint f x (f' x)) (h2 : ∀ x, c < x → HasDerivAtPoint f' x (f'' x))
    (hM0 : ∀ x, c < x → |f x| ≤ M0) (hM2 : ∀ x, c < x → |f'' x| ≤ M2) :
    ∀ x, c < x → ∀ h, 0 < h → |f' x| ≤ 2 / h * M0 + h / 2 * M2 := by
  intro x hx h hh
  have hxh : x ≤ x + h := by linarith
  have hF : ∀ k ≤ 1, ∀ t ∈ uIcc x (x + h),
      HasDerivAtPoint (seq3 f f' f'' k) t (seq3 f f' f'' (k + 1) t) := by
    intro k hk t ht
    rw [uIcc_of_le hxh] at ht
    have htc : c < t := by linarith [ht.1]
    interval_cases k
    · exact h1 t htc
    · exact h2 t htc
  obtain ⟨t, ht, e⟩ := lagrange_uIcc hF
  rw [uIcc_of_le hxh] at ht
  have e' : f (x + h) - f x - f' x * h = f'' t / 2 * h ^ 2 := by
    have : remainder (seq3 f f' f'') 1 x (x + h) = f (x + h) - f x - f' x * h := by
      simp [remainder, taylor, Finset.sum_range_succ, seq3] <;> ring
    rw [← this, e]
    simp [seq3, Nat.factorial]
  have hA := abs_le.mp (hM0 (x + h) (by linarith))
  have hB := abs_le.mp (hM0 x hx)
  have hC := abs_le.mp (hM2 t (by linarith [ht.1]))
  have hh2 : 0 < h ^ 2 := by positivity
  have hq1 : f'' t * h ^ 2 ≤ M2 * h ^ 2 := mul_le_mul_of_nonneg_right hC.2 hh2.le
  have hq2 : -M2 * h ^ 2 ≤ f'' t * h ^ 2 := mul_le_mul_of_nonneg_right hC.1 hh2.le
  have hfx : f' x = (f (x + h) - f x - f'' t / 2 * h ^ 2) / h := by
    field_simp; linarith
  have eR : (2 / h * M0 + h / 2 * M2) * h = 2 * M0 + M2 * h ^ 2 / 2 := by field_simp <;> ring
  rw [hfx, abs_div, abs_of_pos hh, div_le_iff₀ hh, eR, abs_le]
  constructor <;> linarith

/-- Problem 15(a): `f` twice differentiable on `(0, ∞)`, `|f| ≤ M₀`, `|f''| ≤ M₂` there:
`|f'(x)| ≤ 2M₀/h + hM₂/2` for all `x, h > 0`. -/
theorem problem15_a {f f' f'' : ℝ → ℝ} {M0 M2 : ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAtPoint f x (f' x)) (h2 : ∀ x, 0 < x → HasDerivAtPoint f' x (f'' x))
    (hM0 : ∀ x, 0 < x → |f x| ≤ M0) (hM2 : ∀ x, 0 < x → |f'' x| ≤ M2) :
    ∀ x, 0 < x → ∀ h, 0 < h → |f' x| ≤ 2 / h * M0 + h / 2 * M2 :=
  landau_step h1 h2 hM0 hM2

/-- Problem 15(b): under the same hypotheses, `|f'(x)| ≤ 2√(M₀M₂)`. -/
theorem problem15_b {f f' f'' : ℝ → ℝ} {M0 M2 : ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAtPoint f x (f' x)) (h2 : ∀ x, 0 < x → HasDerivAtPoint f' x (f'' x))
    (hM0 : ∀ x, 0 < x → |f x| ≤ M0) (hM2 : ∀ x, 0 < x → |f'' x| ≤ M2) :
    ∀ x, 0 < x → |f' x| ≤ 2 * √(M0 * M2) := by
  intro x hx
  have hst := problem15_a h1 h2 hM0 hM2 x hx
  have hM00 : 0 ≤ M0 := (abs_nonneg _).trans (hM0 1 one_pos)
  have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 1 one_pos)
  by_contra hlt
  push_neg at hlt
  set D := |f' x|
  have hS : 0 ≤ 2 * √(M0 * M2) := by positivity
  have hD : 0 < D := lt_of_le_of_lt hS hlt
  rcases hM20.lt_or_eq with hM2p | hM2z
  · have hsq : 4 * (M0 * M2) < D ^ 2 := by
      have := mul_self_lt_mul_self hS hlt
      rw [show 2 * √(M0 * M2) * (2 * √(M0 * M2)) = 4 * (√(M0 * M2) * √(M0 * M2)) by ring,
        Real.mul_self_sqrt (by positivity)] at this
      nlinarith
    have := hst (D / M2) (by positivity)
    rw [show 2 / (D / M2) * M0 + D / M2 / 2 * M2 = 2 * M0 * M2 / D + D / 2 by field_simp] at this
    have h3 : D - D / 2 ≤ 2 * M0 * M2 / D := by linarith
    rw [le_div_iff₀ hD] at h3
    nlinarith
  · have := hst ((2 * M0 + 1) / D) (by positivity)
    rw [← hM2z, mul_zero, add_zero, show 2 / ((2 * M0 + 1) / D) * M0 = 2 * M0 * D / (2 * M0 + 1) by
      field_simp, le_div_iff₀ (by positivity)] at this
    nlinarith

/-- Problem 15(c), on any half-line `(c, ∞)`. -/
theorem deriv_tendsto_zero {f f' f'' : ℝ → ℝ} {c M2 : ℝ}
    (h1 : ∀ x, c < x → HasDerivAtPoint f x (f' x)) (h2 : ∀ x, c < x → HasDerivAtPoint f' x (f'' x))
    (hM2 : ∀ x, c < x → |f'' x| ≤ M2) (hf : ApproachesAtTop f 0) : ApproachesAtTop f' 0 := by
  intro ε hε
  set K := |M2| + 1
  have hK : 0 < K := by positivity
  have hM2' : ∀ x, c < x → |f'' x| ≤ K := fun x hx => (hM2 x hx).trans (by linarith [le_abs_self M2])
  set h := ε / K
  have hh : 0 < h := by positivity
  obtain ⟨N, hN⟩ := hf (ε * h / 8) (by positivity)
  refine ⟨max N c, fun x hx => ?_⟩
  have hb := landau_step (c := max N c) (M0 := ε * h / 8) (M2 := K)
    (fun y hy => h1 y (lt_of_le_of_lt (le_max_right _ _) hy))
    (fun y hy => h2 y (lt_of_le_of_lt (le_max_right _ _) hy))
    (fun y hy => by have := hN y (lt_of_le_of_lt (le_max_left _ _) hy); rw [sub_zero] at this; exact this.le)
    (fun y hy => hM2' y (lt_of_le_of_lt (le_max_right _ _) hy)) x hx h hh
  rw [sub_zero]
  have e : 2 / h * (ε * h / 8) + h / 2 * K = 3 * ε / 4 := by simp only [h]; field_simp; ring
  linarith

/-- Problem 15(c): if `f` is twice differentiable on `(0, ∞)`, `f''` is bounded there and
`f(x) → 0` as `x → ∞`, then `f'(x) → 0`. -/
theorem problem15_c {f f' f'' : ℝ → ℝ} {M2 : ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAtPoint f x (f' x)) (h2 : ∀ x, 0 < x → HasDerivAtPoint f' x (f'' x))
    (hM2 : ∀ x, 0 < x → |f'' x| ≤ M2) (hf : ApproachesAtTop f 0) : ApproachesAtTop f' 0 :=
  deriv_tendsto_zero h1 h2 hM2 hf

/-- Problem 15(d): if `lim_{x→∞} f(x)` and `lim_{x→∞} f''(x)` exist, then
`lim f'(x) = lim f''(x) = 0`. -/
theorem problem15_d {f f' f'' : ℝ → ℝ} {L L2 : ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAtPoint f x (f' x)) (h2 : ∀ x, 0 < x → HasDerivAtPoint f' x (f'' x))
    (hf : ApproachesAtTop f L) (hf2 : ApproachesAtTop f'' L2) :
    ApproachesAtTop f' 0 ∧ L2 = 0 := by
  obtain ⟨N1, hN1⟩ := hf2 1 one_pos
  have hd' : ApproachesAtTop f' 0 := by
    refine deriv_tendsto_zero (f := fun x => f x - L) (c := max N1 0) (M2 := |L2| + 1)
      (fun x hx => by
        simpa using Chapter10.sub_deriv (h1 x (lt_of_le_of_lt (le_max_right _ _) hx)) (hasDeriv_const L x))
      (fun x hx => h2 x (lt_of_le_of_lt (le_max_right _ _) hx))
      (fun x hx => by
        have := hN1 x (lt_of_le_of_lt (le_max_left _ _) hx)
        have := abs_sub_abs_le_abs_sub (f'' x) L2
        linarith)
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hf ε hε
        exact ⟨N, fun x hx => by simpa using hN x hx⟩)
  refine ⟨hd', ?_⟩
  by_contra hL
  have hL2 : 0 < |L2| := abs_pos.mpr hL
  obtain ⟨N2, hN2⟩ := hf2 (|L2| / 2) (by positivity)
  obtain ⟨N3, hN3⟩ := hd' (|L2| / 4) (by positivity)
  set x := max (max N2 N3) 0 + 1
  have hx0 : 0 < x := by have := le_max_right (max N2 N3) 0; simp only [x]; linarith
  have hx2 : N2 < x := by
    have := le_max_left (max N2 N3) 0; have := le_max_left N2 N3; simp only [x]; linarith
  have hx3 : N3 < x := by
    have := le_max_left (max N2 N3) 0; have := le_max_right N2 N3; simp only [x]; linarith
  obtain ⟨ξ, hξ, e⟩ := Chapter11.mvt_of_deriv_Icc (show x < x + 1 by linarith)
    (fun t ht => h2 t (by linarith [ht.1]))
  have a1 := hN3 x hx3
  have a2 := hN3 (x + 1) (by linarith)
  have a3 := hN2 ξ (by linarith [hξ.1])
  rw [sub_zero] at a1 a2
  rw [show x + 1 - x = 1 by ring, mul_one] at e
  have : |f'' ξ| < |L2| / 2 := by
    rw [← e]; have := abs_sub (f' (x + 1)) (f' x); linarith
  have := abs_sub_abs_le_abs_sub L2 (f'' ξ)
  rw [abs_sub_comm] at this
  linarith

/-! ## Problem 16: the Schwarz second derivative -/

/-- The **Schwarz second derivative**: `lim_{h→0} (f(a+h) + f(a-h) - 2f(a))/h² = L`. -/
def SchwarzD (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ApproachesLimit (fun h => (f (a + h) + f (a - h) - 2 * f a) / h ^ 2) 0 L

/-- Problem 16(a): if `f''(a)` exists, then it is the Schwarz second derivative of `f` at
`a` (Theorem 1 with `P_{2,a}` at `x = a + h` and `x = a - h`). -/
theorem problem16_a {f f' : ℝ → ℝ} {a δ d : ℝ} (hδ : 0 < δ)
    (hf1 : ∀ x, |x - a| < δ → HasDerivAtPoint f x (f' x)) (hf2 : HasDerivAtPoint f' a d) :
    SchwarzD f a d := by
  have h := theorem1 1 (seq3 f f' fun _ => d) a δ hδ
    (fun k hk x hx => by obtain rfl : k = 0 := (by omega); exact hf1 x hx) hf2
  have ht : ∀ x, taylor (seq3 f f' fun _ => d) (1 + 1) a x =
      f a + f' a * (x - a) + d / 2 * (x - a) ^ 2 := by
    intro x; simp [taylor, Finset.sum_range_succ, seq3, Nat.factorial] <;> ring
  intro ε hε
  obtain ⟨η, hη, hh⟩ := h (ε / 2) (by positivity)
  refine ⟨η, hη, fun t ht0 htη => ?_⟩
  rw [sub_zero] at ht0 htη
  have hp := hh (a + t) (by simpa using ht0) (by simpa using htη)
  have hm := hh (a - t) (by simpa using ht0) (by simpa using htη)
  simp only [ht, seq3, sub_zero] at hp hm
  have htne : t ≠ 0 := abs_pos.mp ht0
  have e : (f (a + t) + f (a - t) - 2 * f a) / t ^ 2 - d =
      (f (a + t) - (f a + f' a * (a + t - a) + d / 2 * (a + t - a) ^ 2)) / (a + t - a) ^ 2 +
      (f (a - t) - (f a + f' a * (a - t - a) + d / 2 * (a - t - a) ^ 2)) / (a - t - a) ^ 2 := by
    rw [show a + t - a = t by ring, show a - t - a = -t by ring, neg_sq]
    field_simp; ring
  show |(f (a + t) + f (a - t) - 2 * f a) / t ^ 2 - d| < ε
  rw [e]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- `f(x) = x²` for `x ≥ 0`, `-x²` for `x ≤ 0`. -/
noncomputable def sqSign (x : ℝ) : ℝ := if 0 ≤ x then x ^ 2 else -x ^ 2

/-- Problem 16(b): for `f(x) = x²` (`x ≥ 0`), `-x²` (`x ≤ 0`), the Schwarz second derivative
at `0` exists (it is `0`), and `f'(x) = 2|x|`, but `f''(0)` does not exist. -/
theorem problem16_b : SchwarzD sqSign 0 0 ∧ (∀ x, HasDerivAtPoint sqSign x (2 * |x|)) ∧
    ¬ DifferentiableAtPoint (fun x => 2 * |x|) 0 := by
  refine ⟨fun ε hε => ⟨1, one_pos, fun h _ _ => ?_⟩, fun x => ?_, fun ⟨d, hd⟩ => ?_⟩
  · have hodd : ∀ y, sqSign (-y) = -sqSign y := by
      intro y
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · simp [sqSign, hy.le, not_le.mpr hy]
      · simp [sqSign]
      · simp [sqSign, hy.le, not_le.mpr hy]
    have : sqSign (0 + h) + sqSign (0 - h) - 2 * sqSign 0 = 0 := by
      rw [zero_add, zero_sub, hodd]; simp [sqSign]
    show |(sqSign (0 + h) + sqSign (0 - h) - 2 * sqSign 0) / h ^ 2 - 0| < ε
    rw [this]; simpa using hε
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hd := Chapter10.neg_deriv (Bridge.of_hasDerivAt (hasDerivAt_pow 2 x))
      have e : 2 * |x| = -((2 : ℕ) * x ^ (2 - 1) : ℝ) := by rw [abs_of_neg hx]; norm_num
      rw [e]
      refine problem21_b (f := fun y => -y ^ 2) (δ := -x) (by linarith) (fun y hy => ?_) hd
      have : y < 0 := by have := (abs_lt.mp hy).2; linarith
      simp [sqSign, not_le.mpr this]
    · intro ε hε
      refine ⟨ε, hε, fun h h0 h1 => ?_⟩
      rw [sub_zero] at h0 h1
      show |(sqSign (0 + h) - sqSign 0) / h - 2 * (|(0:ℝ)|)| < ε
      have hh : h ≠ 0 := abs_pos.mp h0
      simp only [sqSign, zero_add, le_refl, if_true, abs_zero, mul_zero, sub_zero]
      split_ifs with hs
      · rw [show h ^ 2 - 0 ^ 2 = h * h by ring, mul_div_assoc, div_self hh, mul_one]; exact h1
      · rw [show -h ^ 2 - 0 ^ 2 = -h * h by ring, mul_div_assoc, div_self hh, mul_one, abs_neg]; exact h1
    · have hd := Bridge.of_hasDerivAt (hasDerivAt_pow 2 x)
      have e : 2 * |x| = ((2 : ℕ) * x ^ (2 - 1) : ℝ) := by rw [abs_of_pos hx]; norm_num
      rw [e]
      refine problem21_b (f := fun y => y ^ 2) (δ := x) hx (fun y hy => ?_) hd
      have : 0 ≤ y := by have := (abs_lt.mp hy).1; linarith
      simp [sqSign, this]
  · exact abs_not_differentiable ⟨1 / 2 * d,
      problem21_b one_pos (fun x _ => by ring) (Chapter10.theorem5 (1 / 2) hd)⟩

/-- Problem 16(c): if `f` has a local maximum at `a` and the Schwarz second derivative of
`f` at `a` exists, then it is `≤ 0`. -/
theorem problem16_c {f : ℝ → ℝ} {a L : ℝ} (hmax : Chapter11.IsLocalMaxPoint f univ a)
    (hL : SchwarzD f a L) : L ≤ 0 := by
  obtain ⟨δ, hδ, _, hm⟩ := hmax
  by_contra hpos
  push_neg at hpos
  obtain ⟨η, hη, hh⟩ := hL L hpos
  set h := min δ η / 2
  have hh0 : 0 < h := by positivity
  have hδ' : h < δ := by have := min_le_left δ η; simp only [h]; linarith
  have hη' : h < η := by have := min_le_right δ η; simp only [h]; linarith
  have := hh h (by rw [sub_zero, abs_of_pos hh0]; exact hh0) (by rw [sub_zero, abs_of_pos hh0]; exact hη')
  have m1 := hm (a + h) ⟨trivial, by linarith, by linarith⟩
  have m2 := hm (a - h) ⟨trivial, by linarith, by linarith⟩
  have hq : (f (a + h) + f (a - h) - 2 * f a) / h ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have := (abs_lt.mp this).1
  linarith

/-- Problem 16(d): if `f'''(a)` exists, then
`f'''(a)/3 = lim_{h→0} (f(a+h) - f(a-h) - 2hf'(a))/h³`. -/
theorem problem16_d {f f' f'' : ℝ → ℝ} {a δ d : ℝ} (hδ : 0 < δ)
    (hf1 : ∀ x, |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hf2 : ∀ x, |x - a| < δ → HasDerivAtPoint f' x (f'' x)) (hf3 : HasDerivAtPoint f'' a d) :
    ApproachesLimit (fun h => (f (a + h) - f (a - h) - 2 * h * f' a) / h ^ 3) 0 (d / 3) := by
  have h := theorem1 2 (seq4 f f' f'' fun _ => d) a δ hδ
    (fun k hk x hx => by
      have : k < 2 := by omega
      interval_cases k
      · exact hf1 x hx
      · exact hf2 x hx) hf3
  have ht : ∀ x, taylor (seq4 f f' f'' fun _ => d) (2 + 1) a x =
      f a + f' a * (x - a) + f'' a / 2 * (x - a) ^ 2 + d / 6 * (x - a) ^ 3 := by
    intro x; simp [taylor, Finset.sum_range_succ, seq4, Nat.factorial] <;> ring
  intro ε hε
  obtain ⟨η, hη, hh⟩ := h (ε / 2) (by positivity)
  refine ⟨η, hη, fun t ht0 htη => ?_⟩
  rw [sub_zero] at ht0 htη
  have hp := hh (a + t) (by simpa using ht0) (by simpa using htη)
  have hm := hh (a - t) (by simpa using ht0) (by simpa using htη)
  simp only [ht, seq4, sub_zero] at hp hm
  have htne : t ≠ 0 := abs_pos.mp ht0
  have e : (f (a + t) - f (a - t) - 2 * t * f' a) / t ^ 3 - d / 3 =
      (f (a + t) - (f a + f' a * (a + t - a) + f'' a / 2 * (a + t - a) ^ 2 + d / 6 * (a + t - a) ^ 3)) /
        (a + t - a) ^ (2 + 1) +
      (f (a - t) - (f a + f' a * (a - t - a) + f'' a / 2 * (a - t - a) ^ 2 + d / 6 * (a - t - a) ^ 3)) /
        (a - t - a) ^ (2 + 1) := by
    rw [show a + t - a = t by ring, show a - t - a = -t by ring,
      show (-t) ^ (2 + 1) = -t ^ 3 by ring, show t ^ (2 + 1) = t ^ 3 by ring]
    field_simp; ring
  show |(f (a + t) - f (a - t) - 2 * t * f' a) / t ^ 3 - d / 3| < ε
  rw [e]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-! ## Problem 17 -/

/-- Problem 17: if `f'' > 0`, the graph of `f` lies above each tangent line except at the
point of contact (from `P_{1,a}` and the Lagrange remainder `f''(t)(x-a)²/2`). -/
theorem problem17 {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f' x))
    (h2 : ∀ x, HasDerivAtPoint f' x (f'' x)) (hpos : ∀ x, 0 < f'' x) (a x : ℝ) (hx : x ≠ a) :
    f a + f' a * (x - a) < f x := by
  obtain ⟨t, _, e⟩ := lagrange_uIcc (F := seq3 f f' f'') (n := 1) (a := a) (x := x)
    (fun k hk t _ => by
      interval_cases k
      · exact h1 t
      · exact h2 t)
  have hr : remainder (seq3 f f' f'') 1 a x = f x - (f a + f' a * (x - a)) := by
    simp [remainder, taylor, Finset.sum_range_succ, seq3]
  rw [hr] at e
  simp [seq3, Nat.factorial] at e
  have : 0 < f'' t / 2 * (x - a) ^ 2 := by
    have := hpos t; have : 0 < (x - a) ^ 2 := by positivity
    positivity
  nlinarith

/-! ## Problem 18 -/

/-- The derivative sequence `f, f', f, f', …` of a solution of `f'' = f`. -/
noncomputable def altD (f f' : ℝ → ℝ) (k : ℕ) : ℝ → ℝ := if k % 2 = 0 then f else f'

theorem altD_deriv {f f' : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f' x))
    (h2 : ∀ x, HasDerivAtPoint f' x (f x)) : DerivSeq (altD f f') := by
  intro k x
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have : (k + 1) % 2 = 1 := by omega
    simp only [altD, hk, this, if_true]; simpa using h1 x
  · have : (k + 1) % 2 = 0 := by omega
    simp only [altD, hk, this, if_true]; simpa using h2 x

/-- Problem 18: if `f'' - f = 0` and `f(0) = f'(0) = 0`, then `f = 0`, by Taylor's
Theorem: all derivatives vanish at `0` and are bounded by `M` between `0` and `x`, so
`|f(x)| ≤ M|x|ⁿ⁺¹/(n+1)! → 0`. -/
theorem problem18 {f f' : ℝ → ℝ} (h1 : ∀ x, HasDerivAtPoint f x (f' x))
    (h2 : ∀ x, HasDerivAtPoint f' x (f x)) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) : ∀ x, f x = 0 := by
  intro x
  have hD := altD_deriv h1 h2
  have h0 : ∀ k, altD f f' k 0 = 0 := by
    intro k; simp only [altD]; split_ifs <;> assumption
  obtain ⟨M, hM⟩ := bound_two (fun y => Chapter09.theorem1 ⟨_, h1 y⟩)
    (fun y => Chapter09.theorem1 ⟨_, h2 y⟩) x
  have := zero_of_derivSeq hD h0 x M (fun k t ht => by
    simp only [altD]
    split_ifs
    · exact (hM t ht).1
    · exact (hM t ht).2)
  simpa [altD] using this


/-! ## Problem 19: `f⁽ⁿ⁾ = ∑_{j<n} aⱼ f⁽ʲ⁾` -/

/-- `F` solves the differential equation `f⁽ⁿ⁾ = ∑_{j<n} aⱼ f⁽ʲ⁾`. -/
def SolvesODE (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ x, F n x = ∑ j ∈ range n, a j * F j x

/-- The coefficients `b_{j,k}` with `f⁽ⁿ⁺ᵏ⁾ = ∑_{j<n} b_{j,k} f⁽ʲ⁾`:
`b_{j,0} = aⱼ`, `b_{j,k+1} = b_{j-1,k} + b_{n-1,k} aⱼ` (with `b_{-1,k} = 0`). -/
noncomputable def odeB (n : ℕ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => a j
  | k + 1, j => (if j = 0 then 0 else odeB n a k (j - 1)) + odeB n a k (n - 1) * a j

/-- The step: if `f⁽ᵐ⁾ = ∑_{j<n} bⱼ f⁽ʲ⁾` then
`f⁽ᵐ⁺¹⁾ = ∑_{j<n} (b_{j-1} + b_{n-1}aⱼ) f⁽ʲ⁾`. -/
theorem ode_step {F : ℕ → ℝ → ℝ} {n : ℕ} {a b : ℕ → ℝ} (hn : 0 < n) (hF : DerivSeq F)
    (hode : SolvesODE F n a) {m : ℕ} (hm : ∀ x, F m x = ∑ j ∈ range n, b j * F j x) (x : ℝ) :
    F (m + 1) x = ∑ j ∈ range n, ((if j = 0 then 0 else b (j - 1)) + b (n - 1) * a j) * F j x := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hG : HasDerivAtPoint (fun y => ∑ j ∈ range (p + 1), b j * F j y) x
      (∑ j ∈ range (p + 1), b j * F (j + 1) x) := by
    apply Bridge.of_hasDerivAt
    exact HasDerivAt.fun_sum fun j _ => (Bridge.to_hasDerivAt (hF j x)).const_mul _
  have hFm : F m = fun y => ∑ j ∈ range (p + 1), b j * F j y := funext hm
  have hd := hF m x
  rw [hFm] at hd
  rw [deriv_unique hd hG]
  have e1 : ∑ j ∈ range (p + 1), b j * F (j + 1) x =
      ∑ j ∈ range p, b j * F (j + 1) x + b p * ∑ j ∈ range (p + 1), a j * F j x := by
    rw [Finset.sum_range_succ, ← hode x]
  have e2 : ∑ j ∈ range (p + 1), ((if j = 0 then 0 else b (j - 1)) + b (p + 1 - 1) * a j) * F j x =
      ∑ j ∈ range p, b j * F (j + 1) x + b p * ∑ j ∈ range (p + 1), a j * F j x := by
    simp only [add_mul, Finset.sum_add_distrib, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ' (fun j => (if j = 0 then 0 else b (j - 1)) * F j x), Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false, if_true, zero_mul, add_zero, mul_assoc]
  rw [e1, e2]

/-- `f⁽ⁿ⁺ᵏ⁾ = ∑_{j<n} b_{j,k} f⁽ʲ⁾` for all `k`. -/
theorem ode_expand {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ} (hn : 0 < n) (hF : DerivSeq F)
    (hode : SolvesODE F n a) (k : ℕ) (x : ℝ) :
    F (n + k) x = ∑ j ∈ range n, odeB n a k j * F j x := by
  induction k generalizing x with
  | zero => exact hode x
  | succ k ih => exact ode_step hn hF hode ih x

/-- Problem 19(a): `f⁽ⁿ⁺¹⁾ = ∑_{j<n} (a_{j-1} + a_{n-1}aⱼ) f⁽ʲ⁾` (with `a_{-1} = 0`). -/
theorem problem19_a {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ} (hn : 0 < n) (hF : DerivSeq F)
    (hode : SolvesODE F n a) (x : ℝ) :
    F (n + 1) x = ∑ j ∈ range n, ((if j = 0 then 0 else a (j - 1)) + a (n - 1) * a j) * F j x :=
  ode_step hn hF hode hode x

/-- Problem 19(b): `f⁽ⁿ⁺²⁾ = ∑_{j<n} (b_{j-1} + b_{n-1}aⱼ) f⁽ʲ⁾` where
`bⱼ = a_{j-1} + a_{n-1}aⱼ` are the coefficients of part (a). -/
theorem problem19_b {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ} (hn : 0 < n) (hF : DerivSeq F)
    (hode : SolvesODE F n a) (x : ℝ) :
    let b := fun j => (if j = 0 then 0 else a (j - 1)) + a (n - 1) * a j
    F (n + 2) x = ∑ j ∈ range n, ((if j = 0 then 0 else b (j - 1)) + b (n - 1) * a j) * F j x :=
  ode_step hn hF hode (problem19_a hn hF hode) x

/-- Spivak's `N = max(1, |a₀|, …, |a_{n-1}|)` exists (any `N ≥ 1` bounding the `|aⱼ|` works
below). -/
theorem exists_odeN (n : ℕ) (a : ℕ → ℝ) : ∃ N : ℝ, 1 ≤ N ∧ ∀ j < n, |a j| ≤ N := by
  refine ⟨1 + ∑ j ∈ range n, |a j|, by
    have := Finset.sum_nonneg (fun j (_ : j ∈ range n) => abs_nonneg (a j)); linarith, fun j hj => ?_⟩
  have := Finset.single_le_sum (fun j (_ : j ∈ range n) => abs_nonneg (a j)) (Finset.mem_range.mpr hj)
  linarith

/-- Problem 19(c): with `N ≥ 1`, `|aⱼ| ≤ N`: `|a_{j-1} + a_{n-1}aⱼ| ≤ 2N²`, and in general
`|b_{j,k}| ≤ 2ᵏNᵏ⁺¹` (so `|b_{j,1}| ≤ 2N²`, `|b_{j,2}| ≤ 4N³`).
**Correction to Spivak:** the book prints the general bound as `2Nᵏ⁺¹`, a misprint for `2ᵏNᵏ⁺¹`
(it contradicts `4N³` for `k = 2` and is false: `Chapter20Audit.problem19_c_printed_false`). -/
theorem problem19_c {n : ℕ} {a : ℕ → ℝ} {N : ℝ} (hn : 0 < n) (hN : 1 ≤ N)
    (ha : ∀ j < n, |a j| ≤ N) : ∀ k, ∀ j < n, |odeB n a k j| ≤ 2 ^ k * N ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro j hj; simpa [odeB] using ha j hj
  | succ k ih =>
    intro j hj
    have h1 : |(if j = 0 then 0 else odeB n a k (j - 1))| ≤ 2 ^ k * N ^ (k + 1) := by
      split_ifs
      · simp; positivity
      · exact ih (j - 1) (by omega)
    have h2 := ih (n - 1) (by omega)
    have h3 := ha j hj
    have hN0 : 0 ≤ N := by linarith
    have hp : N ^ (k + 1) ≤ N ^ (k + 2) := pow_le_pow_right₀ hN (by omega)
    have hB : 0 ≤ 2 ^ k * N ^ (k + 1) := by positivity
    show |(if j = 0 then 0 else odeB n a k (j - 1)) + odeB n a k (n - 1) * a j| ≤ 2 ^ (k + 1) * N ^ (k + 1 + 1)
    calc _ ≤ |(if j = 0 then 0 else odeB n a k (j - 1))| + |odeB n a k (n - 1)| * |a j| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 ^ k * N ^ (k + 1) + 2 ^ k * N ^ (k + 1) * N := by gcongr
      _ ≤ 2 ^ k * N ^ (k + 2) + 2 ^ k * N ^ (k + 2) := by
          rw [show 2 ^ k * N ^ (k + 1) * N = 2 ^ k * N ^ (k + 2) by ring]; gcongr
      _ = 2 ^ (k + 1) * N ^ (k + 1 + 1) := by ring

/-- Problem 19(d): for each `x` there is `M` with `|f⁽ⁿ⁺ᵏ⁾(t)| ≤ M·2ᵏNᵏ⁺¹` for all `k`, and
indeed for all `t` between `0` and `x` (as needed in part (e)). -/
theorem problem19_d {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ} {N : ℝ} (hn : 0 < n) (hF : DerivSeq F)
    (hode : SolvesODE F n a) (hN : 1 ≤ N) (ha : ∀ j < n, |a j| ≤ N) (x : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ k, ∀ t ∈ uIcc 0 x, |F (n + k) t| ≤ M * (2 ^ k * N ^ (k + 1)) := by
  have hb : ∀ j, ∃ B, ∀ t ∈ uIcc 0 x, |F j t| ≤ B := fun j =>
    Chapter07.abs_bounded (f := F j) (a := min 0 x) (b := max 0 x) min_le_max
      (fun t _ => Chapter09.theorem1 ⟨_, hF j t⟩)
  choose B hB using hb
  refine ⟨∑ j ∈ range n, |B j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun k t ht => ?_⟩
  rw [ode_expand hn hF hode k t, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  have h1 := problem19_c hn hN ha k j (Finset.mem_range.mp hj)
  have h2 : |F j t| ≤ |B j| := (hB j t ht).trans (le_abs_self _)
  calc |odeB n a k j| * |F j t| ≤ (2 ^ k * N ^ (k + 1)) * |B j| := by gcongr
    _ = |B j| * (2 ^ k * N ^ (k + 1)) := by ring

/-- Problem 19(e): if `f(0) = f'(0) = ⋯ = f⁽ⁿ⁻¹⁾(0) = 0`, then
`|f(x)| ≤ M·2ᵏ⁺¹Nᵏ⁺²|x|ⁿ⁺ᵏ⁺¹/(n+k+1)! ≤ M|2Nx|ⁿ⁺ᵏ⁺¹/(n+k+1)!` for all `k`, and so `f = 0`. -/
theorem problem19_e {F : ℕ → ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ} {N : ℝ} (hn : 0 < n) (hF : DerivSeq F)
    (hode : SolvesODE F n a) (hN : 1 ≤ N) (ha : ∀ j < n, |a j| ≤ N)
    (h0 : ∀ j < n, F j 0 = 0) (x : ℝ) :
    (∃ M, 0 ≤ M ∧ ∀ k : ℕ,
      |F 0 x| ≤ M * 2 ^ (k + 1) * N ^ (k + 2) * |x| ^ (n + k + 1) / (n + k + 1).factorial ∧
      M * 2 ^ (k + 1) * N ^ (k + 2) * |x| ^ (n + k + 1) / (n + k + 1).factorial ≤
        M * |2 * N * x| ^ (n + k + 1) / (n + k + 1).factorial) ∧ F 0 x = 0 := by
  obtain ⟨M, hM0, hM⟩ := problem19_d hn hF hode hN ha x
  have hall : ∀ k, F k 0 = 0 := by
    intro k
    by_cases hk : k < n
    · exact h0 k hk
    · obtain ⟨i, rfl⟩ : ∃ i, k = n + i := ⟨k - n, by omega⟩
      rw [ode_expand hn hF hode i 0]
      exact Finset.sum_eq_zero fun j hj => by rw [h0 j (Finset.mem_range.mp hj), mul_zero]
  have hN0 : 0 ≤ N := by linarith
  have key : ∀ k : ℕ,
      |F 0 x| ≤ M * 2 ^ (k + 1) * N ^ (k + 2) * |x| ^ (n + k + 1) / (n + k + 1).factorial ∧
      M * 2 ^ (k + 1) * N ^ (k + 2) * |x| ^ (n + k + 1) / (n + k + 1).factorial ≤
        M * |2 * N * x| ^ (n + k + 1) / (n + k + 1).factorial := by
    intro k
    constructor
    · have h := remainder_bound (F := F) (n := n + k) (a := 0) (x := x)
        (M := M * (2 ^ (k + 1) * N ^ (k + 1 + 1))) hF.on
        (fun t ht => by simpa [add_assoc] using hM (k + 1) t ht)
      have ht : taylor F (n + k) 0 x = 0 := by simp [taylor, hall]
      rw [remainder, ht, sub_zero, sub_zero] at h
      refine h.trans (le_of_eq ?_)
      ring
    · apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg hN0, mul_pow, mul_pow]
      rw [show M * 2 ^ (k + 1) * N ^ (k + 2) * |x| ^ (n + k + 1) =
        M * (2 ^ (k + 1) * N ^ (k + 2) * |x| ^ (n + k + 1)) by ring]
      apply mul_le_mul_of_nonneg_left _ hM0
      have h2 : (2:ℝ) ^ (k + 1) ≤ 2 ^ (n + k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : N ^ (k + 2) ≤ N ^ (n + k + 1) := pow_le_pow_right₀ hN (by omega)
      have := pow_nonneg (abs_nonneg x) (n + k + 1)
      exact mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) le_rfl (by positivity)
        (by positivity)
  refine ⟨⟨M, hM0, key⟩, ?_⟩
  -- `c^m/m! → 0`
  by_contra hne
  have hpos : 0 < |F 0 x| := abs_pos.mpr hne
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (|2 * N * x|)
  have hev := ht.eventually (gt_mem_nhds (show (0:ℝ) < |F 0 x| / (M + 1) by positivity))
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp hev
  have hk := key m0
  have hs := hm0 (n + m0 + 1) (by omega)
  have : M * |2 * N * x| ^ (n + m0 + 1) / (n + m0 + 1).factorial < |F 0 x| := by
    rw [mul_div_assoc]
    calc M * (|2 * N * x| ^ (n + m0 + 1) / (n + m0 + 1).factorial) ≤ M * (|F 0 x| / (M + 1)) := by
          gcongr
      _ < |F 0 x| := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith [hk.1, hk.2]

/-- Problem 19(f): two solutions with the same initial conditions `f⁽ʲ⁾(0)`, `0 ≤ j ≤ n-1`,
are equal. -/
theorem problem19_f {F₁ F₂ : ℕ → ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ} (hn : 0 < n)
    (hF₁ : DerivSeq F₁) (hF₂ : DerivSeq F₂) (h₁ : SolvesODE F₁ n a) (h₂ : SolvesODE F₂ n a)
    (h0 : ∀ j < n, F₁ j 0 = F₂ j 0) : F₁ 0 = F₂ 0 := by
  obtain ⟨N, hN, ha⟩ := exists_odeN n a
  funext x
  have hD : DerivSeq fun k x => F₁ k x - F₂ k x := fun k x => Chapter10.sub_deriv (hF₁ k x) (hF₂ k x)
  have hO : SolvesODE (fun k x => F₁ k x - F₂ k x) n a := fun x => by
    simp only [h₁ x, h₂ x, mul_sub, Finset.sum_sub_distrib]
  have := (problem19_e hn hD hO hN ha (fun j hj => by simp [h0 j hj]) x).2
  linarith

/-- The remark after Problem 19: if `α₁, …, α_r` are roots of `xⁿ - a_{n-1}xⁿ⁻¹ - ⋯ - a₀`,
then `f(x) = ∑ cᵢ e^{αᵢx}` is a solution, with `f⁽ʲ⁾(0) = ∑ cᵢαᵢʲ`. -/
noncomputable def expSolD {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, c i * α i ^ k * exp (α i * x)

theorem expSolD_deriv {ι : Type*} (s : Finset ι) (c α : ι → ℝ) : DerivSeq (expSolD s c α) := by
  intro k x
  apply Bridge.of_hasDerivAt
  have h := HasDerivAt.fun_sum (u := s) (x := x) (A := fun i y => c i * α i ^ k * exp (α i * y))
    (A' := fun i => c i * α i ^ k * (exp (α i * x) * α i))
    (fun i _ => (((hasDerivAt_id' x).const_mul (α i)).exp.congr_deriv (by ring)).const_mul _)
  refine h.congr_deriv ?_
  simp only [expSolD]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem problem19_remark {ι : Type*} (s : Finset ι) (c α : ι → ℝ) (n : ℕ) (a : ℕ → ℝ)
    (hroot : ∀ i ∈ s, α i ^ n = ∑ j ∈ range n, a j * α i ^ j) :
    DerivSeq (expSolD s c α) ∧ SolvesODE (expSolD s c α) n a ∧
      ∀ j, expSolD s c α j 0 = ∑ i ∈ s, c i * α i ^ j := by
  refine ⟨expSolD_deriv s c α, fun x => ?_, fun j => by simp [expSolD]⟩
  simp only [expSolD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hroot i hi, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The remark for `n = 2`: if `x² - a₁x - a₀` has distinct roots `α₁ ≠ α₂`, every solution of
`f'' = a₁f' + a₀f` is `c₁e^{α₁x} + c₂e^{α₂x}` (the constants chosen to match `f(0)`, `f'(0)`). -/
theorem problem19_remark_two {F : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {α₁ α₂ : ℝ} (hne : α₁ ≠ α₂)
    (h₁ : α₁ ^ 2 = a 0 + a 1 * α₁) (h₂ : α₂ ^ 2 = a 0 + a 1 * α₂) (hF : DerivSeq F)
    (hode : SolvesODE F 2 a) :
    ∃ c₁ c₂ : ℝ, ∀ x, F 0 x = c₁ * exp (α₁ * x) + c₂ * exp (α₂ * x) := by
  have hd : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
  set c₁ := (F 1 0 - α₂ * F 0 0) / (α₁ - α₂)
  set c₂ := (α₁ * F 0 0 - F 1 0) / (α₁ - α₂)
  let α : Fin 2 → ℝ := ![α₁, α₂]
  let c : Fin 2 → ℝ := ![c₁, c₂]
  have hr := problem19_remark Finset.univ c α 2 a (fun i _ => by
    fin_cases i <;> simp [α, Finset.sum_range_succ, h₁, h₂] <;> ring)
  have heq := problem19_f (by norm_num) hF hr.1 hode hr.2.1 (fun j hj => by
    rw [hr.2.2 j]
    interval_cases j <;> simp [c, α, c₁, c₂] <;> field_simp <;> ring)
  refine ⟨c₁, c₂, fun x => ?_⟩
  rw [heq]
  simp [expSolD, c, α]


/-! ## Problem 20 -/

/-- The Schwarz second derivative of `f(x) - ε(x-a)(b-x)` is that of `f` plus `2ε`. -/
theorem schwarz_sub_quad {f : ℝ → ℝ} {y L a b ε : ℝ} (hf : SchwarzD f y L) :
    SchwarzD (fun x => f x - ε * ((x - a) * (b - x))) y (L + 2 * ε) := by
  have := Chapter05.theorem2_add hf (Chapter05.const_approaches (2 * ε) 0)
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h h0 _ => ?_) this
  have hh : h ≠ 0 := by rw [sub_zero] at h0; exact abs_pos.mp h0
  beta_reduce
  field_simp
  ring

theorem schwarz_neg {f : ℝ → ℝ} {y : ℝ} (hf : SchwarzD f y 0) : SchwarzD (fun x => -f x) y 0 := by
  have := Chapter05.theorem2_mul (Chapter05.const_approaches (-1) 0) hf
  rw [mul_zero] at this
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h _ _ => ?_) this
  beta_reduce
  ring

/-- The key step of Problem 20(a): `f ≤ f(a)` on `[a, b]`. -/
theorem schwarz_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hfab : f a = f b) (hS : ∀ x ∈ Ioo a b, SchwarzD f x 0) : ∀ x ∈ Icc a b, f x ≤ f a := by
  intro x0 hx0
  by_contra hgt
  push_neg at hgt
  have hx0a : a < x0 := lt_of_le_of_ne hx0.1 (by rintro rfl; linarith)
  have hx0b : x0 < b := lt_of_le_of_ne hx0.2 (by rintro rfl; rw [← hfab] at hgt; linarith)
  set q := (x0 - a) * (b - x0) with hq_def
  have hq : 0 < q := mul_pos (by linarith) (by linarith)
  set ε := (f x0 - f a) / (2 * q) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  set g := fun x => f x - ε * ((x - a) * (b - x)) with hg_def
  have hgc : Chapter07.ContinuousOnIcc g a b := fun x hx =>
    Bridge.of_continuousAt ((Bridge.to_continuousAt (hc x hx)).sub (by fun_prop))
  obtain ⟨y, hy, hmax⟩ := Chapter07.theorem3 hab.le hgc
  have hga : g a = f a := by simp [g]
  have hgb : g b = f a := by simp [g, hfab]
  have hgx0 : f a < g x0 := by
    have e : ε * q = (f x0 - f a) / 2 := by rw [hε_def]; field_simp
    show f a < f x0 - ε * ((x0 - a) * (b - x0))
    rw [← hq_def, e]; linarith
  have hgy := hmax x0 hx0
  have hya : a < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  have hyb : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
  have hloc : Chapter11.IsLocalMaxPoint g univ y := by
    refine ⟨min (y - a) (b - y), lt_min (by linarith) (by linarith),
      ⟨trivial, by linarith [lt_min (show 0 < y - a by linarith) (show 0 < b - y by linarith)],
        by linarith [lt_min (show 0 < y - a by linarith) (show 0 < b - y by linarith)]⟩, fun z hz => ?_⟩
    have h1 := min_le_left (y - a) (b - y)
    have h2 := min_le_right (y - a) (b - y)
    exact hmax z ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have := problem16_c hloc (schwarz_sub_quad (a := a) (b := b) (ε := ε) (hS y ⟨hya, hyb⟩))
  linarith

/-- Problem 20(a): if `f` is continuous on `[a, b]`, `f(a) = f(b)`, and the Schwarz second
derivative of `f` is `0` on `(a, b)`, then `f` is constant on `[a, b]`. -/
theorem problem20_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hfab : f a = f b) (hS : ∀ x ∈ Ioo a b, SchwarzD f x 0) : ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have h1 := schwarz_le hab hc hfab hS x hx
  have h2 := schwarz_le (f := fun x => -f x) hab
    (fun x hx => Bridge.of_continuousAt (Bridge.to_continuousAt (hc x hx)).neg) (by simp [hfab])
    (fun x hx => schwarz_neg (hS x hx)) x hx
  linarith

/-- Problem 20(b): if `f` is continuous on `[a, b]` and its Schwarz second derivative is `0`
on `(a, b)`, then `f` is linear on `[a, b]`. -/
theorem problem20_b {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hS : ∀ x ∈ Ioo a b, SchwarzD f x 0) : ∃ m c : ℝ, ∀ x ∈ Icc a b, f x = m * x + c := by
  set m := (f b - f a) / (b - a)
  set c := f a - m * a
  set g := fun x => f x - (m * x + c)
  have hgc : Chapter07.ContinuousOnIcc g a b := fun x hx =>
    Bridge.of_continuousAt ((Bridge.to_continuousAt (hc x hx)).sub (by fun_prop))
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hgab : g a = g b := by
    simp only [g, c, m]; field_simp; ring
  have hgS : ∀ x ∈ Ioo a b, SchwarzD g x 0 := fun x hx =>
    Chapter05.problem11 (δ₀ := 1) one_pos (fun h _ _ => by beta_reduce; simp only [g]; ring_nf) (hS x hx)
  have := problem20_a hab hgc hgab hgS
  refine ⟨m, c, fun x hx => ?_⟩
  have h := this x hx
  have ha : g a = 0 := by simp only [g, c]; ring
  simp only [g] at h ha
  linarith

/-! ## Problem 21 -/

/-- The condition `(∗)`: `f(x) = f(a) + f'(a)(x-a) + m(a)/2 (x-a)² + R_a(x)` with
`R_a(x)/(x-a)² → 0`. -/
def Star (f f' m : ℝ → ℝ) (a : ℝ) : Prop :=
  ApproachesLimit (fun x => (f x - f a - f' a * (x - a) - m a / 2 * (x - a) ^ 2) / (x - a) ^ 2) a 0

/-- If `f''(a) = m(a)` exists, `(∗)` holds at `a` (Theorem 1). -/
theorem star_of_deriv2 {f f' m : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ x, |x - a| < δ → HasDerivAtPoint f x (f' x)) (h2 : HasDerivAtPoint f' a (m a)) :
    Star f f' m a := by
  have h := theorem1 1 (seq3 f f' fun _ => m a) a δ hδ
    (fun k hk x hx => by obtain rfl : k = 0 := (by omega); exact h1 x hx) h2
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => ?_) h
  simp [taylor, Finset.sum_range_succ, seq3, Nat.factorial] <;> ring

/-- `(∗)` at `a` gives the Schwarz second derivative `m(a)` at `a`. -/
theorem schwarz_of_star {f f' m : ℝ → ℝ} {a : ℝ} (h : Star f f' m a) : SchwarzD f a (m a) := by
  intro ε hε
  obtain ⟨η, hη, hh⟩ := h (ε / 2) (by positivity)
  refine ⟨η, hη, fun t ht0 htη => ?_⟩
  rw [sub_zero] at ht0 htη
  have htne : t ≠ 0 := abs_pos.mp ht0
  have hp := hh (a + t) (by simpa using ht0) (by simpa using htη)
  have hm := hh (a - t) (by simpa using ht0) (by simpa using htη)
  have e : (f (a + t) + f (a - t) - 2 * f a) / t ^ 2 - m a =
      (f (a + t) - f a - f' a * (a + t - a) - m a / 2 * (a + t - a) ^ 2) / (a + t - a) ^ 2 +
      (f (a - t) - f a - f' a * (a - t - a) - m a / 2 * (a - t - a) ^ 2) / (a - t - a) ^ 2 := by
    rw [show a + t - a = t by ring, show a - t - a = -t by ring, neg_sq]
    field_simp; ring
  show |(f (a + t) + f (a - t) - 2 * f a) / t ^ 2 - m a| < ε
  rw [e]
  have hp' : |(f (a + t) - f a - f' a * (a + t - a) - m a / 2 * (a + t - a) ^ 2) / (a + t - a) ^ 2| < ε / 2 := by
    simpa using hp
  have hm' : |(f (a - t) - f a - f' a * (a - t - a) - m a / 2 * (a - t - a) ^ 2) / (a - t - a) ^ 2| < ε / 2 := by
    simpa using hm
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- `f(x) = x⁴ sin(1/x²)` for `x ≠ 0`, `f(0) = 0`. -/
noncomputable def x4sin (x : ℝ) : ℝ := if x = 0 then 0 else x ^ 4 * sin ((x ^ 2)⁻¹)

/-- Its derivative `f'(x) = 4x³ sin(1/x²) - 2x cos(1/x²)`, `f'(0) = 0`. -/
noncomputable def x4sin' (x : ℝ) : ℝ :=
  if x = 0 then 0 else 4 * x ^ 3 * sin ((x ^ 2)⁻¹) - 2 * x * cos ((x ^ 2)⁻¹)

/-- `m(a) = f''(a) = 12a² sin(1/a²) - 10 cos(1/a²) - 4 sin(1/a²)/a²` for `a ≠ 0`, `m(0) = 0`. -/
noncomputable def x4sinM (x : ℝ) : ℝ :=
  if x = 0 then 0 else 12 * x ^ 2 * sin ((x ^ 2)⁻¹) - 10 * cos ((x ^ 2)⁻¹) - 4 * sin ((x ^ 2)⁻¹) / x ^ 2

theorem hasDerivAt_invSq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-2 / x ^ 3) x := by
  refine ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).congr_deriv ?_
  field_simp; ring

/-- A function agreeing with `g` near `x ≠ 0`, where `g` is a smooth formula valid off `0`. -/
theorem local_off_zero {f g : ℝ → ℝ} {x d : ℝ} (hx : x ≠ 0) (he : ∀ y, y ≠ 0 → f y = g y)
    (hd : HasDerivAt g d x) : HasDerivAtPoint f x d :=
  problem21_b (f := g) (abs_pos.mpr hx) (fun y hy => by
    have : y ≠ 0 := by
      rintro rfl; rw [zero_sub, abs_neg] at hy; exact lt_irrefl _ hy
    exact (he y this).symm) (Bridge.of_hasDerivAt hd)

theorem x4sin_deriv (x : ℝ) : HasDerivAtPoint x4sin x (x4sin' x) := by
  by_cases hx : x = 0
  · subst hx
    intro ε hε
    refine ⟨min 1 ε, by positivity, fun h h0 h1 => ?_⟩
    rw [sub_zero] at h0 h1
    have hh : h ≠ 0 := abs_pos.mp h0
    have h1' : |h| < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
    have h2' : |h| < ε := lt_of_lt_of_le h1 (min_le_right _ _)
    show |(x4sin (0 + h) - x4sin 0) / h - x4sin' 0| < ε
    simp only [x4sin, x4sin', zero_add, hh, if_false, if_true, sub_zero]
    rw [show h ^ 4 * sin ((h ^ 2)⁻¹) / h = h ^ 3 * sin ((h ^ 2)⁻¹) by field_simp <;> ring, abs_mul, abs_pow]
    have hs := abs_sin_le_one ((h ^ 2)⁻¹)
    have h3 : |h| ^ 3 ≤ |h| := pow_le_of_le_one (abs_nonneg h) h1'.le (by norm_num)
    calc |h| ^ 3 * |sin ((h ^ 2)⁻¹)| ≤ |h| ^ 3 * 1 := by gcongr
      _ < ε := by linarith
  · have hd := ((hasDerivAt_pow 4 x).mul (hasDerivAt_invSq hx).sin)
    refine local_off_zero hx (g := fun y => y ^ 4 * sin ((y ^ 2)⁻¹))
      (fun y hy => by simp [x4sin, hy]) (hd.congr_deriv ?_)
    simp only [x4sin', hx, if_false]
    field_simp
    ring

theorem x4sin'_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAtPoint x4sin' x (x4sinM x) := by
  have hu := hasDerivAt_invSq hx
  have hd := (((hasDerivAt_pow 3 x).const_mul 4).mul hu.sin).sub (((hasDerivAt_id' x).const_mul 2).mul hu.cos)
  refine local_off_zero hx (g := fun y => 4 * y ^ 3 * sin ((y ^ 2)⁻¹) - 2 * y * cos ((y ^ 2)⁻¹))
    (fun y hy => by simp [x4sin', hy]) (hd.congr_deriv ?_)
  simp only [x4sinM, hx, if_false]
  field_simp
  ring

/-- The difference quotient of `f'` at `0`: `(f'(h) - f'(0))/h = 4h² sin(1/h²) - 2cos(1/h²)`. -/
theorem x4sin'_quot {h : ℝ} (hh : h ≠ 0) :
    (x4sin' (0 + h) - x4sin' 0) / h = 4 * h ^ 2 * sin ((h ^ 2)⁻¹) - 2 * cos ((h ^ 2)⁻¹) := by
  simp only [x4sin', zero_add, hh, if_false, if_true, sub_zero]
  field_simp <;> ring

/-- Points `h = 1/√v` with `0 < h < δ` and `1/h² = v`, for `v = 2kπ` or `v = (2k+1)π`. -/
theorem small_points {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ v : ℝ, (v = 2 * k * π ∨ v = (2 * k + 1) * π) →
      0 < (√v)⁻¹ ∧ (√v)⁻¹ < δ ∧ (((√v)⁻¹) ^ 2)⁻¹ = v := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ ^ 2)
  refine ⟨k, fun v hv => ?_⟩
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hvk : (k : ℝ) ≤ v := by
    rcases hv with rfl | rfl <;> nlinarith [pi_gt_three]
  have hv0 : 0 < v := lt_of_lt_of_le hk0 hvk
  have hs : 0 < √v := Real.sqrt_pos.mpr hv0
  refine ⟨inv_pos.mpr hs, ?_, by rw [inv_pow, Real.sq_sqrt hv0.le, inv_inv]⟩
  rw [inv_lt_comm₀ hs hδ]
  have h1 : 1 / δ ^ 2 < v := lt_of_lt_of_le hk hvk
  rw [show δ⁻¹ = √((1 / δ) ^ 2) by rw [Real.sqrt_sq (by positivity), one_div]]
  exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_pow, one_pow]; exact h1)

/-- Problem 21(a): `f(x) = x⁴ sin(1/x²)` equals `0` up to order 2 at `0`, `f` is differentiable
everywhere, but `f''(0)` does not exist (for any choice of derivative function). -/
theorem problem21_a :
    EqualUpTo x4sin (fun _ => 0) 2 0 ∧ (∀ x, HasDerivAtPoint x4sin x (x4sin' x)) ∧
      ∀ g : ℝ → ℝ, (∀ x, HasDerivAtPoint x4sin x (g x)) → ¬ DifferentiableAtPoint g 0 := by
  refine ⟨equalUpTo_of_bound (C := 1) one_pos fun x hx => ?_, x4sin_deriv, fun g hg ⟨d, hd⟩ => ?_⟩
  · rw [sub_zero] at hx ⊢
    by_cases h0 : x = 0
    · simp [x4sin, h0]
    · simp only [x4sin, h0, if_false, sub_zero, abs_mul, abs_pow]
      have := abs_sin_le_one ((x ^ 2)⁻¹)
      have h4 : |x| ^ 4 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx.le (by norm_num)
      calc |x| ^ 4 * |sin ((x ^ 2)⁻¹)| ≤ |x| ^ 4 * 1 := by gcongr
        _ ≤ 1 * |x| ^ (2 + 1) := by rw [mul_one, one_mul]; exact h4
  · have hgf : g = x4sin' := funext fun x => deriv_unique (hg x) (x4sin_deriv x)
    subst hgf
    obtain ⟨δ, hδ, hh⟩ := hd 1 one_pos
    obtain ⟨k, hk⟩ := small_points hδ
    have val : ∀ v, (v = 2 * k * π ∨ v = (2 * k + 1) * π) →
        |4 * (√v)⁻¹ ^ 2 * sin v - 2 * cos v - d| < 1 := by
      intro v hv
      obtain ⟨hp, hlt, hinv⟩ := hk v hv
      have := hh (√v)⁻¹ (by rw [sub_zero, abs_of_pos hp]; exact hp) (by rw [sub_zero, abs_of_pos hp]; exact hlt)
      beta_reduce at this
      rw [x4sin'_quot hp.ne', hinv] at this
      exact this
    have v1 := val (2 * k * π) (Or.inl rfl)
    have v2 := val ((2 * k + 1) * π) (Or.inr rfl)
    have s1 : sin (2 * k * π) = 0 := by
      rw [show (2 * k * π : ℝ) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi _
    have c1 : cos (2 * k * π) = 1 := by
      rw [show (2 * k * π : ℝ) = (k : ℝ) * (2 * π) by ring]; exact cos_nat_mul_two_pi _
    have s2 : sin ((2 * k + 1) * π) = 0 := by
      rw [show ((2 * k + 1) * π : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi _
    have c2 : cos ((2 * k + 1) * π) = -1 := by
      rw [show ((2 * k + 1) * π : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * π by push_cast; ring, cos_nat_mul_pi,
        pow_succ, pow_mul]; simp
    rw [s1, c1] at v1
    rw [s2, c2] at v2
    have a1 := abs_lt.mp v1
    have a2 := abs_lt.mp v2
    linarith [a1.1, a1.2, a2.1, a2.2]

/-- Problem 21(a), continued: `(∗)` holds at every `a`, with `m(a) = f''(a)` for `a ≠ 0` and
`m(0) = 0`, and `m` is not continuous (at `0`). -/
theorem problem21_a_star :
    (∀ a, Star x4sin x4sin' x4sinM a) ∧ x4sinM 0 = 0 ∧
      (∀ a, a ≠ 0 → HasDerivAtPoint x4sin' a (x4sinM a)) ∧ ¬ ContinuousAtPoint x4sinM 0 := by
  refine ⟨fun a => ?_, by simp [x4sinM], fun a ha => x4sin'_deriv ha, fun hc => ?_⟩
  · by_cases ha : a = 0
    · subst ha
      intro ε hε
      refine ⟨min 1 ε, by positivity, fun x h0 h1 => ?_⟩
      rw [sub_zero] at h0 h1
      have hx : x ≠ 0 := abs_pos.mp h0
      have h1' : |x| < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
      have h2' : |x| < ε := lt_of_lt_of_le h1 (min_le_right _ _)
      show |(x4sin x - x4sin 0 - x4sin' 0 * (x - 0) - x4sinM 0 / 2 * (x - 0) ^ 2) / (x - 0) ^ 2 - 0| < ε
      simp only [x4sin, x4sin', x4sinM, hx, if_false, if_true, sub_zero, zero_mul, zero_div]
      rw [show x ^ 4 * sin ((x ^ 2)⁻¹) / x ^ 2 = x ^ 2 * sin ((x ^ 2)⁻¹) by field_simp <;> ring,
        abs_mul, abs_pow]
      have hs := abs_sin_le_one ((x ^ 2)⁻¹)
      have h3 : |x| ^ 2 ≤ |x| := pow_le_of_le_one (abs_nonneg x) h1'.le (by norm_num)
      calc |x| ^ 2 * |sin ((x ^ 2)⁻¹)| ≤ |x| ^ 2 * 1 := by gcongr
        _ < ε := by linarith
    · exact star_of_deriv2 one_pos (fun x _ => x4sin_deriv x) (x4sin'_deriv ha)
  · obtain ⟨δ, hδ, hh⟩ := hc 1 one_pos
    obtain ⟨k, hk⟩ := small_points hδ
    obtain ⟨hp, hlt, hinv⟩ := hk (2 * k * π) (Or.inl rfl)
    have := hh (√(2 * k * π))⁻¹ (by rw [sub_zero, abs_of_pos hp]; exact hlt)
    have s1 : sin (2 * k * π) = 0 := by
      rw [show (2 * k * π : ℝ) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi _
    have c1 : cos (2 * k * π) = 1 := by
      rw [show (2 * k * π : ℝ) = (k : ℝ) * (2 * π) by ring]; exact cos_nat_mul_two_pi _
    simp only [x4sinM, hp.ne', if_false, if_true, hinv, s1, c1, sub_zero] at this
    norm_num at this

/-- Problem 21(b): if `f` is differentiable and `(∗)` holds for all `a` with `m = 0`, then
`f''(a) = 0` for all `a` (by Problem 20, `f` is linear). -/
theorem problem21_b' {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hs : ∀ a, Star f f' (fun _ => 0) a) : ∀ a, HasDerivAtPoint f' a 0 := by
  intro a
  have hS : ∀ x, SchwarzD f x 0 := fun x => schwarz_of_star (hs x)
  obtain ⟨c1, c0, hlin⟩ := problem20_b (show a - 1 < a + 1 by linarith)
    (fun x _ => Chapter09.theorem1 ⟨_, hd x⟩) (fun x _ => hS x)
  have hf' : ∀ x, |x - a| < 1 → f' x = c1 := by
    intro x hx
    have hx' := abs_lt.mp hx
    have hlinD : HasDerivAtPoint (fun y => c1 * y + c0) x c1 :=
      Bridge.of_hasDerivAt ((((hasDerivAt_id' x).const_mul c1).add_const c0).congr_deriv (by ring))
    have hr : 0 < min (x - (a - 1)) (a + 1 - x) := lt_min (by linarith) (by linarith)
    have h2 : HasDerivAtPoint f x c1 := problem21_b hr (fun y hy => by
      have := abs_lt.mp hy
      have h1 := min_le_left (x - (a - 1)) (a + 1 - x)
      have h2 := min_le_right (x - (a - 1)) (a + 1 - x)
      exact (hlin y ⟨by linarith, by linarith⟩).symm) hlinD
    exact deriv_unique (hd x) h2
  exact problem21_b (f := fun _ => c1) one_pos (fun x hx => (hf' x hx).symm) (hasDeriv_const c1 a)

/-- Problem 21(c): if `(∗)` holds for all `a` and `m` is continuous, then `f''(a)` exists and
equals `m(a)` for all `a`. -/
theorem problem21_c {f f' m : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hs : ∀ a, Star f f' m a) (hm : ∀ x, ContinuousAtPoint m x) : ∀ a, HasDerivAtPoint f' a (m a) := by
  -- `G'' = m` with `G(x) = ∫₀ˣ ∫₀ᵗ m`
  set G1 := fun x => integral m 0 x
  have hG1 : ∀ x, HasDerivAtPoint G1 x (m x) := fun x => ftc_global hm 0 x
  set G := fun x => integral G1 0 x
  have hG : ∀ x, HasDerivAtPoint G x (G1 x) :=
    fun x => ftc_global (fun y => Chapter09.theorem1 ⟨_, hG1 y⟩) 0 x
  have hsG : ∀ a, Star G G1 m a := fun a => star_of_deriv2 one_pos (fun x _ => hG x) (hG1 a)
  -- `H = f - G` satisfies `(∗)` with `m = 0`
  have hH : ∀ x, HasDerivAtPoint (fun y => f y - G y) x (f' x - G1 x) :=
    fun x => Chapter10.sub_deriv (hd x) (hG x)
  have hsH : ∀ a, Star (fun y => f y - G y) (fun y => f' y - G1 y) (fun _ => 0) a := by
    intro a
    have := Chapter05.theorem2_add (hs a) (Chapter05.theorem2_mul (Chapter05.const_approaches (-1) a) (hsG a))
    rw [mul_zero, add_zero] at this
    refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => ?_) this
    beta_reduce
    ring
  have h0 := problem21_b' hH hsH
  intro a
  have := Chapter10.theorem3 (h0 a) (hG1 a)
  rw [zero_add] at this
  exact problem21_b (f := fun y => f' y - G1 y + G1 y) one_pos (fun x _ => by ring) this

end Chapter20
end Spivak
