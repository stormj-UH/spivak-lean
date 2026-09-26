/-
# Spivak, *Calculus*, Chapter 14: audit additions

Statements added after checking the Chapter 14 problems against the printed book:

* Problem 1(iii)–(v) were formalized only for a generic continuous integrand; here they are
  stated for the book's integrand `1/(1 + t² + sin² t)` (with the book's limits `15`, `8`),
  and 1(v) for all `a, b`: `problem1_iii'`, `problem1_iv'`, `problem1_v'`.
* Problem 6(ii): no `g` works for *all* `x` (`Chapter14ProblemsB.problem6_ii`), and none with
  `t g(t)` integrable near `0`; but for `x > 0` the expected answer
  `g(t) = 1/t + 1/(2t√t)` works with the integral read as an improper integral at `0`
  (Problem 28): `problem6_ii_improper`.
* Problem 15(a) assumes only that `f` is periodic and *integrable on `[0, a]`*;
  `Chapter14Problems.problem15_a` assumed `f` continuous.  General form: `problem15_a_int`.
* Problem 23(a),(b) are about `y` satisfying the equation *on some interval*;
  `Chapter14Problems.problem23` is stated on all of `ℝ`.  Interval form: `problem23_interval`.
-/
import SpivakCalculus.Chapter14ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter14

open Set Chapter05 Chapter06 Chapter09 Chapter13 Filter Topology

/-- The integrand `1/(1 + t² + sin² t)` of Problem 1(iii)–(v). -/
noncomputable def integrand1 (t : ℝ) : ℝ := 1 / (1 + t ^ 2 + Real.sin t ^ 2)

theorem cont_integrand1 : Cont integrand1 := fun t => Bridge.of_continuousAt
  (continuousAt_const.div (by fun_prop) (by positivity))

/-- Problem 1(iii): `d/dx ∫₁₅ˣ (∫₈ʸ 1/(1 + t² + sin² t) dt) dy = ∫₈ˣ 1/(1 + t² + sin² t) dt`. -/
theorem problem1_iii' (x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun y => integral (fun t => 1 / (1 + t ^ 2 +
      Real.sin t ^ 2)) 8 y) 15 x) x (integral (fun t => 1 / (1 + t ^ 2 + Real.sin t ^ 2)) 8 x) :=
  problem1_iii cont_integrand1 15 8 x

/-- Problem 1(iv): `d/dx ∫ₓᵇ 1/(1 + t² + sin² t) dt = −1/(1 + x² + sin² x)`. -/
theorem problem1_iv' (b x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun t => 1 / (1 + t ^ 2 + Real.sin t ^ 2)) x b) x
      (-(1 / (1 + x ^ 2 + Real.sin x ^ 2))) :=
  problem1_iv cont_integrand1 b x

/-- Problem 1(v): `d/dx ∫ₐᵇ x/(1 + t² + sin² t) dt = ∫ₐᵇ 1/(1 + t² + sin² t) dt`
(for all `a`, `b`). -/
theorem problem1_v' (a b x : ℝ) :
    HasDerivAtPoint (fun x => integral (fun t => x / (1 + t ^ 2 + Real.sin t ^ 2)) a b) x
      (integral (fun t => 1 / (1 + t ^ 2 + Real.sin t ^ 2)) a b) := by
  have e : (fun x => integral (fun t => x / (1 + t ^ 2 + Real.sin t ^ 2)) a b) =
      fun x => integral integrand1 a b * x := by
    funext y
    have : (fun t => y / (1 + t ^ 2 + Real.sin t ^ 2)) = fun t => y * integrand1 t := by
      funext t; simp only [integrand1]; ring
    rw [this, integral_mul_all cont_integrand1 y a b, mul_comm]
  rw [e]
  have := hasDeriv_linear (integral integrand1 a b) 0 x
  simp only [add_zero] at this
  exact this

/-- Problem 6(ii), the intended answer as an improper integral: for `x > 0` and
`g(t) = 1/t + 1/(2t√t)`, `t g(t) = 1 + 1/(2√t)` is unbounded near `0`, but
`lim_{ε→0⁺} ∫_ε^{x²} t g(t) dt = x + x²`. -/
theorem problem6_ii_improper {x : ℝ} (hx : 0 < x) :
    ImpLeft (fun t => t * (1 / t + 1 / (2 * t * Real.sqrt t))) 0 (x ^ 2) (x + x ^ 2) := by
  have hx2 : 0 < x ^ 2 := by positivity
  -- on `(0, ∞)` the integrand is `1 + 1/(2√t)`, with antiderivative `t + √t`
  have hagree : ∀ t, 0 < t → t * (1 / t + 1 / (2 * t * Real.sqrt t)) = 1 + 1 / (2 * Real.sqrt t) :=
    fun t ht => by
      have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      field_simp
  have hcont : ∀ t, 0 < t → ContinuousAtPoint (fun t => 1 + 1 / (2 * Real.sqrt t)) t :=
    fun t ht => Bridge.of_continuousAt (continuousAt_const.add (continuousAt_const.div
      (by fun_prop) (by have := Real.sqrt_pos.mpr ht; positivity)))
  have hderiv : ∀ t, 0 < t →
      HasDerivAtPoint (fun t => t + Real.sqrt t) t (1 + 1 / (2 * Real.sqrt t)) := fun t ht =>
    Bridge.of_hasDerivAt (((hasDerivAt_id t).add (Real.hasDerivAt_sqrt ht.ne')).congr_deriv
      (by simp))
  have hval : ∀ ε, 0 < ε → ε < x ^ 2 →
      Integrable (fun t => t * (1 / t + 1 / (2 * t * Real.sqrt t))) ε (x ^ 2) ∧
      integral (fun t => t * (1 / t + 1 / (2 * t * Real.sqrt t))) ε (x ^ 2) =
        (x ^ 2 + x) - (ε + Real.sqrt ε) := by
    intro ε hε hεx
    have hag : ∀ t ∈ Icc ε (x ^ 2), (fun t => t * (1 / t + 1 / (2 * t * Real.sqrt t))) t =
        (fun t => 1 + 1 / (2 * Real.sqrt t)) t := fun t ht => hagree t (hε.trans_le ht.1)
    have hI : Integrable (fun t => 1 + 1 / (2 * Real.sqrt t)) ε (x ^ 2) :=
      Chapter13.theorem3 hεx (fun t ht => hcont t (hε.trans_le ht.1))
    refine ⟨integrable_congr_Icc hag hI, ?_⟩
    rw [Chapter14.integral_congr_Icc hεx hag, corollary hεx (fun t ht => hcont t (hε.trans_le ht.1))
      (fun t ht => hderiv t (hε.trans_le ht.1)), Real.sqrt_sq hx.le]
  refine ⟨fun ε hε hεx => (hval ε hε hεx).1, ?_⟩
  refine above_congr (δ := x ^ 2) hx2 (g := fun ε => (x ^ 2 + x) - (ε + Real.sqrt ε))
    (fun ε hε hεx => (hval ε (by linarith) (by linarith)).2) ?_
  have := above_of_contAt (g := fun ε => (x ^ 2 + x) - (ε + Real.sqrt ε)) (a := 0) (by fun_prop)
  have e : (x ^ 2 + x) - (0 + Real.sqrt 0) = x + x ^ 2 := by simp; ring
  rwa [e] at this

/-- Iterated periodicity: `f(x + n a) = f(x)` for every integer `n`. -/
theorem periodic_int {f : ℝ → ℝ} {a : ℝ} (hper : ∀ x, f (x + a) = f x) (n : ℤ) (x : ℝ) :
    f (x + n * a) = f x := by
  have hnat : ∀ (k : ℕ) (x : ℝ), f (x + k * a) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show x + ((k + 1 : ℕ) : ℝ) * a = (x + k * a) + a by push_cast; ring, hper, ih]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · push_cast; exact hnat k x
  · have := hnat k (x + -(k : ℝ) * a)
    rw [show x + -(k : ℝ) * a + k * a = x by ring] at this
    push_cast; exact this.symm

/-- Shifting an integral by a period. -/
theorem shift_period {f : ℝ → ℝ} {s p q : ℝ} (hper : ∀ x, f (x + s) = f x) (hpq : p < q)
    (hf : Integrable f p q) :
    Integrable f (p + s) (q + s) ∧ integral f (p + s) (q + s) = integral f p q := by
  have e : (fun t => f (1 * t + s)) = f := funext fun t => by rw [one_mul, hper]
  have h := integral_affine (α := 1) (β := s) one_pos hpq (by rw [e]; exact hf)
  rw [e, one_mul, one_mul, one_mul] at h
  exact h

/-- Problem 15(a), as stated: if `f` has period `a > 0` and is integrable on `[0, a]`, then it
is integrable on `[b, b + a]` and `∫_b^{b+a} f = ∫₀ᵃ f`, for every `b`. -/
theorem problem15_a_int {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hper : ∀ x, f (x + a) = f x)
    (hf : Integrable f 0 a) (b : ℝ) :
    Integrable f b (b + a) ∧ integral f b (b + a) = integral f 0 a := by
  set n := ⌊b / a⌋ with hn
  set c := b - n * a with hc
  have hn1 : (n : ℝ) ≤ b / a := Int.floor_le _
  have hn2 : b / a < n + 1 := Int.lt_floor_add_one _
  have hc0 : 0 ≤ c := by
    have := (le_div_iff₀ ha).mp hn1; simp only [hc]; linarith
  have hca : c < a := by
    have := (div_lt_iff₀ ha).mp hn2; simp only [hc]; linarith
  -- first `∫_c^{c+a} f = ∫₀ᵃ f`
  have hmain : Integrable f c (c + a) ∧ integral f c (c + a) = integral f 0 a := by
    rcases hc0.lt_or_eq with hc0 | hc0
    · have hr := theorem4_restrict hc0 hca hf
      have hs := shift_period hper hc0 hr.1
      rw [zero_add, add_comm c a] at hs
      have hcomb := theorem4_combine hca (by linarith) hr.2.1 hs.1
      have hsp := And.intro hcomb (theorem4_restrict hca (by linarith) hcomb).2.2
      refine ⟨by rw [add_comm]; exact hsp.1, ?_⟩
      rw [add_comm c a, hsp.2, hs.2, hr.2.2]; ring
    · rw [← hc0, zero_add]; exact ⟨hf, rfl⟩
  -- then shift by `n a`
  have hs := shift_period (s := n * a) (fun x => periodic_int hper n x) (by linarith) hmain.1
  have e1 : c + n * a = b := by simp only [hc]; ring
  have e2 : c + a + n * a = b + a := by simp only [hc]; ring
  rw [e1, e2] at hs
  exact ⟨hs.1, hs.2.trans hmain.2⟩

/-- Problem 23(a),(b) on an interval: if `G' = g` and `F' = f` and `y` is differentiable on
`(p, q)`, then `g(y(x)) y'(x) = f(x)` for all `x ∈ (p, q)` iff `G(y(x)) = F(x) + c` on `(p, q)`
for some constant `c`. -/
theorem problem23_interval {g G f F y y' : ℝ → ℝ} {p q : ℝ}
    (hG : ∀ t, HasDerivAtPoint G t (g t)) (hF : ∀ t, HasDerivAtPoint F t (f t))
    (hy : ∀ x ∈ Ioo p q, HasDerivAtPoint y x (y' x)) :
    (∀ x ∈ Ioo p q, g (y x) * y' x = f x) ↔ ∃ c, ∀ x ∈ Ioo p q, G (y x) = F x + c := by
  have hGy : ∀ x ∈ Ioo p q, HasDerivAtPoint (fun x => G (y x)) x (g (y x) * y' x) :=
    fun x hx => Bridge.of_hasDerivAt ((Bridge.to_hasDerivAt (hG (y x))).comp x
      (Bridge.to_hasDerivAt (hy x hx)))
  constructor
  · intro hode
    rcases (Ioo p q).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => by simp [he] at hx⟩
    refine ⟨G (y x₀) - F x₀, fun x hx => ?_⟩
    have := same_deriv_on (g := fun x => G (y x)) (h := F) (d := f) ordConnected_Ioo
      (fun t ht => by rw [← hode t ht]; exact hGy t ht) (fun t _ => hF t) hx hx₀
    linarith
  · rintro ⟨c, hc⟩ x hx
    have hGd : HasDerivAtPoint (fun x => G (y x)) x (f x) :=
      deriv_of_eq_on hx hc (by simpa using Chapter10.theorem3 (hF x) (hasDeriv_const c x))
    exact (Bridge.to_hasDerivAt (hGy x hx)).unique (Bridge.to_hasDerivAt hGd)

end Chapter14
end Spivak
