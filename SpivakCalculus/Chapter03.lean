/-
# Spivak, *Calculus*, Chapter 3: Functions

A function in Spivak's sense is a rule assigning a number to each number in its
domain.  In Lean a total `f : ℝ → ℝ` together with a domain set is the faithful
rendering; for most of the chapter the domain is all of `ℝ`.
-/
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Spivak
namespace Chapter03

/-! ## Operations on functions (page 45) -/

theorem add_apply (f g : ℝ → ℝ) (x : ℝ) : (f + g) x = f x + g x := rfl
theorem mul_apply (f g : ℝ → ℝ) (x : ℝ) : (f * g) x = f x * g x := rfl
theorem comp_apply (f g : ℝ → ℝ) (x : ℝ) : (f ∘ g) x = f (g x) := rfl

/-- Composition is associative. -/
theorem comp_assoc (f g h : ℝ → ℝ) : (f ∘ g) ∘ h = f ∘ (g ∘ h) := rfl

/-- Composition is *not* commutative. -/
theorem comp_not_comm : ∃ f g : ℝ → ℝ, f ∘ g ≠ g ∘ f := by
  refine ⟨fun x => x ^ 2, fun x => x + 1, fun hc => ?_⟩
  have h := congrFun hc 1
  norm_num [Function.comp_def] at h

/-! ## Problem 1: computing values -/

theorem problem1_i (f : ℝ → ℝ) (hf : ∀ x, f x = 1 / (1 + x)) (x : ℝ) (hx : x ≠ -1)
    (hfx : f x ≠ -1) : f (f x) = (1 + x) / (2 + x) := by
  have h1 : (1 : ℝ) + x ≠ 0 := fun hc => hx (by linarith)
  rw [hf, hf]
  rw [hf] at hfx
  have h2 : (2 : ℝ) + x ≠ 0 := by
    intro hc
    apply hfx
    field_simp
    linarith
  field_simp
  ring_nf
  field_simp
  ring

theorem problem1_ii (f : ℝ → ℝ) (hf : ∀ x, f x = 1 / (1 + x)) (c x : ℝ)
    (hc : 1 + c * x ≠ 0) : f (c * x) = 1 / (1 + c * x) := hf _

/-! ## The identity function, and composition failing to commute badly -/

theorem comp_id_id (f : ℝ → ℝ) : f ∘ id = f ∧ id ∘ f = f := ⟨rfl, rfl⟩

theorem comp_zero_not_comm : ∃ f g : ℝ → ℝ, (∀ x, f (g x) = 0) ∧ ¬ (∀ x, g (f x) = 0) := by
  refine ⟨fun _ => 0, fun x => x + 1, fun _ => rfl, fun hc => ?_⟩
  have h := hc 1
  norm_num at h

/-! ## Problems 12 and 13: even and odd functions -/

def IsEven (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x
def IsOdd (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

theorem even_add {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsEven g) : IsEven (f + g) :=
  fun x => by simp [hf x, hg x]

theorem odd_add {f g : ℝ → ℝ} (hf : IsOdd f) (hg : IsOdd g) : IsOdd (f + g) :=
  fun x => by simp [hf x, hg x]; ring

theorem even_mul_even {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsEven g) : IsEven (f * g) :=
  fun x => by simp [hf x, hg x]

theorem odd_mul_odd {f g : ℝ → ℝ} (hf : IsOdd f) (hg : IsOdd g) : IsEven (f * g) :=
  fun x => by simp [hf x, hg x]

theorem even_mul_odd {f g : ℝ → ℝ} (hf : IsEven f) (hg : IsOdd g) : IsOdd (f * g) :=
  fun x => by simp [hf x, hg x]

/-- Every function is uniquely the sum of an even and an odd function. -/
theorem exists_even_add_odd (f : ℝ → ℝ) :
    ∃ E O : ℝ → ℝ, IsEven E ∧ IsOdd O ∧ f = E + O := by
  refine ⟨fun x => (f x + f (-x)) / 2, fun x => (f x - f (-x)) / 2, ?_, ?_, ?_⟩
  · intro x; simp; ring
  · intro x; simp; ring
  · funext x; simp; ring

theorem even_add_odd_unique {E₁ O₁ E₂ O₂ : ℝ → ℝ} (hE₁ : IsEven E₁) (hO₁ : IsOdd O₁)
    (hE₂ : IsEven E₂) (hO₂ : IsOdd O₂) (h : E₁ + O₁ = E₂ + O₂) : E₁ = E₂ ∧ O₁ = O₂ := by
  have key : ∀ x, E₁ x = E₂ x := by
    intro x
    have h1 := congrFun h x
    have h2 := congrFun h (-x)
    simp only [Pi.add_apply, hE₁ x, hO₁ x, hE₂ x, hO₂ x] at h1 h2
    linarith
  refine ⟨funext key, funext fun x => ?_⟩
  have := congrFun h x
  simp only [Pi.add_apply, key x] at this
  linarith

/-- Problem 13(a), in Spivak's numbering. -/
theorem problem13_a (f : ℝ → ℝ) : ∃ E O : ℝ → ℝ, IsEven E ∧ IsOdd O ∧ f = E + O :=
  exists_even_add_odd f

/-- Problem 13(b). -/
theorem problem13_b {E₁ O₁ E₂ O₂ : ℝ → ℝ} (hE₁ : IsEven E₁) (hO₁ : IsOdd O₁)
    (hE₂ : IsEven E₂) (hO₂ : IsOdd O₂) (h : E₁ + O₁ = E₂ + O₂) : E₁ = E₂ ∧ O₁ = O₂ :=
  even_add_odd_unique hE₁ hO₁ hE₂ hO₂ h

/-! ## Problem 1, continued: `f(x) = 1/(1 + x)` -/

section Problem1

variable {f : ℝ → ℝ} (hf : ∀ x, f x = 1 / (1 + x))
include hf

theorem problem1_ii' {x : ℝ} (hx : x ≠ 0) (hx1 : x ≠ -1) : f (1 / x) = x / (x + 1) := by
  have : x + 1 ≠ 0 := fun h => hx1 (by linarith)
  rw [hf]; field_simp

theorem problem1_iii (c x : ℝ) : f (c * x) = 1 / (1 + c * x) := hf _

theorem problem1_iv (x y : ℝ) : f (x + y) = 1 / (1 + x + y) := by rw [hf, add_assoc]

theorem problem1_v {x y : ℝ} (hx : x ≠ -1) (hy : y ≠ -1) :
    f x + f y = (2 + x + y) / ((1 + x) * (1 + y)) := by
  have h1 : 1 + x ≠ 0 := fun h => hx (by linarith)
  have h2 : 1 + y ≠ 0 := fun h => hy (by linarith)
  rw [hf, hf]; field_simp; ring

/-- (vi): for *every* `c` there is an `x` with `f(cx) = f(x)` — namely `x = 0`. -/
theorem problem1_vi (c : ℝ) : ∃ x, x ≠ -1 ∧ c * x ≠ -1 ∧ f (c * x) = f x :=
  ⟨0, by norm_num, by norm_num, by simp⟩

/-- (vii): `f(cx) = f(x)` for two different `x` only when `c = 1`. -/
theorem problem1_vii (c : ℝ) :
    (∃ x y, x ≠ y ∧ x ≠ -1 ∧ y ≠ -1 ∧ c * x ≠ -1 ∧ c * y ≠ -1 ∧
      f (c * x) = f x ∧ f (c * y) = f y) ↔ c = 1 := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy, hcx, hcy, h1, h2⟩
    have key : ∀ t, t ≠ -1 → c * t ≠ -1 → f (c * t) = f t → c * t = t := by
      intro t ht hct h
      have a1 : 1 + t ≠ 0 := fun h' => ht (by linarith)
      have a2 : 1 + c * t ≠ 0 := fun h' => hct (by linarith)
      rw [hf, hf, div_eq_div_iff a2 a1] at h
      linarith
    have ex := key x hx hcx h1
    have ey := key y hy hcy h2
    by_contra hc
    have : x = 0 := by
      have : (c - 1) * x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)
    have : y = 0 := by
      have : (c - 1) * y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)
    exact hxy (by simp_all)
  · rintro rfl
    exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp, by simp⟩

end Problem1

/-! ## Problem 2: `g(x) = x²` and the indicator of the irrationals -/

open Classical in
/-- `h(x) = 0` for rational `x`, `1` for irrational `x`. -/
noncomputable def hIrr (x : ℝ) : ℝ := if Irrational x then 1 else 0

theorem problem2_i (y : ℝ) :
    hIrr y ≤ y ↔ (¬ Irrational y ∧ 0 ≤ y) ∨ (Irrational y ∧ 1 ≤ y) := by
  by_cases h : Irrational y <;> simp [hIrr, h]

theorem problem2_ii (y : ℝ) :
    hIrr y ≤ y ^ 2 ↔ ¬ Irrational y ∨ 1 ≤ |y| := by
  by_cases h : Irrational y
  · simp only [hIrr, h, if_true, not_true_eq_false, false_or]
    constructor
    · intro hy
      by_contra hlt; push_neg at hlt
      nlinarith [abs_nonneg y, sq_abs y]
    · intro hy; nlinarith [sq_abs y, abs_nonneg y]
  · simp [hIrr, h]; positivity

theorem problem2_iii (z : ℝ) : hIrr z ^ 2 - hIrr z = 0 := by
  by_cases h : Irrational z <;> simp [hIrr, h]

theorem problem2_iv (w : ℝ) : w ^ 2 ≤ w ↔ 0 ≤ w ∧ w ≤ 1 := by
  constructor
  · intro h; constructor <;> nlinarith [sq_nonneg w]
  · rintro ⟨h0, h1⟩; nlinarith

theorem problem2_v (ε : ℝ) : (ε ^ 2) ^ 2 = ε ^ 2 ↔ ε = -1 ∨ ε = 0 ∨ ε = 1 := by
  constructor
  · intro h
    have : ε ^ 2 * (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · right; left; exact pow_eq_zero_iff (by norm_num) |>.mp h2
      · right; right; linarith
    · left; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-! ## Problem 3: domains -/

theorem problem3_i : {x : ℝ | 0 ≤ 1 - x ^ 2} = Set.Icc (-1) 1 := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · intro h; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

theorem problem3_ii : {x : ℝ | 0 ≤ 1 - x ^ 2 ∧ 0 ≤ 1 - √(1 - x ^ 2)} = Set.Icc (-1) 1 := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h, -⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    have : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    linarith

theorem problem3_iii : {x : ℝ | x - 1 ≠ 0 ∧ x - 2 ≠ 0} = {x | x ≠ 1 ∧ x ≠ 2} := by
  ext x; simp [sub_ne_zero]

theorem problem3_iv : {x : ℝ | 0 ≤ 1 - x ^ 2 ∧ 0 ≤ x ^ 2 - 1} = {-1, 1} := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have : (x + 1) * (x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem problem3_v : {x : ℝ | 0 ≤ 1 - x ∧ 0 ≤ x - 2} = ∅ := by
  ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; linarith

/-! ## Problems 4 and 5: `S(x) = x²`, `P(x) = 2^x`, `s(x) = sin x` -/

section Problems4and5

/-- The three functions of Problems 4 and 5. -/
noncomputable def S (x : ℝ) : ℝ := x ^ 2
noncomputable def P (x : ℝ) : ℝ := (2:ℝ) ^ x
noncomputable def s (x : ℝ) : ℝ := Real.sin x

theorem problem4_i (y : ℝ) : (S ∘ P) y = (2:ℝ) ^ (2 * y) := by
  simp only [Function.comp, S, P]
  rw [mul_comm, Real.rpow_mul (by norm_num)]; norm_num

theorem problem4_ii (y : ℝ) : (S ∘ s) y = Real.sin y ^ 2 := rfl

theorem problem4_iii (t : ℝ) :
    (S ∘ P ∘ s) t + (s ∘ P) t = (2:ℝ) ^ (2 * Real.sin t) + Real.sin ((2:ℝ) ^ t) := by
  simp only [Function.comp, S, P, s]
  rw [mul_comm 2, Real.rpow_mul (by norm_num)]; norm_num

theorem problem4_iv (t : ℝ) : s (t ^ 3) = Real.sin (t ^ 3) := rfl

theorem problem5_i : (fun x => (2:ℝ) ^ Real.sin x) = P ∘ s := rfl
theorem problem5_ii : (fun x => Real.sin ((2:ℝ) ^ x)) = s ∘ P := rfl
theorem problem5_iii : (fun x => Real.sin (x ^ 2)) = s ∘ S := rfl
theorem problem5_iv : (fun x => Real.sin x ^ 2) = S ∘ s := rfl
theorem problem5_v : (fun t => (2:ℝ) ^ (2:ℝ) ^ t) = P ∘ P := rfl
theorem problem5_vi : (fun u => Real.sin ((2:ℝ) ^ u + (2:ℝ) ^ (u ^ 2))) = s ∘ (P + P ∘ S) := rfl
theorem problem5_vii :
    (fun y => Real.sin (Real.sin (Real.sin ((2:ℝ) ^ (2:ℝ) ^ (2:ℝ) ^ Real.sin y)))) =
      s ∘ s ∘ s ∘ P ∘ P ∘ P ∘ s := rfl
theorem problem5_viii :
    (fun a => (2:ℝ) ^ Real.sin a ^ 2 + Real.sin (a ^ 2) + (2:ℝ) ^ Real.sin (a ^ 2 + Real.sin a)) =
      P ∘ S ∘ s + s ∘ S + P ∘ s ∘ (S + s) := rfl

end Problems4and5

/-! ## Problem 6: Lagrange interpolation -/

section Problem6

open Polynomial

variable {n : ℕ} (x : Fin n → ℝ)

/-- (a) The polynomial `fᵢ = ∏_{j ≠ i} (X − xⱼ)/(xᵢ − xⱼ)`. -/
noncomputable def lagrangeBasis (i : Fin n) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, (X - C (x j)) * C (x i - x j)⁻¹

theorem problem6_a_degree (i : Fin n) : (lagrangeBasis x i).natDegree ≤ n - 1 := by
  unfold lagrangeBasis
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ j ∈ Finset.univ.erase i, ((X - C (x j)) * C (x i - x j)⁻¹).natDegree ≤ 1 := by
    intro j _
    refine (natDegree_mul_le).trans ?_
    simp
  refine (Finset.sum_le_sum this).trans ?_
  simp [Finset.card_erase_of_mem]

theorem problem6_a_eval (hx : Function.Injective x) (i k : Fin n) :
    (lagrangeBasis x i).eval (x k) = if k = i then 1 else 0 := by
  unfold lagrangeBasis
  rw [eval_prod]
  split_ifs with hki
  · subst hki
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hne : x k - x j ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)
    simp [hne]
  · refine Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩) ?_
    simp

/-- (b) The **Lagrange interpolation formula**: `∑ aᵢ fᵢ` has degree `≤ n − 1`
and takes the value `aₖ` at `xₖ`. -/
noncomputable def lagrangeInterp (a : Fin n → ℝ) : ℝ[X] := ∑ i, C (a i) * lagrangeBasis x i

theorem problem6_b (hx : Function.Injective x) (a : Fin n → ℝ) :
    (lagrangeInterp x a).natDegree ≤ n - 1 ∧ ∀ k, (lagrangeInterp x a).eval (x k) = a k := by
  constructor
  · unfold lagrangeInterp
    refine (natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_))
    exact (natDegree_C_mul_le _ _).trans (problem6_a_degree x i)
  · intro k
    simp only [lagrangeInterp, eval_finset_sum, eval_mul, eval_C, problem6_a_eval x hx]
    simp

end Problem6

/-! ## Problem 7: division by `x − a`, and roots -/

section Problem7

open Polynomial

/-- (a) `f(x) = (x − a)g(x) + b`, with `b = f(a)`. -/
theorem problem7_a (f : ℝ[X]) (a : ℝ) : ∃ g : ℝ[X], ∃ b : ℝ, f = (X - C a) * g + C b :=
  ⟨f /ₘ (X - C a), f.eval a, by
    have := modByMonic_add_div f (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval, add_comm] at this
    exact this.symm⟩

/-- (b) If `f(a) = 0` then `x − a` divides `f`. -/
theorem problem7_b (f : ℝ[X]) (a : ℝ) (h : f.eval a = 0) : ∃ g : ℝ[X], f = (X - C a) * g := by
  obtain ⟨g, b, hfg⟩ := problem7_a f a
  have hb : b = 0 := by
    have := congrArg (eval a) hfg
    simp [h] at this; linarith
  exact ⟨g, by rw [hfg, hb, C_0, add_zero]⟩

/-- (c) A nonzero polynomial of degree `n` has at most `n` roots. -/
theorem problem7_c (f : ℝ[X]) (hf : f ≠ 0) (S : Finset ℝ) (hS : ∀ a ∈ S, f.eval a = 0) :
    S.card ≤ f.natDegree := by
  refine Polynomial.card_le_degree_of_subset_roots (fun a ha => ?_)
  rw [mem_roots hf, IsRoot]
  exact hS a ha

/-- (d) For each `n`, `∏_{i<n} (x − i)` has degree `n` and `n` roots. -/
theorem problem7_d_roots (n : ℕ) :
    (∏ i ∈ Finset.range n, (X - C (i:ℝ))).natDegree = n ∧
      ∀ i < n, (∏ i ∈ Finset.range n, (X - C (i:ℝ))).eval (i:ℝ) = 0 := by
  constructor
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · intro i hi
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp)

/-- For even `n`, `xⁿ + 1` has degree `n` and no roots. -/
theorem problem7_d_even {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    (X ^ n + 1 : ℝ[X]).natDegree = n ∧ ∀ a : ℝ, (X ^ n + 1 : ℝ[X]).eval a ≠ 0 := by
  constructor
  · rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [Nat.pos_of_ne_zero hn0]
  · intro a
    simp only [eval_add, eval_pow, eval_X, eval_one]
    have := hn.pow_nonneg a
    linarith

/-- For odd `n`, `xⁿ` has degree `n` and the single root `0`. -/
theorem problem7_d_odd {n : ℕ} (hn : Odd n) :
    (X ^ n : ℝ[X]).natDegree = n ∧ ∀ a : ℝ, (X ^ n : ℝ[X]).eval a = 0 ↔ a = 0 := by
  refine ⟨by simp, fun a => ?_⟩
  simp only [eval_pow, eval_X]
  exact pow_eq_zero_iff (Nat.pos_of_ne_zero hn.pos.ne').ne'

end Problem7

/-! ## Problem 8: `f(f(x)) = x` for `f(x) = (ax + b)/(cx + d)` -/

/-- The composite, computed. -/
theorem problem8_comp {a b c d x : ℝ} (hx : c * x + d ≠ 0) :
    a * ((a * x + b) / (c * x + d)) + b = ((a ^ 2 + b * c) * x + b * (a + d)) / (c * x + d) ∧
      c * ((a * x + b) / (c * x + d)) + d = (c * (a + d) * x + (b * c + d ^ 2)) / (c * x + d) :=
  ⟨by rw [eq_div_iff hx, add_mul, mul_assoc, div_mul_cancel₀ _ hx]; ring,
    by rw [eq_div_iff hx, add_mul, mul_assoc, div_mul_cancel₀ _ hx]; ring⟩

/-- `f ∘ f = I` when `a + d = 0`, and in the trivial case `f = I`. -/
theorem problem8 {a b c d x : ℝ} (had : a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d))
    (hx : c * x + d ≠ 0) (hfx : c * ((a * x + b) / (c * x + d)) + d ≠ 0) :
    (a * ((a * x + b) / (c * x + d)) + b) / (c * ((a * x + b) / (c * x + d)) + d) = x := by
  obtain ⟨e1, e2⟩ := problem8_comp (a := a) (b := b) hx
  rw [e2] at hfx
  have hden : c * (a + d) * x + (b * c + d ^ 2) ≠ 0 := (div_ne_zero_iff.mp hfx).1
  rw [e1, e2, div_div_div_cancel_right₀ hx, div_eq_iff hden]
  rcases had with h | ⟨rfl, rfl, rfl⟩
  · have : d = -a := by linarith
    subst this; ring
  · ring

/-! ## Problem 9: characteristic functions -/

open Classical in
/-- The characteristic function `C_A`. -/
noncomputable def charFun (A : Set ℝ) (x : ℝ) : ℝ := if x ∈ A then 1 else 0

theorem problem9_a (A B : Set ℝ) :
    charFun (A ∩ B) = charFun A * charFun B ∧
      charFun (A ∪ B) = charFun A + charFun B - charFun A * charFun B ∧
      charFun Aᶜ = 1 - charFun A := by
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩ <;>
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [charFun, hA, hB]

theorem problem9_b (f : ℝ → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) : ∃ A, f = charFun A :=
  ⟨{x | f x = 1}, funext fun x => by
    rcases hf x with h | h <;> simp [charFun, h]⟩

theorem problem9_c (f : ℝ → ℝ) : f = f ^ 2 ↔ ∃ A, f = charFun A := by
  constructor
  · intro h
    refine problem9_b f (fun x => ?_)
    have := congrFun h x
    simp only [Pi.pow_apply] at this
    have : f x * (f x - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact h1
    · right; linarith
  · rintro ⟨A, rfl⟩
    funext x
    by_cases hA : x ∈ A <;> simp [charFun, hA]

/-! ## Problem 10: solving equations in functions -/

theorem problem10_a (f : ℝ → ℝ) : (∃ g : ℝ → ℝ, f = g ^ 2) ↔ ∀ x, 0 ≤ f x := by
  constructor
  · rintro ⟨g, rfl⟩ x; exact sq_nonneg _
  · intro h
    exact ⟨fun x => √(f x), funext fun x => by simp [Real.sq_sqrt (h x)]⟩

/-- (b) With `1/g` defined everywhere (so `g` never vanishes). -/
theorem problem10_b (f : ℝ → ℝ) :
    (∃ g : ℝ → ℝ, (∀ x, g x ≠ 0) ∧ f = fun x => 1 / g x) ↔ ∀ x, f x ≠ 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩ x; simpa using hg x
  · intro h
    exact ⟨fun x => 1 / f x, fun x => by simpa using h x, funext fun x => by simp⟩

/-- (c) `x(t)² + b(t)x(t) + c(t) = 0` is solvable iff `b² ≥ 4c` everywhere. -/
theorem problem10_c (b c : ℝ → ℝ) :
    (∃ x : ℝ → ℝ, ∀ t, x t ^ 2 + b t * x t + c t = 0) ↔ ∀ t, 4 * c t ≤ b t ^ 2 := by
  constructor
  · rintro ⟨x, hx⟩ t
    nlinarith [hx t, sq_nonneg (2 * x t + b t)]
  · intro h
    refine ⟨fun t => (-b t + √(b t ^ 2 - 4 * c t)) / 2, fun t => ?_⟩
    have := Real.sq_sqrt (show 0 ≤ b t ^ 2 - 4 * c t by linarith [h t])
    simp only
    nlinarith

/-- (d) `a(t)x(t) + b(t) = 0` is solvable iff `b` vanishes wherever `a` does;
the solution is unique iff `a` never vanishes. -/
theorem problem10_d (a b : ℝ → ℝ) :
    ((∃ x : ℝ → ℝ, ∀ t, a t * x t + b t = 0) ↔ ∀ t, a t = 0 → b t = 0) ∧
      ((∀ t, a t ≠ 0) → ∀ x y : ℝ → ℝ, (∀ t, a t * x t + b t = 0) →
        (∀ t, a t * y t + b t = 0) → x = y) ∧
      ((∃ t, a t = 0) → (∃ x : ℝ → ℝ, ∀ t, a t * x t + b t = 0) →
        ∃ x y : ℝ → ℝ, x ≠ y ∧ (∀ t, a t * x t + b t = 0) ∧ ∀ t, a t * y t + b t = 0) := by
  refine ⟨⟨fun ⟨x, hx⟩ t ht => by simpa [ht] using hx t, fun h => ?_⟩, ?_, ?_⟩
  · refine ⟨fun t => -b t / a t, fun t => ?_⟩
    by_cases ht : a t = 0
    · simp [ht, h t ht]
    · field_simp; ring
  · intro ha x y hx hy
    funext t
    have := hx t; have := hy t
    exact mul_left_cancel₀ (ha t) (by linarith)
  · rintro ⟨t₀, ht₀⟩ ⟨x, hx⟩
    refine ⟨x, Function.update x t₀ (x t₀ + 1), fun h => ?_, hx, fun t => ?_⟩
    · have := congrFun h t₀; simp at this
    · by_cases ht : t = t₀
      · subst ht; simp [ht₀]; simpa [ht₀] using hx t
      · simp [ht, hx t]

/-! ## Problem 11: iterates -/

theorem problem11_a {H : ℝ → ℝ} {y : ℝ} (h : H (H y) = y) : H^[80] y = y := by
  have : ∀ k, H^[2 * k] y = y := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
                   simp [h, ih]
  exact this 40

theorem problem11_b {H : ℝ → ℝ} {y : ℝ} (h : H (H y) = y) : H^[81] y = H y := by
  rw [Function.iterate_succ_apply', problem11_a h]

theorem problem11_c {H : ℝ → ℝ} {y : ℝ} (h : H (H y) = H y) : ∀ k, H^[k + 1] y = H y := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

open Classical in
/-- (d) An `H` with `H ∘ H = H` and the prescribed values: send `1, 2, 13` to
`36, π/3, 47`, and fix everything else. -/
noncomputable def H11d (x : ℝ) : ℝ :=
  if x = 1 then 36 else if x = 2 then Real.pi / 3 else if x = 13 then 47 else x

theorem problem11_d :
    (∀ x, H11d (H11d x) = H11d x) ∧ H11d 1 = 36 ∧ H11d 2 = Real.pi / 3 ∧ H11d 13 = 47 ∧
      H11d 36 = 36 ∧ H11d (Real.pi / 3) = Real.pi / 3 ∧ H11d 47 = 47 := by
  have h1 : Real.pi / 3 ≠ 1 := by nlinarith [Real.pi_gt_three]
  have h2 : Real.pi / 3 ≠ 2 := by nlinarith [Real.pi_lt_four]
  have h13 : Real.pi / 3 ≠ 13 := by nlinarith [Real.pi_lt_four]
  refine ⟨fun x => ?_, by simp [H11d], by simp [H11d], by simp [H11d], by norm_num [H11d],
    by simp [H11d, h1, h2, h13], by norm_num [H11d]⟩
  unfold H11d
  split_ifs <;> simp_all <;> norm_num at *

open Classical in
/-- (e) `H(1) = 7`, `H(17) = 18`, `H ∘ H = H`. -/
noncomputable def H11e (x : ℝ) : ℝ := if x = 1 then 7 else if x = 17 then 18 else x

theorem problem11_e : (∀ x, H11e (H11e x) = H11e x) ∧ H11e 1 = 7 ∧ H11e 17 = 18 := by
  refine ⟨fun x => ?_, by simp [H11e], by norm_num [H11e]⟩
  unfold H11e
  split_ifs <;> simp_all <;> norm_num at *

/-! ## Problem 12: parity of sums, products and composites -/

theorem problem12_a_mixed : ∃ f g : ℝ → ℝ, IsEven f ∧ IsOdd g ∧ ¬ IsEven (f + g) ∧ ¬ IsOdd (f + g) := by
  refine ⟨fun _ => 1, fun x => x, fun x => rfl, fun x => rfl, fun h => ?_, fun h => ?_⟩
  · have := h 1; norm_num at this
  · have := h 0; norm_num at this

theorem problem12_c :
    (∀ f g : ℝ → ℝ, IsEven f → IsEven g → IsEven (f ∘ g)) ∧
      (∀ f g : ℝ → ℝ, IsEven f → IsOdd g → IsEven (f ∘ g)) ∧
      (∀ f g : ℝ → ℝ, IsOdd f → IsEven g → IsEven (f ∘ g)) ∧
      (∀ f g : ℝ → ℝ, IsOdd f → IsOdd g → IsOdd (f ∘ g)) :=
  ⟨fun f g hf hg x => by simp [hg x], fun f g hf hg x => by simp [hg x, hf (g x)],
    fun f g hf hg x => by simp [hg x], fun f g hf hg x => by simp [hg x, hf (g x)]⟩

/-- (d) An even `f` is `g(|x|)` for infinitely many `g`: one for each value of
`g` on the negative numbers. -/
theorem problem12_d {f : ℝ → ℝ} (hf : IsEven f) :
    ∃ G : ℝ → ℝ → ℝ, Function.Injective G ∧ ∀ c x, f x = G c |x| := by
  refine ⟨fun c y => if 0 ≤ y then f y else c, fun c₁ c₂ h => ?_, fun c x => ?_⟩
  · have := congrFun h (-1); norm_num at this; exact this
  · simp only [abs_nonneg, if_true]
    rcases abs_choice x with h | h <;> rw [h]
    exact (hf x).symm

/-! ## Problems 14 and 15: `max`, `min` and positive and negative parts -/

theorem problem14 (f g : ℝ → ℝ) :
    (fun x => max (f x) (g x)) = (fun x => (f x + g x + |f x - g x|) / 2) ∧
      (fun x => min (f x) (g x)) = (fun x => (f x + g x - |f x - g x|) / 2) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
    rcases le_total (f x) (g x) with h | h <;>
    simp [h, abs_of_nonpos, abs_of_nonneg, sub_nonpos.mpr, sub_nonneg.mpr] <;> ring

theorem problem15_a (f : ℝ → ℝ) : f = fun x => max (f x) 0 + min (f x) 0 := by
  funext x; rcases le_total (f x) 0 with h | h <;> simp [h]

/-- (b) `f = g − h` with `g, h ≥ 0` in infinitely many ways. -/
theorem problem15_b (f : ℝ → ℝ) :
    ∃ G H : ℝ → ℝ → ℝ, Function.Injective G ∧ ∀ c, 0 ≤ c →
      (∀ x, 0 ≤ G c x) ∧ (∀ x, 0 ≤ H c x) ∧ ∀ x, f x = G c x - H c x := by
  refine ⟨fun c x => max (f x) 0 + c, fun c x => -min (f x) 0 + c, fun c₁ c₂ h => ?_,
    fun c hc => ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · have := congrFun h 0; simpa using this
  · have := le_max_right (f x) 0; show 0 ≤ max (f x) 0 + c; linarith
  · have := min_le_right (f x) 0; show 0 ≤ -min (f x) 0 + c; linarith
  · show f x = max (f x) 0 + c - (-min (f x) 0 + c)
    rcases le_total (f x) 0 with h | h <;> simp [h]

/-! ## Problems 16 and 17: additive and multiplicative functions -/

/-- Problem 16(a). -/
theorem problem16_a {f : ℝ → ℝ} (hf : ∀ x y, f (x + y) = f x + f y) (n : ℕ) (x : ℕ → ℝ) :
    f (∑ i ∈ Finset.range n, x i) = ∑ i ∈ Finset.range n, f (x i) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := hf 0 0; simp at this; linarith
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hf, ih]

/-- Problem 16(b): an additive function is `x ↦ cx` on the rationals, with
`c = f(1)`. -/
theorem problem16_b {f : ℝ → ℝ} (hf : ∀ x y, f (x + y) = f x + f y) (q : ℚ) :
    f q = f 1 * q := by
  let F : ℝ →+ ℝ := AddMonoidHom.mk' f hf
  have := map_ratCast_smul F ℝ ℝ q 1
  simp only [smul_eq_mul, mul_one] at this
  rw [mul_comm]
  exact this

/-- Problem 17: a function preserving `+` and `·`, not identically `0`, is the
identity. -/
theorem problem17 {f : ℝ → ℝ} (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hne : ∃ x, f x ≠ 0) : ∀ x, f x = x := by
  -- (a) `f(1) = 1`
  have h1 : f 1 = 1 := by
    obtain ⟨x, hx⟩ := hne
    have := hmul x 1
    rw [mul_one] at this
    have : f x * (f 1 - 1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hx
    linarith
  -- (b) on the rationals
  have hq : ∀ q : ℚ, f q = q := fun q => by rw [problem16_b hadd, h1, one_mul]
  -- (c) positive numbers go to positive numbers
  have hpos : ∀ x, 0 < x → 0 < f x := by
    intro x hx
    have hsq : f x = f √x ^ 2 := by rw [sq, ← hmul, Real.mul_self_sqrt hx.le]
    have hinv : f x * f x⁻¹ = 1 := by rw [← hmul, mul_inv_cancel₀ hx.ne', h1]
    have hne0 : f x ≠ 0 := fun h => by rw [h, zero_mul] at hinv; norm_num at hinv
    exact lt_of_le_of_ne (by rw [hsq]; positivity) (Ne.symm hne0)
  -- (d) `f` is increasing
  have hf0 : f 0 = 0 := by have := hadd 0 0; simp at this; linarith
  have hneg : ∀ x, f (-x) = -f x := fun x => by
    have := hadd x (-x); rw [add_neg_cancel, hf0] at this; linarith
  have hmono : ∀ x y, y < x → f y < f x := by
    intro x y hxy
    have := hpos (x - y) (by linarith)
    rw [sub_eq_add_neg, hadd, hneg] at this
    linarith
  -- (e) squeeze with rationals
  intro x
  by_contra hx
  rcases lt_or_gt_of_ne hx with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have := hmono x q hq2
    rw [hq] at this; linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have := hmono q x hq1
    rw [hq] at this; linarith

/-! ## Problems 18–20 -/

/-- Problem 18: `f(x)g(y) = h(x)k(y)` for all `x, y` exactly when both sides are
identically `0`, or `h = cf` and `g = ck` for some `c ≠ 0`. -/
theorem problem18 (f g h k : ℝ → ℝ) :
    (∀ x y, f x * g y = h x * k y) ↔
      ((f = 0 ∨ g = 0) ∧ (h = 0 ∨ k = 0)) ∨ ∃ c : ℝ, c ≠ 0 ∧ h = c • f ∧ g = c • k := by
  constructor
  · intro H
    by_cases hfg : f = 0 ∨ g = 0
    · left
      refine ⟨hfg, ?_⟩
      by_contra hhk
      push_neg at hhk
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hhk.1
      obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hhk.2
      have := H x₀ y₀
      rcases hfg with rfl | rfl <;> simp at this <;> tauto
    · right
      push_neg at hfg
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hfg.1
      obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hfg.2
      simp only [Pi.zero_apply] at hx₀ hy₀
      have hk : k y₀ ≠ 0 := fun h0 => by
        have := H x₀ y₀; rw [h0, mul_zero] at this
        exact mul_ne_zero hx₀ hy₀ this
      have hh : ∀ x, h x = g y₀ / k y₀ * f x := fun x => by
        rw [div_mul_eq_mul_div, eq_div_iff hk]; linarith [H x y₀]
      refine ⟨g y₀ / k y₀, div_ne_zero hy₀ hk, funext fun x => ?_, funext fun y => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; exact hh x
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := H x₀ y
        rw [hh] at this
        apply mul_left_cancel₀ hx₀
        linarith
  · rintro (⟨hfg, hhk⟩ | ⟨c, -, rfl, rfl⟩) x y
    · rcases hfg with rfl | rfl <;> rcases hhk with rfl | rfl <;> simp
    · simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Problem 19(a). -/
theorem problem19_a :
    (¬ ∃ f g : ℝ → ℝ, ∀ x y, f x + g y = x * y) ∧ ¬ ∃ f g : ℝ → ℝ, ∀ x y, f x * g y = x + y := by
  constructor
  · rintro ⟨f, g, h⟩
    have := h 0 0; have := h 1 0; have := h 0 1; have := h 1 1
    norm_num at *; linarith
  · rintro ⟨f, g, h⟩
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0
    simp only [add_zero, zero_add] at h00 h01 h10
    rcases mul_eq_zero.mp h00 with h' | h'
    · rw [h', zero_mul] at h01; norm_num at h01
    · rw [h', mul_zero] at h10; norm_num at h10

/-- Problem 19(b): constant functions do it. -/
theorem problem19_b : ∃ f g : ℝ → ℝ, ∀ x y, f (x + y) = g (x * y) :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ => rfl⟩

/-- Problem 20(a). -/
theorem problem20_a : ∃ f : ℝ → ℝ, (∃ x y, f x ≠ f y) ∧ ∀ x y, |f y - f x| ≤ |y - x| :=
  ⟨id, ⟨0, 1, by norm_num⟩, fun _ _ => le_rfl⟩

/-- Problem 20(b): `f(y) − f(x) ≤ (y − x)²` forces `f` to be constant — divide
`[x, y]` into `n` equal pieces. -/
theorem problem20_b {f : ℝ → ℝ} (h : ∀ x y, f y - f x ≤ (y - x) ^ 2) (x y : ℝ) : f x = f y := by
  have key : ∀ x y : ℝ, ∀ n : ℕ, 0 < n → f y - f x ≤ (y - x) ^ 2 / n := by
    intro x y n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    set d := (y - x) / n with hd
    have htel : ∑ i ∈ Finset.range n, (f (x + ((i:ℝ) + 1) * d) - f (x + i * d)) =
        f (x + n * d) - f (x + 0 * d) := by
      have := Finset.sum_range_sub (fun i : ℕ => f (x + i * d)) n
      push_cast at this
      exact this
    have hxn : x + n * d = y := by rw [hd]; field_simp; ring
    have hterm : ∀ i ∈ Finset.range n, f (x + ((i:ℝ) + 1) * d) - f (x + i * d) ≤ d ^ 2 := by
      intro i _
      have := h (x + i * d) (x + ((i:ℝ) + 1) * d)
      rwa [show x + ((i:ℝ) + 1) * d - (x + i * d) = d by ring] at this
    have hsum := Finset.sum_le_sum hterm
    rw [htel, hxn, zero_mul, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc f y - f x ≤ n * d ^ 2 := hsum
      _ = (y - x) ^ 2 / n := by rw [hd]; field_simp
  have hle : ∀ x y : ℝ, f y - f x ≤ 0 := by
    intro x y
    by_contra hpos
    push_neg at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) ^ 2 / (f y - f x))
    have hn0 : 0 < n := by
      have : (0:ℝ) ≤ (y - x) ^ 2 / (f y - f x) := by positivity
      exact_mod_cast lt_of_le_of_lt this hn
    have := key x y n hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hpos] at hn
    rw [le_div_iff₀ hn'] at this
    nlinarith
  linarith [hle x y, hle y x]

/-! ## Problems 21–27: composition and inverses -/

theorem problem21 :
    (¬ ∀ f g h : ℝ → ℝ, f ∘ (g + h) = f ∘ g + f ∘ h) ∧
      (∀ f g h : ℝ → ℝ, (g + h) ∘ f = g ∘ f + h ∘ f) ∧
      (∀ f g : ℝ → ℝ, (fun x => 1 / (f ∘ g) x) = (fun x => 1 / f x) ∘ g) ∧
      ¬ ∀ f g : ℝ → ℝ, (fun x => 1 / (f ∘ g) x) = f ∘ (fun x => 1 / g x) := by
  refine ⟨fun h => ?_, fun _ _ _ => rfl, fun _ _ => rfl, fun h => ?_⟩
  · have := congrFun (h (fun x => x ^ 2) id id) 1
    simp at this; norm_num at this
  · have := congrFun (h (fun x => x + 1) (fun _ => 1)) 0
    simp at this; norm_num at this

theorem problem22_a {f g h : ℝ → ℝ} (hg : g = h ∘ f) {x y : ℝ} (hxy : f x = f y) : g x = g y := by
  rw [hg, Function.comp_apply, Function.comp_apply, hxy]

theorem problem22_b {f g : ℝ → ℝ} (hfg : ∀ x y, f x = f y → g x = g y) : ∃ h : ℝ → ℝ, g = h ∘ f :=
  ⟨g ∘ Function.invFun f, funext fun x => (hfg _ _ (Function.invFun_eq ⟨x, rfl⟩)).symm⟩

theorem problem23 {f g : ℝ → ℝ} (h : f ∘ g = id) :
    Function.Injective g ∧ Function.Surjective f :=
  ⟨Function.LeftInverse.injective (g := f) (fun x => congrFun h x),
    fun b => ⟨g b, congrFun h b⟩⟩

theorem problem24_a {g : ℝ → ℝ} (hg : Function.Injective g) : ∃ f : ℝ → ℝ, f ∘ g = id :=
  ⟨Function.invFun g, funext (Function.leftInverse_invFun hg)⟩

theorem problem24_b {f : ℝ → ℝ} (hf : Function.Surjective f) : ∃ g : ℝ → ℝ, f ∘ g = id :=
  ⟨Function.surjInv hf, funext (Function.rightInverse_surjInv hf)⟩

/-- Problem 25: `exp` has a left inverse (`log`) but no right inverse. -/
theorem problem25 :
    (Real.log ∘ Real.exp = id) ∧ ¬ ∃ h : ℝ → ℝ, Real.exp ∘ h = id := by
  refine ⟨funext Real.log_exp, fun ⟨h, hh⟩ => ?_⟩
  have := congrFun hh (-1)
  simp only [Function.comp_apply, id] at this
  linarith [Real.exp_pos (h (-1))]

theorem problem26 {f g h : ℝ → ℝ} (hfg : f ∘ g = id) (hhf : h ∘ f = id) : g = h := by
  calc g = (h ∘ f) ∘ g := by rw [hhf]; rfl
    _ = h ∘ (f ∘ g) := rfl
    _ = h := by rw [hfg]; rfl

theorem problem27_a (g : ℝ → ℝ) :
    ((fun x => x + 1) ∘ g = g ∘ (fun x => x + 1)) ↔ ∀ x, g (x + 1) = g x + 1 := by
  constructor
  · intro h x; exact (congrFun h x).symm
  · intro h; funext x; exact (h x).symm

theorem problem27_b (c : ℝ) (g : ℝ → ℝ) :
    ((fun _ => c) ∘ g = g ∘ (fun _ => c)) ↔ g c = c := by
  constructor
  · intro h; exact (congrFun h 0).symm
  · intro h; funext x; exact h.symm

theorem problem27_c {f : ℝ → ℝ} (h : ∀ g : ℝ → ℝ, f ∘ g = g ∘ f) : f = id :=
  funext fun y => congrFun (h fun _ => y) y

/-! ## Problem 28: the algebra of functions -/

/-- (a) The functions `ℝ → ℝ` satisfy P1–P9 except P7: they form a commutative
ring. -/
example : CommRing (ℝ → ℝ) := inferInstance

/-- (b) P7 fails: `f(x) = x` is not `0` but has no multiplicative inverse. -/
theorem problem28_b : (fun x : ℝ => x) ≠ 0 ∧ ¬ ∃ g : ℝ → ℝ, (fun x : ℝ => x) * g = 1 := by
  refine ⟨fun h => by simpa using congrFun h 1, fun ⟨g, hg⟩ => ?_⟩
  have := congrFun hg 0
  simp at this

/-- (c) No collection `P` of functions satisfies P10–P12: two nonzero functions
with product `0` would both be in `P` (as squares), so `0` would be too. -/
theorem problem28_c :
    ¬ ∃ P : Set (ℝ → ℝ), (∀ f g, f ∈ P → g ∈ P → f + g ∈ P) ∧ (∀ f g, f ∈ P → g ∈ P → f * g ∈ P) ∧
      ∀ f, (f = 0 ∧ f ∉ P ∧ -f ∉ P) ∨ (f ≠ 0 ∧ f ∈ P ∧ -f ∉ P) ∨ (f ≠ 0 ∧ f ∉ P ∧ -f ∈ P) := by
  rintro ⟨P, -, hmul, htri⟩
  have hsq : ∀ f, f ≠ 0 → f * f ∈ P := by
    intro f hf
    rcases htri f with ⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · exact absurd h hf
    · exact hmul f f h h
    · have := hmul (-f) (-f) h h; simpa using this
  open Classical in
  let e₀ : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  open Classical in
  let e₁ : ℝ → ℝ := fun x => if x = 1 then 1 else 0
  have h₀ : e₀ ≠ 0 := fun h => by simpa [e₀] using congrFun h 0
  have h₁ : e₁ ≠ 0 := fun h => by simpa [e₁] using congrFun h 1
  have hprod : (e₀ * e₀) * (e₁ * e₁) = 0 := by
    funext x; by_cases hx : x = 0 <;> simp [e₀, e₁, hx]
  have h0P := hmul _ _ (hsq e₀ h₀) (hsq e₁ h₁)
  rw [hprod] at h0P
  rcases htri 0 with ⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
  · exact h h0P
  · exact h rfl
  · exact h rfl

/-- (e) If `f < g` pointwise, then `f ∘ h < g ∘ h`, but `h ∘ f < h ∘ g` can fail. -/
theorem problem28_e :
    (∀ f g h : ℝ → ℝ, (∀ x, f x < g x) → ∀ x, (f ∘ h) x < (g ∘ h) x) ∧
      ¬ ∀ f g h : ℝ → ℝ, (∀ x, f x < g x) → ∀ x, (h ∘ f) x < (h ∘ g) x := by
  refine ⟨fun f g h hfg x => hfg (h x), fun H => ?_⟩
  have := H (fun _ => 0) (fun _ => 1) (fun x => -x) (fun _ => by norm_num) 0
  norm_num at this

/-! ## Appendix: ordered pairs -/

/-- Spivak's definition `(a, b) = {{a}, {a, b}}`. -/
def kpair (a b : ℝ) : Set (Set ℝ) := {{a}, {a, b}}

/-- **Theorem 1** of the Appendix: `(a, b) = (c, d)` implies `a = c` and `b = d`. -/
theorem kpair_inj {a b c d : ℝ} (h : kpair a b = kpair c d) : a = c ∧ b = d := by
  have hmem : ∀ s, s ∈ kpair a b ↔ s ∈ kpair c d := fun s => by rw [h]
  simp only [kpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  -- `a` is the only common member of both members, so `a = c`
  have hac : a = c := by
    rcases (hmem {a}).mp (Or.inl rfl) with h1 | h1
    · exact (Set.singleton_eq_singleton_iff.mp h1)
    · have : c ∈ ({a} : Set ℝ) := by rw [h1]; exact Or.inl rfl
      exact (Set.mem_singleton_iff.mp this).symm
  subst hac
  refine ⟨rfl, ?_⟩
  -- `b` lies in a member of the right side, and `d` in one of the left side
  have hb : b = a ∨ b = d := by
    have hbm : b ∈ ({a, b} : Set ℝ) := Or.inr rfl
    rcases (hmem {a, b}).mp (Or.inr rfl) with h1 | h1 <;> rw [h1] at hbm
    · exact Or.inl hbm
    · exact hbm
  have hd : d = a ∨ d = b := by
    have hdm : d ∈ ({a, d} : Set ℝ) := Or.inr rfl
    rcases (hmem {a, d}).mpr (Or.inr rfl) with h1 | h1 <;> rw [h1] at hdm
    · exact Or.inl hdm
    · exact hdm
  rcases hb with hb | hb <;> rcases hd with hd | hd
  · rw [hb, hd]
  · exact hd.symm
  · exact hb
  · exact hb

end Chapter03
end Spivak
