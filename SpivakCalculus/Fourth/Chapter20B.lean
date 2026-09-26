/-
# Spivak, *Calculus*, 4th edition, Chapter 20: Problems 9, 10 and 11 (all new)

The 4th edition inserts three problems after Problem 8 ("The ideas in this problem can be
extended significantly, in ways that are explored in the next three problems"):

* **Problem 9**: the Taylor polynomial of a sum, a product, a composite and a reciprocal,
  in terms of the **truncation** `[P]ₙ` of a polynomial to degree `n`;
* **Problem 10**: the resulting computations of `P₅` for `eˣ + sin x`, `eˣ sin x`, `tan`,
  `e²ˣ cos x`, `sin x/cos 2x` and `x³/[(1+x²)eˣ]`;
* **Problem 11**: six limits evaluated with these Taylor polynomials.

The whole development rests on one notion: `ApproxAt n a f P` says `|f - P| ≤ C|x-a|ⁿ⁺¹`
near `a`, which implies that `f` and `P` are *equal up to order `n` at `a`*
(`Chapter20.EqualUpTo`), so that by Theorem 3 and its Corollary a polynomial `P` of degree
`≤ n` with this property *is* the Taylor polynomial `P_{n,a,f}`.
-/
import SpivakCalculus.Chapter20Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter20

open Set Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter20 Real Finset

/-! ## The approximation relation -/

/-- `ApproxAt n a f P`: `|f(x) - P(x)| ≤ C|x-a|ⁿ⁺¹` for `x` near `a`. -/
def ApproxAt (n : ℕ) (a : ℝ) (f P : ℝ → ℝ) : Prop :=
  ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ x : ℝ, |x - a| ≤ δ → |f x - P x| ≤ C * |x - a| ^ (n + 1)

/-- `BddNear a f`: `f` is bounded near `a`. -/
def BddNear (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ K δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - a| ≤ δ → |f x| ≤ K

theorem bddNear_of_continuousAt {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a) : BddNear a f := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hf 1 one_pos
  refine ⟨|f a| + 1, δ / 2, by positivity, fun x hx => ?_⟩
  have hd : dist x a < δ := by rw [Real.dist_eq]; linarith
  have := h hd
  rw [Real.dist_eq] at this
  calc |f x| ≤ |f x - f a| + |f a| := by
        simpa using abs_add_le (f x - f a) (f a)
    _ ≤ 1 + |f a| := by linarith
    _ = |f a| + 1 := by ring

theorem bddNear_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : BddNear a f :=
  bddNear_of_continuousAt hf.continuousAt

theorem ApproxAt.equalUpTo {n : ℕ} {a : ℝ} {f P : ℝ → ℝ} (h : ApproxAt n a f P) :
    EqualUpTo f P n a := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  exact Spivak.Chapter20.equalUpTo_of_bound hδ fun x hx => hb x hx.le

theorem ApproxAt.refl (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : ApproxAt n a f f :=
  ⟨0, 1, le_rfl, one_pos, fun x _ => by simp⟩

theorem ApproxAt.add {n : ℕ} {a : ℝ} {f P g Q : ℝ → ℝ} (hf : ApproxAt n a f P)
    (hg : ApproxAt n a g Q) : ApproxAt n a (fun x => f x + g x) (fun x => P x + Q x) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := hf
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, min δ₁ δ₂, by linarith, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have e : f x + g x - (P x + Q x) = (f x - P x) + (g x - Q x) := by ring
  rw [e]
  calc |f x - P x + (g x - Q x)| ≤ |f x - P x| + |g x - Q x| := abs_add_le _ _
    _ ≤ C₁ * |x - a| ^ (n + 1) + C₂ * |x - a| ^ (n + 1) :=
        add_le_add (h₁ x (le_trans hx (min_le_left _ _))) (h₂ x (le_trans hx (min_le_right _ _)))
    _ = (C₁ + C₂) * |x - a| ^ (n + 1) := by ring

theorem ApproxAt.sub {n : ℕ} {a : ℝ} {f P g Q : ℝ → ℝ} (hf : ApproxAt n a f P)
    (hg : ApproxAt n a g Q) : ApproxAt n a (fun x => f x - g x) (fun x => P x - Q x) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := hf
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, min δ₁ δ₂, by linarith, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have e : f x - g x - (P x - Q x) = (f x - P x) - (g x - Q x) := by ring
  rw [e]
  calc |f x - P x - (g x - Q x)| ≤ |f x - P x| + |g x - Q x| := abs_sub _ _
    _ ≤ C₁ * |x - a| ^ (n + 1) + C₂ * |x - a| ^ (n + 1) :=
        add_le_add (h₁ x (le_trans hx (min_le_left _ _))) (h₂ x (le_trans hx (min_le_right _ _)))
    _ = (C₁ + C₂) * |x - a| ^ (n + 1) := by ring

theorem ApproxAt.trans {n : ℕ} {a : ℝ} {f P Q : ℝ → ℝ} (h₁ : ApproxAt n a f P)
    (h₂ : ApproxAt n a P Q) : ApproxAt n a f Q := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hb₁⟩ := h₁
  obtain ⟨C₂, δ₂, hC₂, hδ₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, min δ₁ δ₂, by linarith, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  calc |f x - Q x| ≤ |f x - P x| + |P x - Q x| := by
        have : f x - Q x = (f x - P x) + (P x - Q x) := by ring
        rw [this]; exact abs_add_le _ _
    _ ≤ C₁ * |x - a| ^ (n + 1) + C₂ * |x - a| ^ (n + 1) :=
        add_le_add (hb₁ x (le_trans hx (min_le_left _ _))) (hb₂ x (le_trans hx (min_le_right _ _)))
    _ = (C₁ + C₂) * |x - a| ^ (n + 1) := by ring

theorem ApproxAt.symm {n : ℕ} {a : ℝ} {f P : ℝ → ℝ} (h : ApproxAt n a f P) : ApproxAt n a P f := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  exact ⟨C, δ, hC, hδ, fun x hx => by rw [abs_sub_comm]; exact hb x hx⟩

theorem ApproxAt.const_mul {n : ℕ} {a : ℝ} {f P : ℝ → ℝ} (c : ℝ) (h : ApproxAt n a f P) :
    ApproxAt n a (fun x => c * f x) (fun x => c * P x) := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  refine ⟨|c| * C, δ, by positivity, hδ, fun x hx => ?_⟩
  rw [show c * f x - c * P x = c * (f x - P x) by ring, abs_mul]
  calc |c| * |f x - P x| ≤ |c| * (C * |x - a| ^ (n + 1)) := by
        exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg c)
    _ = |c| * C * |x - a| ^ (n + 1) := by ring

theorem ApproxAt.bddNear {n : ℕ} {a : ℝ} {f P : ℝ → ℝ} (h : ApproxAt n a f P)
    (hP : BddNear a P) : BddNear a f := by
  obtain ⟨C, δ₁, hC, hδ₁, hb⟩ := h
  obtain ⟨K, δ₂, hδ₂, hK⟩ := hP
  refine ⟨K + C * (max δ₁ δ₂ + 1) ^ (n + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have h1 := hb x (le_trans hx (min_le_left _ _))
  have h2 := hK x (le_trans hx (min_le_right _ _))
  have hxb : |x - a| ≤ max δ₁ δ₂ + 1 := by
    have := le_trans hx (min_le_left _ _)
    have h3 : δ₁ ≤ max δ₁ δ₂ := le_max_left _ _
    linarith
  have hpow : |x - a| ^ (n + 1) ≤ (max δ₁ δ₂ + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) hxb _
  calc |f x| ≤ |f x - P x| + |P x| := by
        simpa using abs_add_le (f x - P x) (P x)
    _ ≤ C * |x - a| ^ (n + 1) + K := add_le_add h1 h2
    _ ≤ C * (max δ₁ δ₂ + 1) ^ (n + 1) + K := by
        have := mul_le_mul_of_nonneg_left hpow hC; linarith
    _ = K + C * (max δ₁ δ₂ + 1) ^ (n + 1) := by ring

theorem ApproxAt.mul {n : ℕ} {a : ℝ} {f P g Q : ℝ → ℝ} (hf : ApproxAt n a f P)
    (hg : ApproxAt n a g Q) (hP : BddNear a P) (hQ : BddNear a Q) :
    ApproxAt n a (fun x => f x * g x) (fun x => P x * Q x) := by
  have hgB := hg.bddNear hQ
  obtain ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ := hf
  obtain ⟨C₂, δ₂, hC₂, hδ₂, h₂⟩ := hg
  obtain ⟨K₁, e₁, he₁, hK₁⟩ := hP
  obtain ⟨K₂, e₂, he₂, hK₂⟩ := hgB
  have hK₁0 : 0 ≤ K₁ := le_trans (abs_nonneg _) (hK₁ a (by simp [he₁.le]))
  have hK₂0 : 0 ≤ K₂ := le_trans (abs_nonneg _) (hK₂ a (by simp [he₂.le]))
  set δ := min (min δ₁ δ₂) (min e₁ e₂) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min he₁ he₂)
  refine ⟨C₁ * K₂ + K₁ * C₂, δ, by positivity, hδ, fun x hx => ?_⟩
  have hx1 : |x - a| ≤ δ₁ := le_trans hx (le_trans (min_le_left _ _) (min_le_left _ _))
  have hx2 : |x - a| ≤ δ₂ := le_trans hx (le_trans (min_le_left _ _) (min_le_right _ _))
  have hx3 : |x - a| ≤ e₁ := le_trans hx (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx4 : |x - a| ≤ e₂ := le_trans hx (le_trans (min_le_right _ _) (min_le_right _ _))
  have e : f x * g x - P x * Q x = (f x - P x) * g x + P x * (g x - Q x) := by ring
  rw [e]
  have hb1 : |(f x - P x) * g x| ≤ C₁ * |x - a| ^ (n + 1) * K₂ := by
    rw [abs_mul]
    exact mul_le_mul (h₁ x hx1) (hK₂ x hx4) (abs_nonneg _) (by positivity)
  have hb2 : |P x * (g x - Q x)| ≤ K₁ * (C₂ * |x - a| ^ (n + 1)) := by
    rw [abs_mul]
    exact mul_le_mul (hK₁ x hx3) (h₂ x hx2) (abs_nonneg _) hK₁0
  calc |(f x - P x) * g x + P x * (g x - Q x)|
      ≤ |(f x - P x) * g x| + |P x * (g x - Q x)| := abs_add_le _ _
    _ ≤ C₁ * |x - a| ^ (n + 1) * K₂ + K₁ * (C₂ * |x - a| ^ (n + 1)) := add_le_add hb1 hb2
    _ = (C₁ * K₂ + K₁ * C₂) * |x - a| ^ (n + 1) := by ring

/-- If `g` and `Q` are bounded away from `0` near `a`, an approximation of `g` by `Q`
gives one of `1/g` by `1/Q`. -/
theorem ApproxAt.inv {n : ℕ} {a : ℝ} {g Q : ℝ → ℝ} {m : ℝ} (hg : ApproxAt n a g Q) (hm : 0 < m)
    (hgl : ∃ δ > 0, ∀ x : ℝ, |x - a| ≤ δ → m ≤ |g x| ∧ m ≤ |Q x|) :
    ApproxAt n a (fun x => 1 / g x) (fun x => 1 / Q x) := by
  obtain ⟨C, δ₁, hC, hδ₁, hb⟩ := hg
  obtain ⟨δ₂, hδ₂, hl⟩ := hgl
  refine ⟨C / m ^ 2, min δ₁ δ₂, by positivity, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  obtain ⟨hg1, hq1⟩ := hl x (le_trans hx (min_le_right _ _))
  have hgne : g x ≠ 0 := by intro h; rw [h] at hg1; simp at hg1; linarith
  have hqne : Q x ≠ 0 := by intro h; rw [h] at hq1; simp at hq1; linarith
  have e : 1 / g x - 1 / Q x = (Q x - g x) / (g x * Q x) := by field_simp
  rw [e, abs_div, abs_mul, abs_sub_comm]
  have hden : m ^ 2 ≤ |g x| * |Q x| := by nlinarith
  have hnum := hb x (le_trans hx (min_le_left _ _))
  rw [div_le_iff₀ (by positivity)]
  calc |g x - Q x| ≤ C * |x - a| ^ (n + 1) := hnum
    _ = C / m ^ 2 * |x - a| ^ (n + 1) * m ^ 2 := by field_simp
    _ ≤ C / m ^ 2 * |x - a| ^ (n + 1) * (|g x| * |Q x|) := by
        have : (0:ℝ) ≤ C / m ^ 2 * |x - a| ^ (n + 1) := by positivity
        nlinarith

/-- A difference that visibly has a factor `(x-a)ⁿ⁺¹` with a continuous cofactor. -/
theorem approxAt_of_factor {n : ℕ} {a : ℝ} {P Q r : ℝ → ℝ} (hr : Continuous r)
    (h : ∀ x, P x - Q x = (x - a) ^ (n + 1) * r x) : ApproxAt n a P Q := by
  obtain ⟨K, δ, hδ, hK⟩ := bddNear_of_continuous hr a
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK a (by simp [hδ.le]))
  refine ⟨K, δ, hK0, hδ, fun x hx => ?_⟩
  rw [h x, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK x hx) (by positivity)

/-- Weakening the order. -/
theorem ApproxAt.mono {m n : ℕ} {a : ℝ} {f P : ℝ → ℝ} (h : ApproxAt n a f P) (hmn : m ≤ n) :
    ApproxAt m a f P := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  refine ⟨C * max δ 1 ^ (n - m), min δ 1, by positivity, lt_min hδ one_pos, fun x hx => ?_⟩
  have hx1 : |x - a| ≤ δ := le_trans hx (min_le_left _ _)
  have hx2 : |x - a| ≤ 1 := le_trans hx (min_le_right _ _)
  refine (hb x hx1).trans ?_
  have hsplit : |x - a| ^ (n + 1) = |x - a| ^ (m + 1) * |x - a| ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit]
  have h1 : |x - a| ^ (n - m) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx2
  have h2 : (1:ℝ) ≤ max δ 1 ^ (n - m) := one_le_pow₀ (le_max_right _ _)
  have h3 : (0:ℝ) ≤ |x - a| ^ (m + 1) := by positivity
  nlinarith [mul_nonneg hC h3]

/-! ## Taylor polynomials via the approximation relation -/

/-- The Taylor coefficients `f⁽ᵏ⁾(a)/k!`. -/
noncomputable def tc (f : ℝ → ℝ) (a : ℝ) (k : ℕ) : ℝ := iteratedDeriv k f a / k.factorial

/-- The Taylor polynomial `P_{n,a,f}`, as a polynomial in `(x - a)`. -/
noncomputable def TP (f : ℝ → ℝ) (n : ℕ) (a : ℝ) : ℝ → ℝ := Spivak.Chapter20.polyA (tc f a) n a

theorem TP_eq_taylor (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    TP f n a = Spivak.Chapter20.taylor (fun k => iteratedDeriv k f) n a :=
  (Spivak.Chapter20.taylor_eq_polyA _ n a).symm

/-- Theorem 1 in quantitative form: a smooth `f` is approximated by its Taylor polynomial
to order `n` with an explicit constant near `a`. -/
theorem TP_approx {f : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f) (n : ℕ) (a : ℝ) :
    ApproxAt n a f (TP f n a) := by
  have hcont : Continuous (iteratedDeriv (n + 1) f) :=
    (hf (n + 1)).continuous_iteratedDeriv (n + 1) le_rfl
  have hne : (Icc (a - 1) (a + 1)).Nonempty := ⟨a, by constructor <;> linarith⟩
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (hcont.abs.continuousOn (s := Icc (a - 1) (a + 1)))
  set M := |iteratedDeriv (n + 1) f t₀| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  refine ⟨M / (n + 1).factorial, 1, by positivity, one_pos, fun x hx => ?_⟩
  have hsub : uIcc a x ⊆ Icc (a - 1) (a + 1) := by
    rw [abs_le] at hx
    apply Set.uIcc_subset_Icc <;> constructor <;> linarith
  have hb := Spivak.Chapter20.remainder_bound
    (F := fun k => iteratedDeriv k f) (n := n) (a := a) (x := x) (M := M)
    (fun k _ t _ => Spivak.Chapter20.derivSeq_iteratedDeriv hf k t)
    (fun t ht => hmax (hsub ht))
  rw [Spivak.Chapter20.remainder, ← TP_eq_taylor] at hb
  calc |f x - TP f n a x| ≤ M * |x - a| ^ (n + 1) / (n + 1).factorial := hb
    _ = M / (n + 1).factorial * |x - a| ^ (n + 1) := by ring

/-- Two polynomials of degree `≤ n` in `(x - a)` that both equal `f` up to order `n` at `a`
have the same coefficients (Theorem 3). -/
theorem polyA_coeff_unique {f : ℝ → ℝ} {n : ℕ} {a : ℝ} (b c : ℕ → ℝ)
    (hb : Spivak.Chapter20.EqualUpTo f (Spivak.Chapter20.polyA b n a) n a)
    (hc : Spivak.Chapter20.EqualUpTo f (Spivak.Chapter20.polyA c n a) n a) :
    ∀ k ≤ n, b k = c k := by
  refine Spivak.Chapter20.theorem3 b c n a ?_
  have hsum := Spivak.Chapter05.theorem2_add hc
    (Spivak.Chapter05.theorem2_mul (Spivak.Chapter05.const_approaches (-1) a) hb)
  simp only [mul_zero, add_zero] at hsum
  refine Spivak.Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => ?_) hsum
  show (f x - Spivak.Chapter20.polyA c n a x) / (x - a) ^ n +
      -1 * ((f x - Spivak.Chapter20.polyA b n a x) / (x - a) ^ n) =
    (Spivak.Chapter20.polyA b n a x - Spivak.Chapter20.polyA c n a x) / (x - a) ^ n
  ring

/-- Hence: a polynomial of degree `≤ n` in `(x - a)` equal to a smooth `f` up to order `n`
at `a` has the Taylor coefficients of `f`. -/
theorem tc_eq_of_approx {f : ℝ → ℝ} {n : ℕ} {a : ℝ} (hf : Spivak.Chapter20.Smooth f)
    (b : ℕ → ℝ) (h : ApproxAt n a f (Spivak.Chapter20.polyA b n a)) :
    ∀ k ≤ n, b k = tc f a k :=
  polyA_coeff_unique b (tc f a) h.equalUpTo (TP_approx hf n a).equalUpTo

theorem polyA_add (b c : ℕ → ℝ) (n : ℕ) (a x : ℝ) :
    Spivak.Chapter20.polyA (fun i => b i + c i) n a x =
      Spivak.Chapter20.polyA b n a x + Spivak.Chapter20.polyA c n a x := by
  simp only [Spivak.Chapter20.polyA, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem polyA_congr {b c : ℕ → ℝ} {n : ℕ} (a x : ℝ) (h : ∀ k ≤ n, b k = c k) :
    Spivak.Chapter20.polyA b n a x = Spivak.Chapter20.polyA c n a x :=
  Finset.sum_congr rfl fun i hi => by
    rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

theorem bddNear_polyA (b : ℕ → ℝ) (n : ℕ) (a : ℝ) : BddNear a (Spivak.Chapter20.polyA b n a) :=
  bddNear_of_continuous
    (continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).pow i)) a

/-! ## Problem 9(a): sums -/

/-- **Problem 9(a)**: `P_{n,a,f+g} = P_{n,a,f} + P_{n,a,g}`, proved "directly" from
`f = P_{n,a,f} + R_{n,a,f}`, `g = P_{n,a,g} + R_{n,a,g}` and the obvious fact about
`R_{n,a,f} + R_{n,a,g}`. -/
theorem problem9_a {f g : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f)
    (hg : Spivak.Chapter20.Smooth g) (n : ℕ) (a : ℝ) :
    (∀ k ≤ n, tc (fun x => f x + g x) a k = tc f a k + tc g a k) ∧
      ∀ x, TP (fun x => f x + g x) n a x = TP f n a x + TP g n a x := by
  have hfg : Spivak.Chapter20.Smooth fun x => f x + g x := fun m => (hf m).add (hg m)
  have he : (fun x => TP f n a x + TP g n a x) =
      Spivak.Chapter20.polyA (fun k => tc f a k + tc g a k) n a := by
    funext x; exact (polyA_add _ _ n a x).symm
  have happ : ApproxAt n a (fun x => f x + g x)
      (Spivak.Chapter20.polyA (fun k => tc f a k + tc g a k) n a) := by
    have h := (TP_approx hf n a).add (TP_approx hg n a)
    rwa [he] at h
  have hcoef := tc_eq_of_approx hfg _ happ
  refine ⟨fun k hk => (hcoef k hk).symm, fun x => ?_⟩
  rw [TP, polyA_congr a x (fun k hk => (hcoef k hk).symm), polyA_add]
  rfl

/-! ## Problem 9(b): products -/

/-- The coefficients of the **truncated product** `[P · Q]ₙ`. -/
noncomputable def cmul (b c : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), b j * c (i - j)

/-- **Problem 9(b)**: the Taylor coefficients of `fg` are the convolution of those of `f`
and of `g`; equivalently `P_{n,a,fg} = [P_{n,a,f} · P_{n,a,g}]ₙ`. -/
theorem problem9_b {f g : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f)
    (hg : Spivak.Chapter20.Smooth g) (n : ℕ) (a : ℝ) :
    (∀ i, tc (fun x => f x * g x) a i = cmul (tc f a) (tc g a) i) ∧
      ApproxAt n a (fun x => TP f n a x * TP g n a x) (TP (fun x => f x * g x) n a) := by
  have hfg : Spivak.Chapter20.Smooth fun x => f x * g x := fun m => (hf m).mul (hg m)
  constructor
  · intro i
    exact Spivak.Chapter20.problem8_ii (Spivak.Chapter20.derivSeq_iteratedDeriv hf)
      (Spivak.Chapter20.derivSeq_iteratedDeriv hg) (Spivak.Chapter20.derivSeq_iteratedDeriv hfg)
      (by simp [iteratedDeriv_zero]) a i
  · exact ((TP_approx hf n a).mul (TP_approx hg n a) (bddNear_polyA _ _ _)
      (bddNear_polyA _ _ _)).symm.trans (TP_approx hfg n a)

/-- Consequently the Taylor polynomial of `fg` is literally the truncation of the product
of the Taylor polynomials. -/
theorem problem9_b_trunc {f g : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f)
    (hg : Spivak.Chapter20.Smooth g) (n : ℕ) (a x : ℝ) :
    TP (fun x => f x * g x) n a x =
      Spivak.Chapter20.polyA (cmul (tc f a) (tc g a)) n a x :=
  polyA_congr a x fun k _ => (problem9_b hf hg n a).1 k

/-! ## Problem 9(c): substituting into a polynomial -/

/-- The cofactor in `p(u + r) - p(u) = r · S(u, r)`. -/
noncomputable def polyS (c : ℕ → ℝ) (m : ℕ) (u r : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), c i * ∑ j ∈ range i, (u + r) ^ j * u ^ (i - 1 - j)

theorem poly_sub_factor {p : ℝ → ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hp : ∀ y, p y = ∑ i ∈ range (m + 1), c i * y ^ i) (u r : ℝ) :
    p (u + r) - p u = r * polyS c m u r := by
  rw [hp, hp, ← Finset.sum_sub_distrib, polyS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := geom_sum₂_mul (u + r) u i
  have e : (u + r) - u = r := by ring
  rw [e] at h
  linear_combination (-(c i)) * h

theorem continuousAt_polyS {q R : ℝ → ℝ} {a : ℝ} (c : ℕ → ℝ) (m : ℕ)
    (hq : ContinuousAt q a) (hR : ContinuousAt R a) :
    ContinuousAt (fun x => polyS c m (q x) (R x)) a := by
  simp only [polyS]
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ((hq.add hR).pow j).mul (hq.pow _))

/-- **Problem 9(c)**: if `R(x)/(x-a)ⁿ → 0` then `p(q(x) + R(x)) = p(q(x)) + R̄(x)` with
`R̄(x)/(x-a)ⁿ → 0`. -/
theorem problem9_c {p q R : ℝ → ℝ} {n m : ℕ} {a : ℝ} {c : ℕ → ℝ}
    (hp : ∀ y, p y = ∑ i ∈ range (m + 1), c i * y ^ i)
    (hq : ContinuousAt q a) (hRc : ContinuousAt R a)
    (hR : Spivak.Chapter20.EqualUpTo R (fun _ => 0) n a) :
    Spivak.Chapter20.EqualUpTo (fun x => p (q x + R x)) (fun x => p (q x)) n a := by
  have hS : ContinuousAt (fun x => polyS c m (q x) (R x)) a := continuousAt_polyS c m hq hRc
  have hlim := Spivak.Chapter05.theorem2_mul hR
    (Spivak.Chapter05.limitOfContinuousAt hS rfl)
  rw [zero_mul] at hlim
  refine Spivak.Chapter05.problem11 (δ₀ := 1) one_pos (fun x hx0 _ => ?_) hlim
  show (R x - 0) / (x - a) ^ n * polyS c m (q x) (R x) =
    (p (q x + R x) - p (q x)) / (x - a) ^ n
  rw [poly_sub_factor hp (q x) (R x), sub_zero]
  ring

/-- The same, in the quantitative form used below. -/
theorem problem9_c_approx {p q R : ℝ → ℝ} {n m : ℕ} {a : ℝ} {c : ℕ → ℝ}
    (hp : ∀ y, p y = ∑ i ∈ range (m + 1), c i * y ^ i)
    (hq : ContinuousAt q a) (hRc : ContinuousAt R a)
    (hR : ApproxAt n a R (fun _ => 0)) :
    ApproxAt n a (fun x => p (q x + R x)) (fun x => p (q x)) := by
  have hS : ContinuousAt (fun x => polyS c m (q x) (R x)) a := continuousAt_polyS c m hq hRc
  obtain ⟨K, δ₂, hδ₂, hK⟩ := bddNear_of_continuousAt hS
  obtain ⟨C, δ₁, hC, hδ₁, hb⟩ := hR
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK a (by simp [hδ₂.le]))
  refine ⟨C * K, min δ₁ δ₂, by positivity, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  rw [poly_sub_factor hp (q x) (R x), abs_mul]
  have h1 : |R x| ≤ C * |x - a| ^ (n + 1) := by
    simpa using hb x (le_trans hx (min_le_left _ _))
  have h2 : |polyS c m (q x) (R x)| ≤ K := hK x (le_trans hx (min_le_right _ _))
  calc |R x| * |polyS c m (q x) (R x)| ≤ (C * |x - a| ^ (n + 1)) * K :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C * K * |x - a| ^ (n + 1) := by ring

/-- Second half of **Problem 9(c)**: if `p` has only terms of degree `> n` and `q` has
zero constant term, then `p ∘ q` has only terms of degree `> n`, i.e. it vanishes to
order `n` at `a`. -/
theorem problem9_c_high {p q : ℝ → ℝ} {n m : ℕ} {a : ℝ} {c : ℕ → ℝ}
    (hp : ∀ y, p y = ∑ i ∈ range (m + 1), c i * y ^ i) (hc : ∀ i ≤ n, c i = 0)
    (hqL : ∃ L ≥ 0, ∀ x, |x - a| ≤ 1 → |q x| ≤ L * |x - a|) :
    ApproxAt n a (fun x => p (q x)) (fun _ => 0) := by
  obtain ⟨L, hL0, hL⟩ := hqL
  set B := max L 1 ^ m with hB
  have hB0 : (0:ℝ) ≤ B := by positivity
  refine ⟨∑ i ∈ range (m + 1), |c i| * B, 1, by positivity, one_pos, fun x hx => ?_⟩
  show |p (q x) - (0:ℝ)| ≤ _
  rw [sub_zero, hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hmem => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  rcases le_or_gt i n with hi | hi
  · rw [hc i hi]
    simp only [zero_mul, abs_zero]
    positivity
  · have hqx : |q x| ≤ L * |x - a| := hL x hx
    have hqx0 : (0:ℝ) ≤ L * |x - a| := by positivity
    rw [abs_mul, abs_pow]
    have hpow : |q x| ^ i ≤ (L * |x - a|) ^ i := pow_le_pow_left₀ (abs_nonneg _) hqx i
    have hLi : L ^ i ≤ B := by
      calc L ^ i ≤ max L 1 ^ i := pow_le_pow_left₀ hL0 (le_max_left _ _) i
        _ ≤ max L 1 ^ m := pow_le_pow_right₀ (le_max_right _ _) him
    have hxle : |x - a| ^ i ≤ |x - a| ^ (n + 1) :=
      pow_le_pow_of_le_one (abs_nonneg _) hx (by omega)
    have hkey : |q x| ^ i ≤ B * |x - a| ^ (n + 1) := by
      calc |q x| ^ i ≤ (L * |x - a|) ^ i := hpow
        _ = L ^ i * |x - a| ^ i := by rw [mul_pow]
        _ ≤ B * |x - a| ^ (n + 1) := by
            apply mul_le_mul hLi hxle (by positivity) hB0
    calc |c i| * |q x| ^ i ≤ |c i| * (B * |x - a| ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
      _ = |c i| * B * |x - a| ^ (n + 1) := by ring

/-! ## Problem 9(d), (e): composites -/

/-- A smooth function is Lipschitz near any point. -/
theorem lipschitz_near {g : ℝ → ℝ} (hg : Spivak.Chapter20.Smooth g) (a : ℝ) :
    ∃ L ≥ (0:ℝ), ∀ x, |x - a| ≤ 1 → |g x - g a| ≤ L * |x - a| := by
  have hdc : Continuous (deriv g) := (hg 1).continuous_deriv le_rfl
  have hdiff : Differentiable ℝ g := (hg 1).differentiable (by norm_num)
  have hne : (Icc (a - 1) (a + 1)).Nonempty := ⟨a, by constructor <;> linarith⟩
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (hdc.abs.continuousOn (s := Icc (a - 1) (a + 1)))
  refine ⟨|deriv g t₀|, abs_nonneg _, fun x hx => ?_⟩
  rw [abs_le] at hx
  have hxm : x ∈ Icc (a - 1) (a + 1) := by constructor <;> linarith [hx.1, hx.2]
  have ham : a ∈ Icc (a - 1) (a + 1) := by constructor <;> linarith
  have := (convex_Icc (a - 1) (a + 1)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hdiff y) (fun y hy => by rw [Real.norm_eq_abs]; exact hmax hy) ham hxm
  simpa [Real.norm_eq_abs] using this

theorem TP_eq_shift (f : ℝ → ℝ) (n : ℕ) (b z : ℝ) :
    TP f n b z = ∑ i ∈ range (n + 1), tc f b i * (z - b) ^ i := rfl

/-- **Problem 9(e)**: for all `a` and any value of `g(a)`,
`P_{n,a,f∘g} = [P_{n,g(a),f} ∘ P_{n,a,g}]ₙ` — here in the form that the composite of the
two Taylor polynomials approximates `f ∘ g` to order `n` at `a`. -/
theorem problem9_e {f g : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f)
    (hg : Spivak.Chapter20.Smooth g) (n : ℕ) (a : ℝ) :
    ApproxAt n a (fun x => f (g x)) (fun x => TP f n (g a) (TP g n a x)) := by
  -- Step 1: `f ∘ g ≈ P_{n,g(a),f} ∘ g`
  have step1 : ApproxAt n a (fun x => f (g x)) (fun x => TP f n (g a) (g x)) := by
    obtain ⟨C, δ, hC, hδ, hb⟩ := TP_approx hf n (g a)
    obtain ⟨L, hL0, hL⟩ := lipschitz_near hg a
    refine ⟨C * L ^ (n + 1), min 1 (δ / (L + 1)), by positivity,
      lt_min one_pos (by positivity), fun x hx => ?_⟩
    have hx1 : |x - a| ≤ 1 := le_trans hx (min_le_left _ _)
    have hx2 : |x - a| ≤ δ / (L + 1) := le_trans hx (min_le_right _ _)
    have hgx : |g x - g a| ≤ L * |x - a| := hL x hx1
    have hLd : L * |x - a| ≤ δ := by
      have h1 : L * |x - a| ≤ L * (δ / (L + 1)) :=
        mul_le_mul_of_nonneg_left hx2 hL0
      have h2 : L * (δ / (L + 1)) ≤ δ := by
        rw [mul_div_assoc'] at h1 ⊢
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hδ.le]
      linarith
    have := hb (g x) (le_trans hgx hLd)
    refine this.trans ?_
    have hpow : |g x - g a| ^ (n + 1) ≤ (L * |x - a|) ^ (n + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hgx _
    calc C * |g x - g a| ^ (n + 1) ≤ C * (L * |x - a|) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow hC
      _ = C * L ^ (n + 1) * |x - a| ^ (n + 1) := by rw [mul_pow]; ring
  -- Step 2: replace `g` by `P_{n,a,g}` inside the polynomial, using Problem 9(c)
  have hcont_g : Continuous g := (hg 0).continuous
  have hcontP : Continuous (TP g n a) := by
    simp only [TP, Spivak.Chapter20.polyA]
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).pow i)
  have hR : ApproxAt n a (fun x => g x - TP g n a x) (fun _ => 0) := by
    obtain ⟨C, δ, hC, hδ, hb⟩ := TP_approx hg n a
    exact ⟨C, δ, hC, hδ, fun x hx => by simpa using hb x hx⟩
  have step2 : ApproxAt n a (fun x => TP f n (g a) (g x))
      (fun x => TP f n (g a) (TP g n a x)) := by
    have h := problem9_c_approx (p := fun y => ∑ i ∈ range (n + 1), tc f (g a) i * y ^ i)
      (q := fun x => TP g n a x - g a) (R := fun x => g x - TP g n a x) (n := n) (m := n)
      (a := a) (c := tc f (g a)) (fun y => rfl)
      (hcontP.continuousAt.sub continuousAt_const)
      (hcont_g.continuousAt.sub hcontP.continuousAt) hR
    have e1 : (fun x => ∑ i ∈ range (n + 1),
        tc f (g a) i * ((TP g n a x - g a) + (g x - TP g n a x)) ^ i) =
        fun x => TP f n (g a) (g x) := by
      funext x
      rw [show TP g n a x - g a + (g x - TP g n a x) = g x - g a by ring]
      exact (TP_eq_shift f n (g a) (g x)).symm
    have e2 : (fun x => ∑ i ∈ range (n + 1), tc f (g a) i * (TP g n a x - g a) ^ i) =
        fun x => TP f n (g a) (TP g n a x) := by
      funext x
      exact (TP_eq_shift f n (g a) (TP g n a x)).symm
    rw [e1, e2] at h
    exact h
  exact step1.trans step2

/-- **Problem 9(d)**: the case `a = 0`, `g(0) = 0`. -/
theorem problem9_d {f g : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f)
    (hg : Spivak.Chapter20.Smooth g) (hg0 : g 0 = 0) (n : ℕ) :
    ApproxAt n 0 (fun x => f (g x)) (fun x => TP f n 0 (TP g n 0 x)) := by
  have h := problem9_e hf hg n 0
  rwa [hg0] at h

/-- Consequently `P_{n,a,f∘g}` is the truncation of the composite. -/
theorem problem9_e_trunc {f g : ℝ → ℝ} (hf : Spivak.Chapter20.Smooth f)
    (hg : Spivak.Chapter20.Smooth g) (n : ℕ) (a : ℝ) :
    ApproxAt n a (fun x => TP f n (g a) (TP g n a x)) (TP (fun x => f (g x)) n a) :=
  (problem9_e hf hg n a).symm.trans (TP_approx (fun m => (hf m).comp (hg m)) n a)

/-! ## Problem 9(f): reciprocals -/

/-- **Problem 9(f)**: if `g(a) = 0` then
`P_{n,a,1/(1-g)} = [1 + P_{n,a,g} + (P_{n,a,g})² + ⋯ + (P_{n,a,g})ⁿ]ₙ`. -/
theorem problem9_f {g : ℝ → ℝ} (hg : Spivak.Chapter20.Smooth g) (n : ℕ) (a : ℝ)
    (hga : g a = 0) :
    ApproxAt n a (fun x => 1 / (1 - g x)) (fun x => ∑ i ∈ range (n + 1), TP g n a x ^ i) := by
  obtain ⟨L, hL0, hL⟩ := lipschitz_near hg a
  -- Step 1: the geometric series in `g` itself
  have step1 : ApproxAt n a (fun x => 1 / (1 - g x)) (fun x => ∑ i ∈ range (n + 1), g x ^ i) := by
    refine ⟨2 * L ^ (n + 1), min 1 (1 / (2 * (L + 1))), by positivity,
      lt_min one_pos (by positivity), fun x hx => ?_⟩
    have hx1 : |x - a| ≤ 1 := le_trans hx (min_le_left _ _)
    have hx2 : |x - a| ≤ 1 / (2 * (L + 1)) := le_trans hx (min_le_right _ _)
    have hgx : |g x| ≤ L * |x - a| := by simpa [hga] using hL x hx1
    have hhalf : |g x| ≤ 1 / 2 := by
      refine hgx.trans ?_
      have h1 : L * |x - a| ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hx2 hL0
      have h2 : L * (1 / (2 * (L + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hg1 : (1:ℝ) / 2 ≤ |1 - g x| := by
      have := abs_le.mp hhalf
      rw [abs_le] at *
      rcases le_or_gt (g x) 0 with h | h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith [this.2])]; linarith [this.2]
    have hne : (1:ℝ) - g x ≠ 0 := by
      intro h; rw [h, abs_zero] at hg1; linarith
    have hid : 1 / (1 - g x) - ∑ i ∈ range (n + 1), g x ^ i =
        g x ^ (n + 1) / (1 - g x) := by
      have hgs := geom_sum_mul (g x) (n + 1)
      have hinv : (1 / (1 - g x)) * (1 - g x) = 1 := by field_simp
      have key : (1 / (1 - g x) - ∑ i ∈ range (n + 1), g x ^ i) * (1 - g x) =
          g x ^ (n + 1) := by
        calc (1 / (1 - g x) - ∑ i ∈ range (n + 1), g x ^ i) * (1 - g x)
            = (1 / (1 - g x)) * (1 - g x) -
              (∑ i ∈ range (n + 1), g x ^ i) * (1 - g x) := by ring
          _ = 1 - (∑ i ∈ range (n + 1), g x ^ i) * (1 - g x) := by rw [hinv]
          _ = g x ^ (n + 1) := by linear_combination hgs
      rw [eq_div_iff hne]
      exact key
    rw [hid, abs_div, abs_pow]
    have hnum : |g x| ^ (n + 1) ≤ L ^ (n + 1) * |x - a| ^ (n + 1) := by
      calc |g x| ^ (n + 1) ≤ (L * |x - a|) ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hgx _
        _ = L ^ (n + 1) * |x - a| ^ (n + 1) := by rw [mul_pow]
    rw [div_le_iff₀ (by linarith)]
    have h2 : (0:ℝ) ≤ L ^ (n + 1) * |x - a| ^ (n + 1) := by positivity
    nlinarith [abs_nonneg (1 - g x)]
  -- Step 2: replace `g` by `P_{n,a,g}` via Problem 9(c)
  have hcont_g : Continuous g := (hg 0).continuous
  have hcontP : Continuous (TP g n a) := by
    simp only [TP, Spivak.Chapter20.polyA]
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).pow i)
  have hR : ApproxAt n a (fun x => g x - TP g n a x) (fun _ => 0) := by
    obtain ⟨C, δ, hC, hδ, hb⟩ := TP_approx hg n a
    exact ⟨C, δ, hC, hδ, fun x hx => by simpa using hb x hx⟩
  have step2 : ApproxAt n a (fun x => ∑ i ∈ range (n + 1), g x ^ i)
      (fun x => ∑ i ∈ range (n + 1), TP g n a x ^ i) := by
    have h := problem9_c_approx (p := fun y => ∑ i ∈ range (n + 1), (1:ℝ) * y ^ i)
      (q := TP g n a) (R := fun x => g x - TP g n a x) (n := n) (m := n) (a := a)
      (c := fun _ => 1) (fun y => rfl) hcontP.continuousAt
      (hcont_g.continuousAt.sub hcontP.continuousAt) hR
    have e1 : (fun x => ∑ i ∈ range (n + 1), (1:ℝ) * (TP g n a x + (g x - TP g n a x)) ^ i) =
        fun x => ∑ i ∈ range (n + 1), g x ^ i := by
      funext x
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul]
      congr 1
      ring
    have e2 : (fun x => ∑ i ∈ range (n + 1), (1:ℝ) * TP g n a x ^ i) =
        fun x => ∑ i ∈ range (n + 1), TP g n a x ^ i := by
      funext x; exact Finset.sum_congr rfl fun i _ => one_mul _
    rw [e1, e2] at h
    exact h
  exact step1.trans step2

/-! ## Basic approximations at `0` -/

theorem approxAt_zero {n : ℕ} {f P : ℝ → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (h : ∀ x : ℝ, |x| ≤ δ → |f x - P x| ≤ C * |x| ^ (n + 1)) : ApproxAt n 0 f P :=
  ⟨C, δ, hC, hδ, fun x hx => by
    rw [sub_zero] at hx ⊢; exact h x hx⟩

theorem ApproxAt.congr_right {n : ℕ} {a : ℝ} {f P Q : ℝ → ℝ} (h : ApproxAt n a f P)
    (e : ∀ x, P x = Q x) : ApproxAt n a f Q := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  exact ⟨C, δ, hC, hδ, fun x hx => by rw [← e]; exact hb x hx⟩

theorem ApproxAt.congr_left {n : ℕ} {a : ℝ} {f g P : ℝ → ℝ} (h : ApproxAt n a f P)
    (e : ∀ x, f x = g x) : ApproxAt n a g P := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  exact ⟨C, δ, hC, hδ, fun x hx => by rw [← e]; exact hb x hx⟩

theorem approx_exp (m : ℕ) :
    ApproxAt m 0 Real.exp (fun x => ∑ k ∈ range (m + 1), x ^ k / (k.factorial : ℝ)) := by
  refine approxAt_zero (C := Real.exp 1 / (m + 1).factorial) (δ := 1) (by positivity) one_pos
    fun x hx => ?_
  have hb := Spivak.Chapter20.remainder_bound (F := Spivak.Chapter20.expD) (n := m) (a := 0)
    (x := x) (M := Real.exp 1) Spivak.Chapter20.expD_deriv.on
    (fun t ht => by
      simp only [Spivak.Chapter20.expD]
      rw [abs_of_pos (Real.exp_pos t)]
      refine Real.exp_le_exp.mpr ?_
      rw [abs_le] at hx
      rcases le_total (0:ℝ) x with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.2, hx.2]
      · rw [uIcc_of_ge h] at ht; linarith [ht.2])
  rw [Spivak.Chapter20.remainder, Spivak.Chapter20.taylor_exp] at hb
  simp only [Spivak.Chapter20.expD, sub_zero] at hb
  refine hb.trans (le_of_eq ?_)
  ring

theorem approx_sin (m : ℕ) :
    ApproxAt (2 * m + 2) 0 Real.sin
      (fun x => ∑ i ∈ range (m + 1), (-1:ℝ) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) := by
  refine approxAt_zero (C := 1 / ((2 * m + 3).factorial : ℝ)) (δ := 1) (by positivity) one_pos
    fun x hx => ?_
  refine (Spivak.Chapter20.sin_error' m x).trans (le_of_eq ?_)
  rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega]
  ring

theorem approx_cos (m : ℕ) :
    ApproxAt (2 * m + 1) 0 Real.cos
      (fun x => ∑ i ∈ range (m + 1), (-1:ℝ) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ)) := by
  refine approxAt_zero (C := 1 / ((2 * m + 2).factorial : ℝ)) (δ := 1) (by positivity) one_pos
    fun x hx => ?_
  refine (Spivak.Chapter20.cos_error' m x).trans (le_of_eq ?_)
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
  ring

theorem approx_arctan (m : ℕ) :
    ApproxAt (2 * m + 2) 0 Real.arctan
      (fun x => ∑ i ∈ range (m + 1), (-1:ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℝ)) := by
  refine approxAt_zero (C := 1 / (2 * m + 3 : ℝ)) (δ := 1) (by positivity) one_pos fun x hx => ?_
  refine (Spivak.Chapter20.arctan_error m x).trans (le_of_eq ?_)
  rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega]
  ring

/-- `1/(1+x) = 1 - x + x² - ⋯ + (-1)ᵐxᵐ + O(xᵐ⁺¹)`. -/
theorem approx_inv_one_add (m : ℕ) :
    ApproxAt m 0 (fun x => 1 / (1 + x)) (fun x => ∑ i ∈ range (m + 1), (-1:ℝ) ^ i * x ^ i) := by
  refine approxAt_zero (C := 2) (δ := 1 / 2) (by norm_num) (by norm_num) fun x hx => ?_
  have habs : |x| ≤ 1 / 2 := hx
  have hx1 : (1:ℝ) / 2 ≤ 1 + x := by rw [abs_le] at habs; linarith [habs.1]
  have hne : (1:ℝ) + x ≠ 0 := by linarith
  have hgs := geom_sum_mul (-x) (m + 1)
  have hsum : ∑ i ∈ range (m + 1), (-1:ℝ) ^ i * x ^ i = ∑ i ∈ range (m + 1), (-x) ^ i :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [hsum]
  have hid : 1 / (1 + x) - ∑ i ∈ range (m + 1), (-x) ^ i = (-x) ^ (m + 1) / (1 + x) := by
    have hinv : (1 / (1 + x)) * (1 + x) = 1 := by field_simp
    rw [eq_div_iff hne]
    calc (1 / (1 + x) - ∑ i ∈ range (m + 1), (-x) ^ i) * (1 + x)
        = (1 / (1 + x)) * (1 + x) - (∑ i ∈ range (m + 1), (-x) ^ i) * (1 + x) := by ring
      _ = 1 - (∑ i ∈ range (m + 1), (-x) ^ i) * (1 + x) := by rw [hinv]
      _ = (-x) ^ (m + 1) := by linear_combination hgs
  rw [hid, abs_div, abs_pow, abs_neg, abs_of_pos (by linarith : (0:ℝ) < 1 + x)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (abs_nonneg x) (m + 1)]

/-- Rescaling the variable. -/
theorem ApproxAt.comp_mul {n : ℕ} {f P : ℝ → ℝ} (h : ApproxAt n 0 f P) (c : ℝ) :
    ApproxAt n 0 (fun x => f (c * x)) (fun x => P (c * x)) := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  refine approxAt_zero (C := C * |c| ^ (n + 1)) (δ := δ / (|c| + 1)) (by positivity)
    (by positivity) fun x hx => ?_
  have hcx : |c * x| ≤ δ := by
    rw [abs_mul]
    have h1 : |c| * |x| ≤ |c| * (δ / (|c| + 1)) := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
    have h2 : |c| * (δ / (|c| + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [hδ.le, abs_nonneg c]
    linarith
  have := hb (c * x) (by rw [sub_zero]; exact hcx)
  rw [sub_zero] at this
  refine this.trans (le_of_eq ?_)
  rw [abs_mul, mul_pow]
  ring

/-- Substituting `x²`. -/
theorem ApproxAt.comp_sq {n : ℕ} {f P : ℝ → ℝ} (h : ApproxAt n 0 f P) :
    ApproxAt (2 * n + 1) 0 (fun x => f (x ^ 2)) (fun x => P (x ^ 2)) := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  refine approxAt_zero (C := C) (δ := min δ 1) (hC) (lt_min hδ one_pos) fun x hx => ?_
  have hx1 : |x| ≤ δ := le_trans hx (min_le_left _ _)
  have hx2 : |x| ≤ 1 := le_trans hx (min_le_right _ _)
  have hsq : |x ^ 2| ≤ δ := by
    rw [abs_pow]
    calc |x| ^ 2 ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) hx2 (by omega)
      _ = |x| := pow_one _
      _ ≤ δ := hx1
  have := hb (x ^ 2) (by rw [sub_zero]; exact hsq)
  rw [sub_zero] at this
  refine this.trans (le_of_eq ?_)
  rw [abs_pow, ← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]

/-! ## Problem 10: explicit Taylor polynomials at `0` -/

theorem approxAt_of_factor0 {n : ℕ} {P Q r : ℝ → ℝ} (hr : Continuous r)
    (h : ∀ x, P x - Q x = x ^ (n + 1) * r x) : ApproxAt n 0 P Q :=
  approxAt_of_factor hr fun x => by rw [sub_zero]; exact h x

theorem sum_exp3 (x : ℝ) : ∑ k ∈ range 4, x ^ k / (k.factorial : ℝ) =
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_exp4 (x : ℝ) : ∑ k ∈ range 5, x ^ k / (k.factorial : ℝ) =
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_exp5 (x : ℝ) : ∑ k ∈ range 6, x ^ k / (k.factorial : ℝ) =
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_exp6 (x : ℝ) : ∑ k ∈ range 7, x ^ k / (k.factorial : ℝ) =
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_sin3 (x : ℝ) :
    ∑ i ∈ range 2, (-1:ℝ) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) =
      x - x ^ 3 / 6 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_sin5 (x : ℝ) :
    ∑ i ∈ range 3, (-1:ℝ) ^ i * x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) =
      x - x ^ 3 / 6 + x ^ 5 / 120 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_cos2 (x : ℝ) :
    ∑ i ∈ range 2, (-1:ℝ) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ) = 1 - x ^ 2 / 2 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_cos4 (x : ℝ) :
    ∑ i ∈ range 3, (-1:ℝ) ^ i * x ^ (2 * i) / ((2 * i).factorial : ℝ) =
      1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  simp [Finset.sum_range_succ, Nat.factorial]; try ring

theorem sum_arctan3 (x : ℝ) :
    ∑ i ∈ range 2, (-1:ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1 : ℝ) = x - x ^ 3 / 3 := by
  simp [Finset.sum_range_succ]; try ring

/-- The approximations used below, in explicit form. -/
theorem approx_exp3 : ApproxAt 3 0 Real.exp (fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6) :=
  (approx_exp 3).congr_right sum_exp3

theorem approx_exp5 : ApproxAt 5 0 Real.exp
    (fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) :=
  (approx_exp 5).congr_right sum_exp5

theorem approx_exp6 : ApproxAt 6 0 Real.exp
    (fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720) :=
  (approx_exp 6).congr_right sum_exp6

theorem approx_exp2x4 : ApproxAt 4 0 (fun x => Real.exp (2 * x))
    (fun x => 1 + 2 * x + 2 * x ^ 2 + 4 * x ^ 3 / 3 + 2 * x ^ 4 / 3) :=
  ((approx_exp 4).comp_mul 2).congr_right fun x => by rw [sum_exp4]; ring

theorem approx_sin3 : ApproxAt 4 0 Real.sin (fun x => x - x ^ 3 / 6) :=
  (approx_sin 1).congr_right sum_sin3

theorem approx_sin5 : ApproxAt 5 0 Real.sin (fun x => x - x ^ 3 / 6 + x ^ 5 / 120) :=
  ((approx_sin 2).mono (by omega)).congr_right sum_sin5

theorem approx_cos2 : ApproxAt 3 0 Real.cos (fun x => 1 - x ^ 2 / 2) :=
  (approx_cos 1).congr_right sum_cos2

theorem approx_cos4 : ApproxAt 5 0 Real.cos (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24) :=
  (approx_cos 2).congr_right sum_cos4

theorem approx_cos2x4 : ApproxAt 5 0 (fun x => Real.cos (2 * x))
    (fun x => 1 - 2 * x ^ 2 + 2 * x ^ 4 / 3) :=
  (approx_cos4.comp_mul 2).congr_right fun x => by ring

theorem approx_arctan3 : ApproxAt 4 0 Real.arctan (fun x => x - x ^ 3 / 3) :=
  (approx_arctan 1).congr_right sum_arctan3

/-- `cos x ≥ 1/3` for `|x| ≤ 1`. -/
theorem cos_ge_third {x : ℝ} (hx : |x| ≤ 1) : (1:ℝ) / 3 ≤ Real.cos x := by
  have h := Spivak.Chapter20.cos_error 1 x
  rw [sum_cos2] at h
  have hf : (((2 * 1 + 1 : ℕ)).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf, show 2 * 1 + 1 = 3 from rfl] at h
  rw [abs_le] at h
  have h1 : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have h2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  linarith [h.1]

/-- **Problem 10(a)**: `P_{5, eˣ + sin x}(x) = 1 + 2x + x²/2 + x⁴/24 + x⁵/60`. -/
theorem problem10_a : ApproxAt 5 0 (fun x => Real.exp x + Real.sin x)
    (fun x => 1 + 2 * x + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 5 / 60) :=
  (approx_exp5.add approx_sin5).congr_right fun x => by ring

/-- **Problem 10(b)**: `P_{5, eˣ sin x}(x) = x + x² + x³/3 - x⁵/30`. -/
theorem problem10_b : ApproxAt 5 0 (fun x => Real.exp x * Real.sin x)
    (fun x => x + x ^ 2 + x ^ 3 / 3 - x ^ 5 / 30) := by
  have hm := approx_exp5.mul approx_sin5 (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  refine hm.trans (approxAt_of_factor0 (Q := fun x => x + x ^ 2 + x ^ 3 / 3 - x ^ 5 / 30)
    (r := fun x => -(1/90) - x / 360 + x ^ 3 / 2880 + x ^ 4 / 14400) (by fun_prop)
    (fun x => by ring))

/-- **Problem 10(c)**: `P_{5, tan}(x) = x + x³/3 + 2x⁵/15`. -/
theorem problem10_c : ApproxAt 5 0 Real.tan (fun x => x + x ^ 3 / 3 + 2 * x ^ 5 / 15) := by
  have hT : ApproxAt 5 0 (fun x => x + x ^ 3 / 3 + 2 * x ^ 5 / 15)
      (fun x => x + x ^ 3 / 3 + 2 * x ^ 5 / 15) := ApproxAt.refl _ _ _
  have hTcos := hT.mul approx_cos4 (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  have hnum0 := (approx_sin5.sub hTcos).trans
    (approxAt_of_factor0 (Q := fun _ => (0:ℝ))
      (r := fun x => 19 * x / 360 - x ^ 3 / 180) (by fun_prop) (fun x => by ring))
  obtain ⟨C, δ, hC, hδ, hb⟩ := hnum0
  refine approxAt_zero (C := 3 * C) (δ := min δ 1) (by positivity) (lt_min hδ one_pos)
    fun x hx => ?_
  show |Real.tan x - (x + x ^ 3 / 3 + 2 * x ^ 5 / 15)| ≤ 3 * C * |x| ^ 6
  have hx1 : |x| ≤ δ := le_trans hx (min_le_left _ _)
  have hx2 : |x| ≤ 1 := le_trans hx (min_le_right _ _)
  have hc3 := cos_ge_third hx2
  have hcne : Real.cos x ≠ 0 := by intro h; rw [h] at hc3; linarith
  have he : Real.tan x - (x + x ^ 3 / 3 + 2 * x ^ 5 / 15) =
      (Real.sin x - (x + x ^ 3 / 3 + 2 * x ^ 5 / 15) * Real.cos x) / Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [he, abs_div, abs_of_pos (by linarith : (0:ℝ) < Real.cos x),
    div_le_iff₀ (by linarith : (0:ℝ) < Real.cos x)]
  have hnb : |Real.sin x - (x + x ^ 3 / 3 + 2 * x ^ 5 / 15) * Real.cos x| ≤ C * |x| ^ 6 := by
    have := hb x (by rw [sub_zero]; exact hx1)
    simpa using this
  have h0 : (0:ℝ) ≤ C * |x| ^ 6 := by positivity
  have h1 : (0:ℝ) ≤ 3 * Real.cos x - 1 := by linarith
  nlinarith [mul_nonneg h0 h1]

/-- **Problem 10(d)**: `P_{4, e²ˣ cos x}(x) = 1 + 2x + 3x²/2 + x³/3 - 7x⁴/24`. -/
theorem problem10_d : ApproxAt 4 0 (fun x => Real.exp (2 * x) * Real.cos x)
    (fun x => 1 + 2 * x + 3 * x ^ 2 / 2 + x ^ 3 / 3 - 7 * x ^ 4 / 24) := by
  have hcos : ApproxAt 4 0 Real.cos (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24) :=
    approx_cos4.mono (by omega)
  have hm := approx_exp2x4.mul hcos (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  refine hm.trans (approxAt_of_factor0
    (Q := fun x => 1 + 2 * x + 3 * x ^ 2 / 2 + x ^ 3 / 3 - 7 * x ^ 4 / 24)
    (r := fun x => -(7/12) - x / 4 + x ^ 2 / 18 + x ^ 3 / 36) (by fun_prop) (fun x => by ring))

/-- **Problem 10(e)**: `P_{5, sin x / cos 2x}(x) = x + 11x³/6 + 361x⁵/120`. -/
theorem problem10_e : ApproxAt 5 0 (fun x => Real.sin x / Real.cos (2 * x))
    (fun x => x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120) := by
  have hT : ApproxAt 5 0 (fun x => x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120)
      (fun x => x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120) := ApproxAt.refl _ _ _
  have hTcos := hT.mul approx_cos2x4 (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  have hnum0 := (approx_sin5.sub hTcos).trans
    (approxAt_of_factor0 (Q := fun _ => (0:ℝ))
      (r := fun x => 863 * x / 180 - 361 * x ^ 3 / 180) (by fun_prop) (fun x => by ring))
  obtain ⟨C, δ, hC, hδ, hb⟩ := hnum0
  refine approxAt_zero (C := 3 * C) (δ := min δ (1 / 2)) (by positivity)
    (lt_min hδ (by norm_num)) fun x hx => ?_
  show |Real.sin x / Real.cos (2 * x) - (x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120)| ≤ 3 * C * |x| ^ 6
  have hx1 : |x| ≤ δ := le_trans hx (min_le_left _ _)
  have hx2 : |x| ≤ 1 / 2 := le_trans hx (min_le_right _ _)
  have habs2 : |2 * x| = 2 * |x| := by rw [abs_mul]; norm_num
  have h2x : |2 * x| ≤ 1 := by rw [habs2]; linarith
  have hc3 := cos_ge_third h2x
  have hcne : Real.cos (2 * x) ≠ 0 := by intro h; rw [h] at hc3; linarith
  have he : Real.sin x / Real.cos (2 * x) - (x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120) =
      (Real.sin x - (x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120) * Real.cos (2 * x)) /
        Real.cos (2 * x) := by field_simp
  rw [he, abs_div, abs_of_pos (by linarith : (0:ℝ) < Real.cos (2 * x)),
    div_le_iff₀ (by linarith : (0:ℝ) < Real.cos (2 * x))]
  have hnb : |Real.sin x - (x + 11 * x ^ 3 / 6 + 361 * x ^ 5 / 120) * Real.cos (2 * x)| ≤
      C * |x| ^ 6 := by
    have := hb x (by rw [sub_zero]; exact hx1)
    simpa using this
  have h0 : (0:ℝ) ≤ C * |x| ^ 6 := by positivity
  have h1 : (0:ℝ) ≤ 3 * Real.cos (2 * x) - 1 := by linarith
  nlinarith [mul_nonneg h0 h1]

/-- **Problem 10(f)**: `P_{6, x³/[(1+x²)eˣ]}(x) = x³ - x⁴ - x⁵/2 + 5x⁶/6`. -/
theorem problem10_f : ApproxAt 6 0 (fun x => x ^ 3 / ((1 + x ^ 2) * Real.exp x))
    (fun x => x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6) := by
  have hone : ApproxAt 6 0 (fun x : ℝ => 1 + x ^ 2) (fun x : ℝ => 1 + x ^ 2) :=
    ApproxAt.refl _ _ _
  have hG := hone.mul approx_exp6 (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  have hT : ApproxAt 6 0 (fun x : ℝ => x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6)
      (fun x : ℝ => x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6) := ApproxAt.refl _ _ _
  have hTG := hT.mul hG (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  have hx3 : ApproxAt 6 0 (fun x : ℝ => x ^ 3) (fun x : ℝ => x ^ 3) := ApproxAt.refl _ _ _
  have hnum0 := (hx3.sub hTG).trans (approxAt_of_factor0 (Q := fun _ => (0:ℝ))
    (r := fun x => 13/24 - 3 * x / 10 - 41 * x ^ 2 / 72 - 79 * x ^ 3 / 240 -
      169 * x ^ 4 / 1440 - 131 * x ^ 5 / 4320 - x ^ 6 / 160 - x ^ 7 / 864)
    (by fun_prop) (fun x => by ring))
  obtain ⟨C, δ, hC, hδ, hb⟩ := hnum0
  refine approxAt_zero (C := 3 * C) (δ := min δ 1) (by positivity) (lt_min hδ one_pos)
    fun x hx => ?_
  show |x ^ 3 / ((1 + x ^ 2) * Real.exp x) - (x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6)| ≤
    3 * C * |x| ^ 7
  have hx1 : |x| ≤ δ := le_trans hx (min_le_left _ _)
  have hx2 : |x| ≤ 1 := le_trans hx (min_le_right _ _)
  have hxge : -1 ≤ x := by rw [abs_le] at hx2; linarith [hx2.1]
  have hE : (1:ℝ) / 3 ≤ Real.exp x := by
    have h1 : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.mpr hxge
    have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h4 : (1:ℝ) / 3 < (Real.exp 1)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      rw [show (1:ℝ) / 3 = 3⁻¹ by norm_num, inv_inv]
      exact h3
    rw [h2] at h1
    linarith
  have hG3 : (1:ℝ) / 3 ≤ (1 + x ^ 2) * Real.exp x := by
    nlinarith [sq_nonneg x, Real.exp_pos x]
  have hGne : (1 + x ^ 2) * Real.exp x ≠ 0 := by intro h; rw [h] at hG3; linarith
  have he : x ^ 3 / ((1 + x ^ 2) * Real.exp x) -
      (x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6) =
      (x ^ 3 - (x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6) * ((1 + x ^ 2) * Real.exp x)) /
        ((1 + x ^ 2) * Real.exp x) := by field_simp
  rw [he, abs_div, abs_of_pos (by linarith : (0:ℝ) < (1 + x ^ 2) * Real.exp x),
    div_le_iff₀ (by linarith : (0:ℝ) < (1 + x ^ 2) * Real.exp x)]
  have hnb : |x ^ 3 - (x ^ 3 - x ^ 4 - x ^ 5 / 2 + 5 * x ^ 6 / 6) *
      ((1 + x ^ 2) * Real.exp x)| ≤ C * |x| ^ 7 := by
    have := hb x (by rw [sub_zero]; exact hx1)
    simpa using this
  have h0 : (0:ℝ) ≤ C * |x| ^ 7 := by positivity
  have h1 : (0:ℝ) ≤ 3 * ((1 + x ^ 2) * Real.exp x) - 1 := by linarith
  nlinarith [mul_nonneg h0 h1]

/-! ## Problem 11: limits computed with Taylor polynomials -/

/-- If `N(x) = c·xᵐ + O(xᵐ⁺¹)` then `N(x)/xᵐ → c`. -/
theorem tendsto_div_pow {N : ℝ → ℝ} {c : ℝ} {m : ℕ}
    (h : ApproxAt m 0 N (fun x => c * x ^ m)) :
    ApproachesLimit (fun x => N x / x ^ m) 0 c := by
  obtain ⟨C, δ, hC, hδ, hb⟩ := h
  intro ε hε
  refine ⟨min δ (ε / (C + 1)), by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  have hx1 : |x| ≤ δ := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
  have hx2 : |x| < ε / (C + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have hxne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx0; exact lt_irrefl 0 hx0
  have hpow : (0:ℝ) < |x| ^ m := by positivity
  have hb' : |N x - c * x ^ m| ≤ C * |x| ^ (m + 1) := by
    have := hb x (by rw [sub_zero]; exact hx1)
    simpa using this
  have he : N x / x ^ m - c = (N x - c * x ^ m) / x ^ m := by
    field_simp
  rw [he, abs_div, abs_pow, div_lt_iff₀ hpow]
  have hCx : C * |x| < ε := by
    rw [lt_div_iff₀ (by positivity)] at hx2
    nlinarith [abs_nonneg x]
  calc |N x - c * x ^ m| ≤ C * |x| ^ (m + 1) := hb'
    _ = C * |x| * |x| ^ m := by rw [pow_succ]; ring
    _ < ε * |x| ^ m := by exact mul_lt_mul_of_pos_right hCx hpow

/-- The basic device of Problem 11: a quotient of two functions with the same leading
behaviour `c·xᵐ`, `d·xᵐ` tends to `c/d`. -/
theorem limit_ratio {N D : ℝ → ℝ} {c d : ℝ} {m : ℕ} (hd : d ≠ 0)
    (hN : ApproxAt m 0 N (fun x => c * x ^ m)) (hD : ApproxAt m 0 D (fun x => d * x ^ m)) :
    ApproachesLimit (fun x => N x / D x) 0 (c / d) := by
  have h := Spivak.Chapter05.theorem2_div (tendsto_div_pow hN) (tendsto_div_pow hD) hd
  refine Spivak.Chapter05.problem11 (δ₀ := 1) one_pos (fun x hx0 _ => ?_) h
  show N x / x ^ m / (D x / x ^ m) = N x / D x
  rw [sub_zero] at hx0
  have hxne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx0; exact lt_irrefl 0 hx0
  have hpow : (x : ℝ) ^ m ≠ 0 := pow_ne_zero _ hxne
  rcases eq_or_ne (D x) 0 with hD0 | hD0
  · rw [hD0]; simp
  · field_simp

theorem approx_sinsq : ApproxAt 4 0 (fun x => Real.sin x ^ 2)
    (fun x => (x - x ^ 3 / 6) ^ 2) := by
  have h := approx_sin3.mul approx_sin3 (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  exact (h.congr_left fun x => by ring).congr_right fun x => by ring

theorem approx_num_c : ApproxAt 4 0 (fun x => x ^ 2 - Real.sin x ^ 2)
    (fun x => (1/3 : ℝ) * x ^ 4) := by
  have h := (ApproxAt.refl 4 0 (fun x : ℝ => x ^ 2)).sub approx_sinsq
  exact h.trans (approxAt_of_factor0 (Q := fun x => (1/3 : ℝ) * x ^ 4)
    (r := fun x => -(x / 36)) (by fun_prop) (fun x => by ring))

theorem approx_den_c : ApproxAt 4 0 (fun x => x ^ 2 * Real.sin x ^ 2)
    (fun x => (1 : ℝ) * x ^ 4) := by
  have h := (ApproxAt.refl 4 0 (fun x : ℝ => x ^ 2)).mul approx_sinsq
    (bddNear_of_continuous (by fun_prop) 0) (bddNear_of_continuous (by fun_prop) 0)
  exact h.trans (approxAt_of_factor0 (Q := fun x => (1 : ℝ) * x ^ 4)
    (r := fun x => -(x / 3) + x ^ 3 / 36) (by fun_prop) (fun x => by ring))

theorem approx_one_sub_cos_sq : ApproxAt 4 0 (fun x => 1 - Real.cos (x ^ 2))
    (fun x => (1/2 : ℝ) * x ^ 4) := by
  have h0 : ApproxAt 7 0 (fun x => Real.cos (x ^ 2)) (fun x => 1 - (x ^ 2) ^ 2 / 2) :=
    approx_cos2.comp_sq
  have h1 : ApproxAt 4 0 (fun x => Real.cos (x ^ 2)) (fun x => 1 - (x ^ 2) ^ 2 / 2) :=
    h0.mono (by omega)
  exact ((ApproxAt.refl 4 0 (fun _ : ℝ => (1:ℝ))).sub h1).congr_right fun x => by ring

/-- `sin x ≠ 0` for `0 < |x| < 1`. -/
theorem sin_ne_zero_of_abs_lt_one {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) : Real.sin x ≠ 0 := by
  rw [abs_lt] at hx
  rcases lt_trichotomy x 0 with h | h | h
  · have := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith [Real.pi_gt_three, hx.1])
    linarith
  · exact absurd h hx0
  · have := Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_gt_three, hx.2])
    linarith

/-- **Problem 11(a)**: `lim_{x→0} (eˣ - 1 - x - x²/2)/(x - sin x) = 1`. -/
theorem problem11_a :
    ApproachesLimit (fun x => (Real.exp x - 1 - x - x ^ 2 / 2) / (x - Real.sin x)) 0 1 := by
  have hN : ApproxAt 3 0 (fun x => Real.exp x - 1 - x - x ^ 2 / 2)
      (fun x => (1/6 : ℝ) * x ^ 3) := by
    have h := approx_exp3.sub (ApproxAt.refl 3 0 (fun x : ℝ => 1 + x + x ^ 2 / 2))
    exact (h.congr_left fun x => by ring).congr_right fun x => by ring
  have hsin : ApproxAt 3 0 Real.sin (fun x => x - x ^ 3 / 6) := approx_sin3.mono (by omega)
  have hD : ApproxAt 3 0 (fun x => x - Real.sin x) (fun x => (1/6 : ℝ) * x ^ 3) :=
    ((ApproxAt.refl 3 0 (fun x : ℝ => x)).sub hsin).congr_right fun x => by ring
  have h := limit_ratio (by norm_num : (1/6 : ℝ) ≠ 0) hN hD
  norm_num at h
  exact h

/-- **Problem 11(b)**: `lim_{x→0} (eˣ/(1+x) - 1 - x²/2)/(x - sin x) = -2`. -/
theorem problem11_b :
    ApproachesLimit
      (fun x => (Real.exp x / (1 + x) - 1 - x ^ 2 / 2) / (x - Real.sin x)) 0 (-2) := by
  have hinv : ApproxAt 3 0 (fun x => 1 / (1 + x)) (fun x => 1 - x + x ^ 2 - x ^ 3) :=
    (approx_inv_one_add 3).congr_right fun x => by
      simp [Finset.sum_range_succ]; ring
  have hm := approx_exp3.mul hinv (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  have hq : ApproxAt 3 0 (fun x => Real.exp x / (1 + x))
      (fun x => 1 + x ^ 2 / 2 - x ^ 3 / 3) := by
    refine (hm.congr_left fun x => by rw [mul_one_div]).trans ?_
    exact approxAt_of_factor0 (Q := fun x => 1 + x ^ 2 / 2 - x ^ 3 / 3)
      (r := fun x => -(2/3) - x / 3 - x ^ 2 / 6) (by fun_prop) (fun x => by ring)
  have hN : ApproxAt 3 0 (fun x => Real.exp x / (1 + x) - 1 - x ^ 2 / 2)
      (fun x => (-(1/3) : ℝ) * x ^ 3) := by
    have h := hq.sub (ApproxAt.refl 3 0 (fun x : ℝ => 1 + x ^ 2 / 2))
    exact (h.congr_left fun x => by ring).congr_right fun x => by ring
  have hsin : ApproxAt 3 0 Real.sin (fun x => x - x ^ 3 / 6) := approx_sin3.mono (by omega)
  have hD : ApproxAt 3 0 (fun x => x - Real.sin x) (fun x => (1/6 : ℝ) * x ^ 3) :=
    ((ApproxAt.refl 3 0 (fun x : ℝ => x)).sub hsin).congr_right fun x => by ring
  have h := limit_ratio (by norm_num : (1/6 : ℝ) ≠ 0) hN hD
  norm_num at h
  exact h

/-- **Problem 11(c)**: `lim_{x→0} (1/sin²x - 1/x²) = 1/3`. -/
theorem problem11_c :
    ApproachesLimit (fun x => 1 / Real.sin x ^ 2 - 1 / x ^ 2) 0 (1/3) := by
  have h := limit_ratio (by norm_num : (1:ℝ) ≠ 0) approx_num_c approx_den_c
  rw [div_one] at h
  refine Spivak.Chapter05.problem11 (δ₀ := 1) one_pos (fun x hx0 hx1 => ?_) h
  rw [sub_zero] at hx0 hx1
  have hxne : x ≠ 0 := fun hh => by rw [hh, abs_zero] at hx0; exact lt_irrefl 0 hx0
  have hs := sin_ne_zero_of_abs_lt_one hxne hx1
  show (x ^ 2 - Real.sin x ^ 2) / (x ^ 2 * Real.sin x ^ 2) = 1 / Real.sin x ^ 2 - 1 / x ^ 2
  field_simp

/-- **Problem 11(d)**: `lim_{x→0} (1 - cos(x²))/(x² sin²x) = 1/2`. -/
theorem problem11_d :
    ApproachesLimit (fun x => (1 - Real.cos (x ^ 2)) / (x ^ 2 * Real.sin x ^ 2)) 0 (1/2) := by
  have h := limit_ratio (by norm_num : (1:ℝ) ≠ 0) approx_one_sub_cos_sq approx_den_c
  rw [div_one] at h
  exact h

/-- **Problem 11(e)**: `lim_{x→0} (1/sin²x - 1/sin(x²)) = 1/3`. -/
theorem problem11_e :
    ApproachesLimit (fun x => 1 / Real.sin x ^ 2 - 1 / Real.sin (x ^ 2)) 0 (1/3) := by
  have hsx2 : ApproxAt 4 0 (fun x => Real.sin (x ^ 2)) (fun x => x ^ 2 - (x ^ 2) ^ 3 / 6) :=
    (approx_sin3.comp_sq).mono (by omega)
  have hN : ApproxAt 4 0 (fun x => Real.sin (x ^ 2) - Real.sin x ^ 2)
      (fun x => (1/3 : ℝ) * x ^ 4) :=
    (hsx2.sub approx_sinsq).trans (approxAt_of_factor0 (Q := fun x => (1/3 : ℝ) * x ^ 4)
      (r := fun x => -(7 * x / 36)) (by fun_prop) (fun x => by ring))
  have hD : ApproxAt 4 0 (fun x => Real.sin x ^ 2 * Real.sin (x ^ 2))
      (fun x => (1 : ℝ) * x ^ 4) :=
    (approx_sinsq.mul hsx2 (bddNear_of_continuous (by fun_prop) 0)
      (bddNear_of_continuous (by fun_prop) 0)).trans
      (approxAt_of_factor0 (Q := fun x => (1 : ℝ) * x ^ 4)
        (r := fun x => -(x / 3) - 5 * x ^ 3 / 36 + x ^ 5 / 18 - x ^ 7 / 216)
        (by fun_prop) (fun x => by ring))
  have h := limit_ratio (by norm_num : (1:ℝ) ≠ 0) hN hD
  rw [div_one] at h
  refine Spivak.Chapter05.problem11 (δ₀ := 1) one_pos (fun x hx0 hx1 => ?_) h
  rw [sub_zero] at hx0 hx1
  have hxne : x ≠ 0 := fun hh => by rw [hh, abs_zero] at hx0; exact lt_irrefl 0 hx0
  have hs := sin_ne_zero_of_abs_lt_one hxne hx1
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero _ hxne
  have hs2 : Real.sin (x ^ 2) ≠ 0 := by
    refine sin_ne_zero_of_abs_lt_one hx2ne ?_
    rw [abs_pow]
    calc |x| ^ 2 ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) hx1.le (by omega)
      _ = |x| := pow_one _
      _ < 1 := hx1
  show (Real.sin (x ^ 2) - Real.sin x ^ 2) / (Real.sin x ^ 2 * Real.sin (x ^ 2)) =
    1 / Real.sin x ^ 2 - 1 / Real.sin (x ^ 2)
  field_simp

/-- **Problem 11(f)**: `lim_{x→0} ((sin x)(arctan x) - x²)/(1 - cos(x²)) = -1`. -/
theorem problem11_f :
    ApproachesLimit
      (fun x => (Real.sin x * Real.arctan x - x ^ 2) / (1 - Real.cos (x ^ 2))) 0 (-1) := by
  have hm := approx_sin3.mul approx_arctan3 (bddNear_of_continuous (by fun_prop) 0)
    (bddNear_of_continuous (by fun_prop) 0)
  have hN : ApproxAt 4 0 (fun x => Real.sin x * Real.arctan x - x ^ 2)
      (fun x => (-(1/2) : ℝ) * x ^ 4) :=
    (hm.sub (ApproxAt.refl 4 0 (fun x : ℝ => x ^ 2))).trans
      (approxAt_of_factor0 (Q := fun x => (-(1/2) : ℝ) * x ^ 4)
        (r := fun x => x / 18) (by fun_prop) (fun x => by ring))
  have h := limit_ratio (by norm_num : (1/2 : ℝ) ≠ 0) hN approx_one_sub_cos_sq
  norm_num at h
  exact h

end Chapter20
end Fourth
end Spivak
