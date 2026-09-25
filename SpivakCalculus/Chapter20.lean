/-
# Spivak, *Calculus*, Chapter 20: Approximation by Polynomial Functions

Higher derivatives are given by a *derivative sequence* `F : ℕ → ℝ → ℝ` with
`F 0 = f` and `(F k)' = F (k+1)` (Spivak's derivative) where needed.  The Taylor
polynomial of degree `n` at `a` is `taylor F n a x = ∑_{k ≤ n} F k a / k! · (x - a)ᵏ`.

* **Theorem 1**: `(f(x) - P_{n,a}(x))/(x-a)ⁿ → 0` (proved by induction on `n` with the
  Mean Value Theorem, in place of Spivak's `n - 1` applications of l'Hôpital's Rule);
* **Theorem 2**: the higher-derivative test for local extrema;
* **Theorem 3** and its **Corollary**: uniqueness of polynomials equal to `f` up to order `n`;
* **Theorem 4 (Taylor's Theorem)**: the Cauchy, Lagrange and integral forms of the
  remainder, by Spivak's function `S(t) = R_{n,t}(x)`;
* **Theorem 5**: `e` is irrational.
-/
import SpivakCalculus.Chapter19

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter20

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real

/-- The Taylor polynomial `P_{n,a}(x) = ∑_{k ≤ n} f⁽ᵏ⁾(a)/k! (x - a)ᵏ`. -/
noncomputable def taylor (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), F k a / k.factorial * (x - a) ^ k

/-- The shifted sequence `k ↦ F (k+1)`, the derivative sequence of `f'`. -/
def shift (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := fun k => F (k + 1)

theorem taylor_zero (F : ℕ → ℝ → ℝ) (a x : ℝ) : taylor F 0 a x = F 0 a := by
  simp [taylor]

theorem taylor_at (F : ℕ → ℝ → ℝ) (n : ℕ) (a : ℝ) : taylor F n a a = F 0 a := by
  simp only [taylor, sub_self]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

/-- `(P_{n+1,a,f})' = P_{n,a,f'}`. -/
theorem hasDeriv_taylor (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    HasDerivAtPoint (taylor F (n + 1) a) x (taylor (shift F) n a x) := by
  have h := Chapter10.hasDeriv_finset_sum (Finset.range (n + 2)) (x := x)
    (F := fun k y => F k a / k.factorial * (y - a) ^ k)
    (fun k _ => Chapter10.theorem5 _ (Chapter10.pow_comp k (Chapter10.sub_deriv
      (Chapter10.hasDeriv_id x) (hasDeriv_const a x))))
  convert h using 1
  · rfl
  rw [Finset.sum_range_succ']
  simp only [taylor, shift, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-! ## Theorem 1 -/

/-- **Theorem 1.** If `f', …, f⁽ⁿ⁾(a)` exist (`n ≥ 1`), then
`(f(x) - P_{n,a}(x))/(x - a)ⁿ → 0` as `x → a`. -/
theorem theorem1 : ∀ (m : ℕ) (F : ℕ → ℝ → ℝ) (a δ : ℝ), 0 < δ →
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
    have e : (F 0 x - taylor F (0 + 1) a x) / (x - a) ^ (0 + 1) - 0 = (F 0 x - F 0 a) / (x - a) - F 1 a := by
      simp [taylor, Finset.sum_range_succ]; field_simp; ring
    show |(F 0 x - taylor F (0 + 1) a x) / (x - a) ^ (0 + 1) - 0| < ε
    rw [e]; exact this
  | succ m ih =>
    intro F a δ hδ hF hd
    -- the remainder `R = f - P_{m+2}` has `R' = f' - P_{m+1,f'}` near `a`
    have hIH := ih (shift F) a δ hδ (fun k hk x hx => hF (k + 1) (by omega) x hx) hd
    set R := fun x => F 0 x - taylor F (m + 2) a x
    set R' := fun x => shift F 0 x - taylor (shift F) (m + 1) a x
    have hR : ∀ x, |x - a| < δ → HasDerivAtPoint R x (R' x) := fun x hx =>
      Chapter10.sub_deriv (hF 0 (by omega) x hx) (hasDeriv_taylor F (m + 1) a x)
    have hRa : R a = 0 := by simp [R, taylor_at]
    intro ε hε
    obtain ⟨η, hη, hh⟩ := hIH ε hε
    refine ⟨min δ η, lt_min hδ hη, fun x h0 h1 => ?_⟩
    have hxδ : |x - a| < δ := lt_of_lt_of_le h1 (min_le_left _ _)
    have hxη : |x - a| < η := lt_of_lt_of_le h1 (min_le_right _ _)
    have hne : x ≠ a := fun h => by rw [h, sub_self, abs_zero] at h0; exact lt_irrefl 0 h0
    -- the Mean Value Theorem between `a` and `x`
    obtain ⟨ξ, hξ0, hξx, hmvt⟩ : ∃ ξ, 0 < |ξ - a| ∧ |ξ - a| < |x - a| ∧ R x - R a = R' ξ * (x - a) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_of_deriv_Icc hlt (fun t ht => hR t (by
          rw [abs_lt] at hxδ ⊢; constructor <;> linarith [ht.1, ht.2]))
        refine ⟨ξ, ?_, ?_, by linarith⟩
        · rw [abs_of_neg (show ξ - a < 0 by linarith [hξ.2])]; linarith [hξ.2]
        · rw [abs_of_neg (show ξ - a < 0 by linarith [hξ.2]), abs_of_neg (show x - a < 0 by linarith)]
          linarith [hξ.1]
      · obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_of_deriv_Icc hgt (fun t ht => hR t (by
          rw [abs_lt] at hxδ ⊢; constructor <;> linarith [ht.1, ht.2]))
        exact ⟨ξ, by rw [abs_of_pos (by linarith [hξ.1])]; linarith [hξ.1],
          by rw [abs_of_pos (by linarith [hξ.1]), abs_of_pos (by linarith)]; linarith [hξ.2], h⟩
    have hq := hh ξ hξ0 (lt_trans hξx hxη)
    have hq' : |R' ξ| / |ξ - a| ^ (m + 1) < ε := by
      have : |(shift F 0 ξ - taylor (shift F) (m + 1) a ξ) / (ξ - a) ^ (m + 1) - 0| < ε := hq
      rwa [sub_zero, abs_div, abs_pow] at this
    rw [hRa, sub_zero] at hmvt
    show |(F 0 x - taylor F (m + 1 + 1) a x) / (x - a) ^ (m + 1 + 1) - 0| < ε
    have hxa : 0 < |x - a| := h0
    rw [sub_zero]
    change |R x / (x - a) ^ (m + 2)| < ε
    rw [hmvt, abs_div, abs_mul, abs_pow, pow_succ]
    have hξpos : 0 < |ξ - a| ^ (m + 1) := pow_pos hξ0 _
    have hmono : |ξ - a| ^ (m + 1) ≤ |x - a| ^ (m + 1) := pow_le_pow_left₀ hξ0.le hξx.le _
    calc |R' ξ| * |x - a| / (|x - a| ^ (m + 1) * |x - a|) = |R' ξ| / |x - a| ^ (m + 1) := by
          field_simp
      _ ≤ |R' ξ| / |ξ - a| ^ (m + 1) := div_le_div_of_nonneg_left (abs_nonneg _) hξpos hmono
      _ < ε := hq'

/-! ## Theorem 2: the higher-derivative test -/

/-- **Theorem 2.** If `f'(a) = ⋯ = f⁽ⁿ⁻¹⁾(a) = 0` and `f⁽ⁿ⁾(a) ≠ 0` (`n ≥ 2`), then
`f` has a local minimum at `a` if `n` is even and `f⁽ⁿ⁾(a) > 0`, a local maximum if `n`
is even and `f⁽ⁿ⁾(a) < 0`, and neither if `n` is odd. -/
theorem theorem2 {F : ℕ → ℝ → ℝ} {a δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ∀ k, k + 1 < m + 1 → ∀ x, |x - a| < δ → HasDerivAtPoint (F k) x (F (k + 1) x))
    (hd : HasDerivAtPoint (F m) a (F (m + 1) a))
    (hzero : ∀ k, 1 ≤ k → k ≤ m → F k a = 0) (hn : F (m + 1) a ≠ 0) :
    (Even (m + 1) → 0 < F (m + 1) a → Chapter11.IsLocalMinPoint (F 0) univ a) ∧
    (Even (m + 1) → F (m + 1) a < 0 → Chapter11.IsLocalMaxPoint (F 0) univ a) ∧
    (Odd (m + 1) → ¬ Chapter11.IsLocalMinPoint (F 0) univ a ∧ ¬ Chapter11.IsLocalMaxPoint (F 0) univ a) := by
  have h1 := theorem1 m F a δ hδ hF hd
  set c := F (m + 1) a / (m + 1).factorial
  have hc : c ≠ 0 := div_ne_zero hn (by positivity)
  have htay : ∀ x, taylor F (m + 1) a x = F 0 a + c * (x - a) ^ (m + 1) := by
    intro x
    simp only [taylor]
    rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
    · simp [c]
    · intro k hk hk0
      rw [hzero k (Nat.one_le_iff_ne_zero.mpr hk0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      simp
    · simp
  -- near `a`, `(f(x) - f(a))/(x-a)ⁿ` has the sign of `c`
  obtain ⟨η, hη, hsign⟩ := h1 (|c|) (abs_pos.mpr hc)
  have key : ∀ x, 0 < |x - a| → |x - a| < η →
      0 < c * ((F 0 x - F 0 a) / (x - a) ^ (m + 1)) := by
    intro x h0 hx
    have := hsign x h0 hx
    have hxa : (x - a) ^ (m + 1) ≠ 0 := pow_ne_zero _ (fun h => by rw [h, abs_zero] at h0; exact lt_irrefl 0 h0)
    have e : (F 0 x - taylor F (m + 1) a x) / (x - a) ^ (m + 1) - 0 =
        (F 0 x - F 0 a) / (x - a) ^ (m + 1) - c := by
      rw [htay]; field_simp; ring
    rw [e, abs_lt] at this
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [abs_of_neg hneg] at this; nlinarith [this.2]
    · rw [abs_of_pos hpos] at this; nlinarith [this.1]
  refine ⟨fun hev hpos => ⟨η, hη, mem_inter trivial ⟨by linarith, by linarith⟩, fun y hy => ?_⟩,
    fun hev hneg => ⟨η, hη, mem_inter trivial ⟨by linarith, by linarith⟩, fun y hy => ?_⟩,
    fun hodd => ⟨?_, ?_⟩⟩
  · have hy' : |y - a| < η := Chapter11.abs_sub_lt_of_mem_Ioo hy.2
    rcases eq_or_ne y a with rfl | hya
    · exact le_rfl
    · have hk := key y (abs_pos.mpr (sub_ne_zero.mpr hya)) hy'
      have hp : 0 < (y - a) ^ (m + 1) := hev.pow_pos (sub_ne_zero.mpr hya)
      have hcpos : 0 < c := div_pos hpos (by positivity)
      have := (mul_pos_iff_of_pos_left hcpos).mp hk
      have := (div_pos_iff_of_pos_right hp).mp this
      linarith
  · have hy' : |y - a| < η := Chapter11.abs_sub_lt_of_mem_Ioo hy.2
    rcases eq_or_ne y a with rfl | hya
    · exact le_rfl
    · have hk := key y (abs_pos.mpr (sub_ne_zero.mpr hya)) hy'
      have hp : 0 < (y - a) ^ (m + 1) := hev.pow_pos (sub_ne_zero.mpr hya)
      have hcneg : c < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      have hq : (F 0 y - F 0 a) / (y - a) ^ (m + 1) < 0 := by nlinarith
      have e := div_mul_cancel₀ (F 0 y - F 0 a) (ne_of_gt hp)
      nlinarith
  -- odd `n`: the sign of `f(x) - f(a)` changes across `a`
  all_goals
    rintro ⟨ε, hε, _, hmax⟩
    set t := min ε η / 2
    have ht : 0 < t := by positivity
    have htε : t < ε := by have := min_le_left ε η; simp only [t]; linarith
    have htη : t < η := by have := min_le_right ε η; simp only [t]; linarith
    have hr := key (a + t) (by simp; positivity) (by simp [abs_of_pos ht]; exact htη)
    have hl := key (a - t) (by simp; positivity) (by simp [abs_of_pos ht]; exact htη)
    have hpr : 0 < (a + t - a) ^ (m + 1) := by simp; positivity
    have hpl : (a - t - a) ^ (m + 1) < 0 := by simp; exact hodd.pow_neg (by linarith)
    have mr := hmax (a + t) ⟨trivial, by linarith, by linarith⟩
    have ml := hmax (a - t) ⟨trivial, by linarith, by linarith⟩
    have er : 0 < c * (F 0 (a + t) - F 0 a) := by
      have e := div_mul_cancel₀ (F 0 (a + t) - F 0 a) (ne_of_gt hpr)
      rw [← e]; nlinarith
    have el : c * (F 0 (a - t) - F 0 a) < 0 := by
      have e := div_mul_cancel₀ (F 0 (a - t) - F 0 a) (ne_of_lt hpl)
      rw [← e]; nlinarith
    first
      | (have h1 : 0 ≤ F 0 (a + t) - F 0 a := by linarith
         have h2 : 0 ≤ F 0 (a - t) - F 0 a := by linarith
         rcases le_or_gt c 0 with hc0 | hc0
         · linarith [mul_nonpos_of_nonpos_of_nonneg hc0 h1]
         · linarith [mul_nonneg hc0.le h2])
      | (have h1 : F 0 (a + t) - F 0 a ≤ 0 := by linarith
         have h2 : F 0 (a - t) - F 0 a ≤ 0 := by linarith
         rcases le_or_gt c 0 with hc0 | hc0
         · linarith [mul_nonneg_of_nonpos_of_nonpos hc0 h2]
         · linarith [mul_nonpos_of_nonneg_of_nonpos hc0.le h1])

/-! ## Theorem 3 and its Corollary -/

/-- A polynomial in `(x - a)` with coefficients `b 0, …, b n`. -/
noncomputable def polyA (b : ℕ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), b i * (x - a) ^ i

/-- `f` and `g` are **equal up to order `n` at `a`**. -/
def EqualUpTo (f g : ℝ → ℝ) (n : ℕ) (a : ℝ) : Prop :=
  ApproachesLimit (fun x => (f x - g x) / (x - a) ^ n) a 0

/-- **Theorem 3.** Two polynomials in `(x - a)` of degree `≤ n` that are equal up to order
`n` at `a` are equal (have the same coefficients). -/
theorem theorem3 (b c : ℕ → ℝ) (n : ℕ) (a : ℝ)
    (h : EqualUpTo (polyA b n a) (polyA c n a) n a) : ∀ i ≤ n, b i = c i := by
  set d := fun i => b i - c i
  have hR : ∀ x, polyA b n a x - polyA c n a x = ∑ j ∈ Finset.range (n + 1), d j * (x - a) ^ j := by
    intro x; simp only [polyA, d, ← Finset.sum_sub_distrib, sub_mul]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hprev : ∀ j < i, d j = 0 := fun j hj => sub_eq_zero.mpr (ih j hj (by omega))
  set Q := fun x => ∑ j ∈ Finset.range (n + 1), (if i ≤ j then d j * (x - a) ^ (j - i) else 0)
  have hRQ : ∀ x, polyA b n a x - polyA c n a x = (x - a) ^ i * Q x := by
    intro x
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with hij
    · rw [show (x - a) ^ j = (x - a) ^ i * (x - a) ^ (j - i) by rw [← pow_add]; congr 1; omega]; ring
    · rw [hprev j (by omega)]; simp
  have hQa : Q a = d i := by
    simp only [Q, sub_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      split_ifs with hij
      · rw [zero_pow (by omega)]; simp
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hQc : ContinuousAt Q a := by
    apply Continuous.continuousAt
    apply continuous_finset_sum
    intro j _
    split_ifs
    · exact continuous_const.mul ((continuous_id.sub continuous_const).pow _)
    · exact continuous_const
  have hlimQ : ApproachesLimit Q a (d i) := Chapter05.limitOfContinuousAt hQc hQa
  -- `R/(x-a)ⁱ = (R/(x-a)ⁿ)·(x-a)^{n-i} → 0`
  have hpow : ApproachesLimit (fun x => (x - a) ^ (n - i)) a ((a - a) ^ (n - i)) :=
    Chapter05.limitOfContinuousAt ((continuousAt_id.sub continuousAt_const).pow _) rfl
  have hprod := Chapter05.theorem2_mul h hpow
  rw [zero_mul] at hprod
  have hlim0 : ApproachesLimit Q a 0 := by
    refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x hx0 _ => ?_) hprod
    have hne : x - a ≠ 0 := fun h => by rw [h, abs_zero] at hx0; exact lt_irrefl 0 hx0
    show (polyA b n a x - polyA c n a x) / (x - a) ^ n * (x - a) ^ (n - i) = Q x
    rw [hRQ, show (x - a) ^ n = (x - a) ^ i * (x - a) ^ (n - i) by rw [← pow_add]; congr 1; omega]
    field_simp
  exact sub_eq_zero.mp (Chapter05.theorem1 hlimQ hlim0)

/-- **Corollary.** If `f` is `n`-times differentiable at `a` and a polynomial `P` in
`(x - a)` of degree `≤ n` equals `f` up to order `n` at `a`, then `P = P_{n,a,f}`. -/
theorem corollary {F : ℕ → ℝ → ℝ} {a δ : ℝ} {m : ℕ} (hδ : 0 < δ)
    (hF : ∀ k, k + 1 < m + 1 → ∀ x, |x - a| < δ → HasDerivAtPoint (F k) x (F (k + 1) x))
    (hd : HasDerivAtPoint (F m) a (F (m + 1) a)) (b : ℕ → ℝ)
    (hP : EqualUpTo (F 0) (polyA b (m + 1) a) (m + 1) a) :
    ∀ k ≤ m + 1, b k = F k a / k.factorial := by
  have h1 := theorem1 m F a δ hδ hF hd
  have hdiff := Chapter05.theorem2_add h1 (Chapter05.theorem2_mul (Chapter05.const_approaches (-1) a) hP)
  simp only [mul_zero, add_zero] at hdiff
  have := theorem3 b (fun k => F k a / k.factorial) (m + 1) a (by
    refine Chapter05.problem11 (δ₀ := 1) one_pos (fun x _ _ => ?_) hdiff
    show (F 0 x - taylor F (m + 1) a x) / (x - a) ^ (m + 1) + -1 * ((F 0 x - polyA b (m + 1) a x) / (x - a) ^ (m + 1)) =
      (polyA b (m + 1) a x - polyA (fun k => F k a / k.factorial) (m + 1) a x) / (x - a) ^ (m + 1)
    simp only [taylor, polyA]
    ring)
  exact this

open Classical in
/-- Spivak's example: `f(x) = xⁿ⁺¹` for irrational `x`, `0` for rational `x`, equals the
polynomial `0` up to order `n` at `0`, yet is not differentiable at any `a ≠ 0`. -/
theorem corollary_example (n : ℕ) :
    EqualUpTo (fun x => if (∃ q : ℚ, (q : ℝ) = x) then 0 else x ^ (n + 1)) (fun _ => 0) n 0 ∧
      ∀ a : ℝ, a ≠ 0 → ¬ DifferentiableAtPoint
        (fun x => if (∃ q : ℚ, (q : ℝ) = x) then 0 else x ^ (n + 1)) a := by
  classical
  constructor
  · intro ε hε
    refine ⟨min 1 ε, by positivity, fun x h0 h1 => ?_⟩
    rw [sub_zero] at h0 h1
    have hx0 : x ≠ 0 := abs_pos.mp h0
    show |((if (∃ q : ℚ, (q : ℝ) = x) then 0 else x ^ (n + 1)) - 0) / (x - 0) ^ n - 0| < ε
    split_ifs
    · simpa using hε
    · have e : (x ^ (n + 1) - 0) / (x - 0) ^ n - 0 = x := by
        rw [sub_zero, sub_zero, sub_zero, pow_succ]; field_simp
      rw [e]; exact lt_of_lt_of_le h1 (min_le_right _ _)
  · intro a ha hd
    have hc := Chapter09.theorem1 hd
    have hpos : 0 < |a ^ (n + 1)| := abs_pos.mpr (pow_ne_zero _ ha)
    obtain ⟨δ, hδ, h⟩ := hc (|a ^ (n + 1)| / 2) (by positivity)
    have hpw : ContinuousAtPoint (fun x : ℝ => x ^ (n + 1)) a :=
      Bridge.of_continuousAt (continuous_pow (n + 1)).continuousAt
    obtain ⟨δ₂, hδ₂, h₂⟩ := hpw (|a ^ (n + 1)| / 2) (by positivity)
    by_cases hqa : ∃ q' : ℚ, (q' : ℝ) = a
    · obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn (show a < a + min δ δ₂ by
        have := lt_min hδ hδ₂; linarith)
      have hrd : |r - a| < min δ δ₂ := by rw [abs_lt]; constructor <;> linarith
      have h1 : |(if (∃ q' : ℚ, (q' : ℝ) = r) then 0 else r ^ (n + 1)) -
          (if (∃ q' : ℚ, (q' : ℝ) = a) then 0 else a ^ (n + 1))| < |a ^ (n + 1)| / 2 :=
        h r (lt_of_lt_of_le hrd (min_le_left _ _))
      have hnr : ¬ ∃ q' : ℚ, (q' : ℝ) = r := fun ⟨q', h'⟩ => hr ⟨q', h'⟩
      rw [if_neg hnr, if_pos hqa, sub_zero] at h1
      have h2 : |r ^ (n + 1) - a ^ (n + 1)| < |a ^ (n + 1)| / 2 :=
        h₂ r (lt_of_lt_of_le hrd (min_le_right _ _))
      have := abs_sub_abs_le_abs_sub (a ^ (n + 1)) (r ^ (n + 1))
      rw [abs_sub_comm] at this
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ by linarith)
      have h1 : |(if (∃ q' : ℚ, (q' : ℝ) = (q : ℝ)) then 0 else (q : ℝ) ^ (n + 1)) -
          (if (∃ q' : ℚ, (q' : ℝ) = a) then 0 else a ^ (n + 1))| < |a ^ (n + 1)| / 2 :=
        h q (by rw [abs_lt]; constructor <;> linarith)
      rw [if_pos ⟨q, rfl⟩, if_neg hqa, zero_sub, abs_neg] at h1
      linarith

/-! ## Theorem 4: Taylor's Theorem -/

/-- As a function of `t`, `d/dt P_{n,t}(x) = f⁽ⁿ⁺¹⁾(t)/n! · (x - t)ⁿ`. -/
theorem hasDeriv_taylor_t (F : ℕ → ℝ → ℝ) (x : ℝ) :
    ∀ (n : ℕ) (t : ℝ), (∀ k ≤ n, HasDerivAtPoint (F k) t (F (k + 1) t)) →
      HasDerivAtPoint (fun t => taylor F n t x) t (F (n + 1) t / n.factorial * (x - t) ^ n) := by
  intro n
  induction n with
  | zero =>
    intro t hF
    have := hF 0 le_rfl
    simpa [taylor] using this
  | succ n ih =>
    intro t hF
    have h1 := ih t (fun k hk => hF k (by omega))
    have hlin : HasDerivAtPoint (fun t => x - t) t (-1) := by
      simpa using Chapter10.sub_deriv (hasDeriv_const x t) (Chapter10.hasDeriv_id t)
    have h2 := Chapter10.theorem4 (Chapter10.theorem5 (1 / ((n + 1).factorial : ℝ)) (hF (n + 1) le_rfl))
      (Chapter10.pow_comp (n + 1) hlin)
    have h := Chapter10.theorem3 h1 h2
    have e : (fun t => taylor F n t x + 1 / ((n + 1).factorial : ℝ) * F (n + 1) t * (x - t) ^ (n + 1)) =
        fun t => taylor F (n + 1) t x := by
      funext s; simp only [taylor, Finset.sum_range_succ (n := n + 1)]; ring
    simp only [← mul_assoc] at h
    rw [e] at h
    convert h using 1
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring

/-- The remainder `R_{n,a}(x) = f(x) - P_{n,a}(x)`. -/
noncomputable def remainder (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ := F 0 x - taylor F n a x

/-- **Theorem 4 (Taylor's Theorem)**, for `a < x`: if `f', …, f⁽ⁿ⁺¹⁾` exist on `[a, x]`,
then for some `t ∈ (a, x)` the remainder has the **Cauchy form**
`f⁽ⁿ⁺¹⁾(t)/n! · (x - t)ⁿ(x - a)`, for some `t ∈ (a, x)` the **Lagrange form**
`f⁽ⁿ⁺¹⁾(t)/(n+1)! · (x - a)ⁿ⁺¹`, and if `f⁽ⁿ⁺¹⁾` is integrable on `[a, x]`, the
**integral form** `∫ₐˣ f⁽ⁿ⁺¹⁾(t)/n! · (x - t)ⁿ dt`. -/
theorem theorem4 {F : ℕ → ℝ → ℝ} {n : ℕ} {a x : ℝ} (hax : a < x)
    (hF : ∀ k ≤ n, ∀ t ∈ Icc a x, HasDerivAtPoint (F k) t (F (k + 1) t)) :
    (∃ t ∈ Ioo a x, remainder F n a x = F (n + 1) t / n.factorial * (x - t) ^ n * (x - a)) ∧
    (∃ t ∈ Ioo a x, remainder F n a x = F (n + 1) t / (n + 1).factorial * (x - a) ^ (n + 1)) ∧
    (Integrable (F (n + 1)) a x →
      remainder F n a x = integral (fun t => F (n + 1) t / n.factorial * (x - t) ^ n) a x) := by
  set S := fun t => F 0 x - taylor F n t x
  have hS : ∀ t ∈ Icc a x, HasDerivAtPoint S t (-(F (n + 1) t / n.factorial * (x - t) ^ n)) :=
    fun t ht => by
      have := Chapter10.sub_deriv (hasDeriv_const (F 0 x) t)
        (hasDeriv_taylor_t F x n t (fun k hk => hF k hk t ht))
      simpa using this
  have hSx : S x = 0 := by simp [S, taylor_at]
  have hSa : S a = remainder F n a x := rfl
  have hSc : Chapter07.ContinuousOnIcc S a x := fun t ht => Chapter09.theorem1 ⟨_, hS t ht⟩
  refine ⟨?_, ?_, fun hint => ?_⟩
  · obtain ⟨t, ht, h⟩ := Chapter11.mvt_of_deriv_Icc hax hS
    exact ⟨t, ht, by rw [hSx, hSa] at h; linarith⟩
  · set g := fun t => (x - t) ^ (n + 1)
    have hg : ∀ t, HasDerivAtPoint g t (-((n + 1 : ℕ) * (x - t) ^ n)) := fun t => by
      have := Chapter10.pow_comp (n + 1) (show HasDerivAtPoint (fun t => x - t) t (-1) by
        simpa using Chapter10.sub_deriv (hasDeriv_const x t) (Chapter10.hasDeriv_id t))
      convert this using 1; rw [show n + 1 - 1 = n by omega]; ring
    obtain ⟨t, ht, h⟩ := Chapter11.theorem8 hax hSc (fun t _ => Chapter09.theorem1 ⟨_, hg t⟩)
      (fun t ht => hS t ⟨ht.1.le, ht.2.le⟩) (fun t _ => hg t)
    refine ⟨t, ht, ?_⟩
    rw [hSx, hSa] at h
    have hxt : (x - t) ^ n ≠ 0 := pow_ne_zero _ (by linarith [ht.2])
    simp only [g, sub_self, zero_pow (Nat.succ_ne_zero n)] at h
    push_cast at h
    have h' : (remainder F n a x * (n + 1)) * (x - t) ^ n =
        ((x - a) ^ (n + 1) * (F (n + 1) t / n.factorial)) * (x - t) ^ n := by
      linear_combination h
    have h'' := mul_right_cancel₀ hxt h'
    rw [Nat.factorial_succ]; push_cast
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp at h'' ⊢
    linear_combination h''
  · have hcont : Chapter07.ContinuousOnIcc (fun t => (x - t) ^ n / n.factorial) a x := fun t _ =>
      Bridge.of_continuousAt (((continuousAt_const.sub continuousAt_id).pow n).div_const _)
    have hG : Integrable (fun t => F (n + 1) t * ((x - t) ^ n / n.factorial)) a x :=
      problem38 hax hint (Chapter13.theorem3 hax hcont)
    have hG' : (fun t => F (n + 1) t * ((x - t) ^ n / n.factorial)) =
        fun t => F (n + 1) t / n.factorial * (x - t) ^ n := by funext t; ring
    rw [hG'] at hG
    have hN := theorem6 hax hG (-1)
    have hS' : ∀ t ∈ Icc a x, HasDerivAtPoint S t
        ((fun t => -1 * (F (n + 1) t / n.factorial * (x - t) ^ n)) t) := fun t ht => by
      simpa using hS t ht
    have h := Chapter14.theorem2 hax hN.1 hS'
    rw [hN.2, hSx, hSa] at h
    linarith

/-! ## Theorem 5: `e` is irrational -/

/-- `e = ∑_{k ≤ n} 1/k! + Rₙ` with `0 < Rₙ < 3/(n+1)!`. -/
theorem e_expansion (n : ℕ) :
    ∃ R, Real.exp 1 = ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ) + R ∧
      0 < R ∧ R < 3 / (n + 1).factorial := by
  have hE : ∀ k ≤ n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAtPoint ((fun _ => Real.exp) k) t ((fun _ => Real.exp) (k + 1) t) :=
    fun k _ t _ => Bridge.of_hasDerivAt (Real.hasDerivAt_exp t)
  obtain ⟨t, ht, h⟩ := (theorem4 (n := n) one_pos hE).2.1
  refine ⟨remainder (fun _ => Real.exp) n 0 1, ?_, ?_, ?_⟩
  · simp only [remainder, taylor, Real.exp_zero, sub_zero, one_pow, mul_one]; ring
  · rw [h]; simp only [sub_zero, one_pow, mul_one]; positivity
  · rw [h]
    simp only [sub_zero, one_pow, mul_one]
    have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have het : Real.exp t < 3 := lt_trans (Real.exp_lt_exp.mpr ht.2) he3
    exact div_lt_div_of_pos_right het (by positivity)

/-- **Theorem 5.** `e` is irrational. -/
theorem theorem5 : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hq0 : 0 < q := by exact_mod_cast (hq ▸ he0 : (0:ℝ) < q)
  set b := q.den
  obtain ⟨R, he, hR0, hR3⟩ := e_expansion (max b 3)
  set n := max b 3
  have hbn : b ≤ n := le_max_left _ _
  have h3n : 3 ≤ n := le_max_right _ _
  -- `n!·e` and `n!·∑ 1/k!` are integers
  have hint1 : ∃ z : ℤ, (n.factorial : ℝ) * Real.exp 1 = z := by
    obtain ⟨m, hm⟩ := Nat.dvd_factorial q.den_pos hbn
    refine ⟨q.num * m, ?_⟩
    rw [← hq, Rat.cast_def, hm]
    push_cast
    have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp
  have hint2 : ∃ z : ℤ, (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ) = z := by
    refine ⟨∑ k ∈ Finset.range (n + 1), ((n.factorial / k.factorial : ℕ) : ℤ), ?_⟩
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (by positivity)]
    ring
  obtain ⟨z1, hz1⟩ := hint1
  obtain ⟨z2, hz2⟩ := hint2
  have hR : (n.factorial : ℝ) * R = (z1 - z2 : ℤ) := by
    push_cast; rw [← hz1, ← hz2, he]; ring
  have hpos : (0:ℝ) < (z1 - z2 : ℤ) := by rw [← hR]; positivity
  have hlt : ((z1 - z2 : ℤ) : ℝ) < 1 := by
    rw [← hR]
    have hf : (0:ℝ) < n.factorial := by positivity
    calc (n.factorial : ℝ) * R < n.factorial * (3 / (n + 1).factorial) := by gcongr
      _ = 3 / (n + 1) := by rw [Nat.factorial_succ]; push_cast; field_simp
      _ < 1 := by
        rw [div_lt_one (by positivity)]
        have : (3:ℝ) ≤ n := by exact_mod_cast h3n
        linarith
  have h1 : (0:ℤ) < z1 - z2 := by exact_mod_cast hpos
  have h2 : z1 - z2 < 1 := by exact_mod_cast hlt
  omega

end Chapter20
end Spivak
