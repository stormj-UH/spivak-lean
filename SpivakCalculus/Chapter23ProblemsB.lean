/-
# Spivak, *Calculus*, Chapter 23: Problems 11–27

Problems 11 (another proof of Theorem 8), 12 (subsequences), 13, 14 (`∫₀^∞ |sin x/x|` diverges),
15 (an integrable continuous function without limit at `∞`), 16 (`x sin(1/x)` has infinite
length), 17 (the zigzag of Figure 5), 18 (the binomial series), 19 (Dirichlet's and Abel's tests),
20 (Cauchy condensation), 21, 22, 23 (bounded partial sums), 24, 25 and 26 (infinite products),
27 (Egyptian fractions).
-/
import SpivakCalculus.Chapter23Problems
import SpivakCalculus.Chapter13ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter23

open Set Filter Topology Chapter05 Chapter22 Real

/-! ## Problem 11: another proof of Theorem 8 -/

/-- For a rearrangement `f`, `f n ≥ 1` whenever `n ≥ 1`. -/
theorem q11_pos {f : ℕ → ℕ} (h0 : f 0 = 0) (hf : Function.Bijective f) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ f n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact t8_rearr_pos h0 hf k

/-- If `{bₙ}` is a rearrangement of `{aₙ}`, then `{aₙ}` is a rearrangement of `{bₙ}`. -/
theorem q11_rearr_symm {a b : ℕ → ℝ} (hr : IsRearrangement a b) : IsRearrangement b a := by
  obtain ⟨f, h0, hf, hb⟩ := hr
  set e := Equiv.ofBijective f hf
  refine ⟨e.symm, ?_, e.symm.bijective, fun n hn => ?_⟩
  · apply e.injective; simp [e, h0]
  · have h1 : f (e.symm n) = n := e.apply_symm_apply n
    have h2 : 1 ≤ e.symm n := by
      by_contra h
      have : e.symm n = 0 := by omega
      rw [this, h0] at h1; omega
    rw [hb _ h2, h1]

/-- A rearrangement of a sequence that is nonnegative (for `n ≥ 1`) is nonnegative. -/
theorem q11_nonneg {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) (hr : IsRearrangement a b) :
    ∀ n ≥ 1, 0 ≤ b n := by
  obtain ⟨f, h0, hf, hb⟩ := hr
  intro n hn; rw [hb n hn]; exact ha _ (q11_pos h0 hf hn)

/-- **Problem 11 (a).** If `aₙ ≥ 0` and `{bₙ}` is a rearrangement of `{aₙ}`, then for each `n`
there is some `m` with `sₙ ≤ tₘ`. -/
theorem problem11_a {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) (hr : IsRearrangement a b) (n : ℕ) :
    ∃ m, psum a n ≤ psum b m := by
  classical
  obtain ⟨f, h0, hf, hb⟩ := hr
  set g := Function.invFun f
  have hfg : ∀ i, f (g i) = i := fun i => Function.invFun_eq (hf.2 i)
  set m := (Finset.Icc 1 n).sup g
  refine ⟨m, ?_⟩
  have e1 : psum b m = ∑ i ∈ (Finset.Icc 1 m).image f, a i := by
    rw [Finset.sum_image (fun x _ y _ h => hf.1 h)]
    exact Finset.sum_congr rfl fun k hk => hb k (Finset.mem_Icc.mp hk).1
  rw [e1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [Finset.mem_image]
    refine ⟨g i, Finset.mem_Icc.mpr ⟨?_, Finset.le_sup hi⟩, hfg i⟩
    by_contra h
    have : g i = 0 := by omega
    have := hfg i; rw [‹g i = 0›, h0] at this; omega
  · intro i hi _
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    exact ha _ (q11_pos h0 hf (Finset.mem_Icc.mp hk).1)

/-- **Problem 11 (b).** If `aₙ ≥ 0`, `{bₙ}` is a rearrangement of `{aₙ}` and `∑ bₙ` exists, then
`∑ aₙ` exists and `∑ aₙ ≤ ∑ bₙ`. -/
theorem problem11_b {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) (hr : IsRearrangement a b)
    (hb : IsSummable b) : IsSummable a ∧ ssum a ≤ ssum b := by
  have hb0 := q11_nonneg ha hr
  have hle : ∀ n, psum a n ≤ ssum b := fun n => by
    obtain ⟨m, hm⟩ := problem11_a ha hr n
    exact hm.trans (psum_le_ssum hb0 (sumsTo_ssum hb) m)
  have hsa : IsSummable a := (boundedness_criterion ha).mpr ⟨_, hle⟩
  exact ⟨hsa, seqLim_le_of_le (sumsTo_ssum hsa) hle⟩

/-- **Problem 11 (c).** If `aₙ ≥ 0`, `{bₙ}` is a rearrangement of `{aₙ}` and one of the series
converges, then both converge and `∑ aₙ = ∑ bₙ`. -/
theorem problem11_c {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) (hr : IsRearrangement a b)
    (hs : IsSummable a ∨ IsSummable b) :
    IsSummable a ∧ IsSummable b ∧ ssum a = ssum b := by
  have hb0 := q11_nonneg ha hr
  have hr' := q11_rearr_symm hr
  have hsb : IsSummable b := hs.elim (fun h => (problem11_b hb0 hr' h).1) id
  have h1 := problem11_b ha hr hsb
  have h2 := problem11_b hb0 hr' h1.1
  exact ⟨h1.1, hsb, le_antisymm h1.2 h2.2⟩

/-- **Problem 11 (d) (Theorem 8 again).** If `∑ aₙ` converges absolutely and `{bₙ}` is a
rearrangement of `{aₙ}`, then `∑ bₙ` converges and `∑ bₙ = ∑ aₙ` (apply (c) to the positive and
negative parts, using the second part of Theorem 5). -/
theorem problem11_d {a b : ℕ → ℝ} (ha : AbsSummable a) (hr : IsRearrangement a b) :
    IsSummable b ∧ ssum b = ssum a := by
  obtain ⟨f, h0, hf, hb⟩ := hr
  have hrp : IsRearrangement (posPart a) (posPart b) :=
    ⟨f, h0, hf, fun n hn => by unfold posPart; rw [hb n hn]⟩
  have hrn : IsRearrangement (negPart a) (negPart b) :=
    ⟨f, h0, hf, fun n hn => by unfold negPart; rw [hb n hn]⟩
  obtain ⟨hpa, hna⟩ := (theorem5_parts a).mp ha
  obtain ⟨-, hpb, ep⟩ := problem11_c (fun n _ => posPart_nonneg a n) hrp (Or.inl hpa)
  obtain ⟨-, hnb, en⟩ := problem11_c (fun n _ => negPart_nonneg a n) hrn (Or.inl hna)
  have hsb : SumsTo b (ssum (posPart b) - ssum (negPart b)) :=
    sumsTo_congr (fun n _ => pos_sub_neg b n) (sumsTo_sub (sumsTo_ssum hpb) (sumsTo_ssum hnb))
  have hsa : SumsTo a (ssum (posPart a) - ssum (negPart a)) :=
    sumsTo_congr (fun n _ => pos_sub_neg a n) (sumsTo_sub (sumsTo_ssum hpa) (sumsTo_ssum hna))
  refine ⟨hsb.isSummable, ?_⟩
  rw [ssum_eq hsb, ssum_eq hsa, ep, en]

/-! ## Problem 12: subsequences -/

/-- `{bₙ}` is a subsequence of `{aₙ}`: `bₙ = a_{φ(n)}` with `1 ≤ φ(1) < φ(2) < ⋯`. -/
def IsSubseq (a b : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, (∀ n ≥ 1, 1 ≤ φ n) ∧ (∀ n ≥ 1, φ n < φ (n + 1)) ∧ ∀ n ≥ 1, b n = a (φ n)

theorem q12_lt {φ : ℕ → ℕ} (h : ∀ n ≥ 1, φ n < φ (n + 1)) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    φ j < φ k := by
  induction k, hjk using Nat.le_induction with
  | base => exact h j hj
  | succ k hk ih => exact ih.trans (h k (by omega))

/-- **Problem 12 (a).** If `∑ aₙ` converges absolutely and `{bₙ}` is a subsequence of `{aₙ}`, then
`∑ bₙ` converges absolutely. -/
theorem problem12_a {a b : ℕ → ℝ} (ha : AbsSummable a) (hs : IsSubseq a b) : AbsSummable b := by
  classical
  obtain ⟨φ, hφ1, hφ, hb⟩ := hs
  have ha0 : ∀ n ≥ 1, 0 ≤ |a n| := fun n _ => abs_nonneg _
  unfold AbsSummable
  rw [boundedness_criterion fun n _ => abs_nonneg _]
  refine ⟨ssum (fun n => |a n|), fun n => ?_⟩
  refine le_trans ?_ (psum_le_ssum ha0 (sumsTo_ssum ha) (φ n))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [psum_zero]; exact psum_nonneg ha0 _
  have e1 : psum (fun n => |b n|) n = ∑ i ∈ (Finset.Icc 1 n).image φ, |a i| := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun k hk => by show |b k| = _; rw [hb k (Finset.mem_Icc.mp hk).1]
    · intro x hx y hy hxy
      have hx' := Finset.mem_Icc.mp hx; have hy' := Finset.mem_Icc.mp hy
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd hxy (q12_lt hφ hx'.1 h).ne
      · exact absurd hxy (q12_lt hφ hy'.1 h).ne'
  rw [e1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
    have hk' := Finset.mem_Icc.mp hk
    refine Finset.mem_Icc.mpr ⟨hφ1 k hk'.1, ?_⟩
    rcases hk'.2.lt_or_eq with h | rfl
    · exact (q12_lt hφ hk'.1 h).le
    · exact le_rfl
  · intro i _ _; exact abs_nonneg _

/-- **Problem 12 (b).** This is false without absolute convergence: `1 - ½ + ⅓ - ¼ + ⋯` converges,
but its subsequence `1, ⅓, ⅕, …` (the odd-numbered terms) does not have a convergent sum. -/
theorem problem12_b :
    IsSummable (alt fun n => 1 / (n : ℝ)) ∧
      IsSubseq (alt fun n => 1 / (n : ℝ)) (fun n => alt (fun n => 1 / (n : ℝ)) (2 * n - 1)) ∧
      ¬ IsSummable (fun n => alt (fun n => 1 / (n : ℝ)) (2 * n - 1)) := by
  refine ⟨alt_harmonic_summable, ⟨fun n => 2 * n - 1, fun n hn => by dsimp only; omega,
    fun n hn => by dsimp only; omega, fun n _ => rfl⟩, ?_⟩
  refine p1_diverges_of_ge (c := 1 / 2) (by norm_num) 0 0 fun n hn => ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [alt]
  rw [show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]
  norm_num
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [div_div, inv_eq_one_div, one_div_le_one_div (by positivity) (by linarith)]
  linarith

/-- **Problem 12 (c).** If `∑ aₙ` converges absolutely, then
`∑ aₙ = (a₁ + a₃ + a₅ + ⋯) + (a₂ + a₄ + a₆ + ⋯)` (both series converging). -/
theorem problem12_c {a : ℕ → ℝ} (ha : AbsSummable a) :
    IsSummable (fun n => a (2 * n - 1)) ∧ IsSummable (fun n => a (2 * n)) ∧
      SumsTo a (ssum (fun n => a (2 * n - 1)) + ssum (fun n => a (2 * n))) := by
  have ho : AbsSummable (fun n => a (2 * n - 1)) :=
    problem12_a ha ⟨fun n => 2 * n - 1, fun n hn => by dsimp only; omega,
      fun n hn => by dsimp only; omega, fun n _ => rfl⟩
  have he : AbsSummable (fun n => a (2 * n)) :=
    problem12_a ha ⟨fun n => 2 * n, fun n hn => by dsimp only; omega,
      fun n hn => by dsimp only; omega, fun n _ => rfl⟩
  refine ⟨theorem5 ho, theorem5 he, sumsTo_of_hasSum ?_⟩
  have h1 := t8_hasSum ho
  have h2 := t8_hasSum he
  refine HasSum.even_add_odd ?_ ?_
  · exact t8_hasSum_congr h1 fun k => by
      show a (2 * k + 1) = a (2 * (k + 1) - 1); rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  · exact t8_hasSum_congr h2 fun k => by
      show a (2 * k + 1 + 1) = a (2 * (k + 1)); rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]

/-! ## Problem 13 -/

/-- **Problem 13.** If `∑ aₙ` converges absolutely, then `|∑ aₙ| ≤ ∑ |aₙ|`. -/
theorem problem13 {a : ℕ → ℝ} (ha : AbsSummable a) : |ssum a| ≤ ssum (fun n => |a n|) := by
  have h1 := seqLim_iff_tendsto.mp (sumsTo_ssum (theorem5 ha))
  have h2 := seqLim_iff_tendsto.mp (sumsTo_ssum ha)
  have hb : ∀ n, |psum a n| ≤ psum (fun n => |a n|) n := fun n => Finset.abs_sum_le_sum_abs _ _
  rw [abs_le]
  constructor
  · have := le_of_tendsto_of_tendsto' h2.neg h1 fun n => (abs_le.mp (hb n)).1
    linarith
  · exact le_of_tendsto_of_tendsto' h1 h2 fun n => (abs_le.mp (hb n)).2

/-! ## Tent functions (used in Problems 15 and 17) -/

/-- The tent of height `1` over `[p, q]`: `0` outside `[p, q]`, linear on `[p, (p+q)/2]` and on
`[(p+q)/2, q]`, with value `1` at the midpoint. -/
noncomputable def q14_tent (p q x : ℝ) : ℝ := max 0 (1 - |2 * x - (p + q)| / (q - p))

theorem q14_tent_cont (p q : ℝ) : Continuous (q14_tent p q) := by
  unfold q14_tent
  exact continuous_const.max (continuous_const.sub
    (((continuous_const.mul continuous_id).sub continuous_const).abs.div_const _))

theorem q14_tent_nonneg (p q x : ℝ) : 0 ≤ q14_tent p q x := le_max_left _ _

theorem q14_tent_le_one {p q : ℝ} (hpq : p < q) (x : ℝ) : q14_tent p q x ≤ 1 := by
  unfold q14_tent
  have : 0 ≤ |2 * x - (p + q)| / (q - p) := div_nonneg (abs_nonneg _) (by linarith)
  exact max_le zero_le_one (by linarith)

theorem q14_tent_zero {p q x : ℝ} (hpq : p < q) (hx : x ≤ p ∨ q ≤ x) : q14_tent p q x = 0 := by
  unfold q14_tent
  apply max_eq_left
  have h : q - p ≤ |2 * x - (p + q)| := by
    rcases hx with hx | hx
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [sub_nonpos, le_div_iff₀ (by linarith)]; linarith

theorem q14_tent_mid {p q : ℝ} (hpq : p < q) : q14_tent p q ((p + q) / 2) = 1 := by
  unfold q14_tent
  rw [show 2 * ((p + q) / 2) - (p + q) = 0 by ring, abs_zero, zero_div, sub_zero]
  exact max_eq_right zero_le_one

theorem q14_tent_pos {p q x : ℝ} (hpq : p < q) (hx : q14_tent p q x ≠ 0) : p < x ∧ x < q := by
  by_contra h
  rw [not_and_or, not_lt, not_lt] at h
  exact hx (q14_tent_zero hpq h)

/-- `∫ₐᵇ tent = (q - p)/2` whenever `[p, q] ⊆ [a, b]` (half base times height). -/
theorem q14_tent_integral {a b p q : ℝ} (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) :
    ∫ x in a..b, q14_tent p q x = (q - p) / 2 := by
  have hc := q14_tent_cont p q
  have hi : ∀ u v : ℝ, IntervalIntegrable (q14_tent p q) MeasureTheory.volume u v :=
    fun u v => hc.intervalIntegrable u v
  set m := (p + q) / 2
  have hpm : p ≤ m := by simp only [m]; linarith
  have hmq : m ≤ q := by simp only [m]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a p) (hi p b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi p m) (hi m b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi m q) (hi q b)]
  have h1 : ∫ x in a..p, q14_tent p q x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx; rw [uIcc_of_le hap] at hx; exact q14_tent_zero hpq (Or.inl hx.2)
  have h4 : ∫ x in q..b, q14_tent p q x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro x hx; rw [uIcc_of_le hqb] at hx; exact q14_tent_zero hpq (Or.inr hx.1)
  have hqp : 0 < q - p := by linarith
  have h2 : ∫ x in p..m, q14_tent p q x = (q - p) / 4 := by
    rw [intervalIntegral.integral_congr (g := fun x => 2 * (x - p) / (q - p))]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x - p) ^ 2 / (q - p))]
      · simp only [m]; field_simp; ring
      · intro x _
        have := ((hasDerivAt_id' x).sub_const p).pow 2 |>.div_const (q - p)
        refine this.congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      · exact (by fun_prop : Continuous fun x => 2 * (x - p) / (q - p)).intervalIntegrable _ _
    · intro x hx
      rw [uIcc_of_le hpm] at hx
      have hx2 : x ≤ m := hx.2
      simp only [m] at hx2
      unfold q14_tent
      rw [abs_of_nonpos (by linarith), max_eq_right]
      · field_simp; ring
      · rw [sub_nonneg, div_le_one hqp]; linarith [hx.1]
  have h3 : ∫ x in m..q, q14_tent p q x = (q - p) / 4 := by
    rw [intervalIntegral.integral_congr (g := fun x => 2 * (q - x) / (q - p))]
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(q - x) ^ 2 / (q - p))]
      · simp only [m]; field_simp; ring
      · intro x _
        have := ((((hasDerivAt_id' x).const_sub q).pow 2).neg).div_const (q - p)
        refine this.congr_deriv ?_
        simp only [Nat.cast_ofNat]; ring
      · exact (by fun_prop : Continuous fun x => 2 * (q - x) / (q - p)).intervalIntegrable _ _
    · intro x hx
      rw [uIcc_of_le hmq] at hx
      have hx1 : m ≤ x := hx.1
      simp only [m] at hx1
      unfold q14_tent
      rw [abs_of_nonneg (by linarith), max_eq_right]
      · field_simp; ring
      · rw [sub_nonneg, div_le_one hqp]; linarith [hx.2]
  rw [h1, h2, h3, h4]; ring

/-! ## Problem 17: the zigzag of Figure 5 -/

/-- Endpoints of the `k`-th tooth: `[1/2^{k+1}, 1/2^k]`. -/
noncomputable def q17_p (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)
noncomputable def q17_q (k : ℕ) : ℝ := (1 / 2) ^ k

theorem q17_pq (k : ℕ) : q17_p k < q17_q k := by
  unfold q17_p q17_q; rw [pow_succ]
  have : (0:ℝ) < (1 / 2) ^ k := by positivity
  linarith

theorem q17_p_pos (k : ℕ) : 0 < q17_p k := by unfold q17_p; positivity

/-- The `k`-th tooth: a tent of height `1` over `[1/2^{k+1}, 1/2^k]`. -/
noncomputable def q17_T (k : ℕ) (x : ℝ) : ℝ := q14_tent (q17_p k) (q17_q k) x

/-- `F_σ = ∑ₖ σₖ Tₖ` (the teeth have disjoint interiors). -/
noncomputable def q17_F (σ : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, σ k * q17_T k x

theorem q17_T_zero_of_ge {K k : ℕ} {x : ℝ} (hk : K ≤ k) (hx : (1 / 2 : ℝ) ^ K ≤ x) :
    q17_T k x = 0 := by
  apply q14_tent_zero (q17_pq k); right
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hx

theorem q17_unique {j k : ℕ} {x : ℝ} (hj : q17_T j x ≠ 0) (hk : q17_T k x ≠ 0) : j = k := by
  have h1 := q14_tent_pos (q17_pq j) hj
  have h2 := q14_tent_pos (q17_pq k) hk
  by_contra hne
  have key : ∀ a b : ℕ, a < b → q17_q b ≤ q17_p a := fun a b hab => by
    unfold q17_p q17_q; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [key j k h, h1.1, h2.2]
  · linarith [key k j h, h1.2, h2.1]

theorem q17_F_single (σ : ℕ → ℝ) {x : ℝ} {k : ℕ} (hk : q17_T k x ≠ 0) :
    q17_F σ x = σ k * q17_T k x := by
  unfold q17_F
  refine tsum_eq_single k fun j hj => ?_
  by_contra h
  exact hj (q17_unique (right_ne_zero_of_mul h) hk)

theorem q17_F_zero (σ : ℕ → ℝ) {x : ℝ} (h : ∀ k, q17_T k x = 0) : q17_F σ x = 0 := by
  simp [q17_F, h]

theorem q17_F_finite (σ : ℕ → ℝ) {K : ℕ} {x : ℝ} (hx : (1 / 2 : ℝ) ^ K ≤ x) :
    q17_F σ x = ∑ k ∈ Finset.range K, σ k * q17_T k x := by
  unfold q17_F
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [q17_T_zero_of_ge hk hx, mul_zero]

theorem q17_F_abs (σ : ℕ → ℝ) (x : ℝ) : |q17_F σ x| = q17_F (fun k => |σ k|) x := by
  by_cases h : ∃ k, q17_T k x ≠ 0
  · obtain ⟨k, hk⟩ := h
    rw [q17_F_single σ hk, q17_F_single _ hk, abs_mul, abs_of_nonneg (show 0 ≤ q17_T k x from q14_tent_nonneg _ _ _)]
  · push_neg at h
    rw [q17_F_zero σ h, q17_F_zero _ h, abs_zero]

theorem q17_F_bound {σ : ℕ → ℝ} (hσ : ∀ k, |σ k| ≤ 1) (x : ℝ) : |q17_F σ x| ≤ 1 := by
  by_cases h : ∃ k, q17_T k x ≠ 0
  · obtain ⟨k, hk⟩ := h
    rw [q17_F_single σ hk, abs_mul, abs_of_nonneg (show 0 ≤ q17_T k x from q14_tent_nonneg _ _ _)]
    have := q14_tent_le_one (q17_pq k) x
    have := q14_tent_nonneg (q17_p k) (q17_q k) x
    unfold q17_T
    nlinarith [hσ k, abs_nonneg (σ k)]
  · push_neg at h
    rw [q17_F_zero σ h, abs_zero]; norm_num

theorem q17_G_cont (σ : ℕ → ℝ) (K : ℕ) :
    Continuous fun x => ∑ k ∈ Finset.range K, σ k * q17_T k x :=
  continuous_finset_sum _ fun k _ => continuous_const.mul (q14_tent_cont _ _)

theorem q17_G_integral (σ : ℕ → ℝ) (K : ℕ) :
    ∫ x in (1 / 2 : ℝ) ^ K..1, ∑ k ∈ Finset.range K, σ k * q17_T k x =
      ∑ k ∈ Finset.range K, σ k * (1 / 2) ^ (k + 2) := by
  rw [intervalIntegral.integral_finset_sum (f := fun k x => σ k * q17_T k x) fun k _ =>
    (continuous_const.mul (q14_tent_cont _ _)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [intervalIntegral.integral_const_mul]
  unfold q17_T
  rw [q14_tent_integral (show (1 / 2 : ℝ) ^ K ≤ q17_p k from
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    (q17_pq k) (show q17_q k ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))]
  unfold q17_p q17_q
  congr 1
  rw [pow_succ, pow_succ, pow_succ]; ring

/-- The integral of `F_σ` over `[1/2^K, 1]` (`K ≥ 1`). -/
theorem q17_sub (σ : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    Chapter13.Integrable (q17_F σ) ((1 / 2) ^ K) 1 ∧
      Chapter13.integral (q17_F σ) ((1 / 2) ^ K) 1 = ∑ k ∈ Finset.range K, σ k * (1 / 2) ^ (k + 2) := by
  have hc : (1 / 2 : ℝ) ^ K < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hcg := Chapter13.integral_congr_Icc (f := q17_F σ)
    (g := fun x => ∑ k ∈ Finset.range K, σ k * q17_T k x) hc.le fun x hx => q17_F_finite σ hx.1
  refine ⟨hcg.1.mpr (Chapter13.integrable_of_continuous (q17_G_cont σ K) hc), ?_⟩
  rw [hcg.2, integral_eq_of_continuous (q17_G_cont σ K), q17_G_integral]

/-- `F_σ` is integrable on `[0, 1]`, and `|∫₀¹ F_σ - ∑_{k<K} σₖ/2^{k+2}| ≤ 1/2^K`. -/
theorem q17_main {σ : ℕ → ℝ} (hσ : ∀ k, |σ k| ≤ 1) :
    Chapter13.Integrable (q17_F σ) 0 1 ∧ ∀ K, 1 ≤ K →
      |Chapter13.integral (q17_F σ) 0 1 - ∑ k ∈ Finset.range K, σ k * (1 / 2) ^ (k + 2)| ≤
        (1 / 2) ^ K := by
  have hbd : ∀ x ∈ Icc (0:ℝ) 1, |q17_F σ x| ≤ 1 := fun x _ => q17_F_bound hσ x
  have hint : Chapter13.Integrable (q17_F σ) 0 1 := by
    refine Chapter13.integrable_of_shrink one_pos hbd fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    have hle : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    refine ⟨(1 / 2) ^ (K + 1), 1, by positivity,
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega), le_rfl, by linarith,
      (q17_sub σ (by omega)).1⟩
  refine ⟨hint, fun K hK => ?_⟩
  have := Chapter13.integral_shrink_estimate hint hbd (show (0:ℝ) ≤ (1 / 2) ^ K by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl
  rw [(q17_sub σ hK).2] at this
  simpa using this

theorem q17_value {σ : ℕ → ℝ} (hσ : ∀ k, |σ k| ≤ 1) {S : ℝ}
    (hS : HasSum (fun k => σ k * (1 / 2) ^ (k + 2)) S) : Chapter13.integral (q17_F σ) 0 1 = S := by
  obtain ⟨-, hest⟩ := q17_main hσ
  have h2 : Tendsto (fun K => ∑ k ∈ Finset.range K, σ k * (1 / 2 : ℝ) ^ (k + 2)) atTop
      (𝓝 (Chapter13.integral (q17_F σ) 0 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨K0 + 1, fun K hK => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    calc _ ≤ (1 / 2 : ℝ) ^ K := hest K (by omega)
      _ ≤ (1 / 2) ^ K0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < ε := hK0
  exact tendsto_nhds_unique h2 hS.tendsto_sum_nat

/-- The function `f` of Figure 5 (reconstructed from Spivak's answer): on `[1/2^{k+1}, 1/2^k]` its
graph is a tooth of height `1`, pointing up for even `k` and down for odd `k`
(`f = ∑ₖ (-1)ᵏ Tₖ`, `f = 0` outside `(0, 1)`). -/
noncomputable def q17_f (x : ℝ) : ℝ := q17_F (fun k => (-1) ^ k) x

/-- The shape of `f`: `f = (-1)ᵏ` at the midpoint of `[1/2^{k+1}, 1/2^k]`, and `f(1/2^k) = 0`. -/
theorem problem17_shape (k : ℕ) :
    q17_f ((q17_p k + q17_q k) / 2) = (-1) ^ k ∧ q17_f ((1 / 2) ^ k) = 0 := by
  constructor
  · have h1 : q17_T k ((q17_p k + q17_q k) / 2) = 1 := q14_tent_mid (q17_pq k)
    unfold q17_f
    rw [q17_F_single _ (by rw [h1]; norm_num), h1, mul_one]
  · unfold q17_f
    rw [q17_F_finite _ (le_refl ((1 / 2 : ℝ) ^ k))]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : q17_T j ((1 / 2) ^ k) = 0 := by
      apply q14_tent_zero (q17_pq j); left
      unfold q17_p; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [this, mul_zero]

/-- **Problem 17.** For the zigzag `f` of Figure 5, `∫₀¹ f = 1/6`, and the area of the shaded region
(between the graph and the axis), `∫₀¹ |f|`, is `1/2`:
`∫₀¹ f = ½(½ - ¼ + ⅛ - ⋯) = 1/6`, `∫₀¹ |f| = ½(½ + ¼ + ⅛ + ⋯) = ½`. -/
theorem problem17 :
    Chapter13.Integrable q17_f 0 1 ∧ Chapter13.integral q17_f 0 1 = 1 / 6 ∧
      Chapter13.Integrable (fun x => |q17_f x|) 0 1 ∧
      Chapter13.integral (fun x => |q17_f x|) 0 1 = 1 / 2 := by
  have hσ : ∀ k : ℕ, |(-1 : ℝ) ^ k| ≤ 1 := fun k => by simp
  have habs : (fun x => |q17_f x|) = q17_F (fun _ => 1) := by
    funext x; unfold q17_f; rw [q17_F_abs]; simp
  have h1 : ∀ k : ℕ, |(fun _ : ℕ => (1:ℝ)) k| ≤ 1 := fun k => by simp
  rw [habs]
  refine ⟨(q17_main hσ).1, ?_, (q17_main h1).1, ?_⟩
  · apply q17_value hσ
    have := (hasSum_geometric_of_abs_lt_one (r := (-1 / 2 : ℝ)) (by norm_num [abs_div])).mul_left
      (1 / 4)
    rw [show (1 / 4 : ℝ) * (1 - -1 / 2)⁻¹ = 1 / 6 by norm_num] at this
    refine t8_hasSum_congr this fun k => ?_
    rw [show (-1 / 2 : ℝ) ^ k = (-1) ^ k * (1 / 2) ^ k by rw [← mul_pow]; norm_num, pow_add]
    ring
  · apply q17_value h1
    have := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 4)
    rw [show (1 / 4 : ℝ) * (1 - 1 / 2)⁻¹ = 1 / 2 by norm_num] at this
    refine t8_hasSum_congr this fun k => ?_
    rw [pow_add]; ring

/-! ## Problem 15 -/

/-- The `n`-th spike: a tent of height `1` over `[n+1, n+1+1/2^{n+1}]`. -/
noncomputable def q15_p (n : ℕ) : ℝ := (n : ℝ) + 1
noncomputable def q15_q (n : ℕ) : ℝ := (n : ℝ) + 1 + (1 / 2) ^ (n + 1)

theorem q15_pq (n : ℕ) : q15_p n < q15_q n := by
  unfold q15_p q15_q; have : (0:ℝ) < (1 / 2) ^ (n + 1) := by positivity
  linarith

theorem q15_q_le (n : ℕ) : q15_q n ≤ (n : ℝ) + 3 / 2 := by
  unfold q15_q
  have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ]; have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  linarith

noncomputable def q15_T (n : ℕ) (x : ℝ) : ℝ := q14_tent (q15_p n) (q15_q n) x

/-- The function of Problem 15: `f = ∑ₙ Tₙ`, spikes of height `1` at every integer `≥ 1` whose
widths `1/2^{n+1}` have finite total. -/
noncomputable def q15_f (x : ℝ) : ℝ := ∑' n, q15_T n x

theorem q15_T_zero {N n : ℕ} {x : ℝ} (hn : N ≤ n) (hx : x ≤ (N : ℝ) + 1) : q15_T n x = 0 := by
  apply q14_tent_zero (q15_pq n); left
  unfold q15_p; have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem q15_f_finite {N : ℕ} {x : ℝ} (hx : x ≤ (N : ℝ) + 1) :
    q15_f x = ∑ n ∈ Finset.range N, q15_T n x := by
  unfold q15_f
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  exact q15_T_zero hn hx

theorem q15_G_cont (N : ℕ) : Continuous fun x => ∑ n ∈ Finset.range N, q15_T n x :=
  continuous_finset_sum _ fun n _ => q14_tent_cont _ _

theorem q15_cont : Continuous q15_f := by
  rw [continuous_iff_continuousAt]
  intro x
  set N := ⌈x⌉₊
  have hx : x < (N : ℝ) + 1 := by linarith [Nat.le_ceil x]
  refine (q15_G_cont N).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact (q15_f_finite (le_of_lt hy)).symm

theorem q15_nonneg (x : ℝ) : 0 ≤ q15_f x := tsum_nonneg fun n => q14_tent_nonneg _ _ _

theorem q15_f_peak (n : ℕ) : q15_f ((q15_p n + q15_q n) / 2) = 1 := by
  set x := (q15_p n + q15_q n) / 2
  have hmid : q15_T n x = 1 := q14_tent_mid (q15_pq n)
  unfold q15_f
  rw [tsum_eq_single n fun m hm => ?_, hmid]
  have h1 := q15_pq n
  have hxl : q15_p n < x := by simp only [x]; linarith
  have hxr : x < q15_q n := by simp only [x]; linarith
  apply q14_tent_zero (q15_pq m)
  rcases lt_or_gt_of_ne hm with h | h
  · right
    have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have := q15_q_le m
    unfold q15_p at hxl
    linarith
  · left
    have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have := q15_q_le n
    unfold q15_p
    linarith

theorem q15_f_gap (n : ℕ) : q15_f ((n : ℝ) + 3 / 2) = 0 := by
  unfold q15_f
  refine (tsum_congr fun m => ?_).trans tsum_zero
  apply q14_tent_zero (q15_pq m)
  rcases le_or_gt m n with h | h
  · right
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith [q15_q_le m]
  · left
    have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    unfold q15_p; linarith

theorem q15_int_bound (N : ℕ) : ∫ x in (0:ℝ)..(N : ℝ) + 1, q15_f x ≤ 1 / 2 := by
  rw [intervalIntegral.integral_congr (g := fun x => ∑ n ∈ Finset.range N, q15_T n x)
    fun x hx => q15_f_finite (by rw [uIcc_of_le (by positivity)] at hx; exact hx.2)]
  rw [intervalIntegral.integral_finset_sum (f := fun n x => q15_T n x) fun n _ =>
    (q14_tent_cont _ _).intervalIntegrable _ _]
  have e : ∀ n ∈ Finset.range N, ∫ x in (0:ℝ)..(N : ℝ) + 1, q15_T n x = 1 / 4 * (1 / 2) ^ n := by
    intro n hn
    rw [Finset.mem_range] at hn
    unfold q15_T
    rw [q14_tent_integral (show (0:ℝ) ≤ q15_p n by unfold q15_p; positivity) (q15_pq n)
      (show q15_q n ≤ (N : ℝ) + 1 by
        have := q15_q_le n
        have : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
        linarith)]
    unfold q15_p q15_q; rw [pow_succ]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have := sum_geometric_two_le N
  linarith

/-- **Problem 15.** A continuous `f ≥ 0` such that `∫₀^∞ f` exists but `lim_{x→∞} f(x)` does not:
`f` has a spike of height `1` over `[n, n + 1/2ⁿ]` for each `n ≥ 1` and vanishes elsewhere. -/
theorem problem15 :
    Continuous q15_f ∧ (∀ x, 0 ≤ q15_f x) ∧
      (∃ L, ApproachesAtTop (fun A => Chapter13.integral q15_f 0 A) L) ∧
      ¬ ∃ L, ApproachesAtTop q15_f L := by
  refine ⟨q15_cont, q15_nonneg, ?_, ?_⟩
  · set H : ℝ → ℝ := fun A => ∫ x in (0:ℝ)..A, q15_f x with hH
    have hi : ∀ u v : ℝ, IntervalIntegrable q15_f MeasureTheory.volume u v :=
      fun u v => q15_cont.intervalIntegrable u v
    have hmono : Monotone H := by
      intro A B hAB
      simp only [hH]
      rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hi 0 B) (hi 0 A)]
      exact intervalIntegral.integral_nonneg hAB fun u _ => q15_nonneg u
    have hbdd : BddAbove (range H) := by
      refine ⟨1 / 2, ?_⟩
      rintro _ ⟨A, rfl⟩
      have hA : A ≤ (⌈A⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil A]
      exact (hmono hA).trans (q15_int_bound _)
    refine ⟨_, approachesAtTop_iff_tendsto.mpr ((tendsto_atTop_ciSup hmono hbdd).congr fun A => ?_)⟩
    exact (integral_eq_of_continuous q15_cont 0 A).symm
  · rintro ⟨L, hL⟩
    obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
    set n := ⌈N⌉₊
    have hn : N ≤ n := Nat.le_ceil N
    have h1 := hN ((q15_p n + q15_q n) / 2) (by
      have := q15_pq n; unfold q15_p at this ⊢; linarith)
    have h2 := hN ((n : ℝ) + 3 / 2) (by linarith)
    rw [q15_f_peak] at h1
    rw [q15_f_gap] at h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h2.2]

/-! ## Problem 14 -/

/-- `∫_{kπ}^{(k+1)π} |sin x| dx = 2`. -/
theorem q14_int_abs_sin (k : ℕ) : ∫ x in (k : ℝ) * π..((k : ℝ) + 1) * π, |Real.sin x| = 2 := by
  have e := intervalIntegral.integral_comp_add_right (fun x => |Real.sin x|) ((k : ℝ) * π)
    (a := 0) (b := π)
  rw [show (0 : ℝ) + k * π = k * π by ring, show π + k * π = ((k : ℝ) + 1) * π by ring] at e
  rw [← e]
  rw [intervalIntegral.integral_congr (g := Real.sin)]
  · rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  · intro x hx
    rw [uIcc_of_le Real.pi_pos.le] at hx
    simp only
    rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]

/-- `∫_{kπ}^{(k+1)π} |sin x / x| dx ≥ 2/((k+1)π)`. -/
theorem q14_piece (k : ℕ) :
    2 / (((k : ℝ) + 1) * π) ≤ ∫ x in (k : ℝ) * π..((k : ℝ) + 1) * π, |Real.sinc x| := by
  have hle : (k : ℝ) * π ≤ ((k : ℝ) + 1) * π := by nlinarith [Real.pi_pos]
  have hc : 0 < ((k : ℝ) + 1) * π := by positivity
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
    (Real.continuous_sin.abs.div_const (((k : ℝ) + 1) * π) |>.intervalIntegrable _ _)
    (Real.continuous_sinc.abs.intervalIntegrable _ _) (fun x hx => ?_)
  · rw [intervalIntegral.integral_div, q14_int_abs_sin] at h
    exact h
  · show |Real.sin x| / (((k : ℝ) + 1) * π) ≤ |Real.sinc x|
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hxpos : 0 < x := lt_of_le_of_ne (le_trans (by positivity) hx.1) (Ne.symm hx0)
    rw [Real.sinc_of_ne_zero hx0, abs_div, abs_of_pos hxpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hxpos hx.2

/-- **Problem 14.** `∫₀^∞ |sin x / x| dx` diverges (the integrand is `|sinc x|`, i.e. `|sin x / x|`
for `x ≠ 0` and `1` at `0`). Indeed `∫₀^{nπ} |sin x/x| ≥ (2/π)(1 + ½ + ⋯ + 1/n)`. -/
theorem problem14 :
    ¬ ∃ L, ApproachesAtTop (fun A => Chapter13.integral (fun x => |Real.sinc x|) 0 A) L := by
  rintro ⟨L, hL⟩
  have hcont : Continuous fun x => |Real.sinc x| := continuous_abs.comp Real.continuous_sinc
  have hlow : ∀ n : ℕ, 2 / π * psum (fun n => 1 / (n : ℝ)) n ≤
      Chapter13.integral (fun x => |Real.sinc x|) 0 (n * π) := by
    intro n
    rw [integral_eq_of_continuous hcont]
    have hs := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => |Real.sinc x|)
      (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ) * π) (n := n)
      fun k _ => hcont.intervalIntegrable _ _
    simp only [CharP.cast_eq_zero, zero_mul] at hs
    rw [← hs, psum_eq_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := q14_piece k
    push_cast at this ⊢
    calc 2 / π * (1 / ((k : ℝ) + 1)) = 2 / (((k : ℝ) + 1) * π) := by field_simp
      _ ≤ _ := this
  obtain ⟨N, hN⟩ := hL 1 one_pos
  obtain ⟨M, hM⟩ := (not_summable_iff_unbounded (fun n _ => by positivity)).mp harmonic_not_summable
    ((L + 1) * π / 2)
  set n := M + ⌈N / π⌉₊ + 1
  have hnπ : N < n * π := by
    have h1 : N / π ≤ ⌈N / π⌉₊ := Nat.le_ceil _
    have h2 : (⌈N / π⌉₊ : ℝ) < n := by simp only [n]; push_cast; linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
    rw [div_le_iff₀ Real.pi_pos] at h1
    nlinarith [Real.pi_pos]
  have h1 := hN (n * π) hnπ
  have h2 := hM n (by omega)
  have h3 := hlow n
  rw [abs_lt] at h1
  have : 2 / π * ((L + 1) * π / 2) = L + 1 := by field_simp
  have h4 : 2 / π * ((L + 1) * π / 2) < 2 / π * psum (fun n => 1 / (n : ℝ)) n :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  linarith [h1.2]

/-! ## Problem 16 -/

noncomputable def q16_x (k : ℕ) : ℝ := 2 / ((2 * k + 1) * π)

noncomputable def q16_pl : ℕ → List ℝ
  | 0 => [q16_x 0]
  | k + 1 => q16_x (k + 1) :: q16_pl k

theorem q16_x_pos (k : ℕ) : 0 < q16_x k := by unfold q16_x; positivity

theorem q16_x_lt_one (k : ℕ) : q16_x k < 1 := by
  unfold q16_x
  rw [div_lt_one (by positivity)]
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [Real.pi_gt_three]

theorem q16_x_anti {j k : ℕ} (h : j < k) : q16_x k < q16_x j := by
  unfold q16_x
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  have : (j:ℝ) < k := by exact_mod_cast h
  nlinarith [Real.pi_pos]

theorem q16_mem {y : ℝ} : ∀ {k : ℕ}, y ∈ q16_pl k → ∃ j ≤ k, y = q16_x j
  | 0, h => ⟨0, le_rfl, by simpa [q16_pl] using h⟩
  | k + 1, h => by
    simp only [q16_pl, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨j, hj, rfl⟩ := q16_mem h
      exact ⟨j, by omega, rfl⟩

theorem q16_pw : ∀ k : ℕ, (q16_pl k).Pairwise (· < ·)
  | 0 => by simp [q16_pl]
  | k + 1 => by
    simp only [q16_pl, List.pairwise_cons]
    refine ⟨fun y hy => ?_, q16_pw k⟩
    obtain ⟨j, hj, rfl⟩ := q16_mem hy
    exact q16_x_anti (by omega)

theorem q16_head : ∀ k : ℕ, ∃ r, q16_pl k = q16_x k :: r
  | 0 => ⟨[], rfl⟩
  | k + 1 => ⟨q16_pl k, rfl⟩

theorem q16_fval (k : ℕ) : q16_x k * Real.sin (1 / q16_x k) = q16_x k * (-1) ^ k := by
  congr 1
  have : 1 / q16_x k = k * π + π / 2 := by
    unfold q16_x; field_simp
  rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

theorem q16_chain_cons {φ : ℝ → ℝ → ℝ} (hφ : ∀ x y, 0 ≤ φ x y) (x : ℝ) (l : List ℝ) :
    Chapter13.chainSum φ l ≤ Chapter13.chainSum φ (x :: l) := by
  cases l with
  | nil => simp
  | cons y r => rw [Chapter13.chainSum_cons_cons]; linarith [hφ x y]

theorem q16_chain_append {φ : ℝ → ℝ → ℝ} (hφ : ∀ x y, 0 ≤ φ x y) (z : ℝ) :
    ∀ l : List ℝ, Chapter13.chainSum φ l ≤ Chapter13.chainSum φ (l ++ [z])
  | [] => by simp
  | [x] => by simp [hφ x z]
  | x :: y :: r => by
    have := q16_chain_append hφ z (y :: r)
    simp only [List.cons_append, Chapter13.chainSum_cons_cons] at this ⊢
    linarith

theorem q16_chain_ge (k : ℕ) :
    ∑ i ∈ Finset.range k, q16_x i ≤ Chapter13.chainSum
      (fun x y => Real.sqrt ((y - x) ^ 2 + ((fun x => x * Real.sin (1 / x)) y -
        (fun x => x * Real.sin (1 / x)) x) ^ 2)) (q16_pl k) := by
  induction k with
  | zero => simp [q16_pl]
  | succ k ih =>
    obtain ⟨r, hr⟩ := q16_head k
    rw [Finset.sum_range_succ, show q16_pl (k + 1) = q16_x (k + 1) :: q16_pl k from rfl, hr,
      Chapter13.chainSum_cons_cons, ← hr]
    simp only [q16_fval]
    have h1 : q16_x k ≤ Real.sqrt ((q16_x k - q16_x (k + 1)) ^ 2 +
        (q16_x k * (-1) ^ k - q16_x (k + 1) * (-1) ^ (k + 1)) ^ 2) := by
      have he : q16_x k * (-1) ^ k - q16_x (k + 1) * (-1) ^ (k + 1) =
          (-1) ^ k * (q16_x k + q16_x (k + 1)) := by ring
      rw [he]
      calc q16_x k ≤ |(-1) ^ k * (q16_x k + q16_x (k + 1))| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (by linarith [q16_x_pos k, q16_x_pos (k + 1)])]
            linarith [q16_x_pos (k + 1)]
        _ = Real.sqrt (((-1) ^ k * (q16_x k + q16_x (k + 1))) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q16_x k - q16_x (k + 1))])
    simp only at ih ⊢
    linarith

/-- **Problem 16.** For `f(x) = x sin(1/x)` (`0 < x ≤ 1`), `f(0) = 0`, the lengths `ℓ(f, P)` of the
inscribed polygons (Problem 13-25, `Chapter13.polyLen`) for partitions `P` of `[0, 1]` are
unbounded, so `f` has infinite length. (In Lean `0 · sin(1/0) = 0`, so the formula also gives
`f(0) = 0`.) Hint's partitions: `P = {0, 2/((2n+1)π), …, 2/(5π), 2/(3π), 2/π, 1}`. -/
theorem problem16 : ¬ BddAbove (Chapter13.polyLens (fun x => x * Real.sin (1 / x)) 0 1) := by
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := (not_summable_iff_unbounded (a := fun n => 1 / (n:ℝ))
    (fun n _ => by positivity)).mp harmonic_not_summable (π * M)
  have hH := hN (N + 1) (by omega)
  set n := N + 1
  set l : List ℝ := 0 :: (q16_pl n ++ [1]) with hl_def
  have hl : l.Pairwise (· < ·) := by
    simp only [hl_def, List.pairwise_cons, List.pairwise_append, List.mem_append,
      List.mem_singleton, List.pairwise_singleton, List.not_mem_nil]
    refine ⟨fun a ha => ?_, q16_pw n, ⟨fun _ h => h.elim, List.Pairwise.nil⟩, fun a ha b hb => ?_⟩
    · rcases ha with ha | rfl
      · obtain ⟨j, -, rfl⟩ := q16_mem ha; exact q16_x_pos j
      · norm_num
    · obtain ⟨j, -, rfl⟩ := q16_mem ha; rw [hb]; exact q16_x_lt_one j
  have hpts : Chapter13.pts l.toFinset = l :=
    Chapter13.pts_eq_of hl (by rw [List.toFinset_val, List.Nodup.dedup hl.nodup])
  have hP : Chapter13.IsPartition l.toFinset 0 1 := by
    refine ⟨by simp [hl_def], by simp [hl_def], fun x hx => ?_⟩
    rw [List.mem_toFinset] at hx
    simp only [hl_def, List.mem_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx | (rfl | hx)
    · exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨j, -, rfl⟩ := q16_mem hx; exact ⟨(q16_x_pos j).le, (q16_x_lt_one j).le⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · simp at hx
  have hlen := hM ⟨_, hP, rfl⟩
  unfold Chapter13.polyLen at hlen
  rw [hpts] at hlen
  have hφ : ∀ x y : ℝ, 0 ≤ Real.sqrt ((y - x) ^ 2 +
      ((fun x => x * Real.sin (1 / x)) y - (fun x => x * Real.sin (1 / x)) x) ^ 2) :=
    fun x y => Real.sqrt_nonneg _
  have h1 := q16_chain_ge n
  have h2 := q16_chain_append hφ 1 (q16_pl n)
  have h3 := q16_chain_cons hφ 0 (q16_pl n ++ [1])
  have hsum : psum (fun n => 1 / (n:ℝ)) n ≤ π * ∑ i ∈ Finset.range n, q16_x i := by
    rw [psum_eq_range, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold q16_x
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [Real.pi_pos]
  have : π * ∑ i ∈ Finset.range n, q16_x i ≤ π * M :=
    mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  linarith

/-! # Chapter 23, Problems 18–22

* Problem 18: the binomial series `(1 + x)^α = ∑_{k≥0} C(α,k) xᵏ` for `|x| < 1`
  (`Ring.choose α k` is the generalized binomial coefficient `α(α-1)⋯(α-k+1)/k!`).
* Problem 19: Dirichlet's test (via Abel's lemma `p18_abel`), Leibniz's theorem as a corollary,
  the series `∑ cos(nx)/n`, and Abel's test.
* Problem 20: the Cauchy condensation theorem.
* Problem 21: `∑ aₙ²`, `∑ bₙ²` convergent ⇒ `∑ aₙbₙ` convergent; `∑ aₙ/n^α`.
* Problem 22: `aₙ` decreasing, `≥ 0`, summable ⇒ `n aₙ → 0`.
-/

/-! ## General helpers -/

/-- The zero series is summable. -/
theorem p18_zero_summable : IsSummable (fun _ => (0 : ℝ)) :=
  ⟨0, by
    have : psum (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun n => by simp [psum]
    show SeqLim (psum _) 0
    rw [this]; exact seqLim_const 0⟩

/-- A Mathlib-summable sequence (of terms `a₁, a₂, …`) is summable in Spivak's sense. -/
theorem p18_of_summable {a : ℕ → ℝ} (h : Summable (fun i => a (i + 1))) : IsSummable a :=
  (sumsTo_of_hasSum h.hasSum).isSummable

/-- For nonnegative terms, Spivak-summability gives Mathlib-summability. -/
theorem p18_to_summable {a : ℕ → ℝ} (hnn : ∀ n ≥ 1, 0 ≤ a n) (h : IsSummable a) :
    Summable (fun i => a (i + 1)) := by
  obtain ⟨l, hl⟩ := h
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun i => hnn (i + 1) (by omega)) l).mpr
    (sumsTo_iff_tendsto.mp hl)).summable

/-- A sequence with `bₙ₊₁ ≤ bₙ` (`n ≥ 1`) satisfies `b_m ≤ b_n` for `1 ≤ n ≤ m`. -/
theorem p18_anti {b : ℕ → ℝ} (hb : ∀ n ≥ 1, b (n + 1) ≤ b n) {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) : b m ≤ b n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih => exact (hb m (by omega)).trans ih

/-- A nonincreasing sequence with limit `0` is nonnegative. -/
theorem p18_nonneg {b : ℕ → ℝ} (hb : ∀ n ≥ 1, b (n + 1) ≤ b n) (hlim : SeqLim b 0) :
    ∀ n ≥ 1, 0 ≤ b n := by
  intro n hn
  by_contra h
  push_neg at h
  obtain ⟨N, hN⟩ := hlim (-b n) (by linarith)
  have h1 := hN (max N n + 1) (by omega)
  have h2 := p18_anti hb hn (show n ≤ max N n + 1 by omega)
  rw [sub_zero, abs_lt] at h1
  linarith

/-! ## Problem 18: the binomial series -/

/-- `C(α,n) = α(α-1)⋯(α-n+1)/n!`. -/
theorem p18_choose_eq (α : ℝ) (n : ℕ) :
    Ring.choose α n = (∏ i ∈ Finset.range n, (α - i)) / n.factorial := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, descPochhammer_map,
    descPochhammer_eval_eq_prod_range]
  ring

/-- `C(α,n+1) = C(α,n)·(α-n)/(n+1)`. -/
theorem p18_choose_succ (α : ℝ) (n : ℕ) :
    Ring.choose α (n + 1) = Ring.choose α n * (α - n) / (n + 1) := by
  rw [p18_choose_eq, p18_choose_eq, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- If `α` is not a natural number, `C(α,n) ≠ 0`. -/
theorem p18_choose_ne_zero {α : ℝ} (hα : ∀ m : ℕ, α ≠ m) (n : ℕ) : Ring.choose α n ≠ 0 := by
  rw [p18_choose_eq]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hα i)) ?_
  positivity

/-- **Problem 18 (c), the identity** `(n+1)·C(α,n+1) = α·C(α-1,n)`. -/
theorem problem18_identity (α : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * Ring.choose α (n + 1) = α * Ring.choose (α - 1) n := by
  rw [p18_choose_eq, p18_choose_eq, Finset.prod_range_succ', Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ∏ i ∈ Finset.range n, (α - ((i : ℝ) + 1)) = ∏ i ∈ Finset.range n, (α - 1 - i) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [h2]
  field_simp
  ring

/-- `|α - n|/(n+1) → 1`. -/
theorem p18_ratio_lim (α : ℝ) :
    Tendsto (fun n : ℕ => |α - n| / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (α + 1) * (1 / ((n : ℝ) + 1)) - 1) atTop (𝓝 ((α + 1) * 0 - 1)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).sub_const _
  have h2 := h1.abs
  rw [show |(α + 1) * 0 - 1| = 1 by norm_num] at h2
  refine h2.congr fun n => ?_
  have : (0 : ℝ) < n + 1 := by positivity
  have e : (α + 1) * (1 / ((n : ℝ) + 1)) - 1 = (α - n) / (n + 1) := by field_simp; ring
  rw [e, abs_div, abs_of_pos this]

/-- **Problem 18 (a).** For `|r| < 1` the series `∑_{k=0}^∞ C(α,k) rᵏ` converges (by the ratio
test). Written `1`-indexed: the `n`-th term is `C(α,n-1) r^{n-1}`. -/
theorem problem18_a (α r : ℝ) (hr : |r| < 1) :
    IsSummable (fun n => Ring.choose α (n - 1) * r ^ (n - 1)) := by
  by_cases hnat : ∃ m : ℕ, α = m
  · -- finitely many nonzero terms
    obtain ⟨m, rfl⟩ := hnat
    refine (isSummable_congr_eventually (m + 1) (fun n hn => ?_)).mpr p18_zero_summable
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  by_cases hr0 : r = 0
  · subst hr0
    refine (isSummable_congr_eventually 1 (fun n hn => ?_)).mpr p18_zero_summable
    rw [zero_pow (by omega)]; simp
  push_neg at hnat
  -- ratio test for the absolute values
  apply theorem5
  have hpos : ∀ n ≥ 1, 0 < |Ring.choose α (n - 1) * r ^ (n - 1)| := fun n _ =>
    abs_pos.mpr (mul_ne_zero (p18_choose_ne_zero hnat _) (pow_ne_zero _ hr0))
  refine theorem3 hpos ?_ (r := |r|) hr
  rw [← seqLim_shift 1, seqLim_iff_tendsto]
  have := (p18_ratio_lim α).mul_const |r|
  rw [one_mul] at this
  refine this.congr fun n => ?_
  simp only [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  have hc := p18_choose_ne_zero hnat n
  have : (0 : ℝ) < n + 1 := by positivity
  have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr0
  have e : Ring.choose α n * (α - n) / (n + 1) * r ^ (n + 1) / (Ring.choose α n * r ^ n)
      = (α - n) / (n + 1) * r := by
    field_simp; ring
  rw [p18_choose_succ, ← abs_div, e, abs_mul, abs_div, abs_of_pos this]

/-- **Problem 18 (a), consequence.** `lim_{n→∞} C(α,n) rⁿ = 0` for `|r| < 1`. -/
theorem problem18_a' (α r : ℝ) (hr : |r| < 1) :
    SeqLim (fun n => Ring.choose α n * r ^ n) 0 := by
  have := (seqLim_shift 1).mpr (vanishing (problem18_a α r hr))
  simpa using this

/-- The binomial series as a Mathlib `HasSum`, from Mathlib's power series expansion of
`(1 + x)^α` on the unit ball. -/
theorem p18_hasSum (α x : ℝ) (hx : |x| < 1) :
    HasSum (fun n => Ring.choose α n * x ^ n) ((1 + x) ^ α) := by
  have := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α) |>.hasSum (y := x) ?_
  · simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using this
  · simpa [Metric.mem_eball, edist_dist] using hx

/-- The remainder `R_{n,0}(x) = (1+x)^α - ∑_{k=0}^n C(α,k) xᵏ` tends to `0` for `|x| < 1`. -/
theorem p18_remainder (α x : ℝ) (hx : |x| < 1) :
    SeqLim (fun n => (1 + x) ^ α - ∑ k ∈ Finset.range (n + 1), Ring.choose α k * x ^ k) 0 := by
  rw [seqLim_iff_tendsto]
  have h := ((p18_hasSum α x hx).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have := (tendsto_const_nhds (x := (1 + x) ^ α)).sub h
  rw [sub_self] at this
  exact this

/-- **Problem 18 (b).** For `0 ≤ x < 1`, `lim_{n→∞} R_{n,0}(x) = 0`, where
`R_{n,0}(x) = (1+x)^α - ∑_{k=0}^n C(α,k) xᵏ` is the remainder of the Taylor polynomial of
`(1+x)^α` at `0` (whose coefficients are `C(α,k)`). (The limit is obtained from Mathlib's
power-series expansion of `(1+x)^α` rather than from Lagrange's form of the remainder.) -/
theorem problem18_b (α x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    SeqLim (fun n => (1 + x) ^ α - ∑ k ∈ Finset.range (n + 1), Ring.choose α k * x ^ k) 0 :=
  p18_remainder α x (by rw [abs_of_nonneg hx0]; exact hx1)

/-- **Problem 18 (c), first inequality.** If `-1 < x < t ≤ 0` then
`|x(1+t)^{α-1}| ≤ |x|·M` with `M = max(1, (1+x)^{α-1})`. -/
theorem problem18_c_ineq1 (α x t : ℝ) (hx : -1 < x) (hxt : x < t) (ht : t ≤ 0) :
    |x * (1 + t) ^ (α - 1)| ≤ |x| * max 1 ((1 + x) ^ (α - 1)) := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + t := by linarith
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h2 _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases le_total 0 (α - 1) with hα | hα
  · exact (Real.rpow_le_one h2.le (by linarith) hα).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos h1 (by linarith) hα).trans (le_max_right _ _)

/-- **Problem 18 (c), second inequality.** If `-1 < x < t ≤ 0` then `|(x-t)/(1+t)| ≤ |x|`. -/
theorem problem18_c_ineq2 (x t : ℝ) (hx : -1 < x) (hxt : x < t) (ht : t ≤ 0) :
    |(x - t) / (1 + t)| ≤ |x| := by
  have h2 : 0 < 1 + t := by linarith
  rw [abs_div, abs_of_pos h2, abs_of_neg (by linarith : x - t < 0), abs_of_neg (by linarith),
    div_le_iff₀ h2]
  nlinarith

/-- **Problem 18 (c).** For `-1 < x < 0`, `lim_{n→∞} R_{n,0}(x) = 0`. -/
theorem problem18_c (α x : ℝ) (hx0 : -1 < x) (hx1 : x < 0) :
    SeqLim (fun n => (1 + x) ^ α - ∑ k ∈ Finset.range (n + 1), Ring.choose α k * x ^ k) 0 :=
  p18_remainder α x (by rw [abs_of_neg hx1]; linarith)

/-- **Problem 18 (the binomial series).** `(1+x)^α = ∑_{k=0}^∞ C(α,k) xᵏ` for `|x| < 1`
(`1`-indexed: the `n`-th term is `C(α,n-1) x^{n-1}`). -/
theorem problem18 (α x : ℝ) (hx : |x| < 1) :
    SumsTo (fun n => Ring.choose α (n - 1) * x ^ (n - 1)) ((1 + x) ^ α) :=
  sumsTo_of_hasSum (by simpa using p18_hasSum α x hx)

/-! ## Problem 19: Dirichlet's and Abel's tests -/

/-- **Abel's Lemma (Problem 19-35), in the form used for the Cauchy criterion.** If
`b_{n+1} ≥ b_{n+2} ≥ ⋯ ≥ 0` and the partial sums `a_{n+1} + ⋯ + a_k` (`n < k ≤ m`) all have
absolute value `≤ K`, then `|a_{n+1}b_{n+1} + ⋯ + a_m b_m| ≤ K·b_{n+1}`. Proved by summation
by parts: with `S_k = ∑_{i=n+1}^k aᵢ`, `X_m = ∑_{i=n+1}^m aᵢbᵢ` we have
`X_{m+1} - b_{m+1}S_{m+1} = (X_m - b_m S_m) + (b_m - b_{m+1}) S_m`. -/
theorem p18_abel (a b : ℕ → ℝ) (n m : ℕ) (K : ℝ) (hnm : n < m)
    (hb : ∀ i, n < i → b (i + 1) ≤ b i) (hb0 : ∀ i, n < i → 0 ≤ b i)
    (hs : ∀ k, n < k → k ≤ m → |∑ i ∈ Finset.Ioc n k, a i| ≤ K) :
    |∑ i ∈ Finset.Ioc n m, a i * b i| ≤ K * b (n + 1) := by
  have claim : ∀ m, n + 1 ≤ m → (∀ k, n < k → k ≤ m → |∑ i ∈ Finset.Ioc n k, a i| ≤ K) →
      |∑ i ∈ Finset.Ioc n m, a i * b i - b m * ∑ i ∈ Finset.Ioc n m, a i| ≤
        K * (b (n + 1) - b m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.sum_Ioc_succ_top le_rfl, Finset.sum_Ioc_succ_top le_rfl]
      simp only [Finset.Ioc_self, Finset.sum_empty, zero_add, mul_comm, sub_self, abs_zero]
      linarith
    | succ m hm ih =>
      intro hs'
      have ih' := ih fun k hk hkm => hs' k hk (by omega)
      have hSm := hs' m (by omega) (by omega)
      have hbm := hb m (by omega)
      rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
      have e : ∑ i ∈ Finset.Ioc n m, a i * b i + a (m + 1) * b (m + 1) -
          b (m + 1) * (∑ i ∈ Finset.Ioc n m, a i + a (m + 1)) =
          (∑ i ∈ Finset.Ioc n m, a i * b i - b m * ∑ i ∈ Finset.Ioc n m, a i) +
          (b m - b (m + 1)) * ∑ i ∈ Finset.Ioc n m, a i := by ring
      rw [e]
      have h2 : |(b m - b (m + 1)) * ∑ i ∈ Finset.Ioc n m, a i| ≤ (b m - b (m + 1)) * K := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hSm (by linarith)
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ K * (b (n + 1) - b m) + (b m - b (m + 1)) * K := add_le_add ih' h2
        _ = _ := by ring
  have h1 := claim m hnm hs
  have h2 : |b m * ∑ i ∈ Finset.Ioc n m, a i| ≤ b m * K := by
    rw [abs_mul, abs_of_nonneg (hb0 m hnm)]
    exact mul_le_mul_of_nonneg_left (hs m hnm le_rfl) (hb0 m hnm)
  calc _ = |(∑ i ∈ Finset.Ioc n m, a i * b i - b m * ∑ i ∈ Finset.Ioc n m, a i) +
        b m * ∑ i ∈ Finset.Ioc n m, a i| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ K * (b (n + 1) - b m) + b m * K := add_le_add h1 h2
    _ = _ := by ring

/-- **Problem 19 (a) (Dirichlet's test).** If the partial sums of `{aₙ}` are bounded, and
`bₙ ≥ bₙ₊₁` with `lim bₙ = 0`, then `∑ aₙbₙ` converges. -/
theorem problem19_a (a b : ℕ → ℝ) (hA : ∃ B, ∀ n, |psum a n| ≤ B)
    (hb : ∀ n ≥ 1, b (n + 1) ≤ b n) (hlim : SeqLim b 0) :
    IsSummable (fun n => a n * b n) := by
  obtain ⟨B, hB⟩ := hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hb0 := p18_nonneg hb hlim
  rw [cauchy_criterion]
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / (2 * B + 1)) (by positivity)
  refine ⟨N, fun m n hn hnm => ?_⟩
  have habel := p18_abel a b n m (2 * B) hnm (fun i hi => hb i (by omega))
    (fun i hi => hb0 i (by omega)) (fun k hk hkm => by
      rw [← psum_sub (by omega : n ≤ k)]
      calc _ ≤ |psum a k| + |psum a n| := abs_sub _ _
        _ ≤ B + B := add_le_add (hB k) (hB n)
        _ = _ := by ring)
  have h1 := hN (n + 1) (by omega)
  rw [sub_zero, abs_of_nonneg (hb0 _ (by omega)), lt_div_iff₀ (by positivity)] at h1
  have := hb0 (n + 1) (by omega)
  calc _ ≤ 2 * B * b (n + 1) := habel
    _ ≤ b (n + 1) * (2 * B + 1) := by nlinarith
    _ < ε := h1

/-- The partial sums of `1, -1, 1, -1, …` are `(1 - (-1)ⁿ)/2`. -/
theorem p18_psum_alt_one (n : ℕ) :
    psum (fun k => (-1 : ℝ) ^ (k + 1)) n = (1 - (-1) ^ n) / 2 := by
  induction n with
  | zero => simp [psum]
  | succ n ih => rw [psum_succ, ih]; ring

/-- **Problem 19 (b).** Leibniz's Theorem derived from Dirichlet's test: if `aₙ ≥ aₙ₊₁` and
`lim aₙ = 0` then `∑ (-1)^{n+1} aₙ` converges (the partial sums of `(-1)^{n+1}` are `0` or `1`). -/
theorem problem19_b (a : ℕ → ℝ) (hmono : ∀ n ≥ 1, a (n + 1) ≤ a n) (hlim : SeqLim a 0) :
    IsSummable (alt a) := by
  refine problem19_a (fun k => (-1 : ℝ) ^ (k + 1)) a ⟨1, fun n => ?_⟩ hmono hlim
  rw [p18_psum_alt_one]
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num

/-- Problem 15-33: `2 sin(x/2)·∑_{k=1}^n cos kx = sin((n+½)x) - sin(x/2)`. -/
theorem p18_cos_sum (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * psum (fun k => Real.cos (k * x)) n =
      Real.sin ((n + 1 / 2) * x) - Real.sin (x / 2) := by
  induction n with
  | zero => simp [psum]; ring_nf
  | succ n ih =>
    rw [psum_succ, mul_add, ih]
    have h := Real.sin_sub_sin (((n : ℝ) + 1 + 1 / 2) * x) (((n : ℝ) + 1 / 2) * x)
    rw [show (((n : ℝ) + 1 + 1 / 2) * x - ((n : ℝ) + 1 / 2) * x) / 2 = x / 2 by ring,
      show (((n : ℝ) + 1 + 1 / 2) * x + ((n : ℝ) + 1 / 2) * x) / 2 = ((n : ℝ) + 1) * x by ring]
      at h
    push_cast
    linarith

/-- **Problem 19 (c).** `∑ cos(nx)/n` converges if and only if `x` is not of the form `2kπ`
(`k ∈ ℤ`); for `x = 2kπ` it is the harmonic series. -/
theorem problem19_c (x : ℝ) :
    IsSummable (fun n => Real.cos (n * x) / n) ↔ ¬ ∃ k : ℤ, x = 2 * k * π := by
  constructor
  · rintro h ⟨k, rfl⟩
    apply harmonic_not_summable
    refine (isSummable_congr fun n hn => ?_).mp h
    have : (n : ℝ) * (2 * k * π) = ((n * k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    rw [this, Real.cos_int_mul_two_pi]
  · intro hx
    have hs : Real.sin (x / 2) ≠ 0 := by
      intro h0
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
      exact hx ⟨m, by linarith⟩
    have hA : ∃ B, ∀ n, |psum (fun k => Real.cos (k * x)) n| ≤ B := by
      refine ⟨1 / |Real.sin (x / 2)|, fun n => ?_⟩
      have hpos : 0 < |Real.sin (x / 2)| := abs_pos.mpr hs
      have e := p18_cos_sum x n
      rw [le_div_iff₀ hpos]
      have h1 : |2 * Real.sin (x / 2) * psum (fun k => Real.cos (k * x)) n| ≤ 2 := by
        rw [e]
        calc _ ≤ |Real.sin ((n + 1 / 2) * x)| + |Real.sin (x / 2)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      rw [abs_mul, abs_mul] at h1
      norm_num at h1
      linarith
    have := problem19_a _ (fun n => 1 / (n : ℝ)) hA (fun n hn => by
      apply one_div_le_one_div_of_le (by exact_mod_cast hn)
      push_cast; linarith) lim_inv_nat
    refine (isSummable_congr fun n hn => ?_).mp this
    ring

/-- **Problem 19 (d) (Abel's test).** If `∑ aₙ` converges and `{bₙ}` is bounded and either
nondecreasing or nonincreasing, then `∑ aₙbₙ` converges. -/
theorem problem19_d (a b : ℕ → ℝ) (ha : IsSummable a)
    (hmono : (∀ n ≥ 1, b n ≤ b (n + 1)) ∨ (∀ n ≥ 1, b (n + 1) ≤ b n))
    (hbdd : ∃ M, ∀ n ≥ 1, |b n| ≤ M) : IsSummable (fun n => a n * b n) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨l, hl⟩ := ha
  have hA : ∃ B, ∀ n, |psum a n| ≤ B := seqLim_bdd hl
  rcases hmono with hinc | hdec
  · have hm : Monotone (fun n => b (n + 1)) :=
      monotone_nat_of_le_succ fun n => hinc (n + 1) (by omega)
    have hB : BddAbove (range fun n => b (n + 1)) :=
      ⟨M, by rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (hM _ (by omega))⟩
    set β := ⨆ n, b (n + 1)
    have hlim : SeqLim b β :=
      (seqLim_shift 1).mp (seqLim_iff_tendsto.mpr (tendsto_atTop_ciSup hm hB))
    have hc := problem19_a a (fun n => β - b n) hA (fun n hn => by linarith [hinc n hn])
      (by simpa using seqLim_sub (seqLim_const β) hlim)
    refine (isSummable_congr fun n hn => ?_).mp ((IsSummable.const_mul β ⟨l, hl⟩).sub hc)
    ring
  · have hm : Antitone (fun n => b (n + 1)) :=
      antitone_nat_of_succ_le fun n => hdec (n + 1) (by omega)
    have hB : BddBelow (range fun n => b (n + 1)) :=
      ⟨-M, by rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (hM (n + 1) (by omega))⟩
    set β := ⨅ n, b (n + 1)
    have hlim : SeqLim b β :=
      (seqLim_shift 1).mp (seqLim_iff_tendsto.mpr (tendsto_atTop_ciInf hm hB))
    have hc := problem19_a a (fun n => b n - β) hA (fun n hn => by linarith [hdec n hn])
      (by simpa using seqLim_sub hlim (seqLim_const β))
    refine (isSummable_congr fun n hn => ?_).mp ((IsSummable.const_mul β ⟨l, hl⟩).add hc)
    ring

/-! ## Problem 20: Cauchy condensation -/

theorem q20_anti {a : ℕ → ℝ} (h : ∀ n ≥ 1, a (n + 1) ≤ a n) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    a n ≤ a m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (h n (by omega)).trans ih

/-- **Problem 20 (the Cauchy Condensation Theorem).** If `{aₙ}` is decreasing, `lim aₙ = 0` and
`∑ aₙ` converges, then `∑ 2ⁿ a_{2ⁿ}` converges. -/
theorem problem20 {a : ℕ → ℝ} (hmono : ∀ n ≥ 1, a (n + 1) ≤ a n) (hlim : SeqLim a 0)
    (hs : IsSummable a) : IsSummable (fun n => (2 : ℝ) ^ n * a (2 ^ n)) := by
  have ha0 : ∀ n ≥ 1, 0 ≤ a n := p18_nonneg hmono hlim
  set g : ℕ → ℝ := fun n => if n = 0 then a 1 else a n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]; split_ifs with h
    · exact ha0 1 le_rfl
    · exact ha0 n (by omega)
  have hgm : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g n ≤ g m := fun m n hm hmn => by
    simp only [hg, if_neg (show n ≠ 0 by omega), if_neg (show m ≠ 0 by omega)]
    exact q20_anti hmono hm hmn
  have hsg : Summable g := by
    rw [← summable_nat_add_iff 1]
    have := (p1_iff_summable ha0).mp hs
    refine this.congr fun n => ?_
    simp [hg]
  have hc := (summable_condensed_iff_of_nonneg hg0 hgm).mpr hsg
  have hpos : ∀ n ≥ 1, 0 ≤ (2 : ℝ) ^ n * a (2 ^ n) := fun n _ =>
    mul_nonneg (by positivity) (ha0 _ Nat.one_le_two_pow)
  rw [p1_iff_summable hpos]
  have := (summable_nat_add_iff 1).mpr hc
  refine this.congr fun n => ?_
  simp only [hg, if_neg (show 2 ^ (n + 1) ≠ 0 by positivity)]

/-- The remark in Problem 20: the divergence of `∑ 1/n` is a special case of condensation — if
`∑ 1/n` converged then so would `∑ 2ⁿ (1/2ⁿ) = ∑ 1`. -/
theorem problem20_harmonic : ¬ IsSummable (fun n => 1 / (n : ℝ)) := by
  intro h
  have h2 := problem20 (a := fun n => 1 / (n : ℝ))
    (fun n hn => one_div_le_one_div_of_le (by exact_mod_cast hn) (by push_cast; linarith))
    lim_inv_nat h
  obtain ⟨N, hN⟩ := vanishing h2 (1 / 2) (by norm_num)
  have := hN (N + 1) (by omega)
  have e : (2 : ℝ) ^ (N + 1) * (1 / ((2 ^ (N + 1) : ℕ) : ℝ)) = 1 := by push_cast; field_simp
  simp only at this
  rw [e] at this
  norm_num at this

/-! ## Problem 21 -/

/-- **Problem 21 (a).** If `∑ aₙ²` and `∑ bₙ²` converge, then `∑ aₙbₙ` converges (absolutely),
since `|aₙbₙ| ≤ (aₙ² + bₙ²)/2`. -/
theorem problem21_a {a b : ℕ → ℝ} (ha : IsSummable (fun n => a n ^ 2))
    (hb : IsSummable (fun n => b n ^ 2)) :
    AbsSummable (fun n => a n * b n) ∧ IsSummable (fun n => a n * b n) := by
  have h : AbsSummable (fun n => a n * b n) :=
    theorem1 (fun n _ => abs_nonneg _) (fun n _ => by
      show |a n * b n| ≤ 1 / 2 * (a n ^ 2 + b n ^ 2)
      rw [abs_mul]
      nlinarith [sq_nonneg (|a n| - |b n|), sq_abs (a n), sq_abs (b n)])
      ((ha.add hb).const_mul (1 / 2))
  exact ⟨h, theorem5 h⟩

/-- **Problem 21 (b).** If `∑ aₙ²` converges, then `∑ aₙ/n^α` converges for every `α > 1/2`
(apply (a) with `bₙ = 1/n^α`, using `∑ 1/n^{2α} < ∞`). -/
theorem problem21_b {a : ℕ → ℝ} (ha : IsSummable (fun n => a n ^ 2)) {α : ℝ} (hα : 1 / 2 < α) :
    IsSummable (fun n => a n / (n : ℝ) ^ α) := by
  have hb : IsSummable (fun n => (1 / (n : ℝ) ^ α) ^ 2) := by
    refine (isSummable_congr fun n hn => ?_).mp ((p_series (2 * α)).mpr (by linarith))
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_pow, one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hn']
    push_cast; ring_nf
  refine (isSummable_congr fun n _ => ?_).mp (problem21_a ha hb).2
  ring

/-! ## Problem 22 -/

/-- **Problem 22.** If `{aₙ}` is decreasing, each `aₙ ≥ 0`, and `∑ aₙ` converges, then
`lim n aₙ = 0`. (Cauchy criterion: `(n - [n/2]) aₙ ≤ a_{[n/2]+1} + ⋯ + aₙ → 0`.) -/
theorem problem22 {a : ℕ → ℝ} (hmono : ∀ n ≥ 1, a (n + 1) ≤ a n) (hnn : ∀ n ≥ 1, 0 ≤ a n)
    (hs : IsSummable a) : SeqLim (fun n => (n : ℝ) * a n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := (cauchy_criterion a).mp hs (ε / 2) (by linarith)
  refine ⟨2 * N + 4, fun n hn => ?_⟩
  set k := n / 2
  have hk1 : N < k := by omega
  have hk2 : k < n := by omega
  have h1 := hN n k hk1 hk2
  have hsum : ((n - k : ℕ) : ℝ) * a n ≤ ∑ i ∈ Finset.Ioc k n, a i := by
    have := Finset.sum_le_sum (s := Finset.Ioc k n) (f := fun _ => a n) (g := a) fun i hi => by
      have := Finset.mem_Ioc.mp hi
      exact q20_anti hmono (by omega) this.2
    rwa [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at this
  have hsn : 0 ≤ ∑ i ∈ Finset.Ioc k n, a i :=
    Finset.sum_nonneg fun i hi => hnn i (by have := Finset.mem_Ioc.mp hi; omega)
  rw [abs_of_nonneg hsn] at h1
  have han := hnn n (by omega)
  have h2 : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k) := by omega
    exact_mod_cast this
  rw [sub_zero, abs_of_nonneg (by positivity)]
  nlinarith

/-!
# Chapter 23, Problems 23–27

* Problem 23: bounded partial sums and `aₙ → 0` do not imply convergence
  (counterexample with partial sums `sₙ = sin √n`).
* Problem 24: `aₙ ≥ 0`, `∑ aₙ` diverges ⇒ `∑ aₙ/(1+aₙ)` diverges, and the converse.
* Problem 25: infinite products (`ProdConverges`, `ProdTo`).
* Problem 26: `∏_{n≥2} (1 - 1/n²) = 1/2`, `∏_{n≥1} (1 + x^{2ⁿ}) = 1/(1-x²)`.
* Problem 27: Egyptian fractions.
-/

/-! ## Problem 23 -/

/-- Problem 23 (the easy facts): if `∑ aₙ` converges, then the partial sums are bounded and
`aₙ → 0`. -/
theorem problem23_bounded_of_summable {a : ℕ → ℝ} (h : IsSummable a) :
    (∃ M, ∀ n, |psum a n| ≤ M) ∧ SeqLim a 0 := by
  obtain ⟨l, hl⟩ := h
  exact ⟨seqLim_bdd hl, vanishing ⟨l, hl⟩⟩

/-- The counterexample sequence for Problem 23: `aₙ = sin √n − sin √(n-1)`, so that the
partial sums are `sₙ = sin √n`. -/
noncomputable def p23_a (n : ℕ) : ℝ := Real.sin (√(n : ℝ)) - Real.sin (√((n - 1 : ℕ) : ℝ))

theorem p23_psum (n : ℕ) : psum p23_a n = Real.sin (√(n : ℝ)) := by
  rw [psum_eq_range]
  have : ∀ i, p23_a (i + 1) = Real.sin (√((i + 1 : ℕ) : ℝ)) - Real.sin (√(i : ℝ)) := by
    intro i; simp [p23_a]
  simp only [this]
  rw [Finset.sum_range_sub (fun i : ℕ => Real.sin (√(i : ℝ)))]
  simp

/-- `sin k` does not converge as `k → ∞` through the naturals. -/
theorem p23_sin_nat_not_tendsto (L : ℝ) :
    ¬ Tendsto (fun k : ℕ => Real.sin k) atTop (𝓝 L) := by
  intro h
  have h1 : Tendsto (fun k : ℕ => Real.sin ((k + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ => Real.sin ((k + 2 : ℕ) : ℝ)) atTop (𝓝 L) :=
    h.comp (tendsto_add_atTop_nat 2)
  -- sin(k+2) - sin k = 2 cos(k+1) sin 1
  have hc1 : Tendsto (fun k : ℕ => Real.cos ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hd := (h2.sub h).div_const (2 * Real.sin 1)
    simp only [sub_self, zero_div] at hd
    refine hd.congr (fun k => ?_)
    have hs : Real.sin 1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi one_pos
      (by linarith [Real.pi_gt_three])).ne'
    push_cast
    have e1 : ((k : ℝ) + 2) = ((k : ℝ) + 1) + 1 := by ring
    have e2 : (k : ℝ) = ((k : ℝ) + 1) - 1 := by ring
    rw [e1, Real.sin_add]
    conv_lhs => rw [show Real.sin (k : ℝ) = Real.sin (((k : ℝ) + 1) - 1) by rw [← e2]]
    rw [Real.sin_sub]
    field_simp
    ring
  have hc : Tendsto (fun k : ℕ => Real.cos k) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; exact hc1
  have h2k : Tendsto (fun k : ℕ => Real.sin ((2 * k : ℕ) : ℝ)) atTop (𝓝 L) :=
    h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h2k' : Tendsto (fun k : ℕ => Real.sin ((2 * k : ℕ) : ℝ)) atTop (𝓝 (2 * L * 0)) := by
    refine ((h.const_mul 2).mul hc).congr (fun k => ?_)
    push_cast; rw [Real.sin_two_mul]
  have hL : L = 0 := by simpa using tendsto_nhds_unique h2k h2k'
  have hone : Tendsto (fun k : ℕ => Real.sin k ^ 2 + Real.cos k ^ 2) atTop (𝓝 (L ^ 2 + 0 ^ 2)) :=
    (h.pow 2).add (hc.pow 2)
  simp only [Real.sin_sq_add_cos_sq] at hone
  have := tendsto_nhds_unique tendsto_const_nhds hone
  rw [hL] at this; norm_num at this

/-- `√(n+1) − √n ≤ 1/√(n+1)`. -/
theorem p23_sqrt_diff (n : ℕ) :
    √((n + 1 : ℕ) : ℝ) - √(n : ℝ) ≤ 1 / √((n + 1 : ℕ) : ℝ) := by
  have hpos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hsq1 : √((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hsq0 : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ hpos]
  nlinarith

theorem p23_a_lim : SeqLim p23_a 0 := by
  rw [seqLim_iff_tendsto]
  have hb : Tendsto (fun n : ℕ => 1 / √((n : ℕ) : ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => √((n : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Pi.inv_def] using this.inv_tendsto_atTop
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : p23_a (m + 1) = Real.sin (√((m + 1 : ℕ) : ℝ)) - Real.sin (√(m : ℝ)) := by
    simp [p23_a]
  show |p23_a (m + 1)| ≤ _
  rw [e]
  refine (Real.abs_sin_sub_sin_le _ _).trans ?_
  rw [abs_of_nonneg (by
    have := Real.sqrt_le_sqrt (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith)
    linarith)]
  exact p23_sqrt_diff m

/-- **Problem 23.** Bounded partial sums together with `aₙ → 0` do not imply convergence:
with `aₙ = sin √n − sin √(n−1)` the partial sums are `sₙ = sin √n` (bounded by 1),
`|aₙ| ≤ √n − √(n−1) → 0`, but `sin √n` does not converge (its subsequence `sin k` along
`n = k²` does not converge). -/
theorem problem23 : ∃ a : ℕ → ℝ, (∃ M, ∀ n, |psum a n| ≤ M) ∧ SeqLim a 0 ∧ ¬ IsSummable a := by
  refine ⟨p23_a, ⟨1, fun n => by rw [p23_psum]; exact Real.abs_sin_le_one _⟩, p23_a_lim, ?_⟩
  rintro ⟨L, hL⟩
  rw [seqLim_iff_tendsto] at hL
  apply p23_sin_nat_not_tendsto L
  have := hL.comp (tendsto_pow_atTop (two_ne_zero) : Tendsto (fun k : ℕ => k ^ 2) atTop atTop)
  refine this.congr (fun k => ?_)
  simp [p23_psum]

/-! ## Problem 24 -/

/-- **Problem 24.** If `aₙ ≥ 0` and `∑ aₙ` diverges, then `∑ aₙ/(1+aₙ)` also diverges.
(If `∑ aₙ/(1+aₙ)` converged, its terms would tend to `0`, so eventually `aₙ/(1+aₙ) < 1/2`,
whence `aₙ < 1` and `aₙ ≤ 2 aₙ/(1+aₙ)`; compare.) -/
theorem problem24 {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) (hd : ¬ IsSummable a) :
    ¬ IsSummable (fun n => a n / (1 + a n)) := by
  intro hb
  obtain ⟨N, hN⟩ := vanishing hb (1 / 2) (by norm_num)
  apply hd
  refine comparison_eventually N (fun n hn => ha n (by omega)) (fun n hn => ?_)
    (hb.const_mul 2)
  have h0 := ha n (by omega)
  have h1 := hN n hn
  simp only [sub_zero] at h1
  have hp : 0 < 1 + a n := by linarith
  rw [abs_of_nonneg (div_nonneg h0 hp.le), div_lt_iff₀ hp] at h1
  show a n ≤ 2 * (a n / (1 + a n))
  rw [mul_div_assoc', le_div_iff₀ hp]
  nlinarith

/-- **Problem 24, the converse.** The converse does hold: if `aₙ ≥ 0` and `∑ aₙ/(1+aₙ)`
diverges, then `∑ aₙ` diverges, since `0 ≤ aₙ/(1+aₙ) ≤ aₙ`. -/
theorem problem24_converse {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n)
    (hd : ¬ IsSummable (fun n => a n / (1 + a n))) : ¬ IsSummable a := by
  intro hs
  apply hd
  refine theorem1 (fun n hn => div_nonneg (ha n hn) (by linarith [ha n hn])) (fun n hn => ?_) hs
  have h0 := ha n hn
  exact div_le_self h0 (by linarith)

/-! ## Problem 25: infinite products -/

/-- The infinite product `∏_{n=1}^∞ bₙ` converges (Spivak): every `bₙ ≠ 0` and the partial
products `pₙ = ∏_{i=1}^n bᵢ` converge to a limit `≠ 0`. (The OCR "bn = 0 … lim pn = 0" is
`bₙ ≠ 0`, `lim pₙ ≠ 0`.) -/
def ProdConverges (b : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, b n ≠ 0) ∧ ∃ p, p ≠ 0 ∧ SeqLim (fun n => ∏ i ∈ Finset.Icc 1 n, b i) p

/-- The infinite product `∏_{n=1}^∞ bₙ` converges (in Spivak's sense) and equals `p`. -/
def ProdTo (b : ℕ → ℝ) (p : ℝ) : Prop :=
  (∀ n ≥ 1, b n ≠ 0) ∧ p ≠ 0 ∧ SeqLim (fun n => ∏ i ∈ Finset.Icc 1 n, b i) p

theorem p23_prodTo_converges {b : ℕ → ℝ} {p : ℝ} (h : ProdTo b p) : ProdConverges b :=
  ⟨h.1, p, h.2.1, h.2.2⟩

theorem p23_prod_succ (b : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 (n + 1), b i = (∏ i ∈ Finset.Icc 1 n, b i) * b (n + 1) :=
  Finset.prod_Icc_succ_top (by omega) b

theorem p23_prod_ne_zero {b : ℕ → ℝ} (hb : ∀ n ≥ 1, b n ≠ 0) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, b i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => hb i (Finset.mem_Icc.mp hi).1

/-- **Problem 25(a).** If `∏ (1 + aₙ)` converges, then `aₙ → 0`
(because `1 + aₙ = pₙ / pₙ₋₁ → p/p = 1`). -/
theorem problem25_a {a : ℕ → ℝ} (h : ProdConverges (fun n => 1 + a n)) : SeqLim a 0 := by
  obtain ⟨hb, p, hp, hl⟩ := h
  rw [← seqLim_shift 1, seqLim_iff_tendsto]
  rw [seqLim_iff_tendsto] at hl
  have h1 := (hl.comp (tendsto_add_atTop_nat 1)).div hl hp
  rw [div_self hp] at h1
  have h2 := h1.sub_const 1
  rw [sub_self] at h2
  refine h2.congr (fun n => ?_)
  show (∏ i ∈ Finset.Icc 1 (n + 1), (1 + a i)) / (∏ i ∈ Finset.Icc 1 n, (1 + a i)) - 1 = _
  rw [p23_prod_succ, mul_div_cancel_left₀ _ (p23_prod_ne_zero hb n)]
  ring

/-- The partial products are `exp` of the partial sums of the logarithms, when all factors are
positive. -/
theorem p23_prod_eq_exp {a : ℕ → ℝ} (hpos : ∀ n ≥ 1, 0 < 1 + a n) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, (1 + a i) = Real.exp (psum (fun i => Real.log (1 + a i)) n) := by
  have hp : 0 < ∏ i ∈ Finset.Icc 1 n, (1 + a i) :=
    Finset.prod_pos fun i hi => hpos i (Finset.mem_Icc.mp hi).1
  rw [psum, ← Real.log_prod (fun i hi => (hpos i (Finset.mem_Icc.mp hi).1).ne'),
    Real.exp_log hp]

/-- **Problem 25(b).** Assuming `1 + aₙ > 0` for all `n ≥ 1` (needed for `log (1 + aₙ)` to be
defined in Spivak's sense), `∏ (1 + aₙ)` converges iff `∑ log (1 + aₙ)` converges.
**Correction to Spivak:** the hypothesis `1 + aₙ > 0` is implicit in the book (the logarithm is
only defined for positive arguments); with Lean's convention `log x = log |x|` the equivalence
fails without it, see `problem25_b_needs_pos`. -/
theorem problem25_b {a : ℕ → ℝ} (hpos : ∀ n ≥ 1, 0 < 1 + a n) :
    ProdConverges (fun n => 1 + a n) ↔ IsSummable (fun n => Real.log (1 + a n)) := by
  constructor
  · rintro ⟨hb, p, hp, hl⟩
    rw [seqLim_iff_tendsto] at hl
    refine ⟨Real.log p, ?_⟩
    rw [seqLim_iff_tendsto]
    refine (hl.log hp).congr (fun n => ?_)
    rw [p23_prod_eq_exp hpos, Real.log_exp]
  · rintro ⟨L, hL⟩
    refine ⟨fun n hn => (hpos n hn).ne', Real.exp L, (Real.exp_pos L).ne', ?_⟩
    rw [seqLim_iff_tendsto] at hL
    rw [seqLim_iff_tendsto]
    refine ((Real.continuous_exp.tendsto L).comp hL).congr (fun n => ?_)
    rw [p23_prod_eq_exp hpos]; rfl

/-- **Problem 25(b), the positivity hypothesis is needed** (with Lean's `log x = log |x|`):
for `aₙ = -2`, `∑ log (1 + aₙ) = ∑ log (-1) = ∑ 0` converges, but the partial products
`(-1)ⁿ` of `∏ (1 + aₙ)` do not converge. -/
theorem problem25_b_needs_pos :
    IsSummable (fun n => Real.log (1 + (fun _ : ℕ => (-2 : ℝ)) n)) ∧
      ¬ ProdConverges (fun n => 1 + (fun _ : ℕ => (-2 : ℝ)) n) := by
  constructor
  · refine ⟨0, ?_⟩
    have : psum (fun n => Real.log (1 + (fun _ : ℕ => (-2 : ℝ)) n)) = fun _ => 0 := by
      funext n
      have : Real.log (1 + (-2 : ℝ)) = 0 := by
        rw [show (1 + (-2 : ℝ)) = -1 by norm_num, Real.log_neg_eq_log, Real.log_one]
      simp [psum, this]
    show SeqLim _ 0
    rw [this]; exact seqLim_const 0
  · rintro ⟨-, p, hp, hl⟩
    rw [seqLim_iff_tendsto] at hl
    have h1 := hl.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => ∏ i ∈ Finset.Icc 1 (n + 1), (1 + (fun _ : ℕ => (-2 : ℝ)) i))
        atTop (𝓝 (-p)) :=
      hl.neg.congr (fun n => by rw [p23_prod_succ]; norm_num)
    have := tendsto_nhds_unique h1 h2
    exact hp (by linarith)

/-- **Problem 25(c).** For `aₙ ≥ 0`, `∏ (1 + aₙ)` converges iff `∑ aₙ` converges.
(Uses 25(b), `aₙ/(1+aₙ) ≤ log (1 + aₙ) ≤ aₙ` and Problem 24.) -/
theorem problem25_c {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) :
    ProdConverges (fun n => 1 + a n) ↔ IsSummable a := by
  have hpos : ∀ n ≥ 1, 0 < 1 + a n := fun n hn => by linarith [ha n hn]
  rw [problem25_b hpos]
  have hlog0 : ∀ n ≥ 1, 0 ≤ Real.log (1 + a n) := fun n hn =>
    Real.log_nonneg (by linarith [ha n hn])
  constructor
  · intro hl
    by_contra hd
    apply problem24 ha hd
    refine theorem1 (fun n hn => div_nonneg (ha n hn) (hpos n hn).le) (fun n hn => ?_) hl
    have := Real.one_sub_inv_le_log_of_pos (hpos n hn)
    have e : a n / (1 + a n) = 1 - (1 + a n)⁻¹ := by
      field_simp [(hpos n hn).ne']; ring
    rw [e]; exact this
  · intro hs
    refine theorem1 hlog0 (fun n hn => ?_) hs
    have := Real.log_le_sub_one_of_pos (hpos n hn)
    linarith

/-! ## Problem 26 -/

theorem p23_26a_partial (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, (1 - 1 / ((i : ℝ) + 1) ^ 2) = ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [p23_prod_succ, ih]
    push_cast
    field_simp
    ring

/-- **Problem 26(a).** `∏_{n=2}^∞ (1 - 1/n²) = 1/2`. Written with the index shift `n = m + 1`:
the `m`-th factor (`m ≥ 1`) is `1 - 1/(m+1)²`. The partial products are
`∏_{m=1}^N (1 - 1/(m+1)²) = (N+2)/(2(N+1))`. -/
theorem problem26_a : ProdTo (fun m => 1 - 1 / ((m : ℝ) + 1) ^ 2) (1 / 2) := by
  refine ⟨fun m hm => ?_, by norm_num, ?_⟩
  · have h1 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h2 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    intro h; linarith
  · rw [seqLim_iff_tendsto]
    have : Tendsto (fun N : ℕ => 1 / 2 + 1 / 2 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (1 / 2 + 1 / 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
    rw [mul_zero, add_zero] at this
    refine this.congr (fun N => ?_)
    rw [p23_26a_partial]
    field_simp
    ring

theorem p23_one_add_ne_zero {x : ℝ} (hx : |x| < 1) {k : ℕ} (hk : k ≠ 0) : 1 + x ^ k ≠ 0 := by
  have : |x ^ k| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx hk
  intro h
  have e : x ^ k = -1 := by linarith
  rw [e] at this; norm_num at this

theorem p23_26b_partial {x : ℝ} (hx : |x| < 1) (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, (1 + x ^ (2 ^ i)) = (1 - x ^ (2 ^ (N + 1))) / (1 - x ^ 2) := by
  have hx2 : 1 - x ^ 2 ≠ 0 := by
    have : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  induction N with
  | zero => simp [hx2]
  | succ N ih =>
    rw [p23_prod_succ, ih]
    field_simp
    rw [show 2 ^ (N + 1 + 1) = 2 ^ (N + 1) * 2 by ring, pow_mul]
    ring

theorem p23_26b'_partial {x : ℝ} (hx : |x| < 1) (N : ℕ) :
    ∏ i ∈ Finset.Icc 1 N, (1 + x ^ (2 ^ (i - 1))) = (1 - x ^ (2 ^ N)) / (1 - x) := by
  have hx1 : 1 - x ≠ 0 := by
    have := (abs_lt.mp hx).2; linarith
  induction N with
  | zero => simp [hx1]
  | succ N ih =>
    rw [p23_prod_succ, ih]
    field_simp
    rw [show N + 1 - 1 = N by omega, show 2 ^ (N + 1) = 2 ^ N * 2 by ring, pow_mul]
    ring

theorem p23_pow_two_pow_tendsto {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => x ^ (2 ^ (N + k))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun N : ℕ => 2 ^ (N + k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp (tendsto_add_atTop_nat k)
  exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx).comp h2

/-- **Problem 26(b).** For `|x| < 1`, `∏_{n=1}^∞ (1 + x^{2ⁿ}) = 1/(1 - x²)` (product from
`n = 1`, as printed). The partial products are `(1 - x^{2^{N+1}})/(1 - x²)`. -/
theorem problem26_b {x : ℝ} (hx : |x| < 1) :
    ProdTo (fun n => 1 + x ^ (2 ^ n)) (1 / (1 - x ^ 2)) := by
  have hx2 : 1 - x ^ 2 ≠ 0 := by
    have : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  refine ⟨fun n hn => p23_one_add_ne_zero hx (by positivity), by simpa using hx2, ?_⟩
  rw [seqLim_iff_tendsto]
  have := ((p23_pow_two_pow_tendsto hx 1).const_sub 1).div_const (1 - x ^ 2)
  rw [sub_zero] at this
  exact this.congr (fun N => (p23_26b_partial hx N).symm)

/-- **Problem 26(b), starting at `n = 0`.** For `|x| < 1`, `∏_{n=0}^∞ (1 + x^{2ⁿ}) = 1/(1 - x)`;
in our indexing from 1, the `m`-th factor is `1 + x^{2^{m-1}}`, and the partial products are
`(1 - x^{2^N})/(1 - x)`. -/
theorem problem26_b' {x : ℝ} (hx : |x| < 1) :
    ProdTo (fun m => 1 + x ^ (2 ^ (m - 1))) (1 / (1 - x)) := by
  have hx1 : 1 - x ≠ 0 := by
    have := (abs_lt.mp hx).2; linarith
  refine ⟨fun n hn => p23_one_add_ne_zero hx (by positivity), by simpa using hx1, ?_⟩
  rw [seqLim_iff_tendsto]
  have := ((p23_pow_two_pow_tendsto hx 0).const_sub 1).div_const (1 - x)
  rw [sub_zero] at this
  exact this.congr (fun N => (p23_26b'_partial hx N).symm)

/-! ## Problem 27: Egyptian fractions -/

/-- **Problem 27, the example.** `27/31 = 1/2 + 1/3 + 1/27 + 1/1674`, via the greedy steps
`27/31 − 1/2 = 23/62`, `23/62 − 1/3 = 7/186`, `7/186 − 1/27 = 1/1674` (numerators
`23, 7, 1` decrease). -/
theorem problem27_example :
    ((27 : ℚ) / 31 - 1 / 2 = 23 / 62 ∧ (23 : ℚ) / 62 - 1 / 3 = 7 / 186 ∧
      (7 : ℚ) / 186 - 1 / 27 = 1 / 1674) ∧
    (27 : ℚ) / 31 = 1 / 2 + 1 / 3 + 1 / 27 + 1 / 1674 ∧
    (27 : ℚ) / 31 = ∑ k ∈ ({2, 3, 27, 1674} : Finset ℕ), 1 / (k : ℚ) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_⟩
  simp [Finset.sum_insert]
  norm_num

/-- **Problem 27(a), the key step (numerators decrease).** If `1/(n+1) < p/q < 1/n` with
`p, q` positive naturals, then `p/q − 1/(n+1) = p'/q'` with `p' = p(n+1) − q`, `q' = q(n+1)`,
and `0 < p' < p`. -/
theorem problem27_a_step (p q n : ℕ) (hp : 0 < p) (hq : 0 < q) (hn : 1 ≤ n)
    (h1 : (1 : ℚ) / (n + 1) < p / q) (h2 : (p : ℚ) / q < 1 / n) :
    q < p * (n + 1) ∧ p * (n + 1) - q < p ∧
      (p : ℚ) / q - 1 / (n + 1) = ((p * (n + 1) - q : ℕ) : ℚ) / (q * (n + 1)) := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) hq'] at h1
  rw [div_lt_div_iff₀ hq' hn'] at h2
  have a1 : q < p * (n + 1) := by exact_mod_cast (by linarith : (q : ℚ) < p * (n + 1))
  have a2 : p * n < q := by exact_mod_cast (by linarith : (p : ℚ) * n < q)
  refine ⟨a1, ?_, ?_⟩
  · have : p * (n + 1) = p * n + p := by ring
    omega
  · rw [Nat.cast_sub a1.le]
    push_cast
    field_simp

/-- Problem 27(a), in natural-number form: if `p n < q` (i.e. `p/q < 1/n`), `p > 0`, `n ≥ 1`,
then `p/q` is a sum of distinct `1/k` with all `k > n`. By strong induction on the numerator. -/
theorem p23_egypt_nat (p : ℕ) : ∀ q n : ℕ, 0 < p → 1 ≤ n → p * n < q →
    ∃ S : Finset ℕ, (∀ k ∈ S, n < k) ∧ (p : ℚ) / q = ∑ k ∈ S, 1 / (k : ℚ) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro q n hp hn hpq
  have hex : ∃ m, q ≤ p * m := ⟨q, by nlinarith⟩
  set m := Nat.find hex with hmdef
  have hm : q ≤ p * m := Nat.find_spec hex
  have hmin : ∀ j < m, ¬ q ≤ p * j := fun j hj => Nat.find_min hex hj
  have hq : 0 < q := by nlinarith
  have hnm : n < m := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_left p hc
    omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hmin' : p * m' < q := by
    have := hmin m' (by omega); omega
  have hpm : p * m = p * m' + p := by rw [hm']; ring
  have hpn : p ≤ p * n := Nat.le_mul_of_pos_right p hn
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  rcases hm.lt_or_eq with hlt | heq
  · -- q < p m: subtract 1/m, the numerator drops to p m - q < p
    set p' := p * m - q with hp'
    have hp'p : p' < p := by omega
    have hp'q : p' < q := by omega
    obtain ⟨S, hS, hsum⟩ := ih p' hp'p (q * m) m (by omega) (by omega)
      (Nat.mul_lt_mul_of_pos_right hp'q (by omega))
    have hmS : m ∉ S := fun h => lt_irrefl _ (hS m h)
    refine ⟨insert m S, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hnm
      · exact lt_trans hnm (hS k hk)
    · rw [Finset.sum_insert hmS, ← hsum, hp', Nat.cast_sub hlt.le]
      push_cast
      field_simp
      ring
  · -- q = p m: p/q = 1/m exactly
    refine ⟨{m}, by simpa using hnm, ?_⟩
    rw [Finset.sum_singleton, heq]
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp
    push_cast
    field_simp

/-- **Problem 27(a).** If `x` is rational with `0 < x < 1/n` (`n ≥ 1`), then `x` is a finite sum
of distinct numbers `1/k`, all with `k > n`. (The greedy algorithm: subtract the largest `1/m ≤ x`;
the numerator strictly decreases, see `problem27_a_step`; the case `x = 1/m` exactly, e.g.
`x = 1/(n+1)`, gives the one-term sum `{m}`.) -/
theorem problem27_a (x : ℚ) (n : ℕ) (hn : 1 ≤ n) (hx0 : 0 < x) (hx : x < 1 / n) :
    ∃ S : Finset ℕ, (∀ k ∈ S, n < k) ∧ x = ∑ k ∈ S, 1 / (k : ℚ) := by
  have hnum : 0 < x.num := Rat.num_pos.mpr hx0
  set p := x.num.toNat with hpdef
  have hpcast : ((p : ℤ) : ℚ) = (x.num : ℚ) := by
    rw [hpdef, Int.toNat_of_nonneg hnum.le]
  have hxpq : x = (p : ℚ) / x.den := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [← hpcast, Int.cast_natCast]
  have hp : 0 < p := by omega
  have hden : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hlt : p * n < x.den := by
    rw [hxpq, div_lt_div_iff₀ hden hn'] at hx
    exact_mod_cast (by linarith : (p : ℚ) * n < x.den)
  rw [hxpq]
  exact p23_egypt_nat p x.den n hp hn hlt

/-- The harmonic partial sums (in `ℚ`) are unbounded. -/
theorem p23_harmonic_unbounded (x : ℚ) : ∃ M : ℕ, x < ∑ k ∈ Finset.Icc 1 M, 1 / (k : ℚ) := by
  have h := (not_summable_iff_unbounded (a := fun n => 1 / (n : ℝ))
    (fun n hn => by positivity)).mp harmonic_not_summable
  obtain ⟨N, hN⟩ := h (x : ℝ)
  refine ⟨N + 1, ?_⟩
  have := hN (N + 1) (by omega)
  have e : psum (fun n => 1 / (n : ℝ)) (N + 1) =
      ((∑ k ∈ Finset.Icc 1 (N + 1), 1 / (k : ℚ) : ℚ) : ℝ) := by
    rw [psum]; push_cast; rfl
  rw [e] at this
  exact_mod_cast this

/-- **Problem 27(b).** Every positive rational number `x` is a finite sum of distinct numbers
`1/k` (`k ≥ 1`). (Take the largest `N` with `1 + 1/2 + ⋯ + 1/N ≤ x`, which exists by the
divergence of `∑ 1/n`; then `0 ≤ x − (1 + ⋯ + 1/N) < 1/(N+1)` and apply (a) with `n = N+1`.) -/
theorem problem27_b (x : ℚ) (hx : 0 < x) :
    ∃ S : Finset ℕ, (∀ k ∈ S, 0 < k) ∧ x = ∑ k ∈ S, 1 / (k : ℚ) := by
  classical
  have hex := p23_harmonic_unbounded x
  set M := Nat.find hex with hMdef
  have hM : x < ∑ k ∈ Finset.Icc 1 M, 1 / (k : ℚ) := Nat.find_spec hex
  obtain ⟨N, hN⟩ : ∃ N, M = N + 1 := by
    refine ⟨M - 1, ?_⟩
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at hM; simp at hM; linarith
    · omega
  have hle : ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℚ) ≤ x := by
    have := Nat.find_min hex (show N < M by omega)
    push_neg at this; exact this
  rw [hN, Finset.sum_Icc_succ_top (by omega)] at hM
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨S, hS, hsum⟩ := problem27_a (x - ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℚ)) (N + 1)
      (by omega) (by linarith) (by push_cast at hM ⊢; linarith)
    have hdisj : Disjoint (Finset.Icc 1 N) S := by
      rw [Finset.disjoint_left]
      intro k hk hkS
      have := hS k hkS
      have := (Finset.mem_Icc.mp hk).2
      omega
    refine ⟨Finset.Icc 1 N ∪ S, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact (Finset.mem_Icc.mp hk).1
      · have := hS k hk; omega
    · rw [Finset.sum_union hdisj, ← hsum]; ring
  · exact ⟨Finset.Icc 1 N, fun k hk => (Finset.mem_Icc.mp hk).1, heq.symm⟩

end Chapter23
end Spivak
