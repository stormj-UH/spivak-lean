/-
# Spivak, *Calculus*, Chapter 24: Problems 26–30

Problems 26 (`∫₀^{1-1/n} fₙ → ∫₀¹ f` for uniform convergence, not in general), 27 (Dini's
theorem and its limits), 28 (`fₙ(xₙ) → f(x)` and its converse), 29 (regulated functions: an
integral built from step functions) and 30 (lengths of graphs do not pass to uniform limits).
-/
import SpivakCalculus.Chapter24ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter24

open Set Filter Topology Chapter05 Chapter06 Chapter09 Chapter22 Chapter23

/-! ## Problem 26 -/

/-- `|∫ₐᵇ g| ≤ M (b - a)` when `|g| ≤ M` on `[a, b]`. -/
theorem abs_integral_le {g : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hg : Chapter13.Integrable g a b)
    (hM : ∀ x ∈ Icc a b, |g x| ≤ M) : |Chapter13.integral g a b| ≤ M * (b - a) := by
  have := Chapter13.theorem7 (m := -M) (M := M) hab hg (fun x hx => by linarith [neg_abs_le (g x), hM x hx])
    (fun x hx => by linarith [le_abs_self (g x), hM x hx])
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- **Problem 26.** If continuous `fₙ` converge uniformly to `f` on `[0, 1]`, then
`lim ∫₀^{1-1/n} fₙ = ∫₀¹ f`. -/
theorem problem26 {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hc : ∀ n, Chapter07.ContinuousOnIcc (f n) 0 1)
    (hu : UnifLimOn f F (Icc 0 1)) :
    SeqLim (fun n => Chapter13.integral (f n) 0 (1 - 1 / n)) (Chapter13.integral F 0 1) := by
  have hint : ∀ n, Chapter13.Integrable (f n) 0 1 := fun n => Chapter13.theorem3 one_pos (hc n)
  have hF : Chapter13.Integrable F 0 1 := problem25_a one_pos hint hu
  obtain ⟨M, hM⟩ := problem22_a (fun n => (hint n).1) hu
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (|M| + 1) / ε)
  refine ⟨N₁ + N₂ + 2, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  set c := 1 - 1 / (n : ℝ)
  have hc0 : 0 < c := by
    simp only [c]; rw [sub_pos, div_lt_one hn0]; linarith
  have hn1 : 0 < 1 / (n : ℝ) := by positivity
  have hc1 : c < 1 := by simp only [c]; linarith
  obtain ⟨hF1, hF2, hsplit⟩ := Chapter13.theorem4_restrict hc0 hc1 hF
  have hfn : Chapter13.Integrable (f n) 0 c :=
    Chapter13.theorem3 hc0 fun x hx => hc n x ⟨hx.1, hx.2.trans hc1.le⟩
  have h1 : |Chapter13.integral (f n) 0 c - Chapter13.integral F 0 c| ≤ ε / 2 * (c - 0) := by
    rw [← Chapter13.integral_sub_fun hc0 hfn hF1]
    refine abs_integral_le hc0 (Chapter13.integrable_sub_fun hc0 hfn hF1) fun x hx => ?_
    have := hN₁ x ⟨hx.1, hx.2.trans hc1.le⟩ n (by omega)
    rw [abs_sub_comm]; exact this.le
  have h2 : |Chapter13.integral F c 1| ≤ |M| * (1 - c) :=
    abs_integral_le hc1 hF2 fun x hx => (hM x ⟨hc0.le.trans hx.1, hx.2⟩).trans (le_abs_self M)
  have hsmall : |M| * (1 - c) < ε / 2 := by
    have : 1 - c = 1 / n := by simp only [c]; ring
    rw [this, mul_one_div, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hN₂
    have : (N₂ : ℝ) < n := by exact_mod_cast (show N₂ < n by omega)
    nlinarith [abs_nonneg M]
  rw [hsplit]
  have hc1' : c - 0 ≤ 1 := by linarith
  calc |Chapter13.integral (f n) 0 c - (Chapter13.integral F 0 c + Chapter13.integral F c 1)|
      ≤ |Chapter13.integral (f n) 0 c - Chapter13.integral F 0 c| + |Chapter13.integral F c 1| := by
        rw [show Chapter13.integral (f n) 0 c - (Chapter13.integral F 0 c + Chapter13.integral F c 1) =
          (Chapter13.integral (f n) 0 c - Chapter13.integral F 0 c) - Chapter13.integral F c 1 by ring]
        exact abs_sub _ _
    _ < ε := by nlinarith

open MeasureTheory in
/-- **Problem 26, second part.** Without uniform convergence this fails: the continuous triangles
`fₙ` of Figure 4 converge pointwise to `0` on `[0, 1]`, but `∫₀^{1-1/n} fₙ = 1/2` for `n ≥ 2`. -/
theorem problem26_not_unif :
    (∀ n, Continuous (tri n)) ∧ PtwiseLimOn tri (fun _ => 0) (Icc 0 1) ∧
      (∀ n : ℕ, 2 ≤ n → Chapter13.integral (tri n) 0 (1 - 1 / n) = 1 / 2) ∧
      ¬ SeqLim (fun n => Chapter13.integral (tri n) 0 (1 - 1 / n)) (Chapter13.integral (fun _ => 0) 0 1) := by
  have hval : ∀ n : ℕ, 2 ≤ n → Chapter13.integral (tri n) 0 (1 - 1 / n) = 1 / 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := tri_integral n (by omega)
    rw [integral_eq_of_continuous (tri_continuous n)] at h1 ⊢
    have hzero : ∫ x in (1 - 1 / (n : ℝ))..1, tri n x = 0 := by
      rw [← intervalIntegral.integral_zero (a := 1 - 1 / (n : ℝ)) (b := 1) (μ := volume)]
      apply intervalIntegral.integral_congr
      intro x hx
      have hc : 1 / (n : ℝ) ≤ 1 - 1 / n := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hn0]; linarith
      have hn1 : 0 < 1 / (n : ℝ) := by positivity
      rw [uIcc_of_le (show 1 - 1 / (n : ℝ) ≤ 1 by linarith)] at hx
      unfold tri
      apply max_eq_left
      apply (min_le_right _ _).trans
      have : 1 / (n : ℝ) ≤ x := hc.trans hx.1
      rw [div_le_iff₀ hn0] at this
      nlinarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((tri_continuous n).intervalIntegrable 0 (1 - 1 / (n : ℝ))) ((tri_continuous n).intervalIntegrable _ 1)
    rw [hzero, add_zero, h1] at hadd
    exact hadd
  refine ⟨tri_continuous, tri_ptwise, hval, fun h => ?_⟩
  have h0 : Chapter13.integral (fun _ => (0:ℝ)) 0 1 = 0 := tri_integral_lim.1
  rw [h0] at h
  obtain ⟨N, hN⟩ := h (1 / 4) (by norm_num)
  have := hN (N + 2) (by omega)
  beta_reduce at this
  rw [hval (N + 2) (by omega)] at this
  norm_num [abs_of_pos] at this

/-! ## Problem 27: Dini's theorem -/

/-- **Problem 27 (b) (Dini's theorem).** A nonincreasing sequence of continuous functions on
`[a, b]` converging pointwise to a continuous `f` converges uniformly. -/
theorem problem27_b {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hc : ∀ n, ContOn (f n) (Icc a b))
    (hF : ContOn F (Icc a b)) (hmono : ∀ n, ∀ x ∈ Icc a b, f (n + 1) x ≤ f n x)
    (hlim : PtwiseLimOn f F (Icc a b)) : UnifLimOn f F (Icc a b) := by
  rw [unifLimOn_iff]
  exact Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun n => contOn_iff.mp (hc n))
    (fun x hx => antitone_nat_of_succ_le fun n => hmono n x hx) (contOn_iff.mp hF)
    (fun x hx => seqLim_iff_tendsto.mp (hlim x hx))

/-- **Problem 27 (b)**, nondecreasing case. -/
theorem problem27_b' {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hc : ∀ n, ContOn (f n) (Icc a b))
    (hF : ContOn F (Icc a b)) (hmono : ∀ n, ∀ x ∈ Icc a b, f n x ≤ f (n + 1) x)
    (hlim : PtwiseLimOn f F (Icc a b)) : UnifLimOn f F (Icc a b) := by
  rw [unifLimOn_iff]
  exact Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun n => contOn_iff.mp (hc n))
    (fun x hx => monotone_nat_of_le_succ fun n => hmono n x hx) (contOn_iff.mp hF)
    (fun x hx => seqLim_iff_tendsto.mp (hlim x hx))

/-- **Problem 27 (a).** Continuous `fₙ` on `[a, b]` with `fₙ ≥ fₙ₊₁ ≥ 0` and `fₙ → 0` pointwise
converge to `0` uniformly. -/
theorem problem27_a {f : ℕ → ℝ → ℝ} {a b : ℝ} (hc : ∀ n, ContOn (f n) (Icc a b))
    (hmono : ∀ n, ∀ x ∈ Icc a b, f n x ≥ f (n + 1) x ∧ f (n + 1) x ≥ 0)
    (hlim : PtwiseLimOn f (fun _ => 0) (Icc a b)) : UnifLimOn f (fun _ => 0) (Icc a b) :=
  problem27_b hc (contOn_of_continuous continuous_const _) (fun n x hx => (hmono n x hx).1) hlim

/-- **Problem 27 (c).** Dini's theorem fails if `f` is not continuous (`xⁿ` on `[0, 1]`) and if
`[a, b]` is replaced by an open interval (`xⁿ → 0` on `(0, 1)`). -/
theorem problem27_c :
    ((∀ n, ContOn (fun x : ℝ => x ^ n) (Icc 0 1)) ∧ (∀ n, ∀ x ∈ Icc (0:ℝ) 1, x ^ (n + 1) ≤ x ^ n) ∧
      PtwiseLimOn (fun n x => x ^ n) (fun x => if x < 1 then 0 else 1) (Icc 0 1) ∧
      ¬ UnifLimOn (fun n x => x ^ n) (fun x => if x < 1 then 0 else 1) (Icc 0 1)) ∧
    ((∀ n, ContOn (fun x : ℝ => x ^ n) (Ioo 0 1)) ∧ (∀ n, ∀ x ∈ Ioo (0:ℝ) 1, x ^ (n + 1) ≤ x ^ n) ∧
      PtwiseLimOn (fun n x => x ^ n) (fun _ => 0) (Ioo 0 1) ∧
      ¬ UnifLimOn (fun n x => x ^ n) (fun _ => 0) (Ioo 0 1)) := by
  have hc : ∀ (n : ℕ) (A : Set ℝ), ContOn (fun x : ℝ => x ^ n) A := fun n A =>
    contOn_of_continuous (continuous_pow n) A
  refine ⟨⟨fun n => hc n _, fun n x hx => pow_le_pow_of_le_one hx.1 hx.2 (by omega), fun x hx => ?_, ?_⟩,
    ⟨fun n => hc n _, fun n x hx => pow_le_pow_of_le_one hx.1.le hx.2.le (by omega), fun x hx => ?_, ?_⟩⟩
  · rcases hx.2.lt_or_eq with h | h
    · simp only [h, if_true]; exact lim_pow_small (by rw [abs_of_nonneg hx.1]; exact h)
    · subst h; simpa using seqLim_const 1
  · refine not_unif_of_not_cont (fun n => hc n _) fun hcont => ?_
    obtain ⟨δ, hδ, hd⟩ := hcont 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) (by norm_num)
    set y := max (1 - δ / 2) 0
    have hy1 : y < 1 := max_lt (by linarith) one_pos
    have := hd y ⟨le_max_right _ _, hy1.le⟩ (by
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      have : 1 - δ / 2 ≤ y := le_max_left _ _
      linarith)
    simp only [hy1, if_true, lt_irrefl, if_false] at this
    norm_num at this
  · exact lim_pow_small (by rw [abs_of_pos hx.1]; exact hx.2)
  · refine not_unif_of_far (ε := 1 / 2) (by norm_num) fun N => ⟨N + 1, by omega,
      (1 / 2) ^ (1 / ((N + 1 : ℕ) : ℝ)), ⟨by positivity,
        Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (by positivity), Real.rpow_one]
    norm_num

/-! ## Problem 28 -/

/-- **Problem 28 (a).** If continuous `fₙ` converge uniformly to `f` on `[a, b]` and `xₙ → x`
(in `[a, b]`), then `fₙ(xₙ) → f(x)`. -/
theorem problem28_a {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hc : ∀ n, ContOn (f n) (Icc a b))
    (hu : UnifLimOn f F (Icc a b)) {x : ℕ → ℝ} {y : ℝ} (hx : ∀ n, x n ∈ Icc a b) (hy : y ∈ Icc a b)
    (hlim : SeqLim x y) : SeqLim (fun n => f n (x n)) (F y) := by
  have hF := theorem2 hc hu
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hd⟩ := hF y hy (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hlim δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ (x n) (hx n) n (by omega)
  have h2 := hd (x n) (hx n) (hN₂ n (by omega))
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Problem 28 (b).** Without continuity of the `fₙ` this fails: `fₙ = f = delta0` (constant
sequence, so uniformly convergent) and `xₙ = 1/(n+1) → 0`, but `fₙ(xₙ) = 0 ↛ 1 = f(0)`. -/
theorem problem28_b :
    UnifLimOn (fun _ => delta0) delta0 (Icc 0 1) ∧ (∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ Icc (0:ℝ) 1) ∧
      SeqLim (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 ∧
      ¬ SeqLim (fun n : ℕ => delta0 (1 / ((n : ℝ) + 1))) (delta0 0) := by
  refine ⟨fun ε hε => ⟨0, fun x _ n _ => by simpa using hε⟩, fun n => ⟨by positivity, by
    rw [div_le_one (by positivity)]; linarith [(show (0:ℝ) ≤ n by positivity)]⟩, ?_, fun h => ?_⟩
  · have := (seqLim_shift 1).mpr lim_inv_nat; simpa using this
  · have e : (fun n : ℕ => delta0 (1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      funext n; simp [delta0, Nat.cast_add_one_ne_zero]
    rw [e, show delta0 0 = 1 by simp [delta0]] at h
    have := seqLim_unique h (seqLim_const 0)
    norm_num at this

/-- **Problem 28 (c).** Conversely, if `f` is continuous on `[a, b]` and `fₙ(xₙ) → f(x)` whenever
`xₙ → x` in `[a, b]`, then `fₙ → f` uniformly on `[a, b]` (by Bolzano–Weierstrass). -/
theorem problem28_c {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hF : ContOn F (Icc a b))
    (hP : ∀ (x : ℕ → ℝ) (y : ℝ), (∀ n, x n ∈ Icc a b) → y ∈ Icc a b → SeqLim x y →
      SeqLim (fun n => f n (x n)) (F y)) : UnifLimOn f F (Icc a b) := by
  by_contra hnot
  unfold UnifLimOn at hnot
  push_neg at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose X hX m hm hmε using hbad
  -- indices `t (k+1) = m (t k)` and points `z k = X (t k)`
  let t : ℕ → ℕ := fun k => Nat.rec (m 0) (fun _ r => m r) k
  have ht : ∀ k, t (k + 1) = m (t k) := fun k => rfl
  have htmono : StrictMono t := strictMono_nat_of_lt_succ fun k => by rw [ht]; exact hm _
  set z : ℕ → ℝ := fun k => X (t k)
  obtain ⟨y, hy, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := z) fun k => hX (t k)
  set idx : ℕ → ℕ := fun j => t (φ j + 1)
  have hidx : StrictMono idx := fun i j hij => htmono (Nat.succ_lt_succ (hφ hij))
  classical
  let w : ℕ → ℝ := fun n => if h : ∃ j, idx j = n then z (φ (Classical.choose h)) else y
  have hw_idx : ∀ j, w (idx j) = z (φ j) := fun j => by
    have h : ∃ j', idx j' = idx j := ⟨j, rfl⟩
    simp only [w, dif_pos h]
    rw [hidx.injective (Classical.choose_spec h)]
  have hwI : ∀ n, w n ∈ Icc a b := fun n => by
    simp only [w]; split_ifs
    · exact hX _
    · exact hy
  have hlim' := Metric.tendsto_atTop.mp hlim
  have hwlim : SeqLim w y := by
    rw [seqLim_iff_tendsto, Metric.tendsto_atTop]
    intro e he
    obtain ⟨J, hJ⟩ := hlim' e he
    refine ⟨idx J + 1, fun n hn => ?_⟩
    simp only [w]
    split_ifs with h
    · have hj := Classical.choose_spec h
      have : J ≤ Classical.choose h := by
        by_contra hlt; push_neg at hlt
        have := hidx hlt; omega
      exact hJ _ this
    · simpa using he
  have h1 := hP w y hwI hy hwlim
  -- along the subsequence `idx j`
  have h2 : SeqLim (fun j => f (idx j) (z (φ j))) (F y) := by
    have := t8_seqLim_comp (φ := idx) (fun n => hidx.id_le n) h1
    simpa only [hw_idx] using this
  have h3 : SeqLim (fun j => F (z (φ j))) (F y) := by
    intro e he
    obtain ⟨δ, hδ, hd⟩ := hF y hy e he
    obtain ⟨J, hJ⟩ := hlim' δ hδ
    exact ⟨J, fun j hj => hd _ (hX _) (by simpa [Real.dist_eq] using hJ j hj.le)⟩
  obtain ⟨J₁, hJ₁⟩ := h2 (ε / 2) (by positivity)
  obtain ⟨J₂, hJ₂⟩ := h3 (ε / 2) (by positivity)
  have hb := hmε (t (φ (J₁ + J₂ + 1)))
  have e1 := hJ₁ (J₁ + J₂ + 1) (by omega)
  have e2 := hJ₂ (J₁ + J₂ + 1) (by omega)
  simp only [idx, z, ht] at e1 e2 hb
  rw [abs_lt] at e1 e2
  have : |F (X (t (φ (J₁ + J₂ + 1)))) - f (m (t (φ (J₁ + J₂ + 1)))) (X (t (φ (J₁ + J₂ + 1))))| < ε := by
    rw [abs_lt]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  linarith

/-! ## Problem 29: regulated functions -/

/-- The step sum `∑ sᵢ (tᵢ - tᵢ₋₁)`, `sᵢ` the (constant) value of `s` on `(tᵢ₋₁, tᵢ)` (taken at the
midpoint). -/
noncomputable def stepSum (s : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  Chapter13.chainSum (fun x y => s ((x + y) / 2) * (y - x)) (Chapter13.pts P)

/-- **Problem 29 (a).** The step sum of a step function does not depend on the partition (both
sums equal the unique number between all lower and upper sums). -/
theorem problem29_a {s : ℝ → ℝ} {a b : ℝ} (hab : a < b) {P Q : Finset ℝ}
    (hP : Chapter13.IsPartition P a b) (hQ : Chapter13.IsPartition Q a b)
    (hsP : Chapter13.IsStepWith s P) (hsQ : Chapter13.IsStepWith s Q) : stepSum s P = stepSum s Q := by
  unfold stepSum
  rw [← (Chapter13.step_integral hab hP hsP).2, ← (Chapter13.step_integral hab hQ hsQ).2]

/-- `f` is **regulated** on `[a, b]`: a uniform limit of step functions. -/
def IsRegulated (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ s : ℕ → ℝ → ℝ, (∀ n, Chapter13.IsStep (s n) a b) ∧ UnifLimOn s f (Icc a b)

/-- **Problem 29 (b).** If `sₙ → f` uniformly on `[a, b]`, then `|sₙ - sₘ| < ε` on `[a, b]` for
`m, n > N`. -/
theorem problem29_b {s : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hu : UnifLimOn s f (Icc a b)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m n, N < m → N < n → ∀ x ∈ Icc a b, |s n x - s m x| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
  refine ⟨N, fun m n hm hn x hx => ?_⟩
  have h1 := hN x hx m hm; have h2 := hN x hx n hn
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem integral_close {g h : ℝ → ℝ} {a b η : ℝ} (hab : a < b) (hg : Chapter13.Integrable g a b)
    (hh : Chapter13.Integrable h a b) (hη : ∀ x ∈ Icc a b, |g x - h x| < η) :
    |Chapter13.integral g a b - Chapter13.integral h a b| ≤ η * (b - a) := by
  rw [← Chapter13.integral_sub_fun hab hg hh]
  have := Chapter13.theorem7 (m := -η) (M := η) hab (Chapter13.integrable_sub_fun hab hg hh)
    (fun x hx => by have := hη x hx; rw [abs_lt] at this; linarith)
    (fun x hx => by have := hη x hx; rw [abs_lt] at this; linarith)
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- **Problem 29 (c).** The step integrals `∫ₐᵇ sₙ` (the step sums, well defined by (a)) form a
Cauchy sequence. -/
theorem problem29_c {s : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ∀ n, Chapter13.IsStep (s n) a b) (hu : UnifLimOn s f (Icc a b)) :
    (∀ n P, Chapter13.IsPartition P a b → Chapter13.IsStepWith (s n) P →
      Chapter13.integral (s n) a b = stepSum (s n) P) ∧
    IsCauchy (fun n => Chapter13.integral (s n) a b) := by
  refine ⟨fun n P hP hsP => (Chapter13.step_integral hab hP hsP).2, fun ε hε => ?_⟩
  have hba : 0 < b - a := by linarith
  obtain ⟨N, hN⟩ := problem29_b hu (ε / (2 * (b - a))) (by positivity)
  refine ⟨N, fun m n hm hn => ?_⟩
  have := integral_close hab ((hs n).integrable hab) ((hs m).integrable hab) (hN m n hm hn)
  have e : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
  rw [e] at this; linarith

/-- **Problem 29 (d).** If `tₙ → f` uniformly as well, then `|sₙ - tₙ| < ε` on `[a, b]` for
`n > N`. -/
theorem problem29_d {s t : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hu : UnifLimOn s f (Icc a b))
    (hv : UnifLimOn t f (Icc a b)) : ∀ ε > 0, ∃ N : ℕ, ∀ n, N < n → ∀ x ∈ Icc a b, |s n x - t n x| < ε := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hv (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn x hx => ?_⟩
  have h1 := hN₁ x hx n (by omega); have h2 := hN₂ x hx n (by omega)
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Problem 29 (e).** `lim ∫ₐᵇ sₙ = lim ∫ₐᵇ tₙ` for any two sequences of step functions
converging uniformly to `f`; so `∫ₐᵇ f` may be *defined* as this common limit. -/
theorem problem29_e {s t : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ∀ n, Chapter13.IsStep (s n) a b) (hu : UnifLimOn s f (Icc a b))
    (ht : ∀ n, Chapter13.IsStep (t n) a b) (hv : UnifLimOn t f (Icc a b)) :
    ∃ L, SeqLim (fun n => Chapter13.integral (s n) a b) L ∧ SeqLim (fun n => Chapter13.integral (t n) a b) L := by
  obtain ⟨L, hL⟩ := (Chapter22.theorem3 _).mpr (problem29_c hab hs hu).2
  refine ⟨L, hL, fun ε hε => ?_⟩
  have hba : 0 < b - a := by linarith
  obtain ⟨N₁, hN₁⟩ := problem29_d hu hv (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hL (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := integral_close hab ((hs n).integrable hab) ((ht n).integrable hab) (hN₁ n (by omega))
  have e : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
  rw [e] at h1
  have h2 := hN₂ n (by omega)
  simp only at h2 ⊢
  rw [abs_le] at h1; rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A continuous function on `[a, b]` is within `ε` of the lower step function of a fine enough
equal partition. -/
theorem cont_step_approx {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContOn f (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ P, Chapter13.IsPartition P a b ∧ Chapter13.IsStep (Chapter13.lowStep f P) a b ∧
      ∀ x ∈ Icc a b, |f x - Chapter13.lowStep f P x| < ε := by
  have hfc := contOn_iff.mp hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  have hbdd : Chapter13.BddOn f a b := ⟨M, fun x hx => by simpa using hM x hx⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hfc) (ε / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hba : 0 < b - a := by linarith
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set h := (b - a) / m
  have hh : 0 < h := by simp only [h]; positivity
  have hhδ : h < δ := by simp only [h]; rw [div_lt_iff₀ hmR]; rw [div_lt_iff₀ hδ] at hm; linarith
  set P := Chapter13.unifPart a b m
  have hP : Chapter13.IsPartition P a b := Chapter13.isPartition_unif hab hm0
  refine ⟨P, hP, ⟨P, hP, (Chapter13.lowStep_props hab hbdd hP).1⟩, fun x hx => ?_⟩
  have hle := (Chapter13.lowStep_props hab hbdd hP).2.1 x hx
  unfold Chapter13.lowStep
  split_ifs with hxP
  · simpa using hε
  · obtain ⟨l1, l2, l3⟩ := Chapter13.loPt_spec hP hx
    obtain ⟨h1, h2, h3⟩ := Chapter13.hiPt_spec hP hx
    -- the grid points around `x`
    set k := ⌊(x - a) / h⌋₊
    have hk1 : a + (k : ℝ) * h ≤ x := by
      have := Nat.floor_le (show 0 ≤ (x - a) / h by have := hx.1; positivity)
      rw [le_div_iff₀ hh] at this; linarith
    have hk2 : x < a + ((k : ℝ) + 1) * h := by
      have := Nat.lt_floor_add_one ((x - a) / h)
      rw [div_lt_iff₀ hh] at this; linarith
    have hmh : (m : ℝ) * h = b - a := by simp only [h]; field_simp
    have hkm : k < m := by
      by_contra hc; push_neg at hc
      have : (m : ℝ) ≤ k := by exact_mod_cast hc
      have : b ≤ x := by nlinarith
      have hxb : x = b := le_antisymm hx.2 this
      exact hxP (hxb ▸ hP.right)
    have hmem : ∀ i : ℕ, i ≤ m → a + (i : ℝ) * h ∈ P := fun i hi =>
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    have hlo : a + (k : ℝ) * h ≤ Chapter13.loPt P x := l3 _ (hmem k hkm.le) hk1
    have hhi : Chapter13.hiPt P x ≤ a + ((k + 1 : ℕ) : ℝ) * h := h3 _ (hmem (k + 1) hkm) (by push_cast; linarith)
    push_cast at hhi
    have hinf : f x - ε / 2 ≤ Chapter13.infOn f (Chapter13.loPt P x) (Chapter13.hiPt P x) := by
      apply Chapter13.le_infOn (l2.trans h2)
      intro z hz
      have hzI : z ∈ Icc a b := ⟨(hP.sub _ l1).1.trans hz.1, hz.2.trans (hP.sub _ h1).2⟩
      have := hd x hx z hzI (by
        rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hz.1, hz.2])
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    have hle' : Chapter13.infOn f (Chapter13.loPt P x) (Chapter13.hiPt P x) ≤ f x :=
      Chapter13.infOn_le hbdd (hP.sub _ l1).1 (hP.sub _ h1).2 ⟨l2, h2⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Problem 29 (f).** A continuous function on `[a, b]` is regulated. -/
theorem problem29_f {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContOn f (Icc a b)) :
    IsRegulated f a b := by
  choose P hP hstep happrox using fun n : ℕ => cont_step_approx hab hf (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => Chapter13.lowStep f (P n), hstep, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun x hx n hn => lt_of_lt_of_le (happrox n x hx) ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-! ## Problem 30 -/

/-- The sawtooth `fₙ(x) = {nx}/n` (slopes `±1`, height `≤ 1/(2n)`). -/
noncomputable def saw (n : ℕ) (x : ℝ) : ℝ := dnear (n * x) / n

theorem saw_lip (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) : |saw n y - saw n x| ≤ |y - x| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold saw
  rw [← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  have := dnear_lipschitz (n * y) (n * x)
  rw [show (n : ℝ) * y - n * x = n * (y - x) by ring, abs_mul, abs_of_pos hn0] at this
  linarith

theorem saw_polyLen_le (n : ℕ) (hn : 1 ≤ n) {P : Finset ℝ} (hP : Chapter13.IsPartition P 0 1) :
    Chapter13.polyLen (saw n) P ≤ Real.sqrt 2 := by
  unfold Chapter13.polyLen
  have hw := Chapter13.chainSum_width hP (Real.sqrt 2)
  rw [sub_zero, mul_one] at hw
  rw [← hw]
  apply Chapter13.chainSum_le _ _ (Chapter13.pts_pairwise P) (Chapter13.pts_sub hP)
  intro x y hx hxy hy
  have hl := saw_lip n hn x y
  have hsq : (saw n y - saw n x) ^ 2 ≤ (y - x) ^ 2 := by
    rw [← sq_abs, ← sq_abs (y - x)]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  calc Real.sqrt ((y - x) ^ 2 + (saw n y - saw n x) ^ 2) ≤ Real.sqrt (2 * (y - x) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * (y - x) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]

theorem saw_polyLen_eq (n : ℕ) (hn : 1 ≤ n) :
    Chapter13.polyLen (saw n) (Chapter13.unifPart 0 1 (2 * n)) = Real.sqrt 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Chapter13.polyLen
  rw [Chapter13.chainSum_unif _ one_pos (by omega)]
  have hterm : ∀ i : ℕ, Real.sqrt (((0:ℝ) + ((i + 1 : ℕ) : ℝ) * ((1 - 0) / ((2 * n : ℕ) : ℝ)) -
      (0 + (i : ℝ) * ((1 - 0) / ((2 * n : ℕ) : ℝ)))) ^ 2 +
      (saw n (0 + ((i + 1 : ℕ) : ℝ) * ((1 - 0) / ((2 * n : ℕ) : ℝ))) -
        saw n (0 + (i : ℝ) * ((1 - 0) / ((2 * n : ℕ) : ℝ)))) ^ 2) = Real.sqrt 2 * (1 / (2 * n)) := by
    intro i
    set u := (0:ℝ) + (i : ℝ) * ((1 - 0) / ((2 * n : ℕ) : ℝ))
    set v := (0:ℝ) + ((i + 1 : ℕ) : ℝ) * ((1 - 0) / ((2 * n : ℕ) : ℝ))
    have hu : (n : ℝ) * u = (i : ℤ) / 2 := by simp only [u]; push_cast; field_simp; ring
    have hv : (n : ℝ) * v = ((i : ℤ) + 1) / 2 := by simp only [v]; push_cast; field_simp; ring
    have hvu : v - u = 1 / (2 * n) := by simp only [u, v]; push_cast; field_simp; ring
    have hcell := dnear_cell (i : ℤ) (x := n * v) (y := n * u)
      ⟨by rw [hv]; linarith, by rw [hv]⟩ ⟨by rw [hu], by rw [hu]; linarith⟩
    have hdiff : (saw n v - saw n u) ^ 2 = (v - u) ^ 2 := by
      unfold saw
      rw [← sub_div, div_pow, ← sq_abs, hcell, sq_abs, show (n : ℝ) * v - n * u = n * (v - u) by ring,
        mul_pow]
      field_simp
    rw [hdiff, hvu, show (1 / (2 * (n:ℝ))) ^ 2 + (1 / (2 * n)) ^ 2 = 2 * (1 / (2 * n)) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Problem 30.** The sawtooth functions `fₙ(x) = {nx}/n` converge uniformly to `0` on `[0, 1]`,
but each has length `√2` there, while the length of `0` on `[0, 1]` is `1`. -/
theorem problem30 :
    UnifLimOn saw (fun _ => 0) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n → Chapter13.arcLength (saw n) 0 1 = Real.sqrt 2) ∧
      Chapter13.arcLength (fun _ => 0) 0 1 = 1 ∧
      ¬ SeqLim (fun n => Chapter13.arcLength (saw n) 0 1) (Chapter13.arcLength (fun _ => 0) 0 1) := by
  have hlen : ∀ n : ℕ, 1 ≤ n → Chapter13.arcLength (saw n) 0 1 = Real.sqrt 2 := by
    intro n hn
    unfold Chapter13.arcLength
    refine IsGreatest.csSup_eq ⟨⟨_, Chapter13.isPartition_unif one_pos (by omega),
      (saw_polyLen_eq n hn).symm⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact saw_polyLen_le n hn hP
  have h0 : Chapter13.arcLength (fun _ => (0:ℝ)) 0 1 = 1 := by
    rw [(Chapter13.problem25_a (f := fun _ => (0:ℝ)) one_pos (m := 0) (k := 0) (fun x _ => by ring)).2]
    norm_num
  refine ⟨fun ε hε => ?_, hlen, h0, fun h => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun x _ n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) (show (N:ℝ) < n by exact_mod_cast hn)
    unfold saw
    rw [zero_sub, abs_neg, abs_div, abs_of_nonneg (dnear_nonneg _), abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hN
    have : (N : ℝ) < n := by exact_mod_cast hn
    nlinarith [dnear_le_half (n * x)]
  · rw [h0] at h
    have h2 := seqLim_congr 0 (fun n hn => (hlen n hn).symm) (seqLim_const (Real.sqrt 2))
    have := seqLim_unique h2 h
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end Chapter24
end Spivak
