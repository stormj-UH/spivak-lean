/-
# Spivak, *Calculus*, Chapter 22 (Infinite Sequences): Problems 16–33

Continuation of `Chapter22Problems` (same conventions: Spivak's `SeqLim`, `Converges`,
`IsCauchy`; sequences `ℕ → ℝ`, usually indexed from `0`).

* Problem 16: Cesàro means.  Problem 17: `f(x+1) - f(x) → 0` implies `f(x)/x → 0`.
* Problem 18: `aₙ₊₁/aₙ → l` implies `ⁿ√aₙ → l` (`problem18`), hence the root test works whenever
  the ratio test does (`problem18_root_test`, used for Problem 23-7).
* Problems 19–21: limits in `[0,1]`, fixed points of iterates, commuting maps of `[0,1]`.
* Problems 22–25: geometric tails, Cauchy sequences, the contraction lemma, fixed points via
  `|f'| < 1`, and (corrected) `|f'(b)| ≤ 1` at limits of iterates.
* Problem 26: the tower `a^{a^{a^{⋯}}}` converges iff `e^{-e} ≤ a ≤ e^{1/e}` (`problem26`).
* Problem 27: `lim sup`/`lim inf` of bounded sequences (`tailSup`, `upperLim`, `lowerLim`).
* Problems 28–29: uniformly continuous functions on the rationals extend; `aˣ` from rational
  exponents.
* Problems 30–31: limit points, the Bolzano–Weierstrass theorem for sets (two proofs), and
  boundedness / uniform continuity of continuous functions via Bolzano–Weierstrass.
* Problem 32: uniformly distributed sequences (`UniformlyDistributed`): the sequence
  `1/2, 1/3, 2/3, 1/4, …` is one, and averages of step functions / integrable functions
  along such a sequence converge to Spivak's integral `Chapter13.integral`.
* Problem 33: if `lim_{y→a} f(y)` exists everywhere on `[0,1]`, then `f` is continuous except at
  countably many points.
-/
import SpivakCalculus.Chapter22Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter22

open Set Filter Topology Chapter05 Chapter06
open Chapter23 (seqLim_iff_tendsto approachesAtTop_iff_tendsto seqLimInf_iff_tendsto converges_iff
  seqLim_sub seqLim_const_mul seqLim_neg seqLim_shift seqLim_le_of_le seqLim_ge_of_ge seqLim_of_even_odd)


/-! ## Tools -/

/-- A function continuous at `l` (Spivak's sense) preserves limits of sequences converging to `l`. -/
theorem seqLim_comp_cont {f : ℝ → ℝ} {a : ℕ → ℝ} {l : ℝ} (hf : ContinuousAtPoint f l) (ha : SeqLim a l) :
    SeqLim (fun n => f (a n)) (f l) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  obtain ⟨N, hN⟩ := ha δ hδ
  exact ⟨N, fun n hn => h (a n) (hN n hn)⟩

theorem continuousOn_of_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : Chapter07.ContinuousOnIcc f a b) :
    ContinuousOn f (Icc a b) :=
  fun x hx => (Bridge.to_continuousAt (hf x hx)).continuousWithinAt

/-! ## Problem 16: Cesàro means -/

/-- **Problem 16.** If `aₙ → l` then `(a₁ + ⋯ + aₙ)/n → l`. -/
theorem problem16 {a : ℕ → ℝ} {l : ℝ} (h : SeqLim a l) :
    SeqLim (fun n => (∑ i ∈ Finset.range n, a i) / n) l := by
  rw [seqLim_iff_tendsto] at h ⊢
  refine h.cesaro.congr fun n => ?_
  rw [div_eq_inv_mul]

/-! ## Problem 17 -/

/-- **Problem 17.** If `f` is continuous and `f(x+1) - f(x) → 0` as `x → ∞`, then `f(x)/x → 0`. -/
theorem problem17 {f : ℝ → ℝ} (hf : ∀ x, ContinuousAtPoint f x)
    (h : ApproachesAtTop (fun x => f (x + 1) - f x) 0) : ApproachesAtTop (fun x => f x / x) 0 := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h (ε / 2) (by linarith)
  set N := max N₀ 0 + 1
  have hN : N₀ < N := by simp only [N]; linarith [le_max_left N₀ 0]
  have hN1 : 1 ≤ N := by simp only [N]; linarith [le_max_right N₀ 0]
  have hcont : ContinuousOn f (Icc N (N + 1)) := fun x _ => (Bridge.to_continuousAt (hf x)).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB N ⟨le_rfl, by linarith⟩)
  have step : ∀ k : ℕ, ∀ y ∈ Icc N (N + 1), |f (y + k)| ≤ B + k * (ε / 2) := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hB y hy
    | succ k ih =>
      intro y hy
      have h1 := ih y hy
      have h2 : |f (y + k + 1) - f (y + k)| < ε / 2 := by
        have := hN₀ (y + k) (by linarith [hy.1, (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
        simpa using this
      push_cast
      rw [show y + ((k : ℝ) + 1) = y + k + 1 by ring]
      have := abs_sub_abs_le_abs_sub (f (y + k + 1)) (f (y + k))
      linarith
  refine ⟨max N (2 * B / ε + 1), fun x hx => ?_⟩
  have hxN : N < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxB : 2 * B / ε + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  set k := ⌊x - N⌋₊
  have hk1 : (k : ℝ) ≤ x - N := Nat.floor_le (by linarith)
  have hk2 : x - N < k + 1 := Nat.lt_floor_add_one _
  have hfx := step k (x - k) ⟨by linarith, by linarith⟩
  rw [sub_add_cancel] at hfx
  show |f x / x - 0| < ε
  rw [sub_zero, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  have : (k : ℝ) * (ε / 2) ≤ x * (ε / 2) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  have hB' : 2 * B < ε * (x - 1) := by
    rw [div_add_one hε.ne', div_lt_iff₀ hε] at hxB; nlinarith
  nlinarith

/-! ## Problem 18: the ratio limit gives the root limit -/

/-- **Problem 18.** If `aₙ > 0` and `aₙ₊₁/aₙ → l`, then `ⁿ√aₙ → l`. (Sequences are indexed from
`1` here, as in Chapter 23: `a 0` is not used.) -/
theorem problem18 {a : ℕ → ℝ} (hpos : ∀ n ≥ 1, 0 < a n) {l : ℝ}
    (h : SeqLim (fun n => a (n + 1) / a n) l) : SeqLim (fun n => a n ^ (1 / (n : ℝ))) l := by
  have hl : 0 ≤ l := by
    have := (seqLim_shift 1).mpr h
    exact seqLim_ge_of_ge this fun n => (div_pos (hpos _ (by omega)) (hpos _ (by omega))).le
  have hroot : ∀ n, 0 < a (n + 1) ^ (1 / ((n + 1 : ℕ) : ℝ)) := fun n =>
    Real.rpow_pos_of_pos (hpos _ (by omega)) _
  -- eventual upper and lower bounds `a_n ≤ C qⁿ`, `a_n ≥ D pⁿ`
  have upper : ∀ q, l < q → ∃ N, ∀ n, N < n → a n ^ (1 / (n : ℝ)) < q := by
    intro q hq
    set q' := (l + q) / 2
    have hq' : 0 < q' := by simp only [q']; linarith
    obtain ⟨N₁, hN₁⟩ := h (q' - l) (by simp only [q']; linarith)
    set K := N₁ + 1
    have hK : ∀ j, a (K + j) ≤ a K * q' ^ j := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hr := hN₁ (K + j) (by omega)
        rw [abs_lt] at hr
        have hpos' := hpos (K + j) (by omega)
        have : a (K + j + 1) / a (K + j) < q' := by linarith [hr.2]
        rw [div_lt_iff₀ hpos'] at this
        rw [← add_assoc, pow_succ]
        nlinarith
    set C := a K / q' ^ K
    have hC : 0 < C := div_pos (hpos K (by omega)) (by positivity)
    have hbd : ∀ n, K ≤ n → a n ≤ C * q' ^ n := fun n hn => by
      obtain ⟨j, rfl⟩ : ∃ j, n = K + j := ⟨n - K, by omega⟩
      rw [pow_add, show C * (q' ^ K * q' ^ j) = a K * q' ^ j by
        simp only [C]; field_simp]
      exact hK j
    have hlim : SeqLim (fun n => C ^ (1 / (n : ℝ)) * q') q' := by
      simpa using seqLim_mul (problem1_v hC) (seqLim_const q')
    obtain ⟨N₂, hN₂⟩ := hlim (q - q') (by simp only [q']; linarith)
    refine ⟨max K N₂, fun n hn => ?_⟩
    have h1 := hN₂ n (by omega)
    rw [abs_lt] at h1
    have hn1 : 1 ≤ n := by omega
    calc a n ^ (1 / (n : ℝ)) ≤ (C * q' ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (hpos n hn1).le (hbd n (by omega)) (by positivity)
      _ = C ^ (1 / (n : ℝ)) * q' := by
          rw [Real.mul_rpow hC.le (by positivity), one_div, Real.pow_rpow_inv_natCast hq'.le (by omega)]
      _ < q := by linarith [h1.2]
  have lower : ∀ p, p < l → ∃ N, ∀ n, N < n → p < a n ^ (1 / (n : ℝ)) := by
    intro p hp
    by_cases hp0 : p < 0
    · exact ⟨0, fun n hn => lt_of_lt_of_le hp0 (Real.rpow_nonneg (hpos n (by omega)).le _)⟩
    push_neg at hp0
    set p' := (l + p) / 2
    have hp' : 0 < p' := by simp only [p']; linarith
    obtain ⟨N₁, hN₁⟩ := h (l - p') (by simp only [p']; linarith)
    set K := N₁ + 1
    have hK : ∀ j, a K * p' ^ j ≤ a (K + j) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hr := hN₁ (K + j) (by omega)
        rw [abs_lt] at hr
        have hpos' := hpos (K + j) (by omega)
        have : p' < a (K + j + 1) / a (K + j) := by linarith [hr.1]
        rw [lt_div_iff₀ hpos'] at this
        rw [← add_assoc, pow_succ]
        nlinarith
    set D := a K / p' ^ K
    have hD : 0 < D := div_pos (hpos K (by omega)) (by positivity)
    have hbd : ∀ n, K ≤ n → D * p' ^ n ≤ a n := fun n hn => by
      obtain ⟨j, rfl⟩ : ∃ j, n = K + j := ⟨n - K, by omega⟩
      rw [pow_add, show D * (p' ^ K * p' ^ j) = a K * p' ^ j by
        simp only [D]; field_simp]
      exact hK j
    have hlim : SeqLim (fun n => D ^ (1 / (n : ℝ)) * p') p' := by
      simpa using seqLim_mul (problem1_v hD) (seqLim_const p')
    obtain ⟨N₂, hN₂⟩ := hlim (p' - p) (by simp only [p']; linarith)
    refine ⟨max K N₂, fun n hn => ?_⟩
    have h1 := hN₂ n (by omega)
    rw [abs_lt] at h1
    calc p < D ^ (1 / (n : ℝ)) * p' := by linarith [h1.1]
      _ = (D * p' ^ n) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow hD.le (by positivity), one_div, Real.pow_rpow_inv_natCast hp'.le (by omega)]
      _ ≤ a n ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) (hbd n (by omega)) (by positivity)
  intro ε hε
  obtain ⟨N₁, h₁⟩ := upper (l + ε) (by linarith)
  obtain ⟨N₂, h₂⟩ := lower (l - ε) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [abs_lt]
  constructor
  · linarith [h₂ n (by omega)]
  · linarith [h₁ n (by omega)]

/-- **Problem 18, consequence (cited in Problem 23-7).** The root test works whenever the ratio
test does: if `aₙ > 0` and `aₙ₊₁/aₙ → r`, then `ⁿ√aₙ → r` as well, so `∑ aₙ` converges if `r < 1`
and diverges if `r > 1` by the root test. -/
theorem problem18_root_test {a : ℕ → ℝ} (hpos : ∀ n ≥ 1, 0 < a n) {r : ℝ}
    (h : SeqLim (fun n => a (n + 1) / a n) r) :
    SeqLim (fun n => a n ^ (1 / (n : ℝ))) r ∧ (r < 1 → Chapter23.IsSummable a) ∧
      (1 < r → ¬ Chapter23.IsSummable a) := by
  have hroot := problem18 hpos h
  have hnn : ∀ n ≥ 1, 0 ≤ a n := fun n hn => (hpos n hn).le
  exact ⟨hroot, fun hr => Chapter23.problem7_converges hnn hroot hr,
    fun hr => Chapter23.problem7_diverges hnn hroot hr⟩

/-! ## Problem 19 -/

/-- **Problem 19(a).** A convergent sequence in `[0, 1]` has its limit in `[0, 1]`. -/
theorem problem19_a {a : ℕ → ℝ} {l : ℝ} (h : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hl : SeqLim a l) :
    l ∈ Icc (0 : ℝ) 1 :=
  ⟨seqLim_ge_of_ge hl fun n => (h n).1, seqLim_le_of_le hl fun n => (h n).2⟩

/-- **Problem 19(b).** `aₙ = 1/(n+2)` lies in `(0, 1)` but its limit `0` does not. -/
theorem problem19_b : ∃ a : ℕ → ℝ, (∀ n, a n ∈ Ioo (0 : ℝ) 1) ∧ SeqLim a 0 ∧ (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := by
  refine ⟨fun n => 1 / ((n : ℝ) + 2), fun n => ⟨by positivity, ?_⟩, ?_, fun h => lt_irrefl _ h.1⟩
  · rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have := (seqLim_shift 2).mpr lim_inv_nat
    refine seqLim_congr 0 (fun n _ => ?_) this
    show 1 / ((n + 2 : ℕ) : ℝ) = 1 / ((n : ℝ) + 2)
    push_cast; ring

/-! ## Problem 20 -/

/-- **Problem 20.** If `f` is continuous (at `l`) and `x, f(x), f(f(x)), …` converges to `l`,
then `l` is a fixed point of `f`. -/
theorem problem20 {f : ℝ → ℝ} {x l : ℝ} (hf : ContinuousAtPoint f l)
    (h : SeqLim (fun n => f^[n] x) l) : f l = l := by
  have h1 := seqLim_comp_cont hf h
  have h2 : SeqLim (fun n => f^[n + 1] x) l := (seqLim_shift 1).mpr h
  refine seqLim_unique (seqLim_congr 0 (fun n _ => ?_) h1) h2
  exact (Function.iterate_succ_apply' f n x).symm

/-! ## Problem 21 -/

theorem iterate_mem {f : ℝ → ℝ} (hf01 : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) : f^[n] x ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hf01 _ ih

/-- **Problem 21(a).** If `f : [0,1] → [0,1]` is continuous and increasing, then for every `x`
in `[0, 1]` the sequence `x, f(x), f(f(x)), …` converges, to a fixed point of `f`. -/
theorem problem21_a {f : ℝ → ℝ} (hc : Chapter07.ContinuousOnIcc f 0 1)
    (hf01 : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) (hmono : MonotoneOn f (Icc 0 1)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∃ l ∈ Icc (0 : ℝ) 1, SeqLim (fun n => f^[n] x) l ∧ f l = l := by
  have hmem := iterate_mem hf01 hx
  have hconv : Converges (fun n => f^[n] x) := by
    rcases le_total x (f x) with hle | hle
    · have hstep : ∀ n, f^[n] x ≤ f^[n + 1] x := by
        intro n; induction n with
        | zero => simpa using hle
        | succ n ih =>
          calc f^[n + 1] x = f (f^[n] x) := Function.iterate_succ_apply' f n x
            _ ≤ f (f^[n + 1] x) := hmono (hmem n) (hmem (n + 1)) ih
            _ = f^[n + 1 + 1] x := (Function.iterate_succ_apply' f (n + 1) x).symm
      exact ⟨_, theorem2 (monotone_nat_of_le_succ hstep) ⟨1, fun n => (hmem n).2⟩⟩
    · have hstep : ∀ n, f^[n + 1] x ≤ f^[n] x := by
        intro n; induction n with
        | zero => simpa using hle
        | succ n ih =>
          calc f^[n + 1 + 1] x = f (f^[n + 1] x) := Function.iterate_succ_apply' f (n + 1) x
            _ ≤ f (f^[n] x) := hmono (hmem (n + 1)) (hmem n) ih
            _ = f^[n + 1] x := (Function.iterate_succ_apply' f n x).symm
      exact theorem2' (antitone_nat_of_succ_le hstep) ⟨0, fun n => (hmem n).1⟩
  obtain ⟨l, hl⟩ := hconv
  have hl01 := problem19_a hmem hl
  exact ⟨l, hl01, hl, problem20 (hc l hl01) hl⟩

/-- **Problem 21(b).** If `f, g : [0,1] → [0,1]` are continuous, `f ∘ g = g ∘ f`, and `f` is
increasing, then `f` and `g` have a common fixed point. -/
theorem problem21_b {f g : ℝ → ℝ} (hfc : Chapter07.ContinuousOnIcc f 0 1)
    (hgc : Chapter07.ContinuousOnIcc g 0 1)
    (hf01 : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) (hg01 : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1)
    (hcomm : ∀ x ∈ Icc (0 : ℝ) 1, f (g x) = g (f x)) (hmono : MonotoneOn f (Icc 0 1)) :
    ∃ l ∈ Icc (0 : ℝ) 1, f l = l ∧ g l = l := by
  -- a fixed point `y` of `g`
  obtain ⟨y, hy, hgy⟩ : ∃ y ∈ Icc (0 : ℝ) 1, g y - y = 0 := by
    have hcont : ContinuousOn (fun x => g x - x) (Icc 0 1) :=
      (continuousOn_of_Icc hgc).sub continuousOn_id
    have := intermediate_value_Icc' (zero_le_one' ℝ) hcont
    exact this ⟨show g 1 - 1 ≤ 0 by linarith [(hg01 1 ⟨zero_le_one, le_rfl⟩).2],
      show 0 ≤ g 0 - 0 by linarith [(hg01 0 ⟨le_rfl, zero_le_one⟩).1]⟩
  have hgy' : g y = y := by linarith
  obtain ⟨l, hl01, hl, hfl⟩ := problem21_a hfc hf01 hmono hy
  have hmem := iterate_mem hf01 hy
  have hfix : ∀ n, g (f^[n] y) = f^[n] y := by
    intro n; induction n with
    | zero => exact hgy'
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← hcomm _ (hmem n), ih]
  have h1 := seqLim_comp_cont (hgc l hl01) hl
  simp only [hfix] at h1
  exact ⟨l, hl01, hfl, seqLim_unique h1 hl⟩

/-! ## Problem 22 -/

/-- **Problem 22(a).** `cᵐ + cᵐ⁺¹ + ⋯ + cⁿ = (cᵐ - cⁿ⁺¹)/(1 - c)` for `c ≠ 1`. -/
theorem problem22_a {c : ℝ} (hc : c ≠ 1) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.Icc m n, c ^ i = (c ^ m - c ^ (n + 1)) / (1 - c) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  induction n, hmn using Nat.le_induction with
  | base => simp; field_simp; ring
  | succ n hmn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    field_simp; ring

/-- **Problem 22(b).** For `|c| < 1`, `lim_{m,n→∞} (cᵐ + ⋯ + cⁿ) = 0`. -/
theorem problem22_b {c : ℝ} (hc : |c| < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m n, N < m → m ≤ n → |∑ i ∈ Finset.Icc m n, c ^ i| < ε := by
  intro ε hε
  have hc1 : c ≠ 1 := fun h => by rw [h, abs_one] at hc; exact lt_irrefl _ hc
  have h1c : 0 < 1 - |c| := by linarith
  have h1c' : 1 - |c| ≤ 1 - c := by linarith [le_abs_self c]
  obtain ⟨N, hN⟩ := lim_pow_small hc (ε * (1 - |c|) / 2) (by positivity)
  refine ⟨N, fun m n hm hmn => ?_⟩
  rw [problem22_a hc1 hmn]
  have hm' := hN m hm
  rw [sub_zero, abs_pow] at hm'
  have hn' : |c| ^ (n + 1) ≤ |c| ^ m := pow_le_pow_of_le_one (abs_nonneg c) hc.le (by omega)
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 - c), div_lt_iff₀ (by linarith)]
  calc |c ^ m - c ^ (n + 1)| ≤ |c ^ m| + |c ^ (n + 1)| := abs_sub _ _
    _ = |c| ^ m + |c| ^ (n + 1) := by rw [abs_pow, abs_pow]
    _ < ε * (1 - |c|) := by linarith
    _ ≤ ε * (1 - c) := mul_le_mul_of_nonneg_left h1c' hε.le

/-- A sequence with `|xₙ - xₙ₊₁| ≤ K cⁿ` (`0 ≤ c < 1`) is Cauchy. -/
theorem cauchy_of_geom {x : ℕ → ℝ} {c K : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hK : 0 ≤ K)
    (h : ∀ n, |x n - x (n + 1)| ≤ K * c ^ n) : IsCauchy x := by
  have hsum : ∀ m k, |x (m + k) - x m| ≤ K * c ^ m / (1 - c) := by
    intro m k
    have : |x (m + k) - x m| ≤ K * ∑ i ∈ Finset.range k, c ^ (m + i) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        calc |x (m + (k + 1)) - x m| = |(x (m + k) - x m) + (x (m + k + 1) - x (m + k))| := by
              rw [show m + (k + 1) = m + k + 1 by ring]; congr 1; ring
          _ ≤ |x (m + k) - x m| + |x (m + k + 1) - x (m + k)| := abs_add_le _ _
          _ ≤ K * ∑ i ∈ Finset.range k, c ^ (m + i) + K * c ^ (m + k) :=
              add_le_add ih (by rw [abs_sub_comm]; exact h _)
    refine this.trans ?_
    have e : ∑ i ∈ Finset.range k, c ^ (m + i) = c ^ m * ((1 - c ^ k) / (1 - c)) := by
      rw [show (∑ i ∈ Finset.range k, c ^ (m + i)) = c ^ m * ∑ i ∈ Finset.range k, c ^ i by
        rw [Finset.mul_sum]; simp [pow_add], geom_sum_eq (by linarith : c ≠ 1)]
      have : c - 1 ≠ 0 := by intro h; linarith
      have : 1 - c ≠ 0 := by intro h; linarith
      field_simp; ring
    rw [e]
    have : c ^ m * ((1 - c ^ k) / (1 - c)) ≤ c ^ m / (1 - c) := by
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := pow_nonneg hc0 k
      have := pow_nonneg hc0 m
      nlinarith
    calc K * (c ^ m * ((1 - c ^ k) / (1 - c))) ≤ K * (c ^ m / (1 - c)) := mul_le_mul_of_nonneg_left this hK
      _ = K * c ^ m / (1 - c) := by ring
  intro ε hε
  obtain ⟨N, hN⟩ := lim_pow_small (show |c| < 1 by rwa [abs_of_nonneg hc0]) (ε * (1 - c) / (K + 1))
    (by have : 0 < 1 - c := by linarith
        positivity)
  refine ⟨N, fun m n hm hn => ?_⟩
  have key : ∀ p q, N < p → p ≤ q → |x q - x p| < ε := by
    intro p q hp hpq
    obtain ⟨k, rfl⟩ : ∃ k, q = p + k := ⟨q - p, by omega⟩
    have h1 := hsum p k
    have h2 := hN p hp
    rw [sub_zero, abs_of_nonneg (pow_nonneg hc0 p)] at h2
    have h1c : 0 < 1 - c := by linarith
    calc |x (p + k) - x p| ≤ K * c ^ p / (1 - c) := h1
      _ < ε := by
        rw [div_lt_iff₀ h1c]
        have : K * c ^ p ≤ (K + 1) * c ^ p := by nlinarith [pow_nonneg hc0 p]
        have : (K + 1) * c ^ p < ε * (1 - c) := by
          rw [lt_div_iff₀ (by linarith)] at h2; linarith
        linarith
  rcases le_total m n with h | h
  · exact key m n hm h
  · rw [abs_sub_comm]; exact key n m hn h

/-- **Problem 22(c).** If `|xₙ - xₙ₊₁| ≤ cⁿ` with `c < 1`, then `{xₙ}` is a Cauchy sequence. -/
theorem problem22_c {x : ℕ → ℝ} {c : ℝ} (hc : c < 1) (h : ∀ n, |x n - x (n + 1)| ≤ c ^ n) : IsCauchy x := by
  have hc0 : 0 ≤ c := by have := h 1; rw [pow_one] at this; exact (abs_nonneg _).trans this
  exact cauchy_of_geom hc0 hc zero_le_one (K := 1) (fun n => by rw [one_mul]; exact h n)

/-! ## Problem 23: the contraction lemma -/

section Contraction
variable {f : ℝ → ℝ} {c : ℝ} (hcon : ∀ x y, |f x - f y| ≤ c * |x - y|) (hc : c < 1)
include hcon hc

/-- **Problem 23(a).** A contraction is continuous. -/
theorem problem23_a : ∀ x, ContinuousAtPoint f x := by
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  have := hcon y x
  have : c * |y - x| ≤ |y - x| := by
    rcases le_total 0 c with h | h
    · exact mul_le_of_le_one_left (abs_nonneg _) hc.le
    · nlinarith [abs_nonneg (y - x)]
  linarith

/-- **Problem 23(b).** A contraction has at most one fixed point. -/
theorem problem23_b {a b : ℝ} (ha : f a = a) (hb : f b = b) : a = b := by
  have := hcon a b
  rw [ha, hb] at this
  have : (1 - c) * |a - b| ≤ 0 := by linarith
  have : |a - b| ≤ 0 := by
    by_contra h; push_neg at h; nlinarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **Problem 23(c)** (the contraction lemma). For every `x`, `x, f(x), f(f(x)), …` converges to a
fixed point of `f`; in particular `f` has a (unique) fixed point. -/
theorem problem23_c (x : ℝ) : ∃ l, SeqLim (fun n => f^[n] x) l ∧ f l = l := by
  have hc0 : 0 ≤ c := by
    have := hcon 0 1; norm_num at this; linarith [abs_nonneg (f 0 - f 1)]
  have hstep : ∀ n, |f^[n] x - f^[n + 1] x| ≤ |x - f x| * c ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply' f (n + 1), Function.iterate_succ_apply' f n]
      rw [Function.iterate_succ_apply'] at ih
      calc |f (f^[n] x) - f (f (f^[n] x))| ≤ c * |f^[n] x - f (f^[n] x)| := hcon _ _
        _ ≤ c * (|x - f x| * c ^ n) := mul_le_mul_of_nonneg_left ih hc0
        _ = |x - f x| * c ^ (n + 1) := by ring
  have hcau := cauchy_of_geom hc0 hc (abs_nonneg _) hstep
  obtain ⟨l, hl⟩ := (theorem3 _).mpr hcau
  exact ⟨l, hl, problem20 (problem23_a hcon hc l) hl⟩

end Contraction

/-! ## Problem 24 -/

/-- **Problem 24(a).** If `f` is differentiable and `|f'| < 1`, then `f` has at most one fixed point. -/
theorem problem24_a {f f' : ℝ → ℝ} (hf : ∀ x, Chapter09.HasDerivAtPoint f x (f' x)) (h1 : ∀ x, |f' x| < 1)
    {a b : ℝ} (ha : f a = a) (hb : f b = b) : a = b := by
  by_contra hne
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ξ, -, hv⟩ := exists_hasDerivAt_eq_slope f f' h (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => hF x)
    rw [ha, hb, div_self (sub_ne_zero.mpr (Ne.symm hne))] at hv
    have := h1 ξ; rw [hv, abs_one] at this; exact lt_irrefl _ this
  · obtain ⟨ξ, -, hv⟩ := exists_hasDerivAt_eq_slope f f' h (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => hF x)
    rw [ha, hb, div_self (sub_ne_zero.mpr hne)] at hv
    have := h1 ξ; rw [hv, abs_one] at this; exact lt_irrefl _ this

/-- By the mean value theorem, `|f'| ≤ c` makes `f` a contraction with constant `c`. -/
theorem lipschitz_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, Chapter09.HasDerivAtPoint f x (f' x)) {c : ℝ}
    (hc : ∀ x, |f' x| ≤ c) (x y : ℝ) : |f x - f y| ≤ c * |x - y| := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨ξ, -, hv⟩ := exists_hasDerivAt_eq_slope f f' h (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => hF x)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hv
    rw [abs_sub_comm, ← hv, abs_mul, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right (hc ξ) (abs_nonneg _)
  · simp
  · obtain ⟨ξ, -, hv⟩ := exists_hasDerivAt_eq_slope f f' h (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => hF x)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hv
    rw [← hv, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc ξ) (abs_nonneg _)

/-- **Problem 24(b).** If `|f'(x)| ≤ c < 1` for all `x`, then `f` has a fixed point. -/
theorem problem24_b {f f' : ℝ → ℝ} (hf : ∀ x, Chapter09.HasDerivAtPoint f x (f' x)) {c : ℝ}
    (hc1 : c < 1) (hc : ∀ x, |f' x| ≤ c) : ∃ l, f l = l := by
  obtain ⟨l, -, hl⟩ := problem23_c (lipschitz_of_deriv hf hc) hc1 0
  exact ⟨l, hl⟩

/-- **Problem 24(c).** `|f'| ≤ 1` does not suffice: `f(x) = √(1 + x²)` has `|f'(x)| < 1` for all
`x` but no fixed point. -/
theorem problem24_c : ∃ f f' : ℝ → ℝ, (∀ x, Chapter09.HasDerivAtPoint f x (f' x)) ∧ (∀ x, |f' x| ≤ 1) ∧
    (∀ x, |f' x| < 1) ∧ ∀ x, f x ≠ x := by
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hs : ∀ x : ℝ, |x| < Real.sqrt (1 + x ^ 2) := fun x => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  refine ⟨fun x => Real.sqrt (1 + x ^ 2), fun x => x / Real.sqrt (1 + x ^ 2), fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => ?_⟩
  · apply Bridge.of_hasDerivAt
    have h := ((hasDerivAt_pow 2 x).const_add 1).sqrt (hpos x).ne'
    refine h.congr_deriv ?_
    have : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos x)).ne'
    push_cast; field_simp
  · have := hs x
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hpos x)), div_le_one (Real.sqrt_pos.mpr (hpos x))]
    exact this.le
  · have := hs x
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hpos x)), div_lt_one (Real.sqrt_pos.mpr (hpos x))]
    exact this
  · intro h
    have := hs x
    simp only at h
    linarith [le_abs_self x]

/-! ## Problem 25 -/

/-- **Problem 25, as stated, is false**: with `f(x) = 2x` and `b₁ = 0` the sequence is constantly
`0 = b`, `f'` is continuous, but `|f'(b)| = 2 > 1`. -/
theorem problem25_counterexample :
    ∃ f f' : ℝ → ℝ, ∃ bs : ℕ → ℝ, ∃ b : ℝ, (∀ x, Chapter09.HasDerivAtPoint f x (f' x)) ∧
      ContinuousAtPoint f' b ∧ (∀ n, bs (n + 1) = f (bs n)) ∧ SeqLim bs b ∧ 1 < |f' b| := by
  refine ⟨fun x => 2 * x, fun _ => 2, fun _ => 0, 0, fun x => ?_, fun ε hε => ⟨1, one_pos, fun y _ => by simpa using hε⟩,
    fun n => by simp, seqLim_const 0, by norm_num⟩
  apply Bridge.of_hasDerivAt
  simpa using (hasDerivAt_id x).const_mul 2

/-- **Problem 25** (corrected). Let `bₙ₊₁ = f(bₙ)` with `bₙ → b`, `f` differentiable and `f'`
continuous at `b`. Then either the sequence is eventually constant (equal to `b`), or
`|f'(b)| ≤ 1`.  **Correction to Spivak:** the conclusion `|f'(b)| ≤ 1` needs the proviso that
`bₙ ≠ b` for all large `n` (see `problem25_counterexample`). -/
theorem problem25 {f f' : ℝ → ℝ} (hf : ∀ x, Chapter09.HasDerivAtPoint f x (f' x)) {bs : ℕ → ℝ} {b : ℝ}
    (hrec : ∀ n, bs (n + 1) = f (bs n)) (hlim : SeqLim bs b) (hcont : ContinuousAtPoint f' b) :
    (∃ N, ∀ n, N ≤ n → bs n = b) ∨ |f' b| ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, hbig⟩ := hcon
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  -- `f(b) = b`
  have hfb : f b = b := by
    have h1 := seqLim_comp_cont (Bridge.of_continuousAt (hF b).continuousAt) hlim
    have h2 : SeqLim (fun n => bs (n + 1)) b := (seqLim_shift 1).mpr hlim
    simp only [← hrec] at h1
    exact seqLim_unique h1 h2
  -- near `b`, `|f'| > 1`
  obtain ⟨δ, hδ, hδf⟩ := hcont (|f' b| - 1) (by linarith)
  have hexp : ∀ x, x ≠ b → |x - b| < δ → |x - b| < |f x - f b| := by
    intro x hx hxδ
    have key : ∀ p q, p < q → (p = b ∨ q = b) → |p - b| < δ → |q - b| < δ →
        |q - p| < |f q - f p| := by
      intro p q hpq hpb hp hq
      obtain ⟨ξ, hξ, hv⟩ := exists_hasDerivAt_eq_slope f f' hpq
        (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x)
      have hξδ : |ξ - b| < δ := by
        rw [abs_lt] at hp hq ⊢; constructor <;> linarith [hξ.1, hξ.2]
      have h1 := hδf ξ hξδ
      have h2 : 1 < |f' ξ| := by linarith [abs_sub_abs_le_abs_sub (f' b) (f' ξ), abs_sub_comm (f' ξ) (f' b)]
      rw [eq_div_iff (sub_ne_zero.mpr hpq.ne')] at hv
      rw [← hv, abs_mul, abs_of_pos (sub_pos.mpr hpq)]
      nlinarith [sub_pos.mpr hpq]
    rcases lt_or_gt_of_ne hx with h | h
    · have := key x b h (Or.inr rfl) hxδ (by simp [hδ])
      rwa [abs_sub_comm, abs_sub_comm (f b)] at this
    · exact key b x h (Or.inl rfl) (by simp [hδ]) hxδ
  obtain ⟨N₁, hN₁⟩ := hlim δ hδ
  obtain ⟨n₀, hn₀, hne₀⟩ := hne (N₁ + 1)
  -- from `n₀` on, `|bₙ - b|` is nondecreasing and positive
  have hgrow : ∀ k, |bs n₀ - b| ≤ |bs (n₀ + k) - b| ∧ bs (n₀ + k) ≠ b := by
    intro k; induction k with
    | zero => exact ⟨le_rfl, hne₀⟩
    | succ k ih =>
      have hδk := hN₁ (n₀ + k) (by omega)
      have := hexp _ ih.2 hδk
      rw [← hrec, hfb] at this
      refine ⟨ih.1.trans this.le, fun h => ?_⟩
      have h' : bs (n₀ + k + 1) = b := h
      rw [h', sub_self, abs_zero] at this
      exact absurd this (not_lt.mpr (abs_nonneg _))
  have hpos : 0 < |bs n₀ - b| := abs_pos.mpr (sub_ne_zero.mpr hne₀)
  obtain ⟨N₂, hN₂⟩ := hlim _ hpos
  have := hN₂ (n₀ + N₂ + 1) (by omega)
  have := (hgrow (N₂ + 1)).1
  rw [show n₀ + (N₂ + 1) = n₀ + N₂ + 1 by ring] at this
  linarith

/-! ## Problem 26: the infinite tower `a^{a^{a^{⋯}}}` -/

/-- `b₁ = a`, `bₙ₊₁ = a^{bₙ}` (indexed from `0`). -/
noncomputable def tower (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => a ^ tower a n

theorem tower_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < tower a n := by
  cases n with
  | zero => exact ha
  | succ n => exact Real.rpow_pos_of_pos ha _

theorem seqLim_const_rpow {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ} {l : ℝ} (hu : SeqLim u l) :
    SeqLim (fun n => a ^ u n) (a ^ l) :=
  seqLim_comp_cont (Bridge.of_continuousAt (Real.continuousAt_const_rpow ha.ne')) hu

/-- **Problem 26(a).** If `b = lim bₙ` exists, then `a^b = b`. -/
theorem problem26_a {a b : ℝ} (ha : 0 < a) (hb : SeqLim (tower a) b) : a ^ b = b :=
  seqLim_unique (seqLim_const_rpow ha hb) ((seqLim_shift 1).mpr hb)

/-- The function `g(y) = y^{1/y}` of Problem 26(b). -/
noncomputable def gfun (y : ℝ) : ℝ := y ^ (1 / y)

theorem gfun_eq {y : ℝ} (hy : 0 < y) : gfun y = Real.exp (Real.log y / y) := by
  unfold gfun; rw [Real.rpow_def_of_pos hy]; congr 1; ring

theorem hasDerivAt_log_div_self {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Real.log y / y) ((1 - Real.log y) / y ^ 2) y := by
  have := (Real.hasDerivAt_log hy.ne').div (hasDerivAt_id y) hy.ne'
  refine this.congr_deriv ?_
  simp only [id]; field_simp

theorem log_div_self_mono : StrictMonoOn (fun y => Real.log y / y) (Ioc 0 (Real.exp 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
  · exact fun y hy => ((Real.hasDerivAt_log hy.1.ne').div (hasDerivAt_id y) hy.1.ne').continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    rw [(hasDerivAt_log_div_self hy.1).deriv]
    have : Real.log y < 1 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log hy.1 hy.2
    have := hy.1
    apply div_pos (by linarith) (by positivity)

theorem log_div_self_anti : StrictAntiOn (fun y => Real.log y / y) (Ici (Real.exp 1)) := by
  have he := Real.exp_pos 1
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun y hy => ((Real.hasDerivAt_log (by linarith [hy.out] : (0:ℝ) < y).ne').div (hasDerivAt_id y)
      (by linarith [hy.out] : (0:ℝ) < y).ne').continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := by linarith [hy.out]
    rw [(hasDerivAt_log_div_self hy0).deriv]
    have : 1 < Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log he hy.out
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem log_div_self_le {y : ℝ} (hy : 0 < y) : Real.log y / y ≤ 1 / Real.exp 1 := by
  have he := Real.exp_pos 1
  have hval : Real.log (Real.exp 1) / Real.exp 1 = 1 / Real.exp 1 := by rw [Real.log_exp]
  rcases le_total y (Real.exp 1) with h | h
  · rw [← hval]; exact log_div_self_mono.monotoneOn ⟨hy, h⟩ ⟨he, le_rfl⟩ h
  · rw [← hval]; exact log_div_self_anti.antitoneOn (Set.mem_Ici.mpr le_rfl) h h

theorem gfun_e : gfun (Real.exp 1) = Real.exp (1 / Real.exp 1) := by
  rw [gfun_eq (Real.exp_pos 1), Real.log_exp]

theorem gfun_inv_e : gfun (Real.exp (-1)) = Real.exp (-Real.exp 1) := by
  rw [gfun_eq (Real.exp_pos _), Real.log_exp, Real.exp_neg]; congr 1; field_simp

theorem gfun_mono : StrictMonoOn gfun (Ioc 0 (Real.exp 1)) := fun x hx y hy hxy => by
  rw [gfun_eq hx.1, gfun_eq hy.1]; exact Real.exp_lt_exp.mpr (log_div_self_mono hx hy hxy)

/-- If `a^b = b` with `a, b > 0` then `a = b^{1/b} = g(b)`. -/
theorem eq_gfun {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ b = b) : a = gfun b := by
  unfold gfun
  calc a = (a ^ b) ^ b⁻¹ := (Real.rpow_rpow_inv ha.le hb.ne').symm
    _ = b ^ (1 / b) := by rw [h, one_div]

theorem tower_lim_pos {a b : ℝ} (ha : 0 < a) (hb : SeqLim (tower a) b) : 0 < b := by
  have h0 : 0 ≤ b := seqLim_ge_of_ge hb fun n => (tower_pos ha n).le
  rcases h0.lt_or_eq with h | h
  · exact h
  · have := problem26_a ha hb
    rw [← h, Real.rpow_zero] at this; exact absurd this one_ne_zero

/-- **Problem 26(b).** The graph of `g(y) = y^{1/y}` (`y > 0`): `g` increases on `(0, e]`, decreases
on `[e, ∞)`, has maximum `g(e) = e^{1/e}`, `g(y) → 0` as `y → 0⁺` and `g(y) → 1` as `y → ∞`.
Consequently, if `b = lim bₙ` exists then `a = g(b)`, so `0 < a ≤ e^{1/e}`. -/
theorem problem26_b :
    StrictMonoOn gfun (Ioc 0 (Real.exp 1)) ∧ StrictAntiOn gfun (Ici (Real.exp 1)) ∧
    gfun (Real.exp 1) = Real.exp (1 / Real.exp 1) ∧ (∀ y > 0, gfun y ≤ Real.exp (1 / Real.exp 1)) ∧
    ApproachesAbove gfun 0 0 ∧ ApproachesAtTop gfun 1 ∧
    (∀ a b : ℝ, 0 < a → SeqLim (tower a) b → a = gfun b ∧ a ≤ Real.exp (1 / Real.exp 1)) := by
  have he := Real.exp_pos 1
  have hmax : ∀ y > 0, gfun y ≤ Real.exp (1 / Real.exp 1) := fun y hy => by
    rw [gfun_eq hy]; exact Real.exp_le_exp.mpr (log_div_self_le hy)
  refine ⟨gfun_mono, fun x hx y hy hxy => ?_, gfun_e, hmax, ?_, ?_, fun a b ha hb => ?_⟩
  · have hx0 : 0 < x := lt_of_lt_of_le he hx
    have hy0 : 0 < y := lt_of_lt_of_le he hy
    rw [gfun_eq hx0, gfun_eq hy0]; exact Real.exp_lt_exp.mpr (log_div_self_anti hx hy hxy)
  · intro ε hε
    refine ⟨min 1 ε, lt_min one_pos hε, fun y hy1 hy2 => ?_⟩
    rw [sub_zero] at hy1 hy2
    have hy1' : y ≤ 1 := (lt_of_lt_of_le hy2 (min_le_left _ _)).le
    have hle : gfun y ≤ y := by
      unfold gfun
      calc y ^ (1 / y) ≤ y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hy1 hy1' (by rw [le_div_iff₀ hy1]; linarith)
        _ = y := Real.rpow_one y
    have hpos : 0 < gfun y := Real.rpow_pos_of_pos hy1 _
    rw [sub_zero, abs_of_pos hpos]
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hy2 (min_le_right _ _))
  · rw [approachesAtTop_iff_tendsto]
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp, pow_one, one_mul, add_zero]
    rw [gfun_eq hy]
  · have hb0 := tower_lim_pos ha hb
    have e := eq_gfun ha hb0 (problem26_a ha hb)
    exact ⟨e, e ▸ hmax b hb0⟩

theorem exp_inv_e_le_e : Real.exp (1 / Real.exp 1) ≤ Real.exp 1 := by
  apply Real.exp_le_exp.mpr
  rw [div_le_one (Real.exp_pos 1)]
  linarith [Real.add_one_le_exp 1]

/-- **Problem 26(c).** If `1 ≤ a ≤ e^{1/e}`, then `{bₙ}` is increasing and `bₙ ≤ e`; so
`b = lim bₙ` exists and `b ≤ e`. -/
theorem problem26_c {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ Real.exp (1 / Real.exp 1)) :
    Monotone (tower a) ∧ (∀ n, tower a n ≤ Real.exp 1) ∧ ∃ b, SeqLim (tower a) b ∧ b ≤ Real.exp 1 := by
  have he := Real.exp_pos 1
  have hbound : ∀ n, tower a n ≤ Real.exp 1 := by
    intro n; cases n with
    | zero => exact h2.trans exp_inv_e_le_e
    | succ n =>
      show a ^ tower a n ≤ Real.exp 1
      have ih : tower a n ≤ Real.exp 1 := by
        induction n with
        | zero => exact h2.trans exp_inv_e_le_e
        | succ n ihn =>
          show a ^ tower a n ≤ Real.exp 1
          calc a ^ tower a n ≤ a ^ Real.exp 1 := Real.rpow_le_rpow_of_exponent_le h1 ihn
            _ ≤ (Real.exp (1 / Real.exp 1)) ^ Real.exp 1 := Real.rpow_le_rpow (by linarith) h2 he.le
            _ = Real.exp 1 := by rw [← Real.exp_mul]; congr 1; field_simp
      calc a ^ tower a n ≤ a ^ Real.exp 1 := Real.rpow_le_rpow_of_exponent_le h1 ih
        _ ≤ (Real.exp (1 / Real.exp 1)) ^ Real.exp 1 := Real.rpow_le_rpow (by linarith) h2 he.le
        _ = Real.exp 1 := by rw [← Real.exp_mul]; congr 1; field_simp
  have hmono : Monotone (tower a) := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero =>
      show a ≤ a ^ a
      calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
        _ ≤ a ^ a := Real.rpow_le_rpow_of_exponent_le h1 h1
    | succ n ih => exact Real.rpow_le_rpow_of_exponent_le h1 ih
  obtain ⟨b, hb⟩ : Converges (tower a) := ⟨_, theorem2 hmono ⟨_, hbound⟩⟩
  exact ⟨hmono, hbound, b, hb, seqLim_le_of_le hb hbound⟩

/-- **Problem 26(d).** If `b = lim bₙ` exists, then `e⁻¹ ≤ b ≤ e` (by Problem 25, since
`|f'(b)| = |b log a| = |log b|`), and hence `e^{-e} ≤ a ≤ e^{1/e}`. -/
theorem problem26_d {a b : ℝ} (ha : 0 < a) (hb : SeqLim (tower a) b) :
    Real.exp (-1) ≤ b ∧ b ≤ Real.exp 1 ∧ Real.exp (-Real.exp 1) ≤ a ∧ a ≤ Real.exp (1 / Real.exp 1) := by
  have he := Real.exp_pos 1
  have hb0 := tower_lim_pos ha hb
  have hfix := problem26_a ha hb
  have hlogb : b * Real.log a = Real.log b := by
    rw [← Real.log_rpow ha, hfix]
  have hbb : Real.exp (-1) ≤ b ∧ b ≤ Real.exp 1 := by
    by_cases ha1 : a = 1
    · subst ha1
      have : b = 1 := by rw [Real.one_rpow] at hfix; exact hfix.symm
      subst this
      exact ⟨by rw [Real.exp_le_one_iff]; norm_num, by rw [Real.one_le_exp_iff]; norm_num⟩
    have hloga : Real.log a ≠ 0 := by
      intro h
      rcases Real.log_eq_zero.mp h with h | h | h
      · linarith
      · exact ha1 h
      · linarith
    have hderiv : ∀ x, Chapter09.HasDerivAtPoint (fun x => a ^ x) x (a ^ x * Real.log a) :=
      fun x => Bridge.of_hasDerivAt (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt
    have hcont : ContinuousAtPoint (fun x => a ^ x * Real.log a) b :=
      Bridge.of_continuousAt ((Real.continuousAt_const_rpow ha.ne').mul continuousAt_const)
    rcases problem25 hderiv (fun n => rfl) hb hcont with ⟨N, hN⟩ | habs
    · -- the tower never reaches `b` unless `a = 1`
      exfalso
      have hinj : ∀ x y : ℝ, a ^ x = a ^ y → x = y := fun x y h => by
        have := congrArg Real.log h
        rw [Real.log_rpow ha, Real.log_rpow ha] at this
        exact mul_right_cancel₀ hloga this
      have hdown : ∀ k, tower a (N - k) = b := by
        intro k; induction k with
        | zero => simpa using hN N le_rfl
        | succ k ih =>
          rcases Nat.lt_or_ge k N with hk | hk
          · have e : N - k = (N - (k + 1)) + 1 := by omega
            rw [e] at ih
            exact hinj _ _ (ih.trans hfix.symm)
          · rw [show N - (k + 1) = N - k by omega]; exact ih
      have h0 : a = b := by have := hdown N; rw [Nat.sub_self] at this; exact this
      subst h0
      have := congrArg Real.log hfix
      rw [Real.log_rpow ha] at this
      have : (a - 1) * Real.log a = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact ha1 (by linarith)
      · exact hloga h
    · rw [hfix, abs_mul, ← abs_mul, hlogb] at habs
      rw [abs_le] at habs
      constructor
      · rw [← Real.exp_log hb0]; exact Real.exp_le_exp.mpr habs.1
      · rw [← Real.exp_log hb0]; exact Real.exp_le_exp.mpr habs.2
  refine ⟨hbb.1, hbb.2, ?_, ?_⟩
  · rw [eq_gfun ha hb0 hfix, ← gfun_inv_e]
    exact gfun_mono.monotoneOn ⟨Real.exp_pos _, by rw [Real.exp_le_exp]; norm_num⟩ ⟨hb0, hbb.2⟩ hbb.1
  · rw [eq_gfun ha hb0 hfix, ← gfun_e]
    exact gfun_mono.monotoneOn ⟨hb0, hbb.2⟩ ⟨he, le_rfl⟩ hbb.2

/-- `x log x > -1/e` for `x > 0`, `x ≠ 1/e`. -/
theorem mul_log_gt {x : ℝ} (hx : 0 < x) (hne : x ≠ Real.exp (-1)) : -(1 / Real.exp 1) < x * Real.log x := by
  have he := Real.exp_pos 1
  set t := Real.exp 1 * x
  have ht : 0 < t := by positivity
  have ht1 : t ≠ 1 := by
    intro h; apply hne; simp only [t] at h; rw [Real.exp_neg]; field_simp; linarith
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) (by intro h; exact ht1 (inv_eq_one.mp h))
  rw [Real.log_inv] at hlt
  have hlogx : Real.log x = Real.log t - 1 := by
    simp only [t]; rw [Real.log_mul he.ne' hx.ne', Real.log_exp]; ring
  have hxt : x = t / Real.exp 1 := by simp only [t]; field_simp
  rw [hlogx, hxt]
  rw [show t / Real.exp 1 * (Real.log t - 1) = (t * (Real.log t - 1)) / Real.exp 1 by ring,
    ← neg_div, div_lt_div_iff_of_pos_right he]
  have : t * (Real.log t - 1) > t * (-t⁻¹) := by
    apply mul_lt_mul_of_pos_left _ ht; linarith
  rw [show t * -t⁻¹ = -1 by field_simp] at this
  linarith

theorem mul_log_ge {x : ℝ} (hx : 0 < x) : -(1 / Real.exp 1) ≤ x * Real.log x := by
  by_cases h : x = Real.exp (-1)
  · rw [h, Real.log_exp, Real.exp_neg]; field_simp; rfl
  · exact (mul_log_gt hx h).le

/-- **Problem 26(e).** For `e^{-e} ≤ a < 1`, `f(x) = aˣ/log x` is decreasing on `(0, 1)`. -/
theorem problem26_e {a : ℝ} (ha : Real.exp (-Real.exp 1) ≤ a) (ha1 : a < 1) :
    StrictAntiOn (fun x => a ^ x / Real.log x) (Ioo 0 1) := by
  have he := Real.exp_pos 1
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
  have hloga' : -Real.exp 1 ≤ Real.log a := by
    rw [← Real.log_exp (-Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) ha
  have hei : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => a ^ x / Real.log x)
      ((a ^ x * Real.log a * Real.log x - a ^ x * x⁻¹) / Real.log x ^ 2) x := fun x hx => by
    have hl : Real.log x ≠ 0 := (Real.log_neg hx.1 hx.2).ne
    exact (Real.hasStrictDerivAt_const_rpow ha0 x).hasDerivAt.div (Real.hasDerivAt_log hx.1.ne') hl
  have hneg : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ Real.exp (-1) →
      (a ^ x * Real.log a * Real.log x - a ^ x * x⁻¹) / Real.log x ^ 2 < 0 := by
    intro x hx hne
    have hl := Real.log_neg hx.1 hx.2
    have hax := Real.rpow_pos_of_pos ha0 x
    have hm := mul_log_gt hx.1 hne
    apply div_neg_of_neg_of_pos _ (by nlinarith)
    -- `x log x · log a < 1`
    have key : x * Real.log x * Real.log a < 1 := by
      have h1 : 0 < -(x * Real.log x) := by nlinarith [hx.1]
      have : -(x * Real.log x) < 1 / Real.exp 1 := by linarith
      calc x * Real.log x * Real.log a = (-(x * Real.log x)) * (-Real.log a) := by ring
        _ < 1 / Real.exp 1 * (-Real.log a) := mul_lt_mul_of_pos_right this (by linarith)
        _ ≤ 1 / Real.exp 1 * Real.exp 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := by field_simp
    have hx0 : x ≠ 0 := hx.1.ne'
    have : a ^ x * Real.log a * Real.log x - a ^ x * x⁻¹ = a ^ x * x⁻¹ * (x * Real.log x * Real.log a - 1) := by
      field_simp
    rw [this]
    apply mul_neg_of_pos_of_neg (by have := hx.1; positivity) (by linarith)
  have hcont : ∀ s ⊆ Ioo (0 : ℝ) 1, ContinuousOn (fun x => a ^ x / Real.log x) s := fun s hs x hx =>
    (hderiv x (hs hx)).continuousAt.continuousWithinAt
  have hA : StrictAntiOn (fun x => a ^ x / Real.log x) (Ioc 0 (Real.exp (-1))) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (hcont _ fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hei⟩)
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hderiv x ⟨hx.1, hx.2.trans hei⟩).deriv]
    exact hneg x ⟨hx.1, hx.2.trans hei⟩ hx.2.ne
  have hB : StrictAntiOn (fun x => a ^ x / Real.log x) (Ico (Real.exp (-1)) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (hcont _ fun x hx => ⟨lt_of_lt_of_le (Real.exp_pos _) hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [(hderiv x ⟨(Real.exp_pos _).trans hx.1, hx.2⟩).deriv]
    exact hneg x ⟨(Real.exp_pos _).trans hx.1, hx.2⟩ hx.1.ne'
  intro x hx y hy hxy
  rcases le_total y (Real.exp (-1)) with h1 | h1
  · exact hA ⟨hx.1, hxy.le.trans h1⟩ ⟨hy.1, h1⟩ hxy
  · rcases le_total (Real.exp (-1)) x with h2 | h2
    · exact hB ⟨h2, hx.2⟩ ⟨h1, hy.2⟩ hxy
    · rcases h1.lt_or_eq with h1 | h1
      · calc (fun x => a ^ x / Real.log x) y < (fun x => a ^ x / Real.log x) (Real.exp (-1)) :=
              hB ⟨le_rfl, hei⟩ ⟨h1.le, hy.2⟩ h1
          _ ≤ (fun x => a ^ x / Real.log x) x := by
              rcases h2.lt_or_eq with h2 | h2
              · exact (hA ⟨hx.1, h2.le⟩ ⟨Real.exp_pos _, le_rfl⟩ h2).le
              · rw [h2]
      · rw [← h1] at hxy ⊢
        exact hA ⟨hx.1, h2⟩ ⟨Real.exp_pos _, le_rfl⟩ hxy

/-- **Problem 26(f), first part.** For `0 < a < 1` there is a unique `b` with `a^b = b`, and
`a < b < 1`. -/
theorem problem26_f_fixed {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ b, a ^ b = b ∧ a < b ∧ b < 1 ∧ ∀ c, a ^ c = c → c = b := by
  have hanti : StrictAnti (fun x : ℝ => a ^ x - x) := fun x y hxy => by
    have := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hxy
    simp only; linarith
  have hcont : ContinuousOn (fun x : ℝ => a ^ x - x) (Icc 0 1) :=
    ((Real.continuous_const_rpow ha0.ne').sub continuous_id).continuousOn
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Ioo' zero_le_one hcont
    (show (0 : ℝ) ∈ Ioo (a ^ (1 : ℝ) - 1) (a ^ (0 : ℝ) - 0) by
      rw [Real.rpow_one, Real.rpow_zero]; constructor <;> linarith)
  simp only at hfb
  have hfix : a ^ b = b := by linarith
  refine ⟨b, hfix, ?_, hb.2, fun c hc => hanti.injective (show a ^ c - c = a ^ b - b by rw [hc, hfix, sub_self, sub_self])⟩
  calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    _ < a ^ b := Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hb.2
    _ = b := hfix

/-- **Problem 26(f), second part.** For `e^{-e} ≤ a < 1` and `a^b = b`: if `0 < x < b` then
`x < a^{aˣ} < b`. -/
theorem problem26_f_step {a b : ℝ} (ha : Real.exp (-Real.exp 1) ≤ a) (ha1 : a < 1) (hfix : a ^ b = b)
    (hb1 : b < 1) {x : ℝ} (hx0 : 0 < x) (hxb : x < b) : x < a ^ (a ^ x) ∧ a ^ (a ^ x) < b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  set y := a ^ x
  set z := a ^ y
  have hy1 : y < 1 := by
    simp only [y]; rw [← Real.rpow_zero a]; exact Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hx0
  have hby : b < y := by
    simp only [y]; rw [← hfix]; exact Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hxb
  have hzb : z < b := by
    simp only [z]; rw [← hfix]; exact Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 hby
  refine ⟨?_, hzb⟩
  have hy0 : 0 < y := Real.rpow_pos_of_pos ha0 _
  have hz0 : 0 < z := Real.rpow_pos_of_pos ha0 _
  have hx1 : x < 1 := hxb.trans hb1
  have hxy : x < y := hxb.trans hby
  have hf := problem26_e ha ha1 ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ hxy
  simp only at hf
  -- `y / log x > z / log y`, with `log y = x log a` and `log z = y log a`
  have hlx := Real.log_neg hx0 hx1
  have hly := Real.log_neg hy0 hy1
  have hly' : Real.log y = x * Real.log a := Real.log_rpow ha0 x
  have hlz : Real.log z = y * Real.log a := Real.log_rpow ha0 y
  change z / Real.log y < y / Real.log x at hf
  have h1 : y * Real.log y > z * Real.log x := by
    have := mul_lt_mul_of_pos_right hf (mul_pos_of_neg_of_neg hlx hly)
    have e1 : z / Real.log y * (Real.log x * Real.log y) = z * Real.log x := by
      field_simp [hly.ne]
    have e2 : y / Real.log x * (Real.log x * Real.log y) = y * Real.log y := by
      field_simp [hlx.ne]
    linarith
  have h2 : Real.log x / x < Real.log z / z := by
    rw [div_lt_div_iff₀ hx0 hz0]
    have : y * Real.log y = x * Real.log z := by rw [hly', hlz]; ring
    linarith
  by_contra hzx
  push_neg at hzx
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have : Real.log z / z ≤ Real.log x / x :=
    log_div_self_mono.monotoneOn ⟨hz0, by linarith⟩ ⟨hx0, by linarith⟩ hzx
  linarith

/-- **Problems 26(f), (g), (h).** For `e^{-e} ≤ a < 1`, with `b` the fixed point of `aˣ`:
`l = lim b_{2n+1}` exists with `a^{a^l} = l` (f), `l = b` (g), and `lim b_{2n+2} = b`, so
`lim bₙ = b` (h).  (In our `0`-indexing, `b_{2n+1}` is `tower a (2n)`.) -/
theorem problem26_fgh {a : ℝ} (ha : Real.exp (-Real.exp 1) ≤ a) (ha1 : a < 1) :
    ∃ b, a ^ b = b ∧ (∃ l, SeqLim (fun n => tower a (2 * n)) l ∧ a ^ (a ^ l) = l ∧ l = b) ∧
      SeqLim (fun n => tower a (2 * n + 1)) b ∧ SeqLim (tower a) b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
  obtain ⟨b, hfix, hab, hb1, -⟩ := problem26_f_fixed ha0 ha1
  have hstep : ∀ {x : ℝ}, 0 < x → x < b → x < a ^ (a ^ x) ∧ a ^ (a ^ x) < b :=
    fun h0 h1 => problem26_f_step ha ha1 hfix hb1 h0 h1
  have htw : ∀ n, tower a (2 * n + 2) = a ^ (a ^ tower a (2 * n)) := fun n => rfl
  have hbd : ∀ n, 0 < tower a (2 * n) ∧ tower a (2 * n) < b := by
    intro n; induction n with
    | zero => exact ⟨ha0, hab⟩
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, htw]
      exact ⟨Real.rpow_pos_of_pos ha0 _, (hstep ih.1 ih.2).2⟩
  have hmono : Monotone (fun n => tower a (2 * n)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    show tower a (2 * n) ≤ tower a (2 * (n + 1))
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, htw]
    exact (hstep (hbd n).1 (hbd n).2).1.le
  have hl := theorem2 hmono ⟨b, fun n => (hbd n).2.le⟩
  set l := sSup (range fun n => tower a (2 * n))
  have hlb : l ≤ b := seqLim_le_of_le hl fun n => (hbd n).2.le
  have hla : a ≤ l := seqLim_ge_of_ge hl fun n => by
    have := hmono (Nat.zero_le n); exact this
  have hl0 : 0 < l := lt_of_lt_of_le ha0 hla
  have hG : a ^ (a ^ l) = l := by
    have h1 := seqLim_const_rpow ha0 (seqLim_const_rpow ha0 hl)
    have h2 : SeqLim (fun n => tower a (2 * (n + 1))) l := (seqLim_shift 1).mpr hl
    exact seqLim_unique h1 (seqLim_congr 0 (fun n _ => by
      show tower a (2 * (n + 1)) = a ^ (a ^ tower a (2 * n))
      rw [show 2 * (n + 1) = 2 * n + 2 by ring]; rfl) h2)
  have hlb' : l = b := by
    rcases hlb.lt_or_eq with h | h
    · have := (hstep hl0 h).1; rw [hG] at this; exact absurd this (lt_irrefl _)
    · exact h
  have hodd : SeqLim (fun n => tower a (2 * n + 1)) b := by
    have := seqLim_const_rpow ha0 hl
    rw [hlb', hfix] at this
    exact seqLim_congr 0 (fun n _ => rfl) this
  refine ⟨b, hfix, ⟨l, hl, hG, hlb'⟩, hodd, seqLim_of_even_odd (hlb' ▸ hl) hodd⟩

/-- **Problem 26** (summary). For `a > 0`, `a^{a^{a^{⋯}}} = lim bₙ` exists iff
`e^{-e} ≤ a ≤ e^{1/e}`. -/
theorem problem26 {a : ℝ} (ha : 0 < a) :
    Converges (tower a) ↔ Real.exp (-Real.exp 1) ≤ a ∧ a ≤ Real.exp (1 / Real.exp 1) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨-, -, h1, h2⟩ := problem26_d ha hb
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge a 1 with h | h
    · obtain ⟨b, -, -, -, hb⟩ := problem26_fgh h1 h
      exact ⟨b, hb⟩
    · obtain ⟨-, -, b, hb, -⟩ := problem26_c h h2
      exact ⟨b, hb⟩

/-! ## Problem 27: `lim sup` and `lim inf` -/

/-- `yₙ = sup {xₙ, xₙ₊₁, …}`. -/
noncomputable def tailSup (x : ℕ → ℝ) (n : ℕ) : ℝ := sSup (x '' Ici n)

/-- `sₙ = inf {xₙ, xₙ₊₁, …}`. -/
noncomputable def tailInf (x : ℕ → ℝ) (n : ℕ) : ℝ := sInf (x '' Ici n)

/-- `lim sup xₙ = lim yₙ` (the limit exists by Problem 27(a); it is `inf yₙ`). -/
noncomputable def upperLim (x : ℕ → ℝ) : ℝ := sInf (range (tailSup x))

/-- `lim inf xₙ = lim sₙ` (`= sup sₙ`). -/
noncomputable def lowerLim (x : ℕ → ℝ) : ℝ := sSup (range (tailInf x))

section Limsup
variable {x : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |x n| ≤ M)
include hM

theorem tail_bdd (n : ℕ) : BddAbove (x '' Ici n) ∧ BddBelow (x '' Ici n) ∧ (x '' Ici n).Nonempty :=
  ⟨⟨M, by rintro _ ⟨k, -, rfl⟩; exact (le_abs_self _).trans (hM k)⟩,
   ⟨-M, by rintro _ ⟨k, -, rfl⟩; linarith [neg_abs_le (x k), hM k]⟩, ⟨x n, n, Set.mem_Ici.mpr le_rfl, rfl⟩⟩

theorem le_tailSup {n k : ℕ} (hk : n ≤ k) : x k ≤ tailSup x n :=
  le_csSup (tail_bdd hM n).1 ⟨k, hk, rfl⟩

theorem tailInf_le {n k : ℕ} (hk : n ≤ k) : tailInf x n ≤ x k :=
  csInf_le (tail_bdd hM n).2.1 ⟨k, hk, rfl⟩

theorem tailSup_le {n : ℕ} {c : ℝ} (h : ∀ k, n ≤ k → x k ≤ c) : tailSup x n ≤ c :=
  csSup_le (tail_bdd hM n).2.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)

theorem le_tailInf {n : ℕ} {c : ℝ} (h : ∀ k, n ≤ k → c ≤ x k) : c ≤ tailInf x n :=
  le_csInf (tail_bdd hM n).2.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)

theorem tailSup_anti : Antitone (tailSup x) := fun m n hmn =>
  tailSup_le hM fun k hk => le_tailSup hM (hmn.trans hk)

theorem tailInf_mono : Monotone (tailInf x) := fun m n hmn =>
  le_tailInf hM fun k hk => tailInf_le hM (hmn.trans hk)

theorem tailSup_ge (n : ℕ) : -M ≤ tailSup x n :=
  (by linarith [neg_abs_le (x n), hM n] : -M ≤ x n).trans (le_tailSup hM le_rfl)

theorem tailInf_le' (n : ℕ) : tailInf x n ≤ M :=
  (tailInf_le hM le_rfl).trans ((le_abs_self _).trans (hM n))

/-- **Problem 27(a).** For bounded `{xₙ}`, `yₙ = sup{xₙ, xₙ₊₁, …}` converges (to `lim sup xₙ`). -/
theorem problem27_a : SeqLim (tailSup x) (upperLim x) := by
  have hB : BddBelow (range (tailSup x)) := ⟨-M, by rintro _ ⟨n, rfl⟩; exact tailSup_ge hM n⟩
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt (range_nonempty (tailSup x))
    (show upperLim x < upperLim x + ε by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : upperLim x ≤ tailSup x n := csInf_le hB ⟨n, rfl⟩
  have h2 := tailSup_anti hM hn.le
  rw [abs_lt]; constructor <;> linarith

theorem lowerLim_spec : SeqLim (tailInf x) (lowerLim x) := by
  have hB : BddAbove (range (tailInf x)) := ⟨M, by rintro _ ⟨n, rfl⟩; exact tailInf_le' hM n⟩
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (range_nonempty (tailInf x))
    (show lowerLim x - ε < lowerLim x by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : tailInf x n ≤ lowerLim x := le_csSup hB ⟨n, rfl⟩
  have h2 := tailInf_mono hM hn.le
  rw [abs_lt]; constructor <;> linarith

/-- **Problem 27(c).** `lim inf xₙ ≤ lim sup xₙ`. -/
theorem problem27_c : lowerLim x ≤ upperLim x := by
  exact le_of_tendsto_of_tendsto' (lowerLim_spec hM |> seqLim_iff_tendsto.mp)
    (problem27_a hM |> seqLim_iff_tendsto.mp) fun n => (tailInf_le hM le_rfl).trans (le_tailSup hM le_rfl)

/-- If `xₙ → l` then `lim sup xₙ = lim inf xₙ = l`. -/
theorem lims_of_seqLim {l : ℝ} (h : SeqLim x l) : upperLim x = l ∧ lowerLim x = l := by
  have hs : SeqLim (tailSup x) l := by
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have hup : tailSup x n ≤ l + ε / 2 := tailSup_le hM fun k hk => by
      have := hN k (by omega); rw [abs_lt] at this; linarith
    have hlo : x n ≤ tailSup x n := le_tailSup hM le_rfl
    have := hN n hn; rw [abs_lt] at this ⊢; constructor <;> linarith
  have hi : SeqLim (tailInf x) l := by
    intro ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have hlo : l - ε / 2 ≤ tailInf x n := le_tailInf hM fun k hk => by
      have := hN k (by omega); rw [abs_lt] at this; linarith
    have hup : tailInf x n ≤ x n := tailInf_le hM le_rfl
    have := hN n hn; rw [abs_lt] at this ⊢; constructor <;> linarith
  exact ⟨seqLim_unique (problem27_a hM) hs, seqLim_unique (lowerLim_spec hM) hi⟩

/-- **Problem 27(d).** `lim xₙ` exists iff `lim inf xₙ = lim sup xₙ`, and then all three agree. -/
theorem problem27_d : (Converges x ↔ lowerLim x = upperLim x) ∧
    ∀ l, SeqLim x l → upperLim x = l ∧ lowerLim x = l := by
  refine ⟨⟨fun ⟨l, hl⟩ => ?_, fun h => ?_⟩, fun l hl => lims_of_seqLim hM hl⟩
  · obtain ⟨h1, h2⟩ := lims_of_seqLim hM hl; rw [h1, h2]
  · refine ⟨upperLim x, seqLim_squeeze 0 (fun n _ => ⟨tailInf_le hM le_rfl, le_tailSup hM le_rfl⟩) ?_
      (problem27_a hM)⟩
    rw [← h]; exact lowerLim_spec hM

/-- **Problem 27(e).** If the `xₙ` are distinct, then `lim sup xₙ = lim sup A` for
`A = {xₙ}` in the sense of Problem 8-18 (`Chapter08.limSupSet`, the infimum of the almost upper
bounds). -/
theorem problem27_e (hinj : Function.Injective x) : upperLim x = Chapter08.limSupSet (range x) := by
  set U := upperLim x
  have hU := problem27_a hM
  -- `y > U` is an almost upper bound
  have above : ∀ y, U < y → Chapter08.AlmostUpperBound (range x) y := by
    intro y hy
    obtain ⟨N, hN⟩ := hU (y - U) (by linarith)
    have h1 := hN (N + 1) (by omega)
    rw [abs_lt] at h1
    refine ((Set.finite_Iio (N + 1)).image x).subset ?_
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    refine ⟨k, ?_, rfl⟩
    by_contra hk'
    simp only [mem_Iio, not_lt] at hk'
    have := le_tailSup hM hk'
    linarith
  -- `y < U` is not
  have below : ∀ y, Chapter08.AlmostUpperBound (range x) y → U ≤ y := by
    intro y hy
    by_contra hlt
    push_neg at hlt
    have hfin : {k | y ≤ x k}.Finite := by
      have := hy.preimage (f := x) (hinj.injOn)
      refine this.subset fun k hk => ⟨⟨k, rfl⟩, hk⟩
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have : tailSup x (N + 1) ≤ y := tailSup_le hM fun k hk => by
      by_contra h; push_neg at h
      have := hN h.le; omega
    have : U ≤ tailSup x (N + 1) :=
      csInf_le ⟨-M, by rintro _ ⟨n, rfl⟩; exact tailSup_ge hM n⟩ ⟨N + 1, rfl⟩
    linarith
  unfold Chapter08.limSupSet
  symm
  apply IsGLB.csInf_eq
  · refine ⟨fun y hy => below y hy, fun w hw => ?_⟩
    by_contra h; push_neg at h
    have := hw (above ((U + w) / 2) (by linarith))
    linarith
  · exact ⟨U + 1, above _ (by linarith)⟩

end Limsup

/-- **Problem 27(b).** The `lim sup` of (i) `1/n` is `0`, (ii) `(-1)ⁿ/n` is `0`,
(iii) `(-1)ⁿ(1 + 1/n)` is `1`, (iv) `ⁿ√n` is `1`. -/
theorem problem27_b :
    upperLim (fun n => 1 / (n : ℝ)) = 0 ∧ upperLim (fun n => (-1 : ℝ) ^ n / n) = 0 ∧
    upperLim (fun n => (-1 : ℝ) ^ n * (1 + 1 / (n : ℝ))) = 1 ∧
    upperLim (fun n => (n : ℝ) ^ (1 / (n : ℝ))) = 1 := by
  have hinv : ∀ n : ℕ, |1 / (n : ℝ)| ≤ 1 := fun n => by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast h)]; exact_mod_cast h
  refine ⟨(lims_of_seqLim hinv lim_inv_nat).1, ?_, ?_, ?_⟩
  · have hb : ∀ n : ℕ, |(-1 : ℝ) ^ n / n| ≤ 1 := fun n => by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]; simpa using hinv n
    refine (lims_of_seqLim hb (seqLim_zero_of_abs_le 0 (fun n _ => ?_) lim_inv_nat)).1
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]
    exact le_of_eq (by simp)
  · set x : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * (1 + 1 / (n : ℝ))
    have hb : ∀ n, |x n| ≤ 2 := fun n => by
      simp only [x]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have := hinv n
      calc |1 + 1 / (n : ℝ)| ≤ |1| + |1 / (n : ℝ)| := abs_add_le _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    have hup : SeqLim (fun n => 1 + 1 / (n : ℝ)) 1 := by simpa using seqLim_add (seqLim_const 1) lim_inv_nat
    have hts : SeqLim (tailSup x) 1 := by
      refine seqLim_squeeze 0 (fun n hn => ⟨?_, ?_⟩) (seqLim_const 1) hup
      · have := le_tailSup hb (show n ≤ 2 * n by omega)
        have e : x (2 * n) = 1 + 1 / ((2 * n : ℕ) : ℝ) := by simp [x, pow_mul]
        rw [e] at this
        have : 0 ≤ 1 / ((2 * n : ℕ) : ℝ) := by positivity
        linarith
      · apply tailSup_le hb
        intro k hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        calc x k ≤ |x k| := le_abs_self _
          _ = 1 + 1 / (k : ℝ) := by
              simp only [x]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_pos (by positivity)]
          _ ≤ 1 + 1 / (n : ℝ) := by
              gcongr
    exact seqLim_unique (problem27_a hb) hts
  · have hb : ∀ n : ℕ, |(n : ℝ) ^ (1 / (n : ℝ))| ≤ 2 := fun n => by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_nonneg (by positivity)]
        -- `n^{1/n} ≤ 2` since `n ≤ 2ⁿ`
        have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
        calc (n : ℝ) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = 2 := by rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
    exact (lims_of_seqLim hb problem1_vi).1

/-! ## Problem 28: extending uniformly continuous functions from the rationals -/

/-- `f`, defined on the rationals, is uniformly continuous on `[a, b]`. -/
def UnifContRat (f : ℚ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : ℚ, (x : ℝ) ∈ Icc a b → (y : ℝ) ∈ Icc a b → |(x : ℝ) - y| < δ → |f x - f y| < ε

/-- Every point of `[a, b]` (`a < b`) is a limit of rational points of `[a, b]`. -/
theorem rat_seq_exists {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Icc a b) ∧ SeqLim (fun n => (q n : ℝ)) x := by
  have h : ∀ n : ℕ, ∃ r : ℚ, (r : ℝ) ∈ Icc a b ∧ |(r : ℝ) - x| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hxb : x < b
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn (lt_min hxb (show x < x + 1 / ((n : ℝ) + 1) by linarith))
      refine ⟨r, ⟨by linarith [hx.1], (h2.trans_le (min_le_left _ _)).le⟩, ?_⟩
      rw [abs_lt]; constructor <;> linarith [min_le_right b (x + 1 / ((n : ℝ) + 1))]
    · have hxb' : x = b := le_antisymm hx.2 (not_lt.mp hxb)
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn (max_lt (show a < x by linarith)
        (show x - 1 / ((n : ℝ) + 1) < x by linarith))
      refine ⟨r, ⟨(le_max_left _ _).trans h1.le, by linarith⟩, ?_⟩
      rw [abs_lt]; constructor <;> linarith [le_max_right a (x - 1 / ((n : ℝ) + 1))]
  choose q hq1 hq2 using h
  refine ⟨q, hq1, ?_⟩
  have h0 : SeqLim (fun n => 1 / ((n : ℝ) + 1)) 0 := by
    have := (seqLim_shift 1).mpr lim_inv_nat
    exact seqLim_congr 0 (fun n _ => by simp) this
  have := seqLim_zero_of_abs_le 0 (fun n _ => (hq2 n).le) h0
  simpa using seqLim_add this (seqLim_const x)

section Rat
variable {f : ℚ → ℝ} {a b : ℝ} (hf : UnifContRat f a b)
include hf

/-- **Problem 28(a).** If `xₙ → x` with rational `xₙ ∈ [a, b]`, then `{f(xₙ)}` converges. -/
theorem problem28_a {q : ℕ → ℚ} (hq : ∀ n, (q n : ℝ) ∈ Icc a b) {x : ℝ}
    (hx : SeqLim (fun n => (q n : ℝ)) x) : Converges (fun n => f (q n)) := by
  rw [theorem3]
  have hc := (theorem3 _).mp ⟨x, hx⟩
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hc δ hδ
  exact ⟨N, fun m n hm hn => hδf _ _ (hq n) (hq m) (hN m n hm hn)⟩

/-- **Problem 28(b).** The limit does not depend on the choice of `{xₙ}`. -/
theorem problem28_b {q r : ℕ → ℚ} (hq : ∀ n, (q n : ℝ) ∈ Icc a b) (hr : ∀ n, (r n : ℝ) ∈ Icc a b) {x : ℝ}
    (hqx : SeqLim (fun n => (q n : ℝ)) x) (hrx : SeqLim (fun n => (r n : ℝ)) x) {l₁ l₂ : ℝ}
    (h₁ : SeqLim (fun n => f (q n)) l₁) (h₂ : SeqLim (fun n => f (r n)) l₂) : l₁ = l₂ := by
  have hd : SeqLim (fun n => f (q n) - f (r n)) 0 := by
    have hqr := seqLim_sub hqx hrx
    rw [sub_self] at hqr
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := hf ε hε
    obtain ⟨N, hN⟩ := hqr δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [sub_zero] at this ⊢
    exact hδf _ _ (hq n) (hr n) this
  have := seqLim_unique (seqLim_sub h₁ h₂) hd
  linarith

end Rat

open Classical in
/-- The extension `f̄(x) = lim f(xₙ)` over rational sequences in `[a, b]` converging to `x`. -/
noncomputable def ratExt (a b : ℝ) (f : ℚ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ l, ∀ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Icc a b) → SeqLim (fun n => (q n : ℝ)) x →
      SeqLim (fun n => f (q n)) l then h.choose else 0

theorem ratExt_spec {f : ℚ → ℝ} {a b : ℝ} (hf : UnifContRat f a b) (hab : a < b) {x : ℝ}
    (hx : x ∈ Icc a b) {q : ℕ → ℚ} (hq : ∀ n, (q n : ℝ) ∈ Icc a b) (hqx : SeqLim (fun n => (q n : ℝ)) x) :
    SeqLim (fun n => f (q n)) (ratExt a b f x) := by
  have hex : ∃ l, ∀ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Icc a b) → SeqLim (fun n => (q n : ℝ)) x →
      SeqLim (fun n => f (q n)) l := by
    obtain ⟨q₀, hq₀, hq₀x⟩ := rat_seq_exists hab hx
    obtain ⟨l, hl⟩ := problem28_a hf hq₀ hq₀x
    refine ⟨l, fun r hr hrx => ?_⟩
    obtain ⟨l', hl'⟩ := problem28_a hf hr hrx
    rwa [problem28_b hf hr hq₀ hrx hq₀x hl' hl] at hl'
  unfold ratExt
  rw [dif_pos hex]
  exact hex.choose_spec q hq hqx

/-- `f̄` extends `f`. -/
theorem ratExt_eq {f : ℚ → ℝ} {a b : ℝ} (hf : UnifContRat f a b) (hab : a < b) {r : ℚ}
    (hr : (r : ℝ) ∈ Icc a b) : ratExt a b f r = f r :=
  seqLim_unique (ratExt_spec hf hab hr (q := fun _ => r) (fun _ => hr) (seqLim_const _)) (seqLim_const _)

/-- **Problem 28(c).** The extension `f̄` is uniformly continuous on `[a, b]`. -/
theorem problem28_c {f : ℚ → ℝ} {a b : ℝ} (hf : UnifContRat f a b) (hab : a < b) :
    Chapter08.UniformlyContinuousOn' (ratExt a b f) (Icc a b) := by
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  obtain ⟨q, hq, hqx⟩ := rat_seq_exists hab hx
  obtain ⟨r, hr, hry⟩ := rat_seq_exists hab hy
  have h1 := ratExt_spec hf hab hx hq hqx
  have h2 := ratExt_spec hf hab hy hr hry
  have hd := seqLim_sub h1 h2
  have hqr := seqLim_sub hqx hry
  obtain ⟨N, hN⟩ := hqr (δ - |x - y|) (by linarith)
  have hbound : ∀ n, N < n → |f (q n) - f (r n)| ≤ ε / 2 := fun n hn => by
    have := hN n hn
    have : |(q n : ℝ) - r n| < δ := by
      calc |(q n : ℝ) - r n| = |((q n : ℝ) - r n - (x - y)) + (x - y)| := by ring_nf
        _ ≤ |(q n : ℝ) - r n - (x - y)| + |x - y| := abs_add_le _ _
        _ < δ := by linarith
    exact (hδf _ _ (hq n) (hr n) this).le
  have habs := seqLim_iff_tendsto.mpr ((continuous_abs.tendsto _).comp (seqLim_iff_tendsto.mp hd))
  have : |ratExt a b f x - ratExt a b f y| ≤ ε / 2 :=
    seqLim_le_of_le ((seqLim_shift (N + 1)).mpr habs) fun n => hbound _ (by omega)
  linarith

/-! ## Problem 29: `aˣ` from the rationals -/

/-- `f(x) = aˣ` for rational `x` (Mathlib's `rpow` agrees with the elementary algebraic
definition `a^{p/q} = (ᵠ√a)ᵖ` on rationals). -/
noncomputable def ratPow (a : ℝ) (q : ℚ) : ℝ := a ^ (q : ℝ)

/-- **Problem 29(a).** `aˣ < aʸ` for rational `x < y`.  **Correction to Spivak:** this needs
`a > 1` (for `0 < a < 1` the inequality reverses, and for `a = 1` both sides are `1`). -/
theorem problem29_a {a : ℝ} (ha : 1 < a) {x y : ℚ} (hxy : x < y) : ratPow a x < ratPow a y :=
  Real.rpow_lt_rpow_of_exponent_lt ha (by exact_mod_cast hxy)

theorem problem29_a_correction : ratPow (1 / 2) 0 > ratPow (1 / 2) 1 := by
  simp [ratPow]; norm_num

/-- **Problem 29(b).** For every `ε > 0`, `|aˣ - 1| < ε` for rational `x` close enough to `0`
(this is `ⁿ√a → 1`, `a^{-1/n} → 1` of Problem 10, together with monotonicity). -/
theorem problem29_b {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℚ, |(x : ℝ)| < δ → |ratPow a x - 1| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_const_rpow (b := 0) ha.ne') ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := h (show dist (x : ℝ) 0 < δ by rwa [Real.dist_eq, sub_zero])
  rwa [Real.dist_eq, Real.rpow_zero] at this

/-- **Problem 29(c).** `aˣ` is uniformly continuous (on the rationals) on every closed interval. -/
theorem problem29_c {a : ℝ} (ha : 0 < a) (c d : ℝ) : UnifContRat (ratPow a) c d := by
  intro ε hε
  set K := a ^ c + a ^ d
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, h⟩ := problem29_b ha (ε / K) (by positivity)
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  have hsplit : ratPow a x - ratPow a y = a ^ (y : ℝ) * (ratPow a (x - y) - 1) := by
    simp only [ratPow]; push_cast
    rw [mul_sub, mul_one, ← Real.rpow_add ha]; ring_nf
  have hay : a ^ (y : ℝ) ≤ K := by
    rcases le_total 1 a with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_le h1 hy.2
      linarith [Real.rpow_pos_of_pos ha c]
    · have := Real.rpow_le_rpow_of_exponent_ge ha h1 hy.1
      linarith [Real.rpow_pos_of_pos ha d]
  have hxy' : |((x - y : ℚ) : ℝ)| < δ := by push_cast; exact hxy
  have := h _ hxy'
  rw [hsplit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha _)]
  calc a ^ (y : ℝ) * |ratPow a (x - y) - 1| ≤ K * |ratPow a (x - y) - 1| :=
        mul_le_mul_of_nonneg_right hay (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left this hK
    _ = ε := by field_simp

open Classical in
/-- The extension to all of `ℝ`: `f̄(x) = lim f(xₙ)` for rational `xₙ → x`. -/
noncomputable def ratExtR (f : ℚ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ l, ∀ q : ℕ → ℚ, SeqLim (fun n => (q n : ℝ)) x → SeqLim (fun n => f (q n)) l then h.choose else 0

/-- If `f` is uniformly continuous on every closed interval, then `f(xₙ) → f̄(x)` for every
rational sequence `xₙ → x`; `f̄` agrees with the extension of Problem 28 on each interval. -/
theorem ratExtR_spec {f : ℚ → ℝ} (hf : ∀ c d, UnifContRat f c d) (x : ℝ) {q : ℕ → ℚ}
    (hq : SeqLim (fun n => (q n : ℝ)) x) : SeqLim (fun n => f (q n)) (ratExtR f x) := by
  have hI : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℚ, (r : ℝ) ∈ Icc (x - 1) (x + 1) := by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show x - 1 < x + 1 by linarith)
    exact ⟨r, h1.le, h2.le⟩
  have key : ∀ q : ℕ → ℚ, SeqLim (fun n => (q n : ℝ)) x →
      SeqLim (fun n => f (q n)) (ratExt (x - 1) (x + 1) f x) := by
    intro q hq
    classical
    let q' : ℕ → ℚ := fun n => if (q n : ℝ) ∈ Icc (x - 1) (x + 1) then q n else r₀
    have hq'I : ∀ n, (q' n : ℝ) ∈ Icc (x - 1) (x + 1) := fun n => by
      simp only [q']; split_ifs with h
      · exact h
      · exact hr₀
    obtain ⟨N, hN⟩ := hq 1 one_pos
    have hev : ∀ n, N < n → q' n = q n := fun n hn => by
      simp only [q']; rw [if_pos]
      have := hN n hn; rw [abs_lt] at this; constructor <;> linarith
    have hq' : SeqLim (fun n => (q' n : ℝ)) x :=
      seqLim_congr N (fun n hn => by simp only [hev n hn]) hq
    have := ratExt_spec (hf (x - 1) (x + 1)) (by linarith) hI hq'I hq'
    exact seqLim_congr N (fun n hn => by simp only [hev n hn]) this
  have hex : ∃ l, ∀ q : ℕ → ℚ, SeqLim (fun n => (q n : ℝ)) x → SeqLim (fun n => f (q n)) l :=
    ⟨_, key⟩
  unfold ratExtR
  rw [dif_pos hex]
  exact hex.choose_spec q hq

theorem ratExtR_eq {f : ℚ → ℝ} (hf : ∀ c d, UnifContRat f c d) (r : ℚ) : ratExtR f r = f r :=
  seqLim_unique (ratExtR_spec hf r (q := fun _ => r) (seqLim_const _)) (seqLim_const _)

/-- Rational sequences approaching `x` from below and from above. -/
theorem rat_seq_below_above (x : ℝ) :
    (∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ≤ x) ∧ SeqLim (fun n => (q n : ℝ)) x) ∧
    (∃ q : ℕ → ℚ, (∀ n, x ≤ (q n : ℝ)) ∧ SeqLim (fun n => (q n : ℝ)) x) := by
  constructor
  · obtain ⟨q, hq, hqx⟩ := rat_seq_exists (show x - 1 < x by linarith) ⟨by linarith, le_rfl⟩
    exact ⟨q, fun n => (hq n).2, hqx⟩
  · obtain ⟨q, hq, hqx⟩ := rat_seq_exists (show x < x + 1 by linarith) ⟨le_rfl, by linarith⟩
    exact ⟨q, fun n => (hq n).1, hqx⟩

/-- **Problem 29(d).** For `a > 1`, the extension `f̄` of `f(x) = aˣ` is increasing and satisfies
`f̄(x + y) = f̄(x) f̄(y)` (and `f̄(x) = aˣ` for rational `x`). -/
theorem problem29_d {a : ℝ} (ha : 1 < a) :
    StrictMono (ratExtR (ratPow a)) ∧ (∀ x y, ratExtR (ratPow a) (x + y) = ratExtR (ratPow a) x * ratExtR (ratPow a) y) ∧
      ∀ r : ℚ, ratExtR (ratPow a) r = a ^ (r : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hf : ∀ c d, UnifContRat (ratPow a) c d := problem29_c ha0
  refine ⟨fun x y hxy => ?_, fun x y => ?_, fun r => ratExtR_eq hf r⟩
  · obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
    obtain ⟨s, hrs, hsy⟩ := exists_rat_btwn hry
    obtain ⟨⟨q, hq, hqx⟩, -⟩ := rat_seq_below_above x
    obtain ⟨-, ⟨p, hp, hpy⟩⟩ := rat_seq_below_above y
    have h1 : ratExtR (ratPow a) x ≤ ratPow a r :=
      seqLim_le_of_le (ratExtR_spec hf x hqx) fun n =>
        (problem29_a ha (show q n < r by exact_mod_cast (hq n).trans_lt hxr)).le
    have h2 : ratPow a s ≤ ratExtR (ratPow a) y :=
      seqLim_ge_of_ge (ratExtR_spec hf y hpy) fun n =>
        (problem29_a ha (show s < p n by exact_mod_cast hsy.trans_le (hp n))).le
    have h3 : ratPow a r < ratPow a s := problem29_a ha (by exact_mod_cast hrs)
    linarith
  · obtain ⟨⟨q, -, hqx⟩, -⟩ := rat_seq_below_above x
    obtain ⟨⟨p, -, hpy⟩, -⟩ := rat_seq_below_above y
    have hs : SeqLim (fun n => ((q n + p n : ℚ) : ℝ)) (x + y) := by
      push_cast; exact seqLim_add hqx hpy
    have h1 := ratExtR_spec hf (x + y) hs
    have h2 := seqLim_mul (ratExtR_spec hf x hqx) (ratExtR_spec hf y hpy)
    refine seqLim_unique h1 (seqLim_congr 0 (fun n _ => ?_) h2)
    simp only [ratPow]; push_cast; rw [Real.rpow_add ha0]

/-! ## Problem 30: limit points and the Bolzano–Weierstrass theorem for sets -/

/-- `x` is a **limit point** of `A`: every `ε`-neighbourhood of `x` contains a point of `A`
other than `x`. -/
def IsLimitPoint (A : Set ℝ) (x : ℝ) : Prop := ∀ ε > 0, ∃ a ∈ A, |x - a| < ε ∧ x ≠ a

/-- **Problem 30(b).** `x` is a limit point of `A` iff every `ε`-neighbourhood of `x` contains
infinitely many points of `A`. -/
theorem problem30_b (A : Set ℝ) (x : ℝ) :
    IsLimitPoint A x ↔ ∀ ε > 0, {a | a ∈ A ∧ |x - a| < ε}.Infinite := by
  constructor
  · intro h ε hε hfin
    set S := {a | a ∈ A ∧ |x - a| < ε ∧ x ≠ a}
    have hSfin : S.Finite := hfin.subset fun a ha => ⟨ha.1, ha.2.1⟩
    obtain ⟨a₁, ha₁, h₁, hne₁⟩ := h ε hε
    have hSne : S.Nonempty := ⟨a₁, ha₁, h₁, hne₁⟩
    obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image S (fun a => |x - a|) hSfin hSne
    have hpos : 0 < |x - a₀| := abs_pos.mpr (sub_ne_zero.mpr ha₀.2.2)
    obtain ⟨a, ha, h1, hne⟩ := h (min ε |x - a₀|) (lt_min hε hpos)
    have := hmin a ⟨ha, lt_of_lt_of_le h1 (min_le_left _ _), hne⟩
    linarith [min_le_right ε |x - a₀|]
  · intro h ε hε
    obtain ⟨a, ⟨haA, hax⟩, hne⟩ := ((h ε hε).diff (Set.finite_singleton x)).nonempty
    exact ⟨a, haA, hax, fun e => hne (by rw [e]; rfl)⟩

theorem not_limitPoint_of_finite {A : Set ℝ} {x ε : ℝ} (hε : 0 < ε)
    (h : {a | a ∈ A ∧ |x - a| < ε}.Finite) : ¬ IsLimitPoint A x := fun hl =>
  (problem30_b A x).mp hl ε hε h

/-- The set `{1/n : n ∈ ℕ}` (with `n ≥ 1`). -/
def recipSet : Set ℝ := {y | ∃ n : ℕ, 1 ≤ n ∧ y = 1 / n}

theorem finite_recip_gt {c : ℝ} (hc : 0 < c) : {n : ℕ | c < 1 / (n : ℝ)}.Finite := by
  refine (Set.finite_Iio (⌈1 / c⌉₊ + 1)).subset fun n hn => ?_
  simp only [mem_setOf_eq] at hn
  simp only [mem_Iio]
  rcases Nat.eq_zero_or_pos n with h | h
  · omega
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast h
    rw [lt_div_iff₀ hn0] at hn
    have : (n : ℝ) < 1 / c := by rw [lt_div_iff₀ hc]; linarith
    have := this.trans_le (Nat.le_ceil _)
    have : n < ⌈1 / c⌉₊ := by exact_mod_cast this
    omega

/-- **Problem 30(a)(i).** The only limit point of `{1/n}` is `0`. -/
theorem problem30_a_i : {x | IsLimitPoint recipSet x} = {0} := by
  ext x
  simp only [mem_setOf_eq, mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    have hx' : 0 < |x| := abs_pos.mpr hx
    apply not_limitPoint_of_finite (half_pos hx') _ h
    refine ((finite_recip_gt (half_pos hx')).image fun n : ℕ => 1 / (n : ℝ)).subset ?_
    rintro _ ⟨⟨n, hn, rfl⟩, hd⟩
    refine ⟨n, ?_, rfl⟩
    simp only [mem_setOf_eq]
    have hpos : (0 : ℝ) < 1 / n := by have : (0:ℝ) < n := by exact_mod_cast hn
                                      positivity
    have := abs_sub_abs_le_abs_sub x (1 / (n : ℝ))
    rw [abs_of_pos hpos] at this
    linarith
  · rintro rfl ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
    refine ⟨1 / n, ⟨n, by exact_mod_cast hn0, rfl⟩, ?_, ?_⟩
    · rw [zero_sub, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hε] at hn; linarith
    · have : (0 : ℝ) < 1 / n := by positivity
      exact this.ne

/-- The set `{1/n + 1/m : n, m ∈ ℕ}`. -/
def recipSumSet : Set ℝ := {y | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ y = 1 / n + 1 / m}

theorem recip_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 1 / (n : ℝ) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

theorem recip_le_recip {n K : ℕ} (hK : K < n) (hK1 : 1 ≤ K) : 1 / (n : ℝ) < 1 / K := by
  have : (0 : ℝ) < K := by exact_mod_cast hK1
  apply one_div_lt_one_div_of_lt this; exact_mod_cast hK

/-- **Problem 30(a)(ii).** The limit points of `{1/n + 1/m}` are `0` and the numbers `1/n`. -/
theorem problem30_a_ii : {x | IsLimitPoint recipSumSet x} = {0} ∪ recipSet := by
  ext x
  simp only [mem_setOf_eq, mem_union, mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    obtain ⟨hx0, hxr⟩ := hx
    have hxr' : ∀ n : ℕ, 1 ≤ n → x ≠ 1 / n := fun n hn e => hxr ⟨n, hn, e⟩
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · -- all points are positive
      apply not_limitPoint_of_finite (show 0 < -x by linarith) _ h
      convert Set.finite_empty
      ext a
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨n, m, hn, hm, rfl⟩
      have := recip_pos hn; have := recip_pos hm
      rw [abs_lt]; intro ⟨h1, _⟩; linarith
    · -- `x > 0`, not of the form `1/n`
      obtain ⟨K, hK⟩ := exists_nat_gt (4 / x)
      have hK1 : 1 ≤ K := by
        have : (0 : ℝ) < K := lt_trans (by positivity) hK
        exact_mod_cast this
      have hKx : 2 / (K : ℝ) < x / 2 := by
        have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
        rw [div_lt_iff₀ hK0]; rw [div_lt_iff₀ hpos] at hK; linarith
      -- a positive lower bound for `|x - 1/n|`, `1 ≤ n ≤ K`
      have hc : ∀ K : ℕ, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → n ≤ K → c ≤ |x - 1 / n| := by
        intro K; induction K with
        | zero => exact ⟨1, one_pos, fun n h1 h2 => by omega⟩
        | succ K ih =>
          obtain ⟨c, hc, hcK⟩ := ih
          have hp : 0 < |x - 1 / ((K + 1 : ℕ) : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (hxr' _ (by omega)))
          refine ⟨min c |x - 1 / ((K + 1 : ℕ) : ℝ)|, lt_min hc hp, fun n h1 h2 => ?_⟩
          rcases Nat.lt_or_ge n (K + 1) with h | h
          · exact (min_le_left _ _).trans (hcK n h1 (by omega))
          · rw [show n = K + 1 by omega]; exact min_le_right _ _
      obtain ⟨c, hc0, hcK⟩ := hc K
      set ε := min (x / 2) (c / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      apply not_limitPoint_of_finite hε _ h
      obtain ⟨B, hB⟩ := exists_nat_gt (2 / c + K)
      refine (((Set.finite_Iio B).prod (Set.finite_Iio B)).image
        fun p : ℕ × ℕ => 1 / (p.1 : ℝ) + 1 / p.2).subset ?_
      rintro _ ⟨⟨n, m, hn, hm, rfl⟩, hd⟩
      have hKB : (K : ℝ) < B := by linarith [show (0:ℝ) ≤ 2 / c by positivity]
      -- bound for the "other" index when one index is `≤ K`
      have other : ∀ i j : ℕ, 1 ≤ i → i ≤ K → 1 ≤ j → |x - (1 / (i : ℝ) + 1 / j)| < ε → j < B := by
        intro i j hi hiK hj hd'
        have h1 := hcK i hi hiK
        have h2 : |x - 1 / (i : ℝ)| ≤ |x - (1 / (i : ℝ) + 1 / j)| + |1 / (j : ℝ)| := by
          have := abs_add_le (x - (1 / (i : ℝ) + 1 / j)) (1 / (j : ℝ))
          rwa [show x - (1 / (i : ℝ) + 1 / j) + 1 / j = x - 1 / i by ring] at this
        rw [abs_of_pos (recip_pos hj)] at h2
        have hε2 : ε ≤ c / 2 := min_le_right _ _
        have h3 : c / 2 < 1 / (j : ℝ) := by linarith
        have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
        rw [lt_div_iff₀ hj0] at h3
        have : (j : ℝ) < 2 / c := by rw [lt_div_iff₀ hc0]; linarith
        have : (j : ℝ) < B := by linarith [show (0:ℝ) ≤ K from Nat.cast_nonneg K]
        exact_mod_cast this
      refine ⟨(n, m), ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.lt_or_ge K n with hnK | hnK
        · rcases Nat.lt_or_ge K m with hmK | hmK
          · exfalso
            have h1 := recip_le_recip hnK hK1
            have h2 := recip_le_recip hmK hK1
            have e2 : 2 / (K : ℝ) = 1 / K + 1 / K := by ring
            have : |x - (1 / (n : ℝ) + 1 / m)| ≥ x / 2 := by
              rw [abs_of_pos (by linarith)]; linarith
            linarith [min_le_left (x / 2) (c / 2)]
          · have := other m n hm hmK hn (by rwa [add_comm (1 / (n : ℝ))] at hd)
            exact this
        · have : (n : ℝ) < B := by linarith [show (n : ℝ) ≤ K by exact_mod_cast hnK]
          exact_mod_cast this
      · rcases Nat.lt_or_ge K m with hmK | hmK
        · rcases Nat.lt_or_ge K n with hnK | hnK
          · exfalso
            have h1 := recip_le_recip hnK hK1
            have h2 := recip_le_recip hmK hK1
            have e2 : 2 / (K : ℝ) = 1 / K + 1 / K := by ring
            have : |x - (1 / (n : ℝ) + 1 / m)| ≥ x / 2 := by
              rw [abs_of_pos (by linarith)]; linarith
            linarith [min_le_left (x / 2) (c / 2)]
          · exact other n m hn hnK hm hd
        · have : (m : ℝ) < B := by linarith [show (m : ℝ) ≤ K by exact_mod_cast hmK]
          exact_mod_cast this
  · rintro (rfl | ⟨n, hn, rfl⟩) ε hε
    · obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
      have hm1 : 1 ≤ m := by exact_mod_cast hm0
      refine ⟨1 / m + 1 / m, ⟨m, m, hm1, hm1, rfl⟩, ?_, ?_⟩
      · rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
        rw [div_lt_iff₀ hε] at hm
        rw [← two_mul, ← mul_div_assoc, div_lt_iff₀ hm0]; linarith
      · have : (0 : ℝ) < 1 / m + 1 / m := by positivity
        exact this.ne
    · obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
      have hm1 : 1 ≤ m := by exact_mod_cast hm0
      refine ⟨1 / n + 1 / m, ⟨n, m, hn, hm1, rfl⟩, ?_, ?_⟩
      · rw [show 1 / (n : ℝ) - (1 / n + 1 / m) = -(1 / m) by ring, abs_neg, abs_of_pos (by positivity),
          div_lt_iff₀ hm0]
        rw [div_lt_iff₀ hε] at hm; linarith
      · have : (0 : ℝ) < 1 / m := by positivity
        linarith

/-- The set `{(-1)ⁿ(1 + 1/n)}`. -/
def altSet : Set ℝ := {y | ∃ n : ℕ, 1 ≤ n ∧ y = (-1) ^ n * (1 + 1 / n)}

/-- **Problem 30(a)(iii).** The limit points of `{(-1)ⁿ(1 + 1/n)}` are `1` and `-1`. -/
theorem problem30_a_iii : {x | IsLimitPoint altSet x} = {1, -1} := by
  ext x
  simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    set ε := min |x - 1| |x + 1| / 2
    have hε : 0 < ε := by
      have h1 : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx.1)
      have h2 : 0 < |x + 1| := abs_pos.mpr (by intro h; apply hx.2; linarith)
      simp only [ε]; positivity
    apply not_limitPoint_of_finite hε _ h
    refine ((finite_recip_gt hε).image fun n : ℕ => (-1 : ℝ) ^ n * (1 + 1 / n)).subset ?_
    rintro _ ⟨⟨n, hn, rfl⟩, hd⟩
    refine ⟨n, ?_, rfl⟩
    simp only [mem_setOf_eq]
    -- `|x - s| ≥ 2ε` for `s = ±1`
    have hs : ∀ s : ℝ, (s = 1 ∨ s = -1) → 2 * ε ≤ |x - s| := by
      rintro s (rfl | rfl)
      · simp only [ε]; linarith [min_le_left |x - 1| |x + 1|]
      · simp only [ε, sub_neg_eq_add]; linarith [min_le_right |x - 1| |x + 1|]
    have hpm : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
      rcases Nat.even_or_odd n with he | ho
      · left; exact he.neg_one_pow
      · right; exact ho.neg_one_pow
    have h2 := hs _ hpm
    have hsn : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have : |x - (-1 : ℝ) ^ n| ≤ |x - (-1) ^ n * (1 + 1 / n)| + 1 / n := by
      have := abs_add_le (x - (-1 : ℝ) ^ n * (1 + 1 / n)) ((-1 : ℝ) ^ n * (1 / n))
      rw [show x - (-1 : ℝ) ^ n * (1 + 1 / n) + (-1) ^ n * (1 / n) = x - (-1) ^ n by ring, abs_mul, hsn,
        one_mul, abs_of_pos (recip_pos hn)] at this
      exact this
    linarith
  · have key : ∀ s : ℝ, (∀ k : ℕ, (-1 : ℝ) ^ (2 * k + (if s = 1 then 0 else 1)) = s) → IsLimitPoint altSet s := by
      intro s hs ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      set n := 2 * k + (if s = 1 then 0 else 1) + 2
      have hn : (-1 : ℝ) ^ n = s := by
        simp only [n]; rw [pow_add, hs k]; norm_num
      have hn0 : (0 : ℝ) < n := by positivity
      have hkn : (k : ℝ) < n := by simp only [n]; push_cast; split_ifs <;> push_cast <;> linarith
      refine ⟨(-1) ^ n * (1 + 1 / n), ⟨n, by omega, rfl⟩, ?_, ?_⟩
      · rw [hn, show s - s * (1 + 1 / (n : ℝ)) = -(s * (1 / n)) by ring, abs_neg, abs_mul,
          ← hn, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity), div_lt_iff₀ hn0]
        rw [div_lt_iff₀ hε] at hk; nlinarith
      · rw [hn]; intro h
        have : s * (1 / (n : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h1
        · rw [← hn] at h1; exact pow_ne_zero _ (by norm_num) h1
        · have : (0 : ℝ) < 1 / n := by positivity
          linarith
    rintro (rfl | rfl)
    · exact key 1 fun k => by simp [pow_mul]
    · exact key (-1) fun k => by norm_num [pow_succ, pow_mul]

/-- **Problem 30(a)(iv).** `ℤ` has no limit points. -/
theorem problem30_a_iv : {x | IsLimitPoint (range (Int.cast : ℤ → ℝ)) x} = ∅ := by
  ext x
  simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨_, ⟨k, rfl⟩, hk, hne⟩ := h (1 / 2) (by norm_num)
  have hpos : 0 < |x - k| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨_, ⟨j, rfl⟩, hj, hne'⟩ := h |x - k| hpos
  have : |((j - k : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(j : ℝ) - k| = |(x - k) - (x - j)| := by ring_nf
      _ ≤ |x - k| + |x - j| := abs_sub _ _
      _ < 1 := by linarith
  have : |j - k| < 1 := by exact_mod_cast this
  have hjk : j = k := by have := Int.abs_lt_one_iff.mp this; omega
  rw [hjk] at hj; exact lt_irrefl _ hj

/-- **Problem 30(a)(v).** Every real number is a limit point of `ℚ`. -/
theorem problem30_a_v : {x | IsLimitPoint (range (Rat.cast : ℚ → ℝ)) x} = univ := by
  ext x
  simp only [mem_setOf_eq, mem_univ, iff_true]
  intro ε hε
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨q, ⟨q, rfl⟩, ?_, h1.ne⟩
  rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith

/-- **Problem 30(c).** For a bounded infinite set `A`, `lim sup A` (Problem 8-18) is the largest
limit point of `A` and `lim inf A` the smallest. -/
theorem problem30_c {A : Set ℝ} (hA : A.Infinite) (hbA : BddAbove A) (hbB : BddBelow A) :
    (IsLimitPoint A (Chapter08.limSupSet A) ∧ ∀ y, IsLimitPoint A y → y ≤ Chapter08.limSupSet A) ∧
    (IsLimitPoint A (Chapter08.limInfSet A) ∧ ∀ y, IsLimitPoint A y → Chapter08.limInfSet A ≤ y) := by
  obtain ⟨M, hM⟩ := hbA
  obtain ⟨m, hm⟩ := hbB
  set S := {x | Chapter08.AlmostUpperBound A x}
  set T := {x | Chapter08.AlmostLowerBound A x}
  have hSup : ∀ x x', x ∈ S → x ≤ x' → x' ∈ S := fun x x' hx hle =>
    hx.subset fun y hy => ⟨hy.1, hle.trans hy.2⟩
  have hTdown : ∀ x x', x ∈ T → x' ≤ x → x' ∈ T := fun x x' hx hle =>
    hx.subset fun y hy => ⟨hy.1, hy.2.trans hle⟩
  have hSne : (M + 1) ∈ S := Chapter08.aub_empty fun y hy => by linarith [hM hy]
  have hTne : (m - 1) ∈ T := Chapter08.alb_empty fun y hy => by linarith [hm hy]
  have hSlow : ∀ x ∈ S, m < x := fun x hx => by
    by_contra h; push_neg at h
    exact hA (hx.subset fun y hy => ⟨hy, h.trans (hm hy)⟩)
  have hThigh : ∀ x ∈ T, x < M := fun x hx => by
    by_contra h; push_neg at h
    exact hA (hx.subset fun y hy => ⟨hy, (hM hy).trans h⟩)
  have hSb : BddBelow S := ⟨m, fun x hx => (hSlow x hx).le⟩
  have hTb : BddAbove T := ⟨M, fun x hx => (hThigh x hx).le⟩
  refine ⟨⟨?_, fun y hy => ?_⟩, ⟨?_, fun y hy => ?_⟩⟩
  · set L := sInf S
    rw [problem30_b]
    show ∀ ε > 0, {a | a ∈ A ∧ |L - a| < ε}.Infinite
    intro ε hε
    have h1 : L - ε / 2 ∉ S := fun h => by
      have := csInf_le hSb h; simp only [L] at this; linarith
    obtain ⟨s, hs, hsL⟩ := exists_lt_of_csInf_lt ⟨_, hSne⟩ (show L < L + ε / 2 by linarith)
    have h2 : L + ε / 2 ∈ S := hSup s _ hs hsL.le
    intro hfin
    apply h1
    refine (hfin.union h2).subset fun y hy => ?_
    by_cases hy' : y < L + ε / 2
    · left; refine ⟨hy.1, ?_⟩
      rw [abs_lt]; constructor <;> linarith [hy.2]
    · right; exact ⟨hy.1, not_lt.mp hy'⟩
  · by_contra hlt
    push_neg at hlt
    obtain ⟨s, hs, hsL⟩ := exists_lt_of_csInf_lt ⟨_, hSne⟩ (show sInf S < (sInf S + y) / 2 by
      unfold Chapter08.limSupSet at hlt; linarith)
    have hx : (sInf S + y) / 2 ∈ S := hSup s _ hs hsL.le
    apply (problem30_b A y).mp hy (y - (sInf S + y) / 2) (by unfold Chapter08.limSupSet at hlt; linarith)
    refine hx.subset fun z hz => ⟨hz.1, ?_⟩
    have := hz.2; rw [abs_lt] at this; linarith
  · set L := sSup T
    rw [problem30_b]
    show ∀ ε > 0, {a | a ∈ A ∧ |L - a| < ε}.Infinite
    intro ε hε
    have h1 : L + ε / 2 ∉ T := fun h => by
      have := le_csSup hTb h; simp only [L] at this; linarith
    obtain ⟨s, hs, hsL⟩ := exists_lt_of_lt_csSup ⟨_, hTne⟩ (show L - ε / 2 < L by linarith)
    have h2 : L - ε / 2 ∈ T := hTdown s _ hs hsL.le
    intro hfin
    apply h1
    refine (hfin.union h2).subset fun y hy => ?_
    by_cases hy' : L - ε / 2 < y
    · left; refine ⟨hy.1, ?_⟩
      rw [abs_lt]; constructor <;> linarith [hy.2]
    · right; exact ⟨hy.1, not_lt.mp hy'⟩
  · by_contra hlt
    push_neg at hlt
    obtain ⟨s, hs, hsL⟩ := exists_lt_of_lt_csSup ⟨_, hTne⟩ (show (sSup T + y) / 2 < sSup T by
      unfold Chapter08.limInfSet at hlt; linarith)
    have hx : (sSup T + y) / 2 ∈ T := hTdown s _ hs hsL.le
    apply (problem30_b A y).mp hy ((sSup T + y) / 2 - y) (by unfold Chapter08.limInfSet at hlt; linarith)
    refine hx.subset fun z hz => ⟨hz.1, ?_⟩
    have := hz.2; rw [abs_lt] at this; linarith

/-- **Problem 30(d).** (Bolzano–Weierstrass for sets, from the sequence form.) An infinite subset
of `[a, b]` has a limit point in `[a, b]`. -/
theorem problem30_d {A : Set ℝ} {a b : ℝ} (hsub : A ⊆ Icc a b) (hA : A.Infinite) :
    ∃ x ∈ Icc a b, IsLimitPoint A x := by
  set e := hA.natEmbedding A
  set u : ℕ → ℝ := fun n => (e n : ℝ)
  have hinj : Function.Injective u := fun m n h => e.injective (Subtype.ext h)
  have hmem : ∀ n, u n ∈ Icc a b := fun n => hsub (e n).2
  have hbdd : ∃ M, ∀ n, |u n| ≤ M := ⟨|a| + |b|, fun n => by
    obtain ⟨h1, h2⟩ := hmem n
    rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]⟩
  obtain ⟨φ, hφ, x, hx⟩ := bolzano_weierstrass hbdd
  have hxI : x ∈ Icc a b :=
    ⟨seqLim_ge_of_ge hx fun n => (hmem _).1, seqLim_le_of_le hx fun n => (hmem _).2⟩
  refine ⟨x, hxI, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ε hε
  have h1 : |u (φ (N + 1)) - x| < ε := hN (N + 1) (by omega)
  have h2 : |u (φ (N + 2)) - x| < ε := hN (N + 2) (by omega)
  have hne : u (φ (N + 1)) ≠ u (φ (N + 2)) := fun h => by
    have := hφ.injective (hinj h); omega
  by_cases hx1 : x = u (φ (N + 1))
  · exact ⟨u (φ (N + 2)), (e _).2, by rw [abs_sub_comm]; exact h2, fun h => hne (hx1 ▸ h)⟩
  · exact ⟨u (φ (N + 1)), (e _).2, by rw [abs_sub_comm]; exact h1, hx1⟩

open Classical in
/-- Bisection: keep a half of the current interval containing infinitely many points of `A`. -/
noncomputable def bisect (A : Set ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    let p := bisect A a b n
    if (A ∩ Icc p.1 ((p.1 + p.2) / 2)).Infinite then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)

open Classical in
theorem bisect_step {A : Set ℝ} {a b : ℝ} (n : ℕ)
    (hle : (bisect A a b n).1 ≤ (bisect A a b n).2)
    (hinf : (A ∩ Icc (bisect A a b n).1 (bisect A a b n).2).Infinite) :
    (A ∩ Icc (bisect A a b (n + 1)).1 (bisect A a b (n + 1)).2).Infinite ∧
      (bisect A a b (n + 1)).2 - (bisect A a b (n + 1)).1 = ((bisect A a b n).2 - (bisect A a b n).1) / 2 ∧
      (bisect A a b n).1 ≤ (bisect A a b (n + 1)).1 ∧ (bisect A a b (n + 1)).2 ≤ (bisect A a b n).2 ∧
      (bisect A a b (n + 1)).1 ≤ (bisect A a b (n + 1)).2 := by
  set p := bisect A a b n
  have hsplit : A ∩ Icc p.1 p.2 ⊆ (A ∩ Icc p.1 ((p.1 + p.2) / 2)) ∪ (A ∩ Icc ((p.1 + p.2) / 2) p.2) := by
    rintro y ⟨hyA, hy⟩
    rcases le_total y ((p.1 + p.2) / 2) with h | h
    · exact Or.inl ⟨hyA, hy.1, h⟩
    · exact Or.inr ⟨hyA, h, hy.2⟩
  have hq : bisect A a b (n + 1) = if (A ∩ Icc p.1 ((p.1 + p.2) / 2)).Infinite then
      (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2) := rfl
  rw [hq]
  split_ifs with h
  · exact ⟨h, by simp only; ring, by simp only; exact le_rfl, by simp only; linarith, by simp only; linarith⟩
  · exact ⟨fun hf => hinf ((Set.not_infinite.mp h |>.union hf).subset hsplit), by simp only; ring,
      by simp only; linarith, by simp only; exact le_rfl, by simp only; linarith⟩

theorem bisect_props {A : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hA : (A ∩ Icc a b).Infinite) (n : ℕ) :
    (A ∩ Icc (bisect A a b n).1 (bisect A a b n).2).Infinite ∧
      (bisect A a b n).2 - (bisect A a b n).1 = (b - a) / 2 ^ n ∧
      (bisect A a b n).1 ≤ (bisect A a b (n + 1)).1 ∧ (bisect A a b (n + 1)).2 ≤ (bisect A a b n).2 ∧
      (bisect A a b n).1 ≤ (bisect A a b n).2 := by
  have base : ∀ n, (A ∩ Icc (bisect A a b n).1 (bisect A a b n).2).Infinite ∧
      (bisect A a b n).2 - (bisect A a b n).1 = (b - a) / 2 ^ n ∧ (bisect A a b n).1 ≤ (bisect A a b n).2 := by
    intro n; induction n with
    | zero => exact ⟨hA, by simp [bisect], hab⟩
    | succ n ih =>
      obtain ⟨s1, s2, -, -, s5⟩ := bisect_step n ih.2.2 ih.1
      refine ⟨s1, ?_, s5⟩
      rw [s2, ih.2.1, pow_succ]; field_simp
  obtain ⟨h1, h2, h3⟩ := base n
  obtain ⟨-, -, s3, s4, -⟩ := bisect_step n h3 h1
  exact ⟨h1, h2, s3, s4, h3⟩

/-- **Problem 30(e).** (Bolzano–Weierstrass for sets, via the Nested Interval Theorem and
bisection.) An infinite subset of `[a, b]` has a limit point in `[a, b]`. -/
theorem problem30_e {A : Set ℝ} {a b : ℝ} (hsub : A ⊆ Icc a b) (hA : A.Infinite) :
    ∃ x ∈ Icc a b, IsLimitPoint A x := by
  obtain ⟨y, hy⟩ := hA.nonempty
  have hab : a ≤ b := (hsub hy).1.trans (hsub hy).2
  have hA' : (A ∩ Icc a b).Infinite := by rwa [Set.inter_eq_left.mpr hsub]
  have hP := bisect_props hab hA'
  obtain ⟨x, hx⟩ := Chapter08.problem14_a (a := fun n => (bisect A a b n).1) (b := fun n => (bisect A a b n).2)
    (fun n => (hP n).2.2.2.2) (fun n => (hP n).2.2.1) (fun n => (hP n).2.2.2.1)
  refine ⟨x, ⟨(hx 0).1, (hx 0).2⟩, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (b - a) / 2 ^ n < ε := by
    obtain ⟨n, hn⟩ := lim_pow_small (a := 1 / 2) (by norm_num [abs_of_pos]) (ε / (b - a + 1)) (by
      have : 0 < b - a + 1 := by linarith
      positivity)
    refine ⟨n + 1, ?_⟩
    have : |(1 / 2 : ℝ) ^ (n + 1) - 0| < ε / (b - a + 1) := hn (n + 1) (by omega)
    rw [sub_zero, abs_of_pos (by positivity), div_pow, one_pow, lt_div_iff₀ (by linarith)] at this
    rw [div_lt_iff₀ (by positivity)]
    have h2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have : 1 / 2 ^ (n + 1) * (b - a + 1) * 2 ^ (n + 1) = b - a + 1 := by field_simp
    nlinarith
  obtain ⟨z, ⟨hzA, hz⟩, hzx⟩ := ((hP n).1.diff (Set.finite_singleton x)).nonempty
  refine ⟨z, hzA, ?_, fun h => hzx (by rw [h]; rfl)⟩
  have hlen := (hP n).2.1
  rw [abs_lt]; constructor <;> linarith [(hx n).1, (hx n).2, hz.1, hz.2]

/-! ## Problem 31: two theorems of Chapter 8 from Bolzano–Weierstrass -/

/-- **Problem 31(a).** A function continuous on `[a, b]` is bounded above there (proved with the
Bolzano–Weierstrass Theorem). -/
theorem problem31_a {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Chapter07.ContinuousOnIcc f a b) :
    ∃ M, ∀ x ∈ Icc a b, f x ≤ M := by
  by_contra h
  push_neg at h
  choose xs hxs hfx using fun n : ℕ => h n
  have hbdd : ∃ M, ∀ n, |xs n| ≤ M := ⟨|a| + |b|, fun n => by
    obtain ⟨h1, h2⟩ := hxs n
    rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]⟩
  obtain ⟨φ, hφ, c, hc⟩ := bolzano_weierstrass hbdd
  have hcI : c ∈ Icc a b := ⟨seqLim_ge_of_ge hc fun n => (hxs _).1, seqLim_le_of_le hc fun n => (hxs _).2⟩
  obtain ⟨K, hK⟩ := seqLim_bdd (seqLim_comp_cont (hf c hcI) hc)
  obtain ⟨n, hn⟩ := exists_nat_gt K
  have h1 : |f (xs (φ n))| ≤ K := hK n
  have h2 := hfx (φ n)
  have h3 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  linarith [le_abs_self (f (xs (φ n)))]

/-- **Problem 31(b).** A function continuous on `[a, b]` is uniformly continuous there (proved
with the Bolzano–Weierstrass Theorem). -/
theorem problem31_b {f : ℝ → ℝ} {a b : ℝ} (hf : Chapter07.ContinuousOnIcc f a b) :
    Chapter08.UniformlyContinuousOn' f (Icc a b) := by
  by_contra h
  unfold Chapter08.UniformlyContinuousOn' at h
  push_neg at h
  obtain ⟨ε, hε, hbad⟩ := h
  choose xs hxs ys hys hxy hfxy using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
  have hbdd : ∃ M, ∀ n, |xs n| ≤ M := ⟨|a| + |b|, fun n => by
    obtain ⟨h1, h2⟩ := hxs n
    rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]⟩
  obtain ⟨φ, hφ, c, hc⟩ := bolzano_weierstrass hbdd
  have hcI : c ∈ Icc a b := ⟨seqLim_ge_of_ge hc fun n => (hxs _).1, seqLim_le_of_le hc fun n => (hxs _).2⟩
  have hsmall : SeqLim (fun n => ys (φ n) - xs (φ n)) 0 := by
    have h0 : SeqLim (fun n => 1 / ((n : ℝ) + 1)) 0 := by
      have := (seqLim_shift 1).mpr lim_inv_nat
      exact seqLim_congr 0 (fun n _ => by simp) this
    refine seqLim_zero_of_abs_le 0 (fun n _ => ?_) h0
    rw [abs_sub_comm]
    refine (hxy (φ n)).le.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    linarith
  have hyc : SeqLim (fun n => ys (φ n)) c := by
    have := seqLim_add hsmall hc
    simp only [zero_add] at this
    exact seqLim_congr 0 (fun n _ => by simp) this
  have h1 := seqLim_comp_cont (hf c hcI) hc
  have h2 := seqLim_comp_cont (hf c hcI) hyc
  have hd := seqLim_sub h1 h2
  rw [sub_self] at hd
  obtain ⟨N, hN⟩ := hd ε hε
  have := hN (N + 1) (by omega)
  have := hfxy (φ (N + 1))
  simp only [Function.comp, sub_zero] at *
  linarith

/-! ## Problem 32: uniformly distributed sequences -/

open Classical in
/-- `N(n; a, b)`: the number of `j ≤ n` with `aⱼ ∈ [a, b]` (the first `n` terms). -/
noncomputable def countIn (u : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => a ≤ u j ∧ u j ≤ b)).card

/-- `{aₙ}` is **uniformly distributed** in `[0, 1]`. -/
def UniformlyDistributed (u : ℕ → ℝ) : Prop :=
  (∀ n, u n ∈ Icc (0 : ℝ) 1) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → SeqLim (fun n => (countIn u a b n : ℝ) / n) (b - a)

open Classical in
theorem countIn_eq (u : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    (countIn u a b n : ℝ) = ∑ j ∈ Finset.range n, (if a ≤ u j ∧ u j ≤ b then (1 : ℝ) else 0) := by
  unfold countIn; rw [Finset.card_filter]; push_cast; rfl

theorem tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by simp only [tri]; ring

theorem tri_cast (m : ℕ) : (tri m : ℝ) = m * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp [tri]
  | succ m ih => rw [tri_succ]; push_cast; rw [ih]; ring

theorem tri_strictMono : StrictMono tri := strictMono_nat_of_lt_succ fun m => by rw [tri_succ]; omega

/-- A nonnegative weight whose "block sums" over the triangular blocks are within `1` of
`t · (block length)` has average `t`. -/
theorem avg_of_blocks {w : ℕ → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw : ∀ j, 0 ≤ w j)
    (hB : ∀ m, |∑ i ∈ Finset.range (m + 1), w (tri m + i) - t * (m + 1)| ≤ 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, w j) / n) t := by
  set C : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, w j
  have hCmono : Monotone C := monotone_nat_of_le_succ fun n => by
    simp only [C, Finset.sum_range_succ]; linarith [hw n]
  have hCtri : ∀ m, |C (tri m) - t * tri m| ≤ m := by
    intro m; induction m with
    | zero => simp [C, tri]
    | succ m ih =>
      have e : C (tri (m + 1)) = C (tri m) + ∑ i ∈ Finset.range (m + 1), w (tri m + i) := by
        simp only [C]; rw [tri_succ, Finset.sum_range_add]
      rw [e, tri_succ]
      have := hB m
      push_cast
      calc |C (tri m) + ∑ i ∈ Finset.range (m + 1), w (tri m + i) - t * ((tri m : ℝ) + ((m : ℝ) + 1))|
          = |(C (tri m) - t * tri m) + (∑ i ∈ Finset.range (m + 1), w (tri m + i) - t * ((m : ℝ) + 1))| := by
            ring_nf
        _ ≤ |C (tri m) - t * tri m| + |∑ i ∈ Finset.range (m + 1), w (tri m + i) - t * ((m : ℝ) + 1)| :=
            abs_add_le _ _
        _ ≤ m + 1 := by linarith
  -- for `n = T(m) + i`, `|C n - t n| ≤ 2(m + 1)`
  have hCn : ∀ n, |C n - t * n| ≤ 2 * ((triDec n).1 + 1) := by
    intro n
    obtain ⟨hi, hn⟩ := triDec_spec n
    set m := (triDec n).1
    set i := (triDec n).2
    have h1 : C (tri m) ≤ C n := hCmono (by omega)
    have h2 : C n ≤ C (tri (m + 1)) := hCmono (by rw [tri_succ]; omega)
    have e1 := hCtri m
    have e2 := hCtri (m + 1)
    have hn' : (n : ℝ) = tri m + i := by rw [hn]; push_cast; ring
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
    have htm : ((tri (m + 1) : ℕ) : ℝ) = tri m + m + 1 := by rw [tri_succ]; push_cast; ring
    rw [htm] at e2
    rw [abs_le] at e1 e2 ⊢
    push_cast at e2
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    constructor <;> nlinarith
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  refine ⟨tri (M + 1), fun n hn => ?_⟩
  obtain ⟨hi, hnm⟩ := triDec_spec n
  set m := (triDec n).1
  have hMm : M < m := by
    by_contra h; push_neg at h
    have : n < tri (m + 1) := by rw [tri_succ]; omega
    have := tri_strictMono.monotone (show m + 1 ≤ M + 1 by omega)
    omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn_ge : (m : ℝ) * (m + 1) / 2 ≤ n := by rw [← tri_cast]; exact_mod_cast (show tri m ≤ n by omega)
  have hbd := hCn n
  show |C n / n - t| < ε
  rw [show C n / n - t = (C n - t * n) / n by field_simp, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have hMε : 8 < ε * M := by rw [div_lt_iff₀ hε] at hM; linarith
  have hMm' : (M : ℝ) < m := by exact_mod_cast hMm
  -- `2(m+1) ≤ 4 n / m < ε n`
  have : 2 * ((m : ℝ) + 1) * m ≤ 4 * n := by nlinarith
  nlinarith

/-- `∑_{i<K} [i + 1 ≤ T] = min ⌊T⌋ K`. -/
theorem sum_le_floor {T : ℝ} (hT : 0 ≤ T) (K : ℕ) :
    ∑ i ∈ Finset.range K, (if ((i : ℝ) + 1) ≤ T then (1 : ℝ) else 0) = (min ⌊T⌋₊ K : ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hiff : ((K : ℝ) + 1 ≤ T) ↔ K + 1 ≤ ⌊T⌋₊ := by
      rw [Nat.le_floor_iff hT]; push_cast; rfl
    by_cases h : (K : ℝ) + 1 ≤ T
    · rw [if_pos h]
      have := hiff.mp h
      rw [show min ⌊T⌋₊ (K + 1) = min ⌊T⌋₊ K + 1 by omega]; push_cast; ring
    · rw [if_neg h]
      have := mt hiff.mpr h
      rw [show min ⌊T⌋₊ (K + 1) = min ⌊T⌋₊ K by omega]; ring

/-- `∑_{i<K} [i + 1 < T] = min (⌈T⌉ - 1) K`. -/
theorem sum_lt_ceil (T : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (if ((i : ℝ) + 1) < T then (1 : ℝ) else 0) = (min (⌈T⌉₊ - 1) K : ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hiff : ((K : ℝ) + 1 < T) ↔ K + 1 < ⌈T⌉₊ := by
      rw [Nat.lt_ceil]; push_cast; rfl
    by_cases h : (K : ℝ) + 1 < T
    · rw [if_pos h]
      have := hiff.mp h
      rw [show min (⌈T⌉₊ - 1) (K + 1) = min (⌈T⌉₊ - 1) K + 1 by omega]; push_cast; ring
    · rw [if_neg h]
      have := mt hiff.mpr h
      rw [show min (⌈T⌉₊ - 1) (K + 1) = min (⌈T⌉₊ - 1) K by omega]; ring

theorem floor_min_bounds {T : ℝ} (hT : 0 ≤ T) {K : ℕ} (hTK : T ≤ K + 1) :
    T - 1 ≤ ((min ⌊T⌋₊ K : ℕ) : ℝ) ∧ ((min ⌊T⌋₊ K : ℕ) : ℝ) ≤ T := by
  have h1 : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT
  have h2 : T < ⌊T⌋₊ + 1 := Nat.lt_floor_add_one T
  rcases le_total ⌊T⌋₊ K with h | h
  · rw [min_eq_left h]; constructor <;> linarith
  · rw [min_eq_right h]
    have : (K : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast h
    constructor <;> linarith

theorem ceil_min_bounds {T : ℝ} (hT : 0 ≤ T) {K : ℕ} (hTK : T ≤ K + 1) :
    T - 1 ≤ ((min (⌈T⌉₊ - 1) K : ℕ) : ℝ) ∧ ((min (⌈T⌉₊ - 1) K : ℕ) : ℝ) ≤ T := by
  have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have h2 : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one hT
  rcases Nat.eq_zero_or_pos ⌈T⌉₊ with h0 | h0
  · have hmin : min (⌈T⌉₊ - 1) K = 0 := by omega
    rw [hmin]; rw [h0] at h1; push_cast at h1 ⊢; constructor <;> linarith
  · have hc : ((⌈T⌉₊ - 1 : ℕ) : ℝ) = ⌈T⌉₊ - 1 := by rw [Nat.cast_sub h0]; simp
    rcases le_total (⌈T⌉₊ - 1) K with h | h
    · rw [min_eq_left h, hc]; constructor <;> linarith
    · rw [min_eq_right h]
      have : (K : ℝ) ≤ ((⌈T⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast h
      rw [hc] at this
      constructor <;> linarith

theorem seqD_block (m i : ℕ) (hi : i ≤ m) : seqD (tri m + i) = ((i : ℝ) + 1) / ((m : ℝ) + 2) := by
  unfold seqD; rw [triDec_tri m i hi]

open Classical in
/-- The proportion of the first `n` terms of `1/2, 1/3, 2/3, …` that are `≤ t` (or `< t`) tends
to `t`, for `0 ≤ t ≤ 1`. -/
theorem seqD_cum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, (if seqD j ≤ t then (1 : ℝ) else 0)) / n) t ∧
    SeqLim (fun n => (∑ j ∈ Finset.range n, (if seqD j < t then (1 : ℝ) else 0)) / n) t := by
  have hblock : ∀ m : ℕ, ∀ i ∈ Finset.range (m + 1),
      (seqD (tri m + i) ≤ t ↔ ((i : ℝ) + 1) ≤ t * ((m : ℝ) + 2)) ∧
      (seqD (tri m + i) < t ↔ ((i : ℝ) + 1) < t * ((m : ℝ) + 2)) := by
    intro m i hi
    have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
    rw [seqD_block m i hi', div_le_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hT0 : ∀ m : ℕ, 0 ≤ t * ((m : ℝ) + 2) := fun m => by positivity
  have hTK : ∀ m : ℕ, t * ((m : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ) + 1 := fun m => by
    push_cast; nlinarith
  constructor
  · refine avg_of_blocks ht0 ht1 (fun j => by split_ifs <;> norm_num) fun m => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [if_congr (hblock m i hi).1 rfl rfl],
      sum_le_floor (hT0 m)]
    have := floor_min_bounds (hT0 m) (hTK m)
    rw [abs_le]; constructor <;> nlinarith
  · refine avg_of_blocks ht0 ht1 (fun j => by split_ifs <;> norm_num) fun m => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [if_congr (hblock m i hi).2 rfl rfl], sum_lt_ceil]
    have := ceil_min_bounds (hT0 m) (hTK m)
    rw [abs_le]; constructor <;> nlinarith

/-- **Problem 32(a).** For the sequence `1/2, 1/3, 2/3, 1/4, 2/4, 3/4, …` and
`0 ≤ a < b ≤ 1`, `N(n; a, b)/n → b - a`; i.e. the sequence is uniformly distributed. -/
theorem problem32_a : UniformlyDistributed seqD := by
  classical
  refine ⟨fun n => ⟨(seqD_pos n).le, (seqD_lt_one n).le⟩, fun a b ha hab hb => ?_⟩
  have h1 := (seqD_cum (t := b) (by linarith) hb).1
  have h2 := (seqD_cum (t := a) ha (by linarith)).2
  have := seqLim_sub h1 h2
  refine seqLim_congr 0 (fun n _ => ?_) this
  show (∑ j ∈ Finset.range n, (if seqD j ≤ b then (1 : ℝ) else 0)) / n -
      (∑ j ∈ Finset.range n, (if seqD j < a then (1 : ℝ) else 0)) / n = (countIn seqD a b n : ℝ) / n
  rw [countIn_eq, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : seqD j ≤ b <;> by_cases h2 : seqD j < a
  · rw [if_pos h1, if_pos h2, if_neg (by intro h; linarith [h.1])]; ring
  · rw [if_pos h1, if_neg h2, if_pos ⟨not_lt.mp h2, h1⟩]; ring
  · exact absurd (h2.le.trans hab.le) h1
  · rw [if_neg h1, if_neg h2, if_neg (by intro h; exact h1 h.2)]; ring

/-- The examples in the text: `N(2; 1/3, 2/3) = 2` and `N(4; 1/3, 2/3) = 3`. -/
theorem problem32_a_examples : countIn seqD (1 / 3) (2 / 3) 2 = 2 ∧ countIn seqD (1 / 3) (2 / 3) 4 = 3 := by
  have e0 : seqD 0 = 1 / 2 := by norm_num [seqD, triDec]
  have e1 : seqD 1 = 1 / 3 := by norm_num [seqD, triDec]
  have e2 : seqD 2 = 2 / 3 := by norm_num [seqD, triDec]
  have e3 : seqD 3 = 1 / 4 := by norm_num [seqD, triDec]
  constructor
  · have : (countIn seqD (1 / 3) (2 / 3) 2 : ℝ) = 2 := by
      rw [countIn_eq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1]; norm_num
    exact_mod_cast this
  · have : (countIn seqD (1 / 3) (2 / 3) 4 : ℝ) = 3 := by
      rw [countIn_eq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3]; norm_num
    exact_mod_cast this

section UD
variable {u : ℕ → ℝ} (hu : UniformlyDistributed u)
include hu

open Classical in
/-- For a uniformly distributed sequence, the proportion of terms equal to a given `p` tends
to `0`. -/
theorem ud_point {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) / n) 0 := by
  intro ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  -- an interval `[a, b] ⊆ [0, 1]` of length `δ` containing `p`
  obtain ⟨a, b, ha, hab, hb, hpab, hlen⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p ∈ Icc a b ∧ b - a = δ := by
    by_cases h : p + δ ≤ 1
    · exact ⟨p, p + δ, hp.1, by linarith, h, ⟨le_rfl, by linarith⟩, by ring⟩
    · push_neg at h
      exact ⟨p - δ, p, by linarith, by linarith, hp.2, ⟨by linarith, le_rfl⟩, by ring⟩
  obtain ⟨N, hN⟩ := hu.2 a b ha hab hb (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [abs_lt] at h1
  have hle : ∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0) ≤ countIn u a b n := by
    rw [countIn_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1 ▸ hpab.1, h1 ▸ hpab.2⟩ h2
    · norm_num
    · exact le_rfl
  have hnn : 0 ≤ ∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [sub_zero, abs_of_nonneg (by positivity)]
  have : (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) / n ≤ (countIn u a b n : ℝ) / n :=
    div_le_div_of_nonneg_right hle hn0.le
  linarith

open Classical in
/-- The proportion of terms in an open interval `(x, y) ⊆ [0, 1]` tends to `y - x`. -/
theorem ud_open {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, (if x < u j ∧ u j < y then (1 : ℝ) else 0)) / n) (y - x) := by
  have h1 := hu.2 x y hx hxy hy
  have h2 := ud_point hu (p := x) ⟨hx, by linarith⟩
  have h3 := ud_point hu (p := y) ⟨by linarith, hy⟩
  have := seqLim_sub (seqLim_sub h1 h2) h3
  rw [sub_zero, sub_zero] at this
  refine seqLim_congr 0 (fun n _ => ?_) this
  show (countIn u x y n : ℝ) / n - (∑ j ∈ Finset.range n, (if u j = x then (1 : ℝ) else 0)) / n -
      (∑ j ∈ Finset.range n, (if u j = y then (1 : ℝ) else 0)) / n = _
  rw [countIn_eq, ← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hx' : u j = x
  · rw [if_pos ⟨hx'.symm.le, by linarith⟩, if_pos hx', if_neg (by linarith), if_neg (by intro h; linarith [h.1])]
    ring
  · by_cases hy' : u j = y
    · rw [if_pos ⟨by linarith, hy'.le⟩, if_neg hx', if_pos hy', if_neg (by intro h; linarith [h.2])]
      ring
    · rw [if_neg hx', if_neg hy']
      by_cases h : x ≤ u j ∧ u j ≤ y
      · rw [if_pos h, if_pos ⟨lt_of_le_of_ne h.1 (Ne.symm hx'), lt_of_le_of_ne h.2 hy'⟩]; ring
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.le, h'.2.le⟩)]; ring

end UD

/-- `u` lies between two points of the list `l`. -/
def inSpan (l : List ℝ) (v : ℝ) : Prop := ∃ y ∈ l, ∃ z ∈ l, y ≤ v ∧ v ≤ z

theorem inSpan_ge {y : ℝ} {r : List ℝ} (hs : (y :: r).Pairwise (· < ·)) {v : ℝ} (h : inSpan (y :: r) v) :
    y ≤ v := by
  obtain ⟨a, ha, -, -, hav, -⟩ := h
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hav
  · exact (List.rel_of_pairwise_cons hs ha).le.trans hav

theorem inSpan_cons_cons {x y : ℝ} {r : List ℝ} (hs : (x :: y :: r).Pairwise (· < ·)) (v : ℝ) :
    inSpan (x :: y :: r) v ↔ v = x ∨ (x < v ∧ v < y) ∨ inSpan (y :: r) v := by
  have hxy : x < y := List.rel_of_pairwise_cons hs (by simp)
  have hx_all : ∀ z ∈ y :: r, x < z := fun z hz => List.rel_of_pairwise_cons hs hz
  constructor
  · rintro ⟨a, ha, b, hb, hav, hvb⟩
    by_cases hvx : v = x
    · exact Or.inl hvx
    right
    by_cases hvy : v < y
    · left
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨lt_of_le_of_ne hav (Ne.symm hvx), hvy⟩
      · exfalso
        have : y ≤ a := by
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact le_rfl
          · exact (List.rel_of_pairwise_cons hs.of_cons ha'').le
        linarith
    · right
      push_neg at hvy
      refine ⟨y, by simp, b, ?_, hvy, hvb⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · linarith
      · exact hb'
  · rintro (rfl | ⟨h1, h2⟩ | ⟨a, ha, b, hb, hav, hvb⟩)
    · exact ⟨v, by simp, v, by simp, le_rfl, le_rfl⟩
    · exact ⟨x, by simp, y, by simp, h1.le, h2.le⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hav, hvb⟩

open Classical in
/-- The averages of a step function (weighted by "between the first and last points of `l`")
over a uniformly distributed sequence tend to `∑ cᵢ (tᵢ - tᵢ₋₁)`. -/
theorem step_avg {u : ℕ → ℝ} (hu : UniformlyDistributed u) {s : ℝ → ℝ} :
    ∀ l : List ℝ, l ≠ [] → l.Pairwise (· < ·) → (∀ z ∈ l, z ∈ Icc (0 : ℝ) 1) →
      (∀ x y, [x, y] <:+: l → ∃ c, ∀ z ∈ Ioo x y, s z = c) →
      SeqLim (fun n => (∑ j ∈ Finset.range n, (if inSpan l (u j) then s (u j) else 0)) / n)
        (Chapter13.chainSum (fun x y => s ((x + y) / 2) * (y - x)) l) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x t ih =>
    intro _ hs hmem hstep
    rcases t with _ | ⟨y, r⟩
    · -- a single point
      have hpt := ud_point hu (p := x) (hmem x (by simp))
      have := seqLim_mul (seqLim_const (s x)) hpt
      rw [mul_zero] at this
      refine seqLim_congr 0 (fun n _ => ?_) this
      show s x * ((∑ j ∈ Finset.range n, (if u j = x then (1 : ℝ) else 0)) / n) = _
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : inSpan [x] (u j) ↔ u j = x := by
        constructor
        · rintro ⟨a, ha, b, hb, h1, h2⟩
          simp only [List.mem_singleton] at ha hb; subst ha; subst hb; linarith
        · intro h; exact ⟨x, by simp, x, by simp, h.symm.le, h.le⟩
      by_cases h : u j = x
      · rw [if_pos h, if_pos (hiff.mpr h), h]; ring
      · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]; ring
    · have hxy : x < y := List.rel_of_pairwise_cons hs (by simp)
      have hsub : ∀ a b, [a, b] <:+: y :: r → [a, b] <:+: x :: y :: r :=
        fun a b h => h.trans (List.suffix_cons x _).isInfix
      have ih' := ih (by simp) hs.of_cons (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
        (fun a b h => hstep a b (hsub a b h))
      obtain ⟨c, hc⟩ := hstep x y (List.infix_append [] [x, y] r)
      have hmid : s ((x + y) / 2) = c := hc _ ⟨by linarith, by linarith⟩
      have hx01 := hmem x (by simp)
      have hy01 := hmem y (by simp)
      have hpt := ud_point hu (p := x) hx01
      have hop := ud_open hu hx01.1 hxy hy01.2
      have hlim := seqLim_add (seqLim_add (seqLim_mul (seqLim_const (s x)) hpt)
        (seqLim_mul (seqLim_const c) hop)) ih'
      rw [Chapter13.chainSum_cons_cons, hmid]
      rw [show s x * 0 + c * (y - x) + Chapter13.chainSum (fun x y => s ((x + y) / 2) * (y - x)) (y :: r) =
        c * (y - x) + Chapter13.chainSum (fun x y => s ((x + y) / 2) * (y - x)) (y :: r) by ring] at hlim
      refine seqLim_congr 0 (fun n _ => ?_) hlim
      rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      set v := u j
      have hiff := inSpan_cons_cons hs v
      have hge : inSpan (y :: r) v → y ≤ v := inSpan_ge hs.of_cons
      by_cases h1 : v = x
      · have hn2 : ¬ (x < v ∧ v < y) := fun h => by linarith [h.1]
        have hn3 : ¬ inSpan (y :: r) v := fun h => by linarith [hge h]
        rw [if_pos h1, if_neg hn2, if_neg hn3, if_pos (hiff.mpr (Or.inl h1)), h1]; ring
      · by_cases h2 : x < v ∧ v < y
        · have hn3 : ¬ inSpan (y :: r) v := fun h => by linarith [hge h, h2.2]
          rw [if_neg h1, if_pos h2, if_neg hn3, if_pos (hiff.mpr (Or.inr (Or.inl h2))), hc v h2]; ring
        · by_cases h3 : inSpan (y :: r) v
          · rw [if_neg h1, if_neg h2, if_pos h3, if_pos (hiff.mpr (Or.inr (Or.inr h3)))]; ring
          · rw [if_neg h1, if_neg h2, if_neg h3,
              if_neg (fun h => by rcases hiff.mp h with h | h | h <;> contradiction)]; ring

/-- **Problem 32(b).** If `s` is a step function on `[0, 1]` and `{aₙ}` is uniformly distributed
in `[0, 1]`, then `∫₀¹ s = lim (s(a₁) + ⋯ + s(aₙ))/n`. -/
theorem problem32_b {u : ℕ → ℝ} (hu : UniformlyDistributed u) {s : ℝ → ℝ} (hs : Chapter13.IsStep s 0 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, s (u j)) / n) (Chapter13.integral s 0 1) := by
  classical
  obtain ⟨P, hP, hstep⟩ := hs
  rw [(Chapter13.step_integral zero_lt_one hP hstep).2]
  have h0 : (0 : ℝ) ∈ Chapter13.pts P := Chapter13.mem_pts.mpr hP.left
  have h1 : (1 : ℝ) ∈ Chapter13.pts P := Chapter13.mem_pts.mpr hP.right
  have := step_avg hu (s := s) (Chapter13.pts P) (fun h => by rw [h] at h0; simp at h0)
    (Chapter13.pts_pairwise P) (fun z hz => Chapter13.pts_sub hP z hz)
    (fun x y hxy => by
      obtain ⟨hx, hy, hlt, hbetween⟩ := Chapter13.infix_props (Chapter13.pts_pairwise P) hxy
      exact hstep x y ⟨Chapter13.mem_pts.mp hx, Chapter13.mem_pts.mp hy, hlt,
        fun z hz => hbetween z (Chapter13.mem_pts.mpr hz)⟩)
  refine seqLim_congr 0 (fun n _ => ?_) this
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos ⟨0, h0, 1, h1, (hu.1 j).1, (hu.1 j).2⟩]

/-- **Problem 32(c).** If `f` is integrable on `[0, 1]` and `{aₙ}` is uniformly distributed in
`[0, 1]`, then `∫₀¹ f = lim (f(a₁) + ⋯ + f(aₙ))/n`. -/
theorem problem32_c {u : ℕ → ℝ} (hu : UniformlyDistributed u) {f : ℝ → ℝ}
    (hf : Chapter13.Integrable f 0 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, f (u j)) / n) (Chapter13.integral f 0 1) := by
  intro ε hε
  obtain ⟨⟨s₁, hs₁, hle₁, hint₁⟩, ⟨s₂, hs₂, hle₂, hint₂⟩⟩ :=
    Chapter13.problem26_a zero_lt_one hf (ε := ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := problem32_b hu hs₁ (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := problem32_b hu hs₂ (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e1 := hN₁ n (by omega)
  have e2 := hN₂ n (by omega)
  rw [abs_lt] at e1 e2 ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l1 : (∑ j ∈ Finset.range n, s₁ (u j)) / n ≤ (∑ j ∈ Finset.range n, f (u j)) / n :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hle₁ _ (hu.1 j)) hn0.le
  have l2 : (∑ j ∈ Finset.range n, f (u j)) / n ≤ (∑ j ∈ Finset.range n, s₂ (u j)) / n :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hle₂ _ (hu.1 j)) hn0.le
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-! ## Problem 33: functions whose limits exist everywhere -/

/-- `lim_{y→a} f(y) = L` for `f` considered on `[0, 1]` (one-sided at the end points). -/
def LimOn01 (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, 0 < |y - a| → |y - a| < δ → |f y - L| < ε

/-- `f` is continuous at `a` as a function on `[0, 1]`. -/
def ContOn01 (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, |y - a| < δ → |f y - f a| < ε

open Classical in
/-- The value `lim_{y→a} f(y)` (when it exists). -/
noncomputable def limAt (f : ℝ → ℝ) (a : ℝ) : ℝ := if h : ∃ L, LimOn01 f a L then h.choose else 0

theorem limAt_spec {f : ℝ → ℝ} {a : ℝ} (h : ∃ L, LimOn01 f a L) : LimOn01 f a (limAt f a) := by
  unfold limAt; rw [dif_pos h]; exact h.choose_spec

/-- Points of `[0, 1]` other than `a` arbitrarily close to `a`. -/
theorem exists_near {a r : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    ∃ y ∈ Icc (0 : ℝ) 1, 0 < |y - a| ∧ |y - a| < r := by
  set r' := min r 1 / 2
  have hr' : 0 < r' := by simp only [r']; positivity
  have hr'1 : r' ≤ 1 / 2 := by simp only [r']; linarith [min_le_right r 1]
  have hr'r : r' < r := by simp only [r']; linarith [min_le_left r 1]
  by_cases h : a ≤ 1 / 2
  · refine ⟨a + r', ⟨by linarith [ha.1], by linarith⟩, ?_, ?_⟩ <;>
      rw [show a + r' - a = r' by ring, abs_of_pos hr'] <;> linarith
  · refine ⟨a - r', ⟨by linarith, by linarith [ha.2]⟩, ?_, ?_⟩ <;>
      rw [show a - r' - a = -r' by ring, abs_neg, abs_of_pos hr'] <;> linarith

/-- **Problem 33(a).** If `lim_{y→a} f(y)` exists for every `a ∈ [0, 1]`, then for each `ε > 0`
there are only finitely many `a ∈ [0, 1]` with `|lim_{y→a} f(y) - f(a)| > ε`. -/
theorem problem33_a {f : ℝ → ℝ} (hlim : ∀ a ∈ Icc (0 : ℝ) 1, ∃ L, LimOn01 f a L) {ε : ℝ} (hε : 0 < ε) :
    {a | a ∈ Icc (0 : ℝ) 1 ∧ ε < |limAt f a - f a|}.Finite := by
  by_contra hinf
  set S := {a | a ∈ Icc (0 : ℝ) 1 ∧ ε < |limAt f a - f a|}
  obtain ⟨x, hx, hxS⟩ := problem30_d (A := S) (a := 0) (b := 1) (fun a ha => ha.1) hinf
  set L := limAt f x
  obtain ⟨δ, hδ, hδL⟩ := limAt_spec (hlim x hx) (ε / 2) (by linarith)
  obtain ⟨a, ⟨haI, haS⟩, hax, hne⟩ := hxS (δ / 2) (by linarith)
  have hax0 : 0 < |a - x| := by rw [abs_sub_comm]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
  set g := limAt f a
  have hgL : |g - L| ≤ ε / 2 := by
    apply le_of_forall_pos_lt_add
    intro η hη
    obtain ⟨δ', hδ', hδ'g⟩ := limAt_spec (hlim a haI) η hη
    obtain ⟨y, hyI, hy0, hya⟩ := exists_near haI (lt_min hδ' (lt_min hax0 (half_pos hδ)))
    have hya1 := lt_of_lt_of_le hya (min_le_left _ _)
    have hya2 := lt_of_lt_of_le hya ((min_le_right _ _).trans (min_le_left _ _))
    have hya3 := lt_of_lt_of_le hya ((min_le_right _ _).trans (min_le_right _ _))
    have hyx : 0 < |y - x| := by
      rw [abs_pos, sub_ne_zero]; intro hyx; rw [hyx, abs_sub_comm] at hya2; exact lt_irrefl _ hya2
    have hyxδ : |y - x| < δ := by
      calc |y - x| = |(y - a) + (a - x)| := by ring_nf
        _ ≤ |y - a| + |a - x| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := by rw [abs_sub_comm a x]; linarith
        _ = δ := by ring
    have e1 := hδ'g y hyI hy0 hya1
    have e2 := hδL y hyI hyx hyxδ
    calc |g - L| = |(f y - L) - (f y - g)| := by ring_nf
      _ ≤ |f y - L| + |f y - g| := abs_sub _ _
      _ < ε / 2 + η := by linarith
  have hfa : |f a - L| < ε / 2 := hδL a haI hax0 (by rw [abs_sub_comm]; linarith)
  have : |g - f a| < ε := by
    calc |g - f a| = |(g - L) - (f a - L)| := by ring_nf
      _ ≤ |g - L| + |f a - L| := abs_sub _ _
      _ < ε := by linarith
  linarith

/-- **Problem 33(b).** Consequently the set of points of `[0, 1]` where `f` is discontinuous is
countable (Problem 21-5); in particular (answering Problem 6-16) a function whose limits exist
everywhere is continuous at some point, indeed at all but countably many points. -/
theorem problem33_b {f : ℝ → ℝ} (hlim : ∀ a ∈ Icc (0 : ℝ) 1, ∃ L, LimOn01 f a L) :
    {a | a ∈ Icc (0 : ℝ) 1 ∧ ¬ ContOn01 f a}.Countable ∧ ∃ a ∈ Icc (0 : ℝ) 1, ContOn01 f a := by
  have hsub : {a | a ∈ Icc (0 : ℝ) 1 ∧ ¬ ContOn01 f a} ⊆
      ⋃ k : ℕ, {a | a ∈ Icc (0 : ℝ) 1 ∧ 1 / ((k : ℝ) + 1) < |limAt f a - f a|} := by
    rintro a ⟨ha, hnc⟩
    have hne : limAt f a ≠ f a := by
      intro he
      apply hnc
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := limAt_spec (hlim a ha) ε hε
      refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
      rcases (abs_nonneg (y - a)).lt_or_eq with h0 | h0
      · rw [← he]; exact h y hy h0 hyδ
      · have : y = a := by
          have := h0.symm; rw [abs_eq_zero, sub_eq_zero] at this; exact this
        rw [this, sub_self, abs_zero]; exact hε
    have hpos : 0 < |limAt f a - f a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |limAt f a - f a|)
    refine mem_iUnion.mpr ⟨k, ha, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hk
    linarith
  have hcount : {a | a ∈ Icc (0 : ℝ) 1 ∧ ¬ ContOn01 f a}.Countable :=
    (Set.countable_iUnion (ι := ℕ) fun k =>
      (problem33_a hlim (ε := 1 / ((k : ℝ) + 1)) (by positivity)).countable).mono hsub
  refine ⟨hcount, ?_⟩
  by_contra h
  push_neg at h
  have : Icc (0 : ℝ) 1 ⊆ {a | a ∈ Icc (0 : ℝ) 1 ∧ ¬ ContOn01 f a} := fun a ha => ⟨ha, h a ha⟩
  have hI := hcount.mono this
  apply Cardinal.not_countable_real
  have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℤ, (fun x => x + (k : ℝ)) '' Icc 0 1 := fun r _ =>
    mem_iUnion.mpr ⟨⌊r⌋, Int.fract r, ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, by
      simp only [Int.fract]; ring⟩
  exact (Set.countable_iUnion fun k => hI.image _).mono hcov

end Chapter22
end Spivak
