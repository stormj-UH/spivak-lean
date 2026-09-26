/-
# Spivak, *Calculus*, Chapter 23: Infinite Series

**Indexing convention.**  As in Spivak, sequences are indexed from `1`: a sequence is a
function `a : ℕ → ℝ` whose `n`-th term is `a n` for `n ≥ 1`; the value `a 0` is never used.
The partial sums are `psum a n = sₙ = a₁ + ⋯ + aₙ = ∑_{i=1}^n aᵢ` (so `s₀ = 0`).
A series `∑_{n=k}^∞` starting at another index `k` is written as `∑_{m=1}^∞ a_{m+k-1}`
(e.g. `∑_{n=0}^∞ rⁿ` is `∑_{n=1}^∞ r^{n-1}` and `∑_{n=2}^∞ aₙ` is `∑_{m=1}^∞ a_{m+1}`).

* `IsSummable a` (Spivak: `{aₙ}` is summable) means that `{sₙ}` converges (`Converges`, Spivak's
  `SeqLim` from Chapter 22); `SumsTo a l` means `lim sₙ = l`, and `ssum a` is `∑_{n=1}^∞ aₙ`.
**Contents.** The definition of summability and of `∑ aₙ`; the sum rules; the Cauchy criterion;
the vanishing condition; the divergence of `∑ 1/n` (by Spivak's grouping); geometric series; the
boundedness criterion; **Theorem 1** (comparison test) with its examples; **Theorem 2** (limit
comparison) with its examples; **Theorem 3** (ratio test) with the examples `∑ 1/n!`, `∑ rⁿ/n!`,
`∑ n rⁿ` (and `lim n rⁿ = 0`, also proved directly); **Theorem 4** (integral test) and the
`p`-series; absolute convergence and **Theorem 5**; **Theorem 6** (Leibniz); the paradoxical
rearrangement of `1 - ½ + ⅓ - ⋯`; **Theorem 7** (Riemann's rearrangement theorem);
**Theorem 8** (rearrangements of absolutely convergent series); **Theorem 9** (products of absolutely
convergent series) and the Cauchy product; the Taylor series of `sin`, `cos`, `exp`, `arctan`,
`log (1 + x)`, their special values (`0 = π - π³/3! + ⋯`, `e = ∑ 1/n!`, `π/4 = 1 - ⅓ + ⅕ - ⋯`,
`log 2 = 1 - ½ + ⅓ - ⋯`), the divergence remarks, and the formal term-by-term differentiation.
-/
import SpivakCalculus.Chapter22

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter23

open Set Filter Topology Chapter05 Chapter22 Real

/-! ## Bridges to Mathlib's limits -/

/-- Spivak's sequence limit is Mathlib's `Tendsto … atTop (𝓝 l)`. -/
theorem seqLim_iff_tendsto {a : ℕ → ℝ} {l : ℝ} : SeqLim a l ↔ Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun n hn => by rw [Real.dist_eq]; exact hN n (by omega)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by have := hN n hn.le; rwa [Real.dist_eq] at this⟩

/-- Spivak's `lim_{x→∞} f(x) = l` is Mathlib's `Tendsto f atTop (𝓝 l)`. -/
theorem approachesAtTop_iff_tendsto {f : ℝ → ℝ} {l : ℝ} :
    ApproachesAtTop f l ↔ Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun x hx => by rw [Real.dist_eq]; exact hN x (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

theorem seqLimInf_iff_tendsto {a : ℕ → ℝ} : SeqLimInf a ↔ Tendsto a atTop atTop := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h M
    obtain ⟨N, hN⟩ := h M
    exact ⟨N + 1, fun n hn => (hN n (by omega)).le⟩
  · intro h M
    obtain ⟨N, hN⟩ := h (M + 1)
    exact ⟨N, fun n hn => by have := hN n hn.le; linarith⟩

theorem converges_iff {a : ℕ → ℝ} : Converges a ↔ ∃ l, Tendsto a atTop (𝓝 l) := by
  simp only [Converges, seqLim_iff_tendsto]

theorem seqLim_sub {a b : ℕ → ℝ} {l m : ℝ} (ha : SeqLim a l) (hb : SeqLim b m) :
    SeqLim (fun n => a n - b n) (l - m) := by
  rw [seqLim_iff_tendsto] at *; exact ha.sub hb

theorem seqLim_const_mul {a : ℕ → ℝ} {l : ℝ} (c : ℝ) (ha : SeqLim a l) :
    SeqLim (fun n => c * a n) (c * l) := by
  rw [seqLim_iff_tendsto] at *; exact ha.const_mul c

theorem seqLim_neg {a : ℕ → ℝ} {l : ℝ} (ha : SeqLim a l) : SeqLim (fun n => -a n) (-l) := by
  rw [seqLim_iff_tendsto] at *; exact ha.neg

/-- Shifting a sequence does not change its limit. -/
theorem seqLim_shift {a : ℕ → ℝ} {l : ℝ} (k : ℕ) : SeqLim (fun n => a (n + k)) l ↔ SeqLim a l := by
  simp only [seqLim_iff_tendsto]; exact tendsto_add_atTop_iff_nat k

theorem seqLim_le_of_le {a : ℕ → ℝ} {l c : ℝ} (ha : SeqLim a l) (h : ∀ n, a n ≤ c) : l ≤ c := by
  rw [seqLim_iff_tendsto] at ha; exact le_of_tendsto' ha h

theorem seqLim_ge_of_ge {a : ℕ → ℝ} {l c : ℝ} (ha : SeqLim a l) (h : ∀ n, c ≤ a n) : c ≤ l := by
  rw [seqLim_iff_tendsto] at ha; exact ge_of_tendsto' ha h

/-- If the even-indexed and the odd-indexed terms both tend to `l`, so does the sequence. -/
theorem seqLim_of_even_odd {a : ℕ → ℝ} {l : ℝ} (he : SeqLim (fun n => a (2 * n)) l)
    (ho : SeqLim (fun n => a (2 * n + 1)) l) : SeqLim a l := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := he ε hε
  obtain ⟨N₂, h₂⟩ := ho ε hε
  refine ⟨2 * N₁ + 2 * N₂ + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact h₁ k (by omega)
  · exact h₂ k (by omega)

/-! ## Partial sums and the definition -/

/-- The partial sums `sₙ = a₁ + ⋯ + aₙ`. -/
def psum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, a i

@[simp] theorem psum_zero (a : ℕ → ℝ) : psum a 0 = 0 := by simp [psum]

theorem psum_succ (a : ℕ → ℝ) (n : ℕ) : psum a (n + 1) = psum a n + a (n + 1) := by
  unfold psum; rw [Finset.sum_Icc_succ_top (by omega)]

@[simp] theorem psum_one (a : ℕ → ℝ) : psum a 1 = a 1 := by
  rw [psum_succ, psum_zero, zero_add]

theorem psum_eq_range (a : ℕ → ℝ) (n : ℕ) : psum a n = ∑ i ∈ Finset.range n, a (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [psum_succ, ih, Finset.sum_range_succ]

/-- `s_m - s_n = a_{n+1} + ⋯ + a_m` for `n ≤ m`. -/
theorem psum_sub {a : ℕ → ℝ} {n m : ℕ} (h : n ≤ m) :
    psum a m - psum a n = ∑ i ∈ Finset.Ioc n m, a i := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [psum_succ, Finset.sum_Ioc_succ_top hnm]; linarith

theorem psum_add (a b : ℕ → ℝ) (n : ℕ) : psum (fun i => a i + b i) n = psum a n + psum b n := by
  simp [psum, Finset.sum_add_distrib]

theorem psum_const_mul (c : ℝ) (a : ℕ → ℝ) (n : ℕ) : psum (fun i => c * a i) n = c * psum a n := by
  simp [psum, Finset.mul_sum]

theorem psum_neg (a : ℕ → ℝ) (n : ℕ) : psum (fun i => -a i) n = -psum a n := by
  simp [psum]

theorem psum_sub' (a b : ℕ → ℝ) (n : ℕ) : psum (fun i => a i - b i) n = psum a n - psum b n := by
  simp [psum, Finset.sum_sub_distrib]

theorem psum_congr {a b : ℕ → ℝ} (h : ∀ n ≥ 1, a n = b n) (n : ℕ) : psum a n = psum b n :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_Icc.mp hi).1

theorem psum_le_psum {a b : ℕ → ℝ} (h : ∀ n ≥ 1, a n ≤ b n) (n : ℕ) : psum a n ≤ psum b n :=
  Finset.sum_le_sum fun i hi => h i (Finset.mem_Icc.mp hi).1

theorem psum_nonneg {a : ℕ → ℝ} (h : ∀ n ≥ 1, 0 ≤ a n) (n : ℕ) : 0 ≤ psum a n :=
  Finset.sum_nonneg fun i hi => h i (Finset.mem_Icc.mp hi).1

/-- For a nonnegative sequence the partial sums are nondecreasing. -/
theorem psum_mono {a : ℕ → ℝ} (h : ∀ n ≥ 1, 0 ≤ a n) : Monotone (psum a) :=
  monotone_nat_of_le_succ fun n => by rw [psum_succ]; linarith [h (n + 1) (by omega)]

/-- **Definition.** `{aₙ}` is *summable* if the partial sums `sₙ` converge. -/
def IsSummable (a : ℕ → ℝ) : Prop := Converges (psum a)

/-- `∑_{n=1}^∞ aₙ = l`, i.e. `lim sₙ = l`. -/
def SumsTo (a : ℕ → ℝ) (l : ℝ) : Prop := SeqLim (psum a) l

/-- The sum `∑_{n=1}^∞ aₙ` (defined to be `0` if `{aₙ}` is not summable). -/
noncomputable def ssum (a : ℕ → ℝ) : ℝ := by
  classical exact if h : IsSummable a then Classical.choose h else 0

theorem SumsTo.isSummable {a : ℕ → ℝ} {l : ℝ} (h : SumsTo a l) : IsSummable a := ⟨l, h⟩

theorem sumsTo_unique {a : ℕ → ℝ} {l m : ℝ} (hl : SumsTo a l) (hm : SumsTo a m) : l = m :=
  seqLim_unique hl hm

theorem sumsTo_ssum {a : ℕ → ℝ} (h : IsSummable a) : SumsTo a (ssum a) := by
  unfold ssum; rw [dif_pos h]; exact Classical.choose_spec h

theorem ssum_eq {a : ℕ → ℝ} {l : ℝ} (h : SumsTo a l) : ssum a = l :=
  sumsTo_unique (sumsTo_ssum h.isSummable) h

theorem sumsTo_iff_tendsto {a : ℕ → ℝ} {l : ℝ} :
    SumsTo a l ↔ Tendsto (fun n => ∑ i ∈ Finset.range n, a (i + 1)) atTop (𝓝 l) := by
  rw [SumsTo, seqLim_iff_tendsto, show psum a = fun n => ∑ i ∈ Finset.range n, a (i + 1) from
    funext (psum_eq_range a)]

/-- A Mathlib `HasSum` of the terms `a₁, a₂, …` gives Spivak's sum. -/
theorem sumsTo_of_hasSum {a : ℕ → ℝ} {l : ℝ} (h : HasSum (fun i => a (i + 1)) l) : SumsTo a l :=
  sumsTo_iff_tendsto.mpr h.tendsto_sum_nat

/-- The example `1, -1, 1, -1, …`: the partial sums `1, 0, 1, 0, …` have no limit. -/
theorem not_summable_alternating_one : ¬ IsSummable (fun n => (-1 : ℝ) ^ (n + 1)) := by
  have hs : ∀ n, psum (fun n => (-1 : ℝ) ^ (n + 1)) n = if Even n then 0 else 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [psum_succ, ih]
      rcases Nat.even_or_odd n with h | h
      · have h' : ¬ Even (n + 1) := by rw [Nat.not_even_iff_odd]; exact h.add_one
        rw [if_pos h, if_neg h', h.add_one.add_one.neg_one_pow]; ring
      · have h' : Even (n + 1) := h.add_one
        rw [if_neg (Nat.not_even_iff_odd.mpr h), if_pos h', h.add_one.add_one.neg_one_pow]; ring
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := hl (1 / 2) (by norm_num)
  have h1 := hN (2 * N + 2) (by omega)
  have h2 := hN (2 * N + 3) (by omega)
  rw [hs, if_pos ⟨N + 1, by ring⟩] at h1
  rw [hs, if_neg (Nat.not_even_iff_odd.mpr ⟨N + 1, by ring⟩)] at h2
  have := abs_sub_abs_le_abs_sub (1 - l) (0 - l)
  rw [abs_sub_comm] at h1
  have e : |(1 : ℝ) - l - (0 - l)| = 1 := by norm_num
  have := abs_sub (1 - l) (0 - l)
  rw [e] at this
  rw [abs_sub_comm] at h1
  linarith

/-! ## Elementary operations -/

theorem sumsTo_add {a b : ℕ → ℝ} {l m : ℝ} (ha : SumsTo a l) (hb : SumsTo b m) :
    SumsTo (fun n => a n + b n) (l + m) := by
  unfold SumsTo
  rw [show psum (fun n => a n + b n) = fun n => psum a n + psum b n from funext (psum_add a b)]
  exact seqLim_add ha hb

theorem sumsTo_const_mul {a : ℕ → ℝ} {l : ℝ} (c : ℝ) (ha : SumsTo a l) :
    SumsTo (fun n => c * a n) (c * l) := by
  unfold SumsTo
  rw [show psum (fun n => c * a n) = fun n => c * psum a n from funext (psum_const_mul c a)]
  exact seqLim_const_mul c ha

theorem sumsTo_neg {a : ℕ → ℝ} {l : ℝ} (ha : SumsTo a l) : SumsTo (fun n => -a n) (-l) := by
  unfold SumsTo
  rw [show psum (fun n => -a n) = fun n => -psum a n from funext (psum_neg a)]
  exact seqLim_neg ha

theorem sumsTo_sub {a b : ℕ → ℝ} {l m : ℝ} (ha : SumsTo a l) (hb : SumsTo b m) :
    SumsTo (fun n => a n - b n) (l - m) := by
  unfold SumsTo
  rw [show psum (fun n => a n - b n) = fun n => psum a n - psum b n from funext (psum_sub' a b)]
  exact seqLim_sub ha hb

theorem IsSummable.add {a b : ℕ → ℝ} (ha : IsSummable a) (hb : IsSummable b) :
    IsSummable (fun n => a n + b n) :=
  let ⟨_, hl⟩ := ha; let ⟨_, hm⟩ := hb; (sumsTo_add hl hm).isSummable

theorem IsSummable.sub {a b : ℕ → ℝ} (ha : IsSummable a) (hb : IsSummable b) :
    IsSummable (fun n => a n - b n) :=
  let ⟨_, hl⟩ := ha; let ⟨_, hm⟩ := hb; (sumsTo_sub hl hm).isSummable

theorem IsSummable.const_mul {a : ℕ → ℝ} (c : ℝ) (ha : IsSummable a) :
    IsSummable (fun n => c * a n) :=
  let ⟨_, hl⟩ := ha; (sumsTo_const_mul c hl).isSummable

theorem IsSummable.neg {a : ℕ → ℝ} (ha : IsSummable a) : IsSummable (fun n => -a n) :=
  let ⟨_, hl⟩ := ha; (sumsTo_neg hl).isSummable

/-- `∑ (aₙ + bₙ) = ∑ aₙ + ∑ bₙ`. -/
theorem ssum_add {a b : ℕ → ℝ} (ha : IsSummable a) (hb : IsSummable b) :
    ssum (fun n => a n + b n) = ssum a + ssum b :=
  ssum_eq (sumsTo_add (sumsTo_ssum ha) (sumsTo_ssum hb))

/-- `∑ c·aₙ = c·∑ aₙ`. -/
theorem ssum_const_mul {a : ℕ → ℝ} (c : ℝ) (ha : IsSummable a) :
    ssum (fun n => c * a n) = c * ssum a :=
  ssum_eq (sumsTo_const_mul c (sumsTo_ssum ha))

/-- Nonpositive sequences reduce to nonnegative ones: `∑ aₙ = -∑ (-aₙ)`. -/
theorem ssum_eq_neg_ssum_neg {a : ℕ → ℝ} (ha : IsSummable a) : ssum a = -ssum (fun n => -a n) := by
  rw [ssum_eq (sumsTo_neg (sumsTo_ssum ha)), neg_neg]

theorem isSummable_neg_iff {a : ℕ → ℝ} : IsSummable (fun n => -a n) ↔ IsSummable a :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- Summability depends only on the terms with `n ≥ 1`. -/
theorem sumsTo_congr {a b : ℕ → ℝ} {l : ℝ} (h : ∀ n ≥ 1, a n = b n) (ha : SumsTo a l) :
    SumsTo b l := by
  unfold SumsTo
  rw [show psum b = psum a from funext fun n => (psum_congr h n).symm]
  exact ha

theorem isSummable_congr {a b : ℕ → ℝ} (h : ∀ n ≥ 1, a n = b n) : IsSummable a ↔ IsSummable b :=
  ⟨fun ⟨l, hl⟩ => ⟨l, sumsTo_congr h hl⟩,
    fun ⟨l, hl⟩ => ⟨l, sumsTo_congr (fun n hn => (h n hn).symm) hl⟩⟩

/-- Partial sums of a shifted sequence: `a_{k+1} + ⋯ + a_{k+n} = s_{n+k} - s_k`. -/
theorem psum_shift (a : ℕ → ℝ) (k n : ℕ) : psum (fun m => a (m + k)) n = psum a (n + k) - psum a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [psum_succ, ih, show n + 1 + k = (n + k) + 1 by ring, psum_succ]; ring

/-- `∑_{m=1}^∞ a_{m+k} = ∑_{n=1}^∞ aₙ - (a₁ + ⋯ + a_k)`: finitely many terms do not matter. -/
theorem sumsTo_shift_iff {a : ℕ → ℝ} {l : ℝ} (k : ℕ) :
    SumsTo (fun m => a (m + k)) (l - psum a k) ↔ SumsTo a l := by
  unfold SumsTo
  rw [show psum (fun m => a (m + k)) = fun n => psum a (n + k) - psum a k from funext (psum_shift a k)]
  constructor
  · intro h
    have := seqLim_add h (seqLim_const (psum a k))
    simp only [sub_add_cancel] at this
    exact (seqLim_shift k).mp this
  · intro h
    exact seqLim_sub ((seqLim_shift k).mpr h) (seqLim_const _)

theorem isSummable_shift_iff {a : ℕ → ℝ} (k : ℕ) :
    IsSummable (fun m => a (m + k)) ↔ IsSummable a := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l + psum a k, (sumsTo_shift_iff k).mp (by rwa [add_sub_cancel_right])⟩
  · rintro ⟨l, hl⟩
    exact ⟨_, (sumsTo_shift_iff k).mpr hl⟩

/-- Changing finitely many terms does not affect summability. -/
theorem isSummable_congr_eventually {a b : ℕ → ℝ} (N : ℕ) (h : ∀ n, N < n → a n = b n) :
    IsSummable a ↔ IsSummable b := by
  rw [← isSummable_shift_iff (a := a) (N + 1), ← isSummable_shift_iff (a := b) (N + 1)]
  exact isSummable_congr fun n hn => h _ (by omega)

/-! ## The Cauchy criterion and the vanishing condition -/

/-- **The Cauchy criterion.** `{aₙ}` is summable iff `lim_{m,n→∞} a_{n+1} + ⋯ + a_m = 0`. -/
theorem cauchy_criterion (a : ℕ → ℝ) :
    IsSummable a ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m n, N < n → n < m → |∑ i ∈ Finset.Ioc n m, a i| < ε := by
  unfold IsSummable
  rw [theorem3]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m n hn hnm => ?_⟩
    rw [← psum_sub hnm.le, abs_sub_comm]
    exact hN m n (by omega) hn
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · rw [psum_sub hmn.le]; exact hN n m hm hmn
    · simpa using hε
    · rw [abs_sub_comm, psum_sub hmn.le]; exact hN m n hn hmn

/-- **The vanishing condition.** If `{aₙ}` is summable then `lim aₙ = 0`
(from the Cauchy criterion with `m = n + 1`). -/
theorem vanishing {a : ℕ → ℝ} (h : IsSummable a) : SeqLim a 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := (cauchy_criterion a).mp h ε hε
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := hN (m + 1) m (by omega) (by omega)
  rw [Nat.Ioc_succ_singleton, Finset.sum_singleton] at this
  simpa using this

/-- The direct proof: `aₙ = sₙ - sₙ₋₁ → l - l = 0`. -/
theorem vanishing' {a : ℕ → ℝ} {l : ℝ} (h : SumsTo a l) : SeqLim a 0 := by
  have h1 : SeqLim (fun n => psum a (n + 1)) l := (seqLim_shift 1).mpr h
  have := seqLim_sub h1 h
  rw [sub_self] at this
  exact (seqLim_shift 1).mp (by simpa [psum_succ] using this)

/-! ## `∑ 1/n` diverges (Spivak's grouping) -/

/-- The grouping `1 + ½ + (⅓ + ¼) + (⅕ + ⋯ + ⅛) + ⋯`: `s_{2ᵏ} ≥ 1 + k/2`. -/
theorem harmonic_grouping (k : ℕ) : 1 + (k : ℝ) / 2 ≤ psum (fun n => 1 / (n : ℝ)) (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsub := psum_sub (a := fun n => 1 / (n : ℝ)) hk
    have hcard : (Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
      rw [Nat.card_Ioc, pow_succ]; omega
    have : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / (i : ℝ) := by
      calc (1 / 2 : ℝ) = ∑ _i ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / (2 : ℝ) ^ (k + 1) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ]
            push_cast; field_simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => by
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hi
            have : (i : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h2
            have : (0 : ℝ) < i := by
              have : 0 < i := lt_of_le_of_lt (Nat.zero_le _) h1
              exact_mod_cast this
            exact one_div_le_one_div_of_le this ‹_›
    push_cast
    linarith

/-- `{1/n}` is not summable, although `1/n → 0`: the vanishing condition is not sufficient. -/
theorem harmonic_not_summable : ¬ IsSummable (fun n => 1 / (n : ℝ)) := by
  rintro ⟨l, hl⟩
  obtain ⟨M, hM⟩ := seqLim_bdd hl
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  have := harmonic_grouping k
  have := (le_abs_self _).trans (hM (2 ^ k))
  linarith

/-! ## Geometric series -/

/-- `1 + r + ⋯ + rⁿ = (1 - r^{n+1})/(1 - r)`. -/
theorem geom_partial {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    psum (fun n => r ^ (n - 1)) (n + 1) = (1 - r ^ (n + 1)) / (1 - r) := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [eq_div_iff h1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [psum_succ, add_mul, ih]; simp; ring

/-- **The geometric series.** `∑_{n=0}^∞ rⁿ = 1/(1 - r)` for `|r| < 1`
(written `∑_{n=1}^∞ r^{n-1}` with our indexing). -/
theorem geometric {r : ℝ} (hr : |r| < 1) : SumsTo (fun n => r ^ (n - 1)) (1 / (1 - r)) := by
  have hr1 : r ≠ 1 := by intro h; rw [h] at hr; norm_num at hr
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  apply (seqLim_shift 1).mp
  simp only [geom_partial hr1]
  have := seqLim_div (seqLim_sub (seqLim_const 1) ((seqLim_shift 1).mpr (lim_pow_small hr)))
    (seqLim_const (1 - r)) h1
  simpa using this

/-- `∑_{n=1}^∞ rⁿ = r/(1-r)` for `|r| < 1`. -/
theorem geometric' {r : ℝ} (hr : |r| < 1) : SumsTo (fun n => r ^ n) (r / (1 - r)) := by
  have := sumsTo_const_mul r (geometric hr)
  refine sumsTo_congr (fun n hn => ?_) (by rwa [mul_one_div] at this)
  rw [← pow_succ', Nat.sub_add_cancel hn]

/-- `½ + ¼ + ⅛ + ⋯ = 1`. -/
theorem geometric_half : SumsTo (fun n => (1 / 2 : ℝ) ^ n) 1 := by
  have := geometric' (r := 1 / 2) (by norm_num [abs_of_pos])
  norm_num at this ⊢; exact this

/-- For `|r| ≥ 1` the terms do not approach `0`, so the geometric series diverges. -/
theorem geometric_diverges {r : ℝ} (hr : 1 ≤ |r|) : ¬ IsSummable (fun n => r ^ (n - 1)) := by
  intro h
  obtain ⟨N, hN⟩ := vanishing h 1 one_pos
  have := hN (N + 1) (by omega)
  rw [sub_zero, abs_pow] at this
  have := one_le_pow₀ (n := N + 1 - 1) hr
  linarith

/-! ## Nonnegative sequences -/

/-- **The boundedness criterion.** A nonnegative sequence is summable iff its partial sums are
bounded. -/
theorem boundedness_criterion {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) :
    IsSummable a ↔ ∃ M, ∀ n, psum a n ≤ M := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨M, hM⟩ := seqLim_bdd hl
    exact ⟨M, fun n => (le_abs_self _).trans (hM n)⟩
  · intro h; exact ⟨_, theorem2 (psum_mono ha) h⟩

/-- For a nonnegative summable sequence every partial sum is `≤` the sum. -/
theorem psum_le_ssum {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) {l : ℝ} (h : SumsTo a l) (n : ℕ) :
    psum a n ≤ l := by
  rw [SumsTo, seqLim_iff_tendsto] at h
  exact (psum_mono ha).ge_of_tendsto h n

/-- A nonnegative sequence which is not summable has unbounded partial sums. -/
theorem not_summable_iff_unbounded {a : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) :
    ¬ IsSummable a ↔ SeqLimInf (psum a) := by
  rw [boundedness_criterion ha]
  constructor
  · intro h M
    push_neg at h
    obtain ⟨N, hN⟩ := h M
    exact ⟨N, fun n hn => lt_of_lt_of_le hN (psum_mono ha hn.le)⟩
  · rintro h ⟨M, hM⟩
    obtain ⟨N, hN⟩ := h M
    have := hN (N + 1) (by omega)
    linarith [hM (N + 1)]

/-- **Theorem 1 (the comparison test).** If `0 ≤ aₙ ≤ bₙ` and `∑ bₙ` converges, so does `∑ aₙ`. -/
theorem theorem1 {a b : ℕ → ℝ} (ha : ∀ n ≥ 1, 0 ≤ a n) (hab : ∀ n ≥ 1, a n ≤ b n)
    (hb : IsSummable b) : IsSummable a := by
  have hb0 : ∀ n ≥ 1, 0 ≤ b n := fun n hn => (ha n hn).trans (hab n hn)
  obtain ⟨M, hM⟩ := (boundedness_criterion hb0).mp hb
  exact (boundedness_criterion ha).mpr ⟨M, fun n => (psum_le_psum hab n).trans (hM n)⟩

/-- The comparison test when the inequalities hold only for `n > N`. -/
theorem comparison_eventually {a b : ℕ → ℝ} (N : ℕ) (ha : ∀ n, N < n → 0 ≤ a n)
    (hab : ∀ n, N < n → a n ≤ b n) (hb : IsSummable b) : IsSummable a := by
  rw [← isSummable_shift_iff N] at hb ⊢
  exact theorem1 (fun n hn => ha _ (by omega)) (fun n hn => hab _ (by omega)) hb

/-- The contrapositive: if `0 ≤ aₙ ≤ bₙ` (eventually) and `∑ aₙ` diverges, so does `∑ bₙ`. -/
theorem comparison_diverges {a b : ℕ → ℝ} (N : ℕ) (ha : ∀ n, N < n → 0 ≤ a n)
    (hab : ∀ n, N < n → a n ≤ b n) (hna : ¬ IsSummable a) : ¬ IsSummable b :=
  fun hb => hna (comparison_eventually N ha hab hb)

/-- Example: `∑ (2 + sin³(n+1))/(2ⁿ + n²)` converges, since the terms are `< 3/2ⁿ`. -/
theorem example_sin_cube :
    IsSummable (fun n => (2 + Real.sin (n + 1) ^ 3) / (2 ^ n + (n : ℝ) ^ 2)) := by
  have hg : IsSummable (fun n => 3 * (1 / 2 : ℝ) ^ n) :=
    (geometric_half.isSummable).const_mul 3
  refine theorem1 (fun n _ => ?_) (fun n _ => ?_) hg
  · have := Real.neg_one_le_sin (n + 1)
    have : -1 ≤ Real.sin (n + 1) ^ 3 := by nlinarith [Real.sin_le_one (n + 1), sq_nonneg (Real.sin (n + 1))]
    apply div_nonneg (by linarith) (by positivity)
  · have hs : Real.sin (n + 1) ^ 3 ≤ 1 := by
      have := Real.sin_le_one (n + 1); have := Real.neg_one_le_sin (n + 1)
      nlinarith [sq_nonneg (Real.sin (n + 1))]
    rw [div_le_iff₀ (by positivity), one_div_pow, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) n, sq_nonneg (n : ℝ)]

/-- **Theorem 2 (limit comparison).** If `aₙ, bₙ > 0` and `lim aₙ/bₙ = c ≠ 0`, then `∑ aₙ` converges
iff `∑ bₙ` converges. -/
theorem theorem2 {a b : ℕ → ℝ} {c : ℝ} (ha : ∀ n ≥ 1, 0 < a n) (hb : ∀ n ≥ 1, 0 < b n)
    (hlim : SeqLim (fun n => a n / b n) c) (hc : c ≠ 0) : IsSummable a ↔ IsSummable b := by
  have hc0 : 0 < c := by
    rcases lt_or_gt_of_ne hc with h | h
    · exfalso
      obtain ⟨N, hN⟩ := hlim (-c) (by linarith)
      have := hN (N + 1) (by omega)
      have : 0 < a (N + 1) / b (N + 1) := div_pos (ha _ (by omega)) (hb _ (by omega))
      rw [abs_lt] at *; linarith
    · exact h
  -- one direction, for any such pair
  have key : ∀ {a b : ℕ → ℝ} {c : ℝ}, (∀ n ≥ 1, 0 < a n) → (∀ n ≥ 1, 0 < b n) →
      SeqLim (fun n => a n / b n) c → 0 < c → IsSummable b → IsSummable a := by
    intro a b c ha hb hlim hc hsb
    obtain ⟨N, hN⟩ := hlim c hc
    refine comparison_eventually N (fun n hn => (ha n (by omega)).le) (fun n hn => ?_)
      (hsb.const_mul (2 * c))
    have h1 := hN n hn
    rw [abs_lt] at h1
    have hbn := hb n (by omega)
    have : a n / b n < 2 * c := by linarith
    rw [div_lt_iff₀ hbn] at this; linarith
  constructor
  · intro hsa
    have hinv := (seqLim_inv hlim hc).2
    refine key hb ha (c := 1 / c) ?_ (one_div_pos.mpr hc0) hsa
    refine seqLim_congr 0 (fun n _ => ?_) hinv
    simp [one_div_div]
  · exact key ha hb hlim hc0

/-- Example: `∑ 1/(2ⁿ - 1 + sin² n³)` converges (limit comparison with `1/2ⁿ`). -/
theorem example_sin_sq :
    IsSummable (fun n => 1 / ((2 : ℝ) ^ n - 1 + Real.sin ((n : ℝ) ^ 3) ^ 2)) := by
  have hpos : ∀ n : ℕ, n ≥ 1 → 0 < (2 : ℝ) ^ n - 1 + Real.sin ((n : ℝ) ^ 3) ^ 2 := fun n hn => by
    have : (2 : ℝ) ≤ 2 ^ n := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    nlinarith [sq_nonneg (Real.sin ((n : ℝ) ^ 3))]
  have hb : ∀ n : ℕ, n ≥ 1 → (0:ℝ) < (1 / 2) ^ n := fun n _ => by positivity
  refine (theorem2 (c := 1) (fun n hn => one_div_pos.mpr (hpos n hn)) hb ?_ one_ne_zero).mpr
    geometric_half.isSummable
  -- `aₙ / bₙ = 1/(1 + (sin² n³ - 1)/2ⁿ) → 1`
  have hsmall : SeqLim (fun n : ℕ => (Real.sin ((n : ℝ) ^ 3) ^ 2 - 1) * (1 / 2 : ℝ) ^ n) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := lim_pow_small (a := 1 / 2) (by norm_num [abs_of_pos]) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    simp only [sub_zero] at h1 ⊢
    rw [abs_mul]
    have : |Real.sin ((n : ℝ) ^ 3) ^ 2 - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [Real.sin_sq_le_one ((n : ℝ) ^ 3), sq_nonneg (Real.sin ((n : ℝ) ^ 3))]
    calc |Real.sin ((n : ℝ) ^ 3) ^ 2 - 1| * |(1 / 2 : ℝ) ^ n| ≤ 1 * |(1 / 2 : ℝ) ^ n| := by
          gcongr
      _ < ε := by linarith
  have := (seqLim_inv (seqLim_add (seqLim_const 1) hsmall) (by norm_num)).2
  simp only [add_zero, div_one] at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have h2n : (2:ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [div_div]; congr 1; linear_combination (-1:ℝ) * h2n

/-- Example: `∑ (n+1)/(n²+1)` diverges (limit comparison with `1/n`). -/
theorem example_diverges : ¬ IsSummable (fun n => ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + 1)) := by
  intro h
  apply harmonic_not_summable
  refine (theorem2 (c := 1) (fun n hn => by positivity) (fun n hn => ?_) ?_ one_ne_zero).mp h
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  -- `((n+1)/(n²+1))/(1/n) = (n² + n)/(n² + 1) = (1 + 1/n)/(1 + 1/n²)`
  have h1 : SeqLim (fun n : ℕ => 1 / (n : ℝ) * (1 / (n : ℝ))) 0 := by
    simpa using seqLim_mul lim_inv_nat lim_inv_nat
  have := seqLim_div (seqLim_add (seqLim_const 1) lim_inv_nat) (seqLim_add (seqLim_const 1) h1)
    (by norm_num)
  simp only [add_zero, div_one] at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-! ## The ratio test -/

/-- **Theorem 3 (the ratio test), convergent case.** If `aₙ > 0` and `lim aₙ₊₁/aₙ = r < 1`,
then `∑ aₙ` converges. -/
theorem theorem3 {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n ≥ 1, 0 < a n)
    (hlim : SeqLim (fun n => a (n + 1) / a n) r) (hr : r < 1) : IsSummable a := by
  set s := (r + 1) / 2 with hs
  have hrs : r < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  obtain ⟨N, hN⟩ := hlim (s - r) (by linarith)
  have hstep : ∀ n, N < n → a (n + 1) ≤ s * a n := fun n hn => by
    have h1 := hN n hn
    rw [abs_lt] at h1
    have han := ha n (by omega)
    have : a (n + 1) / a n < s := by linarith
    rw [div_lt_iff₀ han] at this; linarith
  have hs0 : 0 ≤ s := by
    have := ha (N + 2) (by omega)
    have := hstep (N + 1) (by omega)
    have := ha (N + 1) (by omega)
    by_contra h; push_neg at h; nlinarith
  -- `a_{N+k} ≤ a_N sᵏ`
  have hk : ∀ k, a (N + 1 + k) ≤ a (N + 1) * s ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, pow_succ]
      have := hstep (N + 1 + k) (by omega)
      nlinarith
  have hg : IsSummable (fun k => a (N + 1) * s ^ (k - 1)) :=
    (geometric (by rw [abs_of_nonneg hs0]; exact hs1)).isSummable.const_mul _
  rw [← isSummable_shift_iff N]
  refine theorem1 (fun n hn => (ha _ (by omega)).le) (fun n hn => ?_) hg
  have := hk (n - 1)
  rwa [show N + 1 + (n - 1) = n + N by omega] at this

/-- **Theorem 3, divergent case.** If `aₙ > 0` and `lim aₙ₊₁/aₙ = r > 1`, the terms do not
approach `0`, so `∑ aₙ` diverges. -/
theorem theorem3_diverges {a : ℕ → ℝ} {r : ℝ} (ha : ∀ n ≥ 1, 0 < a n)
    (hlim : SeqLim (fun n => a (n + 1) / a n) r) (hr : 1 < r) :
    ¬ SeqLim a 0 ∧ ¬ IsSummable a := by
  obtain ⟨N, hN⟩ := hlim (r - 1) (by linarith)
  have hstep : ∀ n, N < n → a n ≤ a (n + 1) := fun n hn => by
    have h1 := hN n hn
    rw [abs_lt] at h1
    have han := ha n (by omega)
    have : 1 < a (n + 1) / a n := by linarith
    rw [lt_div_iff₀ han] at this; linarith
  have hk : ∀ k, a (N + 1) ≤ a (N + 1 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc]; exact ih.trans (hstep _ (by omega))
  have hnot : ¬ SeqLim a 0 := by
    intro h0
    have hpos := ha (N + 1) (by omega)
    obtain ⟨M, hM⟩ := h0 (a (N + 1)) hpos
    have := hM (N + 1 + M + 1) (by omega)
    have := hk (M + 1)
    rw [sub_zero, abs_of_pos (ha _ (by omega))] at *
    rw [← add_assoc] at this
    linarith
  exact ⟨hnot, fun h => hnot (vanishing h)⟩

/-! ## Absolute convergence -/

/-- **Definition.** `∑ aₙ` is *absolutely convergent* (`{aₙ}` is absolutely summable) if
`∑ |aₙ|` converges. -/
def AbsSummable (a : ℕ → ℝ) : Prop := IsSummable (fun n => |a n|)

/-- The positive part `aₙ⁺` (`aₙ` if `aₙ ≥ 0`, else `0`). -/
noncomputable def posPart (a : ℕ → ℝ) (n : ℕ) : ℝ := if 0 ≤ a n then a n else 0

/-- The negative part `aₙ⁻` (`-aₙ` if `aₙ ≤ 0`, else `0`); note `aₙ⁻ ≥ 0`. -/
noncomputable def negPart (a : ℕ → ℝ) (n : ℕ) : ℝ := if a n ≤ 0 then -a n else 0

theorem posPart_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ posPart a n := by
  unfold posPart; split_ifs <;> linarith

theorem negPart_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ negPart a n := by
  unfold negPart; split_ifs <;> linarith

theorem pos_sub_neg (a : ℕ → ℝ) (n : ℕ) : posPart a n - negPart a n = a n := by
  unfold posPart negPart; split_ifs <;> linarith

theorem pos_add_neg (a : ℕ → ℝ) (n : ℕ) : posPart a n + negPart a n = |a n| := by
  unfold posPart negPart
  split_ifs with h1 h2 h2
  · have : a n = 0 := le_antisymm h2 h1; simp [this]
  · rw [abs_of_nonneg h1]; ring
  · rw [abs_of_nonpos h2]; ring
  · exfalso; push_neg at h1 h2; linarith

theorem posPart_eq (a : ℕ → ℝ) (n : ℕ) : posPart a n = (a n + |a n|) / 2 := by
  rw [← pos_add_neg, ← pos_sub_neg a n]; ring

theorem negPart_eq (a : ℕ → ℝ) (n : ℕ) : negPart a n = (|a n| - a n) / 2 := by
  rw [← pos_add_neg, ← pos_sub_neg a n]; ring

/-- **Theorem 5**, first part: every absolutely convergent series is convergent. -/
theorem theorem5 {a : ℕ → ℝ} (h : AbsSummable a) : IsSummable a := by
  unfold AbsSummable at h
  rw [cauchy_criterion] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun m n hn hnm => ?_⟩
  have h1 := hN m n hn hnm
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (a i))] at h1
  exact lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) h1

/-- **Theorem 5**, second part: `∑ aₙ` converges absolutely iff `∑ aₙ⁺` and `∑ aₙ⁻` both
converge. -/
theorem theorem5_parts (a : ℕ → ℝ) :
    AbsSummable a ↔ IsSummable (posPart a) ∧ IsSummable (negPart a) := by
  constructor
  · intro h
    have hs := theorem5 h
    refine ⟨?_, ?_⟩
    · have := (hs.add h).const_mul (1 / 2)
      exact (isSummable_congr fun n _ => by rw [posPart_eq]; ring).mp this
    · have := (h.sub hs).const_mul (1 / 2)
      exact (isSummable_congr fun n _ => by rw [negPart_eq]; ring).mp this
  · rintro ⟨hp, hn⟩
    exact (isSummable_congr fun n _ => pos_add_neg a n).mp (hp.add hn)

/-- The formulas of Theorem 5: `∑ aₙ⁺ = ½(∑ aₙ + ∑ |aₙ|)` and `∑ aₙ⁻ = ½(∑ |aₙ| - ∑ aₙ)`. -/
theorem theorem5_sums {a : ℕ → ℝ} (h : AbsSummable a) :
    ssum (posPart a) = (ssum a + ssum (fun n => |a n|)) / 2 ∧
      ssum (negPart a) = (ssum (fun n => |a n|) - ssum a) / 2 := by
  have hs := sumsTo_ssum (theorem5 h)
  have ha := sumsTo_ssum h
  constructor
  · apply ssum_eq
    have := sumsTo_const_mul (1 / 2) (sumsTo_add hs ha)
    refine sumsTo_congr (fun n _ => ?_) (by convert this using 1; ring)
    rw [posPart_eq]; ring
  · apply ssum_eq
    have := sumsTo_const_mul (1 / 2) (sumsTo_sub ha hs)
    refine sumsTo_congr (fun n _ => ?_) (by convert this using 1; ring)
    rw [negPart_eq]; ring

/-! ## Leibniz's Theorem -/

section Leibniz

variable {a : ℕ → ℝ}

/-- The alternating series `a₁ - a₂ + a₃ - ⋯`. -/
def alt (a : ℕ → ℝ) (n : ℕ) : ℝ := (-1) ^ (n + 1) * a n

theorem psum_alt_even_succ (a : ℕ → ℝ) (n : ℕ) :
    psum (alt a) (2 * n + 1) = psum (alt a) (2 * n) + a (2 * n + 1) := by
  rw [psum_succ]; simp [alt, pow_succ, pow_mul]

theorem psum_alt_odd_succ (a : ℕ → ℝ) (n : ℕ) :
    psum (alt a) (2 * n + 2) = psum (alt a) (2 * n + 1) - a (2 * n + 2) := by
  rw [psum_succ]; simp [alt, pow_succ, pow_mul]; ring

variable (hmono : ∀ n ≥ 1, a (n + 1) ≤ a n) (hnn : ∀ n ≥ 1, 0 ≤ a n)
include hmono hnn

/-- (1) `s₂ ≤ s₄ ≤ s₆ ≤ ⋯`. -/
theorem leibniz_even_mono : Monotone (fun n => psum (alt a) (2 * n)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  show psum (alt a) (2 * n) ≤ psum (alt a) (2 * (n + 1))
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, psum_alt_odd_succ, psum_alt_even_succ]
  linarith [hmono (2 * n + 1) (by omega)]

/-- (2) `s₁ ≥ s₃ ≥ s₅ ≥ ⋯`. -/
theorem leibniz_odd_anti : Antitone (fun n => psum (alt a) (2 * n + 1)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  show psum (alt a) (2 * (n + 1) + 1) ≤ psum (alt a) (2 * n + 1)
  rw [show 2 * (n + 1) + 1 = 2 * (n + 1) + 1 by ring, psum_alt_even_succ,
    show 2 * (n + 1) = 2 * n + 2 by ring, psum_alt_odd_succ]
  linarith [hmono (2 * n + 2) (by omega)]

/-- (3) `s_k ≤ s_l` if `k` is even and `l` is odd. -/
theorem leibniz_even_le_odd (k l : ℕ) : psum (alt a) (2 * k) ≤ psum (alt a) (2 * l + 1) := by
  have h1 := leibniz_even_mono hmono hnn (le_max_left k l)
  have h2 := leibniz_odd_anti hmono hnn (le_max_right k l)
  simp only at h1 h2
  have h3 := psum_alt_even_succ a (max k l)
  linarith [hnn (2 * max k l + 1) (by omega)]

/-- **Theorem 6 (Leibniz's Theorem).** If `a₁ ≥ a₂ ≥ ⋯ ≥ 0` and `lim aₙ = 0`, then
`∑ (-1)^{n+1} aₙ = a₁ - a₂ + a₃ - ⋯` converges; moreover its sum `x` satisfies
`s_{2k} ≤ x ≤ s_{2l+1}` for all `k, l`. -/
theorem theorem6 (hlim : SeqLim a 0) :
    ∃ x, SumsTo (alt a) x ∧ ∀ k l, psum (alt a) (2 * k) ≤ x ∧ x ≤ psum (alt a) (2 * l + 1) := by
  have hev := Chapter22.theorem2 (leibniz_even_mono hmono hnn)
    ⟨psum (alt a) 1, fun n => by simpa using leibniz_even_le_odd hmono hnn n 0⟩
  set x := sSup (range fun n => psum (alt a) (2 * n))
  have hodd : SeqLim (fun n => psum (alt a) (2 * n + 1)) x := by
    have h1 : SeqLim (fun n => a (2 * n + 1)) 0 := by
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      exact ⟨N, fun n hn => hN _ (by omega)⟩
    have := seqLim_add hev h1
    rw [add_zero] at this
    simpa [psum_alt_even_succ] using this
  refine ⟨x, seqLim_of_even_odd hev hodd, fun k l => ⟨?_, ?_⟩⟩
  · rw [seqLim_iff_tendsto] at hev
    exact (leibniz_even_mono hmono hnn).ge_of_tendsto hev k
  · exact seqLim_le_of_le hev fun n => leibniz_even_le_odd hmono hnn n l

theorem theorem6' (hlim : SeqLim a 0) : IsSummable (alt a) :=
  let ⟨_, h, _⟩ := theorem6 hmono hnn hlim; h.isSummable

end Leibniz

/-- `1 - ½ + ⅓ - ¼ + ⋯` converges … -/
theorem alt_harmonic_summable : IsSummable (alt fun n => 1 / (n : ℝ)) := by
  refine theorem6' (fun n hn => ?_) (fun n _ => by positivity) lim_inv_nat
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply one_div_le_one_div_of_le (by linarith); push_cast; linarith

/-- … but not absolutely (it is *conditionally convergent*). -/
theorem alt_harmonic_not_abs : ¬ AbsSummable (alt fun n => 1 / (n : ℝ)) := by
  unfold AbsSummable alt
  intro h
  apply harmonic_not_summable
  refine (isSummable_congr fun n hn => ?_).mp h
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]

/-! ## Rearrangements -/

/-- **Definition.** `{bₙ}` is a *rearrangement* of `{aₙ}`: `bₙ = a_{f(n)}` (`n ≥ 1`) where `f`
permutes the positive integers (we require `f` to be a bijection of `ℕ` with `f 0 = 0`). -/
def IsRearrangement (a b : ℕ → ℝ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = 0 ∧ Function.Bijective f ∧ ∀ n ≥ 1, b n = a (f n)

/-! ## Spivak's integral and Mathlib's interval integral -/

open Chapter13 MeasureTheory in
/-- For `f` integrable both in Spivak's sense and in Mathlib's, the integrals agree (the same
argument as `Chapter19.Appendix.integral_eq_intervalIntegral`). -/
theorem integral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hi : IntervalIntegrable f volume a b) : integral f a b = ∫ x in a..b, f x := by
  symm
  apply integral_unique hf hab
  intro P hP
  have htel := chainSum_telescope (fun t => ∫ x in a..t, f x) (pts P) a b (pts_pairwise P)
    (mem_pts.mpr hP.left) (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  simp only [intervalIntegral.integral_same, sub_zero] at htel
  have hsub : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable f volume x y := fun x y hx hxy hy =>
    hi.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hdiff : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      (∫ t in a..y, f t) - (∫ t in a..x, f t) = ∫ t in x..y, f t := fun x y hx hxy hy =>
    intervalIntegral.integral_interval_sub_left (hsub a y le_rfl (hx.trans hxy) hy)
      (hsub a x le_rfl hx (hxy.trans hy))
  constructor
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    show infOn f x y * (y - x) ≤ (∫ t in a..y, f t) - ∫ t in a..x, f t
    rw [hdiff x y hx hxy.le hy]
    have := intervalIntegral.integral_mono_on hxy.le intervalIntegrable_const
      (hsub x y hx hxy.le hy) (fun z hz => infOn_le hf.1 hx hy hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    show (∫ t in a..y, f t) - (∫ t in a..x, f t) ≤ supOn f x y * (y - x)
    rw [hdiff x y hx hxy.le hy]
    have := intervalIntegral.integral_mono_on hxy.le (hsub x y hx hxy.le hy)
      intervalIntegrable_const (fun z hz => le_supOn hf.1 hx hy hz)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

open Chapter13 MeasureTheory in
/-- A function continuous at every point of `[a, b]` is (Spivak-)integrable and its integral is
Mathlib's interval integral. -/
theorem int_of_contAt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ∀ x ∈ Icc a b, ContinuousAt f x) :
    Integrable f a b ∧ integral f a b = ∫ x in a..b, f x := by
  have hint : Integrable f a b := Chapter13.theorem3 hab (fun x hx => Bridge.of_continuousAt (hc x hx))
  refine ⟨hint, integral_eq_intervalIntegral hab hint ?_⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab.le]
  exact fun x hx => (hc x hx).continuousWithinAt

open Chapter13 MeasureTheory in
/-- For a continuous `f`, Spivak's `∫ₐᵇ f` is Mathlib's `∫ x in a..b, f x` for *all* `a, b`
(both use the conventions `∫ₐᵃ = 0`, `∫ₐᵇ = -∫ᵦᵃ`). -/
theorem integral_eq_of_continuous {f : ℝ → ℝ} (hc : Continuous f) (a b : ℝ) :
    integral f a b = ∫ x in a..b, f x := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact (int_of_contAt h fun x _ => hc.continuousAt).2
  · simp [Chapter13.integral]
  · have := (int_of_contAt h fun x _ => hc.continuousAt).2
    rw [intervalIntegral.integral_symm, ← this]
    simp only [Chapter13.integral, if_neg (not_lt.mpr h.le), if_pos h]

/-! ### Applications of the ratio test -/

/-- `∑ 1/n!` converges: `aₙ₊₁/aₙ = 1/(n+1) → 0`. -/
theorem example_inv_factorial : IsSummable (fun n => 1 / (n.factorial : ℝ)) := by
  refine theorem3 (r := 0) (fun n _ => by positivity) ?_ one_pos
  refine seqLim_congr 0 (fun n _ => ?_) (by simpa using (seqLim_shift 1).mpr lim_inv_nat)
  simp only [Nat.factorial_succ]; push_cast
  field_simp

/-- For `r > 0`, `∑ rⁿ/n!` converges: `aₙ₊₁/aₙ = r/(n+1) → 0`. -/
theorem example_pow_div_factorial {r : ℝ} (hr : 0 < r) :
    IsSummable (fun n => r ^ n / (n.factorial : ℝ)) := by
  refine theorem3 (r := 0) (fun n _ => by positivity) ?_ one_pos
  have := seqLim_const_mul r ((seqLim_shift 1).mpr lim_inv_nat)
  rw [mul_zero] at this
  refine seqLim_congr 0 (fun n _ => ?_) this
  simp only [Nat.factorial_succ]; push_cast
  field_simp
  ring

/-- Consequently `lim rⁿ/n! = 0` (for every `r`: apply the above to `|r|`). -/
theorem lim_pow_div_factorial (r : ℝ) : SeqLim (fun n => r ^ n / (n.factorial : ℝ)) 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine seqLim_congr 0 (fun n hn => ?_) (seqLim_const 0)
    simp [zero_pow (by omega : n ≠ 0)]
  have h := vanishing (example_pow_div_factorial (abs_pos.mpr hr))
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [sub_zero] at this ⊢
  rw [abs_div, abs_pow]
  rwa [abs_div, abs_pow, abs_abs] at this

/-- For `0 ≤ r < 1`, `∑ n rⁿ` converges: `(n+1)rⁿ⁺¹/(n rⁿ) = r·(n+1)/n → r`. -/
theorem example_n_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : IsSummable (fun n => (n : ℝ) * r ^ n) := by
  rcases hr0.eq_or_lt with rfl | hr
  · exact ⟨0, seqLim_congr 0 (fun n _ => by
      simp [psum]; exact (Finset.sum_eq_zero fun i hi => by
        simp [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega : i ≠ 0)]).symm) (seqLim_const 0)⟩
  refine theorem3 (r := r) (fun n hn => by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                                           positivity) ?_ hr1
  have := seqLim_const_mul r (seqLim_add (seqLim_const 1) lim_inv_nat)
  rw [add_zero, mul_one] at this
  refine seqLim_congr 0 (fun n hn => ?_) this
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp
  ring

/-- Consequently `lim n rⁿ = 0` for `0 ≤ r < 1`, and hence also for `-1 < r ≤ 0`. -/
theorem lim_n_pow {r : ℝ} (hr : |r| < 1) : SeqLim (fun n => (n : ℝ) * r ^ n) 0 := by
  have h := vanishing (example_n_pow (abs_nonneg r) hr)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [sub_zero, abs_mul, abs_pow, Nat.abs_cast, abs_abs] at this ⊢
  exact this

/-- The "useful exercise": a direct proof of `lim n rⁿ = 0` (`|r| < 1`), without the ratio test:
writing `1/|r| = 1 + h` with `h > 0`, `(1+h)ⁿ ≥ n(n-1)h²/2`, so `n|r|ⁿ ≤ 2/((n-1)h²)`. -/
theorem lim_n_pow_direct {r : ℝ} (hr : |r| < 1) : SeqLim (fun n => (n : ℝ) * r ^ n) 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · refine seqLim_congr 0 (fun n hn => ?_) (seqLim_const 0)
    simp [zero_pow (by omega : n ≠ 0)]
  have hpos : 0 < |r| := abs_pos.mpr hr0
  set h := 1 / |r| - 1 with hh
  have hh0 : 0 < h := by rw [hh, sub_pos, lt_div_iff₀ hpos]; linarith
  -- `(1 + h)ⁿ ≥ n(n-1)/2 · h²`
  have hbin : ∀ n : ℕ, (n : ℝ) * (n - 1) / 2 * h ^ 2 ≤ (1 + h) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have h1 : (1 : ℝ) + n * h ≤ (1 + h) ^ n := one_add_mul_le_pow (by linarith) n
      have h2 := mul_le_mul_of_nonneg_left h1 hh0.le
      rw [pow_succ (1 + h) n]
      nlinarith [ih, h2, sq_nonneg h]
  have hr' : |r| = 1 / (1 + h) := by rw [hh]; field_simp; ring
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * h ^ 2) + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n - 1 + 1 := by
    have : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have : 0 < 2 / (ε * h ^ 2) := by positivity
    linarith
  have hnm1 : (0:ℝ) < n - 1 := by linarith
  rw [sub_zero, abs_mul, abs_pow, Nat.abs_cast, hr', div_pow, one_pow, mul_one_div,
    div_lt_iff₀ (by positivity)]
  have hb := hbin n
  have hbig : 2 / (ε * h ^ 2) < n - 1 := by linarith
  rw [div_lt_iff₀ (by positivity)] at hbig
  have hn0 : (0:ℝ) < n := by linarith
  nlinarith [mul_pos hn0 hnm1, mul_pos hε (pow_pos hh0 2)]

/-! ## The integral test (Theorem 4) and the `p`-series

Spivak's integral of a decreasing function on `[1, ∞)` is computed with Mathlib's interval
integral (`integral_eq_intervalIntegral`); the comparison `f(n+1) ≤ ∫ₙⁿ⁺¹ f ≤ f(n)` gives the
integral test.  Then the `p`-series `∑ 1/nᵖ` converges iff `p > 1`. -/

/-- A function decreasing on `[1, ∞)` is (Spivak-)integrable on each `[a, b] ⊆ [1, ∞)`
(Problem 13-20(c) applied to `-f`, and Theorem 13-6). -/
theorem t4_integrable {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1)) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) : Chapter13.Integrable f a b := by
  have hm : MonotoneOn (fun x => -f x) (Icc a b) := fun x hx y hy hxy =>
    neg_le_neg (hf (show (1:ℝ) ≤ x from ha.trans hx.1) (show (1:ℝ) ≤ y from ha.trans hy.1) hxy)
  have := (Chapter13.theorem6 hab (Chapter13.problem20_c hm hab) (-1)).1
  simpa using this

theorem t4_ii {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1)) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  apply hf.mono
  rw [uIcc_of_le hab]
  exact fun x hx => ha.trans hx.1

/-- For `f` decreasing on `[1, ∞)` and `1 ≤ a ≤ b`, Spivak's `∫ₐᵇ f` is Mathlib's. -/
theorem t4_eq {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1)) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Chapter13.integral f a b = ∫ x in a..b, f x := by
  rcases hab.lt_or_eq with h | rfl
  · exact integral_eq_intervalIntegral h (t4_integrable hf ha h) (t4_ii hf ha h.le)
  · simp [Chapter13.integral]

/-- The key double inequality in the proof of the integral test: for `f` decreasing on
`[1, ∞)` and `x ≥ 1`, `f(x + 1) ≤ ∫ₓˣ⁺¹ f ≤ f(x)`. -/
theorem theorem4_bounds {f : ℝ → ℝ} (hf : AntitoneOn f (Ici 1)) {x : ℝ} (hx : 1 ≤ x) :
    f (x + 1) ≤ Chapter13.integral f x (x + 1) ∧ Chapter13.integral f x (x + 1) ≤ f x := by
  have hle : x ≤ x + 1 := by linarith
  rw [t4_eq hf hx hle]
  have hi := t4_ii hf hx hle
  constructor
  · have := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi
      (fun u hu => hf (show (1:ℝ) ≤ u from hx.trans hu.1) (show (1:ℝ) ≤ x + 1 by linarith) hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
      (fun u hu => hf (show (1:ℝ) ≤ x from hx) (show (1:ℝ) ≤ u from hx.trans hu.1) hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- **Theorem 4 (the integral test).** If `f` is positive and decreasing on `[1, ∞)` and
`aₙ = f(n)` for `n ≥ 1`, then `∑ aₙ` converges iff `∫₁^∞ f = lim_{A→∞} ∫₁ᴬ f` exists. -/
theorem theorem4 {f : ℝ → ℝ} {a : ℕ → ℝ} (hpos : ∀ x, 1 ≤ x → 0 < f x)
    (hf : AntitoneOn f (Ici 1)) (ha : ∀ n ≥ 1, a n = f n) :
    IsSummable a ↔ ∃ L, ApproachesAtTop (fun A => Chapter13.integral f 1 A) L := by
  set H : ℝ → ℝ := fun A => ∫ x in (1:ℝ)..max A 1, f x with hH
  have hmono : Monotone H := by
    intro A B hAB
    simp only [hH]
    have h1 : (1:ℝ) ≤ max A 1 := le_max_right _ _
    have h2 : max A 1 ≤ max B 1 := max_le_max hAB le_rfl
    rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (t4_ii hf le_rfl (h1.trans h2))
      (t4_ii hf le_rfl h1)]
    exact intervalIntegral.integral_nonneg h2 (fun u hu => (hpos u (h1.trans hu.1)).le)
  have hev : (fun A => Chapter13.integral f 1 A) =ᶠ[atTop] H := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with A hA
    simp only [hH, max_eq_left hA]
    exact t4_eq hf le_rfl hA
  have hiff : ∀ L, ApproachesAtTop (fun A => Chapter13.integral f 1 A) L ↔
      Tendsto H atTop (𝓝 L) := fun L => by
    rw [approachesAtTop_iff_tendsto]; exact tendsto_congr' hev
  have hnn : ∀ n ≥ 1, 0 ≤ a n := fun n hn => by
    rw [ha n hn]; exact (hpos _ (by exact_mod_cast hn)).le
  have hHn : ∀ n : ℕ, H ((n:ℝ) + 1) = ∫ x in (1:ℝ)..1 + n, f x := fun n => by
    simp only [hH]
    rw [max_eq_left (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]), add_comm]
  have hmon : ∀ n : ℕ, AntitoneOn f (Icc 1 (1 + (n:ℝ))) := fun n =>
    hf.mono (fun x hx => hx.1)
  have hup : ∀ n : ℕ, H ((n:ℝ) + 1) ≤ psum a n := fun n => by
    rw [hHn, psum_eq_range]
    refine (AntitoneOn.integral_le_sum (hmon n)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha (i + 1) (by omega)]; push_cast; ring_nf
  have hlow : ∀ n : ℕ, psum a (n + 1) - a 1 ≤ H ((n:ℝ) + 1) := fun n => by
    rw [hHn, psum_eq_range, Finset.sum_range_succ']
    refine le_trans (le_of_eq ?_) (AntitoneOn.sum_le_integral (hmon n))
    simp only [zero_add, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha (i + 1 + 1) (by omega)]; push_cast; ring_nf
  constructor
  · intro hs
    obtain ⟨M, hM⟩ := (boundedness_criterion hnn).mp hs
    have hb : BddAbove (range H) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨A, rfl⟩
      have h1 : A ≤ (⌈A⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil A]
      exact (hmono h1).trans ((hup _).trans (hM _))
    exact ⟨_, (hiff _).mpr (tendsto_atTop_ciSup hmono hb)⟩
  · rintro ⟨L, hL⟩
    have hT := (hiff L).mp hL
    refine (boundedness_criterion hnn).mpr ⟨a 1 + L, fun n => ?_⟩
    have h1 := psum_mono hnn (Nat.le_succ n)
    have h2 := hlow n
    have h3 := hmono.ge_of_tendsto hT ((n:ℝ) + 1)
    linarith

/-! ### The `p`-series -/

theorem t4_contAt (p : ℝ) {x : ℝ} (hx : 0 < x) : ContinuousAt (fun x : ℝ => 1 / x ^ p) x :=
  continuousAt_const.div (Real.continuousAt_rpow_const x p (Or.inl hx.ne'))
    (Real.rpow_pos_of_pos hx p).ne'

/-- For `A ≥ 1`, Spivak's `∫₁ᴬ 1/xᵖ dx` is Mathlib's. -/
theorem t4_sint (p : ℝ) {A : ℝ} (hA : 1 ≤ A) :
    Chapter13.integral (fun x => 1 / x ^ p) 1 A = ∫ x in (1:ℝ)..A, 1 / x ^ p := by
  rcases hA.lt_or_eq with h | rfl
  · exact (int_of_contAt h fun x hx => t4_contAt p (by linarith [hx.1])).2
  · simp [Chapter13.integral]

theorem t4_mint {p A : ℝ} (hA : 1 ≤ A) (hp : p ≠ 1) :
    ∫ x in (1:ℝ)..A, 1 / x ^ p = (A ^ (1 - p) - 1) / (1 - p) := by
  have hcongr : ∫ x in (1:ℝ)..A, 1 / x ^ p = ∫ x in (1:ℝ)..A, x ^ (-p) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hA] at hx
    simp only
    rw [Real.rpow_neg (by linarith [hx.1]), one_div]
  rw [hcongr, integral_rpow (Or.inr ⟨fun h => hp (by linarith), by
    rw [uIcc_of_le hA]; intro h; linarith [h.1]⟩), show -p + 1 = 1 - p by ring, Real.one_rpow]

theorem t4_mint_one {A : ℝ} (hA : 1 ≤ A) :
    ∫ x in (1:ℝ)..A, 1 / x ^ (1:ℝ) = Real.log A := by
  simp only [Real.rpow_one, one_div]
  rw [integral_inv (by rw [uIcc_of_le hA]; intro h; linarith [h.1]), div_one]

/-- Spivak's computation: for `A ≥ 1`,
`∫₁ᴬ 1/xᵖ dx = -1/(p-1) · 1/A^(p-1) + 1/(p-1)` if `p ≠ 1`, and `= log A` if `p = 1`. -/
theorem integral_inv_rpow (p : ℝ) {A : ℝ} (hA : 1 ≤ A) :
    (p ≠ 1 → Chapter13.integral (fun x => 1 / x ^ p) 1 A =
      -(1 / (p - 1)) * (1 / A ^ (p - 1)) + 1 / (p - 1)) ∧
    (p = 1 → Chapter13.integral (fun x => 1 / x ^ p) 1 A = Real.log A) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [t4_sint p hA, t4_mint hA hp, one_div (A ^ (p - 1)), ← Real.rpow_neg (by linarith),
      neg_sub]
    have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
    have h2 : 1 - p ≠ 0 := fun h => h1 (by linarith)
    field_simp
    ring
  · subst hp; rw [t4_sint 1 hA, t4_mint_one hA]

/-- `lim_{A→∞} ∫₁ᴬ 1/xᵖ dx` exists iff `p > 1`. -/
theorem improper_inv_rpow_iff (p : ℝ) :
    (∃ L, ApproachesAtTop (fun A => Chapter13.integral (fun x => 1 / x ^ p) 1 A) L) ↔ 1 < p := by
  simp only [approachesAtTop_iff_tendsto]
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · have hev : (fun A => Chapter13.integral (fun x => 1 / x ^ p) 1 A) =ᶠ[atTop]
        fun A => (A ^ (1 - p) - 1) / (1 - p) := by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with A hA
      rw [t4_sint p hA, t4_mint hA hp.ne]
    have hT : Tendsto (fun A : ℝ => (A ^ (1 - p) - 1) / (1 - p)) atTop atTop := by
      apply Tendsto.atTop_div_const (by linarith)
      exact tendsto_atTop_add_const_right _ (-1) (tendsto_rpow_atTop (by linarith))
    simp only [tendsto_congr' hev]
    constructor
    · rintro ⟨L, hL⟩; exact absurd hL (not_tendsto_nhds_of_tendsto_atTop hT L)
    · intro h; linarith
  · have hev : (fun A => Chapter13.integral (fun x => 1 / x ^ (1:ℝ)) 1 A) =ᶠ[atTop]
        fun A => Real.log A := by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with A hA
      rw [t4_sint 1 hA, t4_mint_one hA]
    simp only [tendsto_congr' hev]
    constructor
    · rintro ⟨L, hL⟩; exact absurd hL (not_tendsto_nhds_of_tendsto_atTop Real.tendsto_log_atTop L)
    · intro h; linarith
  · have hev : (fun A => Chapter13.integral (fun x => 1 / x ^ p) 1 A) =ᶠ[atTop]
        fun A => (A ^ (1 - p) - 1) / (1 - p) := by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with A hA
      rw [t4_sint p hA, t4_mint hA hp.ne']
    simp only [tendsto_congr' hev, hp, iff_true]
    refine ⟨(0 - 1) / (1 - p), ?_⟩
    have h0 : Tendsto (fun A : ℝ => A ^ (1 - p)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (y := p - 1) (by linarith)
      simpa only [neg_sub] using this
    exact (h0.sub_const 1).div_const _

/-- **The `p`-series.** `∑ 1/nᵖ` converges iff `p > 1` (for `p > 0` by the integral test and
`improper_inv_rpow_iff`; for `p ≤ 0` the terms are `≥ 1`, so do not tend to `0`). -/
theorem p_series (p : ℝ) : IsSummable (fun n => 1 / (n : ℝ) ^ p) ↔ 1 < p := by
  rcases lt_or_ge 0 p with hp | hp
  · rw [← improper_inv_rpow_iff p]
    apply theorem4 (fun x hx => by have := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < x) p; positivity)
    · intro x hx y hy hxy
      have hx0 : (0:ℝ) < x := by have : (1:ℝ) ≤ x := hx; linarith
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 p)
        (Real.rpow_le_rpow hx0.le hxy hp.le)
    · intro n hn; rfl
  · constructor
    · intro h
      have h0 := vanishing h
      obtain ⟨N, hN⟩ := h0 (1 / 2) (by norm_num)
      have := hN (N + 1) (by omega)
      have hge : 1 ≤ 1 / ((N + 1 : ℕ) : ℝ) ^ p := by
        have h1 : ((N + 1 : ℕ) : ℝ) ^ p ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.le_add_left 1 N) hp
        have h2 : 0 < ((N + 1 : ℕ) : ℝ) ^ p := Real.rpow_pos_of_pos (by positivity) p
        rw [le_div_iff₀ h2]; linarith
      rw [sub_zero, abs_of_pos (by linarith)] at this
      linarith
    · intro h; linarith

/-- In particular (`p = 1`), `∑ 1/n` diverges. -/
theorem harmonic_diverges_integral_test : ¬ IsSummable (fun n => 1 / (n : ℝ)) := by
  have := (p_series 1).not.mpr (lt_irrefl 1)
  simpa only [Real.rpow_one] using this

/-- The ratio test is inconclusive when `lim aₙ₊₁/aₙ = 1`: for `aₙ = 1/n` and `bₙ = 1/n²` both
ratios tend to `1`, yet `∑ 1/n` diverges and `∑ 1/n²` converges. -/
theorem ratio_inconclusive :
    let a : ℕ → ℝ := fun n => 1 / (n : ℝ)
    let b : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
    SeqLim (fun n => a (n + 1) / a n) 1 ∧ SeqLim (fun n => b (n + 1) / b n) 1 ∧
      ¬ IsSummable a ∧ IsSummable b := by
  intro a b
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  refine ⟨?_, ?_, harmonic_diverges_integral_test, ?_⟩
  · rw [seqLim_iff_tendsto]
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [a]; push_cast; field_simp
  · rw [seqLim_iff_tendsto]
    have hq2 := hq.pow 2
    rw [one_pow] at hq2
    refine hq2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [b]; push_cast; field_simp
  · have := (p_series 2).mpr (by norm_num)
    refine (isSummable_congr fun n _ => ?_).mp this
    simp only [b]; rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]

-- ===== PROBLEMS =====

/-! ## Theorem 7 (Riemann's rearrangement theorem)

`theorem7_parts_diverge`: for a conditionally convergent series both the series of positive
terms and the series of negative terms diverge (their partial sums are unbounded).

`theorem7`: for every `α` there is a rearrangement summing to `α`.  The rearrangement is built by
a greedy algorithm (equivalent to Spivak's): keep a state `(p, q, s)` (last positive-type index
used, last negative-type index used, current partial sum); if `s ≤ α` take the next index `> p`
with `aᵢ ≥ 0`, otherwise the next index `> q` with `aⱼ < 0`. -/

/-- The series of zeros is summable. -/
theorem t7_zero_summable : IsSummable (fun _ : ℕ => (0 : ℝ)) :=
  ⟨0, by
    have : psum (fun _ : ℕ => (0 : ℝ)) = fun _ => 0 := by funext n; simp [psum]
    rw [this]; exact seqLim_const 0⟩

/-- **Theorem 7, first step of the proof.** If `∑ aₙ` converges but not absolutely, then both
the series of positive terms `∑ aₙ⁺` and of negative terms `∑ aₙ⁻` diverge; equivalently (they
are nonnegative) their partial sums are unbounded, i.e. tend to `∞`. -/
theorem theorem7_parts_diverge {a : ℕ → ℝ} (h : IsSummable a) (hna : ¬ AbsSummable a) :
    (¬ IsSummable (posPart a) ∧ ¬ IsSummable (negPart a)) ∧
      (SeqLimInf (psum (posPart a)) ∧ SeqLimInf (psum (negPart a))) := by
  have h1 : ¬ IsSummable (posPart a) := by
    intro hp
    have hn : IsSummable (negPart a) :=
      (isSummable_congr fun n _ => by linarith [pos_sub_neg a n]).mp (hp.sub h)
    exact hna ((theorem5_parts a).mpr ⟨hp, hn⟩)
  have h2 : ¬ IsSummable (negPart a) := by
    intro hn
    have hp : IsSummable (posPart a) :=
      (isSummable_congr fun n _ => by linarith [pos_sub_neg a n]).mp (h.add hn)
    exact hna ((theorem5_parts a).mpr ⟨hp, hn⟩)
  exact ⟨⟨h1, h2⟩, (not_summable_iff_unbounded fun n _ => posPart_nonneg a n).mp h1,
    (not_summable_iff_unbounded fun n _ => negPart_nonneg a n).mp h2⟩

/-- A conditionally convergent series has terms `aᵢ ≥ 0` with arbitrarily large index. -/
theorem t7_hP {a : ℕ → ℝ} (h : IsSummable a) (hna : ¬ AbsSummable a) :
    ∀ k : ℕ, ∃ i, k < i ∧ 0 ≤ a i := by
  intro k
  by_contra hc
  push_neg at hc
  apply (theorem7_parts_diverge h hna).1.1
  refine (isSummable_congr_eventually k fun n hn => ?_).mpr t7_zero_summable
  unfold posPart; rw [if_neg (not_le.mpr (hc n hn))]

/-- A conditionally convergent series has terms `aⱼ < 0` with arbitrarily large index. -/
theorem t7_hQ {a : ℕ → ℝ} (h : IsSummable a) (hna : ¬ AbsSummable a) :
    ∀ k : ℕ, ∃ j, k < j ∧ a j < 0 := by
  intro k
  by_contra hc
  push_neg at hc
  apply (theorem7_parts_diverge h hna).1.2
  refine (isSummable_congr_eventually k fun n hn => ?_).mpr t7_zero_summable
  unfold negPart; split_ifs with h1
  · have := hc n hn; linarith
  · rfl

/-- An injective `f : ℕ → ℕ` tends to `∞`. -/
theorem t7_inj_tendsto {f : ℕ → ℕ} (hf : Function.Injective f) (M : ℕ) :
    ∃ N, ∀ n, N < n → M < f n := by
  have ht : Tendsto f atTop atTop := by
    have := hf.tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at this
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp ht (M + 1)).exists_forall_of_atTop
  exact ⟨N, fun n hn => hN n hn.le⟩

/-- If `g` vanishes strictly between `k` and `k'`, then `s_{k'} = s_k + g_{k'}`. -/
theorem t7_psum_gap {g : ℕ → ℝ} {k k' : ℕ} (hk : k < k')
    (hg : ∀ i, k < i → i < k' → g i = 0) : psum g k' = psum g k + g k' := by
  have h := psum_sub (a := g) hk.le
  rw [Finset.sum_eq_single_of_mem k' (by simp [hk])] at h
  · linarith
  · intro i hi hne
    simp only [Finset.mem_Ioc] at hi
    exact hg i hi.1 (lt_of_le_of_ne hi.2 hne)

section Greedy

variable {a : ℕ → ℝ} (hP : ∀ k : ℕ, ∃ i, k < i ∧ 0 ≤ a i) (hQ : ∀ k : ℕ, ∃ j, k < j ∧ a j < 0)
  (α : ℝ)

open Classical in
/-- The least index `i > k` with `aᵢ ≥ 0`. -/
noncomputable def t7_nextP (k : ℕ) : ℕ := Nat.find (hP k)

open Classical in
/-- The least index `j > k` with `aⱼ < 0`. -/
noncomputable def t7_nextQ (k : ℕ) : ℕ := Nat.find (hQ k)

theorem t7_nextP_spec (k : ℕ) : k < t7_nextP hP k ∧ 0 ≤ a (t7_nextP hP k) := by
  classical
  unfold t7_nextP; convert Nat.find_spec (hP k)

theorem t7_nextP_min {k i : ℕ} (h1 : k < i) (h2 : i < t7_nextP hP k) : a i < 0 := by
  classical
  unfold t7_nextP at h2
  have := Nat.find_min (hP k) (by convert h2)
  push_neg at this
  exact this h1

theorem t7_nextQ_spec (k : ℕ) : k < t7_nextQ hQ k ∧ a (t7_nextQ hQ k) < 0 := by
  classical
  unfold t7_nextQ; convert Nat.find_spec (hQ k)

theorem t7_nextQ_min {k j : ℕ} (h1 : k < j) (h2 : j < t7_nextQ hQ k) : 0 ≤ a j := by
  classical
  unfold t7_nextQ at h2
  have := Nat.find_min (hQ k) (by convert h2)
  push_neg at this
  exact this h1

/-- The state `(p, q, s)` after `n` steps of the greedy algorithm. -/
noncomputable def t7_st : ℕ → ℕ × ℕ × ℝ
  | 0 => (0, 0, 0)
  | n + 1 =>
    if (t7_st n).2.2 ≤ α then
      (t7_nextP hP (t7_st n).1, (t7_st n).2.1, (t7_st n).2.2 + a (t7_nextP hP (t7_st n).1))
    else
      ((t7_st n).1, t7_nextQ hQ (t7_st n).2.1, (t7_st n).2.2 + a (t7_nextQ hQ (t7_st n).2.1))

/-- The permutation: `f 0 = 0` and `f (n+1)` is the index chosen at step `n`. -/
noncomputable def t7_f : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (t7_st hP hQ α n).2.2 ≤ α then t7_nextP hP (t7_st hP hQ α n).1
      else t7_nextQ hQ (t7_st hP hQ α n).2.1

theorem t7_caseP (n : ℕ) (h : (t7_st hP hQ α n).2.2 ≤ α) :
    (t7_st hP hQ α (n + 1)).1 = t7_nextP hP (t7_st hP hQ α n).1 ∧
    (t7_st hP hQ α (n + 1)).2.1 = (t7_st hP hQ α n).2.1 ∧
    (t7_st hP hQ α (n + 1)).2.2 = (t7_st hP hQ α n).2.2 + a (t7_f hP hQ α (n + 1)) ∧
    t7_f hP hQ α (n + 1) = t7_nextP hP (t7_st hP hQ α n).1 := by
  simp only [t7_st, t7_f, if_pos h]; simp

theorem t7_caseQ (n : ℕ) (h : ¬ (t7_st hP hQ α n).2.2 ≤ α) :
    (t7_st hP hQ α (n + 1)).1 = (t7_st hP hQ α n).1 ∧
    (t7_st hP hQ α (n + 1)).2.1 = t7_nextQ hQ (t7_st hP hQ α n).2.1 ∧
    (t7_st hP hQ α (n + 1)).2.2 = (t7_st hP hQ α n).2.2 + a (t7_f hP hQ α (n + 1)) ∧
    t7_f hP hQ α (n + 1) = t7_nextQ hQ (t7_st hP hQ α n).2.1 := by
  simp only [t7_st, t7_f, if_neg h]; simp

/-- One step: the sum increases by the new term, which is `≥ 0` when `s ≤ α` and `< 0`
otherwise. -/
theorem t7_incr (n : ℕ) :
    (t7_st hP hQ α (n + 1)).2.2 = (t7_st hP hQ α n).2.2 + a (t7_f hP hQ α (n + 1)) ∧
    ((t7_st hP hQ α n).2.2 ≤ α → 0 ≤ a (t7_f hP hQ α (n + 1))) ∧
    (α < (t7_st hP hQ α n).2.2 → a (t7_f hP hQ α (n + 1)) < 0) := by
  by_cases h : (t7_st hP hQ α n).2.2 ≤ α
  · obtain ⟨h1, h2, h3, h4⟩ := t7_caseP hP hQ α n h
    refine ⟨h3, fun _ => ?_, fun h' => absurd h (not_le.mpr h')⟩
    rw [h4]; exact (t7_nextP_spec hP _).2
  · obtain ⟨h1, h2, h3, h4⟩ := t7_caseQ hP hQ α n h
    refine ⟨h3, fun h' => absurd h' h, fun _ => ?_⟩
    rw [h4]; exact (t7_nextQ_spec hQ _).2

/-- The partial sums of the rearranged series are the `s`-components of the state. -/
theorem t7_psum (n : ℕ) :
    psum (fun m => a (t7_f hP hQ α m)) n = (t7_st hP hQ α n).2.2 := by
  induction n with
  | zero => simp [psum, t7_st]
  | succ n ih => rw [psum_succ, ih, (t7_incr hP hQ α n).1]

/-- The invariant `s = ∑_{i ≤ p} aᵢ⁺ - ∑_{j ≤ q} aⱼ⁻`. -/
theorem t7_inv (n : ℕ) : (t7_st hP hQ α n).2.2 =
    psum (posPart a) (t7_st hP hQ α n).1 - psum (negPart a) (t7_st hP hQ α n).2.1 := by
  induction n with
  | zero => simp [psum, t7_st]
  | succ n ih =>
    by_cases h : (t7_st hP hQ α n).2.2 ≤ α
    · obtain ⟨h1, h2, h3, h4⟩ := t7_caseP hP hQ α n h
      rw [h1, h2, h3, h4, ih]
      obtain ⟨hs1, hs2⟩ := t7_nextP_spec hP (t7_st hP hQ α n).1
      rw [t7_psum_gap (g := posPart a) hs1 fun i hi1 hi2 => by
        unfold posPart; rw [if_neg (not_le.mpr (t7_nextP_min hP hi1 hi2))]]
      unfold posPart; rw [if_pos hs2]; ring
    · obtain ⟨h1, h2, h3, h4⟩ := t7_caseQ hP hQ α n h
      rw [h1, h2, h3, h4, ih]
      obtain ⟨hs1, hs2⟩ := t7_nextQ_spec hQ (t7_st hP hQ α n).2.1
      rw [t7_psum_gap (g := negPart a) hs1 fun i hi1 hi2 => by
        have := t7_nextQ_min hQ hi1 hi2
        unfold negPart; split_ifs with h5
        · linarith [le_antisymm h5 this]
        · rfl]
      unfold negPart; rw [if_pos hs2.le]; ring

/-- The image of `{1, …, n}` under `f` is `{i ≤ p : aᵢ ≥ 0} ∪ {j ≤ q : aⱼ < 0}` (indices `≥ 1`). -/
theorem t7_mem (n i : ℕ) :
    (∃ m, 1 ≤ m ∧ m ≤ n ∧ t7_f hP hQ α m = i) ↔
      (1 ≤ i ∧ ((i ≤ (t7_st hP hQ α n).1 ∧ 0 ≤ a i) ∨ (i ≤ (t7_st hP hQ α n).2.1 ∧ a i < 0))) := by
  induction n with
  | zero =>
    simp only [t7_st]
    constructor
    · rintro ⟨m, h1, h2, -⟩; omega
    · rintro ⟨h1, (⟨h2, -⟩ | ⟨h2, -⟩)⟩ <;> omega
  | succ n ih =>
    have hsplit : (∃ m, 1 ≤ m ∧ m ≤ n + 1 ∧ t7_f hP hQ α m = i) ↔
        ((∃ m, 1 ≤ m ∧ m ≤ n ∧ t7_f hP hQ α m = i) ∨ t7_f hP hQ α (n + 1) = i) := by
      constructor
      · rintro ⟨m, h1, h2, h3⟩
        rcases Nat.lt_or_ge m (n + 1) with hm | hm
        · exact Or.inl ⟨m, h1, by omega, h3⟩
        · right; rwa [show m = n + 1 by omega] at h3
      · rintro (⟨m, h1, h2, h3⟩ | h)
        · exact ⟨m, h1, by omega, h3⟩
        · exact ⟨n + 1, by omega, le_rfl, h⟩
    rw [hsplit, ih]
    by_cases h : (t7_st hP hQ α n).2.2 ≤ α
    · obtain ⟨h1, h2, h3, h4⟩ := t7_caseP hP hQ α n h
      rw [h1, h2, h4]
      obtain ⟨hs1, hs2⟩ := t7_nextP_spec hP (t7_st hP hQ α n).1
      constructor
      · rintro (⟨hi1, (⟨hi2, hi3⟩ | ⟨hi2, hi3⟩)⟩ | hi)
        · exact ⟨hi1, Or.inl ⟨by omega, hi3⟩⟩
        · exact ⟨hi1, Or.inr ⟨hi2, hi3⟩⟩
        · subst hi; exact ⟨by omega, Or.inl ⟨le_rfl, hs2⟩⟩
      · rintro ⟨hi1, (⟨hi2, hi3⟩ | ⟨hi2, hi3⟩)⟩
        · rcases lt_or_eq_of_le hi2 with hi | hi
          · by_cases hp : i ≤ (t7_st hP hQ α n).1
            · exact Or.inl ⟨hi1, Or.inl ⟨hp, hi3⟩⟩
            · have := t7_nextP_min hP (not_le.mp hp) hi; linarith
          · exact Or.inr hi.symm
        · exact Or.inl ⟨hi1, Or.inr ⟨hi2, hi3⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := t7_caseQ hP hQ α n h
      rw [h1, h2, h4]
      obtain ⟨hs1, hs2⟩ := t7_nextQ_spec hQ (t7_st hP hQ α n).2.1
      constructor
      · rintro (⟨hi1, (⟨hi2, hi3⟩ | ⟨hi2, hi3⟩)⟩ | hi)
        · exact ⟨hi1, Or.inl ⟨hi2, hi3⟩⟩
        · exact ⟨hi1, Or.inr ⟨by omega, hi3⟩⟩
        · subst hi; exact ⟨by omega, Or.inr ⟨le_rfl, hs2⟩⟩
      · rintro ⟨hi1, (⟨hi2, hi3⟩ | ⟨hi2, hi3⟩)⟩
        · exact Or.inl ⟨hi1, Or.inl ⟨hi2, hi3⟩⟩
        · rcases lt_or_eq_of_le hi2 with hi | hi
          · by_cases hq : i ≤ (t7_st hP hQ α n).2.1
            · exact Or.inl ⟨hi1, Or.inr ⟨hq, hi3⟩⟩
            · have := t7_nextQ_min hQ (not_le.mp hq) hi; linarith
          · exact Or.inr hi.symm

/-- The index chosen at step `n` has not been used before. -/
theorem t7_new (n m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ n) :
    t7_f hP hQ α m ≠ t7_f hP hQ α (n + 1) := by
  intro heq
  have hmem := (t7_mem hP hQ α n (t7_f hP hQ α (n + 1))).mp ⟨m, hm1, hm2, heq⟩
  by_cases h : (t7_st hP hQ α n).2.2 ≤ α
  · obtain ⟨h1, h2, h3, h4⟩ := t7_caseP hP hQ α n h
    obtain ⟨hs1, hs2⟩ := t7_nextP_spec hP (t7_st hP hQ α n).1
    rw [h4] at hmem
    rcases hmem with ⟨-, (⟨hi2, -⟩ | ⟨-, hi3⟩)⟩
    · omega
    · linarith
  · obtain ⟨h1, h2, h3, h4⟩ := t7_caseQ hP hQ α n h
    obtain ⟨hs1, hs2⟩ := t7_nextQ_spec hQ (t7_st hP hQ α n).2.1
    rw [h4] at hmem
    rcases hmem with ⟨-, (⟨-, hi3⟩ | ⟨hi2, -⟩)⟩
    · linarith
    · omega

theorem t7_f_pos (n : ℕ) : 1 ≤ t7_f hP hQ α (n + 1) := by
  by_cases h : (t7_st hP hQ α n).2.2 ≤ α
  · rw [(t7_caseP hP hQ α n h).2.2.2]
    have := (t7_nextP_spec hP (t7_st hP hQ α n).1).1; omega
  · rw [(t7_caseQ hP hQ α n h).2.2.2]
    have := (t7_nextQ_spec hQ (t7_st hP hQ α n).2.1).1; omega

theorem t7_f_injective : Function.Injective (t7_f hP hQ α) := by
  have key : ∀ m n, m < n → t7_f hP hQ α m ≠ t7_f hP hQ α n := by
    intro m n hmn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := t7_f_pos hP hQ α n
      show 0 ≠ _; omega
    · exact t7_new hP hQ α n m hm (by omega)
  intro m n h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key m n hlt h
  · exact key n m hlt h.symm

theorem t7_p_mono : Monotone fun n => (t7_st hP hQ α n).1 := by
  refine monotone_nat_of_le_succ fun n => ?_
  by_cases h : (t7_st hP hQ α n).2.2 ≤ α
  · rw [(t7_caseP hP hQ α n h).1]; exact (t7_nextP_spec hP _).1.le
  · rw [(t7_caseQ hP hQ α n h).1]

theorem t7_q_mono : Monotone fun n => (t7_st hP hQ α n).2.1 := by
  refine monotone_nat_of_le_succ fun n => ?_
  by_cases h : (t7_st hP hQ α n).2.2 ≤ α
  · rw [(t7_caseP hP hQ α n h).2.1]
  · rw [(t7_caseQ hP hQ α n h).2.1]; exact (t7_nextQ_spec hQ _).1.le

/-- Infinitely many steps take a term `≥ 0`. -/
theorem t7_infP (hneg : SeqLimInf (psum (negPart a))) (N : ℕ) :
    ∃ n, N ≤ n ∧ (t7_st hP hQ α n).2.2 ≤ α := by
  by_contra hc
  push_neg at hc
  have hp : ∀ k, (t7_st hP hQ α (N + k)).1 = (t7_st hP hQ α N).1 ∧
      k ≤ (t7_st hP hQ α (N + k)).2.1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hnot : ¬ (t7_st hP hQ α (N + k)).2.2 ≤ α := not_le.mpr (hc _ (by omega))
      obtain ⟨h1, h2, -, -⟩ := t7_caseQ hP hQ α (N + k) hnot
      have := (t7_nextQ_spec hQ (t7_st hP hQ α (N + k)).2.1).1
      rw [← add_assoc, h1, h2]
      exact ⟨ih.1, by omega⟩
  obtain ⟨M, hM⟩ := hneg (psum (posPart a) (t7_st hP hQ α N).1 - α)
  have h1 := hc (N + (M + 1)) (by omega)
  rw [t7_inv, (hp (M + 1)).1] at h1
  have := hM _ (show M < (t7_st hP hQ α (N + (M + 1))).2.1 by have := (hp (M + 1)).2; omega)
  linarith

/-- Infinitely many steps take a term `< 0`. -/
theorem t7_infQ (hpos : SeqLimInf (psum (posPart a))) (N : ℕ) :
    ∃ n, N ≤ n ∧ α < (t7_st hP hQ α n).2.2 := by
  by_contra hc
  push_neg at hc
  have hp : ∀ k, (t7_st hP hQ α (N + k)).2.1 = (t7_st hP hQ α N).2.1 ∧
      k ≤ (t7_st hP hQ α (N + k)).1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, -, -⟩ := t7_caseP hP hQ α (N + k) (hc _ (by omega))
      have := (t7_nextP_spec hP (t7_st hP hQ α (N + k)).1).1
      rw [← add_assoc, h1, h2]
      exact ⟨ih.1, by omega⟩
  obtain ⟨M, hM⟩ := hpos (α + psum (negPart a) (t7_st hP hQ α N).2.1)
  have h1 := hc (N + (M + 1)) (by omega)
  rw [t7_inv, (hp (M + 1)).1] at h1
  have := hM _ (show M < (t7_st hP hQ α (N + (M + 1))).1 by have := (hp (M + 1)).2; omega)
  linarith

theorem t7_p_unbdd (hneg : SeqLimInf (psum (negPart a))) (K : ℕ) :
    ∃ n, K ≤ (t7_st hP hQ α n).1 := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm1, hm2⟩ := t7_infP hP hQ α hneg n
    refine ⟨m + 1, ?_⟩
    rw [(t7_caseP hP hQ α m hm2).1]
    have := (t7_nextP_spec hP (t7_st hP hQ α m).1).1
    have := t7_p_mono hP hQ α hm1
    simp only at this
    omega

theorem t7_q_unbdd (hpos : SeqLimInf (psum (posPart a))) (K : ℕ) :
    ∃ n, K ≤ (t7_st hP hQ α n).2.1 := by
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm1, hm2⟩ := t7_infQ hP hQ α hpos n
    refine ⟨m + 1, ?_⟩
    rw [(t7_caseQ hP hQ α m (not_le.mpr hm2)).2.1]
    have := (t7_nextQ_spec hQ (t7_st hP hQ α m).2.1).1
    have := t7_q_mono hP hQ α hm1
    simp only at this
    omega

theorem t7_f_surjective (hpos : SeqLimInf (psum (posPart a)))
    (hneg : SeqLimInf (psum (negPart a))) : Function.Surjective (t7_f hP hQ α) := by
  intro i
  rcases Nat.eq_zero_or_pos i with hi | hi
  · exact ⟨0, by simp [t7_f, hi]⟩
  obtain ⟨n1, hn1⟩ := t7_p_unbdd hP hQ α hneg i
  obtain ⟨n2, hn2⟩ := t7_q_unbdd hP hQ α hpos i
  have hp := t7_p_mono hP hQ α (le_max_left n1 n2)
  have hq := t7_q_mono hP hQ α (le_max_right n1 n2)
  simp only at hp hq
  obtain ⟨m, -, -, hm⟩ := (t7_mem hP hQ α (max n1 n2) i).mpr ⟨hi, by
    rcases le_or_gt 0 (a i) with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩⟩
  exact ⟨m, hm⟩

/-- The greedy rearrangement sums to `α`. -/
theorem t7_sumsTo (hs : IsSummable a) (hpos : SeqLimInf (psum (posPart a)))
    (hneg : SeqLimInf (psum (negPart a))) : SumsTo (fun m => a (t7_f hP hQ α m)) α := by
  intro ε hε
  obtain ⟨M, hM⟩ := vanishing hs ε hε
  obtain ⟨N1, hN1⟩ := t7_inj_tendsto (t7_f_injective hP hQ α) M
  have hsmall : ∀ n, N1 ≤ n → |a (t7_f hP hQ α (n + 1))| < ε := fun n hn => by
    simpa using hM _ (hN1 _ (by omega))
  set s := fun n => (t7_st hP hQ α n).2.2 with hs_def
  have hL : ∀ n, N1 ≤ n → α - ε < s n → α - ε < s (n + 1) := by
    intro n hn h
    obtain ⟨h1, h2, h3⟩ := t7_incr hP hQ α n
    have := abs_lt.mp (hsmall n hn)
    simp only [hs_def] at h ⊢
    rw [h1]
    by_cases hc : (t7_st hP hQ α n).2.2 ≤ α
    · linarith [h2 hc]
    · linarith
  have hU : ∀ n, N1 ≤ n → s n < α + ε → s (n + 1) < α + ε := by
    intro n hn h
    obtain ⟨h1, h2, h3⟩ := t7_incr hP hQ α n
    have := abs_lt.mp (hsmall n hn)
    simp only [hs_def] at h ⊢
    rw [h1]
    by_cases hc : (t7_st hP hQ α n).2.2 ≤ α
    · linarith
    · linarith [h3 (not_le.mp hc)]
  obtain ⟨n1, hn1, hn1'⟩ := t7_infQ hP hQ α hpos N1
  obtain ⟨n2, hn2, hn2'⟩ := t7_infP hP hQ α hneg N1
  have hL0 : α - ε < s (n1 + 1) := by
    obtain ⟨h1, -, -⟩ := t7_incr hP hQ α n1
    have := abs_lt.mp (hsmall n1 hn1)
    simp only [hs_def]; rw [h1]; linarith
  have hU0 : s (n2 + 1) < α + ε := by
    obtain ⟨h1, h2, -⟩ := t7_incr hP hQ α n2
    have := abs_lt.mp (hsmall n2 hn2)
    simp only [hs_def]; rw [h1]; linarith
  have hLall : ∀ n, n1 + 1 ≤ n → α - ε < s n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hL0
    | succ n hn ih => exact hL n (by omega) ih
  have hUall : ∀ n, n2 + 1 ≤ n → s n < α + ε := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hU0
    | succ n hn ih => exact hU n (by omega) ih
  refine ⟨n1 + n2 + 1, fun n hn => ?_⟩
  show |psum (fun m => a (t7_f hP hQ α m)) n - α| < ε
  rw [t7_psum]
  have := hLall n (by omega)
  have := hUall n (by omega)
  simp only [hs_def] at *
  rw [abs_lt]; constructor <;> linarith

end Greedy

/-- **Theorem 7 (Riemann's rearrangement theorem).** If `∑ aₙ` converges but does not converge
absolutely, then for any number `α` there is a rearrangement `{bₙ}` of `{aₙ}` with
`∑ bₙ = α`. -/
theorem theorem7 {a : ℕ → ℝ} (h : IsSummable a) (hna : ¬ AbsSummable a) (α : ℝ) :
    ∃ b, IsRearrangement a b ∧ SumsTo b α := by
  have hP := t7_hP h hna
  have hQ := t7_hQ h hna
  obtain ⟨-, hpos, hneg⟩ := theorem7_parts_diverge h hna
  refine ⟨fun m => a (t7_f hP hQ α m), ⟨t7_f hP hQ α, rfl,
    ⟨t7_f_injective hP hQ α, t7_f_surjective hP hQ α hpos hneg⟩, fun n _ => rfl⟩,
    t7_sumsTo hP hQ α h hpos hneg⟩

/-!
# Chapter 23, second half of the text: rearrangements, products, Taylor series

* The paradoxical rearrangement of `1 - ½ + ⅓ - ⋯` (`paradox_perm`, `paradox_sum`, `paradox_ne`).
* **Theorem 8** (rearrangements of absolutely convergent series), **Theorem 9** (products of
  absolutely convergent series), the Cauchy product `cauchyProduct`.
* The Taylor series for `sin`, `cos`, `exp`, `arctan`, `log (1 + x)`, their special values and the
  formal term-by-term differentiation remarks.
-/

/-! ## Bridges between absolute summability and Mathlib's `Summable` -/

theorem t8_summable_of_abs {a : ℕ → ℝ} (h : AbsSummable a) : Summable (fun i => a (i + 1)) := by
  obtain ⟨l, hl⟩ := h
  have hb : ∀ n, psum (fun n => |a n|) n ≤ l := psum_le_ssum (fun n _ => abs_nonneg _) hl
  have : Summable (fun i => |a (i + 1)|) :=
    summable_of_sum_range_le (fun n => abs_nonneg _) (fun n => by
      have := hb n; rwa [psum_eq_range] at this)
  exact summable_abs_iff.mp this

theorem t8_abs_of_summable {a : ℕ → ℝ} (h : Summable (fun i => a (i + 1))) : AbsSummable a :=
  ⟨_, sumsTo_of_hasSum (summable_abs_iff.mpr h).hasSum⟩

theorem t8_hasSum {a : ℕ → ℝ} (h : AbsSummable a) : HasSum (fun i => a (i + 1)) (ssum a) := by
  have h1 := (t8_summable_of_abs h).hasSum
  rwa [ssum_eq (sumsTo_of_hasSum h1)]

theorem t8_ssum_eq_tsum {a : ℕ → ℝ} (h : AbsSummable a) : ssum a = ∑' i, a (i + 1) :=
  ssum_eq (sumsTo_of_hasSum (t8_summable_of_abs h).hasSum)

/-! ## The paradoxical rearrangement of `1 - ½ + ⅓ - ¼ + ⋯` -/

/-- The permutation `f` with `bₙ = a_{f(n)}` which turns `aₙ = (-1)^{n+1}/n` into
`b = 1, -½, -¼, ⅓, -⅙, -⅛, …`: `f(0) = 0`, `f(3m+1) = 2m+1`, `f(3m+2) = 4m+2`,
`f(3m+3) = 4m+4`. -/
def paradox_perm (n : ℕ) : ℕ :=
  if n % 3 = 1 then 2 * (n / 3) + 1 else if n % 3 = 2 then 4 * (n / 3) + 2 else 4 * (n / 3)

/-- The inverse permutation: `g(2m+1) = 3m+1`, `g(4m+2) = 3m+2`, `g(4m+4) = 3m+3` (`g 0 = 0`). -/
def t8_paradox_inv (k : ℕ) : ℕ :=
  if k % 2 = 1 then 3 * (k / 2) + 1 else if k % 4 = 2 then 3 * (k / 4) + 2 else 3 * (k / 4)

theorem t8_perm_1 (m : ℕ) : paradox_perm (3 * m + 1) = 2 * m + 1 := by
  unfold paradox_perm; split_ifs <;> omega

theorem t8_perm_2 (m : ℕ) : paradox_perm (3 * m + 2) = 4 * m + 2 := by
  unfold paradox_perm; split_ifs <;> omega

theorem t8_perm_3 (m : ℕ) : paradox_perm (3 * m + 3) = 4 * m + 4 := by
  unfold paradox_perm; split_ifs <;> omega

/-- The map `paradox_perm` is a bijection of `ℕ` (fixing `0`); its inverse is
`g(2m+1) = 3m+1`, `g(4m+2) = 3m+2`, `g(4m+4) = 3m+3`.

**Correction to Spivak:** the formulas displayed in the text, `f(2m+1) = 3m+1`, `f(4m) = 3m`,
`f(4m+2) = 3m+2` (with the descriptions "the terms `1, ⅓, ⅕, …` go into the 1st, 4th, 7th, …
places"), describe this *inverse* map, i.e. `aₙ = b_{f(n)}`; the map with `bₙ = a_{f(n)}`, as
the definition of rearrangement requires, is `paradox_perm`. -/
theorem paradox_perm_bijective : Function.Bijective paradox_perm := by
  have hl : ∀ n, t8_paradox_inv (paradox_perm n) = n := by
    intro n; unfold paradox_perm t8_paradox_inv; split_ifs <;> omega
  have hr : ∀ k, paradox_perm (t8_paradox_inv k) = k := by
    intro k; unfold paradox_perm t8_paradox_inv; split_ifs <;> omega
  exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

theorem paradox_perm_zero : paradox_perm 0 = 0 := by decide

/-- The alternating harmonic sequence `aₙ = (-1)^{n+1}/n`. -/
noncomputable abbrev t8_ah : ℕ → ℝ := alt fun n => 1 / (n : ℝ)

/-- `{bₙ} = 1, -½, -¼, ⅓, -⅙, -⅛, …` is a rearrangement of `{aₙ} = 1, -½, ⅓, -¼, …`. -/
theorem paradox_isRearrangement : IsRearrangement t8_ah (fun n => t8_ah (paradox_perm n)) :=
  ⟨paradox_perm, paradox_perm_zero, paradox_perm_bijective, fun _ _ => rfl⟩

theorem t8_ah_odd (m : ℕ) : t8_ah (2 * m + 1) = 1 / (2 * m + 1) := by
  simp [alt, pow_succ, pow_mul]

theorem t8_ah_even (m : ℕ) : t8_ah (2 * m + 2) = -(1 / (2 * m + 2)) := by
  simp [alt, pow_succ, pow_mul]

theorem t8_paradox_psum3 (m : ℕ) :
    psum (fun n => t8_ah (paradox_perm n)) (3 * m) = psum t8_ah (2 * m) / 2 := by
  induction m with
  | zero => simp [psum]
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring, psum_succ, psum_succ,
      show 3 * m + 1 + 1 = 3 * m + 2 by ring, psum_succ, ih, show 3 * m + 2 + 1 = 3 * m + 3 by ring,
      t8_perm_1, t8_perm_2, t8_perm_3, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, psum_succ,
      psum_succ, show 2 * m + 1 + 1 = 2 * m + 2 by ring, t8_ah_odd, t8_ah_even,
      show 4 * m + 2 = 2 * (2 * m) + 2 by ring, show 4 * m + 4 = 2 * (2 * m + 1) + 2 by ring,
      t8_ah_even, t8_ah_even]
    push_cast
    have h1 : (0:ℝ) < 2 * m + 1 := by positivity
    field_simp
    ring

/-- A sequence converges to `l` if its subsequences along `3m`, `3m+1`, `3m+2` do. -/
theorem t8_seqLim_mod3 {t : ℕ → ℝ} {l : ℝ} (h0 : SeqLim (fun m => t (3 * m)) l)
    (h1 : SeqLim (fun m => t (3 * m + 1)) l) (h2 : SeqLim (fun m => t (3 * m + 2)) l) :
    SeqLim t l := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := h0 ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨3 * (N0 + N1 + N2) + 3, fun n hn => ?_⟩
  have hn' : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hq : N0 + N1 + N2 < n / 3 := by omega
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
  · have := hN0 (n / 3) (by omega); rw [h, add_zero] at hn'; rw [hn']; exact this
  · have := hN1 (n / 3) (by omega); rw [h] at hn'; rw [hn']; exact this
  · have := hN2 (n / 3) (by omega); rw [h] at hn'; rw [hn']; exact this

theorem t8_ah_lim : SeqLim t8_ah 0 := by
  rw [seqLim_iff_tendsto]
  have h := (seqLim_iff_tendsto.mp lim_inv_nat)
  have : Tendsto (fun n => |t8_ah n|) atTop (𝓝 0) := by
    refine h.congr fun n => ?_
    simp [alt]
  exact tendsto_zero_iff_abs_tendsto_zero _ |>.mpr this

theorem t8_seqLim_comp {a : ℕ → ℝ} {l : ℝ} {φ : ℕ → ℕ} (hφ : ∀ n, n ≤ φ n) (h : SeqLim a l) :
    SeqLim (fun n => a (φ n)) l := by
  rw [seqLim_iff_tendsto] at h ⊢
  exact h.comp (tendsto_atTop_mono hφ tendsto_id)

/-- The rearranged series `1 - ½ - ¼ + ⅓ - ⅙ - ⅛ + ⋯` converges to `x/2`, where
`x = 1 - ½ + ⅓ - ¼ + ⋯`. -/
theorem paradox_sum :
    SumsTo (fun n => t8_ah (paradox_perm n)) (ssum t8_ah / 2) := by
  have hx : SeqLim (psum t8_ah) (ssum t8_ah) := sumsTo_ssum alt_harmonic_summable
  have hx2 : SeqLim (fun m => psum t8_ah (2 * m)) (ssum t8_ah) := by
    rw [seqLim_iff_tendsto] at hx ⊢
    exact hx.comp (tendsto_id.const_mul_atTop' (by norm_num))
  have h0 : SeqLim (fun m => psum (fun n => t8_ah (paradox_perm n)) (3 * m)) (ssum t8_ah / 2) := by
    simp only [t8_paradox_psum3]
    have := seqLim_const_mul (1 / 2) hx2
    convert this using 1
    · funext m; ring
    · ring
  have h1 : SeqLim (fun m => psum (fun n => t8_ah (paradox_perm n)) (3 * m + 1))
      (ssum t8_ah / 2) := by
    have := seqLim_add h0 (t8_seqLim_comp (φ := fun m => 2 * m + 1) (fun n => by omega) t8_ah_lim)
    rw [add_zero] at this
    exact seqLim_congr 0 (fun m _ => by rw [psum_succ, t8_perm_1]) this
  have h2 : SeqLim (fun m => psum (fun n => t8_ah (paradox_perm n)) (3 * m + 2))
      (ssum t8_ah / 2) := by
    have := seqLim_add h1 (t8_seqLim_comp (φ := fun m => 4 * m + 2) (fun n => by omega) t8_ah_lim)
    rw [add_zero] at this
    exact seqLim_congr 0 (fun m _ => by
      rw [show 3 * m + 2 = 3 * m + 1 + 1 by ring, psum_succ (n := 3 * m + 1),
        show 3 * m + 1 + 1 = 3 * m + 2 by ring, t8_perm_2]) this
  exact t8_seqLim_mod3 h0 h1 h2

/-- `x = 1 - ½ + ⅓ - ⋯ ≥ s₂ = ½` (by the bounds in the proof of Leibniz's Theorem). -/
theorem paradox_x_pos : 1 / 2 ≤ ssum t8_ah := by
  obtain ⟨x, hx, hb⟩ := theorem6 (a := fun n => 1 / (n : ℝ)) (fun n hn => by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by linarith); push_cast; linarith)
    (fun n _ => by positivity) lim_inv_nat
  rw [ssum_eq hx]
  have := (hb 1 0).1
  have h2 : psum (alt fun n => 1 / (n : ℝ)) (2 * 1) = 1 / 2 := by
    rw [show 2 * 1 = 0 + 1 + 1 by rfl, psum_succ, psum_succ]; simp [psum, alt]; norm_num
  linarith

/-- Hence the rearranged sum `x/2` is *not* `x`: rearranging a conditionally convergent series
can change its sum. -/
theorem paradox_ne : ssum (fun n => t8_ah (paradox_perm n)) ≠ ssum t8_ah := by
  rw [ssum_eq paradox_sum]
  have := paradox_x_pos
  intro h; linarith

/-! ## Theorem 8 -/

theorem t8_rearr_pos {f : ℕ → ℕ} (h0 : f 0 = 0) (hf : Function.Bijective f) (i : ℕ) :
    1 ≤ f (i + 1) := by
  by_contra h
  have : f (i + 1) = f 0 := by omega
  exact absurd (hf.1 this) (by omega)

/-- The permutation `i ↦ f(i+1) - 1` of `ℕ` induced by a rearrangement `f` (0-based indices). -/
def t8_shift (f : ℕ → ℕ) (i : ℕ) : ℕ := f (i + 1) - 1

theorem t8_shift_bij {f : ℕ → ℕ} (h0 : f 0 = 0) (hf : Function.Bijective f) :
    Function.Bijective (t8_shift f) := by
  refine ⟨fun i j hij => ?_, fun j => ?_⟩
  · unfold t8_shift at hij
    have := hf.1 (show f (i + 1) = f (j + 1) by
      have := t8_rearr_pos h0 hf i; have := t8_rearr_pos h0 hf j; omega)
    omega
  · obtain ⟨n, hn⟩ := hf.2 (j + 1)
    cases n with
    | zero => rw [h0] at hn; omega
    | succ n => exact ⟨n, by simp [t8_shift, hn]⟩

theorem t8_rearr_hasSum {a b : ℕ → ℝ} (hr : IsRearrangement a b) {l : ℝ}
    (h : HasSum (fun i => a (i + 1)) l) : HasSum (fun i => b (i + 1)) l := by
  obtain ⟨f, h0, hf, hb⟩ := hr
  have : (fun i => b (i + 1)) = (fun i => a (i + 1)) ∘ (Equiv.ofBijective _ (t8_shift_bij h0 hf)) := by
    funext i
    simp only [Function.comp_apply, Equiv.ofBijective_apply, t8_shift]
    rw [hb (i + 1) (by omega)]
    congr 1
    have := t8_rearr_pos h0 hf i
    omega
  rw [this, Equiv.hasSum_iff]; exact h

theorem t8_rearr_abs {a b : ℕ → ℝ} (hr : IsRearrangement a b) :
    IsRearrangement (fun n => |a n|) (fun n => |b n|) := by
  obtain ⟨f, h0, hf, hb⟩ := hr
  exact ⟨f, h0, hf, fun n hn => by simp only; rw [hb n hn]⟩

/-- **Theorem 8.** If `∑ aₙ` converges absolutely and `{bₙ}` is any rearrangement of `{aₙ}`, then
`∑ bₙ` also converges absolutely, and `∑ bₙ = ∑ aₙ`. -/
theorem theorem8 {a b : ℕ → ℝ} (ha : AbsSummable a) (hr : IsRearrangement a b) :
    AbsSummable b ∧ SumsTo b (ssum a) ∧ ssum b = ssum a := by
  have hb : AbsSummable b :=
    ⟨_, sumsTo_of_hasSum (t8_rearr_hasSum (t8_rearr_abs hr) (t8_summable_of_abs ha).abs.hasSum)⟩
  have hs : SumsTo b (ssum a) := sumsTo_of_hasSum (t8_rearr_hasSum hr (t8_hasSum ha))
  exact ⟨hb, hs, ssum_eq hs⟩

/-! ## Theorem 9 -/

/-- `{cₙ}` (`n ≥ 1`) contains each product `aᵢbⱼ` (`i, j ≥ 1`) exactly once: `cₙ = a_{e(n)₁} b_{e(n)₂}`
for a bijection `e` of `{n ≥ 1}` onto `{(i, j) : i, j ≥ 1}` (we also set `e 0 = (0, 0)`). -/
def IsProductArrangement (a b c : ℕ → ℝ) : Prop :=
  ∃ e : ℕ → ℕ × ℕ, e 0 = (0, 0) ∧ Set.BijOn e {n | 1 ≤ n} {p | 1 ≤ p.1 ∧ 1 ≤ p.2} ∧
    ∀ n ≥ 1, c n = a (e n).1 * b (e n).2

/-- The bijection `ℕ → ℕ × ℕ` (0-based) induced by a product arrangement. -/
def t8_pshift (e : ℕ → ℕ × ℕ) (i : ℕ) : ℕ × ℕ := ((e (i + 1)).1 - 1, (e (i + 1)).2 - 1)

theorem t8_pshift_bij {e : ℕ → ℕ × ℕ}
    (he : Set.BijOn e {n | 1 ≤ n} {p | 1 ≤ p.1 ∧ 1 ≤ p.2}) : Function.Bijective (t8_pshift e) := by
  have hm : ∀ i, 1 ≤ (e (i + 1)).1 ∧ 1 ≤ (e (i + 1)).2 := fun i =>
    he.mapsTo (show 1 ≤ i + 1 by omega)
  refine ⟨fun i j hij => ?_, fun p => ?_⟩
  · unfold t8_pshift at hij
    simp only [Prod.mk.injEq] at hij
    have hi := hm i; have hj := hm j
    have : e (i + 1) = e (j + 1) := Prod.ext (by omega) (by omega)
    have := he.injOn (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) this
    omega
  · obtain ⟨n, hn, hen⟩ := he.surjOn (show (p.1 + 1, p.2 + 1) ∈ {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2}
      by simp)
    simp only [Set.mem_setOf_eq] at hn
    refine ⟨n - 1, ?_⟩
    simp only [t8_pshift, show n - 1 + 1 = n by omega, hen]
    simp

/-- The product series `∑_{(i,j)} aᵢ bⱼ` over `ℕ × ℕ` (0-based) has sum `(∑ aₙ)(∑ bₙ)`. -/
theorem t8_prod_hasSum {a b : ℕ → ℝ} (ha : AbsSummable a) (hb : AbsSummable b) :
    HasSum (fun p : ℕ × ℕ => a (p.1 + 1) * b (p.2 + 1)) (ssum a * ssum b) := by
  have ha' : Summable (fun i => ‖a (i + 1)‖) := by
    simpa [Real.norm_eq_abs] using (t8_summable_of_abs ha).abs
  have hb' : Summable (fun i => ‖b (i + 1)‖) := by
    simpa [Real.norm_eq_abs] using (t8_summable_of_abs hb).abs
  have := (summable_mul_of_summable_norm ha' hb').hasSum
  rwa [← tsum_mul_tsum_of_summable_norm ha' hb', ← t8_ssum_eq_tsum ha, ← t8_ssum_eq_tsum hb] at this

theorem t8_prod_abs_summable {a b : ℕ → ℝ} (ha : AbsSummable a) (hb : AbsSummable b) :
    Summable (fun p : ℕ × ℕ => |a (p.1 + 1) * b (p.2 + 1)|) := by
  have ha' : Summable (fun i => ‖|a (i + 1)|‖) := by
    simpa [Real.norm_eq_abs] using (t8_summable_of_abs ha).abs
  have hb' : Summable (fun i => ‖|b (i + 1)|‖) := by
    simpa [Real.norm_eq_abs] using (t8_summable_of_abs hb).abs
  simpa [abs_mul] using summable_mul_of_summable_norm ha' hb'

/-- **Theorem 9.** If `∑ aₙ` and `∑ bₙ` converge absolutely, and `{cₙ}` is any sequence containing
each product `aᵢbⱼ` exactly once, then `∑ cₙ = ∑ aₙ · ∑ bₙ` (and `∑ cₙ` converges absolutely). -/
theorem theorem9 {a b c : ℕ → ℝ} (ha : AbsSummable a) (hb : AbsSummable b)
    (hc : IsProductArrangement a b c) : AbsSummable c ∧ SumsTo c (ssum a * ssum b) := by
  obtain ⟨e, he0, he, hce⟩ := hc
  have hm : ∀ i, 1 ≤ (e (i + 1)).1 ∧ 1 ≤ (e (i + 1)).2 := fun i =>
    he.mapsTo (show 1 ≤ i + 1 by omega)
  have hcomp : (fun i => c (i + 1)) =
      (fun p : ℕ × ℕ => a (p.1 + 1) * b (p.2 + 1)) ∘ (Equiv.ofBijective _ (t8_pshift_bij he)) := by
    funext i
    simp only [Function.comp_apply, Equiv.ofBijective_apply, t8_pshift]
    rw [hce (i + 1) (by omega)]
    have := hm i
    rw [show (e (i + 1)).1 - 1 + 1 = (e (i + 1)).1 by omega,
      show (e (i + 1)).2 - 1 + 1 = (e (i + 1)).2 by omega]
  refine ⟨t8_abs_of_summable ?_, sumsTo_of_hasSum ?_⟩
  · rw [hcomp, ← summable_abs_iff, show (fun x => |((fun p : ℕ × ℕ => a (p.1 + 1) * b (p.2 + 1)) ∘
      ⇑(Equiv.ofBijective _ (t8_pshift_bij he))) x|) = (fun p : ℕ × ℕ => |a (p.1 + 1) * b (p.2 + 1)|) ∘
      ⇑(Equiv.ofBijective _ (t8_pshift_bij he)) from rfl, Equiv.summable_iff]
    exact t8_prod_abs_summable ha hb
  · rw [hcomp, Equiv.hasSum_iff]; exact t8_prod_hasSum ha hb

/-- The *Cauchy product* `cₙ = a₁bₙ + a₂bₙ₋₁ + ⋯ + aₙb₁ = ∑_{k=1}^n a_k b_{n+1-k}` (the sums along
the diagonals of the array `aᵢbⱼ`, cf. Problem 8). -/
def cauchyProduct (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a k * b (n + 1 - k)

theorem t8_cauchy_eq (a b : ℕ → ℝ) (n : ℕ) :
    cauchyProduct a b (n + 1) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a (kl.1 + 1) * b (kl.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  show psum (fun k => a k * b (n + 1 + 1 - k)) (n + 1) = _
  rw [psum_eq_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only
  congr 2
  omega

/-- **Cauchy product (Mertens/Cauchy).** If `∑ aₙ` and `∑ bₙ` converge absolutely, then the
Cauchy product `∑ cₙ`, `cₙ = ∑_{k=1}^n a_k b_{n+1-k}`, converges absolutely and
`∑ cₙ = ∑ aₙ · ∑ bₙ`. -/
theorem cauchyProduct_sumsTo {a b : ℕ → ℝ} (ha : AbsSummable a) (hb : AbsSummable b) :
    AbsSummable (cauchyProduct a b) ∧ SumsTo (cauchyProduct a b) (ssum a * ssum b) := by
  have ha' : Summable (fun i => ‖a (i + 1)‖) := by
    simpa [Real.norm_eq_abs] using (t8_summable_of_abs ha).abs
  have hb' : Summable (fun i => ‖b (i + 1)‖) := by
    simpa [Real.norm_eq_abs] using (t8_summable_of_abs hb).abs
  have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb'
  have heq : (fun n => cauchyProduct a b (n + 1)) = fun n =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a (kl.1 + 1) * b (kl.2 + 1) :=
    funext (t8_cauchy_eq a b)
  refine ⟨t8_abs_of_summable ?_, sumsTo_of_hasSum ?_⟩
  · rw [heq]; exact hn.of_norm
  · rw [heq]
    have := hn.of_norm.hasSum
    rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb', ← t8_ssum_eq_tsum ha,
      ← t8_ssum_eq_tsum hb] at this

/-! ## Taylor series -/

theorem t8_hasSum_congr {f g : ℕ → ℝ} {l : ℝ} (h : HasSum f l) (e : ∀ i, g i = f i) :
    HasSum g l := by
  rwa [show g = f from funext e]

/-- `sin x = x - x³/3! + x⁵/5! - ⋯ = ∑_{n≥1} (-1)^{n+1} x^{2n-1}/(2n-1)!`. -/
theorem series_sin (x : ℝ) :
    SumsTo (fun n => (-1) ^ (n + 1) * x ^ (2 * n - 1) / ((2 * n - 1).factorial : ℝ)) (Real.sin x) := by
  apply sumsTo_of_hasSum
  refine t8_hasSum_congr (Real.hasSum_sin x) fun i => ?_
  beta_reduce
  rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  ring

/-- `cos x = 1 - x²/2! + x⁴/4! - ⋯ = ∑_{n≥1} (-1)^{n+1} x^{2n-2}/(2n-2)!`. -/
theorem series_cos (x : ℝ) :
    SumsTo (fun n => (-1) ^ (n + 1) * x ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) (Real.cos x) := by
  apply sumsTo_of_hasSum
  refine t8_hasSum_congr (Real.hasSum_cos x) fun i => ?_
  beta_reduce
  rw [show 2 * (i + 1) - 2 = 2 * i by omega]
  ring

/-- `eˣ = 1 + x/1! + x²/2! + ⋯ = ∑_{n≥1} x^{n-1}/(n-1)!`. -/
theorem series_exp (x : ℝ) :
    SumsTo (fun n => x ^ (n - 1) / ((n - 1).factorial : ℝ)) (Real.exp x) := by
  apply sumsTo_of_hasSum
  rw [Real.exp_eq_exp_ℝ]
  exact t8_hasSum_congr (NormedSpace.expSeries_div_hasSum_exp x) fun i => by simp

/-- The `arctan` terms `(-1)^{n+1} x^{2n-1}/(2n-1)`. -/
theorem t8_arctan_term (x : ℝ) (i : ℕ) :
    (-1) ^ (i + 1 + 1) * x ^ (2 * (i + 1) - 1) / (2 * ((i + 1 : ℕ) : ℝ) - 1) =
      (-1) ^ i * x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
  rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  push_cast; ring

theorem t8_arctan_one :
    SumsTo (fun n => (-1) ^ (n + 1) * (1:ℝ) ^ (2 * n - 1) / (2 * (n : ℝ) - 1)) (π / 4) := by
  rw [sumsTo_iff_tendsto]
  refine Real.tendsto_sum_pi_div_four.congr fun k => Finset.sum_congr rfl fun i _ => ?_
  rw [t8_arctan_term]; push_cast; ring

/-- `arctan x = x - x³/3 + x⁵/5 - ⋯ = ∑_{n≥1} (-1)^{n+1} x^{2n-1}/(2n-1)` for `|x| ≤ 1`. -/
theorem series_arctan {x : ℝ} (hx : |x| ≤ 1) :
    SumsTo (fun n => (-1) ^ (n + 1) * x ^ (2 * n - 1) / (2 * (n : ℝ) - 1)) (Real.arctan x) := by
  rcases hx.lt_or_eq with hx | hx
  · apply sumsTo_of_hasSum
    exact t8_hasSum_congr (Real.hasSum_arctan (x := x) (by rwa [Real.norm_eq_abs]))
      fun i => t8_arctan_term x i
  · rcases abs_eq (zero_le_one) |>.mp hx with h | h
    · subst h; rw [Real.arctan_one]; exact t8_arctan_one
    · subst h
      rw [Real.arctan_neg, Real.arctan_one]
      refine sumsTo_congr (fun n hn => ?_) (sumsTo_neg t8_arctan_one)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ (-1 : ℝ) (2 * k), pow_mul]
      simp [neg_div]

/-- The `log (1 + x)` terms `(-1)^{n+1} xⁿ/n` for `|x| < 1`. -/
theorem t8_log_hasSum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i => (-1) ^ (i + 1 + 1) * x ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) (Real.log (1 + x)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rwa [abs_neg])).neg
  rw [sub_neg_eq_add, neg_neg] at h
  refine t8_hasSum_congr h fun i => ?_
  beta_reduce
  rw [neg_pow]; push_cast; ring

/-- `log (1 + x)` for `|x| < 1`, as a Spivak sum. -/
theorem t8_series_log_lt {x : ℝ} (hx : |x| < 1) :
    SumsTo (fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)) (Real.log (1 + x)) :=
  sumsTo_of_hasSum (t8_log_hasSum hx)

/-- `log 2 = 1 - ½ + ⅓ - ¼ + ⋯` (proved with Abel's limit theorem). -/
theorem series_log_two : SumsTo (fun n => (-1) ^ (n + 1) / (n : ℝ)) (Real.log 2) := by
  set f : ℕ → ℝ := fun n => (-1) ^ (n + 1) / (n : ℝ) with hf
  obtain ⟨L, hL⟩ : IsSummable f := by
    refine (isSummable_congr fun n _ => ?_).mp alt_harmonic_summable
    simp [alt, hf, div_eq_mul_inv]
  have hL' := hL
  rw [seqLim_iff_tendsto] at hL'
  have hpart : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hL'.congr fun n => ?_
    rw [psum_eq_range, Finset.sum_range_succ']
    simp [hf]
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hpart
  have hlog : Tendsto (fun y => Real.log (1 + y)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : ContinuousAt (fun y => Real.log (1 + y)) 1 :=
      (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
    have h2 := this.tendsto
    norm_num at h2
    exact h2
  have hev : (fun y => ∑' n, f n * y ^ n) =ᶠ[𝓝[<] 1] (fun y => Real.log (1 + y)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with y hy
    have hy' : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have h := t8_log_hasSum hy'
    refine HasSum.tsum_eq ?_
    rw [← hasSum_nat_add_iff' 1]
    have e : ∑ i ∈ Finset.range 1, f i * y ^ i = 0 := by simp [hf]
    rw [e, sub_zero]
    refine t8_hasSum_congr h fun i => ?_
    simp only [hf]; push_cast; ring
  have := tendsto_nhds_unique_of_eventuallyEq habel hlog hev
  rw [this] at hL; exact hL

/-- `log (1 + x) = x - x²/2 + x³/3 - ⋯ = ∑_{n≥1} (-1)^{n+1} xⁿ/n` for `-1 < x ≤ 1`. -/
theorem series_log {x : ℝ} (hx1 : -1 < x) (hx2 : x ≤ 1) :
    SumsTo (fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)) (Real.log (1 + x)) := by
  rcases hx2.lt_or_eq with h | h
  · exact t8_series_log_lt (abs_lt.mpr ⟨hx1, h⟩)
  · subst h
    norm_num
    exact series_log_two


/-! ## Special values and remarks on the Taylor series -/

/-- `0 = π - π³/3! + π⁵/5! - π⁷/7! + ⋯` (the sine series at `x = π`). -/
theorem series_sin_pi :
    SumsTo (fun n => (-1) ^ (n + 1) * π ^ (2 * n - 1) / ((2 * n - 1).factorial : ℝ)) 0 := by
  simpa using series_sin π

/-- `e = 1 + 1/1! + 1/2! + 1/3! + ⋯` (the exponential series at `x = 1`). -/
theorem series_e : SumsTo (fun n => 1 / ((n - 1).factorial : ℝ)) (Real.exp 1) := by
  simpa using series_exp 1

/-- `π/4 = 1 - 1/3 + 1/5 - 1/7 + ⋯` (the arctangent series at `x = 1`). -/
theorem series_pi_div_four : SumsTo (fun n => (-1) ^ (n + 1) / (2 * (n : ℝ) - 1)) (π / 4) := by
  simpa using t8_arctan_one

/-- `log 2 = 1 - 1/2 + 1/3 - 1/4 + ⋯`, written with the `alt` notation of Leibniz's theorem. -/
theorem series_log_two' : SumsTo (alt fun n => 1 / (n : ℝ)) (Real.log 2) :=
  sumsTo_congr (fun n _ => by simp [alt, div_eq_mul_inv]) series_log_two

/-- At `x = -1` the series for `log (1 + x)` becomes `-1 - 1/2 - 1/3 - ⋯`, which diverges. -/
theorem series_log_neg_one_diverges :
    ¬ IsSummable (fun n => (-1) ^ (n + 1) * (-1 : ℝ) ^ n / (n : ℝ)) := by
  intro h
  apply harmonic_not_summable
  refine (isSummable_congr fun n _ => ?_).mp h.neg
  have e : (-1:ℝ) ^ (n + 1) * (-1) ^ n = -1 := by
    rw [← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]; norm_num
  rw [e]; ring

/-- If `|x| > 1` then `m ≤ |x|^m` for all large `m`. -/
theorem t8_nat_le_pow {x : ℝ} (hx : 1 < |x|) : ∃ M : ℕ, ∀ m ≥ M, (m : ℝ) ≤ |x| ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hx
  obtain ⟨M, hM⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists_forall_of_atTop
  refine ⟨M, fun m hm => ?_⟩
  have := hM m hm
  simp only [pow_one] at this
  rw [div_lt_one (pow_pos (by linarith) _)] at this
  exact this.le

/-- If a series has infinitely many terms of absolute value `≥ 1`, its terms do not tend to `0`,
so it diverges. -/
theorem t8_not_summable_of_frequently {a : ℕ → ℝ} (h : ∀ N, ∃ n ≥ N, 1 ≤ |a n|) :
    ¬ IsSummable a := by
  intro hs
  obtain ⟨N, hN⟩ := vanishing hs 1 one_pos
  obtain ⟨n, hn, h1⟩ := h (N + 1)
  have := hN n (by omega)
  simp only [sub_zero] at this
  linarith

/-- For `|x| > 1` the series for `log (1 + x)` does not converge (its terms do not tend to `0`). -/
theorem series_log_diverges {x : ℝ} (hx : 1 < |x|) :
    ¬ IsSummable (fun n => (-1) ^ (n + 1) * x ^ n / (n : ℝ)) := by
  obtain ⟨M, hM⟩ := t8_nat_le_pow hx
  refine t8_not_summable_of_frequently fun N => ⟨max N (M + 1), le_max_left _ _, ?_⟩
  set m := max N (M + 1)
  have hm : (0:ℝ) < m := by have : 1 ≤ m := by omega
                            exact_mod_cast this
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Nat.abs_cast,
    le_div_iff₀ hm, one_mul]
  exact hM m (by omega)

/-- For `|x| > 1` the series for `arctan x` does not converge (its terms do not tend to `0`). -/
theorem series_arctan_diverges {x : ℝ} (hx : 1 < |x|) :
    ¬ IsSummable (fun n => (-1) ^ (n + 1) * x ^ (2 * n - 1) / (2 * (n : ℝ) - 1)) := by
  obtain ⟨M, hM⟩ := t8_nat_le_pow hx
  refine t8_not_summable_of_frequently fun N => ⟨N + M + 1, by omega, ?_⟩
  have e : (2 * ((N + M + 1 : ℕ) : ℝ) - 1) = ((2 * (N + M + 1) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm : (0:ℝ) < ((2 * (N + M + 1) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 * (N + M + 1) - 1 := by omega
    exact_mod_cast this
  rw [e, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, Nat.abs_cast,
    le_div_iff₀ hm, one_mul]
  exact hM _ (by omega)

/-- Formal term-by-term differentiation of the sine series gives the cosine series: the
derivative of the `n`-th term `(-1)^{n+1} x^{2n-1}/(2n-1)!` is the `n`-th term
`(-1)^{n+1} x^{2n-2}/(2n-2)!` of the cosine series (`n ≥ 1`). -/
theorem sin_series_term_deriv (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    Chapter09.HasDerivAtPoint (fun x => (-1) ^ (n + 1) * x ^ (2 * n - 1) / ((2 * n - 1).factorial : ℝ)) x
      ((-1) ^ (n + 1) * x ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) := by
  apply Bridge.of_hasDerivAt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega]
  have := (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ (k + 1 + 1))).div_const
    ((2 * k + 1).factorial : ℝ))
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ (2 * k)]; push_cast
  field_simp

/-- Formal term-by-term differentiation of the cosine series gives `-sin`: the derivative of the
`(n+1)`-st term of the cosine series is minus the `n`-th term of the sine series (`n ≥ 1`), and the
first term (`1`) has derivative `0`. -/
theorem cos_series_term_deriv (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    Chapter09.HasDerivAtPoint
      (fun x => (-1) ^ (n + 1 + 1) * x ^ (2 * (n + 1) - 2) / ((2 * (n + 1) - 2).factorial : ℝ)) x
      (-((-1) ^ (n + 1) * x ^ (2 * n - 1) / ((2 * n - 1).factorial : ℝ))) := by
  apply Bridge.of_hasDerivAt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1 + 1) - 2 = 2 * k + 1 + 1 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have := (((hasDerivAt_pow (2 * k + 1 + 1) x).const_mul ((-1 : ℝ) ^ (k + 1 + 1 + 1))).div_const
    ((2 * k + 1 + 1).factorial : ℝ))
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ (2 * k + 1)]; push_cast
  field_simp
  ring

/-- Formal term-by-term differentiation of the exponential series reproduces it: the derivative
of the `(n+1)`-st term `xⁿ/n!` is the `n`-th term `x^{n-1}/(n-1)!` (`n ≥ 1`). -/
theorem exp_series_term_deriv (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    Chapter09.HasDerivAtPoint (fun x => x ^ (n + 1 - 1) / ((n + 1 - 1).factorial : ℝ)) x
      (x ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
  apply Bridge.of_hasDerivAt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ k]; push_cast
  field_simp

end Chapter23
end Spivak
