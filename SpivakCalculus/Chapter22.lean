/-
# Spivak, *Calculus*, Chapter 22: Infinite Sequences

A sequence is a function `ℕ → ℝ`; `SeqLim a l` is Spivak's definition of
`lim_{n→∞} aₙ = l`.  We prove the limit rules, the text's examples, the connection
with limits at `∞`, **Theorem 1** (sequential characterization of `lim_{x→c}`),
**Theorem 2** (bounded monotone sequences converge, by least upper bounds), the
**Lemma** (every sequence has a monotone subsequence, by Spivak's peak points), the
**Bolzano–Weierstrass Theorem**, and **Theorem 3** (Cauchy's criterion).
-/
import SpivakCalculus.Chapter18

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter22

open Set Chapter05 Chapter06 Real

/-- **Definition.** `{aₙ}` converges to `l`. -/
def SeqLim (a : ℕ → ℝ) (l : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ n, N < n → |a n - l| < ε

def Converges (a : ℕ → ℝ) : Prop := ∃ l, SeqLim a l

/-- `{aₙ}` approaches `∞`. -/
def SeqLimInf (a : ℕ → ℝ) : Prop := ∀ M : ℝ, ∃ N : ℕ, ∀ n, N < n → M < a n

theorem seqLim_unique {a : ℕ → ℝ} {l m : ℝ} (hl : SeqLim a l) (hm : SeqLim a m) : l = m := by
  by_contra hne
  have hε : 0 < |l - m| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨N₁, h₁⟩ := hl _ hε
  obtain ⟨N₂, h₂⟩ := hm _ hε
  have a1 := h₁ (N₁ + N₂ + 1) (by omega)
  have a2 := h₂ (N₁ + N₂ + 1) (by omega)
  have := abs_sub_le l (a (N₁ + N₂ + 1)) m
  rw [abs_sub_comm] at a1
  linarith

theorem seqLim_const (c : ℝ) : SeqLim (fun _ => c) c := fun ε hε => ⟨0, fun n _ => by simpa using hε⟩

/-! ## The limit rules -/

theorem seqLim_add {a b : ℕ → ℝ} {l m : ℝ} (ha : SeqLim a l) (hb : SeqLim b m) :
    SeqLim (fun n => a n + b n) (l + m) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have := h₁ n (lt_of_le_of_lt (le_max_left _ _) hn)
  have := h₂ n (lt_of_le_of_lt (le_max_right _ _) hn)
  calc |a n + b n - (l + m)| = |(a n - l) + (b n - m)| := by congr 1; ring
    _ ≤ |a n - l| + |b n - m| := abs_add_le _ _
    _ < ε := by linarith

theorem seqLim_bdd {a : ℕ → ℝ} {l : ℝ} (ha : SeqLim a l) : ∃ M, ∀ n, |a n| ≤ M := by
  obtain ⟨N, h⟩ := ha 1 one_pos
  refine ⟨max (|l| + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n => |a n|), fun n => ?_⟩
  by_cases hn : N < n
  · have := h n hn
    have := abs_sub_abs_le_abs_sub (a n) l
    exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (Finset.le_sup' (fun n => |a n|) (Finset.mem_range.mpr (by omega)))

theorem seqLim_mul {a b : ℕ → ℝ} {l m : ℝ} (ha : SeqLim a l) (hb : SeqLim b m) :
    SeqLim (fun n => a n * b n) (l * m) := by
  obtain ⟨K, hK⟩ := seqLim_bdd ha
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / (2 * (|m| + 1))) (by positivity)
  obtain ⟨N₂, h₂⟩ := hb (ε / (2 * (K + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e1 := h₁ n (lt_of_le_of_lt (le_max_left _ _) hn)
  have e2 := h₂ n (lt_of_le_of_lt (le_max_right _ _) hn)
  calc |a n * b n - l * m| = |a n * (b n - m) + m * (a n - l)| := by congr 1; ring
    _ ≤ |a n| * |b n - m| + |m| * |a n - l| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ K * (ε / (2 * (K + 1))) + |m| * (ε / (2 * (|m| + 1))) := by
        gcongr
        · exact hK n
    _ < ε := by
        have h1 : K * (ε / (2 * (K + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h2 : |m| * (ε / (2 * (|m| + 1))) < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg m]
        linarith

theorem seqLim_inv {b : ℕ → ℝ} {m : ℝ} (hb : SeqLim b m) (hm : m ≠ 0) :
    (∃ N : ℕ, ∀ n, N < n → b n ≠ 0) ∧ SeqLim (fun n => 1 / b n) (1 / m) := by
  have hm2 : 0 < |m| / 2 := by have := abs_pos.mpr hm; linarith
  obtain ⟨N₀, h₀⟩ := hb _ hm2
  have hbig : ∀ n, N₀ < n → |m| / 2 < |b n| := fun n hn => by
    have := h₀ n hn
    have := abs_sub_abs_le_abs_sub m (b n)
    rw [abs_sub_comm] at this
    linarith
  refine ⟨⟨N₀, fun n hn h => by have := hbig n hn; rw [h, abs_zero] at this; linarith⟩, ?_⟩
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hb (ε * |m| ^ 2 / 2) (by have := abs_pos.mpr hm; positivity)
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hb1 := hbig n (lt_of_le_of_lt (le_max_left _ _) hn)
  have e := h₁ n (lt_of_le_of_lt (le_max_right _ _) hn)
  have hbn : b n ≠ 0 := fun h => by rw [h, abs_zero] at hb1; linarith
  have hmpos := abs_pos.mpr hm
  rw [show 1 / b n - 1 / m = (m - b n) / (b n * m) by field_simp, abs_div, abs_mul,
    div_lt_iff₀ (by positivity), abs_sub_comm]
  calc |b n - m| < ε * |m| ^ 2 / 2 := e
    _ = ε * (|m| / 2 * |m|) := by ring
    _ ≤ ε * (|b n| * |m|) := by gcongr

theorem seqLim_div {a b : ℕ → ℝ} {l m : ℝ} (ha : SeqLim a l) (hb : SeqLim b m) (hm : m ≠ 0) :
    SeqLim (fun n => a n / b n) (l / m) := by
  have := seqLim_mul ha (seqLim_inv hb hm).2
  convert this using 1
  · funext n; rw [div_eq_mul_one_div]
  · rw [div_eq_mul_one_div]

/-- Changing finitely many terms does not change the limit. -/
theorem seqLim_congr {a b : ℕ → ℝ} {l : ℝ} (N : ℕ) (h : ∀ n, N < n → a n = b n)
    (ha : SeqLim a l) : SeqLim b l := by
  intro ε hε
  obtain ⟨M, hM⟩ := ha ε hε
  exact ⟨max N M, fun n hn => by
    rw [← h n (lt_of_le_of_lt (le_max_left _ _) hn)]; exact hM n (lt_of_le_of_lt (le_max_right _ _) hn)⟩

/-! ## Examples -/

theorem lim_inv_nat : SeqLim (fun n => 1 / (n : ℝ)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg N) hn'
  rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hnpos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-- `√(n+1) - √n → 0`, since `√(n+1) - √n = 1/(√(n+1) + √n) < 1/√n`. -/
theorem lim_sqrt_diff : SeqLim (fun n => Real.sqrt (n + 1) - Real.sqrt n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (Nat.cast_nonneg N) hn'
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hs1 : Real.sqrt n < Real.sqrt (n + 1) := Real.sqrt_lt_sqrt hnpos.le (by linarith)
  have e : Real.sqrt (n + 1) - Real.sqrt n = 1 / (Real.sqrt (n + 1) + Real.sqrt n) := by
    field_simp
    have := Real.sq_sqrt (show (0:ℝ) ≤ n + 1 by positivity)
    have := Real.sq_sqrt hnpos.le
    nlinarith
  show |Real.sqrt (n + 1) - Real.sqrt n - 0| < ε
  rw [sub_zero, abs_of_pos (by linarith), e, div_lt_iff₀ (by linarith)]
  -- `ε √n > 1` because `n > 1/ε²`
  have : 1 < ε * Real.sqrt n := by
    have h1 : 1 / ε ^ 2 < n := lt_trans hN hn'
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : (ε * Real.sqrt n) ^ 2 = ε ^ 2 * n := by rw [mul_pow, Real.sq_sqrt hnpos.le]
    nlinarith [sq_nonneg (ε * Real.sqrt n - 1), mul_pos hε hs]
  nlinarith

/-- `(3n³ + 7n² + 1)/(4n³ - 8n + 63) → 3/4`. -/
theorem lim_rational :
    SeqLim (fun n => (3 * (n : ℝ) ^ 3 + 7 * n ^ 2 + 1) / (4 * n ^ 3 - 8 * n + 63)) (3 / 4) := by
  have h1 := lim_inv_nat
  have h2 := seqLim_mul h1 h1
  have h3 := seqLim_mul h2 h1
  simp only [mul_zero] at h2 h3
  have hnum : SeqLim (fun n => 3 + 7 * (1 / (n : ℝ)) + 1 * ((1 / (n : ℝ)) * (1 / n) * (1 / n))) 3 := by
    have := seqLim_add (seqLim_add (seqLim_const 3) (seqLim_mul (seqLim_const 7) h1))
      (seqLim_mul (seqLim_const 1) h3)
    simpa using this
  have hden : SeqLim (fun n => 4 - 8 * ((1 / (n : ℝ)) * (1 / n)) + 63 * ((1 / (n : ℝ)) * (1 / n) * (1 / n))) 4 := by
    have := seqLim_add (seqLim_add (seqLim_const 4) (seqLim_mul (seqLim_const (-8)) h2))
      (seqLim_mul (seqLim_const 63) h3)
    simp at this
    convert this using 2 with n
    ring
  have := seqLim_div hnum hden (by norm_num)
  refine seqLim_congr 1 (fun n hn => ?_) this
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (show (0:ℝ) < n by linarith).ne'
  show (3 + 7 * (1 / (n : ℝ)) + 1 * (1 / (n : ℝ) * (1 / n) * (1 / n))) /
      (4 - 8 * (1 / (n : ℝ) * (1 / n)) + 63 * (1 / (n : ℝ) * (1 / n) * (1 / n))) =
    (3 * (n : ℝ) ^ 3 + 7 * n ^ 2 + 1) / (4 * n ^ 3 - 8 * n + 63)
  have hd : (4 * (n : ℝ) ^ 3 - 8 * n + 63) ≠ 0 := by
    have hpos : 0 < 4 * (n : ℝ) ^ 3 - 8 * n + 63 := by
      rcases le_or_gt (n : ℝ) 2 with h | h
      · nlinarith [pow_pos (show (0:ℝ) < n by linarith) 3]
      · nlinarith [mul_pos (show (0:ℝ) < n by linarith) (show (0:ℝ) < (n : ℝ) ^ 2 - 2 by nlinarith)]
    exact hpos.ne'
  field_simp

/-- If `f(x) → l` as `x → ∞`, then `f(n) → l`. -/
theorem seqLim_of_atTop {f : ℝ → ℝ} {l : ℝ} (hf : ApproachesAtTop f l) : SeqLim (fun n => f n) l := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt N
  exact ⟨M, fun n hn => hN n (lt_trans hM (by exact_mod_cast hn))⟩

/-- The piecewise linear function through the points `(n, aₙ)`. -/
noncomputable def interp (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (a (⌊x⌋₊ + 1) - a ⌊x⌋₊) * (x - ⌊x⌋₊) + a ⌊x⌋₊

/-- `lim aₙ = l` iff `lim_{x→∞} f(x) = l` for the interpolating function `f`. -/
theorem seqLim_iff_interp (a : ℕ → ℝ) (l : ℝ) : SeqLim a l ↔ ApproachesAtTop (interp a) l := by
  constructor
  · intro ha ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N + 1, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by have : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
    set k := ⌊x⌋₊
    have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx0
    have hk2 : x < k + 1 := Nat.lt_floor_add_one x
    have hkN : N < k := by
      have : N + 1 ≤ k := Nat.le_floor (by push_cast; linarith)
      omega
    have h1 := hN k hkN
    have h2 := hN (k + 1) (by omega)
    have ht0 : 0 ≤ x - k := by linarith
    have ht1 : x - k ≤ 1 := by linarith
    show |(a (k + 1) - a k) * (x - k) + a k - l| < ε
    have e : (a (k + 1) - a k) * (x - k) + a k - l = (x - k) * (a (k + 1) - l) + (1 - (x - k)) * (a k - l) := by ring
    rw [e]
    calc |(x - k) * (a (k + 1) - l) + (1 - (x - k)) * (a k - l)|
        ≤ (x - k) * |a (k + 1) - l| + (1 - (x - k)) * |a k - l| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (show (0:ℝ) ≤ 1 - (x - k) by linarith)]
      _ < ε := by
          rcases ht0.lt_or_eq with h | h
          · nlinarith
          · rw [← h]; simp; linarith
  · intro hf
    have := seqLim_of_atTop hf
    refine seqLim_congr 0 (fun n _ => ?_) this
    simp [interp]

/-- `aⁿ → 0` for `|a| < 1`. -/
theorem lim_pow_small {a : ℝ} (ha : |a| < 1) : SeqLim (fun n => a ^ n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero, abs_pow]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (abs_nonneg a) ha.le hn.le) hN

/-- `aⁿ → ∞` for `a > 1`, and `-aⁿ → -∞`. -/
theorem lim_pow_big {a : ℝ} (ha : 1 < a) : SeqLimInf (fun n => a ^ n) := by
  intro M
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M ha
  exact ⟨N, fun n hn => lt_of_lt_of_le hN (pow_le_pow_right₀ ha.le hn.le)⟩

/-- For `a < -1`, `aⁿ` has no limit, not even in the extended sense. -/
theorem lim_pow_neg_diverges {a : ℝ} (ha : a < -1) :
    ¬ Converges (fun n => a ^ n) ∧ ¬ SeqLimInf (fun n => a ^ n) ∧ ¬ SeqLimInf (fun n => -a ^ n) := by
  have hodd : ∀ n : ℕ, a ^ (2 * n + 1) < -1 := fun n => by
    rw [pow_succ, pow_mul]
    have : 1 ≤ (a ^ 2) ^ n := one_le_pow₀ (by nlinarith)
    nlinarith
  have heven : ∀ n : ℕ, 1 ≤ a ^ (2 * n) := fun n => by rw [pow_mul]; exact one_le_pow₀ (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := hl 1 one_pos
    have h1 := hN (2 * N + 1) (by omega)
    have h2 := hN (2 * N + 2) (by omega)
    have := hodd N
    have := heven (N + 1)
    rw [show 2 * (N + 1) = 2 * N + 2 by ring] at this
    rw [abs_lt] at h1 h2
    linarith
  · intro h
    obtain ⟨N, hN⟩ := h 0
    have := hN (2 * N + 1) (by omega)
    linarith [hodd N]
  · intro h
    obtain ⟨N, hN⟩ := h 0
    have := hN (2 * N + 2) (by omega)
    have h2 := heven (N + 1)
    rw [show 2 * (N + 1) = 2 * N + 2 by ring] at h2
    linarith

/-! ## Theorem 1: limits of functions via sequences -/

/-- **Theorem 1.** `lim_{x→c} f(x) = l` iff `f(aₙ) → l` for every sequence `aₙ → c` with
`aₙ ≠ c`. -/
theorem theorem1 {f : ℝ → ℝ} {c l : ℝ} :
    ApproachesLimit f c l ↔ ∀ a : ℕ → ℝ, (∀ n, a n ≠ c) → SeqLim a c → SeqLim (fun n => f (a n)) l := by
  constructor
  · intro hf a hne ha ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    obtain ⟨N, hN⟩ := ha δ hδ
    exact ⟨N, fun n hn => h (a n) (abs_pos.mpr (sub_ne_zero.mpr (hne n))) (hN n hn)⟩
  · intro h
    by_contra hf
    unfold ApproachesLimit at hf
    push_neg at hf
    obtain ⟨ε, hε, hbad⟩ := hf
    -- choose `xₙ` with `0 < |xₙ - c| < 1/(n+1)` and `|f(xₙ) - l| ≥ ε`
    have hx : ∀ n : ℕ, ∃ x, 0 < |x - c| ∧ |x - c| < 1 / (n + 1) ∧ ε ≤ |f x - l| := fun n => by
      obtain ⟨x, h0, h1, h2⟩ := hbad (1 / (n + 1)) (by positivity)
      exact ⟨x, h0, h1, h2⟩
    choose x hx0 hx1 hx2 using hx
    have hconv : SeqLim x c := by
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun n hn => ?_⟩
      have hn' : (N : ℝ) < n := by exact_mod_cast hn
      calc |x n - c| < 1 / (n + 1) := hx1 n
        _ < η := by
          rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hη] at hN; nlinarith
    obtain ⟨N, hN⟩ := h x (fun n h' => by have := hx0 n; rw [h', sub_self, abs_zero] at this; linarith)
      hconv ε hε
    have := hN (N + 1) (by omega)
    linarith [hx2 (N + 1)]

/-- Examples from the text: `sin(13 + 1/n²) → sin 13`, `cos(sin(1 + (-1)ⁿ/n)) → cos(sin 1)`. -/
theorem examples_theorem1 :
    SeqLim (fun n => Real.sin (13 + 1 / (n : ℝ) ^ 2)) (Real.sin 13) ∧
      SeqLim (fun n => Real.cos (Real.sin (1 + (-1) ^ n / (n : ℝ)))) (Real.cos (Real.sin 1)) := by
  have hc : ∀ g : ℝ → ℝ, Continuous g → ∀ c, ∀ a : ℕ → ℝ, SeqLim a c → SeqLim (fun n => g (a n)) (g c) := by
    intro g hg c a ha ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hg c ε hε
    obtain ⟨N, hN⟩ := ha δ hδ
    exact ⟨N, fun n hn => by have := h (a n) (by rw [Real.dist_eq]; exact hN n hn); rwa [Real.dist_eq] at this⟩
  have h1 := lim_inv_nat
  constructor
  · have := seqLim_add (seqLim_const 13) (seqLim_mul h1 h1)
    simp only [mul_zero, add_zero] at this
    have := hc Real.sin Real.continuous_sin 13 _ this
    refine seqLim_congr 0 (fun n _ => ?_) this
    show Real.sin (13 + 1 / (n : ℝ) * (1 / n)) = Real.sin (13 + 1 / (n : ℝ) ^ 2)
    congr 1; ring
  · have hpm : SeqLim (fun n => (-1 : ℝ) ^ n / n) 0 := by
      intro ε hε
      obtain ⟨N, hN⟩ := h1 ε hε
      refine ⟨N, fun n hn => ?_⟩
      have e : |(-1 : ℝ) ^ n / n| = |1 / (n : ℝ)| := by
        rw [abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow]
      have := hN n hn
      show |(-1 : ℝ) ^ n / n - 0| < ε
      rw [sub_zero, e]
      rwa [sub_zero] at this
    have := seqLim_add (seqLim_const 1) hpm
    rw [add_zero] at this
    exact hc (fun x => Real.cos (Real.sin x)) (Real.continuous_cos.comp Real.continuous_sin) 1 _ this

/-! ## Theorem 2, the Lemma, Bolzano–Weierstrass, Theorem 3 -/

/-- **Theorem 2.** A nondecreasing sequence bounded above converges (to its least upper bound). -/
theorem theorem2 {a : ℕ → ℝ} (hmono : Monotone a) (hbdd : ∃ M, ∀ n, a n ≤ M) :
    SeqLim a (sSup (range a)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hB : BddAbove (range a) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (range_nonempty a)
    (show sSup (range a) - ε < sSup (range a) by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hmono hn.le
  have h2 : a n ≤ sSup (range a) := le_csSup hB ⟨n, rfl⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

theorem theorem2' {a : ℕ → ℝ} (hmono : Antitone a) (hbdd : ∃ M, ∀ n, M ≤ a n) : Converges a := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨l, hl⟩ : Converges (fun n => -a n) :=
    ⟨_, theorem2 (fun m n h => neg_le_neg (hmono h)) ⟨-M, fun n => by linarith [hM n]⟩⟩
  refine ⟨-l, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hl ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [show a n - -l = -(-a n - l) by ring, abs_neg]; exact this

/-- The harmonic partial sums `1 + 1/2 + ⋯ + 1/n` are not bounded above (Spivak's
question after Theorem 2): `H(2ᵏ) ≥ 1 + k/2`. -/
theorem harmonic_unbounded : ¬ ∃ M, ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤ M := by
  have key : ∀ k : ℕ, (k : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ k), 1 / ((i : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_two, Finset.sum_range_add]
      have : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range (2 ^ k), 1 / ((↑(2 ^ k + i) : ℝ) + 1) := by
        calc (1 / 2 : ℝ) = ∑ _i ∈ Finset.range (2 ^ k), 1 / (2 * (2:ℝ) ^ k) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
          _ ≤ _ := Finset.sum_le_sum fun i hi => by
              have hi' : (i : ℝ) + 1 ≤ 2 ^ k := by
                have := Finset.mem_range.mp hi; exact_mod_cast this
              apply one_div_le_one_div_of_le (by positivity)
              push_cast; linarith
      push_cast at this ⊢
      linarith
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  have := key k
  have := hM (2 ^ k)
  linarith

/-- `n` is a **peak point** if `aₘ < aₙ` for all `m > n`. -/
def IsPeak (a : ℕ → ℝ) (n : ℕ) : Prop := ∀ m, n < m → a m < a n

/-- **Lemma.** Every sequence has a nondecreasing or a nonincreasing subsequence. -/
theorem lemma_monotone_subseq (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (a ∘ φ) ∨ Antitone (a ∘ φ)) := by
  classical
  by_cases hinf : ∀ N, ∃ n, N < n ∧ IsPeak a n
  · -- Case 1: infinitely many peak points
    choose g hg using hinf
    let φ : ℕ → ℕ := fun k => g^[k + 1] 0
    have hsucc : ∀ k, φ (k + 1) = g (φ k) := fun k => by
      simp only [φ]; rw [Function.iterate_succ_apply']
    have hpk : ∀ k, IsPeak a (φ k) := fun k => by
      cases k with
      | zero => simpa [φ] using (hg 0).2
      | succ k => rw [hsucc]; exact (hg (φ k)).2
    have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => by rw [hsucc]; exact (hg (φ k)).1
    refine ⟨φ, hφ, Or.inr (antitone_nat_of_succ_le fun k => ?_)⟩
    exact (hpk k (φ (k + 1)) (hφ (Nat.lt_succ_self k))).le
  · -- Case 2: finitely many; start beyond them and keep stepping up
    push_neg at hinf
    obtain ⟨N, hN⟩ := hinf
    have hstep : ∀ n, N < n → ∃ m, n < m ∧ a n ≤ a m := fun n hn => by
      by_contra h
      push_neg at h
      exact hN n hn fun m hm => h m hm
    choose g hg using hstep
    have hgN : ∀ n (hn : N < n), N < g n hn := fun n hn => lt_trans hn (hg n hn).1
    let G : {n // N < n} → {n // N < n} := fun p => ⟨g p.1 p.2, hgN p.1 p.2⟩
    let ψ : ℕ → {n // N < n} := fun k => G^[k] ⟨N + 1, by omega⟩
    have hsucc : ∀ k, ψ (k + 1) = G (ψ k) := fun k => by
      simp only [ψ]; rw [Function.iterate_succ_apply']
    refine ⟨fun k => (ψ k).1, strictMono_nat_of_lt_succ fun k => ?_,
      Or.inl (monotone_nat_of_le_succ fun k => ?_)⟩
    · show (ψ k).1 < (ψ (k + 1)).1
      rw [hsucc]; exact (hg (ψ k).1 (ψ k).2).1
    · show a (ψ k).1 ≤ a (ψ (k + 1)).1
      rw [hsucc]; exact (hg (ψ k).1 (ψ k).2).2

/-- **The Bolzano–Weierstrass Theorem.** Every bounded sequence has a convergent subsequence. -/
theorem bolzano_weierstrass {a : ℕ → ℝ} (hbdd : ∃ M, ∀ n, |a n| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges (a ∘ φ) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨φ, hφ, hmono | hanti⟩ := lemma_monotone_subseq a
  · exact ⟨φ, hφ, _, theorem2 hmono ⟨M, fun n => (le_abs_self _).trans (hM _)⟩⟩
  · exact ⟨φ, hφ, theorem2' hanti ⟨-M, fun n => by have := hM (φ n); simp only [Function.comp]; linarith [neg_abs_le (a (φ n))]⟩⟩

/-- **Definition.** A Cauchy sequence. -/
def IsCauchy (a : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ m n, N < m → N < n → |a n - a m| < ε

/-- **Theorem 3.** A sequence converges iff it is a Cauchy sequence. -/
theorem theorem3 (a : ℕ → ℝ) : Converges a ↔ IsCauchy a := by
  constructor
  · rintro ⟨l, hl⟩ ε hε
    obtain ⟨N, hN⟩ := hl (ε / 2) (by linarith)
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 := hN n hn
    have h2 := hN m hm
    calc |a n - a m| = |(a n - l) - (a m - l)| := by congr 1; ring
      _ ≤ |a n - l| + |a m - l| := abs_sub _ _
      _ < ε := by linarith
  · intro hc
    -- a Cauchy sequence is bounded
    obtain ⟨N, hN⟩ := hc 1 one_pos
    have hbdd : ∃ M, ∀ n, |a n| ≤ M := by
      refine ⟨max (|a (N + 1)| + 1) ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun n => |a n|), fun n => ?_⟩
      by_cases hn : N < n
      · have := hN (N + 1) n (by omega) hn
        have := abs_sub_abs_le_abs_sub (a n) (a (N + 1))
        exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (Finset.le_sup' (fun n => |a n|) (Finset.mem_range.mpr (by omega)))
    obtain ⟨φ, hφ, l, hl⟩ := bolzano_weierstrass hbdd
    -- a Cauchy sequence with a convergent subsequence converges
    refine ⟨l, fun ε hε => ?_⟩
    obtain ⟨N₁, h₁⟩ := hc (ε / 2) (by linarith)
    obtain ⟨N₂, h₂⟩ := hl (ε / 2) (by linarith)
    refine ⟨N₁, fun n hn => ?_⟩
    set k := max N₁ N₂ + 1
    have hk : N₁ < φ k := by have := hφ.id_le k; simp only [id] at this; omega
    have e1 := h₁ (φ k) n hk hn
    have e2 := h₂ k (by omega)
    simp only [Function.comp] at e2
    calc |a n - l| = |(a n - a (φ k)) + (a (φ k) - l)| := by congr 1; ring
      _ ≤ |a n - a (φ k)| + |a (φ k) - l| := abs_add_le _ _
      _ < ε := by linarith

end Chapter22
end Spivak
