/-
# Spivak, *Calculus*, 4th edition, Chapter 22: the new and changed problems

The 4th edition's Chapter 22 (Infinite Sequences, pp. 452–470) has exactly the same text as
the 3rd edition and the same 33 problems in the same order; see `docs/fourth/chapter22.md`
for the full concordance.  A handful of statements were altered, and this file covers all of
them:

* **Problem 11(b)** (changed): the hypothesis "each `aₙ > 0`" becomes "**some** `aₙ > 0`"
  (`problem11_b`).
* **Problem 14(b)** (changed): Newton's method is now indexed from `x₁`, and the conclusion is
  the *strict* chain `x₁ > x₂ > x₃ > ⋯ > c` (`problem14_b`, with `newton_tangent_below_strict`);
  14(d) additionally records `m = f'(c)` (`problem14_d_inf`).
* **Problem 17** (new part + changed part): (a) is new — `aₙ₊₁ - aₙ → l` implies `aₙ/n → l`
  (`problem17_a`); (b) generalizes the 3rd edition's Problem 17 from the limit `0` to an
  arbitrary limit `l` (`problem17_b`).
* **Problem 29(a), (d)** (changed): the decreasing case `0 < a < 1` is now part of the
  statement (`problem29_a`, `problem29_d`, via `ratExtR_rpow`).
* **Problem 32** (changed): `N(n; a, b)` now counts the `aⱼ` in the **open** interval `(a, b)`
  (`countInOpen`, `UniformlyDistributedOpen`).  The two notions of "uniformly distributed"
  coincide (`udOpen_iff`), so 32(b) and 32(c) are unaffected; `problem32_a` is the
  4th-edition form for the sequence `1/2, 1/3, 2/3, 1/4, …`.

**Correction to Spivak (4th ed.):** in Problem 32(a) the parenthetical values
`N(2; 1/3, 2/3) = 2` and `N(4; 1/3, 2/3) = 3` are the counts for the *closed* interval
`[1/3, 2/3]`; with the open interval `(1/3, 2/3)` now used in the statement they are both `1`
(`problem32_a_examples`).
-/
import SpivakCalculus.Chapter22Audit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter22

open Set Filter Topology
open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter22
open Chapter23 (seqLim_iff_tendsto seqLim_sub seqLim_const_mul seqLim_shift)

/-! ## Problem 11(b) (changed): only one positive term is needed -/

/-- **Problem 11(b)** (4th ed.).  If `aₙ → 0` and **some** `aₙ > 0`, then the set of all the
`aₙ` has a maximum member.  (The 3rd edition assumed `aₙ > 0` for every `n`;
`Chapter22.problem11_b` is that version.) -/
theorem problem11_b {a : ℕ → ℝ} (hl : SeqLim a 0) (hpos : ∃ k, 0 < a k) :
    ∃ m, ∀ n, a n ≤ a m := by
  obtain ⟨k, hk⟩ := hpos
  obtain ⟨N, hN⟩ := hl (a k) hk
  obtain ⟨m, -, hmax⟩ :=
    (Finset.range (max N k + 1)).exists_max_image a ⟨k, Finset.mem_range.mpr (by omega)⟩
  have hkm : a k ≤ a m := hmax k (Finset.mem_range.mpr (by omega))
  refine ⟨m, fun n => ?_⟩
  by_cases hn : max N k < n
  · have h := hN n (by omega)
    rw [sub_zero] at h
    exact ((le_abs_self _).trans_lt h).le.trans hkm
  · exact hmax n (Finset.mem_range.mpr (by omega))

/-! ## Problem 14 (changed): Newton's method, strict version -/

section Newton
variable {f f' f'' : ℝ → ℝ} {c x₁ : ℝ}
  (hf : ∀ x, HasDerivAtPoint f x (f' x)) (hf' : ∀ x, HasDerivAtPoint f' x (f'' x))
  (h1 : ∀ x, 0 < f' x) (h2 : ∀ x, 0 < f'' x) (hc : f c = 0)
include hf hf' h1 h2 hc

/-- Strict form of `Chapter22.newton_tangent_below`: for `y > c` one has `0 < f(y)` and
`f(y) < f'(y)·(y - c)`. -/
theorem newton_tangent_below_strict {y : ℝ} (hy : c < y) : 0 < f y ∧ f y < f' y * (y - c) := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  have hF' := fun x => Bridge.to_hasDerivAt (hf' x)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [(hF x).deriv]; exact h1 x
  have hmono' : StrictMono f' := strictMono_of_deriv_pos fun x => by rw [(hF' x).deriv]; exact h2 x
  obtain ⟨ξ, hξ, hv⟩ := exists_hasDerivAt_eq_slope f f' hy
    (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x)
  rw [hc, sub_zero, eq_div_iff (by linarith)] at hv
  have hlt := hmono' hξ.2
  refine ⟨by rw [← hc]; exact hmono hy, ?_⟩
  rw [← hv]
  exact mul_lt_mul_of_pos_right hlt (by linarith)

/-- **Problem 14(b)** (4th ed.).  If `f' > 0`, `f'' > 0`, `f(c) = 0` and `f(x₁) > 0`, then the
Newton iterates satisfy `x₁ > x₂ > x₃ > ⋯ > c` (the 3rd edition only claimed `≥`). -/
theorem problem14_b (hx₁ : 0 < f x₁) :
    (∀ n, c < newton f f' x₁ n) ∧ ∀ n, newton f f' x₁ (n + 1) < newton f f' x₁ n := by
  have hF := fun x => Bridge.to_hasDerivAt (hf x)
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x => by rw [(hF x).deriv]; exact h1 x
  have hcx : c < x₁ := by
    by_contra h; push_neg at h
    have := hmono.monotone h; linarith
  have step : ∀ y, c < y → c < y - f y / f' y ∧ y - f y / f' y < y := fun y hy => by
    obtain ⟨t1, t2⟩ := newton_tangent_below_strict hf hf' h1 h2 hc hy
    have hp := h1 y
    refine ⟨?_, ?_⟩
    · have : f y / f' y < y - c := by rw [div_lt_iff₀ hp]; linarith
      linarith
    · have : 0 < f y / f' y := div_pos t1 hp
      linarith
  have hgt : ∀ n, c < newton f f' x₁ n := by
    intro n; induction n with
    | zero => exact hcx
    | succ n ih => exact (step _ ih).1
  exact ⟨hgt, fun n => (step _ (hgt n)).2⟩

/-- **Problem 14(d)** (4th ed.) records that the infimum `m` of `f'` on `[c, x₁]` is `f'(c)`
(the 3rd edition just wrote `m = inf f'`). -/
theorem problem14_d_inf : ∀ x ∈ Icc c x₁, f' c ≤ f' x := by
  have hF' := fun x => Bridge.to_hasDerivAt (hf' x)
  have hmono' : StrictMono f' := strictMono_of_deriv_pos fun x => by rw [(hF' x).deriv]; exact h2 x
  exact fun x hx => hmono'.monotone hx.1

end Newton

/-! ## Problem 17 (new part (a), generalized part (b)) -/

/-- **Problem 17(a)** (new in the 4th edition).  If `aₙ₊₁ - aₙ → l` then `aₙ/n → l`. -/
theorem problem17_a {a : ℕ → ℝ} {l : ℝ} (h : SeqLim (fun n => a (n + 1) - a n) l) :
    SeqLim (fun n => a n / n) l := by
  have h1 := Chapter22.problem16 h
  have h2 : SeqLim (fun n => (a n - a 0) / n) l := by
    refine seqLim_congr 0 (fun n _ => ?_) h1
    simp only [Finset.sum_range_sub a n]
  have h3 : SeqLim (fun n => a 0 * (1 / (n : ℝ))) 0 := by
    simpa using seqLim_const_mul (a 0) lim_inv_nat
  have h4 := seqLim_add h2 h3
  rw [add_zero] at h4
  refine seqLim_congr 0 (fun n hn => ?_) h4
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- **Problem 17(b)** (4th ed.).  If `f` is continuous and `f(x + 1) - f(x) → l` as `x → ∞`,
then `f(x)/x → l`.  (The 3rd edition's Problem 17 is the case `l = 0`,
`Chapter22.problem17`.) -/
theorem problem17_b {f : ℝ → ℝ} {l : ℝ} (hf : ∀ x, ContinuousAtPoint f x)
    (h : ApproachesAtTop (fun x => f (x + 1) - f x) l) : ApproachesAtTop (fun x => f x / x) l := by
  set g : ℝ → ℝ := fun x => f x - l * x with hg
  have hgc : ∀ x, ContinuousAtPoint g x := by
    intro x
    exact Bridge.of_continuousAt
      ((Bridge.to_continuousAt (hf x)).sub ((continuous_const.mul continuous_id).continuousAt))
  have hgd : ApproachesAtTop (fun x => g (x + 1) - g x) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun x hx => ?_⟩
    have := hN x hx
    simp only [hg]
    rw [show f (x + 1) - l * (x + 1) - (f x - l * x) - 0 = f (x + 1) - f x - l by ring]
    exact this
  have hgl := Chapter22.problem17 hgc hgd
  intro ε hε
  obtain ⟨N, hN⟩ := hgl ε hε
  refine ⟨max N 1, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) < x := lt_of_le_of_lt (le_max_right N 1) hx
  have := hN x (lt_of_le_of_lt (le_max_left N 1) hx)
  rw [sub_zero] at this
  have hxne : x ≠ 0 := by linarith
  rw [show f x / x - l = g x / x by simp only [hg]; field_simp]
  exact this

/-! ## Problem 29 (changed): the decreasing case `0 < a < 1` -/

/-- The extension of `aˣ` from the rationals is Mathlib's `rpow`. -/
theorem ratExtR_rpow {a : ℝ} (ha : 0 < a) (x : ℝ) : ratExtR (ratPow a) x = a ^ x := by
  obtain ⟨⟨q, -, hq⟩, -⟩ := rat_seq_below_above x
  have h1 := ratExtR_spec (Chapter22.problem29_c ha) x hq
  have h2 : SeqLim (fun n => ratPow a (q n)) (a ^ x) := by
    rw [seqLim_iff_tendsto]
    exact (Real.continuousAt_const_rpow (b := x) ha.ne').tendsto.comp (seqLim_iff_tendsto.mp hq)
  exact seqLim_unique h1 h2

/-- **Problem 29(a)** (4th ed.): for rational `x < y`, `aˣ < aʸ` when `a > 1` and `aˣ > aʸ`
when `a < 1`.  (The 3rd edition stated only the increasing case; see
`Chapter22.problem29_a` and `Chapter22.problem29_a_correction`.) -/
theorem problem29_a {a : ℝ} (ha : 0 < a) {x y : ℚ} (hxy : x < y) :
    (1 < a → ratPow a x < ratPow a y) ∧ (a < 1 → ratPow a y < ratPow a x) := by
  have hc : (x : ℝ) < y := by exact_mod_cast hxy
  exact ⟨fun h => Real.rpow_lt_rpow_of_exponent_lt h hc,
    fun h => Real.rpow_lt_rpow_of_exponent_gt ha h hc⟩

/-- **Problem 29(d)** (4th ed.): the extension `f̄` of `aˣ` is increasing for `a > 1`,
**decreasing for `a < 1`**, and always satisfies `f̄(x + y) = f̄(x)·f̄(y)` and `f̄(r) = aʳ`
for rational `r`. -/
theorem problem29_d {a : ℝ} (ha : 0 < a) :
    (1 < a → StrictMono (ratExtR (ratPow a))) ∧ (a < 1 → StrictAnti (ratExtR (ratPow a))) ∧
      (∀ x y, ratExtR (ratPow a) (x + y) = ratExtR (ratPow a) x * ratExtR (ratPow a) y) ∧
      ∀ r : ℚ, ratExtR (ratPow a) r = a ^ (r : ℝ) := by
  refine ⟨fun h x y hxy => ?_, fun h x y hxy => ?_, fun x y => ?_, fun r => ?_⟩
  · rw [ratExtR_rpow ha, ratExtR_rpow ha]; exact Real.rpow_lt_rpow_of_exponent_lt h hxy
  · rw [ratExtR_rpow ha, ratExtR_rpow ha]; exact Real.rpow_lt_rpow_of_exponent_gt ha h hxy
  · rw [ratExtR_rpow ha, ratExtR_rpow ha, ratExtR_rpow ha, Real.rpow_add ha]
  · rw [ratExtR_rpow ha]

/-! ## Problem 32 (changed): `N(n; a, b)` counts terms in the open interval -/

open Classical in
/-- `N(n; a, b)` of the 4th edition: the number of `j ≤ n` with `aⱼ` in the **open** interval
`(a, b)`. -/
noncomputable def countInOpen (u : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j => a < u j ∧ u j < b)).card

/-- `{aₙ}` is uniformly distributed in `[0, 1]` in the 4th edition's sense (open intervals). -/
def UniformlyDistributedOpen (u : ℕ → ℝ) : Prop :=
  (∀ n, u n ∈ Icc (0 : ℝ) 1) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → SeqLim (fun n => (countInOpen u a b n : ℝ) / n) (b - a)

open Classical in
theorem countInOpen_eq (u : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    (countInOpen u a b n : ℝ) = ∑ j ∈ Finset.range n, (if a < u j ∧ u j < b then (1 : ℝ) else 0) := by
  unfold countInOpen; rw [Finset.card_filter]; push_cast; rfl

open Classical in
/-- For an (open-interval) uniformly distributed sequence, the proportion of terms equal to a
given `p` tends to `0`. -/
theorem udOpen_point {u : ℕ → ℝ} (hu : UniformlyDistributedOpen u) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    SeqLim (fun n => (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) / n) 0 := by
  intro ε hε
  have key : ∀ n : ℕ, 0 < n →
      ∀ s : ℝ, (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) ≤ s →
      |(∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) / n| ≤ s / n := by
    intro n hn s hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hs hn0.le
  by_cases hint : 0 < p ∧ p < 1
  · obtain ⟨hp0, hp1⟩ := hint
    set δ := min (ε / 8) (min (p / 2) ((1 - p) / 2)) with hδdef
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδ1 : δ ≤ ε / 8 := min_le_left _ _
    have hδ2 : δ ≤ p / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ3 : δ ≤ (1 - p) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨N, hN⟩ := hu.2 (p - δ) (p + δ) (by linarith) (by linarith) (by linarith) (ε / 4)
      (by linarith)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnpos : 0 < n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
    have h1 := hN n (by omega)
    rw [abs_lt] at h1
    have hle : (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) ≤ countInOpen u (p - δ) (p + δ) n := by
      rw [countInOpen_eq]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd ⟨by rw [ha]; linarith, by rw [ha]; linarith⟩ hb
      · norm_num
      · exact le_rfl
    have := key n hnpos _ hle
    rw [sub_zero]
    have h2 : (countInOpen u (p - δ) (p + δ) n : ℝ) / n < p + δ - (p - δ) + ε / 4 := by linarith [h1.2]
    calc |(∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) / n|
        ≤ (countInOpen u (p - δ) (p + δ) n : ℝ) / n := this
      _ < p + δ - (p - δ) + ε / 4 := h2
      _ ≤ ε := by linarith
  · -- `p = 0` or `p = 1`: such terms lie outside `(0, 1)`
    obtain ⟨N, hN⟩ := hu.2 0 1 le_rfl one_pos le_rfl ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnpos : 0 < n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
    have h1 := hN n (by omega)
    rw [abs_lt] at h1
    have hsum : (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) +
        (countInOpen u 0 1 n : ℝ) ≤ (n : ℝ) := by
      rw [countInOpen_eq, ← Finset.sum_add_distrib]
      calc ∑ j ∈ Finset.range n,
              ((if u j = p then (1 : ℝ) else 0) + (if 0 < u j ∧ u j < 1 then (1 : ℝ) else 0))
          ≤ ∑ j ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases ha : u j = p
            · rw [if_pos ha, if_neg (fun hlt => hint ⟨ha ▸ hlt.1, ha ▸ hlt.2⟩)]; norm_num
            · rw [if_neg ha]; split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    have hle : (∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) ≤
        (n : ℝ) - countInOpen u 0 1 n := by linarith
    have := key n hnpos _ hle
    rw [sub_zero]
    have h2 : ((n : ℝ) - countInOpen u 0 1 n) / n = 1 - (countInOpen u 0 1 n : ℝ) / n := by
      field_simp
    calc |(∑ j ∈ Finset.range n, (if u j = p then (1 : ℝ) else 0)) / n|
        ≤ ((n : ℝ) - countInOpen u 0 1 n) / n := this
      _ = 1 - (countInOpen u 0 1 n : ℝ) / n := h2
      _ < ε := by simp only [sub_zero] at h1; linarith [h1.1]

open Classical in
/-- The 3rd and 4th editions' definitions of "uniformly distributed in `[0, 1]`" agree. -/
theorem udOpen_iff {u : ℕ → ℝ} : UniformlyDistributedOpen u ↔ UniformlyDistributed u := by
  constructor
  · intro hu
    refine ⟨hu.1, fun a b ha hab hb => ?_⟩
    have h1 := hu.2 a b ha hab hb
    have h2 := udOpen_point hu (p := a) ⟨ha, by linarith⟩
    have h3 := udOpen_point hu (p := b) ⟨by linarith, hb⟩
    have h4 := seqLim_add (seqLim_add h1 h2) h3
    rw [add_zero, add_zero] at h4
    refine seqLim_congr 0 (fun n _ => ?_) h4
    show (countInOpen u a b n : ℝ) / n + (∑ j ∈ Finset.range n, (if u j = a then (1 : ℝ) else 0)) / n +
        (∑ j ∈ Finset.range n, (if u j = b then (1 : ℝ) else 0)) / n = _
    rw [countInOpen_eq, countIn_eq, ← add_div, ← add_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ha' : u j = a
    · rw [if_neg (by intro h; rw [ha'] at h; linarith [h.1]), if_pos ha',
        if_neg (by intro h; rw [ha'] at h; linarith), if_pos ⟨ha'.symm.le, by rw [ha']; linarith⟩]
      ring
    · by_cases hb' : u j = b
      · rw [if_neg (by intro h; rw [hb'] at h; linarith [h.2]), if_neg ha', if_pos hb',
          if_pos ⟨by rw [hb']; linarith, hb'.le⟩]
        ring
      · rw [if_neg ha', if_neg hb']
        by_cases h : a ≤ u j ∧ u j ≤ b
        · rw [if_pos h, if_pos ⟨lt_of_le_of_ne h.1 (Ne.symm ha'), lt_of_le_of_ne h.2 hb'⟩]; ring
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.le, h'.2.le⟩)]; ring
  · intro hu
    refine ⟨hu.1, fun a b ha hab hb => ?_⟩
    refine seqLim_congr 0 (fun n _ => ?_) (Chapter22.ud_open hu ha hab hb)
    rw [countInOpen_eq]

/-- **Problem 32(a)** (4th ed.).  The sequence `1/2, 1/3, 2/3, 1/4, 2/4, 3/4, …` is uniformly
distributed in `[0, 1]` in the 4th edition's (open-interval) sense. -/
theorem problem32_a : UniformlyDistributedOpen seqD := udOpen_iff.mpr Spivak.Chapter22.problem32_a

open Classical in
/-- **Correction to Spivak (4th ed.), Problem 32(a):** with `N(n; a, b)` counting the terms in
the *open* interval `(a, b)`, the parenthetical values are `N(2; 1/3, 2/3) = 1` and
`N(4; 1/3, 2/3) = 1`, not `2` and `3` (those are the counts for `[1/3, 2/3]`, which is what the
3rd edition used — see `Chapter22.problem32_a_examples`). -/
theorem problem32_a_examples :
    countInOpen seqD (1 / 3) (2 / 3) 2 = 1 ∧ countInOpen seqD (1 / 3) (2 / 3) 4 = 1 := by
  have e0 : seqD 0 = 1 / 2 := by norm_num [seqD, triDec]
  have e1 : seqD 1 = 1 / 3 := by norm_num [seqD, triDec]
  have e2 : seqD 2 = 2 / 3 := by norm_num [seqD, triDec]
  have e3 : seqD 3 = 1 / 4 := by norm_num [seqD, triDec]
  constructor
  · have : (countInOpen seqD (1 / 3) (2 / 3) 2 : ℝ) = 1 := by
      rw [countInOpen_eq]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1]; norm_num
    exact_mod_cast this
  · have : (countInOpen seqD (1 / 3) (2 / 3) 4 : ℝ) = 1 := by
      rw [countInOpen_eq]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3]; norm_num
    exact_mod_cast this

end Chapter22
end Fourth
end Spivak
