/-
# Spivak, *Calculus*, Chapter 8: the worked examples of the text

The unnumbered examples of the running text of Chapter 8 and of its Appendix
(3rd ed., pp. 131–144) that are not already in `Chapter08.lean`
(`exists_sqrt_two`, `sqrt_two_isLUB`, `nat_not_bddAbove`, `P13`, `lub_unique`,
`glb_exists`) or `Chapter08Audit.lean` (Theorems 1, 2, 3) or
`Chapter08Problems.lean` (the Appendix Lemma and Theorem 1):

* p. 131: `A = {x : 0 ≤ x < 1}` is bounded above — `138`, `2`, `1½`, `1¼` and `1`
  are upper bounds — and `1` is its least upper bound, although `1 ∉ A`;
* p. 132: every number is an upper bound of `∅`, which therefore has no least
  upper bound (the one exception to P13);
* p. 132: `ℝ` is not bounded above;
* p. 133: P13 fails for `ℚ` — the set of *rational* `x` with `x² < 2` has no
  least upper bound in `ℚ`;
* p. 135: the trick in the proof of Theorem 7-3 — if `f` is continuous on
  `[a, b]` and never takes the value `α`, then `g = 1/(α − f)` is continuous
  there, and if `α` is the least upper bound of the values of `f` then `g` is
  unbounded;
* p. 142: `x²` is continuous everywhere, but no single `δ` works for all `a`
  (`|(a + δ/2)² − a²| ≥ aδ`, which exceeds `ε` once `a > ε/δ`), while one `δ`
  does work throughout any interval `[−N, N]`;
* p. 142: `sin 1/x` is not uniformly continuous on `(0, 1)`.
-/
import SpivakCalculus.Chapter08ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter08

open Chapter05 Chapter06 Chapter07 Set Real

/-! ## Upper bounds and least upper bounds (pp. 131–132) -/

/-- p. 131: `A = {x : 0 ≤ x < 1}` is bounded above; `138`, `2`, `3/2`, `5/4` and
`1` are upper bounds, and `1` is the least upper bound, though `1 ∉ A`. -/
theorem unit_interval_lub :
    IsUpperBd {x : ℝ | 0 ≤ x ∧ x < 1} 138 ∧ IsUpperBd {x : ℝ | 0 ≤ x ∧ x < 1} 2 ∧
      IsUpperBd {x : ℝ | 0 ≤ x ∧ x < 1} (3 / 2) ∧ IsUpperBd {x : ℝ | 0 ≤ x ∧ x < 1} (5 / 4) ∧
      IsLUB' {x : ℝ | 0 ≤ x ∧ x < 1} 1 ∧ (1:ℝ) ∉ {x : ℝ | 0 ≤ x ∧ x < 1} := by
  refine ⟨fun a ha => by linarith [ha.2], fun a ha => by linarith [ha.2],
    fun a ha => by linarith [ha.2], fun a ha => by linarith [ha.2],
    ⟨fun a ha => ha.2.le, fun y hy => ?_⟩, by simp⟩
  by_contra hlt
  push_neg at hlt
  have hy0 : (0:ℝ) ≤ y := hy 0 ⟨le_rfl, by norm_num⟩
  have hmem : (y + 1) / 2 ∈ {x : ℝ | 0 ≤ x ∧ x < 1} := ⟨by linarith, by linarith⟩
  have := hy _ hmem
  linarith

/-- p. 132: every number is an upper bound of `∅`, so `∅` has no least upper
bound — the trivial exception in P13. -/
theorem empty_no_lub :
    (∀ x : ℝ, IsUpperBd ∅ x) ∧ ¬ ∃ x : ℝ, IsLUB' (∅ : Set ℝ) x := by
  refine ⟨fun x a ha => absurd ha (by simp), ?_⟩
  rintro ⟨x, -, hle⟩
  have := hle (x - 1) (fun a ha => absurd ha (by simp))
  linarith

/-- p. 132: `ℝ` is not bounded above. -/
theorem real_not_bddAbove : ¬ ∃ M : ℝ, IsUpperBd univ M := by
  rintro ⟨M, hM⟩
  linarith [hM (M + 1) (mem_univ _)]

/-! ## P13 fails for `ℚ` (p. 133) -/

/-- p. 133: the set of rational numbers `x` with `x² < 2` has no least upper
bound *in `ℚ`*: no rational upper bound is smaller than or equal to every
rational upper bound.  (In `ℝ` the least upper bound is `√2`, which is
irrational.) -/
theorem rat_no_lub :
    ¬ ∃ r : ℚ, (∀ q : ℚ, q ^ 2 < 2 → q ≤ r) ∧ ∀ y : ℚ, (∀ q : ℚ, q ^ 2 < 2 → q ≤ y) → r ≤ y := by
  rintro ⟨r, hub, hle⟩
  have hs2 : (0:ℝ) < √2 := by positivity
  have hsq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr1 : (1:ℚ) ≤ r := hub 1 (by norm_num)
  have hr1' : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr1
  have hne : (r:ℝ) ≠ √2 := fun h => irrational_sqrt_two ⟨r, h⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `r < √2`: a rational strictly between them is in the set and exceeds `r`
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    have ht0 : (0:ℝ) < (t:ℝ) := by linarith
    have : (t:ℝ) ^ 2 < 2 := by nlinarith
    have htq : (t:ℚ) ^ 2 < 2 := by exact_mod_cast (by push_cast; exact this : ((t ^ 2 : ℚ) : ℝ) < 2)
    have := hub t htq
    have : (t:ℝ) ≤ (r:ℝ) := by exact_mod_cast this
    linarith
  · -- `√2 < r`: a rational strictly between them is a smaller upper bound
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hgt
    have hub' : ∀ q : ℚ, q ^ 2 < 2 → q ≤ t := by
      intro q hq
      have hqR : (q:ℝ) ^ 2 < 2 := by exact_mod_cast (by exact_mod_cast hq : ((q ^ 2 : ℚ):ℝ) < 2)
      have : (q:ℝ) < √2 := by nlinarith [Real.sqrt_nonneg 2]
      have : (q:ℝ) ≤ (t:ℝ) := by linarith
      exact_mod_cast this
    have := hle t hub'
    have : (r:ℝ) ≤ (t:ℝ) := by exact_mod_cast this
    linarith

/-! ## The trick in the proof of Theorem 7-3 (p. 135) -/

/-- p. 135: if `f` is continuous on `[a, b]` and never takes the value `α`, then
`g(x) = 1/(α − f(x))` is continuous on `[a, b]`; and if moreover `α` is the least
upper bound of the values of `f` there, `g` is unbounded on `[a, b]` —
contradicting Theorem 7-2, which is how Theorem 7-3 is proved. -/
theorem theorem7_3_trick {f : ℝ → ℝ} {a b α : ℝ} (hc : ContinuousOnIcc f a b)
    (hne : ∀ x ∈ Icc a b, f x ≠ α) :
    (∀ x ∈ Icc a b, ContinuousAtPoint (fun y => 1 / (α - f y)) x) ∧
      ((∀ x ∈ Icc a b, f x ≤ α) → (∀ ε > 0, ∃ x ∈ Icc a b, α - f x < ε) →
        ∀ N : ℝ, ∃ x ∈ Icc a b, N < 1 / (α - f x)) := by
  refine ⟨fun x hx => ?_, fun hub hlub N => ?_⟩
  · have h1 : ContinuousAtPoint (fun y => α - f y) x :=
      Chapter06.theorem1_add (Chapter06.const_continuous α x)
        (by simpa using Chapter06.theorem1_mul (Chapter06.const_continuous (-1) x) (hc x hx))
    have h2 : (fun y => α - f y) x ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne x hx))
    simpa using Chapter06.theorem1_div (Chapter06.const_continuous 1 x) h1 h2
  · have hN : (0:ℝ) < 1 / max N 1 := by
      have : (1:ℝ) ≤ max N 1 := le_max_right _ _
      positivity
    obtain ⟨x, hx, hxlt⟩ := hlub _ hN
    have hpos : 0 < α - f x := lt_of_le_of_ne (by linarith [hub x hx])
      (fun h => (hne x hx) (by linarith))
    refine ⟨x, hx, lt_of_le_of_lt (le_max_left N 1) ?_⟩
    rw [lt_div_iff₀ hpos]
    have hmax : (1:ℝ) ≤ max N 1 := le_max_right _ _
    calc max N 1 * (α - f x) < max N 1 * (1 / max N 1) := by
          exact mul_lt_mul_of_pos_left hxlt (by linarith)
      _ = 1 := by field_simp

/-! ## The Appendix: uniform continuity (p. 142) -/

/-- p. 142: for `a > 0` and `δ > 0`, the two points `a` and `a + δ/2` are closer
than `δ` but `|(a + δ/2)² − a²| ≥ aδ`, which is `≥ ε` as soon as `a ≥ ε/δ`: no
single `δ` can work for all `a` in the definition of continuity of `x²`. -/
theorem sq_no_uniform_delta {a δ ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hε : 0 < ε) :
    |a + δ / 2 - a| < δ ∧ a * δ ≤ |(a + δ / 2) ^ 2 - a ^ 2| ∧ (ε / δ ≤ a → ε ≤ a * δ) := by
  refine ⟨by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith, ?_, fun h => ?_⟩
  · rw [abs_of_pos (by nlinarith)]; nlinarith
  · rw [div_le_iff₀ hδ] at h; linarith

/-- p. 142: on any interval `[−N, N]` a single `δ` does work: `x²` is uniformly
continuous there (Spivak's remark that the `δ` which works at `N` works
everywhere in the interval). -/
theorem sq_uniformlyContinuous_Icc {N : ℝ} (hN : 0 ≤ N) :
    UniformlyContinuousOn' (fun x => x ^ 2) (Icc (-N) N) := by
  intro ε hε
  refine ⟨ε / (2 * N + 1), by positivity, fun x hx y hy hxy => ?_⟩
  have hx' : |x| ≤ N := abs_le.mpr ⟨hx.1, hx.2⟩
  have hy' : |y| ≤ N := abs_le.mpr ⟨hy.1, hy.2⟩
  have hsum : |x + y| ≤ 2 * N := by
    calc |x + y| ≤ |x| + |y| := abs_add_le _ _
      _ ≤ 2 * N := by linarith
  have : |x ^ 2 - y ^ 2| = |x + y| * |x - y| := by
    rw [← abs_mul]; congr 1; ring
  calc |x ^ 2 - y ^ 2| = |x + y| * |x - y| := this
    _ ≤ 2 * N * |x - y| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ < ε := by
        rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h | h
        · rw [← h]; simpa using hε
        · have h2 : |x - y| < ε / (2 * N + 1) := hxy
          rw [lt_div_iff₀ (by positivity)] at h2
          nlinarith

/-- p. 142: `sin 1/x` is not uniformly continuous on the open interval `(0, 1)`
(the points `1/(π/2 + 2kπ)` and `1/(3π/2 + 2kπ)`, where the values are `1` and
`−1`, get arbitrarily close together). -/
theorem sin_inv_not_uniformlyContinuous_Ioo :
    ¬ UniformlyContinuousOn' (fun x => Real.sin (1 / x)) (Ioo 0 1) := by
  intro h
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hπ := Real.pi_gt_three
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set p := π / 2 + (k + 1 : ℕ) * (2 * π) with hp'
  set q := 3 * π / 2 + (k + 1 : ℕ) * (2 * π) with hq'
  have hp : 0 < p := by rw [hp']; positivity
  have hq : 0 < q := by rw [hq']; positivity
  have hpq : p < q := by rw [hp', hq']; linarith
  have hkp : 1 / δ < p := by rw [hp']; push_cast; nlinarith
  have hdist : |1 / p - 1 / q| < δ := by
    rw [abs_of_pos (by rw [sub_pos]; exact one_div_lt_one_div_of_lt hp hpq)]
    calc 1 / p - 1 / q < 1 / p := by linarith [show 0 < 1 / q by positivity]
      _ < δ := by rw [div_lt_iff₀ hp]; rwa [div_lt_iff₀ hδ, mul_comm] at hkp
  have hp1 : 1 / p < 1 := by rw [div_lt_one hp, hp']; push_cast; nlinarith
  have hq1 : 1 / q < 1 := by rw [div_lt_one hq, hq']; push_cast; nlinarith
  have := hd (1 / p) ⟨by positivity, hp1⟩ (1 / q) ⟨by positivity, hq1⟩ hdist
  simp only [one_div_one_div] at this
  rw [hp', hq', Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two,
    Real.sin_add_nat_mul_two_pi, show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi,
    Real.sin_pi_div_two] at this
  norm_num at this

end Chapter08
end Spivak
