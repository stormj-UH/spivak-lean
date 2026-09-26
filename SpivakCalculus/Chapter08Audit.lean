/-
# Spivak, *Calculus*, Chapter 8: audit against the printed book

Additions found necessary when the Chapter 8 formalization (`Chapter08.lean`,
`Chapter08Problems.lean`, `Chapter08ProblemsB.lean`) was checked problem by
problem against the page images of the book (pp. 131–144):

* the numbered text theorems **Theorem 1** (continuity at `a` bounds `f` near
  `a`, with the remarks following it) and **Theorem 3** (`1/n < ε`) were missing;
  **Theorem 2** is `nat_not_bddAbove`;
* Theorems 7-1, 7-2, 7-3 are proved in the text for Spivak's "continuous on
  `[a, b]`" (one-sided at the ends): see `Chapter07Audit.theorem1_S`, … ; here the
  same is done for the problems and the Appendix theorem whose hypothesis is
  "continuous on `[a, b]`" (3, 4, 15, 16, Appendix Theorem 1 and Problems 3, 4);
* 3(b): which zero the proof via `B = {x : f(x) < 0}` locates — `sup B` is a zero
  to the right of which `f ≥ 0` (`problem3_b_locates`);
* 1(iii) and 1(iv) (and with them 18(a)(iii), (iv), 18(c), 18(d)) had been
  formalized with garbled sets (`√x = 1/n` for `x = 1/n`, and `[0, 2]` for
  `[0, √2]`); they are fixed in place in `Chapter08Problems.lean` and
  `Chapter08ProblemsB.lean`.
-/
import SpivakCalculus.Chapter07Audit
import SpivakCalculus.Chapter08ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter08

open Chapter05 Chapter06 Chapter07 Set Real

/-! ## The numbered theorems of the text -/

/-- **Theorem 1** (p. 134): if `f` is continuous at `a`, then `f` is bounded above
on some interval `(a − δ, a + δ)`. -/
theorem theorem1 {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) :
    ∃ δ > 0, ∃ M, ∀ x, |x - a| < δ → f x ≤ M := by
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  exact ⟨δ, hδ, f a + 1, fun x hx => by linarith [(abs_lt.mp (hd x hx)).2]⟩

/-- The remark after Theorem 1: `f` is also bounded below, hence bounded, on some
open interval containing `a`. -/
theorem theorem1_bounded {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAtPoint f a) :
    ∃ δ > 0, ∃ M, ∀ x, |x - a| < δ → |f x| ≤ M := by
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  refine ⟨δ, hδ, |f a| + 1, fun x hx => ?_⟩
  have := hd x hx
  calc |f x| = |(f x - f a) + f a| := by ring_nf
    _ ≤ |f x - f a| + |f a| := abs_add_le _ _
    _ ≤ |f a| + 1 := by linarith

/-- The remark after Theorem 1: if `lim_{x→a⁺} f(x) = f(a)`, then `f` is bounded on
`{x : a ≤ x < a + δ}` for some `δ > 0`. -/
theorem theorem1_right {f : ℝ → ℝ} {a : ℝ} (hc : ApproachesAbove f a (f a)) :
    ∃ δ > 0, ∃ M, ∀ x, a ≤ x → x < a + δ → |f x| ≤ M := by
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  refine ⟨δ, hδ, |f a| + 1, fun x h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h1 with rfl | h1
  · linarith
  · have := hd x (by linarith) (by linarith)
    calc |f x| = |(f x - f a) + f a| := by ring_nf
      _ ≤ |f x - f a| + |f a| := abs_add_le _ _
      _ ≤ |f a| + 1 := by linarith

/-- … and similarly if `lim_{x→b⁻} f(x) = f(b)`, on `{x : b − δ < x ≤ b}`. -/
theorem theorem1_left {f : ℝ → ℝ} {b : ℝ} (hc : ApproachesBelow f b (f b)) :
    ∃ δ > 0, ∃ M, ∀ x, b - δ < x → x ≤ b → |f x| ≤ M := by
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  refine ⟨δ, hδ, |f b| + 1, fun x h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h2 with rfl | h2
  · linarith
  · have := hd x (by linarith) (by linarith)
    calc |f x| = |(f x - f b) + f b| := by ring_nf
      _ ≤ |f x - f b| + |f b| := abs_add_le _ _
      _ ≤ |f b| + 1 := by linarith

/-- **Theorem 2** (p. 136): `ℕ` is not bounded above. -/
theorem theorem2 : ¬ ∃ M : ℝ, IsUpperBd {x : ℝ | ∃ n : ℕ, x = n} M := nat_not_bddAbove

/-- **Theorem 3** (p. 137): for any `ε > 0` there is a natural number `n` with
`1/n < ε`. -/
theorem theorem3 {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : (0:ℝ) < n := lt_trans (one_div_pos.mpr hε) hn
  refine ⟨n, by exact_mod_cast hn0, ?_⟩
  rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hε] at hn; linarith

/-! ## Problem 3(b): the zero located via `B = {x : f(x) < 0}` -/

/-- Problem 3(b): the proof using `B = {x ∈ [a, b] : f(x) < 0}` locates `sup B`, a
zero of `f` to the right of which `f` is never negative (it is the largest zero
at which `f` changes from negative values to nonnegative ones). -/
theorem problem3_b_locates {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOnIcc f a b)
    (ha : f a < 0) (hb : 0 < f b) :
    f (sSup {x | x ∈ Icc a b ∧ f x < 0}) = 0 ∧
      ∀ x, sSup {x | x ∈ Icc a b ∧ f x < 0} < x → x ≤ b → 0 ≤ f x := by
  refine ⟨problem3_b hab hc ha hb, fun x hx hxb => ?_⟩
  by_contra hneg; push_neg at hneg
  have hbdd : BddAbove {x | x ∈ Icc a b ∧ f x < 0} := ⟨b, fun y hy => hy.1.2⟩
  have hxa : a ≤ x := by
    have : a ≤ sSup {x | x ∈ Icc a b ∧ f x < 0} :=
      le_csSup hbdd ⟨⟨le_rfl, hab.le⟩, ha⟩
    linarith
  have := le_csSup hbdd ⟨⟨hxa, hxb⟩, hneg⟩
  linarith

/-! ## Problems and Appendix results under Spivak's "continuous on `[a, b]`" -/

/-- Problem 3(a): with `f(a) < 0 < f(b)`, there is a largest zero of `f` in
`[a, b]`. -/
theorem problem3_a_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOnIccS f a b)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ z ∈ Icc a b, f z = 0 ∧ ∀ w ∈ Icc a b, f w = 0 → w ≤ z := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab.le hf
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨z, hz, hz0, hmax⟩ := problem3_a hab hg (by rw [hgf a ma]; exact ha)
    (by rw [hgf b mb]; exact hb)
  exact ⟨z, hz, by rw [← hgf z hz]; exact hz0,
    fun w hw hw0 => hmax w hw (by rw [hgf w hw]; exact hw0)⟩

/-- Problem 4(a), for `f` continuous on `[a, b]` in Spivak's sense. -/
theorem problem4_a_S {f : ℝ → ℝ} {a b x₀ : ℝ} (hf : ContinuousOnIccS f a b) (ha : f a = 0)
    (hb : f b = 0) (hx₀ : x₀ ∈ Icc a b) (hpos : 0 < f x₀) :
    ∃ c d, a ≤ c ∧ c < x₀ ∧ x₀ < d ∧ d ≤ b ∧ f c = 0 ∧ f d = 0 ∧ ∀ x ∈ Ioo c d, 0 < f x := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨c, d, h1, h2, h3, h4, hc0, hd0, hpos'⟩ := problem4_a hg (by rw [hgf a ma]; exact ha)
    (by rw [hgf b mb]; exact hb) hx₀ (by rw [hgf x₀ hx₀]; exact hpos)
  have mc : c ∈ Icc a b := ⟨h1, by linarith⟩
  have md : d ∈ Icc a b := ⟨by linarith, h4⟩
  refine ⟨c, d, h1, h2, h3, h4, by rw [← hgf c mc]; exact hc0, by rw [← hgf d md]; exact hd0,
    fun x hx => ?_⟩
  rw [← hgf x ⟨by linarith [hx.1], by linarith [hx.2]⟩]; exact hpos' x hx

/-- Problem 4(b), for `f` continuous on `[a, b]` in Spivak's sense. -/
theorem problem4_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b)
    (hlt : f a < f b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ f c = f a ∧ f d = f b ∧
      ∀ x ∈ Ioo c d, f a < f x ∧ f x < f b := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  obtain ⟨c, d, h1, h2, h3, hc, hd, hin⟩ :=
    problem4_b hab hg (by rw [hgf a ma, hgf b mb]; exact hlt)
  have mc : c ∈ Icc a b := ⟨h1, by linarith⟩
  have md : d ∈ Icc a b := ⟨by linarith, h3⟩
  refine ⟨c, d, h1, h2, h3, by rw [← hgf c mc, ← hgf a ma]; exact hc,
    by rw [← hgf d md, ← hgf b mb]; exact hd, fun x hx => ?_⟩
  rw [← hgf x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ← hgf a ma, ← hgf b mb]
  exact hin x hx

/-- Problem 15 (Theorem 7-1 by bisection), for `f` continuous on `[a, b]` in
Spivak's sense. -/
theorem problem15_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Icc a b, f x = 0 := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨x, hx, hx0⟩ := problem15 hab hg (by rw [hgf a ⟨le_rfl, hab⟩]; exact ha)
    (by rw [hgf b ⟨hab, le_rfl⟩]; exact hb)
  exact ⟨x, hx, by rw [← hgf x hx]; exact hx0⟩

/-- Problem 16 (Theorem 7-2 by bisection), for `f` continuous on `[a, b]` in
Spivak's sense. -/
theorem problem16_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ M, ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨M, hM⟩ := problem16 hab hg
  exact ⟨M, fun x hx => by rw [← hgf x hx]; exact hM x hx⟩

/-- **Theorem 1** of the Appendix (p. 143): if `f` is continuous on `[a, b]`
(Spivak's sense), then `f` is uniformly continuous on `[a, b]`. -/
theorem appendix_theorem1_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    UniformlyContinuousOn' f (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := appendix_theorem1 hab hg ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy => by rw [← hgf x hx, ← hgf y hy]; exact hd x hx y hy hxy⟩

/-- Appendix Problem 3 (Theorem 1 by bisection), for Spivak's hypothesis. -/
theorem appendix_problem3_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    UniformlyContinuousOn' f (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := appendix_problem3 hab hg ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy => by rw [← hgf x hx, ← hgf y hy]; exact hd x hx y hy hxy⟩

/-- Appendix Problem 4 (Theorem 7-2 from uniform continuity), for Spivak's
hypothesis. -/
theorem appendix_problem4_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ N, ∀ x ∈ Icc a b, f x ≤ N := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨N, hN⟩ := appendix_problem4 hab hg
  exact ⟨N, fun x hx => by rw [← hgf x hx]; exact hN x hx⟩

end Chapter08
end Spivak
