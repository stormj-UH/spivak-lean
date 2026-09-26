/-
# Spivak, *Calculus*, 4th edition, Chapter 7: what is new

The text of Chapter 7 (4th ed. pp. 122–132) is the 3rd edition's (pp. 120–130)
except that the reference "Problem 6-15" becomes "Problem 6-16".  In the problems:

* Problems 1(v) and 1(vi) now say "We assume `a > −1`"; the existing
  `Spivak.Chapter07.problem1_v` / `problem1_vi` already carry that hypothesis, so
  nothing new is needed.
* **Problem 16 is new** (3rd-edition 16–20 become 17–21):
  (a) if `f` is continuous on `(a, b)` and `lim_{x→a⁺} f(x) = lim_{x→b⁻} f(x) = ∞`,
  then `f` has a minimum on `(a, b)` (`problem16_a`);
  (b) the same when `a = −∞` and/or `b = ∞` (`problem16_b_bot`, `problem16_b_top`,
  `problem16_b_both`).

The four results are all instances of one lemma, `min_of_large_outside`: if `f` is
continuous on a closed interval `[a', b']` inside `S` and exceeds the value `f(c)`
(`c ∈ [a', b']`) at every point of `S` outside `[a', b']`, then Theorem 7 applied
to `[a', b']` gives a minimum of `f` on all of `S` — the proof of Theorem 10.
-/
import SpivakCalculus.Chapter07
import SpivakCalculus.Chapter05ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter07

open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter07 Set

/-- The mechanism of Theorem 10: a minimum on `[a', b']` which is `≤ f(c)` is a
minimum on all of `S` when `f ≥ f(c)` on `S` outside `[a', b']`. -/
theorem min_of_large_outside {f : ℝ → ℝ} {S : Set ℝ} {a' b' c : ℝ} (hab : a' ≤ b')
    (hsub : Icc a' b' ⊆ S) (hcont : ∀ x ∈ Icc a' b', ContinuousAtPoint f x)
    (hc : c ∈ Icc a' b') (hout : ∀ x ∈ S, x ∉ Icc a' b' → f c ≤ f x) :
    ∃ y ∈ S, ∀ x ∈ S, f y ≤ f x := by
  obtain ⟨y, hy, hmin⟩ := Spivak.Chapter07.theorem7 hab hcont
  refine ⟨y, hsub hy, fun x hx => ?_⟩
  by_cases hxi : x ∈ Icc a' b'
  · exact hmin x hxi
  · exact (hmin c hc).trans (hout x hx hxi)

/-- Near a finite left end point where `f → ∞`, `f` exceeds `f(c)`. -/
theorem left_end {f : ℝ → ℝ} {a c : ℝ} (hac : a < c) (h : ApproachesInfinityAbove f a) :
    ∃ a', a < a' ∧ a' ≤ c ∧ ∀ x, a < x → x < a' → f c ≤ f x := by
  obtain ⟨δ, hδ, hd⟩ := h (f c)
  refine ⟨min c (a + δ / 2), lt_min hac (by linarith), min_le_left _ _, fun x hx1 hx2 => ?_⟩
  have : x < a + δ / 2 := lt_of_lt_of_le hx2 (min_le_right _ _)
  exact (hd x (by linarith) (by linarith)).le

/-- Near a finite right end point where `f → ∞`, `f` exceeds `f(c)`. -/
theorem right_end {f : ℝ → ℝ} {b c : ℝ} (hcb : c < b) (h : ApproachesInfinityBelow f b) :
    ∃ b', c ≤ b' ∧ b' < b ∧ ∀ x, b' < x → x < b → f c ≤ f x := by
  obtain ⟨δ, hδ, hd⟩ := h (f c)
  refine ⟨max c (b - δ / 2), le_max_left _ _, max_lt hcb (by linarith), fun x hx1 hx2 => ?_⟩
  have : b - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx1
  exact (hd x (by linarith) (by linarith)).le

/-- Towards `−∞`, where `f → ∞`, `f` exceeds `f(c)`. -/
theorem bot_end {f : ℝ → ℝ} {c : ℝ} (h : ApproachesInfinityAtBot f) :
    ∃ a', a' ≤ c ∧ ∀ x, x < a' → f c ≤ f x := by
  obtain ⟨M, hM⟩ := h (f c)
  exact ⟨min c M, min_le_left _ _, fun x hx => (hM x (lt_of_lt_of_le hx (min_le_right _ _))).le⟩

/-- Towards `+∞`, where `f → ∞`, `f` exceeds `f(c)`. -/
theorem top_end {f : ℝ → ℝ} {c : ℝ} (h : ApproachesInfinityAtTop f) :
    ∃ b', c ≤ b' ∧ ∀ x, b' < x → f c ≤ f x := by
  obtain ⟨M, hM⟩ := h (f c)
  exact ⟨max c M, le_max_left _ _, fun x hx => (hM x (lt_of_le_of_lt (le_max_right _ _) hx)).le⟩

/-- **Problem 16(a) (new in the 4th ed.).** If `f` is continuous on `(a, b)` and
`lim_{x→a⁺} f(x) = lim_{x→b⁻} f(x) = ∞`, then `f` has a minimum on all of `(a, b)`. -/
theorem problem16_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ∀ x ∈ Ioo a b, ContinuousAtPoint f x)
    (ha : ApproachesInfinityAbove f a) (hb : ApproachesInfinityBelow f b) :
    ∃ y ∈ Ioo a b, ∀ x ∈ Ioo a b, f y ≤ f x := by
  set c := (a + b) / 2
  have hac : a < c := by simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  obtain ⟨a', ha1, ha2, ha3⟩ := left_end hac ha
  obtain ⟨b', hb1, hb2, hb3⟩ := right_end hcb hb
  have hsub : Icc a' b' ⊆ Ioo a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine min_of_large_outside (by linarith) hsub (fun x hx => hcont x (hsub hx))
    ⟨ha2, hb1⟩ (fun x hx hxi => ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hxi
  rcases hxi with h | h
  · exact ha3 x hx.1 h
  · exact hb3 x h hx.2

/-- **Problem 16(b), `a = −∞`.** If `f` is continuous on `(−∞, b)`,
`lim_{x→−∞} f(x) = ∞` and `lim_{x→b⁻} f(x) = ∞`, then `f` has a minimum on `(−∞, b)`. -/
theorem problem16_b_bot {f : ℝ → ℝ} {b : ℝ}
    (hcont : ∀ x ∈ Iio b, ContinuousAtPoint f x)
    (ha : ApproachesInfinityAtBot f) (hb : ApproachesInfinityBelow f b) :
    ∃ y ∈ Iio b, ∀ x ∈ Iio b, f y ≤ f x := by
  obtain ⟨a', ha2, ha3⟩ := bot_end (c := b - 1) ha
  obtain ⟨b', hb1, hb2, hb3⟩ := right_end (show b - 1 < b by linarith) hb
  have hsub : Icc a' b' ⊆ Iio b := fun x hx => show x < b by linarith [hx.2]
  refine min_of_large_outside (by linarith) hsub (fun x hx => hcont x (hsub hx))
    ⟨ha2, hb1⟩ (fun x hx hxi => ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hxi
  rcases hxi with h | h
  · exact ha3 x h
  · exact hb3 x h hx

/-- **Problem 16(b), `b = ∞`.** If `f` is continuous on `(a, ∞)`,
`lim_{x→a⁺} f(x) = ∞` and `lim_{x→∞} f(x) = ∞`, then `f` has a minimum on `(a, ∞)`. -/
theorem problem16_b_top {f : ℝ → ℝ} {a : ℝ}
    (hcont : ∀ x ∈ Ioi a, ContinuousAtPoint f x)
    (ha : ApproachesInfinityAbove f a) (hb : ApproachesInfinityAtTop f) :
    ∃ y ∈ Ioi a, ∀ x ∈ Ioi a, f y ≤ f x := by
  obtain ⟨a', ha1, ha2, ha3⟩ := left_end (show a < a + 1 by linarith) ha
  obtain ⟨b', hb1, hb3⟩ := top_end (c := a + 1) hb
  have hsub : Icc a' b' ⊆ Ioi a := fun x hx => show a < x by linarith [hx.1]
  refine min_of_large_outside (by linarith) hsub (fun x hx => hcont x (hsub hx))
    ⟨ha2, hb1⟩ (fun x hx hxi => ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hxi
  rcases hxi with h | h
  · exact ha3 x hx h
  · exact hb3 x h

/-- **Problem 16(b), `a = −∞` and `b = ∞`.** If `f` is continuous everywhere and
`lim_{x→±∞} f(x) = ∞`, then `f` has a minimum on `R`. -/
theorem problem16_b_both {f : ℝ → ℝ} (hcont : ∀ x, ContinuousAtPoint f x)
    (ha : ApproachesInfinityAtBot f) (hb : ApproachesInfinityAtTop f) :
    ∃ y, ∀ x, f y ≤ f x := by
  obtain ⟨a', ha2, ha3⟩ := bot_end (c := 0) ha
  obtain ⟨b', hb1, hb3⟩ := top_end (c := 0) hb
  obtain ⟨y, -, hy⟩ := min_of_large_outside (S := univ) (by linarith) (subset_univ _)
    (fun x _ => hcont x) ⟨ha2, hb1⟩ (fun x _ hxi => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxi
      rcases hxi with h | h
      · exact ha3 x h
      · exact hb3 x h)
  exact ⟨y, fun x => hy x (mem_univ x)⟩

end Chapter07
end Fourth
end Spivak
