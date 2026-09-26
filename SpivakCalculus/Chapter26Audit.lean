/-
# Spivak, *Calculus*, Chapter 26: audit additions

Audit against the printed book (3rd ed., pp. 532–545).  Problem 26-6(d) asks to show that
"for small `δ`" at least one of the points `±δ, ±δi` has smaller absolute value under
`f(z) = zⁿ − c` than `|f(0)| = |−c|`.  `Chapter26Problems.problem6_d` only produces *some*
`δ > 0`; `problem6_d_small` below proves the statement as printed: there is `δ₀ > 0` such
that this holds for **every** `δ` with `0 < δ ≤ δ₀`.
-/
import SpivakCalculus.Chapter26Problems

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter26

open Filter Topology

noncomputable section

/-- **Problem 6(d)**, as printed ("for small `δ`"): if `n` is odd and `c ≠ 0`, there is
`δ₀ > 0` such that for every `0 < δ ≤ δ₀` at least one of the points `±δ, ±δi` (which
`f(z) = zⁿ − c` sends to `−c ± δⁿ`, `−c ± δⁿi`) satisfies `|f(z)| < |f(0)| = |−c|`. -/
theorem problem6_d_small {n : ℕ} (hn : Odd n) {c : ℂ} (hc : c ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ z ∈ ({(δ : ℂ), -(δ : ℂ), (δ : ℂ) * Complex.I, -((δ : ℂ) * Complex.I)} : Set ℂ),
        ‖z ^ n - c‖ < ‖(0 : ℂ) ^ n - c‖ := by
  have hn0 : n ≠ 0 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [zero_pow hn0, zero_sub, norm_neg]
  have lt_of_sq : ∀ w : ℂ, ‖w‖ ^ 2 < ‖c‖ ^ 2 → ‖w‖ < ‖c‖ :=
    fun w h => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  have hc2 := norm_sq_re_im c
  by_cases hre : c.re ≠ 0
  · refine ⟨min 1 |c.re|, lt_min one_pos (abs_pos.mpr hre), fun δ hδ hδ₀ => ?_⟩
    have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
    set t := δ ^ n
    have ht : 0 < t := pow_pos hδ n
    have htδ : t ≤ |c.re| := by
      calc t ≤ δ := pow_le_of_le_one hδ.le hδ1 hn0
        _ ≤ |c.re| := hδ₀.trans (min_le_right _ _)
    obtain ⟨e1, e2, -⟩ := problem6_d_images hn c δ
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · refine ⟨-(δ : ℂ), by simp, lt_of_sq _ ?_⟩
      rw [e2, norm_sq_re_im, hc2]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_im,
        Complex.neg_im, Complex.ofReal_im]
      rw [abs_of_neg hneg] at htδ
      nlinarith
    · refine ⟨(δ : ℂ), by simp, lt_of_sq _ ?_⟩
      rw [e1, norm_sq_re_im, hc2]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.add_im,
        Complex.neg_im, Complex.ofReal_im]
      rw [abs_of_pos hpos] at htδ
      nlinarith
  · push Not at hre
    have him : c.im ≠ 0 := by
      intro h; exact hc (Complex.ext hre h)
    refine ⟨min 1 |c.im|, lt_min one_pos (abs_pos.mpr him), fun δ hδ hδ₀ => ?_⟩
    have hδ1 : δ ≤ 1 := hδ₀.trans (min_le_left _ _)
    set t := δ ^ n
    have ht : 0 < t := pow_pos hδ n
    have htδ : t ≤ |c.im| := by
      calc t ≤ δ := pow_le_of_le_one hδ.le hδ1 hn0
        _ ≤ |c.im| := hδ₀.trans (min_le_right _ _)
    obtain ⟨-, -, e3⟩ := problem6_d_images hn c δ
    have plus : ‖-c + (t : ℂ) * Complex.I‖ ^ 2 = c.re ^ 2 + (c.im - t) ^ 2 := by
      rw [norm_sq_re_im]; simp; ring
    have minus : ‖-c - (t : ℂ) * Complex.I‖ ^ 2 = c.re ^ 2 + (c.im + t) ^ 2 := by
      rw [norm_sq_re_im]; simp; ring
    have hp : 0 < c.im → ‖-c + (t : ℂ) * Complex.I‖ < ‖c‖ := fun h => by
      apply lt_of_sq; rw [plus, hc2]; rw [abs_of_pos h] at htδ; nlinarith
    have hm : c.im < 0 → ‖-c - (t : ℂ) * Complex.I‖ < ‖c‖ := fun h => by
      apply lt_of_sq; rw [minus, hc2]; rw [abs_of_neg h] at htδ; nlinarith
    rcases e3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases lt_or_gt_of_ne him with h | h
    · exact ⟨-((δ : ℂ) * Complex.I), by simp, by rw [a2]; exact hm h⟩
    · exact ⟨(δ : ℂ) * Complex.I, by simp, by rw [a1]; exact hp h⟩
    · exact ⟨(δ : ℂ) * Complex.I, by simp, by rw [a1]; exact hm h⟩
    · exact ⟨-((δ : ℂ) * Complex.I), by simp, by rw [a2]; exact hp h⟩

end

end Chapter26
end Spivak
