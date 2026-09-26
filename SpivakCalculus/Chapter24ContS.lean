/-
# Spivak, *Calculus*, Chapter 24 under Spivak's definition of continuity on `[a, b]`

Spivak's "continuous on `[a, b]`" (p. 116) asks only for one-sided limits at the
endpoints, while `Chapter07.ContinuousOnIcc` asks for two-sided continuity there
and so constrains the function outside `[a, b]`.

Chapter 24 already works with the relative notion `ContOn F (Icc a b)`, which on
a closed interval is exactly Spivak's continuity on `[a, b]`; the statements that
use `Chapter07.ContinuousOnIcc` as a hypothesis are `theorem2_Icc` and Problem 26.
Restated here with `Chapter06.ContinuousOnIccS`: `contOn_of_continuousOnIccS`
(Spivak's notion gives the relative one — the converse of the file's
`contOn_of_continuousOnIcc`), `theorem2_Icc_S` and `problem26_S`.

For the two statements about a *sequence* of continuous functions, each `f n` is
replaced by its extension (choosing one for each `n`), which changes neither the
uniform limit on `[a, b]` nor the integrals over `[0, 1]`.
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter13ContS
import SpivakCalculus.Chapter24ProblemsC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter24

open Set Chapter05 Chapter06 Chapter09 Chapter22

/-- Spivak's continuity on `[a, b]` gives continuity relative to `[a, b]`.  (With
`contOn_of_continuousOnIcc` and `Chapter06.continuousOnIccS_of`, the three notions
`ContinuousOnIcc ⇒ ContinuousOnIccS ⇒ ContOn … (Icc a b)` line up; the last two are
in fact equivalent on a closed interval.) -/
theorem contOn_of_continuousOnIccS {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ContinuousOnIccS F a b) : ContOn F (Icc a b) := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab h
  intro x hx ε hε
  obtain ⟨δ, hδ, hd⟩ := contOn_of_continuousOnIcc hg x hx ε hε
  exact ⟨δ, hδ, fun y hy hyx => by rw [← hgf y hy, ← hgf x hx]; exact hd y hy hyx⟩

/-- **Theorem 2** for `[a, b]` with Spivak's hypothesis: a uniform limit of
functions continuous on `[a, b]` (Spivak's sense) is continuous on `[a, b]` in the
relative sense, and continuous at every interior point. -/
theorem theorem2_Icc_S {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ n, ContinuousOnIccS (f n) a b) (hu : UnifLimOn f F (Icc a b)) :
    ContOn F (Icc a b) ∧ ∀ x ∈ Ioo a b, ContinuousAtPoint F x := by
  choose g hg hgf using fun n => Chapter06.continuousOnIcc_of_S hab (hc n)
  refine theorem2_Icc hg ?_
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun x hx n hn => by rw [hgf n x hx]; exact hN x hx n hn⟩

/-- **Problem 26** with Spivak's hypothesis: if functions continuous on `[0, 1]`
(Spivak's sense) converge uniformly to `F`, then `∫₀^{1−1/n} fₙ → ∫₀¹ F`. -/
theorem problem26_S {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hc : ∀ n, ContinuousOnIccS (f n) 0 1)
    (hu : UnifLimOn f F (Icc 0 1)) :
    SeqLim (fun n => Chapter13.integral (f n) 0 (1 - 1 / n)) (Chapter13.integral F 0 1) := by
  choose g hg hgf using fun n => Chapter06.continuousOnIcc_of_S (zero_le_one' ℝ) (hc n)
  have hmain := problem26 hg (by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun x hx n hn => by rw [hgf n x hx]; exact hN x hx n hn⟩)
  intro ε hε
  obtain ⟨N, hN⟩ := hmain ε hε
  refine ⟨N + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : (0 : ℝ) ≤ 1 - 1 / n := by
    rw [sub_nonneg, div_le_one hn0]; linarith
  have hub : 1 - 1 / (n : ℝ) ≤ 1 := by
    have : (0 : ℝ) < 1 / n := by positivity
    linarith
  have heq : Chapter13.integral (g n) 0 (1 - 1 / n) =
      Chapter13.integral (f n) 0 (1 - 1 / n) :=
    (Chapter13.integral_congr_Icc (a := (0 : ℝ)) (b := 1 - 1 / (n : ℝ)) (f := g n) (g := f n)
      hle (fun x hx => hgf n x ⟨hx.1, hx.2.trans hub⟩)).2
  show |Chapter13.integral (f n) 0 (1 - 1 / n) - Chapter13.integral F 0 1| < ε
  rw [← heq]
  exact hN n (by omega)

end Chapter24
end Spivak
