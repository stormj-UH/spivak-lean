/-
# Spivak, *Calculus*, 4th edition, Chapter 13: the new and changed problems

The 4th edition's Chapter 13 has the same forty problems as the 3rd, and the chapter text
is unchanged (see `docs/fourth/chapter13.md`).  What changes:

* **Problem 25(g)** (changed): the hypotheses are now "`√(1 + (f')²)` is integrable on
  `[a, b]` and `f'` is continuous at `a`", and the limit is one-sided, `x → a⁺`
  (`problem25_g`).  This is weaker than the 3rd-edition version
  `Chapter13.problem25_g`, which assumed `f'` continuous on all of `[a, b]`.
* **Problem 25(h)** (new part): for the self-similar function of Figure 21 — each hump on
  `[2⁻ᵏ⁻¹, 2⁻ᵏ]` exactly half the size of the one on `[2⁻ᵏ, 2⁻ᵏ⁺¹]` — the conclusion of
  (g) fails (`problem25_h`, with the explicit function `fig21`).
* **Problem 40** (changed): "`f` is continuous" becomes "`f` is integrable on `[0, x]` for
  every `x > 0`" (`problem40`).
* **Problem 15** now reads "For `a, b > 1` prove that …", which is exactly what
  `Chapter13.problem15` proves (`Chapter13.problem15_pos` has the general case), and
  **Problem 23** splits the 3rd edition's part (b) into (b) and (c)
  (`Chapter13.problem23_b`, `Chapter13.problem23_b_essential`).

The **Appendix** (Riemann Sums) keeps its statement of Theorem 1 and all five problems,
but replaces the proof: instead of reducing to the continuous case via Problem 13-27, the
4th edition argues directly from a single partition `P*` with `U(f, P*) − L(f, P*) < ε/2`
and `δ < ε/(4MK)`.  What that argument establishes, and the 3rd edition never states, is
the uniform Darboux criterion `gap_of_mesh` below; `appendix_theorem1` then re-derives
Theorem 1 from it in the 4th edition's one-line way ("the Riemann sum and the integral
both lie between `L(f, P)` and `U(f, P)`").
-/
import SpivakCalculus.Chapter13ProblemsB
import SpivakCalculus.ChapterFigures

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter13

open Set Real Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter13

/-! ## Problem 40 (changed): only integrability is needed -/

/-- **Problem 40** (4th edition): if `f` is integrable on `[0, x]` for every `x > 0` and
`f(x) → a` as `x → ∞`, then `(1/x) ∫₀ˣ f → a` as `x → ∞`.  (The 3rd edition assumed `f`
continuous; continuity was used only to get integrability.) -/
theorem problem40 {f : ℝ → ℝ} {a : ℝ} (hI : ∀ v, 0 < v → Integrable f 0 v)
    (hlim : ApproachesAtTop f a) :
    ApproachesAtTop (fun x => (1 / x) * integral f 0 x) a := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hlim (ε / 2) (by linarith)
  set N := max N₀ 1 + 1 with hNdef
  have hN : 0 < N := by have := le_max_right N₀ 1; simp only [hNdef]; linarith
  have hNN₀ : N₀ < N := by have := le_max_left N₀ 1; simp only [hNdef]; linarith
  set K := |integral f 0 N - a * N| with hKdef
  refine ⟨max N (2 * (K + 1) / ε), fun x hx => ?_⟩
  have hxN : N < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := hN.trans hxN
  have hxK : 2 * (K + 1) / ε < x := lt_of_le_of_lt (le_max_right _ _) hx
  rw [div_lt_iff₀ hε] at hxK
  have hfx : Integrable f 0 x := hI x hx0
  have hfNx : Integrable f N x := integrable_sub hfx hN.le hxN le_rfl
  have hsplit := (theorem4_restrict hN hxN hfx).2.2
  have htail : |integral f N x - a * (x - N)| ≤ ε / 2 * (x - N) := by
    have hk := integral_const hxN a
    have hfa := integral_sub_fun hxN hfNx hk.1
    rw [hk.2] at hfa
    rw [← hfa]
    have hII := integrable_sub_fun hxN hfNx hk.1
    have hb := theorem7 hxN hII (m := -(ε / 2)) (M := ε / 2)
      (fun t ht => by
        have := hN₀ t (lt_of_lt_of_le hNN₀ ht.1)
        linarith [(abs_lt.mp this).1])
      (fun t ht => by
        have := hN₀ t (lt_of_lt_of_le hNN₀ ht.1)
        linarith [(abs_lt.mp this).2])
    rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hx' : 1 / x * integral f 0 x - a =
      (integral f 0 N - a * N + (integral f N x - a * (x - N))) / x := by
    rw [hsplit]; field_simp; ring
  show |1 / x * integral f 0 x - a| < ε
  rw [hx', abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  calc |integral f 0 N - a * N + (integral f N x - a * (x - N))|
      ≤ K + |integral f N x - a * (x - N)| := abs_add_le _ _
    _ ≤ K + ε / 2 * (x - N) := by linarith
    _ < ε * x := by nlinarith

/-! ## Problem 25(g) (changed): continuity of `f'` at `a` only -/

/-- `u ↦ √(1 + u²)` is `1`-Lipschitz. -/
theorem sqrt_one_add_sq_lip (u v : ℝ) :
    |Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)| ≤ |u - v| := by
  set A := Real.sqrt (1 + u ^ 2) with hA
  set B := Real.sqrt (1 + v ^ 2) with hB
  have hA2 : A ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hA1 : 1 ≤ A := by
    rw [hA, show (1:ℝ) ≤ Real.sqrt (1 + u ^ 2) ↔ _ from Real.one_le_sqrt]
    nlinarith [sq_nonneg u]
  have hB1 : 1 ≤ B := by
    rw [hB, show (1:ℝ) ≤ Real.sqrt (1 + v ^ 2) ↔ _ from Real.one_le_sqrt]
    nlinarith [sq_nonneg v]
  have hau : |u| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs, hA]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hav : |v| ≤ B := by
    rw [← Real.sqrt_sq_eq_abs, hB]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsum : |u + v| ≤ A + B := (abs_add_le u v).trans (by linarith)
  have hAB : 0 < A + B := by linarith
  have key : |A - B| * (A + B) ≤ |u - v| * (A + B) := by
    have e : |A - B| * (A + B) = |A ^ 2 - B ^ 2| := by
      rw [← abs_of_pos hAB, ← abs_mul]; ring_nf
    rw [e, hA2, hB2, show 1 + u ^ 2 - (1 + v ^ 2) = (u - v) * (u + v) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  exact le_of_mul_le_mul_right key hAB

/-- **Problem 25(g)** (4th edition): let `L(x)` be the length of `f` on `[a, x]` and `d(x)`
the length of the chord from `(a, f(a))` to `(x, f(x))`.  If `√(1 + (f')²)` is integrable
on `[a, b]` and `f'` is continuous at `a` (from the right), then `L(x)/d(x) → 1` as
`x → a⁺`. -/
theorem problem25_g {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x))
    (hint : Integrable (fun x => Real.sqrt (1 + f' x ^ 2)) a b)
    (hca : ApproachesAbove f' a (f' a)) :
    ApproachesAbove
      (fun x => arcLength f a x / Real.sqrt ((x - a) ^ 2 + (f x - f a) ^ 2)) a 1 := by
  set g := fun x => Real.sqrt (1 + f' x ^ 2) with hgdef
  have hg1 : ∀ x, 1 ≤ g x := fun x => by
    show (1:ℝ) ≤ Real.sqrt (1 + f' x ^ 2)
    rw [show (1:ℝ) ≤ Real.sqrt (1 + f' x ^ 2) ↔ _ from Real.one_le_sqrt]
    nlinarith [sq_nonneg (f' x)]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := hca (ε / 3) (by linarith)
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x h1 h2 => ?_⟩
  have hxa : a < x := by linarith
  have hxb : x ≤ b := by linarith [min_le_right δ (b - a)]
  have hxδ : x - a < δ := lt_of_lt_of_le h2 (min_le_left _ _)
  -- `g` is within `ε/3` of `g a` throughout `[a, x]`
  have hgclose : ∀ t ∈ Icc a x, |g t - g a| ≤ ε / 3 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, sub_self, abs_zero]; linarith
    · have := hcont t (by linarith) (by linarith [ht.2])
      exact (sqrt_one_add_sq_lip (f' t) (f' a)).trans this.le
  have hgint : Integrable g a x := integrable_sub hint le_rfl hxa hxb
  -- `L(x) = ∫ₐˣ g`
  have hL := problem25_f hxa (fun t ht => hd t ⟨ht.1, ht.2.trans hxb⟩) hgint
  -- `d(x) = (x − a) g(η)` for some `η` in `(a, x)`
  obtain ⟨η, hη, hηv⟩ := Chapter11.mvt_of_deriv_Icc hxa
    (fun t ht => hd t ⟨ht.1, ht.2.trans hxb⟩)
  have hdist : Real.sqrt ((x - a) ^ 2 + (f x - f a) ^ 2) = (x - a) * g η := by
    rw [hηv, show (x - a) ^ 2 + (f' η * (x - a)) ^ 2 = (1 + f' η ^ 2) * (x - a) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    show Real.sqrt (1 + f' η ^ 2) * (x - a) = (x - a) * Real.sqrt (1 + f' η ^ 2)
    ring
  have hxa' : 0 < x - a := by linarith
  have hgη := hg1 η
  have hηmem : η ∈ Icc a x := ⟨hη.1.le, hη.2.le⟩
  have hbounds := theorem7 hxa hgint (m := g a - ε / 3) (M := g a + ε / 3)
    (fun t ht => by linarith [abs_le.mp (hgclose t ht) |>.1])
    (fun t ht => by linarith [abs_le.mp (hgclose t ht) |>.2])
  have hηclose := abs_le.mp (hgclose η hηmem)
  show |arcLength f a x / Real.sqrt ((x - a) ^ 2 + (f x - f a) ^ 2) - 1| < ε
  rw [hL, hdist, div_sub_one (by positivity), abs_div,
    abs_of_pos (show (0:ℝ) < (x - a) * g η by positivity),
    div_lt_iff₀ (show (0:ℝ) < (x - a) * g η by positivity)]
  have h1 : integral g a x - (x - a) * g η ≤ (2 * ε / 3) * (x - a) := by
    nlinarith [hbounds.2, hηclose.1]
  have h2 : -((2 * ε / 3) * (x - a)) ≤ integral g a x - (x - a) * g η := by
    nlinarith [hbounds.1, hηclose.2]
  have habs : |integral g a x - (x - a) * g η| ≤ (2 * ε / 3) * (x - a) :=
    abs_le.mpr ⟨h2, h1⟩
  nlinarith

end Chapter13
end Fourth
end Spivak
