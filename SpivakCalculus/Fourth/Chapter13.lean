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

/-! ## Problem 25(h) (new): the self-similar function of Figure 21 -/

/-- **Figure 21**: `f(x) = x · saw x` for `x > 0` (and `0` for `x ≤ 0`), where `saw` is the
log-periodic tent of `ChapterFigures.lean`.  Thus `f` vanishes at every `2ᵏ`, rises to a
peak at each `3 · 2ᵏ⁻¹` and satisfies `f(2x) = 2 f(x)`: "the part of the graph between
`1/4` and `1/2` is just half the size of the part between `1/2` and `1`". -/
noncomputable def fig21 (x : ℝ) : ℝ := if 0 < x then x * saw x else 0

theorem fig21_zero : fig21 0 = 0 := by simp [fig21]

/-- Self-similarity: `f(2x) = 2 f(x)`. -/
theorem fig21_two_mul {x : ℝ} (hx : 0 < x) : fig21 (2 * x) = 2 * fig21 x := by
  simp only [fig21, if_pos hx, if_pos (by linarith : (0:ℝ) < 2 * x), saw_two_mul hx.ne']
  ring

/-- `f` vanishes at the powers of two. -/
theorem fig21_zpow (j : ℤ) : fig21 ((2:ℝ) ^ j) = 0 := by
  have hj : (0:ℝ) < 2 ^ j := zpow_pos two_pos j
  have hs : saw ((2:ℝ) ^ j) = 0 := by
    rw [saw_tent j le_rfl (by
      rw [zpow_add₀ (two_ne_zero) j 1, zpow_one]; nlinarith)]
    rw [mul_div_assoc, div_self hj.ne']
    norm_num
  simp [fig21, hj, hs]

/-- `f` reaches the peak of the hump on `[2ʲ⁺¹, 2ʲ⁺²]` at its midpoint `3 · 2ʲ`, where
`f(x) = x`. -/
theorem fig21_mid (j : ℤ) : fig21 (3 * (2:ℝ) ^ j) = 3 * (2:ℝ) ^ j := by
  have hj : (0:ℝ) < 2 ^ j := zpow_pos two_pos j
  have hj1 : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [zpow_add₀ two_ne_zero j 1, zpow_one]; ring
  have hj2 : (2:ℝ) ^ (j + 1 + 1) = 4 * 2 ^ j := by
    rw [zpow_add₀ two_ne_zero (j + 1) 1, zpow_one, hj1]; ring
  have hs : saw (3 * (2:ℝ) ^ j) = 1 := by
    rw [saw_tent (j + 1) (by rw [hj1]; nlinarith) (by rw [hj2]; nlinarith), hj1,
      show 2 * (3 * (2:ℝ) ^ j) / (2 * 2 ^ j) = 3 by field_simp]
    norm_num
  have hpos : (0:ℝ) < 3 * 2 ^ j := by nlinarith
  simp only [fig21, if_pos hpos, hs]
  ring

/-- **Problem 25(h)** (new in the 4th edition): for the function of Figure 21 the
conclusion of Problem 25(g) fails — `L(x)/d(x)` does not tend to `1` as `x → 0⁺`.  At
`x = 2⁻ᵏ` the inscribed polygon through the peak of the top hump already has length
`(3√2 + √10)/4 · x ≥ 1.8 x`, while the chord has length `d(x) = x`. -/
theorem problem25_h :
    ¬ ApproachesAbove
      (fun x => arcLength fig21 0 x /
        Real.sqrt ((x - 0) ^ 2 + (fig21 x - fig21 0) ^ 2)) 0 1 := by
  intro h
  obtain ⟨δ, hδ, hlim⟩ := h (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (show (1:ℝ)/2 < 1 by norm_num)
  set j : ℤ := -(k : ℤ) - 2 with hjdef
  set c : ℝ := (2:ℝ) ^ j with hcdef
  have hc : 0 < c := zpow_pos two_pos j
  have h4c : 4 * c = (1/2 : ℝ) ^ k := by
    rw [hcdef, hjdef, show -(k:ℤ) - 2 = -((k:ℤ) + 2) by ring, zpow_neg, zpow_add₀ two_ne_zero,
      zpow_natCast]
    rw [show ((2:ℝ) ^ (2:ℤ)) = 4 by norm_num]
    rw [div_pow, one_pow]
    field_simp
  have hx : (0:ℝ) < 4 * c := by linarith
  have hxδ : 4 * c < δ := by rw [h4c]; exact hk
  -- the values of `f`
  have hv0 : fig21 0 = 0 := fig21_zero
  have hv4 : fig21 (4 * c) = 0 := by
    have : (4:ℝ) * c = 2 ^ (j + 2) := by
      rw [zpow_add₀ two_ne_zero, show ((2:ℝ) ^ (2:ℤ)) = 4 by norm_num]; ring
    rw [this]; exact fig21_zpow _
  have hv3 : fig21 (3 * c) = 3 * c := fig21_mid j
  -- the chord
  have hd : Real.sqrt ((4 * c) ^ 2 + (fig21 (4 * c) - fig21 0) ^ 2) = 4 * c := by
    rw [hv4, hv0]
    rw [show (4 * c) ^ 2 + ((0:ℝ) - 0) ^ 2 = (4 * c) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  -- the inscribed polygon through the peak
  have hmem : polyLen fig21 {0, 3 * c, 4 * c} ∈ polyLens fig21 0 (4 * c) :=
    ⟨{0, 3 * c, 4 * c}, ⟨by simp, by simp, by
      intro x hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩⟩, rfl⟩
  have hpl : polyLen fig21 {0, 3 * c, 4 * c} = 3 * c * Real.sqrt 2 + c * Real.sqrt 10 := by
    unfold polyLen
    rw [pts_triple (by linarith : (0:ℝ) < 3 * c) (by linarith : 3 * c < 4 * c)]
    simp only [chainSum_cons_cons, chainSum_single, add_zero, hv0, hv3, hv4]
    rw [show (3 * c - 0) ^ 2 + (3 * c - 0) ^ 2 = 2 * (3 * c) ^ 2 by ring,
      show (4 * c - 3 * c) ^ 2 + ((0:ℝ) - 3 * c) ^ 2 = 10 * c ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by linarith), Real.sqrt_sq hc.le]
    ring
  have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1.4:ℝ) = Real.sqrt (1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs10 : (3 : ℝ) ≤ Real.sqrt 10 := by
    rw [show (3:ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hbig : (7.2 : ℝ) * c ≤ polyLen fig21 {0, 3 * c, 4 * c} := by
    rw [hpl]; nlinarith
  -- the two cases for `sSup`
  have hratio : (1.8 : ℝ) ≤ arcLength fig21 0 (4 * c) / (4 * c) ∨
      arcLength fig21 0 (4 * c) = 0 := by
    by_cases hbdd : BddAbove (polyLens fig21 0 (4 * c))
    · left
      have := le_csSup hbdd hmem
      rw [le_div_iff₀ (by linarith)]
      calc (1.8:ℝ) * (4 * c) = 7.2 * c := by ring
        _ ≤ polyLen fig21 {0, 3 * c, 4 * c} := hbig
        _ ≤ arcLength fig21 0 (4 * c) := this
    · right; exact Real.sSup_of_not_bddAbove hbdd
  have hgoal := hlim (4 * c) (by linarith) (by linarith)
  simp only [sub_zero] at hgoal
  rw [hd] at hgoal
  rcases hratio with hr | hr
  · rw [abs_lt] at hgoal; linarith [hgoal.2]
  · rw [hr, zero_div] at hgoal
    rw [show (0:ℝ) - 1 = -1 by ring, abs_neg, abs_one] at hgoal
    linarith

/-! ## Appendix: the 4th edition's proof of Theorem 1 -/

/-- The statement isolated by the 4th edition's new proof of Appendix Theorem 1 — the
*uniform* Darboux criterion, which the 3rd edition never states: for an integrable `f` and
any `ε > 0` there is a `δ > 0` such that **every** partition of `[a, b]` all of whose
intervals are shorter than `δ` already has `U(f, P) − L(f, P) < ε`.  (Spivak's argument
fixes one partition `P*` with `U(f, P*) − L(f, P*) < ε/2` and takes `δ < ε/(4MK)`; here
the same statement is obtained from Theorem 1, by choosing the tags of a Riemann sum
within `η` of the `Mᵢ`, resp. the `mᵢ`.) -/
theorem gap_of_mesh {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      upperSum f P - lowerSum f P < ε := by
  classical
  intro ε hε
  have hba : 0 < b - a := by linarith
  set η := ε / (8 * (b - a)) with hηdef
  have hη : 0 < η := by positivity
  -- tags almost achieving the sup, resp. the inf, on each subinterval
  set τ : ℝ → ℝ → ℝ := fun x y =>
    if h : ∃ z, z ∈ Icc x y ∧ supOn f x y - η < f z then h.choose else x with hτdef
  set σ : ℝ → ℝ → ℝ := fun x y =>
    if h : ∃ z, z ∈ Icc x y ∧ f z < infOn f x y + η then h.choose else x with hσdef
  have hτmem : ∀ x y, x ≤ y → τ x y ∈ Icc x y := by
    intro x y hxy
    simp only [hτdef]
    split
    · next h => exact h.choose_spec.1
    · exact ⟨le_rfl, hxy⟩
  have hσmem : ∀ x y, x ≤ y → σ x y ∈ Icc x y := by
    intro x y hxy
    simp only [hσdef]
    split
    · next h => exact h.choose_spec.1
    · exact ⟨le_rfl, hxy⟩
  have hτval : ∀ x y, a ≤ x → x < y → y ≤ b → supOn f x y - η < f (τ x y) := by
    intro x y hx hxy hy
    have hex : ∃ z, z ∈ Icc x y ∧ supOn f x y - η < f z := by
      obtain ⟨v, hv, hlt⟩ := exists_lt_of_lt_csSup (img_nonempty (f := f) hxy.le)
        (show supOn f x y - η < sSup (f '' Icc x y) by
          simp only [supOn] at *; linarith)
      obtain ⟨z, hz, rfl⟩ := hv
      exact ⟨z, hz, hlt⟩
    have : τ x y = hex.choose := by simp only [hτdef]; rw [dif_pos hex]
    rw [this]
    exact hex.choose_spec.2
  have hσval : ∀ x y, a ≤ x → x < y → y ≤ b → f (σ x y) < infOn f x y + η := by
    intro x y hx hxy hy
    have hex : ∃ z, z ∈ Icc x y ∧ f z < infOn f x y + η := by
      obtain ⟨v, hv, hlt⟩ := exists_lt_of_csInf_lt (img_nonempty (f := f) hxy.le)
        (show sInf (f '' Icc x y) < infOn f x y + η by
          simp only [infOn] at *; linarith)
      obtain ⟨z, hz, rfl⟩ := hv
      exact ⟨z, hz, hlt⟩
    have : σ x y = hex.choose := by simp only [hσdef]; rw [dif_pos hex]
    rw [this]
    exact hex.choose_spec.2
  obtain ⟨δ, hδ, hR⟩ := riemann_sums_integrable hab hf (ε / 4) (by linarith)
  refine ⟨δ, hδ, fun P hP hm => ?_⟩
  have hRτ := hR P hP hm τ hτmem
  have hRσ := hR P hP hm σ hσmem
  -- `U(f, P) − η(b − a) ≤ Rτ` and `Rσ ≤ L(f, P) + η(b − a)`
  have hUsum : chainSum (fun x y => (supOn f x y - η) * (y - x)) (pts P)
      = upperSum f P + (-η) * (b - a) := by
    rw [show (fun x y => (supOn f x y - η) * (y - x))
        = fun x y => supOn f x y * (y - x) + (-η) * (y - x) by funext x y; ring,
      chainSum_add, chainSum_width hP]
    rfl
  have hLsum : chainSum (fun x y => (infOn f x y + η) * (y - x)) (pts P)
      = lowerSum f P + η * (b - a) := by
    rw [show (fun x y => (infOn f x y + η) * (y - x))
        = fun x y => infOn f x y * (y - x) + η * (y - x) by funext x y; ring,
      chainSum_add, chainSum_width hP]
    rfl
  have hup : upperSum f P + (-η) * (b - a)
      ≤ chainSum (fun x y => f (τ x y) * (y - x)) (pts P) := by
    rw [← hUsum]
    exact chainSum_le (fun x y hx hxy hy =>
      mul_le_mul_of_nonneg_right (hτval x y hx hxy hy).le (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
  have hlo : chainSum (fun x y => f (σ x y) * (y - x)) (pts P)
      ≤ lowerSum f P + η * (b - a) := by
    rw [← hLsum]
    exact chainSum_le (fun x y hx hxy hy =>
      mul_le_mul_of_nonneg_right (hσval x y hx hxy hy).le (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
  rw [abs_lt] at hRτ hRσ
  have hηb : η * (b - a) = ε / 8 := by
    simp only [hηdef]; field_simp
  linarith [hRτ.2, hRσ.1]

/-- **Theorem 1 of the Appendix**, proved the 4th edition's way: "since the Riemann sum
and the integral both lie between `L(f, P)` and `U(f, P)`, this amounts to showing that
`U(f, P) − L(f, P) < ε` for every partition of small enough mesh", which is
`gap_of_mesh`.  (The 3rd-edition proof is `Chapter13.riemann_sums_integrable`.) -/
theorem appendix_theorem1 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) →
        |chainSum (fun x y => f (τ x y) * (y - x)) (pts P) - integral f a b| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hgap⟩ := gap_of_mesh hab hf ε hε
  refine ⟨δ, hδ, fun P hP hm τ hτ => ?_⟩
  have hL : lowerSum f P ≤ chainSum (fun x y => f (τ x y) * (y - x)) (pts P) :=
    chainSum_le (fun x y hx hxy hy =>
      mul_le_mul_of_nonneg_right
        (infOn_le hf.1 hx hy (hτ x y hxy.le)) (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
  have hU : chainSum (fun x y => f (τ x y) * (y - x)) (pts P) ≤ upperSum f P :=
    chainSum_le (fun x y hx hxy hy =>
      mul_le_mul_of_nonneg_right
        (le_supOn hf.1 hx hy (hτ x y hxy.le)) (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
  have h1 := lower_le_integral hf hab hP
  have h2 := integral_le_upper hf hab hP
  have h3 := hgap P hP hm
  rw [abs_lt]
  constructor <;> linarith

end Chapter13
end Fourth
end Spivak
