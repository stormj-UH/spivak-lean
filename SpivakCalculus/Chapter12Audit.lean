/-
# Spivak, *Calculus*, Chapter 12: audit additions

Statements added after checking the Chapter 12 problems against the printed book:

* Problem 7 asks *on which intervals `[a, b]`* the functions are one-one; the answer (see
  Spivak's answers) is "exactly the intervals contained in one of the monotonicity pieces".
  `Chapter12Problems`/`Chapter12ProblemsB` prove only the "if" half (monotonicity on the
  pieces); the full characterizations are `problem7_i_iff`, `problem7_ii_iff`,
  `problem7_iii_iff`, `problem7_iv_iff`.
* Problem 23(b) asks for *several* examples of continuous `f = f⁻¹` with exactly one fixed
  point: the family `f(x) = c − x` (`problem23_b_family`).
-/
import SpivakCalculus.Chapter12ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter12

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Chapter11 Set Real

/-- A continuous function which, inside `(a, b)`, has a strict interior maximum
(`f(x) < f(c) > f(z)` for some `a < x < c < z < b`) is not one-one on `[a, b]`
(by Theorem 2 it would be monotone). -/
theorem not_injOn_of_peak {f : ℝ → ℝ} (hf : Continuous f) {a b x c z : ℝ} (hax : a < x)
    (hxc : x < c) (hcz : c < z) (hzb : z < b) (hx : f x < f c) (hz : f z < f c) :
    ¬ InjOn f (Icc a b) := by
  intro hinj
  have hmem : ∀ t, a < t → t < b → t ∈ Icc a b := fun t h1 h2 => ⟨h1.le, h2.le⟩
  rcases theorem2 (I := Icc a b) ordConnected_Icc
      (fun t _ => Bridge.of_continuousAt hf.continuousAt) hinj with h | h
  · have := h (hmem c (hax.trans hxc) (hcz.trans hzb)) (hmem z (by linarith) hzb) hcz
    linarith
  · have := h (hmem x hax (by linarith)) (hmem c (hax.trans hxc) (hcz.trans hzb)) hxc
    linarith

/-- The same for a strict interior minimum. -/
theorem not_injOn_of_valley {f : ℝ → ℝ} (hf : Continuous f) {a b x c z : ℝ} (hax : a < x)
    (hxc : x < c) (hcz : c < z) (hzb : z < b) (hx : f c < f x) (hz : f c < f z) :
    ¬ InjOn f (Icc a b) := by
  intro hinj
  exact not_injOn_of_peak (f := fun t => -f t) hf.neg hax hxc hcz hzb (by simpa using hx)
    (by simpa using hz) (fun u hu v hv huv => hinj hu hv (by simpa using huv))

/-- Problem 7(i): `x³ − 3x²` is one-one on `[a, b]` exactly when `[a, b]` is contained in
`(−∞, 0]`, `[0, 2]` or `[2, ∞)`. -/
theorem problem7_i_iff {a b : ℝ} (hab : a < b) :
    InjOn (fun x : ℝ => x ^ 3 - 3 * x ^ 2) (Icc a b) ↔
      Icc a b ⊆ Iic 0 ∨ Icc a b ⊆ Icc 0 2 ∨ Icc a b ⊆ Ici 2 := by
  obtain ⟨h1, h2, h3⟩ := problem7_i
  constructor
  · intro hinj
    have hc : Continuous (fun x : ℝ => x ^ 3 - 3 * x ^ 2) := by fun_prop
    by_contra hne
    simp only [not_or, Icc_subset_Iic_iff hab.le, Icc_subset_Icc_iff hab.le,
      Icc_subset_Ici_iff hab.le, not_le, not_and_or] at hne
    obtain ⟨hb0, hmid, ha2⟩ := hne
    rcases lt_or_ge a 0 with ha0 | ha0
    · -- `0` is inside `(a, b)`: a strict local maximum
      set e := min (min (-a) b) 1 / 2 with he
      have he0 : 0 < e := by
        have : 0 < min (min (-a) b) 1 := lt_min (lt_min (by linarith) hb0) one_pos
        linarith
      have hea : e < -a := by
        have : min (min (-a) b) 1 ≤ -a := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have heb : e < b := by
        have : min (min (-a) b) 1 ≤ b := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have he1 : e < 1 := by
        have : min (min (-a) b) 1 ≤ 1 := min_le_right _ _
        linarith
      refine not_injOn_of_peak hc (x := -e) (c := 0) (z := e) (by linarith) (by linarith)
        he0 heb ?_ ?_ hinj
      · show (-e) ^ 3 - 3 * (-e) ^ 2 < 0 ^ 3 - 3 * 0 ^ 2
        nlinarith [mul_pos he0 he0, mul_pos (mul_pos he0 he0) he0]
      · show e ^ 3 - 3 * e ^ 2 < 0 ^ 3 - 3 * 0 ^ 2
        nlinarith [mul_pos he0 he0, mul_pos (mul_pos he0 he0) he0]
    · have hb2 : 2 < b := by
        rcases hmid with h | h
        · linarith
        · exact h
      -- `2` is inside `(a, b)`: a strict local minimum
      set e := min (min (2 - a) (b - 2)) 1 / 2 with he
      have he0 : 0 < e := by
        have : 0 < min (min (2 - a) (b - 2)) 1 :=
          lt_min (lt_min (by linarith) (by linarith)) one_pos
        linarith
      have hea : e < 2 - a := by
        have : min (min (2 - a) (b - 2)) 1 ≤ 2 - a := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have heb : e < b - 2 := by
        have : min (min (2 - a) (b - 2)) 1 ≤ b - 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have he1 : e < 1 := by
        have : min (min (2 - a) (b - 2)) 1 ≤ 1 := min_le_right _ _
        linarith
      refine not_injOn_of_valley hc (x := 2 - e) (c := 2) (z := 2 + e) (by linarith)
        (by linarith) (by linarith) (by linarith) ?_ ?_ hinj
      · show (2:ℝ) ^ 3 - 3 * 2 ^ 2 < (2 - e) ^ 3 - 3 * (2 - e) ^ 2
        nlinarith [mul_pos he0 he0, mul_pos (mul_pos he0 he0) he0]
      · show (2:ℝ) ^ 3 - 3 * 2 ^ 2 < (2 + e) ^ 3 - 3 * (2 + e) ^ 2
        nlinarith [mul_pos he0 he0, mul_pos (mul_pos he0 he0) he0]
  · rintro (h | h | h)
    · exact (h1.mono h).injOn
    · exact (h2.mono h).injOn
    · exact (h3.mono h).injOn

/-- Problem 7(ii): `x⁵ + x` is one-one on every interval. -/
theorem problem7_ii_iff (a b : ℝ) : InjOn (fun x : ℝ => x ^ 5 + x) (Icc a b) :=
  problem7_ii.injective.injOn

/-- Problem 7(iii): `1/(1 + x²)` is one-one on `[a, b]` exactly when `[a, b]` is contained in
`(−∞, 0]` or `[0, ∞)`. -/
theorem problem7_iii_iff {a b : ℝ} (hab : a < b) :
    InjOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Icc a b) ↔ Icc a b ⊆ Iic 0 ∨ Icc a b ⊆ Ici 0 := by
  obtain ⟨h1, h2⟩ := problem7_iii
  constructor
  · intro hinj
    have hc : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
      continuous_const.div (by fun_prop) (fun x => by positivity)
    by_contra hne
    simp only [not_or, Icc_subset_Iic_iff hab.le, Icc_subset_Ici_iff hab.le, not_le] at hne
    obtain ⟨hb0, ha0⟩ := hne
    refine not_injOn_of_peak hc (x := a / 2) (c := 0) (z := b / 2) (by linarith)
      (by linarith) (by linarith) (by linarith) ?_ ?_ hinj
    · exact h1 (show a / 2 ≤ 0 by linarith) (show (0:ℝ) ≤ 0 from le_rfl) (by linarith)
    · exact h2 (show (0:ℝ) ≤ 0 from le_rfl) (show (0:ℝ) ≤ b / 2 by linarith) (by linarith)
  · rintro (h | h)
    · exact (h1.mono h).injOn
    · exact (h2.mono h).injOn

/-- Problem 7(iv): `(x + 1)/(x² + 1)` is one-one on `[a, b]` exactly when `[a, b]` is
contained in `(−∞, −1 − √2]`, `[−1 − √2, −1 + √2]` or `[−1 + √2, ∞)`. -/
theorem problem7_iv_iff {a b : ℝ} (hab : a < b) :
    InjOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Icc a b) ↔
      Icc a b ⊆ Iic (-1 - √2) ∨ Icc a b ⊆ Icc (-1 - √2) (-1 + √2) ∨
        Icc a b ⊆ Ici (-1 + √2) := by
  obtain ⟨h1, h2, h3⟩ := problem7_iv
  have hs0 : 0 < √2 := by positivity
  constructor
  · intro hinj
    have hc : Continuous (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) :=
      (by fun_prop : Continuous (fun x : ℝ => x + 1)).div (by fun_prop) (fun x => by positivity)
    by_contra hne
    simp only [not_or, Icc_subset_Iic_iff hab.le, Icc_subset_Icc_iff hab.le,
      Icc_subset_Ici_iff hab.le, not_le, not_and_or] at hne
    obtain ⟨hb1, hmid, ha2⟩ := hne
    set c₁ := -1 - √2
    set c₂ := -1 + √2
    have hc12 : c₁ < c₂ := by simp only [c₁, c₂]; linarith
    rcases lt_or_ge a c₁ with ha1 | ha1
    · -- `c₁` is inside `(a, b)`: a strict minimum
      set x := max (a + (c₁ - a) / 2) (c₁ - 1)
      set z := min (c₁ + (b - c₁) / 2) (c₁ + (c₂ - c₁) / 2)
      have hx1 : a < x := lt_max_of_lt_left (by linarith)
      have hx2 : x < c₁ := max_lt (by linarith) (by linarith)
      have hz1 : c₁ < z := lt_min (by linarith) (by linarith)
      have hz2 : z < b := min_lt_of_left_lt (by linarith)
      have hz3 : z ≤ c₂ := (min_le_right _ _).trans (by linarith)
      refine not_injOn_of_valley hc hx1 hx2 hz1 hz2 ?_ ?_ hinj
      · exact h1 (show x ≤ c₁ from hx2.le) (show c₁ ≤ c₁ from le_rfl) hx2
      · exact h2 ⟨le_rfl, hc12.le⟩ ⟨hz1.le, hz3⟩ hz1
    · have hb2 : c₂ < b := by
        rcases hmid with h | h
        · linarith
        · exact h
      -- `c₂` is inside `(a, b)`: a strict maximum
      set x := max (a + (c₂ - a) / 2) (c₂ - (c₂ - c₁) / 2)
      set z := c₂ + (b - c₂) / 2
      have hx1 : a < x := lt_max_of_lt_left (by linarith)
      have hx2 : x < c₂ := max_lt (by linarith) (by linarith)
      have hx3 : c₁ ≤ x := le_max_of_le_right (by linarith)
      have hz1 : c₂ < z := by simp only [z]; linarith
      have hz2 : z < b := by simp only [z]; linarith
      refine not_injOn_of_peak hc hx1 hx2 hz1 hz2 ?_ ?_ hinj
      · exact h2 ⟨hx3, hx2.le⟩ ⟨hc12.le, le_rfl⟩ hx2
      · exact h3 (show c₂ ≤ c₂ from le_rfl) (show c₂ ≤ z from hz1.le) hz1
  · rintro (h | h | h)
    · exact (h1.mono h).injOn
    · exact (h2.mono h).injOn
    · exact (h3.mono h).injOn

/-- Problem 23(b), several examples: for every `c`, `f(x) = c − x` is continuous, equals its
own inverse, and has exactly one fixed point, `c/2`.  (`c = 0` is Spivak's `f(x) = −x`.) -/
theorem problem23_b_family (c : ℝ) :
    Continuous (fun x : ℝ => c - x) ∧ (∀ x : ℝ, c - (c - x) = x) ∧
      ∀ x : ℝ, c - x = x ↔ x = c / 2 := by
  refine ⟨by fun_prop, fun x => by ring, fun x => ⟨fun h => by linarith, fun h => by
    rw [h]; ring⟩⟩

end Chapter12
end Spivak
