/-
# Spivak, *Calculus*, 4th edition, Chapter 11, Appendix: the new and changed problems

The 4th edition's appendix on convexity keeps the 3rd edition's thirteen problems (with
3rd-ed Problem 3 moved to the end as 4th-ed Problem 12; see `docs/fourth/chapter11.md`),
and changes two of them:

* **Problem 8(c)** (3rd-ed 9(c)) now asks for *strict* Jensen's inequality,
  `f (∑ pᵢxᵢ) < ∑ pᵢ f(xᵢ)`, for `n > 1` positive weights (`appendix_problem8_c`).
* **Problem 9(b)** is new: if `f` is convex on `[a, b]`, `g` is convex on `[b, c]`,
  `f(b) = g(b)` and `f'₋(b) ≤ g'₊(b)`, then the function which is `f` on `[a, b]` and `g`
  on `[b, c]` is convex on `[a, c]` (`appendix_problem9_b`).

**Correction to Spivak (4th ed.):** strict Jensen fails when all the `xᵢ` are equal (both
sides are then equal), so `appendix_problem8_c` assumes that two of them differ.

Supporting lemmas: `slope_mid_left`, `slope_mid_right` (the three-slope inequalities),
`chord_lt_leftDeriv` and `rightDeriv_lt_chord` (the one-sided-derivative versions of
Theorem 1 of the appendix).
-/
import SpivakCalculus.Chapter11AppendixB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter11Appendix

open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter11.Appendix Real Set

/-! ## Slope arithmetic -/

/-- If the slope over `[p, q]` is less than the slope over `[q, r]`, it is also less than
the slope over `[p, r]`. -/
theorem slope_mid_left {A B C p q r : ℝ} (hpq : p < q) (hqr : q < r)
    (h : (B - A) / (q - p) < (C - B) / (r - q)) : (B - A) / (q - p) < (C - A) / (r - p) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

/-- ... and the slope over `[p, r]` is then less than the slope over `[q, r]`. -/
theorem slope_mid_right {A B C p q r : ℝ} (hpq : p < q) (hqr : q < r)
    (h : (B - A) / (q - p) < (C - B) / (r - q)) : (C - A) / (r - p) < (C - B) / (r - q) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at h ⊢
  nlinarith

/-! ## One-sided derivatives of a convex function -/

/-- For a convex `f`, a chord ending at `b` from the left is less steep than the
left-hand derivative `f'₋(b)`. -/
theorem chord_lt_leftDeriv {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I)
    {b L : ℝ} (hb : b ∈ I) (hL : ApproachesBelow (fun h => (f (b + h) - f b) / h) 0 L)
    {u : ℝ} (hu : u ∈ I) (hub : u < b) : (f b - f u) / (b - u) < L := by
  have hum : u < (u + b) / 2 := by linarith
  have hmb : (u + b) / 2 < b := by linarith
  set m := (u + b) / 2 with hm
  have hmI : m ∈ I := hI.out hu hb ⟨hum.le, hmb.le⟩
  have hchord : (f b - f u) / (b - u) < (f b - f m) / (b - m) := chord_right hf hu hb hum hmb
  have hle : (f b - f m) / (b - m) ≤ L := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨δ, hδ, hq⟩ := hL ((f b - f m) / (b - m) - L) (by linarith)
    have hs0 : 0 < min (δ / 2) ((b - m) / 2) := lt_min (by linarith) (by linarith)
    have hsl : min (δ / 2) ((b - m) / 2) ≤ δ / 2 := min_le_left _ _
    have hsr : min (δ / 2) ((b - m) / 2) ≤ (b - m) / 2 := min_le_right _ _
    set s := min (δ / 2) ((b - m) / 2) with hs
    have hms : m < b - s := by linarith
    have hbsI : b - s ∈ I := hI.out hmI hb ⟨by linarith, by linarith⟩
    have hquot : |(f (b + -s) - f b) / -s - L| < (f b - f m) / (b - m) - L :=
      hq (-s) (by simp only [zero_sub, neg_neg]; exact hs0)
        (by simp only [zero_sub, neg_neg]; linarith)
    have heq : (f (b + -s) - f b) / -s = (f b - f (b - s)) / (b - (b - s)) := by
      rw [show b + -s = b - s by ring, show b - (b - s) = s by ring, div_neg, ← neg_div, neg_sub]
    rw [heq] at hquot
    have hchord2 : (f b - f m) / (b - m) < (f b - f (b - s)) / (b - (b - s)) :=
      chord_right hf hmI hb hms (by linarith)
    have := (abs_lt.mp hquot).2
    linarith
  linarith

/-- For a convex `g`, a chord starting at `b` to the right is steeper than the right-hand
derivative `g'₊(b)`. -/
theorem rightDeriv_lt_chord {g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hg : ConvexOnI g I)
    {b R : ℝ} (hb : b ∈ I) (hR : ApproachesAbove (fun h => (g (b + h) - g b) / h) 0 R)
    {v : ℝ} (hv : v ∈ I) (hbv : b < v) : R < (g v - g b) / (v - b) := by
  have hbm : b < (b + v) / 2 := by linarith
  have hmv : (b + v) / 2 < v := by linarith
  set m := (b + v) / 2 with hm
  have hmI : m ∈ I := hI.out hb hv ⟨hbm.le, hmv.le⟩
  have hchord : (g m - g b) / (m - b) < (g v - g b) / (v - b) := hg b hb v hv m hbm hmv
  have hle : R ≤ (g m - g b) / (m - b) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨δ, hδ, hq⟩ := hR (R - (g m - g b) / (m - b)) (by linarith)
    have hs0 : 0 < min (δ / 2) ((m - b) / 2) := lt_min (by linarith) (by linarith)
    have hsl : min (δ / 2) ((m - b) / 2) ≤ δ / 2 := min_le_left _ _
    have hsr : min (δ / 2) ((m - b) / 2) ≤ (m - b) / 2 := min_le_right _ _
    set s := min (δ / 2) ((m - b) / 2) with hs
    have hbs : b + s < m := by linarith
    have hsI : b + s ∈ I := hI.out hb hmI ⟨by linarith, by linarith⟩
    have hquot : |(g (b + s) - g b) / s - R| < R - (g m - g b) / (m - b) :=
      hq s (by simp only [sub_zero]; exact hs0) (by simp only [sub_zero]; linarith)
    have hchord2 : (g (b + s) - g b) / (b + s - b) < (g m - g b) / (m - b) :=
      hg b hb m hmI (b + s) (by linarith) hbs
    rw [show b + s - b = s by ring] at hchord2
    have := (abs_lt.mp hquot).1
    linarith
  linarith

/-! ## Problem 8(c) (changed): strict Jensen -/

/-- **Appendix Problem 8(c)** (changed in the 4th edition, which states Jensen's
inequality with a strict `<`): for positive weights `pᵢ` summing to `1` and points `xᵢ`
of an interval which are *not all equal*, a convex `f` satisfies
`f (∑ pᵢ xᵢ) < ∑ pᵢ f(xᵢ)`.

**Correction to Spivak (4th ed.):** without "not all equal" the inequality is an
equality, so the printed strict form is false as stated. -/
theorem appendix_problem8_c {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ConvexOnI f I) :
    ∀ (n : ℕ) (p x : Fin (n + 1) → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 → (∀ i, x i ∈ I) →
      (∃ i j, x i ≠ x j) → f (∑ i, p i * x i) < ∑ i, p i * f (x i) := by
  intro n
  induction n with
  | zero =>
    rintro p x hp hs hx ⟨i, j, hij⟩
    have h1 : i = j := by
      have hi := i.isLt
      have hj := j.isLt
      exact Fin.ext (by omega)
    exact absurd (congrArg x h1) hij
  | succ n ih =>
    rintro p x hp hs hx ⟨i0, j0, hij⟩
    rw [Fin.sum_univ_castSucc] at hs
    rw [Fin.sum_univ_castSucc (fun i => p i * x i), Fin.sum_univ_castSucc (fun i => p i * f (x i))]
    set t := ∑ i : Fin (n + 1), p i.castSucc with ht
    have htpos : 0 < t := Finset.sum_pos (fun i _ => hp _) Finset.univ_nonempty
    have htne : t ≠ 0 := htpos.ne'
    have hlast : p (Fin.last (n + 1)) = 1 - t := by linarith
    have ht1 : t < 1 := by linarith [hp (Fin.last (n + 1))]
    obtain ⟨hmem, hle⟩ := problem9 hI hf n (fun i => p i.castSucc / t)
      (fun i => x i.castSucc) (fun i => div_pos (hp _) htpos)
      (by rw [← Finset.sum_div, div_self htne]) (fun i => hx _)
    have hsum : ∑ i : Fin (n + 1), p i.castSucc * x i.castSucc =
        t * ∑ i : Fin (n + 1), p i.castSucc / t * x i.castSucc := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    have hsumf : ∑ i : Fin (n + 1), p i.castSucc * f (x i.castSucc) =
        t * ∑ i : Fin (n + 1), p i.castSucc / t * f (x i.castSucc) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by field_simp)
    rw [hsum, hsumf, hlast]
    by_cases hcase : ∃ i j : Fin (n + 1), x i.castSucc ≠ x j.castSucc
    · have hstrict : f (∑ i : Fin (n + 1), p i.castSucc / t * x i.castSucc) <
          ∑ i : Fin (n + 1), p i.castSucc / t * f (x i.castSucc) :=
        ih (fun i => p i.castSucc / t) (fun i => x i.castSucc)
          (fun i => div_pos (hp _) htpos) (by rw [← Finset.sum_div, div_self htne])
          (fun i => hx _) hcase
      have h1 := convex_weak hI hf hmem (hx (Fin.last (n + 1))) htpos.le ht1.le
      nlinarith
    · push_neg at hcase
      have hc : ∀ i : Fin (n + 1), x i.castSucc = x (0 : Fin (n + 1)).castSucc :=
        fun i => hcase i 0
      have hSc : ∑ i : Fin (n + 1), p i.castSucc / t * x i.castSucc
          = x (0 : Fin (n + 1)).castSucc := by
        have e : ∀ i : Fin (n + 1), p i.castSucc / t * x i.castSucc
            = p i.castSucc / t * x (0 : Fin (n + 1)).castSucc := fun i => by rw [hc i]
        rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_mul, ← Finset.sum_div,
          div_self htne, one_mul]
      have hTc : ∑ i : Fin (n + 1), p i.castSucc / t * f (x i.castSucc)
          = f (x (0 : Fin (n + 1)).castSucc) := by
        have e : ∀ i : Fin (n + 1), p i.castSucc / t * f (x i.castSucc)
            = p i.castSucc / t * f (x (0 : Fin (n + 1)).castSucc) := fun i => by rw [hc i]
        rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_mul, ← Finset.sum_div,
          div_self htne, one_mul]
      have hne : x (0 : Fin (n + 1)).castSucc ≠ x (Fin.last (n + 1)) := by
        intro hEq
        apply hij
        have hall : ∀ k : Fin (n + 2), x k = x (Fin.last (n + 1)) := by
          intro k
          rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
          · rw [hc j, hEq]
          · rfl
        rw [hall i0, hall j0]
      rw [hSc, hTc]
      exact (problem4 hI).mp hf _ (hx _) _ (hx (Fin.last (n + 1))) hne t htpos ht1

/-! ## Problem 9(b) (new): gluing two convex functions -/

/-- **Appendix Problem 9(b)** (new in the 4th edition): if `f` is convex on `[a, b]`,
`g` is convex on `[b, c]`, `f(b) = g(b)`, and the left-hand derivative of `f` at `b` is at
most the right-hand derivative of `g` at `b`, then the function equal to `f` on `[a, b]`
and to `g` on `[b, c]` is convex on `[a, c]`. -/
theorem appendix_problem9_b {f g : ℝ → ℝ} {a b c L R : ℝ} (hab : a < b) (hbc : b < c)
    (hf : ConvexOnI f (Icc a b)) (hg : ConvexOnI g (Icc b c)) (hval : f b = g b)
    (hL : ApproachesBelow (fun h => (f (b + h) - f b) / h) 0 L)
    (hR : ApproachesAbove (fun h => (g (b + h) - g b) / h) 0 R) (hLR : L ≤ R) :
    ConvexOnI (fun x => if x ≤ b then f x else g x) (Icc a c) := by
  have hHf : ∀ y, y ≤ b → (if y ≤ b then f y else g y) = f y := by
    intro y hy; simp [hy]
  have hHg : ∀ y, b ≤ y → (if y ≤ b then f y else g y) = g y := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hlt
    · simp [hval]
    · simp [not_le.mpr hlt]
  have hIab : (Icc a b).OrdConnected := ordConnected_Icc
  have hIbc : (Icc b c).OrdConnected := ordConnected_Icc
  intro u hu v hv x hux hxv
  show ((if x ≤ b then f x else g x) - (if u ≤ b then f u else g u)) / (x - u)
      < ((if v ≤ b then f v else g v) - (if u ≤ b then f u else g u)) / (v - u)
  rcases le_or_gt v b with hvb | hvb
  · -- everything on the left piece
    have hub : u ≤ b := le_trans hux.le (le_trans hxv.le hvb)
    have hxb : x ≤ b := le_trans hxv.le hvb
    rw [hHf u hub, hHf x hxb, hHf v hvb]
    exact hf u ⟨hu.1, hub⟩ v ⟨le_trans hu.1 (le_of_lt (lt_trans hux hxv)), hvb⟩ x hux hxv
  · rcases le_or_gt b u with hbu | hbu
    · -- everything on the right piece
      have hxb : b ≤ x := le_trans hbu hux.le
      have hvb' : b ≤ v := le_trans hxb hxv.le
      rw [hHg u hbu, hHg x hxb, hHg v hvb']
      exact hg u ⟨hbu, le_trans hux.le (le_trans hxv.le hv.2)⟩ v ⟨hvb', hv.2⟩ x hux hxv
    · -- `u < b < v`
      have huI : u ∈ Icc a b := ⟨hu.1, hbu.le⟩
      have hbIab : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      have hbIbc : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
      have hvI : v ∈ Icc b c := ⟨hvb.le, hv.2⟩
      have s1 : (f b - f u) / (b - u) < L := chord_lt_leftDeriv hIab hf hbIab hL huI hbu
      have s2 : R < (g v - f b) / (v - b) := by
        have h := rightDeriv_lt_chord hIbc hg hbIbc hR hvI hvb
        rwa [← hval] at h
      rcases lt_trichotomy x b with hxb | hxb | hxb
      · -- `u < x < b < v`
        have hxI : x ∈ Icc a b := ⟨le_trans hu.1 hux.le, hxb.le⟩
        have t1 : (f x - f u) / (x - u) < (f b - f u) / (b - u) := hf u huI b hbIab x hux hxb
        have t2 : (f b - f u) / (b - u) < (f b - f x) / (b - x) :=
          chord_right hf huI hbIab hux hxb
        have t3 : (f b - f x) / (b - x) < L := chord_lt_leftDeriv hIab hf hbIab hL hxI hxb
        have t4 : (f b - f x) / (b - x) < (g v - f b) / (v - b) := by linarith
        have t5 : (f b - f x) / (b - x) < (g v - f x) / (v - x) :=
          slope_mid_left hxb hvb t4
        have hkey : (f x - f u) / (x - u) < (g v - f x) / (v - x) := by linarith
        rw [hHf u hbu.le, hHf x hxb.le, hHg v hvb.le]
        exact slope_mid_left hux hxv hkey
      · -- `x = b`
        subst hxb
        have hkey : (f x - f u) / (x - u) < (g v - f x) / (v - x) := by linarith
        rw [hHf u hbu.le, hHf x le_rfl, hHg v hvb.le]
        exact slope_mid_left hux hxv hkey
      · -- `u < b < x < v`
        have hxIbc : x ∈ Icc b c := ⟨hxb.le, le_trans hxv.le hv.2⟩
        have s3 : R < (g x - f b) / (x - b) := by
          have h := rightDeriv_lt_chord hIbc hg hbIbc hR hxIbc hxb
          rwa [← hval] at h
        have hmid1 : (f b - f u) / (b - u) < (g x - f b) / (x - b) := by linarith
        have t2 : (g x - f u) / (x - u) < (g x - f b) / (x - b) :=
          slope_mid_right hbu hxb hmid1
        have t3 : (g x - g b) / (x - b) < (g v - g b) / (v - b) :=
          hg b hbIbc v hvI x hxb hxv
        have t4 : (g v - g b) / (v - b) < (g v - g x) / (v - x) :=
          chord_right hg hbIbc hvI hxb hxv
        have t5 : (g x - f b) / (x - b) < (g v - g x) / (v - x) := by
          rw [← hval] at t3 t4
          linarith
        have hkey : (g x - f u) / (x - u) < (g v - g x) / (v - x) := by linarith
        rw [hHf u hbu.le, hHg x hxb.le, hHg v hvb.le]
        exact slope_mid_left hux hxv hkey

end Chapter11Appendix
end Fourth
end Spivak
