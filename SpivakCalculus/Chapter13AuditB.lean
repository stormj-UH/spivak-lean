/-
# Spivak, *Calculus*, Chapter 13: audit additions (B)

Problem 16 is printed without any sign restriction on `c`:
`∫_{ca}^{cb} f(t) dt = c ∫ₐᵇ f(ct) dt`.  `Chapter13Problems.problem16` only covers `c > 0`.
Here:

* `chainSum_reverse`, `pts_image_neg`, `sums_image_neg`: reversing a partition.
* `integral_reflect`: for `f(-x)` integrable on `[a, b]`, `f` is integrable on `[-b, -a]`
  and `∫ₐᵇ f(-x) dx = ∫_{-b}^{-a} f`, proved directly with lower and upper sums.
* `problem16_neg` (`c < 0`), `problem16_all` (every `c`, `a < b`) and `problem16_general`
  (every `c` and every `a, b`, with Spivak's conventions for `∫ₐᵇ` when `a ≥ b`).
-/
import SpivakCalculus.Chapter14Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set

/-- Summing over a reversed list is summing with the arguments swapped. -/
theorem chainSum_reverse (φ : ℝ → ℝ → ℝ) :
    ∀ l : List ℝ, chainSum φ l.reverse = chainSum (fun x y => φ y x) l
  | [] => rfl
  | [x] => rfl
  | x :: y :: r => by
    have ih := chainSum_reverse φ (y :: r)
    have key : ∀ (m : List ℝ) (u v : ℝ),
        chainSum φ (m ++ [v, u]) = chainSum φ (m ++ [v]) + φ v u := by
      intro m u v
      induction m with
      | nil => simp
      | cons p m ihm =>
        cases m with
        | nil => simp; try ring
        | cons q m => simp only [List.cons_append, chainSum_cons_cons] at ihm ⊢; rw [ihm]; ring
    have hrev : (x :: y :: r).reverse = (y :: r).reverse.dropLast ++ [y, x] := by
      have : (y :: r).reverse = (y :: r).reverse.dropLast ++ [y] := by
        rw [List.dropLast_append_getLast?]; simp
      rw [List.reverse_cons, this]; simp
    have hrev' : (y :: r).reverse = (y :: r).reverse.dropLast ++ [y] := by
      rw [List.dropLast_append_getLast?]; simp
    rw [hrev, key, ← hrev', ih, chainSum_cons_cons]; ring

theorem pts_image_neg (P : Finset ℝ) :
    pts (P.image (fun t => -t)) = ((pts P).map (fun t => -t)).reverse := by
  apply pts_eq_of
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact (pts_pairwise P).imp fun h => neg_lt_neg h
  · rw [Multiset.coe_reverse, Finset.image_val, Multiset.dedup_eq_self.mpr, ← Multiset.map_coe]
    · unfold pts; rw [Finset.sort_eq]
    · exact Multiset.Nodup.map neg_injective P.nodup

theorem isPartition_image_neg {P : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b) :
    IsPartition (P.image (fun t => -t)) (-b) (-a) :=
  ⟨Finset.mem_image_of_mem _ hP.right, Finset.mem_image_of_mem _ hP.left, fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := hP.sub x hx
    exact ⟨by linarith [this.2], by linarith [this.1]⟩⟩

theorem image_neg_Icc' (x y : ℝ) : (fun t : ℝ => -t) '' Icc x y = Icc (-y) (-x) := by
  ext z; simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; exact ⟨-z, ⟨by linarith, by linarith⟩, neg_neg z⟩

theorem sums_image_neg (f : ℝ → ℝ) (P : Finset ℝ) :
    lowerSum f (P.image (fun t => -t)) = lowerSum (fun t => f (-t)) P ∧
      upperSum f (P.image (fun t => -t)) = upperSum (fun t => f (-t)) P := by
  have hinf : ∀ x y, infOn f (-y) (-x) = infOn (fun t => f (-t)) x y :=
    fun x y => by unfold infOn; rw [← image_neg_Icc', image_image]
  have hsup : ∀ x y, supOn f (-y) (-x) = supOn (fun t => f (-t)) x y :=
    fun x y => by unfold supOn; rw [← image_neg_Icc', image_image]
  unfold lowerSum upperSum
  rw [pts_image_neg, chainSum_reverse, chainSum_map, chainSum_reverse, chainSum_map]
  constructor <;> refine chainSum_congr (fun x y => ?_) _
  · rw [hinf]; ring
  · rw [hsup]; ring

/-- Reflection: if `x ↦ f(-x)` is integrable on `[a, b]`, then `f` is integrable on
`[-b, -a]` and `∫ₐᵇ f(-x) dx = ∫_{-b}^{-a} f(x) dx`. -/
theorem integral_reflect {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Integrable (fun t => f (-t)) a b) :
    Integrable f (-b) (-a) ∧ integral (fun t => f (-t)) a b = integral f (-b) (-a) := by
  have hab' : -b < -a := by linarith
  have hpre : ∀ Q, IsPartition Q (-b) (-a) → ∃ P, IsPartition P a b ∧ Q = P.image (fun t => -t) := by
    intro Q hQ
    refine ⟨Q.image (fun t => -t), by simpa using isPartition_image_neg hQ, ?_⟩
    rw [Finset.image_image]; ext z; simp
  have hbdd : BddOn f (-b) (-a) := by
    obtain ⟨M, hM⟩ := hf.1
    refine ⟨M, fun z hz => ?_⟩
    have := hM (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    simpa using this
  have hint : Integrable f (-b) (-a) := (theorem2 hbdd hab'.le).mpr fun ε hε => by
    obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf ε hε
    refine ⟨P.image (fun t => -t), isPartition_image_neg hP, ?_⟩
    rw [(sums_image_neg f P).1, (sums_image_neg f P).2]; exact hPε
  refine ⟨hint, integral_unique hint hab' fun Q hQ => ?_⟩
  obtain ⟨P, hP, rfl⟩ := hpre Q hQ
  rw [(sums_image_neg f P).1, (sums_image_neg f P).2]
  exact ⟨lower_le_integral hf hab hP, integral_le_upper hf hab hP⟩

/-- Problem 16 for `c < 0`: `∫_{ca}^{cb} f(t) dt = c ∫ₐᵇ f(ct) dt`. -/
theorem problem16_neg {f : ℝ → ℝ} {a b c : ℝ} (hc : c < 0) (hab : a < b)
    (hf : Integrable (fun t => f (c * t)) a b) :
    integral f (c * a) (c * b) = c * integral (fun t => f (c * t)) a b := by
  set d := -c with hd
  have hd0 : 0 < d := by linarith
  have hg : (fun t => f (c * t)) = fun t => (fun u => f (-u)) (d * t + 0) := by
    funext t; simp [hd]
  rw [hg] at hf ⊢
  have h1 := integral_affine hd0 (β := 0) (f := fun u => f (-u)) hab hf
  simp only [add_zero] at h1
  have h2 := integral_reflect (by nlinarith) h1.1
  have e1 : -(d * b) = c * b := by simp [hd]
  have e2 : -(d * a) = c * a := by simp [hd]
  rw [e1, e2] at h2
  rw [Chapter14.integral_swap f (c * a) (c * b), ← h2.2, h1.2, hd]
  simp only [add_zero]; ring

/-- Problem 16 as printed, for every `c`: `∫_{ca}^{cb} f(t) dt = c ∫ₐᵇ f(ct) dt`
(for `c = 0` both sides are `0` by the convention `∫ₓˣ = 0`). -/
theorem problem16_all {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : Integrable (fun t => f (c * t)) a b) :
    integral f (c * a) (c * b) = c * integral (fun t => f (c * t)) a b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact problem16_neg hc hab hf
  · simp [integral]
  · exact problem16 hc hab hf

/-- Problem 16 for every `c` and every `a, b` (with `∫ₐᵇ = -∫ᵦᵃ`, `∫ₐᵃ = 0`). -/
theorem problem16_general {f : ℝ → ℝ} {a b c : ℝ}
    (hf : Integrable (fun t => f (c * t)) (min a b) (max a b)) :
    integral f (c * a) (c * b) = c * integral (fun t => f (c * t)) a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [min_eq_left h.le, max_eq_right h.le] at hf; exact problem16_all h hf
  · simp [integral]
  · rw [min_eq_right h.le, max_eq_left h.le] at hf
    rw [Chapter14.integral_swap f, Chapter14.integral_swap (fun t => f (c * t)),
      problem16_all h hf]; ring

end Chapter13
end Spivak
