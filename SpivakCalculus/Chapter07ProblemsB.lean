/-
# Spivak, *Calculus*, Chapter 7: the remaining problems

This file completes the problems of Chapter 7 not treated in `Chapter07.lean` and
`Chapter07Problems.lean`:

* Problem 1(v), (vi), (x): bounds and extreme values of three more functions;
* Problem 4(b): `n − k` is even for a polynomial of degree `n` with `k` roots
  counted with multiplicity;
* Problem 13(b), (c): the intermediate value property plus finitely many
  preimages of each value forces continuity;
* Problem 20(a)–(d): continuous functions taking every value exactly `n` times
  exist exactly for odd `n`.
-/
import SpivakCalculus.Chapter07Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter07

open Chapter05 Chapter06 Set Real

/-! ## Problem 1(v), (vi), (x) -/

open Classical in
/-- The function of Problem 1(v): `x²` for `x ≤ a`, `a + 2` for `x > a`. -/
noncomputable def f1v (a x : ℝ) : ℝ := if x ≤ a then x ^ 2 else a + 2

/-- Problem 1(v): on `(−a − 1, a + 1)` (nonempty iff `a > −1`) the function is
bounded (by `0` and `max((a+1)², a+2)`), always takes on its minimum, and takes
on its maximum exactly when `(a + 1)² ≤ a + 2`, i.e. `a ≤ (√5 − 1)/2`.

**Correction to Spivak (answer section):** the answer section (p. 618) says that
`f` has a maximum value only for `a ≤ [1 + √5]/2`.  The roots of
`a + 2 = (a + 1)²`, i.e. of `a² + a − 1 = 0`, are `(−1 ± √5)/2`, so the correct
bound is `a ≤ (−1 + √5)/2 = (√5 − 1)/2 ≈ 0.618`, not `(1 + √5)/2 ≈ 1.618`.
(For example at `a = 1` we have `(a + 1)² = 4 > 3 = a + 2`, and `f` has no
maximum on `(−2, 2)`.) -/
theorem problem1_v {a : ℝ} (ha : -1 < a) :
    (∀ x ∈ Ioo (-a - 1) (a + 1), 0 ≤ f1v a x ∧ f1v a x ≤ max ((a + 1) ^ 2) (a + 2)) ∧
      (∃ y ∈ Ioo (-a - 1) (a + 1), ∀ x ∈ Ioo (-a - 1) (a + 1), f1v a y ≤ f1v a x) ∧
      ((∃ y ∈ Ioo (-a - 1) (a + 1), ∀ x ∈ Ioo (-a - 1) (a + 1), f1v a x ≤ f1v a y) ↔
        (a + 1) ^ 2 ≤ a + 2) := by
  have hsq : ∀ x ∈ Ioo (-a - 1) (a + 1), x ^ 2 < (a + 1) ^ 2 := fun x hx => by
    nlinarith [hx.1, hx.2]
  refine ⟨fun x hx => ?_, ?_, ⟨fun ⟨y, hy, hmax⟩ => ?_, fun h => ?_⟩⟩
  · unfold f1v; split_ifs
    · exact ⟨sq_nonneg x, (hsq x hx).le.trans (le_max_left _ _)⟩
    · exact ⟨by linarith, le_max_right _ _⟩
  · -- the minimum: `a + 2` (if `a ≤ −1/2`), `a²` at `a` (if `−1/2 < a < 0`), `0` (if `a ≥ 0`)
    rcases le_or_gt a (-1 / 2) with h1 | h1
    · refine ⟨0, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
      unfold f1v; rw [if_neg (by linarith), if_neg (by linarith [hx.1])]
    rcases lt_or_ge a 0 with h2 | h2
    · refine ⟨a, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
      unfold f1v; rw [if_pos le_rfl]; split_ifs with h
      · nlinarith [hx.1]
      · nlinarith
    · refine ⟨0, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
      unfold f1v; rw [if_pos h2]; split_ifs
      · nlinarith
      · nlinarith
  · -- if `(a+1)² > a + 2`, values `x²` near `−a − 1` exceed every value
    by_contra hlt; push_neg at hlt
    have ha0 : 0 < a := by nlinarith
    have hfy : 0 ≤ f1v a y ∧ f1v a y < (a + 1) ^ 2 := by
      unfold f1v; split_ifs
      · exact ⟨sq_nonneg y, hsq y hy⟩
      · exact ⟨by linarith, hlt⟩
    set s := √(f1v a y)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = f1v a y := Real.sq_sqrt hfy.1
    have hsa : s < a + 1 := by nlinarith
    have e : f1v a (-(s + a + 1) / 2) = (-(s + a + 1) / 2) ^ 2 := by
      unfold f1v; rw [if_pos (by linarith)]
    have := hmax (-(s + a + 1) / 2) ⟨by linarith, by linarith⟩
    rw [e, ← hs2] at this
    nlinarith
  · have hm1 := le_max_left a (-a - 1)
    have hm2 := le_max_right a (-a - 1)
    have hm3 : max a (-a - 1) < a + 1 := max_lt (by linarith) (by linarith)
    have e : f1v a ((max a (-a - 1) + (a + 1)) / 2) = a + 2 := by
      unfold f1v; rw [if_neg (by linarith)]
    refine ⟨(max a (-a - 1) + (a + 1)) / 2, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
    rw [e]; unfold f1v; split_ifs
    · linarith [hsq x hx]
    · exact le_rfl

open Classical in
/-- The function of Problem 1(vi): `x²` for `x < a`, `a + 2` for `x ≥ a`. -/
noncomputable def f1vi (a x : ℝ) : ℝ := if x < a then x ^ 2 else a + 2

/-- Problem 1(vi): on `[−a − 1, a + 1]` (`a ≥ −1`) the function is bounded and
takes on its maximum, but takes on its minimum only when `a ≤ −1/2` or `a > 0`. -/
theorem problem1_vi {a : ℝ} (ha : -1 ≤ a) :
    (∀ x ∈ Icc (-a - 1) (a + 1), 0 ≤ f1vi a x ∧ f1vi a x ≤ max ((a + 1) ^ 2) (a + 2)) ∧
      (∃ y ∈ Icc (-a - 1) (a + 1), ∀ x ∈ Icc (-a - 1) (a + 1), f1vi a x ≤ f1vi a y) ∧
      ((∃ y ∈ Icc (-a - 1) (a + 1), ∀ x ∈ Icc (-a - 1) (a + 1), f1vi a y ≤ f1vi a x) ↔
        (a ≤ -1 / 2 ∨ 0 < a)) := by
  have hsq : ∀ x ∈ Icc (-a - 1) (a + 1), x ^ 2 ≤ (a + 1) ^ 2 := fun x hx => by
    nlinarith [hx.1, hx.2]
  have hI1 : -a - 1 ∈ Icc (-a - 1) (a + 1) := ⟨le_rfl, by linarith⟩
  have hI2 : a + 1 ∈ Icc (-a - 1) (a + 1) := ⟨by linarith, le_rfl⟩
  have hf2 : f1vi a (a + 1) = a + 2 := by unfold f1vi; rw [if_neg (by linarith)]
  refine ⟨fun x hx => ?_, ?_, ⟨fun ⟨y, hy, hmin⟩ => ?_, fun h => ?_⟩⟩
  · unfold f1vi; split_ifs
    · exact ⟨sq_nonneg x, (hsq x hx).trans (le_max_left _ _)⟩
    · exact ⟨by linarith, le_max_right _ _⟩
  · by_cases h : a + 2 ≤ f1vi a (-a - 1)
    · refine ⟨-a - 1, hI1, fun x hx => ?_⟩
      unfold f1vi at h ⊢; split_ifs at h ⊢ with h1 h2 h2
      · linarith [hsq x hx, show (-a - 1) ^ 2 = (a + 1) ^ 2 by ring]
      · linarith [hx.1]
      · linarith
      · exact h
    · refine ⟨a + 1, hI2, fun x hx => ?_⟩
      rw [hf2]; push_neg at h
      unfold f1vi at h ⊢; split_ifs at h ⊢ with h1 h2 h2
      · linarith [hsq x hx]
      · linarith [hx.1]
      · linarith
      · exact le_rfl
  · by_contra hc; push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    unfold f1vi at hmin
    by_cases hya : y < a
    · have := hmin ((y + a) / 2) ⟨by linarith [hy.1], by linarith⟩
      rw [if_pos hya, if_pos (by linarith)] at this
      nlinarith
    · have := hmin (-1 / 2) ⟨by linarith, by linarith⟩
      rw [if_neg hya, if_pos (by linarith)] at this
      linarith
  · rcases h with h | h
    · refine ⟨a + 1, hI2, fun x hx => ?_⟩
      rw [hf2]; unfold f1vi; rw [if_neg (by linarith [hx.1])]
    · refine ⟨0, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
      unfold f1vi; rw [if_pos h]; split_ifs
      · nlinarith
      · nlinarith

/-- Problem 1(x): `x` on the rationals, `0` on the irrationals, on `[0, a]`: it is
bounded by `0` and `a`, has minimum `0`, and takes on its maximum exactly when
`a` is rational. -/
theorem problem1_x {a : ℝ} (ha : 0 ≤ a) :
    (∀ x ∈ Icc 0 a, 0 ≤ ratId x ∧ ratId x ≤ a) ∧ (∀ x ∈ Icc 0 a, ratId 0 ≤ ratId x) ∧
      ((∃ y ∈ Icc 0 a, ∀ x ∈ Icc 0 a, ratId x ≤ ratId y) ↔ ∃ q : ℚ, (q : ℝ) = a) := by
  have hbd : ∀ x ∈ Icc 0 a, 0 ≤ ratId x ∧ ratId x ≤ a := fun x hx => by
    unfold ratId; split_ifs
    · exact ⟨hx.1, hx.2⟩
    · exact ⟨le_rfl, ha⟩
  have h0 : ratId 0 = 0 := by unfold ratId; split_ifs <;> rfl
  refine ⟨hbd, fun x hx => by rw [h0]; exact (hbd x hx).1, ⟨fun ⟨y, hy, hmax⟩ => ?_, ?_⟩⟩
  · by_contra hq
    -- `ratId y < a`, and a rational in between beats it
    have hlt : ratId y < a := by
      rcases lt_or_eq_of_le (hbd y hy).2 with h | h
      · exact h
      · exfalso; unfold ratId at h; split_ifs at h with hr
        · obtain ⟨q, rfl⟩ := hr; exact hq ⟨q, h⟩
        · exact hq ⟨0, by rw [← h]; simp⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (show (0:ℝ) < a from
      lt_of_le_of_ne ha (fun h => hq ⟨0, by rw [← h]; simp⟩)))
    have hq0 : (0:ℝ) ≤ q := (le_max_right _ _).trans hq1.le
    have := hmax q ⟨hq0, hq2.le⟩
    have e : ratId q = q := by unfold ratId; rw [if_pos ⟨q, rfl⟩]
    rw [e] at this
    linarith [le_max_left (ratId y) 0]
  · rintro ⟨q, rfl⟩
    refine ⟨q, ⟨ha, le_rfl⟩, fun x hx => ?_⟩
    have e : ratId q = q := by unfold ratId; rw [if_pos ⟨q, rfl⟩]
    rw [e]; exact (hbd x hx).2

/-! ## Problem 4(b): parity of the number of roots -/

open Polynomial in
/-- Spivak's notion of multiplicity agrees with the count of `a` among the roots:
if `f = (x − a)^m g` with `g(a) ≠ 0`, then `a` occurs exactly `m` times in
`f.roots`. -/
theorem multiplicity_spivak {f g : ℝ[X]} {a : ℝ} {m : ℕ} (hf : f = (X - C a) ^ m * g)
    (hg : ¬ g.IsRoot a) : f.roots.count a = m := by
  have hg0 : g ≠ 0 := fun h => hg (by rw [h]; simp)
  rw [count_roots, hf, mul_comm, rootMultiplicity_mul_X_sub_C_pow hg0,
    rootMultiplicity_eq_zero hg, zero_add]

open Polynomial in
/-- Problem 4(b): if `f` has degree `n` and `k` roots counted with multiplicity
(`k = card f.roots`), then `n − k` is even: dividing out the roots leaves a
polynomial without roots, which must have even degree by Theorem 9. -/
theorem problem4_b (f : ℝ[X]) (hf : f ≠ 0) : Even (f.natDegree - Multiset.card f.roots) := by
  obtain ⟨q, hmul, hdeg, hroots⟩ := exists_prod_multiset_X_sub_C_mul f
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hmul; exact hf hmul.symm
  rw [← hdeg, Nat.add_sub_cancel_left]
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  set n := q.natDegree
  set c := q.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  obtain ⟨x, hx⟩ := theorem9 hodd (fun k => q.coeff k / c)
  have heval : q.eval x = c * (x ^ n + ∑ k ∈ Finset.range n, q.coeff k / c * x ^ k) := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    rw [add_comm]; congr 1
    all_goals first
      | rfl
      | (refine Finset.sum_congr rfl fun k _ => ?_; field_simp)
  have hroot : q.IsRoot x := by rw [IsRoot, heval, hx, mul_zero]
  have : x ∈ q.roots := (mem_roots hq0).mpr hroot
  rw [hroots] at this
  exact Multiset.notMem_zero x this

/-! ## Problem 13(b), (c) -/

/-- `f` satisfies the conclusion of the Intermediate Value Theorem. -/
def IVP (f : ℝ → ℝ) : Prop :=
  ∀ u v, u < v → ∀ c, (f u < c ∧ c < f v) ∨ (f v < c ∧ c < f u) → ∃ x ∈ Ioo u v, f x = c

/-- Problem 13(c): a function with the intermediate value property which takes
on each value only finitely many times is continuous. -/
theorem problem13_c {f : ℝ → ℝ} (hivp : IVP f) (hfin : ∀ c, {x | f x = c}.Finite) (a : ℝ) :
    ContinuousAtPoint f a := by
  intro ε hε
  by_contra hno
  push_neg at hno
  -- the finitely many points where `f = f(a) ± ε/2`, none of them `a`
  set S := {x | f x = f a + ε / 2} ∪ {x | f x = f a - ε / 2}
  have hSfin : S.Finite := (hfin _).union (hfin _)
  have haS : a ∉ S := by
    rintro (h | h) <;> simp only [mem_setOf_eq] at h <;> linarith
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ s ∈ S, δ ≤ |s - a| := by
    by_cases hne : hSfin.toFinset.Nonempty
    · refine ⟨hSfin.toFinset.inf' hne (fun s => |s - a|), ?_, fun s hs =>
        Finset.inf'_le _ (hSfin.mem_toFinset.mpr hs)⟩
      show 0 < _
      rw [Finset.lt_inf'_iff]
      intro s hs
      exact abs_pos.mpr (sub_ne_zero.mpr fun h => haS (h ▸ hSfin.mem_toFinset.mp hs))
    · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hSfin.mem_toFinset.mpr hs⟩ hne⟩
  obtain ⟨x, hx, hfx⟩ := hno δ hδ
  have hxa : x ≠ a := fun h => by rw [h, sub_self, abs_zero] at hfx; linarith
  -- a point strictly between `a` and `x` where `f = f(a) ± ε/2`
  have key : ∀ c, ((f a < c ∧ c < f x) ∨ (f x < c ∧ c < f a)) → ∃ z, |z - a| < δ ∧ f z = c := by
    intro c hc
    rcases lt_or_gt_of_ne hxa with h | h
    · obtain ⟨z, hz, hfz⟩ := hivp x a h c (hc.symm.imp id id)
      refine ⟨z, ?_, hfz⟩
      rw [abs_lt] at hx ⊢; constructor <;> linarith [hz.1, hz.2]
    · obtain ⟨z, hz, hfz⟩ := hivp a x h c hc
      refine ⟨z, ?_, hfz⟩
      rw [abs_lt] at hx ⊢; constructor <;> linarith [hz.1, hz.2]
  rcases le_abs'.mp hfx with h | h
  · obtain ⟨z, hz, hfz⟩ := key (f a - ε / 2) (Or.inr ⟨by linarith, by linarith⟩)
    linarith [hδS z (Or.inr hfz)]
  · obtain ⟨z, hz, hfz⟩ := key (f a + ε / 2) (Or.inl ⟨by linarith, by linarith⟩)
    linarith [hδS z (Or.inl hfz)]

/-- Problem 13(b): a function with the intermediate value property which takes on
each value only once is continuous. -/
theorem problem13_b {f : ℝ → ℝ} (hivp : IVP f) (hinj : Function.Injective f) (a : ℝ) :
    ContinuousAtPoint f a :=
  problem13_c hivp (fun c => Set.Subsingleton.finite fun x hx y hy => hinj (hx.trans hy.symm)) a

/-! ## Problem 20: taking every value exactly `n` times -/

theorem cont_Icc {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (a b : ℝ) :
    ContinuousOnIcc f a b := fun x _ => hc x

theorem cont_sub_const {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) (y : ℝ) :
    ∀ x, ContinuousAtPoint (fun z => f z - y) x :=
  fun x => Bridge.of_continuousAt ((Bridge.to_continuousAt (hc x)).sub continuousAt_const)

theorem cont_neg {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) :
    ∀ x, ContinuousAtPoint (fun z => -f z) x :=
  fun x => Bridge.of_continuousAt (Bridge.to_continuousAt (hc x)).neg

theorem fiber_neg (f : ℝ → ℝ) (y : ℝ) : {x | -f x = y} = {x | f x = -y} := by
  ext x; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith

/-- A finset inside a set with `encard ≤ k` has at most `k` elements. -/
theorem card_le_of_sub {S : Set ℝ} {k : ℕ} (hS : S.encard ≤ k) {T : Finset ℝ}
    (hT : (T : Set ℝ) ⊆ S) : T.card ≤ k := by
  have := (Set.encard_le_encard hT).trans hS
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

/-- Three distinct points in a fiber with at most two points: impossible. -/
theorem three_pts {f : ℝ → ℝ} {w : ℝ} (hle : {x | f x = w}.encard ≤ 2) {p q r : ℝ}
    (hpq : p < q) (hqr : q < r) (hp : f p = w) (hq : f q = w) (hr : f r = w) : False := by
  have hT : (({p, q, r} : Finset ℝ) : Set ℝ) ⊆ {x | f x = w} := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have := card_le_of_sub (k := 2) (by exact_mod_cast hle) hT
  rw [Finset.card_eq_three.mpr ⟨p, q, r, hpq.ne, (hpq.trans hqr).ne, hqr.ne, rfl⟩] at this
  omega

/-- The heart of Problem 20(b): if `f(a) = f(b)` with `f > f(a)` on `(a, b)`, the
maximum `M` of `f` on `[a, b]` is taken twice; wherever the second point lies,
some value slightly below `M` is taken three times. -/
theorem twice_core {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x)
    (hfib : ∀ y, {x | f x = y}.encard ≤ 2) (hfib2 : ∀ y, (∃ x, f x = y) → {x | f x = y}.encard = 2)
    {a b : ℝ} (hab : a < b) (hfab : f a = f b) (hpos : ∀ x ∈ Ioo a b, f a < f x) : False := by
  obtain ⟨c, hcI, hcmax⟩ := theorem3 hab.le (cont_Icc hc a b)
  have hmid := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
  have hM : f a < f c := lt_of_lt_of_le hmid (hcmax _ ⟨by linarith, by linarith⟩)
  have hca : a < c := lt_of_le_of_ne hcI.1 (fun h => by rw [← h] at hM; linarith)
  have hcb : c < b := lt_of_le_of_ne hcI.2 (fun h => by rw [h, ← hfab] at hM; linarith)
  obtain ⟨u, v, huv, hS⟩ := Set.encard_eq_two.mp (hfib2 (f c) ⟨c, rfl⟩)
  have hu : f u = f c := (show u ∈ {x | f x = f c} by rw [hS]; simp)
  have hv : f v = f c := (show v ∈ {x | f x = f c} by rw [hS]; simp)
  have hcS : c ∈ ({u, v} : Set ℝ) := by rw [← hS]; rfl
  obtain ⟨c', hc'ne, hfc'⟩ : ∃ c', c' ≠ c ∧ f c' = f c := by
    rcases hcS with h | h
    · exact ⟨v, fun e => huv (by linarith), hv⟩
    · rw [mem_singleton_iff] at h; exact ⟨u, fun e => huv (by linarith), hu⟩
  have T : ∀ u v w, u < v → f u < w ∧ w < f v → ∃ x, x ∈ Ioo u v ∧ f x = w :=
    fun u v w h h' => theorem4 h (cont_Icc hc u v) h'
  have T' : ∀ u v w, u < v → f v < w ∧ w < f u → ∃ x, x ∈ Ioo u v ∧ f x = w :=
    fun u v w h h' => theorem5 h (cont_Icc hc u v) h'
  have hle := hfib
  by_cases hin : c' ∈ Ioo a b
  · -- two maximum points `c₁ < c₂` inside `(a, b)`
    have two : ∀ c₁ c₂, a < c₁ → c₁ < c₂ → c₂ < b → f c₁ = f c → f c₂ = f c → False := by
      intro c₁ c₂ h1 h12 h2 hf1 hf2
      obtain ⟨d, hdI, hdmin⟩ := theorem7 h12.le (cont_Icc hc c₁ c₂)
      have hdlt : f d < f c := by
        rcases lt_or_eq_of_le (hcmax d ⟨by linarith [hdI.1], by linarith [hdI.2]⟩) with h | h
        · exact h
        · exfalso
          have hm := hdmin ((c₁ + c₂) / 2) ⟨by linarith, by linarith⟩
          have hm' := hcmax ((c₁ + c₂) / 2) ⟨by linarith, by linarith⟩
          exact three_pts (hle (f c)) (show c₁ < (c₁ + c₂) / 2 by linarith)
            (show (c₁ + c₂) / 2 < c₂ by linarith) hf1 (by linarith) hf2
      have hd1 : c₁ < d := lt_of_le_of_ne hdI.1 (fun h => by rw [← h] at hdlt; linarith)
      have hd2 : d < c₂ := lt_of_le_of_ne hdI.2 (fun h => by rw [h] at hdlt; linarith)
      have hda : f a < f d := hpos d ⟨by linarith, by linarith⟩
      obtain ⟨p1, hp1, hfp1⟩ := T a c₁ ((f d + f c) / 2) h1 ⟨by linarith, by linarith⟩
      obtain ⟨p2, hp2, hfp2⟩ := T' c₁ d ((f d + f c) / 2) hd1 ⟨by linarith, by linarith⟩
      obtain ⟨p3, hp3, hfp3⟩ := T d c₂ ((f d + f c) / 2) hd2 ⟨by linarith, by linarith⟩
      exact three_pts (hle _) (hp1.2.trans hp2.1) (hp2.2.trans hp3.1) hfp1 hfp2 hfp3
    rcases lt_or_gt_of_ne hc'ne with h | h
    · exact two c' c hin.1 h hcb hfc' rfl
    · exact two c c' hca h hin.2 rfl hfc'
  · have hc'a : c' ≠ a := fun h => by rw [h] at hfc'; linarith
    have hc'b : c' ≠ b := fun h => by rw [h, ← hfab] at hfc'; linarith
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hin
    rcases hin with h | h
    · have h' : c' < a := lt_of_le_of_ne h hc'a
      obtain ⟨p0, hp0, hfp0⟩ := T' c' a ((f a + f c) / 2) h' ⟨by linarith, by linarith⟩
      obtain ⟨p1, hp1, hfp1⟩ := T a c ((f a + f c) / 2) hca ⟨by linarith, by linarith⟩
      obtain ⟨p2, hp2, hfp2⟩ := T' c b ((f a + f c) / 2) hcb ⟨by linarith, by linarith⟩
      exact three_pts (hle _) (hp0.2.trans hp1.1) (hp1.2.trans hp2.1) hfp0 hfp1 hfp2
    · have h' : b < c' := lt_of_le_of_ne h (Ne.symm hc'b)
      obtain ⟨p1, hp1, hfp1⟩ := T a c ((f a + f c) / 2) hca ⟨by linarith, by linarith⟩
      obtain ⟨p2, hp2, hfp2⟩ := T' c b ((f a + f c) / 2) hcb ⟨by linarith, by linarith⟩
      obtain ⟨p3, hp3, hfp3⟩ := T b c' ((f a + f c) / 2) h' ⟨by linarith, by linarith⟩
      exact three_pts (hle _) (hp1.2.trans hp2.1) (hp2.2.trans hp3.1) hfp1 hfp2 hfp3

/-- Problem 20(b): no continuous function takes on each value either `0` times
or exactly `2` times. -/
theorem problem20_b : ¬ ∃ f : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) ∧
    ∀ y, {x | f x = y}.encard = 0 ∨ {x | f x = y}.encard = 2 := by
  rintro ⟨f, hc, hf⟩
  have hle : ∀ g : ℝ → ℝ, (∀ y, {x | g x = y}.encard = 0 ∨ {x | g x = y}.encard = 2) →
      ∀ y, {x | g x = y}.encard ≤ 2 := by
    intro g h y; rcases h y with h | h <;> rw [h]; exact bot_le
  have h2 : ∀ g : ℝ → ℝ, (∀ y, {x | g x = y}.encard = 0 ∨ {x | g x = y}.encard = 2) →
      ∀ y, (∃ x, g x = y) → {x | g x = y}.encard = 2 := by
    intro g h y ⟨x, hx⟩
    rcases h y with h | h
    · rw [Set.encard_eq_zero] at h
      exact absurd (show x ∈ {x | g x = y} from hx) (by rw [h]; exact id)
    · exact h
  obtain ⟨u, v, hne, hS⟩ := Set.encard_eq_two.mp (h2 f hf (f 0) ⟨0, rfl⟩)
  have hu : f u = f 0 := (show u ∈ {x | f x = f 0} by rw [hS]; simp)
  have hv : f v = f 0 := (show v ∈ {x | f x = f 0} by rw [hS]; simp)
  -- order the two points
  obtain ⟨a, b, hab, ha, hb, hfib⟩ : ∃ a b, a < b ∧ f a = f 0 ∧ f b = f 0 ∧
      ∀ x, f x = f 0 → x = a ∨ x = b := by
    have hmem : ∀ x, f x = f 0 → x = u ∨ x = v := fun x hx => by
      have : x ∈ ({u, v} : Set ℝ) := by rw [← hS]; exact hx
      simpa using this
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, hu, hv, hmem⟩
    · exact ⟨v, u, h, hv, hu, fun x hx => (hmem x hx).symm⟩
  have hne' : ∀ x ∈ Ioo a b, f x - f a ≠ 0 := fun x hx h => by
    rcases hfib x (by linarith) with rfl | rfl
    · exact lt_irrefl _ hx.1
    · exact lt_irrefl _ hx.2
  rcases sign_const ordConnected_Ioo (fun x _ => cont_sub_const hc (f a) x) hne' with h | h
  · exact twice_core hc (hle f hf) (h2 f hf) hab (by rw [ha, hb]) (fun x hx => by linarith [h x hx])
  · -- apply the same argument to `−f`
    have hf' : ∀ y, {x | -f x = y}.encard = 0 ∨ {x | -f x = y}.encard = 2 := fun y => by
      rw [fiber_neg]; exact hf (-y)
    exact twice_core (cont_neg hc) (hle _ hf') (h2 _ hf') hab (by rw [ha, hb])
      (fun x hx => by linarith [h x hx])

/-- Problem 20(a): no continuous function takes on every value exactly twice. -/
theorem problem20_a : ¬ ∃ f : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) ∧
    ∀ y, {x | f x = y}.encard = 2 :=
  fun ⟨f, hc, hf⟩ => problem20_b ⟨f, hc, fun y => Or.inr (hf y)⟩

/-! ### Problem 20(d): even `n` -/

/-- An `n`-point set, listed in increasing order `x 0 < x 1 < ⋯ < x (n−1)`, with
"probes" `t j` interleaved: `t 0 < x 0 < t 1 < x 1 < ⋯ < x (n−1) < t n`. -/
theorem sorted_fiber {S : Set ℝ} {n : ℕ} (hS : S.encard = n) (hn : 1 ≤ n) :
    ∃ x t : ℕ → ℝ, (∀ j, t j < x j ∧ x j < t (j + 1)) ∧ (∀ i < n, x i ∈ S) ∧
      (∀ s ∈ S, ∃ i < n, x i = s) := by
  have hfin := Set.finite_of_encard_eq_coe hS
  have hcard : hfin.toFinset.card = n := by
    have := hS; rw [hfin.encard_eq_coe_toFinset_card] at this; exact_mod_cast this
  set e := hfin.toFinset.orderEmbOfFin hcard
  let x : ℕ → ℝ := fun i => if h : i < n then e ⟨i, h⟩ else e ⟨n - 1, by omega⟩ + ((i:ℝ) + 1 - n)
  have hx : StrictMono x := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    simp only [x]
    by_cases h1 : i + 1 < n
    · rw [dif_pos h1, dif_pos (by omega)]
      exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · rw [dif_neg h1]
      by_cases h2 : i < n
      · rw [dif_pos h2]
        have : i = n - 1 := by omega
        subst this
        push_cast [Nat.cast_sub hn]
        linarith
      · rw [dif_neg h2]; push_cast; linarith
  let t : ℕ → ℝ := fun j => if j = 0 then x 0 - 1 else (x (j - 1) + x j) / 2
  refine ⟨x, t, fun j => ⟨?_, ?_⟩, fun i hi => ?_, fun s hs => ?_⟩
  · simp only [t]; split_ifs with h
    · subst h; linarith
    · have := hx (show j - 1 < j by omega); linarith
  · simp only [t, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    have := hx (Nat.lt_succ_self j); linarith
  · simp only [x, dif_pos hi]
    exact hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)
  · have : s ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hfin.mem_toFinset.mpr hs
    obtain ⟨i, rfl⟩ := this
    exact ⟨i.1, i.2, by simp only [x, dif_pos i.2]⟩

theorem probes_facts {x t : ℕ → ℝ} (hint : ∀ j, t j < x j ∧ x j < t (j + 1)) :
    StrictMono t ∧ StrictMono x :=
  ⟨strictMono_nat_of_lt_succ fun j => (hint j).1.trans (hint j).2,
    strictMono_nat_of_lt_succ fun j => (hint j).2.trans (hint (j + 1)).1⟩

theorem probe_ne {x t : ℕ → ℝ} (hint : ∀ j, t j < x j ∧ x j < t (j + 1)) (i j : ℕ) :
    t j ≠ x i := by
  obtain ⟨ht, hx⟩ := probes_facts hint
  intro h
  rcases lt_or_ge i j with hij | hij
  · have := ht.monotone (show i + 1 ≤ j by omega); linarith [(hint i).2]
  · have := hx.monotone hij; linarith [(hint j).1]

/-- Counting preimages of a value slightly above `y`: each probe above `y`
contributes a preimage on each side of it, in disjoint intervals. -/
theorem count_plus {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) {n : ℕ}
    (hfib : ∀ v, {z | f z = v}.encard = n) {y : ℝ} {x t : ℕ → ℝ}
    (hint : ∀ j, t j < x j ∧ x j < t (j + 1)) (hx : ∀ j < n, f (x j) = y)
    (ht : ∀ j, f (t j) ≠ y) :
    ∑ j ∈ Finset.range n, ((if y < f (t j) then 1 else 0) + (if y < f (t (j + 1)) then 1 else 0))
      ≤ n := by
  obtain ⟨htm, hxm⟩ := probes_facts hint
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ j ≤ n, δ < |f (t j) - y| := by
    obtain ⟨j0, hj0, hmin⟩ := (Finset.range (n + 1)).exists_min_image
      (fun j => |f (t j) - y|) ⟨0, by simp⟩
    have hpos : 0 < |f (t j0) - y| := abs_pos.mpr (sub_ne_zero.mpr (ht j0))
    exact ⟨|f (t j0) - y| / 2, half_pos hpos, fun j hj =>
      (half_lt_self hpos).trans_le (hmin j (Finset.mem_range.mpr (by omega)))⟩
  set v := y + δ
  have hL : ∀ j, ∃ z, j < n → y < f (t j) → z ∈ Ioo (t j) (x j) ∧ f z = v := by
    intro j
    by_cases h : j < n ∧ y < f (t j)
    · have hb := hδt j h.1.le
      rw [abs_of_pos (by linarith [h.2])] at hb
      obtain ⟨z, hz, hfz⟩ := theorem5 (c := v) (hint j).1 (cont_Icc hc _ _) ⟨by rw [hx j h.1]; linarith, by linarith⟩
      exact ⟨z, fun _ _ => ⟨hz, hfz⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  have hR : ∀ j, ∃ z, j < n → y < f (t (j + 1)) → z ∈ Ioo (x j) (t (j + 1)) ∧ f z = v := by
    intro j
    by_cases h : j < n ∧ y < f (t (j + 1))
    · have hb := hδt (j + 1) h.1
      rw [abs_of_pos (by linarith [h.2])] at hb
      obtain ⟨z, hz, hfz⟩ := theorem4 (c := v) (hint j).2 (cont_Icc hc _ _) ⟨by rw [hx j h.1]; linarith, by linarith⟩
      exact ⟨z, fun _ _ => ⟨hz, hfz⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose zL hzL using hL
  choose zR hzR using hR
  set A := (Finset.range n).filter (fun j => y < f (t j))
  set B := (Finset.range n).filter (fun j => y < f (t (j + 1)))
  have mA : ∀ j ∈ A, zL j ∈ Ioo (t j) (x j) ∧ f (zL j) = v := fun j hj => by
    rw [Finset.mem_filter, Finset.mem_range] at hj; exact hzL j hj.1 hj.2
  have mB : ∀ j ∈ B, zR j ∈ Ioo (x j) (t (j + 1)) ∧ f (zR j) = v := fun j hj => by
    rw [Finset.mem_filter, Finset.mem_range] at hj; exact hzR j hj.1 hj.2
  have hinjA : Set.InjOn zL A := by
    intro i hi j hj h
    by_contra hne
    have e1 := (mA i hi).1; have e2 := (mA j hj).1
    rcases lt_or_gt_of_ne hne with hij | hij
    · have := htm.monotone (show i + 1 ≤ j by omega); linarith [(hint i).2, e1.2, e2.1]
    · have := htm.monotone (show j + 1 ≤ i by omega); linarith [(hint j).2, e1.1, e2.2]
  have hinjB : Set.InjOn zR B := by
    intro i hi j hj h
    by_contra hne
    have e1 := (mB i hi).1; have e2 := (mB j hj).1
    rcases lt_or_gt_of_ne hne with hij | hij
    · have := htm.monotone (show i + 1 ≤ j by omega); linarith [(hint j).1, e1.2, e2.1]
    · have := htm.monotone (show j + 1 ≤ i by omega); linarith [(hint i).1, e1.1, e2.2]
  have hdisj : Disjoint (A.image zL) (B.image zR) := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hzB
    have e1 := (mA i hi).1; have e2 := (mB j hj).1
    rcases le_or_gt i j with h | h
    · have := hxm.monotone h; linarith [e1.2, e2.1]
    · have := htm.monotone (show j + 1 ≤ i by omega); linarith [e1.1, e2.2]
  have hsub : ((A.image zL ∪ B.image zR : Finset ℝ) : Set ℝ) ⊆ {z | f z = v} := by
    intro z hz
    rw [Finset.coe_union, Set.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; exact (mA i hi).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; exact (mB i hi).2
  have hcardle := card_le_of_sub (hfib v).le hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjA,
    Finset.card_image_of_injOn hinjB, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib] at hcardle
  exact hcardle

/-- The same count for a value slightly below `y`. -/
theorem count_minus {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) {n : ℕ}
    (hfib : ∀ v, {z | f z = v}.encard = n) {y : ℝ} {x t : ℕ → ℝ}
    (hint : ∀ j, t j < x j ∧ x j < t (j + 1)) (hx : ∀ j < n, f (x j) = y)
    (ht : ∀ j, f (t j) ≠ y) :
    ∑ j ∈ Finset.range n, ((if f (t j) < y then 1 else 0) + (if f (t (j + 1)) < y then 1 else 0))
      ≤ n := by
  have := count_plus (f := fun z => -f z) (cont_neg hc) (fun v => by rw [fiber_neg]; exact hfib _)
    (y := -y) hint (fun j hj => by simp only [hx j hj]) (fun j h => ht j (by linarith))
  simpa only [neg_lt_neg_iff] using this

/-- A continuous function taking every value exactly `n ≥ 1` times has no
maximum: just below the maximum value there would be `2n` preimages. -/
theorem no_global_max {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) {n : ℕ} (hn : 1 ≤ n)
    (hfib : ∀ v, {z | f z = v}.encard = n) : ¬ ∃ c, ∀ z, f z ≤ f c := by
  rintro ⟨c, hcmax⟩
  obtain ⟨x, t, hint, hxS, hSx⟩ := sorted_fiber (hfib (f c)) hn
  have ht : ∀ j, f (t j) ≠ f c := fun j h => by
    obtain ⟨i, _, hi⟩ := hSx (t j) h
    exact probe_ne hint i j hi.symm
  have hall : ∀ j, f (t j) < f c := fun j => lt_of_le_of_ne (hcmax _) (ht j)
  have := count_minus hc hfib hint (fun j hj => hxS j hj) ht
  simp only [hall, if_true, Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

/-- If the probes at both ends lie below `y`, then `f < y` outside the fiber's
range, so `f` has a maximum — impossible. -/
theorem ends_below {f : ℝ → ℝ} (hc : ∀ x, ContinuousAtPoint f x) {n : ℕ} (hn : 1 ≤ n)
    (hfib : ∀ v, {z | f z = v}.encard = n) {y : ℝ} {x t : ℕ → ℝ}
    (hint : ∀ j, t j < x j ∧ x j < t (j + 1)) (hxS : ∀ i < n, f (x i) = y)
    (hSx : ∀ z, f z = y → ∃ i < n, x i = z) (h0 : f (t 0) < y) (hN : f (t n) < y) : False := by
  apply no_global_max hc hn hfib
  obtain ⟨htm, hxm⟩ := probes_facts hint
  have hlow : ∀ z ∈ Iic (t 0), f z < y := by
    rcases sign_const ordConnected_Iic (fun z _ => cont_sub_const hc y z) (fun z hz h => by
      obtain ⟨i, _, rfl⟩ := hSx z (by linarith)
      have := hxm.monotone (Nat.zero_le i)
      linarith [(hint 0).1, show x i ≤ t 0 from hz]) with h | h
    · linarith [h (t 0) (Set.mem_Iic.mpr le_rfl)]
    · exact fun z hz => by linarith [h z hz]
  have hhigh : ∀ z ∈ Ici (t n), f z < y := by
    rcases sign_const ordConnected_Ici (fun z _ => cont_sub_const hc y z) (fun z hz h => by
      obtain ⟨i, hi, rfl⟩ := hSx z (by linarith)
      have := htm.monotone (show i + 1 ≤ n by omega)
      linarith [(hint i).2, show t n ≤ x i from hz]) with h | h
    · linarith [h (t n) (Set.mem_Ici.mpr le_rfl)]
    · exact fun z hz => by linarith [h z hz]
  have h0n : t 0 ≤ t n := htm.monotone (Nat.zero_le n)
  obtain ⟨c, hcI, hcmax⟩ := theorem3 h0n (cont_Icc hc _ _)
  have hx0 : x 0 ∈ Icc (t 0) (t n) :=
    ⟨(hint 0).1.le, ((hint 0).2.trans_le (htm.monotone (show 1 ≤ n from hn))).le⟩
  have hyc : y ≤ f c := by
    have := hcmax _ hx0; rw [hxS 0 hn] at this; exact this
  refine ⟨c, fun z => ?_⟩
  by_cases h1 : z ≤ t 0
  · linarith [hlow z h1]
  by_cases h2 : t n ≤ z
  · linarith [hhigh z h2]
  exact hcmax z ⟨by linarith, by linarith⟩

theorem ind_sum {a y : ℝ} (h : a ≠ y) :
    (if y < a then 1 else 0) + (if a < y then 1 else 0) = (1:ℕ) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_neg (not_lt.mpr h'.le), if_pos h']
  · rw [if_pos h', if_neg (not_lt.mpr h'.le)]

/-- Problem 20(d): if `n` is even there is no continuous function taking every
value exactly `n` times.  Probing around the `n` points where `f = f(0)`: the
values just above and just below `f(0)` are each taken `n` times, which forces
the two outermost probes to lie on the same side of `f(0)` (a parity count);
then `f` has a maximum or a minimum, and values near it are taken `2n` times. -/
theorem problem20_d {n : ℕ} (hn : Even n) :
    ¬ ∃ f : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) ∧ ∀ y, {x | f x = y}.encard = n := by
  rintro ⟨f, hc, hfib⟩
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have h0 : {x | f x = f 0}.encard = 0 := by rw [hfib, hn0]; rfl
    rw [Set.encard_eq_zero] at h0
    exact absurd (show (0:ℝ) ∈ {x | f x = f 0} from rfl) (by rw [h0]; exact id)
  set y := f 0
  obtain ⟨x, t, hint, hxS, hSx⟩ := sorted_fiber (hfib y) hn1
  have hxS' : ∀ i < n, f (x i) = y := hxS
  have ht : ∀ j, f (t j) ≠ y := fun j h => by
    obtain ⟨i, _, hi⟩ := hSx (t j) h
    exact probe_ne hint i j hi.symm
  have hp := count_plus hc hfib hint hxS' ht
  have hm := count_minus hc hfib hint hxS' ht
  set p : ℕ → ℕ := fun j => if y < f (t j) then 1 else 0 with hp_def
  set q : ℕ → ℕ := fun j => if f (t j) < y then 1 else 0 with hq_def
  have hpq : ∀ j, p j + q j = 1 := fun j => ind_sum (ht j)
  have hA : ∑ j ∈ Finset.range n, (p j + p (j + 1)) ≤ n := hp
  have hB : ∑ j ∈ Finset.range n, (q j + q (j + 1)) ≤ n := hm
  have htot : ∑ j ∈ Finset.range n, (p j + p (j + 1)) + ∑ j ∈ Finset.range n, (q j + q (j + 1))
      = 2 * n := by
    rw [← Finset.sum_add_distrib]
    have : ∀ j, p j + p (j + 1) + (q j + q (j + 1)) = 2 := fun j => by
      have := hpq j; have := hpq (j + 1); omega
    simp only [this, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have e1 : ∑ j ∈ Finset.range (n + 1), p j = ∑ j ∈ Finset.range n, p j + p n :=
    Finset.sum_range_succ _ _
  have e2 : ∑ j ∈ Finset.range (n + 1), p j = ∑ j ∈ Finset.range n, p (j + 1) + p 0 :=
    Finset.sum_range_succ' _ _
  have e3 : ∑ j ∈ Finset.range n, (p j + p (j + 1)) =
      ∑ j ∈ Finset.range n, p j + ∑ j ∈ Finset.range n, p (j + 1) := Finset.sum_add_distrib
  obtain ⟨k, hk⟩ := hn
  have hp0 := hpq 0
  have hpn := hpq n
  by_cases h0 : y < f (t 0) <;> by_cases hN : y < f (t n)
  · -- both ends above: `−f` has both ends below `−y`
    exact ends_below (f := fun z => -f z) (cont_neg hc) hn1
      (fun v => by rw [fiber_neg]; exact hfib _) (y := -y) hint
      (fun i hi => by simp only [hxS' i hi]) (fun z hz => hSx z (show f z = y by linarith))
      (by linarith) (by linarith)
  · have : p 0 = 1 := by simp only [hp_def, if_pos h0]
    have : p n = 0 := by simp only [hp_def, if_neg hN]
    omega
  · have : p 0 = 0 := by simp only [hp_def, if_neg h0]
    have : p n = 1 := by simp only [hp_def, if_pos hN]
    omega
  · exact ends_below hc hn1 hfib hint hxS' hSx
      (lt_of_le_of_ne (not_lt.mp h0) (ht 0)) (lt_of_le_of_ne (not_lt.mp hN) (ht n))

/-! ### Problem 20(c): odd `n` -/

/-- The triangle wave: `x − 2j` on `[2j, 2j+1]`, `2j + 2 − x` on `[2j+1, 2j+2]`. -/
noncomputable def tri (x : ℝ) : ℝ := Real.arccos (Real.cos (π * x)) / π

theorem tri_up {j : ℤ} {x : ℝ} (h1 : 2 * (j:ℝ) ≤ x) (h2 : x ≤ 2 * j + 1) : tri x = x - 2 * j := by
  unfold tri
  have : Real.cos (π * x) = Real.cos (π * (x - 2 * j)) := by
    rw [show π * (x - 2 * j) = π * x - j * (2 * π) by ring, Real.cos_sub_int_mul_two_pi]
  rw [this, Real.arccos_cos (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem tri_down {j : ℤ} {x : ℝ} (h1 : 2 * (j:ℝ) + 1 ≤ x) (h2 : x ≤ 2 * j + 2) :
    tri x = 2 * j + 2 - x := by
  unfold tri
  have : Real.cos (π * x) = Real.cos (π * (2 * j + 2 - x)) := by
    rw [show π * (2 * j + 2 - x) = -(π * x) + ((j + 1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  rw [this, Real.arccos_cos (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

/-- The zigzag `x/2 + (m + 1/2)·tri(x)`: it rises by `m + 1` on each `[2j, 2j+1]`
and falls by `m` on each `[2j+1, 2j+2]`, so takes every value `2m + 1` times. -/
noncomputable def zig (m : ℕ) (x : ℝ) : ℝ := x / 2 + ((m:ℝ) + 1 / 2) * tri x

theorem zig_fiber {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    {x | zig m x = y} = ↑(((Finset.Icc (⌊y⌋ - m) ⌊y⌋).image
        (fun j : ℤ => (y + (2 * m + 1) * j) / (m + 1))) ∪
      ((Finset.Icc (⌈y⌉ - m - 1) (⌈y⌉ - 2)).image
        (fun j : ℤ => ((2 * m + 1) * (j + 1) - y) / m))) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  ext x
  simp only [mem_setOf_eq, Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Set.mem_union,
    Set.mem_image, Set.mem_Icc]
  constructor
  · intro hx
    set j := ⌊x / 2⌋
    have hj1 : 2 * (j:ℝ) ≤ x := by have := Int.floor_le (x / 2); linarith
    have hj2 : x < 2 * (j:ℝ) + 2 := by have := Int.lt_floor_add_one (x / 2); linarith
    by_cases hx1 : x < 2 * j + 1
    · rw [zig, tri_up hj1 hx1.le] at hx
      left
      refine ⟨j, ⟨?_, ?_⟩, ?_⟩
      · have : ⌊y⌋ < j + m + 1 := by
          rw [Int.floor_lt]; push_cast; nlinarith
        omega
      · rw [Int.le_floor]; nlinarith
      · field_simp; linarith
    · push_neg at hx1
      rw [zig, tri_down hx1 hj2.le] at hx
      right
      refine ⟨j, ⟨?_, ?_⟩, ?_⟩
      · have : ⌈y⌉ ≤ j + m + 1 := by
          rw [Int.ceil_le]; push_cast; nlinarith
        omega
      · have : j + 1 < ⌈y⌉ := by
          rw [Int.lt_ceil]; push_cast; nlinarith
        omega
      · field_simp; linarith
  · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩)
    · have hy1 : (j:ℝ) ≤ y := Int.le_floor.mp h2
      have hy2 : y < j + m + 1 := by
        have : ⌊y⌋ < j + m + 1 := by omega
        rw [Int.floor_lt] at this; push_cast at this; exact this
      have hu1 : 2 * (j:ℝ) ≤ (y + (2 * m + 1) * j) / (m + 1) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hu2 : (y + (2 * m + 1) * j) / (m + 1) ≤ 2 * j + 1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [zig, tri_up hu1 hu2]; field_simp; ring
    · have hy1 : y ≤ j + m + 1 := by
        have : ⌈y⌉ ≤ j + m + 1 := by omega
        rw [Int.ceil_le] at this; push_cast at this; exact this
      have hy2 : (j:ℝ) + 1 < y := by
        have : j + 1 < ⌈y⌉ := by omega
        rw [Int.lt_ceil] at this; push_cast at this; exact this
      have hd1 : 2 * (j:ℝ) + 1 ≤ ((2 * m + 1) * (j + 1) - y) / m := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hd2 : ((2 * m + 1) * (j + 1) - y) / m ≤ 2 * j + 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [zig, tri_down hd1 hd2]; field_simp; ring

/-- Problem 20(c): for every odd `n = 2m + 1` there is a continuous function taking
on every value exactly `n` times (`x` for `n = 1`, the zigzag `zig m` for `m ≥ 1`). -/
theorem problem20_c (m : ℕ) :
    ∃ f : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) ∧ ∀ y, {x | f x = y}.encard = 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun x => x, fun x => id_continuous x, fun y => ?_⟩
    simp
  refine ⟨zig m, fun x => Bridge.of_continuousAt (by unfold zig tri; fun_prop), fun y => ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [zig_fiber hm, Set.encard_coe_eq_coe_finsetCard]
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
    Int.card_Icc, Int.card_Icc]
  · have e1 : (⌊y⌋ + 1 - (⌊y⌋ - (m:ℤ))).toNat = m + 1 := by omega
    have e2 : (⌈y⌉ - 2 + 1 - (⌈y⌉ - (m:ℤ) - 1)).toNat = m := by omega
    rw [e1, e2]; push_cast; ring
  · intro j k h
    have : (2 * (m:ℝ) + 1) * j = (2 * m + 1) * k := by
      field_simp at h; linarith
    exact_mod_cast mul_left_cancel₀ (by positivity) this
  · intro j k h
    have : (2 * (m:ℝ) + 1) * j = (2 * m + 1) * k := by
      field_simp at h; linarith
    exact_mod_cast mul_left_cancel₀ (by positivity) this
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨k, hk, hjk⟩ := Finset.mem_image.mp hz2
    rw [Finset.mem_Icc] at hj hk
    have hy2 : y < j + m + 1 := by
      have : ⌊y⌋ < j + m + 1 := by omega
      rw [Int.floor_lt] at this; push_cast at this; exact this
    have hy1 : (j:ℝ) ≤ y := Int.le_floor.mp hj.2
    have hy3 : (k:ℝ) + 1 < y := by
      have : k + 1 < ⌈y⌉ := by omega
      rw [Int.lt_ceil] at this; push_cast at this; exact this
    have hy4 : y ≤ k + m + 1 := by
      have : ⌈y⌉ ≤ k + m + 1 := by omega
      rw [Int.ceil_le] at this; push_cast at this; exact this
    -- `u_j ∈ [2j, 2j+1)` and `d_k ∈ [2k+1, 2k+2)`
    have hu1 : 2 * (j:ℝ) ≤ (y + (2 * m + 1) * j) / (m + 1) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hu2 : (y + (2 * m + 1) * j) / (m + 1) < 2 * j + 1 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hd1 : 2 * (k:ℝ) + 1 ≤ ((2 * m + 1) * (k + 1) - y) / m := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hd2 : ((2 * m + 1) * (k + 1) - y) / m < 2 * k + 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    try simp only at hjk
    rw [← hjk] at hu1 hu2
    have c1 : (j:ℝ) < k + 1 := by linarith
    have c2 : (k:ℝ) < j := by linarith
    have c1' : j < k + 1 := by exact_mod_cast c1
    have c2' : k < j := by exact_mod_cast c2
    omega

/-- Problem 20(c), the case `n = 3`. -/
theorem problem20_c_three :
    ∃ f : ℝ → ℝ, (∀ x, ContinuousAtPoint f x) ∧ ∀ y, {x | f x = y}.encard = 3 :=
  problem20_c 1

end Chapter07
end Spivak
