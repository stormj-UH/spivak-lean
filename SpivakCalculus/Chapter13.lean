/-
# Spivak, *Calculus*, Chapter 13: Integrals

The integral is built from scratch as Spivak builds it (the Darboux integral),
not taken from Mathlib.

* A **partition** of `[a, b]` is a finite set of points of `[a, b]` containing
  `a` and `b` (`IsPartition`).  Its points, listed in increasing order, are
  `pts P = [t₀, …, tₙ]`.
* `mᵢ = inf {f(x) : tᵢ₋₁ ≤ x ≤ tᵢ}` and `Mᵢ = sup {…}` are `infOn f tᵢ₋₁ tᵢ` and
  `supOn f tᵢ₋₁ tᵢ`, and the lower and upper sums are `∑ mᵢ (tᵢ - tᵢ₋₁)` and
  `∑ Mᵢ (tᵢ - tᵢ₋₁)`.  A sum over consecutive points is `chainSum`.
* `f` is **integrable** on `[a, b]` if it is bounded there and
  `sup {L(f, P)} = inf {U(f, P)}`; the common value is `integral f a b`.
-/
import SpivakCalculus.Chapter08Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set
open scoped Pointwise

/-! ## Sums over consecutive points -/

/-- `chainSum φ [t₀, …, tₙ] = ∑ᵢ φ(tᵢ₋₁, tᵢ)`. -/
def chainSum (φ : ℝ → ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: r => φ x y + chainSum φ (y :: r)
  | _ => 0

@[simp] theorem chainSum_nil (φ : ℝ → ℝ → ℝ) : chainSum φ [] = 0 := rfl
@[simp] theorem chainSum_single (φ : ℝ → ℝ → ℝ) (x : ℝ) : chainSum φ [x] = 0 := rfl
@[simp] theorem chainSum_cons_cons (φ : ℝ → ℝ → ℝ) (x y : ℝ) (r : List ℝ) :
    chainSum φ (x :: y :: r) = φ x y + chainSum φ (y :: r) := rfl

theorem chainSum_add (φ ψ : ℝ → ℝ → ℝ) (l : List ℝ) :
    chainSum (fun x y => φ x y + ψ x y) l = chainSum φ l + chainSum ψ l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y r => simp only [chainSum_cons_cons] at ih ⊢; rw [ih]; ring

theorem chainSum_neg (φ : ℝ → ℝ → ℝ) (l : List ℝ) :
    chainSum (fun x y => -φ x y) l = -chainSum φ l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y r => simp only [chainSum_cons_cons] at ih ⊢; rw [ih]; ring

theorem chainSum_mul (c : ℝ) (φ : ℝ → ℝ → ℝ) (l : List ℝ) :
    chainSum (fun x y => c * φ x y) l = c * chainSum φ l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y r => simp only [chainSum_cons_cons] at ih ⊢; rw [ih]; ring

theorem chainSum_congr {φ ψ : ℝ → ℝ → ℝ} (h : ∀ x y, φ x y = ψ x y) (l : List ℝ) :
    chainSum φ l = chainSum ψ l := by
  have : φ = ψ := funext fun x => funext fun y => h x y
  rw [this]

/-- Termwise comparison over an increasing list of points of `[a, b]`. -/
theorem chainSum_le {φ ψ : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → φ x y ≤ ψ x y) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ Icc a b) →
      chainSum φ l ≤ chainSum ψ l := by
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    intro hl hS
    cases t with
    | nil => simp
    | cons y r =>
      simp only [chainSum_cons_cons]
      have hxy : x < y := List.rel_of_pairwise_cons hl (by simp)
      have hx := hS x (by simp)
      have hy := hS y (by simp)
      have := ih hl.of_cons (fun z hz => hS z (List.mem_cons_of_mem _ hz))
      linarith [h x y hx.1 hxy hy.2]

/-- Telescoping: `∑ (g(tᵢ) - g(tᵢ₋₁)) = g(b) - g(a)` when the points run from `a` to `b`. -/
theorem chainSum_telescope (g : ℝ → ℝ) :
    ∀ (l : List ℝ) (a b : ℝ), l.Pairwise (· < ·) → a ∈ l → b ∈ l → (∀ z ∈ l, a ≤ z ∧ z ≤ b) →
      chainSum (fun x y => g y - g x) l = g b - g a := by
  intro l
  induction l with
  | nil => intro a b _ ha; simp at ha
  | cons x t ih =>
    intro a b hl ha hb hab
    have hax : a = x := by
      rcases List.mem_cons.mp ha with h | h
      · exact h
      · have := List.rel_of_pairwise_cons hl h
        have := (hab x (by simp)).1
        linarith
    subst hax
    cases t with
    | nil =>
      have : b = a := by simpa using hb
      subst this; simp
    | cons y r =>
      have hb' : b ∈ y :: r := by
        rcases List.mem_cons.mp hb with h | h
        · have := List.rel_of_pairwise_cons hl (show y ∈ y :: r by simp)
          have := (hab y (by simp)).2
          linarith
        · exact h
      simp only [chainSum_cons_cons]
      rw [ih y b hl.of_cons (by simp) hb' (fun z hz => ?_)]
      · ring
      · refine ⟨?_, (hab z (List.mem_cons_of_mem _ hz)).2⟩
        rcases List.mem_cons.mp hz with h | h
        · exact h.ge
        · exact (List.rel_of_pairwise_cons hl.of_cons h).le

/-! ## Partitions -/

/-- A partition of `[a, b]`: a finite set of points of `[a, b]` containing `a` and `b`. -/
structure IsPartition (P : Finset ℝ) (a b : ℝ) : Prop where
  left : a ∈ P
  right : b ∈ P
  sub : ∀ x ∈ P, x ∈ Icc a b

/-- The points of `P` in increasing order. -/
noncomputable def pts (P : Finset ℝ) : List ℝ := P.sort (· ≤ ·)

theorem mem_pts {P : Finset ℝ} {x : ℝ} : x ∈ pts P ↔ x ∈ P := Finset.mem_sort _

theorem pts_pairwise (P : Finset ℝ) : (pts P).Pairwise (· < ·) :=
  ((Finset.pairwise_sort P (· ≤ ·)).and (Finset.sort_nodup P (· ≤ ·))).imp
    fun h => lt_of_le_of_ne h.1 h.2

theorem pairwise_le_of_lt {l : List ℝ} (h : l.Pairwise (· < ·)) : l.Pairwise (· ≤ ·) :=
  h.imp le_of_lt

/-- A list equal as a multiset to `P` and increasing is `pts P`. -/
theorem pts_eq_of {P : Finset ℝ} {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hP : (l : Multiset ℝ) = P.val) : pts P = l := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun x y _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort P _) (pairwise_le_of_lt hl)
  rw [← Multiset.coe_eq_coe, hP, Finset.sort_eq]

theorem pts_insert {P : Finset ℝ} {u : ℝ} (hu : u ∉ P) :
    pts (insert u P) = (pts P).orderedInsert (· ≤ ·) u := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun x y _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) ((Finset.pairwise_sort P _).orderedInsert u _)
  rw [← Multiset.coe_eq_coe, Finset.sort_eq, Multiset.coe_eq_coe.mpr (List.perm_orderedInsert _ u _),
    Finset.insert_val_of_notMem hu, ← Multiset.cons_coe, Finset.sort_eq]

theorem pts_filter (P : Finset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    pts (P.filter p) = (pts P).filter (fun x => decide (p x)) := by
  apply pts_eq_of ((pts_pairwise P).filter _)
  unfold pts
  rw [Finset.filter_val, ← Multiset.filter_coe, Finset.sort_eq]

theorem isPartition_pair {a b : ℝ} (hab : a ≤ b) : IsPartition {a, b} a b :=
  ⟨by simp, by simp, by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hab⟩
    · rw [Finset.mem_singleton.mp hx]; exact ⟨hab, le_rfl⟩⟩

theorem isPartition_union {P Q : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b)
    (hQ : IsPartition Q a b) : IsPartition (P ∪ Q) a b :=
  ⟨Finset.mem_union_left _ hP.left, Finset.mem_union_left _ hP.right, fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact hP.sub x h
    · exact hQ.sub x h⟩

theorem pts_sub {P : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b) :
    ∀ x ∈ pts P, x ∈ Icc a b := fun x hx => hP.sub x (mem_pts.mp hx)

/-- The total length: `∑ (tᵢ - tᵢ₋₁) = b - a`, and more generally with a constant factor. -/
theorem chainSum_width {P : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b) (c : ℝ) :
    chainSum (fun x y => c * (y - x)) (pts P) = c * (b - a) := by
  have := chainSum_telescope (fun x => x) (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
    (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  rw [chainSum_mul, this]

/-! ## Adding points to a partition -/

/-- The "splitting" property shared by `mᵢ(tᵢ - tᵢ₋₁)` and `-Mᵢ(tᵢ - tᵢ₋₁)`. -/
def SplitSub (φ : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x u y, a ≤ x → x ≤ u → u ≤ y → y ≤ b → φ x y ≤ φ x u + φ u y

/-- The special case of Spivak's Lemma: one more point. -/
theorem chainSum_orderedInsert {φ : ℝ → ℝ → ℝ} {a b : ℝ} (hφ : SplitSub φ a b) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ Icc a b) → ∀ u, u ∈ Icc a b → u ∉ l →
      (∃ z ∈ l, z ≤ u) → (∃ z ∈ l, u ≤ z) →
      chainSum φ l ≤ chainSum φ (l.orderedInsert (· ≤ ·) u) := by
  intro l
  induction l with
  | nil => intro _ _ u _ _ hlo; simp at hlo
  | cons x t ih =>
    intro hl hS u hu hul hlo hhi
    have hxmin : ∀ z ∈ x :: t, x ≤ z := fun z hz => by
      rcases List.mem_cons.mp hz with h | h
      · exact h.ge
      · exact (List.rel_of_pairwise_cons hl h).le
    have hxu : x < u := by
      obtain ⟨z, hz, hzu⟩ := hlo
      exact lt_of_le_of_ne ((hxmin z hz).trans hzu) (fun h => hul (h ▸ by simp))
    have hnle : ¬ u ≤ x := not_le.mpr hxu
    cases t with
    | nil =>
      obtain ⟨z, hz, huz⟩ := hhi
      have : z = x := by simpa using hz
      subst this; linarith
    | cons y r =>
      simp only [List.orderedInsert, hnle, if_false]
      have hx := hS x (by simp)
      have hy := hS y (by simp)
      by_cases huy : u ≤ y
      · simp only [huy, if_true, chainSum_cons_cons]
        have := hφ x u y hx.1 hxu.le huy hy.2
        linarith
      · simp only [huy, if_false]
        have e : (y :: r).orderedInsert (· ≤ ·) u = y :: r.orderedInsert (· ≤ ·) u := by
          simp [List.orderedInsert, huy]
        have ih' := ih hl.of_cons (fun z hz => hS z (List.mem_cons_of_mem _ hz)) u hu
          (fun h => hul (List.mem_cons_of_mem _ h)) ⟨y, by simp, (not_le.mp huy).le⟩
          (by
            obtain ⟨z, hz, huz⟩ := hhi
            rcases List.mem_cons.mp hz with h | h
            · subst h; linarith
            · exact ⟨z, h, huz⟩)
        rw [e] at ih'
        simp only [chainSum_cons_cons] at ih' ⊢
        linarith

/-- Refinement increases `chainSum φ` for splitting `φ`. -/
theorem chainSum_refine {φ : ℝ → ℝ → ℝ} {a b : ℝ} (hφ : SplitSub φ a b) :
    ∀ (n : ℕ) {P Q : Finset ℝ}, IsPartition P a b → IsPartition Q a b → P ⊆ Q →
      (Q \ P).card = n → chainSum φ (pts P) ≤ chainSum φ (pts Q) := by
  intro n
  induction n with
  | zero =>
    intro P Q hP hQ hPQ hcard
    have : Q = P := by
      apply Finset.Subset.antisymm _ hPQ
      intro x hx
      by_contra hxP
      have : x ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
      rw [Finset.card_eq_zero.mp hcard] at this
      simp at this
    rw [this]
  | succ n ih =>
    intro P Q hP hQ hPQ hcard
    obtain ⟨u, hu⟩ : (Q \ P).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨huQ, huP⟩ := Finset.mem_sdiff.mp hu
    set Q' := Q.erase u
    have hPQ' : P ⊆ Q' := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => huP (h ▸ hx), hPQ hx⟩
    have hQ' : IsPartition Q' a b :=
      ⟨hPQ' hP.left, hPQ' hP.right, fun x hx => hQ.sub x (Finset.mem_of_mem_erase hx)⟩
    have hcard' : (Q' \ P).card = n := by
      have : Q' \ P = (Q \ P).erase u := by
        ext x; simp [Q', Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hu, hcard]; rfl
    have h1 := ih hP hQ' hPQ' hcard'
    have hQeq : Q = insert u Q' := (Finset.insert_erase huQ).symm
    have huQ' : u ∉ Q' := Finset.notMem_erase u Q
    have h2 := chainSum_orderedInsert hφ (pts Q') (pts_pairwise Q') (pts_sub hQ') u
      (hQ.sub u huQ) (fun h => huQ' (mem_pts.mp h)) ⟨a, mem_pts.mpr hQ'.left, (hQ.sub u huQ).1⟩
      ⟨b, mem_pts.mpr hQ'.right, (hQ.sub u huQ).2⟩
    rw [← pts_insert huQ', ← hQeq] at h2
    linarith

/-! ## Lower and upper sums -/

/-- `f` is bounded on `[a, b]`. -/
def BddOn (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ M, ∀ x ∈ Icc a b, |f x| ≤ M

noncomputable def infOn (f : ℝ → ℝ) (x y : ℝ) : ℝ := sInf (f '' Icc x y)
noncomputable def supOn (f : ℝ → ℝ) (x y : ℝ) : ℝ := sSup (f '' Icc x y)

/-- `L(f, P) = ∑ mᵢ (tᵢ - tᵢ₋₁)`. -/
noncomputable def lowerSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  chainSum (fun x y => infOn f x y * (y - x)) (pts P)

/-- `U(f, P) = ∑ Mᵢ (tᵢ - tᵢ₋₁)`. -/
noncomputable def upperSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  chainSum (fun x y => supOn f x y * (y - x)) (pts P)

section Bounds
variable {f : ℝ → ℝ} {a b : ℝ}

theorem bddBelow_img (h : BddOn f a b) {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) :
    BddBelow (f '' Icc x y) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨-M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have := hM z ⟨hx.trans hz.1, hz.2.trans hy⟩
  linarith [neg_abs_le (f z)]

theorem bddAbove_img (h : BddOn f a b) {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) :
    BddAbove (f '' Icc x y) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (le_abs_self _).trans (hM z ⟨hx.trans hz.1, hz.2.trans hy⟩)

theorem img_nonempty {x y : ℝ} (hxy : x ≤ y) : (f '' Icc x y).Nonempty :=
  ⟨f x, x, ⟨le_rfl, hxy⟩, rfl⟩

theorem infOn_le (h : BddOn f a b) {x y z : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hz : z ∈ Icc x y) :
    infOn f x y ≤ f z := csInf_le (bddBelow_img h hx hy) ⟨z, hz, rfl⟩

theorem le_supOn (h : BddOn f a b) {x y z : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hz : z ∈ Icc x y) :
    f z ≤ supOn f x y := le_csSup (bddAbove_img h hx hy) ⟨z, hz, rfl⟩

theorem le_infOn {x y m : ℝ} (hxy : x ≤ y) (hm : ∀ z ∈ Icc x y, m ≤ f z) : m ≤ infOn f x y :=
  le_csInf (img_nonempty hxy) (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz)

theorem supOn_le {x y M : ℝ} (hxy : x ≤ y) (hM : ∀ z ∈ Icc x y, f z ≤ M) : supOn f x y ≤ M :=
  csSup_le (img_nonempty hxy) (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)

theorem infOn_le_supOn (h : BddOn f a b) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    infOn f x y ≤ supOn f x y :=
  (infOn_le h hx hy ⟨le_rfl, hxy⟩).trans (le_supOn h hx hy ⟨le_rfl, hxy⟩)

theorem infOn_mono (h : BddOn f a b) {x y x' y' : ℝ} (hx : a ≤ x) (hxx : x ≤ x') (hxy : x' ≤ y')
    (hyy : y' ≤ y) (hy : y ≤ b) : infOn f x y ≤ infOn f x' y' :=
  csInf_le_csInf (bddBelow_img h hx hy) (img_nonempty hxy) (image_mono (Icc_subset_Icc hxx hyy))

theorem supOn_mono (h : BddOn f a b) {x y x' y' : ℝ} (hx : a ≤ x) (hxx : x ≤ x') (hxy : x' ≤ y')
    (hyy : y' ≤ y) (hy : y ≤ b) : supOn f x' y' ≤ supOn f x y :=
  csSup_le_csSup (bddAbove_img h hx hy) (img_nonempty hxy) (image_mono (Icc_subset_Icc hxx hyy))

theorem split_lower (h : BddOn f a b) : SplitSub (fun x y => infOn f x y * (y - x)) a b := by
  intro x u y hx hxu huy hy
  have h1 := infOn_mono h hx le_rfl hxu (huy) hy
  have h2 := infOn_mono h hx hxu huy le_rfl hy
  calc infOn f x y * (y - x) = infOn f x y * (u - x) + infOn f x y * (y - u) := by ring
    _ ≤ infOn f x u * (u - x) + infOn f u y * (y - u) := by
      gcongr

theorem split_upper (h : BddOn f a b) : SplitSub (fun x y => -(supOn f x y * (y - x))) a b := by
  intro x u y hx hxu huy hy
  have h1 := supOn_mono h hx le_rfl hxu huy hy
  have h2 := supOn_mono h hx hxu huy le_rfl hy
  have e1 : 0 ≤ u - x := by linarith
  have e2 : 0 ≤ y - u := by linarith
  have := mul_le_mul_of_nonneg_right h1 e1
  have := mul_le_mul_of_nonneg_right h2 e2
  nlinarith

/-- **Lemma.** If `Q` contains `P`, then `L(f, P) ≤ L(f, Q)` and `U(f, Q) ≤ U(f, P)`. -/
theorem lemma_refine (h : BddOn f a b) {P Q : Finset ℝ} (hP : IsPartition P a b)
    (hQ : IsPartition Q a b) (hPQ : P ⊆ Q) :
    lowerSum f P ≤ lowerSum f Q ∧ upperSum f Q ≤ upperSum f P := by
  refine ⟨chainSum_refine (split_lower h) _ hP hQ hPQ rfl, ?_⟩
  have := chainSum_refine (split_upper h) _ hP hQ hPQ rfl
  rw [chainSum_neg, chainSum_neg] at this
  unfold upperSum
  linarith

theorem lower_le_upper (h : BddOn f a b) {P : Finset ℝ} (hP : IsPartition P a b) :
    lowerSum f P ≤ upperSum f P :=
  chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
    (infOn_le_supOn h hx hxy.le hy) (by linarith)) _ (pts_pairwise P) (pts_sub hP)

/-- **Theorem 1.** `L(f, P₁) ≤ U(f, P₂)` for any two partitions. -/
theorem theorem1 (h : BddOn f a b) {P₁ P₂ : Finset ℝ} (h₁ : IsPartition P₁ a b)
    (h₂ : IsPartition P₂ a b) : lowerSum f P₁ ≤ upperSum f P₂ := by
  have hP := isPartition_union h₁ h₂
  have e1 := (lemma_refine h h₁ hP Finset.subset_union_left).1
  have e2 := (lemma_refine h h₂ hP Finset.subset_union_right).2
  linarith [lower_le_upper h hP]

end Bounds

/-! ## The integral -/

def lowerSums (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {s | ∃ P, IsPartition P a b ∧ s = lowerSum f P}
def upperSums (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {s | ∃ P, IsPartition P a b ∧ s = upperSum f P}

/-- **Definition.** `f` is integrable on `[a, b]`. -/
def Integrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  BddOn f a b ∧ sSup (lowerSums f a b) = sInf (upperSums f a b)

/-- `∫ₐᵇ f`, with Spivak's conventions `∫ₐᵃ f = 0` and `∫ₐᵇ f = -∫ᵦᵃ f` for `a > b`. -/
noncomputable def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a < b then sSup (lowerSums f a b) else if b < a then -sSup (lowerSums f b a) else 0

section Integral
variable {f : ℝ → ℝ} {a b : ℝ}

theorem lowerSums_nonempty (hab : a ≤ b) : (lowerSums f a b).Nonempty :=
  ⟨_, _, isPartition_pair hab, rfl⟩

theorem upperSums_nonempty (hab : a ≤ b) : (upperSums f a b).Nonempty :=
  ⟨_, _, isPartition_pair hab, rfl⟩

theorem lowerSums_bdd (h : BddOn f a b) (hab : a ≤ b) : BddAbove (lowerSums f a b) :=
  ⟨upperSum f {a, b}, by rintro _ ⟨P, hP, rfl⟩; exact theorem1 h hP (isPartition_pair hab)⟩

theorem upperSums_bdd (h : BddOn f a b) (hab : a ≤ b) : BddBelow (upperSums f a b) :=
  ⟨lowerSum f {a, b}, by rintro _ ⟨P, hP, rfl⟩; exact theorem1 h (isPartition_pair hab) hP⟩

theorem lower_le_sSup (h : BddOn f a b) (hab : a ≤ b) {P : Finset ℝ} (hP : IsPartition P a b) :
    lowerSum f P ≤ sSup (lowerSums f a b) := le_csSup (lowerSums_bdd h hab) ⟨P, hP, rfl⟩

theorem sInf_le_upper (h : BddOn f a b) (hab : a ≤ b) {P : Finset ℝ} (hP : IsPartition P a b) :
    sInf (upperSums f a b) ≤ upperSum f P := csInf_le (upperSums_bdd h hab) ⟨P, hP, rfl⟩

/-- `sup L ≤ U(f, P')` for every `P'`, hence `sup L ≤ inf U`. -/
theorem sSup_le_upper (h : BddOn f a b) (hab : a ≤ b) {P : Finset ℝ} (hP : IsPartition P a b) :
    sSup (lowerSums f a b) ≤ upperSum f P :=
  csSup_le (lowerSums_nonempty hab) (by rintro _ ⟨Q, hQ, rfl⟩; exact theorem1 h hQ hP)

theorem sSup_le_sInf (h : BddOn f a b) (hab : a ≤ b) :
    sSup (lowerSums f a b) ≤ sInf (upperSums f a b) :=
  le_csInf (upperSums_nonempty hab) (by rintro _ ⟨P, hP, rfl⟩; exact sSup_le_upper h hab hP)

theorem integral_of_lt (hab : a < b) : integral f a b = sSup (lowerSums f a b) := by
  simp [integral, hab]

/-- If `f` is integrable, `L(f, P) ≤ ∫ₐᵇ f ≤ U(f, P)` for all `P`. -/
theorem lower_le_integral (hf : Integrable f a b) (hab : a < b) {P : Finset ℝ}
    (hP : IsPartition P a b) : lowerSum f P ≤ integral f a b := by
  rw [integral_of_lt hab]; exact lower_le_sSup hf.1 hab.le hP

theorem integral_le_upper (hf : Integrable f a b) (hab : a < b) {P : Finset ℝ}
    (hP : IsPartition P a b) : integral f a b ≤ upperSum f P := by
  rw [integral_of_lt hab]; exact sSup_le_upper hf.1 hab.le hP

/-- … and it is the unique number with this property. -/
theorem integral_unique (hf : Integrable f a b) (hab : a < b) {x : ℝ}
    (hx : ∀ P, IsPartition P a b → lowerSum f P ≤ x ∧ x ≤ upperSum f P) :
    x = integral f a b := by
  rw [integral_of_lt hab]
  apply le_antisymm
  · rw [hf.2]
    exact le_csInf (upperSums_nonempty hab.le) (by rintro _ ⟨P, hP, rfl⟩; exact (hx P hP).2)
  · exact csSup_le (lowerSums_nonempty hab.le) (by rintro _ ⟨P, hP, rfl⟩; exact (hx P hP).1)

/-- **Theorem 2.** A bounded `f` is integrable on `[a, b]` iff for every `ε > 0` there
is a partition with `U(f, P) - L(f, P) < ε`. -/
theorem theorem2 (h : BddOn f a b) (hab : a ≤ b) :
    Integrable f a b ↔ ∀ ε > 0, ∃ P, IsPartition P a b ∧ upperSum f P - lowerSum f P < ε := by
  constructor
  · intro hf ε hε
    obtain ⟨_, ⟨P₁, hP₁, rfl⟩, h₁⟩ := exists_lt_of_lt_csSup (lowerSums_nonempty hab)
      (show sSup (lowerSums f a b) - ε / 2 < sSup (lowerSums f a b) by linarith)
    obtain ⟨_, ⟨P₂, hP₂, rfl⟩, h₂⟩ := exists_lt_of_csInf_lt (upperSums_nonempty hab)
      (show sInf (upperSums f a b) < sInf (upperSums f a b) + ε / 2 by linarith)
    have hP := isPartition_union hP₁ hP₂
    refine ⟨P₁ ∪ P₂, hP, ?_⟩
    have e1 := (lemma_refine h hP₁ hP Finset.subset_union_left).1
    have e2 := (lemma_refine h hP₂ hP Finset.subset_union_right).2
    linarith [hf.2]
  · intro hε
    refine ⟨h, le_antisymm (sSup_le_sInf h hab) ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨P, hP, hPε⟩ := hε _ (sub_pos.mpr hlt)
    have := lower_le_sSup h hab hP
    have := sInf_le_upper h hab hP
    linarith

end Integral

/-! ## More about sums over consecutive points -/

theorem chainSum_congr_on {φ ψ : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → φ x y = ψ x y) (l : List ℝ)
    (hl : l.Pairwise (· < ·)) (hS : ∀ x ∈ l, x ∈ Icc a b) : chainSum φ l = chainSum ψ l :=
  le_antisymm (chainSum_le (fun x y h1 h2 h3 => (h x y h1 h2 h3).le) l hl hS)
    (chainSum_le (fun x y h1 h2 h3 => (h x y h1 h2 h3).ge) l hl hS)

/-- Splitting a list of points at one of them. -/
theorem chainSum_split (φ : ℝ → ℝ → ℝ) (c : ℝ) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → c ∈ l →
      chainSum φ l = chainSum φ (l.filter (fun x => decide (x ≤ c))) +
        chainSum φ (l.filter (fun x => decide (c ≤ x))) := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hl hc
    cases t with
    | nil =>
      have : c = x := by simpa using hc
      subst this; simp
    | cons y r =>
      have hxy : x < y := List.rel_of_pairwise_cons hl (by simp)
      have hrest : ∀ z ∈ r, y < z := fun z hz => List.rel_of_pairwise_cons hl.of_cons hz
      by_cases hyc : y ≤ c
      · have hxc : x < c := lt_of_lt_of_le hxy hyc
        have hct : c ∈ y :: r := by
          rcases List.mem_cons.mp hc with h | h
          · linarith
          · exact h
        rw [chainSum_cons_cons, ih hl.of_cons hct]
        have e1 : (x :: y :: r).filter (fun x => decide (x ≤ c)) =
            x :: (y :: r).filter (fun x => decide (x ≤ c)) := by
          simp [List.filter_cons, hxc.le]
        have e2 : (x :: y :: r).filter (fun x => decide (c ≤ x)) =
            (y :: r).filter (fun x => decide (c ≤ x)) := by
          simp [List.filter_cons, not_le.mpr hxc]
        have e3 : (y :: r).filter (fun x => decide (x ≤ c)) =
            y :: r.filter (fun x => decide (x ≤ c)) := by
          simp [List.filter_cons, hyc]
        rw [e1, e2, e3, chainSum_cons_cons]
        ring
      · push_neg at hyc
        have hcx : c = x := by
          rcases List.mem_cons.mp hc with h | h
          · exact h
          · rcases List.mem_cons.mp h with h | h
            · linarith
            · linarith [hrest c h]
        subst hcx
        have e1 : (c :: y :: r).filter (fun x => decide (x ≤ c)) = [c] := by
          simp only [List.filter_cons, le_refl, decide_true, if_true, not_le.mpr hyc,
            decide_false]
          simp only [Bool.false_eq_true, if_false, List.cons.injEq, true_and]
          rw [List.filter_eq_nil_iff]
          intro z hz; simp [not_le.mpr (lt_trans hyc (hrest z hz))]
        have e2 : (c :: y :: r).filter (fun x => decide (c ≤ x)) = c :: y :: r := by
          rw [List.filter_eq_self]
          intro z hz
          rcases List.mem_cons.mp hz with h | h
          · simp [h]
          · rcases List.mem_cons.mp h with h | h
            · simp [h, hyc.le]
            · simp [(lt_trans hyc (hrest z h)).le]
        rw [e1, e2]; simp

/-! ## Theorem 3: continuous functions are integrable -/

/-- The partition of `[a, b]` into `n` equal pieces. -/
noncomputable def unifPart (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image (fun i : ℕ => a + i * ((b - a) / n))

theorem chainSum_map_range' (φ : ℝ → ℝ → ℝ) (t : ℕ → ℝ) :
    ∀ n k : ℕ, chainSum φ ((List.range' k (n + 1)).map t) =
      ∑ i ∈ Finset.range n, φ (t (k + i)) (t (k + i + 1)) := by
  intro n
  induction n with
  | zero => intro k; simp
  | succ n ih =>
    intro k
    have e : (List.range' k (n + 1 + 1)).map t = t k :: (List.range' (k + 1) (n + 1)).map t := by
      simp [List.range'_succ]
    have e2 : (List.range' (k + 1) (n + 1)).map t =
        t (k + 1) :: (List.range' (k + 1 + 1) n).map t := by
      simp [List.range'_succ]
    rw [e, e2, chainSum_cons_cons, ← e2, ih (k + 1), Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by ring]

theorem unif_strictMono {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    StrictMono (fun i : ℕ => a + i * ((b - a) / n)) := by
  intro i j hij
  have : (0:ℝ) < (b - a) / n := div_pos (by linarith) (by exact_mod_cast hn)
  have : (i:ℝ) < j := by exact_mod_cast hij
  simp only
  nlinarith

theorem pts_unifPart {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    pts (unifPart a b n) = (List.range (n + 1)).map (fun i : ℕ => a + i * ((b - a) / n)) := by
  have hmono := unif_strictMono hab hn
  apply pts_eq_of
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => hmono h)
  · rw [unifPart, Finset.image_val, Multiset.dedup_eq_self.mpr, Finset.range_val,
      ← Multiset.coe_range, Multiset.map_coe]
    exact Multiset.Nodup.map hmono.injective (Finset.range _).nodup

theorem isPartition_unif {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    IsPartition (unifPart a b n) a b := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨Finset.mem_image.mpr ⟨0, by simp, by simp⟩,
    Finset.mem_image.mpr ⟨n, by simp, by field_simp; ring⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 ≤ (b - a) / n := div_nonneg (by linarith) hpos.le
  constructor
  · have : 0 ≤ (i:ℝ) * ((b - a) / n) := mul_nonneg (Nat.cast_nonneg i) hh
    linarith
  · have : (i:ℝ) * ((b - a) / n) ≤ n * ((b - a) / n) := mul_le_mul_of_nonneg_right hi' hh
    have e : (n:ℝ) * ((b - a) / n) = b - a := by field_simp
    linarith

/-- The sum over the equal partition, written as a finite sum. -/
theorem chainSum_unif (φ : ℝ → ℝ → ℝ) {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    chainSum φ (pts (unifPart a b n)) =
      ∑ i ∈ Finset.range n, φ (a + i * ((b - a) / n)) (a + (i + 1 : ℕ) * ((b - a) / n)) := by
  rw [pts_unifPart hab hn, List.range_eq_range', chainSum_map_range']
  simp

theorem bddOn_of_cont {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : Chapter07.ContinuousOnIcc f a b) :
    BddOn f a b := by
  obtain ⟨M, hM⟩ := Chapter07.theorem2 hab hc
  obtain ⟨N, hN⟩ := Chapter07.theorem6 hab hc
  refine ⟨max M (-N), fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hN x hx, le_max_right M (-N)]
  · linarith [hM x hx, le_max_left M (-N)]

/-- If `f` varies by less than `η` on `[x, y]`, then `Mᵢ - mᵢ ≤ η` there. -/
theorem supOn_sub_infOn_le {f : ℝ → ℝ} {x y η : ℝ} (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, ∀ w ∈ Icc x y, |f z - f w| < η) : supOn f x y - infOn f x y ≤ η := by
  have : supOn f x y ≤ infOn f x y + η := by
    apply supOn_le hxy
    intro z hz
    have : f z - η ≤ infOn f x y := le_infOn hxy fun w hw => by
      have := (abs_lt.mp (h z hz w hw)).2; linarith
    linarith
  linarith

/-- **Theorem 3.** A function continuous on `[a, b]` is integrable on `[a, b]`. -/
theorem theorem3 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b) :
    Integrable f a b := by
  have hbdd := bddOn_of_cont hab.le hc
  refine (theorem2 hbdd hab.le).mpr fun ε hε => ?_
  have hba : 0 < b - a := by linarith
  obtain ⟨δ, hδ, hu⟩ := Chapter08.appendix_theorem1 hab.le hc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  set h := (b - a) / n with hh
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hn; linarith
  have hP := isPartition_unif hab hn0
  refine ⟨unifPart a b n, hP, ?_⟩
  unfold upperSum lowerSum
  rw [chainSum_unif _ hab hn0, chainSum_unif _ hab hn0, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range n,
      supOn f (a + i * h) (a + (i + 1 : ℕ) * h) * (a + (i + 1 : ℕ) * h - (a + i * h)) -
        infOn f (a + i * h) (a + (i + 1 : ℕ) * h) * (a + (i + 1 : ℕ) * h - (a + i * h)) ≤
      ε / (2 * (b - a)) * h := by
    intro i hi
    have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    have hwidth : a + (i + 1 : ℕ) * h - (a + i * h) = h := by push_cast; ring
    rw [hwidth, ← sub_mul]
    have hh0 : 0 < h := div_pos hba hnpos
    apply mul_le_mul_of_nonneg_right _ hh0.le
    apply supOn_sub_infOn_le (by rw [← sub_nonneg, hwidth]; exact hh0.le)
    intro z hz w hw
    have hz' : z ∈ Icc a b := by
      have := (isPartition_unif hab hn0).sub (a + i * h)
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩)
      have := (isPartition_unif hab hn0).sub (a + (i + 1 : ℕ) * h)
        (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩)
      exact ⟨by linarith [hz.1, this.1, ‹a + i * h ∈ Icc a b›.1], by linarith [hz.2, this.2]⟩
    have hw' : w ∈ Icc a b := by
      have h1 := (isPartition_unif hab hn0).sub (a + i * h)
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩)
      have h2 := (isPartition_unif hab hn0).sub (a + (i + 1 : ℕ) * h)
        (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩)
      exact ⟨by linarith [hw.1, h1.1], by linarith [hw.2, h2.2]⟩
    apply hu z hz' w hw'
    rw [abs_lt]
    constructor <;> linarith [hz.1, hz.2, hw.1, hw.2]
  calc _ ≤ ∑ i ∈ Finset.range n, ε / (2 * (b - a)) * h := Finset.sum_le_sum hterm
    _ = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hh]; field_simp
    _ < ε := by linarith

/-! ## The examples of the text -/

/-- A constant function: `∫ₐᵇ c = c(b - a)`. -/
theorem integral_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    Integrable (fun _ => c) a b ∧ integral (fun _ => c) a b = c * (b - a) := by
  have hinf : ∀ x y, x ≤ y → infOn (fun _ => c) x y = c := fun x y hxy => by
    simp [infOn, (nonempty_Icc.mpr hxy).image_const]
  have hsup : ∀ x y, x ≤ y → supOn (fun _ => c) x y = c := fun x y hxy => by
    simp [supOn, (nonempty_Icc.mpr hxy).image_const]
  have hL : ∀ P, IsPartition P a b → lowerSum (fun _ => c) P = c * (b - a) := fun P hP => by
    unfold lowerSum
    rw [chainSum_congr_on (ψ := fun x y => c * (y - x)) (fun x y _ hxy _ => by rw [hinf x y hxy.le])
      _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
  have hU : ∀ P, IsPartition P a b → upperSum (fun _ => c) P = c * (b - a) := fun P hP => by
    unfold upperSum
    rw [chainSum_congr_on (ψ := fun x y => c * (y - x)) (fun x y _ hxy _ => by rw [hsup x y hxy.le])
      _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
  have hbdd : BddOn (fun _ => c) a b := ⟨|c|, fun _ _ => le_rfl⟩
  have hint : Integrable (fun _ => c) a b := by
    refine (theorem2 hbdd hab.le).mpr fun ε hε => ⟨{a, b}, isPartition_pair hab.le, ?_⟩
    rw [hL _ (isPartition_pair hab.le), hU _ (isPartition_pair hab.le), sub_self]
    exact hε
  exact ⟨hint, (integral_unique hint hab fun P hP => by rw [hL P hP, hU P hP]; simp).symm⟩

open Classical in
/-- The function that is `1` at rationals and `0` at irrationals. -/
noncomputable def dirichlet (x : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = x then 1 else 0

/-- The Dirichlet function is not integrable: every lower sum is `0` and every upper
sum is `b - a`. -/
theorem dirichlet_not_integrable {a b : ℝ} (hab : a < b) : ¬ Integrable dirichlet a b := by
  have hval : ∀ x, dirichlet x = 0 ∨ dirichlet x = 1 := fun x => by
    unfold dirichlet; split_ifs <;> simp
  have hinf : ∀ x y, x < y → infOn dirichlet x y = 0 := fun x y hxy => by
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hxy
    apply IsLeast.csInf_eq
    refine ⟨⟨r, ⟨h1.le, h2.le⟩, ?_⟩, ?_⟩
    · unfold dirichlet; rw [if_neg]; rintro ⟨q, rfl⟩; exact hr ⟨q, rfl⟩
    · rintro _ ⟨z, _, rfl⟩; rcases hval z with h | h <;> rw [h]; norm_num
  have hsup : ∀ x y, x < y → supOn dirichlet x y = 1 := fun x y hxy => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
    apply IsGreatest.csSup_eq
    refine ⟨⟨q, ⟨h1.le, h2.le⟩, ?_⟩, ?_⟩
    · unfold dirichlet; rw [if_pos ⟨q, rfl⟩]
    · rintro _ ⟨z, _, rfl⟩; rcases hval z with h | h <;> rw [h]; norm_num
  have hL : ∀ P, IsPartition P a b → lowerSum dirichlet P = 0 := fun P hP => by
    unfold lowerSum
    rw [chainSum_congr_on (ψ := fun x y => 0 * (y - x)) (fun x y _ hxy _ => by rw [hinf x y hxy])
      _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
    ring
  have hU : ∀ P, IsPartition P a b → upperSum dirichlet P = b - a := fun P hP => by
    unfold upperSum
    rw [chainSum_congr_on (ψ := fun x y => 1 * (y - x)) (fun x y _ hxy _ => by rw [hsup x y hxy])
      _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
    ring
  intro hint
  have hbdd := hint.1
  obtain ⟨P, hP, hPε⟩ := (theorem2 hbdd hab.le).mp hint (b - a) (by linarith)
  rw [hL P hP, hU P hP] at hPε
  linarith

/-- A way to evaluate integrals: if `f(x)(y-x) ≤ G(y) - G(x) ≤ f(y)(y-x)` whenever
`a ≤ x < y ≤ b`, then `∫ₐᵇ f = G(b) - G(a)`. -/
theorem integral_eq_of_bounds {f G : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hG : ∀ x y, a ≤ x → x < y → y ≤ b →
      f x * (y - x) ≤ G y - G x ∧ G y - G x ≤ f y * (y - x)) :
    integral f a b = G b - G a := by
  symm
  apply integral_unique hf hab
  intro P hP
  have htel := chainSum_telescope G (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
    (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  constructor
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    have := infOn_le hf.1 hx hy ⟨le_rfl, hxy.le⟩
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ y - x by linarith)
    linarith [(hG x y hx hxy hy).1]
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    have := le_supOn hf.1 hx hy ⟨hxy.le, le_rfl⟩
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ y - x by linarith)
    linarith [(hG x y hx hxy hy).2]

/-- `∫ₐᵇ x dx = b²/2 - a²/2`. -/
theorem integral_id {a b : ℝ} (hab : a < b) :
    Integrable (fun x => x) a b ∧ integral (fun x => x) a b = b ^ 2 / 2 - a ^ 2 / 2 := by
  have hint := theorem3 hab (Chapter07.contOn_of_cont continuous_id a b)
  refine ⟨hint, integral_eq_of_bounds (G := fun x => x ^ 2 / 2) hab hint ?_⟩
  intro x y _ hxy _
  constructor <;> nlinarith [sq_nonneg (y - x)]

/-- `∫ₐᵇ x² dx = b³/3 - a³/3` for `0 ≤ a` (Archimedes). -/
theorem integral_sq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Integrable (fun x => x ^ 2) a b ∧ integral (fun x => x ^ 2) a b = b ^ 3 / 3 - a ^ 3 / 3 := by
  have hint := theorem3 hab (Chapter07.contOn_of_cont (continuous_pow 2) a b)
  refine ⟨hint, integral_eq_of_bounds (G := fun x => x ^ 3 / 3) hab hint ?_⟩
  intro x y hx hxy _
  have hx0 : 0 ≤ x := le_trans ha hx
  have hyx : 0 < y - x := by linarith
  constructor
  · have : x ^ 2 * (y - x) * 3 ≤ (y - x) * (y ^ 2 + x * y + x ^ 2) := by
      have : 3 * x ^ 2 ≤ y ^ 2 + x * y + x ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · have : (y - x) * (y ^ 2 + x * y + x ^ 2) ≤ y ^ 2 * (y - x) * 3 := by
      have : y ^ 2 + x * y + x ^ 2 ≤ 3 * y ^ 2 := by nlinarith
      nlinarith
    nlinarith

/-! ## Theorem 4: additivity over intervals -/

theorem isPartition_filter_le {P : Finset ℝ} {a b c : ℝ} (hP : IsPartition P a b) (hc : c ∈ P) :
    IsPartition (P.filter (· ≤ c)) a c :=
  ⟨Finset.mem_filter.mpr ⟨hP.left, (hP.sub c hc).1⟩, Finset.mem_filter.mpr ⟨hc, le_rfl⟩,
    fun x hx => by
      obtain ⟨hxP, hxc⟩ := Finset.mem_filter.mp hx
      exact ⟨(hP.sub x hxP).1, hxc⟩⟩

theorem isPartition_filter_ge {P : Finset ℝ} {a b c : ℝ} (hP : IsPartition P a b) (hc : c ∈ P) :
    IsPartition (P.filter (c ≤ ·)) c b :=
  ⟨Finset.mem_filter.mpr ⟨hc, le_rfl⟩, Finset.mem_filter.mpr ⟨hP.right, (hP.sub c hc).2⟩,
    fun x hx => by
      obtain ⟨hxP, hxc⟩ := Finset.mem_filter.mp hx
      exact ⟨hxc, (hP.sub x hxP).2⟩⟩

theorem chainSum_split_partition (φ : ℝ → ℝ → ℝ) {P : Finset ℝ} {c : ℝ} (hc : c ∈ P) :
    chainSum φ (pts P) = chainSum φ (pts (P.filter (· ≤ c))) +
      chainSum φ (pts (P.filter (c ≤ ·))) := by
  rw [pts_filter, pts_filter]
  exact chainSum_split φ c (pts P) (pts_pairwise P) (mem_pts.mpr hc)

section Theorem4
variable {f : ℝ → ℝ} {a b c : ℝ}

theorem bddOn_mono (h : BddOn f a b) {c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) : BddOn f c d := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun x hx => hM x ⟨hac.trans hx.1, hx.2.trans hdb⟩⟩

theorem isPartition_insert {P : Finset ℝ} (hP : IsPartition P a b) (hc : c ∈ Icc a b) :
    IsPartition (insert c P) a b :=
  ⟨Finset.mem_insert_of_mem hP.left, Finset.mem_insert_of_mem hP.right, fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · exact hP.sub x hx⟩

/-- **Theorem 4**, first half, with the integral identity. -/
theorem theorem4_restrict (hac : a < c) (hcb : c < b) (hf : Integrable f a b) :
    Integrable f a c ∧ Integrable f c b ∧ integral f a b = integral f a c + integral f c b := by
  have hbdd := hf.1
  have h1 := bddOn_mono hbdd le_rfl hcb.le
  have h2 := bddOn_mono hbdd hac.le le_rfl
  have hcI : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  -- a partition containing `c` splits the sums
  have hsplit : ∀ Q, IsPartition Q a b → c ∈ Q →
      lowerSum f Q = lowerSum f (Q.filter (· ≤ c)) + lowerSum f (Q.filter (c ≤ ·)) ∧
      upperSum f Q = upperSum f (Q.filter (· ≤ c)) + upperSum f (Q.filter (c ≤ ·)) :=
    fun Q hQ hc => ⟨chainSum_split_partition _ hc, chainSum_split_partition _ hc⟩
  have key : ∀ ε > 0, ∃ Q, IsPartition Q a b ∧ c ∈ Q ∧ upperSum f Q - lowerSum f Q < ε := by
    intro ε hε
    obtain ⟨P, hP, hPε⟩ := (theorem2 hbdd (hac.trans hcb).le).mp hf ε hε
    have hQ := isPartition_insert hP hcI
    have := lemma_refine hbdd hP hQ (Finset.subset_insert c P)
    exact ⟨insert c P, hQ, Finset.mem_insert_self c P, by linarith⟩
  have hint1 : Integrable f a c := (theorem2 h1 hac.le).mpr fun ε hε => by
    obtain ⟨Q, hQ, hc, hQε⟩ := key ε hε
    obtain ⟨hl, hu⟩ := hsplit Q hQ hc
    have := lower_le_upper h2 (isPartition_filter_ge hQ hc)
    exact ⟨_, isPartition_filter_le hQ hc, by linarith⟩
  have hint2 : Integrable f c b := (theorem2 h2 hcb.le).mpr fun ε hε => by
    obtain ⟨Q, hQ, hc, hQε⟩ := key ε hε
    obtain ⟨hl, hu⟩ := hsplit Q hQ hc
    have := lower_le_upper h1 (isPartition_filter_le hQ hc)
    exact ⟨_, isPartition_filter_ge hQ hc, by linarith⟩
  refine ⟨hint1, hint2, (integral_unique hf (hac.trans hcb) fun P hP => ?_).symm⟩
  have hQ := isPartition_insert hP hcI
  have href := lemma_refine hbdd hP hQ (Finset.subset_insert c P)
  obtain ⟨hl, hu⟩ := hsplit _ hQ (Finset.mem_insert_self c P)
  have := lower_le_integral hint1 hac (isPartition_filter_le hQ (Finset.mem_insert_self c P))
  have := lower_le_integral hint2 hcb (isPartition_filter_ge hQ (Finset.mem_insert_self c P))
  have := integral_le_upper hint1 hac (isPartition_filter_le hQ (Finset.mem_insert_self c P))
  have := integral_le_upper hint2 hcb (isPartition_filter_ge hQ (Finset.mem_insert_self c P))
  constructor <;> linarith

/-- **Theorem 4**, second half. -/
theorem theorem4_combine (hac : a < c) (hcb : c < b) (h1 : Integrable f a c)
    (h2 : Integrable f c b) : Integrable f a b := by
  have hbdd : BddOn f a b := by
    obtain ⟨M₁, hM₁⟩ := h1.1
    obtain ⟨M₂, hM₂⟩ := h2.1
    refine ⟨max M₁ M₂, fun x hx => ?_⟩
    rcases le_total x c with hxc | hxc
    · exact (hM₁ x ⟨hx.1, hxc⟩).trans (le_max_left _ _)
    · exact (hM₂ x ⟨hxc, hx.2⟩).trans (le_max_right _ _)
  refine (theorem2 hbdd (hac.trans hcb).le).mpr fun ε hε => ?_
  obtain ⟨P₁, hP₁, hε₁⟩ := (theorem2 h1.1 hac.le).mp h1 (ε / 2) (by linarith)
  obtain ⟨P₂, hP₂, hε₂⟩ := (theorem2 h2.1 hcb.le).mp h2 (ε / 2) (by linarith)
  have hP : IsPartition (P₁ ∪ P₂) a b :=
    ⟨Finset.mem_union_left _ hP₁.left, Finset.mem_union_right _ hP₂.right, fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨(hP₁.sub x h).1, (hP₁.sub x h).2.trans hcb.le⟩
      · exact ⟨hac.le.trans (hP₂.sub x h).1, (hP₂.sub x h).2⟩⟩
  have hc : c ∈ P₁ ∪ P₂ := Finset.mem_union_left _ hP₁.right
  have e1 : (P₁ ∪ P₂).filter (· ≤ c) = P₁ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxc⟩
      · exact h
      · have := (hP₂.sub x h).1
        have : x = c := le_antisymm hxc this
        rw [this]; exact hP₁.right
    · intro h; exact ⟨Or.inl h, (hP₁.sub x h).2⟩
  have e2 : (P₁ ∪ P₂).filter (c ≤ ·) = P₂ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hxc⟩
      · have := (hP₁.sub x h).2
        have : x = c := le_antisymm this hxc
        rw [this]; exact hP₂.left
      · exact h
    · intro h; exact ⟨Or.inr h, (hP₂.sub x h).1⟩
  refine ⟨P₁ ∪ P₂, hP, ?_⟩
  unfold upperSum lowerSum
  rw [chainSum_split_partition _ hc, chainSum_split_partition _ hc, e1, e2]
  unfold upperSum lowerSum at hε₁ hε₂
  linarith

/-- Integrability on a subinterval. -/
theorem integrable_sub (hf : Integrable f a b) {c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    Integrable f c d := by
  have h1 : Integrable f c b := by
    rcases hac.lt_or_eq with hac | rfl
    · exact (theorem4_restrict hac (hcd.trans_le hdb) hf).2.1
    · exact hf
  rcases hdb.lt_or_eq with hdb | rfl
  · exact (theorem4_restrict hcd hdb h1).1
  · exact h1

end Theorem4

/-! ## Theorems 5 and 6: sums and constant multiples -/

section Linear
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem bddOn_add (hf : BddOn f a b) (hg : BddOn g a b) : BddOn (fun x => f x + g x) a b := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, fun x hx => (abs_add_le _ _).trans (add_le_add (hM x hx) (hN x hx))⟩

theorem lower_add (hf : BddOn f a b) (hg : BddOn g a b) {P : Finset ℝ} (hP : IsPartition P a b) :
    lowerSum f P + lowerSum g P ≤ lowerSum (fun x => f x + g x) P := by
  unfold lowerSum
  rw [← chainSum_add]
  apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
  intro x y hx hxy hy
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply le_infOn hxy.le
  intro z hz
  exact add_le_add (infOn_le hf hx hy hz) (infOn_le hg hx hy hz)

theorem upper_add (hf : BddOn f a b) (hg : BddOn g a b) {P : Finset ℝ} (hP : IsPartition P a b) :
    upperSum (fun x => f x + g x) P ≤ upperSum f P + upperSum g P := by
  unfold upperSum
  rw [← chainSum_add]
  apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
  intro x y hx hxy hy
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply supOn_le hxy.le
  intro z hz
  exact add_le_add (le_supOn hf hx hy hz) (le_supOn hg hx hy hz)

/-- **Theorem 5.** -/
theorem theorem5 (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    Integrable (fun x => f x + g x) a b ∧
      integral (fun x => f x + g x) a b = integral f a b + integral g a b := by
  have hbdd := bddOn_add hf.1 hg.1
  -- one partition good for both `f` and `g`
  have hgood : ∀ ε > 0, ∃ P, IsPartition P a b ∧
      (upperSum f P + upperSum g P) - (lowerSum f P + lowerSum g P) < ε := by
    intro ε hε
    obtain ⟨P₁, hP₁, h₁⟩ := (theorem2 hf.1 hab.le).mp hf (ε / 2) (by linarith)
    obtain ⟨P₂, hP₂, h₂⟩ := (theorem2 hg.1 hab.le).mp hg (ε / 2) (by linarith)
    have hP := isPartition_union hP₁ hP₂
    have r1 := lemma_refine hf.1 hP₁ hP Finset.subset_union_left
    have r2 := lemma_refine hg.1 hP₂ hP Finset.subset_union_right
    exact ⟨_, hP, by linarith [r1.1, r1.2, r2.1, r2.2]⟩
  have hint : Integrable (fun x => f x + g x) a b := (theorem2 hbdd hab.le).mpr fun ε hε => by
    obtain ⟨P, hP, hPε⟩ := hgood ε hε
    exact ⟨P, hP, by linarith [lower_add hf.1 hg.1 hP, upper_add hf.1 hg.1 hP]⟩
  refine ⟨hint, ?_⟩
  by_contra hne
  obtain ⟨P, hP, hPε⟩ := hgood _ (abs_pos.mpr (sub_ne_zero.mpr hne))
  have := lower_add hf.1 hg.1 hP
  have := upper_add hf.1 hg.1 hP
  have := lower_le_integral hint hab hP
  have := integral_le_upper hint hab hP
  have := lower_le_integral hf hab hP
  have := integral_le_upper hf hab hP
  have := lower_le_integral hg hab hP
  have := integral_le_upper hg hab hP
  rcases abs_cases (integral (fun x => f x + g x) a b - (integral f a b + integral g a b)) with
    ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hPε <;> linarith

theorem image_mul_eq (c : ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    (fun x => c * f x) '' s = c • (f '' s) := by
  rw [← Set.image_smul, Set.image_image]; rfl

theorem infOn_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    infOn (fun x => c * f x) x y = c * infOn f x y := by
  unfold infOn; rw [image_mul_eq, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

theorem supOn_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    supOn (fun x => c * f x) x y = c * supOn f x y := by
  unfold supOn; rw [image_mul_eq, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

theorem infOn_mul_nonpos {c : ℝ} (hc : c ≤ 0) (x y : ℝ) :
    infOn (fun x => c * f x) x y = c * supOn f x y := by
  unfold infOn supOn; rw [image_mul_eq, Real.sInf_smul_of_nonpos hc, smul_eq_mul]

theorem supOn_mul_nonpos {c : ℝ} (hc : c ≤ 0) (x y : ℝ) :
    supOn (fun x => c * f x) x y = c * infOn f x y := by
  unfold infOn supOn; rw [image_mul_eq, Real.sSup_smul_of_nonpos hc, smul_eq_mul]

/-- **Theorem 6.** -/
theorem theorem6 (hab : a < b) (hf : Integrable f a b) (c : ℝ) :
    Integrable (fun x => c * f x) a b ∧ integral (fun x => c * f x) a b = c * integral f a b := by
  have hbdd : BddOn (fun x => c * f x) a b := by
    obtain ⟨M, hM⟩ := hf.1
    exact ⟨|c| * M, fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg c)⟩
  -- the sums of `c f` in terms of those of `f`
  have hsums : ∀ P, IsPartition P a b →
      (0 ≤ c → lowerSum (fun x => c * f x) P = c * lowerSum f P ∧
        upperSum (fun x => c * f x) P = c * upperSum f P) ∧
      (c ≤ 0 → lowerSum (fun x => c * f x) P = c * upperSum f P ∧
        upperSum (fun x => c * f x) P = c * lowerSum f P) := by
    intro P hP
    unfold lowerSum upperSum
    refine ⟨fun hc => ⟨?_, ?_⟩, fun hc => ⟨?_, ?_⟩⟩ <;> rw [← chainSum_mul] <;>
      refine chainSum_congr (fun x y => ?_) _
    · rw [infOn_mul_nonneg hc]; ring
    · rw [supOn_mul_nonneg hc]; ring
    · rw [infOn_mul_nonpos hc]; ring
    · rw [supOn_mul_nonpos hc]; ring
  have hgap : ∀ P, IsPartition P a b → upperSum (fun x => c * f x) P - lowerSum (fun x => c * f x) P
      = |c| * (upperSum f P - lowerSum f P) := by
    intro P hP
    rcases le_total 0 c with hc | hc
    · rw [(hsums P hP).1 hc |>.1, (hsums P hP).1 hc |>.2, abs_of_nonneg hc]; ring
    · rw [(hsums P hP).2 hc |>.1, (hsums P hP).2 hc |>.2, abs_of_nonpos hc]; ring
  have hint : Integrable (fun x => c * f x) a b := (theorem2 hbdd hab.le).mpr fun ε hε => by
    obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf (ε / (|c| + 1)) (by positivity)
    refine ⟨P, hP, ?_⟩
    rw [hgap P hP]
    have h0 := lower_le_upper hf.1 hP
    calc |c| * (upperSum f P - lowerSum f P) ≤ (|c| + 1) * (upperSum f P - lowerSum f P) := by
          gcongr; linarith
      _ < (|c| + 1) * (ε / (|c| + 1)) := by gcongr
      _ = ε := by field_simp
  refine ⟨hint, (integral_unique hint hab fun P hP => ?_).symm⟩
  have hl := lower_le_integral hf hab hP
  have hu := integral_le_upper hf hab hP
  rcases le_total 0 c with hc | hc
  · rw [(hsums P hP).1 hc |>.1, (hsums P hP).1 hc |>.2]
    exact ⟨mul_le_mul_of_nonneg_left hl hc, mul_le_mul_of_nonneg_left hu hc⟩
  · rw [(hsums P hP).2 hc |>.1, (hsums P hP).2 hc |>.2]
    exact ⟨mul_le_mul_of_nonpos_left hu hc, mul_le_mul_of_nonpos_left hl hc⟩

end Linear

/-! ## Theorems 7 and 8 -/

/-- **Theorem 7.** If `m ≤ f ≤ M` on `[a, b]`, then `m(b - a) ≤ ∫ₐᵇ f ≤ M(b - a)`. -/
theorem theorem7 {f : ℝ → ℝ} {a b m M : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b - a) ≤ integral f a b ∧ integral f a b ≤ M * (b - a) := by
  have hP := isPartition_pair hab.le
  constructor
  · refine le_trans ?_ (lower_le_integral hf hab hP)
    unfold lowerSum
    rw [← chainSum_width hP m]
    exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (le_infOn hxy.le fun z hz => hm z ⟨hx.trans hz.1, hz.2.trans hy⟩) (by linarith))
      _ (pts_pairwise _) (pts_sub hP)
  · refine le_trans (integral_le_upper hf hab hP) ?_
    unfold upperSum
    rw [← chainSum_width hP M]
    exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (supOn_le hxy.le fun z hz => hM z ⟨hx.trans hz.1, hz.2.trans hy⟩) (by linarith))
      _ (pts_pairwise _) (pts_sub hP)

/-- `|∫_c^d f| ≤ K (d - c)` when `|f| ≤ K` and `f` is integrable on `[a, b] ⊇ [c, d]`. -/
theorem integral_abs_le {f : ℝ → ℝ} {a b c d K : ℝ} (hf : Integrable f a b)
    (hK : ∀ x ∈ Icc a b, |f x| ≤ K) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    |integral f c d| ≤ K * (d - c) := by
  have hint := integrable_sub hf hac hcd hdb
  have := theorem7 hcd hint (m := -K) (M := K)
    (fun x hx => by have := hK x ⟨hac.trans hx.1, hx.2.trans hdb⟩; linarith [neg_abs_le (f x)])
    (fun x hx => (le_abs_self _).trans (hK x ⟨hac.trans hx.1, hx.2.trans hdb⟩))
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- `F(x) - F(c) = ∫_c^x f` for `F(x) = ∫ₐˣ f`. -/
theorem integral_sub_integral {f : ℝ → ℝ} {a b c x : ℝ} (hf : Integrable f a b) (hac : a ≤ c)
    (hcx : c < x) (hxb : x ≤ b) : integral f a x - integral f a c = integral f c x := by
  rcases hac.lt_or_eq with hac | rfl
  · have h := (theorem4_restrict hac hcx (integrable_sub hf le_rfl (hac.trans hcx) hxb)).2.2
    linarith
  · simp [integral]

/-- **Theorem 8.** If `f` is integrable on `[a, b]`, then `F(x) = ∫ₐˣ f` is continuous on
`[a, b]`. -/
theorem theorem8 {f : ℝ → ℝ} {a b : ℝ} (hf : Integrable f a b) :
    ∀ c ∈ Icc a b, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, |x - c| < δ →
      |integral f a x - integral f a c| < ε := by
  intro c hc ε hε
  obtain ⟨K, hK⟩ := hf.1
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK c hc)
  have key : ∀ u v, u ∈ Icc a b → v ∈ Icc a b → u < v →
      |integral f a v - integral f a u| ≤ K * (v - u) := fun u v hu hv huv => by
    rw [integral_sub_integral hf hu.1 huv hv.2]; exact integral_abs_le hf hK hu.1 huv hv.2
  refine ⟨ε / (K + 1), by positivity, fun x hx hxc => ?_⟩
  have hbound : |integral f a x - integral f a c| ≤ K * |x - c| := by
    rcases lt_trichotomy c x with h | h | h
    · rw [abs_of_pos (sub_pos.mpr h)]; exact key c x hc hx h
    · subst h; simp
    · rw [abs_sub_comm (integral f a x), abs_of_neg (sub_neg.mpr h), neg_sub]
      exact key x c hx hc h
  calc |integral f a x - integral f a c| ≤ K * |x - c| := hbound
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith

end Chapter13
end Spivak
