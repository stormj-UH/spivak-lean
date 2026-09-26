/-
# Spivak, *Calculus*, Chapter 13: the remaining Problems and the Appendix

This file completes the problems of Chapter 13 and of its Appendix (Riemann sums) not
already in `Chapter13Problems`.  Integrals are Spivak's Darboux integrals `integral f a b`
of `Chapter13`; derivatives are `Chapter09.HasDerivAtPoint`; continuity is
`Chapter06.ContinuousAtPoint`.  Concrete antiderivatives are computed with Mathlib's
`HasDerivAt` through `Bridge` and then fed to the Fundamental Theorem (`Chapter14`).

Tools developed first: consecutive points of a partition (`Consec`), integrals over the
pieces of a partition (`integral_chain`), functions changed at the endpoints
(`integral_const_Ioo`, `integral_congr_Ioo`), the Fundamental Theorem with derivatives only
in the interior (`ftc_interior`), and a criterion for non-integrability
(`not_integrable_of_gap`).

Covered: Problems 3(a), 4(a,b), 5, 6, 7(i)–(vi), 8, 11(b,c,d), 17, 18, 19, 20(d), 21, 22,
23(b) (the example) and 23(e), 24, 25, 26, 27, 28, 29 (the example), 30, 31(a,c), 32(b),
34, 35, 39(a,b,c) and the rest of (d), 40; Theorem 1 of the Appendix for every integrable
function (via Problem 27), and Appendix Problems 1–5.  (Problem 7(vii) refers to a figure
that is not available.)
-/
import SpivakCalculus.Chapter14Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set

/-! ## Tools: consecutive points of a partition -/

/-- `x` and `y` are consecutive points of `P`: no point of `P` lies strictly between. -/
def Consec (P : Finset ℝ) (x y : ℝ) : Prop :=
  x ∈ P ∧ y ∈ P ∧ x < y ∧ ∀ z ∈ P, z ≤ x ∨ y ≤ z

theorem infix_props {l : List ℝ} (hl : l.Pairwise (· < ·)) {x y : ℝ} (h : [x, y] <:+: l) :
    x ∈ l ∧ y ∈ l ∧ x < y ∧ ∀ z ∈ l, z ≤ x ∨ y ≤ z := by
  obtain ⟨s, t, rfl⟩ := h
  have h1 := List.pairwise_append.mp hl
  have h2 := List.pairwise_append.mp h1.1
  refine ⟨by simp, by simp, List.rel_of_pairwise_cons h2.2.1 (by simp), fun z hz => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (hz | hz | hz) | hz
  · exact Or.inl (h2.2.2 z hz x (by simp)).le
  · exact Or.inl hz.le
  · exact Or.inr hz.ge
  · exact Or.inr (h1.2.2 y (by simp) z hz).le

theorem infix_of_consec : ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ {x y : ℝ}, x ∈ l → y ∈ l → x < y →
    (∀ z ∈ l, z ≤ x ∨ y ≤ z) → [x, y] <:+: l := by
  intro l
  induction l with
  | nil => intro _ x y hx; simp at hx
  | cons w r ih =>
    intro hl x y hx hy hxy hb
    by_cases hwx : w = x
    · subst hwx
      have hyr : y ∈ r := by
        rcases List.mem_cons.mp hy with h | h
        · exact absurd h (ne_of_gt hxy)
        · exact h
      cases r with
      | nil => simp at hyr
      | cons v r' =>
        have hwv : w < v := List.rel_of_pairwise_cons hl (by simp)
        have hvy : v = y := by
          rcases List.mem_cons.mp hyr with h | h
          · exact h.symm
          · have hvy : v < y := List.rel_of_pairwise_cons hl.of_cons h
            rcases hb v (by simp) with h1 | h1 <;> linarith
        subst hvy
        exact (List.prefix_append [w, v] r').isInfix
    · have hxr : x ∈ r := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hwx
        · exact h
      have hwx' : w < x := List.rel_of_pairwise_cons hl hxr
      have hyr : y ∈ r := by
        rcases List.mem_cons.mp hy with h | h
        · linarith
        · exact h
      exact List.infix_cons (ih hl.of_cons hxr hyr hxy (fun z hz => hb z (List.mem_cons_of_mem _ hz)))

theorem consec_iff_infix {P : Finset ℝ} {x y : ℝ} : Consec P x y ↔ [x, y] <:+: pts P := by
  constructor
  · rintro ⟨hx, hy, hxy, hb⟩
    exact infix_of_consec (pts_pairwise P) (mem_pts.mpr hx) (mem_pts.mpr hy) hxy
      (fun z hz => hb z (mem_pts.mp hz))
  · intro h
    obtain ⟨hx, hy, hxy, hb⟩ := infix_props (pts_pairwise P) h
    exact ⟨mem_pts.mp hx, mem_pts.mp hy, hxy, fun z hz => hb z (mem_pts.mpr hz)⟩

theorem Consec.mem_Icc {P : Finset ℝ} {a b x y : ℝ} (hP : IsPartition P a b) (h : Consec P x y) :
    a ≤ x ∧ y ≤ b := ⟨(hP.sub x h.1).1, (hP.sub y h.2.1).2⟩

/-- Termwise comparison over consecutive pairs. -/
theorem chainSum_le_infix {φ ψ : ℝ → ℝ → ℝ} :
    ∀ l : List ℝ, (∀ x y, [x, y] <:+: l → φ x y ≤ ψ x y) → chainSum φ l ≤ chainSum ψ l := by
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    intro h
    cases t with
    | nil => simp
    | cons y r =>
      simp only [chainSum_cons_cons]
      have h1 := h x y (List.prefix_append [x, y] r).isInfix
      have h2 := ih (fun u v huv => h u v (List.infix_cons huv))
      linarith

theorem chainSum_le_consec {φ ψ : ℝ → ℝ → ℝ} (P : Finset ℝ)
    (h : ∀ x y, Consec P x y → φ x y ≤ ψ x y) : chainSum φ (pts P) ≤ chainSum ψ (pts P) :=
  chainSum_le_infix _ fun x y hxy => h x y (consec_iff_infix.mpr hxy)

theorem chainSum_congr_consec {φ ψ : ℝ → ℝ → ℝ} (P : Finset ℝ)
    (h : ∀ x y, Consec P x y → φ x y = ψ x y) : chainSum φ (pts P) = chainSum ψ (pts P) :=
  le_antisymm (chainSum_le_consec P fun x y hxy => (h x y hxy).le)
    (chainSum_le_consec P fun x y hxy => (h x y hxy).ge)

theorem chainSum_exists_lt {φ ψ : ℝ → ℝ → ℝ} (P : Finset ℝ)
    (h : chainSum φ (pts P) < chainSum ψ (pts P)) : ∃ x y, Consec P x y ∧ φ x y < ψ x y := by
  by_contra hne
  push_neg at hne
  exact absurd h (not_lt.mpr (chainSum_le_consec P fun x y hxy => hne x y hxy))

/-- The points of a partition of `[a, b]` begin with `a` and end with `b`. -/
theorem pts_eq_cons {P : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b) (hab : a < b) :
    ∃ t, pts P = a :: t ∧ b ∈ t ∧ ∀ z ∈ t, z ≤ b := by
  have ha : a ∈ pts P := mem_pts.mpr hP.left
  obtain ⟨h, t, ht⟩ : ∃ h t, pts P = h :: t := by
    cases hl : pts P with
    | nil => rw [hl] at ha; simp at ha
    | cons h t => exact ⟨h, t, rfl⟩
  have hpw := pts_pairwise P
  rw [ht] at hpw ha
  have hh : h ∈ P := mem_pts.mp (by rw [ht]; simp)
  have hha : h = a := by
    rcases List.mem_cons.mp ha with e | e
    · exact e.symm
    · have := List.rel_of_pairwise_cons hpw e
      have := (hP.sub h hh).1
      linarith
  subst hha
  refine ⟨t, ht, ?_, fun z hz => (hP.sub z (mem_pts.mp (by rw [ht]; exact List.mem_cons_of_mem _ hz))).2⟩
  have hb : b ∈ pts P := mem_pts.mpr hP.right
  rw [ht] at hb
  rcases List.mem_cons.mp hb with e | e
  · linarith
  · exact e

/-- Consecutive points exist in any partition of a nondegenerate interval. -/
theorem exists_consec {P : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b) (hab : a < b) :
    ∃ x y, Consec P x y := by
  obtain ⟨t, ht, hb, _⟩ := pts_eq_cons hP hab
  cases t with
  | nil => simp at hb
  | cons y r =>
    refine ⟨a, y, consec_iff_infix.mpr ?_⟩
    rw [ht]; exact (List.prefix_append [a, y] r).isInfix

/-! ## Tools: bounds for sums -/

theorem sums_bound {f : ℝ → ℝ} {a b M : ℝ} (hM : ∀ x ∈ Icc a b, |f x| ≤ M) {P : Finset ℝ}
    (hP : IsPartition P a b) :
    -M * (b - a) ≤ lowerSum f P ∧ upperSum f P ≤ M * (b - a) := by
  constructor
  · unfold lowerSum
    rw [← chainSum_width hP]
    exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (le_infOn hxy.le fun z hz => by
        have := hM z ⟨hx.trans hz.1, hz.2.trans hy⟩
        linarith [neg_abs_le (f z)]) (by linarith)) _ (pts_pairwise P) (pts_sub hP)
  · unfold upperSum
    rw [← chainSum_width hP]
    exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (supOn_le hxy.le fun z hz => (le_abs_self _).trans (hM z ⟨hx.trans hz.1, hz.2.trans hy⟩))
      (by linarith)) _ (pts_pairwise P) (pts_sub hP)

/-- Functions agreeing on `[a, b]` have the same sums there. -/
theorem sums_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, f x = g x) {P : Finset ℝ}
    (hP : IsPartition P a b) : lowerSum f P = lowerSum g P ∧ upperSum f P = upperSum g P := by
  have himg : ∀ x y, a ≤ x → y ≤ b → f '' Icc x y = g '' Icc x y := fun x y hx hy =>
    image_congr fun z hz => h z ⟨hx.trans hz.1, hz.2.trans hy⟩
  constructor
  · unfold lowerSum
    exact chainSum_congr_on (fun x y hx _ hy => by simp only [infOn, himg x y hx hy])
      _ (pts_pairwise P) (pts_sub hP)
  · unfold upperSum
    exact chainSum_congr_on (fun x y hx _ hy => by simp only [supOn, himg x y hx hy])
      _ (pts_pairwise P) (pts_sub hP)

/-- Functions agreeing on `[a, b]` are integrable together, with the same integral. -/
theorem integral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = g x) :
    (Integrable f a b ↔ Integrable g a b) ∧ integral f a b = integral g a b := by
  have hL : lowerSums f a b = lowerSums g a b := by
    ext s; simp only [lowerSums, mem_setOf_eq]
    constructor <;> rintro ⟨P, hP, rfl⟩ <;> exact ⟨P, hP, by rw [(sums_congr h hP).1]⟩
  have hU : upperSums f a b = upperSums g a b := by
    ext s; simp only [upperSums, mem_setOf_eq]
    constructor <;> rintro ⟨P, hP, rfl⟩ <;> exact ⟨P, hP, by rw [(sums_congr h hP).2]⟩
  have hB : BddOn f a b ↔ BddOn g a b := by
    constructor <;> rintro ⟨M, hM⟩ <;> exact ⟨M, fun x hx => by
      first | rw [← h x hx]; exact hM x hx | rw [h x hx]; exact hM x hx⟩
  refine ⟨?_, ?_⟩
  · unfold Integrable; rw [hB, hL, hU]
  · rcases hab.lt_or_eq with hab | rfl
    · rw [integral_of_lt hab, integral_of_lt hab, hL]
    · simp [integral]

theorem integrable_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, f x = g x)
    (hf : Integrable f a b) : Integrable g a b := ((integral_congr_Icc hab h).1).mp hf

/-! ## Tools: shrinking the interval -/

/-- If `f` is bounded on `[a, b]` and integrable on subintervals `[c, d]` missing arbitrarily
little of `[a, b]`, then `f` is integrable on `[a, b]`. -/
theorem integrable_of_shrink {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |f x| ≤ M)
    (h : ∀ ε > 0, ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ (c - a) + (b - d) < ε ∧ Integrable f c d) :
    Integrable f a b := by
  have hbdd : BddOn f a b := ⟨M, hM⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hab.le⟩)
  refine (theorem2 hbdd hab.le).mpr fun ε hε => ?_
  obtain ⟨c, d, hac, hcd, hdb, hsmall, hint⟩ := h (ε / (4 * (M + 1))) (by positivity)
  obtain ⟨R, hR, hRε⟩ := (theorem2 hint.1 hcd.le).mp hint (ε / 2) (by linarith)
  have h1 := isPartition_pair hac
  have h2 := isPartition_pair hdb
  obtain ⟨hRd, hl1, hu1⟩ := Chapter14.sums_union (f := f) hR h2
  obtain ⟨hQ, hl2, hu2⟩ := Chapter14.sums_union (f := f) h1 hRd
  refine ⟨_, hQ, ?_⟩
  have b1 := sums_bound (f := f) (fun x hx => hM x ⟨hx.1, hx.2.trans (hcd.le.trans hdb)⟩) h1
  have b2 := sums_bound (f := f) (fun x hx => hM x ⟨(hac.trans hcd.le).trans hx.1, hx.2⟩) h2
  rw [hl2, hu2, hl1, hu1]
  have : M * ((c - a) + (b - d)) ≤ (M + 1) * (ε / (4 * (M + 1))) := by
    apply mul_le_mul (by linarith) hsmall.le (by linarith) (by linarith)
  have e : (M + 1) * (ε / (4 * (M + 1))) = ε / 4 := by field_simp <;> ring
  nlinarith [b1.1, b1.2, b2.1, b2.2]

/-- The integral estimate that goes with `integrable_of_shrink`. -/
theorem integral_shrink_estimate {f : ℝ → ℝ} {a b c d M : ℝ} (hf : Integrable f a b)
    (hM : ∀ x ∈ Icc a b, |f x| ≤ M) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    |integral f a b - integral f c d| ≤ M * ((c - a) + (b - d)) := by
  have e1 := Chapter14.add_sorted hf le_rfl hac (hcd.trans hdb) le_rfl
  have e2 := Chapter14.add_sorted hf hac hcd hdb le_rfl
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, hac.trans (hcd.trans hdb)⟩)
  have k1 : |integral f a c| ≤ M * (c - a) := by
    rcases hac.lt_or_eq with h | rfl
    · exact integral_abs_le hf hM le_rfl h (hcd.trans hdb)
    · simp [integral]
  have k2 : |integral f d b| ≤ M * (b - d) := by
    rcases hdb.lt_or_eq with h | rfl
    · exact integral_abs_le hf hM (hac.trans hcd) h le_rfl
    · simp [integral]
  rw [← e1, ← e2]
  have : integral f a c + (integral f c d + integral f d b) - integral f c d =
      integral f a c + integral f d b := by ring
  rw [this]
  calc _ ≤ |integral f a c| + |integral f d b| := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- A bounded function that is constant on `(x, y)` is integrable on `[x, y]`, whatever its
values at `x` and `y`. -/
theorem integral_const_Ioo {f : ℝ → ℝ} {x y c : ℝ} (hxy : x < y) (hb : BddOn f x y)
    (hc : ∀ z ∈ Ioo x y, f z = c) : Integrable f x y ∧ integral f x y = c * (y - x) := by
  obtain ⟨M, hM⟩ := hb
  have hint_in : ∀ δ, 0 < δ → 2 * δ < y - x →
      Integrable f (x + δ) (y - δ) ∧ integral f (x + δ) (y - δ) = c * (y - δ - (x + δ)) := by
    intro δ hδ h2
    have hlt : x + δ < y - δ := by linarith
    have hcg := integral_const hlt c
    have heq : ∀ z ∈ Icc (x + δ) (y - δ), (fun _ => c) z = f z := fun z hz =>
      (hc z ⟨by linarith [hz.1], by linarith [hz.2]⟩).symm
    exact ⟨integrable_congr_Icc hlt.le heq hcg.1,
      by rw [← (integral_congr_Icc hlt.le heq).2, hcg.2]⟩
  have hint : Integrable f x y := by
    refine integrable_of_shrink hxy hM fun ε hε => ?_
    set δ := min (ε / 4) ((y - x) / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have h1 : δ ≤ ε / 4 := min_le_left _ _
    have h2 : δ ≤ (y - x) / 4 := min_le_right _ _
    exact ⟨x + δ, y - δ, by linarith, by linarith, by linarith, by linarith,
      (hint_in δ hδ (by linarith)).1⟩
  refine ⟨hint, ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x ⟨le_rfl, hxy.le⟩)
  have hcM : |c| ≤ M := by
    have := hM ((x + y) / 2) ⟨by linarith, by linarith⟩
    rwa [hc _ ⟨by linarith, by linarith⟩] at this
  -- `|∫ f - c (y - x)| ≤ 4 M δ` for all small `δ`
  have key : ∀ δ, 0 < δ → 2 * δ < y - x → |integral f x y - c * (y - x)| ≤ 4 * M * δ := by
    intro δ hδ h2
    obtain ⟨_, hval⟩ := hint_in δ hδ h2
    have est := integral_shrink_estimate hint hM (c := x + δ) (d := y - δ) (by linarith)
      (by linarith) (by linarith)
    rw [hval] at est
    have : |c * (y - δ - (x + δ)) - c * (y - x)| ≤ 2 * M * δ := by
      rw [show c * (y - δ - (x + δ)) - c * (y - x) = c * (-2 * δ) by ring, abs_mul]
      rw [abs_of_neg (by linarith : -2 * δ < 0)]
      nlinarith
    calc |integral f x y - c * (y - x)|
        ≤ |integral f x y - c * (y - δ - (x + δ))| + |c * (y - δ - (x + δ)) - c * (y - x)| :=
          abs_sub_le _ _ _
      _ ≤ M * ((x + δ - x) + (y - (y - δ))) + 2 * M * δ := add_le_add est this
      _ = 4 * M * δ := by ring
  by_contra hne
  have hpos : 0 < |integral f x y - c * (y - x)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set δ := min (|integral f x y - c * (y - x)| / (8 * (M + 1))) ((y - x) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have h1 : δ ≤ |integral f x y - c * (y - x)| / (8 * (M + 1)) := min_le_left _ _
  have h2 : δ ≤ (y - x) / 4 := min_le_right _ _
  have := key δ hδ (by linarith)
  have : 4 * M * δ ≤ 4 * (M + 1) * (|integral f x y - c * (y - x)| / (8 * (M + 1))) := by
    apply mul_le_mul (by linarith) h1 hδ.le (by linarith)
  have e : 4 * (M + 1) * (|integral f x y - c * (y - x)| / (8 * (M + 1))) =
      |integral f x y - c * (y - x)| / 2 := by field_simp <;> ring
  linarith

/-! ## Tools: integrals over the pieces of a partition -/

theorem integral_chain_list {f : ℝ → ℝ} : ∀ (l : List ℝ) (a b : ℝ), (a :: l).Pairwise (· < ·) →
    b ∈ l → (∀ z ∈ l, z ≤ b) → (∀ u v, [u, v] <:+: a :: l → Integrable f u v) →
    Integrable f a b ∧ integral f a b = chainSum (fun x y => integral f x y) (a :: l) := by
  intro l
  induction l with
  | nil => intro a b _ hb; simp at hb
  | cons y r ih =>
    intro a b hl hb hmax hI
    have hay : a < y := List.rel_of_pairwise_cons hl (by simp)
    have hIay : Integrable f a y := hI a y (List.prefix_append [a, y] r).isInfix
    by_cases hby : b = y
    · subst hby
      have hr : r = [] := by
        cases r with
        | nil => rfl
        | cons z r' =>
          have := List.rel_of_pairwise_cons hl.of_cons (show z ∈ z :: r' by simp)
          have := hmax z (by simp)
          linarith
      subst hr
      simp [hIay]
    · have hbr : b ∈ r := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h hby
        · exact h
      have hyb : y < b := List.rel_of_pairwise_cons hl.of_cons hbr
      obtain ⟨hIyb, hval⟩ := ih y b hl.of_cons hbr (fun z hz => hmax z (List.mem_cons_of_mem _ hz))
        (fun u v huv => hI u v (List.infix_cons huv))
      have hIab := theorem4_combine hay hyb hIay hIyb
      refine ⟨hIab, ?_⟩
      rw [(theorem4_restrict hay hyb hIab).2.2, hval, chainSum_cons_cons]

/-- If `f` is integrable on each piece `[tᵢ₋₁, tᵢ]` of a partition, it is integrable on
`[a, b]` and `∫ₐᵇ f = ∑ ∫_{tᵢ₋₁}^{tᵢ} f`. -/
theorem integral_chain {f : ℝ → ℝ} {a b : ℝ} {P : Finset ℝ} (hP : IsPartition P a b) (hab : a < b)
    (hI : ∀ x y, Consec P x y → Integrable f x y) :
    Integrable f a b ∧ integral f a b = chainSum (fun x y => integral f x y) (pts P) := by
  obtain ⟨t, ht, hb, hmax⟩ := pts_eq_cons hP hab
  have hpw := pts_pairwise P
  rw [ht] at hpw ⊢
  exact integral_chain_list t a b hpw hb hmax fun u v huv =>
    hI u v (consec_iff_infix.mpr (by rw [ht]; exact huv))

/-! ## Tools: the Fundamental Theorem with derivatives only inside -/

/-- The Second Fundamental Theorem when `g' = f` only on `(a, b)`, with `g` continuous on
`[a, b]`. -/
theorem ftc_interior {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hg : Chapter07.ContinuousOnIcc g a b)
    (hd : ∀ x ∈ Ioo a b, Chapter09.HasDerivAtPoint g x (f x)) : integral f a b = g b - g a := by
  symm
  apply integral_unique hf hab
  intro P hP
  have htel := chainSum_telescope g (pts P) a b (pts_pairwise P) (mem_pts.mpr hP.left)
    (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  have hmvt : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ ξ ∈ Icc x y, g y - g x = f ξ * (y - x) :=
    fun x y hx hxy hy => by
      obtain ⟨ξ, hξ, h⟩ := Chapter11.theorem4 hxy
        (fun t ht => hg t ⟨hx.trans ht.1, ht.2.trans hy⟩)
        (fun t ht => hd t ⟨lt_of_le_of_lt hx ht.1, lt_of_lt_of_le ht.2 hy⟩)
      refine ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
      rw [h, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hxy))]
  constructor
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := hmvt x y hx hxy hy
    rw [h]
    exact mul_le_mul_of_nonneg_right (infOn_le hf.1 hx hy hξ) (by linarith)
  · rw [← htel]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := hmvt x y hx hxy hy
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_supOn hf.1 hx hy hξ) (by linarith)

/-- Integrability of a function continuous (in Mathlib's sense) everywhere. -/
theorem integrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    Integrable f a b := theorem3 hab (Chapter07.contOn_of_cont hf a b)

/-- Nonnegative integrals: the strict version for continuous functions. -/
theorem integral_eq_zero_of_cont {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Chapter07.ContinuousOnIcc f a b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hI : integral f a b = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hne
  have := problem31_b hab (theorem3 hab hc) h0 hx (hc x hx) (lt_of_le_of_ne (h0 x hx) (Ne.symm hne))
  linarith


/-! ## More tools -/

/-- Changing a function at the endpoints of `[x, y]` changes neither integrability
nor the integral. -/
theorem integral_congr_Ioo {f g : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hg : Integrable g x y)
    (hb : BddOn f x y) (h : ∀ z ∈ Ioo x y, f z = g z) :
    Integrable f x y ∧ integral f x y = integral g x y := by
  have hd : BddOn (fun z => f z - g z) x y := by
    obtain ⟨M, hM⟩ := hb
    obtain ⟨N, hN⟩ := hg.1
    refine ⟨M + N, fun z hz => ?_⟩
    calc |f z - g z| = |f z + -g z| := by rw [sub_eq_add_neg]
      _ ≤ |f z| + |-g z| := abs_add_le _ _
      _ ≤ M + N := by rw [abs_neg]; exact add_le_add (hM z hz) (hN z hz)
  obtain ⟨hdi, hdv⟩ := integral_const_Ioo hxy hd (c := 0) (fun z hz => by simp [h z hz])
  have hs := theorem5 hxy hg hdi
  have e : (fun z => g z + (f z - g z)) = f := by funext z; ring
  rw [e] at hs
  exact ⟨hs.1, by rw [hs.2, hdv]; ring⟩

/-- If on every piece of `[a, b]` the function comes below `m` and above `M > m`, then
`U(f, P) - L(f, P) ≥ (M - m)(b - a)` for all `P`, so `f` is not integrable. -/
theorem not_integrable_of_gap {f : ℝ → ℝ} {a b m M : ℝ} (hab : a < b) (hmM : m < M)
    (hlo : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ z ∈ Icc x y, f z ≤ m)
    (hhi : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ z ∈ Icc x y, M ≤ f z) : ¬ Integrable f a b := by
  intro hf
  have hgap : ∀ P, IsPartition P a b → (M - m) * (b - a) ≤ upperSum f P - lowerSum f P := by
    intro P hP
    rw [gap_eq, ← chainSum_width hP]
    apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    obtain ⟨z, hz, hz'⟩ := hlo x y hx hxy hy
    obtain ⟨w, hw, hw'⟩ := hhi x y hx hxy hy
    have := infOn_le hf.1 hx hy hz
    have := le_supOn hf.1 hx hy hw
    linarith
  obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf ((M - m) * (b - a))
    (mul_pos (by linarith) (by linarith))
  linarith [hgap P hP]

/-- The Fundamental Theorem for a function continuous everywhere with an antiderivative
computed by Mathlib. -/
theorem ftc_mathlib {f G : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (hG : ∀ x, HasDerivAt G (f x) x) : integral f a b = G b - G a :=
  Chapter14.corollary hab (Chapter07.contOn_of_cont hf a b) (fun x _ => Bridge.of_hasDerivAt (hG x))

/-! ## Problem 3(a) -/

/-- Problem 3(a): `∑_{k=1}^n kᵖ / nᵖ⁺¹` can be made as close to `1/(p+1)` as desired by
taking `n` large. -/
theorem problem3_a (p : ℕ) : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    |(∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p) / (n : ℝ) ^ (p + 1) - 1 / (p + 1)| < ε := by
  have hp : (0:ℝ) < p + 1 := by positivity
  have hlow : ∀ n : ℕ, (n : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p := by
    intro n
    have htel := Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (p + 1) / (p + 1)) n
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero p), zero_div, sub_zero] at htel
    rw [← htel]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (pow_bounds p (x := (k : ℝ)) (y := (k : ℝ) + 1) (by positivity) (by linarith)).2
    push_cast
    linarith
  have hup : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p ≤ ((n : ℝ) + 1) ^ (p + 1) / (p + 1) := by
    intro n
    have htel := Finset.sum_range_sub (fun k : ℕ => ((k : ℝ) + 1) ^ (p + 1) / (p + 1)) n
    simp only [Nat.cast_zero, zero_add, one_pow] at htel
    have hle : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p ≤
        ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) + 1) ^ (p + 1) / (p + 1) -
          ((k : ℝ) + 1) ^ (p + 1) / (p + 1)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have := (pow_bounds p (x := (k : ℝ) + 1) (y := (k : ℝ) + 2) (by positivity) (by linarith)).1
      push_cast
      have e : (k : ℝ) + 1 + 1 = k + 2 := by ring
      rw [e]
      nlinarith
    rw [htel] at hle
    have : 0 ≤ 1 / ((p : ℝ) + 1) := by positivity
    linarith
  -- the squeeze
  have hlim : Filter.Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ (p + 1) / (p + 1)) Filter.atTop
      (nhds (1 / (p + 1))) := by
    have h1 := ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).pow
      (p + 1) |>.div_const ((p : ℝ) + 1)
    simpa using h1
  have hsq : Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ p) / (n : ℝ) ^ (p + 1))
      Filter.atTop (nhds (1 / (p + 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity)]
      have := hlow n
      rw [div_le_iff₀ hp] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)]
      have e : (1 + 1 / (n : ℝ)) ^ (p + 1) / (p + 1) * (n : ℝ) ^ (p + 1) =
          ((n : ℝ) + 1) ^ (p + 1) / (p + 1) := by
        rw [div_mul_eq_mul_div, ← mul_pow]
        congr 2
        field_simp
      rw [e]; exact hup n
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq ε hε
  exact ⟨N, fun n hn => by have := hN n hn; rwa [Real.dist_eq] at this⟩

/-! ## Problem 4: partitions in geometric progression -/

/-- Problem 4(a): if `t₀ = a`, `tₙ = b` and all ratios `tᵢ/tᵢ₋₁` are equal, then
`tᵢ = a cⁱ/ⁿ` with `c = b/a`. -/
theorem problem4_a {a b : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (t : ℕ → ℝ) (ht0 : t 0 = a)
    (htn : t n = b) (hpos : ∀ i, 0 < t i) (hr : ∀ i < n, t (i + 1) / t i = t 1 / t 0) :
    ∀ i ≤ n, t i = a * (b / a) ^ ((i : ℝ) / n) := by
  set r := t 1 / t 0 with hrdef
  have hr0 : 0 < r := div_pos (hpos 1) (hpos 0)
  have hti : ∀ i ≤ n, t i = a * r ^ i := by
    intro i
    induction i with
    | zero => intro _; simp [ht0]
    | succ i ih =>
      intro hi
      have := hr i (by omega)
      rw [div_eq_iff (hpos i).ne'] at this
      rw [this, ih (by omega), pow_succ]; ring
  have hrn : b / a = r ^ n := by
    rw [← htn, hti n le_rfl]; field_simp
  intro i hi
  rw [hti i hi, hrn, ← Real.rpow_natCast r n, ← Real.rpow_mul hr0.le]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * ((i : ℝ) / n) = i by field_simp, Real.rpow_natCast]

/-- The partition `{a, as, as², …, asⁿ}`. -/
noncomputable def geomPart (a s : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image (fun i : ℕ => a * s ^ i)

theorem geom_strictMono {a s : ℝ} (ha : 0 < a) (hs : 1 < s) : StrictMono (fun i : ℕ => a * s ^ i) :=
  fun i j hij => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hs hij) ha

theorem pts_geomPart {a s : ℝ} (ha : 0 < a) (hs : 1 < s) (n : ℕ) :
    pts (geomPart a s n) = (List.range (n + 1)).map (fun i : ℕ => a * s ^ i) := by
  have hmono := geom_strictMono ha hs
  apply pts_eq_of
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => hmono h)
  · rw [geomPart, Finset.image_val, Multiset.dedup_eq_self.mpr, Finset.range_val,
      ← Multiset.coe_range, Multiset.map_coe]
    exact Multiset.Nodup.map hmono.injective (Finset.range _).nodup

theorem isPartition_geom {a s : ℝ} (ha : 0 < a) (hs : 1 < s) (n : ℕ) :
    IsPartition (geomPart a s n) a (a * s ^ n) := by
  refine ⟨Finset.mem_image.mpr ⟨0, by simp, by simp⟩, Finset.mem_image.mpr ⟨n, by simp, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  constructor
  · have : 1 ≤ s ^ i := one_le_pow₀ hs.le
    nlinarith
  · have : s ^ i ≤ s ^ n := pow_le_pow_right₀ hs.le hi'
    nlinarith

theorem chainSum_geom (φ : ℝ → ℝ → ℝ) {a s : ℝ} (ha : 0 < a) (hs : 1 < s) (n : ℕ) :
    chainSum φ (pts (geomPart a s n)) =
      ∑ i ∈ Finset.range n, φ (a * s ^ i) (a * s ^ (i + 1)) := by
  rw [pts_geomPart ha hs, List.range_eq_range', chainSum_map_range']
  simp

/-- Problem 4(b): for `f(x) = xᵖ`, `c = b/a` and `P = {a·cⁱ/ⁿ}` (so `s = c^{1/n}` is the
common ratio),
`U(f, P) = aᵖ⁺¹(1 - c^{-1/n}) ∑ᵢ₌₁ⁿ (c^{(p+1)/n})ⁱ = (bᵖ⁺¹ - aᵖ⁺¹) cᵖ/ⁿ / (1 + c^{1/n} + ⋯ + cᵖ/ⁿ)`,
and similarly `L(f, P) = (bᵖ⁺¹ - aᵖ⁺¹) / (1 + c^{1/n} + ⋯ + cᵖ/ⁿ)`. -/
theorem problem4_b {a b : ℝ} (ha : 0 < a) (hab : a < b) (p : ℕ) {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : s = (b / a) ^ ((1 : ℝ) / n)) :
    IsPartition (geomPart a s n) a b ∧
    upperSum (fun x => x ^ p) (geomPart a s n) =
      a ^ (p + 1) * (1 - s⁻¹) * ∑ i ∈ Finset.range n, (s ^ (p + 1)) ^ (i + 1) ∧
    upperSum (fun x => x ^ p) (geomPart a s n) =
      (b ^ (p + 1) - a ^ (p + 1)) * s ^ p / ∑ j ∈ Finset.range (p + 1), s ^ j ∧
    lowerSum (fun x => x ^ p) (geomPart a s n) =
      (b ^ (p + 1) - a ^ (p + 1)) / ∑ j ∈ Finset.range (p + 1), s ^ j := by
  have hba : 1 < b / a := by rw [lt_div_iff₀ ha]; linarith
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs1 : 1 < s := by rw [hs]; exact Real.one_lt_rpow hba (by positivity)
  have hs0 : 0 < s := by linarith
  have hsn : s ^ n = b / a := by
    rw [hs, one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hn.ne'
  have hb : a * s ^ n = b := by rw [hsn]; field_simp
  have hP : IsPartition (geomPart a s n) a b := hb ▸ isPartition_geom ha hs1 n
  have hmono : MonotoneOn (fun x : ℝ => x ^ p) (Icc a b) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (ha.le.trans hx.1) hxy p
  obtain ⟨hL, hU⟩ := problem20_a hmono hP
  set q := s ^ (p + 1) with hq
  set G := ∑ j ∈ Finset.range (p + 1), s ^ j with hG
  have hGs : G * (s - 1) = q - 1 := geom_sum_mul s (p + 1)
  have hG0 : 0 < G := Finset.sum_pos (fun j _ => by positivity) (by simp)
  have hq1 : 1 < q := one_lt_pow₀ hs1 (Nat.succ_ne_zero p)
  have hqn : q ^ n = (b / a) ^ (p + 1) := by rw [hq, ← pow_mul, mul_comm, pow_mul, hsn]
  set Sq := ∑ i ∈ Finset.range n, q ^ (i + 1) with hSq
  have hSig : Sq * (q - 1) = q * (q ^ n - 1) := by
    rw [hSq, ← geom_sum_mul q n, ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hUval : upperSum (fun x => x ^ p) (geomPart a s n) = a ^ (p + 1) * (1 - s⁻¹) * Sq := by
    rw [hU, chainSum_geom _ ha hs1, hSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq]
    field_simp
    ring
  have hLval : lowerSum (fun x => x ^ p) (geomPart a s n) =
      upperSum (fun x => x ^ p) (geomPart a s n) / s ^ p := by
    rw [hL, hU, chainSum_geom _ ha hs1, chainSum_geom _ ha hs1, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have hform : a ^ (p + 1) * (1 - s⁻¹) * Sq = (b ^ (p + 1) - a ^ (p + 1)) * s ^ p / G := by
    rw [eq_div_iff hG0.ne']
    have e1 : a ^ (p + 1) * (1 - s⁻¹) * Sq * G = a ^ (p + 1) * s⁻¹ * (Sq * (G * (s - 1))) := by
      field_simp
    rw [e1, hGs, hSig, hqn, div_pow, hq]
    field_simp
    ring
  refine ⟨hP, hUval, hUval.trans hform, ?_⟩
  rw [hLval, hUval, hform]
  field_simp


/-! ## Problem 5 -/

/-- The area of the upper half of the unit disc: `∫₋₁¹ √(1 - x²) dx = π/2`. -/
theorem integral_semicircle : integral (fun x => Real.sqrt (1 - x ^ 2)) (-1) 1 = Real.pi / 2 := by
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
  have hG : Continuous (fun x : ℝ => (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x) / 2) := by fun_prop
  have hd : ∀ x ∈ Ioo (-1:ℝ) 1, Chapter09.HasDerivAtPoint
      (fun x : ℝ => (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x) / 2) x (Real.sqrt (1 - x ^ 2)) := by
    intro x hx
    apply Bridge.of_hasDerivAt
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hq : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    have hs := hq.sqrt h1.ne'
    have ha := Real.hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])
    have := (((hasDerivAt_id' x).mul hs).add ha).div_const 2
    refine this.congr_deriv ?_
    have hsq := Real.sq_sqrt h1.le
    have hpos := Real.sqrt_pos.mpr h1
    field_simp
    linear_combination (-1:ℝ) * hsq
  rw [ftc_interior (by norm_num) (integrable_of_continuous hcont (by norm_num))
    (Chapter07.contOn_of_cont hG _ _) hd]
  simp [Real.arcsin_one]
  ring

/-- The integral of an odd continuous function over `[-a, a]` vanishes. -/
theorem integral_odd {f : ℝ → ℝ} (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) (a : ℝ) :
    integral f (-a) a = 0 := by
  have hC : Chapter14.Cont f := fun x => Bridge.of_continuousAt hf.continuousAt
  have hD : ∀ x, Chapter09.HasDerivAtPoint (fun x => integral f (-x) x) x 0 := by
    intro x
    have h := Chapter14.problem21 (f := fun x => -x) (g := fun x => x) (df := -1) (dg := 1) hC
      (Bridge.of_hasDerivAt (hasDerivAt_neg x)) (Bridge.of_hasDerivAt (hasDerivAt_id' x))
    have e : f x * 1 - f (-x) * -1 = 0 := by rw [hodd]; ring
    rw [e] at h; exact h
  have := Chapter11.const_of_deriv_zero hD a 0
  simp only [neg_zero] at this
  rw [this]; simp [integral]

/-- Problem 5(i): `∫₋₁¹ x³ √(1 - x²) dx = 0` (the integrand is odd). -/
theorem problem5_i : integral (fun x => x ^ 3 * Real.sqrt (1 - x ^ 2)) (-1) 1 = 0 :=
  integral_odd (by fun_prop) (fun x => by ring_nf) 1

/-- Problem 5(ii): `∫₋₁¹ (x⁵ + 3) √(1 - x²) dx = 3π/2`. -/
theorem problem5_ii : integral (fun x => (x ^ 5 + 3) * Real.sqrt (1 - x ^ 2)) (-1) 1 = 3 * Real.pi / 2 := by
  have hab : (-1:ℝ) < 1 := by norm_num
  have h1 : Integrable (fun x => x ^ 5 * Real.sqrt (1 - x ^ 2)) (-1) 1 :=
    integrable_of_continuous (by fun_prop) hab
  have h2 : Integrable (fun x => Real.sqrt (1 - x ^ 2)) (-1) 1 :=
    integrable_of_continuous (by fun_prop) hab
  have h3 := theorem6 hab h2 3
  have h4 := theorem5 hab h1 h3.1
  have e : (fun x : ℝ => (x ^ 5 + 3) * Real.sqrt (1 - x ^ 2)) =
      fun x => x ^ 5 * Real.sqrt (1 - x ^ 2) + 3 * Real.sqrt (1 - x ^ 2) := by
    funext x; ring
  rw [e, h4.2, h3.2, integral_semicircle, integral_odd (by fun_prop) (fun x => by ring_nf) 1]
  ring

/-! ## Problem 6 -/

/-- Problem 6: `∫₀ˣ sin t/(t + 1) dt > 0` for all `x > 0`.  (Integrating by parts,
the integral is `(1 - cos x)/(x + 1) + ∫₀ˣ (1 - cos t)/(t + 1)² dt`.) -/
theorem problem6 {x : ℝ} (hx : 0 < x) : 0 < integral (fun t => Real.sin t / (t + 1)) 0 x := by
  set F := fun s : ℝ => (1 - Real.cos s) / (s + 1) ^ 2 with hF
  have hFc : ∀ y ∈ Ioo (-1:ℝ) (x + 1), Chapter06.ContinuousAtPoint F y := by
    intro y hy
    apply Bridge.of_continuousAt
    have : (y + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hy.1])
    exact ((continuous_const.sub Real.continuous_cos).continuousAt).div
      ((continuous_id.add continuous_const).pow 2).continuousAt this
  set g := fun t : ℝ => (1 - Real.cos t) / (t + 1) + integral F 0 t with hg
  have hderiv : ∀ t ∈ Icc 0 x, Chapter09.HasDerivAtPoint g t (Real.sin t / (t + 1)) := by
    intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    have hc : HasDerivAt (fun y => 1 - Real.cos y) (Real.sin t) t := by
      simpa using (Real.hasDerivAt_cos t).const_sub 1
    have hd : HasDerivAt (fun y : ℝ => y + 1) 1 t := (hasDerivAt_id' t).add_const 1
    have h1 := Bridge.of_hasDerivAt (hc.div hd ht1)
    have h2 := Chapter14.ftc_open (a := 0) (x := t) hFc ⟨by norm_num, by linarith⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 := Chapter10.theorem3 h1 h2
    have e : (Real.sin t * (t + 1) - (1 - Real.cos t) * 1) / (t + 1) ^ 2 + F t =
        Real.sin t / (t + 1) := by
      simp only [hF]; field_simp; ring
    rw [e] at h3
    exact h3
  have hint : Integrable (fun t => Real.sin t / (t + 1)) 0 x :=
    theorem3 hx fun t ht => Bridge.of_continuousAt
      (Real.continuous_sin.continuousAt.div (continuous_id.add continuous_const).continuousAt
        (by simp; linarith [ht.1]))
  rw [Chapter14.theorem2 hx hint hderiv]
  simp only [hg, Real.cos_zero, sub_self, zero_div, zero_add]
  rw [show integral F 0 0 = 0 by simp [integral], sub_zero]
  -- `∫₀ˣ (1 - cos t)/(t + 1)² > 0`
  set x₀ := min x 1
  have hx₀ : 0 < x₀ := lt_min hx one_pos
  have hx₀1 : x₀ ≤ 1 := min_le_right _ _
  have hcos : Real.cos x₀ < 1 := by
    have := Real.cos_le_one_sub_mul_cos_sq (x := x₀)
      (by rw [abs_of_pos hx₀]; linarith [Real.pi_gt_three])
    have : 0 < 2 / Real.pi ^ 2 * x₀ ^ 2 := by have := Real.pi_pos; positivity
    linarith
  have hFint : Integrable F 0 x := theorem3 hx fun t ht => hFc t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK := problem31_b hx hFint
    (fun t ht => div_nonneg (by linarith [Real.cos_le_one t]) (by positivity))
    ⟨hx₀.le, min_le_left _ _⟩ (hFc x₀ ⟨by linarith, by linarith [min_le_left x 1]⟩)
    (div_pos (by linarith) (by positivity))
  have : 0 ≤ (1 - Real.cos x) / (x + 1) := div_nonneg (by linarith [Real.cos_le_one x]) (by linarith)
  linarith


/-- Integrability and the integral over `[a, b]` from those over `[a, c]` and `[c, b]`. -/
theorem split_at {f : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c < b) (h1 : Integrable f a c)
    (h2 : Integrable f c b) : Integrable f a b ∧ integral f a b = integral f a c + integral f c b := by
  have h := theorem4_combine hac hcb h1 h2
  exact ⟨h, (theorem4_restrict hac hcb h).2.2⟩

/-! ## Problem 7 -/

/-- Problem 7(i): `f(x) = x` for `0 ≤ x < 1`, `x - 2` for `1 ≤ x ≤ 2`. -/
noncomputable def f7i (x : ℝ) : ℝ := if x < 1 then x else x - 2

/-- Problem 7(ii): `f(x) = x` for `0 ≤ x ≤ 1`, `x - 2` for `1 < x ≤ 2`. -/
noncomputable def f7ii (x : ℝ) : ℝ := if x ≤ 1 then x else x - 2

/-- Problem 7(iii): `f(x) = x + [x]`. -/
noncomputable def f7iii (x : ℝ) : ℝ := x + ⌊x⌋

open Classical in
/-- Problem 7(iv): `f(x) = x + [x]` for rational `x`, `0` for irrational `x`. -/
noncomputable def f7iv (x : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = x then x + ⌊x⌋ else 0

open Classical in
/-- Problem 7(v): `f(x) = 1` if `x = a + b√2` with `a, b` rational, `0` otherwise. -/
noncomputable def f7v (x : ℝ) : ℝ := if ∃ p q : ℚ, x = p + q * Real.sqrt 2 then 1 else 0

open Classical in
/-- Problem 7(vi): `f(x) = 1/[1/x]` for `0 < x ≤ 1`, `0` for `x = 0` or `x > 1`.
(An earlier version read the OCR'd text as `1/x`; the book has `1/[1/x]`.) -/
noncomputable def f7vi (x : ℝ) : ℝ := if 0 < x ∧ x ≤ 1 then 1 / (⌊1 / x⌋ : ℝ) else 0

theorem integral_sub_two : integral (fun x : ℝ => x - 2) 1 2 = -1 / 2 := by
  rw [ftc_mathlib (G := fun x => x ^ 2 / 2 - 2 * x) (by norm_num) (by fun_prop) (fun x => by
    refine (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv ?_
    ring)]
  norm_num

theorem integral_add_one : integral (fun x : ℝ => x + 1) 1 2 = 5 / 2 := by
  rw [ftc_mathlib (G := fun x => x ^ 2 / 2 + x) (by norm_num) (by fun_prop) (fun x => by
    refine (((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_id' x)).congr_deriv ?_
    ring)]
  norm_num

/-- Problem 7(i): integrable on `[0, 2]`, with integral `0`. -/
theorem problem7_i : Integrable f7i 0 2 ∧ integral f7i 0 2 = 0 := by
  have hid := integral_id (a := 0) (b := 1) one_pos
  have h1 := integral_congr_Ioo (f := f7i) one_pos hid.1
    ⟨1, fun x hx => by
      unfold f7i; split_ifs with h
      · rw [abs_le]; constructor <;> linarith [hx.1]
      · have : x = 1 := le_antisymm hx.2 (not_lt.mp h)
        subst this; norm_num⟩
    (fun z hz => by unfold f7i; rw [if_pos hz.2])
  have hc : Integrable (fun x : ℝ => x - 2) 1 2 := integrable_of_continuous (by fun_prop) (by norm_num)
  have heq : ∀ x ∈ Icc (1:ℝ) 2, (fun x : ℝ => x - 2) x = f7i x := fun x hx => by
    unfold f7i; rw [if_neg (not_lt.mpr hx.1)]
  have h2 := integrable_congr_Icc (by norm_num) heq hc
  have hv2 := (integral_congr_Icc (by norm_num) heq).2
  obtain ⟨hI, hv⟩ := split_at one_pos (by norm_num) h1.1 h2
  refine ⟨hI, ?_⟩
  rw [hv, h1.2, hid.2, ← hv2, integral_sub_two]
  norm_num

/-- Problem 7(ii): integrable on `[0, 2]`, with integral `0`. -/
theorem problem7_ii : Integrable f7ii 0 2 ∧ integral f7ii 0 2 = 0 := by
  have hid := integral_id (a := 0) (b := 1) one_pos
  have heq1 : ∀ x ∈ Icc (0:ℝ) 1, (fun x : ℝ => x) x = f7ii x := fun x hx => by
    unfold f7ii; rw [if_pos hx.2]
  have h1 := integrable_congr_Icc zero_le_one heq1 hid.1
  have hv1 := (integral_congr_Icc zero_le_one heq1).2
  have hc : Integrable (fun x : ℝ => x - 2) 1 2 := integrable_of_continuous (by fun_prop) (by norm_num)
  have h2 := integral_congr_Ioo (f := f7ii) (by norm_num) hc
    ⟨2, fun x hx => by
      unfold f7ii; split_ifs with h
      · have : x = 1 := le_antisymm h hx.1
        subst this; norm_num
      · rw [abs_le]; constructor <;> linarith [hx.1, hx.2]⟩
    (fun z hz => by unfold f7ii; rw [if_neg (not_le.mpr hz.1)])
  obtain ⟨hI, hv⟩ := split_at one_pos (by norm_num) h1 h2.1
  refine ⟨hI, ?_⟩
  rw [hv, ← hv1, hid.2, h2.2, integral_sub_two]
  norm_num

/-- Problem 7(iii): `x + [x]` is integrable on `[0, 2]`, with integral `3`. -/
theorem problem7_iii : Integrable f7iii 0 2 ∧ integral f7iii 0 2 = 3 := by
  have hbdd : ∀ c d : ℝ, 0 ≤ c → d ≤ 2 → BddOn f7iii c d := fun c d hc hd =>
    ⟨4, fun x hx => by
      unfold f7iii
      have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have h2 : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr (hc.trans hx.1)
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]⟩
  have hid := integral_id (a := 0) (b := 1) one_pos
  have h1 := integral_congr_Ioo (f := f7iii) one_pos hid.1 (hbdd 0 1 le_rfl (by norm_num))
    (fun z hz => by
      unfold f7iii
      rw [Int.floor_eq_zero_iff.mpr ⟨hz.1.le, hz.2⟩]; simp)
  have hc : Integrable (fun x : ℝ => x + 1) 1 2 := integrable_of_continuous (by fun_prop) (by norm_num)
  have h2 := integral_congr_Ioo (f := f7iii) (by norm_num) hc (hbdd 1 2 zero_le_one le_rfl)
    (fun z hz => by
      unfold f7iii
      rw [(Int.floor_eq_iff (z := 1)).mpr ⟨by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩]
      simp)
  obtain ⟨hI, hv⟩ := split_at one_pos (by norm_num) h1.1 h2.1
  refine ⟨hI, ?_⟩
  rw [hv, h1.2, hid.2, h2.2, integral_add_one]
  norm_num

/-- Problem 7(iv): not integrable on `[0, 2]` (on `[1, 2]` it is `0` at irrationals and
`≥ 1` at rationals). -/
theorem problem7_iv : ¬ Integrable f7iv 0 2 := by
  intro h
  have h12 := integrable_sub h zero_le_one (by norm_num) le_rfl
  refine not_integrable_of_gap (m := 0) (M := 1) (by norm_num) one_pos ?_ ?_ h12
  · intro x y hx hxy hy
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hxy
    refine ⟨r, ⟨h1.le, h2.le⟩, ?_⟩
    unfold f7iv; rw [if_neg]; rintro ⟨q, rfl⟩; exact hr ⟨q, rfl⟩
  · intro x y hx hxy hy
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
    refine ⟨q, ⟨h1.le, h2.le⟩, ?_⟩
    unfold f7iv; rw [if_pos ⟨q, rfl⟩]
    have hq0 : (0:ℝ) ≤ q := by linarith
    have : (0 : ℝ) ≤ (⌊(q : ℝ)⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hq0
    linarith

/-- Problem 7(v): not integrable on `[0, 2]`: the numbers `a + b√2` (a countable set,
containing the rationals) and the other numbers are both dense. -/
theorem problem7_v : ¬ Integrable f7v 0 2 := by
  have hS : (Set.range (fun p : ℚ × ℚ => (p.1 : ℝ) + p.2 * Real.sqrt 2)).Countable :=
    Set.countable_range _
  have hdense := hS.dense_compl ℝ
  refine not_integrable_of_gap (m := 0) (M := 1) (by norm_num) one_pos ?_ ?_
  · intro x y hx hxy hy
    obtain ⟨z, hz, hzI⟩ := hdense.exists_between hxy
    refine ⟨z, ⟨hzI.1.le, hzI.2.le⟩, ?_⟩
    unfold f7v; rw [if_neg]
    rintro ⟨p, q, rfl⟩
    exact hz ⟨(p, q), rfl⟩
  · intro x y hx hxy hy
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
    refine ⟨q, ⟨h1.le, h2.le⟩, ?_⟩
    unfold f7v; rw [if_pos ⟨q, 0, by simp⟩]

/-! ## Problem 8: areas -/

/-- Problem 8(i): `x²` and `x²/2 + 2` meet at `±2`, and the area between them is `16/3`. -/
theorem problem8_i :
    (∀ x : ℝ, x ^ 2 = x ^ 2 / 2 + 2 ↔ x = -2 ∨ x = 2) ∧
    (∀ x ∈ Icc (-2:ℝ) 2, x ^ 2 ≤ x ^ 2 / 2 + 2) ∧
    integral (fun x => (x ^ 2 / 2 + 2) - x ^ 2) (-2) 2 = 16 / 3 := by
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ?_, ?_⟩
  · have : (x + 2) * (x - 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rcases h with rfl | rfl <;> norm_num
  · nlinarith [hx.1, hx.2]
  · rw [ftc_mathlib (G := fun x => 2 * x - x ^ 3 / 6) (by norm_num) (by fun_prop) (fun x => by
      refine (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv ?_
      ring)]
    norm_num

/-- Problem 8(ii): between `x²` and `-x²` over `[-1, 1]` the area is `4/3`. -/
theorem problem8_ii :
    (∀ x ∈ Icc (-1:ℝ) 1, -x ^ 2 ≤ x ^ 2) ∧
    integral (fun x => x ^ 2 - (-x ^ 2)) (-1) 1 = 4 / 3 := by
  refine ⟨fun x _ => by nlinarith [sq_nonneg x], ?_⟩
  rw [ftc_mathlib (G := fun x => 2 * x ^ 3 / 3) (by norm_num) (by fun_prop) (fun x => by
    refine (((hasDerivAt_pow 3 x).const_mul 2).div_const 3).congr_deriv ?_
    ring)]
  norm_num

/-- Problem 8(iii): `x²` and `1 - x²` meet at `±1/√2`, and the area between them is
`2√2/3`. -/
theorem problem8_iii :
    (∀ x : ℝ, x ^ 2 = 1 - x ^ 2 ↔ x = -(Real.sqrt 2 / 2) ∨ x = Real.sqrt 2 / 2) ∧
    (∀ x ∈ Icc (-(Real.sqrt 2 / 2)) (Real.sqrt 2 / 2), x ^ 2 ≤ 1 - x ^ 2) ∧
    integral (fun x => (1 - x ^ 2) - x ^ 2) (-(Real.sqrt 2 / 2)) (Real.sqrt 2 / 2) =
      2 * Real.sqrt 2 / 3 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ?_, ?_⟩
  · have : (x + Real.sqrt 2 / 2) * (x - Real.sqrt 2 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rcases h with rfl | rfl <;> nlinarith
  · nlinarith [hx.1, hx.2]
  · rw [ftc_mathlib (G := fun x => x - 2 * x ^ 3 / 3) (by linarith) (by fun_prop) (fun x => by
      refine ((hasDerivAt_id' x).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).congr_deriv ?_
      ring)]
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs]
    ring_nf
    rw [h3]; ring

/-- Problem 8(iv): the region bounded by `x²`, `1 - x²` and `2` lies between
`max(x², 1 - x²)` and `2` for `|x| ≤ √2`; its area is `2√2`. -/
theorem problem8_iv :
    (∀ x : ℝ, x ^ 2 = 2 ↔ x = -Real.sqrt 2 ∨ x = Real.sqrt 2) ∧
    (∀ x ∈ Icc (-Real.sqrt 2) (Real.sqrt 2), max (x ^ 2) (1 - x ^ 2) ≤ 2) ∧
    integral (fun x => 2 - max (x ^ 2) (1 - x ^ 2)) (-Real.sqrt 2) (Real.sqrt 2) =
      2 * Real.sqrt 2 := by
  set s := Real.sqrt 2 with hsdef
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  have h3 : s ^ 3 = 2 * s := by rw [pow_succ, hs]
  set r := s / 2
  have hr0 : 0 < r := by positivity
  have hrs : r < s := by simp only [r]; linarith
  have hr2 : r ^ 2 = 1 / 2 := by simp only [r]; rw [div_pow, hs]; norm_num
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ?_, ?_⟩
  · have : (x + s) * (x - s) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  · rcases h with rfl | rfl <;> nlinarith
  · exact max_le (by nlinarith [hx.1, hx.2]) (by nlinarith [sq_nonneg x])
  · set h := fun x : ℝ => 2 - max (x ^ 2) (1 - x ^ 2)
    have hint : Integrable h (-s) s := integrable_of_continuous (by fun_prop) (by linarith)
    have e1 := Chapter14.add_sorted hint le_rfl (show -s ≤ -r by linarith) (show -r ≤ s by linarith)
      le_rfl
    have e2 := Chapter14.add_sorted hint (show -s ≤ -r by linarith) (show -r ≤ r by linarith)
      hrs.le le_rfl
    rw [← e1, ← e2]
    have hA : ∀ x ∈ Icc (-s) (-r), (fun x : ℝ => 2 - x ^ 2) x = h x := fun x hx => by
      have : r ^ 2 ≤ x ^ 2 := by nlinarith [mul_nonneg (by linarith [hx.2] : 0 ≤ -r - x) (by linarith [hx.2] : 0 ≤ r - x)]
      simp only [h]; rw [max_eq_left (by linarith)]
    have hB : ∀ x ∈ Icc (-r) r, (fun x : ℝ => 1 + x ^ 2) x = h x := fun x hx => by
      have : x ^ 2 ≤ r ^ 2 := by nlinarith [mul_nonneg (by linarith [hx.2] : 0 ≤ r - x) (by linarith [hx.1] : 0 ≤ r + x)]
      simp only [h]; rw [max_eq_right (by linarith)]; ring
    have hC : ∀ x ∈ Icc r s, (fun x : ℝ => 2 - x ^ 2) x = h x := fun x hx => by
      have : r ^ 2 ≤ x ^ 2 := by nlinarith [mul_nonneg (by linarith [hx.1] : 0 ≤ x - r) (by linarith [hx.1] : 0 ≤ x + r)]
      simp only [h]; rw [max_eq_left (by linarith)]
    rw [← (integral_congr_Icc (by linarith) hA).2, ← (integral_congr_Icc (by linarith) hB).2,
      ← (integral_congr_Icc (by linarith) hC).2]
    have hG1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * x - x ^ 3 / 3) (2 - x ^ 2) x := fun x => by
      refine (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv ?_
      ring
    have hG2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x + x ^ 3 / 3) (1 + x ^ 2) x := fun x => by
      refine ((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv ?_
      ring
    rw [ftc_mathlib (by linarith) (by fun_prop) hG1, ftc_mathlib (by linarith) (by fun_prop) hG2,
      ftc_mathlib (by linarith) (by fun_prop) hG1]
    simp only [r]
    ring_nf
    rw [h3]; ring

/-- Problem 8(v): `x²` and `x² - 2x + 4` meet only at `x = 2`; with the vertical axis they
bound a region of area `4`. -/
theorem problem8_v :
    (∀ x : ℝ, x ^ 2 = x ^ 2 - 2 * x + 4 ↔ x = 2) ∧
    (∀ x ∈ Icc (0:ℝ) 2, x ^ 2 ≤ x ^ 2 - 2 * x + 4) ∧
    integral (fun x => (x ^ 2 - 2 * x + 4) - x ^ 2) 0 2 = 4 := by
  refine ⟨fun x => ⟨fun h => by linarith, fun h => by subst h; norm_num⟩, fun x hx => by
    linarith [hx.2], ?_⟩
  rw [ftc_mathlib (G := fun x => 4 * x - x ^ 2) (by norm_num) (by fun_prop) (fun x => by
    refine (((hasDerivAt_id' x).const_mul 4).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
    ring)]
  norm_num

/-- Problem 8(vi): the area under `√x` over `[0, 2]` is `4√2/3`. -/
theorem problem8_vi : integral (fun x => Real.sqrt x) 0 2 = 4 * Real.sqrt 2 / 3 := by
  have hG : Continuous (fun x : ℝ => 2 / 3 * (x * Real.sqrt x)) := by fun_prop
  have hd : ∀ x ∈ Ioo (0:ℝ) 2, Chapter09.HasDerivAtPoint (fun x : ℝ => 2 / 3 * (x * Real.sqrt x)) x
      (Real.sqrt x) := by
    intro x hx
    apply Bridge.of_hasDerivAt
    have hx0 : x ≠ 0 := hx.1.ne'
    have := ((hasDerivAt_id' x).mul (Real.hasDerivAt_sqrt hx0)).const_mul (2 / 3)
    refine this.congr_deriv ?_
    have hsq := Real.sq_sqrt hx.1.le
    have hpos := Real.sqrt_pos.mpr hx.1
    field_simp
    linear_combination (-1:ℝ) * hsq
  rw [ftc_interior (by norm_num) (integrable_of_continuous (by fun_prop) (by norm_num))
    (Chapter07.contOn_of_cont hG _ _) hd]
  simp
  ring


/-! ## Problem 30: integrable functions have many points of continuity -/

section P30
variable {f : ℝ → ℝ} {a b : ℝ}

/-- If `U(f, P) - L(f, P) < ε (b - a)`, then `Mᵢ - mᵢ < ε` on some piece of `P`. -/
theorem osc_small_consec (hab : a < b) {P : Finset ℝ} (hP : IsPartition P a b) {ε : ℝ}
    (h : upperSum f P - lowerSum f P < ε * (b - a)) :
    ∃ x y, Consec P x y ∧ supOn f x y - infOn f x y < ε := by
  rw [gap_eq, ← chainSum_width hP] at h
  obtain ⟨x, y, hxy, hlt⟩ := chainSum_exists_lt P h
  refine ⟨x, y, hxy, ?_⟩
  have : 0 < y - x := sub_pos.mpr hxy.2.2.1
  by_contra hge
  push_neg at hge
  have := mul_le_mul_of_nonneg_right hge this.le
  linarith

/-- Problem 30(a): if `U(f, P) - L(f, P) < b - a`, then `Mᵢ - mᵢ < 1` for some `i`. -/
theorem problem30_a (hab : a < b) {P : Finset ℝ} (hP : IsPartition P a b)
    (h : upperSum f P - lowerSum f P < b - a) :
    ∃ x y, Consec P x y ∧ supOn f x y - infOn f x y < 1 :=
  osc_small_consec hab hP (by linarith)

/-- An integrable function varies by less than `ε` on some closed interval inside `(a, b)`. -/
theorem osc_small_inner (hab : a < b) (hf : Integrable f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ c d, a < c ∧ c < d ∧ d < b ∧ supOn f c d - infOn f c d < ε := by
  obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf (ε * (b - a)) (mul_pos hε (by linarith))
  obtain ⟨x, y, hxy, hosc⟩ := osc_small_consec hab hP hPε
  obtain ⟨hax, hyb⟩ := hxy.mem_Icc hP
  have hxy' := hxy.2.2.1
  refine ⟨(2 * x + y) / 3, (x + 2 * y) / 3, by linarith, by linarith, by linarith, ?_⟩
  have h1 := infOn_mono hf.1 hax (show x ≤ (2 * x + y) / 3 by linarith)
    (show (2 * x + y) / 3 ≤ (x + 2 * y) / 3 by linarith) (show (x + 2 * y) / 3 ≤ y by linarith) hyb
  have h2 := supOn_mono hf.1 hax (show x ≤ (2 * x + y) / 3 by linarith)
    (show (2 * x + y) / 3 ≤ (x + 2 * y) / 3 by linarith) (show (x + 2 * y) / 3 ≤ y by linarith) hyb
  linarith

/-- Problem 30(b): there are `a < a₁ < b₁ < b` with `sup - inf < 1` on `[a₁, b₁]`. -/
theorem problem30_b (hab : a < b) (hf : Integrable f a b) :
    ∃ a₁ b₁, a < a₁ ∧ a₁ < b₁ ∧ b₁ < b ∧ supOn f a₁ b₁ - infOn f a₁ b₁ < 1 :=
  osc_small_inner hab hf one_pos

/-- Problem 30(c): inside `[a₁, b₁]` there are `a₁ < a₂ < b₂ < b₁` with `sup - inf < 1/2`
on `[a₂, b₂]`. -/
theorem problem30_c (hf : Integrable f a b) {a₁ b₁ : ℝ} (h1 : a < a₁) (h2 : a₁ < b₁) (h3 : b₁ < b) :
    ∃ a₂ b₂, a₁ < a₂ ∧ a₂ < b₂ ∧ b₂ < b₁ ∧ supOn f a₂ b₂ - infOn f a₂ b₂ < 1 / 2 :=
  osc_small_inner h2 (integrable_sub hf h1.le h2 h3.le) (by norm_num)

/-- Problem 30(d): nested intervals `Iₙ = [aₙ, bₙ]` with `sup - inf < 1/(n+1)` on `Iₙ`, and a
point in all of them, at which `f` is continuous. -/
theorem problem30_d (hab : a < b) (hf : Integrable f a b) :
    ∃ A B : ℕ → ℝ, (∀ n, a < A n ∧ A n < A (n + 1) ∧ A (n + 1) < B (n + 1) ∧ B (n + 1) < B n ∧
        B n < b ∧ supOn f (A n) (B n) - infOn f (A n) (B n) < 1 / (n + 1)) ∧
      ∃ x, (∀ n, x ∈ Ioo (A n) (B n)) ∧ Chapter06.ContinuousAtPoint f x := by
  let S := {p : ℝ × ℝ // a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  have step : ∀ (n : ℕ) (p : S), ∃ q : S, p.1.1 < q.1.1 ∧ q.1.2 < p.1.2 ∧
      supOn f q.1.1 q.1.2 - infOn f q.1.1 q.1.2 < 1 / ((n : ℝ) + 1) := by
    intro n p
    obtain ⟨c, d, h1, h2, h3, h4⟩ := osc_small_inner p.2.2.1
      (integrable_sub hf p.2.1 p.2.2.1 p.2.2.2) (show (0:ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨⟨(c, d), p.2.1.trans h1.le, h2, h3.le.trans p.2.2.2⟩, h1, h3, h4⟩
  choose g hg using step
  let seq : ℕ → S := fun n => Nat.rec (g 0 ⟨(a, b), le_rfl, hab, le_rfl⟩) (fun k s => g (k + 1) s) n
  have hseq0 : seq 0 = g 0 ⟨(a, b), le_rfl, hab, le_rfl⟩ := rfl
  have hseqS : ∀ k, seq (k + 1) = g (k + 1) (seq k) := fun k => rfl
  set A := fun n => (seq n).1.1
  set B := fun n => (seq n).1.2
  have hAB : ∀ n, A n < B n := fun n => (seq n).2.2.1
  have hstep : ∀ n, A n < A (n + 1) ∧ B (n + 1) < B n := fun n => by
    simp only [A, B, hseqS]; exact ⟨(hg _ _).1, (hg _ _).2.1⟩
  have hosc : ∀ n, supOn f (A n) (B n) - infOn f (A n) (B n) < 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero => simp only [A, B, hseq0]; exact (hg _ _).2.2
    | succ k => simp only [A, B, hseqS]; exact_mod_cast (hg _ _).2.2
  have ha0 : a < A 0 := by simp only [A, hseq0]; exact (hg 0 ⟨(a, b), le_rfl, hab, le_rfl⟩).1
  have hb0 : B 0 < b := by simp only [B, hseq0]; exact (hg 0 ⟨(a, b), le_rfl, hab, le_rfl⟩).2.1
  have hAmono : StrictMono A := strictMono_nat_of_lt_succ fun n => (hstep n).1
  have hBanti : StrictAnti B := strictAnti_nat_of_succ_lt fun n => (hstep n).2
  have hAltB : ∀ m n, A m < B n := fun m n => by
    rcases le_total m n with h | h
    · exact (hAmono.monotone h).trans_lt (hAB n)
    · exact (hAB m).trans_le (hBanti.antitone h)
  have hbdd : BddAbove (range A) := ⟨B 0, by rintro _ ⟨m, rfl⟩; exact (hAltB m 0).le⟩
  set x := sSup (range A)
  have hxA : ∀ n, A n < x := fun n =>
    (hAmono (Nat.lt_succ_self n)).trans_le (le_csSup hbdd ⟨n + 1, rfl⟩)
  have hxB : ∀ n, x < B n := fun n =>
    (csSup_le (range_nonempty A) (by rintro _ ⟨m, rfl⟩; exact (hAltB m (n + 1)).le)).trans_lt
      (hstep n).2
  have haA : ∀ n, a < A n := fun n => ha0.trans_le (hAmono.monotone (Nat.zero_le n))
  have hBb : ∀ n, B n < b := fun n => (hBanti.antitone (Nat.zero_le n)).trans_lt hb0
  refine ⟨A, B, fun n => ⟨haA n, (hstep n).1, hAB (n + 1), (hstep n).2, hBb n, hosc n⟩,
    x, fun n => ⟨hxA n, hxB n⟩, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hn; linarith
  refine ⟨min (x - A n) (B n - x), lt_min (by linarith [hxA n]) (by linarith [hxB n]), fun y hy => ?_⟩
  have h1 : A n < y := by
    have := (abs_lt.mp (hy.trans_le (min_le_left _ _))).1; linarith
  have h2 : y < B n := by
    have := (abs_lt.mp (hy.trans_le (min_le_right _ _))).2; linarith
  have hbd := bddOn_mono hf.1 (haA n).le (hBb n).le
  have hyI : y ∈ Icc (A n) (B n) := ⟨h1.le, h2.le⟩
  have hxI : x ∈ Icc (A n) (B n) := ⟨(hxA n).le, (hxB n).le⟩
  have := le_supOn hbd le_rfl le_rfl hyI
  have := le_supOn hbd le_rfl le_rfl hxI
  have := infOn_le hbd le_rfl le_rfl hyI
  have := infOn_le hbd le_rfl le_rfl hxI
  have := hosc n
  rw [abs_lt]; constructor <;> linarith

/-- An integrable function is continuous at some point of `(a, b)`. -/
theorem exists_cont_point (hab : a < b) (hf : Integrable f a b) :
    ∃ x ∈ Ioo a b, Chapter06.ContinuousAtPoint f x := by
  obtain ⟨A, B, hAB, x, hx, hc⟩ := problem30_d hab hf
  exact ⟨x, ⟨(hAB 0).1.trans (hx 0).1, (hx 0).2.trans (hAB 0).2.2.2.2.1⟩, hc⟩

/-- Problem 30(e): an integrable function is continuous at infinitely many points of `[a, b]`. -/
theorem problem30_e (hab : a < b) (hf : Integrable f a b) :
    {x | x ∈ Icc a b ∧ Chapter06.ContinuousAtPoint f x}.Infinite := by
  intro hfin
  have hfin' : {x | x ∈ Ioo a b ∧ Chapter06.ContinuousAtPoint f x}.Finite :=
    hfin.subset fun x hx => ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
  obtain ⟨x₀, hx₀, hc₀⟩ := exists_cont_point hab hf
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfin' ⟨x₀, hx₀, hc₀⟩
  obtain ⟨y, hy, hcy⟩ := exists_cont_point hm.1.1 (integrable_sub hf le_rfl hm.1.1 hm.1.2.le)
  have := hmin y ⟨⟨hy.1, hy.2.trans hm.1.2⟩, hcy⟩
  simp only [id] at this
  linarith [hy.2]

end P30

/-! ## Problems 31(a), 31(c), 32(b) -/

/-- Problem 31(a): `f ≥ 0`, `f(0) > 0`, yet `∫₀¹ f = 0`. -/
theorem problem31_a :
    let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
    (∀ x, 0 ≤ f x) ∧ 0 < f 0 ∧ Integrable f 0 1 ∧ integral f 0 1 = 0 := by
  intro f
  have h0 := integral_const (a := 0) (b := 1) one_pos 0
  have h := integral_congr_Ioo (f := f) one_pos h0.1
    ⟨1, fun x _ => by simp only [f]; split_ifs <;> norm_num⟩
    (fun z hz => by simp only [f]; rw [if_neg hz.1.ne'])
  refine ⟨fun x => by simp only [f]; split_ifs <;> norm_num, by simp [f], h.1, ?_⟩
  rw [h.2, h0.2]; ring

/-- Problem 31(c): if `f` is integrable and `f(x) > 0` on `[a, b]`, then `∫ₐᵇ f > 0`. -/
theorem problem31_c {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hpos : ∀ x ∈ Icc a b, 0 < f x) : 0 < integral f a b := by
  obtain ⟨x₀, hx₀, hc⟩ := exists_cont_point hab hf
  exact problem31_b hab hf (fun x hx => (hpos x hx).le) ⟨hx₀.1.le, hx₀.2.le⟩ hc
    (hpos x₀ ⟨hx₀.1.le, hx₀.2.le⟩)

/-- A function continuous at an endpoint and vanishing inside `(a, b)` vanishes there too. -/
theorem zero_of_cont_zero_inside {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hc : c = a ∨ c = b)
    (hcont : Chapter06.ContinuousAtPoint f c) (h0 : ∀ x ∈ Ioo a b, f x = 0) : f c = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, h⟩ := hcont |f c| (abs_pos.mpr hne)
  set e := min δ (b - a) / 2
  have he : 0 < e := by have : 0 < min δ (b - a) := lt_min hδ (by linarith); positivity
  have he1 : e < δ := by
    have := min_le_left δ (b - a); simp only [e]; linarith
  have he2 : e < b - a := by
    have := min_le_right δ (b - a); simp only [e]; linarith
  rcases hc with rfl | rfl
  · have := h (c + e) (by rw [add_sub_cancel_left, abs_of_pos he]; exact he1)
    rw [h0 (c + e) ⟨by linarith, by linarith⟩, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  · have := h (c - e) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos he]; exact he1)
    rw [h0 (c - e) ⟨by linarith, by linarith⟩, zero_sub, abs_neg] at this
    exact lt_irrefl _ this

/-- Problem 32(b): if `f` is continuous on `[a, b]` and `∫ₐᵇ fg = 0` for all continuous `g`
with `g(a) = g(b) = 0`, then `f = 0` on `[a, b]`. -/
theorem problem32_b {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (h : ∀ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b → g a = 0 → g b = 0 →
      integral (fun x => f x * g x) a b = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  set g := fun x => (x - a) * (b - x) * f x
  have hpoly : ∀ x, Chapter06.ContinuousAtPoint (fun x => (x - a) * (b - x)) x := fun x =>
    Bridge.of_continuousAt (by fun_prop)
  have hg : Chapter07.ContinuousOnIcc g a b := fun x hx => Chapter06.theorem1_mul (hpoly x) (hc x hx)
  have hfg : Chapter07.ContinuousOnIcc (fun x => f x * g x) a b := fun x hx =>
    Chapter06.theorem1_mul (hc x hx) (hg x hx)
  have hI := h g hg (by simp [g]) (by simp [g])
  have hz := integral_eq_zero_of_cont hab hfg (fun x hx => by
    have : 0 ≤ (x - a) * (b - x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    simp only [g]; nlinarith [mul_self_nonneg (f x)]) hI
  have hin : ∀ x ∈ Ioo a b, f x = 0 := by
    intro x hx
    have := hz x ⟨hx.1.le, hx.2.le⟩
    simp only [g] at this
    have hp : 0 < (x - a) * (b - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    have : (x - a) * (b - x) * (f x * f x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact mul_self_eq_zero.mp h1
  intro x hx
  rcases hx.1.lt_or_eq with h1 | h1
  · rcases hx.2.lt_or_eq with h2 | h2
    · exact hin x ⟨h1, h2⟩
    · exact zero_of_cont_zero_inside hab (Or.inr h2) (hc x hx) hin
  · exact zero_of_cont_zero_inside hab (Or.inl h1.symm) (hc x hx) hin

/-! ## Problem 11(b), (c), (d) -/

section P11
variable {f : ℝ → ℝ} {a b : ℝ}

theorem chainSum_nonneg_zero {φ : ℝ → ℝ → ℝ} : ∀ l : List ℝ,
    (∀ x y, [x, y] <:+: l → 0 ≤ φ x y) → chainSum φ l = 0 → ∀ x y, [x, y] <:+: l → φ x y = 0 := by
  intro l
  induction l with
  | nil => intro _ _ x y h; simp at h
  | cons x t ih =>
    intro hnn h0 u v huv
    cases t with
    | nil => exact absurd huv.length_le (by simp)
    | cons y r =>
      simp only [chainSum_cons_cons] at h0
      have h1 := hnn x y (List.prefix_append [x, y] r).isInfix
      have h2 : 0 ≤ chainSum φ (y :: r) := by
        have := chainSum_le_infix (φ := fun _ _ => 0) (y :: r)
          (fun p q hpq => hnn p q (List.infix_cons hpq))
        have e : chainSum (fun _ _ => (0:ℝ)) (y :: r) = 0 := by
          have := chainSum_mul 0 (fun _ _ => (0:ℝ)) (y :: r); simpa using this
        linarith
      have hxy : φ x y = 0 := by linarith
      have hrest : chainSum φ (y :: r) = 0 := by linarith
      rcases List.infix_cons_iff.mp huv with h | h
      · rw [List.cons_prefix_cons, List.cons_prefix_cons] at h
        obtain ⟨rfl, rfl, _⟩ := h
        exact hxy
      · exact ih (fun p q hpq => hnn p q (List.infix_cons hpq)) hrest u v h

end P11


section P11
variable {f : ℝ → ℝ} {a b : ℝ}

theorem sums_pair (hab : a < b) :
    lowerSum f {a, b} = infOn f a b * (b - a) ∧ upperSum f {a, b} = supOn f a b * (b - a) := by
  have e : pts {a, b} = [a, b] := pts_eq_of (by simp [hab]) (by simp [hab.ne]; rfl)
  unfold lowerSum upperSum; rw [e]; simp

theorem lower_ge {u v m : ℝ} (hm : ∀ x ∈ Icc u v, m ≤ f x) {P : Finset ℝ} (hP : IsPartition P u v) :
    m * (v - u) ≤ lowerSum f P := by
  unfold lowerSum
  rw [← chainSum_width hP]
  exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
    (le_infOn hxy.le fun z hz => hm z ⟨hx.trans hz.1, hz.2.trans hy⟩) (by linarith))
    _ (pts_pairwise P) (pts_sub hP)

theorem chain_const : ∀ (t : List ℝ) (h : ℝ), (h :: t).Pairwise (· < ·) →
    (∀ x y, [x, y] <:+: h :: t → ∀ z ∈ Icc x y, f z = f x) →
    ∀ z, h ≤ z → (∃ w ∈ h :: t, z ≤ w) → f z = f h := by
  intro t
  induction t with
  | nil =>
    intro h _ _ z hz ⟨w, hw, hzw⟩
    have : w = h := by simpa using hw
    subst this
    rw [le_antisymm hzw hz]
  | cons y r ih =>
    intro h hl hc z hz ⟨w, hw, hzw⟩
    have hhy : h < y := List.rel_of_pairwise_cons hl (by simp)
    have hfirst := hc h y (List.prefix_append [h, y] r).isInfix
    by_cases hzy : z ≤ y
    · exact hfirst z ⟨hz, hzy⟩
    · push_neg at hzy
      have hw' : w ∈ y :: r := by
        rcases List.mem_cons.mp hw with e | e
        · subst e; linarith
        · exact e
      rw [ih y hl.of_cons (fun x y' hxy => hc x y' (List.infix_cons hxy)) z hzy.le ⟨w, hw', hzw⟩,
        hfirst y ⟨hhy.le, le_rfl⟩]

/-- If `U(f, P) = L(f, P)` for one partition, then `f` is constant on `[a, b]`. -/
theorem const_of_gap_zero (hab : a < b) (hf : BddOn f a b) {P : Finset ℝ} (hP : IsPartition P a b)
    (h : upperSum f P = lowerSum f P) : ∀ z ∈ Icc a b, f z = f a := by
  have h0 : chainSum (fun x y => (supOn f x y - infOn f x y) * (y - x)) (pts P) = 0 := by
    rw [← gap_eq]; linarith
  have hnn : ∀ x y, [x, y] <:+: pts P → 0 ≤ (supOn f x y - infOn f x y) * (y - x) := by
    intro x y hxy
    obtain ⟨hx, hy, hlt, _⟩ := infix_props (pts_pairwise P) hxy
    have := infOn_le_supOn hf (pts_sub hP x hx).1 hlt.le (pts_sub hP y hy).2
    exact mul_nonneg (by linarith) (by linarith)
  have hzero := chainSum_nonneg_zero _ hnn h0
  have hconst : ∀ x y, [x, y] <:+: pts P → ∀ z ∈ Icc x y, f z = f x := by
    intro x y hxy z hz
    obtain ⟨hx, hy, hlt, _⟩ := infix_props (pts_pairwise P) hxy
    have hax := (pts_sub hP x hx).1
    have hyb := (pts_sub hP y hy).2
    have e := hzero x y hxy
    have hosc : supOn f x y - infOn f x y = 0 := by
      rcases mul_eq_zero.mp e with h1 | h1
      · exact h1
      · linarith
    have h1 := infOn_le hf hax hyb hz
    have h2 := le_supOn hf hax hyb hz
    have h3 := infOn_le hf hax hyb ⟨le_rfl, hlt.le⟩
    have h4 := le_supOn hf hax hyb ⟨le_rfl, hlt.le⟩
    linarith
  obtain ⟨t, ht, hb, _⟩ := pts_eq_cons hP hab
  have hpw := pts_pairwise P
  rw [ht] at hpw hconst
  intro z hz
  exact chain_const t a hpw hconst z hz.1 ⟨b, List.mem_cons_of_mem _ hb, hz.2⟩

/-- Problem 11(b): some upper sum equals some lower sum only for functions constant on
`[a, b]`. -/
theorem problem11_b (hab : a < b) (hf : BddOn f a b) :
    (∃ P Q, IsPartition P a b ∧ IsPartition Q a b ∧ upperSum f P = lowerSum f Q) ↔
      ∃ c, ∀ x ∈ Icc a b, f x = c := by
  constructor
  · rintro ⟨P, Q, hP, hQ, hPQ⟩
    have hR := isPartition_union hP hQ
    have r1 := lemma_refine hf hP hR Finset.subset_union_left
    have r2 := lemma_refine hf hQ hR Finset.subset_union_right
    have := lower_le_upper hf hR
    exact ⟨f a, const_of_gap_zero hab hf hR (by linarith)⟩
  · intro h
    have h' := (problem11_a hab hf).mpr h
    exact ⟨{a, b}, {a, b}, isPartition_pair hab.le, isPartition_pair hab.le,
      (h' _ _ (isPartition_pair hab.le) (isPartition_pair hab.le)).symm⟩

/-- For a constant function all lower sums are equal. -/
theorem lowers_eq_of_const (hab : a < b) (hf : BddOn f a b) (h : ∃ c, ∀ x ∈ Icc a b, f x = c) :
    ∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q := by
  intro P Q hP hQ
  have h' := (problem11_a hab hf).mpr h
  rw [h' P {a, b} hP (isPartition_pair hab.le), h' Q {a, b} hQ (isPartition_pair hab.le)]

/-- If all lower sums are equal, then the integral from below is `m (b - a)`, with
`m = inf f`. -/
theorem lowers_eq_sSup (hab : a < b) (hf : BddOn f a b)
    (h : ∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) :
    sSup (lowerSums f a b) = infOn f a b * (b - a) := by
  have hpair := isPartition_pair hab.le
  rw [← (sums_pair (f := f) hab).1]
  apply le_antisymm
  · exact csSup_le (lowerSums_nonempty hab.le) (by rintro _ ⟨P, hP, rfl⟩; rw [h P {a, b} hP hpair])
  · exact le_csSup (lowerSums_bdd hf hab.le) ⟨_, hpair, rfl⟩

/-- Problem 11(c): a continuous function all of whose lower sums are equal is constant
(and conversely). -/
theorem problem11_c (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b) :
    (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) ↔
      ∃ c, ∀ x ∈ Icc a b, f x = c := by
  have hbdd := bddOn_of_cont hab.le hc
  constructor
  · intro h
    obtain ⟨y₀, hy₀, hmin⟩ := Chapter07.theorem7 hab.le hc
    have hinf : infOn f a b = f y₀ :=
      IsLeast.csInf_eq ⟨⟨y₀, hy₀, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
    have hI : integral f a b = f y₀ * (b - a) := by
      rw [integral_of_lt hab, lowers_eq_sSup hab hbdd h, hinf]
    have hint := theorem3 hab hc
    have hk := integral_const hab (f y₀)
    have hsub := integral_sub_fun hab hint hk.1
    rw [hI, hk.2, sub_self] at hsub
    have hcs : Chapter07.ContinuousOnIcc (fun x => f x - f y₀) a b :=
      Chapter07.sub_continuousOnIcc hc (Chapter07.contOn_of_cont continuous_const a b)
    have := integral_eq_zero_of_cont hab hcs (fun x hx => by linarith [hmin x hx]) hsub
    exact ⟨f y₀, fun x hx => by linarith [this x hx]⟩
  · exact lowers_eq_of_const hab hbdd

/-- If all lower sums are equal, `inf f` over each subinterval is `inf f` over `[a, b]`. -/
theorem inf_sub_eq (hab : a < b) (hf : BddOn f a b)
    (h : ∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) :
    ∀ x y, a ≤ x → x < y → y ≤ b → infOn f x y = infOn f a b := by
  intro x y hx hxy hy
  have hm : ∀ z ∈ Icc a b, infOn f a b ≤ f z := fun z hz => infOn_le hf le_rfl le_rfl hz
  have hge : infOn f a b ≤ infOn f x y := infOn_mono hf le_rfl hx hxy.le hy le_rfl
  have p1 := isPartition_pair hx
  have p2 := isPartition_pair hxy.le
  have p3 := isPartition_pair hy
  obtain ⟨p23, l23, _⟩ := Chapter14.sums_union (f := f) p2 p3
  obtain ⟨p123, l123, _⟩ := Chapter14.sums_union (f := f) p1 p23
  have e := h _ {a, b} p123 (isPartition_pair hab.le)
  rw [l123, l23, (sums_pair hab).1, (sums_pair hxy).1] at e
  have b1 := lower_ge (f := f) (fun z hz => hm z ⟨hz.1, hz.2.trans (hxy.le.trans hy)⟩) p1
  have b3 := lower_ge (f := f) (fun z hz => hm z ⟨hx.trans (hxy.le.trans hz.1), hz.2⟩) p3
  by_contra hne
  have hlt : infOn f a b < infOn f x y := lt_of_le_of_ne hge (Ne.symm hne)
  have : infOn f a b * (y - x) < infOn f x y * (y - x) := mul_lt_mul_of_pos_right hlt (by linarith)
  nlinarith

/-- If `inf f` over every subinterval is `m`, then `f = m` at each point of continuity. -/
theorem eq_inf_of_cont {m : ℝ} (hf : BddOn f a b) (hsub : ∀ x y, a ≤ x → x < y → y ≤ b → infOn f x y = m)
    {z : ℝ} (hz : z ∈ Ioo a b) (hc : Chapter06.ContinuousAtPoint f z) : f z = m := by
  have hle : m ≤ f z := by
    rw [← hsub a b le_rfl (hz.1.trans hz.2) le_rfl]
    exact infOn_le hf le_rfl le_rfl ⟨hz.1.le, hz.2.le⟩
  by_contra hne
  have hlt : m < f z := lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨δ, hδ, hδc⟩ := hc ((f z - m) / 2) (by linarith)
  set δ' := min (δ / 2) (min ((z - a) / 2) ((b - z) / 2))
  have hδ' : 0 < δ' := lt_min (by linarith) (lt_min (by linarith [hz.1]) (by linarith [hz.2]))
  have h1 : δ' ≤ δ / 2 := min_le_left _ _
  have h2 : δ' ≤ (z - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ' ≤ (b - z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hbig : (f z + m) / 2 ≤ infOn f (z - δ') (z + δ') := by
    apply le_infOn (by linarith)
    intro w hw
    have hw' : |w - z| < δ :=
      lt_of_le_of_lt (abs_le.mpr (show -δ' ≤ w - z ∧ w - z ≤ δ' from
        ⟨by linarith [hw.1], by linarith [hw.2]⟩)) (by linarith)
    have := hδc w hw'
    rw [abs_lt] at this
    linarith
  rw [hsub (z - δ') (z + δ') (by linarith) (by linarith) (by linarith)] at hbig
  linarith

/-- If `f = m` on a dense subset of `[a, b]` and `m ≤ f`, all lower sums are `m (b - a)`. -/
theorem lowers_of_dense {m : ℝ} (hf : BddOn f a b) (hm : ∀ x ∈ Icc a b, m ≤ f x)
    (hd : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ z ∈ Icc x y, f z = m) :
    ∀ P, IsPartition P a b → lowerSum f P = m * (b - a) := by
  intro P hP
  unfold lowerSum
  rw [← chainSum_width hP]
  refine chainSum_congr_on (fun x y hx hxy hy => ?_) _ (pts_pairwise P) (pts_sub hP)
  obtain ⟨z, hz, hfz⟩ := hd x y hx hxy hy
  congr 1
  apply le_antisymm
  · rw [← hfz]; exact infOn_le hf hx hy hz
  · exact le_infOn hxy.le fun w hw => hm w ⟨hx.trans hw.1, hw.2.trans hy⟩

/-- Problem 11(d): an integrable `f` has all lower sums equal exactly when it takes its
infimum `m = inf {f(x) : a ≤ x ≤ b}` on a dense subset of `[a, b]` (e.g. the function
`f(p/q) = 1/q`, `f = 0` at irrationals). -/
theorem problem11_d (hab : a < b) (hf : Integrable f a b) :
    (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) ↔
      ∀ x y, a ≤ x → x < y → y ≤ b → ∃ z ∈ Icc x y, f z = infOn f a b := by
  have hm : ∀ z ∈ Icc a b, infOn f a b ≤ f z := fun z hz => infOn_le hf.1 le_rfl le_rfl hz
  constructor
  · intro h x y hx hxy hy
    have hsub := inf_sub_eq hab hf.1 h
    obtain ⟨z, hz, hc⟩ := exists_cont_point hxy (integrable_sub hf hx hxy hy)
    exact ⟨z, ⟨hz.1.le, hz.2.le⟩, eq_inf_of_cont hf.1 hsub
      ⟨lt_of_le_of_lt hx hz.1, lt_of_lt_of_le hz.2 hy⟩ hc⟩
  · intro hd P Q hP hQ
    rw [lowers_of_dense hf.1 hm hd P hP, lowers_of_dense hf.1 hm hd Q hQ]

/-- Problem 11(d), second form: equivalently, `f(x) = m` at every point `x ∈ (a, b)` where
`f` is continuous (these points are dense, by Problem 30). -/
theorem problem11_d' (hab : a < b) (hf : Integrable f a b) :
    (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = lowerSum f Q) ↔
      ∀ x ∈ Ioo a b, Chapter06.ContinuousAtPoint f x → f x = infOn f a b := by
  constructor
  · intro h x hx hc
    exact eq_inf_of_cont hf.1 (inf_sub_eq hab hf.1 h) hx hc
  · intro hcont
    refine (problem11_d hab hf).mpr fun x y hx hxy hy => ?_
    obtain ⟨z, hz, hc⟩ := exists_cont_point hxy (integrable_sub hf hx hxy hy)
    exact ⟨z, ⟨hz.1.le, hz.2.le⟩, hcont z ⟨lt_of_le_of_lt hx hz.1, lt_of_lt_of_le hz.2 hy⟩ hc⟩

end P11


/-! ## Problem 17: the area of an ellipse -/

/-- Problem 17: the unit disc has area `2∫₋₁¹ √(1 - x²) = π`, and (by Problem 16) the ellipse
`x²/a² + y²/b² ≤ 1`, which lies between `y = ±b√(1 - x²/a²)`, has area `πab`. -/
theorem problem17 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    integral (fun x => 2 * Real.sqrt (1 - x ^ 2)) (-1) 1 = Real.pi ∧
    integral (fun x => 2 * b * Real.sqrt (1 - x ^ 2 / a ^ 2)) (-a) a = Real.pi * a * b := by
  have hsc : Integrable (fun x => Real.sqrt (1 - x ^ 2)) (-1) 1 :=
    integrable_of_continuous (by fun_prop) (by norm_num)
  have hcirc : integral (fun x => 2 * Real.sqrt (1 - x ^ 2)) (-1) 1 = Real.pi := by
    rw [(theorem6 (by norm_num) hsc 2).2, integral_semicircle]; ring
  refine ⟨hcirc, ?_⟩
  have h16 := problem16 (f := fun x => 2 * b * Real.sqrt (1 - x ^ 2 / a ^ 2)) (c := a) ha
    (show (-1:ℝ) < 1 by norm_num) (integrable_of_continuous (by fun_prop) (by norm_num))
  have e : (fun t => (fun x => 2 * b * Real.sqrt (1 - x ^ 2 / a ^ 2)) (a * t)) =
      fun t => b * (2 * Real.sqrt (1 - t ^ 2)) := by
    funext t
    simp only
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]; ring
  rw [e, mul_neg, mul_one] at h16
  rw [h16, (theorem6 (by norm_num) (integrable_of_continuous (by fun_prop) (by norm_num)) b).2, hcirc]
  ring

/-! ## Problem 18: Cavalieri's computation of `∫ xⁿ` -/

/-- The integral of a finite sum. -/
theorem integral_finset_sum {a b : ℝ} (hab : a < b) (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k ∈ s, Integrable (g k) a b) :
    Integrable (fun x => ∑ k ∈ s, g k x) a b ∧
      integral (fun x => ∑ k ∈ s, g k x) a b = ∑ k ∈ s, integral (g k) a b := by
  induction s using Finset.induction_on with
  | empty =>
    have := integral_const hab 0
    simp only [Finset.sum_empty]
    exact ⟨this.1, by rw [this.2]; ring⟩
  | insert k s hk ih =>
    have ih' := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have h := theorem5 hab (hg k (Finset.mem_insert_self k s)) ih'.1
    simp only [Finset.sum_insert hk]
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

/-- Problem 18(a): with `cₙ = ∫₀¹ xⁿ dx`, `∫₀ᵃ xⁿ dx = cₙ aⁿ⁺¹`. -/
theorem problem18_a (n : ℕ) {a : ℝ} (ha : 0 < a) :
    integral (fun x => x ^ n) 0 a = integral (fun x => x ^ n) 0 1 * a ^ (n + 1) := by
  have h16 := problem16 (f := fun x => x ^ n) (c := a) ha zero_lt_one
    (integrable_of_continuous (by fun_prop) zero_lt_one)
  have e : (fun t => (fun x : ℝ => x ^ n) (a * t)) = fun t => a ^ n * t ^ n := by
    funext t; simp only; rw [mul_pow]
  rw [e, mul_zero, mul_one, (theorem6 zero_lt_one (integrable_of_continuous (by fun_prop) zero_lt_one)
    (a ^ n)).2] at h16
  rw [h16]; ring

/-- Problem 18(b): `∫₀²ᵃ xⁿ = ∫₋ₐᵃ (x + a)ⁿ` (Problem 14), and hence
`2ⁿ⁺¹ cₙ aⁿ⁺¹ = 2 aⁿ⁺¹ ∑_{k even} (n choose k) c_k`. -/
theorem problem18_b (n : ℕ) {a : ℝ} (ha : 0 < a) :
    integral (fun x => x ^ n) 0 (2 * a) = integral (fun x => (x + a) ^ n) (-a) a ∧
    2 ^ (n + 1) * integral (fun x => x ^ n) 0 1 * a ^ (n + 1) =
      2 * a ^ (n + 1) * ∑ k ∈ (Finset.range (n + 1)).filter Even,
        (n.choose k : ℝ) * integral (fun x => x ^ k) 0 1 := by
  have hna : -a < a := by linarith
  have h14 := problem14 (f := fun x => (x + a) ^ n) (c := a) hna
    (integrable_of_continuous (by fun_prop) hna)
  have e14 : (fun x => (fun x : ℝ => (x + a) ^ n) (x - a)) = fun x => x ^ n := by
    funext x; simp
  rw [e14, neg_add_cancel, show a + a = 2 * a by ring] at h14
  refine ⟨h14.symm, ?_⟩
  have hc : ∀ k : ℕ, integral (fun x => x ^ k) 0 1 = 1 / (k + 1) := fun k => by
    rw [(integral_pow k le_rfl one_pos).2]; simp
  -- the left side
  have hL : 2 ^ (n + 1) * integral (fun x => x ^ n) 0 1 * a ^ (n + 1) =
      integral (fun x => x ^ n) 0 (2 * a) := by
    rw [problem18_a n (by linarith : (0:ℝ) < 2 * a), mul_pow]; ring
  rw [hL, ← h14]
  -- expand `(x + a)ⁿ`
  have hexp : (fun x : ℝ => (x + a) ^ n) = fun x => ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * a ^ (n - k)) * x ^ k := by
    funext x; rw [add_pow]; refine Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ k ∈ Finset.range (n + 1),
      Integrable (fun x : ℝ => ((n.choose k : ℝ) * a ^ (n - k)) * x ^ k) (-a) a :=
    fun k _ => integrable_of_continuous (by fun_prop) hna
  rw [hexp, (integral_finset_sum hna _ _ hint).2, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [(theorem6 hna (integrable_of_continuous (by fun_prop) hna) _).2, Chapter14.integral_pow k hna,
    hc k]
  have hpow : a ^ (n - k) * a ^ (k + 1) = a ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  split_ifs with hev
  · rw [Odd.neg_pow hev.add_one]
    field_simp
    rw [← hpow]; ring
  · rw [Even.neg_pow (Nat.not_even_iff_odd.mp hev).add_one]
    ring

/-- Problem 18(c): `cₙ = 1/(n + 1)`. -/
theorem problem18_c (n : ℕ) : integral (fun x => x ^ n) 0 1 = 1 / (n + 1) := by
  rw [(integral_pow n le_rfl one_pos).2]; simp

/-! ## Problem 19 -/

/-- Problem 19: a bounded function continuous at every point of `[a, b]` except one point
`x₀ ∈ (a, b)` is integrable on `[a, b]`. -/
theorem problem19 {f : ℝ → ℝ} {a b x₀ : ℝ} (hbdd : BddOn f a b) (hx₀ : x₀ ∈ Ioo a b)
    (hc : ∀ x ∈ Icc a b, x ≠ x₀ → Chapter06.ContinuousAtPoint f x) : Integrable f a b := by
  obtain ⟨M, hM⟩ := hbdd
  have h1 : Integrable f a x₀ := by
    refine integrable_of_shrink hx₀.1 (fun x hx => hM x ⟨hx.1, hx.2.trans hx₀.2.le⟩) fun ε hε => ?_
    set e := min (ε / 2) ((x₀ - a) / 2)
    have he : 0 < e := lt_min (by linarith) (by linarith [hx₀.1])
    have he1 : e ≤ ε / 2 := min_le_left _ _
    have he2 : e ≤ (x₀ - a) / 2 := min_le_right _ _
    refine ⟨a, x₀ - e, le_rfl, by linarith, by linarith, by linarith, theorem3 (by linarith) ?_⟩
    intro x hx
    exact hc x ⟨hx.1, hx.2.trans (by linarith [hx₀.2])⟩ (by linarith [hx.2])
  have h2 : Integrable f x₀ b := by
    refine integrable_of_shrink hx₀.2 (fun x hx => hM x ⟨hx₀.1.le.trans hx.1, hx.2⟩) fun ε hε => ?_
    set e := min (ε / 2) ((b - x₀) / 2)
    have he : 0 < e := lt_min (by linarith) (by linarith [hx₀.2])
    have he1 : e ≤ ε / 2 := min_le_left _ _
    have he2 : e ≤ (b - x₀) / 2 := min_le_right _ _
    refine ⟨x₀ + e, b, by linarith, by linarith, le_rfl, by linarith, theorem3 (by linarith) ?_⟩
    intro x hx
    exact hc x ⟨(by linarith [hx₀.1] : a ≤ x₀ + e).trans hx.1, hx.2⟩ (by linarith [hx.1])
  exact theorem4_combine hx₀.1 hx₀.2 h1 h2

/-! ## Problem 20(d) -/

/-- `f(x) = 1/[1/x]`: equal to `1/n` on `(1/(n+1), 1/n]`, and `f(0) = 0`. -/
noncomputable def f20d (x : ℝ) : ℝ := 1 / (⌊1 / x⌋ : ℝ)

/-- Problem 20(d): a nondecreasing function on `[0, 1]` which is discontinuous at infinitely
many points (at every `1/n`, `n ≥ 2`). -/
theorem problem20_d : MonotoneOn f20d (Icc 0 1) ∧
    {x | x ∈ Icc (0:ℝ) 1 ∧ ¬ Chapter06.ContinuousAtPoint f20d x}.Infinite := by
  constructor
  · intro x hx y hy hxy
    unfold f20d
    rcases hx.1.lt_or_eq with hx0 | hx0
    · have hy0 : 0 < y := hx0.trans_le hxy
      have h1 : (1:ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy0]; linarith [hy.2]
      have hfy : (1:ℤ) ≤ ⌊1 / y⌋ := Int.le_floor.mpr (by simpa using h1)
      have hmono : ⌊1 / y⌋ ≤ ⌊1 / x⌋ := Int.floor_mono (one_div_le_one_div_of_le hx0 hxy)
      apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : (0:ℤ) < ⌊1 / y⌋))
      exact_mod_cast hmono
    · subst hx0
      simp only [div_zero, Int.floor_zero, Int.cast_zero]
      have : (0:ℝ) ≤ ⌊1 / y⌋ := by
        exact_mod_cast Int.floor_nonneg.mpr (by have := hy.1; positivity)
      positivity
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 1 / ((n : ℝ) + 2)) ?_ ?_
    · intro m n h
      simp only at h
      have : (m : ℝ) + 2 = n + 2 := by
        have h' := congrArg (fun t => 1 / t) h
        simpa using h'
      exact_mod_cast (by linarith : (m : ℝ) = n)
    · intro n
      have hk : (0:ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨⟨by positivity, by rw [div_le_one hk]; linarith⟩, ?_⟩
      intro hcont
      have hval : f20d (1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2) := by
        unfold f20d
        rw [one_div_one_div, show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
          Int.floor_natCast]
        push_cast; ring
      have hright : ∀ y, 1 / ((n : ℝ) + 2) < y → y ≤ 1 / ((n : ℝ) + 1) →
          f20d y = 1 / ((n : ℝ) + 1) := by
        intro y h1 h2
        have hy0 : 0 < y := lt_trans (by positivity) h1
        unfold f20d
        have hfl : ⌊1 / y⌋ = (n + 1 : ℤ) := by
          rw [Int.floor_eq_iff]
          constructor
          · push_cast
            rw [le_div_iff₀ hy0]
            rw [le_div_iff₀ (by positivity)] at h2
            linarith
          · push_cast
            rw [div_lt_iff₀ hy0]
            rw [div_lt_iff₀ (by positivity)] at h1
            linarith
        rw [hfl]; push_cast; ring
      set ε := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
      have hε : 0 < ε := by
        simp only [ε]
        rw [sub_pos]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      obtain ⟨δ, hδ, h⟩ := hcont ε hε
      set y := 1 / ((n : ℝ) + 2) + min (δ / 2) (ε / 2)
      have hm : 0 < min (δ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      have hm1 : min (δ / 2) (ε / 2) ≤ δ / 2 := min_le_left _ _
      have hm2 : min (δ / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
      have hy := h y (by
        simp only [y]; rw [add_sub_cancel_left, abs_of_pos hm]; linarith)
      rw [hright y (by simp only [y]; linarith) (by simp only [y, ε] at hm2 ⊢; linarith), hval,
        abs_of_pos hε] at hy
      exact lt_irrefl _ hy


/-! ## Problem 7(vi) (placed here because it uses Problem 20) -/

/-- On `(1/(k+1), 1/k]` (`k ≥ 1`), `[1/y] = k`, so `f(y) = 1/k`. -/
theorem f7vi_piece {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (h1 : 1 / ((k : ℝ) + 1) < y) (h2 : y ≤ 1 / k) :
    f7vi y = 1 / k := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hy0 : 0 < y := lt_trans (by positivity) h1
  have hy1 : y ≤ 1 := h2.trans (by rw [div_le_one hk0]; exact_mod_cast hk)
  unfold f7vi
  rw [if_pos ⟨hy0, hy1⟩]
  have hfl : ⌊1 / y⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      rw [le_div_iff₀ hy0]
      rw [le_div_iff₀ hk0] at h2
      linarith
    · push_cast
      rw [div_lt_iff₀ hy0]
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
  rw [hfl]; push_cast; ring

theorem f7vi_bounds (x : ℝ) : 0 ≤ f7vi x ∧ f7vi x ≤ 1 := by
  unfold f7vi
  split_ifs with h
  · have h1 : (1:ℝ) ≤ 1 / x := by rw [le_div_iff₀ h.1]; linarith [h.2]
    have hfy : (1:ℤ) ≤ ⌊1 / x⌋ := Int.le_floor.mpr (by simpa using h1)
    have hfy' : (1:ℝ) ≤ (⌊1 / x⌋ : ℝ) := by exact_mod_cast hfy
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hfy'⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem f7vi_mono : MonotoneOn f7vi (Icc 0 1) := by
  refine problem20_d.1.congr (fun x hx => ?_)
  unfold f7vi f20d
  rcases hx.1.lt_or_eq with h0 | h0
  · rw [if_pos ⟨h0, hx.2⟩]
  · subst h0; simp

/-- Problem 7(vi): `f(x) = 1/[1/x]` on `(0, 1]` (and `0` elsewhere) is integrable on `[0, 2]`:
it is nondecreasing on `[0, 1]` (Problem 20) and `0` on `(1, 2]`.  Its integral is
`∑_{n ≥ 1} (1/n)(1/n − 1/(n+1)) = ∑ 1/n² − 1 = π²/6 − 1`. -/
theorem problem7_vi : Integrable f7vi 0 2 ∧ integral f7vi 0 2 = Real.pi ^ 2 / 6 - 1 := by
  have hInt01 : Integrable f7vi 0 1 := problem20_c f7vi_mono one_pos
  have hbdd : ∀ p q, BddOn f7vi p q := fun p q => ⟨1, fun x _ => by
    rw [abs_of_nonneg (f7vi_bounds x).1]; exact (f7vi_bounds x).2⟩
  -- `[1, 2]`: `f = 0` on `(1, 2)`
  have h12 := integral_const_Ioo (c := 0) one_lt_two (hbdd 1 2) (fun z hz => by
    unfold f7vi; rw [if_neg (fun h => by linarith [h.2, hz.1])])
  have hsplit := split_at zero_lt_one one_lt_two hInt01 h12.1
  refine ⟨hsplit.1, ?_⟩
  rw [hsplit.2, h12.2, zero_mul, add_zero]
  -- the integrals `I n = ∫₀^{1/(n+1)} f`
  set I : ℕ → ℝ := fun n => integral f7vi 0 (1 / ((n : ℝ) + 1)) with hI
  have hpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hle1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hIntn : ∀ n : ℕ, Integrable f7vi 0 (1 / ((n : ℝ) + 1)) := fun n =>
    integrable_sub hInt01 le_rfl (hpos n) (hle1 n)
  -- `f(1/(n+1)) = 1/(n+1)`
  have hval : ∀ n : ℕ, f7vi (1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := fun n => by
    have := f7vi_piece (k := n + 1) (by omega) (y := 1 / ((n : ℝ) + 1))
      (by push_cast; exact one_div_lt_one_div_of_lt (by positivity) (by linarith))
      (by push_cast; exact le_rfl)
    simpa using this
  -- bounds `0 ≤ I n ≤ 1/(n+1)²`
  have hIb : ∀ n : ℕ, 0 ≤ I n ∧ I n ≤ 1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := fun n => by
    have h := theorem7 (m := 0) (M := 1 / ((n : ℝ) + 1)) (hpos n) (hIntn n)
      (fun x hx => (f7vi_bounds x).1) (fun x hx => by
        have := f7vi_mono ⟨hx.1, hx.2.trans (hle1 n)⟩ ⟨(hpos n).le, hle1 n⟩ hx.2
        rwa [hval n] at this)
    simp only [I]
    constructor
    · linarith [h.1]
    · linarith [h.2]
  -- one step: `I n = I (n+1) + (1/(n+1))(1/(n+1) − 1/(n+2))`
  have hstep : ∀ n : ℕ, I n = I (n + 1) +
      1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := fun n => by
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hr := theorem4_restrict (by positivity) hlt (hIntn n)
    have hc := integral_const_Ioo (c := 1 / ((n : ℝ) + 1)) hlt (hbdd _ _) (fun z hz => by
      have := f7vi_piece (k := n + 1) (by omega) (y := z)
        (by push_cast; rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; exact hz.1)
        (by push_cast; exact hz.2.le)
      simpa using this)
    have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    simp only [I, e]
    rw [hr.2.2, hc.2]
  -- telescoping
  have htel : ∀ N : ℕ, I 0 = I N + ∑ k ∈ Finset.range N,
      1 / ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [ih, hstep N, Finset.sum_range_succ]; ring
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      1 / ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      ∑ i ∈ Finset.range (N + 1), 1 / (i : ℝ) ^ 2 - 1 + 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N + 1)]
      push_cast
      field_simp
      ring
  -- pass to the limit
  have hS := (Filter.tendsto_add_atTop_iff_nat 1).mpr hasSum_zeta_two.tendsto_sum_nat
  have hIt : Filter.Tendsto I Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (hIb n).1) (fun n => (hIb n).2)
  have hS' : Filter.Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (N + 1), 1 / (i : ℝ) ^ 2)
      Filter.atTop (nhds (I 0 + 1 - 0 - 0)) := by
    have : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), 1 / (i : ℝ) ^ 2 =
        I 0 + 1 - 1 / ((N : ℝ) + 1) - I N := fun N => by
      have := htel N; rw [hsum N] at this; linarith
    simp_rw [this]
    exact ((tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).sub hIt)
  have := tendsto_nhds_unique hS' hS
  have h1 : integral f7vi 0 1 = I 0 := by simp [I]
  rw [h1]; linarith

/-! ## Problem 21: the integral of an inverse function -/

section P21
variable {f g : ℝ → ℝ} {c d : ℝ}

/-- The standing hypotheses: `f` is increasing on `[c, d]` and maps it onto `[f c, f d]`,
and `g = f⁻¹` there. -/
structure InvPair (f g : ℝ → ℝ) (c d : ℝ) : Prop where
  lt : c < d
  mono : StrictMonoOn f (Icc c d)
  left_inv : ∀ x ∈ Icc c d, g (f x) = x
  onto : ∀ y ∈ Icc (f c) (f d), ∃ x ∈ Icc c d, f x = y

theorem InvPair.fc_lt (h : InvPair f g c d) : f c < f d :=
  h.mono ⟨le_rfl, h.lt.le⟩ ⟨h.lt.le, le_rfl⟩ h.lt

theorem InvPair.g_mem (h : InvPair f g c d) {y : ℝ} (hy : y ∈ Icc (f c) (f d)) :
    g y ∈ Icc c d ∧ f (g y) = y := by
  obtain ⟨x, hx, rfl⟩ := h.onto y hy
  rw [h.left_inv x hx]; exact ⟨hx, rfl⟩

theorem InvPair.g_strictMono (h : InvPair f g c d) : StrictMonoOn g (Icc (f c) (f d)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨m₁, e₁⟩ := h.g_mem hy₁
  obtain ⟨m₂, e₂⟩ := h.g_mem hy₂
  by_contra hge
  push_neg at hge
  have := h.mono.monotoneOn m₂ m₁ hge
  rw [e₁, e₂] at this
  linarith

theorem InvPair.gc (h : InvPair f g c d) : g (f c) = c := h.left_inv c ⟨le_rfl, h.lt.le⟩
theorem InvPair.gd (h : InvPair f g c d) : g (f d) = d := h.left_inv d ⟨h.lt.le, le_rfl⟩

theorem InvPair.pts_image (h : InvPair f g c d) {P : Finset ℝ} (hP : IsPartition P (f c) (f d)) :
    pts (P.image g) = (pts P).map g := by
  have hsm := h.g_strictMono
  apply pts_eq_of
  · refine List.pairwise_map.mpr ((pts_pairwise P).imp_of_mem fun hx hy hxy => ?_)
    exact hsm (pts_sub hP _ hx) (pts_sub hP _ hy) hxy
  · rw [Finset.image_val, Multiset.dedup_eq_self.mpr, ← Multiset.map_coe]
    · unfold pts; rw [Finset.sort_eq]
    · exact Multiset.Nodup.map_on (fun x hx y hy hxy => hsm.injOn (hP.sub x hx) (hP.sub y hy) hxy)
        P.nodup

theorem InvPair.isPartition_image (h : InvPair f g c d) {P : Finset ℝ}
    (hP : IsPartition P (f c) (f d)) : IsPartition (P.image g) c d :=
  ⟨Finset.mem_image.mpr ⟨_, hP.left, h.gc⟩, Finset.mem_image.mpr ⟨_, hP.right, h.gd⟩, fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (h.g_mem (hP.sub y hy)).1⟩

/-- Both identities of Problem 21(a): `L(f⁻¹, P) + U(f, P') = U(f⁻¹, P) + L(f, P') =
b f⁻¹(b) - a f⁻¹(a)`, where `a = f(c)`, `b = f(d)` and `P' = f⁻¹(P)`. -/
theorem InvPair.sums (h : InvPair f g c d) {P : Finset ℝ} (hP : IsPartition P (f c) (f d)) :
    lowerSum g P + upperSum f (P.image g) = f d * d - f c * c ∧
      upperSum g P + lowerSum f (P.image g) = f d * d - f c * c := by
  have hgm : MonotoneOn g (Icc (f c) (f d)) := h.g_strictMono.monotoneOn
  have hfm : MonotoneOn f (Icc c d) := h.mono.monotoneOn
  obtain ⟨hLg, hUg⟩ := problem20_a hgm hP
  obtain ⟨hLf, hUf⟩ := problem20_a hfm (h.isPartition_image hP)
  have htel := chainSum_telescope (fun t => t * g t) (pts P) (f c) (f d) (pts_pairwise P)
    (mem_pts.mpr hP.left) (mem_pts.mpr hP.right) (fun z hz => pts_sub hP z hz)
  simp only [h.gc, h.gd] at htel
  rw [hLg, hUg, hLf, hUf, h.pts_image hP, chainSum_map, chainSum_map, ← chainSum_add, ← chainSum_add,
    ← htel]
  constructor <;> refine chainSum_congr_on (fun x y hx hxy hy => ?_) _ (pts_pairwise P) (pts_sub hP)
  · rw [(h.g_mem ⟨hx.trans hxy.le, hy⟩).2]; ring
  · rw [(h.g_mem ⟨hx, hxy.le.trans hy⟩).2]; ring

end P21

/-- Problem 21(a): `L(f⁻¹, P) + U(f, P') = b f⁻¹(b) - a f⁻¹(a)` for `P' = {f⁻¹(tᵢ)}`. -/
theorem problem21_a {f g : ℝ → ℝ} {c d : ℝ} (h : InvPair f g c d) {P : Finset ℝ}
    (hP : IsPartition P (f c) (f d)) :
    IsPartition (P.image g) c d ∧
      lowerSum g P + upperSum f (P.image g) = f d * g (f d) - f c * g (f c) := by
  rw [h.gc, h.gd]; exact ⟨h.isPartition_image hP, (h.sums hP).1⟩

/-- Problem 21(b): `∫ₐᵇ f⁻¹ = b f⁻¹(b) - a f⁻¹(a) - ∫_{f⁻¹(a)}^{f⁻¹(b)} f`
(here `a = f(c)`, `b = f(d)`). -/
theorem problem21_b {f g : ℝ → ℝ} {c d : ℝ} (h : InvPair f g c d) :
    Integrable g (f c) (f d) ∧ integral g (f c) (f d) = f d * d - f c * c - integral f c d := by
  have hfc := h.fc_lt
  have hg := problem20_c h.g_strictMono.monotoneOn hfc
  have hf := problem20_c h.mono.monotoneOn h.lt
  refine ⟨hg, (integral_unique hg hfc fun P hP => ?_).symm⟩
  obtain ⟨e1, e2⟩ := h.sums hP
  have := integral_le_upper hf h.lt (h.isPartition_image hP)
  have := lower_le_integral hf h.lt (h.isPartition_image hP)
  constructor <;> linarith

/-- Problem 21(c): `∫ₐᵇ ⁿ√x dx = n/(n+1) (b ⁿ√b - a ⁿ√a)` for `0 ≤ a < b`. -/
theorem problem21_c {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    integral (fun x => x ^ (1 / (n : ℝ))) a b =
      n / (n + 1) * (b * b ^ (1 / (n : ℝ)) - a * a ^ (1 / (n : ℝ))) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hb : 0 ≤ b := ha.trans hab.le
  set c := a ^ (1 / (n : ℝ))
  set d := b ^ (1 / (n : ℝ))
  have hc0 : 0 ≤ c := Real.rpow_nonneg ha _
  have hcd : c < d := Real.rpow_lt_rpow ha hab (by positivity)
  have hroot : ∀ y : ℝ, 0 ≤ y → (y ^ (1 / (n : ℝ))) ^ n = y := fun y hy => by
    rw [one_div]; exact Real.rpow_inv_natCast_pow hy hn0
  have hfc : c ^ n = a := hroot a ha
  have hfd : d ^ n = b := hroot b hb
  have hinv : InvPair (fun x => x ^ n) (fun x => x ^ (1 / (n : ℝ))) c d := by
    refine ⟨hcd, fun x hx y hy hxy => pow_lt_pow_left₀ hxy (hc0.trans hx.1) hn0, ?_, ?_⟩
    · intro x hx
      show (x ^ n) ^ (1 / (n : ℝ)) = x
      rw [one_div]; exact Real.pow_rpow_inv_natCast (hc0.trans hx.1) hn0
    · intro y hy
      simp only [hfc, hfd] at hy
      refine ⟨y ^ (1 / (n : ℝ)), ⟨Real.rpow_le_rpow ha hy.1 (by positivity),
        Real.rpow_le_rpow (ha.trans hy.1) hy.2 (by positivity)⟩, hroot y (ha.trans hy.1)⟩
  obtain ⟨_, hval⟩ := problem21_b hinv
  simp only [hfc, hfd] at hval
  rw [hval, (integral_pow n hc0 hcd).2]
  have e1 : d ^ (n + 1) = b * d := by rw [pow_succ, hfd]
  have e2 : c ^ (n + 1) = a * c := by rw [pow_succ, hfc]
  rw [e1, e2]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ## Problem 22: Young's inequality -/

/-- Problem 22 (Young's inequality): if `f` is continuous and increasing with `f(0) = 0`, and
`g = f⁻¹` (defined on `[0, ∞)`), then `ab ≤ ∫₀ᵃ f + ∫₀ᵇ f⁻¹` for `a, b > 0`, with equality
iff `b = f(a)`. -/
theorem problem22 {f g : ℝ → ℝ} (hc : ∀ x, Chapter06.ContinuousAtPoint f x)
    (hmono : StrictMonoOn f (Ici 0)) (h0 : f 0 = 0) (hg : ∀ y, 0 ≤ y → 0 ≤ g y ∧ f (g y) = y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * b ≤ integral f 0 a + integral g 0 b ∧
      (a * b = integral f 0 a + integral g 0 b ↔ b = f a) := by
  have hgf : ∀ x, 0 ≤ x → g (f x) = x := by
    intro x hx
    have hfx : 0 ≤ f x := by
      rcases hx.lt_or_eq with h | h
      · have := hmono (Set.mem_Ici.mpr le_rfl) hx h; rw [h0] at this; exact this.le
      · rw [← h, h0]
    obtain ⟨hg0, hfg⟩ := hg (f x) hfx
    exact hmono.injOn hg0 hx hfg
  obtain ⟨ha'0, hfa'⟩ := hg b hb.le
  generalize ha'def : g b = a' at ha'0 hfa'
  have ha' : 0 < a' := by
    rcases ha'0.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hfa'; linarith
  -- `∫₀ᵇ g = b a' - ∫₀^{a'} f` by Problem 21(b)
  have hinv : InvPair f g 0 a' := by
    refine ⟨ha', fun x hx y hy hxy => hmono hx.1 hy.1 hxy, fun x hx => hgf x hx.1, ?_⟩
    intro y hy
    rw [h0, hfa'] at hy
    obtain ⟨hgy, hfgy⟩ := hg y hy.1
    refine ⟨g y, ⟨hgy, ?_⟩, hfgy⟩
    by_contra hlt
    push_neg at hlt
    have := hmono (show a' ∈ Ici (0:ℝ) from ha'0) (show g y ∈ Ici (0:ℝ) from hgy) hlt
    rw [hfa', hfgy] at this
    linarith [hy.2]
  obtain ⟨_, h21⟩ := problem21_b hinv
  rw [h0, hfa'] at h21
  have hint : ∀ u v, 0 ≤ u → u < v → Integrable f u v := fun u v _ huv =>
    theorem3 huv fun x _ => hc x
  have hsplit := Chapter14.integral_add_general (p := 0) (q := max a a') (a := 0) (b := a) (c := a')
    (hint 0 (max a a' + 1) le_rfl (by positivity) |> fun h =>
      integrable_sub h le_rfl (by positivity) (by linarith))
    ⟨le_rfl, by positivity⟩ ⟨ha.le, le_max_left _ _⟩ ⟨ha'.le, le_max_right _ _⟩
  -- the defect `∫₀ᵃ f + ∫₀ᵇ g - ab = ∫_{a'}^{a} (f - b)`
  have hD : integral f 0 a + integral g 0 b - a * b = integral f a' a - b * (a - a') := by
    rw [h21]; linarith
  have hconst : ∀ u v, u < v → integral (fun _ => b) u v = b * (v - u) := fun u v h =>
    (integral_const h b).2
  rcases lt_trichotomy a' a with hlt | heq | hgt
  · -- `f ≥ b` on `[a', a]`, and `f(a) > b`
    have hI := hint a' a ha'0 hlt
    have hpos : 0 < integral (fun x => f x - b) a' a := by
      refine problem31_b hlt (integrable_sub_fun hlt hI (integral_const hlt b).1) (fun x hx => ?_)
        (x₀ := a) ⟨hlt.le, le_rfl⟩
        (Bridge.of_continuousAt ((Bridge.to_continuousAt (hc a)).sub continuousAt_const)) ?_
      · rcases hx.1.lt_or_eq with h | h
        · have := hmono (show a' ∈ Ici (0:ℝ) from ha'0) (show x ∈ Ici (0:ℝ) from ha'0.trans h.le) h
          rw [hfa'] at this; linarith
        · rw [← h, hfa']; simp
      · have := hmono (show a' ∈ Ici (0:ℝ) from ha'0) (show a ∈ Ici (0:ℝ) from ha.le) hlt
        rw [hfa'] at this; linarith
    rw [integral_sub_fun hlt hI (integral_const hlt b).1, hconst a' a hlt] at hpos
    have hne : b ≠ f a := by
      have := hmono (show a' ∈ Ici (0:ℝ) from ha'0) (show a ∈ Ici (0:ℝ) from ha.le) hlt
      rw [hfa'] at this; exact this.ne
    constructor
    · linarith
    · constructor
      · intro h; linarith
      · intro h; exact absurd h hne
  · rw [heq, Chapter14.integral_self] at hD
    constructor
    · linarith
    · constructor
      · intro _; rw [← heq, hfa']
      · intro _; linarith
  · have hI := hint a a' ha.le hgt
    have hpos : 0 < integral (fun x => b - f x) a a' := by
      refine problem31_b hgt (integrable_sub_fun hgt (integral_const hgt b).1 hI) (fun x hx => ?_)
        (x₀ := a) ⟨le_rfl, hgt.le⟩
        (Bridge.of_continuousAt (continuousAt_const.sub (Bridge.to_continuousAt (hc a)))) ?_
      · rcases hx.2.lt_or_eq with h | h
        · have := hmono (show x ∈ Ici (0:ℝ) from ha.le.trans hx.1) (show a' ∈ Ici (0:ℝ) from ha'0) h
          rw [hfa'] at this; linarith
        · rw [h, hfa']; simp
      · have := hmono (show a ∈ Ici (0:ℝ) from ha.le) (show a' ∈ Ici (0:ℝ) from ha'0) hgt
        rw [hfa'] at this; linarith
    rw [integral_sub_fun hgt (integral_const hgt b).1 hI, hconst a a' hgt] at hpos
    rw [Chapter14.integral_swap f a' a] at hD
    have hne : b ≠ f a := by
      have := hmono (show a ∈ Ici (0:ℝ) from ha.le) (show a' ∈ Ici (0:ℝ) from ha'0) hgt
      rw [hfa'] at this; exact this.ne'
    constructor
    · linarith
    · constructor
      · intro h; linarith
      · intro h; exact absurd h hne


/-! ## Problem 23: the hypotheses are essential -/

/-- The step function `0` for `x < 1`, `1` for `x ≥ 1`. -/
noncomputable def step1 (x : ℝ) : ℝ := if x < 1 then 0 else 1

/-- Problem 23(b), second part: continuity is essential — for the step function on `[0, 2]`,
`∫₀² f = 1`, but `(2 - 0) f(ξ)` is `0` or `2`. -/
theorem problem23_b_essential :
    Integrable step1 0 2 ∧ integral step1 0 2 = 1 ∧
      ¬ ∃ ξ ∈ Icc (0:ℝ) 2, integral step1 0 2 = (2 - 0) * step1 ξ := by
  have h0 := integral_const (a := 0) (b := 1) one_pos 0
  have h1 := integral_congr_Ioo (f := step1) one_pos h0.1
    ⟨1, fun x _ => by unfold step1; split_ifs <;> norm_num⟩
    (fun z hz => by unfold step1; rw [if_pos hz.2])
  have hk := integral_const (a := 1) (b := 2) (by norm_num) 1
  have heq : ∀ x ∈ Icc (1:ℝ) 2, (fun _ => (1:ℝ)) x = step1 x := fun x hx => by
    unfold step1; rw [if_neg (not_lt.mpr hx.1)]
  have h2 := integrable_congr_Icc (by norm_num) heq hk.1
  have hv2 := (integral_congr_Icc (by norm_num) heq).2
  obtain ⟨hI, hv⟩ := split_at one_pos (by norm_num) h1.1 h2
  have hval : integral step1 0 2 = 1 := by rw [hv, h1.2, h0.2, ← hv2, hk.2]; norm_num
  refine ⟨hI, hval, ?_⟩
  rintro ⟨ξ, _, hξ⟩
  rw [hval] at hξ
  unfold step1 at hξ
  split_ifs at hξ <;> norm_num at hξ

/-- Problem 23(e): the sign condition on `g` is essential: for `f(x) = g(x) = x` on `[-1, 1]`,
`∫ fg = 2/3` but `∫ g = 0`, so no `ξ` has `∫ fg = f(ξ) ∫ g`. -/
theorem problem23_e :
    Chapter07.ContinuousOnIcc (fun x : ℝ => x) (-1) 1 ∧ Integrable (fun x : ℝ => x) (-1) 1 ∧
      ¬ ∃ ξ ∈ Icc (-1:ℝ) 1, integral (fun x => x * x) (-1) 1 = ξ * integral (fun x => x) (-1) 1 := by
  refine ⟨Chapter07.contOn_of_cont continuous_id _ _, integrable_of_continuous continuous_id
    (by norm_num), ?_⟩
  rintro ⟨ξ, _, hξ⟩
  have e1 : integral (fun x : ℝ => x * x) (-1) 1 = 2 / 3 := by
    rw [ftc_mathlib (G := fun x => x ^ 3 / 3) (by norm_num) (by fun_prop) (fun x => by
      refine ((hasDerivAt_pow 3 x).div_const 3).congr_deriv ?_; ring)]
    norm_num
  have e2 : integral (fun x : ℝ => x) (-1) 1 = 0 := integral_odd continuous_id (fun x => rfl) 1
  rw [e1, e2] at hξ
  norm_num at hξ

/-! ## Problem 29: `x` cannot always be taken in `(a, b)` -/

/-- Problem 29, second part: for `f(x) = 1 - 2x` on `[0, 1]`, `∫₀ˣ f = ∫ₓ¹ f` only for
`x = 0` or `x = 1`. -/
theorem problem29_example :
    ∀ x ∈ Ioo (0:ℝ) 1, integral (fun t => 1 - 2 * t) 0 x ≠ integral (fun t => 1 - 2 * t) x 1 := by
  intro x hx heq
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * t) t := fun t => by
    refine ((hasDerivAt_id' t).sub (hasDerivAt_pow 2 t)).congr_deriv ?_; ring
  rw [ftc_mathlib hx.1 (by fun_prop) hG, ftc_mathlib hx.2 (by fun_prop) hG] at heq
  nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]

/-! ## Problem 39 -/

/-- The step function `t ↦ h(⌊t⌋)` on `[0, n]`: `∫₀ⁿ = ∑_{i<n} h(i)`. -/
theorem integral_nat_step (h : ℕ → ℝ) :
    ∀ n : ℕ, 0 < n → Integrable (fun t => h ⌊t⌋₊) 0 n ∧
      integral (fun t => h ⌊t⌋₊) 0 n = ∑ i ∈ Finset.range n, h i := by
  have piece : ∀ i : ℕ, Integrable (fun t => h ⌊t⌋₊) i (i + 1) ∧
      integral (fun t => h ⌊t⌋₊) i (i + 1) = h i := by
    intro i
    have hi : (i : ℝ) < i + 1 := by linarith
    have hb : BddOn (fun t => h ⌊t⌋₊) i (i + 1) := ⟨|h i| + |h (i + 1)|, fun t ht => by
      have ht0 : (0:ℝ) ≤ t := (Nat.cast_nonneg i).trans ht.1
      rcases ht.2.lt_or_eq with h2 | h2
      · show |h ⌊t⌋₊| ≤ _
        rw [(Nat.floor_eq_iff ht0).mpr ⟨ht.1, h2⟩]; linarith [abs_nonneg (h (i + 1))]
      · show |h ⌊t⌋₊| ≤ _
        rw [h2, show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        linarith [abs_nonneg (h i)]⟩
    have := integral_const_Ioo hi hb (c := h i) (fun t ht =>
      by rw [(Nat.floor_eq_iff ((Nat.cast_nonneg i).trans ht.1.le)).mpr ⟨ht.1.le, ht.2⟩])
    exact ⟨this.1, by rw [this.2]; ring⟩
  intro n hn
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using piece 0
    · obtain ⟨h1, v1⟩ := ih hk
      obtain ⟨h2, v2⟩ := piece k
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      obtain ⟨hI, hv⟩ := split_at hk' (by linarith) h1 h2
      push_cast
      exact ⟨hI, by rw [hv, v1, v2, Finset.sum_range_succ]⟩

/-- Problem 39(a): the Schwarz inequality `(∑ xᵢyᵢ)² ≤ (∑ xᵢ²)(∑ yᵢ²)` is the special case of
the Cauchy–Schwarz inequality for the step functions `f = xᵢ`, `g = yᵢ` on `[i, i + 1)`. -/
theorem problem39_a (n : ℕ) (x y : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, x i * y i) ^ 2 ≤
      (∑ i ∈ Finset.range n, x i * x i) * ∑ i ∈ Finset.range n, y i * y i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hf, _⟩ := integral_nat_step x n hn
  obtain ⟨hg, _⟩ := integral_nat_step y n hn
  have h := problem39 hn' hf hg
  rw [(integral_nat_step (fun i => x i * y i) n hn).2, (integral_nat_step (fun i => x i * x i) n hn).2,
    (integral_nat_step (fun i => y i * y i) n hn).2] at h
  exact h

section P39
variable {f g : ℝ → ℝ} {a b : ℝ}

/-- Problem 39(b), first proof (the quadratic `∫(λf - g)² ≥ 0` has nonpositive discriminant):
this is `problem39`. -/
theorem problem39_b1 (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    integral (fun x => f x * g x) a b ^ 2 ≤
      integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b :=
  problem39 hab hf hg

/-- Problem 39(b), second proof, from `2xy ≤ x² + y²`: for every `t > 0`,
`2 |∫fg| ≤ t ∫f² + (1/t) ∫g²`; optimizing over `t` gives the inequality. -/
theorem problem39_b2 (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    integral (fun x => f x * g x) a b ^ 2 ≤
      integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b := by
  set A := integral (fun x => f x * f x) a b
  set B := integral (fun x => f x * g x) a b
  set C := integral (fun x => g x * g x) a b
  have hff := problem38 hab hf hf
  have hfg := problem38 hab hf hg
  have hgg := problem38 hab hg hg
  have hA : 0 ≤ A := problem13_a hab hff fun x _ => mul_self_nonneg _
  have hC : 0 ≤ C := problem13_a hab hgg fun x _ => mul_self_nonneg _
  -- `2 s ∫fg ≤ t ∫f² + (1/t) ∫g²` for `s = ±1`
  have key : ∀ t > 0, ∀ s : ℝ, s = 1 ∨ s = -1 → 2 * (s * B) ≤ t * A + t⁻¹ * C := by
    intro t ht s hs
    have hl := theorem6 hab hfg (2 * s)
    have hr1 := theorem6 hab hff t
    have hr2 := theorem6 hab hgg t⁻¹
    have hr := theorem5 hab hr1.1 hr2.1
    have hle := problem13_b hab hr.1 hl.1 (fun x _ => by
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have : 0 ≤ (t * f x - s * g x) ^ 2 * t⁻¹ := by positivity
      have e : (t * f x - s * g x) ^ 2 * t⁻¹ =
          t * (f x * f x) + t⁻¹ * (g x * g x) - 2 * s * (f x * g x) := by
        field_simp
        linear_combination (g x) ^ 2 * hs2
      linarith)
    rw [hr.2, hr1.2, hr2.2, hl.2] at hle
    linarith
  have habs : ∀ t > 0, 2 * |B| ≤ t * A + t⁻¹ * C := fun t ht => by
    rcases abs_cases B with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; have := key t ht 1 (Or.inl rfl); linarith
    · rw [h1]; have := key t ht (-1) (Or.inr rfl); linarith
  rcases hA.lt_or_eq with hA' | hA'
  · rcases hC.lt_or_eq with hC' | hC'
    · -- take `t = √C / √A`
      have hsA := Real.sqrt_pos.mpr hA'
      have hsC := Real.sqrt_pos.mpr hC'
      have := habs (Real.sqrt C / Real.sqrt A) (div_pos hsC hsA)
      have e : Real.sqrt C / Real.sqrt A * A + (Real.sqrt C / Real.sqrt A)⁻¹ * C =
          2 * (Real.sqrt A * Real.sqrt C) := by
        have h1 := Real.sq_sqrt hA
        have h2 := Real.sq_sqrt hC
        field_simp
        nlinarith
      rw [e] at this
      have hB : |B| ≤ Real.sqrt A * Real.sqrt C := by linarith
      calc B ^ 2 = |B| ^ 2 := (sq_abs B).symm
        _ ≤ (Real.sqrt A * Real.sqrt C) ^ 2 := pow_le_pow_left₀ (abs_nonneg B) hB 2
        _ = A * C := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]
    · -- `C = 0` forces `B = 0`
      have hB : B = 0 := by
        by_contra hne
        have hpos := abs_pos.mpr hne
        have := habs (|B| / (A + 1)) (by positivity)
        rw [← hC', mul_zero, add_zero] at this
        have : |B| / (A + 1) * A < |B| := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      rw [hB, ← hC']; simp
  · -- `A = 0` forces `B = 0`
    have hB : B = 0 := by
      by_contra hne
      have hpos := abs_pos.mpr hne
      have := habs ((C + 1) / |B|) (by positivity)
      rw [← hA', mul_zero, zero_add, inv_div] at this
      have : |B| / (C + 1) * C < |B| := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    rw [hB, ← hA']; simp

/-- Problem 39(b), third proof (Lagrange's identity):
`0 ≤ ∫ₐᵇ (∫ₐᵇ (f(x)g(y) - f(y)g(x))² dy) dx = 2 (∫f² ∫g² - (∫fg)²)`. -/
theorem problem39_b3 (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    integral (fun x => integral (fun y => (f x * g y - f y * g x) ^ 2) a b) a b =
        2 * (integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b -
          integral (fun x => f x * g x) a b ^ 2) ∧
      integral (fun x => f x * g x) a b ^ 2 ≤
        integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b := by
  set A := integral (fun x => f x * f x) a b
  set B := integral (fun x => f x * g x) a b
  set C := integral (fun x => g x * g x) a b
  have hff := problem38 hab hf hf
  have hfg := problem38 hab hf hg
  have hgg := problem38 hab hg hg
  -- the inner integral, for fixed `x`
  have inner : ∀ x, integral (fun y => (f x * g y - f y * g x) ^ 2) a b =
      (f x * f x) * C + (-2 * (f x * g x)) * B + (g x * g x) * A := by
    intro x
    have e : (fun y => (f x * g y - f y * g x) ^ 2) = fun y =>
        (f x * f x) * (g y * g y) + ((-2 * (f x * g x)) * (f y * g y) + (g x * g x) * (f y * f y)) := by
      funext y; ring
    have h1 := theorem6 hab hgg (f x * f x)
    have h2 := theorem6 hab hfg (-2 * (f x * g x))
    have h3 := theorem6 hab hff (g x * g x)
    have h23 := theorem5 hab h2.1 h3.1
    have h123 := theorem5 hab h1.1 h23.1
    rw [e, h123.2, h1.2, h23.2, h2.2, h3.2]; ring
  have eF : (fun x => integral (fun y => (f x * g y - f y * g x) ^ 2) a b) = fun x =>
      C * (f x * f x) + (B * (-2 * (f x * g x)) + A * (g x * g x)) := by
    funext x; rw [inner]; ring
  have k1 := theorem6 hab hff C
  have k2 := theorem6 hab (theorem6 hab hfg (-2)).1 B
  have k3 := theorem6 hab hgg A
  have k23 := theorem5 hab k2.1 k3.1
  have k123 := theorem5 hab k1.1 k23.1
  have hval : integral (fun x => integral (fun y => (f x * g y - f y * g x) ^ 2) a b) a b =
      2 * (A * C - B ^ 2) := by
    rw [eF, k123.2, k1.2, k23.2, k2.2, k3.2, (theorem6 hab hfg (-2)).2]; ring
  refine ⟨hval, ?_⟩
  have hnn : 0 ≤ integral (fun x => integral (fun y => (f x * g y - f y * g x) ^ 2) a b) a b := by
    rw [eF]
    refine problem13_a hab k123.1 fun x _ => ?_
    have := problem13_a hab (integrable_congr (by funext y; ring) (problem38 hab
      (integrable_sub_fun hab (integrable_smul hab hg (f x)) (integrable_smul hab hf (g x)))
      (integrable_sub_fun hab (integrable_smul hab hg (f x)) (integrable_smul hab hf (g x)))))
      (fun y _ => sq_nonneg (f x * g y - f y * g x))
    rw [inner] at this
    linarith
  linarith

/-- The function `1` except `2` at `0`. -/
noncomputable def oneBut (x : ℝ) : ℝ := if x = 0 then 2 else 1

/-- Problem 39(c): equality in Cauchy–Schwarz does not force `f = λg`: for `f = 1` and
`g = 1` except `g(0) = 2` on `[0, 1]`, equality holds but neither function is a multiple of
the other. -/
theorem problem39_c_counter :
    integral (fun x => (1:ℝ) * oneBut x) 0 1 ^ 2 =
        integral (fun x => (1:ℝ) * 1) 0 1 * integral (fun x => oneBut x * oneBut x) 0 1 ∧
      (¬ ∃ l : ℝ, ∀ x ∈ Icc (0:ℝ) 1, (1:ℝ) = l * oneBut x) ∧
      (¬ ∃ l : ℝ, ∀ x ∈ Icc (0:ℝ) 1, oneBut x = l * 1) := by
  have h1 := integral_const (a := 0) (b := 1) one_pos 1
  have hb : ∀ k : ℝ → ℝ, (∀ x, |k x| ≤ 4) → BddOn k 0 1 := fun k hk => ⟨4, fun x _ => hk x⟩
  have hA := integral_congr_Ioo (f := fun x => (1:ℝ) * oneBut x) one_pos h1.1
    (hb _ fun x => by unfold oneBut; split_ifs <;> norm_num)
    (fun z hz => by unfold oneBut; rw [if_neg hz.1.ne']; ring)
  have hC := integral_congr_Ioo (f := fun x => oneBut x * oneBut x) one_pos h1.1
    (hb _ fun x => by unfold oneBut; split_ifs <;> norm_num)
    (fun z hz => by unfold oneBut; rw [if_neg hz.1.ne']; ring)
  have e1 : (fun x : ℝ => (1:ℝ) * 1) = fun _ => (1:ℝ) := by funext x; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hA.2, hC.2, e1, h1.2]; ring
  · rintro ⟨l, hl⟩
    have h0 := hl 0 ⟨le_rfl, zero_le_one⟩
    have h2 := hl (1 / 2) ⟨by norm_num, by norm_num⟩
    unfold oneBut at h0 h2
    rw [if_pos rfl] at h0
    rw [if_neg (by norm_num)] at h2
    linarith
  · rintro ⟨l, hl⟩
    have h0 := hl 0 ⟨le_rfl, zero_le_one⟩
    have h2 := hl (1 / 2) ⟨by norm_num, by norm_num⟩
    unfold oneBut at h0 h2
    rw [if_pos rfl] at h0
    rw [if_neg (by norm_num)] at h2
    linarith

/-- Problem 39(c), continuous case.  **Correction to Spivak:** `f = λg` can fail even for
continuous functions (take `g = 0`, `f = 1`: equality holds trivially); what is true is that
if equality holds for continuous `f, g`, then `f = λg` for some `λ` or `g = 0` on `[a, b]`. -/
theorem problem39_c_cont (hab : a < b) (hfc : Chapter07.ContinuousOnIcc f a b)
    (hgc : Chapter07.ContinuousOnIcc g a b)
    (heq : integral (fun x => f x * g x) a b ^ 2 =
      integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b) :
    (∃ l : ℝ, ∀ x ∈ Icc a b, f x = l * g x) ∨ ∀ x ∈ Icc a b, g x = 0 := by
  have hf := theorem3 hab hfc
  have hg := theorem3 hab hgc
  set A := integral (fun x => f x * f x) a b
  set B := integral (fun x => f x * g x) a b
  set C := integral (fun x => g x * g x) a b
  have hff := problem38 hab hf hf
  have hfg := problem38 hab hf hg
  have hgg := problem38 hab hg hg
  have hC : 0 ≤ C := problem13_a hab hgg fun x _ => mul_self_nonneg _
  have hggc : Chapter07.ContinuousOnIcc (fun x => g x * g x) a b := fun x hx =>
    Chapter06.theorem1_mul (hgc x hx) (hgc x hx)
  rcases hC.lt_or_eq with hC' | hC'
  · left
    set l := B / C
    refine ⟨l, fun x hx => ?_⟩
    have hdc : Chapter07.ContinuousOnIcc (fun x => (f x - l * g x) * (f x - l * g x)) a b :=
      fun x hx => Chapter06.theorem1_mul
        (Chapter06.theorem1_add (hfc x hx) (Chapter06.theorem1_mul (Chapter06.const_continuous (-l) x)
          (hgc x hx)) |> fun h => by
            have e : (fun x => f x - l * g x) = fun x => f x + (-l) * g x := by funext x; ring
            rw [e]; exact h)
        (Chapter06.theorem1_add (hfc x hx) (Chapter06.theorem1_mul (Chapter06.const_continuous (-l) x)
          (hgc x hx)) |> fun h => by
            have e : (fun x => f x - l * g x) = fun x => f x + (-l) * g x := by funext x; ring
            rw [e]; exact h)
    have e : (fun x => (f x - l * g x) * (f x - l * g x)) =
        fun x => f x * f x + ((-2 * l) * (f x * g x) + (l * l) * (g x * g x)) := by
      funext x; ring
    have h2 := theorem6 hab hfg (-2 * l)
    have h3 := theorem6 hab hgg (l * l)
    have h23 := theorem5 hab h2.1 h3.1
    have h123 := theorem5 hab hff h23.1
    have hI : integral (fun x => (f x - l * g x) * (f x - l * g x)) a b = 0 := by
      rw [e, h123.2, h23.2, h2.2, h3.2]
      have alg : ∀ A B C : ℝ, C ≠ 0 → B ^ 2 = A * C →
          A + (-2 * (B / C) * B + B / C * (B / C) * C) = 0 := by
        intro A B C hC h
        field_simp
        linear_combination -h
      exact alg _ _ _ hC'.ne' heq
    have := integral_eq_zero_of_cont hab hdc (fun x _ => mul_self_nonneg _) hI x hx
    have := mul_self_eq_zero.mp this
    linarith
  · right
    intro x hx
    exact mul_self_eq_zero.mp (integral_eq_zero_of_cont hab hggc (fun x _ => mul_self_nonneg _)
      hC'.symm x hx)

/-- Problem 39(c): for continuous `g = 0` and `f = 1` equality holds but `f ≠ λg`. -/
theorem problem39_c_cont_counter :
    integral (fun x : ℝ => (1:ℝ) * 0) 0 1 ^ 2 =
        integral (fun x : ℝ => (1:ℝ) * 1) 0 1 * integral (fun x : ℝ => (0:ℝ) * 0) 0 1 ∧
      ¬ ∃ l : ℝ, ∀ x ∈ Icc (0:ℝ) 1, (1:ℝ) = l * 0 := by
  refine ⟨?_, fun ⟨l, hl⟩ => by have := hl 0 ⟨le_rfl, zero_le_one⟩; norm_num at this⟩
  simp only [mul_zero, mul_one]
  rw [(integral_const one_pos 0).2]; ring

/-- Problem 39(d): `(∫₀¹ f)² ≤ ∫₀¹ f²`. -/
theorem problem39_d01 (hf : Integrable f 0 1) :
    integral f 0 1 ^ 2 ≤ integral (fun x => f x * f x) 0 1 := by
  have := problem39_d one_pos hf; linarith

/-- Problem 39(d): with `[0, 1]` replaced by `[0, 2]` the inequality fails (`f = 1`). -/
theorem problem39_d_counter :
    ¬ (integral (fun _ => (1:ℝ)) 0 2 ^ 2 ≤ integral (fun x => (fun _ => (1:ℝ)) x * (fun _ => (1:ℝ)) x) 0 2) := by
  have h := (integral_const (a := 0) (b := 2) (by norm_num) 1).2
  have e : (fun x : ℝ => (fun _ => (1:ℝ)) x * (fun _ => (1:ℝ)) x) = fun _ => (1:ℝ) := by
    funext x; ring
  rw [e, h]; norm_num

end P39

/-! ## Problem 40 -/

/-- Problem 40: if `f` is continuous and `f(x) → a` as `x → ∞`, then
`(1/x) ∫₀ˣ f → a` as `x → ∞`. -/
theorem problem40 {f : ℝ → ℝ} {a : ℝ} (hc : ∀ x, Chapter06.ContinuousAtPoint f x)
    (hlim : Chapter05.ApproachesAtTop f a) :
    Chapter05.ApproachesAtTop (fun x => (1 / x) * integral f 0 x) a := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hlim (ε / 2) (by linarith)
  set N := max N₀ 1 + 1
  have hN : 0 < N := by have := le_max_right N₀ 1; simp only [N]; linarith
  have hNN₀ : N₀ < N := by have := le_max_left N₀ 1; simp only [N]; linarith
  have hint : ∀ u v, u < v → Integrable f u v := fun u v h => theorem3 h fun x _ => hc x
  set K := |integral f 0 N - a * N|
  refine ⟨max N (2 * (K + 1) / ε), fun x hx => ?_⟩
  have hxN : N < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := hN.trans hxN
  have hxK : 2 * (K + 1) / ε < x := lt_of_le_of_lt (le_max_right _ _) hx
  rw [div_lt_iff₀ hε] at hxK
  have hsplit := (theorem4_restrict hN hxN (hint 0 x hx0)).2.2
  have htail : |integral f N x - a * (x - N)| ≤ ε / 2 * (x - N) := by
    have hk := integral_const hxN a
    have hfa := integral_sub_fun hxN (hint N x hxN) hk.1
    rw [hk.2] at hfa
    rw [← hfa]
    have hI := integrable_sub_fun hxN (hint N x hxN) hk.1
    have hb := theorem7 hxN hI (m := -(ε / 2)) (M := ε / 2)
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


/-! ## Upper sums of functions that are small except at finitely many points -/

/-- A point lies in at most two of the pieces of the partition into `n` equal parts. -/
theorem card_pieces_le_two {a h z : ℝ} (hh : 0 < h) (n : ℕ) :
    ((Finset.range n).filter (fun i : ℕ => a + i * h ≤ z ∧ z ≤ a + (i + 1 : ℕ) * h)).card ≤ 2 := by
  set S := (Finset.range n).filter (fun i : ℕ => a + i * h ≤ z ∧ z ≤ a + (i + 1 : ℕ) * h)
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  set m := S.min' hne
  have hclose : ∀ i ∈ S, ∀ j ∈ S, i ≤ j + 1 := by
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have : (i : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by linarith [hi'.1, hj'.2]
    have : (i : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := le_of_mul_le_mul_right this hh
    exact_mod_cast this
  have hsub : S ⊆ {m, m + 1} := by
    intro i hi
    have h1 : m ≤ i := S.min'_le i hi
    have h2 : i ≤ m + 1 := hclose i hi m (S.min'_mem hne)
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · simp [← h]
    · have : i = m + 1 := by omega
      simp [this]
  calc S.card ≤ ({m, m + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- If `f ≤ ε` on `[a, b]` except at the points of a finite set `F`, and `f ≤ M` on `[a, b]`,
then `U(f, P) ≤ ε (b - a) + 2 M |F| (b - a)/n` for the partition into `n` equal pieces. -/
theorem upper_finite_exceptions {f : ℝ → ℝ} {a b ε M : ℝ} (hab : a < b) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hle : ∀ x ∈ Icc a b, f x ≤ M) (F : Finset ℝ) (hF : ∀ x ∈ Icc a b, x ∉ F → f x ≤ ε)
    {n : ℕ} (hn : 0 < n) :
    upperSum f (unifPart a b n) ≤ ε * (b - a) + 2 * M * F.card * ((b - a) / n) := by
  set h := (b - a) / n with hh
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 < h := div_pos (by linarith) hnpos
  have hP := isPartition_unif hab hn
  set t := fun i : ℕ => a + i * h
  set c := fun i : ℕ => (F.filter (fun z => t i ≤ z ∧ z ≤ t (i + 1))).card
  unfold upperSum
  rw [chainSum_unif _ hab hn]
  have hterm : ∀ i ∈ Finset.range n,
      supOn f (a + i * h) (a + (i + 1 : ℕ) * h) * (a + (i + 1 : ℕ) * h - (a + i * h)) ≤
        (ε + M * c i) * h := by
    intro i hi
    have hi' : i + 1 ≤ n := Finset.mem_range.mp hi
    have hw : a + (i + 1 : ℕ) * h - (a + i * h) = h := by push_cast; ring
    rw [hw]
    apply mul_le_mul_of_nonneg_right _ hh0.le
    have hlo : a ≤ a + i * h := by have : (0:ℝ) ≤ i * h := by positivity
                                   linarith
    have hhi : a + (i + 1 : ℕ) * h ≤ b := by
      have : ((i + 1 : ℕ) : ℝ) * h ≤ n * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hh0.le
      have e : (n : ℝ) * h = b - a := by simp only [hh]; field_simp
      linarith
    apply supOn_le (by push_cast; nlinarith)
    intro z hz
    have hzI : z ∈ Icc a b := ⟨hlo.trans hz.1, hz.2.trans hhi⟩
    by_cases hzF : z ∈ F
    · have hc : 1 ≤ c i := by
        apply Finset.card_pos.mpr
        exact ⟨z, Finset.mem_filter.mpr ⟨hzF, hz.1, by simpa [t] using hz.2⟩⟩
      have : (1:ℝ) ≤ c i := by exact_mod_cast hc
      nlinarith [hle z hzI]
    · have := hF z hzI hzF
      have : (0:ℝ) ≤ M * c i := by positivity
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  -- `∑ᵢ cᵢ ≤ 2 |F|`
  have hcount : ∑ i ∈ Finset.range n, (c i : ℝ) ≤ 2 * F.card := by
    have e : ∑ i ∈ Finset.range n, (c i : ℝ) = ∑ z ∈ F,
        (((Finset.range n).filter (fun i : ℕ => a + i * h ≤ z ∧ z ≤ a + (i + 1 : ℕ) * h)).card : ℝ) := by
      simp only [c, Finset.card_filter]
      push_cast
      rw [Finset.sum_comm]
      simp only [t, Nat.cast_add, Nat.cast_one]
    rw [e]
    calc ∑ z ∈ F, (((Finset.range n).filter
          (fun i : ℕ => a + i * h ≤ z ∧ z ≤ a + (i + 1 : ℕ) * h)).card : ℝ)
        ≤ ∑ z ∈ F, (2:ℝ) := Finset.sum_le_sum fun z _ => by exact_mod_cast card_pieces_le_two hh0 n
      _ = 2 * F.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have e2 : ∑ i ∈ Finset.range n, (ε + M * c i) * h = ε * (n * h) + M * h * ∑ i ∈ Finset.range n, (c i : ℝ) := by
    calc ∑ i ∈ Finset.range n, (ε + M * c i) * h
        = ∑ i ∈ Finset.range n, (ε * h + M * h * (c i : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.range n, ε * h + ∑ i ∈ Finset.range n, M * h * (c i : ℝ) :=
          Finset.sum_add_distrib
      _ = ε * (n * h) + M * h * ∑ i ∈ Finset.range n, (c i : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [e2]
  have e3 : (n : ℝ) * h = b - a := by simp only [hh]; field_simp
  rw [e3]
  have : M * h * ∑ i ∈ Finset.range n, (c i : ℝ) ≤ M * h * (2 * F.card) :=
    mul_le_mul_of_nonneg_left hcount (by positivity)
  linarith

/-! ## Problem 34: the ruler function -/

open Classical in
/-- `f(x) = 1/q` for `x = p/q` in lowest terms, `f(x) = 0` for irrational `x`. -/
noncomputable def thomae (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

theorem thomae_rat (q : ℚ) : thomae q = 1 / (q.den : ℝ) := by
  have h : ∃ r : ℚ, (r : ℝ) = q := ⟨q, rfl⟩
  unfold thomae
  rw [dif_pos h]
  have : h.choose = q := Rat.cast_injective h.choose_spec
  rw [this]

theorem thomae_irr {x : ℝ} (hx : ¬ ∃ q : ℚ, (q : ℝ) = x) : thomae x = 0 := by
  unfold thomae; rw [dif_neg hx]

theorem thomae_nonneg (x : ℝ) : 0 ≤ thomae x := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h; rw [thomae_rat]; positivity
  · rw [thomae_irr h]

theorem thomae_le_one (x : ℝ) : thomae x ≤ 1 := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h
    rw [thomae_rat]
    have : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [div_le_one (by linarith)]; exact this
  · rw [thomae_irr h]; norm_num

theorem thomae_pos_iff (x : ℝ) : 0 < thomae x ↔ ∃ q : ℚ, (q : ℝ) = x := by
  constructor
  · intro hp; by_contra h; rw [thomae_irr h] at hp; exact lt_irrefl 0 hp
  · rintro ⟨q, rfl⟩; rw [thomae_rat]; have := q.den_pos; positivity

/-- Every lower sum of `f` is `0`. -/
theorem thomae_lower {a b : ℝ} {P : Finset ℝ} (hP : IsPartition P a b) : lowerSum thomae P = 0 := by
  have hinf : ∀ x y, x < y → infOn thomae x y = 0 := fun x y hxy => by
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hxy
    apply IsLeast.csInf_eq
    refine ⟨⟨r, ⟨h1.le, h2.le⟩, thomae_irr fun ⟨q, hq⟩ => hr ⟨q, hq⟩⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩; exact thomae_nonneg z
  unfold lowerSum
  rw [chainSum_congr_on (ψ := fun x y => 0 * (y - x)) (fun x y _ hxy _ => by rw [hinf x y hxy])
    _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
  ring

/-- On `[0, 1]`, `f(x) > ε` for only finitely many `x`. -/
theorem thomae_finite {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ, ∀ x ∈ Icc (0:ℝ) 1, x ∉ F → thomae x ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
    (fun pq : ℕ × ℕ => (pq.1 : ℝ) / pq.2), fun x hx hxF => ?_⟩
  by_cases h : ∃ q : ℚ, (q : ℝ) = x
  · obtain ⟨q, rfl⟩ := h
    rw [thomae_rat]
    by_contra hgt
    push_neg at hgt
    have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
    have hdN : q.den ≤ N := by
      have : (q.den : ℝ) < 1 / ε := by
        rw [lt_div_iff₀ hε]; rw [lt_div_iff₀ hd] at hgt; linarith
      exact_mod_cast (this.trans hN).le
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hx.1)
    have hq : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
      rw [Rat.cast_def]
      congr 1
      have := Int.toNat_of_nonneg hnum
      exact_mod_cast this.symm
    have hle : q.num.toNat ≤ q.den := by
      have : (q.num.toNat : ℝ) ≤ q.den := by
        have := hx.2; rw [hq, div_le_one hd] at this; exact this
      exact_mod_cast this
    apply hxF
    refine Finset.mem_image.mpr ⟨(q.num.toNat, q.den), ?_, hq.symm⟩
    simp only [Finset.mem_product, Finset.mem_range]
    constructor <;> omega
  · rw [thomae_irr h]; exact hε.le

/-- Problem 34: `f` is integrable on `[0, 1]` and `∫₀¹ f = 0`. -/
theorem problem34 : Integrable thomae 0 1 ∧ integral thomae 0 1 = 0 := by
  have hbdd : BddOn thomae 0 1 := ⟨1, fun x _ => by
    rw [abs_of_nonneg (thomae_nonneg x)]; exact thomae_le_one x⟩
  have hint : Integrable thomae 0 1 := by
    refine (theorem2 hbdd zero_le_one).mpr fun ε hε => ?_
    obtain ⟨F, hF⟩ := thomae_finite (show 0 < ε / 2 by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * (F.card + 1) / ε)
    have hnpos : (0:ℝ) < n := lt_trans (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hnpos
    refine ⟨_, isPartition_unif one_pos hn0, ?_⟩
    rw [thomae_lower (isPartition_unif one_pos hn0), sub_zero]
    have hU := upper_finite_exceptions one_pos (by linarith) zero_le_one
      (fun x _ => thomae_le_one x) F hF hn0
    have : 2 * 1 * (F.card : ℝ) * ((1 - 0) / n) < ε / 2 := by
      rw [div_lt_iff₀ hε] at hn
      rw [sub_zero, mul_one_div, div_lt_iff₀ hnpos]
      nlinarith
    linarith
  refine ⟨hint, ?_⟩
  rw [integral_of_lt one_pos]
  apply le_antisymm
  · exact csSup_le (lowerSums_nonempty zero_le_one)
      (by rintro _ ⟨P, hP, rfl⟩; rw [thomae_lower hP])
  · have := le_csSup (lowerSums_bdd hbdd zero_le_one) ⟨_, isPartition_pair zero_le_one, rfl⟩
    rwa [thomae_lower (isPartition_pair zero_le_one)] at this

/-! ## Problem 35 -/

/-- `g(0) = 0`, `g(y) = 1` for `y ≠ 0`. -/
noncomputable def signal (y : ℝ) : ℝ := if y = 0 then 0 else 1

/-- Problem 35: `f` (Problem 34) and `g` are integrable on `[0, 1]` (and `f` maps `[0, 1]` into
`[0, 1]`), but `g ∘ f` is the nowhere-integrable function that is `1` at rationals and `0` at
irrationals. -/
theorem problem35 :
    Integrable thomae 0 1 ∧ (∀ x ∈ Icc (0:ℝ) 1, thomae x ∈ Icc (0:ℝ) 1) ∧ Integrable signal 0 1 ∧
      ¬ Integrable (fun x => signal (thomae x)) 0 1 := by
  refine ⟨problem34.1, fun x _ => ⟨thomae_nonneg x, thomae_le_one x⟩, ?_, ?_⟩
  · exact (integral_congr_Ioo (f := signal) one_pos (integral_const one_pos 1).1
      ⟨1, fun x _ => by unfold signal; split_ifs <;> norm_num⟩
      (fun z hz => by unfold signal; rw [if_neg hz.1.ne'])).1
  · have e : (fun x => signal (thomae x)) = dirichlet := by
      funext x
      unfold signal dirichlet
      by_cases h : ∃ q : ℚ, (q : ℝ) = x
      · rw [if_pos h, if_neg ((thomae_pos_iff x).mpr h).ne']
      · rw [if_neg h, if_pos (thomae_irr h)]
    rw [e]; exact dirichlet_not_integrable one_pos


/-! ## Problems 26 and 28: step functions -/

/-- `s` is a **step function** on `[a, b]`: for some partition `P`, `s` is constant on each
open piece `(tᵢ₋₁, tᵢ)` (its values at the `tᵢ` are arbitrary). -/
def IsStepWith (s : ℝ → ℝ) (P : Finset ℝ) : Prop :=
  ∀ x y, Consec P x y → ∃ c, ∀ z ∈ Ioo x y, s z = c

def IsStep (s : ℝ → ℝ) (a b : ℝ) : Prop := ∃ P, IsPartition P a b ∧ IsStepWith s P

section Step
variable {a b : ℝ}

/-- A step function is integrable, and `∫ₐᵇ s = ∑ cᵢ (tᵢ - tᵢ₋₁)` (with `cᵢ` the value of `s`
at the midpoint of `(tᵢ₋₁, tᵢ)`).  (The proof does not use Theorem 5.) -/
theorem step_integral {s : ℝ → ℝ} {P : Finset ℝ} (hab : a < b) (hP : IsPartition P a b)
    (hs : IsStepWith s P) :
    Integrable s a b ∧ integral s a b = chainSum (fun x y => s ((x + y) / 2) * (y - x)) (pts P) := by
  have piece : ∀ x y, Consec P x y → Integrable s x y ∧ integral s x y = s ((x + y) / 2) * (y - x) := by
    intro x y hxy
    obtain ⟨c, hc⟩ := hs x y hxy
    have hlt := hxy.2.2.1
    have hb : BddOn s x y := ⟨|c| + |s x| + |s y|, fun z hz => by
      rcases hz.1.lt_or_eq with h1 | h1
      · rcases hz.2.lt_or_eq with h2 | h2
        · rw [hc z ⟨h1, h2⟩]; linarith [abs_nonneg (s x), abs_nonneg (s y)]
        · rw [h2]; linarith [abs_nonneg (s x), abs_nonneg c]
      · rw [← h1]; linarith [abs_nonneg c, abs_nonneg (s y)]⟩
    have := integral_const_Ioo hlt hb hc
    rw [hc ((x + y) / 2) ⟨by linarith, by linarith⟩]
    exact this
  obtain ⟨hI, hv⟩ := integral_chain hP hab fun x y hxy => (piece x y hxy).1
  exact ⟨hI, hv.trans (chainSum_congr_consec P fun x y hxy => (piece x y hxy).2)⟩

theorem IsStep.integrable {s : ℝ → ℝ} (hab : a < b) (h : IsStep s a b) : Integrable s a b := by
  obtain ⟨P, hP, hs⟩ := h
  exact (step_integral hab hP hs).1

/-- `L(g, P) ≤ L(f, P)` and `U(g, P) ≤ U(f, P)` when `g ≤ f`. -/
theorem sums_mono {f g : ℝ → ℝ} (hf : BddOn f a b) (hg : BddOn g a b)
    (hle : ∀ x ∈ Icc a b, g x ≤ f x) {P : Finset ℝ} (hP : IsPartition P a b) :
    lowerSum g P ≤ lowerSum f P ∧ upperSum g P ≤ upperSum f P := by
  constructor
  · exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (le_infOn hxy.le fun z hz => (infOn_le hg hx hy hz).trans (hle z ⟨hx.trans hz.1, hz.2.trans hy⟩))
      (by linarith)) _ (pts_pairwise P) (pts_sub hP)
  · exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (supOn_le hxy.le fun z hz => (hle z ⟨hx.trans hz.1, hz.2.trans hy⟩).trans (le_supOn hf hx hy hz))
      (by linarith)) _ (pts_pairwise P) (pts_sub hP)

/-- If `s₁ ≤ f ≤ s₂` with `s₁, s₂` integrable, then
`∫ s₁ ≤ sup L(f, P) ≤ inf U(f, P) ≤ ∫ s₂` (no use of Theorem 5). -/
theorem sandwich {f s₁ s₂ : ℝ → ℝ} (hab : a < b) (h₁ : Integrable s₁ a b) (h₂ : Integrable s₂ a b)
    (hf : BddOn f a b) (hle₁ : ∀ x ∈ Icc a b, s₁ x ≤ f x) (hle₂ : ∀ x ∈ Icc a b, f x ≤ s₂ x) :
    integral s₁ a b ≤ sSup (lowerSums f a b) ∧ sSup (lowerSums f a b) ≤ sInf (upperSums f a b) ∧
      sInf (upperSums f a b) ≤ integral s₂ a b := by
  refine ⟨?_, sSup_le_sInf hf hab.le, ?_⟩
  · rw [integral_of_lt hab]
    apply csSup_le (lowerSums_nonempty hab.le)
    rintro _ ⟨P, hP, rfl⟩
    exact ((sums_mono hf h₁.1 hle₁ hP).1).trans (lower_le_sSup hf hab.le hP)
  · rw [integral_of_lt hab, h₂.2]
    apply le_csInf (upperSums_nonempty hab.le)
    rintro _ ⟨P, hP, rfl⟩
    exact (sInf_le_upper hf hab.le hP).trans ((sums_mono h₂.1 hf hle₂ hP).2)

/-- Monotonicity of the integral, proved from the sums (without Theorem 5). -/
theorem integral_mono' {f g : ℝ → ℝ} (hab : a < b) (hg : Integrable g a b) (hf : Integrable f a b)
    (hle : ∀ x ∈ Icc a b, g x ≤ f x) : integral g a b ≤ integral f a b := by
  have := (sandwich hab hg hf hf.1 hle (fun x _ => le_rfl)).1
  rwa [← integral_of_lt hab] at this

/-- The largest point of `P` below `x`, and the smallest above. -/
noncomputable def loPt (P : Finset ℝ) (x : ℝ) : ℝ := sSup ((P.filter (· ≤ x) : Finset ℝ) : Set ℝ)
noncomputable def hiPt (P : Finset ℝ) (x : ℝ) : ℝ := sInf ((P.filter (x ≤ ·) : Finset ℝ) : Set ℝ)

theorem loPt_spec {P : Finset ℝ} (hP : IsPartition P a b) {x : ℝ} (hx : x ∈ Icc a b) :
    loPt P x ∈ P ∧ loPt P x ≤ x ∧ ∀ p ∈ P, p ≤ x → p ≤ loPt P x := by
  have hne : (P.filter (· ≤ x)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨hP.left, hx.1⟩⟩
  have hmem := hne.csSup_mem
  refine ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2, fun p hp hpx => ?_⟩
  exact le_csSup (P.filter (· ≤ x)).bddAbove (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, hpx⟩))

theorem hiPt_spec {P : Finset ℝ} (hP : IsPartition P a b) {x : ℝ} (hx : x ∈ Icc a b) :
    hiPt P x ∈ P ∧ x ≤ hiPt P x ∧ ∀ p ∈ P, x ≤ p → hiPt P x ≤ p := by
  have hne : (P.filter (x ≤ ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hP.right, hx.2⟩⟩
  have hmem := hne.csInf_mem
  refine ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2, fun p hp hpx => ?_⟩
  exact csInf_le (P.filter (x ≤ ·)).bddBelow (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp, hpx⟩))

theorem lo_hi_of_consec {P : Finset ℝ} (hP : IsPartition P a b) {x y z : ℝ} (hxy : Consec P x y)
    (hz : z ∈ Ioo x y) : loPt P z = x ∧ hiPt P z = y ∧ z ∉ P := by
  obtain ⟨hx, hy, hlt, hb⟩ := hxy
  have hzI : z ∈ Icc a b := ⟨(hP.sub x hx).1.trans hz.1.le, hz.2.le.trans (hP.sub y hy).2⟩
  obtain ⟨l1, l2, l3⟩ := loPt_spec hP hzI
  obtain ⟨h1, h2, h3⟩ := hiPt_spec hP hzI
  refine ⟨le_antisymm ?_ (l3 x hx hz.1.le), le_antisymm (h3 y hy hz.2.le) ?_, fun hzP => ?_⟩
  · rcases hb _ l1 with h | h
    · exact h
    · linarith [hz.2]
  · rcases hb _ h1 with h | h
    · linarith [hz.1]
    · exact h
  · rcases hb z hzP with h | h <;> linarith [hz.1, hz.2]

/-- The lower step function `s₁ = mᵢ` on `(tᵢ₋₁, tᵢ)`, `s₁ = f` at the `tᵢ`. -/
noncomputable def lowStep (f : ℝ → ℝ) (P : Finset ℝ) (x : ℝ) : ℝ :=
  if x ∈ P then f x else infOn f (loPt P x) (hiPt P x)

noncomputable def upStep (f : ℝ → ℝ) (P : Finset ℝ) (x : ℝ) : ℝ :=
  if x ∈ P then f x else supOn f (loPt P x) (hiPt P x)

theorem lowStep_props {f : ℝ → ℝ} (hab : a < b) (hf : BddOn f a b) {P : Finset ℝ}
    (hP : IsPartition P a b) :
    IsStepWith (lowStep f P) P ∧ (∀ x ∈ Icc a b, lowStep f P x ≤ f x) ∧
      integral (lowStep f P) a b = lowerSum f P ∧
    IsStepWith (upStep f P) P ∧ (∀ x ∈ Icc a b, f x ≤ upStep f P x) ∧
      integral (upStep f P) a b = upperSum f P := by
  have hls : IsStepWith (lowStep f P) P := fun x y hxy => ⟨infOn f x y, fun z hz => by
    obtain ⟨e1, e2, e3⟩ := lo_hi_of_consec hP hxy hz
    unfold lowStep; rw [if_neg e3, e1, e2]⟩
  have hus : IsStepWith (upStep f P) P := fun x y hxy => ⟨supOn f x y, fun z hz => by
    obtain ⟨e1, e2, e3⟩ := lo_hi_of_consec hP hxy hz
    unfold upStep; rw [if_neg e3, e1, e2]⟩
  have hmid : ∀ x y, Consec P x y → (x + y) / 2 ∈ Ioo x y := fun x y hxy =>
    ⟨by linarith [hxy.2.2.1], by linarith [hxy.2.2.1]⟩
  refine ⟨hls, fun x hx => ?_, ?_, hus, fun x hx => ?_, ?_⟩
  · unfold lowStep
    split_ifs with h
    · exact le_rfl
    · obtain ⟨l1, l2, _⟩ := loPt_spec hP hx
      obtain ⟨h1, h2, _⟩ := hiPt_spec hP hx
      exact infOn_le hf (hP.sub _ l1).1 (hP.sub _ h1).2 ⟨l2, h2⟩
  · rw [(step_integral hab hP hls).2]
    unfold lowerSum
    refine chainSum_congr_consec P fun x y hxy => ?_
    obtain ⟨e1, e2, e3⟩ := lo_hi_of_consec hP hxy (hmid x y hxy)
    unfold lowStep; rw [if_neg e3, e1, e2]
  · unfold upStep
    split_ifs with h
    · exact le_rfl
    · obtain ⟨l1, l2, _⟩ := loPt_spec hP hx
      obtain ⟨h1, h2, _⟩ := hiPt_spec hP hx
      exact le_supOn hf (hP.sub _ l1).1 (hP.sub _ h1).2 ⟨l2, h2⟩
  · rw [(step_integral hab hP hus).2]
    unfold upperSum
    refine chainSum_congr_consec P fun x y hxy => ?_
    obtain ⟨e1, e2, e3⟩ := lo_hi_of_consec hP hxy (hmid x y hxy)
    unfold upStep; rw [if_neg e3, e1, e2]

/-- Problem 26(a): an integrable `f` has step functions `s₁ ≤ f ≤ s₂` with
`∫ f - ∫ s₁ < ε` and `∫ s₂ - ∫ f < ε`. -/
theorem problem26_a {f : ℝ → ℝ} (hab : a < b) (hf : Integrable f a b) {ε : ℝ} (hε : 0 < ε) :
    (∃ s₁, IsStep s₁ a b ∧ (∀ x ∈ Icc a b, s₁ x ≤ f x) ∧ integral f a b - integral s₁ a b < ε) ∧
    (∃ s₂, IsStep s₂ a b ∧ (∀ x ∈ Icc a b, f x ≤ s₂ x) ∧ integral s₂ a b - integral f a b < ε) := by
  obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf ε hε
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lowStep_props hab hf.1 hP
  have := lower_le_integral hf hab hP
  have := integral_le_upper hf hab hP
  exact ⟨⟨_, ⟨P, hP, h1⟩, h2, by rw [h3]; linarith⟩, ⟨_, ⟨P, hP, h4⟩, h5, by rw [h6]; linarith⟩⟩

/-- Problem 26(b): if for every `ε > 0` there are step functions `s₁ ≤ f ≤ s₂` with
`∫ s₂ - ∫ s₁ < ε`, then `f` is integrable. -/
theorem problem26_b {f : ℝ → ℝ} (hab : a < b)
    (h : ∀ ε > 0, ∃ s₁ s₂, IsStep s₁ a b ∧ IsStep s₂ a b ∧ (∀ x ∈ Icc a b, s₁ x ≤ f x ∧ f x ≤ s₂ x) ∧
      integral s₂ a b - integral s₁ a b < ε) : Integrable f a b := by
  have hbdd : BddOn f a b := by
    obtain ⟨s₁, s₂, h₁, h₂, hle, _⟩ := h 1 one_pos
    obtain ⟨M₁, hM₁⟩ := (h₁.integrable hab).1
    obtain ⟨M₂, hM₂⟩ := (h₂.integrable hab).1
    refine ⟨max M₁ M₂, fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := (hle x hx).1; have := hM₁ x hx
      linarith [neg_abs_le (s₁ x), le_max_left M₁ M₂]
    · have := (hle x hx).2; have := hM₂ x hx
      linarith [le_abs_self (s₂ x), le_max_right M₁ M₂]
  refine ⟨hbdd, le_antisymm (sSup_le_sInf hbdd hab.le) ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨s₁, s₂, h₁, h₂, hle, hε⟩ := h _ (sub_pos.mpr hlt)
  obtain ⟨k1, _, k3⟩ := sandwich hab (h₁.integrable hab) (h₂.integrable hab) hbdd
    (fun x hx => (hle x hx).1) (fun x hx => (hle x hx).2)
  linarith

/-- Problem 26(c): the function of Problem 34 is not a step function, but
`∫₀¹ f = L(f, P)` (for every partition `P`). -/
theorem problem26_c : ¬ IsStep thomae 0 1 ∧ integral thomae 0 1 = lowerSum thomae {0, 1} := by
  refine ⟨?_, by rw [problem34.2, thomae_lower (isPartition_pair zero_le_one)]⟩
  rintro ⟨P, hP, hs⟩
  obtain ⟨x, y, hxy⟩ := exists_consec hP one_pos
  obtain ⟨c, hc⟩ := hs x y hxy
  obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hxy.2.2.1
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn hxy.2.2.1
  have e1 := hc r ⟨h1, h2⟩
  have e2 := hc q ⟨h3, h4⟩
  rw [thomae_irr fun ⟨q', hq'⟩ => hr ⟨q', hq'⟩] at e1
  have := (thomae_pos_iff (q : ℝ)).mpr ⟨q, rfl⟩
  linarith

/-- Consecutive points of a refinement lie between consecutive points of the coarser
partition. -/
theorem consec_refine {P Q : Finset ℝ} (hP : IsPartition P a b) (hPQ : P ⊆ Q) {x y : ℝ}
    (hQ : IsPartition Q a b) (hxy : Consec Q x y) :
    ∃ x' y', Consec P x' y' ∧ x' ≤ x ∧ y ≤ y' := by
  obtain ⟨hx, hy, hlt, hb⟩ := hxy
  have hxI := hQ.sub x hx
  have hyI := hQ.sub y hy
  obtain ⟨l1, l2, l3⟩ := loPt_spec hP hxI
  obtain ⟨h1, h2, h3⟩ := hiPt_spec hP hyI
  refine ⟨loPt P x, hiPt P y, ⟨l1, h1, by linarith, fun p hp => ?_⟩, l2, h2⟩
  by_contra hcon
  push_neg at hcon
  have hpx : x < p := by
    by_contra h; push_neg at h; linarith [l3 p hp h, hcon.1]
  have hpy : p < y := by
    by_contra h; push_neg at h; linarith [h3 p hp h, hcon.2]
  rcases hb p (hPQ hp) with h | h <;> linarith

theorem IsStepWith.refine {s : ℝ → ℝ} {P Q : Finset ℝ} (hP : IsPartition P a b) (hQ : IsPartition Q a b)
    (hPQ : P ⊆ Q) (hs : IsStepWith s P) : IsStepWith s Q := by
  intro x y hxy
  obtain ⟨x', y', hc, h1, h2⟩ := consec_refine hP hPQ hQ hxy
  obtain ⟨c, hc'⟩ := hs x' y' hc
  exact ⟨c, fun z hz => hc' z ⟨lt_of_le_of_lt h1 hz.1, lt_of_lt_of_le hz.2 h2⟩⟩

/-- Problem 28(a): the sum of two step functions is a step function. -/
theorem problem28_a {s₁ s₂ : ℝ → ℝ} (h₁ : IsStep s₁ a b) (h₂ : IsStep s₂ a b) :
    IsStep (fun x => s₁ x + s₂ x) a b := by
  obtain ⟨P₁, hP₁, hs₁⟩ := h₁
  obtain ⟨P₂, hP₂, hs₂⟩ := h₂
  have hQ := isPartition_union hP₁ hP₂
  refine ⟨P₁ ∪ P₂, hQ, fun x y hxy => ?_⟩
  obtain ⟨c₁, e₁⟩ := hs₁.refine hP₁ hQ Finset.subset_union_left x y hxy
  obtain ⟨c₂, e₂⟩ := hs₂.refine hP₂ hQ Finset.subset_union_right x y hxy
  exact ⟨c₁ + c₂, fun z hz => by simp only; rw [e₁ z hz, e₂ z hz]⟩

/-- Problem 28(b): `∫(s₁ + s₂) = ∫s₁ + ∫s₂` for step functions, proved directly from the
formula `∫ s = ∑ cᵢ (tᵢ - tᵢ₋₁)` on a common partition (without Theorem 5). -/
theorem problem28_b {s₁ s₂ : ℝ → ℝ} (hab : a < b) (h₁ : IsStep s₁ a b) (h₂ : IsStep s₂ a b) :
    integral (fun x => s₁ x + s₂ x) a b = integral s₁ a b + integral s₂ a b := by
  obtain ⟨P₁, hP₁, hs₁⟩ := h₁
  obtain ⟨P₂, hP₂, hs₂⟩ := h₂
  have hQ := isPartition_union hP₁ hP₂
  have k₁ := hs₁.refine hP₁ hQ Finset.subset_union_left
  have k₂ := hs₂.refine hP₂ hQ Finset.subset_union_right
  have k : IsStepWith (fun x => s₁ x + s₂ x) (P₁ ∪ P₂) := fun x y hxy => by
    obtain ⟨c₁, e₁⟩ := k₁ x y hxy
    obtain ⟨c₂, e₂⟩ := k₂ x y hxy
    exact ⟨c₁ + c₂, fun z hz => by simp only; rw [e₁ z hz, e₂ z hz]⟩
  rw [(step_integral hab hQ k).2, (step_integral hab hQ k₁).2, (step_integral hab hQ k₂).2,
    ← chainSum_add]
  exact chainSum_congr (fun x y => by ring) _

/-- Problem 28(c): Theorem 5 (`∫(f + g) = ∫f + ∫g`) from Problems 26 and 28(b). -/
theorem problem28_c {f g : ℝ → ℝ} (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    Integrable (fun x => f x + g x) a b ∧
      integral (fun x => f x + g x) a b = integral f a b + integral g a b := by
  have approx : ∀ ε > 0, ∃ s₁ s₂, IsStep s₁ a b ∧ IsStep s₂ a b ∧
      (∀ x ∈ Icc a b, s₁ x ≤ f x + g x ∧ f x + g x ≤ s₂ x) ∧
      integral f a b + integral g a b - ε < integral s₁ a b ∧
      integral s₂ a b < integral f a b + integral g a b + ε := by
    intro ε hε
    obtain ⟨⟨s₁, hs₁, hs₁f, hs₁ε⟩, ⟨s₂, hs₂, hs₂f, hs₂ε⟩⟩ := problem26_a hab hf (half_pos hε)
    obtain ⟨⟨t₁, ht₁, ht₁g, ht₁ε⟩, ⟨t₂, ht₂, ht₂g, ht₂ε⟩⟩ := problem26_a hab hg (half_pos hε)
    refine ⟨_, _, problem28_a hs₁ ht₁, problem28_a hs₂ ht₂,
      fun x hx => ⟨add_le_add (hs₁f x hx) (ht₁g x hx), add_le_add (hs₂f x hx) (ht₂g x hx)⟩, ?_, ?_⟩
    · rw [problem28_b hab hs₁ ht₁]; linarith
    · rw [problem28_b hab hs₂ ht₂]; linarith
  have hint : Integrable (fun x => f x + g x) a b := by
    refine problem26_b hab fun ε hε => ?_
    obtain ⟨s₁, s₂, h₁, h₂, hle, e₁, e₂⟩ := approx (ε / 2) (half_pos hε)
    exact ⟨s₁, s₂, h₁, h₂, hle, by linarith⟩
  refine ⟨hint, ?_⟩
  by_contra hne
  obtain ⟨s₁, s₂, h₁, h₂, hle, e₁, e₂⟩ := approx _ (abs_pos.mpr (sub_ne_zero.mpr hne))
  have l1 := integral_mono' hab (h₁.integrable hab) hint (fun x hx => (hle x hx).1)
  have l2 := integral_mono' hab hint (h₂.integrable hab) (fun x hx => (hle x hx).2)
  rcases abs_cases (integral (fun x => f x + g x) a b - (integral f a b + integral g a b)) with
    ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at e₁ e₂ <;> linarith

end Step


/-! ## Problem 27: continuous functions below and above an integrable function -/

/-- Any two distinct points of a partition are at least `γ > 0` apart. -/
theorem min_gap (P : Finset ℝ) : ∃ γ > 0, ∀ x ∈ P, ∀ y ∈ P, x < y → γ ≤ y - x := by
  set D := ((P ×ˢ P).filter (fun p : ℝ × ℝ => p.1 < p.2)).image (fun p => p.2 - p.1)
  have hmem : ∀ x ∈ P, ∀ y ∈ P, x < y → y - x ∈ D := fun x hx y hy hxy =>
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
  rcases D.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
    have := hmem x hx y hy hxy
    rw [he] at this; simp at this
  · refine ⟨D.min' hne, ?_, fun x hx y hy hxy => D.min'_le _ (hmem x hx y hy hxy)⟩
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (D.min'_mem hne)
    rw [← hpe]; exact sub_pos.mpr (Finset.mem_filter.mp hp).2

/-- The lower envelope `g(x) = inf {f(y) + K|x - y| : a ≤ y ≤ b}`: a continuous function
below `f`. -/
noncomputable def lowEnv (f : ℝ → ℝ) (a b K x : ℝ) : ℝ :=
  sInf ((fun y => f y + K * |x - y|) '' Icc a b)

section Env
variable {f : ℝ → ℝ} {a b K M : ℝ}

theorem env_bdd (hM : ∀ y ∈ Icc a b, |f y| ≤ M) (hK : 0 ≤ K) (x : ℝ) :
    BddBelow ((fun y => f y + K * |x - y|) '' Icc a b) :=
  ⟨-M, by
    rintro _ ⟨y, hy, rfl⟩
    have := hM y hy
    have : 0 ≤ K * |x - y| := by positivity
    linarith [neg_abs_le (f y)]⟩

theorem env_le (hM : ∀ y ∈ Icc a b, |f y| ≤ M) (hK : 0 ≤ K) {x : ℝ} (hx : x ∈ Icc a b) :
    lowEnv f a b K x ≤ f x :=
  (csInf_le (env_bdd hM hK x) ⟨x, hx, rfl⟩).trans (by simp)

theorem env_ge (hab : a ≤ b) (hM : ∀ y ∈ Icc a b, |f y| ≤ M) (hK : 0 ≤ K) (x : ℝ) :
    -M ≤ lowEnv f a b K x :=
  le_csInf ((nonempty_Icc.mpr hab).image _) (by
    rintro _ ⟨y, hy, rfl⟩
    have := hM y hy
    have : 0 ≤ K * |x - y| := by positivity
    linarith [neg_abs_le (f y)])

theorem env_lip (hab : a ≤ b) (hM : ∀ y ∈ Icc a b, |f y| ≤ M) (hK : 0 ≤ K) (x x' : ℝ) :
    lowEnv f a b K x ≤ lowEnv f a b K x' + K * |x - x'| := by
  have : lowEnv f a b K x - K * |x - x'| ≤ lowEnv f a b K x' := by
    apply le_csInf ((nonempty_Icc.mpr hab).image _)
    rintro _ ⟨y, hy, rfl⟩
    have h1 := csInf_le (env_bdd hM hK x) ⟨y, hy, rfl⟩
    have h2 : |x - y| ≤ |x - x'| + |x' - y| := abs_sub_le x x' y
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    simp only [lowEnv] at h1 ⊢
    linarith
  linarith

theorem env_cont (hab : a ≤ b) (hM : ∀ y ∈ Icc a b, |f y| ≤ M) (hK : 0 ≤ K) (x : ℝ) :
    Chapter06.ContinuousAtPoint (lowEnv f a b K) x := by
  intro ε hε
  refine ⟨ε / (K + 1), by positivity, fun y hy => ?_⟩
  have h1 := env_lip hab hM hK y x
  have h2 := env_lip hab hM hK x y
  rw [abs_sub_comm x y] at h2
  have h3 : K * |y - x| ≤ (K + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
  have h4 : (K + 1) * |y - x| < ε := by rw [lt_div_iff₀ (by positivity)] at hy; linarith
  rw [abs_lt]; constructor <;> linarith

theorem env_big (hM : ∀ y ∈ Icc a b, |f y| ≤ M) (hK : 0 ≤ K) {u v m η : ℝ} (hmf : ∀ z ∈ Icc u v, m ≤ f z)
    (hmM : m ≤ M) (hKη : 2 * M ≤ K * η) (hη : 0 ≤ η) {x : ℝ} (hx : x ∈ Icc (u + η) (v - η))
    (hab : a ≤ b) :
    m ≤ lowEnv f a b K x := by
  apply le_csInf ((nonempty_Icc.mpr hab).image _)
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyuv : y ∈ Icc u v
  · have := hmf y hyuv
    have : 0 ≤ K * |x - y| := by positivity
    linarith
  · have hfar : η ≤ |x - y| := by
      simp only [mem_Icc, not_and_or, not_le] at hyuv
      rcases hyuv with h | h
      · rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
      · rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
    have := mul_le_mul_of_nonneg_left hfar hK
    have := hM y hy
    linarith [neg_abs_le (f y)]

end Env

/-- Problem 27, lower half: a continuous `g ≤ f` with `∫ f - ∫ g < ε`. -/
theorem exists_cont_below {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ x, Chapter06.ContinuousAtPoint g x) ∧ (∀ x ∈ Icc a b, g x ≤ f x) ∧
      integral f a b - integral g a b < ε := by
  obtain ⟨M₀, hM₀⟩ := hf.1
  set M := |M₀| + 1
  have hMpos : 0 < M := by positivity
  have hM : ∀ y ∈ Icc a b, |f y| ≤ M := fun y hy =>
    (hM₀ y hy).trans (by linarith [le_abs_self M₀])
  obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf (ε / 2) (by linarith)
  have hIU := integral_le_upper hf hab hP
  obtain ⟨γ, hγ, hgap⟩ := min_gap P
  set θ := min (1 / 4) (ε / (8 * M * (b - a)))
  have hba' : 0 < b - a := by linarith
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 4 := min_le_left _ _
  have hθ2 : θ ≤ ε / (8 * M * (b - a)) := min_le_right _ _
  set η := θ * γ
  have hη0 : 0 < η := mul_pos hθ hγ
  set K := 2 * M / η
  have hK : 0 ≤ K := by positivity
  have hKη : 2 * M ≤ K * η := by simp only [K]; rw [div_mul_cancel₀ _ hη0.ne']
  set g := lowEnv f a b K
  have hgc : ∀ x, Chapter06.ContinuousAtPoint g x := env_cont hab.le hM hK
  have hgint : ∀ u v, u < v → Integrable g u v := fun u v h => theorem3 h fun x _ => hgc x
  refine ⟨g, hgc, fun x hx => env_le hM hK hx, ?_⟩
  have piece : ∀ x y, Consec P x y →
      infOn f x y * (y - x) + -(4 * M * θ * (y - x)) ≤ integral g x y := by
    intro u v huv
    obtain ⟨hu, hv, hlt, _⟩ := huv
    have huI := hP.sub u hu
    have hvI := hP.sub v hv
    have hγuv : γ ≤ v - u := hgap u hu v hv hlt
    have hη : η ≤ θ * (v - u) := mul_le_mul_of_nonneg_left hγuv hθ.le
    have hη4 : η ≤ (v - u) / 4 := hη.trans (by nlinarith)
    set m := infOn f u v
    have hmf : ∀ z ∈ Icc u v, m ≤ f z := fun z hz => infOn_le hf.1 huI.1 hvI.2 hz
    have hmM : m ≤ M := (hmf u ⟨le_rfl, hlt.le⟩).trans ((le_abs_self _).trans (hM u huI))
    have hIuv := hgint u v hlt
    have e1 := Chapter14.add_sorted hIuv le_rfl (show u ≤ u + η by linarith)
      (show u + η ≤ v by linarith) le_rfl
    have e2 := Chapter14.add_sorted hIuv (show u ≤ u + η by linarith)
      (show u + η ≤ v - η by linarith) (show v - η ≤ v by linarith) le_rfl
    have hgM : ∀ z ∈ Icc a b, g z ≤ M := fun z hz =>
      (env_le hM hK hz).trans ((le_abs_self _).trans (hM z hz))
    have b1 := (theorem7 (show u < u + η by linarith) (hgint _ _ (by linarith)) (m := -M) (M := M)
      (fun z _ => env_ge hab.le hM hK z)
      (fun z hz => hgM z ⟨huI.1.trans hz.1, hz.2.trans (by linarith [hvI.2])⟩)).1
    have b2 := (theorem7 (show u + η < v - η by linarith) (hgint _ _ (by linarith)) (m := m) (M := M)
      (fun z hz => env_big hM hK hmf hmM hKη hη0.le hz hab.le)
      (fun z hz => hgM z ⟨by linarith [huI.1, hz.1], by linarith [hvI.2, hz.2]⟩)).1
    have b3 := (theorem7 (show v - η < v by linarith) (hgint _ _ (by linarith)) (m := -M) (M := M)
      (fun z _ => env_ge hab.le hM hK z)
      (fun z hz => hgM z ⟨by linarith [huI.1, hz.1], hz.2.trans hvI.2⟩)).1
    have hm' : -M ≤ m := le_infOn hlt.le fun z hz => by
      have := hM z ⟨huI.1.trans hz.1, hz.2.trans hvI.2⟩; linarith [neg_abs_le (f z)]
    have : 4 * M * η ≤ 4 * M * θ * (v - u) := by nlinarith
    nlinarith
  have hsum : lowerSum f P - 4 * M * θ * (b - a) ≤ integral g a b := by
    rw [(integral_chain hP hab (fun x y hxy => hgint x y hxy.2.2.1)).2]
    have h1 := chainSum_le_consec P piece
    rw [chainSum_add, chainSum_neg, chainSum_width hP] at h1
    unfold lowerSum
    linarith
  have hθε : 4 * M * θ * (b - a) ≤ ε / 2 := by
    have hba : 0 < b - a := by linarith
    calc 4 * M * θ * (b - a) ≤ 4 * M * (ε / (8 * M * (b - a))) * (b - a) := by gcongr
      _ = ε / 2 := by field_simp; ring
  linarith

/-- Problem 27: if `f` is integrable on `[a, b]`, then for any `ε > 0` there are continuous
functions `g ≤ f ≤ h` with `∫ₐᵇ h - ∫ₐᵇ g < ε`. -/
theorem problem27 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g h : ℝ → ℝ, (∀ x, Chapter06.ContinuousAtPoint g x) ∧ (∀ x, Chapter06.ContinuousAtPoint h x) ∧
      (∀ x ∈ Icc a b, g x ≤ f x ∧ f x ≤ h x) ∧ integral h a b - integral g a b < ε := by
  obtain ⟨g, hgc, hgf, hgε⟩ := exists_cont_below hab hf (half_pos hε)
  have hnf := theorem6 hab hf (-1)
  obtain ⟨k, hkc, hkf, hkε⟩ := exists_cont_below hab hnf.1 (half_pos hε)
  have hkint : Integrable k a b := theorem3 hab fun x _ => hkc x
  have hh := theorem6 hab hkint (-1)
  refine ⟨g, fun x => -1 * k x, hgc, fun x => Chapter06.theorem1_mul
    (Chapter06.const_continuous _ _) (hkc x), fun x hx => ⟨hgf x hx, ?_⟩, ?_⟩
  · have := hkf x hx; simp only at this ⊢; linarith
  · rw [hh.2]; rw [hnf.2] at hkε; linarith

/-! ## Appendix, Theorem 1 for integrable functions -/

theorem meshLT_mono {δ δ' : ℝ} (h : δ ≤ δ') : ∀ l : List ℝ, MeshLT δ l → MeshLT δ' l := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons x t ih =>
    intro hm
    cases t with
    | nil => trivial
    | cons y r => exact ⟨lt_of_lt_of_le hm.1 h, ih hm.2⟩

/-- **Theorem 1 of the Appendix**, in general: if `f` is integrable on `[a, b]`, Riemann sums
over partitions with all `tᵢ - tᵢ₋₁ < δ` are within `ε` of `∫ₐᵇ f` (via Problem 27). -/
theorem riemann_sums_integrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) →
        |chainSum (fun x y => f (τ x y) * (y - x)) (pts P) - integral f a b| < ε := by
  intro ε hε
  obtain ⟨g, h, hgc, hhc, hle, hgh⟩ := problem27 hab hf (show 0 < ε / 3 by linarith)
  have hgi : Integrable g a b := theorem3 hab fun x _ => hgc x
  have hhi : Integrable h a b := theorem3 hab fun x _ => hhc x
  obtain ⟨δ₁, hδ₁, h₁⟩ := riemann_sums hab (fun x _ => hgc x) (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := riemann_sums hab (fun x _ => hhc x) (ε / 3) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hm τ hτ => ?_⟩
  have e₁ := h₁ P hP (meshLT_mono (min_le_left _ _) _ hm) τ hτ
  have e₂ := h₂ P hP (meshLT_mono (min_le_right _ _) _ hm) τ hτ
  have s₁ : chainSum (fun x y => g (τ x y) * (y - x)) (pts P) ≤
      chainSum (fun x y => f (τ x y) * (y - x)) (pts P) :=
    chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (hle _ ⟨hx.trans (hτ x y hxy.le).1, (hτ x y hxy.le).2.trans hy⟩).1 (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
  have s₂ : chainSum (fun x y => f (τ x y) * (y - x)) (pts P) ≤
      chainSum (fun x y => h (τ x y) * (y - x)) (pts P) :=
    chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (hle _ ⟨hx.trans (hτ x y hxy.le).1, (hτ x y hxy.le).2.trans hy⟩).2 (by linarith))
      _ (pts_pairwise P) (pts_sub hP)
  have i₁ := problem13_b hab hf hgi (fun x hx => (hle x hx).1)
  have i₂ := problem13_b hab hhi hf (fun x hx => (hle x hx).2)
  rw [abs_lt] at e₁ e₂ ⊢
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]

/-! ## Appendix, Problems 1, 2 and 5 -/

/-- Appendix, Problem 1: `∑ f(xᵢ) g(uᵢ)(tᵢ - tᵢ₋₁)` is within `ε` of `∫ₐᵇ fg` when all
`tᵢ - tᵢ₋₁` are small enough, for continuous `f`, `g`. -/
theorem appendix_problem1 {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : Chapter07.ContinuousOnIcc f a b) (hgc : Chapter07.ContinuousOnIcc g a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ σ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) → (∀ x y, x ≤ y → σ x y ∈ Icc x y) →
        |chainSum (fun x y => f (τ x y) * g (σ x y) * (y - x)) (pts P) -
          integral (fun x => f x * g x) a b| < ε := by
  intro ε hε
  have hfgc : Chapter07.ContinuousOnIcc (fun x => f x * g x) a b := fun x hx =>
    Chapter06.theorem1_mul (hfc x hx) (hgc x hx)
  obtain ⟨δ₁, hδ₁, h₁⟩ := riemann_sums hab hfgc (ε / 2) (by linarith)
  obtain ⟨M₀, hM₀⟩ := bddOn_of_cont hab.le hfc
  set M := |M₀| + 1
  have hM : ∀ x ∈ Icc a b, |f x| ≤ M := fun x hx => (hM₀ x hx).trans (by linarith [le_abs_self M₀])
  have hMpos : 0 < M := by positivity
  have hba : 0 < b - a := by linarith
  set η := ε / (4 * M * (b - a))
  have hη : 0 < η := by positivity
  obtain ⟨δ₂, hδ₂, h₂⟩ := Chapter08.appendix_theorem1 hab.le hgc η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hm τ σ hτ hσ => ?_⟩
  have e₁ := h₁ P hP (meshLT_mono (min_le_left _ _) _ hm) τ hτ
  have term : ∀ x y, a ≤ x → x < y → y ≤ b → y - x < min δ₁ δ₂ →
      |f (τ x y) * g (σ x y) * (y - x) - f (τ x y) * g (τ x y) * (y - x)| ≤ M * η * (y - x) := by
    intro x y hx hxy hy hδ
    have ht := hτ x y hxy.le
    have hs := hσ x y hxy.le
    have htI : τ x y ∈ Icc a b := ⟨hx.trans ht.1, ht.2.trans hy⟩
    have hsI : σ x y ∈ Icc a b := ⟨hx.trans hs.1, hs.2.trans hy⟩
    have hclose : |σ x y - τ x y| < δ₂ := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2, min_le_right δ₁ δ₂]
    have hg := (h₂ _ hsI _ htI hclose).le
    rw [show f (τ x y) * g (σ x y) * (y - x) - f (τ x y) * g (τ x y) * (y - x) =
      f (τ x y) * (g (σ x y) - g (τ x y)) * (y - x) by ring, abs_mul, abs_mul,
      abs_of_pos (show 0 < y - x by linarith)]
    have := mul_le_mul (hM _ htI) hg (abs_nonneg _) (by linarith)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hup := chainSum_le_mesh (φ := fun x y => f (τ x y) * g (σ x y) * (y - x))
    (ψ := fun x y => f (τ x y) * g (τ x y) * (y - x) + M * η * (y - x))
    (fun x y hx hxy hy hδ => by have := term x y hx hxy hy hδ; rw [abs_le] at this; linarith)
    _ (pts_pairwise P) (pts_sub hP) hm
  have hlo := chainSum_le_mesh (ψ := fun x y => f (τ x y) * g (σ x y) * (y - x))
    (φ := fun x y => f (τ x y) * g (τ x y) * (y - x) + -(M * η * (y - x)))
    (fun x y hx hxy hy hδ => by have := term x y hx hxy hy hδ; rw [abs_le] at this; linarith)
    _ (pts_pairwise P) (pts_sub hP) hm
  rw [chainSum_add, chainSum_width hP] at hup
  rw [chainSum_add, chainSum_neg, chainSum_width hP] at hlo
  have hMη : M * η * (b - a) = ε / 4 := by
    have := hMpos.ne'; have := hba.ne'
    simp only [η]; field_simp; try ring
  have e₁' : |chainSum (fun x y => f (τ x y) * g (τ x y) * (y - x)) (pts P) -
      integral (fun x => f x * g x) a b| < ε / 2 := e₁
  rw [abs_lt] at e₁' ⊢
  constructor <;> linarith [e₁'.1, e₁'.2]

/-- `|√s - √t| ≤ √|s - t|` for `s, t ≥ 0`. -/
theorem abs_sqrt_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.sqrt s - Real.sqrt t| ≤ Real.sqrt |s - t| := by
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]; exact this ht hs (not_le.mp hst).le
  have h1 : Real.sqrt t ≤ Real.sqrt s := Real.sqrt_le_sqrt hst
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hst)]
  have key : Real.sqrt s ≤ Real.sqrt t + Real.sqrt (s - t) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt ht
    have e2 := Real.sq_sqrt (sub_nonneg.mpr hst)
    nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg (s - t)]
  linarith

/-- Appendix, Problem 2: for continuous nonnegative `f`, `g`, the sums
`∑ √(f(xᵢ) + g(uᵢ)) (tᵢ - tᵢ₋₁)` are within `ε` of `∫ₐᵇ √(f + g)` when all
`tᵢ - tᵢ₋₁` are small enough. -/
theorem appendix_problem2 {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : Chapter07.ContinuousOnIcc f a b) (hgc : Chapter07.ContinuousOnIcc g a b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ σ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) → (∀ x y, x ≤ y → σ x y ∈ Icc x y) →
        |chainSum (fun x y => Real.sqrt (f (τ x y) + g (σ x y)) * (y - x)) (pts P) -
          integral (fun x => Real.sqrt (f x + g x)) a b| < ε := by
  intro ε hε
  have hsc : Chapter07.ContinuousOnIcc (fun x => Real.sqrt (f x + g x)) a b := fun x hx =>
    Chapter06.theorem2 (Chapter06.theorem1_add (hfc x hx) (hgc x hx))
      (Bridge.of_continuousAt Real.continuous_sqrt.continuousAt)
  obtain ⟨δ₁, hδ₁, h₁⟩ := riemann_sums hab hsc (ε / 2) (by linarith)
  have hba : 0 < b - a := by linarith
  set κ := ε / (4 * (b - a))
  have hκ : 0 < κ := by positivity
  obtain ⟨δ₂, hδ₂, h₂⟩ := Chapter08.appendix_theorem1 hab.le hgc (κ ^ 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hP hm τ σ hτ hσ => ?_⟩
  have e₁ := h₁ P hP (meshLT_mono (min_le_left _ _) _ hm) τ hτ
  have term : ∀ x y, a ≤ x → x < y → y ≤ b → y - x < min δ₁ δ₂ →
      |Real.sqrt (f (τ x y) + g (σ x y)) * (y - x) - Real.sqrt (f (τ x y) + g (τ x y)) * (y - x)|
        ≤ κ * (y - x) := by
    intro x y hx hxy hy hδ
    have ht := hτ x y hxy.le
    have hs := hσ x y hxy.le
    have htI : τ x y ∈ Icc a b := ⟨hx.trans ht.1, ht.2.trans hy⟩
    have hsI : σ x y ∈ Icc a b := ⟨hx.trans hs.1, hs.2.trans hy⟩
    have hclose : |σ x y - τ x y| < δ₂ := by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2, min_le_right δ₁ δ₂]
    have hg := h₂ _ hsI _ htI hclose
    have hsq := abs_sqrt_sub_le (add_nonneg (hf0 _ htI) (hg0 _ hsI)) (add_nonneg (hf0 _ htI) (hg0 _ htI))
    have e : f (τ x y) + g (σ x y) - (f (τ x y) + g (τ x y)) = g (σ x y) - g (τ x y) := by ring
    rw [e] at hsq
    have hsq2 : Real.sqrt |g (σ x y) - g (τ x y)| ≤ κ := by
      rw [Real.sqrt_le_left hκ.le]; exact hg.le
    rw [← sub_mul, abs_mul, abs_of_pos (show 0 < y - x by linarith)]
    exact mul_le_mul_of_nonneg_right (hsq.trans hsq2) (by linarith)
  have hup := chainSum_le_mesh (φ := fun x y => Real.sqrt (f (τ x y) + g (σ x y)) * (y - x))
    (ψ := fun x y => Real.sqrt (f (τ x y) + g (τ x y)) * (y - x) + κ * (y - x))
    (fun x y hx hxy hy hδ => by have := term x y hx hxy hy hδ; rw [abs_le] at this; linarith)
    _ (pts_pairwise P) (pts_sub hP) hm
  have hlo := chainSum_le_mesh (ψ := fun x y => Real.sqrt (f (τ x y) + g (σ x y)) * (y - x))
    (φ := fun x y => Real.sqrt (f (τ x y) + g (τ x y)) * (y - x) + -(κ * (y - x)))
    (fun x y hx hxy hy hδ => by have := term x y hx hxy hy hδ; rw [abs_le] at this; linarith)
    _ (pts_pairwise P) (pts_sub hP) hm
  rw [chainSum_add, chainSum_width hP] at hup
  rw [chainSum_add, chainSum_neg, chainSum_width hP] at hlo
  have hκ' : κ * (b - a) = ε / 4 := by
    have := hba.ne'
    simp only [κ]; field_simp; try ring
  have e₁' : |chainSum (fun x y => Real.sqrt (f (τ x y) + g (τ x y)) * (y - x)) (pts P) -
      integral (fun x => Real.sqrt (f x + g x)) a b| < ε / 2 := e₁
  rw [abs_lt] at e₁' ⊢
  constructor <;> linarith [e₁'.1, e₁'.2]

/-- The partition into `n` equal pieces has mesh `(b - a)/n`. -/
theorem meshLT_unif {a b δ : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (hδ : (b - a) / n < δ) :
    MeshLT δ (pts (unifPart a b n)) := by
  rw [pts_unifPart hab hn, List.range_eq_range']
  set t := fun i : ℕ => a + i * ((b - a) / n)
  have hstep : ∀ i : ℕ, t (i + 1) - t i < δ := fun i => by
    simp only [t]; push_cast; linarith
  have key : ∀ m k : ℕ, MeshLT δ ((List.range' k (m + 1)).map t) := by
    intro m
    induction m with
    | zero => intro k; simp [MeshLT]
    | succ m ih =>
      intro k
      rw [List.range'_succ, List.map_cons]
      have e : (List.range' (k + 1) (m + 1)).map t = t (k + 1) :: (List.range' (k + 1 + 1) m).map t := by
        rw [List.range'_succ, List.map_cons]
      rw [e]
      refine ⟨by simpa using hstep k, ?_⟩
      rw [← e]; exact ih (k + 1)
  exact key n 0

/-- Appendix, Problem 5: the Cauchy–Schwarz inequality follows from the Schwarz inequality
`(∑ xᵢyᵢ)² ≤ ∑ xᵢ² ∑ yᵢ²` applied to Riemann sums, by Theorem 1. -/
theorem appendix_problem5 {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hg : Integrable g a b) :
    integral (fun x => f x * g x) a b ^ 2 ≤
      integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b := by
  set S : (ℝ → ℝ) → ℕ → ℝ := fun F n => chainSum (fun x y => F x * (y - x)) (pts (unifPart a b n))
  -- the Riemann sums (left endpoints) converge
  have hconv : ∀ F : ℝ → ℝ, Integrable F a b →
      Filter.Tendsto (fun n => S F n) Filter.atTop (nhds (integral F a b)) := by
    intro F hF
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hR⟩ := riemann_sums_integrable hab hF ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hba : 0 < b - a := by linarith
    have hNpos : (0:ℝ) < N := lt_trans (by positivity) hN
    have hnpos : (0:ℝ) < n := hNpos.trans_le (by exact_mod_cast hn)
    have hn0 : 0 < n := by exact_mod_cast hnpos
    have hmesh : (b - a) / n < δ := by
      rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [Real.dist_eq]
    exact hR _ (isPartition_unif hab hn0) (meshLT_unif hab hn0 hmesh) (fun x _ => x)
      (fun x y hxy => ⟨le_rfl, hxy⟩)
  have hfg := hconv _ (problem38 hab hf hg)
  have hff := hconv _ (problem38 hab hf hf)
  have hgg := hconv _ (problem38 hab hg hg)
  -- the Schwarz inequality for each Riemann sum
  have hsch : ∀ n, S (fun x => f x * g x) n ^ 2 - S (fun x => f x * f x) n * S (fun x => g x * g x) n ≤ 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [S]
      have hpts : pts (unifPart a b 0) = [a] := by
        apply pts_eq_of (by simp)
        simp [unifPart]
      rw [hpts]; simp
    · simp only [S]
      rw [chainSum_unif _ hab hn, chainSum_unif _ hab hn, chainSum_unif _ hab hn]
      set h := (b - a) / n
      set u := fun i : ℕ => a + i * h
      have e : ∀ F : ℝ → ℝ, ∑ i ∈ Finset.range n, F (a + i * h) * (a + (i + 1 : ℕ) * h - (a + i * h)) =
          h * ∑ i ∈ Finset.range n, F (u i) := fun F => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [u]; push_cast; ring
      have e1 := e (fun x => f x * g x)
      have e2' := e (fun x => f x * f x)
      have e3 := e (fun x => g x * g x)
      rw [e1, e2', e3]
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun i => f (u i)) (fun i => g (u i))
      have e2 : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n, F i ^ 2 = ∑ i ∈ Finset.range n, F i * F i :=
        fun F => Finset.sum_congr rfl fun i _ => sq (F i)
      rw [e2 (fun i => f (u i)), e2 (fun i => g (u i))] at this
      have hh : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
  have hlim := (hfg.pow 2).sub (hff.mul hgg)
  have := le_of_tendsto' hlim hsch
  linarith


/-! ## Problem 25: the length of a graph -/

/-- The triangle inequality in the plane (Problem 4-9). -/
theorem sqrt_triangle (p q r s : ℝ) :
    Real.sqrt ((p + r) ^ 2 + (q + s) ^ 2) ≤ Real.sqrt (p ^ 2 + q ^ 2) + Real.sqrt (r ^ 2 + s ^ 2) := by
  have hA := Real.sq_sqrt (show 0 ≤ p ^ 2 + q ^ 2 by positivity)
  have hB := Real.sq_sqrt (show 0 ≤ r ^ 2 + s ^ 2 by positivity)
  have hprod : p * r + q * s ≤ Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (r ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p * s - q * r)]))
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The strict triangle inequality when the two vectors are not parallel. -/
theorem sqrt_triangle_strict {p q r s : ℝ} (h : p * s ≠ q * r) :
    Real.sqrt ((p + r) ^ 2 + (q + s) ^ 2) < Real.sqrt (p ^ 2 + q ^ 2) + Real.sqrt (r ^ 2 + s ^ 2) := by
  have hA := Real.sq_sqrt (show 0 ≤ p ^ 2 + q ^ 2 by positivity)
  have hB := Real.sq_sqrt (show 0 ≤ r ^ 2 + s ^ 2 by positivity)
  have hd : 0 < (p * s - q * r) ^ 2 := by
    have : p * s - q * r ≠ 0 := sub_ne_zero.mpr h
    positivity
  have hprod : p * r + q * s < Real.sqrt (p ^ 2 + q ^ 2) * Real.sqrt (r ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine lt_of_le_of_lt (le_abs_self _) ((Real.lt_sqrt (abs_nonneg _)).mpr ?_)
    rw [sq_abs]; nlinarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  nlinarith

/-- `ℓ(f, P) = ∑ √((tᵢ - tᵢ₋₁)² + (f(tᵢ) - f(tᵢ₋₁))²)`, the length of the inscribed
polygon. -/
noncomputable def polyLen (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  chainSum (fun x y => Real.sqrt ((y - x) ^ 2 + (f y - f x) ^ 2)) (pts P)

def polyLens (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := {s | ∃ P, IsPartition P a b ∧ s = polyLen f P}

/-- The length of `f` on `[a, b]`: `sup {ℓ(f, P)}`. -/
noncomputable def arcLength (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (polyLens f a b)

section P25
variable {f : ℝ → ℝ} {a b : ℝ}

/-- Refining a partition lengthens the inscribed polygon. -/
theorem polyLen_refine {P Q : Finset ℝ} (hP : IsPartition P a b) (hQ : IsPartition Q a b)
    (hPQ : P ⊆ Q) : polyLen f P ≤ polyLen f Q := by
  unfold polyLen
  refine chainSum_refine (fun x u y _ _ _ _ => ?_) _ hP hQ hPQ rfl
  have := sqrt_triangle (u - x) (f u - f x) (y - u) (f y - f u)
  simp only [show u - x + (y - u) = y - x by ring, show f u - f x + (f y - f u) = f y - f x by ring]
    at this
  exact this

/-- Problem 25(a): the length of a linear function is the distance between the endpoints. -/
theorem problem25_a (hab : a < b) {m k : ℝ} (hf : ∀ x ∈ Icc a b, f x = m * x + k) :
    BddAbove (polyLens f a b) ∧
      arcLength f a b = Real.sqrt ((b - a) ^ 2 + (f b - f a) ^ 2) := by
  have hall : ∀ P, IsPartition P a b → polyLen f P = Real.sqrt ((b - a) ^ 2 + (f b - f a) ^ 2) := by
    intro P hP
    have hterm : ∀ x y, a ≤ x → x < y → y ≤ b →
        Real.sqrt ((y - x) ^ 2 + (f y - f x) ^ 2) = Real.sqrt (1 + m ^ 2) * (y - x) := by
      intro x y hx hxy hy
      rw [hf x ⟨hx, hxy.le.trans hy⟩, hf y ⟨hx.trans hxy.le, hy⟩]
      rw [show (y - x) ^ 2 + (m * y + k - (m * x + k)) ^ 2 = (1 + m ^ 2) * (y - x) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    unfold polyLen
    rw [chainSum_congr_on hterm _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
    rw [(hterm a b le_rfl hab le_rfl).symm]
  have hset : polyLens f a b = {Real.sqrt ((b - a) ^ 2 + (f b - f a) ^ 2)} := by
    ext s
    simp only [polyLens, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩; exact hall P hP
    · rintro rfl; exact ⟨_, isPartition_pair hab.le, (hall _ (isPartition_pair hab.le)).symm⟩
  refine ⟨by rw [hset]; exact bddAbove_singleton, by rw [arcLength, hset, csSup_singleton]⟩

theorem pts_triple {a t b : ℝ} (hat : a < t) (htb : t < b) : pts {a, t, b} = [a, t, b] :=
  pts_eq_of (by simp [hat, htb, hat.trans htb]) (by
    simp [hat.ne, htb.ne, (hat.trans htb).ne]; rfl)

/-- Problem 25(b): if `f` is not linear on `[a, b]`, some `P = {a, t, b}` has `ℓ(f, P)`
greater than the distance from `(a, f(a))` to `(b, f(b))`. -/
theorem problem25_b (hab : a < b)
    (hnl : ¬ ∀ x ∈ Icc a b, f x = f a + (f b - f a) / (b - a) * (x - a)) :
    ∃ t ∈ Ioo a b, Real.sqrt ((b - a) ^ 2 + (f b - f a) ^ 2) < polyLen f {a, t, b} := by
  push_neg at hnl
  obtain ⟨t, ht, hne⟩ := hnl
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hta : t ≠ a := fun h => hne (by rw [h]; ring)
  have htb : t ≠ b := fun h => hne (by rw [h]; field_simp; ring)
  have ht' : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
  refine ⟨t, ht', ?_⟩
  unfold polyLen
  rw [pts_triple ht'.1 ht'.2]
  simp only [chainSum_cons_cons, chainSum_single, add_zero]
  have hns : (t - a) * (f b - f t) ≠ (f t - f a) * (b - t) := by
    intro h
    apply hne
    field_simp
    linear_combination -h
  have := sqrt_triangle_strict hns
  simp only [show t - a + (b - t) = b - a by ring, show f t - f a + (f b - f t) = f b - f a by ring]
    at this
  exact this

/-- Problem 25(c): among all `f` on `[a, b]` with `f(a) = c`, `f(b) = d` (and a length), the
linear function has the least length, strictly unless `f` is linear. -/
theorem problem25_c (hab : a < b) {c d : ℝ} (hfa : f a = c) (hfb : f b = d)
    (hbdd : BddAbove (polyLens f a b)) :
    arcLength (fun x => c + (d - c) / (b - a) * (x - a)) a b ≤ arcLength f a b ∧
      ((¬ ∀ x ∈ Icc a b, f x = c + (d - c) / (b - a) * (x - a)) →
        arcLength (fun x => c + (d - c) / (b - a) * (x - a)) a b < arcLength f a b) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hlin := problem25_a (f := fun x => c + (d - c) / (b - a) * (x - a)) hab
    (m := (d - c) / (b - a)) (k := c - (d - c) / (b - a) * a) (fun x _ => by ring)
  have hends : (fun x => c + (d - c) / (b - a) * (x - a)) b - (fun x => c + (d - c) / (b - a) * (x - a)) a
      = d - c := by simp only; field_simp; ring
  rw [hlin.2, hends]
  have hpl : polyLen f {a, b} = Real.sqrt ((b - a) ^ 2 + (d - c) ^ 2) := by
    unfold polyLen
    rw [show pts {a, b} = [a, b] from pts_eq_of (by simp [hab]) (by simp [hab.ne]; rfl)]
    simp [hfa, hfb]
  have hpair : Real.sqrt ((b - a) ^ 2 + (d - c) ^ 2) ≤ arcLength f a b :=
    calc Real.sqrt ((b - a) ^ 2 + (d - c) ^ 2) = polyLen f {a, b} := hpl.symm
      _ ≤ arcLength f a b := le_csSup hbdd ⟨_, isPartition_pair hab.le, rfl⟩
  refine ⟨hpair, fun hnl => ?_⟩
  have hnl' : ¬ ∀ x ∈ Icc a b, f x = f a + (f b - f a) / (b - a) * (x - a) := by
    rw [hfa, hfb]; exact hnl
  obtain ⟨t, ht, hlt⟩ := problem25_b hab hnl'
  rw [hfa, hfb] at hlt
  have hP : IsPartition {a, t, b} a b :=
    ⟨by simp, by simp, fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨ht.1.le, ht.2.le⟩
      · exact ⟨hab.le, le_rfl⟩⟩
  exact lt_of_lt_of_le hlt (le_csSup hbdd ⟨_, hP, rfl⟩)

/-- Problem 25(d): if `f'` exists and is bounded on `[a, b]`, then
`L(√(1 + f'²), P) ≤ ℓ(f, P) ≤ U(√(1 + f'²), P)`. -/
theorem problem25_d {f' : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint f x (f' x))
    (hb : BddOn (fun x => Real.sqrt (1 + f' x ^ 2)) a b) {P : Finset ℝ} (hP : IsPartition P a b) :
    lowerSum (fun x => Real.sqrt (1 + f' x ^ 2)) P ≤ polyLen f P ∧
      polyLen f P ≤ upperSum (fun x => Real.sqrt (1 + f' x ^ 2)) P := by
  have hterm : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ ξ ∈ Icc x y,
      Real.sqrt ((y - x) ^ 2 + (f y - f x) ^ 2) = Real.sqrt (1 + f' ξ ^ 2) * (y - x) := by
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := Chapter11.mvt_of_deriv_Icc hxy
      (fun t ht => hd t ⟨hx.trans ht.1, ht.2.trans hy⟩)
    refine ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
    rw [h, show (y - x) ^ 2 + (f' ξ * (y - x)) ^ 2 = (1 + f' ξ ^ 2) * (y - x) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  constructor
  · apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := hterm x y hx hxy hy
    rw [h]
    exact mul_le_mul_of_nonneg_right (infOn_le hb hx hy hξ) (by linarith)
  · apply chainSum_le _ _ (pts_pairwise P) (pts_sub hP)
    intro x y hx hxy hy
    obtain ⟨ξ, hξ, h⟩ := hterm x y hx hxy hy
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_supOn hb hx hy hξ) (by linarith)

/-- Problem 25(e), (f): `sup L(√(1 + f'²), P) ≤ sup ℓ(f, P) ≤ inf U(√(1 + f'²), P)`; hence the
length is `∫ₐᵇ √(1 + f'²)` when this is integrable. -/
theorem problem25_ef (hab : a < b) {f' : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint f x (f' x))
    (hb : BddOn (fun x => Real.sqrt (1 + f' x ^ 2)) a b) :
    BddAbove (polyLens f a b) ∧
    sSup (lowerSums (fun x => Real.sqrt (1 + f' x ^ 2)) a b) ≤ arcLength f a b ∧
    arcLength f a b ≤ sInf (upperSums (fun x => Real.sqrt (1 + f' x ^ 2)) a b) := by
  set g := fun x => Real.sqrt (1 + f' x ^ 2)
  -- (f): every `ℓ(f, P')` is below every `U(g, P'')`
  have key : ∀ P Q, IsPartition P a b → IsPartition Q a b → polyLen f P ≤ upperSum g Q := by
    intro P Q hP hQ
    have hR := isPartition_union hP hQ
    have h1 := polyLen_refine (f := f) hP hR Finset.subset_union_left
    have h2 := (problem25_d hd hb hR).2
    have h3 := (lemma_refine hb hQ hR Finset.subset_union_right).2
    linarith
  have hbdd : BddAbove (polyLens f a b) :=
    ⟨upperSum g {a, b}, by rintro _ ⟨P, hP, rfl⟩; exact key P _ hP (isPartition_pair hab.le)⟩
  have hne : (polyLens f a b).Nonempty := ⟨_, _, isPartition_pair hab.le, rfl⟩
  refine ⟨hbdd, ?_, ?_⟩
  · -- (e)
    apply csSup_le (lowerSums_nonempty hab.le)
    rintro _ ⟨P, hP, rfl⟩
    exact (problem25_d hd hb hP).1.trans (le_csSup hbdd ⟨P, hP, rfl⟩)
  · apply csSup_le hne
    rintro _ ⟨P, hP, rfl⟩
    exact le_csInf (upperSums_nonempty hab.le) (by rintro _ ⟨Q, hQ, rfl⟩; exact key P Q hP hQ)

/-- Problem 25(f): the length of `f` on `[a, b]` is `∫ₐᵇ √(1 + (f')²)` if this is integrable. -/
theorem problem25_f (hab : a < b) {f' : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint f x (f' x))
    (hint : Integrable (fun x => Real.sqrt (1 + f' x ^ 2)) a b) :
    arcLength f a b = integral (fun x => Real.sqrt (1 + f' x ^ 2)) a b := by
  obtain ⟨_, h1, h2⟩ := problem25_ef hab hd hint.1
  rw [integral_of_lt hab]
  rw [← hint.2] at h2
  linarith

/-- Problem 25(g): `L(x)/d(x) → 1` as `x → a⁺`, where `L(x)` is the length of `f` on
`[a, x]` and `d(x)` the length of the chord (for `f'` continuous on `[a, b]`). -/
theorem problem25_g (hab : a < b) {f' : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint f x (f' x))
    (hc : Chapter07.ContinuousOnIcc f' a b) :
    Chapter05.ApproachesAbove
      (fun x => arcLength f a x / Real.sqrt ((x - a) ^ 2 + (f x - f a) ^ 2)) a 1 := by
  set g := fun x => Real.sqrt (1 + f' x ^ 2)
  have hgc : Chapter07.ContinuousOnIcc g a b := fun x hx => Bridge.of_continuousAt
    ((continuousAt_const.add ((Bridge.to_continuousAt (hc x hx)).pow 2)).sqrt)
  have hg1 : ∀ x, 1 ≤ g x := fun x => by
    simp only [g]; rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg (f' x)]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := hgc a ⟨le_rfl, hab.le⟩ (ε / 2) (by linarith)
  refine ⟨min δ (b - a), lt_min hδ (by linarith), fun x h1 h2 => ?_⟩
  have hxa : a < x := by linarith
  have hxb : x ≤ b := by linarith [min_le_right δ (b - a)]
  have hxδ : x - a < δ := lt_of_lt_of_le h2 (min_le_left _ _)
  -- `L(x) = (x - a) g(ξ)`
  have hgcx : Chapter07.ContinuousOnIcc g a x := fun t ht => hgc t ⟨ht.1, ht.2.trans hxb⟩
  have hL := problem25_f hxa (fun t ht => hd t ⟨ht.1, ht.2.trans hxb⟩) (theorem3 hxa hgcx)
  obtain ⟨ξ, hξ, hξv⟩ := problem23_b hxa hgcx
  -- `d(x) = (x - a) g(η)`
  obtain ⟨η, hη, hηv⟩ := Chapter11.mvt_of_deriv_Icc hxa (fun t ht => hd t ⟨ht.1, ht.2.trans hxb⟩)
  have hdist : Real.sqrt ((x - a) ^ 2 + (f x - f a) ^ 2) = (x - a) * g η := by
    rw [hηv, show (x - a) ^ 2 + (f' η * (x - a)) ^ 2 = (1 + f' η ^ 2) * (x - a) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    ring
  show |arcLength f a x / Real.sqrt ((x - a) ^ 2 + (f x - f a) ^ 2) - 1| < ε
  rw [hL, hξv, hdist]
  have hxa' : 0 < x - a := by linarith
  have hgη := hg1 η
  rw [mul_div_mul_left _ _ hxa'.ne', div_sub_one (by linarith), abs_div,
    abs_of_pos (show (0:ℝ) < g η by linarith),
    div_lt_iff₀ (by linarith)]
  have c1 := hcont ξ (by rw [abs_lt]; constructor <;> linarith [hξ.1, hξ.2])
  have c2 := hcont η (by rw [abs_lt]; constructor <;> linarith [hη.1, hη.2])
  have : |g ξ - g η| < ε := by
    calc |g ξ - g η| = |(g ξ - g a) - (g η - g a)| := by ring_nf
      _ ≤ |g ξ - g a| + |g η - g a| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add c1 c2
      _ = ε := by ring
  nlinarith

end P25


/-! ## Mesh of refinements -/

theorem meshLT_iff_infix {δ : ℝ} : ∀ l : List ℝ, MeshLT δ l ↔ ∀ x y, [x, y] <:+: l → y - x < δ := by
  intro l
  induction l with
  | nil => exact ⟨fun _ x y h => absurd h.length_le (by simp), fun _ => trivial⟩
  | cons x t ih =>
    cases t with
    | nil => exact ⟨fun _ u v h => absurd h.length_le (by simp), fun _ => trivial⟩
    | cons y r =>
      constructor
      · rintro ⟨h1, h2⟩ u v huv
        rcases List.infix_cons_iff.mp huv with h | h
        · rw [List.cons_prefix_cons, List.cons_prefix_cons] at h
          obtain ⟨rfl, rfl, _⟩ := h
          exact h1
        · exact (ih.mp h2) u v h
      · intro h
        exact ⟨h x y (List.prefix_append [x, y] r).isInfix,
          ih.mpr fun u v huv => h u v (List.infix_cons huv)⟩

theorem meshLT_refine {a b δ : ℝ} {P Q : Finset ℝ} (hP : IsPartition P a b) (hQ : IsPartition Q a b)
    (hPQ : P ⊆ Q) (hm : MeshLT δ (pts P)) : MeshLT δ (pts Q) := by
  rw [meshLT_iff_infix] at hm ⊢
  intro x y hxy
  obtain ⟨x', y', hc, h1, h2⟩ := consec_refine hP hPQ hQ (consec_iff_infix.mpr hxy)
  have := hm x' y' (consec_iff_infix.mp hc)
  linarith

/-! ## Appendix, Problems 3 and 4: lengths of curves -/

/-- `ℓ(c, P) = ∑ √([u(tᵢ) - u(tᵢ₋₁)]² + [v(tᵢ) - v(tᵢ₋₁)]²)` for the curve `c = (u, v)`. -/
noncomputable def curveLen (u v : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  chainSum (fun x y => Real.sqrt ((u y - u x) ^ 2 + (v y - v x) ^ 2)) (pts P)

theorem curveLen_refine {u v : ℝ → ℝ} {a b : ℝ} {P Q : Finset ℝ} (hP : IsPartition P a b)
    (hQ : IsPartition Q a b) (hPQ : P ⊆ Q) : curveLen u v P ≤ curveLen u v Q := by
  unfold curveLen
  refine chainSum_refine (fun x m y _ _ _ _ => ?_) _ hP hQ hPQ rfl
  have := sqrt_triangle (u m - u x) (v m - v x) (u y - u m) (v y - v m)
  simp only [show u m - u x + (u y - u m) = u y - u x by ring,
    show v m - v x + (v y - v m) = v y - v x by ring] at this
  exact this

/-- A mean-value point of `u` on `[x, y] ⊆ [a, b]` (and `x` otherwise). -/
noncomputable def mvPt (u u' : ℝ → ℝ) (a b x y : ℝ) : ℝ := by
  classical
  exact if h : a ≤ x ∧ x < y ∧ y ≤ b ∧ ∃ ξ ∈ Ioo x y, u y - u x = u' ξ * (y - x) then
    h.2.2.2.choose else x

theorem mvPt_spec {u u' : ℝ → ℝ} {a b : ℝ} (hu : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint u x (u' x)) :
    (∀ x y, x ≤ y → mvPt u u' a b x y ∈ Icc x y) ∧
      ∀ x y, a ≤ x → x < y → y ≤ b → u y - u x = u' (mvPt u u' a b x y) * (y - x) := by
  have hex : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ ξ ∈ Ioo x y, u y - u x = u' ξ * (y - x) :=
    fun x y hx hxy hy => Chapter11.mvt_of_deriv_Icc hxy (fun t ht => hu t ⟨hx.trans ht.1, ht.2.trans hy⟩)
  constructor
  · intro x y hxy
    unfold mvPt
    split_ifs with h
    · have := h.2.2.2.choose_spec.1; exact ⟨this.1.le, this.2.le⟩
    · exact ⟨le_rfl, hxy⟩
  · intro x y hx hxy hy
    have h : a ≤ x ∧ x < y ∧ y ≤ b ∧ ∃ ξ ∈ Ioo x y, u y - u x = u' ξ * (y - x) :=
      ⟨hx, hxy, hy, hex x y hx hxy hy⟩
    unfold mvPt
    rw [dif_pos h]
    exact h.2.2.2.choose_spec.2

/-- Appendix, Problem 3: if `u'` and `v'` are continuous on `[a, b]`, the length of the curve
`c(t) = (u(t), v(t))` — the least upper bound of the `ℓ(c, P)` — is `∫ₐᵇ √(u'² + v'²)`. -/
theorem appendix_problem3 {u v u' v' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint u x (u' x))
    (hv : ∀ x ∈ Icc a b, Chapter09.HasDerivAtPoint v x (v' x))
    (hu' : Chapter07.ContinuousOnIcc u' a b) (hv' : Chapter07.ContinuousOnIcc v' a b) :
    IsLUB {s | ∃ P, IsPartition P a b ∧ s = curveLen u v P}
      (integral (fun t => Real.sqrt (u' t ^ 2 + v' t ^ 2)) a b) := by
  set I := integral (fun t => Real.sqrt (u' t ^ 2 + v' t ^ 2)) a b
  obtain ⟨hτ1, hτ2⟩ := mvPt_spec hu
  obtain ⟨hσ1, hσ2⟩ := mvPt_spec hv
  have hsq : ∀ w : ℝ → ℝ, Chapter07.ContinuousOnIcc w a b →
      Chapter07.ContinuousOnIcc (fun t => w t ^ 2) a b := fun w hw x hx =>
    Bridge.of_continuousAt ((Bridge.to_continuousAt (hw x hx)).pow 2)
  have happrox := appendix_problem2 hab (hsq u' hu') (hsq v' hv') (fun x _ => sq_nonneg (u' x))
    (fun x _ => sq_nonneg (v' x))
  -- `ℓ(c, P)` is a sum of the kind in Problem 2
  have hform : ∀ P, IsPartition P a b → curveLen u v P = chainSum (fun x y =>
      Real.sqrt ((fun t => u' t ^ 2) (mvPt u u' a b x y) + (fun t => v' t ^ 2) (mvPt v v' a b x y)) *
        (y - x)) (pts P) := by
    intro P hP
    unfold curveLen
    refine chainSum_congr_on (fun x y hx hxy hy => ?_) _ (pts_pairwise P) (pts_sub hP)
    rw [hτ2 x y hx hxy hy, hσ2 x y hx hxy hy,
      show (u' (mvPt u u' a b x y) * (y - x)) ^ 2 + (v' (mvPt v v' a b x y) * (y - x)) ^ 2 =
        (u' (mvPt u u' a b x y) ^ 2 + v' (mvPt v v' a b x y) ^ 2) * (y - x) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hclose : ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      |curveLen u v P - I| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := happrox ε hε
    exact ⟨δ, hδ, fun P hP hm => by rw [hform P hP]; exact h P hP hm _ _ hτ1 hσ1⟩
  -- partitions of small mesh exist
  have hfine : ∀ δ > 0, ∃ n : ℕ, 0 < n ∧ (b - a) / n < δ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hba : 0 < b - a := by linarith
    have hnpos : (0:ℝ) < n := lt_trans (by positivity) hn
    refine ⟨n, by exact_mod_cast hnpos, ?_⟩
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hn; linarith
  constructor
  · rintro _ ⟨P, hP, rfl⟩
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hclose ε hε
    obtain ⟨n, hn, hnδ⟩ := hfine δ hδ
    have hU := isPartition_unif hab hn
    have hR := isPartition_union hP hU
    have hm := meshLT_refine hU hR Finset.subset_union_right (meshLT_unif hab hn hnδ)
    have h1 := curveLen_refine (u := u) (v := v) hP hR Finset.subset_union_left
    have h2 := h _ hR hm
    rw [abs_lt] at h2
    linarith
  · intro B hB
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hclose ε hε
    obtain ⟨n, hn, hnδ⟩ := hfine δ hδ
    have hU := isPartition_unif hab hn
    have h2 := h _ hU (meshLT_unif hab hn hnδ)
    have h3 := hB ⟨_, hU, rfl⟩
    rw [abs_lt] at h2
    linarith

/-- Appendix, Problem 4: if `f'` is continuous on `[θ₀, θ₁]`, the graph of `f` in polar
coordinates, `θ ↦ (f(θ) cos θ, f(θ) sin θ)`, has length `∫_{θ₀}^{θ₁} √(f² + f'²)`. -/
theorem appendix_problem4 {f f' : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁)
    (hd : ∀ θ ∈ Icc θ₀ θ₁, Chapter09.HasDerivAtPoint f θ (f' θ))
    (hc : Chapter07.ContinuousOnIcc f' θ₀ θ₁) :
    IsLUB {s | ∃ P, IsPartition P θ₀ θ₁ ∧
        s = curveLen (fun θ => f θ * Real.cos θ) (fun θ => f θ * Real.sin θ) P}
      (integral (fun θ => Real.sqrt (f θ ^ 2 + f' θ ^ 2)) θ₀ θ₁) := by
  have hu : ∀ θ ∈ Icc θ₀ θ₁, Chapter09.HasDerivAtPoint (fun θ => f θ * Real.cos θ) θ
      (f' θ * Real.cos θ + f θ * -Real.sin θ) := fun θ hθ' =>
    Chapter10.theorem4 (hd θ hθ') (Bridge.hasDeriv_cos θ)
  have hv : ∀ θ ∈ Icc θ₀ θ₁, Chapter09.HasDerivAtPoint (fun θ => f θ * Real.sin θ) θ
      (f' θ * Real.sin θ + f θ * Real.cos θ) := fun θ hθ' =>
    Chapter10.theorem4 (hd θ hθ') (Bridge.hasDeriv_sin θ)
  have hfc : ∀ θ ∈ Icc θ₀ θ₁, ContinuousAt f θ := fun θ hθ' =>
    Bridge.to_continuousAt (Chapter09.theorem1 ⟨_, hd θ hθ'⟩)
  have hu' : Chapter07.ContinuousOnIcc (fun θ => f' θ * Real.cos θ + f θ * -Real.sin θ) θ₀ θ₁ :=
    fun θ hθ' => Bridge.of_continuousAt
      (((Bridge.to_continuousAt (hc θ hθ')).mul Real.continuous_cos.continuousAt).add
        ((hfc θ hθ').mul Real.continuous_sin.continuousAt.neg))
  have hv' : Chapter07.ContinuousOnIcc (fun θ => f' θ * Real.sin θ + f θ * Real.cos θ) θ₀ θ₁ :=
    fun θ hθ' => Bridge.of_continuousAt
      (((Bridge.to_continuousAt (hc θ hθ')).mul Real.continuous_sin.continuousAt).add
        ((hfc θ hθ').mul Real.continuous_cos.continuousAt))
  have h := appendix_problem3 hθ hu hv hu' hv'
  have e : (fun t => Real.sqrt ((f' t * Real.cos t + f t * -Real.sin t) ^ 2 +
      (f' t * Real.sin t + f t * Real.cos t) ^ 2)) = fun θ => Real.sqrt (f θ ^ 2 + f' θ ^ 2) := by
    funext t
    congr 1
    have := Real.sin_sq_add_cos_sq t
    linear_combination (f' t ^ 2 + f t ^ 2) * this
  rw [e] at h
  exact h

/-! ## Problem 24: area in polar coordinates -/

theorem infOn_sq_of_cont {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hc : Chapter07.ContinuousOnIcc f x y)
    (h0 : ∀ θ ∈ Icc x y, 0 ≤ f θ) :
    infOn (fun θ => f θ ^ 2 / 2) x y = infOn f x y ^ 2 / 2 ∧
      supOn (fun θ => f θ ^ 2 / 2) x y = supOn f x y ^ 2 / 2 := by
  obtain ⟨m, hm, hmin⟩ := Chapter07.theorem7 hxy hc
  obtain ⟨M, hM, hmax⟩ := Chapter07.theorem3 hxy hc
  have hinf : infOn f x y = f m :=
    IsLeast.csInf_eq ⟨⟨m, hm, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩
  have hsup : supOn f x y = f M :=
    IsGreatest.csSup_eq ⟨⟨M, hM, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz⟩
  rw [hinf, hsup]
  constructor
  · refine IsLeast.csInf_eq ⟨⟨m, hm, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have := hmin z hz
    have := h0 m hm
    simp only; nlinarith
  · refine IsGreatest.csSup_eq ⟨⟨M, hM, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have := hmax z hz
    have := h0 z hz
    simp only; nlinarith

/-- Problem 24: let `f ≥ 0` be continuous on `[θ₀, θ₁]` and let `A` be the region bounded by
the rays `θ = θ₀`, `θ = θ₁` and the graph of `f` in polar coordinates.  For a partition `P`,
the sectors of radius `mᵢ = inf f` (inscribed in `A`) and of radius `Mᵢ = sup f`
(containing the part of `A` over `[θᵢ₋₁, θᵢ]`) have areas `mᵢ²(θᵢ - θᵢ₋₁)/2` and
`Mᵢ²(θᵢ - θᵢ₋₁)/2`.  These sector sums are exactly `L(f²/2, P)` and `U(f²/2, P)`, so the only
number between all of them — the area of `A` — is `½ ∫_{θ₀}^{θ₁} f(θ)² dθ`. -/
theorem problem24 {f : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁) (hc : Chapter07.ContinuousOnIcc f θ₀ θ₁)
    (h0 : ∀ θ ∈ Icc θ₀ θ₁, 0 ≤ f θ) :
    (∀ P, IsPartition P θ₀ θ₁ →
      chainSum (fun x y => infOn f x y ^ 2 * (y - x) / 2) (pts P) = lowerSum (fun θ => f θ ^ 2 / 2) P ∧
      chainSum (fun x y => supOn f x y ^ 2 * (y - x) / 2) (pts P) = upperSum (fun θ => f θ ^ 2 / 2) P) ∧
    ∀ A : ℝ, (∀ P, IsPartition P θ₀ θ₁ →
        chainSum (fun x y => infOn f x y ^ 2 * (y - x) / 2) (pts P) ≤ A ∧
        A ≤ chainSum (fun x y => supOn f x y ^ 2 * (y - x) / 2) (pts P)) →
      A = 1 / 2 * integral (fun θ => f θ ^ 2) θ₀ θ₁ := by
  have hsums : ∀ P, IsPartition P θ₀ θ₁ →
      chainSum (fun x y => infOn f x y ^ 2 * (y - x) / 2) (pts P) = lowerSum (fun θ => f θ ^ 2 / 2) P ∧
      chainSum (fun x y => supOn f x y ^ 2 * (y - x) / 2) (pts P) = upperSum (fun θ => f θ ^ 2 / 2) P := by
    intro P hP
    have key : ∀ x y, θ₀ ≤ x → x < y → y ≤ θ₁ →
        infOn (fun θ => f θ ^ 2 / 2) x y = infOn f x y ^ 2 / 2 ∧
          supOn (fun θ => f θ ^ 2 / 2) x y = supOn f x y ^ 2 / 2 := fun x y hx hxy hy =>
      infOn_sq_of_cont hxy.le (fun t ht => hc t ⟨hx.trans ht.1, ht.2.trans hy⟩)
        (fun t ht => h0 t ⟨hx.trans ht.1, ht.2.trans hy⟩)
    constructor
    · unfold lowerSum
      exact chainSum_congr_on (fun x y hx hxy hy => by rw [(key x y hx hxy hy).1]; ring) _
        (pts_pairwise P) (pts_sub hP)
    · unfold upperSum
      exact chainSum_congr_on (fun x y hx hxy hy => by rw [(key x y hx hxy hy).2]; ring) _
        (pts_pairwise P) (pts_sub hP)
  refine ⟨hsums, fun A hA => ?_⟩
  have hcont : Chapter07.ContinuousOnIcc (fun θ => f θ ^ 2) θ₀ θ₁ := fun θ hθ' =>
    Bridge.of_continuousAt ((Bridge.to_continuousAt (hc θ hθ')).pow 2)
  have hint := theorem3 hθ hcont
  have h6 := theorem6 hθ hint (1 / 2)
  have e : (fun θ => 1 / 2 * f θ ^ 2) = fun θ => f θ ^ 2 / 2 := by funext θ; ring
  rw [e] at h6
  rw [← h6.2]
  exact integral_unique h6.1 hθ fun P hP => by
    rw [← (hsums P hP).1, ← (hsums P hP).2]; exact hA P hP


/-- The binomial identity behind Problem 18(c) (from Problem 2-3):
`∑_{k even, k ≤ n} (n choose k)/(k + 1) = 2ⁿ/(n + 1)`. -/
theorem sum_even_choose_div (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter Even, (n.choose k : ℝ) / (k + 1) = 2 ^ n / (n + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  -- `(n choose k)/(k + 1) = (n+1 choose k+1)/(n + 1)`
  have hterm : ∀ k : ℕ, (n.choose k : ℝ) / (k + 1) = ((n + 1).choose (k + 1) : ℝ) / (n + 1) := by
    intro k
    have h := Nat.add_one_mul_choose_eq n k
    have h' : ((n : ℝ) + 1) * n.choose k = ((n + 1).choose (k + 1) : ℝ) * (k + 1) := by
      exact_mod_cast h
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linarith
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_div]
  congr 1
  -- the odd binomial coefficients of `n + 1` add up to `2ⁿ`
  set m := n + 1
  have htot : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  have halt : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) = 0 := by
    have := Int.alternating_sum_range_choose (n := m)
    rw [if_neg (Nat.succ_ne_zero n)] at this
    exact_mod_cast this
  have hodd : ∑ j ∈ Finset.range (m + 1), (if Odd j then (m.choose j : ℝ) else 0) = 2 ^ n := by
    have e : ∀ j ∈ Finset.range (m + 1), (if Odd j then (m.choose j : ℝ) else 0) =
        ((m.choose j : ℝ) - (-1 : ℝ) ^ j * (m.choose j : ℝ)) / 2 := by
      intro j _
      split_ifs with h
      · rw [h.neg_one_pow]; ring
      · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_sub_distrib, htot, halt]
    simp only [m]; rw [pow_succ]; ring
  rw [← hodd, Finset.sum_filter, Finset.sum_range_succ' _ (m), if_neg (by decide : ¬ Odd 0),
    add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : Even k
  · rw [if_pos hk, if_pos hk.add_one]
  · rw [if_neg hk, if_neg]
    rw [Nat.odd_add_one, not_not]; exact Nat.not_even_iff_odd.mp hk

/-- Problem 18(c), as Spivak intends: from the relation of 18(b) (with `a = 1`) and the
binomial identity above, `cₙ = 1/(n + 1)` follows by strong induction on `n`. -/
theorem problem18_c' : ∀ n : ℕ, integral (fun x => x ^ n) 0 1 = 1 / (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set c := fun k : ℕ => integral (fun x => x ^ k) 0 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, Nat.cast_zero, zero_add, div_one]
      rw [(integral_const one_pos 1).2]; ring
    have hb := (problem18_b n one_pos).2
    simp only [one_pow, mul_one] at hb
    set S := (Finset.range (n + 1)).filter Even
    -- replace `c k` by `1/(k+1)` for `k < n`
    have hdiff : ∑ k ∈ S, (n.choose k : ℝ) * c k - ∑ k ∈ S, (n.choose k : ℝ) / (k + 1) =
        if Even n then c n - 1 / (n + 1) else 0 := by
      rw [← Finset.sum_sub_distrib]
      by_cases he : Even n
      · rw [if_pos he, Finset.sum_eq_single n]
        · simp
        · intro k hk hkn
          have hk' : k < n := lt_of_le_of_ne
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) hkn
          simp only [c]; rw [ih k hk']; ring
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.self_mem_range_succ n, he⟩) h
      · rw [if_neg he]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k ≠ n := fun h => he (h ▸ (Finset.mem_filter.mp hk).2)
        have hk' : k < n := lt_of_le_of_ne
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)) hkn
        simp only [c]; rw [ih k hk']; ring
    rw [sum_even_choose_div] at hdiff
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (2:ℝ) ≤ 2 ^ n := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    set d := c n - 1 / (n + 1) with hd
    have hcn : c n = d + 1 / (n + 1) := by rw [hd]; ring
    have key : (2 ^ (n + 1) - 2 * (if Even n then 1 else 0)) * d = 0 := by
      have : 2 ^ (n + 1) * c n = 2 * (2 ^ n / (n + 1) + if Even n then d else 0) := by
        rw [← hdiff]; simp only [c] at hb ⊢; linarith
      rw [hcn] at this
      split_ifs at this ⊢ with he
      · linear_combination this
      · linear_combination this
    have hne : (2:ℝ) ^ (n + 1) - 2 * (if Even n then 1 else 0) ≠ 0 := by
      rw [pow_succ]; split_ifs <;> nlinarith
    have hd0 := (mul_eq_zero.mp key).resolve_left hne
    show c n = 1 / (n + 1)
    rw [hcn, hd0, zero_add]

end Chapter13
end Spivak
