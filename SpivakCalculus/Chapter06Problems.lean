/-
# Spivak, *Calculus*, Chapter 6: the remaining problems
-/
import SpivakCalculus.Chapter05Problems
import SpivakCalculus.Chapter07

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter06

open Chapter05 Set

/-! ## Problem 1(iii), (iv) -/

/-- (iii): `0` on the irrationals extends to the continuous function `0`. -/
theorem problem1_iii : ∃ F : ℝ → ℝ, (∀ a, ContinuousAtPoint F a) ∧ ∀ x, Irrational x → F x = 0 :=
  ⟨fun _ => 0, fun a => const_continuous 0 a, fun _ _ => rfl⟩

/-- (iv): `1/q` at `p/q` does not extend continuously: continuity at `0` would
force `F(0) = lim F(1/n) = 0`, while `F(0) = 1/1`. -/
theorem problem1_iv : ¬ ∃ F : ℝ → ℝ, ContinuousAtPoint F 0 ∧ ∀ q : ℚ, F q = 1 / q.den := by
  rintro ⟨F, hc, hF⟩
  have h0 : F 0 = 1 := by simpa using hF 0
  obtain ⟨δ, hδ, hd⟩ := hc (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / δ) 2)
  have hn2 : (2:ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hnδ : 1 / δ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn2
  have hval : F ((n:ℚ)⁻¹ : ℚ) = 1 / n := by
    rw [hF, Rat.inv_natCast_den, if_neg hn0]
  have := hd ((n:ℚ)⁻¹ : ℚ) (by
    push_cast
    rw [sub_zero, abs_of_pos (by positivity), inv_lt_comm₀ (by positivity) hδ]
    rwa [one_div] at hnδ)
  rw [hval, h0] at this
  have : 1 / (n:ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  linarith [(abs_lt.mp ‹|1 / (n:ℝ) - 1| < 1 / 2›).1]

/-! ## Problem 2: where `[x]` is continuous -/

theorem problem2_floor (a : ℝ) :
    ContinuousAtPoint (fun x => (⌊x⌋ : ℝ)) a ↔ ¬ ∃ n : ℤ, a = n := by
  rw [continuousAtPoint_iff]
  constructor
  · intro h; exact (problem4_i a).mp ⟨_, h⟩
  · intro hn
    obtain ⟨l, hl⟩ := (problem4_i a).mpr hn
    -- the limit must be the value `[a]`, since `[x]` is constant near `a`
    have hlt : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (fun h => hn ⟨_, h.symm⟩)
    have hgt : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
    intro ε hε
    refine ⟨min (a - ⌊a⌋) (⌊a⌋ + 1 - a), lt_min (by linarith) (by linarith), fun x _ hx => ?_⟩
    have h1 := abs_lt.mp (lt_of_lt_of_le hx (min_le_left _ _))
    have h2 := abs_lt.mp (lt_of_lt_of_le hx (min_le_right _ _))
    have : ⌊x⌋ = ⌊a⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    show |(⌊x⌋ : ℝ) - ⌊a⌋| < ε
    rw [this, sub_self, abs_zero]; exact hε

/-! ## Problem 3(b) -/

open Classical in
/-- `x` on the rationals, `0` on the irrationals. -/
noncomputable def ratId (x : ℝ) : ℝ := if (∃ q : ℚ, (q : ℝ) = x) then x else 0

/-- (b): `|ratId x| ≤ |x|`, yet `ratId` is continuous at no `a ≠ 0`. -/
theorem problem3_b : (∀ x, |ratId x| ≤ |x|) ∧ ∀ a, a ≠ 0 → ¬ ContinuousAtPoint ratId a := by
  refine ⟨fun x => by unfold ratId; split_ifs <;> simp, fun a ha hc => ?_⟩
  have ha' : 0 < |a| := abs_pos.mpr ha
  obtain ⟨δ, hδ, hd⟩ := hc (|a| / 4) (by positivity)
  set δ' := min δ (|a| / 4) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a < a + δ' by linarith)
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ' by linarith)
  have hqv : ratId q = q := by simp only [ratId]; exact if_pos ⟨q, rfl⟩
  have hyv : ratId y = 0 := by
    simp only [ratId]; exact if_neg (by rintro ⟨r, hr⟩; exact hyirr ⟨r, hr⟩)
  have e1 := hd q (by rw [abs_of_pos (by linarith)]; linarith [min_le_left δ (|a| / 4)])
  have e2 := hd y (by rw [abs_of_pos (by linarith)]; linarith [min_le_left δ (|a| / 4)])
  rw [hqv] at e1
  rw [hyv] at e2
  -- `|q − 0| ≤ |q − f(a)| + |f(a) − 0| < |a|/2`, but `q` is within `|a|/4` of `a`
  have : |(q:ℝ)| < |a| / 2 := by
    calc |(q:ℝ)| = |((q:ℝ) - ratId a) - (0 - ratId a)| := by ring_nf
      _ ≤ |(q:ℝ) - ratId a| + |0 - ratId a| := abs_sub _ _
      _ < |a| / 4 + |a| / 4 := add_lt_add e1 e2
      _ = |a| / 2 := by ring
  have hqa : |(q:ℝ) - a| ≤ |a| / 4 := by
    rw [abs_of_pos (by linarith)]; linarith [min_le_right δ (|a| / 4)]
  have := abs_sub_abs_le_abs_sub a q
  rw [abs_sub_comm] at this
  linarith

/-! ## Problem 6: discontinuous exactly at `1, 1/2, 1/3, …` -/

/-- The points `1/n`. -/
def recipSet : Set ℝ := {x | ∃ n : ℕ, 0 < n ∧ x = 1 / n}

/-- Away from `0`, the points `1/n` are isolated from everything else. -/
theorem recipSet_isolated {x : ℝ} (hx0 : x ≠ 0) :
    ∃ δ > 0, ∀ y, |y - x| < δ → y ∈ recipSet → y = x := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine ⟨-x, by linarith, fun y hy ⟨n, hn, hyn⟩ => ?_⟩
    have : 0 < y := by rw [hyn]; positivity
    have := (abs_lt.mp hy).2
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / x)
    -- only the finitely many `1/n` with `n ≤ N` can be near `x`
    set S := ((Finset.Icc 1 N).image (fun n : ℕ => (1:ℝ) / n)).erase x with hS
    have hdist : ∃ δ > 0, ∀ s ∈ S, δ ≤ |s - x| := by
      by_cases hne : S.Nonempty
      · refine ⟨S.inf' hne (fun s => |s - x|), ?_, fun s hs => Finset.inf'_le _ hs⟩
        show 0 < S.inf' hne (fun s => |s - x|)
        rw [Finset.lt_inf'_iff]
        intro s hs
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
      · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
    obtain ⟨δ, hδ, hδS⟩ := hdist
    refine ⟨min δ (x / 2), lt_min hδ (by linarith), fun y hy ⟨n, hn, hyn⟩ => ?_⟩
    by_contra hyx
    have hy1 : |y - x| < δ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y - x| < x / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    have hyx2 : x / 2 < y := by linarith [(abs_lt.mp hy2).1]
    have hnN : n ≤ N := by
      by_contra hlt
      push_neg at hlt
      have hnR : (N:ℝ) < n := by exact_mod_cast hlt
      have : y < x / 2 := by
        rw [hyn, div_lt_div_iff₀ (by positivity) two_pos]
        rw [div_lt_iff₀ hpos] at hN
        nlinarith
      linarith
    have : y ∈ S := Finset.mem_erase.mpr ⟨hyx, Finset.mem_image.mpr
      ⟨n, Finset.mem_Icc.mpr ⟨hn, hnN⟩, hyn.symm⟩⟩
    linarith [hδS y this]

open Classical in
/-- (a): `x` at the points `1/n`, `0` elsewhere. -/
noncomputable def f6a (x : ℝ) : ℝ := if x ∈ recipSet then x else 0

open Classical in
/-- (b): `1` at the points `1/n`, `0` elsewhere. -/
noncomputable def f6b (x : ℝ) : ℝ := if x ∈ recipSet then 1 else 0

/-- Points outside `recipSet` accumulate at every point. -/
theorem exists_not_recip_near (a δ : ℝ) (hδ : 0 < δ) : ∃ y, 0 < |y - a| ∧ |y - a| < δ ∧ y ∉ recipSet := by
  obtain ⟨y, hyirr, hy1, hy2⟩ := exists_irrational_btwn (show a < a + δ by linarith)
  refine ⟨y, by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith, ?_⟩
  rintro ⟨n, _, rfl⟩
  exact hyirr ⟨1 / n, by push_cast; ring⟩

theorem problem6_a : ∀ a, ContinuousAtPoint f6a a ↔ a ∉ recipSet := by
  intro a
  constructor
  · intro hc ha
    have ha0 : 0 < a := by obtain ⟨n, hn, rfl⟩ := ha; positivity
    obtain ⟨δ, hδ, hd⟩ := hc a ha0
    obtain ⟨y, -, hy, hyS⟩ := exists_not_recip_near a δ hδ
    have := hd y hy
    simp only [f6a, if_pos ha, if_neg hyS, zero_sub, abs_neg, abs_of_pos ha0] at this
    exact lt_irrefl _ this
  · intro ha
    by_cases h0 : a = 0
    · -- `|f(x)| ≤ |x|`
      subst h0
      intro ε hε
      refine ⟨ε, hε, fun x hx => ?_⟩
      simp only [f6a, show (0:ℝ) ∉ recipSet from ha, if_false, sub_zero]
      split_ifs
      · simpa using hx
      · simpa using hε
    · obtain ⟨δ, hδ, hd⟩ := recipSet_isolated h0
      intro ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have hx : x ∉ recipSet := fun hx' => by
        have := hd x hx hx'; rw [this] at hx'; exact ha hx'
      simp only [f6a, if_neg hx, if_neg ha, sub_zero, abs_zero]; exact hε

theorem problem6_b : ∀ a, ContinuousAtPoint f6b a ↔ a ∉ recipSet ∧ a ≠ 0 := by
  intro a
  constructor
  · intro hc
    refine ⟨fun ha => ?_, fun h0 => ?_⟩
    · obtain ⟨δ, hδ, hd⟩ := hc (1 / 2) (by norm_num)
      obtain ⟨y, -, hy, hyS⟩ := exists_not_recip_near a δ hδ
      have := hd y hy
      simp only [f6b, if_pos ha, if_neg hyS] at this
      norm_num at this
    · subst h0
      obtain ⟨δ, hδ, hd⟩ := hc (1 / 2) (by norm_num)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have hn0 : 0 < n := by
        have : (0:ℝ) < n := lt_trans (by positivity) hn
        exact_mod_cast this
      have hmem : (1 / n : ℝ) ∈ recipSet := ⟨n, hn0, rfl⟩
      have h0 : (0:ℝ) ∉ recipSet := by
        rintro ⟨m, hm, h⟩
        have : (0:ℝ) < 1 / m := by positivity
        linarith
      have := hd (1 / n) (by
        rw [sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        rwa [div_lt_iff₀ hδ, mul_comm] at hn)
      simp only [f6b, if_pos hmem, if_neg h0] at this
      norm_num at this
  · rintro ⟨ha, h0⟩
    obtain ⟨δ, hδ, hd⟩ := recipSet_isolated h0
    intro ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hx : x ∉ recipSet := fun hx' => by
      have := hd x hx hx'; rw [this] at hx'; exact ha hx'
    simp only [f6b, if_neg hx, if_neg ha, sub_zero, abs_zero]; exact hε

/-! ## Problems 9, 11, 12 -/

/-- Problem 9(a). -/
theorem problem9_a {f : ℝ → ℝ} {a : ℝ} (h : ¬ ContinuousAtPoint f a) :
    ∃ ε > 0, ∀ δ > 0, ∃ x, |x - a| < δ ∧ ε < |f x - f a| := by
  unfold ContinuousAtPoint at h
  push_neg at h
  obtain ⟨ε, hε, hx⟩ := h
  refine ⟨ε / 2, by linarith, fun δ hδ => ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hx δ hδ
  exact ⟨x, hx1, by linarith⟩

/-- Problem 9(b). -/
theorem problem9_b {f : ℝ → ℝ} {a : ℝ} (h : ¬ ContinuousAtPoint f a) :
    ∃ ε > 0, (∀ δ > 0, ∃ x, |x - a| < δ ∧ f x < f a - ε) ∨
      (∀ δ > 0, ∃ x, |x - a| < δ ∧ f a + ε < f x) := by
  obtain ⟨ε, hε, hx⟩ := problem9_a h
  refine ⟨ε, hε, ?_⟩
  by_contra hno
  push_neg at hno
  obtain ⟨⟨δ₁, hδ₁, h₁⟩, ⟨δ₂, hδ₂, h₂⟩⟩ := hno
  obtain ⟨x, hx1, hx2⟩ := hx (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have e1 := h₁ x (lt_of_lt_of_le hx1 (min_le_left _ _))
  have e2 := h₂ x (lt_of_lt_of_le hx1 (min_le_right _ _))
  rw [lt_abs] at hx2
  rcases hx2 with h | h <;> linarith

/-- Problem 11: Theorem 1(3) (`1/g` is continuous where `g ≠ 0`), via
Theorem 2 and the continuity of `1/x`. -/
theorem problem11 {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousAtPoint g a) (hga : g a ≠ 0) :
    ContinuousAtPoint (fun x => 1 / g x) a := by
  have hinv : ContinuousAtPoint (fun y : ℝ => 1 / y) (g a) :=
    Bridge.of_continuousAt (continuousAt_const.div continuousAt_id hga)
  exact theorem2 hg hinv

/-- Problem 12(a): if `f` is continuous at `l` and `g → l`, then `f ∘ g → f(l)`. -/
theorem problem12_a {f g : ℝ → ℝ} {a l : ℝ} (hf : ContinuousAtPoint f l)
    (hg : ApproachesLimit g a l) : ApproachesLimit (fun x => f (g x)) a (f l) := by
  intro ε hε
  obtain ⟨η, hη, hfη⟩ := hf ε hε
  obtain ⟨δ, hδ, hgδ⟩ := hg η hη
  exact ⟨δ, hδ, fun x hx0 hx => hfη (g x) (hgδ x hx0 hx)⟩

open Classical in
/-- Problem 12(b): without continuity it fails.  With `f = 1` at `l` and `0`
elsewhere, and `g(x) = x`, `lim f(g(x)) = 0 ≠ 1 = f(lim g(x))`. -/
theorem problem12_b (l : ℝ) :
    ApproachesLimit (fun x : ℝ => (if x = l then 1 else 0 : ℝ)) l 0 ∧
      (if l = l then 1 else 0 : ℝ) ≠ 0 := by
  refine ⟨fun ε hε => ⟨1, one_pos, fun x hx0 _ => ?_⟩, by simp⟩
  have : x ≠ l := sub_ne_zero.mp (abs_pos.mp hx0)
  simp [this, hε]

/-! ## Problems 13, 14(b), 15 -/

/-- Problem 13(a): a continuous function on `[a, b]` extends continuously to `ℝ`,
constant outside `[a, b]`. -/
theorem problem13_a {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : Chapter07.ContinuousOnIcc f a b) :
    ∃ g : ℝ → ℝ, (∀ x, ContinuousAtPoint g x) ∧ ∀ x ∈ Icc a b, g x = f x := by
  refine ⟨fun x => f (max a (min b x)), fun x => ?_, fun x hx => by
    simp [min_eq_right hx.2, max_eq_right hx.1]⟩
  have hclamp : ContinuousAtPoint (fun x => max a (min b x)) x :=
    Bridge.of_continuousAt (by fun_prop)
  exact theorem2 hclamp (hc _ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)

/-- Problem 13(b): on `(a, b)` it can fail: `1/x` on `(0, 1)`. -/
theorem problem13_b : ¬ ∃ g : ℝ → ℝ, ContinuousAtPoint g 0 ∧ ∀ x ∈ Ioo (0:ℝ) 1, g x = 1 / x := by
  rintro ⟨g, hc, hg⟩
  obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
  set x := min (δ / 2) (1 / (|g 0| + 2)) with hx
  have hx0 : 0 < x := lt_min (by linarith) (by positivity)
  have hxδ : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx1 : x ≤ 1 / (|g 0| + 2) := min_le_right _ _
  have hx1' : x < 1 := lt_of_le_of_lt hx1 (by rw [div_lt_one (by positivity)]; linarith [abs_nonneg (g 0)])
  have := hd x (by rw [sub_zero, abs_of_pos hx0]; exact hxδ)
  rw [hg x ⟨hx0, hx1'⟩] at this
  have hbig : |g 0| + 2 ≤ 1 / x := by
    rw [le_div_iff₀ hx0]; rw [le_div_iff₀ (by positivity)] at hx1; linarith
  have := abs_sub_abs_le_abs_sub (1 / x) (g 0)
  rw [abs_of_pos (by positivity : (0:ℝ) < 1 / x)] at this
  linarith

/-- Problem 14(b): continuous functions on `[a, b]` and `[b, c]` that agree at `b`
paste to a function continuous on `[a, c]` (here, continuous at every point of
`(a, c)`; at the ends the pasted function is one-sidedly continuous). -/
theorem problem14_b {g h : ℝ → ℝ} {a b c : ℝ} (hg : Chapter07.ContinuousOnIcc g a b)
    (hh : Chapter07.ContinuousOnIcc h b c) (hb : g b = h b) :
    ∀ x ∈ Ioo a c, ContinuousAtPoint (fun x => if b ≤ x then h x else g x) x := by
  intro x hx
  rcases lt_trichotomy x b with hxb | rfl | hxb
  · -- near `x < b` the function is `g`
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hg x ⟨hx.1.le, hxb.le⟩ ε hε
    refine ⟨min δ (b - x), lt_min hδ (by linarith), fun y hy => ?_⟩
    have hyb : ¬ b ≤ y := by have := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _)); intro h; linarith
    simp only [if_neg hyb, if_neg (not_le.mpr hxb)]
    exact hd y (lt_of_lt_of_le hy (min_le_left _ _))
  · have := problem14_a (hh x ⟨le_rfl, hx.2.le⟩) (hg x ⟨hx.1.le, le_rfl⟩) hb.symm
    exact this
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hh x ⟨hxb.le, hx.2.le⟩ ε hε
    refine ⟨min δ (x - b), lt_min hδ (by linarith), fun y hy => ?_⟩
    have hyb : b ≤ y := by have := abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _)); linarith
    simp only [if_pos hyb, if_pos hxb.le]
    exact hd y (lt_of_lt_of_le hy (min_le_left _ _))

/-- Problem 15(a): right-continuity keeps a positive value positive just to the
right. -/
theorem problem15_a {f : ℝ → ℝ} {a : ℝ} (hc : ApproachesAbove f a (f a)) (hpos : 0 < f a) :
    ∃ δ > 0, ∀ x, 0 ≤ x - a → x - a < δ → 0 < f x := by
  obtain ⟨δ, hδ, hd⟩ := hc (f a) hpos
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h1 with h | h
  · rw [show x = a by linarith]; exact hpos
  · linarith [(abs_lt.mp (hd x h h2)).1]

/-- Problem 15(b): the same on the left. -/
theorem problem15_b {f : ℝ → ℝ} {b : ℝ} (hc : ApproachesBelow f b (f b)) (hpos : 0 < f b) :
    ∃ δ > 0, ∀ x, 0 ≤ b - x → b - x < δ → 0 < f x := by
  obtain ⟨δ, hδ, hd⟩ := hc (f b) hpos
  refine ⟨δ, hδ, fun x h1 h2 => ?_⟩
  rcases eq_or_lt_of_le h1 with h | h
  · rw [show x = b by linarith]; exact hpos
  · linarith [(abs_lt.mp (hd x h h2)).1]

/-! ## Problem 16 -/

open Classical in
/-- (a): `sin(1/x)` with `f(0) = 1` does *not* have a removable discontinuity (no
limit), but `x sin(1/x)` with `f(0) = 1` does (the limit is `0 ≠ 1`). -/
theorem problem16_a :
    (¬ ∃ l, ApproachesLimit (fun x => if x = 0 then 1 else Real.sin (1 / x)) 0 l) ∧
      ApproachesLimit (fun x => if x = 0 then 1 else x * Real.sin (1 / x)) 0 0 := by
  constructor
  · rintro ⟨l, hl⟩
    refine sin_inv_no_limit ⟨l, Chapter05.problem11 one_pos (fun x hx0 _ => ?_) hl⟩
    have : x ≠ 0 := by rw [sub_zero] at hx0; exact abs_pos.mp hx0
    simp [this]
  · refine Chapter05.problem11 one_pos (fun x hx0 _ => ?_) x_mul_sin_inv_approaches
    have : x ≠ 0 := by rw [sub_zero] at hx0; exact abs_pos.mp hx0
    simp [this]

/-- (d): if `f` has a limit `g(x)` at every point, then `g` is continuous. -/
theorem problem16_d {f g : ℝ → ℝ} (hlim : ∀ x, ApproachesLimit f x (g x)) (x : ℝ) :
    ContinuousAtPoint g x := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hlim x (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rcases eq_or_ne z x with rfl | hzx
  · rw [sub_self, abs_zero]; exact hε
  -- near `z`, `f` is within `ε/2` of `g(x)`; so its limit `g(z)` is within `ε/2`
  by_contra hfar
  push_neg at hfar
  have hgap : 0 < |g z - g x| - ε / 2 := by linarith
  obtain ⟨η, hη, hη'⟩ := hlim z _ hgap
  have hr : 0 < min η (δ - |z - x|) := lt_min hη (by linarith)
  -- pick `y` close to `z`, different from `z` and from `x`
  set t := min η (δ - |z - x|) / 2 with ht
  have ht0 : 0 < t := by positivity
  have htr : t < min η (δ - |z - x|) := by linarith
  have hyx : z + t ≠ x ∨ z - t ≠ x := by
    by_contra h; push_neg at h; linarith [h.1, h.2]
  obtain ⟨y, hyz0, hyz, hyx'⟩ : ∃ y, 0 < |y - z| ∧ |y - z| < min η (δ - |z - x|) ∧ y ≠ x := by
    rcases hyx with h | h
    · exact ⟨z + t, by rw [add_sub_cancel_left, abs_of_pos ht0]; exact ht0,
        by rw [add_sub_cancel_left, abs_of_pos ht0]; exact htr, h⟩
    · exact ⟨z - t, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact ht0,
        by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact htr, h⟩
  have e1 := hη' y hyz0 (lt_of_lt_of_le hyz (min_le_left _ _))
  have hyxd : |y - x| < δ := by
    calc |y - x| = |(y - z) + (z - x)| := by ring_nf
      _ ≤ |y - z| + |z - x| := abs_add_le _ _
      _ < (δ - |z - x|) + |z - x| := by linarith [lt_of_lt_of_le hyz (min_le_right _ _)]
      _ = δ := by ring
  have e2 := hd y (abs_pos.mpr (sub_ne_zero.mpr hyx')) hyxd
  have := abs_sub_le (g z) (f y) (g x)
  rw [abs_sub_comm (g z) (f y)] at this
  linarith

open Classical in
/-- Thomae's function: `1/q` at `p/q` in lowest terms, `0` at irrationals. -/
noncomputable def thomae (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then 1 / (h.choose.den : ℝ) else 0

theorem thomae_rat (r : ℚ) : thomae r = 1 / r.den := by
  have h : ∃ q : ℚ, (q : ℝ) = r := ⟨r, rfl⟩
  simp only [thomae, dif_pos h]
  have := h.choose_spec
  rw [Rat.cast_injective this]

theorem thomae_irrat {x : ℝ} (hx : Irrational x) : thomae x = 0 := by
  simp only [thomae]
  rw [dif_neg (by rintro ⟨q, rfl⟩; exact hx ⟨q, rfl⟩)]

/-- Problem 16(c): Thomae's function has limit `0` at every point, so the
function `g(x) = lim_{y→x} f(y)` of the problem is identically `0`. -/
theorem problem16_c (x : ℝ) : ApproachesLimit thomae x 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  -- the finitely many `p/q` with `q ≤ N` within `1` of `x`
  set S := ((Finset.Icc 1 N).biUnion fun q : ℕ =>
    (Finset.Icc ⌊(x - 1) * q⌋ ⌈(x + 1) * q⌉).image fun p : ℤ => (p : ℝ) / q).erase x with hS
  have hdist : ∃ δ > 0, ∀ s ∈ S, δ ≤ |s - x| := by
    by_cases hne : S.Nonempty
    · refine ⟨S.inf' hne (fun s => |s - x|), ?_, fun s hs => Finset.inf'_le _ hs⟩
      show 0 < S.inf' hne (fun s => |s - x|)
      rw [Finset.lt_inf'_iff]
      intro s hs
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
    · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
  obtain ⟨δ, hδ, hδS⟩ := hdist
  refine ⟨min 1 δ, lt_min one_pos hδ, fun y hy0 hy => ?_⟩
  have hy1 : |y - x| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyδ : |y - x| < δ := lt_of_lt_of_le hy (min_le_right _ _)
  have hyx : y ≠ x := sub_ne_zero.mp (abs_pos.mp hy0)
  rw [sub_zero]
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = y
  · obtain ⟨r, rfl⟩ := hrat
    rw [thomae_rat]
    have hq : N < r.den := by
      by_contra hle
      push_neg at hle
      have hqpos : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
      have hr : (r : ℝ) = (r.num : ℝ) / r.den := by
        rw [Rat.cast_def]
      have hb := abs_lt.mp hy1
      have hlo : (x - 1) * r.den < r.num := by
        rw [hr] at hb; rw [← lt_div_iff₀ hqpos]; linarith [hb.1]
      have hhi : (r.num : ℝ) < (x + 1) * r.den := by
        rw [hr] at hb; rw [← div_lt_iff₀ hqpos]; linarith [hb.2]
      have hmem : (r : ℝ) ∈ S := Finset.mem_erase.mpr ⟨hyx, Finset.mem_biUnion.mpr
        ⟨r.den, Finset.mem_Icc.mpr ⟨r.den_pos, hle⟩, Finset.mem_image.mpr
          ⟨r.num, Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by exact_mod_cast
            (show ((x - 1) * r.den : ℝ) < r.num + 1 by linarith)),
            Int.le_ceil_iff.mpr (by exact_mod_cast (show (r.num : ℝ) - 1 < (x + 1) * r.den by linarith))⟩,
            hr.symm⟩⟩⟩
      linarith [hδS _ hmem]
    have hqR : (N:ℝ) < r.den := by exact_mod_cast hq
    have hN0 : (0:ℝ) < N := lt_trans (by positivity) hN
    rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  · have hirr : Irrational y := fun ⟨q, hq⟩ => hrat ⟨q, hq⟩
    rw [thomae_irrat hirr, abs_zero]; exact hε

end Chapter06
end Spivak
