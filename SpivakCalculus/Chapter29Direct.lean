/-
# Spivak, *Calculus*, Chapter 29, Problem 1 — verified directly (without Mathlib's reals)

`Chapter29Problems.lean` verifies the field axioms, (e) and (f) of Problem 1 by transporting
along a bijection with Mathlib's real numbers.  Here the same facts are proved **directly**
from the sequence-level constructions, so the analyst's real numbers do not depend on the
real numbers they construct.  Only Mathlib's `ℚ` and elementary facts about Cauchy
sequences of rationals (`CauSeq ℚ abs`: products, inverses, and the sign trichotomy of a
Cauchy sequence) are used.

To avoid a clash with the transported instances on `R1`, the directly built structure lives
on the type synonym `R1D := R1` (the same sets of sequences).

* Representatives: every `α : R1D` is `mkD ha` for a Cauchy sequence `a` (`exists_mk`), and
  `mkD ha = mkD hb ↔ {aₙ} ∼ {bₙ}` (`mk_eq_mk`).
* The operations are Spivak's, defined on representatives: `mk_add`, `mk_neg`, `mk_mul`
  (`α + β` is the class of `{aₙ + bₙ}`, etc.); the inverse of a nonzero class is the class
  of a sequence `{bₙ}` with `{aₙ bₙ} ∼ 1` (`problem1_d_inverse`, which works at the level of
  sequences with a sequence eventually bounded away from `0`).
* **(d)** `Direct.field : Field R1D`, all axioms checked pointwise (`add_assoc'`, …,
  `left_distrib'`, `mul_inv_cancel'`).  The operations agree with the book's:
  `problem1_d_add_direct`, `problem1_d_mul_direct`, `problem1_d_neg_direct`,
  `problem1_d_zero_direct`, `problem1_d_one_direct`.
* **(e)** With Spivak's `P` (a class is positive when its sequences are eventually larger
  than a positive rational): `problem1_e_direct : OrderedFieldP R1D PD`, together with the
  induced `LinearOrder` and `IsStrictOrderedRing` instances.
* **(f)** `problem1_f_direct`: every Cauchy sequence of elements of `R1D` (for the order
  defined by `P`) converges — by the diagonal argument: approximate `sₙ` within `1/(n+1)` by
  a rational `qₙ`; `{qₙ}` is a Cauchy sequence of rationals and its class is the limit.
-/
import SpivakCalculus.Chapter29Problems

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option warn.classDefReducibility false

noncomputable section

namespace Spivak
namespace Chapter29
namespace Problem1
namespace Direct

/-! ## Representatives -/

/-- The analyst's real numbers of Problem 1 (the same classes as `R1`), on which the field
structure is built directly. -/
def R1D : Type := R1

/-- The underlying element of `R1`. -/
def toR1 (α : R1D) : R1 := α

/-- The class of a Cauchy sequence. -/
def mkD {a : ℕ → ℚ} (ha : IsCauchy a) : R1D := mkR ha

@[simp] theorem toCau_apply {a : ℕ → ℚ} (ha : IsCauchy a) (n : ℕ) : toCau ha n = a n := rfl

theorem carrier_mkD {a : ℕ → ℚ} (ha : IsCauchy a) : (toR1 (mkD ha)).1 = cls a := rfl

/-- A chosen representative sequence of a class. -/
def rep (α : R1D) : ℕ → ℚ := (toR1 α).2.choose

theorem rep_cauchy (α : R1D) : IsCauchy (rep α) := (toR1 α).2.choose_spec.1

theorem rep_carrier (α : R1D) : (toR1 α).1 = cls (rep α) := (toR1 α).2.choose_spec.2

theorem eq_mk (α : R1D) : α = mkD (rep_cauchy α) := Subtype.ext (rep_carrier α)

theorem exists_mk (α : R1D) : ∃ (a : ℕ → ℚ) (ha : IsCauchy a), mkD ha = α :=
  ⟨rep α, rep_cauchy α, (eq_mk α).symm⟩

theorem mk_eq_mk {a b : ℕ → ℚ} {ha : IsCauchy a} {hb : IsCauchy b} :
    mkD ha = mkD hb ↔ SeqEquiv a b := by
  constructor
  · intro h
    have h1 : (toR1 (mkD ha)).1 = (toR1 (mkD hb)).1 := by rw [h]
    rw [carrier_mkD, carrier_mkD] at h1
    have : a ∈ cls b := h1 ▸ mem_cls_self ha
    exact this.2
  · intro h; exact Subtype.ext (cls_eq_of_equiv h)

theorem mk_congr {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) (h : a = b) :
    mkD ha = mkD hb := by subst h; rfl

theorem eq_mk_of_mem {α : R1D} {a : ℕ → ℚ} (h : a ∈ (toR1 α).1) :
    α = mkD (isCauchy_of_mem h) := by
  apply Subtype.ext
  show (toR1 α).1 = cls a
  rw [rep_carrier] at h ⊢
  exact cls_eq_of_equiv (problem1_a_symm h.2)

/-! ## Sequence-level facts -/

theorem neg_cauchy {a : ℕ → ℚ} (ha : IsCauchy a) : IsCauchy (-a) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  simp only [Pi.neg_apply]
  rw [show -a m - -a n = -(a m - a n) by ring, abs_neg]; exact hN m n hm hn

theorem neg_wd {a b : ℕ → ℚ} (h : SeqEquiv a b) : SeqEquiv (-a) (-b) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [Pi.neg_apply]
  rw [show -a n - -b n = -(a n - b n) by ring, abs_neg]; exact hN n hn

theorem sub_cauchy {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) : IsCauchy (a - b) := by
  rw [sub_eq_add_neg]; exact problem1_c_add_cauchy ha (neg_cauchy hb)

/-! ## The operations (Spivak's, on representatives) -/

instance : Zero R1D := ⟨mkD (isCauchy_const 0)⟩
instance : One R1D := ⟨mkD (isCauchy_const 1)⟩
instance : Add R1D := ⟨fun α β => mkD (problem1_c_add_cauchy (rep_cauchy α) (rep_cauchy β))⟩
instance : Neg R1D := ⟨fun α => mkD (neg_cauchy (rep_cauchy α))⟩
instance : Mul R1D := ⟨fun α β => mkD (problem1_c_mul_cauchy (rep_cauchy α) (rep_cauchy β))⟩

theorem zero_def : (0 : R1D) = mkD (isCauchy_const 0) := rfl
theorem one_def : (1 : R1D) = mkD (isCauchy_const 1) := rfl

theorem rep_equiv {a : ℕ → ℚ} (ha : IsCauchy a) : SeqEquiv (rep (mkD ha)) a := by
  have h : rep (mkD ha) ∈ (toR1 (mkD ha)).1 := by
    rw [rep_carrier]; exact mem_cls_self (rep_cauchy _)
  exact h.2

/-- `α + β` is the class of `{aₙ + bₙ}`. -/
theorem mk_add {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    mkD ha + mkD hb = mkD (problem1_c_add_cauchy ha hb) :=
  mk_eq_mk.mpr (problem1_c_add_wd (rep_equiv ha) (rep_equiv hb))

/-- `-α` is the class of `{-aₙ}`. -/
theorem mk_neg {a : ℕ → ℚ} (ha : IsCauchy a) : -mkD ha = mkD (neg_cauchy ha) :=
  mk_eq_mk.mpr (neg_wd (rep_equiv ha))

/-- `α · β` is the class of `{aₙ · bₙ}`. -/
theorem mk_mul {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    mkD ha * mkD hb = mkD (problem1_c_mul_cauchy ha hb) :=
  mk_eq_mk.mpr (problem1_c_mul_wd (rep_cauchy _) ha (rep_cauchy _) hb (rep_equiv ha) (rep_equiv hb))

open Classical in
/-- The inverse: `0⁻¹ = 0`; for `α ≠ 0` it is the class of a sequence `{bₙ}` with
`{aₙ bₙ} ∼ 1` (`problem1_d_inverse`). -/
def invD (α : R1D) : R1D :=
  if h : SeqEquiv (rep α) (fun _ => 0) then 0
  else mkD (problem1_d_inverse (rep_cauchy α) h).choose_spec.1

instance : Inv R1D := ⟨invD⟩

/-! ## The field axioms, checked on representatives -/

theorem add_assoc' (α β γ : R1D) : α + β + γ = α + (β + γ) := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  obtain ⟨b, hb, rfl⟩ := exists_mk β
  obtain ⟨c, hc, rfl⟩ := exists_mk γ
  simp only [mk_add]; exact mk_congr _ _ (add_assoc a b c)

theorem add_comm' (α β : R1D) : α + β = β + α := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  obtain ⟨b, hb, rfl⟩ := exists_mk β
  simp only [mk_add]; exact mk_congr _ _ (add_comm a b)

theorem add_zero' (α : R1D) : α + 0 = α := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  rw [zero_def, mk_add]; exact mk_congr _ _ (by funext n; simp)

theorem zero_add' (α : R1D) : 0 + α = α := by rw [add_comm', add_zero']

theorem neg_add_cancel' (α : R1D) : -α + α = 0 := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  rw [zero_def, mk_neg, mk_add]; exact mk_congr _ _ (by funext n; simp)

theorem mul_assoc' (α β γ : R1D) : α * β * γ = α * (β * γ) := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  obtain ⟨b, hb, rfl⟩ := exists_mk β
  obtain ⟨c, hc, rfl⟩ := exists_mk γ
  simp only [mk_mul]; exact mk_congr _ _ (mul_assoc a b c)

theorem mul_comm' (α β : R1D) : α * β = β * α := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  obtain ⟨b, hb, rfl⟩ := exists_mk β
  simp only [mk_mul]; exact mk_congr _ _ (mul_comm a b)

theorem mul_one' (α : R1D) : α * 1 = α := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  rw [one_def, mk_mul]; exact mk_congr _ _ (by funext n; simp)

theorem mul_zero' (α : R1D) : α * 0 = 0 := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  rw [zero_def, mk_mul]; exact mk_congr _ _ (by funext n; simp)

theorem left_distrib' (α β γ : R1D) : α * (β + γ) = α * β + α * γ := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  obtain ⟨b, hb, rfl⟩ := exists_mk β
  obtain ⟨c, hc, rfl⟩ := exists_mk γ
  simp only [mk_add, mk_mul]; exact mk_congr _ _ (mul_add a b c)

theorem mk_eq_zero {a : ℕ → ℚ} (ha : IsCauchy a) : mkD ha = 0 ↔ SeqEquiv a (fun _ => 0) :=
  mk_eq_mk

theorem zero_ne_one' : (0 : R1D) ≠ 1 := by
  rw [zero_def, one_def, Ne, mk_eq_mk]
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  have := hN (N + 1) (by omega)
  norm_num at this

theorem mul_inv_cancel' {α : R1D} (h : α ≠ 0) : α * α⁻¹ = 1 := by
  have h0 : ¬ SeqEquiv (rep α) (fun _ => 0) := by
    intro h'; apply h; rw [eq_mk α]; exact (mk_eq_zero _).mpr h'
  show α * invD α = 1
  rw [invD, dif_neg h0]
  have e : α * mkD (problem1_d_inverse (rep_cauchy α) h0).choose_spec.1 =
      mkD (rep_cauchy α) * mkD (problem1_d_inverse (rep_cauchy α) h0).choose_spec.1 :=
    congrArg (· * _) (eq_mk α)
  rw [e, mk_mul, one_def, mk_eq_mk]
  exact (problem1_d_inverse (rep_cauchy α) h0).choose_spec.2

theorem inv_zero' : (0 : R1D)⁻¹ = 0 := by
  show invD 0 = 0
  have : SeqEquiv (rep 0) (fun _ => 0) := rep_equiv (isCauchy_const 0)
  rw [invD, dif_pos this]

instance addCommGroup : AddCommGroup R1D where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  neg_add_cancel := neg_add_cancel'
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **Problem 1 (d), directly.** The classes of Cauchy sequences form a field, with the
operations defined on representatives. -/
instance field : Field R1D where
  __ := addCommGroup
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc := mul_assoc'
  one_mul α := by rw [mul_comm', mul_one']
  mul_one := mul_one'
  zero_mul α := by rw [mul_comm', mul_zero']
  mul_zero := mul_zero'
  left_distrib := left_distrib'
  right_distrib α β γ := by rw [mul_comm', left_distrib', mul_comm' γ, mul_comm' γ]
  mul_comm := mul_comm'
  exists_pair_ne := ⟨0, 1, zero_ne_one'⟩
  mul_inv_cancel _ := mul_inv_cancel'
  inv_zero := inv_zero'
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem mk_sub {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    mkD ha - mkD hb = mkD (sub_cauchy ha hb) := by
  rw [sub_eq_add_neg, mk_neg, mk_add]; exact mk_congr _ _ (sub_eq_add_neg a b).symm

/-! ### The operations are Spivak's -/

/-- **Problem 1 (c)/(d)**: `α + β` is the class of `{aₙ + bₙ}` for any `{aₙ} ∈ α`,
`{bₙ} ∈ β`. -/
theorem problem1_d_add_direct {α β : R1D} {a b : ℕ → ℚ} (ha : a ∈ (toR1 α).1)
    (hb : b ∈ (toR1 β).1) : (toR1 (α + β)).1 = cls (a + b) := by
  rw [eq_mk_of_mem ha, eq_mk_of_mem hb, mk_add]; rfl

/-- **Problem 1 (c)/(d)**: `α · β` is the class of `{aₙ · bₙ}`. -/
theorem problem1_d_mul_direct {α β : R1D} {a b : ℕ → ℚ} (ha : a ∈ (toR1 α).1)
    (hb : b ∈ (toR1 β).1) : (toR1 (α * β)).1 = cls (a * b) := by
  rw [eq_mk_of_mem ha, eq_mk_of_mem hb, mk_mul]; rfl

/-- `-α` is the class of `{-aₙ}`. -/
theorem problem1_d_neg_direct {α : R1D} {a : ℕ → ℚ} (ha : a ∈ (toR1 α).1) :
    (toR1 (-α)).1 = cls (-a) := by
  rw [eq_mk_of_mem ha, mk_neg]; rfl

/-- `0` is the class of the constant sequence `0`, `1` that of the constant `1`. -/
theorem problem1_d_zero_direct : (toR1 (0 : R1D)).1 = cls (fun _ => 0) := rfl

theorem problem1_d_one_direct : (toR1 (1 : R1D)).1 = cls (fun _ => 1) := rfl

/-- For `α ≠ 0`, `α⁻¹` is the class of a Cauchy sequence `{bₙ}` with `{aₙ bₙ} ∼ 1` for
`{aₙ} ∈ α`. -/
theorem problem1_d_inv_direct {α : R1D} (h : α ≠ 0) {a : ℕ → ℚ} (ha : a ∈ (toR1 α).1) :
    ∃ b, IsCauchy b ∧ SeqEquiv (a * b) (fun _ => 1) ∧ (toR1 α⁻¹).1 = cls b := by
  obtain ⟨b, hb, hbeq⟩ := exists_mk α⁻¹
  refine ⟨b, hb, ?_, by rw [← hbeq]; rfl⟩
  have := mul_inv_cancel₀ h
  rw [← hbeq, eq_mk_of_mem ha, mk_mul, one_def, mk_eq_mk] at this
  exact this

/-! ## (e) The ordered field -/

/-- Spivak's positive set `P` (for the direct structure): a class is positive if one of its
sequences is eventually larger than some positive rational. -/
def PD (α : R1D) : Prop := P (toR1 α)

theorem PD_mk {a : ℕ → ℚ} (ha : IsCauchy a) : PD (mkD ha) ↔ CauSeq.Pos (toCau ha) := by
  constructor
  · rintro ⟨b, hb, ε, hε, N, hN⟩
    rw [carrier_mkD] at hb
    obtain ⟨N', hN'⟩ := hb.2 (ε / 2) (by linarith)
    refine ⟨ε / 2, by linarith, max N N' + 1, fun j hj => ?_⟩
    have h1 := hN j (by omega)
    have h2 := hN' j (by omega)
    rw [toCau_apply]
    have := (abs_lt.mp h2).2
    linarith
  · rintro ⟨K, hK, i, hi⟩
    refine ⟨a, mem_cls_self ha, K / 2, by linarith, i, fun n hn => ?_⟩
    have := hi n hn.le
    rw [toCau_apply] at this
    linarith

theorem toCau_neg {a : ℕ → ℚ} (ha : IsCauchy a) : toCau (neg_cauchy ha) = -toCau ha :=
  CauSeq.ext fun _ => rfl

theorem toCau_add {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    toCau (problem1_c_add_cauchy ha hb) = toCau ha + toCau hb :=
  CauSeq.ext fun _ => rfl

theorem toCau_mul {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    toCau (problem1_c_mul_cauchy ha hb) = toCau ha * toCau hb :=
  CauSeq.ext fun _ => rfl

theorem mk_eq_zero_iff {a : ℕ → ℚ} (ha : IsCauchy a) : mkD ha = 0 ↔ CauSeq.LimZero (toCau ha) := by
  rw [mk_eq_zero]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun j hj => by have := hN j (by omega); simpa using this⟩
  · intro h ε hε
    obtain ⟨i, hi⟩ := h ε hε
    exact ⟨i, fun n hn => by have := hi n hn.le; simpa using this⟩

theorem not_pos_and_neg_pos (f : CauSeq ℚ abs) : ¬ (f.Pos ∧ (-f).Pos) := by
  rintro ⟨h1, h2⟩
  have h := CauSeq.add_pos h1 h2
  rw [show f + -f = 0 from CauSeq.ext fun n => by simp] at h
  exact CauSeq.not_limZero_of_pos h CauSeq.zero_limZero

/-- **Problem 1 (e), directly.** With this `P`, `R1D` is an ordered field. -/
theorem problem1_e_direct : Chapter28.OrderedFieldP R1D PD where
  trichotomy α := by
    obtain ⟨a, ha, rfl⟩ := exists_mk α
    rw [mk_neg ha, PD_mk ha, PD_mk (neg_cauchy ha), mk_eq_zero_iff ha, toCau_neg ha]
    set f := toCau ha
    rcases CauSeq.trichotomy f with h | h | h
    · exact Or.inr (Or.inl ⟨CauSeq.not_limZero_of_pos h, h,
        fun h' => not_pos_and_neg_pos f ⟨h, h'⟩⟩)
    · refine Or.inl ⟨h, fun h' => CauSeq.not_limZero_of_pos h' h,
        fun h' => CauSeq.not_limZero_of_pos h' (CauSeq.neg_limZero h)⟩
    · refine Or.inr (Or.inr ⟨fun h' => CauSeq.not_limZero_of_pos h (CauSeq.neg_limZero h'),
        fun h' => not_pos_and_neg_pos f ⟨h', h⟩, h⟩)
  add_mem α β hα hβ := by
    obtain ⟨a, ha, rfl⟩ := exists_mk α
    obtain ⟨b, hb, rfl⟩ := exists_mk β
    rw [PD_mk ha] at hα
    rw [PD_mk hb] at hβ
    rw [mk_add ha hb, PD_mk (problem1_c_add_cauchy ha hb), toCau_add ha hb]; exact CauSeq.add_pos hα hβ
  mul_mem α β hα hβ := by
    obtain ⟨a, ha, rfl⟩ := exists_mk α
    obtain ⟨b, hb, rfl⟩ := exists_mk β
    rw [PD_mk ha] at hα
    rw [PD_mk hb] at hβ
    rw [mk_mul ha hb, PD_mk (problem1_c_mul_cauchy ha hb), toCau_mul ha hb]; exact CauSeq.mul_pos hα hβ

/-- The order induced by `P`. -/
instance linearOrder : LinearOrder R1D := problem1_e_direct.toLinearOrder

instance isStrictOrderedRing : IsStrictOrderedRing R1D := problem1_e_direct.isStrictOrderedRing

theorem lt_iff_PD (α β : R1D) : α < β ↔ PD (β - α) := problem1_e_direct.lt_iff α β

theorem pos_iff_PD (α : R1D) : 0 < α ↔ PD α := by rw [lt_iff_PD, sub_zero]

/-! ### The rationals inside `R1D` -/

/-- The rational `q`, as the class of the constant sequence. -/
def ofQ (q : ℚ) : R1D := mkD (isCauchy_const q)

theorem ofQ_sub (q r : ℚ) : ofQ (q - r) = ofQ q - ofQ r := by
  unfold ofQ; rw [mk_sub]

theorem ofQ_neg (q : ℚ) : ofQ (-q) = -ofQ q := by
  unfold ofQ; rw [mk_neg]

theorem ofQ_zero : ofQ 0 = 0 := rfl

theorem ofQ_add (q r : ℚ) : ofQ (q + r) = ofQ q + ofQ r := by
  unfold ofQ; rw [mk_add]

theorem ofQ_three (δ : ℚ) : ofQ δ = ofQ (δ / 3) + ofQ (δ / 3) + ofQ (δ / 3) := by
  rw [← ofQ_add, ← ofQ_add]; congr 1; ring

theorem pos_const {q : ℚ} : CauSeq.Pos (toCau (isCauchy_const q)) ↔ 0 < q := by
  constructor
  · rintro ⟨K, hK, i, hi⟩; have := hi i le_rfl; rw [toCau_apply] at this; linarith
  · intro h; exact ⟨q, h, 0, fun j _ => le_rfl⟩

theorem ofQ_lt_ofQ {q r : ℚ} : ofQ q < ofQ r ↔ q < r := by
  rw [lt_iff_PD, ← ofQ_sub, ofQ, PD_mk, pos_const, sub_pos]

theorem ofQ_le_ofQ {q r : ℚ} : ofQ q ≤ ofQ r ↔ q ≤ r := by
  rw [← not_lt, ← not_lt, ofQ_lt_ofQ]

theorem ofQ_abs (q : ℚ) : ofQ |q| = |ofQ q| := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← ofQ_zero]; exact ofQ_le_ofQ.mpr h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by rw [← ofQ_zero]; exact ofQ_le_ofQ.mpr h), ofQ_neg]

/-- If `aₙ ≤ r` for all large `n`, then the class of `{aₙ}` is `≤ r`. -/
theorem mk_le_ofQ {a : ℕ → ℚ} (ha : IsCauchy a) {r : ℚ} (h : ∃ N, ∀ n, N < n → a n ≤ r) :
    mkD ha ≤ ofQ r := by
  obtain ⟨N, hN⟩ := h
  rw [← not_lt, lt_iff_PD, ofQ, mk_sub, PD_mk]
  rintro ⟨K, hK, i, hi⟩
  have h1 := hi (max i (N + 1)) (le_max_left _ _)
  have h2 := hN (max i (N + 1)) (by omega)
  rw [toCau_apply] at h1
  simp only [Pi.sub_apply] at h1
  linarith

/-- If `r ≤ aₙ` for all large `n`, then `r ≤` the class of `{aₙ}`. -/
theorem ofQ_le_mk {a : ℕ → ℚ} (ha : IsCauchy a) {r : ℚ} (h : ∃ N, ∀ n, N < n → r ≤ a n) :
    ofQ r ≤ mkD ha := by
  obtain ⟨N, hN⟩ := h
  rw [← not_lt, lt_iff_PD, ofQ, mk_sub, PD_mk]
  rintro ⟨K, hK, i, hi⟩
  have h1 := hi (max i (N + 1)) (le_max_left _ _)
  have h2 := hN (max i (N + 1)) (by omega)
  rw [toCau_apply] at h1
  simp only [Pi.sub_apply] at h1
  linarith

/-- Every positive element of `R1D` exceeds a positive rational. -/
theorem exists_ofQ_lt {ε : R1D} (hε : 0 < ε) : ∃ δ : ℚ, 0 < δ ∧ ofQ δ < ε := by
  obtain ⟨a, ha, rfl⟩ := exists_mk ε
  rw [pos_iff_PD, PD_mk] at hε
  obtain ⟨K, hK, i, hi⟩ := hε
  refine ⟨K / 2, by linarith, ?_⟩
  rw [lt_iff_PD, ofQ, mk_sub, PD_mk]
  refine ⟨K / 2, by linarith, i, fun j hj => ?_⟩
  have := hi j hj
  rw [toCau_apply] at this ⊢
  simp only [Pi.sub_apply]
  linarith

/-- Every element of `R1D` is within any positive rational `δ` of a rational. -/
theorem exists_ofQ_near (α : R1D) {δ : ℚ} (hδ : 0 < δ) : ∃ q : ℚ, |α - ofQ q| ≤ ofQ δ := by
  obtain ⟨a, ha, rfl⟩ := exists_mk α
  obtain ⟨N, hN⟩ := ha δ hδ
  refine ⟨a (N + 1), ?_⟩
  rw [abs_le, show ofQ (a (N + 1)) = mkD (isCauchy_const (a (N + 1))) from rfl, mk_sub]
  constructor
  · rw [← ofQ_neg]
    exact ofQ_le_mk _ ⟨N, fun n hn => by
      have := hN n (N + 1) hn (by omega)
      simp only [Pi.sub_apply]; linarith [(abs_lt.mp this).1]⟩
  · exact mk_le_ofQ _ ⟨N, fun n hn => by
      have := hN n (N + 1) hn (by omega)
      simp only [Pi.sub_apply]; linarith [(abs_lt.mp this).2]⟩

/-! ## (f) Completeness -/

/-- `|x| < ε` in the ordering given by `P`: `-ε < x < ε`. -/
def NearPD (x ε : R1D) : Prop := PD (ε - x) ∧ PD (ε + x)

theorem nearPD_iff (x ε : R1D) : NearPD x ε ↔ |x| < ε := by
  unfold NearPD
  rw [abs_lt, ← lt_iff_PD, show ε + x = x - -ε by ring, ← lt_iff_PD]
  exact and_comm

/-- A Cauchy sequence of elements of `R1D` (for the order defined by `P`). -/
def CauchyPD (s : ℕ → R1D) : Prop :=
  ∀ ε, PD ε → ∃ N : ℕ, ∀ m n, N < m → N < n → NearPD (s m - s n) ε

/-- `s` converges to `L` (for the order defined by `P`). -/
def ConvergesPD (s : ℕ → R1D) (L : R1D) : Prop :=
  ∀ ε, PD ε → ∃ N : ℕ, ∀ n, N < n → NearPD (s n - L) ε

theorem one_div_succ_le {M n : ℕ} (h : M ≤ n) : (1 : ℚ) / (n + 1) ≤ 1 / (M + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- **Problem 1 (f), directly.** Every Cauchy sequence of real numbers (elements of `R1D`)
converges.  Diagonal argument: choose rationals `qₙ` with `|sₙ - qₙ| ≤ 1/(n+1)`; then
`{qₙ}` is a Cauchy sequence of rationals, and its class is the limit. -/
theorem problem1_f_direct (s : ℕ → R1D) (hs : CauchyPD s) : ∃ L, ConvergesPD s L := by
  have hs' : ∀ ε : R1D, 0 < ε → ∃ N : ℕ, ∀ m n, N < m → N < n → |s m - s n| < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε ((pos_iff_PD ε).mp hε)
    exact ⟨N, fun m n hm hn => (nearPD_iff _ _).mp (hN m n hm hn)⟩
  have hq : ∀ n : ℕ, ∃ q : ℚ, |s n - ofQ q| ≤ ofQ (1 / (n + 1)) :=
    fun n => exists_ofQ_near (s n) (by positivity)
  choose q hq using hq
  -- `{qₙ}` is a Cauchy sequence of rationals
  have hqc : IsCauchy q := by
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by linarith)
    obtain ⟨N, hN⟩ := hs' (ofQ (δ / 3)) (by rw [← ofQ_zero, ofQ_lt_ofQ]; linarith)
    refine ⟨max N M, fun m n hm hn => ?_⟩
    have e1 := hq m
    have e2 := hq n
    have e3 := hN m n (by omega) (by omega)
    have f1 : ofQ (1 / (m + 1)) ≤ ofQ (δ / 3) :=
      ofQ_le_ofQ.mpr (le_trans (one_div_succ_le (by omega : M ≤ m)) hM.le)
    have f2 : ofQ (1 / (n + 1)) ≤ ofQ (δ / 3) :=
      ofQ_le_ofQ.mpr (le_trans (one_div_succ_le (by omega : M ≤ n)) hM.le)
    have key : |ofQ (q m - q n)| < ofQ δ := by
      rw [ofQ_sub]
      have t : ofQ (q m) - ofQ (q n) =
          -(s m - ofQ (q m)) + (s m - s n) + (s n - ofQ (q n)) := by ring
      rw [t, ofQ_three δ]
      calc |-(s m - ofQ (q m)) + (s m - s n) + (s n - ofQ (q n))|
          ≤ |-(s m - ofQ (q m)) + (s m - s n)| + |s n - ofQ (q n)| := abs_add_le _ _
        _ ≤ |-(s m - ofQ (q m))| + |s m - s n| + |s n - ofQ (q n)| := by
          linarith [abs_add_le (-(s m - ofQ (q m))) (s m - s n)]
        _ < ofQ (δ / 3) + ofQ (δ / 3) + ofQ (δ / 3) := by
          rw [abs_neg]; linarith
    rw [← ofQ_abs, ofQ_lt_ofQ] at key
    exact key
  refine ⟨mkD hqc, fun ε hε => ?_⟩
  rw [← pos_iff_PD] at hε
  obtain ⟨δ, hδ, hδε⟩ := exists_ofQ_lt hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by linarith)
  obtain ⟨N, hN⟩ := hqc (δ / 3) (by linarith)
  refine ⟨max N M, fun n hn => ?_⟩
  rw [nearPD_iff]
  -- `|qₙ - L| ≤ δ/3`
  have hL : |ofQ (q n) - mkD hqc| ≤ ofQ (δ / 3) := by
    rw [abs_le, show ofQ (q n) = mkD (isCauchy_const (q n)) from rfl, mk_sub]
    constructor
    · rw [← ofQ_neg]
      exact ofQ_le_mk _ ⟨N, fun m hm => by
        have := hN n m (by omega) hm
        simp only [Pi.sub_apply]; linarith [(abs_lt.mp this).1]⟩
    · exact mk_le_ofQ _ ⟨N, fun m hm => by
        have := hN n m (by omega) hm
        simp only [Pi.sub_apply]; linarith [(abs_lt.mp this).2]⟩
  have e1 := hq n
  have f1 : ofQ (1 / (n + 1)) ≤ ofQ (δ / 3) :=
    ofQ_le_ofQ.mpr (le_trans (one_div_succ_le (by omega : M ≤ n)) hM.le)
  have f2 := ofQ_three δ
  have f3 : (0 : R1D) < ofQ (δ / 3) := by rw [← ofQ_zero, ofQ_lt_ofQ]; linarith
  calc |s n - mkD hqc| = |(s n - ofQ (q n)) + (ofQ (q n) - mkD hqc)| := by ring_nf
    _ ≤ |s n - ofQ (q n)| + |ofQ (q n) - mkD hqc| := abs_add_le _ _
    _ < ε := by linarith

/-- In particular: `R1D`, built directly from Cauchy sequences of rationals, is an ordered
field (with Spivak's `P`) in which every Cauchy sequence converges. -/
theorem problem1_direct_summary :
    Chapter28.OrderedFieldP R1D PD ∧ ∀ s : ℕ → R1D, CauchyPD s → ∃ L, ConvergesPD s L :=
  ⟨problem1_e_direct, problem1_f_direct⟩

end Direct
end Problem1
end Chapter29
end Spivak

end
