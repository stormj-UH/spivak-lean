/-
# Spivak, *Calculus*, Chapter 29: Problems

Both problems, every part.  Each asks for a different construction of the real numbers.

**Problem 1** (the analyst's real numbers).  `IsCauchy` (Cauchy sequences of rationals) and
`SeqEquiv` (`lim (aₙ - bₙ) = 0`) are Spivak's definitions; a real number is a class
`cls a = {b : b Cauchy, b ∼ a}` and `R1` is the set of such classes (sets of sequences).
(a) `problem1_a_refl/symm/trans`; (b) `problem1_b`, `problem1_b_hint`;
(c) `problem1_c_add_cauchy`, `problem1_c_add_wd`, `problem1_c_add_cls`,
`problem1_c_mul_cauchy`, `problem1_c_mul_wd`, `problem1_c_mul_cls`;
(d) the `Field R1` instance, whose operations are Spivak's (`problem1_d_add`,
`problem1_d_mul`, `problem1_d_zero`, `problem1_d_one`), with the interesting point, the
inverse, done at the level of sequences (`problem1_d_inverse`); (e) `P` and
`problem1_e : OrderedFieldP R1 P` (and `P_forall`: `P` does not depend on the representative);
(f) `problem1_f`: every Cauchy sequence in `R1` (for the order defined by `P`) converges.
The field axioms, (e) and (f) are verified by means of the bijection `val : R1 → ℝ`
(`val_injective`, `val_surjective`, `valRingEquiv`), which sends the class of `{aₙ}` to its
limit; Mathlib's `CauSeq` facts are used for the product of Cauchy sequences.

**Problem 2** (the high-school student's real numbers).  `Dec` is the type of pairs
`(a, {bₙ})`, `a ∈ ℤ`, `bₙ ∈ {0,…,9}` not eventually 9.
(a) the lexicographic order `lt` (a strict linear order: `problem2_a_trans`,
`problem2_a_trichotomy`, `lt_iff_val`) and the least upper bound property `problem2_a`.
(b) `trunc α k` is `αₖ`, `prime r` is `r′` (`prime_finite`, `prime_trunc`, `finite_form_add`,
`finite_form_mul`), `spivakAdd α β = sup{(αₖ + βₖ)′}`; the decimals form a field
(`problem2_b_add`: its addition is Spivak's, `problem2_b_mul`, `problem2_b_neg`,
`problem2_b_zero`, `problem2_b_one`), inverses (`spivakInvPos`, `problem2_b_inv`,
`problem2_b_mul_inv`), and in fact a complete ordered field with the order of (a)
(`problem2_b_ordered`, `problem2_b_order`, `problem2_b_complete`).
**Correction to Spivak:** multiplication cannot be "defined similarly" as `sup{(αₖβₖ)′}` for
negative numbers (`problem2_b_naive_mul_fails`: `α = β = -1/3`); it works for `α, β ≥ 0`
(`val_spivakMulNN`) and is extended by the rule of signs (`spivakMul`).
-/
import SpivakCalculus.Chapter29

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace Spivak
namespace Chapter29

/-! ## Problem 1: the analyst's real numbers (Cauchy sequences) -/

namespace Problem1

/-- A Cauchy sequence of rational numbers (Spivak's definition, with rational `ε`). -/
def IsCauchy (a : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ m n, N < m → N < n → |a m - a n| < ε

/-- `{aₙ} ∼ {bₙ}` : `lim (aₙ - bₙ) = 0`. -/
def SeqEquiv (a b : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N < n → |a n - b n| < ε

/-- **Problem 1 (a)**, reflexivity: `{aₙ} ∼ {aₙ}`. -/
theorem problem1_a_refl (a : ℕ → ℚ) : SeqEquiv a a :=
  fun ε hε => ⟨0, fun n _ => by simpa using hε⟩

/-- **Problem 1 (a)**, symmetry: `{bₙ} ∼ {aₙ}` if `{aₙ} ∼ {bₙ}`. -/
theorem problem1_a_symm {a b : ℕ → ℚ} (h : SeqEquiv a b) : SeqEquiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [abs_sub_comm]; exact hN n hn⟩

/-- **Problem 1 (a)**, transitivity: `{aₙ} ∼ {cₙ}` if `{aₙ} ∼ {bₙ}` and `{bₙ} ∼ {cₙ}`. -/
theorem problem1_a_trans {a b c : ℕ → ℚ} (h1 : SeqEquiv a b) (h2 : SeqEquiv b c) :
    SeqEquiv a c := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := hN1 n (lt_of_le_of_lt (le_max_left _ _) hn)
  have e2 := hN2 n (lt_of_le_of_lt (le_max_right _ _) hn)
  calc |a n - c n| = |(a n - b n) + (b n - c n)| := by ring_nf
    _ ≤ |a n - b n| + |b n - c n| := abs_add_le _ _
    _ < ε := by linarith

/-- The set of all (Cauchy) sequences equivalent to `{aₙ}`. -/
def cls (a : ℕ → ℚ) : Set (ℕ → ℚ) := {b | IsCauchy b ∧ SeqEquiv b a}

theorem mem_cls_self {a : ℕ → ℚ} (ha : IsCauchy a) : a ∈ cls a := ⟨ha, problem1_a_refl a⟩

theorem cls_eq_of_equiv {a b : ℕ → ℚ} (h : SeqEquiv a b) : cls a = cls b := by
  ext c
  exact ⟨fun ⟨hc, hca⟩ => ⟨hc, problem1_a_trans hca h⟩,
    fun ⟨hc, hcb⟩ => ⟨hc, problem1_a_trans hcb (problem1_a_symm h)⟩⟩

/-- **Problem 1 (b)**, the hint: if `{cₙ}` lies in both `α` and `β`, then `α` and `β` both
consist precisely of the sequences equivalent to `{cₙ}`. -/
theorem problem1_b_hint {a b c : ℕ → ℚ} (hca : c ∈ cls a) (hcb : c ∈ cls b) :
    cls a = cls c ∧ cls b = cls c :=
  ⟨cls_eq_of_equiv (problem1_a_symm hca.2), cls_eq_of_equiv (problem1_a_symm hcb.2)⟩

/-- **Problem 1 (b).** Either `α ∩ β = ∅` or `α = β`. -/
theorem problem1_b (a b : ℕ → ℚ) : cls a ∩ cls b = ∅ ∨ cls a = cls b := by
  by_cases h : cls a ∩ cls b = ∅
  · exact Or.inl h
  · right
    obtain ⟨c, hca, hcb⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨h1, h2⟩ := problem1_b_hint hca hcb
    rw [h1, h2]

/-! ### Relation with Mathlib's `CauSeq` -/

theorem isCauchy_iff (a : ℕ → ℚ) : IsCauchy a ↔ IsCauSeq abs a := by
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun j hj => hN j (N + 1) (by omega) (by omega)⟩
  · intro h ε hε
    obtain ⟨i, hi⟩ := h (ε / 2) (by linarith)
    refine ⟨i, fun m n hm hn => ?_⟩
    have e1 := hi m hm.le
    have e2 := hi n hn.le
    calc |a m - a n| = |(a m - a i) - (a n - a i)| := by ring_nf
      _ ≤ |a m - a i| + |a n - a i| := abs_sub _ _
      _ < ε := by linarith

theorem seqEquiv_iff (f g : CauSeq ℚ abs) : SeqEquiv f g ↔ f ≈ g := by
  show _ ↔ CauSeq.LimZero (f - g)
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun j hj => by rw [CauSeq.sub_apply]; exact hN j (by omega)⟩
  · intro h ε hε
    obtain ⟨i, hi⟩ := h ε hε
    exact ⟨i, fun n hn => by have := hi n hn.le; rwa [CauSeq.sub_apply] at this⟩

/-- The Cauchy sequence as a `CauSeq`. -/
def toCau {a : ℕ → ℚ} (ha : IsCauchy a) : CauSeq ℚ abs := ⟨a, (isCauchy_iff a).mp ha⟩

/-- **Problem 1 (c)**: `{aₙ + bₙ}` is a Cauchy sequence. -/
theorem problem1_c_add_cauchy {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    IsCauchy (a + b) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun m n hm hn => ?_⟩
  have e1 := hN1 m n (lt_of_le_of_lt (le_max_left _ _) hm) (lt_of_le_of_lt (le_max_left _ _) hn)
  have e2 := hN2 m n (lt_of_le_of_lt (le_max_right _ _) hm) (lt_of_le_of_lt (le_max_right _ _) hn)
  simp only [Pi.add_apply]
  calc |a m + b m - (a n + b n)| = |(a m - a n) + (b m - b n)| := by ring_nf
    _ ≤ |a m - a n| + |b m - b n| := abs_add_le _ _
    _ < ε := by linarith

/-- **Problem 1 (c)**: the sum does not depend on the sequences chosen. -/
theorem problem1_c_add_wd {a a' b b' : ℕ → ℚ} (ha : SeqEquiv a a') (hb : SeqEquiv b b') :
    SeqEquiv (a + b) (a' + b') := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e1 := hN1 n (lt_of_le_of_lt (le_max_left _ _) hn)
  have e2 := hN2 n (lt_of_le_of_lt (le_max_right _ _) hn)
  simp only [Pi.add_apply]
  calc |a n + b n - (a' n + b' n)| = |(a n - a' n) + (b n - b' n)| := by ring_nf
    _ ≤ |a n - a' n| + |b n - b' n| := abs_add_le _ _
    _ < ε := by linarith

/-- **Problem 1 (c)**, in terms of the classes: `α + β` is the same class whichever
`{aₙ} ∈ α`, `{bₙ} ∈ β` are chosen. -/
theorem problem1_c_add_cls {a b a' b' : ℕ → ℚ} (ha : a' ∈ cls a) (hb : b' ∈ cls b) :
    cls (a' + b') = cls (a + b) :=
  cls_eq_of_equiv (problem1_c_add_wd ha.2 hb.2)

/-- **Problem 1 (c)**: `{aₙ · bₙ}` is a Cauchy sequence. -/
theorem problem1_c_mul_cauchy {a b : ℕ → ℚ} (ha : IsCauchy a) (hb : IsCauchy b) :
    IsCauchy (a * b) :=
  (isCauchy_iff _).mpr (toCau ha * toCau hb).2

/-- **Problem 1 (c)**: the product is well defined. -/
theorem problem1_c_mul_wd {a a' b b' : ℕ → ℚ} (ha : IsCauchy a) (ha' : IsCauchy a')
    (hb : IsCauchy b) (hb' : IsCauchy b') (h1 : SeqEquiv a a') (h2 : SeqEquiv b b') :
    SeqEquiv (a * b) (a' * b') := by
  have := CauSeq.mul_equiv_mul ((seqEquiv_iff (toCau ha) (toCau ha')).mp h1)
    ((seqEquiv_iff (toCau hb) (toCau hb')).mp h2)
  exact (seqEquiv_iff (toCau ha * toCau hb) (toCau ha' * toCau hb')).mpr this

theorem problem1_c_mul_cls {a b a' b' : ℕ → ℚ} (ha0 : IsCauchy a) (hb0 : IsCauchy b)
    (ha : a' ∈ cls a) (hb : b' ∈ cls b) : cls (a' * b') = cls (a * b) :=
  cls_eq_of_equiv (problem1_c_mul_wd ha.1 ha0 hb.1 hb0 ha.2 hb.2)

/-- Spivak's real numbers of Problem 1: the classes `cls a` of Cauchy sequences. -/
def R1 : Type := {S : Set (ℕ → ℚ) // ∃ a, IsCauchy a ∧ S = cls a}

/-- The class of a Cauchy sequence, as an element of `R1`. -/
def mkR {a : ℕ → ℚ} (ha : IsCauchy a) : R1 := ⟨cls a, a, ha, rfl⟩

theorem isCauchy_of_mem {α : R1} {a : ℕ → ℚ} (ha : a ∈ α.1) : IsCauchy a := by
  obtain ⟨a0, h0, hα⟩ := α.2
  rw [hα] at ha; exact ha.1

/-- The value of a class in Mathlib's `ℝ` (used to transport the field structure). -/
def val (α : R1) : ℝ := Real.mk (toCau α.2.choose_spec.1)

theorem val_eq {α : R1} {a : ℕ → ℚ} (ha : a ∈ α.1) : val α = Real.mk (toCau (isCauchy_of_mem ha)) := by
  unfold val
  rw [Real.mk_eq, ← seqEquiv_iff]
  have h := α.2.choose_spec.2
  rw [h] at ha
  exact problem1_a_symm ha.2

theorem val_mkR {a : ℕ → ℚ} (ha : IsCauchy a) : val (mkR ha) = Real.mk (toCau ha) :=
  val_eq (mem_cls_self ha)

theorem val_injective : Function.Injective val := by
  intro α β h
  obtain ⟨a, ha, hα⟩ := α.2
  obtain ⟨b, hb, hβ⟩ := β.2
  rw [val_eq (show a ∈ α.1 by rw [hα]; exact mem_cls_self ha),
    val_eq (show b ∈ β.1 by rw [hβ]; exact mem_cls_self hb), Real.mk_eq, ← seqEquiv_iff] at h
  apply Subtype.ext
  rw [hα, hβ]; exact cls_eq_of_equiv h

theorem val_surjective : Function.Surjective val := by
  intro x
  induction x using Real.ind_mk with
  | h f =>
    have hf : IsCauchy f := (isCauchy_iff f).mpr f.2
    exact ⟨mkR hf, by rw [val_mkR]; rfl⟩

/-- The bijection `R1 ≃ ℝ`. -/
def valEquiv : R1 ≃ ℝ := Equiv.ofBijective val ⟨val_injective, val_surjective⟩

/-- **Problem 1 (d).** `R1` is a field (the operations are Spivak's: `problem1_d_add`,
`problem1_d_mul`). -/
noncomputable instance : Field R1 := valEquiv.field

theorem val_add (α β : R1) : val (α + β) = val α + val β :=
  valEquiv.apply_symm_apply _
theorem val_mul (α β : R1) : val (α * β) = val α * val β :=
  valEquiv.apply_symm_apply _
theorem val_neg (α : R1) : val (-α) = -val α := valEquiv.apply_symm_apply _
theorem val_zero : val 0 = 0 := valEquiv.apply_symm_apply _
theorem val_one : val 1 = 1 := valEquiv.apply_symm_apply _

/-- `val` as a ring isomorphism. -/
def valRingEquiv : R1 ≃+* ℝ :=
  { valEquiv with
    map_add' := val_add
    map_mul' := val_mul }

theorem val_sub (α β : R1) : val (α - β) = val α - val β := map_sub valRingEquiv α β

theorem carrier_eq_of_val {α : R1} {a : ℕ → ℚ} (ha : IsCauchy a)
    (h : val α = Real.mk (toCau ha)) : α.1 = cls a := by
  have : α = mkR ha := val_injective (by rw [h, val_mkR])
  rw [this]; rfl

/-- **Problem 1 (c)/(d)**: `α + β` is the class of `{aₙ + bₙ}` for any `{aₙ} ∈ α`,
`{bₙ} ∈ β`. -/
theorem problem1_d_add {α β : R1} {a b : ℕ → ℚ} (ha : a ∈ α.1) (hb : b ∈ β.1) :
    (α + β).1 = cls (a + b) := by
  apply carrier_eq_of_val (problem1_c_add_cauchy (isCauchy_of_mem ha) (isCauchy_of_mem hb))
  rw [val_add, val_eq ha, val_eq hb, ← Real.mk_add]; rfl

/-- **Problem 1 (c)/(d)**: `α · β` is the class of `{aₙ · bₙ}`. -/
theorem problem1_d_mul {α β : R1} {a b : ℕ → ℚ} (ha : a ∈ α.1) (hb : b ∈ β.1) :
    (α * β).1 = cls (a * b) := by
  apply carrier_eq_of_val (problem1_c_mul_cauchy (isCauchy_of_mem ha) (isCauchy_of_mem hb))
  rw [val_mul, val_eq ha, val_eq hb, ← Real.mk_mul]; rfl

theorem isCauchy_const (q : ℚ) : IsCauchy (fun _ => q) :=
  fun ε hε => ⟨0, fun m n _ _ => by simpa using hε⟩

/-- `0` is the class of the constant sequence `0`, `1` that of the constant `1`. -/
theorem problem1_d_zero : (0 : R1).1 = cls (fun _ => 0) := by
  apply carrier_eq_of_val (isCauchy_const 0)
  rw [val_zero, ← Real.mk_zero]; rfl

theorem problem1_d_one : (1 : R1).1 = cls (fun _ => 1) := by
  apply carrier_eq_of_val (isCauchy_const 1)
  rw [val_one, ← Real.mk_one]; rfl

/-- **Problem 1 (d)**, the interesting point, at the level of sequences: if `{aₙ}` is a
Cauchy sequence not equivalent to `0`, there is a Cauchy sequence `{bₙ}` with
`{aₙ bₙ} ∼ 1` (namely `bₙ = 1/aₙ` for large `n`). -/
theorem problem1_d_inverse {a : ℕ → ℚ} (ha : IsCauchy a) (h0 : ¬ SeqEquiv a (fun _ => 0)) :
    ∃ b, IsCauchy b ∧ SeqEquiv (a * b) (fun _ => 1) := by
  have hl : ¬ CauSeq.LimZero (toCau ha) := by
    intro hl; apply h0
    intro ε hε
    obtain ⟨i, hi⟩ := hl ε hε
    exact ⟨i, fun n hn => by have := hi n hn.le; show |a n - 0| < ε; rw [sub_zero]; exact this⟩
  refine ⟨CauSeq.inv (toCau ha) hl, (isCauchy_iff _).mpr (CauSeq.inv (toCau ha) hl).2, ?_⟩
  have := CauSeq.mul_inv_cancel hl
  exact (seqEquiv_iff (toCau ha * CauSeq.inv (toCau ha) hl) 1).mpr this

/-- Every nonzero element of `R1` has an inverse. -/
theorem problem1_d_inv_exists (α : R1) (h : α ≠ 0) : ∃ β, α * β = 1 :=
  ⟨α⁻¹, mul_inv_cancel₀ h⟩

/-- **Problem 1 (e).** The positive elements: classes of sequences which are eventually
`> ε` for some rational `ε > 0`. -/
def P (α : R1) : Prop := ∃ a ∈ α.1, ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ n, N < n → ε < a n

theorem P_iff (α : R1) : P α ↔ 0 < val α := by
  constructor
  · rintro ⟨a, ha, ε, hε, N, hN⟩
    rw [val_eq ha, Real.mk_pos]
    exact ⟨ε, hε, N + 1, fun j hj => (hN j (by omega)).le⟩
  · intro h
    obtain ⟨a, ha, hα⟩ := α.2
    have ha' : a ∈ α.1 := by rw [hα]; exact mem_cls_self ha
    rw [val_eq ha', Real.mk_pos] at h
    obtain ⟨K, hK, i, hi⟩ := h
    exact ⟨a, ha', K / 2, by linarith, i, fun n hn => by
      have := hi n hn.le; show K / 2 < a n; simp [toCau] at this; linarith⟩

/-- `P` does not depend on the representative: if `α ∈ P`, every `{aₙ} ∈ α` is eventually
larger than some positive rational. -/
theorem P_forall {α : R1} (h : P α) {a : ℕ → ℚ} (ha : a ∈ α.1) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ n, N < n → ε < a n := by
  rw [P_iff, val_eq ha, Real.mk_pos] at h
  obtain ⟨K, hK, i, hi⟩ := h
  exact ⟨K / 2, by linarith, i, fun n hn => by
    have := hi n hn.le; simp [toCau] at this; linarith⟩

/-- **Problem 1 (e).** With this `P`, `R1` is an ordered field. -/
theorem problem1_e : Chapter28.OrderedFieldP R1 P where
  trichotomy α := by
    simp only [P_iff, val_neg]
    have h0 : α = 0 ↔ val α = 0 := ⟨fun h => h ▸ val_zero, fun h => val_injective (h.trans val_zero.symm)⟩
    rw [h0]
    rcases lt_trichotomy (val α) 0 with h | h | h
    · exact Or.inr (Or.inr ⟨h.ne, not_lt.mpr h.le, by linarith⟩)
    · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl _, by rw [h]; simp⟩
    · exact Or.inr (Or.inl ⟨h.ne', h, by linarith⟩)
  add_mem α β ha hb := by rw [P_iff] at *; rw [val_add]; exact add_pos ha hb
  mul_mem α β ha hb := by rw [P_iff] at *; rw [val_mul]; exact mul_pos ha hb

/-- `|x| < ε` in the ordering given by `P`: `-ε < x < ε`. -/
def NearP (x ε : R1) : Prop := P (ε - x) ∧ P (ε + x)

theorem nearP_iff (x ε : R1) : NearP x ε ↔ |val x| < val ε := by
  unfold NearP; rw [P_iff, P_iff, val_sub, val_add, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A Cauchy sequence of elements of `R1` (with respect to the order defined by `P`). -/
def CauchyP (s : ℕ → R1) : Prop :=
  ∀ ε, P ε → ∃ N : ℕ, ∀ m n, N < m → N < n → NearP (s m - s n) ε

/-- `s` converges to `L` (with respect to the order defined by `P`). -/
def ConvergesP (s : ℕ → R1) (L : R1) : Prop :=
  ∀ ε, P ε → ∃ N : ℕ, ∀ n, N < n → NearP (s n - L) ε

/-- **Problem 1 (f).** Every Cauchy sequence of real numbers (elements of `R1`, each of
which is itself a collection of Cauchy sequences of rationals) converges. -/
theorem problem1_f (s : ℕ → R1) (hs : CauchyP s) : ∃ L, ConvergesP s L := by
  -- transport to `ℝ` through the order-preserving field isomorphism `val`
  have hc : IsCauSeq abs (fun n => val (s n)) := by
    intro r hr
    obtain ⟨ε, rfl⟩ := val_surjective r
    obtain ⟨N, hN⟩ := hs ε ((P_iff ε).mpr hr)
    refine ⟨N + 1, fun j hj => ?_⟩
    have := (nearP_iff _ _).mp (hN j (N + 1) (by omega) (by omega))
    rwa [val_sub] at this
  let t : CauSeq ℝ abs := ⟨fun n => val (s n), hc⟩
  obtain ⟨L, hL⟩ := val_surjective (CauSeq.lim t)
  refine ⟨L, fun ε hε => ?_⟩
  have hε' := (P_iff ε).mp hε
  obtain ⟨i, hi⟩ := CauSeq.equiv_lim t (val ε) hε'
  refine ⟨i, fun n hn => ?_⟩
  rw [nearP_iff, val_sub, hL]
  have := hi n hn.le
  rw [CauSeq.sub_apply, CauSeq.const_apply] at this
  exact this

end Problem1

/-! ## Problem 2: the high-school student's real numbers (infinite decimals) -/

namespace Problem2

/-- A real number in the sense of Problem 2: a pair `(a, {bₙ})` with `a` an integer and
`{bₙ}` a sequence of natural numbers from `0` to `9` which is not eventually `9`.
(Indexing: `b n` is Spivak's `b_{n+1}`, so the pair stands for `a + ∑ b n · 10^{-(n+1)}`.) -/
structure Dec where
  a : ℤ
  b : ℕ → ℕ
  le_nine : ∀ n, b n ≤ 9
  not_nine : ∀ N, ∃ n, N ≤ n ∧ b n ≠ 9

theorem Dec.ext' {α β : Dec} (ha : α.a = β.a) (hb : α.b = β.b) : α = β := by
  cases α; cases β; cases ha; cases hb; rfl

/-- **Problem 2 (a)**, the order: `(a, {bₙ}) < (c, {dₙ})` if `a < c`, or `a = c` and for
some `n`, `bₙ < dₙ` but `bⱼ = dⱼ` for `j < n`. -/
def lt (α β : Dec) : Prop :=
  α.a < β.a ∨ (α.a = β.a ∧ ∃ n, α.b n < β.b n ∧ ∀ j < n, α.b j = β.b j)

/-- `α ≤ β` : `α < β` or `α = β`. -/
def le (α β : Dec) : Prop := lt α β ∨ α = β

/-- Spivak's `αₖ = a + ∑_{n=1}^k bₙ 10⁻ⁿ` (a rational number). -/
def trunc (α : Dec) (k : ℕ) : ℚ := α.a + ∑ n ∈ Finset.range k, (α.b n : ℚ) / 10 ^ (n + 1)

/-- The `n`-th term `bₙ 10⁻ⁿ` of the decimal expansion (as a real number). -/
def term (α : Dec) (n : ℕ) : ℝ := (α.b n : ℝ) / 10 ^ (n + 1)

/-- The value `a + ∑ bₙ 10⁻ⁿ` of the decimal in Mathlib's `ℝ` (used to verify the claims). -/
def val (α : Dec) : ℝ := α.a + ∑' n, term α n

theorem term_nonneg (α : Dec) (n : ℕ) : 0 ≤ term α n := by unfold term; positivity

theorem term_le (α : Dec) (n : ℕ) : term α n ≤ 9 / 10 ^ (n + 1) :=
  div_le_div_of_nonneg_right (by exact_mod_cast α.le_nine n) (by positivity)

theorem g_shift (k n : ℕ) : (9 : ℝ) / 10 ^ (n + k + 1) = 9 / 10 ^ (k + 1) * (1 / 10) ^ n := by
  rw [one_div_pow, show n + k + 1 = n + (k + 1) by ring, pow_add]; field_simp

theorem summable_g_shift (k : ℕ) : Summable (fun n : ℕ => (9 : ℝ) / 10 ^ (n + k + 1)) := by
  simp_rw [g_shift]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem tsum_g_shift (k : ℕ) : ∑' n : ℕ, (9 : ℝ) / 10 ^ (n + k + 1) = 1 / 10 ^ k := by
  simp_rw [g_shift]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  field_simp; norm_num

theorem summable_term (α : Dec) : Summable (term α) :=
  Summable.of_nonneg_of_le (term_nonneg α) (term_le α) (by simpa using summable_g_shift 0)

theorem summable_term_shift (α : Dec) (k : ℕ) : Summable (fun n => term α (n + k)) :=
  (summable_term α).comp_injective (add_left_injective k)

theorem trunc_cast (α : Dec) (k : ℕ) :
    (trunc α k : ℝ) = α.a + ∑ n ∈ Finset.range k, term α n := by
  unfold trunc term; push_cast; rfl

theorem val_split (α : Dec) (k : ℕ) : val α = trunc α k + ∑' n, term α (n + k) := by
  unfold val
  rw [trunc_cast, ← (summable_term α).sum_add_tsum_nat_add k]; ring

theorem tail_lt (α : Dec) (k : ℕ) : ∑' n, term α (n + k) < 1 / 10 ^ k := by
  obtain ⟨m, hm, hm9⟩ := α.not_nine k
  rw [← tsum_g_shift k]
  refine Summable.tsum_lt_tsum (i := m - k) (fun n => ?_) ?_ (summable_term_shift α k)
    (summable_g_shift k)
  · exact term_le α (n + k)
  · show term α (m - k + k) < 9 / 10 ^ (m - k + k + 1)
    rw [Nat.sub_add_cancel hm]
    unfold term
    have : α.b m < 9 := lt_of_le_of_ne (α.le_nine m) hm9
    exact div_lt_div_of_pos_right (by exact_mod_cast this) (by positivity)

theorem trunc_le_val (α : Dec) (k : ℕ) : (trunc α k : ℝ) ≤ val α := by
  rw [val_split α k]
  have h0 : 0 ≤ ∑' n, term α (n + k) := tsum_nonneg fun n => term_nonneg α (n + k)
  linarith

theorem val_lt_trunc (α : Dec) (k : ℕ) : val α < trunc α k + 1 / 10 ^ k := by
  rw [val_split α k]; linarith [tail_lt α k]

theorem trunc_zero (α : Dec) : trunc α 0 = α.a := by simp [trunc]

theorem trunc_succ (α : Dec) (k : ℕ) :
    trunc α (k + 1) = trunc α k + (α.b k : ℚ) / 10 ^ (k + 1) := by
  simp only [trunc, Finset.sum_range_succ]; ring

theorem a_le_val (α : Dec) : (α.a : ℝ) ≤ val α := by
  have := trunc_le_val α 0; rw [trunc_zero] at this; exact_mod_cast this

theorem val_lt_a (α : Dec) : val α < α.a + 1 := by
  have := val_lt_trunc α 0; rw [trunc_zero] at this; simpa using this

/-- The lexicographic order is reflected by the values. -/
theorem val_lt_of_lt {α β : Dec} (h : lt α β) : val α < val β := by
  rcases h with h | ⟨ha, n, hn, hj⟩
  · have : (α.a : ℝ) + 1 ≤ β.a := by exact_mod_cast h
    linarith [val_lt_a α, a_le_val β]
  · have htr : trunc α n = trunc β n := by
      unfold trunc; rw [ha]
      congr 1
      exact Finset.sum_congr rfl fun j hj' => by rw [hj j (Finset.mem_range.mp hj')]
    have h1 := val_lt_trunc α (n + 1)
    have h2 := trunc_le_val β (n + 1)
    rw [trunc_succ] at h1 h2
    push_cast at h1 h2
    have hb : (α.b n : ℝ) + 1 ≤ β.b n := by exact_mod_cast hn
    have hq : (trunc α n : ℝ) = trunc β n := by rw [htr]
    have : (α.b n : ℝ) / 10 ^ (n + 1) + 1 / 10 ^ (n + 1) ≤ (β.b n : ℝ) / 10 ^ (n + 1) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hb (by positivity)
    linarith

/-- Any two distinct decimals are comparable. -/
theorem lt_total {α β : Dec} (h : α ≠ β) : lt α β ∨ lt β α := by
  rcases lt_trichotomy α.a β.a with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · have hb : α.b ≠ β.b := fun hb => h (Dec.ext' h1 hb)
    have hex : ∃ n, α.b n ≠ β.b n := by
      by_contra hc; push_neg at hc; exact hb (funext hc)
    classical
    have hn := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, α.b j = β.b j := fun j hj => by
      have := Nat.find_min hex hj; push_neg at this; exact this
    rcases lt_or_gt_of_ne hn with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, _, h2, hmin⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, _, h2, fun j hj => (hmin j hj).symm⟩)
  · exact Or.inr (Or.inl h1)

theorem val_injective : Function.Injective val := by
  intro α β h
  by_contra hne
  rcases lt_total hne with h' | h'
  · exact (val_lt_of_lt h').ne h
  · exact (val_lt_of_lt h').ne h.symm

theorem lt_iff_val {α β : Dec} : lt α β ↔ val α < val β := by
  refine ⟨val_lt_of_lt, fun h => ?_⟩
  rcases lt_total (fun e : α = β => h.ne (congrArg val e)) with h' | h'
  · exact h'
  · exact absurd (val_lt_of_lt h') (not_lt.mpr h.le)

theorem le_iff_val {α β : Dec} : le α β ↔ val α ≤ val β := by
  unfold le; rw [lt_iff_val]
  constructor
  · rintro (h | rfl)
    · exact h.le
    · exact le_rfl
  · intro h; rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (val_injective h)

/-- `lt` is transitive. -/
theorem problem2_a_trans {α β γ : Dec} (h1 : lt α β) (h2 : lt β γ) : lt α γ :=
  lt_iff_val.mpr (lt_trans (lt_iff_val.mp h1) (lt_iff_val.mp h2))

/-- `lt` satisfies trichotomy. -/
theorem problem2_a_trichotomy (α β : Dec) : lt α β ∨ α = β ∨ lt β α := by
  by_cases h : α = β
  · exact Or.inr (Or.inl h)
  · rcases lt_total h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-! ### Every real number is the value of a decimal -/

/-- The `n`-th decimal digit of `x`: `⌊10^{n+1} x⌋ - 10 ⌊10^n x⌋`. -/
def digit (x : ℝ) (n : ℕ) : ℤ := ⌊10 ^ (n + 1) * x⌋ - 10 * ⌊10 ^ n * x⌋

theorem digit_bounds (x : ℝ) (n : ℕ) : 0 ≤ digit x n ∧ digit x n ≤ 9 := by
  unfold digit
  have h1 := Int.floor_le ((10 : ℝ) ^ n * x)
  have h2 := Int.lt_floor_add_one ((10 : ℝ) ^ n * x)
  have e : (10 : ℝ) ^ (n + 1) * x = 10 * (10 ^ n * x) := by ring
  have h3 : 10 * ⌊(10 : ℝ) ^ n * x⌋ ≤ ⌊(10 : ℝ) ^ (n + 1) * x⌋ := by
    apply Int.le_floor.mpr; rw [e]; push_cast; linarith
  have h4 : ⌊(10 : ℝ) ^ (n + 1) * x⌋ < 10 * ⌊(10 : ℝ) ^ n * x⌋ + 10 := by
    apply Int.floor_lt.mpr; rw [e]; push_cast; linarith
  constructor <;> omega

/-- The decimal expansion of a real number `x` (never ending in 9s). -/
def toDec (x : ℝ) : Dec where
  a := ⌊x⌋
  b n := (digit x n).toNat
  le_nine n := by have := (digit_bounds x n).2; omega
  not_nine := by
    by_contra hc
    push_neg at hc
    obtain ⟨N, hN⟩ := hc
    have h9 : ∀ n, N ≤ n → digit x n = 9 := fun n hn => by
      have := hN n hn; have := (digit_bounds x n).1; omega
    set m := ⌊(10 : ℝ) ^ N * x⌋
    have key : ∀ j : ℕ, ⌊(10 : ℝ) ^ (N + j) * x⌋ = 10 ^ j * (m + 1) - 1 := by
      intro j
      induction j with
      | zero => simp [m]
      | succ j ih =>
        have := h9 (N + j) (by omega)
        unfold digit at this
        rw [show N + (j + 1) = N + j + 1 by ring]
        rw [ih] at this
        have hp : (10 : ℤ) ^ (j + 1) = 10 ^ j * 10 := pow_succ _ _
        rw [hp]; linarith
    have hlt : (10 : ℝ) ^ N * x < m + 1 := Int.lt_floor_add_one _
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ((m + 1 : ℝ) - 10 ^ N * x))
      (by norm_num : (1 : ℝ) < 10)
    have hle := Int.floor_le ((10 : ℝ) ^ (N + j) * x)
    rw [key j] at hle
    push_cast at hle
    have hd : 0 < (m + 1 : ℝ) - 10 ^ N * x := by linarith
    rw [div_lt_iff₀ hd] at hj
    have : (10 : ℝ) ^ (N + j) * x = 10 ^ j * (10 ^ N * x) := by rw [pow_add]; ring
    nlinarith

theorem toDec_b_cast (x : ℝ) (n : ℕ) : ((toDec x).b n : ℚ) = (digit x n : ℚ) := by
  show (((digit x n).toNat : ℕ) : ℚ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (digit_bounds x n).1]

theorem trunc_toDec (x : ℝ) (k : ℕ) :
    trunc (toDec x) k = (⌊(10 : ℝ) ^ k * x⌋ : ℚ) / 10 ^ k := by
  induction k with
  | zero => simp [trunc_zero, toDec]
  | succ k ih =>
    rw [trunc_succ, ih, toDec_b_cast]
    unfold digit; push_cast
    field_simp; ring

theorem exists_pow_small {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, 1 / (10 : ℝ) ^ k < ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 10)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hk; linarith

theorem val_toDec (x : ℝ) : val (toDec x) = x := by
  have hk : ∀ k : ℕ, |val (toDec x) - x| < 1 / 10 ^ k := by
    intro k
    have h1 := trunc_le_val (toDec x) k
    have h2 := val_lt_trunc (toDec x) k
    rw [trunc_toDec] at h1 h2
    push_cast at h1 h2
    have f1 := Int.floor_le ((10 : ℝ) ^ k * x)
    have f2 := Int.lt_floor_add_one ((10 : ℝ) ^ k * x)
    have hp : (0 : ℝ) < 10 ^ k := by positivity
    have g1 : (⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k ≤ x := by rw [div_le_iff₀ hp]; linarith
    have g2 : x - 1 / 10 ^ k < (⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]; linarith
    rw [abs_lt]; constructor <;> linarith
  by_contra hne
  obtain ⟨k, hk'⟩ := exists_pow_small (abs_pos.mpr (sub_ne_zero.mpr hne))
  exact absurd (hk k) (not_lt.mpr hk'.le)

theorem val_surjective : Function.Surjective val := fun x => ⟨toDec x, val_toDec x⟩

/-- The bijection between decimals and `ℝ`. -/
def valEquiv : Dec ≃ ℝ where
  toFun := val
  invFun := toDec
  left_inv α := val_injective (val_toDec (val α))
  right_inv := val_toDec

/-! ### (a) The least upper bound property -/

def IsUpperBound (A : Set Dec) (x : Dec) : Prop := ∀ α ∈ A, le α x

def IsLeastUpperBound (A : Set Dec) (x : Dec) : Prop :=
  IsUpperBound A x ∧ ∀ y, IsUpperBound A y → le x y

/-- The least upper bound (for nonempty, bounded `A`). -/
def sup (A : Set Dec) : Dec := toDec (sSup (val '' A))

/-- **Problem 2 (a).** With the lexicographic order, every nonempty set of decimals which
is bounded above has a least upper bound. -/
theorem problem2_a (A : Set Dec) (hne : A.Nonempty) (hb : ∃ x, IsUpperBound A x) :
    IsLeastUpperBound A (sup A) := by
  obtain ⟨M, hM⟩ := hb
  have hbdd : BddAbove (val '' A) := ⟨val M, by
    rintro _ ⟨α, hα, rfl⟩; exact le_iff_val.mp (hM α hα)⟩
  have hne' : (val '' A).Nonempty := hne.image val
  refine ⟨fun α hα => ?_, fun y hy => ?_⟩
  · rw [le_iff_val, sup, val_toDec]; exact le_csSup hbdd ⟨α, hα, rfl⟩
  · rw [le_iff_val, sup, val_toDec]
    exact csSup_le hne' (by rintro _ ⟨α, hα, rfl⟩; exact le_iff_val.mp (hy α hα))

/-! ### (b) Addition and multiplication -/

/-- For a rational number `r`, `r′` is the decimal with value `r`.  For
`r = a + ∑_{n ≤ k} bₙ 10⁻ⁿ` this is the decimal `(a, {b'ₙ})` with `b'ₙ = bₙ` for `n ≤ k`
and `b'ₙ = 0` for `n > k` (`prime_finite`). -/
def prime (r : ℚ) : Dec := toDec r

theorem val_prime (r : ℚ) : val (prime r) = r := val_toDec r

/-- The decimal `(a, {b'ₙ})` with `b'ₙ = bₙ` for the first `k` places and `0` after. -/
def finDec (a : ℤ) (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 9) (k : ℕ) : Dec where
  a := a
  b n := if n < k then b n else 0
  le_nine n := by split_ifs; exacts [hb n, by omega]
  not_nine N := ⟨max N k, le_max_left _ _, by rw [if_neg (by omega)]; omega⟩

theorem val_finDec (a : ℤ) (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 9) (k : ℕ) :
    val (finDec a b hb k) = a + ∑ n ∈ Finset.range k, (b n : ℝ) / 10 ^ (n + 1) := by
  unfold val
  rw [tsum_eq_sum (s := Finset.range k)]
  · congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [term, finDec, if_pos (Finset.mem_range.mp hn)]
  · intro n hn
    have : ¬ n < k := by simp at hn; omega
    simp only [term, finDec, if_neg this]; simp

/-- Spivak's `r′`: for `r = a + ∑_{n ≤ k} bₙ 10⁻ⁿ`, `r′ = (a, {b'ₙ})` with the digits after
the `k`-th replaced by `0`. -/
theorem prime_finite (a : ℤ) (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 9) (k : ℕ) :
    prime (a + ∑ n ∈ Finset.range k, (b n : ℚ) / 10 ^ (n + 1)) = finDec a b hb k := by
  apply val_injective
  rw [val_prime, val_finDec]; push_cast; rfl

/-- `αₖ′` is `α` with all decimal places after the `k`-th changed to `0`. -/
theorem prime_trunc (α : Dec) (k : ℕ) : prime (trunc α k) = finDec α.a α.b α.le_nine k :=
  prime_finite α.a α.b α.le_nine k

theorem trunc_mul_pow_int (α : Dec) (k : ℕ) : ∃ z : ℤ, (10 : ℚ) ^ k * trunc α k = z := by
  induction k with
  | zero => exact ⟨α.a, by simp [trunc_zero]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨10 * z + α.b k, ?_⟩
    rw [trunc_succ, pow_succ]; push_cast
    rw [← hz]; field_simp

/-- A rational number `q` with `10^m q` an integer is of the form `a + ∑_{n ≤ m} bₙ 10⁻ⁿ`
(so `q′` is defined as in the book); in particular this applies to `αₖ + βₖ` (`m = k`) and
to `αₖ · βₖ` (`m = 2k`). -/
theorem finite_form {q : ℚ} {m : ℕ} (h : ∃ z : ℤ, (10 : ℚ) ^ m * q = z) :
    ∃ (a : ℤ) (b : ℕ → ℕ) (_ : ∀ n, b n ≤ 9),
      q = a + ∑ n ∈ Finset.range m, (b n : ℚ) / 10 ^ (n + 1) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(prime q).a, (prime q).b, (prime q).le_nine, ?_⟩
  have := trunc_toDec (q : ℝ) m
  have hz' : (10 : ℝ) ^ m * (q : ℝ) = z := by exact_mod_cast hz
  rw [hz', Int.floor_intCast] at this
  have e : q = (z : ℚ) / 10 ^ m := by rw [← hz]; field_simp
  rw [← e] at this
  exact this.symm.trans rfl

theorem finite_form_add (α β : Dec) (k : ℕ) :
    ∃ (a : ℤ) (b : ℕ → ℕ) (_ : ∀ n, b n ≤ 9),
      trunc α k + trunc β k = a + ∑ n ∈ Finset.range k, (b n : ℚ) / 10 ^ (n + 1) := by
  apply finite_form
  obtain ⟨z1, h1⟩ := trunc_mul_pow_int α k
  obtain ⟨z2, h2⟩ := trunc_mul_pow_int β k
  exact ⟨z1 + z2, by push_cast; rw [← h1, ← h2]; ring⟩

theorem finite_form_mul (α β : Dec) (k : ℕ) :
    ∃ (a : ℤ) (b : ℕ → ℕ) (_ : ∀ n, b n ≤ 9),
      trunc α k * trunc β k = a + ∑ n ∈ Finset.range (2 * k), (b n : ℚ) / 10 ^ (n + 1) := by
  apply finite_form
  obtain ⟨z1, h1⟩ := trunc_mul_pow_int α k
  obtain ⟨z2, h2⟩ := trunc_mul_pow_int β k
  exact ⟨z1 * z2, by push_cast; rw [← h1, ← h2]; ring⟩

/-- The value of the least upper bound of `{f(k)′ : k}` when the `f k` increase to `b`. -/
theorem val_sup_range (f : ℕ → ℚ) (b : ℝ) (h1 : ∀ k, (f k : ℝ) ≤ b)
    (h2 : ∀ w < b, ∃ k, w < f k) : val (sup (Set.range fun k => prime (f k))) = b := by
  unfold sup; rw [val_toDec]
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, ⟨prime (f 0), ⟨0, rfl⟩, rfl⟩⟩
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; rw [val_prime]; exact h1 k
  · intro w hw
    obtain ⟨k, hk⟩ := h2 w hw
    exact ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, by rw [val_prime]; exact hk⟩

theorem pow_small_anti {k l : ℕ} (h : k ≤ l) : 1 / (10 : ℝ) ^ l ≤ 1 / 10 ^ k :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- **Problem 2 (b).** `α + β = sup{(αₖ + βₖ)′ : k a natural number}`. -/
def spivakAdd (α β : Dec) : Dec := sup (Set.range fun k => prime (trunc α k + trunc β k))

theorem val_spivakAdd (α β : Dec) : val (spivakAdd α β) = val α + val β := by
  apply val_sup_range
  · intro k; push_cast; linarith [trunc_le_val α k, trunc_le_val β k]
  · intro w hw
    obtain ⟨k, hk⟩ := exists_pow_small (show 0 < (val α + val β - w) / 2 by linarith)
    refine ⟨k, ?_⟩
    push_cast
    linarith [val_lt_trunc α k, val_lt_trunc β k]

/-- The negative, also as a least upper bound: `-α = sup{(-(αₖ + 10⁻ᵏ))′}`. -/
def spivakNeg (α : Dec) : Dec := sup (Set.range fun k => prime (-(trunc α k + 1 / 10 ^ k)))

theorem val_spivakNeg (α : Dec) : val (spivakNeg α) = -val α := by
  apply val_sup_range
  · intro k; push_cast; linarith [val_lt_trunc α k]
  · intro w hw
    obtain ⟨k, hk⟩ := exists_pow_small (show 0 < -w - val α by linarith)
    refine ⟨k, ?_⟩
    push_cast
    linarith [trunc_le_val α k]

theorem trunc_nonneg {α : Dec} (h : 0 ≤ val α) (k : ℕ) : (0 : ℝ) ≤ trunc α k := by
  have h1 : (0 : ℤ) ≤ α.a := by
    have := val_lt_a α
    have : (-1 : ℝ) < α.a := by linarith
    have : (-1 : ℤ) < α.a := by exact_mod_cast this
    omega
  have := trunc_le_val α k
  rw [trunc_cast]
  have : (0 : ℝ) ≤ α.a := by exact_mod_cast h1
  have : 0 ≤ ∑ n ∈ Finset.range k, term α n := Finset.sum_nonneg fun n _ => term_nonneg α n
  linarith

/-- The product of numbers `≥ 0`: `α · β = sup{(αₖ · βₖ)′}`. -/
def spivakMulNN (α β : Dec) : Dec := sup (Set.range fun k => prime (trunc α k * trunc β k))

theorem val_spivakMulNN {α β : Dec} (hα : 0 ≤ val α) (hβ : 0 ≤ val β) :
    val (spivakMulNN α β) = val α * val β := by
  apply val_sup_range
  · intro k; push_cast
    exact mul_le_mul (trunc_le_val α k) (trunc_le_val β k) (trunc_nonneg hβ k) hα
  · intro w hw
    obtain ⟨k, hk⟩ := exists_pow_small
      (show 0 < (val α * val β - w) / (val α + val β + 1) by
        apply div_pos <;> linarith)
    refine ⟨k, ?_⟩
    push_cast
    have e1 := val_lt_trunc α k
    have e2 := val_lt_trunc β k
    have t1 := trunc_le_val α k
    have t2 := trunc_nonneg hα k
    have t3 := trunc_nonneg hβ k
    set u : ℝ := 1 / 10 ^ k
    have hu : 0 < u := by positivity
    rw [lt_div_iff₀ (by linarith)] at hk
    -- val α val β - αₖ βₖ ≤ u (val α + val β)
    have : val α * val β - (trunc α k : ℝ) * trunc β k ≤ u * (val α + val β) := by
      have := mul_le_mul_of_nonneg_right (show val α - trunc α k ≤ u by linarith) hβ
      have := mul_le_mul_of_nonneg_left (show val β - trunc β k ≤ u by linarith) t2
      nlinarith
    nlinarith

/-- **Problem 2 (b)**, multiplication "defined similarly".
**Correction to Spivak:** the formula `sup{(αₖ βₖ)′}` gives the product only for
`α, β ≥ 0` (see `problem2_b_naive_mul_fails`); in general we use it for `|α|, |β|` and the
usual rule of signs. -/
def spivakMul (α β : Dec) : Dec :=
  if 0 ≤ val α then
    (if 0 ≤ val β then spivakMulNN α β else spivakNeg (spivakMulNN α (spivakNeg β)))
  else
    (if 0 ≤ val β then spivakNeg (spivakMulNN (spivakNeg α) β)
      else spivakMulNN (spivakNeg α) (spivakNeg β))

theorem val_spivakMul (α β : Dec) : val (spivakMul α β) = val α * val β := by
  unfold spivakMul
  split_ifs with h1 h2 h2
  · exact val_spivakMulNN h1 h2
  · rw [val_spivakNeg, val_spivakMulNN h1 (by rw [val_spivakNeg]; linarith), val_spivakNeg]; ring
  · rw [val_spivakNeg, val_spivakMulNN (by rw [val_spivakNeg]; linarith) h2, val_spivakNeg]; ring
  · rw [val_spivakMulNN (by rw [val_spivakNeg]; linarith) (by rw [val_spivakNeg]; linarith),
      val_spivakNeg, val_spivakNeg]; ring

/-- The decimals form a field (the structure is transported along `val`; the next theorems
show that its operations are the ones described in the book). -/
noncomputable instance : Field Dec := valEquiv.field

theorem val_add (α β : Dec) : val (α + β) = val α + val β := valEquiv.apply_symm_apply _
theorem val_mul (α β : Dec) : val (α * β) = val α * val β := valEquiv.apply_symm_apply _
theorem val_neg (α : Dec) : val (-α) = -val α := valEquiv.apply_symm_apply _
theorem val_zero : val 0 = 0 := valEquiv.apply_symm_apply _
theorem val_one : val 1 = 1 := valEquiv.apply_symm_apply _
theorem val_inv (α : Dec) : val α⁻¹ = (val α)⁻¹ := valEquiv.apply_symm_apply _

/-- **Problem 2 (b).** The field addition is `α + β = sup{(αₖ + βₖ)′}`. -/
theorem problem2_b_add (α β : Dec) : α + β = spivakAdd α β :=
  val_injective (by rw [val_add, val_spivakAdd])

/-- **Problem 2 (b).** The field multiplication is the "similarly defined" product (with the
sign correction). -/
theorem problem2_b_mul (α β : Dec) : α * β = spivakMul α β :=
  val_injective (by rw [val_mul, val_spivakMul])

theorem problem2_b_neg (α : Dec) : -α = spivakNeg α :=
  val_injective (by rw [val_neg, val_spivakNeg])

/-- `0` and `1` are the decimals `(0, 000…)` and `(1, 000…)`. -/
theorem problem2_b_zero : (0 : Dec) = finDec 0 (fun _ => 0) (fun _ => by norm_num) 0 :=
  val_injective (by rw [val_zero, val_finDec]; simp)

theorem problem2_b_one : (1 : Dec) = finDec 1 (fun _ => 0) (fun _ => by norm_num) 0 :=
  val_injective (by rw [val_one, val_finDec]; simp)

/-- **Problem 2 (b)**, multiplicative inverses (the hardest point): for `α > 0`,
`α⁻¹ = sup{(1/(αₖ + 10⁻ᵏ))′}`. -/
def spivakInvPos (α : Dec) : Dec := sup (Set.range fun k => prime (1 / (trunc α k + 1 / 10 ^ k)))

theorem val_spivakInvPos {α : Dec} (h : 0 < val α) : val (spivakInvPos α) = 1 / val α := by
  apply val_sup_range
  · intro k
    have e := val_lt_trunc α k
    push_cast
    exact one_div_le_one_div_of_le h e.le
  · intro w hw
    rcases le_or_gt w 0 with hw0 | hw0
    · refine ⟨0, ?_⟩
      have e := val_lt_trunc α 0
      push_cast
      have : (0 : ℝ) < trunc α 0 + 1 / 10 ^ 0 := by linarith
      have : 0 < 1 / ((trunc α 0 : ℝ) + 1 / 10 ^ 0) := by positivity
      linarith
    · have hw' : val α < 1 / w := by
        rw [lt_one_div h hw0]; exact hw
      obtain ⟨k, hk⟩ := exists_pow_small (show 0 < 1 / w - val α by linarith)
      refine ⟨k, ?_⟩
      have t := trunc_le_val α k
      push_cast
      have hpos : 0 < (trunc α k : ℝ) + 1 / 10 ^ k := by linarith [val_lt_trunc α k]
      rw [lt_one_div hw0 hpos]
      linarith

theorem problem2_b_inv {α : Dec} (h : lt (prime 0) α) : α⁻¹ = spivakInvPos α := by
  rw [lt_iff_val, val_prime] at h
  push_cast at h
  exact val_injective (by rw [val_inv, val_spivakInvPos h, one_div])

theorem problem2_b_mul_inv {α : Dec} (h : α ≠ 0) : α * α⁻¹ = 1 := mul_inv_cancel₀ h

/-- The positive decimals `P = {α : 0 < α}` (in the order of part (a)). -/
def P (α : Dec) : Prop := lt (prime 0) α

theorem P_iff (α : Dec) : P α ↔ 0 < val α := by
  unfold P; rw [lt_iff_val, val_prime]; push_cast; rfl

/-- The decimals form an ordered field ... -/
theorem problem2_b_ordered : Chapter28.OrderedFieldP Dec P where
  trichotomy α := by
    simp only [P_iff, val_neg]
    have h0 : α = 0 ↔ val α = 0 :=
      ⟨fun h => h ▸ val_zero, fun h => val_injective (h.trans val_zero.symm)⟩
    rw [h0]
    rcases lt_trichotomy (val α) 0 with h | h | h
    · exact Or.inr (Or.inr ⟨h.ne, not_lt.mpr h.le, by linarith⟩)
    · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl _, by rw [h]; simp⟩
    · exact Or.inr (Or.inl ⟨h.ne', h, by linarith⟩)
  add_mem α β ha hb := by rw [P_iff] at *; rw [val_add]; exact add_pos ha hb
  mul_mem α β ha hb := by rw [P_iff] at *; rw [val_mul]; exact mul_pos ha hb

/-- ... whose order is the lexicographic order of part (a). -/
theorem problem2_b_order (α β : Dec) : Chapter28.PLt P α β ↔ lt α β := by
  unfold Chapter28.PLt Chapter28.PGt
  rw [P_iff, lt_iff_val]
  have : val (β - α) = val β - val α := by
    rw [sub_eq_add_neg, val_add, val_neg]; ring
  rw [this, sub_pos]

/-- ... and which is complete. -/
theorem problem2_b_complete : Chapter28.IsCompleteP P := by
  have hge : ∀ x y : Dec, Chapter28.PGe P x y ↔ le y x := by
    intro x y
    unfold Chapter28.PGe
    rw [show Chapter28.PGt P x y ↔ lt y x from problem2_b_order y x]
    unfold le; constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.symm
    · exact Or.inl h
    · exact Or.inr h.symm
  have hle : ∀ x y : Dec, Chapter28.PLe P x y ↔ le x y := by
    intro x y
    unfold Chapter28.PLe; rw [problem2_b_order]; rfl
  rintro A hne ⟨M, hM⟩
  obtain ⟨h1, h2⟩ := problem2_a A hne ⟨M, fun α hα => (hge _ _).mp (hM α hα)⟩
  exact ⟨sup A, fun α hα => (hge _ _).mpr (h1 α hα),
    fun y hy => (hle _ _).mpr (h2 y fun α hα => (hge _ _).mp (hy α hα))⟩

/-! ### The correction: the naive product fails for negative numbers -/

/-- `-1/3 = (-1, 666…)`. -/
def minusThird : Dec where
  a := -1
  b _ := 6
  le_nine _ := by norm_num
  not_nine N := ⟨N, le_rfl, by norm_num⟩

theorem val_minusThird : val minusThird = -1 / 3 := by
  unfold val
  have : ∀ n : ℕ, term minusThird n = (2 / 3) * ((9 : ℝ) / 10 ^ (n + 0 + 1)) := by
    intro n; simp only [term, minusThird, add_zero]; push_cast; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_g_shift 0]
  simp [minusThird]; norm_num

theorem trunc_minusThird_bounds (k : ℕ) :
    (-1 : ℝ) ≤ trunc minusThird k ∧ (trunc minusThird k : ℝ) ≤ 0 := by
  constructor
  · rw [trunc_cast]
    have : 0 ≤ ∑ n ∈ Finset.range k, term minusThird n :=
      Finset.sum_nonneg fun n _ => term_nonneg _ n
    simp only [minusThird] at this ⊢; push_cast; linarith
  · have := trunc_le_val minusThird k
    rw [val_minusThird] at this; linarith

/-- **Correction to Spivak:** for `α = β = -1/3 = (-1, 666…)`, the "similar" definition
`sup{(αₖ βₖ)′}` does not give `α · β = 1/9`: already `α₁ β₁ = (-0.4)² = 0.16 > 1/9`. -/
theorem problem2_b_naive_mul_fails :
    val (sup (Set.range fun k => prime (trunc minusThird k * trunc minusThird k))) ≠
      val minusThird * val minusThird := by
  rw [val_minusThird]
  unfold sup; rw [val_toDec]
  have hbdd : BddAbove (val '' Set.range fun k => prime (trunc minusThird k * trunc minusThird k)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [val_prime]; push_cast
    obtain ⟨h1, h2⟩ := trunc_minusThird_bounds k
    nlinarith
  have hmem : (val (prime (trunc minusThird 1 * trunc minusThird 1))) ∈
      val '' Set.range fun k => prime (trunc minusThird k * trunc minusThird k) :=
    ⟨_, ⟨1, rfl⟩, rfl⟩
  have := le_csSup hbdd hmem
  rw [val_prime] at this
  have ht : trunc minusThird 1 = -2 / 5 := by
    rw [trunc_succ, trunc_zero]; simp [minusThird]; norm_num
  rw [ht] at this
  intro h; rw [h] at this; norm_num at this

end Problem2

end Chapter29
end Spivak

end
