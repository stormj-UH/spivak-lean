/-
# Spivak, *Calculus*, Chapter 29: Construction of the Real Numbers

Spivak constructs a complete ordered field out of the rational numbers, using
**Dedekind cuts**.  Everything here is built from scratch over Mathlib's `ℚ`
(Mathlib's `Real` is *not* used in the construction; it only appears in the
"unofficial comment" `cut_eq_lt_real`, which the book itself labels as such).

* `Cut` : Spivak's definition of a real number — a set `α` of rationals with
  (1) `x ∈ α`, `y < x` ⇒ `y ∈ α`; (2) `α ≠ ∅`; (3) `α ≠ Q`; (4) no greatest element.
* The example `sqrt2 = {x : x < 0 ∨ x² < 2}` is a real number (`sqrt2`), and it is
  indeed `√2` (`sqrt2_pos`, `sqrt2_mul_self`); without (4) both `{x < 1}` and
  `{x ≤ 1}` would be candidates (`le_one_set_not_cut`).
* Order: `α < β` means `α ⊂ β` (contained but unequal, `lt_iff_spivak`), and
  `α ≤ β ↔ α ⊆ β` (`le_iff_subset`).  This is a linear order (`Cut.linearOrder`).
* **Theorem** (least upper bound): `exists_lub` — the union of a nonempty bounded
  set of real numbers is its least upper bound (`sUnion_isLUB`).
* Addition `α + β = {y + z}` (`add_def`), `(α + β) + γ = α + (β + γ)`,
  `α + β = β + α`, `0 = {x < 0}`, `α + 0 = α`.
* Negation `-α = {x : -x ∉ α, -x not the least element of Q − α}` (`neg_def`); the
  naive `{x : -x ∉ α}` may fail to be a real number (`naive_neg_not_cut`, since
  `Q − α` may have a least element, `compl_ofRat_isLeast`).
* The Archimedean **Lemma** (`lemma_add`) and `α + (-α) = 0` (`add_neg'`).
* `P = {α : α > 0}`, trichotomy (`trichotomy`), `α < β → α + γ < β + γ`
  (`add_lt_add_right'`), and `α < β ↔ β - α ∈ P` (`lt_iff_sub_pos`).
* Multiplication.  For `α, β ≥ 0`, `mulNN α β = {z : z < x⁺ y⁺, x ∈ α, y ∈ β}`; for
  `α, β > 0` this is exactly Spivak's `{z : z ≤ 0 or z = xy, x ∈ α, y ∈ β, x, y > 0}`
  (`mulNN_eq_spivak`), and it is `0` if `α = 0` or `β = 0`.  `|α|` is `cabs`, and the
  general product is given by Spivak's sign cases (`mul_def`).  Associativity
  (`mul_assoc'`), commutativity (`mul_comm'`), `α · 1 = α` (`mul_one'`), the inverse
  (`invPos`, `inv_def`), the multiplicative **Lemma** (`lemma_mul`), `α · α⁻¹ = 1`
  (`mulNN_invPos`, `mul_inv_cancel'`), and the distributive law (`mulNN_add` for numbers
  `≥ 0`, then `left_distrib'` via Spivak's reduction, `additive_of_odd`).
* Conclusion: `Cut.field` (a Mathlib `Field` whose operations are Spivak's),
  `Cut.isStrictOrderedRing`, and in the language of Chapter 28 with `P = {α : α > 0}`:
  `Cut.orderedFieldP`, `Cut.spivakOrderedField`, `Cut.isComplete`, and
  `Cut.complete_ordered_field_exists` ("there is a complete ordered field").
* The rationals: every rational `r` has the counterpart `ofRat r = {y : y < r}`,
  and `ofRat` is an injective, order-preserving field homomorphism
  (`ofRat_add`, `ofRat_mul`, `ofRatHom`, `ofRat_lt_ofRat`, `ofRat_injective`, …).
-/
import SpivakCalculus.Chapter28

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option warn.classDefReducibility false

noncomputable section

namespace Spivak
namespace Chapter29

/-! ## The definition of a real number -/

/-- **Definition.** A real number is a set `α` of rational numbers with the following
four properties: (1) if `x ∈ α` and `y < x` then `y ∈ α`; (2) `α ≠ ∅`; (3) `α ≠ Q`;
(4) there is no greatest element in `α`. -/
structure Cut where
  /-- The set of rational numbers. -/
  carrier : Set ℚ
  /-- (1) -/
  down' : ∀ x ∈ carrier, ∀ y : ℚ, y < x → y ∈ carrier
  /-- (2) -/
  ne_empty' : carrier ≠ ∅
  /-- (3) -/
  ne_univ' : carrier ≠ Set.univ
  /-- (4) -/
  no_max' : ∀ x ∈ carrier, ∃ y ∈ carrier, x < y

namespace Cut

instance : Membership ℚ Cut := ⟨fun α x => x ∈ α.carrier⟩

@[simp] theorem mem_carrier {α : Cut} {x : ℚ} : x ∈ α.carrier ↔ x ∈ α := Iff.rfl

theorem ext_carrier {α β : Cut} (h : α.carrier = β.carrier) : α = β := by
  cases α; cases β; cases h; rfl

@[ext] theorem ext {α β : Cut} (h : ∀ x : ℚ, x ∈ α ↔ x ∈ β) : α = β :=
  ext_carrier (Set.ext h)

theorem down {α : Cut} {x y : ℚ} (hx : x ∈ α) (hy : y < x) : y ∈ α := α.down' x hx y hy

theorem down_le {α : Cut} {x y : ℚ} (hx : x ∈ α) (hy : y ≤ x) : y ∈ α := by
  rcases hy.lt_or_eq with h | h
  · exact down hx h
  · rw [h]; exact hx

theorem exists_mem (α : Cut) : ∃ x, x ∈ α := by
  by_contra h; push_neg at h
  exact α.ne_empty' (Set.eq_empty_of_forall_notMem h)

theorem exists_not_mem (α : Cut) : ∃ x, x ∉ α := by
  by_contra h; push_neg at h
  exact α.ne_univ' (Set.eq_univ_of_forall h)

theorem no_max {α : Cut} {x : ℚ} (hx : x ∈ α) : ∃ y ∈ α, x < y := α.no_max' x hx

/-- Every element of `α` is smaller than every rational not in `α` (condition (1)). -/
theorem lt_of_mem_of_not_mem {α : Cut} {x y : ℚ} (hx : x ∈ α) (hy : y ∉ α) : x < y := by
  by_contra h; push_neg at h; exact hy (down_le hx h)

theorem not_mem_of_le {α : Cut} {x y : ℚ} (hx : x ∉ α) (h : x ≤ y) : y ∉ α :=
  fun hy => hx (down_le hy h)

/-- Build a real number from a set satisfying (1)–(4), with (2), (3) given by witnesses. -/
def mk' (s : Set ℚ) (h1 : ∀ x ∈ s, ∀ y : ℚ, y < x → y ∈ s) (a : ℚ) (ha : a ∈ s) (b : ℚ)
    (hb : b ∉ s) (h4 : ∀ x ∈ s, ∃ y ∈ s, x < y) : Cut where
  carrier := s
  down' := h1
  ne_empty' := fun h => by rw [h] at ha; exact ha
  ne_univ' := fun h => by rw [h] at hb; exact hb trivial
  no_max' := h4

@[simp] theorem mem_mk' {s : Set ℚ} {h1 a ha b hb h4} {x : ℚ} :
    x ∈ mk' s h1 a ha b hb h4 ↔ x ∈ s := Iff.rfl

/-! ## Rational numbers as real numbers -/

/-- Every rational number `r` has a natural counterpart which is a real number,
namely `{y ∈ Q : y < r}`. -/
def ofRat (r : ℚ) : Cut :=
  mk' {y | y < r} (fun x hx y hy => lt_trans hy hx) (r - 1) (by simp) r (by simp)
    (fun x hx => ⟨(x + r) / 2, by simp only [Set.mem_setOf_eq] at hx ⊢; linarith,
      by simp only [Set.mem_setOf_eq] at hx; linarith⟩)

@[simp] theorem mem_ofRat {r x : ℚ} : x ∈ ofRat r ↔ x < r := Iff.rfl

/-- For the real number `ofRat r`, the set `Q − α` has a least element, namely `r`. -/
theorem compl_ofRat_isLeast (r : ℚ) : IsLeast {x | x ∉ ofRat r} r :=
  ⟨by simp, fun x hx => by simpa using hx⟩

/-- Condition (4) is essential: `{x : x ≤ 1}` satisfies (1)–(3) but has a greatest
element, so it is not a real number (while `{x : x < 1}` is). -/
theorem le_one_set_not_cut :
    (∀ x ∈ {x : ℚ | x ≤ 1}, ∀ y, y < x → y ∈ {x : ℚ | x ≤ 1}) ∧ {x : ℚ | x ≤ 1} ≠ ∅ ∧
      {x : ℚ | x ≤ 1} ≠ Set.univ ∧ ¬ (∀ x ∈ {x : ℚ | x ≤ 1}, ∃ y ∈ {x : ℚ | x ≤ 1}, x < y) ∧
      ¬ ∃ α : Cut, α.carrier = {x : ℚ | x ≤ 1} := by
  refine ⟨fun x hx y hy => le_trans hy.le hx, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have : (1 : ℚ) ∈ ({x : ℚ | x ≤ 1} : Set ℚ) := by simp
    rw [h] at this; exact this
  · have : (2 : ℚ) ∈ ({x : ℚ | x ≤ 1} : Set ℚ) := by rw [h]; trivial
    norm_num at this
  · obtain ⟨y, hy, h1⟩ := h 1 (by simp)
    simp only [Set.mem_setOf_eq] at hy; linarith
  · rintro ⟨α, hα⟩
    have h1 : (1 : ℚ) ∈ α := by show (1:ℚ) ∈ α.carrier; rw [hα]; simp
    obtain ⟨y, hy, h1y⟩ := no_max h1
    have : y ∈ α.carrier := hy
    rw [hα] at this; simp only [Set.mem_setOf_eq] at this; linarith

theorem ofRat_one_carrier : (ofRat 1).carrier = {x : ℚ | x < 1} := rfl

/-! ## The example `√2` -/

/-- Spivak's example of a real number: `α = {x ∈ Q : x < 0 or x² < 2}`, the real number
which will eventually be known as `√2`.  Condition (4) is the "hard part"; the needed
increase is `x ↦ (2x + 2)/(x + 2)`. -/
def sqrt2 : Cut :=
  mk' {x | x < 0 ∨ x ^ 2 < 2}
    (by
      intro x hx y hy
      simp only [Set.mem_setOf_eq] at hx ⊢
      rcases lt_or_ge y 0 with h | h
      · exact Or.inl h
      · right; rcases hx with hx | hx
        · linarith
        · nlinarith)
    0 (by simp) 2 (by simp only [Set.mem_setOf_eq, not_or]; norm_num)
    (by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      rcases lt_or_ge x 0 with h | h
      · exact ⟨0, Or.inr (by norm_num), h⟩
      · have hx2 : x ^ 2 < 2 := hx.resolve_left (not_lt.mpr h)
        refine ⟨(2 * x + 2) / (x + 2), Or.inr ?_, ?_⟩
        · rw [div_pow, div_lt_iff₀ (by positivity)]; nlinarith
        · rw [lt_div_iff₀ (by linarith)]; nlinarith)

@[simp] theorem mem_sqrt2 {x : ℚ} : x ∈ sqrt2 ↔ x < 0 ∨ x ^ 2 < 2 := Iff.rfl

/-! ## Order -/

/-- `α ≤ β` means `α ⊆ β`. -/
instance : LE Cut := ⟨fun α β => α.carrier ⊆ β.carrier⟩
/-- **Definition.** `α < β` means `α` is contained in `β` but `α ≠ β`. -/
instance : LT Cut := ⟨fun α β => α.carrier ⊂ β.carrier⟩

theorem le_iff_subset {α β : Cut} : α ≤ β ↔ α.carrier ⊆ β.carrier := Iff.rfl
theorem le_def' {α β : Cut} : α ≤ β ↔ ∀ x, x ∈ α → x ∈ β := Iff.rfl

theorem lt_iff_spivak {α β : Cut} : α < β ↔ α.carrier ⊆ β.carrier ∧ α ≠ β := by
  show α.carrier ⊂ β.carrier ↔ _
  rw [Set.ssubset_iff_subset_ne]
  exact and_congr Iff.rfl ⟨fun h e => h (e ▸ rfl), fun h e => h (ext_carrier e)⟩

/-- Totality: if `α ⊄ β` then `β ⊆ α`. -/
theorem le_total' (α β : Cut) : α ≤ β ∨ β ≤ α := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  rw [le_iff_subset, Set.not_subset] at h1 h2
  obtain ⟨x, hxα, hxβ⟩ := h1
  obtain ⟨y, hyβ, hyα⟩ := h2
  exact lt_asymm (lt_of_mem_of_not_mem hxα hyα) (lt_of_mem_of_not_mem hyβ hxβ)

noncomputable instance linearOrder : LinearOrder Cut where
  le_refl α := Set.Subset.refl _
  le_trans α β γ := Set.Subset.trans
  le_antisymm α β h1 h2 := ext_carrier (Set.Subset.antisymm h1 h2)
  lt_iff_le_not_ge α β := Iff.rfl
  le_total := le_total'
  toDecidableLE := Classical.decRel _

theorem lt_def' {α β : Cut} : α < β ↔ α.carrier ⊂ β.carrier := Iff.rfl

/-- `α < β` iff some rational lies in `β` but not in `α`. -/
theorem lt_iff_exists {α β : Cut} : α < β ↔ ∃ x, x ∈ β ∧ x ∉ α := by
  rw [← not_le, le_iff_subset, Set.not_subset]
  simp only [mem_carrier]

theorem ofRat_le_ofRat {r s : ℚ} : ofRat r ≤ ofRat s ↔ r ≤ s := by
  constructor
  · intro h; by_contra h'; push_neg at h'
    have : s ∈ ofRat s := h (show s < r from h')
    exact lt_irrefl s this
  · intro h x hx; exact lt_of_lt_of_le hx h

theorem ofRat_lt_ofRat {r s : ℚ} : ofRat r < ofRat s ↔ r < s := by
  rw [← not_le, ofRat_le_ofRat, not_le]

theorem ofRat_injective : Function.Injective ofRat := fun r s h =>
  le_antisymm (ofRat_le_ofRat.mp h.le) (ofRat_le_ofRat.mp h.ge)

/-- `ofRat r ≤ α` iff `α` contains every rational below `r`. -/
theorem ofRat_le_iff {r : ℚ} {α : Cut} : ofRat r ≤ α ↔ ∀ x, x < r → x ∈ α := Iff.rfl

/-- `α < ofRat r` iff `r` is not in `α` and `r` is not the least element of `Q − α`. -/
theorem mem_iff_ofRat_lt {r : ℚ} {α : Cut} : r ∈ α ↔ ofRat r < α := by
  rw [lt_iff_exists]
  constructor
  · intro h; obtain ⟨y, hy, hry⟩ := no_max h
    exact ⟨y, hy, by simp; linarith⟩
  · rintro ⟨x, hx, hxr⟩; simp at hxr; exact down_le hx hxr

/-! ## The least upper bound property -/

/-- The union `β = {x : x is in some α in A}`. -/
theorem sUnion_isCut (A : Set Cut) (hne : A.Nonempty) (hbdd : BddAbove A) :
    ∃ β : Cut, β.carrier = {x | ∃ α ∈ A, x ∈ α} := by
  obtain ⟨α₀, hα₀⟩ := hne
  obtain ⟨γ, hγ⟩ := hbdd
  obtain ⟨a, ha⟩ := exists_mem α₀
  obtain ⟨b, hb⟩ := exists_not_mem γ
  refine ⟨mk' {x | ∃ α ∈ A, x ∈ α} ?_ a ⟨α₀, hα₀, ha⟩ b ?_ ?_, rfl⟩
  · -- (1)
    rintro x ⟨α, hα, hx⟩ y hy; exact ⟨α, hα, down hx hy⟩
  · -- (3)
    rintro ⟨α, hα, hbα⟩; exact hb (hγ hα hbα)
  · -- (4)
    rintro x ⟨α, hα, hx⟩
    obtain ⟨y, hy, hxy⟩ := no_max hx
    exact ⟨y, ⟨α, hα, hy⟩, hxy⟩

/-- The union of a nonempty bounded set `A` of real numbers is its least upper bound. -/
theorem sUnion_isLUB (A : Set Cut) (β : Cut) (hβ : β.carrier = {x | ∃ α ∈ A, x ∈ α}) :
    IsLUB A β := by
  refine ⟨fun α hα x hx => ?_, fun γ hγ x hx => ?_⟩
  · show x ∈ β.carrier; rw [hβ]; exact ⟨α, hα, hx⟩
  · have : x ∈ β.carrier := hx
    rw [hβ] at this
    obtain ⟨α, hα, hxα⟩ := this
    exact hγ hα hxα

/-- **Theorem.** If `A` is a set of real numbers, `A ≠ ∅` and `A` is bounded above, then
`A` has a least upper bound. -/
theorem exists_lub (A : Set Cut) (hne : A.Nonempty) (hbdd : BddAbove A) : ∃ β, IsLUB A β := by
  obtain ⟨β, hβ⟩ := sUnion_isCut A hne hbdd
  exact ⟨β, sUnion_isLUB A β hβ⟩

/-! ## Addition -/

/-- **Theorem.** If `α` and `β` are real numbers, then
`α + β = {x : x = y + z for some y ∈ α, z ∈ β}` is a real number. -/
def add (α β : Cut) : Cut :=
  mk' {x | ∃ y ∈ α, ∃ z ∈ β, x = y + z}
    (by -- (1)
      rintro x ⟨y, hy, z, hz, rfl⟩ w hw
      exact ⟨y, hy, w - y, down hz (by linarith), by ring⟩)
    (α.exists_mem.choose + β.exists_mem.choose)
      ⟨_, α.exists_mem.choose_spec, _, β.exists_mem.choose_spec, rfl⟩ -- (2)
    (α.exists_not_mem.choose + β.exists_not_mem.choose)
      (by -- (3)
        rintro ⟨y, hy, z, hz, h⟩
        have h1 := lt_of_mem_of_not_mem hy α.exists_not_mem.choose_spec
        have h2 := lt_of_mem_of_not_mem hz β.exists_not_mem.choose_spec
        linarith)
    (by -- (4)
      rintro x ⟨y, hy, z, hz, rfl⟩
      obtain ⟨y', hy', hyy'⟩ := no_max hy
      obtain ⟨z', hz', hzz'⟩ := no_max hz
      exact ⟨y' + z', ⟨y', hy', z', hz', rfl⟩, by linarith⟩)

instance : Add Cut := ⟨add⟩

theorem add_def {α β : Cut} {x : ℚ} : x ∈ α + β ↔ ∃ y ∈ α, ∃ z ∈ β, x = y + z := Iff.rfl

/-- **Theorem.** `(α + β) + γ = α + (β + γ)`. -/
theorem add_assoc' (α β γ : Cut) : α + β + γ = α + (β + γ) := by
  ext x; simp only [add_def]
  constructor
  · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, w, hw, rfl⟩
    exact ⟨y, hy, z + w, ⟨z, hz, w, hw, rfl⟩, by ring⟩
  · rintro ⟨y, hy, _, ⟨z, hz, w, hw, rfl⟩, rfl⟩
    exact ⟨y + z, ⟨y, hy, z, hz, rfl⟩, w, hw, by ring⟩

/-- **Theorem.** `α + β = β + α`. -/
theorem add_comm' (α β : Cut) : α + β = β + α := by
  ext x; simp only [add_def]
  constructor <;> rintro ⟨y, hy, z, hz, rfl⟩ <;> exact ⟨z, hz, y, hy, by ring⟩

/-- **Definition.** `0 = {x ∈ Q : x < 0}`. -/
instance : Zero Cut := ⟨ofRat 0⟩

@[simp] theorem mem_zero {x : ℚ} : x ∈ (0 : Cut) ↔ x < 0 := Iff.rfl

/-- **Theorem.** `α + 0 = α`. -/
theorem add_zero' (α : Cut) : α + 0 = α := by
  ext x; rw [add_def]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [mem_zero] at hz; exact down hy (by linarith)
  · intro hx
    obtain ⟨y, hy, hxy⟩ := no_max hx
    exact ⟨y, hy, x - y, by rw [mem_zero]; linarith, by ring⟩

/-! ## Negation -/

/-- **Definition.**
`-α = {x ∈ Q : -x ∉ α, but -x is not the least element of Q − α}`.
**Theorem.** This is a real number. -/
def neg (α : Cut) : Cut :=
  mk' {x | -x ∉ α ∧ ¬ IsLeast {y | y ∉ α} (-x)}
    (by -- (1)
      rintro x ⟨h1, h2⟩ y hy
      refine ⟨not_mem_of_le h1 (by linarith), fun h => ?_⟩
      have := h.2 (show -x ∈ {y | y ∉ α} from h1)
      linarith)
    (-(α.exists_not_mem.choose + 1))
      (by -- (2)
        have hb := α.exists_not_mem.choose_spec
        simp only [Set.mem_setOf_eq, neg_neg]
        refine ⟨not_mem_of_le hb (by linarith), fun h => ?_⟩
        have := h.2 (show α.exists_not_mem.choose ∈ {y | y ∉ α} from hb)
        linarith)
    (-α.exists_mem.choose)
      (by -- (3)
        rintro ⟨h, -⟩; rw [neg_neg] at h; exact h α.exists_mem.choose_spec)
    (by -- (4)
      rintro x ⟨h1, h2⟩
      have : ∃ y, y ∉ α ∧ y < -x := by
        by_contra hc; push_neg at hc
        exact h2 ⟨h1, fun y hy => hc y hy⟩
      obtain ⟨y, hy, hyx⟩ := this
      refine ⟨-((y + -x) / 2), ⟨?_, fun h => ?_⟩, by linarith⟩
      · rw [neg_neg]; exact not_mem_of_le hy (by linarith)
      · have := h.2 (show y ∈ {y | y ∉ α} from hy)
        rw [neg_neg] at this; linarith)

instance : Neg Cut := ⟨neg⟩

theorem neg_def {α : Cut} {x : ℚ} :
    x ∈ -α ↔ -x ∉ α ∧ ¬ IsLeast {y | y ∉ α} (-x) := Iff.rfl

/-- The naive candidate `{x : -x ∉ α}` for `-α` need not be a real number: for
`α = ofRat 0` it contains its greatest element `0`. -/
theorem naive_neg_not_cut : ¬ ∃ β : Cut, β.carrier = {x | -x ∉ ofRat 0} := by
  rintro ⟨β, hβ⟩
  have h0 : (0 : ℚ) ∈ β := by show (0:ℚ) ∈ β.carrier; rw [hβ]; simp
  obtain ⟨y, hy, h0y⟩ := no_max h0
  have : y ∈ β.carrier := hy
  rw [hβ] at this; simp at this; linarith

/-- Useful form: `x ∈ -α` iff some `y < -x` is not in `α`. -/
theorem mem_neg_iff {α : Cut} {x : ℚ} : x ∈ -α ↔ ∃ y, y ∉ α ∧ y < -x := by
  rw [neg_def]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc; push_neg at hc
    exact h2 ⟨h1, fun y hy => hc y hy⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨not_mem_of_le hy hyx.le, fun h => ?_⟩
    have := h.2 (show y ∈ {y | y ∉ α} from hy); linarith

/-- **Lemma.** Let `α` be a real number and `z` a positive rational number.  Then there
are rationals `x ∈ α` and `y ∉ α` with `y - x = z`; moreover `y` may be taken not to be
the smallest element of `Q − α`.  (This uses the Archimedean property of `Q`.) -/
theorem lemma_add (α : Cut) {z : ℚ} (hz : 0 < z) :
    ∃ x y, x ∈ α ∧ y ∉ α ∧ y - x = z ∧ ¬ IsLeast {w | w ∉ α} y := by
  -- first find x ∈ α, y ∉ α with y - x = z
  have step : ∃ x y, x ∈ α ∧ y ∉ α ∧ y - x = z := by
    obtain ⟨a, ha⟩ := exists_mem α
    obtain ⟨b, hb⟩ := exists_not_mem α
    -- the numbers a + n z are not all in α
    have : ∃ n : ℕ, a + n * z ∉ α := by
      obtain ⟨n, hn⟩ := Archimedean.arch (b - a) hz
      refine ⟨n, not_mem_of_le hb ?_⟩
      rw [nsmul_eq_mul] at hn; linarith
    classical
    let n := Nat.find this
    have hn : a + n * z ∉ α := Nat.find_spec this
    have hn0 : n ≠ 0 := by
      intro h; apply hn; rw [h]; simpa using ha
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hk' : a + k * z ∈ α := by
      have := Nat.find_min this (show k < n by omega)
      simpa using this
    refine ⟨a + k * z, a + n * z, hk', hn, ?_⟩
    rw [hk]; push_cast; ring
  obtain ⟨x, y, hx, hy, hxy⟩ := step
  by_cases hl : IsLeast {w | w ∉ α} y
  · obtain ⟨x', hx', hxx'⟩ := no_max hx
    refine ⟨x', y + (x' - x), hx', not_mem_of_le hy (by linarith), by linarith, fun h => ?_⟩
    have := h.2 (show y ∈ {w | w ∉ α} from hy); linarith
  · exact ⟨x, y, hx, hy, hxy, hl⟩

/-- **Theorem.** `α + (-α) = 0`. -/
theorem add_neg' (α : Cut) : α + -α = 0 := by
  ext w; rw [add_def, mem_zero]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [neg_def] at hy
    have := lt_of_mem_of_not_mem hx hy.1
    linarith
  · intro hw
    obtain ⟨x, y, hx, hy, hxy, hl⟩ := lemma_add α (show 0 < -w by linarith)
    refine ⟨x, hx, -y, ?_, by linarith⟩
    rw [neg_def, neg_neg]; exact ⟨hy, hl⟩

/-! ### The additive group -/

theorem zero_add' (α : Cut) : 0 + α = α := by rw [add_comm', add_zero']

instance addCommGroup : AddCommGroup Cut where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  neg_add_cancel α := by rw [add_comm']; exact add_neg' α
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem sub_def (α β : Cut) : α - β = α + -β := rfl

/-! ## The positive elements -/

theorem zero_lt_iff {α : Cut} : 0 < α ↔ (0 : ℚ) ∈ α := by
  rw [mem_iff_ofRat_lt]; rfl

theorem zero_le_iff {α : Cut} : 0 ≤ α ↔ ∀ x : ℚ, x < 0 → x ∈ α := Iff.rfl

theorem lt_zero_iff {α : Cut} : α < 0 ↔ ∃ x : ℚ, x < 0 ∧ x ∉ α := by
  rw [lt_iff_exists]; simp

/-- If `α < β` then `α + γ < β + γ`.  (The inclusion is immediate; equality is ruled
out using `-γ`.) -/
theorem add_lt_add_right' {α β : Cut} (h : α < β) (γ : Cut) : α + γ < β + γ := by
  have hle : α + γ ≤ β + γ := by
    rintro x ⟨y, hy, z, hz, rfl⟩; exact ⟨y, h.le hy, z, hz, rfl⟩
  refine lt_of_le_of_ne hle fun e => ?_
  have : α = β := by
    calc α = α + γ + -γ := by rw [add_assoc', add_neg', add_zero']
      _ = β + γ + -γ := by rw [e]
      _ = β := by rw [add_assoc', add_neg', add_zero']
  exact h.ne this

theorem add_le_add_right' {α β : Cut} (h : α ≤ β) (γ : Cut) : α + γ ≤ β + γ := by
  rcases h.lt_or_eq with h | h
  · exact (add_lt_add_right' h γ).le
  · rw [h]

instance : IsOrderedAddMonoid Cut where
  add_le_add_left a b hab c := add_le_add_right' hab c

theorem neg_pos_iff {α : Cut} : 0 < -α ↔ α < 0 := neg_pos
theorem neg_neg_iff {α : Cut} : -α < 0 ↔ 0 < α := neg_lt_zero

/-- **Theorem.** For every real number `α` exactly one of `α = 0`, `α ∈ P`, `-α ∈ P`
holds, where `P = {α : 0 < α}`. -/
theorem trichotomy (α : Cut) : Chapter28.ExactlyOne (α = 0) (0 < α) (0 < -α) := by
  rcases lt_trichotomy α 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h.ne, not_lt.mpr h.le, neg_pos.mpr h⟩)
  · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl _, by rw [h, neg_zero]; exact lt_irrefl _⟩
  · exact Or.inr (Or.inl ⟨h.ne', h, by rw [neg_pos]; exact not_lt.mpr h.le⟩)

/-- Spivak's direct argument for "at least one": if `α` contains a positive rational,
then `0 ∈ α`, i.e. `α ∈ P`. -/
theorem pos_of_mem_pos {α : Cut} {x : ℚ} (hx : x ∈ α) (hx0 : 0 < x) : 0 < α :=
  zero_lt_iff.mpr (down hx hx0)

/-- `α + β ∈ P` if `α, β ∈ P`. -/
theorem add_pos' {α β : Cut} (ha : 0 < α) (hb : 0 < β) : 0 < α + β := add_pos ha hb

/-- `α < β` (i.e. `α ⊂ β`) is equivalent to `β - α ∈ P`. -/
theorem lt_iff_sub_pos {α β : Cut} : α < β ↔ 0 < β - α := sub_pos.symm

/-! ## Multiplication -/

/-- A real number `α ≥ 0` contains every rational `t < max y 0` whenever `y ∈ α`. -/
theorem mem_of_lt_max {α : Cut} (hα : 0 ≤ α) {y t : ℚ} (hy : y ∈ α) (ht : t < max y 0) :
    t ∈ α := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h] at ht; exact zero_le_iff.mp hα t ht
  · rw [max_eq_left h] at ht; exact down hy ht

theorem exists_pos_not_mem (α : Cut) : ∃ a, 0 < a ∧ a ∉ α := by
  obtain ⟨b, hb⟩ := exists_not_mem α
  exact ⟨max b 1, by positivity, not_mem_of_le hb (le_max_left _ _)⟩

/-- An auxiliary approximation fact about rationals: if `z < p q` with `p ≥ 0`, then
`z < p · max v 0` for some `v < q`. -/
theorem approx {p q z : ℚ} (hp : 0 ≤ p) (h : z < p * q) : ∃ v, v < q ∧ z < p * max v 0 := by
  rcases hp.lt_or_eq with hp | hp
  · refine ⟨(z / p + q) / 2, ?_, ?_⟩
    · have : z / p < q := by rw [div_lt_iff₀ hp]; linarith
      linarith
    · have h1 : z / p < q := by rw [div_lt_iff₀ hp]; linarith
      have h2 : z / p < (z / p + q) / 2 := by linarith
      have h3 : (z / p + q) / 2 ≤ max ((z / p + q) / 2) 0 := le_max_left _ _
      have h4 : z < p * ((z / p + q) / 2) := by
        rw [← div_lt_iff₀' hp]; exact h2
      nlinarith
  · subst hp; refine ⟨q - 1, by linarith, ?_⟩; simp only [zero_mul] at h ⊢; exact h

/-- The product of two real numbers `α, β ≥ 0`:
`{z : z < x⁺ · y⁺ for some x ∈ α, y ∈ β}` (where `x⁺ = max x 0`).  For `α, β > 0` this is
exactly Spivak's `α · β = {z : z ≤ 0 or z = x · y, x ∈ α, y ∈ β, x, y > 0}`
(`mulNN_eq_spivak`), and for `α = 0` or `β = 0` it is `0`. -/
def mulNN (α β : Cut) : Cut :=
  mk' {z | ∃ x ∈ α, ∃ y ∈ β, z < max x 0 * max y 0}
    (by rintro z ⟨x, hx, y, hy, h⟩ w hw; exact ⟨x, hx, y, hy, by linarith⟩)
    (-1) ⟨_, α.exists_mem.choose_spec, _, β.exists_mem.choose_spec, by
      have := mul_nonneg (le_max_right α.exists_mem.choose 0) (le_max_right β.exists_mem.choose 0)
      linarith⟩
    ((exists_pos_not_mem α).choose * (exists_pos_not_mem β).choose)
    (by
      rintro ⟨x, hx, y, hy, h⟩
      obtain ⟨ha0, ha⟩ := (exists_pos_not_mem α).choose_spec
      obtain ⟨hb0, hb⟩ := (exists_pos_not_mem β).choose_spec
      have h1 : max x 0 ≤ (exists_pos_not_mem α).choose :=
        max_le (lt_of_mem_of_not_mem hx ha).le ha0.le
      have h2 : max y 0 ≤ (exists_pos_not_mem β).choose :=
        max_le (lt_of_mem_of_not_mem hy hb).le hb0.le
      have := mul_le_mul h1 h2 (le_max_right _ _) ha0.le
      linarith)
    (by
      rintro z ⟨x, hx, y, hy, h⟩
      exact ⟨(z + max x 0 * max y 0) / 2, ⟨x, hx, y, hy, by linarith⟩, by linarith⟩)

theorem mem_mulNN {α β : Cut} {z : ℚ} :
    z ∈ mulNN α β ↔ ∃ x ∈ α, ∃ y ∈ β, z < max x 0 * max y 0 := Iff.rfl

theorem mulNN_comm (α β : Cut) : mulNN α β = mulNN β α := by
  ext z; simp only [mem_mulNN]
  constructor <;> rintro ⟨x, hx, y, hy, h⟩ <;> exact ⟨y, hy, x, hx, by linarith [mul_comm (max x 0) (max y 0)]⟩

theorem mulNN_assoc (α β γ : Cut) : mulNN (mulNN α β) γ = mulNN α (mulNN β γ) := by
  ext z; simp only [mem_mulNN]
  constructor
  · rintro ⟨w, ⟨x, hx, y, hy, hw⟩, c, hc, h⟩
    have hx0 := le_max_right x 0
    have hy0 := le_max_right y 0
    have hc0 := le_max_right c 0
    have hw' : max w 0 ≤ max x 0 * max y 0 := max_le hw.le (mul_nonneg hx0 hy0)
    have : z < max x 0 * (max y 0 * max c 0) := by
      have := mul_le_mul_of_nonneg_right hw' hc0; nlinarith
    obtain ⟨v, hv, hz⟩ := approx hx0 this
    exact ⟨x, hx, v, ⟨y, hy, c, hc, hv⟩, hz⟩
  · rintro ⟨x, hx, v, ⟨y, hy, c, hc, hv⟩, h⟩
    have hx0 := le_max_right x 0
    have hy0 := le_max_right y 0
    have hc0 := le_max_right c 0
    have hv' : max v 0 ≤ max y 0 * max c 0 := max_le hv.le (mul_nonneg hy0 hc0)
    have : z < max c 0 * (max x 0 * max y 0) := by
      have := mul_le_mul_of_nonneg_left hv' hx0; nlinarith
    obtain ⟨w, hw, hz⟩ := approx hc0 this
    exact ⟨w, ⟨x, hx, y, hy, hw⟩, c, hc, by linarith [mul_comm (max c 0) (max w 0)]⟩

theorem mulNN_zero_left (β : Cut) : mulNN 0 β = 0 := by
  ext z; rw [mem_mulNN, mem_zero]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [mem_zero] at hx; rw [max_eq_right hx.le, zero_mul] at h; exact h
  · intro hz
    obtain ⟨y, hy⟩ := exists_mem β
    exact ⟨-1, by rw [mem_zero]; norm_num, y, hy, by rw [max_eq_right (by norm_num : (-1:ℚ) ≤ 0), zero_mul]; exact hz⟩

theorem mulNN_zero_right (α : Cut) : mulNN α 0 = 0 := by
  rw [mulNN_comm, mulNN_zero_left]

theorem mulNN_nonneg (α β : Cut) : 0 ≤ mulNN α β := by
  rw [zero_le_iff]; intro z hz
  obtain ⟨x, hx⟩ := exists_mem α
  obtain ⟨y, hy⟩ := exists_mem β
  exact ⟨x, hx, y, hy, lt_of_lt_of_le hz (mul_nonneg (le_max_right _ _) (le_max_right _ _))⟩

theorem exists_pos_mem {α : Cut} (h : 0 < α) : ∃ x, 0 < x ∧ x ∈ α := by
  obtain ⟨x, hx, h0⟩ := no_max (zero_lt_iff.mp h)
  exact ⟨x, h0, hx⟩

/-- `α · β ∈ P` if `α, β ∈ P`. -/
theorem mulNN_pos {α β : Cut} (ha : 0 < α) (hb : 0 < β) : 0 < mulNN α β := by
  rw [zero_lt_iff]
  obtain ⟨x, hx0, hx⟩ := exists_pos_mem ha
  obtain ⟨y, hy0, hy⟩ := exists_pos_mem hb
  exact ⟨x, hx, y, hy, by rw [max_eq_left hx0.le, max_eq_left hy0.le]; positivity⟩

/-- For `α, β > 0`, `mulNN α β` is Spivak's
`α · β = {z : z ≤ 0 or z = x · y for some x ∈ α, y ∈ β with x, y > 0}`. -/
theorem mulNN_eq_spivak {α β : Cut} (ha : 0 < α) (hb : 0 < β) (z : ℚ) :
    z ∈ mulNN α β ↔ z ≤ 0 ∨ ∃ x ∈ α, ∃ y ∈ β, 0 < x ∧ 0 < y ∧ z = x * y := by
  rw [mem_mulNN]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rcases le_or_gt z 0 with hz | hz
    · exact Or.inl hz
    · right
      have hx0 : 0 < x := by
        by_contra hc; push_neg at hc; rw [max_eq_right hc, zero_mul] at h; linarith
      have hy0 : 0 < y := by
        by_contra hc; push_neg at hc; rw [max_eq_right hc, mul_zero] at h; linarith
      rw [max_eq_left hx0.le, max_eq_left hy0.le] at h
      refine ⟨z / y, down hx ?_, y, hy, by positivity, hy0, by field_simp⟩
      rw [div_lt_iff₀ hy0]; exact h
  · rintro (hz | ⟨x, hx, y, hy, hx0, hy0, rfl⟩)
    · obtain ⟨x, hx0, hx⟩ := exists_pos_mem ha
      obtain ⟨y, hy0, hy⟩ := exists_pos_mem hb
      exact ⟨x, hx, y, hy, by rw [max_eq_left hx0.le, max_eq_left hy0.le]; nlinarith⟩
    · obtain ⟨x', hx', hxx'⟩ := no_max hx
      exact ⟨x', hx', y, hy, by
        rw [max_eq_left (by linarith : (0:ℚ) ≤ x'), max_eq_left hy0.le]; nlinarith⟩

/-- `1 = {x ∈ Q : x < 1}`. -/
instance : One Cut := ⟨ofRat 1⟩

@[simp] theorem mem_one {x : ℚ} : x ∈ (1 : Cut) ↔ x < 1 := Iff.rfl

theorem zero_lt_one' : (0 : Cut) < 1 := zero_lt_iff.mpr (show (0:ℚ) < 1 by norm_num)

theorem mulNN_one {α : Cut} (hα : 0 ≤ α) : mulNN α 1 = α := by
  ext z; rw [mem_mulNN]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [mem_one] at hy
    rcases lt_or_ge z 0 with hz | hz
    · exact zero_le_iff.mp hα z hz
    · have hx0 : 0 < x := by
        by_contra hc; push_neg at hc; rw [max_eq_right hc, zero_mul] at h; linarith
      have hy0 : 0 < y := by
        by_contra hc; push_neg at hc; rw [max_eq_right hc, mul_zero] at h; linarith
      rw [max_eq_left hx0.le, max_eq_left hy0.le] at h
      exact down hx (by nlinarith)
  · intro hz
    rcases lt_or_ge z 0 with hz0 | hz0
    · exact ⟨z, hz, 0, by rw [mem_one]; norm_num, by simpa using hz0⟩
    · obtain ⟨x, hx, hzx⟩ := no_max hz
      have hx0 : 0 < x := by linarith
      refine ⟨x, hx, (z / x + 1) / 2, ?_, ?_⟩
      · rw [mem_one]
        have : z / x < 1 := by rw [div_lt_iff₀ hx0]; linarith
        linarith
      · have h1 : z / x < (z / x + 1) / 2 := by
          have : z / x < 1 := by rw [div_lt_iff₀ hx0]; linarith
          linarith
        have h2 : 0 ≤ z / x := by positivity
        rw [max_eq_left hx0.le, max_eq_left (by linarith)]
        rw [div_lt_iff₀ hx0] at h1
        nlinarith

/-- If `β, γ ≥ 0`, `y ∈ β`, `w ∈ γ` then every `v < y⁺ + w⁺` lies in `β + γ`. -/
theorem mem_add_of_lt {β γ : Cut} (hb : 0 ≤ β) (hc : 0 ≤ γ) {y w v : ℚ} (hy : y ∈ β)
    (hw : w ∈ γ) (hv : v < max y 0 + max w 0) : v ∈ β + γ := by
  set d := max y 0 + max w 0 - v
  refine ⟨max y 0 - d / 2, mem_of_lt_max hb hy (by simp only [d]; linarith),
    max w 0 - d / 2, mem_of_lt_max hc hw (by simp only [d]; linarith), by simp only [d]; ring⟩

/-- The distributive law for numbers `≥ 0` (the case with "an interesting point"). -/
theorem mulNN_add (α : Cut) {β γ : Cut} (hb : 0 ≤ β) (hc : 0 ≤ γ) :
    mulNN α (β + γ) = mulNN α β + mulNN α γ := by
  ext z; rw [mem_mulNN, add_def]
  constructor
  · rintro ⟨x, hx, u, ⟨y, hy, w, hw, rfl⟩, h⟩
    have hx0 := le_max_right x 0
    have hu : max (y + w) 0 ≤ max y 0 + max w 0 :=
      max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have h' : z < max x 0 * max y 0 + max x 0 * max w 0 := by
      have := mul_le_mul_of_nonneg_left hu hx0; nlinarith
    set δ := (max x 0 * max y 0 + max x 0 * max w 0 - z) / 2
    refine ⟨max x 0 * max y 0 - δ, ⟨x, hx, y, hy, by simp only [δ]; linarith⟩,
      max x 0 * max w 0 - δ, ⟨x, hx, w, hw, by simp only [δ]; linarith⟩, by simp only [δ]; ring⟩
  · rintro ⟨p, ⟨x1, hx1, y, hy, hp⟩, q, ⟨x2, hx2, w, hw, hq⟩, rfl⟩
    have hx : max x1 x2 ∈ α := by
      rcases le_total x1 x2 with h | h
      · rw [max_eq_right h]; exact hx2
      · rw [max_eq_left h]; exact hx1
    have h1 : max x1 0 ≤ max (max x1 x2) 0 := max_le_max (le_max_left _ _) le_rfl
    have h2 : max x2 0 ≤ max (max x1 x2) 0 := max_le_max (le_max_right _ _) le_rfl
    have hy0 := le_max_right y 0
    have hw0 := le_max_right w 0
    have : p + q < max (max x1 x2) 0 * (max y 0 + max w 0) := by
      have := mul_le_mul_of_nonneg_right h1 hy0
      have := mul_le_mul_of_nonneg_right h2 hw0
      nlinarith
    obtain ⟨v, hv, hz⟩ := approx (le_max_right _ _) this
    exact ⟨max x1 x2, hx, v, mem_add_of_lt hb hc hy hw hv, hz⟩

/-- `|α| = α` if `α ≥ 0` and `-α` if `α ≤ 0`. -/
def cabs (α : Cut) : Cut := if 0 ≤ α then α else -α

theorem cabs_nonneg (α : Cut) : 0 ≤ cabs α := by
  unfold cabs; split_ifs with h
  · exact h
  · exact neg_nonneg.mpr (not_le.mp h).le

theorem cabs_of_nonneg {α : Cut} (h : 0 ≤ α) : cabs α = α := if_pos h
theorem cabs_of_nonpos {α : Cut} (h : α ≤ 0) : cabs α = -α := by
  unfold cabs; split_ifs with h'
  · have : α = 0 := le_antisymm h h'
    rw [this, neg_zero]
  · rfl

/-- The general product (by cases on the signs; `mul_def` states Spivak's form). -/
def mul (α β : Cut) : Cut :=
  if 0 ≤ α then (if 0 ≤ β then mulNN α β else -mulNN α (-β))
  else (if 0 ≤ β then -mulNN (-α) β else mulNN (-α) (-β))

instance : Mul Cut := ⟨mul⟩

theorem mul_eq_mul (α β : Cut) : α * β = mul α β := rfl

theorem mul_nn {α β : Cut} (ha : 0 ≤ α) (hb : 0 ≤ β) : α * β = mulNN α β := by
  show mul α β = _; unfold mul; rw [if_pos ha, if_pos hb]

theorem mul_np {α β : Cut} (ha : 0 ≤ α) (hb : β ≤ 0) : α * β = -mulNN α (-β) := by
  show mul α β = _; unfold mul; rw [if_pos ha]
  split_ifs with h
  · have : β = 0 := le_antisymm hb h
    subst this; rw [neg_zero, mulNN_zero_right, neg_zero]
  · rfl

theorem mul_pn {α β : Cut} (ha : α ≤ 0) (hb : 0 ≤ β) : α * β = -mulNN (-α) β := by
  show mul α β = _; unfold mul; rw [if_pos hb]
  split_ifs with h
  · have : α = 0 := le_antisymm ha h
    subst this; rw [neg_zero, mulNN_zero_left, neg_zero]
  · rfl

theorem mul_pp {α β : Cut} (ha : α ≤ 0) (hb : β ≤ 0) : α * β = mulNN (-α) (-β) := by
  show mul α β = _; unfold mul
  split_ifs with h1 h2 h2
  · have e1 : α = 0 := le_antisymm ha h1
    have e2 : β = 0 := le_antisymm hb h2
    subst e1 e2; simp only [neg_zero]
  · have e1 : α = 0 := le_antisymm ha h1
    subst e1; simp only [neg_zero, mulNN_zero_left]
  · have e2 : β = 0 := le_antisymm hb h2
    subst e2; simp only [neg_zero, mulNN_zero_right]
  · rfl

theorem exists_nonneg_eq (α : Cut) : ∃ a, 0 ≤ a ∧ (α = a ∨ α = -a) := by
  rcases le_total 0 α with h | h
  · exact ⟨α, h, Or.inl rfl⟩
  · exact ⟨-α, neg_nonneg.mpr h, Or.inr (neg_neg α).symm⟩

theorem neg_mul' (α β : Cut) : -α * β = -(α * β) := by
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
  · rw [mul_pn (neg_nonpos.mpr ha) hb, mul_nn ha hb, neg_neg]
  · rw [mul_pp (neg_nonpos.mpr ha) hb, mul_np ha hb, neg_neg, neg_neg]
  · rw [mul_nn (neg_nonneg.mpr ha) hb, mul_pn ha hb, neg_neg]
  · rw [mul_np (neg_nonneg.mpr ha) hb, mul_pp ha hb]

theorem mul_comm' (α β : Cut) : α * β = β * α := by
  rcases le_total 0 α with ha | ha <;> rcases le_total 0 β with hb | hb
  · rw [mul_nn ha hb, mul_nn hb ha, mulNN_comm]
  · rw [mul_np ha hb, mul_pn hb ha, mulNN_comm]
  · rw [mul_pn ha hb, mul_np hb ha, mulNN_comm]
  · rw [mul_pp ha hb, mul_pp hb ha, mulNN_comm]

theorem mul_neg' (α β : Cut) : α * -β = -(α * β) := by
  rw [mul_comm', neg_mul', mul_comm']

theorem mul_assoc_nn {a b c : Cut} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c = a * (b * c) := by
  rw [mul_nn ha hb, mul_nn (mulNN_nonneg a b) hc, mul_nn hb hc, mul_nn ha (mulNN_nonneg b c),
    mulNN_assoc]

/-- **Theorem.** `α · (β · γ) = (α · β) · γ`. -/
theorem mul_assoc' (α β γ : Cut) : α * β * γ = α * (β * γ) := by
  obtain ⟨a, ha, rfl | rfl⟩ := exists_nonneg_eq α <;>
  obtain ⟨b, hb, rfl | rfl⟩ := exists_nonneg_eq β <;>
  obtain ⟨c, hc, rfl | rfl⟩ := exists_nonneg_eq γ <;>
  simp only [neg_mul', mul_neg', neg_neg, mul_assoc_nn ha hb hc]

theorem mul_one' (α : Cut) : α * 1 = α := by
  obtain ⟨a, ha, rfl | rfl⟩ := exists_nonneg_eq α
  · rw [mul_nn ha zero_lt_one'.le, mulNN_one ha]
  · rw [neg_mul', mul_nn ha zero_lt_one'.le, mulNN_one ha]

theorem mul_zero' (α : Cut) : α * 0 = 0 := by
  rcases le_total 0 α with ha | ha
  · rw [mul_nn ha le_rfl, mulNN_zero_right]
  · rw [mul_pn ha le_rfl, mulNN_zero_right, neg_zero]

/-- An odd function additive on numbers `≥ 0` is additive (the device in Spivak's proof
of the distributive law). -/
theorem additive_of_odd {f : Cut → Cut} (hodd : ∀ x, f (-x) = -f x)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) (x y : Cut) :
    f (x + y) = f x + f y := by
  have key : ∀ x y : Cut, 0 ≤ x → y ≤ 0 → f (x + y) = f x + f y := by
    intro x y hx hy
    rcases le_total 0 (x + y) with h | h
    · have e := hadd (x + y) (-y) h (neg_nonneg.mpr hy)
      rw [show x + y + -y = x by abel, hodd] at e
      rw [e]; abel
    · have e := hadd (-(x + y)) x (neg_nonneg.mpr h) hx
      rw [show -(x + y) + x = -y by abel, hodd, hodd] at e
      have e' : f (x + y) = f x - -f y := by rw [e]; abel
      rw [e', sub_neg_eq_add]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact hadd x y hx hy
  · exact key x y hx hy
  · rw [add_comm x y, add_comm (f x)]; exact key y x hy hx
  · have e := hadd (-x) (-y) (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
    rw [show -x + -y = -(x + y) by abel, hodd, hodd, hodd] at e
    have := congrArg Neg.neg e
    rw [neg_neg] at this; rw [this]; abel

/-- **Theorem.** `α · (β + γ) = α · β + α · γ`. -/
theorem left_distrib' (α β γ : Cut) : α * (β + γ) = α * β + α * γ := by
  have nn : ∀ a : Cut, 0 ≤ a → ∀ β γ : Cut, a * (β + γ) = a * β + a * γ := by
    intro a ha
    apply additive_of_odd (f := fun x => a * x) (fun x => mul_neg' a x)
    intro x y hx hy
    show a * (x + y) = a * x + a * y
    rw [mul_nn ha (add_nonneg hx hy), mul_nn ha hx, mul_nn ha hy, mulNN_add a hx hy]
  obtain ⟨a, ha, rfl | rfl⟩ := exists_nonneg_eq α
  · exact nn _ ha β γ
  · rw [neg_mul', neg_mul', neg_mul', nn a ha, neg_add]

/-! ## Inverses -/

theorem not_mem_not_least_iff {α : Cut} {t : ℚ} :
    (t ∉ α ∧ ¬ IsLeast {y | y ∉ α} t) ↔ ∃ y, y ∉ α ∧ y < t := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc; push_neg at hc
    exact h2 ⟨h1, fun y hy => hc y hy⟩
  · rintro ⟨y, hy, hyt⟩
    refine ⟨not_mem_of_le hy hyt.le, fun h => ?_⟩
    have := h.2 (show y ∈ {y | y ∉ α} from hy); linarith

/-- **Definition.** For `α > 0`,
`α⁻¹ = {x : x ≤ 0, or x > 0 and 1/x ∉ α, but 1/x is not the smallest member of Q − α}`.
**Theorem.** This is a real number. -/
def invPos (α : Cut) (hα : 0 < α) : Cut :=
  mk' {x | x ≤ 0 ∨ (0 < x ∧ 1 / x ∉ α ∧ ¬ IsLeast {y | y ∉ α} (1 / x))}
    (by -- (1)
      rintro x hx y hy
      simp only [Set.mem_setOf_eq, not_mem_not_least_iff] at hx ⊢
      rcases le_or_gt y 0 with h | h
      · exact Or.inl h
      · right
        rcases hx with hx | ⟨hx0, t, ht, htx⟩
        · linarith
        · exact ⟨h, t, ht, lt_of_lt_of_le htx (one_div_le_one_div_of_le h hy.le)⟩)
    0 (Or.inl le_rfl) -- (2)
    (1 / (exists_pos_mem hα).choose)
    (by -- (3)
      obtain ⟨hp0, hp⟩ := (exists_pos_mem hα).choose_spec
      simp only [Set.mem_setOf_eq, not_mem_not_least_iff, one_div_one_div]
      rintro (h | ⟨-, t, ht, htp⟩)
      · have : 0 < 1 / (exists_pos_mem hα).choose := by positivity
        linarith
      · exact ht (down hp htp))
    (by -- (4)
      rintro x hx
      simp only [Set.mem_setOf_eq, not_mem_not_least_iff] at hx ⊢
      obtain ⟨a, ha0, ha⟩ := exists_pos_not_mem α
      rcases hx with hx | ⟨hx0, t, ht, htx⟩
      · refine ⟨1 / (a + 1), Or.inr ⟨by positivity, a, ha, by rw [one_div_one_div]; linarith⟩, ?_⟩
        have : 0 < 1 / (a + 1) := by positivity
        linarith
      · have ht0 : 0 < t := lt_of_mem_of_not_mem (zero_lt_iff.mp hα) ht
        have hs : t < (t + 1 / x) / 2 := by linarith
        have hs' : (t + 1 / x) / 2 < 1 / x := by linarith
        have hs0 : 0 < (t + 1 / x) / 2 := by linarith
        refine ⟨1 / ((t + 1 / x) / 2), Or.inr ⟨by positivity, t, ht, by rw [one_div_one_div]; exact hs⟩, ?_⟩
        rw [lt_one_div hx0 hs0]; exact hs')

theorem mem_invPos {α : Cut} {hα : 0 < α} {x : ℚ} :
    x ∈ invPos α hα ↔ x ≤ 0 ∨ (0 < x ∧ 1 / x ∉ α ∧ ¬ IsLeast {y | y ∉ α} (1 / x)) := Iff.rfl

theorem mem_invPos' {α : Cut} {hα : 0 < α} {x : ℚ} :
    x ∈ invPos α hα ↔ x ≤ 0 ∨ (0 < x ∧ ∃ t, t ∉ α ∧ t < 1 / x) := by
  rw [mem_invPos, not_mem_not_least_iff]

theorem invPos_pos {α : Cut} (hα : 0 < α) : 0 < invPos α hα :=
  zero_lt_iff.mpr (Or.inl le_rfl)

/-- **Lemma.** Let `α > 0` and `z > 1` rational.  Then there are rationals `x ∈ α` and
`y ∉ α` with `y / x = z` (stated as `y = z · x`); moreover `y` may be taken not to be the
least element of `Q − α`. -/
theorem lemma_mul {α : Cut} (hα : 0 < α) {z : ℚ} (hz : 1 < z) :
    ∃ x y, x ∈ α ∧ y ∉ α ∧ y = z * x ∧ ¬ IsLeast {w | w ∉ α} y := by
  have step : ∃ x y, x ∈ α ∧ y ∉ α ∧ y = z * x := by
    obtain ⟨a, ha0, ha⟩ := exists_pos_mem hα
    obtain ⟨b, hb⟩ := exists_not_mem α
    -- the numbers `a z^n` are not all in `α`, since `z^n ≥ 1 + n (z - 1)`
    have : ∃ n : ℕ, a * z ^ n ∉ α := by
      obtain ⟨n, hn⟩ := Archimedean.arch (b / a) (show 0 < z - 1 by linarith)
      refine ⟨n, not_mem_of_le hb ?_⟩
      rw [nsmul_eq_mul] at hn
      have h1 : b ≤ a * (n * (z - 1)) := by
        rw [div_le_iff₀ ha0] at hn; linarith
      have h2 := one_add_mul_sub_le_pow (show (-1 : ℚ) ≤ z by linarith) n
      have h3 : a * (1 + n * (z - 1)) ≤ a * z ^ n := mul_le_mul_of_nonneg_left h2 ha0.le
      nlinarith
    classical
    let n := Nat.find this
    have hn : a * z ^ n ∉ α := Nat.find_spec this
    have hn0 : n ≠ 0 := by
      intro h; apply hn; rw [h, pow_zero, mul_one]; exact ha
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hk' : a * z ^ k ∈ α := by
      have := Nat.find_min this (show k < n by omega)
      simpa using this
    refine ⟨a * z ^ k, a * z ^ n, hk', hn, ?_⟩
    rw [hk, pow_succ]; ring
  obtain ⟨x, y, hx, hy, hxy⟩ := step
  by_cases hl : IsLeast {w | w ∉ α} y
  · obtain ⟨x', hx', hxx'⟩ := no_max hx
    have hlt : y < z * x' := by rw [hxy]; exact mul_lt_mul_of_pos_left hxx' (by linarith)
    refine ⟨x', z * x', hx', not_mem_of_le hy hlt.le, rfl, fun h => ?_⟩
    have := h.2 (show y ∈ {w | w ∉ α} from hy); linarith
  · exact ⟨x, y, hx, hy, hxy, hl⟩

/-- **Theorem.** For `α > 0`, `α · α⁻¹ = 1`. -/
theorem mulNN_invPos {α : Cut} (hα : 0 < α) : mulNN α (invPos α hα) = 1 := by
  ext z; rw [mem_mulNN, mem_one]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [mem_invPos'] at hy
    rcases hy with hy | ⟨hy0, t, ht, hty⟩
    · rw [max_eq_right hy, mul_zero] at h; linarith
    · have hxt := lt_of_mem_of_not_mem hx ht
      rcases le_total x 0 with hx0 | hx0
      · rw [max_eq_right hx0, zero_mul] at h; linarith
      · rw [max_eq_left hx0, max_eq_left hy0.le] at h
        have : x < 1 / y := by linarith
        rw [lt_div_iff₀ hy0] at this; linarith
  · intro hz
    rcases le_or_gt z 0 with hz0 | hz0
    · obtain ⟨p, hp0, hp⟩ := exists_pos_mem hα
      obtain ⟨q, hq0, hq⟩ := exists_pos_mem (invPos_pos hα)
      exact ⟨p, hp, q, hq, by rw [max_eq_left hp0.le, max_eq_left hq0.le]; nlinarith⟩
    · obtain ⟨x, y, hx, hy, hxy, hl⟩ := lemma_mul hα (show 1 < 1 / z by rw [lt_one_div one_pos hz0]; simpa using hz)
      have hx0 : 0 < x := by
        by_contra hc; push_neg at hc
        apply hy; refine down_le hx ?_
        rw [hxy]
        have : 1 ≤ 1 / z := by rw [le_one_div one_pos hz0]; simpa using hz.le
        nlinarith
      have hy0 : 0 < y := by rw [hxy]; positivity
      obtain ⟨x', hx', hxx'⟩ := no_max hx
      refine ⟨x', hx', 1 / y, ?_, ?_⟩
      · rw [mem_invPos, one_div_one_div]
        exact Or.inr ⟨by positivity, hy, hl⟩
      · rw [max_eq_left (by linarith), max_eq_left (by positivity)]
        have : z = x * (1 / y) := by rw [hxy]; field_simp
        rw [this]
        exact mul_lt_mul_of_pos_right hxx' (by positivity)

/-- **Definition.** `α⁻¹` is `invPos α` for `α > 0` and `-(|α|)⁻¹` for `α < 0`
(and, by the usual convention of Lean's `Field`, `0⁻¹ = 0`). -/
def inv (α : Cut) : Cut :=
  if h : 0 < α then invPos α h else if h' : α < 0 then -invPos (-α) (neg_pos.mpr h') else 0

instance : Inv Cut := ⟨inv⟩

theorem inv_of_pos {α : Cut} (h : 0 < α) : α⁻¹ = invPos α h := by
  show inv α = _; unfold inv; rw [dif_pos h]

theorem inv_of_neg {α : Cut} (h : α < 0) : α⁻¹ = -invPos (-α) (neg_pos.mpr h) := by
  show inv α = _; unfold inv; rw [dif_neg (not_lt.mpr h.le), dif_pos h]

theorem inv_zero' : (0 : Cut)⁻¹ = 0 := by
  show inv 0 = _; unfold inv; rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]

/-- **Theorem.** If `α ≠ 0` then `α · α⁻¹ = 1`. -/
theorem mul_inv_cancel' {α : Cut} (h : α ≠ 0) : α * α⁻¹ = 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [inv_of_neg h, mul_neg', ← neg_mul', mul_nn (neg_pos.mpr h).le (invPos_pos _).le,
      mulNN_invPos]
  · rw [inv_of_pos h, mul_nn h.le (invPos_pos _).le, mulNN_invPos]

/-! ## `R` is a complete ordered field -/

/-- The real numbers (Dedekind cuts) form a field, with Spivak's operations. -/
noncomputable instance field : Field Cut where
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
  exists_pair_ne := ⟨0, 1, zero_lt_one'.ne⟩
  mul_inv_cancel _ := mul_inv_cancel'
  inv_zero := inv_zero'
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : ZeroLEOneClass Cut := ⟨zero_lt_one'.le⟩

/-- `α · β ∈ P` whenever `α, β ∈ P`. -/
theorem mul_pos' {α β : Cut} (ha : 0 < α) (hb : 0 < β) : 0 < α * β := by
  rw [mul_nn ha.le hb.le]; exact mulNN_pos ha hb

instance isStrictOrderedRing : IsStrictOrderedRing Cut :=
  IsStrictOrderedRing.of_mul_pos fun _ _ ha hb => mul_pos' ha hb

/-- Spivak's general definition of `α · β`:
`0` if `α = 0` or `β = 0`; `|α| · |β|` if `α, β` have the same sign; `-(|α| · |β|)`
if they have opposite signs (where `|α| · |β|` is the product of positive numbers). -/
theorem mul_def (α β : Cut) :
    ((α = 0 ∨ β = 0) → α * β = 0) ∧
    ((0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0) → α * β = mulNN (cabs α) (cabs β)) ∧
    ((0 < α ∧ β < 0) ∨ (α < 0 ∧ 0 < β) → α * β = -mulNN (cabs α) (cabs β)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    · exact zero_mul β
    · exact mul_zero α
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [mul_nn ha.le hb.le, cabs_of_nonneg ha.le, cabs_of_nonneg hb.le]
    · rw [mul_pp ha.le hb.le, cabs_of_nonpos ha.le, cabs_of_nonpos hb.le]
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [mul_np ha.le hb.le, cabs_of_nonneg ha.le, cabs_of_nonpos hb.le]
    · rw [mul_pn ha.le hb.le, cabs_of_nonpos ha.le, cabs_of_nonneg hb.le]

/-- Spivak's definition of `α⁻¹` for `α < 0`: `α⁻¹ = -(|α|)⁻¹`. -/
theorem inv_def {α : Cut} (h : α < 0) : α⁻¹ = -(cabs α)⁻¹ := by
  rw [inv_of_neg h, cabs_of_nonpos h.le, inv_of_pos (neg_pos.mpr h)]

/-- The set `P = {α ∈ R : α > 0}` of positive real numbers. -/
def P (α : Cut) : Prop := 0 < α

/-- `R` with `P` satisfies P1–P12 (in the form of Chapter 28's `OrderedFieldP`). -/
theorem orderedFieldP : Chapter28.OrderedFieldP Cut P where
  trichotomy := trichotomy
  add_mem _ _ := add_pos
  mul_mem _ _ := mul_pos'

theorem spivakOrderedField : Chapter28.SpivakOrderedField (· + ·) (· * ·) (0 : Cut) 1 P :=
  Chapter28.ofOrderedField Cut

theorem pge_iff (a b : Cut) : Chapter28.PGe P a b ↔ b ≤ a := by
  unfold Chapter28.PGe Chapter28.PGt P; rw [sub_pos]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h ▸ le_rfl
  · intro h; rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h.symm

theorem ple_iff (a b : Cut) : Chapter28.PLe P a b ↔ a ≤ b := by
  unfold Chapter28.PLe Chapter28.PLt Chapter28.PGt P; rw [sub_pos]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h ▸ le_rfl
  · intro h; rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **P13**: `R` is complete, in the sense of Chapter 28. -/
theorem isComplete : Chapter28.IsCompleteP P := by
  rintro A hne ⟨M, hM⟩
  obtain ⟨β, hβ1, hβ2⟩ := exists_lub A hne ⟨M, fun a ha => (pge_iff _ _).mp (hM a ha)⟩
  exact ⟨β, fun a ha => (pge_iff _ _).mpr (hβ1 ha),
    fun y hy => (ple_iff _ _).mpr (hβ2 fun a ha => (pge_iff _ _).mp (hy a ha))⟩

/-- **The big Theorem of the chapter: there is a complete ordered field.** -/
theorem complete_ordered_field_exists :
    ∃ (F : Type) (_ : Field F) (P : F → Prop),
      Chapter28.OrderedFieldP F P ∧ Chapter28.IsCompleteP P :=
  ⟨Cut, field, P, orderedFieldP, isComplete⟩

theorem complete_ordered_field_exists' :
    Chapter28.SpivakOrderedField (· + ·) (· * ·) (0 : Cut) 1 P ∧ Chapter28.IsCompleteP P :=
  ⟨spivakOrderedField, isComplete⟩

/-! ## The rational numbers inside `R` -/

theorem ofRat_zero : ofRat 0 = 0 := rfl
theorem ofRat_one : ofRat 1 = 1 := rfl

theorem ofRat_add (r s : ℚ) : ofRat (r + s) = ofRat r + ofRat s := by
  ext x; rw [add_def, mem_ofRat]
  constructor
  · intro h
    refine ⟨r - (r + s - x) / 2, by rw [mem_ofRat]; linarith, s - (r + s - x) / 2,
      by rw [mem_ofRat]; linarith, by ring⟩
  · rintro ⟨y, hy, z, hz, rfl⟩; rw [mem_ofRat] at hy hz; linarith

theorem ofRat_neg (r : ℚ) : ofRat (-r) = -ofRat r := by
  ext x; rw [mem_neg_iff, mem_ofRat]
  constructor
  · intro h; exact ⟨r, by simp, by linarith⟩
  · rintro ⟨y, hy, hyx⟩; rw [mem_ofRat, not_lt] at hy; linarith

theorem ofRat_nonneg {r : ℚ} (h : 0 ≤ r) : 0 ≤ ofRat r := ofRat_le_ofRat.mpr h

theorem mulNN_ofRat {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    mulNN (ofRat r) (ofRat s) = ofRat (r * s) := by
  ext z; rw [mem_mulNN, mem_ofRat]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [mem_ofRat] at hx hy
    have := mul_le_mul (max_le hx.le hr) (max_le hy.le hs) (le_max_right _ _) hr
    linarith
  · intro h
    obtain ⟨v, hv, hz⟩ := approx hr h
    obtain ⟨u, hu, hz'⟩ := approx (le_max_right v 0) (show z < max v 0 * r by linarith [mul_comm r (max v 0)])
    exact ⟨u, hu, v, hv, by linarith [mul_comm (max v 0) (max u 0)]⟩

theorem ofRat_mul (r s : ℚ) : ofRat (r * s) = ofRat r * ofRat s := by
  have key : ∀ r s : ℚ, 0 ≤ r → 0 ≤ s → ofRat (r * s) = ofRat r * ofRat s := fun r s hr hs => by
    rw [mul_nn (ofRat_nonneg hr) (ofRat_nonneg hs), mulNN_ofRat hr hs]
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
  · exact key r s hr hs
  · have := key r (-s) hr (by linarith)
    rw [mul_neg, ofRat_neg, ofRat_neg, mul_neg'] at this
    exact neg_injective this
  · have := key (-r) s (by linarith) hs
    rw [neg_mul, ofRat_neg, ofRat_neg, neg_mul'] at this
    exact neg_injective this
  · have := key (-r) (-s) (by linarith) (by linarith)
    rwa [neg_mul_neg, ofRat_neg, ofRat_neg, neg_mul', mul_neg', neg_neg] at this

/-- The map `r ↦ {y : y < r}` is a ring homomorphism `Q → R`. -/
def ofRatHom : ℚ →+* Cut where
  toFun := ofRat
  map_one' := rfl
  map_mul' := ofRat_mul
  map_zero' := rfl
  map_add' := ofRat_add

theorem ofRat_inv (r : ℚ) : ofRat r⁻¹ = (ofRat r)⁻¹ := map_inv₀ ofRatHom r

theorem ofRat_sub (r s : ℚ) : ofRat (r - s) = ofRat r - ofRat s := map_sub ofRatHom r s

theorem ofRat_div (r s : ℚ) : ofRat (r / s) = ofRat r / ofRat s := map_div₀ ofRatHom r s

/-- There are rational numbers with square between any `z < 2` and `2` (only rational
arithmetic and the Archimedean property are used). -/
theorem exists_sq_btwn {z : ℚ} (hz : z < 2) : ∃ x : ℚ, 0 ≤ x ∧ z < x ^ 2 ∧ x ^ 2 < 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / (2 - z))
  have hn0 : (0 : ℚ) < n := lt_trans (div_pos (by norm_num) (by linarith)) hn
  have hn' : 4 < (n : ℚ) * (2 - z) := by rwa [div_lt_iff₀ (by linarith)] at hn
  have hex : ∃ k : ℕ, 2 * (n : ℚ) ^ 2 ≤ (k : ℚ) ^ 2 := ⟨2 * n, by push_cast; nlinarith⟩
  classical
  have hk : 2 * (n : ℚ) ^ 2 ≤ (Nat.find hex : ℚ) ^ 2 := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hk; push_cast at hk; nlinarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hj' : ¬ 2 * (n : ℚ) ^ 2 ≤ (j : ℚ) ^ 2 := Nat.find_min hex (by omega)
  have hk2 : Nat.find hex ≤ 2 * n := Nat.find_min' hex (by push_cast; nlinarith)
  rw [hj] at hk hk2
  push_cast at hk
  have hj2 : (j : ℚ) + 1 ≤ 2 * n := by exact_mod_cast hk2
  push_neg at hj'
  refine ⟨j / n, by positivity, ?_, ?_⟩
  · rw [div_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith

/-- `sqrt2` really is a square root of `2`. -/
theorem sqrt2_pos : 0 < sqrt2 := zero_lt_iff.mpr (Or.inr (by norm_num))

theorem sqrt2_mul_self : sqrt2 * sqrt2 = ofRat 2 := by
  rw [mul_nn sqrt2_pos.le sqrt2_pos.le]
  ext z; rw [mem_mulNN, mem_ofRat]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [mem_sqrt2] at hx hy
    have hx' : max x 0 ^ 2 < 2 := by
      rcases le_total x 0 with h0 | h0
      · rw [max_eq_right h0]; norm_num
      · rw [max_eq_left h0]; rcases hx with hx | hx
        · linarith
        · exact hx
    have hy' : max y 0 ^ 2 < 2 := by
      rcases le_total y 0 with h0 | h0
      · rw [max_eq_right h0]; norm_num
      · rw [max_eq_left h0]; rcases hy with hy | hy
        · linarith
        · exact hy
    have h1 := le_max_right x 0
    have h2 := le_max_right y 0
    have h4 : (max x 0 * max y 0) ^ 2 < 4 := by
      rw [mul_pow]
      have := mul_le_mul hx'.le hy'.le (sq_nonneg _) (by norm_num)
      have h5 : max x 0 ^ 2 * max y 0 ^ 2 ≤ 2 * max y 0 ^ 2 :=
        mul_le_mul_of_nonneg_right hx'.le (sq_nonneg _)
      nlinarith
    have h3 : max x 0 * max y 0 < 2 := by
      nlinarith [mul_nonneg h1 h2]
    linarith
  · intro hz
    obtain ⟨x, hx0, h1, h2⟩ := exists_sq_btwn hz
    exact ⟨x, Or.inr h2, x, Or.inr h2, by rw [max_eq_left hx0]; nlinarith⟩

/-- An "unofficial comment" (Problem 8-17): regarding the real numbers as known (Mathlib's
`ℝ`), every real number in the sense of this chapter is the set of rationals less than
some real number. -/
theorem cut_eq_lt_real (α : Cut) : ∃ r : ℝ, ∀ x : ℚ, x ∈ α ↔ (x : ℝ) < r := by
  let S : Set ℝ := (fun x : ℚ => (x : ℝ)) '' α.carrier
  obtain ⟨b, hb⟩ := exists_not_mem α
  obtain ⟨a, ha⟩ := exists_mem α
  have hbdd : BddAbove S := ⟨b, by
    rintro _ ⟨x, hx, rfl⟩; show (x : ℝ) ≤ b; exact_mod_cast (lt_of_mem_of_not_mem hx hb).le⟩
  have hne : S.Nonempty := ⟨a, a, ha, rfl⟩
  refine ⟨sSup S, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := no_max hx
    exact lt_of_lt_of_le (by exact_mod_cast hxy : (x : ℝ) < y)
      (le_csSup hbdd (show (y : ℝ) ∈ S from ⟨y, hy, rfl⟩))
  · by_contra h
    have : sSup S ≤ x := csSup_le hne (by
      rintro _ ⟨y, hy, rfl⟩; show (y : ℝ) ≤ x; exact_mod_cast (lt_of_mem_of_not_mem hy h).le)
    linarith


end Cut
end Chapter29
end Spivak

end
