/-
# Spivak, *Calculus*, Chapter 28: Fields

The first chapter of Part V ("Epilogue").  Spivak isolates the abstract
notions behind properties P1–P13:

* a **field** is a set with two binary operations satisfying conditions
  (1)–(7) (= P1–P9);
* an **ordered field** is a field together with a set `P` of "positive"
  elements satisfying (8)–(10) (= P10–P12);
* a **complete ordered field** is an ordered field in which every nonempty set
  bounded above has a least upper bound (= P13).

## How the definitions are formalized

Spivak's conditions quantify over the operations themselves and say "there is
some element `0`"/"`1`" and "there is some element `b`" (no negation or
inverse *function* is part of the data).  We therefore define the predicates
`SpivakSkewField add mul zero one` (conditions (1)–(5),(7)) and
`SpivakField add mul zero one` (adding (6)) on *arbitrary* operations, with the
negatives and inverses only asserted to exist.  (The names `0`, `1` are
justified by `SpivakField.zero_unique` / `one_unique`.)  Then:

* `ofField` : every Mathlib `Field` satisfies Spivak's conditions;
* `SpivakField.toField` : conversely any `SpivakField` structure yields a Mathlib
  `Field` whose `+`, `*`, `0`, `1` are *definitionally* Spivak's operations.

So Mathlib's `Field` class is exactly Spivak's notion, and for an ordered
field:

* `SpivakOrderedField add mul zero one P` adds (8)–(10);
* `ofOrderedField` : a Mathlib linearly ordered field
  (`[Field F] [LinearOrder F] [IsStrictOrderedRing F]`, the setting of
  `Chapter01`) is an ordered field with `P = {a | 0 < a}`;
* `OrderedFieldP.toLinearOrder`, `OrderedFieldP.isStrictOrderedRing`,
  `OrderedFieldP.lt_iff` : conversely a positive set `P` on a field defines a
  linear order `a < b ↔ b - a ∈ P` making it a Mathlib linearly ordered field.
  `SpivakOrderedField.one_add_one_ne_zero` illustrates that every result of
  `Chapter01` (stated over an arbitrary linearly ordered field) therefore
  applies to every Spivak ordered field.

## The examples and claims of the text

* `Q`, `R`, `C` are fields (`rat_field`, `real_field`, `complex_field`); `Q` and `R` are
  ordered fields.
* `F1 = {a + b√2 : a, b ∈ Q}`: closure (`F1_add`, `F1_mul`, `F1_inv` with Spivak's
  formula `inv_formula`, using `sqrt2_combo_eq_zero`), `F1_field`, `F1_ordered`.
* `F2` (two elements, tables): `F2_field`, `F2_one_add_one`, `F2_not_ordered`.
* `F3 = {(a,a)}`: `F3_field`, `F3_ordered` (the "description of `P` left to you").
* Consequences of P1–P9 hold in every field (`SpivakField.mul_zero`,
  `SpivakField.mul_eq_zero`, `SpivakField.neg_mul_neg`, …), but `a ⊖ b = b ⊖ a → a = b`
  fails in `F2` (`F2_sub_comm_counterexample`), whereas it holds in every ordered field
  (`ordered_sub_comm`); `1 + 1 ≠ 0` in `C` from its explicit description
  (`complex_one_add_one_ne_zero`).
* `C` cannot be made into an ordered field (`complex_not_ordered`), and in any
  ordered field squares of nonzero elements, in particular `1`, are positive
  (`OrderedFieldP.mul_self_mem`, `OrderedFieldP.one_mem`).
* Order notation `≻, ≺, ≼, ≽`, upper bounds, least upper bounds, complete ordered
  fields (`PGt`, …, `IsCompleteP`); these agree with the induced order
  (`OrderedFieldP.ple_iff`), and `R` is a complete ordered field (`real_complete`).
* The Archimedean assumption on `Q` (`rat_archimedean`), and the fact that it does
  not follow from the ordered-field axioms (`archimedean_not_consequence`, using the
  hyperreals `ℝ*` from Mathlib as the non-Archimedean ordered field in place of
  Spivak's reference [17]).
-/
import SpivakCalculus.Chapter01
import SpivakCalculus.Chapter08

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option warn.classDefReducibility false

namespace Spivak
namespace Chapter28

/-! ## Fields -/

/-- Spivak's conditions (1)–(5) and (7) for operations `add` (`⊕`) and `mul` (`⊙`)
with distinguished elements `zero`, `one`: everything in the definition of a field
except commutativity of multiplication (6).  (Problem 11 calls this a *skew field*.) -/
structure SpivakSkewField {F : Type*} (add mul : F → F → F) (zero one : F) : Prop where
  /-- (1) -/
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  /-- (2)(i) -/
  add_zero : ∀ a, add a zero = a
  /-- (2)(ii) -/
  exists_neg : ∀ a, ∃ b, add a b = zero
  /-- (3) -/
  add_comm : ∀ a b, add a b = add b a
  /-- (4) -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- (5): `1 ≠ 0` -/
  one_ne_zero : one ≠ zero
  /-- (5)(i) -/
  mul_one : ∀ a, mul a one = a
  /-- (5)(ii) -/
  exists_inv : ∀ a, a ≠ zero → ∃ b, mul a b = one
  /-- (7) -/
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Spivak's definition of a **field**: conditions (1)–(7). -/
structure SpivakField {F : Type*} (add mul : F → F → F) (zero one : F) : Prop
    extends SpivakSkewField add mul zero one where
  /-- (6) -/
  mul_comm : ∀ a b, mul a b = mul b a

namespace SpivakField
variable {F : Type*} {add mul : F → F → F} {zero one : F}

theorem zero_add (h : SpivakField add mul zero one) (a : F) : add zero a = a := by
  rw [h.add_comm]; exact h.add_zero a

/-- The element `0` of condition (2) is unique, so naming it is legitimate. -/
theorem zero_unique (h : SpivakField add mul zero one) {z : F} (hz : ∀ a, add a z = a) :
    z = zero := (h.zero_add z).symm.trans (hz zero)

/-- Cancellation for `⊕` (derived from (1)–(3)). -/
theorem add_left_cancel (h : SpivakField add mul zero one) {a b c : F}
    (e : add a b = add a c) : b = c := by
  obtain ⟨n, hn⟩ := h.exists_neg a
  have : add n (add a b) = add n (add a c) := by rw [e]
  rwa [← h.add_assoc, ← h.add_assoc, h.add_comm n a, hn, h.zero_add, h.zero_add] at this

/-- `a ⊙ 0 = 0` in any field (the Chapter 1 argument, from P1–P9 only). -/
theorem mul_zero (h : SpivakField add mul zero one) (a : F) : mul a zero = zero := by
  have e : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← h.left_distrib, h.add_zero, h.add_zero]
  exact h.add_left_cancel e

/-- The element `1` of condition (5) is unique. -/
theorem one_unique (h : SpivakField add mul zero one) {o : F} (ho : ∀ a, mul a o = a) :
    o = one := by
  rw [← h.mul_one o, h.mul_comm]; exact ho one

/-- The negative of `a` is unique. -/
theorem neg_unique (h : SpivakField add mul zero one) {a b c : F} (hb : add a b = zero)
    (hc : add a c = zero) : b = c := h.add_left_cancel (hb.trans hc.symm)

/-- **From Spivak's axioms to Mathlib's `Field`.**  The negation and inversion are
chosen using (2)(ii) and (5)(ii); `+ * 0 1` are definitionally `add mul zero one`. -/
noncomputable def toField (h : SpivakField add mul zero one) : Field F := by
  classical
  letI : Zero F := ⟨zero⟩
  letI : One F := ⟨one⟩
  letI : Add F := ⟨add⟩
  letI : Mul F := ⟨mul⟩
  letI : Neg F := ⟨fun a => Classical.choose (h.exists_neg a)⟩
  letI : Inv F := ⟨fun a => if ha : a = zero then zero else Classical.choose (h.exists_inv a ha)⟩
  exact
  { nsmul := nsmulRec, zsmul := zsmulRec, npow := npowRec,
    add_assoc := h.add_assoc
    zero_add := h.zero_add
    add_zero := h.add_zero
    add_comm := h.add_comm
    neg_add_cancel := fun a => by
      show add (Classical.choose (h.exists_neg a)) a = zero
      rw [h.add_comm]; exact Classical.choose_spec (h.exists_neg a)
    mul_assoc := h.mul_assoc
    one_mul := fun a => by show mul one a = a; rw [h.mul_comm]; exact h.mul_one a
    mul_one := h.mul_one
    mul_comm := h.mul_comm
    left_distrib := h.left_distrib
    right_distrib := fun a b c => by
      show mul (add a b) c = add (mul a c) (mul b c)
      rw [h.mul_comm, h.left_distrib, h.mul_comm c, h.mul_comm c]
    zero_mul := fun a => by show mul zero a = zero; rw [h.mul_comm]; exact h.mul_zero a
    mul_zero := h.mul_zero
    exists_pair_ne := ⟨one, zero, h.one_ne_zero⟩
    mul_inv_cancel := fun a ha => by
      show mul a (if ha : a = zero then zero else Classical.choose (h.exists_inv a ha)) = one
      rw [dif_neg (show ¬ a = zero from ha)]; exact Classical.choose_spec (h.exists_inv a ha)
    inv_zero := by show (if ha : zero = zero then zero else _) = zero; rw [dif_pos rfl]
    nnqsmul := _
    qsmul := _ }

/-- The operations of `h.toField` are Spivak's operations. -/
theorem toField_ops (h : SpivakField add mul zero one) :
    letI := h.toField
    (∀ a b : F, a + b = add a b) ∧ (∀ a b : F, a * b = mul a b) ∧ (0 : F) = zero ∧
      (1 : F) = one :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- A consequence of P1–P9 valid in every field: `a ⊙ b = 0` implies `a = 0` or
`b = 0` (Chapter 1's argument, via `toField`). -/
theorem mul_eq_zero (h : SpivakField add mul zero one) {a b : F} (e : mul a b = zero) :
    a = zero ∨ b = zero := by
  letI := h.toField
  exact _root_.mul_eq_zero.mp e

/-- Another consequence of P1–P9: `(⊖a) ⊙ (⊖b) = a ⊙ b`, where `a'`, `b'` are the
negatives of `a`, `b`. -/
theorem neg_mul_neg (h : SpivakField add mul zero one) {a b a' b' : F}
    (ha : add a a' = zero) (hb : add b b' = zero) : mul a' b' = mul a b := by
  letI := h.toField
  have e1 : a' = -a := by
    have : a + a' = 0 := ha
    exact (neg_eq_of_add_eq_zero_right this).symm
  have e2 : b' = -b := by
    have : b + b' = 0 := hb
    exact (neg_eq_of_add_eq_zero_right this).symm
  show a' * b' = a * b
  rw [e1, e2, _root_.neg_mul_neg]

end SpivakField

/-- Every Mathlib `Field` satisfies Spivak's conditions (1)–(7). -/
theorem ofField (F : Type*) [Field F] : SpivakField (· + ·) (· * ·) (0 : F) 1 :=
  { add_assoc := add_assoc, add_zero := add_zero, exists_neg := fun a => ⟨-a, add_neg_cancel a⟩,
    add_comm := add_comm, mul_assoc := mul_assoc, one_ne_zero := one_ne_zero,
    mul_one := mul_one, exists_inv := fun a ha => ⟨a⁻¹, mul_inv_cancel₀ ha⟩,
    left_distrib := mul_add, mul_comm := mul_comm }

/-- `Q` is a field. -/
theorem rat_field : SpivakField (· + ·) (· * ·) (0 : ℚ) 1 := ofField ℚ
/-- `R` is a field. -/
theorem real_field : SpivakField (· + ·) (· * ·) (0 : ℝ) 1 := ofField ℝ
/-- `C` is a field. -/
theorem complex_field : SpivakField (· + ·) (· * ·) (0 : ℂ) 1 := ofField ℂ

/-! ## The field `F1 = {a + b√2 : a, b ∈ Q}` -/

/-- A general principle used for `F1`: a subset of a field containing `0`, `1` and
closed under `+`, `·`, negatives and inverses is a field with the restricted
operations (conditions (1), (3), (4), (6), (7) are inherited). -/
theorem subset_field {K : Type*} [Field K] (S : Set K) (h0 : (0 : K) ∈ S) (h1 : (1 : K) ∈ S)
    (hadd : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S) (hmul : ∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S)
    (hneg : ∀ {x}, x ∈ S → -x ∈ S) (hinv : ∀ {x}, x ∈ S → x ≠ 0 → x⁻¹ ∈ S) :
    SpivakField (fun x y : S => (⟨x.1 + y.1, hadd x.2 y.2⟩ : S))
      (fun x y : S => (⟨x.1 * y.1, hmul x.2 y.2⟩ : S)) ⟨0, h0⟩ ⟨1, h1⟩ where
  add_assoc a b c := Subtype.ext (add_assoc _ _ _)
  add_zero a := Subtype.ext (add_zero _)
  exists_neg a := ⟨⟨-a.1, hneg a.2⟩, Subtype.ext (add_neg_cancel _)⟩
  add_comm a b := Subtype.ext (add_comm _ _)
  mul_assoc a b c := Subtype.ext (mul_assoc _ _ _)
  one_ne_zero := fun e => one_ne_zero (congrArg Subtype.val e)
  mul_one a := Subtype.ext (mul_one _)
  exists_inv a ha := by
    have : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
    exact ⟨⟨a.1⁻¹, hinv a.2 this⟩, Subtype.ext (mul_inv_cancel₀ this)⟩
  left_distrib a b c := Subtype.ext (mul_add _ _ _)
  mul_comm a b := Subtype.ext (mul_comm _ _)

/-- The set `F1` of real numbers `a + b√2` with `a, b` rational. -/
def F1set : Set ℝ := {x | ∃ a b : ℚ, x = a + b * Real.sqrt 2}

theorem F1_zero : (0 : ℝ) ∈ F1set := ⟨0, 0, by simp⟩
theorem F1_one : (1 : ℝ) ∈ F1set := ⟨1, 0, by simp⟩

/-- `(a + b√2) + (c + d√2) = (a + c) + (b + d)√2`. -/
theorem F1_add_formula (a b c d : ℝ) :
    (a + b * Real.sqrt 2) + (c + d * Real.sqrt 2) = (a + c) + (b + d) * Real.sqrt 2 := by ring

/-- `(a + b√2)(c + d√2) = (ac + 2bd) + (bc + ad)√2`. -/
theorem F1_mul_formula (a b c d : ℝ) :
    (a + b * Real.sqrt 2) * (c + d * Real.sqrt 2) =
      (a * c + 2 * b * d) + (b * c + a * d) * Real.sqrt 2 := by
  have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (b * d) * this

theorem F1_add {x y : ℝ} (hx : x ∈ F1set) (hy : y ∈ F1set) : x + y ∈ F1set := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a + c, b + d, by rw [F1_add_formula]; push_cast; ring⟩

theorem F1_mul {x y : ℝ} (hx : x ∈ F1set) (hy : y ∈ F1set) : x * y ∈ F1set := by
  obtain ⟨a, b, rfl⟩ := hx; obtain ⟨c, d, rfl⟩ := hy
  exact ⟨a * c + 2 * b * d, b * c + a * d, by rw [F1_mul_formula]; push_cast; ring⟩

/-- Condition (2): `β = (-a) + (-b)√2` is the negative of `α = a + b√2`. -/
theorem F1_neg {x : ℝ} (hx : x ∈ F1set) : -x ∈ F1set := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨-a, -b, by push_cast; ring⟩

/-- Since `√2` is irrational, `a - b√2 = 0` (with `a, b` rational) forces `a = b = 0`. -/
theorem sqrt2_combo_eq_zero {a b : ℚ} (h : (a : ℝ) - b * Real.sqrt 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply irrational_sqrt_two.ne_rat (a / b)
    push_cast
    field_simp
    linarith

/-- Spivak's formula
`1/(a + b√2) = a/(a² - 2b²) + ((-b)/(a² - 2b²))√2` for `a + b√2 ≠ 0`. -/
theorem inv_formula {a b : ℚ} (h : (a : ℝ) + b * Real.sqrt 2 ≠ 0) :
    (a ^ 2 - 2 * b ^ 2 ≠ 0) ∧
    1 / ((a : ℝ) + b * Real.sqrt 2) =
      ((a / (a ^ 2 - 2 * b ^ 2) : ℚ) : ℝ) + ((-b / (a ^ 2 - 2 * b ^ 2) : ℚ) : ℝ) * Real.sqrt 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hm : (a : ℝ) - b * Real.sqrt 2 ≠ 0 := by
    intro e
    obtain ⟨rfl, rfl⟩ := sqrt2_combo_eq_zero e
    exact h (by simp)
  have hq' : ((a : ℝ) ^ 2 - 2 * b ^ 2) ≠ 0 := by
    have : ((a : ℝ) ^ 2 - 2 * b ^ 2) = (a - b * Real.sqrt 2) * (a + b * Real.sqrt 2) := by
      linear_combination (b ^ 2) * hs
    rw [this]; exact mul_ne_zero hm h
  have hq : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro e; apply hq'; exact_mod_cast e
  refine ⟨hq, ?_⟩
  push_cast
  rw [eq_comm]
  apply eq_one_div_of_mul_eq_one_right
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hi : ((a : ℝ) ^ 2 - 2 * b ^ 2) * ((a : ℝ) ^ 2 - 2 * b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hq'
  linear_combination hi + (-(b : ℝ) ^ 2 * ((a : ℝ) ^ 2 - 2 * b ^ 2)⁻¹) * hs

theorem F1_inv {x : ℝ} (hx : x ∈ F1set) (h0 : x ≠ 0) : x⁻¹ ∈ F1set := by
  obtain ⟨a, b, rfl⟩ := hx
  exact ⟨_, _, by rw [← one_div]; exact (inv_formula h0).2⟩

/-- The type of elements of `F1`. -/
abbrev F1 := ↥F1set

/-- `F1`, with the usual `+` and `·`, is a field. -/
theorem F1_field : SpivakField (fun x y : F1 => (⟨x.1 + y.1, F1_add x.2 y.2⟩ : F1))
    (fun x y : F1 => (⟨x.1 * y.1, F1_mul x.2 y.2⟩ : F1)) ⟨0, F1_zero⟩ ⟨1, F1_one⟩ :=
  subset_field F1set F1_zero F1_one F1_add F1_mul F1_neg F1_inv

/-! ## The two-element field `F2` -/

/-- The field `F2` with two elements `0`, `1`. -/
inductive F2 : Type
  | zero : F2
  | one : F2
  deriving DecidableEq

namespace F2

instance : Fintype F2 := Fintype.ofList [zero, one] (by intro x; cases x <;> simp)

/-- The `⊕` table of `F2`. -/
def add : F2 → F2 → F2
  | zero, zero => zero
  | zero, one => one
  | one, zero => one
  | one, one => zero

/-- The `⊙` table of `F2`. -/
def mul : F2 → F2 → F2
  | one, one => one
  | _, _ => zero

end F2

/-- `F2` is a field: every condition is a finite case-by-case check. -/
theorem F2_field : SpivakField F2.add F2.mul F2.zero F2.one where
  add_assoc := by decide
  add_zero := by decide
  exists_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_ne_zero := by decide
  mul_one := by decide
  exists_inv := by decide
  left_distrib := by decide
  mul_comm := by decide

/-- In `F2`, `1 ⊕ 1 = 0`, i.e. `1 = ⊖1`. -/
theorem F2_one_add_one : F2.add F2.one F2.one = F2.zero := rfl

/-- In `F2`, `a ⊖ b = b ⊖ a` does not imply `a = b`: with `a = 0`, `b = 1`, for any
choice of negatives `a'`, `b'` we get `a ⊕ b' = b ⊕ a'`, although `a ≠ b`.  (Contrast
`Chapter01.eq_of_sub_comm`, valid in every ordered field.) -/
theorem F2_sub_comm_counterexample :
    ∃ a b : F2, (∀ a' b', F2.add a a' = F2.zero → F2.add b b' = F2.zero →
      F2.add a b' = F2.add b a') ∧ a ≠ b :=
  ⟨F2.zero, F2.one, by decide, by decide⟩

/-! ## The field `F3 = {(a, a) : a ∈ R}` -/

/-- The set of pairs `(a, a)`. -/
def F3set : Set (ℝ × ℝ) := {p | p.1 = p.2}

/-- The type of elements of `F3`. -/
abbrev F3 := ↥F3set

/-- `(a, a) ⊕ (b, b) = (a + b, a + b)`. -/
def F3.add (x y : F3) : F3 := ⟨(x.1.1 + y.1.1, x.1.2 + y.1.2), by
  show x.1.1 + y.1.1 = x.1.2 + y.1.2; rw [x.2, y.2]⟩

/-- `(a, a) ⊙ (b, b) = (a · b, a · b)`. -/
def F3.mul (x y : F3) : F3 := ⟨(x.1.1 * y.1.1, x.1.2 * y.1.2), by
  show x.1.1 * y.1.1 = x.1.2 * y.1.2; rw [x.2, y.2]⟩

/-- The pair `(a, a)`. -/
def F3.mk (a : ℝ) : F3 := ⟨(a, a), rfl⟩

theorem F3.ext' {x y : F3} (h : x.1.1 = y.1.1) : x = y := by
  have hx := x.2; have hy := y.2
  simp only [F3set, Set.mem_setOf_eq] at hx hy
  exact Subtype.ext (Prod.ext h (by rw [← hx, ← hy, h]))

theorem F3.fst_eq_snd (x : F3) : x.1.2 = x.1.1 := x.2.symm

/-- `F3` is a field ("left to you as a simple exercise"). -/
theorem F3_field : SpivakField F3.add F3.mul (F3.mk 0) (F3.mk 1) where
  add_assoc a b c := F3.ext' (add_assoc _ _ _)
  add_zero a := F3.ext' (add_zero _)
  exists_neg a := ⟨F3.mk (-a.1.1), F3.ext' (add_neg_cancel _)⟩
  add_comm a b := F3.ext' (add_comm _ _)
  mul_assoc a b c := F3.ext' (mul_assoc _ _ _)
  one_ne_zero := fun e => one_ne_zero (congrArg (fun x : F3 => x.1.1) e)
  mul_one a := F3.ext' (mul_one _)
  exists_inv a ha := by
    have : a.1.1 ≠ 0 := fun e => ha (F3.ext' e)
    exact ⟨F3.mk (a.1.1)⁻¹, F3.ext' (mul_inv_cancel₀ this)⟩
  left_distrib a b c := F3.ext' (mul_add _ _ _)
  mul_comm a b := F3.ext' (mul_comm _ _)

/-! ## Ordered fields -/

/-- "Exactly one of `p`, `q`, `r` is true." -/
def ExactlyOne (p q r : Prop) : Prop :=
  (p ∧ ¬ q ∧ ¬ r) ∨ (¬ p ∧ q ∧ ¬ r) ∨ (¬ p ∧ ¬ q ∧ r)

/-- Spivak's **ordered field**: a field with a set `P` of positive elements such that
(8) for every `a` exactly one of `a = 0`, `a ∈ P`, `⊖a ∈ P` holds (`⊖a` being the
element `b` with `a ⊕ b = 0`), (9) `P` is closed under `⊕`, (10) `P` is closed
under `⊙`. -/
structure SpivakOrderedField {F : Type*} (add mul : F → F → F) (zero one : F) (P : F → Prop) :
    Prop extends SpivakField add mul zero one where
  /-- (8) -/
  trichotomy : ∀ a, ExactlyOne (a = zero) (P a) (∃ b, add a b = zero ∧ P b)
  /-- (9) -/
  add_mem : ∀ a b, P a → P b → P (add a b)
  /-- (10) -/
  mul_mem : ∀ a b, P a → P b → P (mul a b)

/-- Conditions (8)–(10) for a positive set `P` in a Mathlib field (where `⊖a = -a`). -/
structure OrderedFieldP (F : Type*) [Field F] (P : F → Prop) : Prop where
  trichotomy : ∀ a, ExactlyOne (a = 0) (P a) (P (-a))
  add_mem : ∀ a b, P a → P b → P (a + b)
  mul_mem : ∀ a b, P a → P b → P (a * b)

/-- For a Mathlib field, Spivak's ordered-field conditions are `OrderedFieldP`. -/
theorem spivakOrderedField_iff {F : Type*} [Field F] (P : F → Prop) :
    SpivakOrderedField (· + ·) (· * ·) (0 : F) 1 P ↔ OrderedFieldP F P := by
  have key : ∀ a : F, (∃ b, a + b = 0 ∧ P b) ↔ P (-a) := fun a =>
    ⟨fun ⟨b, hb, hp⟩ => by rwa [← neg_eq_of_add_eq_zero_right hb] at hp,
     fun hp => ⟨-a, add_neg_cancel a, hp⟩⟩
  constructor
  · intro h
    exact ⟨fun a => by simpa only [ExactlyOne, key] using h.trichotomy a, h.add_mem, h.mul_mem⟩
  · intro h
    exact { ofField F with
      trichotomy := fun a => by simpa only [ExactlyOne, key] using h.trichotomy a
      add_mem := h.add_mem, mul_mem := h.mul_mem }

/-- A Mathlib linearly ordered field (the setting of `Chapter01`) is an ordered field
in Spivak's sense, with `P = {a | 0 < a}`. -/
theorem ofOrderedField (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    SpivakOrderedField (· + ·) (· * ·) (0 : F) 1 (fun a => 0 < a) := by
  rw [spivakOrderedField_iff]
  refine ⟨fun a => ?_, fun a b => add_pos, fun a b => mul_pos⟩
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h.ne, not_lt.mpr h.le, neg_pos.mpr h⟩)
  · subst h; exact Or.inl ⟨rfl, lt_irrefl _, by simp⟩
  · exact Or.inr (Or.inl ⟨h.ne', h, by simpa using h.le⟩)

/-- `Q` is an ordered field. -/
theorem rat_ordered : SpivakOrderedField (· + ·) (· * ·) (0 : ℚ) 1 (fun a => 0 < a) :=
  ofOrderedField ℚ
/-- `R` is an ordered field. -/
theorem real_ordered : SpivakOrderedField (· + ·) (· * ·) (0 : ℝ) 1 (fun a => 0 < a) :=
  ofOrderedField ℝ

namespace OrderedFieldP
variable {F : Type*} [Field F] {P : F → Prop}

theorem not_mem_zero (h : OrderedFieldP F P) : ¬ P 0 := by
  rcases h.trichotomy 0 with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · exact h2
  · exact absurd rfl h1
  · exact absurd rfl h1

theorem not_both (h : OrderedFieldP F P) (a : F) : ¬ (P a ∧ P (-a)) := by
  rintro ⟨h1, h2⟩
  rcases h.trichotomy a with ⟨_, h3, _⟩ | ⟨_, _, h3⟩ | ⟨_, h3, _⟩
  · exact h3 h1
  · exact h3 h2
  · exact h3 h1

theorem mem_or_neg_mem (h : OrderedFieldP F P) {a : F} (ha : a ≠ 0) : P a ∨ P (-a) := by
  rcases h.trichotomy a with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
  · exact absurd h1 ha
  · exact Or.inl h2
  · exact Or.inr h3

/-- In any ordered field, `a ⊙ a ∈ P` for `a ≠ 0`. -/
theorem mul_self_mem (h : OrderedFieldP F P) {a : F} (ha : a ≠ 0) : P (a * a) := by
  rcases h.mem_or_neg_mem ha with h1 | h1
  · exact h.mul_mem _ _ h1 h1
  · simpa using h.mul_mem _ _ h1 h1

/-- In any ordered field, `1 ∈ P`. -/
theorem one_mem (h : OrderedFieldP F P) : P 1 := by simpa using h.mul_self_mem one_ne_zero

/-- **The order defined by `P`**: `a ≤ b` iff `a = b` or `b ⊖ a ∈ P`. -/
noncomputable def toLinearOrder (h : OrderedFieldP F P) : LinearOrder F where
  le a b := a = b ∨ P (b - a)
  le_refl a := Or.inl rfl
  le_trans a b c := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · right; have := h.add_mem _ _ h2 h1; rwa [sub_add_sub_cancel] at this
  le_antisymm a b := by
    rintro (rfl | h1) (h2 | h2)
    · rfl
    · rfl
    · exact h2.symm
    · exact absurd ⟨h1, by rwa [neg_sub]⟩ (h.not_both (b - a))
  le_total a b := by
    by_cases e : a = b
    · exact Or.inl (Or.inl e)
    · rcases h.mem_or_neg_mem (sub_ne_zero.mpr (Ne.symm e)) with h1 | h1
      · exact Or.inl (Or.inr h1)
      · right; right; rwa [neg_sub] at h1
  toDecidableLE := Classical.decRel _

theorem le_iff (h : OrderedFieldP F P) (a b : F) :
    (h.toLinearOrder.le a b) ↔ (a = b ∨ P (b - a)) := Iff.rfl

/-- In the induced order, `a < b ↔ b ⊖ a ∈ P`. -/
theorem lt_iff (h : OrderedFieldP F P) (a b : F) : h.toLinearOrder.lt a b ↔ P (b - a) := by
  letI := h.toLinearOrder
  show a ≤ b ∧ ¬ b ≤ a ↔ _
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (Or.inl h1.symm) h2
    · exact h1
  · intro h1
    refine ⟨Or.inr h1, ?_⟩
    rintro (e | h2)
    · subst e; simp only [sub_self] at h1; exact h.not_mem_zero h1
    · exact h.not_both (b - a) ⟨h1, by rwa [neg_sub]⟩

/-- **The induced order makes `F` a Mathlib linearly ordered field.** -/
theorem isStrictOrderedRing (h : OrderedFieldP F P) :
    @IsStrictOrderedRing F _ h.toLinearOrder.toPartialOrder := by
  letI := h.toLinearOrder
  haveI : IsOrderedAddMonoid F :=
    { add_le_add_left := fun a b hab c => by
        rcases hab with rfl | hab
        · exact Or.inl rfl
        · right; simpa using hab }
  haveI : ZeroLEOneClass F := ⟨Or.inr (by simpa using h.one_mem)⟩
  exact IsStrictOrderedRing.of_mul_pos fun a b ha hb => by
    rw [lt_iff h] at ha hb ⊢; simpa using h.mul_mem _ _ (by simpa using ha) (by simpa using hb)

theorem pos_iff (h : OrderedFieldP F P) (a : F) : h.toLinearOrder.lt 0 a ↔ P a := by
  rw [lt_iff]; simp

end OrderedFieldP

/-- Any Spivak ordered field (with abstract operations) is, via `toField` and
`OrderedFieldP.toLinearOrder`, a Mathlib linearly ordered field whose positive
elements are `P`. -/
theorem SpivakOrderedField.orderedFieldP {F : Type*} {add mul : F → F → F} {zero one : F}
    {P : F → Prop} (h : SpivakOrderedField add mul zero one P) :
    letI := h.toSpivakField.toField
    OrderedFieldP F P := by
  letI := h.toSpivakField.toField
  exact (spivakOrderedField_iff P).mp h

/-- **Chapter 1 applies to every ordered field.**  E.g. `1 ⊕ 1 ≠ 0` in any Spivak
ordered field, obtained directly from `Chapter01.one_add_one_ne_zero`. -/
theorem SpivakOrderedField.one_add_one_ne_zero {F : Type*} {add mul : F → F → F}
    {zero one : F} {P : F → Prop} (h : SpivakOrderedField add mul zero one P) :
    add one one ≠ zero := by
  letI := h.toSpivakField.toField
  have hP := h.orderedFieldP
  letI := hP.toLinearOrder
  haveI := hP.isStrictOrderedRing
  exact Chapter01.one_add_one_ne_zero (F := F)

/-- In every ordered field `a ⊖ b = b ⊖ a` implies `a = b` (`Chapter01.eq_of_sub_comm`
transferred), in contrast with `F2_sub_comm_counterexample`. -/
theorem ordered_sub_comm {F : Type*} [Field F] {P : F → Prop} (h : OrderedFieldP F P)
    {a b : F} (e : a - b = b - a) : a = b := by
  letI := h.toLinearOrder
  haveI := h.isStrictOrderedRing
  exact Chapter01.eq_of_sub_comm e

/-- For `C`, `1 + 1 ≠ 0` follows from the explicit description (real parts). -/
theorem complex_one_add_one_ne_zero : (1 : ℂ) + 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num at this

/-- For `Q` and `R`, `1 + 1 ≠ 0` comes from the order properties (Chapter 1). -/
theorem rat_real_one_add_one_ne_zero : (1 : ℚ) + 1 ≠ 0 ∧ (1 : ℝ) + 1 ≠ 0 :=
  ⟨Chapter01.one_add_one_ne_zero, Chapter01.one_add_one_ne_zero⟩

/-- **`C` cannot be made into an ordered field**: both `1 = 1·1` and `-1 = i·i` would
have to be positive. -/
theorem complex_not_ordered : ¬ ∃ P : ℂ → Prop, SpivakOrderedField (· + ·) (· * ·) (0 : ℂ) 1 P := by
  rintro ⟨P, hP⟩
  rw [spivakOrderedField_iff] at hP
  have h1 := hP.one_mem
  have h2 : P (-1) := by simpa using hP.mul_self_mem Complex.I_ne_zero
  exact hP.not_both 1 ⟨h1, h2⟩

/-- **`F2` cannot be made into an ordered field**: (8) applied to `1 = ⊖1` forces
`1 ∈ P`, and then (9) gives `1 ⊕ 1 = 0 ∈ P`, contradicting (8). -/
theorem F2_not_ordered : ¬ ∃ P : F2 → Prop, SpivakOrderedField F2.add F2.mul F2.zero F2.one P := by
  rintro ⟨P, hP⟩
  have h1 : P F2.one := by
    rcases hP.trichotomy F2.one with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, ⟨b, hb, hp⟩⟩
    · exact absurd h (by decide)
    · exact h
    · cases b
      · exact absurd hb (by decide)
      · exact hp
  have h0 : P F2.zero := hP.add_mem _ _ h1 h1
  rcases hP.trichotomy F2.zero with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact h h0
  · exact h rfl
  · exact h rfl

/-- `F1` is an ordered field, with `P` the elements that are positive real numbers. -/
theorem F1_ordered : SpivakOrderedField (fun x y : F1 => (⟨x.1 + y.1, F1_add x.2 y.2⟩ : F1))
    (fun x y : F1 => (⟨x.1 * y.1, F1_mul x.2 y.2⟩ : F1)) ⟨0, F1_zero⟩ ⟨1, F1_one⟩
    (fun x => 0 < x.1) where
  toSpivakField := F1_field
  trichotomy a := by
    have key : (∃ b : F1, (⟨a.1 + b.1, F1_add a.2 b.2⟩ : F1) = ⟨0, F1_zero⟩ ∧ 0 < b.1) ↔ a.1 < 0 :=
      ⟨fun ⟨b, hb, hp⟩ => by
        have := congrArg Subtype.val hb; simp only at this; linarith,
       fun h => ⟨⟨-a.1, F1_neg a.2⟩, Subtype.ext (add_neg_cancel _), by simp only; linarith⟩⟩
    have e0 : a = ⟨0, F1_zero⟩ ↔ a.1 = 0 := ⟨fun e => by rw [e], fun e => Subtype.ext e⟩
    simp only [ExactlyOne, key, e0]
    rcases lt_trichotomy a.1 0 with h | h | h
    · exact Or.inr (Or.inr ⟨h.ne, not_lt.mpr h.le, h⟩)
    · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩
    · exact Or.inr (Or.inl ⟨h.ne', h, not_lt.mpr h.le⟩)
  add_mem a b ha hb := add_pos ha hb
  mul_mem a b ha hb := mul_pos ha hb

/-- `F3` is an ordered field, with `P = {(a, a) : a > 0}`. -/
theorem F3_ordered : SpivakOrderedField F3.add F3.mul (F3.mk 0) (F3.mk 1) (fun x => 0 < x.1.1) where
  toSpivakField := F3_field
  trichotomy a := by
    have key : (∃ b : F3, F3.add a b = F3.mk 0 ∧ 0 < b.1.1) ↔ a.1.1 < 0 :=
      ⟨fun ⟨b, hb, hp⟩ => by
        have := congrArg (fun x : F3 => x.1.1) hb
        simp only [F3.add, F3.mk] at this; linarith,
       fun h => ⟨F3.mk (-a.1.1), F3.ext' (add_neg_cancel _), by simp only [F3.mk]; linarith⟩⟩
    have e0 : a = F3.mk 0 ↔ a.1.1 = 0 := ⟨fun e => by rw [e]; rfl, fun e => F3.ext' e⟩
    simp only [ExactlyOne, key, e0]
    rcases lt_trichotomy a.1.1 0 with h | h | h
    · exact Or.inr (Or.inr ⟨h.ne, not_lt.mpr h.le, h⟩)
    · exact Or.inl ⟨h, by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩
    · exact Or.inr (Or.inl ⟨h.ne', h, not_lt.mpr h.le⟩)
  add_mem a b ha hb := add_pos ha hb
  mul_mem a b ha hb := mul_pos ha hb

/-! ## Order notation, least upper bounds, complete ordered fields -/

section Notation
variable {F : Type*} [Field F] (P : F → Prop)

/-- `a ≻ b` if `a ⊖ b ∈ P`. -/
def PGt (a b : F) : Prop := P (a - b)
/-- `a ≺ b` if `b ≻ a`. -/
def PLt (a b : F) : Prop := PGt P b a
/-- `a ≼ b` if `a ≺ b` or `a = b`. -/
def PLe (a b : F) : Prop := PLt P a b ∨ a = b
/-- `a ≽ b` if `a ≻ b` or `a = b`. -/
def PGe (a b : F) : Prop := PGt P a b ∨ a = b

/-- `x` is an upper bound for `A`: `x ≽ a` for all `a ∈ A`. -/
def IsUpperBoundP (A : Set F) (x : F) : Prop := ∀ a ∈ A, PGe P x a
/-- `A` is bounded above. -/
def BoundedAboveP (A : Set F) : Prop := ∃ x, IsUpperBoundP P A x
/-- `x` is a least upper bound for `A`. -/
def IsLeastUpperBoundP (A : Set F) (x : F) : Prop :=
  IsUpperBoundP P A x ∧ ∀ y, IsUpperBoundP P A y → PLe P x y
/-- A **complete ordered field**: every nonempty set bounded above has a least upper bound. -/
def IsCompleteP : Prop :=
  ∀ A : Set F, A.Nonempty → BoundedAboveP P A → ∃ x, IsLeastUpperBoundP P A x

variable {P}

/-- The notation agrees with the order induced by `P`. -/
theorem OrderedFieldP.plt_iff (h : OrderedFieldP F P) (a b : F) :
    PLt P a b ↔ h.toLinearOrder.lt a b := by
  rw [h.lt_iff]; rfl

theorem OrderedFieldP.ple_iff (h : OrderedFieldP F P) (a b : F) :
    PLe P a b ↔ h.toLinearOrder.le a b := by
  rw [h.le_iff]; unfold PLe PLt PGt; tauto

theorem OrderedFieldP.pge_iff (h : OrderedFieldP F P) (a b : F) :
    PGe P a b ↔ h.toLinearOrder.le b a := by
  rw [h.le_iff]; unfold PGe PGt
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

end Notation

/-- For `R` with `P = {a | 0 < a}` the notation is the usual order. -/
theorem real_ple_iff (a b : ℝ) : PLe (fun x : ℝ => 0 < x) a b ↔ a ≤ b := by
  unfold PLe PLt PGt; constructor
  · rintro (h | h) <;> [linarith; exact h.le]
  · intro h; rcases h.lt_or_eq with h | h
    · left; linarith
    · right; exact h

theorem real_pge_iff (a b : ℝ) : PGe (fun x : ℝ => 0 < x) a b ↔ b ≤ a := by
  rw [← real_ple_iff]; unfold PGe PLe PLt; constructor <;> rintro (h | h) <;>
    first | exact Or.inl h | exact Or.inr h.symm

/-- **`R` is a complete ordered field** (P1–P13), using P13 from `Chapter08`. -/
theorem real_complete :
    SpivakOrderedField (· + ·) (· * ·) (0 : ℝ) 1 (fun a => 0 < a) ∧
      IsCompleteP (fun a : ℝ => 0 < a) := by
  refine ⟨real_ordered, fun A hne ⟨M, hM⟩ => ?_⟩
  have hub : ∀ x, IsUpperBoundP (fun a : ℝ => 0 < a) A x ↔ Chapter08.IsUpperBd A x := fun x =>
    ⟨fun h a ha => (real_pge_iff _ _).mp (h a ha), fun h a ha => (real_pge_iff _ _).mpr (h a ha)⟩
  obtain ⟨x, hx1, hx2⟩ := Chapter08.P13 hne ⟨M, (hub M).mp hM⟩
  exact ⟨x, (hub x).mpr hx1, fun y hy => (real_ple_iff _ _).mpr (hx2 y ((hub y).mp hy))⟩

/-! ## The Archimedean assumption on `Q` -/

/-- Spivak's Archimedean property for an ordered field: for `x ∈ P` and any `y` there
is a natural number `n` with `n x ≻ y`. -/
def ArchimedeanP {F : Type*} [Field F] (P : F → Prop) : Prop :=
  ∀ x, P x → ∀ y, ∃ n : ℕ, 1 ≤ n ∧ PGt P (n * x) y

/-- The rational numbers have the Archimedean property. -/
theorem rat_archimedean : ArchimedeanP (fun x : ℚ => 0 < x) := by
  intro x hx y
  obtain ⟨n, hn⟩ := Archimedean.arch y hx
  refine ⟨n + 1, by omega, ?_⟩
  unfold PGt
  rw [nsmul_eq_mul] at hn
  push_cast
  nlinarith

private theorem hyper_cast (n : ℕ) : ((n : ℝ) : Hyperreal) = (n : Hyperreal) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, Hyperreal.coe_add, ih, Hyperreal.coe_one]

/-- **The Archimedean property does not follow from the ordered-field axioms**: the
hyperreal numbers `ℝ*` form an ordered field in which `n · 1 ≺ ω` for every `n`. -/
theorem archimedean_not_consequence :
    SpivakOrderedField (· + ·) (· * ·) (0 : Hyperreal) 1 (fun a => 0 < a) ∧
      ¬ ArchimedeanP (fun x : Hyperreal => 0 < x) := by
  refine ⟨ofOrderedField _, fun h => ?_⟩
  obtain ⟨n, -, hn⟩ := h 1 one_pos Hyperreal.omega
  unfold PGt at hn
  have := Hyperreal.coe_lt_omega (n : ℝ)
  rw [hyper_cast] at this
  simp only [mul_one, sub_pos] at hn
  exact lt_asymm this hn

end Chapter28
end Spivak
