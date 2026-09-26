/-
# Spivak, *Calculus*, Chapter 30: Uniqueness of the Real Numbers

The last chapter of the Epilogue: **any complete ordered field is isomorphic to `R`**.

## The general notion of function

Spivak defines a function as a collection of ordered pairs with no two distinct pairs
having the same first element (`IsFunctionGraph`), its domain (`domain`), and "a function
from `A` to `B`" (`IsFunctionFromTo`).  His examples are formalized as
`example_sin_real`, `example_sin_real_Icc`, `example_sin_complex`, `example_exp_complex`,
`example_theta` and `example_F3` (the pairs `(a, (a, a))`).

## Isomorphisms

Fields are given, as in Chapter 28, by their operations: `IsIsomorphism add₁ mul₁ add₂ mul₂ f`
is Spivak's conditions (1)–(3), and `IsOrderedIsomorphism … P₁ … P₂ f` adds (4), where
`x ≺ y` for abstract operations means `y = x ⊕ d` for some `d ∈ P` (`OpLt`; for a
Mathlib field this is Chapter 28's `PLt`, `opLt_iff`).  `Isomorphic`,
`OrderedIsomorphic`.  The renaming `a ↦ (a, a)` of `R` into `F3` is an ordered
isomorphism (`F3_iso`), which makes precise the remark that `F3` is a "silly" example.

## The theorem

`theorem1` : if `F` is a complete ordered field (a Mathlib field with a positive set `P`,
`OrderedFieldP F P`, `IsCompleteP P`), then there is an isomorphism of ordered fields from
`R` to `F`; `theorem1_ops` is the same statement for a field given by abstract operations
(`SpivakOrderedField`).  The proof follows Spivak step by step, working in the order
induced by `P` (Chapter 28's `toLinearOrder`):

* `f` on the integers: `natF n = 1 ⊕ ⋯ ⊕ 1` (`n` times), `intF` (with `intF (-n) = ⊖ natF n`);
  `intF_add`, `intF_mul`;
* `natF_ne_zero` (the `n`-fold sum is `≠ 0`, since `F` is ordered); `f` on the rationals,
  `ratF (m/n) = m ⊙ n⁻¹`, is well defined (`ratF_well_defined`, `ratF_div`), and
  `ratF_add`, `ratF_mul`, `ratF_lt`;
* `Aset x = {f(r) : r rational, r < x}` is nonempty and bounded above
  (`Aset_nonempty`, `Aset_bddAbove`), and `f x = sup Aset x` (`isoFun`, `isoFun_isLUB`);
* the digression: the elements `1 ⊕ ⋯ ⊕ 1` are unbounded (`natF_unbounded`, proved
  exactly as Theorem 8-2), hence between any `a ≺ b` in `F` lies some `f(r)`
  (`exists_ratF_between`);
* the two definitions agree on `Q` (`isoFun_rat`);
* (4) `isoFun_lt`; (1) `isoFun_injective`; (2) `isoFun_surjective`;
  (3) `isoFun_add` and `isoFun_mul_pos` (positive `x, y`, by the same reasoning, which
  Spivak leaves to the reader), then `isoFun_mul` (the general case).

`isoFun_eq_inducedMap` checks the construction against Mathlib's
`LinearOrderedField.inducedMap` (which is defined by the same cut) for conditionally
complete linearly ordered fields.  Uniqueness of the isomorphism is Problem 4
(`Chapter30Problems`).
-/
import SpivakCalculus.Chapter28

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter30

open Chapter28

/-! ## Functions in the most general sense -/

section Functions
variable {α β : Type*}

/-- Spivak's general **function**: a collection of ordered pairs which does not contain two
distinct pairs with the same first element. -/
def IsFunctionGraph (f : Set (α × β)) : Prop :=
  ∀ a b c, (a, b) ∈ f → (a, c) ∈ f → b = c

/-- The **domain** of `f`: all `a` such that `(a, b) ∈ f` for some `b`. -/
def domain (f : Set (α × β)) : Set α := {a | ∃ b, (a, b) ∈ f}

/-- `f` is a **function from `A` to `B`**: a function with domain `A`, all of whose values
lie in `B`. -/
def IsFunctionFromTo (f : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  IsFunctionGraph f ∧ domain f = A ∧ ∀ a b, (a, b) ∈ f → b ∈ B

/-- The value `f(a)` is the unique `b` with `(a, b) ∈ f`. -/
theorem value_unique {f : Set (α × β)} (hf : IsFunctionGraph f) {a : α} (ha : a ∈ domain f) :
    ∃! b, (a, b) ∈ f :=
  let ⟨b, hb⟩ := ha
  ⟨b, hb, fun c hc => hf a c b hc hb⟩

/-- The collection of pairs `(a, g a)` for `a ∈ A`. -/
def graphOn (A : Set α) (g : α → β) : Set (α × β) := {p | p.1 ∈ A ∧ p.2 = g p.1}

theorem graphOn_isFunctionFromTo (A : Set α) (B : Set β) (g : α → β)
    (hg : ∀ a ∈ A, g a ∈ B) : IsFunctionFromTo (graphOn A g) A B := by
  refine ⟨fun a b c hb hc => ?_, ?_, fun a b h => ?_⟩
  · exact hb.2.trans hc.2.symm
  · ext a; exact ⟨fun ⟨b, hb⟩ => hb.1, fun h => ⟨g a, h, rfl⟩⟩
  · have e : b = g a := h.2
    rw [e]; exact hg a h.1

end Functions

/-- `f(x) = sin x` for `x ∈ R` is a function from `R` to `R`. -/
theorem example_sin_real :
    IsFunctionFromTo (graphOn Set.univ Real.sin) Set.univ Set.univ :=
  graphOn_isFunctionFromTo _ _ _ fun _ _ => trivial

/-- … it is also a function from `R` to `[-1, 1]`. -/
theorem example_sin_real_Icc :
    IsFunctionFromTo (graphOn Set.univ Real.sin) Set.univ (Set.Icc (-1) 1) :=
  graphOn_isFunctionFromTo _ _ _ fun x _ => ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩

/-- `f(z) = sin z` for `z ∈ C` is a function from `C` to `C`. -/
theorem example_sin_complex :
    IsFunctionFromTo (graphOn Set.univ Complex.sin) Set.univ Set.univ :=
  graphOn_isFunctionFromTo _ _ _ fun _ _ => trivial

/-- `f(z) = e^z` is a function from `C` to `C`, and also from `C` to `{z : z ≠ 0}`. -/
theorem example_exp_complex :
    IsFunctionFromTo (graphOn Set.univ Complex.exp) Set.univ Set.univ ∧
      IsFunctionFromTo (graphOn Set.univ Complex.exp) Set.univ {z | z ≠ 0} :=
  ⟨graphOn_isFunctionFromTo _ _ _ fun _ _ => trivial,
   graphOn_isFunctionFromTo _ _ _ fun z _ => Complex.exp_ne_zero z⟩

/-- Spivak's argument function `θ`, with values in `[0, 2π)` (Mathlib's `Complex.arg`
reduced modulo `2π`). -/
noncomputable def theta (z : ℂ) : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg z)

/-- `θ` is a function from `{z ∈ C : z ≠ 0}` to `{x ∈ R : 0 ≤ x < 2π}`, and `z = |z| e^{iθ(z)}`. -/
theorem example_theta :
    IsFunctionFromTo (graphOn {z : ℂ | z ≠ 0} theta) {z | z ≠ 0} {x | 0 ≤ x ∧ x < 2 * Real.pi} ∧
      ∀ z : ℂ, z ≠ 0 → z = ‖z‖ * Complex.exp (theta z * Complex.I) := by
  refine ⟨graphOn_isFunctionFromTo _ _ _ fun z _ => ?_, fun z hz => ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z)
    simp only [zero_add, Set.mem_Ico] at this
    exact this
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, theta z = Complex.arg z - n • (2 * Real.pi) :=
      ⟨toIcoDiv Real.two_pi_pos 0 (Complex.arg z), rfl⟩
    rw [hn, zsmul_eq_mul]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    have : Complex.exp (↑n * (2 * ↑Real.pi) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩
    rw [this, div_one]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- The collection of all pairs `(a, (a, a))` is a function from `R` to `F3`. -/
theorem example_F3 :
    IsFunctionFromTo (graphOn Set.univ fun a : ℝ => (a, a)) Set.univ F3set :=
  graphOn_isFunctionFromTo _ _ _ fun a _ => rfl

/-! ## Isomorphisms -/

/-- `x ≺ y` for a field given by abstract operations: `y ⊖ x ∈ P`, i.e. `y = x ⊕ d` for
some `d ∈ P`. -/
def OpLt {F : Type*} (add : F → F → F) (P : F → Prop) (x y : F) : Prop :=
  ∃ d, P d ∧ add x d = y

/-- For a Mathlib field, `OpLt` is Chapter 28's `≺`. -/
theorem opLt_iff {F : Type*} [Field F] (P : F → Prop) (x y : F) :
    OpLt (· + ·) P x y ↔ PLt P x y := by
  unfold OpLt PLt PGt
  constructor
  · rintro ⟨d, hd, e⟩; rw [← e]; simpa using hd
  · intro h; exact ⟨y - x, h, by ring⟩

/-- **Isomorphism** from the field `(F₁, ⊕, ⊙)` to the field `(F₂, +, ·)`: conditions (1)–(3). -/
structure IsIsomorphism {F₁ F₂ : Type*} (add₁ mul₁ : F₁ → F₁ → F₁) (add₂ mul₂ : F₂ → F₂ → F₂)
    (f : F₁ → F₂) : Prop where
  /-- (1) `f` is one-one. -/
  one_one : ∀ x y, x ≠ y → f x ≠ f y
  /-- (2) `f` is onto. -/
  onto : ∀ z, ∃ x, z = f x
  /-- (3) `f(x ⊕ y) = f(x) + f(y)` -/
  map_add : ∀ x y, f (add₁ x y) = add₂ (f x) (f y)
  /-- (3) `f(x ⊙ y) = f(x) · f(y)` -/
  map_mul : ∀ x y, f (mul₁ x y) = mul₂ (f x) (f y)

/-- **Isomorphism of ordered fields**: in addition (4) `x ≺ y` implies `f(x) ≺ f(y)`. -/
structure IsOrderedIsomorphism {F₁ F₂ : Type*} (add₁ mul₁ : F₁ → F₁ → F₁) (P₁ : F₁ → Prop)
    (add₂ mul₂ : F₂ → F₂ → F₂) (P₂ : F₂ → Prop) (f : F₁ → F₂) : Prop
    extends IsIsomorphism add₁ mul₁ add₂ mul₂ f where
  /-- (4) -/
  map_lt : ∀ x y, OpLt add₁ P₁ x y → OpLt add₂ P₂ (f x) (f y)

/-- `F₁` and `F₂` are **isomorphic** if there is an isomorphism between them. -/
def Isomorphic {F₁ F₂ : Type*} (add₁ mul₁ : F₁ → F₁ → F₁) (add₂ mul₂ : F₂ → F₂ → F₂) : Prop :=
  ∃ f : F₁ → F₂, IsIsomorphism add₁ mul₁ add₂ mul₂ f

/-- Isomorphic as ordered fields. -/
def OrderedIsomorphic {F₁ F₂ : Type*} (add₁ mul₁ : F₁ → F₁ → F₁) (P₁ : F₁ → Prop)
    (add₂ mul₂ : F₂ → F₂ → F₂) (P₂ : F₂ → Prop) : Prop :=
  ∃ f : F₁ → F₂, IsOrderedIsomorphism add₁ mul₁ P₁ add₂ mul₂ P₂ f

/-- The renaming `a ↦ (a, a)` is an isomorphism of ordered fields from `R` to `F3`: the
operations `(a,a) ⊕ (b,b) = (a+b, a+b)`, `(a,a) ⊙ (b,b) = (a·b, a·b)` are consistent with
it, so `F3` is just `R` with new names. -/
theorem F3_iso :
    IsOrderedIsomorphism (· + ·) (· * ·) (fun a : ℝ => 0 < a) F3.add F3.mul
      (fun x : F3 => 0 < x.1.1) F3.mk where
  one_one x y h e := h (congrArg (fun z : F3 => z.1.1) e)
  onto z := ⟨z.1.1, F3.ext' rfl⟩
  map_add x y := F3.ext' rfl
  map_mul x y := F3.ext' rfl
  map_lt x y := by
    rintro ⟨d, hd, rfl⟩
    exact ⟨F3.mk d, hd, F3.ext' rfl⟩

/-- Hence `F3` is (as an ordered field) isomorphic to `R`. -/
theorem F3_isomorphic :
    OrderedIsomorphic (· + ·) (· * ·) (fun a : ℝ => 0 < a) F3.add F3.mul
      (fun x : F3 => 0 < x.1.1) := ⟨F3.mk, F3_iso⟩

/-! ## Completeness in the order induced by `P` -/

section Order
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem pge_pos_iff (x a : F) : PGe (fun a : F => 0 < a) x a ↔ a ≤ x := by
  unfold PGe PGt; constructor
  · rintro (h | h)
    · linarith
    · exact h.ge
  · intro h; rcases h.lt_or_eq with h | h
    · left; linarith
    · right; exact h.symm

theorem ple_pos_iff (x y : F) : PLe (fun a : F => 0 < a) x y ↔ x ≤ y := by
  unfold PLe PLt PGt; constructor
  · rintro (h | h)
    · linarith
    · exact h.le
  · intro h; rcases h.lt_or_eq with h | h
    · left; linarith
    · right; exact h

theorem isUpperBoundP_iff (A : Set F) (x : F) :
    IsUpperBoundP (fun a : F => 0 < a) A x ↔ x ∈ upperBounds A :=
  ⟨fun h a ha => (pge_pos_iff _ _).mp (h a ha), fun h a ha => (pge_pos_iff _ _).mpr (h ha)⟩

theorem isLeastUpperBoundP_iff (A : Set F) (x : F) :
    IsLeastUpperBoundP (fun a : F => 0 < a) A x ↔ IsLUB A x := by
  unfold IsLeastUpperBoundP IsLUB IsLeast lowerBounds
  simp only [isUpperBoundP_iff, ple_pos_iff, Set.mem_setOf_eq]

/-- Completeness (P13 for `F`) in the language of the induced order. -/
theorem isCompleteP_iff :
    IsCompleteP (fun a : F => 0 < a) ↔
      ∀ A : Set F, A.Nonempty → BddAbove A → ∃ x, IsLUB A x := by
  unfold IsCompleteP BoundedAboveP BddAbove
  simp only [isUpperBoundP_iff, isLeastUpperBoundP_iff]
  rfl

end Order

/-! ## The proof of the theorem -/

section Construction
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-! ### `f` on the integers -/

variable (F) in
/-- The `n`-fold sum `1 ⊕ ⋯ ⊕ 1` in `F` (`natF 0 = 0`). -/
def natF : ℕ → F
  | 0 => 0
  | n + 1 => natF n + 1

theorem natF_eq (n : ℕ) : natF F n = (n : F) := by
  induction n with
  | zero => simp [natF]
  | succ k ih => rw [natF, ih, Nat.cast_succ]

variable (F) in
/-- Spivak's `f` on the integers: `f(0) = 0`, `f(n) = 1 ⊕ ⋯ ⊕ 1` (`n` times) for `n > 0`,
`f(n) = ⊖(1 ⊕ ⋯ ⊕ 1)` (`|n|` times) for `n < 0`. -/
def intF (n : ℤ) : F := if 0 ≤ n then natF F n.toNat else -natF F (-n).toNat

theorem intF_zero : intF F 0 = 0 := by simp [intF, natF]

theorem intF_eq (n : ℤ) : intF F n = (n : F) := by
  unfold intF
  split_ifs with h
  · rw [natF_eq]; exact_mod_cast congrArg (fun m : ℤ => (m : F)) (Int.toNat_of_nonneg h)
  · rw [natF_eq]
    have : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have h2 : (((-n).toNat : ℕ) : F) = ((-n : ℤ) : F) := by exact_mod_cast congrArg (fun m : ℤ => (m : F)) this
    rw [h2]; push_cast; ring

/-- `f(m + n) = f(m) ⊕ f(n)` on the integers. -/
theorem intF_add (m n : ℤ) : intF F (m + n) = intF F m + intF F n := by
  simp only [intF_eq]; push_cast; ring

/-- `f(m · n) = f(m) ⊙ f(n)` on the integers. -/
theorem intF_mul (m n : ℤ) : intF F (m * n) = intF F m * intF F n := by
  simp only [intF_eq]; push_cast; ring

/-- The `n`-fold sum `1 ⊕ ⋯ ⊕ 1` is `≠ 0` for `n > 0`, since `F` is an ordered field. -/
theorem natF_pos {n : ℕ} (hn : 0 < n) : 0 < natF F n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [natF]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [natF]
    · linarith [ih hk]

theorem natF_ne_zero {n : ℕ} (hn : 0 < n) : natF F n ≠ 0 := (natF_pos hn).ne'

theorem intF_ne_zero {n : ℤ} (hn : n ≠ 0) : intF F n ≠ 0 := by
  unfold intF
  split_ifs with h
  · exact natF_ne_zero (by omega)
  · exact neg_ne_zero.mpr (natF_ne_zero (by omega))

/-! ### `f` on the rationals -/

variable (F) in
/-- `f(m/n) = m ⊙ n⁻¹` (using the reduced representation of `r`). -/
def ratF (r : ℚ) : F := intF F r.num * (intF F r.den)⁻¹

/-- **The definition makes sense**: if `m/n = k/l` then `ml = nk`, so `m ⊙ l = k ⊙ n`, so
`m ⊙ n⁻¹ = k ⊙ l⁻¹`. -/
theorem ratF_well_defined {m n k l : ℤ} (hn : n ≠ 0) (hl : l ≠ 0)
    (h : (m : ℚ) / n = k / l) : intF F m * (intF F n)⁻¹ = intF F k * (intF F l)⁻¹ := by
  have h1 : m * l = n * k := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast hl
    field_simp at h
    exact_mod_cast (by linarith : (m : ℚ) * l = n * k)
  have h2 : intF F m * intF F l = intF F n * intF F k := by rw [← intF_mul, ← intF_mul, h1]
  have hn2 := intF_ne_zero (F := F) hn
  have hl2 := intF_ne_zero (F := F) hl
  field_simp
  linear_combination h2

/-- `f(m/n) = m ⊙ n⁻¹` for every representation `m/n` of a rational number. -/
theorem ratF_div {m n : ℤ} (hn : n ≠ 0) : ratF F ((m : ℚ) / n) = intF F m * (intF F n)⁻¹ := by
  unfold ratF
  apply ratF_well_defined (Int.natCast_ne_zero.mpr (Rat.den_nz _)) hn
  push_cast
  exact Rat.num_div_den _

/-- `ratF` is the canonical image of `Q` in `F`. -/
theorem ratF_eq (r : ℚ) : ratF F r = (r : F) := by
  unfold ratF; rw [intF_eq, intF_eq, Rat.cast_def, div_eq_mul_inv]; push_cast; rfl

/-- `f(r₁ + r₂) = f(r₁) ⊕ f(r₂)`. -/
theorem ratF_add (r s : ℚ) : ratF F (r + s) = ratF F r + ratF F s := by
  simp only [ratF_eq]; push_cast; ring

/-- `f(r₁ · r₂) = f(r₁) ⊙ f(r₂)`. -/
theorem ratF_mul (r s : ℚ) : ratF F (r * s) = ratF F r * ratF F s := by
  simp only [ratF_eq]; push_cast; ring

/-- `f(r₁) ≺ f(r₂)` if `r₁ < r₂` (and conversely). -/
theorem ratF_lt {r s : ℚ} : ratF F r < ratF F s ↔ r < s := by
  simp only [ratF_eq]; exact Rat.cast_lt

theorem ratF_le {r s : ℚ} : ratF F r ≤ ratF F s ↔ r ≤ s := by
  simp only [ratF_eq]; exact Rat.cast_le

theorem ratF_zero : ratF F 0 = 0 := by simp [ratF_eq]

/-! ### The digression: `F` is Archimedean, so the `f(r)` are dense -/

variable (hc : IsCompleteP (fun a : F => 0 < a))
include hc

theorem exists_lub {A : Set F} (hne : A.Nonempty) (hb : BddAbove A) : ∃ x, IsLUB A x :=
  isCompleteP_iff.mp hc A hne hb

/-- **The elements `1 ⊕ ⋯ ⊕ 1` form a set which is not bounded above**; the proof is
exactly that of Theorem 8-2: if `α` were a least upper bound, `α ⊖ 1` would not be an
upper bound, so `n ≻ α ⊖ 1` for some `n`, and then `n + 1 ≻ α`. -/
theorem natF_unbounded : ¬ BddAbove (Set.range (natF F)) := by
  intro hb
  obtain ⟨α, hα⟩ := exists_lub hc (Set.range_nonempty (natF F)) hb
  have : ¬ (α - 1) ∈ upperBounds (Set.range (natF F)) := fun h => by
    have := hα.2 h; linarith
  simp only [upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Set.mem_setOf_eq, not_forall, not_le] at this
  obtain ⟨n, hn⟩ := this
  have := hα.1 ⟨n + 1, rfl⟩
  simp only [natF] at this
  linarith

/-- Hence `F` is Archimedean. -/
theorem archimedean : Archimedean F := by
  rw [archimedean_iff_nat_lt]
  intro x
  have := natF_unbounded hc
  rw [not_bddAbove_iff] at this
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := this x
  exact ⟨n, by rwa [natF_eq] at hn⟩

/-- **If `a ≺ b` in `F`, there is a rational number `r` with `a ≺ f(r) ≺ b`.** -/
theorem exists_ratF_between {a b : F} (h : a < b) : ∃ r : ℚ, a < ratF F r ∧ ratF F r < b := by
  haveI := archimedean hc
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  exact ⟨r, by rwa [ratF_eq], by rwa [ratF_eq]⟩

omit hc in
/-! ### `f` on all real numbers -/

variable (F) in
/-- `A_x`: all `f(r)` for rational `r < x`. -/
def Aset (x : ℝ) : Set F := {y | ∃ r : ℚ, (r : ℝ) < x ∧ y = ratF F r}

omit hc in
/-- `A_x` is not empty. -/
theorem Aset_nonempty (x : ℝ) : (Aset F x).Nonempty := by
  obtain ⟨r, hr⟩ := exists_rat_lt x
  exact ⟨_, r, hr, rfl⟩

omit hc in
/-- `f(r₀)` is an upper bound for `A_x` whenever `r₀` is rational and `r₀ > x`. -/
theorem ratF_upper {x : ℝ} {r₀ : ℚ} (h : x < r₀) : ratF F r₀ ∈ upperBounds (Aset F x) := by
  rintro _ ⟨r, hr, rfl⟩
  exact ratF_le.mpr (by exact_mod_cast (hr.trans h).le)

omit hc in
/-- `A_x` is bounded above. -/
theorem Aset_bddAbove (x : ℝ) : BddAbove (Aset F x) := by
  obtain ⟨r₀, hr₀⟩ := exists_rat_gt x
  exact ⟨_, ratF_upper hr₀⟩

/-- **The function `f`**: `f(x) = sup A_x`. -/
noncomputable def isoFun (x : ℝ) : F :=
  Classical.choose (exists_lub hc (Aset_nonempty (F := F) x) (Aset_bddAbove x))

theorem isoFun_isLUB (x : ℝ) : IsLUB (Aset F x) (isoFun hc x) :=
  Classical.choose_spec (exists_lub hc (Aset_nonempty (F := F) x) (Aset_bddAbove x))

/-- **The two definitions agree for rational `x`**: `sup A_x = f(x)`.  Every element of
`A_x` is `≺ f(x)`, so `sup A_x ≼ f(x)`; if `sup A_x ≺ f(x)`, pick a rational `r` with
`sup A_x ≺ f(r) ≺ f(x)`; then `r < x`, so `f(r) ∈ A_x`, a contradiction. -/
theorem isoFun_rat (q : ℚ) : isoFun hc (q : ℝ) = ratF F q := by
  have hL := isoFun_isLUB hc (q : ℝ)
  have h1 : isoFun hc q ≤ ratF F q := hL.2 (by
    rintro _ ⟨r, hr, rfl⟩
    exact ratF_le.mpr (by exact_mod_cast hr.le))
  refine le_antisymm h1 (not_lt.mp fun h2 => ?_)
  obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h2
  have hrq : r < q := ratF_lt.mp hr2
  have : ratF F r ≤ isoFun hc q := hL.1 ⟨r, by exact_mod_cast hrq, rfl⟩
  exact absurd hr1 (not_lt.mpr this)

theorem isoFun_le_ratF {x : ℝ} {r : ℚ} (h : x < r) : isoFun hc x ≤ ratF F r :=
  (isoFun_isLUB hc x).2 (ratF_upper h)

theorem ratF_le_isoFun {x : ℝ} {r : ℚ} (h : (r : ℝ) < x) : ratF F r ≤ isoFun hc x :=
  (isoFun_isLUB hc x).1 ⟨r, h, rfl⟩

/-- **(4)**: if `x < y` then `f(x) ≺ f(y)`.  Choose rationals `x < r < s < y`; then
`f(x) ≼ f(r) ≺ f(s) ≼ f(y)`. -/
theorem isoFun_lt {x y : ℝ} (h : x < y) : isoFun hc x < isoFun hc y := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hr2
  have h1 := isoFun_le_ratF hc hr1
  have h2 : ratF F r < ratF F s := ratF_lt.mpr (by exact_mod_cast hs1)
  have h3 := ratF_le_isoFun hc hs2
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

theorem isoFun_strictMono : StrictMono (isoFun hc (F := F)) := fun _ _ h => isoFun_lt hc h

theorem isoFun_lt_iff {x y : ℝ} : isoFun hc x < isoFun hc (F := F) y ↔ x < y :=
  (isoFun_strictMono hc).lt_iff_lt

/-- **(1)** follows from (4). -/
theorem isoFun_injective {x y : ℝ} (h : x ≠ y) : isoFun hc (F := F) x ≠ isoFun hc y := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (isoFun_lt hc h).ne
  · exact (isoFun_lt hc h).ne'

/-- **(2)**: given `a ∈ F`, let `B` be the set of rationals `r` with `f(r) ≺ a` and
`x = sup B`; both `f(x) ≺ a` and `a ≺ f(x)` lead to contradictions. -/
theorem isoFun_surjective (a : F) : ∃ x : ℝ, a = isoFun hc x := by
  set B : Set ℝ := {x | ∃ r : ℚ, x = r ∧ ratF F r < a}
  have hBne : B.Nonempty := by
    obtain ⟨r, -, hr⟩ := exists_ratF_between hc (show a - 1 < a by linarith)
    exact ⟨r, r, rfl, hr⟩
  obtain ⟨s, hs, -⟩ := exists_ratF_between hc (show a < a + 1 by linarith)
  have hBb : BddAbove B := by
    refine ⟨s, ?_⟩
    rintro _ ⟨r, rfl, hr⟩
    exact_mod_cast (ratF_lt.mp (hr.trans hs)).le
  set x := sSup B
  have hx : IsLUB B x := isLUB_csSup hBne hBb
  refine ⟨x, ?_⟩
  rcases lt_trichotomy (isoFun hc x) a with h | h | h
  · -- `f(x) ≺ f(r) ≺ a`: then `x < r` and `r ∈ B`
    obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h
    rw [← isoFun_rat hc, isoFun_lt_iff] at hr1
    have : (r : ℝ) ≤ x := hx.1 ⟨r, rfl, hr2⟩
    exact absurd hr1 (not_lt.mpr this)
  · exact h.symm
  · -- `a ≺ f(r) ≺ f(x)`: then `r < x`, so `r < s` for some `s ∈ B`, and `f(r) ≺ f(s) ≺ a`
    obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h
    rw [← isoFun_rat hc, isoFun_lt_iff] at hr2
    obtain ⟨_, ⟨t, rfl, ht⟩, hrt⟩ := (lt_isLUB_iff hx).mp hr2
    have : ratF F r < ratF F t := ratF_lt.mpr (by exact_mod_cast hrt)
    exact absurd (hr1.trans (this.trans ht)) (lt_irrefl a)

/-- `f(0) = 0`. -/
theorem isoFun_zero : isoFun hc (F := F) 0 = 0 := by
  have := isoFun_rat hc (F := F) 0
  rw [ratF_zero] at this; exact_mod_cast this

/-- **(3), addition.**  If `f(x + y) ≺ f(x) ⊕ f(y)`, choose `r` rational with
`f(x + y) ≺ f(r) ≺ f(x) ⊕ f(y)`; then `x + y < r`, so `r = r₁ + r₂` with `x < r₁`, `y < r₂`
rational, and `f(r) = f(r₁) ⊕ f(r₂) ≽ f(x) ⊕ f(y)`, a contradiction.  The other case is
handled similarly. -/
theorem isoFun_add (x y : ℝ) : isoFun hc (F := F) (x + y) = isoFun hc x + isoFun hc y := by
  rcases lt_trichotomy (isoFun hc (F := F) (x + y)) (isoFun hc x + isoFun hc y) with h | h | h
  · exfalso
    obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h
    rw [← isoFun_rat hc, isoFun_lt_iff] at hr1
    obtain ⟨r₁, h1, h2⟩ := exists_rat_btwn (show x < (r : ℝ) - y by linarith)
    have e : ratF F r = ratF F r₁ + ratF F (r - r₁) := by rw [← ratF_add]; ring_nf
    have i1 := isoFun_le_ratF hc (F := F) h1
    have i2 := isoFun_le_ratF hc (F := F) (show y < ((r - r₁ : ℚ) : ℝ) by push_cast; linarith)
    rw [e] at hr2
    exact absurd hr2 (not_lt.mpr (add_le_add i1 i2))
  · exact h
  · exfalso
    obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h
    rw [← isoFun_rat hc, isoFun_lt_iff] at hr2
    obtain ⟨r₁, h1, h2⟩ := exists_rat_btwn (show (r : ℝ) - y < x by linarith)
    have e : ratF F r = ratF F r₁ + ratF F (r - r₁) := by rw [← ratF_add]; ring_nf
    have i1 := ratF_le_isoFun hc (F := F) h2
    have i2 := ratF_le_isoFun hc (F := F) (show ((r - r₁ : ℚ) : ℝ) < y by push_cast; linarith)
    rw [e] at hr1
    exact absurd hr1 (not_lt.mpr (add_le_add i1 i2))

/-- `f(-x) = ⊖ f(x)`. -/
theorem isoFun_neg (x : ℝ) : isoFun hc (F := F) (-x) = -isoFun hc x := by
  have := isoFun_add hc (F := F) x (-x)
  rw [add_neg_cancel, isoFun_zero] at this
  linear_combination -this

theorem isoFun_pos {x : ℝ} (hx : 0 < x) : 0 < isoFun hc (F := F) x := by
  have := isoFun_lt hc (F := F) hx; rwa [isoFun_zero] at this

/-- **(3), multiplication of positive numbers** ("the same sort of reasoning"). -/
theorem isoFun_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    isoFun hc (F := F) (x * y) = isoFun hc x * isoFun hc y := by
  have fx := isoFun_pos hc (F := F) hx
  have fy := isoFun_pos hc (F := F) hy
  rcases lt_trichotomy (isoFun hc (F := F) (x * y)) (isoFun hc x * isoFun hc y) with h | h | h
  · -- `x·y < r = r₁ · r₂` with `x < r₁`, `y < r₂`
    exfalso
    obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h
    rw [← isoFun_rat hc, isoFun_lt_iff] at hr1
    have hr0 : (0 : ℝ) < r := lt_trans (mul_pos hx hy) hr1
    obtain ⟨r₁, h1, h2⟩ := exists_rat_btwn (show x < (r : ℝ) / y by rw [lt_div_iff₀ hy]; exact hr1)
    have hr₁ : (0 : ℝ) < r₁ := hx.trans h1
    have hr₁' : (0 : ℚ) < r₁ := by exact_mod_cast hr₁
    have e : ratF F r = ratF F r₁ * ratF F (r / r₁) := by
      rw [← ratF_mul]; congr 1; field_simp
    have hy2 : y < ((r / r₁ : ℚ) : ℝ) := by
      push_cast; rw [lt_div_iff₀ hr₁]; rw [lt_div_iff₀ hy] at h2; linarith
    have i1 := isoFun_le_ratF hc (F := F) h1
    have i2 := isoFun_le_ratF hc (F := F) hy2
    rw [e] at hr2
    exact absurd hr2 (not_lt.mpr (mul_le_mul i1 i2 fy.le (fx.le.trans i1)))
  · exact h
  · -- `r < x·y`; if `r ≤ 0` then `f(r) ≼ 0 ≺ f(x) ⊙ f(y)`; otherwise `r = r₁ · r₂` with
    -- `0 < r₁ < x`, `0 < r₂ < y`
    exfalso
    obtain ⟨r, hr1, hr2⟩ := exists_ratF_between hc h
    rw [← isoFun_rat hc, isoFun_lt_iff] at hr2
    rcases le_or_gt r 0 with hr0 | hr0
    · have : ratF F r ≤ 0 := by rw [← ratF_zero (F := F)]; exact ratF_le.mpr hr0
      linarith [mul_pos fx fy]
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    obtain ⟨r₁, h1, h2⟩ := exists_rat_btwn (show (r : ℝ) / y < x by rw [div_lt_iff₀ hy]; exact hr2)
    have hr₁ : (0 : ℝ) < r₁ := lt_trans (div_pos hr0' hy) h1
    have hr₁' : (0 : ℚ) < r₁ := by exact_mod_cast hr₁
    have e : ratF F r = ratF F r₁ * ratF F (r / r₁) := by
      rw [← ratF_mul]; congr 1; field_simp
    have hy2 : ((r / r₁ : ℚ) : ℝ) < y := by
      push_cast; rw [div_lt_iff₀ hr₁]; rw [div_lt_iff₀ hy] at h1; linarith
    have i1 := ratF_le_isoFun hc (F := F) h2
    have i2 := ratF_le_isoFun hc (F := F) hy2
    have p1 : 0 < ratF F r₁ := by rw [← ratF_zero (F := F)]; exact ratF_lt.mpr hr₁'
    have p2 : 0 < ratF F (r / r₁) := by
      rw [← ratF_zero (F := F)]; exact ratF_lt.mpr (div_pos hr0 hr₁')
    rw [e] at hr1
    exact absurd hr1 (not_lt.mpr (mul_le_mul i1 i2 p2.le (p1.le.trans i1)))

/-- **(3), multiplication**: the general case is a simple consequence. -/
theorem isoFun_mul (x y : ℝ) : isoFun hc (F := F) (x * y) = isoFun hc x * isoFun hc y := by
  have key : ∀ x y : ℝ, 0 < x → isoFun hc (F := F) (x * y) = isoFun hc x * isoFun hc y := by
    intro x y hx
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have := isoFun_mul_pos hc (F := F) hx (neg_pos.mpr hy)
      rw [mul_neg, isoFun_neg, isoFun_neg] at this
      linear_combination -this
    · rw [mul_zero, isoFun_zero, mul_zero]
    · exact isoFun_mul_pos hc hx hy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have := key (-x) y (neg_pos.mpr hx)
    rw [neg_mul, isoFun_neg, isoFun_neg] at this
    linear_combination -this
  · rw [zero_mul, isoFun_zero, zero_mul]
  · exact key x y hx

/-- **The theorem, in the order induced by `P`**: `isoFun` is an isomorphism of ordered
fields from `R` to `F`. -/
theorem isoFun_isOrderedIsomorphism :
    IsOrderedIsomorphism (· + ·) (· * ·) (fun a : ℝ => 0 < a) (· + ·) (· * ·)
      (fun a : F => 0 < a) (isoFun hc) where
  one_one _ _ h := isoFun_injective hc h
  onto z := isoFun_surjective hc z
  map_add := isoFun_add hc
  map_mul := isoFun_mul hc
  map_lt x y h := by
    rw [opLt_iff] at h ⊢
    unfold PLt PGt at h ⊢
    have := isoFun_lt hc (F := F) (show x < y by linarith)
    linarith

end Construction

/-! ## The theorem -/

/-- **Theorem.  If `F` is a complete ordered field, then `F` is isomorphic to `R`.**
Here `F` is a field with positive elements `P` satisfying (8)–(10) and P13. -/
theorem theorem1 {F : Type*} [Field F] {P : F → Prop} (hP : OrderedFieldP F P)
    (hc : IsCompleteP P) :
    ∃ f : ℝ → F, IsOrderedIsomorphism (· + ·) (· * ·) (fun a : ℝ => 0 < a) (· + ·) (· * ·) P f := by
  letI := hP.toLinearOrder
  haveI := hP.isStrictOrderedRing
  have e : P = fun a : F => 0 < a := funext fun a => propext (hP.pos_iff a).symm
  have hc' : IsCompleteP (fun a : F => 0 < a) := e ▸ hc
  have H := isoFun_isOrderedIsomorphism hc'
  refine ⟨isoFun hc', H.toIsIsomorphism, fun x y h => ?_⟩
  have := H.map_lt x y h
  obtain ⟨d, hd, hd'⟩ := this
  exact ⟨d, (hP.pos_iff d).mp hd, hd'⟩

/-- In particular `F` and `R` are isomorphic. -/
theorem theorem1_isomorphic {F : Type*} [Field F] {P : F → Prop} (hP : OrderedFieldP F P)
    (hc : IsCompleteP P) :
    OrderedIsomorphic (· + ·) (· * ·) (fun a : ℝ => 0 < a) (· + ·) (· * ·) P :=
  theorem1 hP hc

/-- **The theorem for a complete ordered field given by abstract operations**
(`SpivakOrderedField`, with completeness expressed through the field structure
`toField` built from `add, mul`). -/
theorem theorem1_ops {F : Type*} {add mul : F → F → F} {zero one : F} {P : F → Prop}
    (h : SpivakOrderedField add mul zero one P)
    (hc : letI := h.toSpivakField.toField; IsCompleteP P) :
    ∃ f : ℝ → F, IsOrderedIsomorphism (· + ·) (· * ·) (fun a : ℝ => 0 < a) add mul P f := by
  letI := h.toSpivakField.toField
  obtain ⟨f, hf⟩ := theorem1 h.orderedFieldP hc
  exact ⟨f, hf⟩

/-- **Cross-check with Mathlib.**  For a conditionally complete linearly ordered field,
Spivak's `f(x) = sup A_x` is Mathlib's `LinearOrderedField.inducedMap ℝ F`, which is
defined as the supremum of the same cut. -/
theorem isoFun_eq_inducedMap {F : Type*} [Field F] [ConditionallyCompleteLinearOrder F]
    [IsStrictOrderedRing F]
    (hc : IsCompleteP (fun a : F => 0 < a)) (x : ℝ) :
    isoFun hc x = ConditionallyCompleteLinearOrderedField.inducedMap ℝ F x := by
  have h1 := isoFun_isLUB hc x
  have hA : Aset F x = LinearOrderedField.cutMap F x := by
    ext y
    simp only [Aset, LinearOrderedField.cutMap, Set.mem_setOf_eq, Set.mem_image, ratF_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  rw [hA] at h1
  exact h1.unique (isLUB_csSup (LinearOrderedField.cutMap_nonempty F x)
    (LinearOrderedField.cutMap_bddAbove F x))

/-- … and hence Spivak's isomorphism is Mathlib's `inducedOrderRingIso ℝ F`. -/
theorem isoFun_eq_inducedOrderRingIso {F : Type*} [Field F] [ConditionallyCompleteLinearOrder F]
    [IsStrictOrderedRing F] (hc : IsCompleteP (fun a : F => 0 < a)) :
    isoFun hc = ⇑(ConditionallyCompleteLinearOrderedField.inducedOrderRingIso ℝ F) :=
  funext (isoFun_eq_inducedMap hc)

/-- Every conditionally complete linearly ordered field is complete in Spivak's sense. -/
theorem isCompleteP_of_conditionallyComplete (F : Type*) [Field F]
    [ConditionallyCompleteLinearOrder F] [IsStrictOrderedRing F] :
    IsCompleteP (fun a : F => 0 < a) :=
  isCompleteP_iff.mpr fun A hne hb => ⟨sSup A, isLUB_csSup hne hb⟩

end Chapter30
end Spivak
