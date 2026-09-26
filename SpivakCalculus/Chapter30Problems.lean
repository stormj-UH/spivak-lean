/-
# Spivak, *Calculus*, Chapter 30: Problems

* Problem 1 (isomorphisms preserve `0`, `1`, negatives and inverses): `problem1_a`,
  `problem1_b` for Mathlib fields, and `problem1_a_ops`, `problem1_b_ops` for fields given
  by abstract operations (`SpivakField`).
* Problem 2 (properties transfer along isomorphisms): `problem2_a` (`x² + 1 = 0` has a
  solution), `problem2_b` (every monic polynomial equation has a root),
  `problem2_c` (`1 + ⋯ + 1 = 0`), `problem2_d` (completeness).
* Problem 3 (composition of isomorphisms): `problem3` (conditions (1)–(3)) and
  `problem3_ordered` (with (4) as well).
* Problem 4 (uniqueness of the isomorphism `R → F`): `problem4` (any two isomorphisms
  `R → F` are equal, following the hint: `g⁻¹ ∘ f` is an isomorphism `R → R`, hence the
  identity by Problem 3-17), `problem4_existsUnique`.  Along the way:
  `IsIsomorphism.inverse` (the inverse of an isomorphism is an isomorphism).
* Problem 5 (a non-identity isomorphism `C → C`): `problem5` (complex conjugation).

Also, as a corollary of the chapter's theorem, `complete_ordered_fields_isomorphic`:
any two complete ordered fields are isomorphic (as ordered fields).
-/
import SpivakCalculus.Chapter30
import SpivakCalculus.Chapter03

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter30

open Chapter28

/-! ## General facts about isomorphisms (any operations) -/

section General
variable {F₁ F₂ F₃ : Type*} {add₁ mul₁ : F₁ → F₁ → F₁} {add₂ mul₂ : F₂ → F₂ → F₂}
  {add₃ mul₃ : F₃ → F₃ → F₃}

theorem IsIsomorphism.injective {f : F₁ → F₂} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f) :
    Function.Injective f := fun x y e => by
  by_contra h; exact hf.one_one x y h e

theorem IsIsomorphism.surjective {f : F₁ → F₂} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f) :
    Function.Surjective f := fun z => let ⟨x, hx⟩ := hf.onto z; ⟨x, hx.symm⟩

/-- **Problem 3.** If `f` is an isomorphism from `F₁` to `F₂` and `g` one from `F₂` to
`F₃`, then `g ∘ f` is an isomorphism from `F₁` to `F₃`. -/
theorem problem3 {f : F₁ → F₂} {g : F₂ → F₃} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f)
    (hg : IsIsomorphism add₂ mul₂ add₃ mul₃ g) : IsIsomorphism add₁ mul₁ add₃ mul₃ (g ∘ f) where
  one_one x y h := hg.one_one _ _ (hf.one_one x y h)
  onto z := by
    obtain ⟨y, rfl⟩ := hg.onto z
    obtain ⟨x, rfl⟩ := hf.onto y
    exact ⟨x, rfl⟩
  map_add x y := by simp only [Function.comp, hf.map_add, hg.map_add]
  map_mul x y := by simp only [Function.comp, hf.map_mul, hg.map_mul]

/-- **Problem 3, for ordered fields**: condition (4) is also preserved by composition. -/
theorem problem3_ordered {P₁ : F₁ → Prop} {P₂ : F₂ → Prop} {P₃ : F₃ → Prop} {f : F₁ → F₂}
    {g : F₂ → F₃} (hf : IsOrderedIsomorphism add₁ mul₁ P₁ add₂ mul₂ P₂ f)
    (hg : IsOrderedIsomorphism add₂ mul₂ P₂ add₃ mul₃ P₃ g) :
    IsOrderedIsomorphism add₁ mul₁ P₁ add₃ mul₃ P₃ (g ∘ f) :=
  { problem3 hf.toIsIsomorphism hg.toIsIsomorphism with
    map_lt := fun x y h => hg.map_lt _ _ (hf.map_lt x y h) }

/-- The inverse `f⁻¹` of an isomorphism (chosen by (2)); `f (f⁻¹ z) = z`. -/
noncomputable def IsIsomorphism.inv {f : F₁ → F₂} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f)
    (z : F₂) : F₁ := Classical.choose (hf.onto z)

theorem IsIsomorphism.apply_inv {f : F₁ → F₂} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f)
    (z : F₂) : f (hf.inv z) = z := (Classical.choose_spec (hf.onto z)).symm

theorem IsIsomorphism.inv_apply {f : F₁ → F₂} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f)
    (x : F₁) : hf.inv (f x) = x := hf.injective (hf.apply_inv (f x))

/-- **The inverse of an isomorphism is an isomorphism** (used in Problem 4). -/
theorem IsIsomorphism.inverse {f : F₁ → F₂} (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f) :
    IsIsomorphism add₂ mul₂ add₁ mul₁ hf.inv where
  one_one z w h e := h (by rw [← hf.apply_inv z, e, hf.apply_inv])
  onto x := ⟨f x, (hf.inv_apply x).symm⟩
  map_add z w := hf.injective (by rw [hf.apply_inv, hf.map_add, hf.apply_inv, hf.apply_inv])
  map_mul z w := hf.injective (by rw [hf.apply_inv, hf.map_mul, hf.apply_inv, hf.apply_inv])

end General

/-! ## Isomorphisms of Mathlib fields -/

section Fields
variable {F₁ F₂ : Type*} [Field F₁] [Field F₂] {f : F₁ → F₂}

/-- **Problem 1 (a)**: `f(0) = 0`. -/
theorem problem1_a_zero (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) : f 0 = 0 := by
  have h := hf.map_add 0 0
  simp only [add_zero] at h
  -- `f(0) = f(0) + f(0)`
  linear_combination -h

/-- **Problem 1 (a)**: `f(1) = 1`: `f(1) = f(1 · 1) = f(1) · f(1)`, and `f(1) ≠ 0 = f(0)`. -/
theorem problem1_a_one (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) : f 1 = 1 := by
  have h := hf.map_mul 1 1
  simp only [mul_one] at h
  have h0 : f 1 ≠ 0 := by
    rw [← problem1_a_zero hf]; exact hf.one_one 1 0 one_ne_zero
  have : f 1 * (f 1 - 1) = 0 := by linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h0)

/-- **Problem 1 (a)**: `f(0) = 0` and `f(1) = 1`. -/
theorem problem1_a (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) :
    f 0 = 0 ∧ f 1 = 1 := ⟨problem1_a_zero hf, problem1_a_one hf⟩

/-- **Problem 1 (b)**: `f(-a) = -f(a)`, and `f(a⁻¹) = f(a)⁻¹` for `a ≠ 0`. -/
theorem problem1_b (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) :
    (∀ a, f (-a) = -f a) ∧ ∀ a, a ≠ 0 → f a⁻¹ = (f a)⁻¹ := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · have h := hf.map_add a (-a)
    rw [add_neg_cancel, problem1_a_zero hf] at h
    linear_combination -h
  · have h := hf.map_mul a a⁻¹
    rw [mul_inv_cancel₀ ha, problem1_a_one hf] at h
    exact eq_inv_of_mul_eq_one_right h.symm

/-- An isomorphism of fields as a Mathlib `RingEquiv`. -/
noncomputable def IsIsomorphism.toRingEquiv
    (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) : F₁ ≃+* F₂ :=
  RingEquiv.ofBijective
    ({ toFun := f
       map_one' := problem1_a_one hf
       map_mul' := hf.map_mul
       map_zero' := problem1_a_zero hf
       map_add' := hf.map_add } : F₁ →+* F₂)
    ⟨hf.injective, hf.surjective⟩

theorem IsIsomorphism.toRingEquiv_apply
    (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) (x : F₁) :
    hf.toRingEquiv x = f x := rfl

/-- **Problem 2 (a)**: if `x² + 1 = 0` has a solution in `F₁`, it has one in `F₂`. -/
theorem problem2_a (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f)
    (h : ∃ x : F₁, x * x + 1 = 0) : ∃ y : F₂, y * y + 1 = 0 := by
  obtain ⟨x, hx⟩ := h
  refine ⟨f x, ?_⟩
  rw [← hf.map_mul, ← problem1_a_one hf, ← hf.map_add, hx, problem1_a_zero hf]

/-- **Problem 2 (b)**: if every equation `xⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀ = 0` (coefficients in
`F₁`, `n ≥ 1`) has a root in `F₁`, then every such equation with coefficients in `F₂` has a root
in `F₂`. -/
theorem problem2_b (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f)
    (h : ∀ (n : ℕ), 0 < n → ∀ a : ℕ → F₁,
      ∃ x : F₁, x ^ n + ∑ i ∈ Finset.range n, a i * x ^ i = 0) :
    ∀ (n : ℕ), 0 < n → ∀ b : ℕ → F₂,
      ∃ y : F₂, y ^ n + ∑ i ∈ Finset.range n, b i * y ^ i = 0 := by
  intro n hn b
  -- the coefficients `aᵢ` with `f(aᵢ) = bᵢ`
  let a : ℕ → F₁ := fun i => hf.inv (b i)
  obtain ⟨x, hx⟩ := h n hn a
  refine ⟨f x, ?_⟩
  have e := congrArg hf.toRingEquiv hx
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, IsIsomorphism.toRingEquiv_apply,
    a, IsIsomorphism.apply_inv] at e
  exact e

/-- **Problem 2 (c)**: if `1 + ⋯ + 1` (`m` times) is `0` in `F₁`, the same is true in `F₂`. -/
theorem problem2_c (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) (m : ℕ)
    (h : ∑ _i ∈ Finset.range m, (1 : F₁) = 0) : ∑ _i ∈ Finset.range m, (1 : F₂) = 0 := by
  have e := congrArg hf.toRingEquiv h
  simpa only [map_sum, map_one, map_zero] using e

/-! ### Problem 2 (d): completeness is preserved -/

/-- A strictly increasing onto map between linearly ordered fields carries completeness
(least upper bounds) from `F₁` to `F₂`. -/
theorem complete_of_strictMono [LinearOrder F₁] [IsStrictOrderedRing F₁] [LinearOrder F₂]
    [IsStrictOrderedRing F₂] (hm : StrictMono f) (hs : Function.Surjective f)
    (hc : IsCompleteP (fun a : F₁ => 0 < a)) : IsCompleteP (fun a : F₂ => 0 < a) := by
  rw [isCompleteP_iff] at hc ⊢
  intro A hne hb
  obtain ⟨b, hb⟩ := hb
  obtain ⟨b', rfl⟩ := hs b
  obtain ⟨a, ha⟩ := hne
  obtain ⟨a', rfl⟩ := hs a
  obtain ⟨x, hx⟩ := hc (f ⁻¹' A) ⟨a', ha⟩ ⟨b', fun y hy => hm.le_iff_le.mp (hb hy)⟩
  refine ⟨f x, fun z hz => ?_, fun c hc => ?_⟩
  · obtain ⟨z', rfl⟩ := hs z
    exact hm.le_iff_le.mpr (hx.1 hz)
  · obtain ⟨c', rfl⟩ := hs c
    exact hm.le_iff_le.mpr (hx.2 fun y hy => hm.le_iff_le.mp (hc hy))

/-- `x ≺ y` (for positive elements `P`) in terms of `P`. -/
theorem opLt_iff_mem {F : Type*} [Field F] (P : F → Prop) (x y : F) :
    OpLt (· + ·) P x y ↔ P (y - x) := by
  rw [opLt_iff]; rfl

/-- An ordered isomorphism is strictly increasing for the orders induced by `P₁`, `P₂`. -/
theorem IsOrderedIsomorphism.strictMono {P₁ : F₁ → Prop} {P₂ : F₂ → Prop}
    (hP₁ : OrderedFieldP F₁ P₁) (hP₂ : OrderedFieldP F₂ P₂)
    (hf : IsOrderedIsomorphism (· + ·) (· * ·) P₁ (· + ·) (· * ·) P₂ f) :
    @StrictMono F₁ F₂ hP₁.toLinearOrder.toPreorder hP₂.toLinearOrder.toPreorder f := by
  intro x y h
  have h' := (hP₁.lt_iff x y).mp h
  exact (hP₂.lt_iff _ _).mpr ((opLt_iff_mem _ _ _).mp (hf.map_lt x y ((opLt_iff_mem _ _ _).mpr h')))

/-- **Problem 2 (d)**: if `F₁`, `F₂` are ordered fields, `f` is an isomorphism with
`f(x) ≺ f(y)` for `x ≺ y`, and `F₁` is complete, then `F₂` is complete. -/
theorem problem2_d {P₁ : F₁ → Prop} {P₂ : F₂ → Prop} (hP₁ : OrderedFieldP F₁ P₁)
    (hP₂ : OrderedFieldP F₂ P₂)
    (hf : IsOrderedIsomorphism (· + ·) (· * ·) P₁ (· + ·) (· * ·) P₂ f)
    (hc : IsCompleteP P₁) : IsCompleteP P₂ := by
  letI := hP₁.toLinearOrder
  haveI := hP₁.isStrictOrderedRing
  letI := hP₂.toLinearOrder
  haveI := hP₂.isStrictOrderedRing
  have e₁ : P₁ = fun a : F₁ => 0 < a := funext fun a => propext (hP₁.pos_iff a).symm
  have e₂ : P₂ = fun a : F₂ => 0 < a := funext fun a => propext (hP₂.pos_iff a).symm
  have hc' : IsCompleteP (fun a : F₁ => 0 < a) := e₁ ▸ hc
  have := complete_of_strictMono (hf.strictMono hP₁ hP₂) hf.surjective hc'
  rw [e₂]; exact this

/-- The inverse of an ordered isomorphism is an ordered isomorphism. -/
theorem IsOrderedIsomorphism.inverse {P₁ : F₁ → Prop} {P₂ : F₂ → Prop}
    (hP₁ : OrderedFieldP F₁ P₁) (hP₂ : OrderedFieldP F₂ P₂)
    (hf : IsOrderedIsomorphism (· + ·) (· * ·) P₁ (· + ·) (· * ·) P₂ f) :
    IsOrderedIsomorphism (· + ·) (· * ·) P₂ (· + ·) (· * ·) P₁ hf.inv := by
  refine { hf.toIsIsomorphism.inverse with map_lt := fun z w h => ?_ }
  letI := hP₁.toLinearOrder
  letI := hP₂.toLinearOrder
  have hm := hf.strictMono hP₁ hP₂
  rw [opLt_iff_mem, ← hP₂.lt_iff] at h
  rw [opLt_iff_mem, ← hP₁.lt_iff]
  rw [← hf.apply_inv z, ← hf.apply_inv w] at h
  exact hm.lt_iff_lt.mp h

end Fields

/-- **Problem 1, for fields given by abstract operations**: `f(0) = 0` and `f(1) = 1`. -/
theorem problem1_a_ops {F₁ F₂ : Type*} {add₁ mul₁ : F₁ → F₁ → F₁} {z₁ o₁ : F₁}
    {add₂ mul₂ : F₂ → F₂ → F₂} {z₂ o₂ : F₂} (h₁ : SpivakField add₁ mul₁ z₁ o₁)
    (h₂ : SpivakField add₂ mul₂ z₂ o₂) {f : F₁ → F₂}
    (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f) : f z₁ = z₂ ∧ f o₁ = o₂ := by
  letI := h₁.toField
  letI := h₂.toField
  exact problem1_a (f := f) hf

/-- **Problem 1 (b), for abstract operations**: `f(⊖a) = ⊖f(a)` (if `a ⊕ b = 0` then
`f(a) + f(b) = 0`) and `f(a⁻¹) = f(a)⁻¹` (if `a ⊙ b = 1` then `f(a) · f(b) = 1`). -/
theorem problem1_b_ops {F₁ F₂ : Type*} {add₁ mul₁ : F₁ → F₁ → F₁} {z₁ o₁ : F₁}
    {add₂ mul₂ : F₂ → F₂ → F₂} {z₂ o₂ : F₂} (h₁ : SpivakField add₁ mul₁ z₁ o₁)
    (h₂ : SpivakField add₂ mul₂ z₂ o₂) {f : F₁ → F₂}
    (hf : IsIsomorphism add₁ mul₁ add₂ mul₂ f) :
    (∀ a b, add₁ a b = z₁ → add₂ (f a) (f b) = z₂) ∧
      (∀ a b, mul₁ a b = o₁ → mul₂ (f a) (f b) = o₂) := by
  obtain ⟨e0, e1⟩ := problem1_a_ops h₁ h₂ hf
  exact ⟨fun a b h => by rw [← hf.map_add, h, e0], fun a b h => by rw [← hf.map_mul, h, e1]⟩

/-! ## Problem 4: uniqueness -/

/-- An isomorphism from `R` to `R` is the identity (Problem 3-17). -/
theorem real_iso_eq_id {f : ℝ → ℝ} (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f) :
    ∀ x, f x = x :=
  Chapter03.problem17 hf.map_add hf.map_mul ⟨1, by rw [problem1_a_one hf]; exact one_ne_zero⟩

/-- **Problem 4.** There is only one isomorphism from `R` to `F`: if `f`, `g` are
isomorphisms, then `g⁻¹ ∘ f` is an isomorphism from `R` to `R` (Problem 3 and the
inverse), hence the identity by Problem 3-17, so `f = g`.  (Condition (4) is not even
needed.) -/
theorem problem4 {F : Type*} [Field F] {f g : ℝ → F}
    (hf : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) f)
    (hg : IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) g) : f = g := by
  have h := real_iso_eq_id (problem3 hf hg.inverse)
  funext x
  have := congrArg g (h x)
  simp only [Function.comp, IsIsomorphism.apply_inv] at this
  exact this

/-- **Problem 4**, with the existence from the theorem: for a complete ordered field `F`
there is exactly one isomorphism (of ordered fields) from `R` to `F`. -/
theorem problem4_existsUnique {F : Type*} [Field F] {P : F → Prop} (hP : OrderedFieldP F P)
    (hc : IsCompleteP P) :
    ∃! f : ℝ → F, IsOrderedIsomorphism (· + ·) (· * ·) (fun a : ℝ => 0 < a) (· + ·) (· * ·) P f := by
  obtain ⟨f, hf⟩ := theorem1 hP hc
  exact ⟨f, hf, fun g hg => problem4 hg.toIsIsomorphism hf.toIsIsomorphism⟩

/-- **Corollary**: any two complete ordered fields are isomorphic (as ordered fields). -/
theorem complete_ordered_fields_isomorphic {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    {P₁ : F₁ → Prop} {P₂ : F₂ → Prop} (hP₁ : OrderedFieldP F₁ P₁) (hc₁ : IsCompleteP P₁)
    (hP₂ : OrderedFieldP F₂ P₂) (hc₂ : IsCompleteP P₂) :
    OrderedIsomorphic (· + ·) (· * ·) P₁ (· + ·) (· * ·) P₂ := by
  obtain ⟨f₁, hf₁⟩ := theorem1 hP₁ hc₁
  obtain ⟨f₂, hf₂⟩ := theorem1 hP₂ hc₂
  exact ⟨_, problem3_ordered (hf₁.inverse ((spivakOrderedField_iff _).mp (ofOrderedField ℝ)) hP₁) hf₂⟩

/-! ## Problem 5 -/

/-- **Problem 5.** Complex conjugation `a + bi ↦ a - bi` is an isomorphism from `C` to `C`
other than the identity. -/
theorem problem5 :
    IsIsomorphism (· + ·) (· * ·) (· + ·) (· * ·) (starRingEnd ℂ) ∧ ⇑(starRingEnd ℂ) ≠ id := by
  refine ⟨⟨fun x y h e => h (RingHom.injective _ e), fun z => ⟨starRingEnd ℂ z, by simp⟩,
    fun x y => map_add _ x y, fun x y => map_mul _ x y⟩, fun e => ?_⟩
  have := congrFun e Complex.I
  simp only [Complex.conj_I, id] at this
  have := congrArg Complex.im this
  simp at this
  norm_num at this

end Chapter30
end Spivak
