/-
# Spivak, *Calculus*, Chapter 25: Complex Numbers

Spivak's construction: a complex number is an ordered pair of reals (`SpivakComplex`,
notation `ℂₛ`) with `(a, b) + (c, d) = (a + c, b + d)` and
`(a, b) · (c, d) = (ac − bd, ad + bc)`.  We prove the field properties P1–P9 (and build the
`Field` instance), the convention `(a, 0) = a`, `i = (0, 1)`, `i² = −1`, `(a, b) = a + bi`, the
explicit inverse, the impossibility of P10–P12, conjugation and absolute value (`‖z‖`) with
**Theorem 1** (1)–(9) (including the strict triangle inequality proved in the text), the
isomorphism `toC : ℂₛ ≃+* ℂ`, polar form `r(cos θ + i sin θ)`, arguments (`IsArg`) and their
uniqueness mod `2π`, the product formula, **De Moivre's Theorem**, **Theorem 2** (exactly `n`
distinct `n`-th roots), the cube roots of `i` and of `2 + 11i`, the Fundamental Theorem of
Algebra (stated for `ℂₛ`), and the introduction's material on quadratic and cubic equations
(Cardano's formula, the example `x³ − 15x − 4 = 0`).
-/
import SpivakCalculus.Chapter15

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter25

open Real

noncomputable section

@[ext] structure SpivakComplex where
  re : ℝ
  im : ℝ

scoped notation "ℂₛ" => SpivakComplex

namespace SpivakComplex

instance : Zero ℂₛ := ⟨⟨0, 0⟩⟩
instance : One ℂₛ := ⟨⟨1, 0⟩⟩
instance : Add ℂₛ := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Mul ℂₛ := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : Neg ℂₛ := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : NatCast ℂₛ := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast ℂₛ := ⟨fun n => ⟨n, 0⟩⟩
instance : Inv ℂₛ := ⟨fun z => ⟨z.re / (z.re ^ 2 + z.im ^ 2), -z.im / (z.re ^ 2 + z.im ^ 2)⟩⟩

@[simp] theorem zero_re : (0 : ℂₛ).re = 0 := rfl
@[simp] theorem zero_im : (0 : ℂₛ).im = 0 := rfl
@[simp] theorem one_re : (1 : ℂₛ).re = 1 := rfl
@[simp] theorem one_im : (1 : ℂₛ).im = 0 := rfl
@[simp] theorem add_re (z w : ℂₛ) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : ℂₛ) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re (z w : ℂₛ) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : ℂₛ) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem neg_re (z : ℂₛ) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : ℂₛ) : (-z).im = -z.im := rfl
@[simp] theorem inv_re (z : ℂₛ) : z⁻¹.re = z.re / (z.re ^ 2 + z.im ^ 2) := rfl
@[simp] theorem inv_im (z : ℂₛ) : z⁻¹.im = -z.im / (z.re ^ 2 + z.im ^ 2) := rfl

theorem natCast_re' (n : ℕ) : (n : ℂₛ) = ⟨n, 0⟩ := rfl
theorem intCast_re' (n : ℤ) : (n : ℂₛ) = ⟨n, 0⟩ := rfl

theorem p1 (a b c : ℂₛ) : a + b + c = a + (b + c) := by ext <;> simp <;> ring
theorem p2 (a : ℂₛ) : a + 0 = a ∧ 0 + a = a := by constructor <;> ext <;> simp
theorem p3 (a : ℂₛ) : a + -a = 0 ∧ -a + a = 0 := by constructor <;> ext <;> simp
theorem p4 (a b : ℂₛ) : a + b = b + a := by ext <;> simp <;> ring
theorem p5 (a b c : ℂₛ) : a * b * c = a * (b * c) := by ext <;> simp <;> ring
theorem p6 (a : ℂₛ) : a * 1 = a ∧ 1 * a = a := by constructor <;> ext <;> simp
theorem p7 (a : ℂₛ) (h : a ≠ 0) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 := by
  have hs : a.re ^ 2 + a.im ^ 2 ≠ 0 := by
    intro h0
    apply h; ext
    · simp; nlinarith [sq_nonneg a.re, sq_nonneg a.im]
    · simp; nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  constructor <;> ext <;> simp <;> field_simp <;> ring
theorem p8 (a b : ℂₛ) : a * b = b * a := by ext <;> simp <;> ring
theorem p9 (a b c : ℂₛ) : a * (b + c) = a * b + a * c := by ext <;> simp <;> ring

instance : Field ℂₛ where
  add := (· + ·)
  add_assoc := p1
  zero := 0
  zero_add a := (p2 a).2
  add_zero a := (p2 a).1
  nsmul := nsmulRec
  add_comm := p4
  mul := (· * ·)
  left_distrib := p9
  right_distrib a b c := by rw [p8, p9, p8 c, p8 c]
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc := p5
  one := 1
  one_mul a := (p6 a).2
  mul_one a := (p6 a).1
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel a := (p3 a).2
  mul_comm := p8
  natCast_zero := by ext <;> simp [natCast_re']
  natCast_succ n := by ext <;> simp [natCast_re']
  intCast_ofNat n := by ext <;> simp [natCast_re', intCast_re']
  intCast_negSucc n := by
    ext <;> simp [natCast_re', intCast_re', Int.negSucc_eq]
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, fun h => by simpa using congrArg SpivakComplex.re h⟩
  mul_inv_cancel a h := (p7 a h).1
  inv_zero := by ext <;> simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp] theorem natCast_re (n : ℕ) : (n : ℂₛ).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : ℂₛ).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : (n : ℂₛ).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : ℂₛ).im = 0 := rfl
@[simp] theorem ofNat_re (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : ℂₛ).re = OfNat.ofNat n := rfl
@[simp] theorem ofNat_im (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : ℂₛ).im = 0 := rfl
@[simp] theorem sub_re (z w : ℂₛ) : (z - w).re = z.re - w.re := by
  show (z + -w).re = _; simp; ring
@[simp] theorem sub_im (z w : ℂₛ) : (z - w).im = z.im - w.im := by
  show (z + -w).im = _; simp; ring

instance : CharZero ℂₛ where
  cast_injective m n h := by simpa using congrArg SpivakComplex.re h


/-! ## Real numbers inside `ℂₛ`: the convention `(a, 0) = a` -/

/-- The complex number `(a, 0)`, denoted simply `a`. -/
@[coe] def ofReal (a : ℝ) : ℂₛ := ⟨a, 0⟩

instance : Coe ℝ ℂₛ := ⟨ofReal⟩

@[simp] theorem ofReal_re (a : ℝ) : (a : ℂₛ).re = a := rfl
@[simp] theorem ofReal_im (a : ℝ) : (a : ℂₛ).im = 0 := rfl

/-- `(a, 0) + (b, 0) = (a + b, 0)`. -/
theorem ofReal_add (a b : ℝ) : ((a + b : ℝ) : ℂₛ) = a + b := by ext <;> simp

/-- `(a, 0) · (b, 0) = (a · b, 0)`. -/
theorem ofReal_mul (a b : ℝ) : ((a * b : ℝ) : ℂₛ) = a * b := by ext <;> simp

theorem ofReal_injective : Function.Injective ofReal := fun a b h => by
  simpa using congrArg SpivakComplex.re h

@[simp] theorem ofReal_inj {a b : ℝ} : (a : ℂₛ) = b ↔ a = b := ofReal_injective.eq_iff

@[simp] theorem ofReal_mul_re (a : ℝ) (z : ℂₛ) : ((a : ℂₛ) * z).re = a * z.re := by simp [mul_re]
@[simp] theorem ofReal_mul_im (a : ℝ) (z : ℂₛ) : ((a : ℂₛ) * z).im = a * z.im := by simp [mul_im]

@[simp] theorem ofReal_zero : ((0 : ℝ) : ℂₛ) = 0 := rfl
@[simp] theorem ofReal_one : ((1 : ℝ) : ℂₛ) = 1 := rfl

/-- The embedding `a ↦ (a, 0)` as a ring homomorphism. -/
def ofRealHom : ℝ →+* ℂₛ where
  toFun := ofReal
  map_one' := rfl
  map_mul' := ofReal_mul
  map_zero' := rfl
  map_add' := ofReal_add

@[simp] theorem ofRealHom_apply (a : ℝ) : ofRealHom a = a := rfl

@[simp] theorem ofReal_neg (a : ℝ) : ((-a : ℝ) : ℂₛ) = -a := map_neg ofRealHom a
@[simp] theorem ofReal_sub (a b : ℝ) : ((a - b : ℝ) : ℂₛ) = a - b := map_sub ofRealHom a b
theorem ofReal_pow (a : ℝ) (n : ℕ) : ((a ^ n : ℝ) : ℂₛ) = (a : ℂₛ) ^ n :=
  map_pow ofRealHom a n
theorem ofReal_inv (a : ℝ) : ((a⁻¹ : ℝ) : ℂₛ) = (a : ℂₛ)⁻¹ := map_inv₀ ofRealHom a
theorem ofReal_div (a b : ℝ) : ((a / b : ℝ) : ℂₛ) = a / b := map_div₀ ofRealHom a b
@[simp] theorem ofReal_natCast (n : ℕ) : ((n : ℝ) : ℂₛ) = n := map_natCast ofRealHom n
@[simp] theorem ofReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : ℝ) : ℂₛ) = OfNat.ofNat n := map_ofNat ofRealHom n

@[simp] theorem pow_re_im_aux (z : ℂₛ) : z ^ 2 = z * z := sq z

/-- **Definition.** `i = (0, 1)`. -/
def I : ℂₛ := ⟨0, 1⟩

@[simp] theorem I_re : I.re = 0 := rfl
@[simp] theorem I_im : I.im = 1 := rfl

/-- `i · i = (−1, 0) = −1`. -/
theorem I_mul_I : I * I = -1 := by ext <;> simp

/-- `i² = −1`. -/
theorem I_sq : I ^ 2 = -1 := by rw [sq, I_mul_I]

/-- `(a, b) = (a, 0) + (b, 0) · (0, 1) = a + bi`. -/
theorem mk_eq_add_mul_I (a b : ℝ) : (⟨a, b⟩ : ℂₛ) = a + b * I := by ext <;> simp

theorem re_add_im (z : ℂₛ) : (z.re : ℂₛ) + z.im * I = z := by ext <;> simp

/-- `z = 0` iff both parts vanish. -/
theorem eq_zero_iff (z : ℂₛ) : z = 0 ↔ z.re = 0 ∧ z.im = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; ext <;> simp [h1, h2]

theorem normSq_pos {z : ℂₛ} (h : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
  rcases (not_and_or.mp (mt (eq_zero_iff z).mpr h)) with h1 | h1
  · have := pow_pos (abs_pos.mpr h1) 2; rw [sq_abs] at this; nlinarith [sq_nonneg z.im]
  · have := pow_pos (abs_pos.mpr h1) 2; rw [sq_abs] at this; nlinarith [sq_nonneg z.re]

/-- The multiplicative inverse of `(a, b) ≠ (0, 0)` is `(a/(a²+b²), −b/(a²+b²))`. -/
theorem inv_mk (a b : ℝ) : (⟨a, b⟩ : ℂₛ)⁻¹ = ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)⟩ := rfl

/-- The inverse can be found by solving `ax − by = 1`, `bx + ay = 0`: this system has the
unique solution `x = a/(a²+b²)`, `y = −b/(a²+b²)`. -/
theorem inv_equations {a b : ℝ} (h : (⟨a, b⟩ : ℂₛ) ≠ 0) (x y : ℝ) :
    (a * x - b * y = 1 ∧ b * x + a * y = 0) ↔
      (x = a / (a ^ 2 + b ^ 2) ∧ y = -b / (a ^ 2 + b ^ 2)) := by
  have hs : a ^ 2 + b ^ 2 ≠ 0 := (normSq_pos h).ne'
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · field_simp; linear_combination a * h1 + b * h2
    · field_simp; linear_combination -b * h1 + a * h2
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- `1/(a + bi) = (a − bi)/(a² + b²)`. -/
theorem one_div_eq {a b : ℝ} (h : (a : ℂₛ) + b * I ≠ 0) :
    1 / ((a : ℂₛ) + b * I) = ((a : ℂₛ) - b * I) / ((a ^ 2 + b ^ 2 : ℝ) : ℂₛ) := by
  rw [← mk_eq_add_mul_I] at h ⊢
  have hs : a ^ 2 + b ^ 2 ≠ 0 := (normSq_pos h).ne'
  rw [div_eq_div_iff h (fun h0 => hs (by simpa using congrArg SpivakComplex.re h0))]
  ext <;> simp <;> ring

/-- Example from the text: `(1 + 2i) · (3 + 1i) = 1 + 7i`. -/
theorem example_mul : (1 + 2 * I) * (3 + 1 * I) = 1 + 7 * I := by
  ext <;> norm_num

/-- Example from the text: `15/(6 + 3i) = (90 − 45i)/(36 + 9)`. -/
theorem example_div : (15 : ℂₛ) / (6 + 3 * I) = (90 - 45 * I) / (36 + 9) := by
  have h1 : (6 + 3 * I : ℂₛ) ≠ 0 := fun h => by
    have := congrArg SpivakComplex.re h; norm_num at this
  have h2 : (36 + 9 : ℂₛ) ≠ 0 := by norm_num
  rw [div_eq_div_iff h1 h2]
  ext <;> norm_num

/-- `(a + bi) + (c + di) = (a + c) + (b + d)i`. -/
theorem add_formula (a b c d : ℝ) :
    ((a : ℂₛ) + b * I) + ((c : ℂₛ) + d * I) = ((a + c : ℝ) : ℂₛ) + ((b + d : ℝ) : ℂₛ) * I := by
  ext <;> simp

/-- `(a + bi) · (c + di) = (ac − bd) + (ad + bc)i`. -/
theorem mul_formula (a b c d : ℝ) :
    ((a : ℂₛ) + b * I) * ((c : ℂₛ) + d * I) =
      ((a * c - b * d : ℝ) : ℂₛ) + ((a * d + b * c : ℝ) : ℂₛ) * I := by
  ext <;> simp

/-- If `z = 0` or `w = 0` then `z · w = 0`. -/
theorem mul_eq_zero_of {z w : ℂₛ} (h : z = 0 ∨ w = 0) : z * w = 0 := by
  rcases h with rfl | rfl <;> simp

/-- **P10–P12 have no analogue:** there is no set `P` of complex numbers satisfying the
trichotomy law and closed under addition and multiplication. -/
theorem no_positive_set :
    ¬ ∃ P : Set ℂₛ,
      (∀ a : ℂₛ, (a = 0 ∧ a ∉ P ∧ -a ∉ P) ∨ (a ≠ 0 ∧ a ∈ P ∧ -a ∉ P) ∨
        (a ≠ 0 ∧ a ∉ P ∧ -a ∈ P)) ∧
      (∀ a ∈ P, ∀ b ∈ P, a + b ∈ P) ∧ (∀ a ∈ P, ∀ b ∈ P, a * b ∈ P) := by
  rintro ⟨P, h10, h11, h12⟩
  have sq_mem : ∀ a : ℂₛ, a ≠ 0 → a * a ∈ P := by
    intro a ha
    rcases h10 a with h | h | h
    · exact absurd h.1 ha
    · exact h12 _ h.2.1 _ h.2.1
    · have := h12 _ h.2.2 _ h.2.2; simpa using this
  have hI : I ≠ 0 := fun h => by simpa using congrArg SpivakComplex.im h
  have h1 : (1 : ℂₛ) ∈ P := by simpa using sq_mem 1 one_ne_zero
  have hm1 : (-1 : ℂₛ) ∈ P := by rw [← I_mul_I]; exact sq_mem I hI
  rcases h10 1 with h | h | h
  · exact one_ne_zero h.1
  · exact h.2.2 hm1
  · exact h.2.1 h1

/-- `1 + 1 ≠ 0` in `ℂₛ`: `(1, 0) + (1, 0) = (2, 0) ≠ (0, 0)`. -/
theorem one_add_one_ne_zero : (1 : ℂₛ) + 1 ≠ 0 := fun h => by
  have := congrArg SpivakComplex.re h; norm_num at this

/-! ## Conjugate and absolute value -/

/-- **Definition.** The conjugate `z̄ = x − iy` of `z = x + iy`. -/
def conj (z : ℂₛ) : ℂₛ := ⟨z.re, -z.im⟩

/-- **Definition.** The absolute value `|z| = √(x² + y²)` (written `‖z‖`). -/
instance : Norm ℂₛ := ⟨fun z => √(z.re ^ 2 + z.im ^ 2)⟩

@[simp] theorem conj_re (z : ℂₛ) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : ℂₛ) : (conj z).im = -z.im := rfl

theorem norm_def (z : ℂₛ) : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := rfl

theorem conj_eq (x y : ℝ) : conj ((x : ℂₛ) + y * I) = (x : ℂₛ) - y * I := by
  ext <;> simp

theorem norm_nonneg' (z : ℂₛ) : 0 ≤ ‖z‖ := Real.sqrt_nonneg _

theorem norm_sq_eq (z : ℂₛ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [norm_def, Real.sq_sqrt (by positivity)]

theorem norm_eq_zero_iff {z : ℂₛ} : ‖z‖ = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := norm_sq_eq z
    rw [h] at h2
    rw [eq_zero_iff]; constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · rintro rfl; simp [norm_def]

theorem norm_pos {z : ℂₛ} (h : z ≠ 0) : 0 < ‖z‖ :=
  lt_of_le_of_ne (norm_nonneg' z) (Ne.symm (mt norm_eq_zero_iff.mp h))

/-- The absolute-value notation is consistent with that for real numbers. -/
theorem norm_ofReal (a : ℝ) : ‖(a : ℂₛ)‖ = |a| := by
  simp [norm_def, Real.sqrt_sq_eq_abs]

theorem norm_I : ‖I‖ = 1 := by simp [norm_def]

/-- **Theorem 1 (1).** `z̄̄ = z`. -/
theorem theorem1_1 (z : ℂₛ) : conj (conj z) = z := by ext <;> simp

/-- **Theorem 1 (2).** `z̄ = z` iff `z` is real. -/
theorem theorem1_2 (z : ℂₛ) : conj z = z ↔ ∃ a : ℝ, z = a := by
  constructor
  · intro h
    have := congrArg SpivakComplex.im h
    simp at this
    exact ⟨z.re, by ext <;> simp; linarith⟩
  · rintro ⟨a, rfl⟩; ext <;> simp

/-- **Theorem 1 (3).** `(z + w)‾ = z̄ + w̄`. -/
theorem theorem1_3 (z w : ℂₛ) : conj (z + w) = conj z + conj w := by
  ext <;> simp; ring

/-- **Theorem 1 (5).** `(z · w)‾ = z̄ · w̄`. -/
theorem theorem1_5 (z w : ℂₛ) : conj (z * w) = conj z * conj w := by
  ext <;> simp; ring

theorem conj_zero : conj 0 = 0 := by ext <;> simp
theorem conj_one : conj 1 = 1 := by ext <;> simp

/-- **Theorem 1 (4).** `(−z)‾ = −z̄`, by Spivak's trick `0 = 0̄ = (z + (−z))‾ = z̄ + (−z)‾`. -/
theorem theorem1_4 (z : ℂₛ) : conj (-z) = -conj z := by
  have h : conj z + conj (-z) = 0 := by rw [← theorem1_3, add_neg_cancel, conj_zero]
  linear_combination h

/-- **Theorem 1 (6).** `(z⁻¹)‾ = (z̄)⁻¹` for `z ≠ 0`, by the same trick. -/
theorem theorem1_6 {z : ℂₛ} (hz : z ≠ 0) : conj (z⁻¹) = (conj z)⁻¹ := by
  have h : conj z * conj (z⁻¹) = 1 := by rw [← theorem1_5, mul_inv_cancel₀ hz, conj_one]
  exact eq_inv_of_mul_eq_one_right h

/-- **Theorem 1 (7).** `|z|² = z · z̄`. -/
theorem theorem1_7 (z : ℂₛ) : ((‖z‖ ^ 2 : ℝ) : ℂₛ) = z * conj z := by
  rw [norm_sq_eq]; ext <;> simp <;> ring

/-- **Theorem 1 (8).** `|z · w| = |z| · |w|`. -/
theorem theorem1_8 (z w : ℂₛ) : ‖z * w‖ = ‖z‖ * ‖w‖ := by
  rw [norm_def, norm_def, norm_def, ← Real.sqrt_mul (by positivity)]
  congr 1; simp; ring

/-- `w z̄ + z w̄` is real. -/
theorem cross_real (z w : ℂₛ) :
    conj (w * conj z + z * conj w) = w * conj z + z * conj w := by
  rw [theorem1_3, theorem1_5, theorem1_5, theorem1_1, theorem1_1]; ring

theorem cross_eq (z w : ℂₛ) :
    w * conj z + z * conj w = ((2 * (z.re * w.re + z.im * w.im) : ℝ) : ℂₛ) := by
  ext <;> simp <;> ring

/-- Spivak's identity `(∗)`: `|z − λw|² = λ²|w|² + |z|² − λ(w z̄ + z w̄)`. -/
theorem norm_sub_smul_sq (z w : ℂₛ) (l : ℝ) :
    ((‖z - l * w‖ ^ 2 : ℝ) : ℂₛ) =
      (l : ℂₛ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂₛ) + ((‖z‖ ^ 2 : ℝ) : ℂₛ) -
        l * (w * conj z + z * conj w) := by
  rw [theorem1_7, theorem1_7, theorem1_7]; ext <;> simp <;> ring

/-- Cauchy–Schwarz in coordinates. -/
theorem cauchy_schwarz (z w : ℂₛ) : z.re * w.re + z.im * w.im ≤ ‖z‖ * ‖w‖ := by
  have key : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq, norm_sq_eq]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have := mul_nonneg (norm_nonneg' z) (norm_nonneg' w)
  nlinarith

theorem norm_add_sq (z w : ℂₛ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z.re * w.re + z.im * w.im) := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq]; simp; ring

/-- **Theorem 1 (9).** `|z + w| ≤ |z| + |w|`. -/
theorem theorem1_9 (z w : ℂₛ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  have h1 := norm_add_sq z w
  have h2 := cauchy_schwarz z w
  have h3 := norm_nonneg' (z + w)
  have h4 := norm_nonneg' z
  have h5 := norm_nonneg' w
  nlinarith

/-- The strict form proved in the text: if `w ≠ 0` and `z ≠ λw` for every real `λ`, then
`|z + w| < |z| + |w|`. -/
theorem theorem1_9_strict {z w : ℂₛ} (hw : w ≠ 0) (h : ∀ l : ℝ, z ≠ l * w) :
    ‖z + w‖ < ‖z‖ + ‖w‖ := by
  have hs := normSq_pos hw
  have hcross : z.re * w.im - z.im * w.re ≠ 0 := by
    intro hc
    apply h ((z.re * w.re + z.im * w.im) / (w.re ^ 2 + w.im ^ 2))
    ext
    · simp; field_simp; linear_combination w.im * hc
    · simp; field_simp; linear_combination (-w.re) * hc
  have key : (z.re * w.re + z.im * w.im) ^ 2 < (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq, norm_sq_eq]
    have := pow_pos (abs_pos.mpr hcross) 2
    rw [sq_abs] at this
    nlinarith
  have hp := mul_nonneg (norm_nonneg' z) (norm_nonneg' w)
  have hlt : z.re * w.re + z.im * w.im < ‖z‖ * ‖w‖ := by nlinarith
  have h1 := norm_add_sq z w
  have h3 := norm_nonneg' (z + w)
  have h4 := norm_nonneg' z
  have h5 := norm_nonneg' w
  nlinarith

/-- Equality in (9) when `z = λw` with `λ ≥ 0`. -/
theorem theorem1_9_eq {w : ℂₛ} {l : ℝ} (hl : 0 ≤ l) : ‖l * w + w‖ = ‖(l : ℂₛ) * w‖ + ‖w‖ := by
  have : (l : ℂₛ) * w + w = ((l + 1 : ℝ) : ℂₛ) * w := by rw [ofReal_add, ofReal_one]; ring
  rw [this, theorem1_8, theorem1_8, norm_ofReal, norm_ofReal, abs_of_nonneg hl,
    abs_of_nonneg (by linarith)]
  ring

/-- Conjugation as a ring homomorphism. -/
def conjHom : ℂₛ →+* ℂₛ where
  toFun := conj
  map_one' := conj_one
  map_mul' := theorem1_5
  map_zero' := conj_zero
  map_add' := theorem1_3

@[simp] theorem conjHom_apply (z : ℂₛ) : conjHom z = conj z := rfl

theorem conj_pow (z : ℂₛ) (n : ℕ) : conj (z ^ n) = conj z ^ n := map_pow conjHom z n

@[simp] theorem conj_ofReal (a : ℝ) : conj a = a := by ext <;> simp

theorem norm_pow (z : ℂₛ) (n : ℕ) : ‖z ^ n‖ = ‖z‖ ^ n := by
  induction n with
  | zero => simp [norm_def]
  | succ n ih => rw [pow_succ, theorem1_8, ih, pow_succ]

theorem norm_inv (z : ℂₛ) : ‖z⁻¹‖ = ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [norm_def]
  · have := theorem1_8 z z⁻¹
    rw [mul_inv_cancel₀ hz] at this
    have h1 : ‖(1 : ℂₛ)‖ = 1 := by simp [norm_def]
    rw [h1] at this
    exact eq_inv_of_mul_eq_one_right this.symm

theorem norm_neg (z : ℂₛ) : ‖-z‖ = ‖z‖ := by simp [norm_def]

theorem norm_conj (z : ℂₛ) : ‖conj z‖ = ‖z‖ := by simp [norm_def]

/-- Addition is the parallelogram rule: `0, z, z + w, w` are the vertices of a
parallelogram (opposite sides are translates of each other). -/
theorem parallelogram (z w : ℂₛ) : (z + w) - z = w - 0 ∧ (z + w) - w = z - 0 := by
  constructor <;> ring

/-! ## The isomorphism with Mathlib's `ℂ` -/

/-- `ℂₛ ≅ ℂ`, `(a, b) ↦ a + bi`. -/
def toC : ℂₛ ≃+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv z := rfl
  right_inv z := rfl
  map_mul' z w := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp

@[simp] theorem toC_re (z : ℂₛ) : (toC z).re = z.re := rfl
@[simp] theorem toC_im (z : ℂₛ) : (toC z).im = z.im := rfl
@[simp] theorem toC_ofReal (a : ℝ) : toC a = (a : ℂ) := by apply Complex.ext <;> simp
@[simp] theorem toC_I : toC I = Complex.I := by apply Complex.ext <;> simp
theorem toC_conj (z : ℂₛ) : toC (conj z) = (starRingEnd ℂ) (toC z) := by
  apply Complex.ext <;> simp
theorem toC_norm (z : ℂₛ) : ‖toC z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, norm_def]; simp; ring_nf

/-- `ℂₛ` is algebraically closed (transported from Mathlib's `ℂ`). -/
instance : IsAlgClosed ℂₛ := IsAlgClosed.of_ringEquiv ℂ ℂₛ toC.symm

/-! ## Polar form, arguments, De Moivre -/

/-- `cos θ + i sin θ = (cos θ, sin θ)`. -/
def cis (θ : ℝ) : ℂₛ := ⟨Real.cos θ, Real.sin θ⟩

@[simp] theorem cis_re (θ : ℝ) : (cis θ).re = Real.cos θ := rfl
@[simp] theorem cis_im (θ : ℝ) : (cis θ).im = Real.sin θ := rfl

theorem cis_eq (θ : ℝ) : cis θ = (Real.cos θ : ℂₛ) + I * (Real.sin θ : ℂₛ) := by
  ext <;> simp

theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := by simp [norm_def, Real.cos_sq_add_sin_sq]

theorem cis_ne_zero (θ : ℝ) : cis θ ≠ 0 := fun h => by
  have := norm_cis θ; rw [h] at this; simp [norm_def] at this

theorem cis_zero : cis 0 = 1 := by ext <;> simp

theorem toC_cis (θ : ℝ) : toC (cis θ) = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `(cos θ + i sin θ)(cos φ + i sin φ) = cos(θ + φ) + i sin(θ + φ)`. -/
theorem cis_mul (θ φ : ℝ) : cis θ * cis φ = cis (θ + φ) := by
  ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

theorem cis_pow (θ : ℝ) (n : ℕ) : cis θ ^ n = cis (n * θ) := by
  induction n with
  | zero => simp [cis_zero]
  | succ n ih => rw [pow_succ, ih, cis_mul]; congr 1; push_cast; ring

theorem cis_add_int (θ : ℝ) (k : ℤ) : cis (θ + 2 * k * π) = cis θ := by
  ext
  · simp only [cis_re]
    have := Real.cos_add_int_mul_two_pi θ k; rw [← this]; ring_nf
  · simp only [cis_im]
    have := Real.sin_add_int_mul_two_pi θ k; rw [← this]; ring_nf

/-- `cos θ + i sin θ = cos φ + i sin φ` iff `θ − φ` is an integer multiple of `2π`. -/
theorem cis_eq_cis_iff (θ φ : ℝ) : cis θ = cis φ ↔ ∃ k : ℤ, θ = φ + 2 * k * π := by
  constructor
  · intro h
    have h1 := congrArg SpivakComplex.re h
    have h2 := congrArg SpivakComplex.im h
    simp at h1 h2
    have : Real.cos (θ - φ) = 1 := by
      rw [Real.cos_sub, h1, h2]; nlinarith [Real.cos_sq_add_sin_sq φ]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp this
    exact ⟨n, by linarith⟩
  · rintro ⟨k, rfl⟩; exact cis_add_int φ k

/-- `z = |z| · (z/|z|)` with `|z/|z|| = 1`. -/
theorem eq_norm_mul_unit {z : ℂₛ} (hz : z ≠ 0) :
    z = (‖z‖ : ℂₛ) * (z / (‖z‖ : ℂₛ)) ∧ ‖z / (‖z‖ : ℂₛ)‖ = 1 := by
  have hn : (‖z‖ : ℂₛ) ≠ 0 := by rw [Ne, ← ofReal_zero, ofReal_inj]; exact (norm_pos hz).ne'
  refine ⟨by field_simp, ?_⟩
  rw [div_eq_mul_inv, theorem1_8, norm_inv, norm_ofReal, abs_of_pos (norm_pos hz),
    mul_inv_cancel₀ (norm_pos hz).ne']

/-- Every complex number of absolute value `1` is `cos θ + i sin θ` for some `θ`. -/
theorem unit_eq_cis {a : ℂₛ} (ha : ‖a‖ = 1) : ∃ θ : ℝ, a = cis θ := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp [norm_def] at ha
  have hc : toC a ≠ 0 := fun h => ha0 (toC.injective (by rw [h, map_zero]))
  refine ⟨Complex.arg (toC a), ?_⟩
  ext
  · simp [Complex.cos_arg hc, toC_norm, ha]
  · simp [Complex.sin_arg, toC_norm, ha]

/-- **Definition.** `θ` is an argument of `z` if `z ≠ 0` and `z = |z|(cos θ + i sin θ)`. -/
def IsArg (z : ℂₛ) (θ : ℝ) : Prop := z ≠ 0 ∧ z = (‖z‖ : ℂₛ) * cis θ

theorem norm_ofReal_mul_cis {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖(r : ℂₛ) * cis θ‖ = r := by
  rw [theorem1_8, norm_ofReal, norm_cis, abs_of_pos hr, mul_one]

/-- Every nonzero `z` can be written `r(cos θ + i sin θ)` with `r > 0`. -/
theorem polar_exists {z : ℂₛ} (hz : z ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ θ : ℝ, z = (r : ℂₛ) * cis θ := by
  obtain ⟨h1, h2⟩ := eq_norm_mul_unit hz
  obtain ⟨θ, hθ⟩ := unit_eq_cis h2
  exact ⟨‖z‖, norm_pos hz, θ, by rw [← hθ]; exact h1⟩

/-- The number `r` is unique: it equals `|z|`. -/
theorem polar_r_unique {z : ℂₛ} {r θ : ℝ} (hr : 0 < r) (h : z = (r : ℂₛ) * cis θ) :
    r = ‖z‖ := by rw [h, norm_ofReal_mul_cis hr]

theorem isArg_of_polar {z : ℂₛ} {r θ : ℝ} (hr : 0 < r) (h : z = (r : ℂₛ) * cis θ) :
    IsArg z θ := by
  refine ⟨?_, ?_⟩
  · rw [h]; exact mul_ne_zero (by rw [Ne, ← ofReal_zero, ofReal_inj]; exact hr.ne')
      (cis_ne_zero θ)
  · rw [← polar_r_unique hr h]; exact h

/-- Every nonzero complex number has an argument. -/
theorem exists_isArg {z : ℂₛ} (hz : z ≠ 0) : ∃ θ, IsArg z θ := by
  obtain ⟨r, hr, θ, h⟩ := polar_exists hz
  exact ⟨θ, isArg_of_polar hr h⟩

/-- If `θ₀` is an argument of `z`, the arguments are exactly `θ₀ + 2kπ`, `k ∈ ℤ`. -/
theorem isArg_iff {z : ℂₛ} {θ₀ : ℝ} (h : IsArg z θ₀) (θ : ℝ) :
    IsArg z θ ↔ ∃ k : ℤ, θ = θ₀ + 2 * k * π := by
  have hn : (‖z‖ : ℂₛ) ≠ 0 := by
    rw [Ne, ← ofReal_zero, ofReal_inj]; exact (norm_pos h.1).ne'
  constructor
  · rintro ⟨_, h2⟩
    rw [← cis_eq_cis_iff]
    have := h2.symm.trans h.2
    exact mul_left_cancel₀ hn this
  · rintro ⟨k, rfl⟩
    exact ⟨h.1, by rw [cis_add_int]; exact h.2⟩

/-- The identification with Mathlib: `Complex.arg` of the corresponding complex number
is an argument. -/
theorem isArg_arg {z : ℂₛ} (hz : z ≠ 0) : IsArg z (Complex.arg (toC z)) := by
  have hc : toC z ≠ 0 := fun h => hz (toC.injective (by rw [h, map_zero]))
  refine ⟨hz, ?_⟩
  have hp := norm_pos hz
  ext
  · simp [Complex.cos_arg hc, toC_norm]; field_simp
  · simp [Complex.sin_arg, toC_norm]; field_simp

/-- If `x > 0`, `arctan (y/x)` is an argument of `x + iy`. -/
theorem isArg_arctan {x y : ℝ} (hx : 0 < x) : IsArg ⟨x, y⟩ (Real.arctan (y / x)) := by
  have hz : (⟨x, y⟩ : ℂₛ) ≠ 0 := fun h => by
    have := congrArg SpivakComplex.re h; simp at this; linarith
  refine ⟨hz, ?_⟩
  have hs : √(x ^ 2 + y ^ 2) = x * √(1 + (y / x) ^ 2) := by
    rw [show x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hx.le]
  have hp : 0 < √(1 + (y / x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  ext
  · simp only [ofReal_mul_re, cis_re, Real.cos_arctan, norm_def, hs]
    field_simp
  · simp only [ofReal_mul_im, cis_im, Real.sin_arctan, norm_def, hs]
    field_simp

/-- If `x = 0` and `y > 0`, `π/2` is an argument of `x + iy`. -/
theorem isArg_pi_div_two {y : ℝ} (hy : 0 < y) : IsArg ⟨0, y⟩ (π / 2) := by
  refine ⟨fun h => by have := congrArg SpivakComplex.im h; simp at this; linarith, ?_⟩
  ext <;> simp [norm_def, Real.sqrt_sq hy.le]

/-- If `x = 0` and `y < 0`, `3π/2` is an argument of `x + iy`. -/
theorem isArg_three_pi_div_two {y : ℝ} (hy : y < 0) : IsArg ⟨0, y⟩ (3 * π / 2) := by
  refine ⟨fun h => by have := congrArg SpivakComplex.im h; simp at this; linarith, ?_⟩
  have h1 : Real.cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two]; simp
  have h2 : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  ext <;> simp [norm_def, h1, h2, Real.sqrt_sq_eq_abs, abs_of_neg hy]

/-- The product formula `r(cos θ + i sin θ) · s(cos φ + i sin φ) = rs(cos(θ+φ) + i sin(θ+φ))`. -/
theorem mul_polar (r s θ φ : ℝ) :
    ((r : ℂₛ) * cis θ) * ((s : ℂₛ) * cis φ) = ((r * s : ℝ) : ℂₛ) * cis (θ + φ) := by
  rw [← cis_mul, ofReal_mul]; ring

/-- The absolute value of a product is the product of the absolute values, and the sum of
arguments of the factors is an argument of the product. -/
theorem isArg_mul {z w : ℂₛ} {θ φ : ℝ} (hz : IsArg z θ) (hw : IsArg w φ) :
    ‖z * w‖ = ‖z‖ * ‖w‖ ∧ IsArg (z * w) (θ + φ) := by
  refine ⟨theorem1_8 z w, ?_⟩
  apply isArg_of_polar (mul_pos (norm_pos hz.1) (norm_pos hw.1))
  have e1 : z = (‖z‖ : ℂₛ) * cis θ := hz.2
  have e2 : w = (‖w‖ : ℂₛ) * cis φ := hw.2
  calc z * w = ((‖z‖ : ℂₛ) * cis θ) * ((‖w‖ : ℂₛ) * cis φ) := by rw [← e1, ← e2]
    _ = _ := mul_polar _ _ _ _

/-- **De Moivre's Theorem.** `zⁿ = |z|ⁿ(cos nθ + i sin nθ)` for any argument `θ` of `z`. -/
theorem de_moivre {z : ℂₛ} {θ : ℝ} (hz : IsArg z θ) (n : ℕ) :
    z ^ n = ((‖z‖ ^ n : ℝ) : ℂₛ) * cis (n * θ) := by
  induction n with
  | zero => simp [cis_zero]
  | succ n ih =>
    rw [pow_succ, ih]
    have e : z = (‖z‖ : ℂₛ) * cis θ := hz.2
    calc ((‖z‖ ^ n : ℝ) : ℂₛ) * cis (n * θ) * z
        = ((‖z‖ ^ n : ℝ) : ℂₛ) * cis (n * θ) * ((‖z‖ : ℂₛ) * cis θ) := by rw [← e]
      _ = _ := by rw [mul_polar, ← pow_succ]; congr 2; push_cast; ring

/-! ## Theorem 2: `n`-th roots -/

/-- The `k`-th root `ⁿ√s (cos θₖ + i sin θₖ)`, `θₖ = φ/n + 2kπ/n`. -/
def rootK (s φ : ℝ) (n : ℕ) (k : ℤ) : ℂₛ :=
  ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂₛ) * cis (φ / n + 2 * k * π / n)

theorem rootK_pow {w : ℂₛ} {φ : ℝ} (hw : IsArg w φ) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    rootK ‖w‖ φ n k ^ n = w := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [rootK, mul_pow, cis_pow, ← ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg' w), inv_mul_cancel₀ hnr, Real.rpow_one]
  rw [show (n : ℝ) * (φ / n + 2 * k * π / n) = φ + 2 * k * π by field_simp, cis_add_int]
  exact hw.2.symm

theorem rootK_mod {s φ : ℝ} {n : ℕ} (hn : 0 < n) (k : ℤ) :
    rootK s φ n k = rootK s φ n (k % n) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold rootK
  congr 1
  have hk : k = n * (k / n) + k % n := (Int.mul_ediv_add_emod k n).symm
  conv_lhs => rw [hk]
  rw [show φ / n + 2 * ((n * (k / n) + k % n : ℤ) : ℝ) * π / n =
      (φ / n + 2 * ((k % n : ℤ) : ℝ) * π / n) + 2 * ((k / n : ℤ) : ℝ) * π by
    push_cast; field_simp; ring, cis_add_int]

theorem rootK_injOn {s φ : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    Set.InjOn (fun k : ℕ => rootK s φ n k) (Finset.range n : Set ℕ) := by
  intro j hj k hk h
  simp only [Finset.coe_range, Set.mem_Iio] at hj hk
  have hr : ((s ^ ((n : ℝ)⁻¹) : ℝ) : ℂₛ) ≠ 0 := by
    rw [Ne, ← ofReal_zero, ofReal_inj]; exact (Real.rpow_pos_of_pos hs _).ne'
  have hc := mul_left_cancel₀ hr h
  obtain ⟨m, hm⟩ := (cis_eq_cis_iff _ _).mp hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hjk : ((j : ℤ) : ℝ) - (k : ℤ) = m * n := by
    field_simp at hm
    push_cast at hm ⊢
    nlinarith [Real.pi_pos]
  have hjk' : (j : ℤ) - k = m * n := by exact_mod_cast hjk
  have : m = 0 := by
    rcases lt_trichotomy m 0 with h1 | h1 | h1
    · have : m * (n : ℤ) ≤ -n := by nlinarith
      omega
    · exact h1
    · have : (n : ℤ) ≤ m * n := by nlinarith
      omega
  subst this
  simp at hjk'
  omega

/-- **Theorem 2** (description of the roots): for `w ≠ 0` with argument `φ` and `n ≥ 1`,
`zⁿ = w` iff `z = ⁿ√|w| (cos θₖ + i sin θₖ)` for some `k = 0, …, n − 1`. -/
theorem theorem2_iff {w : ℂₛ} {φ : ℝ} (hw : IsArg w φ) {n : ℕ} (hn : 0 < n) (z : ℂₛ) :
    z ^ n = w ↔ ∃ k ∈ Finset.range n, z = rootK ‖w‖ φ n k := by
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl; rw [zero_pow hn.ne'] at h; exact hw.1 h.symm
    obtain ⟨θ, hθ⟩ := exists_isArg hz
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnorm : ‖w‖ = ‖z‖ ^ n := by rw [← h, norm_pow]
    have hA : IsArg w (n * θ) := by
      refine isArg_of_polar (pow_pos (norm_pos hz) n) ?_
      rw [← h]; exact de_moivre hθ n
    obtain ⟨m, hm⟩ := (isArg_iff hw _).mp hA
    have hr : ‖w‖ ^ ((n : ℝ)⁻¹) = ‖z‖ := by
      rw [hnorm, Real.pow_rpow_inv_natCast (norm_nonneg' z) hn.ne']
    have hθ' : θ = φ / n + 2 * m * π / n := by
      field_simp; linarith
    refine ⟨(m % n).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · have := Int.emod_lt_of_pos m (by exact_mod_cast hn : (0:ℤ) < n)
      have := Int.emod_nonneg m (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
      omega
    · have h0 := Int.emod_nonneg m (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
      rw [show (((m % n).toNat : ℕ) : ℤ) = m % n from Int.toNat_of_nonneg h0, ← rootK_mod hn,
        rootK, hr, ← hθ']
      exact hθ.2
  · rintro ⟨k, -, rfl⟩
    exact rootK_pow hw hn k

open Classical in
/-- **Theorem 2.** Every nonzero complex number has exactly `n` complex `n`-th roots. -/
theorem theorem2 {w : ℂₛ} (hw : w ≠ 0) {n : ℕ} (hn : 0 < n) :
    {z : ℂₛ | z ^ n = w}.ncard = n := by
  obtain ⟨φ, hφ⟩ := exists_isArg hw
  have : {z : ℂₛ | z ^ n = w} =
      ((Finset.range n).image (fun k : ℕ => rootK ‖w‖ φ n k) : Set ℂₛ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rw [theorem2_iff hφ hn]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injOn (rootK_injOn (norm_pos hw) hn),
    Finset.card_range]

/-! ## Examples of roots -/

theorem isArg_I : IsArg I (π / 2) := isArg_pi_div_two one_pos

theorem norm_I' : ‖I‖ = 1 := norm_I

theorem cis_pi_div_six : cis (π / 6) = ⟨√3 / 2, 1 / 2⟩ := by
  ext <;> simp [Real.cos_pi_div_six, Real.sin_pi_div_six]

theorem cis_five_pi_div_six : cis (5 * π / 6) = ⟨-(√3 / 2), 1 / 2⟩ := by
  have : 5 * π / 6 = π - π / 6 := by ring
  ext <;> simp [this, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six,
    Real.sin_pi_div_six]

theorem cis_three_pi_div_two : cis (3 * π / 2) = -I := by
  have : 3 * π / 2 = π / 2 + π := by ring
  ext <;> simp [this, Real.cos_add_pi, Real.sin_add_pi]

/-- **Example.** The cube roots of `i` are `cos(π/6) + i sin(π/6)`, `cos(5π/6) + i sin(5π/6)`,
`cos(3π/2) + i sin(3π/2)`, i.e. `(√3 + i)/2`, `(−√3 + i)/2`, `−i`. -/
theorem cube_roots_I :
    {z : ℂₛ | z ^ 3 = I} = {cis (π / 6), cis (5 * π / 6), cis (3 * π / 2)} ∧
    {z : ℂₛ | z ^ 3 = I} = {⟨√3 / 2, 1 / 2⟩, ⟨-(√3 / 2), 1 / 2⟩, -I} := by
  have key : {z : ℂₛ | z ^ 3 = I} = {cis (π / 6), cis (5 * π / 6), cis (3 * π / 2)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [theorem2_iff isArg_I (by norm_num : 0 < 3), norm_I]
    simp only [rootK, Real.one_rpow, ofReal_one, one_mul, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      interval_cases k
      · left; congr 1; push_cast; ring
      · right; left; congr 1; push_cast; ring
      · right; right; congr 1; push_cast; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by congr 1; push_cast; ring⟩
      · exact ⟨1, by norm_num, by congr 1; push_cast; ring⟩
      · exact ⟨2, by norm_num, by congr 1; push_cast; ring⟩
  refine ⟨key, ?_⟩
  rw [key, cis_pi_div_six, cis_five_pi_div_six, cis_three_pi_div_two]

/-- `|2 + 11i| = √125`, and `arctan(11/2)` is an argument of `2 + 11i`. -/
theorem two_add_11I : ‖(⟨2, 11⟩ : ℂₛ)‖ = √125 ∧ IsArg ⟨2, 11⟩ (Real.arctan (11 / 2)) := by
  refine ⟨?_, isArg_arctan (by norm_num)⟩
  rw [norm_def]; norm_num

/-- `√125^{1/3} = √5`. -/
theorem sqrt125_cbrt : (√125) ^ ((3 : ℕ) : ℝ)⁻¹ = √5 := by
  have : √125 = (√5) ^ 3 := by
    rw [show (125 : ℝ) = 5 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    rw [pow_succ, h5]
  rw [this, Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) (by norm_num)]

/-- One cube root of `2 + 11i` is `√5 (cos(arctan(11/2)/3) + i sin(arctan(11/2)/3))`. -/
theorem cube_root_2_11I :
    rootK ‖(⟨2, 11⟩ : ℂₛ)‖ (Real.arctan (11 / 2)) 3 0 = (√5 : ℂₛ) * cis (Real.arctan (11 / 2) / 3)
      ∧ (rootK ‖(⟨2, 11⟩ : ℂₛ)‖ (Real.arctan (11 / 2)) 3 0) ^ 3 = ⟨2, 11⟩ := by
  refine ⟨?_, rootK_pow two_add_11I.2 (by norm_num) 0⟩
  rw [rootK, two_add_11I.1]
  have hc := sqrt125_cbrt
  simp only [Nat.cast_ofNat] at hc ⊢
  rw [hc]; congr 2; push_cast; ring

/-- `(2 + i)³ = 2 + 11i`. -/
theorem two_add_I_cube : (⟨2, 1⟩ : ℂₛ) ^ 3 = ⟨2, 11⟩ := by
  ext <;> simp [pow_succ] <;> norm_num

/-- `2 + i = √5 (cos arctan(1/2) + i sin arctan(1/2))`. -/
theorem two_add_I_polar : (⟨2, 1⟩ : ℂₛ) = (√5 : ℂₛ) * cis (Real.arctan (1 / 2)) := by
  have h := (isArg_arctan (x := 2) (y := 1) (by norm_num)).2
  rw [norm_def] at h
  norm_num at h
  exact h

/-- `arctan(11/2)/3 = arctan(1/2)` (via the addition formula for `arctan`). -/
theorem arctan_11_div_2 : Real.arctan (11 / 2) / 3 = Real.arctan (1 / 2) := by
  have h1 : Real.arctan (1 / 2) + Real.arctan (1 / 2) = Real.arctan (4 / 3) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h2 : Real.arctan (4 / 3) + Real.arctan (1 / 2) = Real.arctan (11 / 2) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  linarith

/-- The two cube roots of `2 + 11i` found in the text are actually the same number. -/
theorem cube_roots_same :
    rootK ‖(⟨2, 11⟩ : ℂₛ)‖ (Real.arctan (11 / 2)) 3 0 = ⟨2, 1⟩ := by
  rw [cube_root_2_11I.1, arctan_11_div_2, ← two_add_I_polar]

/-- Every complex number has an `n`-th root (`n ≥ 1`). -/
theorem exists_pow_eq (w : ℂₛ) {n : ℕ} (hn : 0 < n) : ∃ z : ℂₛ, z ^ n = w := by
  by_cases hw : w = 0
  · exact ⟨0, by rw [hw, zero_pow hn.ne']⟩
  · obtain ⟨φ, hφ⟩ := exists_isArg hw
    exact ⟨_, rootK_pow hφ hn 0⟩

/-- **The Fundamental Theorem of Algebra** (stated here; proved via Mathlib's `ℂ`, which
Chapter 26 identifies with `ℂₛ`): every equation `zⁿ + aₙ₋₁zⁿ⁻¹ + ⋯ + a₀ = 0` (`n ≥ 1`) with
complex coefficients has a complex root. -/
theorem fundamental_theorem_of_algebra {n : ℕ} (hn : 0 < n) (a : ℕ → ℂₛ) :
    ∃ z : ℂₛ, z ^ n + ∑ k ∈ Finset.range n, a k * z ^ k = 0 := by
  open Polynomial in
  let P : ℂₛ[X] := X ^ n + ∑ k ∈ Finset.range n, C (a k) * X ^ k
  have hdeg : P.degree = n := by
    have hs : (∑ k ∈ Finset.range n, C (a k) * X ^ k : ℂₛ[X]).degree < n := by
      rw [Finset.sum_range (fun k => C (a k) * X ^ k)]
      exact degree_sum_fin_lt (fun i : Fin n => a i)
    have : (X ^ n : ℂₛ[X]).degree = n := degree_X_pow n
    show (X ^ n + _ : ℂₛ[X]).degree = n
    rw [degree_add_eq_left_of_degree_lt (by rw [this]; exact hs), this]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by rw [hdeg]; exact_mod_cast hn.ne')
  refine ⟨z, ?_⟩
  have := hz.eq_zero
  simpa [P, Polynomial.eval_finsetSum] using this

/-! ## The introduction: quadratic and cubic equations -/

/-- No real number satisfies `x² + 1 = 0`. -/
theorem no_real_root : ¬ ∃ x : ℝ, x ^ 2 + 1 = 0 := by
  rintro ⟨x, hx⟩; nlinarith [sq_nonneg x]

/-- `i² + 1 = 0`. -/
theorem I_sq_add_one : I ^ 2 + 1 = 0 := by rw [I_sq]; ring

/-- If `b² − 4ac ≥ 0`, the quadratic formula gives real solutions. -/
theorem quadratic_real {a b c : ℝ} (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 - 4 * a * c) (x : ℝ) :
    a * x ^ 2 + b * x + c = 0 ↔
      x = (-b + √(b ^ 2 - 4 * a * c)) / (2 * a) ∨ x = (-b - √(b ^ 2 - 4 * a * c)) / (2 * a) := by
  have := quadratic_eq_zero_iff ha (s := √(b ^ 2 - 4 * a * c))
    (by rw [discrim, Real.mul_self_sqrt hd]) x
  rw [← this]
  constructor <;> intro h <;> linear_combination h

/-- `x² + x + 1 = (x + 1/2)² + 3/4 > 0`, so `x² + x + 1 = 0` has no real root. -/
theorem x2_x_1 (x : ℝ) : x ^ 2 + x + 1 = (x + 1 / 2) ^ 2 + 3 / 4 ∧ 0 < x ^ 2 + x + 1 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (x + 1 / 2)]

/-- The formal solutions `−1/2 ± (√3/2) i` do satisfy `x² + x + 1 = 0`. -/
theorem formal_roots :
    (⟨-1 / 2, √3 / 2⟩ : ℂₛ) ^ 2 + ⟨-1 / 2, √3 / 2⟩ + 1 = 0 ∧
    (⟨-1 / 2, -(√3 / 2)⟩ : ℂₛ) ^ 2 + ⟨-1 / 2, -(√3 / 2)⟩ + 1 = 0 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor <;> ext <;> simp <;> ring_nf <;> rw [h3] <;> norm_num

/-- The two square roots of `−3 − 4i` are `1 − 2i` and `−1 + 2i`: for real `α, β`,
`(α + βi)² = −3 − 4i` iff `(α, β) = (1, −2)` or `(−1, 2)`. -/
theorem sqrt_neg3_neg4I (α β : ℝ) :
    (⟨α, β⟩ : ℂₛ) ^ 2 = ⟨-3, -4⟩ ↔ (α = 1 ∧ β = -2) ∨ (α = -1 ∧ β = 2) := by
  constructor
  · intro h
    have h1 := congrArg SpivakComplex.re h
    have h2 := congrArg SpivakComplex.im h
    simp at h1 h2
    have hab : α * β = -2 := by linarith
    have h4 : (α ^ 2 - 1) * (α ^ 2 + 4) = 0 := by nlinarith
    have h5 : α ^ 2 = 1 := by
      rcases mul_eq_zero.mp h4 with h | h
      · linarith
      · nlinarith [sq_nonneg α]
    have : (α - 1) * (α + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h
    · left
      have ha1 : α = 1 := by linarith
      subst ha1; constructor <;> linarith
    · right
      have ha1 : α = -1 := by linarith
      subst ha1; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext <;> simp <;> norm_num

/-- `x² + x + 1 + i = 0` has exactly the solutions `−i` and `−1 + i`. -/
theorem quadratic_complex_example (x : ℂₛ) : x ^ 2 + x + 1 + I = 0 ↔ x = -I ∨ x = -1 + I := by
  have hf : x ^ 2 + x + 1 + I = (x - -I) * (x - (-1 + I)) := by
    have := I_mul_I
    linear_combination this
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The quadratic formula for complex coefficients: if `a ≠ 0` and `r` is a square root of
`b² − 4ac`, then `ax² + bx + c = 0` iff `x = (−b ± r)/2a`. -/
theorem quadratic_formula {a b c r : ℂₛ} (ha : a ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * a * c) (x : ℂₛ) :
    a * x ^ 2 + b * x + c = 0 ↔ x = (-b + r) / (2 * a) ∨ x = (-b - r) / (2 * a) := by
  have := quadratic_eq_zero_iff (a := a) (b := b) (c := c) ha (s := r) (by rw [discrim, ← sq, hr]) x
  rw [← this]
  constructor <;> intro h <;> linear_combination h

/-- Spivak's paraphrase of the quadratic formula in terms of real numbers only: if
`u² − v² = b² − 4ac` and `uv = 0` (i.e. `(u + vi)² = b² − 4ac`), then both "real and imaginary
parts" of `a x² + b x + c` vanish at `x = (−b + u)/2a + (v/2a) i`. -/
theorem quadratic_paraphrase {a b c u v : ℝ} (ha : a ≠ 0) (h1 : u ^ 2 - v ^ 2 = b ^ 2 - 4 * a * c)
    (h2 : u * v = 0) :
    a * (((-b + u) / (2 * a)) ^ 2 - (v / (2 * a)) ^ 2) + b * ((-b + u) / (2 * a)) + c = 0 ∧
      a * (2 * ((-b + u) / (2 * a)) * (v / (2 * a))) + b * (v / (2 * a)) = 0 := by
  constructor
  · field_simp; linear_combination h1
  · field_simp; linear_combination h2

/-- The same statement with complex numbers: `a((−b + u + vi)/2a)² + b(−b + u + vi)/2a + c = 0`. -/
theorem quadratic_paraphrase_complex {a b c u v : ℝ} (ha : a ≠ 0)
    (h1 : u ^ 2 - v ^ 2 = b ^ 2 - 4 * a * c) (h2 : u * v = 0) :
    (a : ℂₛ) * ((-b + u + v * I) / (2 * a)) ^ 2 + b * ((-b + u + v * I) / (2 * a)) + c = 0 := by
  have hr : ((u : ℂₛ) + v * I) ^ 2 = (b : ℂₛ) ^ 2 - 4 * a * c := by
    ext
    · simp; linear_combination h1
    · simp; linear_combination 2 * h2
  have ha' : (a : ℂₛ) ≠ 0 := by rwa [Ne, ← ofReal_zero, ofReal_inj]
  have := (quadratic_formula ha' hr ((-b + u + v * I) / (2 * a))).mpr (Or.inl (by ring))
  linear_combination this

/-- A cubic with real coefficients has a real root `α`; the other two roots are the roots of
the quotient quadratic, so there are either three real roots or one real root and two
(conjugate) nonreal complex roots. -/
theorem real_cubic (b c d : ℝ) :
    ∃ α : ℝ, α ^ 3 + b * α ^ 2 + c * α + d = 0 ∧
      ∃ r s : ℂₛ, (∀ z : ℂₛ, z ^ 3 + b * z ^ 2 + c * z + d = (z - α) * (z - r) * (z - s)) ∧
        ((∃ u v : ℝ, r = u ∧ s = v) ∨ (s = conj r ∧ r.im ≠ 0)) := by
  obtain ⟨α, hα⟩ := Chapter07.theorem9 (n := 3) (by decide)
    (fun k => if k = 0 then d else if k = 1 then c else b)
  simp [Finset.sum_range_succ] at hα
  have hα' : α ^ 3 + b * α ^ 2 + c * α + d = 0 := by linarith
  refine ⟨α, hα', ?_⟩
  set B := b + α
  set C := c + α * B
  have hfac : ∀ r s : ℂₛ, r + s = ((-B : ℝ) : ℂₛ) → r * s = (C : ℂₛ) →
      ∀ z : ℂₛ, z ^ 3 + b * z ^ 2 + c * z + d = (z - α) * (z - r) * (z - s) := by
    intro r s h1 h2 z
    have hd : (d : ℂₛ) = -(α : ℂₛ) * C := by
      rw [← ofReal_neg, ← ofReal_mul, ofReal_inj]; simp only [C, B]; linarith
    have e : (z - α) * (z - r) * (z - s) = (z - α) * (z ^ 2 - (r + s) * z + r * s) := by ring
    rw [e, h1, h2, hd]
    simp only [C, B, ofReal_neg, ofReal_add, ofReal_mul]; ring
  by_cases hD : 0 ≤ B ^ 2 - 4 * C
  · refine ⟨((-B + √(B ^ 2 - 4 * C)) / 2 : ℝ), ((-B - √(B ^ 2 - 4 * C)) / 2 : ℝ), ?_,
      Or.inl ⟨_, _, rfl, rfl⟩⟩
    apply hfac
    · rw [← ofReal_add]; congr 1; ring
    · rw [← ofReal_mul]; congr 1
      have := Real.sq_sqrt hD
      linear_combination (-1 / 4 : ℝ) * this
  · have hD' : 0 < 4 * C - B ^ 2 := by linarith
    refine ⟨⟨-B / 2, √(4 * C - B ^ 2) / 2⟩, ⟨-B / 2, -(√(4 * C - B ^ 2) / 2)⟩, ?_,
      Or.inr ⟨rfl, by simp; exact (Real.sqrt_pos.mpr (by linarith)).ne'⟩⟩
    apply hfac
    · ext <;> simp <;> ring
    · have := Real.sq_sqrt hD'.le
      ext
      · simp; linear_combination (1 / 4 : ℝ) * this
      · simp; ring

/-- Eliminating the `x²` term: with `x = y − b/3`,
`x³ + bx² + cx + d = y³ + (b²/3 − 2b²/3 + c) y + (b³/9 − b³/27 − bc/3 + d)`. -/
theorem depress_cubic (b c d y : ℂₛ) :
    (y - b / 3) ^ 3 + b * (y - b / 3) ^ 2 + c * (y - b / 3) + d =
      y ^ 3 + (b ^ 2 / 3 - 2 * b ^ 2 / 3 + c) * y + (b ^ 3 / 9 - b ^ 3 / 27 - b * c / 3 + d) := by
  ring

/-- Spivak's substitution `(∗)` `x = w − p/(3w)`:
`x³ + px + q = w³ − p³/(27w³) + q`. -/
theorem cardano_subst {p q w : ℂₛ} (hw : w ≠ 0) :
    (w - p / (3 * w)) ^ 3 + p * (w - p / (3 * w)) + q = w ^ 3 - p ^ 3 / (27 * w ^ 3) + q := by
  field_simp; ring

/-- … which vanishes iff `27(w³)² + 27q(w³) − p³ = 0`, a quadratic equation in `w³`. -/
theorem cardano_quadratic {p q w : ℂₛ} (hw : w ≠ 0) :
    (w - p / (3 * w)) ^ 3 + p * (w - p / (3 * w)) + q = 0 ↔
      27 * (w ^ 3) ^ 2 + 27 * q * w ^ 3 - p ^ 3 = 0 := by
  rw [cardano_subst hw]
  have h3 : (27 : ℂₛ) * w ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hw)
  constructor
  · intro h; field_simp at h; linear_combination h
  · intro h; field_simp; linear_combination h

/-- Solving that quadratic: `w³ = −q/2 + r` where `r` is a square root of `q²/4 + p³/27`. -/
theorem cardano_w3 {p q r W : ℂₛ} (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27) :
    27 * W ^ 2 + 27 * q * W - p ^ 3 = 0 ↔ W = -q / 2 + r ∨ W = -q / 2 - r := by
  have : 27 * W ^ 2 + 27 * q * W - p ^ 3 = 27 * ((W - (-q / 2 + r)) * (W - (-q / 2 - r))) := by
    linear_combination (27 : ℂₛ) * hr
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp

/-- If `p ≠ 0`, any cube root `w` of `−q/2 + r` is nonzero. -/
theorem cardano_w_ne_zero {p q r w : ℂₛ} (hp : p ≠ 0) (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27)
    (hw : w ^ 3 = -q / 2 + r) : w ≠ 0 := by
  rintro rfl
  have hr' : r = q / 2 := by rw [zero_pow (by norm_num)] at hw; linear_combination (-1 : ℂₛ) * hw
  rw [hr'] at hr
  have : p ^ 3 = 0 := by linear_combination (-27 : ℂₛ) * hr
  exact hp (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- **Cardano's formula.** If `r² = q²/4 + p³/27`, `w³ = −q/2 + r` and `w ≠ 0`, then
`x = w − p/(3w)` solves `x³ + px + q = 0`. -/
theorem cardano {p q r w : ℂₛ} (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27) (hw : w ^ 3 = -q / 2 + r)
    (hw0 : w ≠ 0) :
    (w - p / (3 * w)) ^ 3 + p * (w - p / (3 * w)) + q = 0 := by
  rw [cardano_quadratic hw0, cardano_w3 hr]; exact Or.inl hw

/-- The six possible `w` give only three values of `x`: `w' = −p/(3w)` is a cube root of
`−q/2 − r` and gives the same `x`. -/
theorem cardano_pair {p q r w : ℂₛ} (hp : p ≠ 0) (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27)
    (hw : w ^ 3 = -q / 2 + r) (hw0 : w ≠ 0) :
    (-p / (3 * w)) ^ 3 = -q / 2 - r ∧ (-p / (3 * w)) - p / (3 * (-p / (3 * w))) = w - p / (3 * w) := by
  constructor
  · have : (-p / (3 * w)) ^ 3 = -p ^ 3 / (27 * w ^ 3) := by field_simp; ring
    have hne : -q / 2 + r ≠ 0 := by rw [← hw]; exact pow_ne_zero 3 hw0
    rw [this, hw, div_eq_iff (mul_ne_zero (by norm_num) hne)]
    linear_combination (27 : ℂₛ) * hr
  · field_simp; ring

/-- Every root of `x³ + px + q = 0` (`p ≠ 0`) is obtained from Cardano's formula. -/
theorem cardano_complete {p q r : ℂₛ} (hp : p ≠ 0) (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27)
    {x : ℂₛ} (hx : x ^ 3 + p * x + q = 0) :
    ∃ w : ℂₛ, w ^ 3 = -q / 2 + r ∧ w ≠ 0 ∧ x = w - p / (3 * w) := by
  obtain ⟨t, ht⟩ := exists_pow_eq (x ^ 2 + 4 * p / 3) (by norm_num : 0 < 2)
  obtain ⟨w, hw⟩ : ∃ w : ℂₛ, w = (x + t) / 2 := ⟨_, rfl⟩
  have hq : w ^ 2 - x * w - p / 3 = 0 := by rw [hw]; linear_combination ht / 4
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hq; apply hp; linear_combination (-3 : ℂₛ) * hq
  have hxw : x = w - p / (3 * w) := by field_simp; linear_combination (-3 : ℂₛ) * hq
  have hx' := hx
  rw [hxw, cardano_quadratic hw0, cardano_w3 hr] at hx'
  rcases hx' with h | h
  · exact ⟨w, h, hw0, hxw⟩
  · have hr' : (-r) ^ 2 = q ^ 2 / 4 + p ^ 3 / 27 := by rw [neg_sq]; exact hr
    have h' : w ^ 3 = -q / 2 + -r := by rw [h]; ring
    obtain ⟨h1, h2⟩ := cardano_pair hp hr' h' hw0
    refine ⟨-p / (3 * w), by rw [h1]; ring, ?_, by rw [h2]; exact hxw⟩
    exact div_ne_zero (neg_ne_zero.mpr hp) (mul_ne_zero (by norm_num) hw0)

/-- Hence the values of Cardano's formula are exactly the roots of `x³ + px + q`, and there
are at most three of them. -/
theorem cardano_values {p q r : ℂₛ} (hp : p ≠ 0) (hr : r ^ 2 = q ^ 2 / 4 + p ^ 3 / 27) :
    {x : ℂₛ | ∃ w, w ^ 3 = -q / 2 + r ∧ x = w - p / (3 * w)} = {x | x ^ 3 + p * x + q = 0} ∧
      {x : ℂₛ | x ^ 3 + p * x + q = 0}.ncard ≤ 3 := by
  constructor
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact cardano hr hw (cardano_w_ne_zero hp hr hw)
    · intro hx
      obtain ⟨w, h1, -, h3⟩ := cardano_complete hp hr hx
      exact ⟨w, h1, h3⟩
  · classical
    open Polynomial in
    let P : ℂₛ[X] := X ^ 3 + C p * X + C q
    have hdeg : P.natDegree = 3 := by simp only [P]; compute_degree!
    have hP0 : P ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
    have hset : {x : ℂₛ | x ^ 3 + p * x + q = 0} = (P.roots.toFinset : Set ℂₛ) := by
      ext x; simp [P, Polynomial.mem_roots hP0]
    rw [hset, Set.ncard_coe_finset]
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 3 := hdeg

/-- **Example.** The roots of `x³ − 15x − 4 = 0` are `4`, `−2 + √3`, `−2 − √3`. -/
theorem cubic_example_real (x : ℝ) :
    x ^ 3 - 15 * x - 4 = 0 ↔ x = 4 ∨ x = -2 + √3 ∨ x = -2 - √3 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have : x ^ 3 - 15 * x - 4 = (x - 4) * ((x - (-2 + √3)) * (x - (-2 - √3))) := by
    ring_nf; rw [h3]; ring
  rw [this, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Cardano's formula for `x³ − 15x − 4` (`p = −15`, `q = −4`): `q²/4 + p³/27 = −121 = (11i)²`,
`−q/2 + 11i = 2 + 11i = (2 + i)³`, and `x = 2 + i + 15/(6 + 3i) = 4`. -/
theorem cubic_example_cardano :
    (11 * I) ^ 2 = (-4 : ℂₛ) ^ 2 / 4 + (-15) ^ 3 / 27 ∧
    -(-4 : ℂₛ) / 2 + 11 * I = 2 + 11 * I ∧
    (2 + I) ^ 3 = 2 + 11 * I ∧
    (2 + I) - (-15) / (3 * (2 + I)) = 2 + I + 15 / (6 + 3 * I) ∧
    (2 + I : ℂₛ) + 15 / (6 + 3 * I) = 4 := by
  have hI := I_mul_I
  have h1 : (2 + I : ℂₛ) ≠ 0 := fun h => by
    have := congrArg SpivakComplex.re h; norm_num at this
  have h2 : (6 + 3 * I : ℂₛ) ≠ 0 := fun h => by
    have := congrArg SpivakComplex.re h; norm_num at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (121 : ℂₛ) * hI
  · ring
  · linear_combination (6 + I) * hI
  · rw [show (3 : ℂₛ) * (2 + I) = 6 + 3 * I by ring]; ring
  · have h : (15 : ℂₛ) / (6 + 3 * I) = 2 - I := by
      rw [div_eq_iff h2]; linear_combination (3 : ℂₛ) * hI
    rw [h]; ring

/-- The other roots come from the other cube roots `(2 + i)ω`, `ω = (−1 ± √3 i)/2`, of
`2 + 11i`: they give `x = −2 − √3` and `x = −2 + √3`. -/
theorem cubic_example_other_roots :
    let ω₁ : ℂₛ := ⟨-1 / 2, √3 / 2⟩
    let ω₂ : ℂₛ := ⟨-1 / 2, -(√3 / 2)⟩
    ((2 + I) * ω₁) ^ 3 = 2 + 11 * I ∧ ((2 + I) * ω₂) ^ 3 = 2 + 11 * I ∧
    (2 + I) * ω₁ - (-15) / (3 * ((2 + I) * ω₁)) = ((-2 - √3 : ℝ) : ℂₛ) ∧
    (2 + I) * ω₂ - (-15) / (3 * ((2 + I) * ω₂)) = ((-2 + √3 : ℝ) : ℂₛ) := by
  intro ω₁ ω₂
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hc : (2 + I : ℂₛ) ^ 3 = 2 + 11 * I := by linear_combination (6 + I) * I_mul_I
  have o1 : ω₁ ^ 3 = 1 := by
    ext
    · simp [ω₁, pow_succ]; linear_combination (3 / 8 : ℝ) * h3
    · simp [ω₁, pow_succ]; linear_combination (-√3 / 8 : ℝ) * h3
  have o2 : ω₂ ^ 3 = 1 := by
    ext
    · simp [ω₂, pow_succ]; linear_combination (3 / 8 : ℝ) * h3
    · simp [ω₂, pow_succ]; linear_combination (√3 / 8 : ℝ) * h3
  have key : ∀ w x : ℂₛ, w ≠ 0 → w * w - x * w + 5 = 0 → w - (-15) / (3 * w) = x := by
    intro w x hw h; field_simp; linear_combination (3 : ℂₛ) * h
  refine ⟨by rw [mul_pow, hc, o1, mul_one], by rw [mul_pow, hc, o2, mul_one], ?_, ?_⟩
  · apply key
    · intro h; have := congrArg (fun z => z ^ 3) h
      simp only [mul_pow, hc, o1, mul_one] at this
      have := congrArg SpivakComplex.re this; norm_num at this
    · ext
      · simp [ω₁]; linear_combination (-5 / 4 : ℝ) * h3
      · simp [ω₁]; ring
  · apply key
    · intro h; have := congrArg (fun z => z ^ 3) h
      simp only [mul_pow, hc, o2, mul_one] at this
      have := congrArg SpivakComplex.re this; norm_num at this
    · ext
      · simp [ω₂]; linear_combination (-5 / 4 : ℝ) * h3
      · simp [ω₂]; ring

end SpivakComplex
end
end Chapter25
end Spivak
