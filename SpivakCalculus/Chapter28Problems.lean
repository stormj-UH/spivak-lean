/-
# Spivak, *Calculus*, Chapter 28 (Fields): Problems

All eleven problems, every part.  We use the definitions of `Chapter28`:
`SpivakField add mul zero one` (conditions (1)–(7)), `SpivakSkewField`
(everything except (6)), and `SpivakOrderedField add mul zero one P`
((8)–(10) on top).  Problems 4–10 concern an arbitrary field `F`; since
`Chapter28.ofField`/`SpivakField.toField` show that Mathlib's `Field` class is
exactly Spivak's notion, they are stated for `[Field F]`.

* Problem 1: `Fin 3` (whose `+`, `·` are "compute as usual, subtract the highest
  multiple of 3", see `problem1_rule`) is a field that cannot be ordered.
* Problem 2: arithmetic mod 4 (`Fin 4`) is not a field, whatever `0`, `1` are taken to be.
* Problem 3: the four-element field `F4` given by tables.
* Problems 4–9: characteristic 2, characteristic is prime, finite fields have
  positive characteristic, 2×2 linear systems, square roots, the quadratic formula
  (and why it fails in `F2`).
* Problem 10: adjoining a square root `F* = F × F`.
* Problem 11: the quaternions satisfy all field conditions except (6).
-/
import SpivakCalculus.Chapter28

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter28

/-- In any Spivak ordered field, `1 ∈ P` (transferred from `OrderedFieldP.one_mem`). -/
theorem SpivakOrderedField.one_mem {F : Type*} {add mul : F → F → F} {zero one : F}
    {P : F → Prop} (h : SpivakOrderedField add mul zero one P) : P one := by
  letI := h.toSpivakField.toField
  exact h.orderedFieldP.one_mem

/-- In any Spivak ordered field, `0 ∉ P`. -/
theorem SpivakOrderedField.not_mem_zero {F : Type*} {add mul : F → F → F} {zero one : F}
    {P : F → Prop} (h : SpivakOrderedField add mul zero one P) : ¬ P zero := by
  rcases h.trichotomy zero with ⟨_, h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · exact h1
  · exact absurd rfl h1
  · exact absurd rfl h1

/-! ## Problem 1 -/

/-- The operations on `F = {0, 1, 2}` are: add or multiply as usual and subtract the
highest possible multiple of 3.  (This is how `Fin 3` computes.) -/
theorem problem1_rule (a b : Fin 3) :
    (a + b).val = (a.val + b.val) % 3 ∧ (a * b).val = (a.val * b.val) % 3 :=
  ⟨Fin.val_add a b, Fin.val_mul a b⟩

/-- The tables of Problem 1. -/
theorem problem1_tables :
    ((0 : Fin 3) + 0 = 0 ∧ (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧
      (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 2 = 1) ∧
    ((0 : Fin 3) * 0 = 0 ∧ (0 : Fin 3) * 1 = 0 ∧ (0 : Fin 3) * 2 = 0 ∧
      (1 : Fin 3) * 1 = 1 ∧ (1 : Fin 3) * 2 = 2 ∧ (2 : Fin 3) * 2 = 1) := by decide

/-- **Problem 1 (a).** `F = {0, 1, 2}` with these operations is a field. -/
theorem problem1_a : SpivakField (· + ·) (· * ·) (0 : Fin 3) 1 where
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

/-- **Problem 1 (b).** `F` cannot be made into an ordered field: `1 ∈ P`, hence
`1 + 1 = 2 ∈ P` and `2 + 1 = 0 ∈ P`, which is impossible. -/
theorem problem1_b :
    ¬ ∃ P : Fin 3 → Prop, SpivakOrderedField (· + ·) (· * ·) (0 : Fin 3) 1 P := by
  rintro ⟨P, h⟩
  have h1 : P 1 := h.one_mem
  have h2 : P (1 + 1) := h.add_mem _ _ h1 h1
  have h0 : P (1 + 1 + 1) := h.add_mem _ _ h2 h1
  exact h.not_mem_zero (by simpa using h0)

/-! ## Problem 2 -/

/-- **Problem 2.** `{0, 1, 2, 3}` with addition and multiplication mod 4 is not a field
(for any choice of the elements playing the roles of `0` and `1`): `2` has no inverse. -/
theorem problem2 (z o : Fin 4) : ¬ SpivakField (· + ·) (· * ·) z o := by
  intro h
  have hz : z = 0 := by
    have := h.add_zero 0
    simpa using this
  have ho : o = 1 := by
    have := h.mul_one 1
    simpa using this
  subst hz ho
  obtain ⟨b, hb⟩ := h.exists_inv 2 (by decide)
  revert hb; revert b; decide

/-! ## Problem 3 -/

/-- The four elements `0, 1, α, β` of Problem 3. -/
inductive F4 : Type
  | zero : F4
  | one : F4
  | α : F4
  | β : F4
  deriving DecidableEq

namespace F4

instance : Fintype F4 := Fintype.ofList [zero, one, α, β] (by intro x; cases x <;> simp)

/-- The `⊕` table of Problem 3. -/
def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, α => β
  | one, β => α
  | α, one => β
  | α, α => zero
  | α, β => one
  | β, one => α
  | β, α => one
  | β, β => zero

/-- The `⊙` table of Problem 3. -/
def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | α, α => β
  | α, β => one
  | β, α => one
  | β, β => α

end F4

/-- **Problem 3.** `F = {0, 1, α, β}` with the given tables is a field. -/
theorem problem3 : SpivakField F4.add F4.mul F4.zero F4.one where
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

/-! ## Problems 4–9 (an arbitrary field) -/

section General
variable {F : Type*} [Field F]

/-- **Problem 4 (a).** If `1 + 1 = 0` then `a + a = 0` for all `a` (i.e. `a = -a`). -/
theorem problem4_a (h : (1 : F) + 1 = 0) (a : F) : a + a = 0 ∧ a = -a := by
  have e : a + a = a * (1 + 1) := by ring
  rw [h, mul_zero] at e
  exact ⟨e, eq_neg_of_add_eq_zero_left e⟩

/-- **Problem 4 (b).** If `a + a = 0` for some `a ≠ 0`, then `1 + 1 = 0`, and so
`b + b = 0` for all `b`. -/
theorem problem4_b {a : F} (ha : a ≠ 0) (h : a + a = 0) :
    (1 : F) + 1 = 0 ∧ ∀ b : F, b + b = 0 := by
  have e : a * (1 + 1) = 0 := by rw [← h]; ring
  have h1 : (1 : F) + 1 = 0 := (mul_eq_zero.mp e).resolve_left ha
  exact ⟨h1, fun b => (problem4_a h1 b).1⟩

/-- `1 ⊕ ⋯ ⊕ 1` (`n` times). -/
def ones : ℕ → F
  | 0 => 0
  | n + 1 => ones n + 1

theorem ones_eq_cast (n : ℕ) : (ones n : F) = n := by
  induction n with
  | zero => simp [ones]
  | succ k ih => simp [ones, ih]

theorem ones_add (m n : ℕ) : (ones (m + n) : F) = ones m + ones n := by
  simp [ones_eq_cast]

/-- **Problem 5 (a).** `(1 + ⋯ + 1) · (1 + ⋯ + 1) = 1 + ⋯ + 1` with `m`, `n`, `mn`
terms. -/
theorem problem5_a (m n : ℕ) : (ones m : F) * ones n = ones (m * n) := by
  simp [ones_eq_cast]

/-- **Problem 5 (b).** If `1 + ⋯ + 1 = 0` (`m` times) for some natural number `m`, the
smallest such `m` is prime (the *characteristic* of `F`). -/
theorem problem5_b {m : ℕ} (hm1 : 1 ≤ m) (hm : (ones m : F) = 0)
    (hmin : ∀ k, 1 ≤ k → k < m → (ones k : F) ≠ 0) : m.Prime := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m = 1 := by omega
    subst this
    simp [ones] at hm
  rw [Nat.prime_def]
  refine ⟨hm2, fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := ha
  by_contra hne
  push_neg at hne
  have ha0 : a ≠ 0 := by rintro rfl; simp at hm1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hm1
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
  have hbm : b < a * b := by
    have : 2 ≤ a := by omega
    nlinarith
  have ham : a < a * b := by
    have : 2 ≤ b := by
      by_contra h'
      have : b = 1 := by omega
      subst this; simp at hne
    nlinarith
  rw [← problem5_a] at hm
  rcases mul_eq_zero.mp hm with h | h
  · exact hmin a ha1 ham h
  · exact hmin b hb1 hbm h

/-- **Problem 6 (a).** In a field with finitely many elements there are distinct natural
numbers `m ≠ n` with `1 + ⋯ + 1` (`m` times) `= 1 + ⋯ + 1` (`n` times). -/
theorem problem6_a [Finite F] :
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ m ≠ n ∧ (ones m : F) = ones n := by
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (ones (n + 1) : F))
  exact ⟨i + 1, j + 1, by omega, by omega, by omega, e⟩

/-- **Problem 6 (b).** Consequently `1 + ⋯ + 1 = 0` (`k` times) for some natural `k`. -/
theorem problem6_b [Finite F] : ∃ k : ℕ, 1 ≤ k ∧ (ones k : F) = 0 := by
  obtain ⟨m, n, hm, hn, hne, e⟩ := problem6_a (F := F)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨n - m, by omega, ?_⟩
    have := ones_add (F := F) m (n - m)
    rw [Nat.add_sub_cancel' h.le, ← e] at this
    linear_combination -this
  · refine ⟨m - n, by omega, ?_⟩
    have := ones_add (F := F) n (m - n)
    rw [Nat.add_sub_cancel' h.le, e] at this
    linear_combination -this

/-- **Problem 7.** If `ad - bc ≠ 0`, the system `ax + by = α`, `cx + dy = β` has a
solution. -/
theorem problem7 {a b c d : F} (h : a * d - b * c ≠ 0) (α β : F) :
    ∃ x y : F, a * x + b * y = α ∧ c * x + d * y = β := by
  have hi : (a * d - b * c) * (a * d - b * c)⁻¹ = 1 := mul_inv_cancel₀ h
  refine ⟨(d * α - b * β) / (a * d - b * c), (a * β - c * α) / (a * d - b * c), ?_, ?_⟩
  · rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination α * hi
  · rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination β * hi

/-- **Problem 8 (a).** `0` has exactly one square root, namely `0`. -/
theorem problem8_a : {b : F | b * b = 0} = {0} := by
  ext b; simp

/-- **Problem 8 (b).** If `a ≠ 0` has a square root `b`, then when `1 + 1 ≠ 0` it has
exactly two square roots `b ≠ -b`, while when `1 + 1 = 0` it has only one. -/
theorem problem8_b {a b : F} (ha : a ≠ 0) (hb : b * b = a) :
    ((1 : F) + 1 ≠ 0 → {x : F | x * x = a} = {b, -b} ∧ b ≠ -b) ∧
    ((1 : F) + 1 = 0 → {x : F | x * x = a} = {b}) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact ha hb.symm
  have key : ∀ x : F, x * x = a ↔ x = b ∨ x = -b := by
    intro x
    constructor
    · intro hx
      have : (x - b) * (x + b) = 0 := by linear_combination hx - hb
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl)
      · exact hb
      · rw [neg_mul_neg]; exact hb
  constructor
  · intro h2
    refine ⟨by ext x; simp [key x], fun e => ?_⟩
    have : b * (1 + 1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact hb0 h
    · exact h2 h
  · intro h2
    have hnb : -b = b := ((problem4_a h2 b).2).symm
    ext x; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, key x, hnb, or_self]

/-- **Problem 9 (a)** (with the hypothesis that makes it correct).  If `r² = b² - 4c`
and `1 + 1 ≠ 0`, then `x = (-b + r)/2` solves `x² + bx + c = 0`.

The hypothesis `1 + 1 ≠ 0` is needed (so that dividing by `2 = 1 + 1` makes sense).
This is not an error in the book: finding exactly this flaw is what Spivak asks for in
part (b), which shows the statement fails without it. -/
theorem problem9_a {b c r : F} (h2 : (1 : F) + 1 ≠ 0) (hr : r * r = b * b - 4 * c) :
    let x := (-b + r) / (1 + 1)
    x * x + b * x + c = 0 := by
  intro x
  have h2' : (2 : F) ≠ 0 := by norm_num at h2 ⊢; exact h2
  simp only [x]
  rw [show (1 : F) + 1 = 2 by norm_num]
  field_simp
  linear_combination hr

/-- **Problem 9 (b).** In the field `F2` of the text, both elements have square roots,
and the discriminant of `x² + x + 1` (with `b = c = 1`, `4 = 1+1+1+1 = 0`) is `1 · 1 = 1`,
which has the square root `r = 1`; yet no element satisfies `x² + x + 1 = 0`.  The incorrect
detail in part (a) is the division by `2 = 1 ⊕ 1`: in `F2` we have `1 ⊕ 1 = 0`, which has
no inverse. -/
theorem problem9_b :
    (∀ a : F2, ∃ r, F2.mul r r = a) ∧
    F2.add (F2.add F2.one F2.one) (F2.add F2.one F2.one) = F2.zero ∧
    F2.mul F2.one F2.one = F2.one ∧
    (∀ x : F2, F2.add (F2.add (F2.mul x x) x) F2.one ≠ F2.zero) ∧
    F2.add F2.one F2.one = F2.zero ∧ (∀ h : F2, F2.mul (F2.add F2.one F2.one) h ≠ F2.one) := by
  refine ⟨by decide, rfl, rfl, by decide, rfl, by decide⟩

end General

/-! ## Problem 10: adjoining a square root -/

section Problem10
variable {F : Type*} [Field F]

/-- `(x, y) ⊕ (z, w) = (x + z, y + w)`. -/
def extAdd (p q : F × F) : F × F := (p.1 + q.1, p.2 + q.2)

/-- `(x, y) ⊙ (z, w) = (xz + a y w, yz + xw)`. -/
def extMul (a : F) (p q : F × F) : F × F := (p.1 * q.1 + a * p.2 * q.2, p.2 * q.1 + p.1 * q.2)

/-- **Problem 10 (a).** If `a` has no square root in `F`, then `F* = F × F` with `⊕`
and `⊙` is a field (with zero `(0, 0)` and one `(1, 0)`). -/
theorem problem10_a {a : F} (ha : ∀ b : F, b * b ≠ a) :
    SpivakField extAdd (extMul a) ((0 : F), (0 : F)) ((1 : F), (0 : F)) where
  add_assoc p q r := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_zero p := Prod.ext (add_zero _) (add_zero _)
  exists_neg p := ⟨(-p.1, -p.2), Prod.ext (add_neg_cancel _) (add_neg_cancel _)⟩
  add_comm p q := Prod.ext (add_comm _ _) (add_comm _ _)
  mul_assoc p q r := Prod.ext (by simp only [extMul]; ring) (by simp only [extMul]; ring)
  one_ne_zero := fun e => one_ne_zero (congrArg Prod.fst e)
  mul_one p := Prod.ext (by simp [extMul]) (by simp [extMul])
  exists_inv p hp := by
    obtain ⟨x, y⟩ := p
    have hd : x * x - a * y * y ≠ 0 := by
      intro hd
      by_cases hy : y = 0
      · subst hy
        have hx : x = 0 := by simpa using hd
        exact hp (by rw [hx])
      · apply ha (x / y)
        field_simp
        linear_combination hd
    refine ⟨(x / (x * x - a * y * y), -y / (x * x - a * y * y)), Prod.ext ?_ ?_⟩
    · have hi := mul_inv_cancel₀ hd
      simp only [extMul, div_eq_mul_inv]; linear_combination hi
    · simp only [extMul, div_eq_mul_inv]; ring
  left_distrib p q r := Prod.ext (by simp only [extMul, extAdd]; ring)
    (by simp only [extMul, extAdd]; ring)
  mul_comm p q := Prod.ext (by simp only [extMul]; ring) (by simp only [extMul]; ring)

/-- **Problem 10 (b).** `(x, 0) ⊕ (y, 0) = (x + y, 0)` and `(x, 0) ⊙ (y, 0) = (x · y, 0)`,
so `x` may be identified with `(x, 0)`. -/
theorem problem10_b (a x y : F) :
    extAdd (x, 0) (y, 0) = (x + y, 0) ∧ extMul a (x, 0) (y, 0) = (x * y, 0) := by
  constructor <;> simp [extAdd, extMul]

/-- **Problem 10 (c).** `(0, 1)` is a square root of `a = (a, 0)` in `F*`. -/
theorem problem10_c (a : F) : extMul a (0, 1) (0, 1) = (a, 0) := by
  simp [extMul]

end Problem10

/-! ## Problem 11: the quaternions -/

/-- Four-tuples `(w, x, y, z)` of real numbers. -/
@[ext] structure Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace Quat

/-- Componentwise addition. -/
def add (p q : Quat) : Quat := ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩

/-- `(s,t,u,v) ⊙ (w,x,y,z) = (sw − tx − uy − vz, sx + tw + uz − vy, sy + uw + vx − tz,
sz + vw + ty − ux)`. -/
def mul (p q : Quat) : Quat :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y + p.y * q.w + p.z * q.x - p.x * q.z,
   p.w * q.z + p.z * q.w + p.x * q.y - p.y * q.x⟩

def zero : Quat := ⟨0, 0, 0, 0⟩
def one : Quat := ⟨1, 0, 0, 0⟩
/-- `i = (0, 1, 0, 0)`. -/
def i : Quat := ⟨0, 1, 0, 0⟩
/-- `j = (0, 0, 1, 0)`. -/
def j : Quat := ⟨0, 0, 1, 0⟩
/-- `k = (0, 0, 0, 1)`. -/
def k : Quat := ⟨0, 0, 0, 1⟩
/-- `-q`. -/
def neg (p : Quat) : Quat := ⟨-p.w, -p.x, -p.y, -p.z⟩

end Quat

open Quat in
/-- **Problem 11 (a).** The quaternions satisfy every condition for a field except (6):
(1)–(5) and (7). -/
theorem problem11_a : SpivakSkewField Quat.add Quat.mul Quat.zero Quat.one where
  add_assoc p q r := by ext <;> simp only [Quat.add] <;> ring
  add_zero p := by ext <;> simp [Quat.add, Quat.zero]
  exists_neg p := ⟨Quat.neg p, by ext <;> simp [Quat.add, Quat.neg, Quat.zero]⟩
  add_comm p q := by ext <;> simp only [Quat.add] <;> ring
  mul_assoc p q r := by ext <;> simp only [Quat.mul] <;> ring
  one_ne_zero := fun e => one_ne_zero (congrArg Quat.w e)
  mul_one p := by ext <;> simp [Quat.mul, Quat.one]
  exists_inv p hp := by
    obtain ⟨s, t, u, v⟩ := p
    set n := s * s + t * t + u * u + v * v with hn
    have hn0 : n ≠ 0 := by
      intro h0
      have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg u, sq_nonneg v]
      have ht : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg u, sq_nonneg v]
      have hu : u = 0 := by nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg u, sq_nonneg v]
      have hv : v = 0 := by nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg u, sq_nonneg v]
      exact hp (by subst hs ht hu hv; rfl)
    refine ⟨⟨s / n, -t / n, -u / n, -v / n⟩, ?_⟩
    ext <;> simp only [Quat.mul, Quat.one] <;> field_simp <;> ring
  left_distrib p q r := by ext <;> simp only [Quat.mul, Quat.add] <;> ring

/-- Complement to Problem 11 (a): the one-sided conditions also hold on the other side
(`1 ⊙ a = a`, right distributivity, and the right inverse is also a left inverse). -/
theorem problem11_a_two_sided :
    (∀ p, Quat.mul Quat.one p = p) ∧
    (∀ p q r, Quat.mul (Quat.add p q) r = Quat.add (Quat.mul p r) (Quat.mul q r)) ∧
    (∀ p q, Quat.mul p q = Quat.one → Quat.mul q p = Quat.one) := by
  refine ⟨fun p => by ext <;> simp [Quat.mul, Quat.one],
    fun p q r => by ext <;> simp only [Quat.mul, Quat.add] <;> ring, fun p q h => ?_⟩
  -- a right inverse is a two-sided inverse in a monoid-like structure: use associativity
  have hp : p ≠ Quat.zero := by
    rintro rfl; have := congrArg Quat.w h; simp [Quat.mul, Quat.zero, Quat.one] at this
  obtain ⟨r, hr⟩ := problem11_a.exists_inv q (by
    rintro rfl; have := congrArg Quat.w h; simp [Quat.mul, Quat.zero, Quat.one] at this)
  -- `q r = 1` and `p q = 1` give `p = p (q r) = (p q) r = r`
  have e : p = r := by
    have h1 : Quat.mul p (Quat.mul q r) = Quat.mul (Quat.mul p q) r :=
      (problem11_a.mul_assoc p q r).symm
    rw [hr, h, problem11_a.mul_one] at h1
    rw [h1]; ext <;> simp [Quat.mul, Quat.one]
  rw [e]; exact hr

/-- **Problem 11 (b).** The nine products of `i`, `j`, `k`:
`i² = j² = k² = -1`, `ij = k`, `jk = i`, `ki = j`, `ji = -k`, `kj = -i`, `ik = -j`. -/
theorem problem11_b :
    Quat.mul Quat.i Quat.i = Quat.neg Quat.one ∧ Quat.mul Quat.i Quat.j = Quat.k ∧
    Quat.mul Quat.i Quat.k = Quat.neg Quat.j ∧
    Quat.mul Quat.j Quat.i = Quat.neg Quat.k ∧ Quat.mul Quat.j Quat.j = Quat.neg Quat.one ∧
    Quat.mul Quat.j Quat.k = Quat.i ∧
    Quat.mul Quat.k Quat.i = Quat.j ∧ Quat.mul Quat.k Quat.j = Quat.neg Quat.i ∧
    Quat.mul Quat.k Quat.k = Quat.neg Quat.one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [Quat.mul, Quat.neg, Quat.one, Quat.i, Quat.j, Quat.k]

/-- **Problem 11 (b), consequence.** Condition (6) is definitely false: `ij ≠ ji`.  So the
quaternions form a skew field that is not a field. -/
theorem problem11_b_not_comm :
    Quat.mul Quat.i Quat.j ≠ Quat.mul Quat.j Quat.i ∧
      ¬ SpivakField Quat.add Quat.mul Quat.zero Quat.one := by
  have hne : Quat.mul Quat.i Quat.j ≠ Quat.mul Quat.j Quat.i := by
    intro e; have := congrArg Quat.z e
    simp [Quat.mul, Quat.i, Quat.j] at this
    norm_num at this
  exact ⟨hne, fun h => hne (h.mul_comm _ _)⟩

end Chapter28
end Spivak
