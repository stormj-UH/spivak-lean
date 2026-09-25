/-
# Spivak, *Calculus*, Chapter 4: the remaining problems

Problems of Chapter 4 (and its three appendices) not already in
`Chapter04.lean`.  Chapter 4 is about *drawing*; for each "draw"/"sketch"/
"describe the graph" problem we formalize the analytic facts the picture is
meant to display: the description of the set as a region bounded by graphs,
symmetries, periodicity, monotonicity, extreme values, asymptotic behaviour,
and the formulas of the pieces of piecewise-defined graphs.

* Problems 3, 4(i), (ii), (iv), 5: sets in the plane;
* 10: `x ± 1/x`, `x² ± 1/x²`; 11: symmetries of graphs; 12: `ᵐ√x`;
* 13: `|x|` vs `x²` and `|sin x|` vs `sin² x` (the corner);
* 14: transformations of graphs; 15: the parabola `ax² + bx + c`;
* 16: the classification of `Ax² + Bx + Cy² + Dy + E = 0` (with a correction:
  degenerate cases also occur);
* 17: `[x]`-functions; 18: the sawtooth `{x}` and its sums; 20: Thomae's
  function; 23(a): rotated coordinates as distances.
* Problem 19 (functions defined by decimal expansions) is formalized together
  with the limit questions about the same functions (Problems 5-5 and 5-28) in
  `Chapter05ProblemsB.lean`, which contains the needed digit machinery
  (theorems `ch4_problem19_*`).
* Appendix 1 (vectors): 1(a), (b), 2(c), 2(d) (equality case), 3(b), 4(a),
  5(a).
* Appendix 2 (conic sections): 1, 2, 3 (the cylinder and the Dandelin spheres).
* Appendix 3 (polar coordinates): 2, 3, 4(iii), 5, 7 (classification),
  8(a), (b), (c) (both directions), 9, 10(a), 10(d).
-/
import SpivakCalculus.Chapter04
import SpivakCalculus.Chapter06Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter04

open Set

/-- The graph of `f`: all points `(x, f x)`. -/
def graph (f : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-! ## Problem 3: regions in the plane -/

/-- Problem 3(i): `x > y` is the open half-plane below the graph of the
identity. -/
theorem problem3_i (x y : ℝ) : x > y ↔ y < id x := Iff.rfl

/-- Problem 3(ii): `x + a > y + b` is the half-plane below the line of slope `1`
through `(0, a − b)`. -/
theorem problem3_ii (a b x y : ℝ) : x + a > y + b ↔ y < x + (a - b) := by
  constructor <;> intro h <;> linarith

/-- Problem 3(iii): `y < x²` is the region strictly below the parabola. -/
theorem problem3_iii (x y : ℝ) : y < x ^ 2 ↔ ∃ t > 0, (x, y + t) ∈ graph (fun x => x ^ 2) :=
  ⟨fun h => ⟨x ^ 2 - y, by linarith, by simp [graph]⟩, fun ⟨t, ht, h⟩ => by
    simp only [graph, mem_setOf_eq] at h; linarith⟩

/-- Problem 3(iv): `y ≤ x²` is the region below the parabola, including it. -/
theorem problem3_iv (x y : ℝ) : y ≤ x ^ 2 ↔ ∃ t ≥ 0, (x, y + t) ∈ graph (fun x => x ^ 2) :=
  ⟨fun h => ⟨x ^ 2 - y, by linarith, by simp [graph]⟩, fun ⟨t, ht, h⟩ => by
    simp only [graph, mem_setOf_eq] at h; linarith⟩

/-- Problem 3(v): `|x − y| < 1` is the open strip between the lines
`y = x − 1` and `y = x + 1`. -/
theorem problem3_v (x y : ℝ) : |x - y| < 1 ↔ x - 1 < y ∧ y < x + 1 := by
  rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Problem 3(vi): `|x + y| < 1` is the open strip between the lines
`y = −x − 1` and `y = −x + 1`. -/
theorem problem3_vi (x y : ℝ) : |x + y| < 1 ↔ -x - 1 < y ∧ y < -x + 1 := by
  rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Problem 3(vii): `x + y ∈ ℤ` is the union of the parallel lines
`y = −x + n`, `n ∈ ℤ`. -/
theorem problem3_vii (x y : ℝ) : (∃ n : ℤ, x + y = n) ↔ ∃ n : ℤ, y = -x + n :=
  ⟨fun ⟨n, h⟩ => ⟨n, by linarith⟩, fun ⟨n, h⟩ => ⟨n, by linarith⟩⟩

/-- Problem 3(viii): `1/(x + y) ∈ ℤ` (with `x + y ≠ 0`) is the union of the
lines `y = −x + 1/n`, `n` a nonzero integer. -/
theorem problem3_viii (x y : ℝ) :
    (x + y ≠ 0 ∧ ∃ n : ℤ, 1 / (x + y) = n) ↔ ∃ n : ℤ, n ≠ 0 ∧ y = -x + 1 / n := by
  constructor
  · rintro ⟨hne, n, hn⟩
    have hn0 : (n : ℝ) ≠ 0 := by rw [← hn]; exact one_div_ne_zero hne
    refine ⟨n, by exact_mod_cast hn0, ?_⟩
    rw [← hn, one_div_one_div]; ring
  · rintro ⟨n, hn, rfl⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [show x + (-x + 1 / (n : ℝ)) = 1 / n by ring]
    exact ⟨one_div_ne_zero hn', n, one_div_one_div _⟩

/-- Problem 3(ix): the open disk of radius `1` about `(1, 2)`. -/
theorem problem3_ix (x y : ℝ) : (x - 1) ^ 2 + (y - 2) ^ 2 < 1 ↔ dist2 (x, y) (1, 2) < 1 := by
  simp only [dist2]
  rw [Real.sqrt_lt' one_pos, one_pow]

/-- Problem 3(x): `x² < y < x⁴` is the region between the two graphs; it is
nonempty only over `|x| > 1`. -/
theorem problem3_x (x y : ℝ) : x ^ 2 < y ∧ y < x ^ 4 ↔ 1 < |x| ∧ x ^ 2 < y ∧ y < x ^ 4 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    by_contra h
    push_neg at h
    have : x ^ 2 ≤ 1 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    nlinarith [sq_nonneg x]
  · exact fun h => h.2

/-! ## Problems 4 and 5 -/

/-- Problem 4(i): `|x| + |y| = 1` is the square with vertices `(±1, 0)`,
`(0, ±1)`. -/
theorem problem4_i (x y : ℝ) : |x| + |y| = 1 ↔ |x| ≤ 1 ∧ (y = 1 - |x| ∨ y = -(1 - |x|)) := by
  constructor
  · intro h
    refine ⟨by linarith [abs_nonneg y], ?_⟩
    have : |y| = 1 - |x| := by linarith
    rcases abs_choice y with h' | h' <;> [left; right] <;> linarith
  · rintro ⟨h1, h | h⟩ <;> rw [h]
    · rw [abs_of_nonneg (show (0:ℝ) ≤ 1 - |x| by linarith)]; ring
    · rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 1 - |x| by linarith)]; ring

/-- Problem 4(ii): `|x| − |y| = 1` consists of the four half-lines
`y = ±(|x| − 1)`, `|x| ≥ 1`. -/
theorem problem4_ii (x y : ℝ) : |x| - |y| = 1 ↔ 1 ≤ |x| ∧ (y = |x| - 1 ∨ y = -(|x| - 1)) := by
  constructor
  · intro h
    refine ⟨by linarith [abs_nonneg y], ?_⟩
    have : |y| = |x| - 1 := by linarith
    rcases abs_choice y with h' | h' <;> [left; right] <;> linarith
  · rintro ⟨h1, h | h⟩ <;> rw [h]
    · rw [abs_of_nonneg (show (0:ℝ) ≤ |x| - 1 by linarith)]; ring
    · rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ |x| - 1 by linarith)]; ring

/-- Problem 4(iv): `|1 − x| = |y − 1|` is the same pair of lines as 4(iii). -/
theorem problem4_iv (x y : ℝ) : |1 - x| = |y - 1| ↔ y = x ∨ y = 2 - x := by
  rw [abs_sub_comm, problem4_iii]

/-- Problem 5(i): `x = y²` is the parabola `y = x²` reflected in the diagonal:
the two graphs `y = ±√x`. -/
theorem problem5_i (x y : ℝ) : x = y ^ 2 ↔ 0 ≤ x ∧ (y = √x ∨ y = -√x) := by
  constructor
  · rintro rfl
    refine ⟨sq_nonneg y, ?_⟩
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice y with h | h <;> [left; right] <;> linarith
  · rintro ⟨hx, h | h⟩ <;> rw [h]
    · rw [Real.sq_sqrt hx]
    · rw [neg_sq, Real.sq_sqrt hx]

/-- Problem 5(ii): `y²/a² − x²/b² = 1` is the reflection in the diagonal of the
hyperbola `x²/a² − y²/b² = 1`. -/
theorem problem5_ii (a b x y : ℝ) :
    y ^ 2 / a ^ 2 - x ^ 2 / b ^ 2 = 1 ↔ (y, x) ∈ {p : ℝ × ℝ | p.1 ^ 2 / a ^ 2 - p.2 ^ 2 / b ^ 2 = 1} :=
  Iff.rfl

/-- Problem 5(iii): `x = |y|` is the pair of half-lines `y = ±x`, `x ≥ 0`. -/
theorem problem5_iii (x y : ℝ) : x = |y| ↔ 0 ≤ x ∧ (y = x ∨ y = -x) := by
  constructor
  · rintro rfl
    refine ⟨abs_nonneg y, ?_⟩
    rcases abs_choice y with h | h <;> [left; right] <;> linarith
  · rintro ⟨hx, h | h⟩ <;> rw [h]
    · exact (abs_of_nonneg hx).symm
    · rw [abs_neg]; exact (abs_of_nonneg hx).symm

/-- Problem 5(iv): `x = sin y` is the graph of `sin` reflected in the diagonal. -/
theorem problem5_iv (x y : ℝ) : x = Real.sin y ↔ (y, x) ∈ graph Real.sin := Iff.rfl

/-! ## Problem 10 -/

/-- Problem 10(i): `f(x) = x + 1/x`.  It is odd (so it suffices to consider
`x > 0`); for `x > 0` it is `≥ 2`, with equality only at `x = 1`; its graph lies
above the identity for `x > 0` and below for `x < 0`, approaches the identity
for large `|x|`, and becomes arbitrarily large near `0⁺`. -/
theorem problem10_i :
    (∀ x : ℝ, (-x) + 1 / (-x) = -(x + 1 / x)) ∧
      (∀ x : ℝ, 0 < x → 2 ≤ x + 1 / x ∧ (x + 1 / x = 2 ↔ x = 1)) ∧
      (∀ x : ℝ, 0 < x → x < x + 1 / x) ∧ (∀ x : ℝ, x < 0 → x + 1 / x < x) ∧
      (∀ ε > 0, ∀ x : ℝ, 1 / ε < |x| → |(x + 1 / x) - x| < ε) ∧
      (∀ M : ℝ, ∃ δ > 0, ∀ x, 0 < x → x < δ → M < x + 1 / x) := by
  refine ⟨fun x => by ring, fun x hx => ?_, fun x hx => by have := one_div_pos.mpr hx; linarith,
    fun x hx => by have := one_div_neg.mpr hx; linarith, fun ε hε x hx => ?_, fun M => ?_⟩
  · have key : x + 1 / x - 2 = (x - 1) ^ 2 / x := by field_simp; ring
    refine ⟨by have := div_nonneg (sq_nonneg (x - 1)) hx.le; linarith, ⟨fun h => ?_, fun h => by
      rw [h]; norm_num⟩⟩
    have : (x - 1) ^ 2 / x = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h | h
    · nlinarith [sq_nonneg (x - 1)]
    · linarith
  · have hx0 : 0 < |x| := lt_trans (by positivity) hx
    rw [add_sub_cancel_left, abs_div, abs_one]
    rw [div_lt_iff₀ hε] at hx
    rw [div_lt_iff₀ hx0]; linarith
  · refine ⟨1 / (|M| + 1), by positivity, fun x hx hxδ => ?_⟩
    have : |M| + 1 < 1 / x := by
      rw [lt_div_iff₀ hx]; rw [lt_div_iff₀ (by positivity)] at hxδ; linarith
    linarith [le_abs_self M]

/-- Problem 10(ii): `f(x) = x − 1/x`.  It is odd, vanishes at `±1`, lies below
the identity for `x > 0`, is increasing on `(0, ∞)`, approaches the identity for
large `|x|` and tends to `−∞` at `0⁺`. -/
theorem problem10_ii :
    (∀ x : ℝ, (-x) - 1 / (-x) = -(x - 1 / x)) ∧ (1 : ℝ) - 1 / 1 = 0 ∧
      (∀ x : ℝ, 0 < x → x - 1 / x < x) ∧
      (∀ x y : ℝ, 0 < x → x < y → x - 1 / x < y - 1 / y) ∧
      (∀ ε > 0, ∀ x : ℝ, 1 / ε < |x| → |(x - 1 / x) - x| < ε) ∧
      (∀ M : ℝ, ∃ δ > 0, ∀ x, 0 < x → x < δ → x - 1 / x < M) := by
  refine ⟨fun x => by ring, by norm_num, fun x hx => by have := one_div_pos.mpr hx; linarith,
    fun x y hx hxy => ?_, fun ε hε x hx => ?_, fun M => ?_⟩
  · have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
    linarith
  · have hx0 : 0 < |x| := lt_trans (by positivity) hx
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_one]
    rw [div_lt_iff₀ hε] at hx
    rw [div_lt_iff₀ hx0]; linarith
  · refine ⟨min 1 (1 / (|M| + 1)), by positivity, fun x hx hxδ => ?_⟩
    have h1 : x < 1 := lt_of_lt_of_le hxδ (min_le_left _ _)
    have h2 : x < 1 / (|M| + 1) := lt_of_lt_of_le hxδ (min_le_right _ _)
    have : |M| + 1 < 1 / x := by
      rw [lt_div_iff₀ hx]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
    linarith [neg_abs_le M]

/-- Problem 10(iii): `f(x) = x² + 1/x²`.  It is even, `≥ 2` (for `x ≠ 0`) with
equality exactly at `±1`, and lies above the parabola `y = x²`. -/
theorem problem10_iii :
    (∀ x : ℝ, (-x) ^ 2 + 1 / (-x) ^ 2 = x ^ 2 + 1 / x ^ 2) ∧
      (∀ x : ℝ, x ≠ 0 → 2 ≤ x ^ 2 + 1 / x ^ 2 ∧ (x ^ 2 + 1 / x ^ 2 = 2 ↔ x = 1 ∨ x = -1)) ∧
      (∀ x : ℝ, x ≠ 0 → x ^ 2 < x ^ 2 + 1 / x ^ 2) := by
  refine ⟨fun x => by ring, fun x hx => ?_, fun x hx => by
    have : 0 < 1 / x ^ 2 := by positivity
    linarith⟩
  have hx2 : 0 < x ^ 2 := by positivity
  have key : x ^ 2 + 1 / x ^ 2 - 2 = (x ^ 2 - 1) ^ 2 / x ^ 2 := by field_simp; ring
  refine ⟨by have := div_nonneg (sq_nonneg (x ^ 2 - 1)) hx2.le; linarith, ⟨fun h => ?_, ?_⟩⟩
  · have : (x ^ 2 - 1) ^ 2 / x ^ 2 = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h | h
    · have : (x - 1) * (x + 1) = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
      rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> linarith
    · linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Problem 10(iv): `f(x) = x² − 1/x²`.  It is even, vanishes exactly at `±1`
(among `x ≠ 0`), is increasing on `(0, ∞)`, and lies below the parabola. -/
theorem problem10_iv :
    (∀ x : ℝ, (-x) ^ 2 - 1 / (-x) ^ 2 = x ^ 2 - 1 / x ^ 2) ∧
      (∀ x : ℝ, x ≠ 0 → (x ^ 2 - 1 / x ^ 2 = 0 ↔ x = 1 ∨ x = -1)) ∧
      (∀ x y : ℝ, 0 < x → x < y → x ^ 2 - 1 / x ^ 2 < y ^ 2 - 1 / y ^ 2) ∧
      (∀ x : ℝ, x ≠ 0 → x ^ 2 - 1 / x ^ 2 < x ^ 2) := by
  refine ⟨fun x => by ring, fun x hx => ?_, fun x y hx hxy => ?_, fun x hx => by
    have : 0 < 1 / x ^ 2 := by positivity
    linarith⟩
  · have hx2 : 0 < x ^ 2 := by positivity
    have key : x ^ 2 - 1 / x ^ 2 = (x ^ 2 - 1) * (x ^ 2 + 1) / x ^ 2 := by field_simp; ring
    rw [key, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · rcases mul_eq_zero.mp h with h' | h'
        · have : (x - 1) * (x + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h'' | h'' <;> [left; right] <;> linarith
        · nlinarith
      · linarith
    · rintro (rfl | rfl) <;> norm_num
  · have h1 : x ^ 2 < y ^ 2 := by nlinarith
    have h2 : 1 / y ^ 2 < 1 / x ^ 2 := one_div_lt_one_div_of_lt (by positivity) h1
    linarith

/-! ## Problem 11: symmetries of graphs -/

/-- Problem 11(i): `f` is even iff its graph is symmetric in the vertical axis. -/
theorem problem11_i (f : ℝ → ℝ) :
    (∀ x, f (-x) = f x) ↔ ∀ x y, (x, y) ∈ graph f → (-x, y) ∈ graph f := by
  simp only [graph, mem_setOf_eq]
  constructor
  · intro h x y hy; rw [hy, h]
  · intro h x; exact (h x (f x) rfl).symm

/-- Problem 11(ii): `f` is odd iff its graph is symmetric through the origin. -/
theorem problem11_ii (f : ℝ → ℝ) :
    (∀ x, f (-x) = -f x) ↔ ∀ x y, (x, y) ∈ graph f → (-x, -y) ∈ graph f := by
  simp only [graph, mem_setOf_eq]
  constructor
  · intro h x y hy; rw [hy, h]
  · intro h x; have := h x (f x) rfl; linarith

/-- Problem 11(iii): `f` is nonnegative iff its graph lies in the closed upper
half-plane. -/
theorem problem11_iii (f : ℝ → ℝ) : (∀ x, 0 ≤ f x) ↔ graph f ⊆ {p | 0 ≤ p.2} := by
  simp only [graph, setOf_subset_setOf]
  constructor
  · intro h p hp; rw [hp]; exact h _
  · intro h x; exact h (x, f x) rfl

/-- Problem 11(iv): `f` has period `a` iff its graph is invariant under the
horizontal translation by `a`. -/
theorem problem11_iv (f : ℝ → ℝ) (a : ℝ) :
    (∀ x, f x = f (x + a)) ↔ ∀ x y, (x, y) ∈ graph f → (x + a, y) ∈ graph f := by
  simp only [graph, mem_setOf_eq]
  constructor
  · intro h x y hy; rw [hy, h]
  · intro h x; exact (h x (f x) rfl)

/-! ## Problem 12: `ᵐ√x` -/

/-- Problem 12, `m` odd: `ᵐ√x` is defined for all `x` — every `x` has exactly
one real `m`-th root — and it is increasing; its graph is the reflection of the
graph of `y = xᵐ` in the diagonal. -/
theorem problem12_odd {m : ℕ} (hm : Odd m) :
    (∀ x : ℝ, ∃! y : ℝ, y ^ m = x) ∧ StrictMono (fun y : ℝ => y ^ m) := by
  have hmono : StrictMono (fun y : ℝ => y ^ m) := hm.strictMono_pow
  refine ⟨fun x => ?_, hmono⟩
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hroot : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / m)) ^ m = t := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div, inv_mul_cancel₀ (by exact_mod_cast hm0),
      Real.rpow_one]
  refine ⟨if 0 ≤ x then x ^ ((1 : ℝ) / m) else -((-x) ^ ((1 : ℝ) / m)), ?_, fun y hy => ?_⟩
  · split_ifs with h
    · exact hroot x h
    · show (-(-x) ^ ((1 : ℝ) / m)) ^ m = x
      rw [hm.neg_pow, hroot (-x) (by linarith)]; ring
  · apply hmono.injective
    simp only
    rw [hy]
    split_ifs with h
    · exact (hroot x h).symm
    · rw [hm.neg_pow, hroot (-x) (by linarith)]; ring

/-- Problem 12, `m` even (`m ≥ 2`): `ᵐ√x` means the *positive* root — each
`x ≥ 0` has exactly one nonnegative `m`-th root, negative `x` have none — and it
is increasing. -/
theorem problem12_even {m : ℕ} (hm : Even m) (hm0 : m ≠ 0) :
    (∀ x : ℝ, 0 ≤ x → ∃! y : ℝ, 0 ≤ y ∧ y ^ m = x) ∧ (∀ x : ℝ, x < 0 → ¬ ∃ y : ℝ, y ^ m = x) ∧
      StrictMonoOn (fun y : ℝ => y ^ m) (Ici 0) := by
  have hroot : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / m)) ^ m = t := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div, inv_mul_cancel₀ (by exact_mod_cast hm0),
      Real.rpow_one]
  have hmono : StrictMonoOn (fun y : ℝ => y ^ m) (Ici 0) :=
    fun a ha b hb hab => pow_lt_pow_left₀ hab ha hm0
  refine ⟨fun x hx => ⟨x ^ ((1 : ℝ) / m), ⟨by positivity, hroot x hx⟩, fun y ⟨hy0, hy⟩ => ?_⟩,
    fun x hx ⟨y, hy⟩ => ?_, hmono⟩
  · apply hmono.injOn hy0 (show (0:ℝ) ≤ x ^ ((1 : ℝ) / m) by positivity)
    simp only; rw [hy, hroot x hx]
  · have := hm.pow_nonneg y; linarith

/-! ## Problem 13 -/

/-- Problem 13(a): `|x|` and `x²` agree at `0` and `±1`; `x² < |x|` for
`0 < |x| < 1` and `x² > |x|` for `|x| > 1`.  (The clue for part (b): `|x|` has a
corner at `0`, while `x²` is differentiable there.) -/
theorem problem13_a :
    (∀ x : ℝ, x ^ 2 = |x| ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
      (∀ x : ℝ, 0 < |x| → |x| < 1 → x ^ 2 < |x|) ∧ (∀ x : ℝ, 1 < |x| → |x| < x ^ 2) ∧
      ¬ Chapter09.DifferentiableAtPoint (fun x => |x|) 0 ∧
      Chapter09.HasDerivAtPoint (fun x => x ^ 2) 0 0 := by
  refine ⟨fun x => ?_, fun x h0 h1 => ?_, fun x h1 => ?_, Chapter09.abs_not_differentiable, ?_⟩
  · rw [← sq_abs]
    constructor
    · intro h
      have : |x| * (|x| - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · left; exact abs_eq_zero.mp h'
      · right; rcases abs_choice x with h'' | h'' <;> [left; right] <;> linarith
    · rintro (rfl | rfl | rfl) <;> norm_num
  · rw [← sq_abs]; nlinarith
  · rw [← sq_abs]; nlinarith
  · apply Bridge.of_hasDerivAt
    simpa using hasDerivAt_pow 2 (0:ℝ)

/-- Problem 13(b): the "important difference" between `|sin x|` and `sin² x`:
the graph of `|sin x|` has a corner at `0` (it is not differentiable there),
while `sin² x` is differentiable at `0` with derivative `0`. -/
theorem problem13_b :
    ¬ Chapter09.DifferentiableAtPoint (fun x => |Real.sin x|) 0 ∧
      Chapter09.HasDerivAtPoint (fun x => Real.sin x ^ 2) 0 0 := by
  constructor
  · rintro ⟨d, hd⟩
    have h1 := Bridge.to_hasDerivAt hd
    have h2 : HasDerivAt Real.arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have h3 : HasDerivAt ((fun x => |Real.sin x|) ∘ Real.arcsin) (d * 1) 0 := by
      have h1' : HasDerivAt (fun x => |Real.sin x|) d (Real.arcsin 0) := by simpa using h1
      have := h1'.comp (0:ℝ) h2
      simpa using this
    have h4 : HasDerivAt (fun x : ℝ => |x|) (d * 1) 0 := by
      apply h3.congr_of_eventuallyEq
      have : ∀ᶠ x in nhds (0:ℝ), x ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [this] with x hx
      simp [Real.sin_arcsin hx.1.le hx.2.le]
    exact Chapter09.abs_not_differentiable ⟨d * 1, Bridge.of_hasDerivAt h4⟩
  · apply Bridge.of_hasDerivAt
    have := (hasDerivAt_pow 2 (Real.sin 0)).comp (0:ℝ) (Real.hasDerivAt_sin 0)
    simpa [Function.comp_def] using this

/-! ## Problem 14: transforming graphs -/

/-- Problem 14(i): the graph of `f + c` is the graph of `f` moved up by `c`. -/
theorem problem14_i (f : ℝ → ℝ) (c x y : ℝ) :
    (x, y) ∈ graph (fun x => f x + c) ↔ (x, y - c) ∈ graph f := by
  simp only [graph, mem_setOf_eq]; constructor <;> intro h <;> linarith

/-- Problem 14(ii): the graph of `f(x + c)` is the graph of `f` moved `c` to
the *left*. -/
theorem problem14_ii (f : ℝ → ℝ) (c x y : ℝ) :
    (x, y) ∈ graph (fun x => f (x + c)) ↔ (x + c, y) ∈ graph f := Iff.rfl

/-- Problem 14(iii): the graph of `c·f`: the horizontal axis if `c = 0`;
otherwise the graph of `f` stretched vertically by the factor `c` (and
reflected in the horizontal axis when `c < 0`). -/
theorem problem14_iii (f : ℝ → ℝ) (c : ℝ) :
    (c = 0 → graph (fun x => c * f x) = {p | p.2 = 0}) ∧
      (c ≠ 0 → ∀ x y, (x, y) ∈ graph (fun x => c * f x) ↔ (x, y / c) ∈ graph f) := by
  refine ⟨fun hc => by ext p; simp [graph, hc], fun hc x y => ?_⟩
  simp only [graph, mem_setOf_eq]
  rw [div_eq_iff hc]; constructor <;> intro h <;> linarith

/-- Problem 14(iv): the graph of `f(cx)` (`c ≠ 0`) is the graph of `f`
compressed horizontally by the factor `c` (reflected when `c < 0`); for `c = 0`
it is the horizontal line at height `f(0)`. -/
theorem problem14_iv (f : ℝ → ℝ) (c : ℝ) :
    (∀ x y, (x, y) ∈ graph (fun x => f (c * x)) ↔ (c * x, y) ∈ graph f) ∧
      (c = 0 → graph (fun x => f (c * x)) = {p | p.2 = f 0}) ∧
      (c ≠ 0 → ∀ u y, (u, y) ∈ graph f ↔ (u / c, y) ∈ graph (fun x => f (c * x))) := by
  refine ⟨fun x y => Iff.rfl, fun hc => by ext p; simp [graph, hc], fun hc u y => ?_⟩
  simp only [graph, mem_setOf_eq, mul_div_cancel₀ u hc]

/-- Problem 14(v): the graph of `f(1/x)`: `(x, y)` (`x ≠ 0`) is on it iff
`(1/x, y)` is on the graph of `f`. -/
theorem problem14_v (f : ℝ → ℝ) (x y : ℝ) :
    (x, y) ∈ graph (fun x => f (1 / x)) ↔ (1 / x, y) ∈ graph f := Iff.rfl

/-- Problem 14(vi): the graph of `f(|x|)` agrees with that of `f` for `x ≥ 0`
and is symmetric in the vertical axis. -/
theorem problem14_vi (f : ℝ → ℝ) :
    (∀ x y, 0 ≤ x → ((x, y) ∈ graph (fun x => f |x|) ↔ (x, y) ∈ graph f)) ∧
      ∀ x y, (x, y) ∈ graph (fun x => f |x|) → (-x, y) ∈ graph (fun x => f |x|) := by
  refine ⟨fun x y hx => by simp [graph, abs_of_nonneg hx], fun x y h => ?_⟩
  simp only [graph, mem_setOf_eq, abs_neg] at h ⊢; exact h

/-- Problem 14(vii): the graph of `|f|`: the part of the graph of `f` on or
above the horizontal axis, together with the reflection of the part below it. -/
theorem problem14_vii (f : ℝ → ℝ) (x y : ℝ) :
    (x, y) ∈ graph (fun x => |f x|) ↔
      ((x, y) ∈ graph f ∧ 0 ≤ y) ∨ ((x, -y) ∈ graph f ∧ 0 < y) := by
  simp only [graph, mem_setOf_eq]
  constructor
  · rintro rfl
    rcases le_or_gt 0 (f x) with h | h
    · left; exact ⟨abs_of_nonneg h, abs_nonneg _⟩
    · right; rw [abs_of_neg h]; exact ⟨by ring, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [← h1, abs_of_nonneg h2]
    · rw [← h1, abs_neg, abs_of_pos h2]

/-- Problem 14(viii): the graph of `max(f, 0)`: the graph of `f` where
`f ≥ 0`, the horizontal axis where `f < 0`. -/
theorem problem14_viii (f : ℝ → ℝ) (x y : ℝ) :
    (x, y) ∈ graph (fun x => max (f x) 0) ↔ ((x, y) ∈ graph f ∧ 0 ≤ y) ∨ (f x < 0 ∧ y = 0) := by
  simp only [graph, mem_setOf_eq]
  constructor
  · rintro rfl
    rcases le_or_gt 0 (f x) with h | h
    · left; rw [max_eq_left h]; exact ⟨rfl, h⟩
    · right; exact ⟨h, max_eq_right h.le⟩
  · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩)
    · rw [max_eq_left h]
    · rw [max_eq_right h.le]

/-- Problem 14(ix): the graph of `min(f, 0)`: the graph of `f` where `f ≤ 0`,
the horizontal axis where `f > 0`. -/
theorem problem14_ix (f : ℝ → ℝ) (x y : ℝ) :
    (x, y) ∈ graph (fun x => min (f x) 0) ↔ ((x, y) ∈ graph f ∧ y ≤ 0) ∨ (0 < f x ∧ y = 0) := by
  simp only [graph, mem_setOf_eq]
  constructor
  · rintro rfl
    rcases le_or_gt (f x) 0 with h | h
    · left; rw [min_eq_left h]; exact ⟨rfl, h⟩
    · right; exact ⟨h, min_eq_right h.le⟩
  · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩)
    · rw [min_eq_left h]
    · rw [min_eq_right h.le]

/-- Problem 14(x): the graph of `max(f, 1)`: the graph of `f` where `f ≥ 1`,
the horizontal line at height `1` where `f < 1`. -/
theorem problem14_x (f : ℝ → ℝ) (x y : ℝ) :
    (x, y) ∈ graph (fun x => max (f x) 1) ↔ ((x, y) ∈ graph f ∧ 1 ≤ y) ∨ (f x < 1 ∧ y = 1) := by
  simp only [graph, mem_setOf_eq]
  constructor
  · rintro rfl
    rcases le_or_gt 1 (f x) with h | h
    · left; rw [max_eq_left h]; exact ⟨rfl, h⟩
    · right; exact ⟨h, max_eq_right h.le⟩
  · rintro (⟨rfl, h⟩ | ⟨h, rfl⟩)
    · rw [max_eq_left h]
    · rw [max_eq_right h.le]

/-! ## Problem 15: the parabola -/

/-- Problem 15: for `a ≠ 0` the graph of `ax² + bx + c` is the graph of `ax²`
translated so that its vertex is at `(−b/2a, c − b²/4a)`; it is symmetric
about the vertical line `x = −b/2a`, and the vertex is the lowest point if
`a > 0` (the highest if `a < 0`). -/
theorem problem15 {a b c : ℝ} (ha : a ≠ 0) :
    (∀ x y, (x, y) ∈ graph (fun x => a * x ^ 2 + b * x + c) ↔
      (x + b / (2 * a), y - (c - b ^ 2 / (4 * a))) ∈ graph (fun x => a * x ^ 2)) ∧
      (∀ t, a * (-b / (2 * a) + t) ^ 2 + b * (-b / (2 * a) + t) + c =
        a * (-b / (2 * a) - t) ^ 2 + b * (-b / (2 * a) - t) + c) ∧
      (0 < a → ∀ x, c - b ^ 2 / (4 * a) ≤ a * x ^ 2 + b * x + c) ∧
      (a < 0 → ∀ x, a * x ^ 2 + b * x + c ≤ c - b ^ 2 / (4 * a)) := by
  have key : ∀ x, a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 + (c - b ^ 2 / (4 * a)) := by
    intro x; field_simp; ring
  refine ⟨fun x y => ?_, fun t => by rw [key, key]; ring_nf, fun hpos x => ?_, fun hneg x => ?_⟩
  · simp only [graph, mem_setOf_eq]; rw [key x]; constructor <;> intro h <;> linarith
  · rw [key x]; nlinarith [sq_nonneg (x + b / (2 * a))]
  · rw [key x]; nlinarith [sq_nonneg (x + b / (2 * a))]

/-! ## Problem 16: `Ax² + Bx + Cy² + Dy + E = 0` -/

/-- An ellipse with axes parallel to the coordinate axes. -/
def IsEllipse (S : Set (ℝ × ℝ)) : Prop :=
  ∃ h k p q : ℝ, 0 < p ∧ 0 < q ∧ S = {z | ((z.1 - h) / p) ^ 2 + ((z.2 - k) / q) ^ 2 = 1}

/-- A hyperbola with axes parallel to the coordinate axes. -/
def IsHyperbola (S : Set (ℝ × ℝ)) : Prop :=
  ∃ h k p q : ℝ, 0 < p ∧ 0 < q ∧ (S = {z | ((z.1 - h) / p) ^ 2 - ((z.2 - k) / q) ^ 2 = 1} ∨
    S = {z | ((z.2 - k) / q) ^ 2 - ((z.1 - h) / p) ^ 2 = 1})

/-- A parabola with vertical or horizontal axis. -/
def IsParabola (S : Set (ℝ × ℝ)) : Prop :=
  ∃ α β γ : ℝ, α ≠ 0 ∧ (S = {z | z.2 = α * z.1 ^ 2 + β * z.1 + γ} ∨
    S = {z | z.1 = α * z.2 ^ 2 + β * z.2 + γ})

/-- A straight line. -/
def IsLine (L : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ L = {z | a * z.1 + b * z.2 + c = 0}

/-- `A u² = K` (with `A ≠ 0`) as a condition on `u`: no solutions, one, or two. -/
theorem sq_eq_cases {A K : ℝ} (hA : A ≠ 0) :
    (K / A < 0 ∧ ∀ u : ℝ, A * u ^ 2 ≠ K) ∨ (K = 0 ∧ ∀ u : ℝ, A * u ^ 2 = K ↔ u = 0) ∨
      (0 < K / A ∧ ∀ u : ℝ, A * u ^ 2 = K ↔ u = √(K / A) ∨ u = -√(K / A)) := by
  rcases lt_trichotomy (K / A) 0 with h | h | h
  · left
    refine ⟨h, fun u hu => ?_⟩
    have : K / A = u ^ 2 := by rw [← hu]; field_simp
    nlinarith [sq_nonneg u]
  · right; left
    have hK : K = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h hA
    refine ⟨hK, fun u => ?_⟩
    rw [hK]; constructor
    · intro hu; rcases mul_eq_zero.mp hu with h | h
      · exact absurd h hA
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · rintro rfl; ring
  · right; right
    refine ⟨h, fun u => ?_⟩
    have hs := Real.sq_sqrt h.le
    constructor
    · intro hu
      have : u ^ 2 = √(K / A) ^ 2 := by rw [hs, ← hu]; field_simp
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    · rintro (rfl | rfl)
      · rw [hs]; field_simp
      · rw [neg_sq, hs]; field_simp

theorem sq_div_sqrt (u t : ℝ) (ht : 0 < t) : (u / √t) ^ 2 = u ^ 2 / t := by
  rw [div_pow, Real.sq_sqrt ht.le]

/-- A set with two distinct points is not a single point. -/
theorem two_points_ne_singleton {S : Set (ℝ × ℝ)} {P Q R : ℝ × ℝ} (hQ : Q ∈ S) (hR : R ∈ S)
    (hQR : Q ≠ R) : S ≠ {P} := by
  rintro rfl; exact hQR (hQ.trans hR.symm)

/-- Problem 16.  If `A` and `C` are not both `0`, the set of `(x, y)` with
`Ax² + Bx + Cy² + Dy + E = 0` is an ellipse, a hyperbola or a parabola (with
axes parallel to the coordinate axes) — or else it is empty, a single point, or
a union of (at most) two straight lines.

**Correction to Spivak:** the degenerate possibilities "a single point" and
"one or two straight lines" also occur, besides `∅` (see `problem16_degenerate`);
e.g. `x² + y² = 0`, `x² − y² = 0`, `x² − 1 = 0`. -/
theorem problem16 {A B C D E : ℝ} (hAC : A ≠ 0 ∨ C ≠ 0) :
    IsEllipse {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} ∨
      IsHyperbola {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} ∨
      IsParabola {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} ∨
      {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} = ∅ ∨
      (∃ P, {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} = {P}) ∨
      ∃ L₁ L₂, IsLine L₁ ∧ IsLine L₂ ∧
        {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} = L₁ ∪ L₂ := by
  set S := {z : ℝ × ℝ | A * z.1 ^ 2 + B * z.1 + C * z.2 ^ 2 + D * z.2 + E = 0} with hS
  by_cases hA : A = 0
  · -- `A = 0`, `C ≠ 0`
    have hC : C ≠ 0 := hAC.resolve_left (not_not.mpr hA)
    by_cases hB : B = 0
    · -- `C(y − k)² = K`: horizontal lines, or nothing
      have hid : ∀ y : ℝ, C * y ^ 2 + D * y + E =
          C * (y - -D / (2 * C)) ^ 2 - (D ^ 2 / (4 * C) - E) := by intro y; field_simp; ring
      set k := -D / (2 * C)
      set K := D ^ 2 / (4 * C) - E
      have key : ∀ z : ℝ × ℝ, z ∈ S ↔ C * (z.2 - k) ^ 2 = K := by
        intro z; simp only [hS, mem_setOf_eq, hA, hB, zero_mul, zero_add]
        rw [hid]
        constructor <;> intro h <;> linarith
      rcases sq_eq_cases (K := K) hC with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; right; left
        ext z; simp only [mem_empty_iff_false, iff_false]; intro hz; exact h2 _ ((key z).mp hz)
      · right; right; right; right; right
        refine ⟨{z | 0 * z.1 + 1 * z.2 + -k = 0}, {z | 0 * z.1 + 1 * z.2 + -k = 0},
          ⟨0, 1, -k, Or.inr one_ne_zero, rfl⟩, ⟨0, 1, -k, Or.inr one_ne_zero, rfl⟩, ?_⟩
        ext z; rw [key, h2, union_self]; simp only [mem_setOf_eq]
        constructor <;> intro h <;> linarith
      · right; right; right; right; right
        set r := √(K / C)
        refine ⟨{z | 0 * z.1 + 1 * z.2 + -(k + r) = 0}, {z | 0 * z.1 + 1 * z.2 + -(k - r) = 0},
          ⟨0, 1, _, Or.inr one_ne_zero, rfl⟩, ⟨0, 1, _, Or.inr one_ne_zero, rfl⟩, ?_⟩
        ext z; rw [key, h2]; simp only [mem_union, mem_setOf_eq]
        constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    · -- `B ≠ 0`: a parabola with horizontal axis
      right; right; left
      refine ⟨-C / B, -D / B, -E / B, div_ne_zero (neg_ne_zero.mpr hC) hB, Or.inr ?_⟩
      ext z; simp only [hS, mem_setOf_eq, hA]
      constructor <;> intro h
      · field_simp; linear_combination h
      · field_simp at h; linear_combination h
  by_cases hC : C = 0
  · -- `C = 0`, `A ≠ 0`
    by_cases hD : D = 0
    · have hid : ∀ x : ℝ, A * x ^ 2 + B * x + E =
          A * (x - -B / (2 * A)) ^ 2 - (B ^ 2 / (4 * A) - E) := by intro x; field_simp; ring
      set h := -B / (2 * A)
      set K := B ^ 2 / (4 * A) - E
      have key : ∀ z : ℝ × ℝ, z ∈ S ↔ A * (z.1 - h) ^ 2 = K := by
        intro z; simp only [hS, mem_setOf_eq, hC, hD, zero_mul, add_zero]
        rw [hid]
        constructor <;> intro h <;> linarith
      rcases sq_eq_cases (K := K) hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; right; left
        ext z; simp only [mem_empty_iff_false, iff_false]; intro hz; exact h2 _ ((key z).mp hz)
      · right; right; right; right; right
        refine ⟨{z | 1 * z.1 + 0 * z.2 + -h = 0}, {z | 1 * z.1 + 0 * z.2 + -h = 0},
          ⟨1, 0, -h, Or.inl one_ne_zero, rfl⟩, ⟨1, 0, -h, Or.inl one_ne_zero, rfl⟩, ?_⟩
        ext z; rw [key, h2, union_self]; simp only [mem_setOf_eq]
        constructor <;> intro h <;> linarith
      · right; right; right; right; right
        set r := √(K / A)
        refine ⟨{z | 1 * z.1 + 0 * z.2 + -(h + r) = 0}, {z | 1 * z.1 + 0 * z.2 + -(h - r) = 0},
          ⟨1, 0, _, Or.inl one_ne_zero, rfl⟩, ⟨1, 0, _, Or.inl one_ne_zero, rfl⟩, ?_⟩
        ext z; rw [key, h2]; simp only [mem_union, mem_setOf_eq]
        constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    · right; right; left
      refine ⟨-A / D, -B / D, -E / D, div_ne_zero (neg_ne_zero.mpr hA) hD, Or.inl ?_⟩
      ext z; simp only [hS, mem_setOf_eq, hC]
      constructor <;> intro h
      · field_simp; linear_combination h
      · field_simp at h; linear_combination h
  -- `A ≠ 0`, `C ≠ 0`
  have hid : ∀ x y : ℝ, A * x ^ 2 + B * x + C * y ^ 2 + D * y + E =
      A * (x - -B / (2 * A)) ^ 2 + C * (y - -D / (2 * C)) ^ 2 -
        (B ^ 2 / (4 * A) + D ^ 2 / (4 * C) - E) := by intro x y; field_simp; ring
  set h := -B / (2 * A)
  set k := -D / (2 * C)
  set K := B ^ 2 / (4 * A) + D ^ 2 / (4 * C) - E
  have key : ∀ z : ℝ × ℝ, z ∈ S ↔ A * (z.1 - h) ^ 2 + C * (z.2 - k) ^ 2 = K := by
    intro z; simp only [hS, mem_setOf_eq]
    rw [hid]
    constructor <;> intro h <;> linarith
  have hAC' : A / C = (A * C) / C ^ 2 := by field_simp
  rcases lt_or_gt_of_ne (mul_ne_zero hA hC) with hneg | hpos
  · -- `AC < 0`
    rcases lt_trichotomy (K / A) 0 with hK | hK | hK
    · -- hyperbola opening vertically
      have hKC : 0 < K / C := by
        have : K / C = (K / A) * (A / C) := by field_simp
        rw [this]; exact mul_pos_of_neg_of_neg hK (by
          rw [hAC']; exact div_neg_of_neg_of_pos hneg (by positivity))
      have hKA : 0 < -K / A := by rw [neg_div]; linarith
      right; left
      refine ⟨h, k, √(-K / A), √(K / C), Real.sqrt_pos.mpr hKA, Real.sqrt_pos.mpr hKC, Or.inr ?_⟩
      ext z; rw [key]; simp only [mem_setOf_eq]
      rw [sq_div_sqrt _ _ hKC, sq_div_sqrt _ _ hKA]
      have hK0 : K ≠ 0 := by rintro hK0; rw [hK0, zero_div] at hKC; exact lt_irrefl 0 hKC
      rw [show (z.2 - k) ^ 2 / (K / C) - (z.1 - h) ^ 2 / (-K / A) =
        (A * (z.1 - h) ^ 2 + C * (z.2 - k) ^ 2) / K by field_simp; ring, div_eq_one_iff_eq hK0]
    · -- two crossing lines
      have hK0 : K = 0 := by
        rcases div_eq_zero_iff.mp hK with h | h
        · exact h
        · exact absurd h hA
      have hr : 0 < -A / C := by
        rw [neg_div, hAC', ← neg_div]; exact div_pos (by linarith) (by positivity)
      set r := √(-A / C)
      have hr2 : r ^ 2 = -A / C := Real.sq_sqrt hr.le
      have hCr : C * r ^ 2 = -A := by rw [hr2]; field_simp
      right; right; right; right; right
      refine ⟨{z | r * z.1 + (-1) * z.2 + (k - r * h) = 0}, {z | (-r) * z.1 + (-1) * z.2 + (k + r * h) = 0},
        ⟨_, _, _, Or.inr (by norm_num), rfl⟩, ⟨_, _, _, Or.inr (by norm_num), rfl⟩, ?_⟩
      ext z; rw [key, hK0]; simp only [mem_union, mem_setOf_eq]
      constructor
      · intro hz
        have hC0 : C * ((z.2 - k) ^ 2 - r ^ 2 * (z.1 - h) ^ 2) = 0 := by
          linear_combination hz - (z.1 - h) ^ 2 * hCr
        have : (z.2 - k) ^ 2 - r ^ 2 * (z.1 - h) ^ 2 = 0 := (mul_eq_zero.mp hC0).resolve_left hC
        have : (z.2 - k - r * (z.1 - h)) * (z.2 - k + r * (z.1 - h)) = 0 := by linear_combination this
        rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> linarith
      · intro hz
        have : (z.2 - k) ^ 2 = r ^ 2 * (z.1 - h) ^ 2 := by
          rcases hz with h' | h'
          · rw [show z.2 - k = r * (z.1 - h) by linarith]; ring
          · rw [show z.2 - k = -(r * (z.1 - h)) by linarith]; ring
        linear_combination C * this + (z.1 - h) ^ 2 * hCr
    · -- hyperbola opening horizontally
      have hKC : 0 < -K / C := by
        have : -K / C = (K / A) * (-A / C) := by field_simp
        rw [this]; refine mul_pos hK ?_
        rw [neg_div, hAC', ← neg_div]; exact div_pos (by linarith) (by positivity)
      right; left
      refine ⟨h, k, √(K / A), √(-K / C), Real.sqrt_pos.mpr hK, Real.sqrt_pos.mpr hKC, Or.inl ?_⟩
      ext z; rw [key]; simp only [mem_setOf_eq]
      rw [sq_div_sqrt _ _ hK, sq_div_sqrt _ _ hKC]
      have hK0 : K ≠ 0 := by rintro hK0; rw [hK0, zero_div] at hK; exact lt_irrefl 0 hK
      rw [show (z.1 - h) ^ 2 / (K / A) - (z.2 - k) ^ 2 / (-K / C) =
        (A * (z.1 - h) ^ 2 + C * (z.2 - k) ^ 2) / K by field_simp; ring, div_eq_one_iff_eq hK0]
  · -- `AC > 0`
    have hsame : 0 < A / C := by rw [hAC']; exact div_pos hpos (by positivity)
    rcases lt_trichotomy (K / A) 0 with hK | hK | hK
    · right; right; right; left
      ext z; simp only [mem_empty_iff_false, iff_false]; intro hz
      rw [key] at hz
      have hAK : A * K < 0 := by
        have : K / A * A ^ 2 < 0 := mul_neg_of_neg_of_pos hK (by positivity)
        rwa [show K / A * A ^ 2 = A * K by field_simp] at this
      have e : (A * (z.1 - h)) ^ 2 + (A * C) * (z.2 - k) ^ 2 = A * K := by linear_combination A * hz
      nlinarith [sq_nonneg (A * (z.1 - h)), mul_nonneg hpos.le (sq_nonneg (z.2 - k))]
    · right; right; right; right; left
      have hK0 : K = 0 := by
        rcases div_eq_zero_iff.mp hK with h | h
        · exact h
        · exact absurd h hA
      refine ⟨(h, k), ?_⟩
      ext z; rw [key, hK0]; simp only [mem_singleton_iff]
      constructor
      · intro hz
        have e1 : (A * (z.1 - h)) ^ 2 + (A * C) * (z.2 - k) ^ 2 = 0 := by linear_combination A * hz
        have p1 := sq_nonneg (A * (z.1 - h))
        have p2 := mul_nonneg hpos.le (sq_nonneg (z.2 - k))
        have q1 : (A * (z.1 - h)) ^ 2 = 0 := by linarith
        have q2 : (A * C) * (z.2 - k) ^ 2 = 0 := by linarith
        have h1 : z.1 - h = 0 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp q1
          exact (mul_eq_zero.mp this).resolve_left hA
        have h2 : z.2 - k = 0 := by
          have := (mul_eq_zero.mp q2).resolve_left hpos.ne'
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        exact Prod.ext (by simp; linarith) (by simp; linarith)
      · rintro rfl; simp
    · left
      have hKC : 0 < K / C := by
        have : K / C = (K / A) * (A / C) := by field_simp
        rw [this]; exact mul_pos hK hsame
      refine ⟨h, k, √(K / A), √(K / C), Real.sqrt_pos.mpr hK, Real.sqrt_pos.mpr hKC, ?_⟩
      ext z; rw [key]; simp only [mem_setOf_eq]
      rw [sq_div_sqrt _ _ hK, sq_div_sqrt _ _ hKC]
      have hK0 : K ≠ 0 := by rintro hK0; rw [hK0, zero_div] at hK; exact lt_irrefl 0 hK
      rw [show (z.1 - h) ^ 2 / (K / A) + (z.2 - k) ^ 2 / (K / C) =
        (A * (z.1 - h) ^ 2 + C * (z.2 - k) ^ 2) / K by field_simp, div_eq_one_iff_eq hK0]

/-- The degenerate cases of Problem 16 really occur: `x² + y² = 0` is a single
point (so it is not an ellipse, hyperbola or parabola, each of which has at
least two points), `x² − y² = 0` is two crossing lines, and `x² − 1 = 0` two
parallel lines. -/
theorem problem16_degenerate :
    {z : ℝ × ℝ | 1 * z.1 ^ 2 + 0 * z.1 + 1 * z.2 ^ 2 + 0 * z.2 + 0 = 0} = {(0, 0)} ∧
      ¬ IsEllipse {((0:ℝ), (0:ℝ))} ∧ ¬ IsHyperbola {((0:ℝ), (0:ℝ))} ∧
      ¬ IsParabola {((0:ℝ), (0:ℝ))} ∧
      {z : ℝ × ℝ | 1 * z.1 ^ 2 + 0 * z.1 + (-1) * z.2 ^ 2 + 0 * z.2 + 0 = 0} =
        {z | 1 * z.1 + (-1) * z.2 + 0 = 0} ∪ {z | 1 * z.1 + 1 * z.2 + 0 = 0} ∧
      {z : ℝ × ℝ | 1 * z.1 ^ 2 + 0 * z.1 + 0 * z.2 ^ 2 + 0 * z.2 + (-1) = 0} =
        {z | 1 * z.1 + 0 * z.2 + (-1) = 0} ∪ {z | 1 * z.1 + 0 * z.2 + 1 = 0} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z; simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · intro h
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact Prod.ext h1 h2
    · rintro rfl; norm_num
  · rintro ⟨h, k, p, q, hp, hq, hS⟩
    refine two_points_ne_singleton (P := (0, 0)) (Q := (h + p, k)) (R := (h - p, k)) ?_ ?_ ?_ hS.symm
    · simp only [mem_setOf_eq]; field_simp; ring
    · simp only [mem_setOf_eq]; field_simp; ring
    · intro he; have := congrArg Prod.fst he; simp at this; linarith
  · rintro ⟨h, k, p, q, hp, hq, hS | hS⟩
    · refine two_points_ne_singleton (P := (0, 0)) (Q := (h + p, k)) (R := (h - p, k)) ?_ ?_ ?_ hS.symm
      · simp only [mem_setOf_eq]; field_simp; ring
      · simp only [mem_setOf_eq]; field_simp; ring
      · intro he; have := congrArg Prod.fst he; simp at this; linarith
    · refine two_points_ne_singleton (P := (0, 0)) (Q := (h, k + q)) (R := (h, k - q)) ?_ ?_ ?_ hS.symm
      · simp only [mem_setOf_eq]; field_simp; ring
      · simp only [mem_setOf_eq]; field_simp; ring
      · intro he; have := congrArg Prod.snd he; simp at this; linarith
  · rintro ⟨α, β, γ, hα, hS | hS⟩
    · refine two_points_ne_singleton (P := (0, 0)) (Q := (0, γ)) (R := (1, α + β + γ)) ?_ ?_ ?_ hS.symm
      · simp
      · simp
      · intro he; have := congrArg Prod.fst he; simp at this
    · refine two_points_ne_singleton (P := (0, 0)) (Q := (γ, 0)) (R := (α + β + γ, 1)) ?_ ?_ ?_ hS.symm
      · simp
      · simp
      · intro he; have := congrArg Prod.snd he; simp at this
  · ext z; simp only [mem_setOf_eq, mem_union]
    constructor
    · intro h
      have : (z.1 - z.2) * (z.1 + z.2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> linarith
    · rintro (h | h)
      · rw [show z.1 = z.2 by linarith]; ring
      · rw [show z.1 = -z.2 by linarith]; ring
  · ext z; simp only [mem_setOf_eq, mem_union]
    constructor
    · intro h
      have : (z.1 - 1) * (z.1 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> linarith
    · rintro (h | h)
      · rw [show z.1 = 1 by linarith]; ring
      · rw [show z.1 = -1 by linarith]; ring

/-! ## Problem 17: functions built from `[x]` -/

/-- Problem 17(i): `[x]` is the step function with value `n` on `[n, n + 1)`;
it is nondecreasing. -/
theorem problem17_i :
    (∀ n : ℤ, ∀ x ∈ Ico (n : ℝ) (n + 1), (⌊x⌋ : ℝ) = n) ∧ Monotone (fun x : ℝ => (⌊x⌋ : ℝ)) :=
  ⟨fun n x hx => by rw [Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩],
    fun x y h => by show ((⌊x⌋ : ℤ) : ℝ) ≤ ⌊y⌋; exact_mod_cast Int.floor_le_floor h⟩

/-- Problem 17(ii): `x − [x]` takes values in `[0, 1)`, has period `1`, and is
`x − n` on `[n, n + 1)`: a sawtooth. -/
theorem problem17_ii :
    (∀ x : ℝ, 0 ≤ x - ⌊x⌋ ∧ x - ⌊x⌋ < 1) ∧ (∀ x : ℝ, (x + 1) - ⌊x + 1⌋ = x - ⌊x⌋) ∧
      ∀ n : ℤ, ∀ x ∈ Ico (n : ℝ) (n + 1), x - ⌊x⌋ = x - n :=
  ⟨fun x => ⟨(by have := Int.floor_le x; linarith : (0:ℝ) ≤ x - ⌊x⌋), by linarith [Int.lt_floor_add_one x]⟩,
    fun x => by rw [Int.floor_add_one]; push_cast; ring,
    fun n x hx => by rw [Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩]⟩

/-- Problem 17(iii): `√(x − [x])` has period `1`, takes values in `[0, 1)`, and
is `√(x − n)` on `[n, n + 1)`. -/
theorem problem17_iii :
    (∀ x : ℝ, 0 ≤ √(x - ⌊x⌋) ∧ √(x - ⌊x⌋) < 1) ∧ (∀ x : ℝ, √((x + 1) - ⌊x + 1⌋) = √(x - ⌊x⌋)) ∧
      ∀ n : ℤ, ∀ x ∈ Ico (n : ℝ) (n + 1), √(x - ⌊x⌋) = √(x - n) := by
  refine ⟨fun x => ⟨Real.sqrt_nonneg _, ?_⟩, fun x => by rw [(problem17_ii).2.1 x],
    fun n x hx => by rw [(problem17_ii).2.2 n x hx]⟩
  rw [Real.sqrt_lt' one_pos]; have := (problem17_ii).1 x; linarith

/-- Problem 17(iv): `[x] + √(x − [x])` is `n + √(x − n)` on `[n, n + 1)`, takes
the value `n` at each integer `n`, and is strictly increasing — its graph is a
chain of half-parabolas joined end to end. -/
theorem problem17_iv :
    (∀ n : ℤ, ∀ x ∈ Ico (n : ℝ) (n + 1), (⌊x⌋ : ℝ) + √(x - ⌊x⌋) = n + √(x - n)) ∧
      (∀ n : ℤ, (⌊(n : ℝ)⌋ : ℝ) + √(n - ⌊(n : ℝ)⌋) = n) ∧
      StrictMono (fun x : ℝ => (⌊x⌋ : ℝ) + √(x - ⌊x⌋)) := by
  refine ⟨fun n x hx => by rw [Int.floor_eq_iff.mpr ⟨hx.1, hx.2⟩], fun n => by simp,
    fun x y hxy => ?_⟩
  simp only
  rcases (Int.floor_le_floor hxy.le).lt_or_eq with h | h
  · have h1 := ((problem17_iii).1 x).2
    have h2 : ((⌊x⌋ : ℤ) : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
    have h3 := Real.sqrt_nonneg (y - ⌊y⌋)
    linarith
  · rw [h]
    have : y - ⌊y⌋ - (x - ⌊x⌋) = y - x := by rw [h]; ring
    have hx0 := (by have := Int.floor_le x; linarith : (0:ℝ) ≤ x - ⌊x⌋)
    have : √(x - ⌊y⌋) < √(y - ⌊y⌋) := Real.sqrt_lt_sqrt (by rw [← h]; exact hx0) (by linarith)
    linarith

/-- Problem 17(v): the graph of `[1/x]`: the value `n` on `(1/(n+1), 1/n]` for
`n ≥ 1` and for `n ≤ −2`, the value `0` for `x > 1`, and `−1` for `x ≤ −1`. -/
theorem problem17_v :
    (∀ n : ℤ, (1 ≤ n ∨ n ≤ -2) → ∀ x ∈ Ioc (1 / ((n : ℝ) + 1)) (1 / n), ⌊1 / x⌋ = n) ∧
      (∀ x : ℝ, 1 < x → ⌊1 / x⌋ = 0) ∧ (∀ x : ℝ, x ≤ -1 → ⌊1 / x⌋ = -1) := by
  refine ⟨fun n hn x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Int.floor_eq_iff]
    rcases hn with hn | hn
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hx0 : 0 < x := lt_trans (by positivity) hx.1
      have h1 := hx.1; have h2 := hx.2
      rw [div_lt_iff₀ (by linarith)] at h1
      rw [le_div_iff₀ (by linarith)] at h2
      constructor
      · rw [le_div_iff₀ hx0]; linarith
      · rw [div_lt_iff₀ hx0]; linarith
    · have hn' : (n : ℝ) ≤ -2 := by exact_mod_cast hn
      have hx0 : x < 0 := lt_of_le_of_lt hx.2 (one_div_neg.mpr (by linarith))
      have h1 := hx.1; have h2 := hx.2
      rw [div_lt_iff_of_neg (by linarith)] at h1
      rw [le_div_iff_of_neg (by linarith)] at h2
      constructor
      · rw [le_div_iff_of_neg hx0]; linarith
      · rw [div_lt_iff_of_neg hx0]; linarith
  · rw [Int.floor_eq_iff]; push_cast
    constructor
    · positivity
    · rw [div_lt_iff₀ (by linarith)]; linarith
  · rw [Int.floor_eq_iff]; push_cast
    constructor
    · rw [le_div_iff_of_neg (by linarith)]; linarith
    · rw [div_lt_iff_of_neg (by linarith)]; linarith

/-- Problem 17(vi): `1/[1/x]` is `1/n` on `(1/(n+1), 1/n]` (`n ≥ 1`, and also
`n ≤ −2`), `−1` for `x ≤ −1`; for `0 < x ≤ 1` its graph lies on or above the
diagonal, touching it exactly at the points `1/n`; it is undefined for `x > 1`
(where `[1/x] = 0`). -/
theorem problem17_vi :
    (∀ n : ℤ, (1 ≤ n ∨ n ≤ -2) → ∀ x ∈ Ioc (1 / ((n : ℝ) + 1)) (1 / n), 1 / (⌊1 / x⌋ : ℝ) = 1 / n) ∧
      (∀ x : ℝ, x ≤ -1 → 1 / (⌊1 / x⌋ : ℝ) = -1) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1 → x ≤ 1 / (⌊1 / x⌋ : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → 1 / (⌊1 / (1 / (n : ℝ))⌋ : ℝ) = 1 / n) ∧
      (∀ x : ℝ, 1 < x → (⌊1 / x⌋ : ℝ) = 0) := by
  refine ⟨fun n hn x hx => by rw [(problem17_v).1 n hn x hx], fun x hx => by
    rw [(problem17_v).2.2 x hx]; norm_num, fun x hx hx1 => ?_, fun n hn => by simp,
    fun x hx => by rw [(problem17_v).2.1 x hx]; simp⟩
  have h1 : (1 : ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  have hf : (1 : ℝ) ≤ ⌊1 / x⌋ := by
    have : (1 : ℤ) ≤ ⌊1 / x⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
    exact_mod_cast this
  have hle : (⌊1 / x⌋ : ℝ) ≤ 1 / x := Int.floor_le _
  rw [le_div_iff₀ (by linarith)]
  rw [le_div_iff₀ hx] at hle
  linarith

/-! ## Problem 18: the distance to the nearest integer -/

/-- `{x}`, the distance from `x` to the nearest integer. -/
noncomputable def dn (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

/-- `dn x` really is the distance from `x` to the nearest integer. -/
theorem dn_spec (x : ℝ) : (∀ n : ℤ, dn x ≤ |x - n|) ∧ ∃ n : ℤ, dn x = |x - n| := by
  have hf : Int.fract x = x - ⌊x⌋ := rfl
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  constructor
  · intro n
    rcases le_or_gt n ⌊x⌋ with h | h
    · have : (n : ℝ) ≤ ⌊x⌋ := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (min_le_left _ _) (by rw [hf]; linarith)
    · have : (⌊x⌋ : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      exact le_trans (min_le_right _ _) (by rw [hf]; linarith)
  · rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
    · refine ⟨⌊x⌋, ?_⟩
      rw [dn, min_eq_left h, hf, abs_of_nonneg (by linarith)]
    · refine ⟨⌊x⌋ + 1, ?_⟩
      rw [dn, min_eq_right h, abs_of_neg (by push_cast; linarith), hf]; push_cast; ring

theorem dn_add_int (x : ℝ) (n : ℤ) : dn (x + n) = dn x := by simp [dn, Int.fract_add_intCast]

theorem dn_neg (x : ℝ) : dn (-x) = dn x := by
  unfold dn
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]; rw [min_comm]; ring_nf

theorem dn_of_mem_left {n : ℤ} {x : ℝ} (h1 : (n : ℝ) ≤ x) (h2 : x ≤ n + 1 / 2) : dn x = x - n := by
  have : dn x = dn (x - n) := by rw [← dn_add_int (x - n) n]; ring_nf
  rw [this, dn, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, min_eq_left (by linarith)]

theorem dn_of_mem_right {n : ℤ} {x : ℝ} (h1 : (n : ℝ) + 1 / 2 ≤ x) (h2 : x ≤ n + 1) :
    dn x = n + 1 - x := by
  have : dn x = dn (-(x - (n + 1))) := by
    rw [dn_neg, ← dn_add_int (x - (n + 1)) (n + 1)]; push_cast; ring_nf
  rw [this, show -(x - (n + 1)) = (n + 1 - x : ℝ) by ring, dn,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, min_eq_left (by linarith)]

/-- Problem 18(i): `{x}` has period `1`, is even, lies in `[0, 1/2]`, and is
`x` on `[0, 1/2]` and `1 − x` on `[1/2, 1]` — a zigzag. -/
theorem problem18_i :
    (∀ x, dn (x + 1) = dn x) ∧ (∀ x, dn (-x) = dn x) ∧ (∀ x, 0 ≤ dn x ∧ dn x ≤ 1 / 2) ∧
      (∀ x ∈ Icc (0:ℝ) (1 / 2), dn x = x) ∧ (∀ x ∈ Icc (1 / 2 : ℝ) 1, dn x = 1 - x) := by
  refine ⟨fun x => by exact_mod_cast dn_add_int x 1, dn_neg, fun x => ⟨?_, ?_⟩,
    fun x hx => by simpa using dn_of_mem_left (n := 0) (by simpa using hx.1) (by simpa using hx.2),
    fun x hx => by simpa using dn_of_mem_right (n := 0) (by simpa using hx.1) (by simpa using hx.2)⟩
  · exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
  · unfold dn
    rcases le_total (Int.fract x) (1 / 2) with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)

/-- Problem 18(ii): `{2x}` has period `1/2`; it is `2x` on `[0, 1/4]` and
`1 − 2x` on `[1/4, 1/2]`. -/
theorem problem18_ii :
    (∀ x, dn (2 * (x + 1 / 2)) = dn (2 * x)) ∧ (∀ x ∈ Icc (0:ℝ) (1 / 4), dn (2 * x) = 2 * x) ∧
      (∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), dn (2 * x) = 1 - 2 * x) := by
  refine ⟨fun x => by rw [show 2 * (x + 1 / 2) = 2 * x + ((1 : ℤ) : ℝ) by push_cast; ring,
    dn_add_int], fun x hx => ?_, fun x hx => ?_⟩
  · have := dn_of_mem_left (n := 0) (x := 2 * x) (by push_cast; linarith [hx.1])
      (by push_cast; linarith [hx.2])
    simpa using this
  · have := dn_of_mem_right (n := 0) (x := 2 * x) (by push_cast; linarith [hx.1])
      (by push_cast; linarith [hx.2])
    simpa using this

/-- Problem 18(iii): `{x} + ½{2x}` has period `1` and is even; it is `2x` on
`[0, 1/4]` and constantly `1/2` on `[1/4, 1/2]`. -/
theorem problem18_iii :
    (∀ x, dn (x + 1) + dn (2 * (x + 1)) / 2 = dn x + dn (2 * x) / 2) ∧
      (∀ x, dn (-x) + dn (2 * -x) / 2 = dn x + dn (2 * x) / 2) ∧
      (∀ x ∈ Icc (0:ℝ) (1 / 4), dn x + dn (2 * x) / 2 = 2 * x) ∧
      (∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), dn x + dn (2 * x) / 2 = 1 / 2) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(problem18_i).1 x, show 2 * (x + 1) = 2 * x + ((2 : ℤ) : ℝ) by push_cast; ring, dn_add_int]
  · rw [dn_neg, show 2 * -x = -(2 * x) by ring, dn_neg]
  · rw [(problem18_i).2.2.2.1 x ⟨hx.1, by linarith [hx.2]⟩, (problem18_ii).2.1 x hx]; ring
  · rw [(problem18_i).2.2.2.1 x ⟨by linarith [hx.1], hx.2⟩, (problem18_ii).2.2 x hx]; ring

/-- Problem 18(iv): `{4x}` has period `1/4`; it is `4x` on `[0, 1/8]` and
`1 − 4x` on `[1/8, 1/4]`. -/
theorem problem18_iv :
    (∀ x, dn (4 * (x + 1 / 4)) = dn (4 * x)) ∧ (∀ x ∈ Icc (0:ℝ) (1 / 8), dn (4 * x) = 4 * x) ∧
      (∀ x ∈ Icc (1 / 8 : ℝ) (1 / 4), dn (4 * x) = 1 - 4 * x) := by
  refine ⟨fun x => by rw [show 4 * (x + 1 / 4) = 4 * x + ((1 : ℤ) : ℝ) by push_cast; ring,
    dn_add_int], fun x hx => ?_, fun x hx => ?_⟩
  · have := dn_of_mem_left (n := 0) (x := 4 * x) (by push_cast; linarith [hx.1])
      (by push_cast; linarith [hx.2])
    simpa using this
  · have := dn_of_mem_right (n := 0) (x := 4 * x) (by push_cast; linarith [hx.1])
      (by push_cast; linarith [hx.2])
    simpa using this

/-- Problem 18(v): `{x} + ½{2x} + ¼{4x}` has period `1` and is even; on
`[0, 1/2]` it is `3x` on `[0, 1/8]`, `x + 1/4` on `[1/8, 3/8]` and `1 − x` on
`[3/8, 1/2]`. -/
theorem problem18_v :
    (∀ x, dn (x + 1) + dn (2 * (x + 1)) / 2 + dn (4 * (x + 1)) / 4 =
      dn x + dn (2 * x) / 2 + dn (4 * x) / 4) ∧
      (∀ x, dn (-x) + dn (2 * -x) / 2 + dn (4 * -x) / 4 = dn x + dn (2 * x) / 2 + dn (4 * x) / 4) ∧
      (∀ x ∈ Icc (0:ℝ) (1 / 8), dn x + dn (2 * x) / 2 + dn (4 * x) / 4 = 3 * x) ∧
      (∀ x ∈ Icc (1 / 8 : ℝ) (3 / 8), dn x + dn (2 * x) / 2 + dn (4 * x) / 4 = x + 1 / 4) ∧
      (∀ x ∈ Icc (3 / 8 : ℝ) (1 / 2), dn x + dn (2 * x) / 2 + dn (4 * x) / 4 = 1 - x) := by
  have hx1 : ∀ x ∈ Icc (0:ℝ) (1 / 2), dn x = x := (problem18_i).2.2.2.1
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(problem18_i).1 x, show 2 * (x + 1) = 2 * x + ((2 : ℤ) : ℝ) by push_cast; ring, dn_add_int,
      show 4 * (x + 1) = 4 * x + ((4 : ℤ) : ℝ) by push_cast; ring, dn_add_int]
  · rw [dn_neg, show 2 * -x = -(2 * x) by ring, dn_neg, show 4 * -x = -(4 * x) by ring, dn_neg]
  · rw [hx1 x ⟨hx.1, by linarith [hx.2]⟩, (problem18_ii).2.1 x ⟨hx.1, by linarith [hx.2]⟩,
      (problem18_iv).2.1 x hx]; ring
  · rw [hx1 x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    rcases le_total x (1 / 4) with h | h
    · rw [(problem18_ii).2.1 x ⟨by linarith [hx.1], h⟩, (problem18_iv).2.2 x ⟨hx.1, h⟩]; ring
    · rw [(problem18_ii).2.2 x ⟨h, by linarith [hx.2]⟩,
        dn_of_mem_left (n := 1) (x := 4 * x) (by push_cast; linarith) (by push_cast; linarith [hx.2])]
      push_cast; ring
  · rw [hx1 x ⟨by linarith [hx.1], hx.2⟩, (problem18_ii).2.2 x ⟨by linarith [hx.1], hx.2⟩,
      dn_of_mem_right (n := 1) (x := 4 * x) (by push_cast; linarith [hx.1])
        (by push_cast; linarith [hx.2])]
    push_cast; ring

/-! ## Problem 20: Thomae's function -/

open Chapter06 in
/-- Problem 20: the graph of `f(p/q) = 1/q`, `f(irrational) = 0`.  It is `0` on
the irrationals, `1/q` at `p/q` in lowest terms, has period `1`, lies between
`0` and `1`, and — the key to drawing it — for each `ε > 0` only finitely many
points of `[0, 1]` have `f(x) ≥ ε` (those with denominator `q ≤ 1/ε`). -/
theorem problem20 :
    (∀ x : ℝ, Irrational x → thomae x = 0) ∧
      (∀ (p : ℤ) (q : ℕ), 0 < q → Nat.Coprime p.natAbs q → thomae ((p : ℝ) / q) = 1 / q) ∧
      (∀ x, thomae (x + 1) = thomae x) ∧ (∀ x, 0 ≤ thomae x ∧ thomae x ≤ 1) ∧
      ∀ ε > 0, {x ∈ Icc (0:ℝ) 1 | ε ≤ thomae x}.Finite := by
  refine ⟨fun x hx => thomae_irrat hx, fun p q hq hpq => ?_, fun x => ?_, fun x => ?_, fun ε hε => ?_⟩
  · have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hden := Rat.den_div_eq_of_coprime hq' (by simpa using hpq)
    have : ((p : ℝ) / q) = (((p : ℚ) / (q : ℤ) : ℚ) : ℝ) := by push_cast; ring
    rw [this, thomae_rat]
    congr 1
    have : (((p : ℚ) / (q : ℤ) : ℚ).den : ℤ) = (q : ℤ) := hden
    exact_mod_cast this
  · by_cases h : ∃ r : ℚ, (r : ℝ) = x
    · obtain ⟨r, rfl⟩ := h
      rw [show (r : ℝ) + 1 = ((r + 1 : ℚ) : ℝ) by push_cast; ring, thomae_rat, thomae_rat,
        Rat.add_ofNat_den r 1]
    · have h1 : Irrational x := fun ⟨r, hr⟩ => h ⟨r, hr⟩
      have h2 : Irrational (x + 1) := by
        rintro ⟨r, hr⟩; exact h ⟨r - 1, by push_cast; rw [hr]; ring⟩
      rw [thomae_irrat h1, thomae_irrat h2]
  · by_cases h : ∃ r : ℚ, (r : ℝ) = x
    · obtain ⟨r, rfl⟩ := h
      rw [thomae_rat]
      have : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
    · rw [thomae_irrat (fun ⟨r, hr⟩ => h ⟨r, hr⟩)]; norm_num
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    set T : Finset ℝ := ((Finset.Icc (0:ℤ) N) ×ˢ (Finset.Icc (1:ℕ) N)).image
      (fun pq => (pq.1 : ℝ) / pq.2)
    refine T.finite_toSet.subset ?_
    rintro x ⟨hx, hεx⟩
    have hrat : ∃ r : ℚ, (r : ℝ) = x := by
      by_contra h
      rw [thomae_irrat (fun ⟨r, hr⟩ => h ⟨r, hr⟩)] at hεx; linarith
    obtain ⟨r, rfl⟩ := hrat
    rw [thomae_rat] at hεx
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hdN : r.den ≤ N := by
      have : (r.den : ℝ) ≤ 1 / ε := by
        rw [le_div_iff₀ hε]; rw [le_div_iff₀ hd] at hεx; linarith
      exact_mod_cast (show (r.den : ℝ) ≤ N by linarith)
    have hr : (r : ℝ) = r.num / r.den := by rw [Rat.cast_def]
    have hnum0 : (0 : ℝ) ≤ r.num := by
      have := hx.1; rw [hr] at this; exact (div_nonneg_iff.mp this).elim (fun h => h.1)
        (fun h => absurd h.2 (not_le.mpr hd))
    have hnumd : (r.num : ℝ) ≤ r.den := by
      have := hx.2; rw [hr, div_le_one hd] at this; exact this
    simp only [T, Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
      Finset.mem_coe, Finset.mem_Icc]
    refine ⟨(r.num, r.den), ⟨⟨by exact_mod_cast hnum0, ?_⟩, ⟨r.den_pos, hdN⟩⟩, hr.symm⟩
    have : (r.num : ℝ) ≤ N := le_trans hnumd (by exact_mod_cast hdN)
    exact_mod_cast this

/-! ## Problem 23(a) -/

/-- Problem 23(a): the rotated coordinates `x′ = x/√2 + y/√2`,
`y′ = −x/√2 + y/√2` of Figure 31 are (up to sign) the distances from `(x, y)` to
the lines `y = −x` and `y = x` — by Problem 22, `x′²` and `y′²` are the minimum
squared distances to those lines — and `x′² + y′² = x² + y²`. -/
theorem problem23_a (x y : ℝ) :
    (x / √2 + y / √2) ^ 2 = (x * (-1) - y) ^ 2 / ((-1) ^ 2 + 1) ∧
      (∀ t, (x / √2 + y / √2) ^ 2 ≤ (t - x) ^ 2 + ((-1) * t - y) ^ 2) ∧
      (-x / √2 + y / √2) ^ 2 = (x * 1 - y) ^ 2 / (1 ^ 2 + 1) ∧
      (∀ t, (-x / √2 + y / √2) ^ 2 ≤ (t - x) ^ 2 + (1 * t - y) ^ 2) ∧
      (x / √2 + y / √2) ^ 2 + (-x / √2 + y / √2) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √2 ≠ 0 := by positivity
  have e1 : (x / √2 + y / √2) ^ 2 = (x * (-1) - y) ^ 2 / ((-1) ^ 2 + 1) := by
    field_simp; rw [h2]; ring
  have e2 : (-x / √2 + y / √2) ^ 2 = (x * 1 - y) ^ 2 / (1 ^ 2 + 1) := by
    field_simp; rw [h2]; ring
  refine ⟨e1, fun t => ?_, e2, fun t => ?_, by field_simp; rw [h2]; ring⟩
  · rw [e1]; exact (problem22_a x y (-1) t).2
  · rw [e2]; exact (problem22_a x y 1 t).2

/-! ## Appendix 1: vectors -/

section Vectors

/-- Vectors Problem 1(a): `R_θ(1, 0) = (cos θ, sin θ)` and
`R_θ(0, 1) = (−sin θ, cos θ)`. -/
theorem vec_problem1_a (θ : ℝ) :
    rot θ (1, 0) = (Real.cos θ, Real.sin θ) ∧ rot θ (0, 1) = (-Real.sin θ, Real.cos θ) := by
  constructor <;> ext <;> simp [rot]

/-- Vectors Problem 1(b): `R_θ` preserves sums and scalar multiples. -/
theorem vec_problem1_b (θ a : ℝ) (v w : ℝ × ℝ) :
    rot θ (v + w) = rot θ v + rot θ w ∧ rot θ (a • w) = a • rot θ w := by
  constructor <;> ext <;> simp [rot] <;> ring

/-- Vectors Problem 1: `rot θ` really is the rotation through `θ`: it adds `θ`
to the polar angle of a point and preserves distances from the origin. -/
theorem vec_problem1_rotation (θ r α : ℝ) :
    rot θ (r * Real.cos α, r * Real.sin α) = (r * Real.cos (α + θ), r * Real.sin (α + θ)) ∧
      ∀ v, norm2 (rot θ v) = norm2 v := by
  refine ⟨by ext <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring, fun v => ?_⟩
  simp only [norm2]; rw [vec_problem3_a]

/-- Vectors Problem 2(c): the norm is the length of the arrow, i.e. the distance
from `O` to `v`. -/
theorem vec_problem2_c' (v : ℝ × ℝ) : norm2 v = dist2 v (0, 0) := by
  simp only [norm2, dot, dist2, sub_zero]; congr 1; ring

theorem norm2_sq (v : ℝ × ℝ) : norm2 v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  simp only [norm2, dot]; rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]; ring

theorem norm2_eq_zero {v : ℝ × ℝ} : norm2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h2 := norm2_sq v; rw [h] at h2
    have := (vec_problem2_c v).2
    exact this.mp (by simp only [dot]; nlinarith)
  · rintro rfl; simp [norm2, dot]

/-- Vectors Problem 2(d), the case of equality: `‖v + w‖ = ‖v‖ + ‖w‖` exactly
when `v = O`, `w = O`, or `w = a · v` with `a > 0`. -/
theorem vec_problem2_d_eq (v w : ℝ × ℝ) :
    norm2 (v + w) = norm2 v + norm2 w ↔ v = 0 ∨ w = 0 ∨ ∃ a : ℝ, 0 < a ∧ w = a • v := by
  have hn := norm2_sq v; have hm := norm2_sq w; have hvw := norm2_sq (v + w)
  have n0 : 0 ≤ norm2 v := Real.sqrt_nonneg _
  have m0 : 0 ≤ norm2 w := Real.sqrt_nonneg _
  have s0 : 0 ≤ norm2 (v + w) := Real.sqrt_nonneg _
  simp only [Prod.fst_add, Prod.snd_add] at hvw
  constructor
  · intro h
    have hdot : v.1 * w.1 + v.2 * w.2 = norm2 v * norm2 w := by
      have : norm2 (v + w) ^ 2 = (norm2 v + norm2 w) ^ 2 := by rw [h]
      nlinarith
    by_cases hv : v = 0
    · exact Or.inl hv
    by_cases hw : w = 0
    · exact Or.inr (Or.inl hw)
    right; right
    have hn0 : 0 < norm2 v := lt_of_le_of_ne n0 (fun h => hv (norm2_eq_zero.mp h.symm))
    have hm0 : 0 < norm2 w := lt_of_le_of_ne m0 (fun h => hw (norm2_eq_zero.mp h.symm))
    have key : (norm2 v * w.1 - norm2 w * v.1) ^ 2 + (norm2 v * w.2 - norm2 w * v.2) ^ 2 = 0 := by
      nlinarith
    have p1 := sq_nonneg (norm2 v * w.1 - norm2 w * v.1)
    have p2 := sq_nonneg (norm2 v * w.2 - norm2 w * v.2)
    have e1 : norm2 v * w.1 - norm2 w * v.1 = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e2 : norm2 v * w.2 - norm2 w * v.2 = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    refine ⟨norm2 w / norm2 v, div_pos hm0 hn0, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp; linarith
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linarith
  · rintro (rfl | rfl | ⟨a, ha, rfl⟩)
    · simp [norm2, dot]
    · simp [norm2, dot]
    · have e1 : norm2 (a • v) = a * norm2 v := by
        simp only [norm2, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show a * v.1 * (a * v.1) + a * v.2 * (a * v.2) = a ^ 2 * (v.1 * v.1 + v.2 * v.2) by ring,
          Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
      have e2 : v + a • v = (1 + a) • v := by rw [add_smul, one_smul]
      rw [e2, e1]
      have e3 : norm2 ((1 + a) • v) = (1 + a) * norm2 v := by
        simp only [norm2, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show (1 + a) * v.1 * ((1 + a) * v.1) + (1 + a) * v.2 * ((1 + a) * v.2) =
          (1 + a) ^ 2 * (v.1 * v.1 + v.2 * v.2) by ring, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by linarith)]
      rw [e3]; ring

/-- Vectors Problem 3(b): `e · w = cos θ` for `e = (1, 0)`, `w = (cos θ, sin θ)`;
and in general `v · w = ‖v‖ ‖w‖ cos θ`, `θ` the angle from `v` to `w`. -/
theorem vec_problem3_b (θ r s α β : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dot (1, 0) (Real.cos θ, Real.sin θ) = Real.cos θ ∧
      dot (r * Real.cos α, r * Real.sin α) (s * Real.cos β, s * Real.sin β) =
        norm2 (r * Real.cos α, r * Real.sin α) * norm2 (s * Real.cos β, s * Real.sin β) *
          Real.cos (β - α) := by
  have hnorm : ∀ t γ : ℝ, 0 ≤ t → norm2 (t * Real.cos γ, t * Real.sin γ) = t := by
    intro t γ ht
    simp only [norm2, dot]
    rw [show t * Real.cos γ * (t * Real.cos γ) + t * Real.sin γ * (t * Real.sin γ) = t ^ 2 by
      have := Real.sin_sq_add_cos_sq γ; linear_combination t ^ 2 * this, Real.sqrt_sq ht]
  refine ⟨by simp [dot], ?_⟩
  rw [hnorm r α hr, hnorm s β hs]; exact (vec_problem3_b_7 r s α β).1

/-- Vectors Problem 4(a): the line `L` through `v` parallel to `w` (slope
`w₂/w₁`) meets the horizontal axis at `B = (v₁w₂ − w₁v₂)/w₂`; the parallelogram
(base `B`, height `w₂`) then has area `B · w₂ = det(v, w)`. -/
theorem vec_problem4_a {v w : ℝ × ℝ} (hw1 : w.1 ≠ 0) (hw2 : w.2 ≠ 0) (x : ℝ) :
    (0 - v.2 = w.2 / w.1 * (x - v.1) ↔ x = (v.1 * w.2 - w.1 * v.2) / w.2) ∧
      (v.1 * w.2 - w.1 * v.2) / w.2 * w.2 = det v w := by
  refine ⟨?_, by simp only [det]; field_simp⟩
  rw [eq_div_iff hw2]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- Vectors Problem 5(a): for `v = (a, 0)` with `a > 0`, the parallelogram
spanned by `v` and `w` has area `a|w₂|` (base times height), and `det(v, w)` is
this area when `w₂ > 0` and its negative when `w₂ < 0`. -/
theorem vec_problem5_a' {a : ℝ} (ha : 0 < a) (w : ℝ × ℝ) :
    (0 < w.2 → det (a, 0) w = a * |w.2|) ∧ (w.2 < 0 → det (a, 0) w = -(a * |w.2|)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [vec_problem5_a, abs_of_pos h]
  · rw [vec_problem5_a, abs_of_neg h]; ring

/-- Vectors Problem 5(b), the conclusion (and Problem 7): writing
`v = ‖v‖(cos α, sin α)`, `w = ‖w‖(cos β, sin β)`,
`det(v, w) = ‖v‖ ‖w‖ sin(β − α)` — positive (the area) when the rotation from `v`
to `w` is counterclockwise, negative when clockwise. -/
theorem vec_problem5_b' (r s α β : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    det (r * Real.cos α, r * Real.sin α) (s * Real.cos β, s * Real.sin β) =
      norm2 (r * Real.cos α, r * Real.sin α) * norm2 (s * Real.cos β, s * Real.sin β) *
        Real.sin (β - α) := by
  have hnorm : ∀ t γ : ℝ, 0 ≤ t → norm2 (t * Real.cos γ, t * Real.sin γ) = t := by
    intro t γ ht
    simp only [norm2, dot]
    rw [show t * Real.cos γ * (t * Real.cos γ) + t * Real.sin γ * (t * Real.sin γ) = t ^ 2 by
      have := Real.sin_sq_add_cos_sq γ; linear_combination t ^ 2 * this, Real.sqrt_sq ht]
  rw [hnorm r α hr, hnorm s β hs]; exact (vec_problem3_b_7 r s α β).2

end Vectors

/-! ## Appendix 2: the conic sections -/

section Conics

/-- Distance in space. -/
noncomputable def dist3 (p q : ℝ × ℝ × ℝ) : ℝ :=
  √((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)

/-- Conics Problem 1.  The cylinder `x² + y² = C²` meets the plane
`z = Mx + B`.  Measuring the first coordinate `u` in the plane along the line
`L` (and the second, `y`, as before), the map `u ↦ x = αu + β` with
`α = 1/√(1 + M²)` is an isometry onto `L`, and the intersection is
`(αu + β)² + y² = C²`.  Possibilities: for `α ≠ 0` this is an ellipse with semi-axes
`C/|α| ≥ C` and `C` (a circle when the plane is horizontal); a vertical plane
`x = k` (parallel to the generators) meets the cylinder in two lines, one line,
or nothing. -/
theorem conic_problem1 {C M B β : ℝ} (hC : 0 < C) :
    (let α := 1 / √(1 + M ^ 2)
     (∀ u₁ u₂ : ℝ, dist2 (α * u₁ + β, M * (α * u₁ + β) + B) (α * u₂ + β, M * (α * u₂ + β) + B) =
        |u₁ - u₂|) ∧
     (∀ u y : ℝ, (let x := α * u + β; x ^ 2 + y ^ 2 = C ^ 2) ↔ (α * u + β) ^ 2 + y ^ 2 = C ^ 2)) ∧
    (∀ α : ℝ, α ≠ 0 → IsEllipse {z : ℝ × ℝ | (α * z.1 + β) ^ 2 + z.2 ^ 2 = C ^ 2}) ∧
    (∀ k : ℝ, (|k| < C → {z : ℝ × ℝ | k ^ 2 + z.1 ^ 2 = C ^ 2} =
        {z | z.1 = √(C ^ 2 - k ^ 2)} ∪ {z | z.1 = -√(C ^ 2 - k ^ 2)}) ∧
      (|k| = C → {z : ℝ × ℝ | k ^ 2 + z.1 ^ 2 = C ^ 2} = {z | z.1 = 0}) ∧
      (C < |k| → {z : ℝ × ℝ | k ^ 2 + z.1 ^ 2 = C ^ 2} = ∅)) := by
  refine ⟨⟨fun u₁ u₂ => ?_, fun u y => Iff.rfl⟩, fun α hα => ?_, fun k => ⟨fun hk => ?_, fun hk => ?_,
    fun hk => ?_⟩⟩
  · simp only [dist2]
    have hs : 0 < 1 + M ^ 2 := by positivity
    have hsq := Real.sq_sqrt hs.le
    have hsp : 0 < √(1 + M ^ 2) := Real.sqrt_pos.mpr hs
    rw [show (1 / √(1 + M ^ 2) * u₁ + β - (1 / √(1 + M ^ 2) * u₂ + β)) ^ 2 +
        (M * (1 / √(1 + M ^ 2) * u₁ + β) + B - (M * (1 / √(1 + M ^ 2) * u₂ + β) + B)) ^ 2 =
        (u₁ - u₂) ^ 2 by field_simp; rw [hsq]; ring]
    exact Real.sqrt_sq_eq_abs _
  · refine ⟨-β / α, 0, C / |α|, C, by positivity, hC, ?_⟩
    ext z; simp only [mem_setOf_eq]
    have hα2 : |α| ^ 2 = α ^ 2 := sq_abs α
    have hαa : |α| ≠ 0 := abs_ne_zero.mpr hα
    rw [div_pow, div_pow, div_div_eq_mul_div, hα2]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; field_simp at h; linear_combination h
  · have hk2 : k ^ 2 < C ^ 2 := by
      have := sq_abs k; nlinarith [abs_nonneg k]
    have hs := Real.sq_sqrt (show 0 ≤ C ^ 2 - k ^ 2 by linarith)
    ext z; simp only [mem_setOf_eq, mem_union]
    constructor
    · intro h
      have : z.1 ^ 2 = √(C ^ 2 - k ^ 2) ^ 2 := by rw [hs]; linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    · rintro (h | h) <;> rw [h]
      · rw [hs]; ring
      · rw [neg_sq, hs]; ring
  · have hk2 : k ^ 2 = C ^ 2 := by rw [← sq_abs, hk]
    ext z; simp only [mem_setOf_eq]
    constructor
    · intro h; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    · intro h; rw [h]; linarith
  · have hk2 : C ^ 2 < k ^ 2 := by
      have := sq_abs k; nlinarith
    ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro h; nlinarith [sq_nonneg z.1]

/-- The number `k = C/√(1 + M²)` of Conics Problem 2. -/
theorem conic_problem2_k {C M : ℝ} (hC : 0 < C) :
    0 < C / √(1 + M ^ 2) ∧ (C / √(1 + M ^ 2)) ^ 2 * (1 + M ^ 2) = C ^ 2 := by
  have hs : 0 < 1 + M ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hs.le]; field_simp

theorem cyl_dist {C M B k x y σ : ℝ} (hk : k ^ 2 * (1 + M ^ 2) = C ^ 2) (hk0 : 0 < k)
    (hxy : x ^ 2 + y ^ 2 = C ^ 2) (hσ : σ ^ 2 = 1) :
    dist3 (x, y, M * x + B) (σ * (k * M), 0, B + σ * (k * M ^ 2)) = k * (1 + M ^ 2) - σ * (M * x) := by
  have hh0 : 0 < k * (1 + M ^ 2) := by positivity
  have hMx : σ * (M * x) < k * (1 + M ^ 2) := by
    have h1 : (σ * (M * x)) ^ 2 ≤ M ^ 2 * C ^ 2 := by
      rw [mul_pow, hσ, one_mul, ← hxy]; nlinarith [sq_nonneg (M * y)]
    have h2 : M ^ 2 * C ^ 2 < (k * (1 + M ^ 2)) ^ 2 := by
      rw [mul_pow, ← hk]; nlinarith [sq_nonneg k, sq_nonneg M, mul_pos (pow_pos hk0 2) (by positivity : (0:ℝ) < 1 + M ^ 2)]
    nlinarith [abs_lt_of_sq_lt_sq (by linarith : (σ * (M * x)) ^ 2 < (k * (1 + M ^ 2)) ^ 2) hh0.le,
      le_abs_self (σ * (M * x))]
  simp only [dist3]
  rw [← Real.sqrt_sq (show 0 ≤ k * (1 + M ^ 2) - σ * (M * x) by linarith)]
  congr 1
  linear_combination hxy + (k ^ 2 * M ^ 2 * (1 + M ^ 2) - M ^ 2 * x ^ 2) * hσ - hk

/-- Conics Problem 2 (Dandelin spheres for the cylinder).  Let the cylinder be
`x² + y² = C²` and the plane `P` be `z = Mx + B`.  Let `k = C/√(1 + M²)`
(`conic_problem2_k`; all that is used is `k > 0`, `k²(1 + M²) = C²`) and
`h = k(1 + M²) = C√(1 + M²)`.  The spheres of radius `C` centred at `(0, 0, B ± h)`
touch the cylinder along their equators `C₁`, `C₂` (at heights `B ± h`) and touch
`P` at `F₁ = (kM, 0, B + kM²)` and `F₂ = (−kM, 0, B − kM²)` (points of `P` at
distance `C` from the centres).  For every point `z` of `P` on the cylinder,
(a) the distance from `z` to `F₁` equals the vertical distance from `z` to `C₁`,
and likewise for `F₂`; hence (b) the sum of the distances to `F₁` and `F₂` is the
constant `2h`: the intersection is an ellipse with foci `F₁`, `F₂`. -/
theorem conic_problem2 {C M B k : ℝ} (hk0 : 0 < k) (hk : k ^ 2 * (1 + M ^ 2) = C ^ 2) :
    let h := k * (1 + M ^ 2)
    let F₁ : ℝ × ℝ × ℝ := (k * M, 0, B + k * M ^ 2)
    let F₂ : ℝ × ℝ × ℝ := (-(k * M), 0, B - k * M ^ 2)
    (F₁.2.2 = M * F₁.1 + B ∧ F₂.2.2 = M * F₂.1 + B) ∧
      dist3 (0, 0, B + h) F₁ ^ 2 = C ^ 2 ∧ dist3 (0, 0, B - h) F₂ ^ 2 = C ^ 2 ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 = C ^ 2 →
        dist3 (x, y, M * x + B) F₁ = (B + h) - (M * x + B) ∧
        dist3 (x, y, M * x + B) F₂ = (M * x + B) - (B - h) ∧
        dist3 (x, y, M * x + B) F₁ + dist3 (x, y, M * x + B) F₂ = 2 * h := by
  intro h F₁ F₂
  refine ⟨⟨by simp [F₁]; ring, by simp [F₂]; ring⟩, ?_, ?_, fun x y hxy => ?_⟩
  · simp only [dist3, F₁, h]
    rw [Real.sq_sqrt (by positivity)]; linear_combination hk
  · simp only [dist3, F₂, h]
    rw [Real.sq_sqrt (by positivity)]; linear_combination hk
  · have d1 := cyl_dist (B := B) hk hk0 hxy (σ := 1) (by norm_num)
    have d2 := cyl_dist (B := B) hk hk0 hxy (σ := -1) (by norm_num)
    have e1 : dist3 (x, y, M * x + B) F₁ = h - M * x := by
      rw [show F₁ = (1 * (k * M), 0, B + 1 * (k * M ^ 2)) by simp [F₁]]; rw [d1]; ring
    have e2 : dist3 (x, y, M * x + B) F₂ = h + M * x := by
      rw [show F₂ = (-1 * (k * M), 0, B + -1 * (k * M ^ 2)) by simp [F₂]; ring]; rw [d2]; ring
    refine ⟨by rw [e1]; ring, by rw [e2]; ring, by rw [e1, e2]; ring⟩

/-- Conics Problem 3 (Dandelin spheres for the cone).  Let the cone be
`z = C√(x² + y²)` (`C > 0`) and the plane `z = Mx + B` with `|M| < C`, `B > 0`
(a plane sloping less than the generators).  With `σ = √(1 + C²)`,
`τ = √(1 + M²)`, the spheres centred at `(0, 0, cᵢ)`, `c₁ = Bσ/(σ + τ)`,
`c₂ = Bσ/(σ − τ)`, of radius `cᵢ/σ` touch both the cone and the plane (the
tangency condition is `(B − cᵢ)²/τ² = cᵢ²/σ²`); they touch the plane at the
feet `Fᵢ` of the perpendiculars from the centres.  Then for every point `p` of
the intersection, `|pFᵢ|` is the tangent length from `p` to the `i`-th sphere,
`(σ/C)|z − cᵢC²/σ²|`, and since `p` lies between the two circles of tangency
the sum `|pF₁| + |pF₂|` is the constant `(C/σ)(c₂ − c₁)`: the intersection is an
ellipse with foci `F₁`, `F₂`. -/
theorem conic_problem3 {C M B : ℝ} (hC : 0 < C) (hM : |M| < C) (hB : 0 < B) :
    let σ := √(1 + C ^ 2)
    let τ := √(1 + M ^ 2)
    let c₁ := B * σ / (σ + τ)
    let c₂ := B * σ / (σ - τ)
    let F : ℝ → ℝ × ℝ × ℝ := fun c => (-((B - c) * M / (1 + M ^ 2)), 0, c + (B - c) / (1 + M ^ 2))
    ((B - c₁) ^ 2 / τ ^ 2 = c₁ ^ 2 / σ ^ 2 ∧ (B - c₂) ^ 2 / τ ^ 2 = c₂ ^ 2 / σ ^ 2) ∧
      ((F c₁).2.2 = M * (F c₁).1 + B ∧ (F c₂).2.2 = M * (F c₂).1 + B) ∧
      ∀ x y z : ℝ, 0 ≤ z → z ^ 2 = C ^ 2 * (x ^ 2 + y ^ 2) → z = M * x + B →
        dist3 (x, y, z) (F c₁) + dist3 (x, y, z) (F c₂) = C / σ * (c₂ - c₁) := by
  intro σ τ c₁ c₂ F
  have hσ2 : σ ^ 2 = 1 + C ^ 2 := Real.sq_sqrt (by positivity)
  have hτ2 : τ ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hMa : M ^ 2 = |M| ^ 2 := (sq_abs M).symm
  have hM2 : M ^ 2 < C ^ 2 := by rw [hMa]; nlinarith [abs_nonneg M]
  have hτσ : τ < σ := by nlinarith
  have hστ : 1 + C * |M| ≤ σ * τ := by
    have h1 : (1 + C * |M|) ^ 2 ≤ (σ * τ) ^ 2 := by
      rw [mul_pow, hσ2, hτ2, hMa]; nlinarith [sq_nonneg (C - |M|), abs_nonneg M]
    nlinarith [h1, mul_pos hσ0 hτ0, mul_nonneg hC.le (abs_nonneg M)]
  have hpos1 : 0 < σ + τ := by linarith
  have hpos2 : 0 < σ - τ := by linarith
  have tan1 : (B - c₁) ^ 2 * σ ^ 2 = c₁ ^ 2 * τ ^ 2 := by
    simp only [c₁]; field_simp; ring
  have tan2 : (B - c₂) ^ 2 * σ ^ 2 = c₂ ^ 2 * τ ^ 2 := by
    simp only [c₂]; field_simp; ring
  -- the tangent length from a point of the intersection to a sphere
  have key : ∀ c x y z : ℝ, (B - c) ^ 2 * σ ^ 2 = c ^ 2 * τ ^ 2 →
      z ^ 2 = C ^ 2 * (x ^ 2 + y ^ 2) → z = M * x + B →
      dist3 (x, y, z) (F c) = σ / C * |z - c * C ^ 2 / σ ^ 2| := by
    intro c x y z htan hcone hplane
    simp only [dist3, F]
    rw [show σ / C * |z - c * C ^ 2 / σ ^ 2| = √((σ / C * (z - c * C ^ 2 / σ ^ 2)) ^ 2) by
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < σ / C)]]
    congr 1
    have s1 : (x - -((B - c) * M / (1 + M ^ 2))) ^ 2 + (y - 0) ^ 2 +
        (z - (c + (B - c) / (1 + M ^ 2))) ^ 2 =
        x ^ 2 + y ^ 2 + (z - c) ^ 2 - (B - c) ^ 2 / (1 + M ^ 2) := by
      subst hplane
      field_simp
      ring
    have s2 : (B - c) ^ 2 / (1 + M ^ 2) = c ^ 2 / σ ^ 2 := by
      rw [div_eq_div_iff (by positivity) (by positivity), ← hτ2]; linarith
    have s3 : x ^ 2 + y ^ 2 = z ^ 2 / C ^ 2 := by field_simp; linarith
    rw [s1, s2, s3]
    field_simp
    rw [hσ2]; ring
  refine ⟨⟨?_, ?_⟩, ⟨by simp only [F]; field_simp; ring, by simp only [F]; field_simp; ring⟩,
    fun x y z hz hcone hplane => ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  · rw [div_eq_div_iff (by positivity) (by positivity)]; linarith
  rw [key c₁ x y z tan1 hcone hplane, key c₂ x y z tan2 hcone hplane]
  -- the point lies between the two circles of tangency
  have hzx : C * |x| ≤ z := by
    have h1 : (C * |x|) ^ 2 ≤ z ^ 2 := by
      rw [hcone, mul_pow, sq_abs]; nlinarith [sq_nonneg y, sq_nonneg C]
    nlinarith [mul_nonneg hC.le (abs_nonneg x)]
  have hMx : |M * x| ≤ |M| * |x| := (abs_mul M x).le
  have hMx' := abs_le.mp (le_of_eq (abs_mul M x) |>.trans le_rfl)
  have hup : z * (C - |M|) ≤ B * C := by
    have : C * z ≤ |M| * (C * |x|) + B * C := by
      rw [hplane]; nlinarith [le_abs_self (M * x), abs_mul M x, hC]
    nlinarith [mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hzx)]
  have hlow : B * C ≤ z * (C + |M|) := by
    have : B * C ≤ C * z + |M| * (C * |x|) := by
      rw [hplane]; nlinarith [neg_abs_le (M * x), abs_mul M x, hC]
    nlinarith [mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hzx)]
  have hz1 : c₁ * C ^ 2 / σ ^ 2 ≤ z := by
    simp only [c₁]
    have h1 : σ * (σ + τ) ≥ C * (C + |M|) := by nlinarith [mul_nonneg hC.le (abs_nonneg M)]
    have h2 : z * (C * (C + |M|)) ≤ z * (σ * (σ + τ)) := mul_le_mul_of_nonneg_left h1 hz
    have h3 : B * C * C ≤ z * (C * (C + |M|)) := by
      have := mul_le_mul_of_nonneg_left hlow hC.le; nlinarith
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hpos1]
    calc B * σ * C ^ 2 = σ * (B * C * C) := by ring
      _ ≤ σ * (z * (σ * (σ + τ))) := mul_le_mul_of_nonneg_left (h3.trans h2) hσ0.le
      _ = z * σ ^ 2 * (σ + τ) := by ring
  have hz2 : z ≤ c₂ * C ^ 2 / σ ^ 2 := by
    simp only [c₂]
    have h1 : σ * (σ - τ) ≤ C * (C - |M|) := by nlinarith
    have h2 : z * (σ * (σ - τ)) ≤ z * (C * (C - |M|)) := mul_le_mul_of_nonneg_left h1 hz
    have h3 : z * (C * (C - |M|)) ≤ B * C * C := by
      have := mul_le_mul_of_nonneg_left hup hC.le; nlinarith
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hpos2]
    calc z * σ ^ 2 * (σ - τ) = σ * (z * (σ * (σ - τ))) := by ring
      _ ≤ σ * (B * C * C) := mul_le_mul_of_nonneg_left (h2.trans h3) hσ0.le
      _ = B * σ * C ^ 2 := by ring
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  field_simp
  ring

end Conics

/-! ## Appendix 3: polar coordinates -/

section Polar

open Real

/-- The graph of `r = f(θ)` in polar coordinates: all points with polar
coordinates `(f θ, θ)`. -/
def polarGraph (f : ℝ → ℝ) : Set (ℝ × ℝ) := {p | ∃ θ, p = (f θ * cos θ, f θ * sin θ)}

/-- Every point has polar coordinates `(ρ, θ)` with `ρ ≥ 0`. -/
theorem polar_exists (x y : ℝ) : ∃ ρ θ : ℝ, 0 ≤ ρ ∧ x = ρ * cos θ ∧ y = ρ * sin θ :=
  ⟨‖(⟨x, y⟩ : ℂ)‖, Complex.arg ⟨x, y⟩, norm_nonneg _, (Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)).symm,
    (Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)).symm⟩

theorem polar_sq (ρ θ : ℝ) : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
  have := sin_sq_add_cos_sq θ; linear_combination ρ ^ 2 * this

/-- Polar Problem 2: (i) if `f` is even its polar graph is symmetric in the
horizontal axis; (ii) if `f` is odd, in the vertical axis; (iii) if
`f(θ) = f(θ + π)` (`180°`), through the origin. -/
theorem polar_problem2 (f : ℝ → ℝ) :
    ((∀ θ, f (-θ) = f θ) → ∀ x y, (x, y) ∈ polarGraph f → (x, -y) ∈ polarGraph f) ∧
      ((∀ θ, f (-θ) = -f θ) → ∀ x y, (x, y) ∈ polarGraph f → (-x, y) ∈ polarGraph f) ∧
      ((∀ θ, f θ = f (θ + π)) → ∀ x y, (x, y) ∈ polarGraph f → (-x, -y) ∈ polarGraph f) := by
  refine ⟨fun hf x y ⟨θ, hθ⟩ => ⟨-θ, ?_⟩, fun hf x y ⟨θ, hθ⟩ => ⟨-θ, ?_⟩,
    fun hf x y ⟨θ, hθ⟩ => ⟨θ + π, ?_⟩⟩ <;> simp only [Prod.mk.injEq] at hθ ⊢ <;>
    obtain ⟨rfl, rfl⟩ := hθ
  · rw [hf, cos_neg, sin_neg]; constructor <;> ring
  · rw [hf, cos_neg, sin_neg]; constructor <;> ring
  · rw [← hf, cos_add_pi, sin_add_pi]; constructor <;> ring

/-- Polar Problem 3(i): the graph of `r = a sin θ` is the circle
`x² + y² = ay` (through the origin, centre `(0, a/2)`). -/
theorem polar_problem3_i (a : ℝ) :
    polarGraph (fun θ => a * sin θ) = {p | p.1 ^ 2 + p.2 ^ 2 = a * p.2} := by
  ext ⟨x, y⟩
  simp only [polarGraph, mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨θ, rfl, rfl⟩; exact polar_problem4_i a θ
  · intro h
    obtain ⟨ρ, θ, hρ, rfl, rfl⟩ := polar_exists x y
    rw [polar_sq] at h
    rcases hρ.lt_or_eq with hρ | rfl
    · have : ρ = a * sin θ := by
        have : ρ * (ρ - a * sin θ) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · linarith
      exact ⟨θ, by rw [this], by rw [this]⟩
    · exact ⟨0, by simp, by simp⟩

/-- Polar Problem 3(ii): the graph of `r = a sec θ` is the vertical line
`x = a` (for `a ≠ 0`, every point of it is obtained). -/
theorem polar_problem3_ii {a : ℝ} (ha : a ≠ 0) :
    (∀ θ, cos θ ≠ 0 → a / cos θ * cos θ = a) ∧ ∀ y, ∃ θ, cos θ ≠ 0 ∧ (a, y) = (a / cos θ * cos θ, a / cos θ * sin θ) := by
  refine ⟨fun θ h => polar_problem4_ii h, fun y => ⟨arctan (y / a), (cos_arctan_pos _).ne', ?_⟩⟩
  have hc := (cos_arctan_pos (y / a)).ne'
  have ht : sin (arctan (y / a)) / cos (arctan (y / a)) = y / a := by
    rw [← tan_eq_sin_div_cos, tan_arctan]
  ext
  · simp only; field_simp
  · simp only
    rw [div_mul_eq_mul_div, mul_div_assoc, ht]; field_simp

/-- Polar Problems 3(iii) and 4(iii): the points of `r = cos 2θ` satisfy
`(x² + y²)³ = (x² − y²)²`; the curve (a four-leaved rose) is symmetric in both
axes and passes through the origin at `θ = π/4`. -/
theorem polar_problem3_iii :
    (∀ x y, (x, y) ∈ polarGraph (fun θ => cos (2 * θ)) → (x ^ 2 + y ^ 2) ^ 3 = (x ^ 2 - y ^ 2) ^ 2) ∧
      (∀ x y, (x, y) ∈ polarGraph (fun θ => cos (2 * θ)) → (x, -y) ∈ polarGraph (fun θ => cos (2 * θ))) ∧
      (∀ x y, (x, y) ∈ polarGraph (fun θ => cos (2 * θ)) → (-x, y) ∈ polarGraph (fun θ => cos (2 * θ))) ∧
      cos (2 * (π / 4)) = 0 := by
  have hev : ∀ θ, cos (2 * -θ) = cos (2 * θ) := fun θ => by rw [mul_neg, cos_neg]
  have hper : ∀ θ, cos (2 * θ) = cos (2 * (θ + π)) := fun θ => by
    rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring, cos_add_two_pi]
  refine ⟨fun x y ⟨θ, hθ⟩ => ?_, (polar_problem2 _).1 hev, fun x y h => ?_, by
    rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two]⟩
  · simp only [Prod.mk.injEq] at hθ
    obtain ⟨rfl, rfl⟩ := hθ
    rw [polar_sq]
    have e : (cos (2 * θ) * cos θ) ^ 2 - (cos (2 * θ) * sin θ) ^ 2 = cos (2 * θ) ^ 2 * cos (2 * θ) := by
      rw [cos_two_mul]; have := sin_sq_add_cos_sq θ; linear_combination (-(2 * cos θ ^ 2 - 1) ^ 2) * this
    rw [e]; ring
  · have h1 := (polar_problem2 _).1 hev x y h
    have h2 := (polar_problem2 _).2.2 hper x (-y) h1
    simpa using h2

/-- Polar Problem 3(iv): the points of `r = cos 3θ` satisfy
`(x² + y²)² = x³ − 3xy²`, and the curve (a three-leaved rose) is traced twice:
the point for `θ + π` is the point for `θ`. -/
theorem polar_problem3_iv :
    (∀ x y, (x, y) ∈ polarGraph (fun θ => cos (3 * θ)) → (x ^ 2 + y ^ 2) ^ 2 = x ^ 3 - 3 * x * y ^ 2) ∧
      ∀ θ, (cos (3 * (θ + π)) * cos (θ + π), cos (3 * (θ + π)) * sin (θ + π)) =
        (cos (3 * θ) * cos θ, cos (3 * θ) * sin θ) := by
  refine ⟨fun x y ⟨θ, hθ⟩ => ?_, fun θ => ?_⟩
  · simp only [Prod.mk.injEq] at hθ
    obtain ⟨rfl, rfl⟩ := hθ
    rw [polar_sq, cos_three_mul]
    have := sin_sq_add_cos_sq θ
    linear_combination (3 * (4 * cos θ ^ 3 - 3 * cos θ) ^ 3 * cos θ) * this
  · rw [show 3 * (θ + π) = 3 * θ + π + 2 * π by ring, cos_add_two_pi, cos_add_pi, cos_add_pi,
      sin_add_pi]
    ext <;> simp <;> ring

/-- Polar Problem 3(v): the graph of `r = |cos 2θ|` is the *same* four-leaved
rose as that of `r = cos 2θ`. -/
theorem polar_problem3_v : polarGraph (fun θ => |cos (2 * θ)|) = polarGraph (fun θ => cos (2 * θ)) := by
  have hper : ∀ θ, cos (2 * (θ + π)) = cos (2 * θ) := fun θ => by
    rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring, cos_add_two_pi]
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    rcases le_or_gt 0 (cos (2 * θ)) with h | h
    · exact ⟨θ, by simp only [abs_of_nonneg h]⟩
    · refine ⟨θ + π, ?_⟩
      simp only [abs_of_neg h, hper, cos_add_pi, sin_add_pi]; ext <;> ring
  · rintro ⟨θ, rfl⟩
    rcases le_or_gt 0 (cos (2 * θ)) with h | h
    · exact ⟨θ, by simp only [abs_of_nonneg h]⟩
    · refine ⟨θ + π, ?_⟩
      simp only [hper, abs_of_neg h, cos_add_pi, sin_add_pi]; ext <;> ring

/-- Polar Problem 3(vi): the graph of `r = |cos 3θ|` is *not* that of
`r = cos 3θ` (it has six leaves): `(1/2, √3/2)` (at `θ = π/3`) is on the former
but not the latter. -/
theorem polar_problem3_vi :
    ((1 / 2 : ℝ), √3 / 2) ∈ polarGraph (fun θ => |cos (3 * θ)|) ∧
      ((1 / 2 : ℝ), √3 / 2) ∉ polarGraph (fun θ => cos (3 * θ)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨π / 3, ?_⟩
    simp only [show 3 * (π / 3) = π by ring, cos_pi, cos_pi_div_three, sin_pi_div_three, abs_neg,
      abs_one, one_mul]
  · intro h
    have := (polar_problem3_iv).1 _ _ h
    nlinarith [h3]

/-- Polar Problem 5: take a hyperbola with foci `O` and `f = (−2εa, 0)`
(`ε > 1`) whose points have distances to the foci differing by `2a`.  On the
branch nearer to `f` (`r − d = 2a`) we get `r = Λ − εx`, `Λ = (1 − ε²)a`, and on
the other branch (`d − r = 2a`) `−r = Λ − εx`; either way the point lies on the
polar graph of `r(1 + ε cos θ) = Λ` — the same equation as for an ellipse (on
the second branch with polar coordinates `(−r, θ + π)`). -/
theorem polar_problem5 {a ε x y : ℝ} (ha : a ≠ 0) :
    let r := √(x ^ 2 + y ^ 2)
    let d := √((x - -(2 * ε * a)) ^ 2 + y ^ 2)
    (r - d = 2 * a → r = (1 - ε ^ 2) * a - ε * x) ∧ (d - r = 2 * a → -r = (1 - ε ^ 2) * a - ε * x) ∧
      ∀ ρ θ, x = ρ * cos θ → ρ = (1 - ε ^ 2) * a - ε * x → ρ * (1 + ε * cos θ) = (1 - ε ^ 2) * a := by
  intro r d
  have hr : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hd : d ^ 2 = (x - -(2 * ε * a)) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨fun h => ?_, fun h => ?_, fun ρ θ hx hρ => by rw [hx] at hρ; linear_combination hρ⟩
  · have : d = r - 2 * a := by linarith
    have e : 4 * a * ((1 - ε ^ 2) * a - ε * x - r) = 0 := by
      rw [this] at hd; linear_combination hd - hr
    have := (mul_eq_zero.mp e).resolve_left (by positivity)
    linarith
  · have : d = r + 2 * a := by linarith
    have e : 4 * a * ((1 - ε ^ 2) * a - ε * x + r) = 0 := by
      rw [this] at hd; linear_combination hd - hr
    have := (mul_eq_zero.mp e).resolve_left (by positivity)
    linarith

theorem conic_eq_shift {A Λ ε x y : ℝ} (hA : A ≠ 0) (hAε : A + ε ^ 2 = 1) :
    A * x ^ 2 + y ^ 2 = Λ ^ 2 - 2 * Λ * ε * x ↔ A * (x - -(Λ * ε) / A) ^ 2 + y ^ 2 = Λ ^ 2 / A := by
  have e : A * (x - -(Λ * ε) / A) ^ 2 = A * x ^ 2 + 2 * Λ * ε * x + Λ ^ 2 * ε ^ 2 / A := by
    field_simp; ring
  have e2 : Λ ^ 2 / A = Λ ^ 2 + Λ ^ 2 * ε ^ 2 / A := by
    field_simp; linear_combination (-Λ ^ 2) * hAε
  rw [e, e2]; constructor <;> intro h <;> linarith

/-- Polar Problem 7: the curve `(1 − ε²)x² + y² = Λ² − 2Λεx` (`Λ ≠ 0`) is an
ellipse for `0 ≤ ε < 1`, a parabola for `ε = 1` and a hyperbola for `ε > 1`
(the classification asked for, via Problem 4-16; the equation itself is
`polar_problem7`). -/
theorem polar_problem7_classify {Λ ε : ℝ} (hΛ : Λ ≠ 0) (hε : 0 ≤ ε) :
    (ε < 1 → IsEllipse {z : ℝ × ℝ | (1 - ε ^ 2) * z.1 ^ 2 + z.2 ^ 2 = Λ ^ 2 - 2 * Λ * ε * z.1}) ∧
      (ε = 1 → IsParabola {z : ℝ × ℝ | (1 - ε ^ 2) * z.1 ^ 2 + z.2 ^ 2 = Λ ^ 2 - 2 * Λ * ε * z.1}) ∧
      (1 < ε → IsHyperbola {z : ℝ × ℝ | (1 - ε ^ 2) * z.1 ^ 2 + z.2 ^ 2 = Λ ^ 2 - 2 * Λ * ε * z.1}) := by
  have hAε : (1 - ε ^ 2) + ε ^ 2 = 1 := by ring
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · have hA : 0 < 1 - ε ^ 2 := by nlinarith
    have hK : 0 < Λ ^ 2 / (1 - ε ^ 2) := by positivity
    have hKA : 0 < Λ ^ 2 / (1 - ε ^ 2) / (1 - ε ^ 2) := by positivity
    refine ⟨-(Λ * ε) / (1 - ε ^ 2), 0, √(Λ ^ 2 / (1 - ε ^ 2) / (1 - ε ^ 2)), √(Λ ^ 2 / (1 - ε ^ 2)),
      Real.sqrt_pos.mpr hKA, Real.sqrt_pos.mpr hK, ?_⟩
    ext z; simp only [mem_setOf_eq]
    rw [sq_div_sqrt _ _ hKA, sq_div_sqrt _ _ hK, conic_eq_shift hA.ne' hAε, sub_zero,
      show (z.1 - -(Λ * ε) / (1 - ε ^ 2)) ^ 2 / (Λ ^ 2 / (1 - ε ^ 2) / (1 - ε ^ 2)) +
        z.2 ^ 2 / (Λ ^ 2 / (1 - ε ^ 2)) =
        ((1 - ε ^ 2) * (z.1 - -(Λ * ε) / (1 - ε ^ 2)) ^ 2 + z.2 ^ 2) / (Λ ^ 2 / (1 - ε ^ 2)) by
        field_simp,
      div_eq_one_iff_eq hK.ne']
  · subst h1
    refine ⟨-1 / (2 * Λ), 0, Λ / 2, div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hΛ), Or.inr ?_⟩
    ext z; simp only [mem_setOf_eq]
    constructor
    · intro h
      have : z.1 = (Λ ^ 2 - z.2 ^ 2) / (2 * Λ) := by
        rw [eq_div_iff (mul_ne_zero two_ne_zero hΛ)]; linarith
      rw [this]; field_simp; ring
    · intro h; rw [h]; field_simp; ring
  · have hA : 1 - ε ^ 2 < 0 := by nlinarith
    have hKA : 0 < Λ ^ 2 / (1 - ε ^ 2) / (1 - ε ^ 2) := by
      rw [div_div]; exact div_pos (by positivity) (mul_pos_of_neg_of_neg hA hA)
    have hK : 0 < -(Λ ^ 2 / (1 - ε ^ 2)) := by
      rw [neg_pos]; exact div_neg_of_pos_of_neg (by positivity) hA
    refine ⟨-(Λ * ε) / (1 - ε ^ 2), 0, √(Λ ^ 2 / (1 - ε ^ 2) / (1 - ε ^ 2)), √(-(Λ ^ 2 / (1 - ε ^ 2))),
      Real.sqrt_pos.mpr hKA, Real.sqrt_pos.mpr hK, Or.inl ?_⟩
    ext z; simp only [mem_setOf_eq]
    rw [sq_div_sqrt _ _ hKA, sq_div_sqrt _ _ hK, conic_eq_shift hA.ne hAε, sub_zero,
      show (z.1 - -(Λ * ε) / (1 - ε ^ 2)) ^ 2 / (Λ ^ 2 / (1 - ε ^ 2) / (1 - ε ^ 2)) -
        z.2 ^ 2 / -(Λ ^ 2 / (1 - ε ^ 2)) =
        ((1 - ε ^ 2) * (z.1 - -(Λ * ε) / (1 - ε ^ 2)) ^ 2 + z.2 ^ 2) / (Λ ^ 2 / (1 - ε ^ 2)) by
        field_simp; ring,
      div_eq_one_iff_eq (by linarith)]

/-- Polar Problem 8(a): the cardioid `r = 1 − sin θ`: `0 ≤ r ≤ 2`, with the
maximum `2` at `θ = −π/2` and `r = 0` exactly when `sin θ = 1` (the cusp at the
origin); it is symmetric in the vertical axis. -/
theorem polar_problem8_a :
    (∀ θ, 0 ≤ 1 - sin θ ∧ 1 - sin θ ≤ 2) ∧ 1 - sin (-(π / 2)) = 2 ∧
      (∀ θ, 1 - sin θ = 0 ↔ sin θ = 1) ∧
      ∀ x y, (x, y) ∈ polarGraph (fun θ => 1 - sin θ) → (-x, y) ∈ polarGraph (fun θ => 1 - sin θ) := by
  refine ⟨fun θ => ⟨by linarith [sin_le_one θ], by linarith [neg_one_le_sin θ]⟩, by simp; norm_num,
    fun θ => by constructor <;> intro h <;> linarith, fun x y ⟨θ, hθ⟩ => ⟨π - θ, ?_⟩⟩
  simp only [Prod.mk.injEq] at hθ ⊢
  obtain ⟨rfl, rfl⟩ := hθ
  rw [sin_pi_sub, cos_pi_sub]; constructor <;> ring

/-- Polar Problem 8(b): `r = −1 − sin θ` has the same graph (the point for `θ`
of one is the point for `θ + π` of the other). -/
theorem polar_problem8_b : polarGraph (fun θ => 1 - sin θ) = polarGraph (fun θ => -1 - sin θ) := by
  ext p; constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨θ + π, ?_⟩; rw [sin_add_pi, cos_add_pi]; ext <;> simp <;> ring
  · rintro ⟨θ, rfl⟩
    refine ⟨θ + π, ?_⟩; rw [sin_add_pi, cos_add_pi]; ext <;> simp <;> ring

/-- Polar Problem 8(c): the cardioid is described by
`x² + y² = √(x² + y²) − y`, and it is exactly the set of points with
`(x² + y² + y)² = x² + y²`. -/
theorem polar_problem8_c_set :
    (∀ x y, (x, y) ∈ polarGraph (fun θ => 1 - sin θ) → x ^ 2 + y ^ 2 = √(x ^ 2 + y ^ 2) - y) ∧
      polarGraph (fun θ => 1 - sin θ) = {p | (p.1 ^ 2 + p.2 ^ 2 + p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2} := by
  have first : ∀ x y, (x, y) ∈ polarGraph (fun θ => 1 - sin θ) → x ^ 2 + y ^ 2 = √(x ^ 2 + y ^ 2) - y := by
    rintro x y ⟨θ, hθ⟩
    simp only [Prod.mk.injEq] at hθ
    obtain ⟨rfl, rfl⟩ := hθ
    rw [polar_sq, Real.sqrt_sq (by linarith [sin_le_one θ])]; ring
  refine ⟨first, ?_⟩
  ext ⟨x, y⟩
  simp only [mem_setOf_eq]
  constructor
  · intro h
    have e := first x y h
    have : x ^ 2 + y ^ 2 + y = √(x ^ 2 + y ^ 2) := by linarith
    rw [this, Real.sq_sqrt (by positivity)]
  · intro h
    obtain ⟨ρ, θ, hρ, rfl, rfl⟩ := polar_exists x y
    rw [polar_sq] at h
    rcases hρ.lt_or_eq with hρ | rfl
    · have e : ρ ^ 2 * ((ρ + sin θ) ^ 2 - 1) = 0 := by linear_combination h
      have e2 := (mul_eq_zero.mp e).resolve_left (by positivity)
      have : (ρ + sin θ - 1) * (ρ + sin θ + 1) = 0 := by linear_combination e2
      rcases mul_eq_zero.mp this with h' | h'
      · exact ⟨θ, by rw [show ρ = 1 - sin θ by linarith]⟩
      · rw [polar_problem8_b]; exact ⟨θ, by rw [show ρ = -1 - sin θ by linarith]⟩
    · exact ⟨π / 2, by simp⟩

/-- Polar Problem 9: (i) `r = 1 − ½ sin θ` stays between `1/2` and `3/2` (no
loop, never through the origin); (ii) `r = 1 − 2 sin θ` is negative exactly when
`sin θ > 1/2` (the inner loop), vanishes at `θ = π/6, 5π/6`, and ranges over
`[−1, 3]`; (iii) `r = 2 + cos θ` stays between `1` and `3` and is symmetric in
the horizontal axis. -/
theorem polar_problem9 :
    (∀ θ, 1 / 2 ≤ 1 - sin θ / 2 ∧ 1 - sin θ / 2 ≤ 3 / 2) ∧
      ((∀ θ, 1 - 2 * sin θ < 0 ↔ 1 / 2 < sin θ) ∧ 1 - 2 * sin (π / 6) = 0 ∧
        1 - 2 * sin (5 * π / 6) = 0 ∧ ∀ θ, -1 ≤ 1 - 2 * sin θ ∧ 1 - 2 * sin θ ≤ 3) ∧
      (∀ θ, 1 ≤ 2 + cos θ ∧ 2 + cos θ ≤ 3) ∧
      ∀ x y, (x, y) ∈ polarGraph (fun θ => 2 + cos θ) → (x, -y) ∈ polarGraph (fun θ => 2 + cos θ) := by
  refine ⟨fun θ => ⟨by linarith [sin_le_one θ], by linarith [neg_one_le_sin θ]⟩,
    ⟨fun θ => by constructor <;> intro h <;> linarith, by rw [sin_pi_div_six]; norm_num, ?_,
      fun θ => ⟨by linarith [sin_le_one θ], by linarith [neg_one_le_sin θ]⟩⟩,
    fun θ => ⟨by linarith [neg_one_le_cos θ], by linarith [cos_le_one θ]⟩,
    (polar_problem2 _).1 (fun θ => by rw [cos_neg])⟩
  rw [show 5 * π / 6 = π - π / 6 by ring, sin_pi_sub, sin_pi_div_six]; norm_num

/-- Polar Problem 10(a): the lemniscate `r² = 2a² cos 2θ` (`a ≠ 0`) has points
only where `cos 2θ ≥ 0`; there `r² ≤ 2a²`, with the maximum `r = ±√2 a` at
`θ = 0`, and it passes through the origin at `θ = π/4`. -/
theorem polar_problem10_a {a : ℝ} (ha : a ≠ 0) :
    (∀ r θ, r ^ 2 = 2 * a ^ 2 * cos (2 * θ) → 0 ≤ cos (2 * θ) ∧ r ^ 2 ≤ 2 * a ^ 2) ∧
      (√2 * a) ^ 2 = 2 * a ^ 2 * cos (2 * 0) ∧ (0:ℝ) ^ 2 = 2 * a ^ 2 * cos (2 * (π / 4)) := by
  refine ⟨fun r θ h => ?_, by rw [mul_pow, Real.sq_sqrt (by norm_num)]; simp, by
    rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two]; ring⟩
  have ha2 : 0 < a ^ 2 := by positivity
  constructor
  · by_contra hc; push_neg at hc; nlinarith [sq_nonneg r]
  · rw [h]; nlinarith [cos_le_one (2 * θ)]

/-- Polar Problem 10(d): the curves `d₁d₂ = b` (Cassini ovals), `d₁`, `d₂` the
distances to `(±a, 0)`.  For `0 < b < a²` the curve misses the vertical axis
but has points on both sides of it — it splits into two ovals; for `b > a²` it
crosses the vertical axis at `(0, ±√(b − a²))` — a single closed curve. -/
theorem polar_problem10_d {a b : ℝ} (ha : a ≠ 0) :
    (b < a ^ 2 → ∀ x y, dist2 (x, y) (a, 0) * dist2 (x, y) (-a, 0) = b → x ≠ 0) ∧
      (0 < b → dist2 (√(a ^ 2 + b), 0) (a, 0) * dist2 (√(a ^ 2 + b), 0) (-a, 0) = b ∧
        dist2 (-√(a ^ 2 + b), 0) (a, 0) * dist2 (-√(a ^ 2 + b), 0) (-a, 0) = b) ∧
      (a ^ 2 < b → dist2 (0, √(b - a ^ 2)) (a, 0) * dist2 (0, √(b - a ^ 2)) (-a, 0) = b ∧
        dist2 (0, -√(b - a ^ 2)) (a, 0) * dist2 (0, -√(b - a ^ 2)) (-a, 0) = b) := by
  have prod : ∀ x y, dist2 (x, y) (a, 0) * dist2 (x, y) (-a, 0) =
      √(((x - a) ^ 2 + y ^ 2) * ((x + a) ^ 2 + y ^ 2)) := by
    intro x y; simp only [dist2]; rw [← Real.sqrt_mul (by positivity)]; ring_nf
  refine ⟨fun hb x y h hx => ?_, fun hb => ⟨?_, ?_⟩, fun hb => ⟨?_, ?_⟩⟩
  · rw [prod, hx] at h
    rw [show ((0 - a) ^ 2 + y ^ 2) * ((0 + a) ^ 2 + y ^ 2) = (a ^ 2 + y ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h
    nlinarith [sq_nonneg y]
  all_goals
    rw [prod]
    first
    | (have hs := Real.sq_sqrt (show (0:ℝ) ≤ a ^ 2 + b by positivity)
       rw [show ((√(a ^ 2 + b) - a) ^ 2 + 0 ^ 2) * ((√(a ^ 2 + b) + a) ^ 2 + 0 ^ 2) = b ^ 2 by
         nlinarith [hs]]
       exact Real.sqrt_sq hb.le)
    | (have hs := Real.sq_sqrt (show (0:ℝ) ≤ a ^ 2 + b by positivity)
       rw [show ((-√(a ^ 2 + b) - a) ^ 2 + 0 ^ 2) * ((-√(a ^ 2 + b) + a) ^ 2 + 0 ^ 2) = b ^ 2 by
         nlinarith [hs]]
       exact Real.sqrt_sq hb.le)
    | (have hs := Real.sq_sqrt (show (0:ℝ) ≤ b - a ^ 2 by linarith)
       rw [show ((0 - a) ^ 2 + √(b - a ^ 2) ^ 2) * ((0 + a) ^ 2 + √(b - a ^ 2) ^ 2) = b ^ 2 by
         rw [hs]; ring]
       exact Real.sqrt_sq (by linarith [sq_nonneg a]))
    | (have hs := Real.sq_sqrt (show (0:ℝ) ≤ b - a ^ 2 by linarith)
       rw [show ((0 - a) ^ 2 + (-√(b - a ^ 2)) ^ 2) * ((0 + a) ^ 2 + (-√(b - a ^ 2)) ^ 2) = b ^ 2 by
         rw [neg_sq, hs]; ring]
       exact Real.sqrt_sq (by linarith [sq_nonneg a]))

end Polar

end Chapter04
end Spivak
