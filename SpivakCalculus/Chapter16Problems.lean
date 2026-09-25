/-
# Spivak, *Calculus*, Chapter 16: Problems

Areas of regular polygons inscribed in the unit circle and Viète's product for `2/π`.

* Figure 1 is modelled by `O = (0,0)`, `A = (x, y)` on the unit circle, `B = (x, 0)` (the
  foot of the perpendicular from `A`) and `C = (1, 0)`; triangle areas are given by the
  shoelace formula `triArea`.
* `Pₘ` has vertices `vtx m k = (cos (2πk/m), sin (2πk/m))`, and its area `polyArea m` is
  *defined* as the sum of the `m` triangles `O vₖ vₖ₊₁` (the triangle decomposition);
  `polyArea_eq` shows `Aₘ = (m/2) sin (2π/m)`.
* `alpha m` (`αₘ`) is the distance from `O` to the side `v₀v₁`; `alpha_isLeast` shows it
  is the least distance from `O` to a point of that side, and `alpha_eq` that it is
  `cos (π/m)`.
* Problem 8-11 (`Aₘ → π`) is `polyArea_tendsto` / `polyArea_approaches`, and Viète's
  product is `problem2_c_viete`.
-/
import SpivakCalculus.Chapter16

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter16

open Set Chapter05 Real Finset

/-! ## Triangles and polygons -/

/-- The origin `O`. -/
def origin : ℝ × ℝ := (0, 0)

/-- The area of the triangle `pqr` (shoelace formula). -/
noncomputable def triArea (p q r : ℝ × ℝ) : ℝ :=
  |(q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)| / 2

/-- The `k`-th vertex of the regular `m`-gon `Pₘ` inscribed in the unit circle. -/
noncomputable def vtx (m k : ℕ) : ℝ × ℝ :=
  (cos (2 * π * k / m), sin (2 * π * k / m))

/-- `Aₘ`, the area of `Pₘ`, as the sum of the `m` triangles `O vₖ vₖ₊₁`. -/
noncomputable def polyArea (m : ℕ) : ℝ :=
  ∑ k ∈ range m, triArea origin (vtx m k) (vtx m (k + 1))

theorem triArea_circle (a b : ℝ) :
    triArea origin (cos a, sin a) (cos b, sin b) = |sin (b - a)| / 2 := by
  simp only [triArea, origin, sub_zero]
  rw [Real.sin_sub]
  ring_nf

theorem triArea_vtx (m k : ℕ) :
    triArea origin (vtx m k) (vtx m (k + 1)) = |sin (2 * π / m)| / 2 := by
  unfold vtx
  rw [triArea_circle]
  congr 3
  push_cast
  ring

/-- Each triangle of the decomposition has area `½ sin (2π/m)`, so `Aₘ = (m/2) sin (2π/m)`. -/
theorem polyArea_eq (m : ℕ) : polyArea m = m / 2 * sin (2 * π / m) := by
  unfold polyArea
  simp only [triArea_vtx, sum_const, card_range, nsmul_eq_mul]
  rcases Nat.lt_or_ge m 2 with h | h
  · interval_cases m
    · simp
    · simp
  · have hm : (2 : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg]
    · ring
    · apply sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · rw [div_le_iff₀ (by linarith)]; nlinarith [pi_pos]

theorem polyArea_two_mul (m : ℕ) : polyArea (2 * m) = m * sin (π / m) := by
  rw [polyArea_eq]
  push_cast
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (m : ℝ) ≠ 0 := by positivity
    rw [show 2 * π / (2 * (m : ℝ)) = π / m by field_simp]
    ring

theorem polyArea_four : polyArea 4 = 2 := by
  rw [polyArea_eq]; push_cast
  rw [show 2 * π / 4 = π / 2 by ring, sin_pi_div_two]; norm_num

/-! ## Problem 1 -/

/-- Problem 1 (a), the hint: with `A = (x, y)`, `B = (x, 0)`, `C = (1, 0)`,
`area OAB = xy/2` and `area OAC = y/2`. -/
theorem problem1_a_areas {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    triArea origin (x, y) (x, 0) = x * y / 2 ∧ triArea origin (x, y) (1, 0) = y / 2 := by
  simp only [triArea, origin, sub_zero]
  constructor
  · rw [show x * 0 - x * y = -(x * y) by ring, abs_neg, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [show x * 0 - 1 * y = -y by ring, abs_neg, abs_of_nonneg hy]

/-- Problem 1 (a): `area OAC = ½ √((1 - √(1 - 16 (area OAB)²))/2)`.

**Correction to Spivak:** this needs the angle `AOC` to be at most `π/4` (i.e. `y ≤ x`),
as in the figure; otherwise the other root of the quadratic is the right one
(`problem1_a_needs_angle`). -/
theorem problem1_a {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) (hyx : y ≤ x) :
    triArea origin (x, y) (1, 0) =
      1 / 2 * √((1 - √(1 - 16 * triArea origin (x, y) (x, 0) ^ 2)) / 2) := by
  obtain ⟨h1, h2⟩ := problem1_a_areas (le_trans hy hyx) hy
  rw [h1, h2]
  have e1 : 1 - 16 * (x * y / 2) ^ 2 = (x ^ 2 - y ^ 2) ^ 2 := by
    have : (1 : ℝ) = (x ^ 2 + y ^ 2) ^ 2 := by rw [hxy]; norm_num
    rw [this]; ring
  rw [e1, Real.sqrt_sq (by nlinarith)]
  have e2 : (1 - (x ^ 2 - y ^ 2)) / 2 = y ^ 2 := by linear_combination (-1 / 2 : ℝ) * hxy
  rw [e2, Real.sqrt_sq hy]; ring

/-- Without `y ≤ x` Problem 1 (a) fails: `A = (0, 1)`. -/
theorem problem1_a_needs_angle :
    ¬ ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ y →
      triArea origin (x, y) (1, 0) =
        1 / 2 * √((1 - √(1 - 16 * triArea origin (x, y) (x, 0) ^ 2)) / 2) := by
  intro h
  have := h 0 1 (by norm_num) (by norm_num)
  simp [triArea, origin] at this

/-- Problem 1 (b): `A₂ₘ = (m/2) √(2 - 2 √(1 - (2Aₘ/m)²))`.

**Correction to Spivak:** valid for `m ≥ 4` (which is all that is used, starting from
`A₄ = 2`); it fails for `m = 2` and `m = 3` (`problem1_b_fails_two`,
`problem1_b_fails_three`), for the reason in Problem 1 (a). -/
theorem problem1_b {m : ℕ} (hm : 4 ≤ m) :
    polyArea (2 * m) = m / 2 * √(2 - 2 * √(1 - (2 * polyArea m / m) ^ 2)) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set θ := π / m with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ ≤ π / 4 := by
    rw [hθ]; apply div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm'
  rw [polyArea_two_mul, polyArea_eq]
  have e1 : 2 * (m / 2 * sin (2 * π / m)) / m = sin (2 * θ) := by
    rw [hθ]; field_simp
  rw [e1, ← cos_sq', Real.sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩),
    cos_two_mul, ← hθ]
  have e2 : 2 - 2 * (2 * cos θ ^ 2 - 1) = (2 * sin θ) ^ 2 := by
    nlinarith [sin_sq_add_cos_sq θ]
  have hsθ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos])
  rw [e2, Real.sqrt_sq (by linarith)]
  ring

theorem problem1_b_fails_two :
    polyArea (2 * 2) ≠ (2:ℕ) / 2 * √(2 - 2 * √(1 - (2 * polyArea 2 / (2:ℕ)) ^ 2)) := by
  rw [polyArea_eq 2]; push_cast
  rw [show 2 * π / 2 = π by ring, sin_pi, polyArea_four]
  norm_num

theorem problem1_b_fails_three :
    polyArea (2 * 3) ≠ (3:ℕ) / 2 * √(2 - 2 * √(1 - (2 * polyArea 3 / (3:ℕ)) ^ 2)) := by
  rw [polyArea_two_mul, polyArea_eq 3]; push_cast
  have e : sin (2 * π / 3) = sin (π / 3) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub]
  rw [e]
  have hs := sq_sin_pi_div_three
  have e2 : 1 - (2 * (3 / 2 * sin (π / 3)) / 3) ^ 2 = (1 / 2) ^ 2 := by nlinarith
  rw [e2, Real.sqrt_sq (by norm_num)]
  rw [show (2 : ℝ) - 2 * (1 / 2) = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  intro h
  have : sin (π / 3) = 1 / 2 := by linarith
  rw [this] at hs; norm_num at hs

/-! ## Problem 2 -/

/-- `αₘ`, the distance from `O` to the side `v₀v₁` of `Pₘ`: the length of `O` to the
midpoint of that side. -/
noncomputable def alpha (m : ℕ) : ℝ :=
  √(((1 + cos (2 * π / m)) / 2) ^ 2 + (sin (2 * π / m) / 2) ^ 2)

/-- `αₘ` is indeed the distance from `O` to the side `v₀v₁`: it is the least distance
from `O` to a point `(1 - t) v₀ + t v₁`, `t ∈ [0, 1]`. -/
theorem alpha_isLeast (m : ℕ) :
    IsLeast {d | ∃ t ∈ Icc (0:ℝ) 1,
      d = √((1 + t * (cos (2 * π / m) - 1)) ^ 2 + (t * sin (2 * π / m)) ^ 2)} (alpha m) := by
  set c := cos (2 * π / m)
  set s := sin (2 * π / m)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  constructor
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    unfold alpha; congr 1; ring
  · rintro d ⟨t, -, rfl⟩
    apply Real.sqrt_le_sqrt
    have hc : c ≤ 1 := cos_le_one _
    have : (1 + t * (c - 1)) ^ 2 + (t * s) ^ 2 - (((1 + c) / 2) ^ 2 + (s / 2) ^ 2)
        = (1 - c) * 2 * (t - 1 / 2) ^ 2 := by
      have : s ^ 2 = 1 - c ^ 2 := by linarith
      linear_combination (t ^ 2 - 1 / 4) * this
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg (t - 1 / 2))]

/-- The fact quoted in Problem 2 (c): `αₘ = cos (π/m)`. -/
theorem alpha_eq {m : ℕ} (hm : 2 ≤ m) : alpha m = cos (π / m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set θ := π / m with hθ
  have h2 : 2 * π / m = 2 * θ := by rw [hθ]; ring
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ≤ π / 2 := by
    rw [hθ]; apply div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm'
  unfold alpha
  rw [h2, cos_two_mul, sin_two_mul]
  have : ((1 + (2 * cos θ ^ 2 - 1)) / 2) ^ 2 + (2 * sin θ * cos θ / 2) ^ 2 = cos θ ^ 2 := by
    nlinarith [sin_sq_add_cos_sq θ]
  rw [this, Real.sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith, hθ2⟩)]

/-- Problem 2 (a), the quoted fact: `area OAB / area OAC = OB`. -/
theorem problem2_a_ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    triArea origin (x, y) (x, 0) / triArea origin (x, y) (1, 0) = |x - 0| := by
  obtain ⟨h1, h2⟩ := problem1_a_areas hx hy.le
  rw [h1, h2, sub_zero, abs_of_nonneg hx]; field_simp

/-- Problem 2 (a): `Aₘ / A₂ₘ = αₘ`. -/
theorem problem2_a {m : ℕ} (hm : 2 ≤ m) : polyArea m / polyArea (2 * m) = alpha m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [alpha_eq hm, polyArea_two_mul, polyArea_eq]
  set θ := π / m with hθ
  have h2 : 2 * π / m = 2 * θ := by rw [hθ]; ring
  have hθ0 : 0 < θ := by positivity
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by
    rw [hθ, div_lt_iff₀ (by linarith)]; nlinarith [pi_pos])
  rw [h2, sin_two_mul]
  field_simp

theorem polyArea_pos {m : ℕ} (hm : 2 ≤ m) : 0 < polyArea (2 * m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [polyArea_two_mul]
  exact mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]))

/-- Problem 2 (b): `2 / A_{2ᵏ} = α₄ · α₈ ⋯ α_{2^{k-1}}` for `k ≥ 2`. -/
theorem problem2_b {k : ℕ} (hk : 2 ≤ k) :
    2 / polyArea (2 ^ k) = ∏ j ∈ Ico 2 k, alpha (2 ^ j) := by
  induction k, hk using Nat.le_induction with
  | base => simp [polyArea_four]
  | succ k hk ih =>
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [prod_Ico_succ_top hk, ← ih, ← problem2_a h2k, pow_succ, mul_comm (2 ^ k) 2]
    have h1 : 0 < polyArea (2 * 2 ^ k) := polyArea_pos h2k
    have h0 : 0 < polyArea (2 ^ k) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, mul_comm]
      exact polyArea_pos (calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega))
    field_simp

/-- The nested radicals `√½`, `√(½ + ½√½)`, `√(½ + ½√(½ + ½√½))`, … -/
noncomputable def vieteRad : ℕ → ℝ
  | 0 => √(1 / 2)
  | n + 1 => √(1 / 2 + 1 / 2 * vieteRad n)

/-- Problem 2 (c): `α_{2^{n+2}}` is the `n`-th nested radical, by
`cos (x/2) = √((1 + cos x)/2)` (Problem 15-15). -/
theorem problem2_c (n : ℕ) : alpha (2 ^ (n + 2)) = vieteRad n := by
  have hpos : ∀ n : ℕ, 2 ≤ 2 ^ (n + 2) := fun n => by
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  induction n with
  | zero =>
    rw [alpha_eq (hpos 0), vieteRad]
    push_cast
    rw [show π / 4 = (π / 2) / 2 by ring, cos_half (by linarith [pi_pos])
      (by linarith [pi_pos]), cos_pi_div_two]
    norm_num
  | succ n ih =>
    rw [alpha_eq (hpos _), vieteRad, ← ih, alpha_eq (hpos _)]
    push_cast
    have h1 : 0 ≤ π / 2 ^ (n + 2) := by positivity
    have h2 : π / 2 ^ (n + 2) ≤ π := div_le_self pi_pos.le (one_le_pow₀ (by norm_num))
    rw [show π / (2:ℝ) ^ (n + 1 + 2) = (π / 2 ^ (n + 2)) / 2 by ring,
      cos_half (by linarith) h2]
    congr 1; ring

theorem problem2_c_4 : alpha 4 = √(1 / 2) := problem2_c 0

theorem problem2_c_8 : alpha 8 = √(1 / 2 + 1 / 2 * √(1 / 2)) := problem2_c 1

theorem problem2_c_16 :
    alpha 16 = √(1 / 2 + 1 / 2 * √(1 / 2 + 1 / 2 * √(1 / 2))) := problem2_c 2

/-- The product of the first `n` factors of Viète's product is `2 / A_{2^{n+2}}`. -/
theorem viete_partial (n : ℕ) : ∏ j ∈ range n, vieteRad j = 2 / polyArea (2 ^ (n + 2)) := by
  rw [problem2_b (by omega), prod_Ico_eq_prod_range]
  rw [show n + 2 - 2 = n by omega]
  refine prod_congr rfl fun j _ => ?_
  rw [← problem2_c, add_comm]

/-! ## `Aₘ → π` (Problem 8-11) and Viète's product -/

theorem polyAreaFun_bounds {x : ℝ} (hx : 1 ≤ x) :
    π - 22 / x < x / 2 * sin (2 * π / x) ∧ x / 2 * sin (2 * π / x) < π := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < 2 * π / x := by positivity
  have hx2 : 0 < x / 2 := by positivity
  constructor
  · have h := mul_lt_mul_of_pos_left (sin_gt_sub_cube hu) hx2
    have e : x / 2 * (2 * π / x - (2 * π / x) ^ 3 / 6) = π - 2 * π ^ 3 / (3 * x ^ 2) := by
      field_simp; ring
    rw [e] at h
    have hp : π ^ 3 < 32 := by
      have := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num : (3:ℕ) ≠ 0)
      norm_num at this ⊢; linarith
    have : 2 * π ^ 3 / (3 * x ^ 2) < 22 / x := by
      rw [div_lt_div_iff₀ (by positivity) hx0]
      nlinarith [pi_pos]
    linarith
  · have h := mul_lt_mul_of_pos_left (sin_lt hu) hx2
    have e : x / 2 * (2 * π / x) = π := by field_simp
    linarith

/-- Problem 8-11, with Spivak's `lim_{x→∞}`: `(x/2) sin (2π/x) → π`. -/
theorem polyArea_approaches : ApproachesAtTop (fun x => x / 2 * sin (2 * π / x)) π := by
  intro ε hε
  refine ⟨max 1 (22 / ε), fun x hx => ?_⟩
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxe : 22 / ε < x := lt_of_le_of_lt (le_max_right _ _) hx
  obtain ⟨h1, h2⟩ := polyAreaFun_bounds hx1.le
  have : 22 / x < ε := by
    rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hε] at hxe; linarith
  show |x / 2 * sin (2 * π / x) - π| < ε
  rw [abs_sub_lt_iff]; constructor <;> linarith

theorem polyArea_bounds {m : ℕ} (hm : 1 ≤ m) : π - 22 / m < polyArea m ∧ polyArea m < π := by
  rw [polyArea_eq]; exact polyAreaFun_bounds (by exact_mod_cast hm)

/-- Problem 8-11 for the polygons themselves: `Aₘ → π` as `m → ∞`. -/
theorem polyArea_tendsto : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, |polyArea m - π| < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := polyArea_approaches ε hε
  refine ⟨⌈M⌉₊ + 1, fun m hm => ?_⟩
  rw [polyArea_eq]
  exact hM m (by
    have := Nat.le_ceil M
    have : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this; linarith)

/-- Problem 2 (c), Viète's product: the product of the first `n` factors
`√½ · √(½ + ½√½) · √(½ + ½√(½ + ½√½)) ⋯` is as close to `2/π` as desired for `n` large. -/
theorem problem2_c_viete :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |∏ j ∈ range n, vieteRad j - 2 / π| < ε := by
  intro ε hε
  refine ⟨⌈max 22 (22 / ε)⌉₊, fun n hn => ?_⟩
  rw [viete_partial]
  have hn' : max 22 (22 / ε) ≤ (n : ℝ) := by
    have := Nat.le_ceil (max 22 (22 / ε))
    have : (⌈max 22 (22 / ε)⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlt : (n : ℝ) < ((2 ^ (n + 2) : ℕ) : ℝ) := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    have : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (by omega : n < 2 ^ (n + 2))
  set x : ℝ := ((2 ^ (n + 2) : ℕ) : ℝ) with hxdef
  have hx22 : 22 < x := lt_of_le_of_lt (le_trans (le_max_left _ _) hn') hlt
  have hxe : 22 / ε < x := lt_of_le_of_lt (le_trans (le_max_right _ _) hn') hlt
  obtain ⟨h1, h2⟩ := polyArea_bounds (m := 2 ^ (n + 2)) Nat.one_le_two_pow
  rw [← hxdef] at h1
  set A := polyArea (2 ^ (n + 2))
  have hsmall : 22 / x < ε := by
    rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hε] at hxe; linarith
  have hsmall1 : 22 / x < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hp3 : 3 < π := pi_gt_three
  have hA : 2 < A := by linarith
  have e : 2 / A - 2 / π = 2 * (π - A) / (A * π) := by field_simp
  rw [e, abs_of_nonneg (by apply div_nonneg <;> nlinarith)]
  have hAp : 6 < A * π := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  have := mul_lt_mul_of_pos_left hAp hε
  linarith

end Chapter16
end Spivak
