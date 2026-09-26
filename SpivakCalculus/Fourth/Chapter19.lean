/-
# Spivak, *Calculus*, 4th edition, Chapter 19 and its Appendix: the new material

See `docs/fourth/chapter19.md` for the full concordance. The 4th edition adds:

* **Problem 7** (new, starred): `∫ dx/√(xⁿ − x²)`, with two hints leading to an `arctan`
  answer and an `arcsin` answer (`problem7_arctan`, `problem7_arcsin`); 3rd-edition
  Problems 7–48 become 8–49.
* **New text on pp. 395–396** after Problem 41(d): an account of Wallis' own derivation of
  his product, starting from `∫₀¹(1 − x²)ⁿ dx` and a generalized binomial coefficient
  `W(q) = C(½ + q, ½)` (`wallis_closed_form`, `wallisWq`, `wallisWq_binom`, `wallisWq_rec`,
  `wallisWq_logconvex`, `ratio_sqrt_of_ratio_decreasing`). The printed closed form has a
  misprint (`wallis_closed_form_printed_false`).
* **Appendix Problem 11(c)** (new): a circular mud puddle that is *just* covered by a
  parallel collection of boards cannot be covered by the same boards in a non-parallel
  arrangement (`problem11_c_width`, `problem11_c_parallel`, `problem11_c_no_overlap`).

Everything else in Chapter 19 and its Appendix is identical to the 3rd edition and is
already proved in `SpivakCalculus/Chapter19Problems*.lean` and
`SpivakCalculus/Chapter19Appendix.lean`.
-/
import SpivakCalculus.Chapter19ProblemsB
import SpivakCalculus.Chapter19Appendix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter19

open Set Real MeasureTheory
open Spivak.Chapter05 Spivak.Chapter09 Spivak.Chapter13 Spivak.Chapter19

/-! ## Problem 7 (new): `∫ dx/√(xⁿ − x²)`

We write `n = m + 2` with `m ≥ 1` and work on `(1, ∞)`, where `xⁿ − x² = x²(xᵐ − 1) > 0`.
Spivak's Extra Hint 1 gives the `arctan` answer, Extra Hint 2 the `arcsin` answer; the two
differ by the constant `π/m`. -/

theorem p7_sqrt {m : ℕ} {x : ℝ} (hx : 0 < x) :
    √(x ^ (m + 2) - x ^ 2) = x * √(x ^ m - 1) := by
  have h : x ^ (m + 2) - x ^ 2 = x ^ 2 * (x ^ m - 1) := by ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]

/-- Problem 7 (new in the 4th edition), Extra Hint 1: for `n = m + 2 ≥ 3`,
`∫ dx/√(xⁿ − x²) = (2/m) arctan √(xᵐ − 1)` on `(1, ∞)`. -/
theorem problem7_arctan {m : ℕ} (hm : 1 ≤ m) :
    Primitive (fun x => 2 / (m : ℝ) * arctan (√(x ^ m - 1)))
      (fun x => 1 / √(x ^ (m + 2) - x ^ 2)) (Ioi 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  intro x hx
  have hx1 : (1:ℝ) < x := hx
  have hx0 : (0:ℝ) < x := by linarith
  have hxk : (0:ℝ) < x ^ k := by positivity
  have hxm : (1:ℝ) < x ^ (k + 1) := one_lt_pow₀ hx1 (by omega)
  have hu : (0:ℝ) < x ^ (k + 1) - 1 := by linarith
  have hs : (0:ℝ) < √(x ^ (k + 1) - 1) := Real.sqrt_pos.mpr hu
  have hsq : √(x ^ (k + 1) - 1) ^ 2 = x ^ (k + 1) - 1 := Real.sq_sqrt hu.le
  have hkr : (0:ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => y ^ (k + 1) - 1) (((k : ℝ) + 1) * x ^ k) x := by
    have := (hasDerivAt_pow (k + 1) x).sub_const 1
    refine this.congr_deriv ?_
    push_cast; simp
  have h2 := h1.sqrt hu.ne'
  have h3 := h2.arctan
  push_cast
  refine Spivak.Chapter19.p19_hd (h3.const_mul (2 / ((k : ℝ) + 1))) ?_
  rw [p7_sqrt hx0, hsq, show (1:ℝ) + (x ^ (k + 1) - 1) = x ^ (k + 1) by ring]
  push_cast
  rw [pow_succ]
  field_simp

/-- `arcsin (1/√t) = π/2 − arctan √(t − 1)` for `t > 1`. -/
theorem p7_arcsin_id {t : ℝ} (ht : 1 < t) :
    arcsin (1 / √t) = π / 2 - arctan (√(t - 1)) := by
  have ht0 : (0:ℝ) < t := by linarith
  have hu : (0:ℝ) < t - 1 := by linarith
  have hs : (0:ℝ) < √(t - 1) := Real.sqrt_pos.mpr hu
  have hap : 0 < arctan (√(t - 1)) := Real.arctan_pos.mpr hs
  have hlt : arctan (√(t - 1)) < π / 2 := Real.arctan_lt_pi_div_two _
  have h1 : Real.sin (π / 2 - arctan (√(t - 1))) = 1 / √t := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arctan, Real.sq_sqrt hu.le,
      show (1:ℝ) + (t - 1) = t by ring]
  rw [← h1, Real.arcsin_sin (by linarith [pi_pos]) (by linarith)]

/-- Problem 7, Extra Hint 2: the same integral is `−(2/m) arcsin (1/√(xᵐ))` on `(1, ∞)`.
It differs from the `arctan` answer by the constant `π/m`. -/
theorem problem7_arcsin {m : ℕ} (hm : 1 ≤ m) :
    Primitive (fun x => -(2 / (m : ℝ)) * arcsin (1 / √(x ^ m)))
      (fun x => 1 / √(x ^ (m + 2) - x ^ 2)) (Ioi 1) := by
  intro x hx
  have hx1 : (1:ℝ) < x := hx
  have hmr : (0:ℝ) < (m : ℝ) := by exact_mod_cast hm
  have heq : ∀ y : ℝ, 1 < y →
      2 / (m : ℝ) * arctan (√(y ^ m - 1)) - π / (m : ℝ) =
        -(2 / (m : ℝ)) * arcsin (1 / √(y ^ m)) := by
    intro y hy
    have hym : (1:ℝ) < y ^ m := one_lt_pow₀ hy (by omega)
    rw [p7_arcsin_id hym]
    field_simp
    ring
  have hF := problem7_arctan hm x hx
  have hconst : HasDerivAtPoint (fun _ : ℝ => π / (m : ℝ)) x 0 :=
    Spivak.Chapter09.hasDeriv_const _ x
  have hG : HasDerivAtPoint (fun y => 2 / (m : ℝ) * arctan (√(y ^ m - 1)) - π / (m : ℝ)) x
      (1 / √(x ^ (m + 2) - x ^ 2)) := by
    have := Spivak.Chapter10.sub_deriv hF hconst
    simpa using this
  refine Spivak.Chapter09.problem21_b (δ := x - 1) (by linarith) (fun y hy => ?_) hG
  rw [abs_lt] at hy
  exact heq y (by linarith [hy.1])

/-! ## Wallis' own derivation (new text, pp. 395–396) -/

/-- The closed form of `∫₀¹ (1 − x²)ⁿ dx` quoted in the new text:
`(2·4⋯2n)²/(2·3·4⋯2n(2n+1)) = 2²ⁿ (n!)²/((2n+1)(2n)!)`.

**Correction to Spivak (4th ed.):** the last expression is printed `2ⁿ/(2n+1) · (n!)²/(2n)!`
(p. 395); the exponent must be `2n` — for `n = 1` the printed value is `1/3`, whereas
`∫₀¹(1 − x²) dx = 2/3` (`wallis_closed_form_printed_false`).  (Spivak's next display, with
`2¹` for `n = 1/2`, already uses the exponent `2n`.) -/
theorem wallis_closed_form (n : ℕ) :
    gaussI n = 2 ^ (2 * n) / (2 * (n : ℝ) + 1) *
      ((Nat.factorial n : ℝ) ^ 2 / (Nat.factorial (2 * n) : ℝ)) := by
  rw [(problem41_a n).1]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (Nat.factorial (2 * (n + 1)) : ℝ)
        = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * (Nat.factorial (2 * n) : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have h2 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
    have hn0 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    rw [h1, h2, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    push_cast
    field_simp
    ring

/-- The 4th edition's printed closed form (with `2ⁿ` in place of `2²ⁿ`) is false. -/
theorem wallis_closed_form_printed_false :
    ¬ ∀ n : ℕ, gaussI n = 2 ^ n / (2 * (n : ℝ) + 1) *
      ((Nat.factorial n : ℝ) ^ 2 / (Nat.factorial (2 * n) : ℝ)) := by
  intro h
  have h1 := h 1
  rw [wallis_closed_form 1] at h1
  norm_num at h1

/-- Wallis' `W(q) = C(½ + q, ½)`, as the product `∏_{j<q} (2j+3)/(2j+2)`. -/
noncomputable def wallisWq (q : ℕ) : ℝ := ∏ j ∈ Finset.range q, ((2 * (j : ℝ) + 3) / (2 * j + 2))

/-- `W(q)` is Wallis' generalized binomial coefficient
`C(½ + q, ½) = (½ + q)(½ + q − 1)⋯(3/2)/q!`. -/
theorem wallisWq_binom (q : ℕ) :
    wallisWq q = (∏ k ∈ Finset.range q, ((k : ℝ) + 1 + 1 / 2)) / (Nat.factorial q : ℝ) := by
  induction q with
  | zero => simp [wallisWq]
  | succ q ih =>
    rw [wallisWq, Finset.prod_range_succ, ← wallisWq, ih, Finset.prod_range_succ,
      Nat.factorial_succ]
    have hq : (Nat.factorial q : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Wallis' recursion `W(q+1) = (2q+3)/(2q+2) · W(q)`. -/
theorem wallisWq_rec (q : ℕ) :
    wallisWq (q + 1) = (2 * (q : ℝ) + 3) / (2 * q + 2) * wallisWq q := by
  rw [wallisWq, Finset.prod_range_succ, ← wallisWq]; ring

theorem wallisWq_pos (q : ℕ) : 0 < wallisWq q :=
  Finset.prod_pos fun j _ => by positivity

theorem wallisWq_one : wallisWq 1 = 3 / 2 := by norm_num [wallisWq]

theorem wallisWq_two : wallisWq 2 = 3 / 2 * (5 / 4) := by
  norm_num [wallisWq, Finset.prod_range_succ]

theorem wallisWq_three : wallisWq 3 = 3 / 2 * (5 / 4) * (7 / 6) := by
  norm_num [wallisWq, Finset.prod_range_succ]

/-- The convexity remark ("`log ∘ (1/W)` is convex"): for four successive values
`aᵢ = W(q + i − 1)` we have `a₂/a₁ > a₃/a₂ > a₄/a₃`. -/
theorem wallisWq_logconvex (q : ℕ) :
    wallisWq (q + 2) / wallisWq (q + 1) < wallisWq (q + 1) / wallisWq q ∧
      wallisWq (q + 3) / wallisWq (q + 2) < wallisWq (q + 2) / wallisWq (q + 1) := by
  have h0 := wallisWq_pos q
  have h1 := wallisWq_pos (q + 1)
  have h2 := wallisWq_pos (q + 2)
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have e0 : wallisWq (q + 1) / wallisWq q = (2 * (q : ℝ) + 3) / (2 * q + 2) := by
    rw [wallisWq_rec]; field_simp
  have e1 : wallisWq (q + 2) / wallisWq (q + 1) = (2 * (q : ℝ) + 5) / (2 * q + 4) := by
    rw [show q + 2 = (q + 1) + 1 from rfl, wallisWq_rec]; push_cast; field_simp; ring
  have e2 : wallisWq (q + 3) / wallisWq (q + 2) = (2 * (q : ℝ) + 7) / (2 * q + 6) := by
    rw [show q + 3 = (q + 2) + 1 from rfl, wallisWq_rec]; push_cast; field_simp; ring
  rw [e0, e1, e2]
  constructor
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The step Wallis takes from the convexity of the ratios: if `a₂/a₁ > a₃/a₂ > a₄/a₃`
(all `aᵢ > 0`), then `√(a₃/a₁) > a₃/a₂ > √(a₄/a₂)`. -/
theorem ratio_sqrt_of_ratio_decreasing {a₁ a₂ a₃ a₄ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂)
    (h3 : 0 < a₃) (h4 : 0 < a₄) (hA : a₃ / a₂ < a₂ / a₁) (hB : a₄ / a₃ < a₃ / a₂) :
    a₃ / a₂ < √(a₃ / a₁) ∧ √(a₄ / a₂) < a₃ / a₂ := by
  rw [div_lt_div_iff₀ h2 h1] at hA
  rw [div_lt_div_iff₀ h3 h2] at hB
  constructor
  · rw [show a₃ / a₂ = √((a₃ / a₂) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_pow, div_lt_div_iff₀ (by positivity) h1]
    nlinarith
  · rw [show a₃ / a₂ = √((a₃ / a₂) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [div_pow, div_lt_div_iff₀ h2 (by positivity)]
    nlinarith

/-! ## Appendix, Problem 11(c) (new): the mud puddle and the boards

Spivak's hint is Problem 11(b) (`Chapter19.Appendix.problem11_b`): projecting the disc
vertically onto the sphere of the same radius sitting on it, a board of width `w` covers a
*zone* of the sphere of area `2πrw`, **whatever the direction of the board**.  Boards
covering the disc therefore give zones covering the sphere, so

`4πr² = area of the sphere ≤ ∑ 2πr wᵢ`,  i.e.  `∑ wᵢ ≥ 2r`, the diameter.

Boards that "just" cover the puddle have `∑ wᵢ = 2r` exactly; then the zones must cover the
sphere with *no overlap of positive area* (`problem11_c_no_overlap`).  The parallel
configuration of Figure 20(a) does exactly that; a non-parallel configuration cannot,
since two zones about different axes that both meet the sphere overlap. -/

/-- The zone of the sphere of radius `r` cut out by a board of width `d − c` has area
`2πr(d − c)`, whatever the direction of the board (Problem 11(b)). -/
theorem zone_area {r c d : ℝ} (hr : 0 < r) (hc : -r ≤ c) (hcd : c < d) (hd : d ≤ r) :
    2 * π * integral (fun x => Appendix.sphereF r x * √(1 + Appendix.sphereF' r x ^ 2)) c d
      = 2 * π * r * (d - c) :=
  Appendix.problem11_b hr hc hcd hd

/-- **Appendix Problem 11(c)**, the width estimate: if the zones of `n` boards of widths
`wᵢ` cover the sphere of radius `r`, then `∑ wᵢ ≥ 2r` — the boards' total width is at least
the diameter of the puddle. -/
theorem problem11_c_width {r : ℝ} (hr : 0 < r) {n : ℕ} (w : Fin n → ℝ)
    (hcover : 4 * π * r ^ 2 ≤ ∑ i, 2 * π * r * w i) : 2 * r ≤ ∑ i, w i := by
  have hπ : 0 < π := pi_pos
  have h : ∑ i, 2 * π * r * w i = 2 * π * r * ∑ i, w i := by rw [Finset.mul_sum]
  rw [h] at hcover
  have h2 : 0 < 2 * π * r := by positivity
  nlinarith [hcover]

/-- The parallel configuration of Figure 20(a): `n` boards of width `2r/n` have total width
exactly the diameter, and the total area of their zones is exactly that of the sphere — so
they "just" cover the puddle. -/
theorem problem11_c_parallel {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    ∑ _i : Fin n, (2 * r / n) = 2 * r ∧
      ∑ _i : Fin n, 2 * π * r * (2 * r / n) = 4 * π * r ^ 2 := by
  have hn0 : ((n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring

/-- **Appendix Problem 11(c)**, the rigidity: if the boards *just* cover the puddle, so that
the total area of their zones is exactly the area of the sphere, then no two zones overlap
in a set of positive area.  (In a non-parallel arrangement two of the zones are bands about
different axes, which do overlap; so the same boards cannot cover.) -/
theorem problem11_c_no_overlap {α : Type*} [MeasurableSpace α] (μ : Measure α) {n : ℕ}
    (Z : Fin n → Set α) (hZ : ∀ i, MeasurableSet (Z i)) (S : Set α)
    (hcov : S ⊆ ⋃ i, Z i) (hsum : ∑ i, μ (Z i) = μ S) (hfin : μ S ≠ ⊤)
    {i j : Fin n} (hij : i ≠ j) : μ (Z i ∩ Z j) = 0 := by
  classical
  obtain ⟨Z', hZ'i, hZ'j, hZ'k⟩ : ∃ Z' : Fin n → Set α,
      Z' i = Z i ∪ Z j ∧ Z' j = ∅ ∧ ∀ k, k ≠ i → k ≠ j → Z' k = Z k := by
    refine ⟨Function.update (Function.update Z i (Z i ∪ Z j)) j ∅, ?_, ?_, fun k hki hkj => ?_⟩
    · rw [Function.update_of_ne hij, Function.update_self]
    · rw [Function.update_self]
    · rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hunion : (⋃ k, Z k) ⊆ ⋃ k, Z' k := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    by_cases hki : k = i
    · exact Set.mem_iUnion.mpr ⟨i, by rw [hZ'i]; exact Or.inl (hki ▸ hk)⟩
    by_cases hkj : k = j
    · exact Set.mem_iUnion.mpr ⟨i, by rw [hZ'i]; exact Or.inr (hkj ▸ hk)⟩
    · exact Set.mem_iUnion.mpr ⟨k, by rw [hZ'k k hki hkj]; exact hk⟩
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, μ (Z k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, μ (Z' k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hZ'k k (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1 (Finset.mem_erase.mp hk).1]
  have e : μ (Z i ∪ Z j) + μ (Z i ∩ Z j) = μ (Z i) + μ (Z j) :=
    measure_union_add_inter _ (hZ j)
  have hsplit : ∑ k, μ (Z k) = ∑ k, μ (Z' k) + μ (Z i ∩ Z j) := by
    rw [← Finset.add_sum_erase _ (fun k => μ (Z k)) hi,
      ← Finset.add_sum_erase _ (fun k => μ (Z k)) hj,
      ← Finset.add_sum_erase _ (fun k => μ (Z' k)) hi,
      ← Finset.add_sum_erase _ (fun k => μ (Z' k)) hj,
      hZ'i, hZ'j, measure_empty, zero_add, hrest, ← add_assoc, ← e]
    abel
  have hle : μ S ≤ ∑ k, μ (Z' k) :=
    le_trans (measure_mono (hcov.trans hunion)) (measure_iUnion_fintype_le _ _)
  have hkey : μ S + μ (Z i ∩ Z j) ≤ μ S + 0 := by
    rw [add_zero]
    calc μ S + μ (Z i ∩ Z j) ≤ ∑ k, μ (Z' k) + μ (Z i ∩ Z j) := by gcongr
      _ = ∑ k, μ (Z k) := hsplit.symm
      _ = μ S := hsum
  exact le_antisymm (ENNReal.le_of_add_le_add_left hfin hkey) zero_le

end Chapter19
end Fourth
end Spivak
