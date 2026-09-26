/-
# Spivak, *Calculus*, Chapter 11: the remaining problems

Completes the Chapter 11 problem set begun in `Chapter11Problems.lean`:

* Problems 2, 3 (graph sketching: derivatives, all local extrema on the natural
  domain, monotonicity intervals, asymptotes, symmetry, convexity);
* Problem 4(b) (the median minimizes `∑ |x − aᵢ|`), Problem 5 (local extrema of five
  pathological functions);
* the geometric optimization Problems 12, 15, 16, 17, 18 (Figure 27 of Problem 16 is
  not available, so both natural readings are formalized);
* Problem 19 (first-derivative test; Figure 30 is not reproduced), Problems 20–22,
  23(b), 24 (polynomial and rational graphs, counting critical points and extrema),
  Problem 26, 31(c), 38(b), 39(b), the interpolation error formula (43);
* l'Hôpital variants 51(b)–(d) and 53; 55(b) (via Darboux); 57(b);
* Problem 64 (`αx + x² sin(1/x)` for `α ≥ 1`), 65(b, f), 66, 67 (local strict maxima).

Auxiliary lemmas carry prefixes (`pE_`, `pB_`, `pC_`, `pM_`, `p64_`, `pD1_`) from the
sections they were written for.

**Corrections to Spivak:** Problem 57(b) needs `n ≥ 3` (for `n = 1` the equation holds
for all `x`; see `problem57_b_n_eq_one`); Problem 43 needs distinct interpolation nodes
and `a < b`.
-/
import SpivakCalculus.Chapter11Appendix
import SpivakCalculus.Chapter06Problems
import SpivakCalculus.Chapter05Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11

section Problem2

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 2: tools -/

/-- An open set contains an open interval around each of its points. -/
theorem pD1_nhds {A : Set ℝ} (hA : IsOpen A) {x : ℝ} (hx : x ∈ A) :
    ∃ ε > 0, Ioo (x - ε) (x + ε) ⊆ A := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hA x hx
  exact ⟨ε, hε, by rwa [← Real.ball_eq_Ioo]⟩

/-- At a local maximum point interior to the domain, the derivative is `0`
(Theorem 1 applied on a small interval). -/
theorem pD1_localMax_deriv {f : ℝ → ℝ} {A : Set ℝ} {x d : ℝ} (hA : IsOpen A) (hx : x ∈ A)
    (h : IsLocalMaxPoint f A x) (hd : HasDerivAt f d x) : d = 0 := by
  obtain ⟨ε, hε, hsub⟩ := pD1_nhds hA hx
  obtain ⟨δ, hδ, -, hmax⟩ := h
  have h1 := min_le_left ε δ
  have h2 := min_le_right ε δ
  have hη : 0 < min ε δ := lt_min hε hδ
  exact theorem1_max (a := x - min ε δ) (b := x + min ε δ) ⟨by linarith, by linarith⟩
    (fun y hy => hmax y ⟨hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hy.1], by linarith [hy.2]⟩)
    (Bridge.of_hasDerivAt hd)

/-- At a local minimum point interior to the domain, the derivative is `0`. -/
theorem pD1_localMin_deriv {f : ℝ → ℝ} {A : Set ℝ} {x d : ℝ} (hA : IsOpen A) (hx : x ∈ A)
    (h : IsLocalMinPoint f A x) (hd : HasDerivAt f d x) : d = 0 := by
  obtain ⟨ε, hε, hsub⟩ := pD1_nhds hA hx
  obtain ⟨δ, hδ, -, hmin⟩ := h
  have h1 := min_le_left ε δ
  have h2 := min_le_right ε δ
  have hη : 0 < min ε δ := lt_min hε hδ
  exact theorem1_min (a := x - min ε δ) (b := x + min ε δ) ⟨by linarith, by linarith⟩
    (fun y hy => hmin y ⟨hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hy.1], by linarith [hy.2]⟩)
    (Bridge.of_hasDerivAt hd)

/-- A nonzero derivative at an interior point rules out a local maximum. -/
theorem pD1_not_max_of_deriv {f : ℝ → ℝ} {A : Set ℝ} {x d : ℝ} (hA : IsOpen A) (hx : x ∈ A)
    (hd : HasDerivAt f d x) (hne : d ≠ 0) : ¬ IsLocalMaxPoint f A x :=
  fun h => hne (pD1_localMax_deriv hA hx h hd)

/-- A nonzero derivative at an interior point rules out a local minimum. -/
theorem pD1_not_min_of_deriv {f : ℝ → ℝ} {A : Set ℝ} {x d : ℝ} (hA : IsOpen A) (hx : x ∈ A)
    (hd : HasDerivAt f d x) (hne : d ≠ 0) : ¬ IsLocalMinPoint f A x :=
  fun h => hne (pD1_localMin_deriv hA hx h hd)

/-- If arbitrarily close to `x` there are larger values, `x` is not a local maximum point. -/
theorem pD1_not_max_of_near {f : ℝ → ℝ} {A : Set ℝ} {x : ℝ}
    (h : ∀ δ > 0, ∃ y ∈ A, |y - x| < δ ∧ f x < f y) : ¬ IsLocalMaxPoint f A x := by
  rintro ⟨δ, hδ, -, hmax⟩
  obtain ⟨y, hyA, hyd, hy⟩ := h δ hδ
  rw [abs_lt] at hyd
  have := hmax y ⟨hyA, by linarith, by linarith⟩
  linarith

/-- If arbitrarily close to `x` there are smaller values, `x` is not a local minimum point. -/
theorem pD1_not_min_of_near {f : ℝ → ℝ} {A : Set ℝ} {x : ℝ}
    (h : ∀ δ > 0, ∃ y ∈ A, |y - x| < δ ∧ f y < f x) : ¬ IsLocalMinPoint f A x := by
  rintro ⟨δ, hδ, -, hmin⟩
  obtain ⟨y, hyA, hyd, hy⟩ := h δ hδ
  rw [abs_lt] at hyd
  have := hmin y ⟨hyA, by linarith, by linarith⟩
  linarith

/-- A maximum on an interval around `x` makes `x` a local maximum point. -/
theorem pD1_localMax_of {f : ℝ → ℝ} {A : Set ℝ} {x δ : ℝ} (hx : x ∈ A) (hδ : 0 < δ)
    (h : ∀ y ∈ Ioo (x - δ) (x + δ), f y ≤ f x) : IsLocalMaxPoint f A x :=
  ⟨δ, hδ, ⟨hx, by linarith, by linarith⟩, fun y hy => h y hy.2⟩

/-- A minimum on an interval around `x` makes `x` a local minimum point. -/
theorem pD1_localMin_of {f : ℝ → ℝ} {A : Set ℝ} {x δ : ℝ} (hx : x ∈ A) (hδ : 0 < δ)
    (h : ∀ y ∈ Ioo (x - δ) (x + δ), f x ≤ f y) : IsLocalMinPoint f A x :=
  ⟨δ, hδ, ⟨hx, by linarith, by linarith⟩, fun y hy => h y hy.2⟩

/-- Positive derivative on the interior of an interval ⇒ strictly increasing. -/
theorem pD1_mono {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ interior D, 0 < f' x) :
    StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact hpos x hx)

/-- Negative derivative on the interior of an interval ⇒ strictly decreasing. -/
theorem pD1_anti {f f' : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hf : ∀ x ∈ D, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ interior D, f' x < 0) :
    StrictAntiOn f D :=
  strictAntiOn_of_deriv_neg hD (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by rw [(hf x (interior_subset hx)).deriv]; exact hneg x hx)

/-- Gluing: increasing on `[a, b]` and on `[b, ∞)` gives increasing on `[a, ∞)`. -/
theorem pD1_glue {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h1 : StrictMonoOn f (Icc a b))
    (h2 : StrictMonoOn f (Ici b)) : StrictMonoOn f (Ici a) := by
  intro u hu v hv huv
  have hu' : a ≤ u := hu
  rcases le_or_gt v b with hvb | hvb
  · exact h1 ⟨hu', by linarith⟩ ⟨by linarith, hvb⟩ huv
  · rcases le_or_gt b u with hbu | hbu
    · exact h2 (show b ≤ u from hbu) (show b ≤ v from hvb.le) huv
    · exact (h1 ⟨hu', hbu.le⟩ ⟨hab, le_refl b⟩ hbu).trans
        (h2 (show b ≤ b from le_refl b) (show b ≤ v from hvb.le) hvb)

/-- `d² > 0` when `d ≠ 0`. -/
theorem pD1_sq_pos {d : ℝ} (h : d ≠ 0) : 0 < d ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))

/-- The polynomial `x⁵ + x + 1` has exactly one real root `α ∈ (−1, 0)`, and it is
negative to the left of `α`, positive to the right. -/
theorem pD1_root5 : ∃ α : ℝ, -1 < α ∧ α < 0 ∧ ∀ x : ℝ, (x ^ 5 + x + 1 < 0 ↔ x < α) ∧
    (x ^ 5 + x + 1 = 0 ↔ x = α) ∧ (0 < x ^ 5 + x + 1 ↔ α < x) := by
  have hmono : StrictMono (fun x : ℝ => x ^ 5 + x + 1) := fun u v huv => by
    have := Odd.strictMono_pow (R := ℝ) (show Odd 5 by decide) huv
    show u ^ 5 + u + 1 < v ^ 5 + v + 1
    linarith
  obtain ⟨α, ⟨h1, h2⟩, hα⟩ := intermediate_value_Ioo (show (-1:ℝ) ≤ 0 by norm_num)
    (f := fun x : ℝ => x ^ 5 + x + 1) (by fun_prop : Continuous _).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨by norm_num, by norm_num⟩)
  have hα' : α ^ 5 + α + 1 = 0 := hα
  refine ⟨α, h1, h2, fun x => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · exact hmono.lt_iff_lt.mp (show x ^ 5 + x + 1 < α ^ 5 + α + 1 by linarith)
  · have := hmono h
    simp only at this
    linarith
  · exact hmono.injective (show x ^ 5 + x + 1 = α ^ 5 + α + 1 by linarith)
  · rw [h]; exact hα'
  · exact hmono.lt_iff_lt.mp (show α ^ 5 + α + 1 < x ^ 5 + x + 1 by linarith)
  · have := hmono h
    simp only at this
    linarith

/-! ### Derivatives of the six functions -/

theorem pD1_d_i (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (3 * x ^ 2 - 2 * x - 8) x := by
  have := (((hasDerivAt_pow 3 x).sub (hasDerivAt_pow 2 x)).sub
    ((hasDerivAt_id' x).const_mul 8)).add_const 1
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_d_ii (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 5 + x + 1) (5 * x ^ 4 + 1) x := by
  have := ((hasDerivAt_pow 5 x).add (hasDerivAt_id' x)).add_const 1
  exact this.congr_deriv (by norm_num)

theorem pD1_d_iii (x : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2)
      (12 * x ^ 3 - 24 * x ^ 2 + 12 * x) x := by
  have := (((hasDerivAt_pow 4 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 8)).add
    ((hasDerivAt_pow 2 x).const_mul 6)
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_d_iv {x : ℝ} (hx : x ^ 5 + x + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (-(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2) x := by
  have := (hasDerivAt_const x (1:ℝ)).div (pD1_d_ii x) hx
  exact this.congr_deriv (by ring)

theorem pD1_d_v (x : ℝ) :
    HasDerivAt (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) ((1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2) x := by
  have := ((hasDerivAt_id' x).add_const 1).div ((hasDerivAt_pow 2 x).add_const 1)
    (by positivity)
  exact this.congr_deriv (by norm_num <;> ring)

theorem pD1_d_vi {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => x / (x ^ 2 - 1)) (-(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2) x := by
  have := (hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).sub_const 1) hx
  exact this.congr_deriv (by norm_num <;> ring)


/-! ## Problem 2: local maxima and minima of the functions of Problem 1

Each function is considered on its natural domain `A` (all of `ℝ`, or the set
where the denominator is nonzero); the monotonicity intervals are what the sketch
of the graph shows. -/

/-- (i) `x³ − x² − 8x + 1`: the only local maximum point is `−4/3`, the only local
minimum point is `2`. -/
theorem problem2_i :
    (∀ x, IsLocalMaxPoint (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) univ x ↔ x = -4 / 3) ∧
      (∀ x, IsLocalMinPoint (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) univ x ↔ x = 2) := by
  -- `203/27 − f(y) = (y + 4/3)²(11/3 − y)` and `f(y) + 11 = (y − 2)²(y + 3)`
  have hcrit : ∀ x : ℝ, 3 * x ^ 2 - 2 * x - 8 = 0 → x = -4 / 3 ∨ x = 2 := fun x h => by
    have : (3 * x + 4) * (x - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  -- `2` is not a local maximum, `−4/3` is not a local minimum
  have hn2 : ¬ IsLocalMaxPoint (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) univ 2 :=
    pD1_not_max_of_near fun δ hδ => ⟨2 + δ / 2, mem_univ _,
      by rw [show 2 + δ / 2 - 2 = δ / 2 by ring, abs_of_pos (by linarith)]; linarith, by
      have := mul_pos (pow_pos (half_pos hδ) 2) (show (0:ℝ) < 5 + δ / 2 by linarith)
      show (2:ℝ) ^ 3 - 2 ^ 2 - 8 * 2 + 1 < (2 + δ / 2) ^ 3 - (2 + δ / 2) ^ 2 - 8 * (2 + δ / 2) + 1
      nlinarith⟩
  have hn43 : ¬ IsLocalMinPoint (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) univ (-4 / 3) :=
    pD1_not_min_of_near fun δ hδ => ⟨-4 / 3 - δ / 2, mem_univ _,
      by rw [show -4 / 3 - δ / 2 - -4 / 3 = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
         linarith, by
      have := mul_pos (pow_pos (half_pos hδ) 2) (show (0:ℝ) < 5 + δ / 2 by linarith)
      show (-4 / 3 - δ / 2) ^ 3 - (-4 / 3 - δ / 2) ^ 2 - 8 * (-4 / 3 - δ / 2) + 1 <
        (-4 / 3 : ℝ) ^ 3 - (-4 / 3) ^ 2 - 8 * (-4 / 3) + 1
      nlinarith⟩
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases hcrit x (pD1_localMax_deriv isOpen_univ (mem_univ x) h (pD1_d_i x)) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ h) hn2
  · subst h
    refine pD1_localMax_of (mem_univ _) one_pos fun y hy => ?_
    have := mul_nonneg (sq_nonneg (y + 4 / 3)) (show (0:ℝ) ≤ 11 / 3 - y by linarith [hy.2])
    show y ^ 3 - y ^ 2 - 8 * y + 1 ≤ (-4 / 3 : ℝ) ^ 3 - (-4 / 3) ^ 2 - 8 * (-4 / 3) + 1
    nlinarith
  · rcases hcrit x (pD1_localMin_deriv isOpen_univ (mem_univ x) h (pD1_d_i x)) with h1 | h1
    · exact absurd (h1 ▸ h) hn43
    · exact h1
  · subst h
    refine pD1_localMin_of (mem_univ _) one_pos fun y hy => ?_
    have := mul_nonneg (sq_nonneg (y - 2)) (show (0:ℝ) ≤ y + 3 by linarith [hy.1])
    show (2:ℝ) ^ 3 - 2 ^ 2 - 8 * 2 + 1 ≤ y ^ 3 - y ^ 2 - 8 * y + 1
    nlinarith

/-- (i), the sketch: `x³ − x² − 8x + 1` increases on `(−∞, −4/3]`, decreases on
`[−4/3, 2]`, and increases on `[2, ∞)`. -/
theorem problem2_i_mono :
    StrictMonoOn (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Iic (-4 / 3)) ∧
      StrictAntiOn (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Icc (-4 / 3) 2) ∧
      StrictMonoOn (fun x : ℝ => x ^ 3 - x ^ 2 - 8 * x + 1) (Ici 2) := by
  have hf : (3:ℝ) * 0 = 0 := by norm_num
  refine ⟨pD1_mono (convex_Iic _) (fun x _ => pD1_d_i x) fun x hx => ?_,
    pD1_anti (convex_Icc _ _) (fun x _ => pD1_d_i x) fun x hx => ?_,
    pD1_mono (convex_Ici _) (fun x _ => pD1_d_i x) fun x hx => ?_⟩
  · simp only [interior_Iic, mem_Iio] at hx
    nlinarith
  · simp only [interior_Icc, mem_Ioo] at hx
    nlinarith [mul_pos (show (0:ℝ) < 3 * x + 4 by linarith) (show (0:ℝ) < 2 - x by linarith)]
  · simp only [interior_Ici, mem_Ioi] at hx
    nlinarith

/-- (ii) `x⁵ + x + 1` has no local maximum or minimum points (its derivative
`5x⁴ + 1` never vanishes). -/
theorem problem2_ii :
    ∀ x, ¬ IsLocalMaxPoint (fun x : ℝ => x ^ 5 + x + 1) univ x ∧
      ¬ IsLocalMinPoint (fun x : ℝ => x ^ 5 + x + 1) univ x := by
  intro x
  have hne : (5 * x ^ 4 + 1 : ℝ) ≠ 0 := by positivity
  exact ⟨pD1_not_max_of_deriv isOpen_univ (mem_univ x) (pD1_d_ii x) hne,
    pD1_not_min_of_deriv isOpen_univ (mem_univ x) (pD1_d_ii x) hne⟩

/-- (ii), the sketch: `x⁵ + x + 1` is increasing on all of `ℝ`. -/
theorem problem2_ii_mono : StrictMono (fun x : ℝ => x ^ 5 + x + 1) := by
  have := pD1_mono convex_univ (fun x _ => pD1_d_ii x) (fun x _ => by positivity)
  exact strictMonoOn_univ.mp this

/-- (iii) `3x⁴ − 8x³ + 6x²`: no local maximum points; the only local minimum point is
`0`.  (The critical point `1` is not a local extremum.) -/
theorem problem2_iii :
    (∀ x, ¬ IsLocalMaxPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) univ x) ∧
      (∀ x, IsLocalMinPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) univ x ↔ x = 0) ∧
      IsCriticalPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) 1 := by
  have hcrit : ∀ x : ℝ, 12 * x ^ 3 - 24 * x ^ 2 + 12 * x = 0 → x = 0 ∨ x = 1 := fun x h => by
    have : x * (x - 1) ^ 2 = 0 := by linear_combination h / 12
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact h1
    · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1; linarith
  -- `f(y) − 1 = (y − 1)³(3y + 1)` and `f(y) = y²(3y² − 8y + 6)`
  have hpos : ∀ y : ℝ, y ≠ 0 → 0 < 3 * y ^ 4 - 8 * y ^ 3 + 6 * y ^ 2 := fun y hy => by
    have hq : 0 < 3 * y ^ 2 - 8 * y + 6 := by nlinarith [sq_nonneg (y - 4 / 3)]
    nlinarith [mul_pos (pD1_sq_pos hy) hq]
  have hdist : ∀ δ : ℝ, 0 < δ → |min (δ / 2) 1| < δ := fun δ hδ => by
    rw [abs_of_pos (lt_min (half_pos hδ) one_pos)]
    linarith [min_le_left (δ / 2) 1]
  have hn0 : ¬ IsLocalMaxPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) univ 0 :=
    pD1_not_max_of_near fun δ hδ => ⟨δ / 2, mem_univ _,
      by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith, by
      have := hpos (δ / 2) (by positivity)
      show 3 * (0:ℝ) ^ 4 - 8 * 0 ^ 3 + 6 * 0 ^ 2 < _
      simpa using this⟩
  have hn1 : ¬ IsLocalMaxPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) univ 1 :=
    pD1_not_max_of_near fun δ hδ => ⟨1 + δ / 2, mem_univ _,
      by rw [show 1 + δ / 2 - 1 = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith, by
      have := mul_pos (pow_pos (half_pos hδ) 3) (show (0:ℝ) < 3 * (1 + δ / 2) + 1 by linarith)
      show 3 * (1:ℝ) ^ 4 - 8 * 1 ^ 3 + 6 * 1 ^ 2 <
        3 * (1 + δ / 2) ^ 4 - 8 * (1 + δ / 2) ^ 3 + 6 * (1 + δ / 2) ^ 2
      nlinarith⟩
  have hm1 : ¬ IsLocalMinPoint (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) univ 1 :=
    pD1_not_min_of_near fun δ hδ => ⟨1 - min (δ / 2) 1, mem_univ _,
      by rw [show 1 - min (δ / 2) 1 - 1 = -min (δ / 2) 1 by ring, abs_neg]; exact hdist δ hδ, by
      have ht : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
      have ht1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
      have := mul_pos (pow_pos ht 3) (show (0:ℝ) < 3 * (1 - min (δ / 2) 1) + 1 by linarith)
      show 3 * (1 - min (δ / 2) 1) ^ 4 - 8 * (1 - min (δ / 2) 1) ^ 3 + 6 * (1 - min (δ / 2) 1) ^ 2
        < 3 * (1:ℝ) ^ 4 - 8 * 1 ^ 3 + 6 * 1 ^ 2
      nlinarith⟩
  refine ⟨fun x h => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩, Bridge.of_hasDerivAt ?_⟩
  · rcases hcrit x (pD1_localMax_deriv isOpen_univ (mem_univ x) h (pD1_d_iii x)) with h1 | h1
    · exact hn0 (h1 ▸ h)
    · exact hn1 (h1 ▸ h)
  · rcases hcrit x (pD1_localMin_deriv isOpen_univ (mem_univ x) h (pD1_d_iii x)) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ h) hm1
  · subst h
    refine pD1_localMin_of (mem_univ _) one_pos fun y hy => ?_
    show 3 * (0:ℝ) ^ 4 - 8 * 0 ^ 3 + 6 * 0 ^ 2 ≤ 3 * y ^ 4 - 8 * y ^ 3 + 6 * y ^ 2
    rcases eq_or_ne y 0 with hy0 | hy0
    · rw [hy0]
    · have := hpos y hy0; norm_num; linarith
  · exact (pD1_d_iii 1).congr_deriv (by norm_num)

/-- (iii), the sketch: `3x⁴ − 8x³ + 6x²` decreases on `(−∞, 0]` and increases on
`[0, ∞)` (with a horizontal tangent, but no extremum, at `1`). -/
theorem problem2_iii_mono :
    StrictAntiOn (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Iic 0) ∧
      StrictMonoOn (fun x : ℝ => 3 * x ^ 4 - 8 * x ^ 3 + 6 * x ^ 2) (Ici 0) := by
  refine ⟨pD1_anti (convex_Iic _) (fun x _ => pD1_d_iii x) fun x hx => ?_,
    pD1_glue zero_le_one
      (pD1_mono (convex_Icc _ _) (fun x _ => pD1_d_iii x) fun x hx => ?_)
      (pD1_mono (convex_Ici _) (fun x _ => pD1_d_iii x) fun x hx => ?_)⟩
  · simp only [interior_Iic, mem_Iio] at hx
    have := mul_pos (neg_pos.mpr hx) (pD1_sq_pos (show x - 1 ≠ 0 by intro h; linarith))
    nlinarith
  · simp only [interior_Icc, mem_Ioo] at hx
    have := mul_pos hx.1 (pD1_sq_pos (show x - 1 ≠ 0 by intro h; linarith [hx.2]))
    nlinarith
  · simp only [interior_Ici, mem_Ioi] at hx
    have := mul_pos (show (0:ℝ) < x by linarith) (pD1_sq_pos (show x - 1 ≠ 0 by intro h; linarith))
    nlinarith

/-- (iv) `1/(x⁵ + x + 1)` has no local maximum or minimum points on its domain
(the derivative `−(5x⁴ + 1)/(x⁵ + x + 1)²` never vanishes). -/
theorem problem2_iv :
    ∀ x ∈ {x : ℝ | x ^ 5 + x + 1 ≠ 0},
      ¬ IsLocalMaxPoint (fun x : ℝ => 1 / (x ^ 5 + x + 1)) {x | x ^ 5 + x + 1 ≠ 0} x ∧
        ¬ IsLocalMinPoint (fun x : ℝ => 1 / (x ^ 5 + x + 1)) {x | x ^ 5 + x + 1 ≠ 0} x := by
  intro x hx
  have hA : IsOpen {x : ℝ | x ^ 5 + x + 1 ≠ 0} :=
    isOpen_ne_fun (f := fun x : ℝ => x ^ 5 + x + 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have hne : -(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2 ≠ 0 :=
    div_ne_zero (by have : (0:ℝ) < 5 * x ^ 4 + 1 := by positivity
                    linarith) (pow_ne_zero 2 hx)
  exact ⟨pD1_not_max_of_deriv hA hx (pD1_d_iv hx) hne, pD1_not_min_of_deriv hA hx (pD1_d_iv hx) hne⟩

/-- (iv), the sketch: with `α ∈ (−1, 0)` the unique root of `x⁵ + x + 1` (the vertical
asymptote), `1/(x⁵ + x + 1)` is decreasing on `(−∞, α)` and on `(α, ∞)`. -/
theorem problem2_iv_mono :
    ∃ α : ℝ, -1 < α ∧ α < 0 ∧ (∀ x : ℝ, x ^ 5 + x + 1 = 0 ↔ x = α) ∧
      StrictAntiOn (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Iio α) ∧
      StrictAntiOn (fun x : ℝ => 1 / (x ^ 5 + x + 1)) (Ioi α) := by
  obtain ⟨α, h1, h2, hα⟩ := pD1_root5
  have hneg : ∀ x : ℝ, x ^ 5 + x + 1 ≠ 0 → -(5 * x ^ 4 + 1) / (x ^ 5 + x + 1) ^ 2 < 0 :=
    fun x hx => div_neg_of_neg_of_pos
      (by have : (0:ℝ) < 5 * x ^ 4 + 1 := by positivity
          linarith) (pD1_sq_pos hx)
  have hlt : ∀ x ∈ Iio α, x ^ 5 + x + 1 ≠ 0 := fun x hx => ((hα x).1.mpr hx).ne
  have hgt : ∀ x ∈ Ioi α, x ^ 5 + x + 1 ≠ 0 := fun x hx => ((hα x).2.2.mpr hx).ne'
  refine ⟨α, h1, h2, fun x => (hα x).2.1,
    pD1_anti (convex_Iio _) (fun x hx => pD1_d_iv (hlt x hx)) fun x hx => ?_,
    pD1_anti (convex_Ioi _) (fun x hx => pD1_d_iv (hgt x hx)) fun x hx => ?_⟩
  · rw [interior_Iio] at hx; exact hneg x (hlt x hx)
  · rw [interior_Ioi] at hx; exact hneg x (hgt x hx)

/-- The upper and lower bounds behind (v): `(x + 1)/(x² + 1)` takes its largest value
`(1 + √2)/2` only at `−1 + √2`, and its smallest value `(1 − √2)/2` only at `−1 − √2`. -/
theorem pD1_v_bounds :
    (-1 + √2 + 1) / ((-1 + √2) ^ 2 + 1) = (1 + √2) / 2 ∧
      (-1 - √2 + 1) / ((-1 - √2) ^ 2 + 1) = (1 - √2) / 2 ∧
      (∀ y : ℝ, y ≠ -1 + √2 → (y + 1) / (y ^ 2 + 1) < (1 + √2) / 2) ∧
      (∀ y : ℝ, y ≠ -1 - √2 → (1 - √2) / 2 < (y + 1) / (y ^ 2 + 1)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [div_eq_div_iff (by nlinarith) (by norm_num)]
    linear_combination (1 - √2) * hs
  · rw [div_eq_div_iff (by nlinarith) (by norm_num)]
    linear_combination (1 + √2) * hs
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have e : (1 + √2) * (y ^ 2 + 1) - (y + 1) * 2 = (1 + √2) * (y - (-1 + √2)) ^ 2 := by
      linear_combination (-√2 + 1 + 2 * y) * hs
    have := mul_pos (show (0:ℝ) < 1 + √2 by linarith) (pD1_sq_pos (sub_ne_zero.mpr hy))
    linarith
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have e : (y + 1) * 2 - (1 - √2) * (y ^ 2 + 1) = (√2 - 1) * (y - (-1 - √2)) ^ 2 := by
      linear_combination (-(2 * y + 1 + √2)) * hs
    have := mul_pos (show (0:ℝ) < √2 - 1 by linarith) (pD1_sq_pos (sub_ne_zero.mpr hy))
    linarith

/-- (v) `(x + 1)/(x² + 1)`: the only local maximum point is `−1 + √2`, the only local
minimum point is `−1 − √2`. -/
theorem problem2_v :
    (∀ x, IsLocalMaxPoint (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) univ x ↔ x = -1 + √2) ∧
      (∀ x, IsLocalMinPoint (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) univ x ↔ x = -1 - √2) := by
  obtain ⟨hM, hm, hup, hlow⟩ := pD1_v_bounds
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hcrit : ∀ x : ℝ, (1 - 2 * x - x ^ 2) / (x ^ 2 + 1) ^ 2 = 0 →
      x = -1 + √2 ∨ x = -1 - √2 := fun x h => by
    rcases div_eq_zero_iff.mp h with h | h
    · have : (x - (-1 + √2)) * (x - (-1 - √2)) = 0 := by linear_combination -h - hs
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    · exfalso; have : (0:ℝ) < (x ^ 2 + 1) ^ 2 := by positivity
      linarith
  have hnear : ∀ c δ : ℝ, 0 < δ → c + δ / 2 ≠ c ∧ |c + δ / 2 - c| < δ := fun c δ hδ =>
    ⟨by intro h; linarith, by rw [show c + δ / 2 - c = δ / 2 by ring, abs_of_pos (half_pos hδ)]
                              linarith⟩
  have hnm : ¬ IsLocalMaxPoint (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) univ (-1 - √2) :=
    pD1_not_max_of_near fun δ hδ => ⟨-1 - √2 + δ / 2, mem_univ _, (hnear _ δ hδ).2, by
      rw [hm]; exact hlow _ (hnear _ δ hδ).1⟩
  have hnM : ¬ IsLocalMinPoint (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) univ (-1 + √2) :=
    pD1_not_min_of_near fun δ hδ => ⟨-1 + √2 + δ / 2, mem_univ _, (hnear _ δ hδ).2, by
      rw [hM]; exact hup _ (hnear _ δ hδ).1⟩
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases hcrit x (pD1_localMax_deriv isOpen_univ (mem_univ x) h (pD1_d_v x)) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ h) hnm
  · subst h
    refine pD1_localMax_of (mem_univ _) one_pos fun y hy => ?_
    rw [hM]
    rcases eq_or_ne y (-1 + √2) with hy | hy
    · rw [hy, hM]
    · exact (hup y hy).le
  · rcases hcrit x (pD1_localMin_deriv isOpen_univ (mem_univ x) h (pD1_d_v x)) with h1 | h1
    · exact absurd (h1 ▸ h) hnM
    · exact h1
  · subst h
    refine pD1_localMin_of (mem_univ _) one_pos fun y hy => ?_
    rw [hm]
    rcases eq_or_ne y (-1 - √2) with hy | hy
    · rw [hy, hm]
    · exact (hlow y hy).le

/-- (v), the sketch: `(x + 1)/(x² + 1)` decreases on `(−∞, −1 − √2]`, increases on
`[−1 − √2, −1 + √2]`, and decreases on `[−1 + √2, ∞)`. -/
theorem problem2_v_mono :
    StrictAntiOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Iic (-1 - √2)) ∧
      StrictMonoOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Icc (-1 - √2) (-1 + √2)) ∧
      StrictAntiOn (fun x : ℝ => (x + 1) / (x ^ 2 + 1)) (Ici (-1 + √2)) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  -- `1 − 2x − x² = (√2 − (x + 1))(√2 + (x + 1))`
  have e : ∀ x : ℝ, 1 - 2 * x - x ^ 2 = (√2 - (x + 1)) * (√2 + (x + 1)) := fun x => by
    linear_combination -hs
  refine ⟨pD1_anti (convex_Iic _) (fun x _ => pD1_d_v x) fun x hx => ?_,
    pD1_mono (convex_Icc _ _) (fun x _ => pD1_d_v x) fun x hx => ?_,
    pD1_anti (convex_Ici _) (fun x _ => pD1_d_v x) fun x hx => ?_⟩
  · simp only [interior_Iic, mem_Iio] at hx
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    rw [e]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · simp only [interior_Icc, mem_Ioo] at hx
    refine div_pos ?_ (by positivity)
    rw [e]; exact mul_pos (by linarith) (by linarith)
  · simp only [interior_Ici, mem_Ioi] at hx
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    rw [e]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- (vi) `x/(x² − 1)` has no local maximum or minimum points on its domain
(the derivative `−(x² + 1)/(x² − 1)²` never vanishes). -/
theorem problem2_vi :
    ∀ x ∈ {x : ℝ | x ^ 2 - 1 ≠ 0},
      ¬ IsLocalMaxPoint (fun x : ℝ => x / (x ^ 2 - 1)) {x | x ^ 2 - 1 ≠ 0} x ∧
        ¬ IsLocalMinPoint (fun x : ℝ => x / (x ^ 2 - 1)) {x | x ^ 2 - 1 ≠ 0} x := by
  intro x hx
  have hA : IsOpen {x : ℝ | x ^ 2 - 1 ≠ 0} :=
    isOpen_ne_fun (f := fun x : ℝ => x ^ 2 - 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have hne : -(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2 ≠ 0 :=
    div_ne_zero (by have : (0:ℝ) < x ^ 2 + 1 := by positivity
                    linarith) (pow_ne_zero 2 hx)
  exact ⟨pD1_not_max_of_deriv hA hx (pD1_d_vi hx) hne, pD1_not_min_of_deriv hA hx (pD1_d_vi hx) hne⟩

/-- (vi), the sketch: `x/(x² − 1)` is decreasing on each of `(−∞, −1)`, `(−1, 1)`,
`(1, ∞)` (the lines `x = ±1` are vertical asymptotes). -/
theorem problem2_vi_mono :
    StrictAntiOn (fun x : ℝ => x / (x ^ 2 - 1)) (Iio (-1)) ∧
      StrictAntiOn (fun x : ℝ => x / (x ^ 2 - 1)) (Ioo (-1) 1) ∧
      StrictAntiOn (fun x : ℝ => x / (x ^ 2 - 1)) (Ioi 1) := by
  have hneg : ∀ x : ℝ, x ^ 2 - 1 ≠ 0 → -(x ^ 2 + 1) / (x ^ 2 - 1) ^ 2 < 0 :=
    fun x hx => div_neg_of_neg_of_pos
      (by have : (0:ℝ) < x ^ 2 + 1 := by positivity
          linarith) (pD1_sq_pos hx)
  have h1 : ∀ x ∈ Iio (-1 : ℝ), x ^ 2 - 1 ≠ 0 := fun x (hx : x < -1) => by nlinarith
  have h2 : ∀ x ∈ Ioo (-1 : ℝ) 1, x ^ 2 - 1 ≠ 0 := fun x hx => by nlinarith [hx.1, hx.2]
  have h3 : ∀ x ∈ Ioi (1 : ℝ), x ^ 2 - 1 ≠ 0 := fun x (hx : 1 < x) => by nlinarith
  refine ⟨pD1_anti (convex_Iio _) (fun x hx => pD1_d_vi (h1 x hx)) fun x hx => ?_,
    pD1_anti (convex_Ioo _ _) (fun x hx => pD1_d_vi (h2 x hx)) fun x hx => ?_,
    pD1_anti (convex_Ioi _) (fun x hx => pD1_d_vi (h3 x hx)) fun x hx => ?_⟩
  · rw [interior_Iio] at hx; exact hneg x (h1 x hx)
  · rw [interior_Ioo] at hx; exact hneg x (h2 x hx)
  · rw [interior_Ioi] at hx; exact hneg x (h3 x hx)

end Problem2

section Problem3

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 3 -/

/-- An open set contains a symmetric open interval about each of its points. -/
theorem pE_nbhd {D : Set ℝ} (hD : IsOpen D) {x : ℝ} (hx : x ∈ D) :
    ∃ r > 0, Ioo (x - r) (x + r) ⊆ D := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hD x hx
  exact ⟨r, hr, by rwa [← Real.ball_eq_Ioo]⟩

/-- A local minimum point of `f` on an open set, where `f` is differentiable,
is a critical point. -/
theorem pE_localMin_crit {f f' : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hd : ∀ x ∈ D, HasDerivAtPoint f x (f' x)) {x : ℝ} (h : IsLocalMinPoint f D x) :
    x ∈ D ∧ f' x = 0 := by
  obtain ⟨δ, hδ, ⟨hxD, _⟩, hmin⟩ := h
  obtain ⟨r, hr, hsub⟩ := pE_nbhd hD hxD
  have he : 0 < min δ r := lt_min hδ hr
  refine ⟨hxD, theorem1_min (a := x - min δ r) (b := x + min δ r) ⟨by linarith, by linarith⟩
    (fun y hy => hmin y ⟨hsub ⟨?_, ?_⟩, ?_, ?_⟩) (hd x hxD)⟩
  · linarith [hy.1, min_le_right δ r]
  · linarith [hy.2, min_le_right δ r]
  · linarith [hy.1, min_le_left δ r]
  · linarith [hy.2, min_le_left δ r]

/-- A local maximum point of `f` on an open set, where `f` is differentiable,
is a critical point. -/
theorem pE_localMax_crit {f f' : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D)
    (hd : ∀ x ∈ D, HasDerivAtPoint f x (f' x)) {x : ℝ} (h : IsLocalMaxPoint f D x) :
    x ∈ D ∧ f' x = 0 := by
  obtain ⟨δ, hδ, ⟨hxD, _⟩, hmax⟩ := h
  obtain ⟨r, hr, hsub⟩ := pE_nbhd hD hxD
  have he : 0 < min δ r := lt_min hδ hr
  refine ⟨hxD, theorem1_max (a := x - min δ r) (b := x + min δ r) ⟨by linarith, by linarith⟩
    (fun y hy => hmax y ⟨hsub ⟨?_, ?_⟩, ?_, ?_⟩) (hd x hxD)⟩
  · linarith [hy.1, min_le_right δ r]
  · linarith [hy.2, min_le_right δ r]
  · linarith [hy.1, min_le_left δ r]
  · linarith [hy.2, min_le_left δ r]

/-- A strict local minimum (with a whole interval inside `A`) is not a local maximum. -/
theorem pE_not_localMax {f : ℝ → ℝ} {A : Set ℝ} {x r : ℝ} (hr : 0 < r)
    (hA : Ioo (x - r) (x + r) ⊆ A) (h : ∀ y ∈ Ioo (x - r) (x + r), y ≠ x → f x < f y) :
    ¬ IsLocalMaxPoint f A x := by
  rintro ⟨δ, hδ, _, hmax⟩
  have he : 0 < min δ r := lt_min hδ hr
  have h1 := min_le_left δ r
  have h2 := min_le_right δ r
  have hy : x + min δ r / 2 ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have := hmax _ ⟨hA hy, by linarith, by linarith⟩
  have := h _ hy (by intro h; linarith)
  linarith

/-- A strict local maximum (with a whole interval inside `A`) is not a local minimum. -/
theorem pE_not_localMin {f : ℝ → ℝ} {A : Set ℝ} {x r : ℝ} (hr : 0 < r)
    (hA : Ioo (x - r) (x + r) ⊆ A) (h : ∀ y ∈ Ioo (x - r) (x + r), y ≠ x → f y < f x) :
    ¬ IsLocalMinPoint f A x := by
  rintro ⟨δ, hδ, _, hmin⟩
  have he : 0 < min δ r := lt_min hδ hr
  have h1 := min_le_left δ r
  have h2 := min_le_right δ r
  have hy : x + min δ r / 2 ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  have := hmin _ ⟨hA hy, by linarith, by linarith⟩
  have := h _ hy (by intro h; linarith)
  linarith

/-- A strict inequality on a punctured interval gives a local minimum. -/
theorem pE_localMin_of {f : ℝ → ℝ} {A : Set ℝ} {x r : ℝ} (hr : 0 < r) (hx : x ∈ A)
    (h : ∀ y ∈ A, y ∈ Ioo (x - r) (x + r) → f x ≤ f y) : IsLocalMinPoint f A x :=
  ⟨r, hr, ⟨hx, by linarith, by linarith⟩, fun y hy => h y hy.1 hy.2⟩

/-- A strict inequality on a punctured interval gives a local maximum. -/
theorem pE_localMax_of {f : ℝ → ℝ} {A : Set ℝ} {x r : ℝ} (hr : 0 < r) (hx : x ∈ A)
    (h : ∀ y ∈ A, y ∈ Ioo (x - r) (x + r) → f y ≤ f x) : IsLocalMaxPoint f A x :=
  ⟨r, hr, ⟨hx, by linarith, by linarith⟩, fun y hy => h y hy.1 hy.2⟩

/-- Positive derivative strictly inside `I` makes `f` increasing on `I` (the
derivative may vanish at the ends: only the points strictly between two points
of `I` matter). -/
theorem pE_mono {f f' : ℝ → ℝ} {I J : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hJ : ∀ a ∈ I, ∀ b ∈ I, Ioo a b ⊆ J)
    (hpos : ∀ x ∈ J, 0 < f' x) : StrictMonoOn f I := by
  intro a ha b hb hab
  obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc hab (fun t ht => hd t (hI.out ha hb ht))
  have := mul_pos (hpos ξ (hJ a ha b hb hξ)) (sub_pos.mpr hab)
  linarith

/-- Negative derivative strictly inside `I` makes `f` decreasing on `I`. -/
theorem pE_anti {f f' : ℝ → ℝ} {I J : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hJ : ∀ a ∈ I, ∀ b ∈ I, Ioo a b ⊆ J)
    (hneg : ∀ x ∈ J, f' x < 0) : StrictAntiOn f I := by
  intro a ha b hb hab
  obtain ⟨ξ, hξ, h⟩ := mvt_of_deriv_Icc hab (fun t ht => hd t (hI.out ha hb ht))
  have := mul_neg_of_neg_of_pos (hneg ξ (hJ a ha b hb hξ)) (sub_pos.mpr hab)
  show f b < f a
  linarith

/-- Convexity from a positive second derivative. -/
theorem pE_convex {f f' f'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hd2 : ∀ x ∈ I, HasDerivAtPoint f' x (f'' x))
    (hpos : ∀ x ∈ I, 0 < f'' x) : Appendix.ConvexOnI f I :=
  Appendix.theorem2 hI hd (Appendix.strictMonoOn_of_deriv_pos hI hd2 hpos)

/-- Concavity from a negative second derivative. -/
theorem pE_concave {f f' f'' : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivAtPoint f x (f' x)) (hd2 : ∀ x ∈ I, HasDerivAtPoint f' x (f'' x))
    (hneg : ∀ x ∈ I, f'' x < 0) : Appendix.ConcaveOnI f I := by
  rw [Appendix.concave_iff_neg_convex]
  exact pE_convex (f' := fun x => -f' x) (f'' := fun x => -f'' x) hI
    (fun x hx => neg_deriv (hd x hx)) (fun x hx => neg_deriv (hd2 x hx))
    (fun x hx => by linarith [hneg x hx])

/-! ### (i) `f(x) = x + 1/x` -/

/-- (i) The derivative: `f'(x) = 1 − 1/x²` for `x ≠ 0`. -/
theorem problem3_i_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => x + 1 / x) x (1 - 1 / x ^ 2) := by
  have h := Chapter10.theorem3 (Chapter10.theorem2 x) (Chapter10.theorem7 (Chapter10.theorem2 x) hx)
  convert h using 1
  ring

/-- (i) The second derivative: `f''(x) = 2/x³` for `x ≠ 0`. -/
theorem problem3_i_deriv2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => 1 - 1 / x ^ 2) x (2 / x ^ 3) := by
  have h := sub_deriv (Chapter10.theorem1 1 x)
    (Chapter10.theorem7 (hasDeriv_sq x) (pow_ne_zero 2 hx))
  convert h using 1
  field_simp
  ring

/-- For `y > 0`, `y + 1/y ≥ 2`, strictly unless `y = 1`. -/
theorem pE_i_pos {y : ℝ} (hy : 0 < y) : 2 ≤ y + 1 / y ∧ (y ≠ 1 → 2 < y + 1 / y) := by
  have he : y + 1 / y - 2 = (y - 1) ^ 2 / y := by field_simp; ring
  refine ⟨by linarith [div_nonneg (sq_nonneg (y - 1)) hy.le], fun h1 => ?_⟩
  have : 0 < (y - 1) ^ 2 / y := div_pos (by positivity [sub_ne_zero.mpr h1]) hy
  linarith

/-- For `y < 0`, `y + 1/y ≤ −2`, strictly unless `y = −1`. -/
theorem pE_i_neg {y : ℝ} (hy : y < 0) : y + 1 / y ≤ -2 ∧ (y ≠ -1 → y + 1 / y < -2) := by
  have hy0 : y ≠ 0 := hy.ne
  have he : y + 1 / y + 2 = (y + 1) ^ 2 / y := by field_simp; ring
  refine ⟨by linarith [div_nonpos_of_nonneg_of_nonpos (sq_nonneg (y + 1)) hy.le], fun h1 => ?_⟩
  have h2 : 0 < (y + 1) ^ 2 := by
    have : y + 1 ≠ 0 := fun h => h1 (by linarith)
    positivity
  have : (y + 1) ^ 2 / y < 0 := div_neg_of_pos_of_neg h2 hy
  linarith

/-- Auxiliary lemma for Problem 3. -/
theorem pE_i_crit {x : ℝ} (hx : x ≠ 0) (h0 : 1 - 1 / x ^ 2 = 0) : x = 1 ∨ x = -1 := by
  have hsq : x ^ 2 = 1 := by field_simp at h0; linarith
  have : (x - 1) * (x + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- `1` is a strict local minimum of `x + 1/x`. -/
theorem pE_i_strict_min : ∀ y ∈ Ioo (1 - 1) (1 + 1 : ℝ), y ≠ 1 → (fun x : ℝ => x + 1 / x) 1 < (fun x : ℝ => x + 1 / x) y := by
  intro y hy h1
  show 1 + 1 / 1 < y + 1 / y
  have := (pE_i_pos (show 0 < y by linarith [hy.1])).2 h1
  have e : (1:ℝ) + 1 / 1 = 2 := by norm_num
  linarith

/-- `−1` is a strict local maximum of `x + 1/x`. -/
theorem pE_i_strict_max : ∀ y ∈ Ioo (-1 - 1) (-1 + 1 : ℝ), y ≠ -1 → (fun x : ℝ => x + 1 / x) y < (fun x : ℝ => x + 1 / x) (-1) := by
  intro y hy h1
  show y + 1 / y < -1 + 1 / -1
  have := (pE_i_neg (show y < 0 by linarith [hy.2])).2 h1
  have e : (-1:ℝ) + 1 / -1 = -2 := by norm_num
  linarith

/-- Auxiliary lemma for Problem 3. -/
theorem pE_i_sub1 : Ioo (1 - 1) (1 + 1 : ℝ) ⊆ {x | x ≠ 0} := fun y hy h => by
  rw [h] at hy; norm_num at hy

/-- Auxiliary lemma for Problem 3. -/
theorem pE_i_sub2 : Ioo (-1 - 1) (-1 + 1 : ℝ) ⊆ {x | x ≠ 0} := fun y hy h => by
  rw [h] at hy; norm_num at hy

/-- (i) The local minimum points of `x + 1/x` (on its domain `x ≠ 0`): only `1`. -/
theorem problem3_i_min (x : ℝ) : IsLocalMinPoint (fun x => x + 1 / x) {x | x ≠ 0} x ↔ x = 1 := by
  constructor
  · intro h
    obtain ⟨hx, h0⟩ := pE_localMin_crit (isOpen_ne_fun continuous_id continuous_const)
      (fun x hx => problem3_i_deriv hx) h
    rcases pE_i_crit hx h0 with h1 | h1
    · exact h1
    · subst h1
      exact absurd h (pE_not_localMin one_pos pE_i_sub2 pE_i_strict_max)
  · rintro rfl
    exact pE_localMin_of (r := 1) one_pos one_ne_zero
      (fun y _ hy => le_of_lt_or_eq ((eq_or_ne y 1).elim (fun h => Or.inr (by rw [h]))
        (fun h => Or.inl (pE_i_strict_min y (by simpa using hy) h))))

/-- (i) The local maximum points of `x + 1/x`: only `−1`. -/
theorem problem3_i_max (x : ℝ) : IsLocalMaxPoint (fun x => x + 1 / x) {x | x ≠ 0} x ↔ x = -1 := by
  constructor
  · intro h
    obtain ⟨hx, h0⟩ := pE_localMax_crit (isOpen_ne_fun continuous_id continuous_const)
      (fun x hx => problem3_i_deriv hx) h
    rcases pE_i_crit hx h0 with h1 | h1
    · subst h1
      exact absurd h (pE_not_localMax one_pos pE_i_sub1 pE_i_strict_min)
    · exact h1
  · rintro rfl
    exact pE_localMax_of (r := 1) one_pos (by norm_num)
      (fun y _ hy => le_of_lt_or_eq ((eq_or_ne y (-1)).elim (fun h => Or.inr (by rw [h]))
        (fun h => Or.inl (pE_i_strict_max y (by simpa using hy) h))))

/-- Auxiliary lemma for Problem 3. -/
theorem pE_i_deriv_eq {x : ℝ} (hx : x ≠ 0) : 1 - 1 / x ^ 2 = (x ^ 2 - 1) / x ^ 2 := by
  field_simp

/-- (i) `x + 1/x` is increasing on `[1, ∞)`. -/
theorem problem3_i_mono_right : StrictMonoOn (fun x : ℝ => x + 1 / x) (Ici 1) :=
  pE_mono (f' := fun x => 1 - 1 / x ^ 2) (J := Ioi 1) ordConnected_Ici
    (fun x hx => problem3_i_deriv (by linarith [mem_Ici.mp hx]))
    (fun a ha b hb t ht => lt_of_le_of_lt ha ht.1)
    (fun x hx => by
      have hx : 1 < x := hx
      rw [pE_i_deriv_eq (by linarith)]
      exact div_pos (by nlinarith) (by positivity))

/-- (i) `x + 1/x` is increasing on `(−∞, −1]`. -/
theorem problem3_i_mono_left : StrictMonoOn (fun x : ℝ => x + 1 / x) (Iic (-1)) :=
  pE_mono (f' := fun x => 1 - 1 / x ^ 2) (J := Iio (-1)) ordConnected_Iic
    (fun x hx => problem3_i_deriv (by linarith [mem_Iic.mp hx]))
    (fun a ha b hb t ht => lt_of_lt_of_le ht.2 hb)
    (fun x hx => by
      have hx : x < -1 := hx
      rw [pE_i_deriv_eq (by linarith)]
      exact div_pos (by nlinarith) (by nlinarith))

/-- (i) `x + 1/x` is decreasing on `(0, 1]`. -/
theorem problem3_i_anti_right : StrictAntiOn (fun x : ℝ => x + 1 / x) (Ioc 0 1) :=
  pE_anti (f' := fun x => 1 - 1 / x ^ 2) (J := Ioo 0 1) ordConnected_Ioc
    (fun x hx => problem3_i_deriv (ne_of_gt hx.1))
    (fun a ha b hb t ht => ⟨lt_trans ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
    (fun x hx => by
      rw [pE_i_deriv_eq (ne_of_gt hx.1)]
      exact div_neg_of_neg_of_pos (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1]))

/-- (i) `x + 1/x` is decreasing on `[−1, 0)`. -/
theorem problem3_i_anti_left : StrictAntiOn (fun x : ℝ => x + 1 / x) (Ico (-1) 0) :=
  pE_anti (f' := fun x => 1 - 1 / x ^ 2) (J := Ioo (-1) 0) ordConnected_Ico
    (fun x hx => problem3_i_deriv (ne_of_lt hx.2))
    (fun a ha b hb t ht => ⟨lt_of_le_of_lt ha.1 ht.1, lt_trans ht.2 hb.2⟩)
    (fun x hx => by
      rw [pE_i_deriv_eq (ne_of_lt hx.2)]
      exact div_neg_of_neg_of_pos (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.2]))

/-- If `u > 1/ε` then `|1/u| < ε`. -/
theorem pE_inv_small {u ε : ℝ} (hε : 0 < ε) (hu : 1 / ε < u) : |1 / u| < ε := by
  have h1 : 0 < 1 / ε := by positivity
  have hu0 : 0 < u := lt_trans h1 hu
  rw [abs_of_pos (show (0:ℝ) < 1 / u by positivity), div_lt_iff₀ hu0]
  rw [div_lt_iff₀ hε] at hu
  linarith

/-- If `0 < u < 1/M` with `M > 0` then `M < 1/u`. -/
theorem pE_inv_big {u M : ℝ} (hM : 0 < M) (hu0 : 0 < u) (hu : u < 1 / M) : M < 1 / u := by
  rw [lt_div_iff₀ hu0]
  rw [lt_div_iff₀ hM] at hu
  linarith

/-- (i) Vertical asymptote at `0`, from the right: `x + 1/x → ∞` as `x → 0⁺`. -/
theorem problem3_i_pole_right : ApproachesInfinityAbove (fun x => x + 1 / x) 0 := by
  intro N
  refine ⟨1 / (|N| + 1), by positivity, fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  have := pE_inv_big (by positivity) hx0 hx
  show N < x + 1 / x
  linarith [le_abs_self N]

/-- (i) Vertical asymptote at `0`, from the left: `x + 1/x → −∞` as `x → 0⁻`. -/
theorem problem3_i_pole_left :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < 0 - x → 0 - x < δ → (fun x => x + 1 / x) x < N := by
  intro N
  refine ⟨1 / (|N| + 1), by positivity, fun x hx0 hx => ?_⟩
  rw [zero_sub] at hx0 hx
  have := pE_inv_big (by positivity) hx0 hx
  have e : 1 / -x = -(1 / x) := by rw [div_neg]
  show x + 1 / x < N
  linarith [neg_abs_le N]

/-- (i) Oblique asymptote `y = x` as `x → ∞`: `f(x) − x → 0`. -/
theorem problem3_i_oblique_top : ApproachesAtTop (fun x => (x + 1 / x) - x) 0 := by
  intro ε hε
  refine ⟨1 / ε, fun x hx => ?_⟩
  have := pE_inv_small hε hx
  show |x + 1 / x - x - 0| < ε
  rwa [show x + 1 / x - x - 0 = 1 / x by ring]

/-- (i) Oblique asymptote `y = x` as `x → −∞`. -/
theorem problem3_i_oblique_bot : ApproachesAtBot (fun x => (x + 1 / x) - x) 0 := by
  intro ε hε
  refine ⟨-(1 / ε), fun x hx => ?_⟩
  have := pE_inv_small hε (show 1 / ε < -x by linarith)
  show |x + 1 / x - x - 0| < ε
  rwa [show x + 1 / x - x - 0 = -(1 / -x) by rw [div_neg, neg_neg]; ring, abs_neg]

/-- (i) `x + 1/x` is odd. -/
theorem problem3_i_odd (x : ℝ) : (fun x => x + 1 / x) (-x) = -((fun x => x + 1 / x) x) := by
  show -x + 1 / -x = -(x + 1 / x)
  rw [div_neg]; ring

/-- (i) `x + 1/x` is convex on `(0, ∞)`. -/
theorem problem3_i_convex : Appendix.ConvexOnI (fun x => x + 1 / x) (Ioi 0) :=
  pE_convex (f' := fun x => 1 - 1 / x ^ 2) (f'' := fun x => 2 / x ^ 3) ordConnected_Ioi
    (fun x hx => problem3_i_deriv (ne_of_gt hx)) (fun x hx => problem3_i_deriv2 (ne_of_gt hx))
    (fun x hx => by have : (0:ℝ) < x := hx; positivity)

/-- (i) `x + 1/x` is concave on `(−∞, 0)`. -/
theorem problem3_i_concave : Appendix.ConcaveOnI (fun x => x + 1 / x) (Iio 0) :=
  pE_concave (f' := fun x => 1 - 1 / x ^ 2) (f'' := fun x => 2 / x ^ 3) ordConnected_Iio
    (fun x hx => problem3_i_deriv (ne_of_lt hx)) (fun x hx => problem3_i_deriv2 (ne_of_lt hx))
    (fun x hx => by
      have : (x:ℝ) < 0 := hx
      exact div_neg_of_pos_of_neg (by norm_num) (Odd.pow_neg (by decide) this))

/-! ### (ii) `f(x) = x + 3/x²` -/

/-- Auxiliary lemma for Problem 3. -/
theorem pE_c_pos : (0:ℝ) < (6:ℝ) ^ ((1:ℝ) / 3) := by positivity

/-- Auxiliary lemma for Problem 3. -/
theorem pE_c_cube : ((6:ℝ) ^ ((1:ℝ) / 3)) ^ 3 = 6 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- (ii) The derivative: `f'(x) = 1 − 6/x³` for `x ≠ 0`. -/
theorem problem3_ii_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => x + 3 / x ^ 2) x (1 - 6 / x ^ 3) := by
  have e : (fun x : ℝ => x + 3 / x ^ 2) = fun x => x + 3 * (1 / x ^ 2) := by
    funext t; ring
  rw [e]
  have h := Chapter10.theorem3 (Chapter10.theorem2 x)
    (Chapter10.theorem5 3 (Chapter10.theorem7 (hasDeriv_sq x) (pow_ne_zero 2 hx)))
  convert h using 1
  field_simp
  ring

/-- (ii) The second derivative: `f''(x) = 18/x⁴` for `x ≠ 0`. -/
theorem problem3_ii_deriv2 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (fun x => 1 - 6 / x ^ 3) x (18 / x ^ 4) := by
  have e : (fun x : ℝ => 1 - 6 / x ^ 3) = fun x => 1 - 6 * (1 / x ^ 3) := by
    funext t; ring
  rw [e]
  have h3 : HasDerivAtPoint (fun x : ℝ => x ^ 3) x (3 * x ^ 2) := by
    have := Chapter10.theorem6 x 3
    convert this using 1; push_cast; ring
  have h := sub_deriv (Chapter10.theorem1 1 x)
    (Chapter10.theorem5 6 (Chapter10.theorem7 h3 (pow_ne_zero 3 hx)))
  convert h using 1
  field_simp
  ring

/-- The key identity: with `c³ = 6`, `f(x) − 3c/2 = (x − c)²(2x + c)/(2x²)`. -/
theorem pE_ii_identity {x c : ℝ} (hx : x ≠ 0) (hc : c ^ 3 = 6) :
    x + 3 / x ^ 2 - 3 * c / 2 = (x - c) ^ 2 * (2 * x + c) / (2 * x ^ 2) := by
  field_simp
  linear_combination (-1:ℝ) * hc

/-- The only real cube root of `6`. -/
theorem pE_ii_cube_root {x : ℝ} (hx : x ^ 3 = 6) : x = (6:ℝ) ^ ((1:ℝ) / 3) := by
  have hc := pE_c_cube
  have hp := pE_c_pos
  set c := (6:ℝ) ^ ((1:ℝ) / 3)
  have h : (x - c) * ((x + c / 2) ^ 2 + 3 * c ^ 2 / 4) = 0 := by
    linear_combination hx - hc
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · nlinarith [sq_nonneg (x + c / 2)]

/-- Auxiliary lemma for Problem 3. -/
theorem pE_ii_crit {x : ℝ} (hx : x ≠ 0) (h0 : 1 - 6 / x ^ 3 = 0) :
    x = (6:ℝ) ^ ((1:ℝ) / 3) := by
  apply pE_ii_cube_root
  have h3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  field_simp at h0
  linarith

/-- `c = 6^{1/3}` is a strict local minimum of `x + 3/x²`, with `f(c) = 3c/2`. -/
theorem pE_ii_strict_min :
    ∀ y ∈ Ioo ((6:ℝ) ^ ((1:ℝ) / 3) - (6:ℝ) ^ ((1:ℝ) / 3)) ((6:ℝ) ^ ((1:ℝ) / 3) + (6:ℝ) ^ ((1:ℝ) / 3)),
      y ≠ (6:ℝ) ^ ((1:ℝ) / 3) →
      (fun x : ℝ => x + 3 / x ^ 2) ((6:ℝ) ^ ((1:ℝ) / 3)) < (fun x : ℝ => x + 3 / x ^ 2) y := by
  have hc := pE_c_cube
  have hp := pE_c_pos
  set c := (6:ℝ) ^ ((1:ℝ) / 3)
  intro y hy hyc
  have hy0 : 0 < y := by linarith [hy.1]
  show c + 3 / c ^ 2 < y + 3 / y ^ 2
  have e1 := pE_ii_identity hy0.ne' hc
  have e2 := pE_ii_identity hp.ne' hc
  have : 0 < (y - c) ^ 2 * (2 * y + c) / (2 * y ^ 2) := by
    have : y - c ≠ 0 := sub_ne_zero.mpr hyc
    have : 0 < 2 * y + c := by linarith
    positivity
  have : (c - c) ^ 2 * (2 * c + c) / (2 * c ^ 2) = 0 := by simp
  linarith

/-- Auxiliary lemma for Problem 3. -/
theorem pE_ii_sub : Ioo ((6:ℝ) ^ ((1:ℝ) / 3) - (6:ℝ) ^ ((1:ℝ) / 3))
    ((6:ℝ) ^ ((1:ℝ) / 3) + (6:ℝ) ^ ((1:ℝ) / 3)) ⊆ {x | x ≠ 0} := fun y hy h => by
  rw [h, sub_self] at hy; exact lt_irrefl _ hy.1

/-- (ii) The only local minimum point of `x + 3/x²` (on `x ≠ 0`) is `c = 6^{1/3}`,
the real number with `c³ = 6`; the minimum value there is `3c/2`. -/
theorem problem3_ii_min (x : ℝ) :
    IsLocalMinPoint (fun x => x + 3 / x ^ 2) {x | x ≠ 0} x ↔ x = (6:ℝ) ^ ((1:ℝ) / 3) := by
  constructor
  · intro h
    obtain ⟨hx, h0⟩ := pE_localMin_crit (isOpen_ne_fun continuous_id continuous_const)
      (fun x hx => problem3_ii_deriv hx) h
    exact pE_ii_crit hx h0
  · rintro rfl
    exact pE_localMin_of pE_c_pos pE_c_pos.ne'
      (fun y _ hy => le_of_lt_or_eq ((eq_or_ne y ((6:ℝ) ^ ((1:ℝ) / 3))).elim
        (fun h => Or.inr (by rw [h])) (fun h => Or.inl (pE_ii_strict_min y hy h))))

/-- (ii) The minimum value: `f(c) = 3c/2` where `c = 6^{1/3}`. -/
theorem problem3_ii_min_value :
    (fun x : ℝ => x + 3 / x ^ 2) ((6:ℝ) ^ ((1:ℝ) / 3)) = 3 * (6:ℝ) ^ ((1:ℝ) / 3) / 2 := by
  have e := pE_ii_identity pE_c_pos.ne' pE_c_cube
  show _ + _ = _
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_div] at e
  linarith

/-- (ii) `x + 3/x²` has no local maximum points. -/
theorem problem3_ii_no_max (x : ℝ) : ¬ IsLocalMaxPoint (fun x => x + 3 / x ^ 2) {x | x ≠ 0} x := by
  intro h
  obtain ⟨hx, h0⟩ := pE_localMax_crit (isOpen_ne_fun continuous_id continuous_const)
    (fun x hx => problem3_ii_deriv hx) h
  have hx' : x ≠ 0 := hx
  rw [pE_ii_crit hx' h0] at h
  exact pE_not_localMax pE_c_pos pE_ii_sub pE_ii_strict_min h

/-- (ii) `x + 3/x²` is increasing on `(−∞, 0)`. -/
theorem problem3_ii_mono_neg : StrictMonoOn (fun x : ℝ => x + 3 / x ^ 2) (Iio 0) :=
  pE_mono (f' := fun x => 1 - 6 / x ^ 3) (J := Iio 0) ordConnected_Iio
    (fun x hx => problem3_ii_deriv (ne_of_lt hx))
    (fun a ha b hb t ht => lt_trans ht.2 hb)
    (fun x hx => by
      have : x ^ 3 < 0 := Odd.pow_neg (by decide) hx
      have : 6 / x ^ 3 < 0 := div_neg_of_pos_of_neg (by norm_num) this
      linarith)

/-- (ii) `x + 3/x²` is increasing on `[c, ∞)`, `c = 6^{1/3}`. -/
theorem problem3_ii_mono_right :
    StrictMonoOn (fun x : ℝ => x + 3 / x ^ 2) (Ici ((6:ℝ) ^ ((1:ℝ) / 3))) :=
  pE_mono (f' := fun x => 1 - 6 / x ^ 3) (J := Ioi ((6:ℝ) ^ ((1:ℝ) / 3))) ordConnected_Ici
    (fun x hx => problem3_ii_deriv (ne_of_gt (lt_of_lt_of_le pE_c_pos hx)))
    (fun a ha b hb t ht => lt_of_le_of_lt ha ht.1)
    (fun x hx => by
      have hc := pE_c_cube
      have hp := pE_c_pos
      have hx : (6:ℝ) ^ ((1:ℝ) / 3) < x := hx
      have h3 : 6 < x ^ 3 := by
        rw [← hc]; exact pow_lt_pow_left₀ hx hp.le (by norm_num)
      have hx3 : 0 < x ^ 3 := by linarith
      have : 6 / x ^ 3 < 1 := by rw [div_lt_one hx3]; exact h3
      linarith)

/-- (ii) `x + 3/x²` is decreasing on `(0, c]`, `c = 6^{1/3}`. -/
theorem problem3_ii_anti :
    StrictAntiOn (fun x : ℝ => x + 3 / x ^ 2) (Ioc 0 ((6:ℝ) ^ ((1:ℝ) / 3))) :=
  pE_anti (f' := fun x => 1 - 6 / x ^ 3) (J := Ioo 0 ((6:ℝ) ^ ((1:ℝ) / 3))) ordConnected_Ioc
    (fun x hx => problem3_ii_deriv (ne_of_gt hx.1))
    (fun a ha b hb t ht => ⟨lt_trans ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
    (fun x hx => by
      have hc := pE_c_cube
      have h3 : x ^ 3 < 6 := by
        rw [← hc]; exact pow_lt_pow_left₀ hx.2 hx.1.le (by norm_num)
      have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
      have : 1 < 6 / x ^ 3 := by rw [one_lt_div hx3]; exact h3
      linarith)

/-- (ii) Vertical asymptote at `0`: `x + 3/x² → ∞` as `x → 0` (from both sides). -/
theorem problem3_ii_pole : ApproachesInfinity (fun x => x + 3 / x ^ 2) 0 := by
  intro N
  refine ⟨min 1 (1 / (|N| + 2)), lt_min one_pos (by positivity), fun x hx0 hx => ?_⟩
  rw [sub_zero] at hx0 hx
  have h1 : |x| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x| < 1 / (|N| + 2) := lt_of_lt_of_le hx (min_le_right _ _)
  have hsq : x ^ 2 < 1 / (|N| + 2) := by
    have : x ^ 2 = |x| * |x| := by rw [abs_mul_abs_self]; ring
    rw [this]; nlinarith [abs_nonneg x]
  have hxne : x ≠ 0 := abs_pos.mp hx0
  have hx2 : 0 < x ^ 2 := by positivity
  have := pE_inv_big (by positivity) hx2 hsq
  have e : 3 / x ^ 2 = 3 * (1 / x ^ 2) := by ring
  have hxl : -1 < x := by linarith [neg_abs_le x]
  show N < x + 3 / x ^ 2
  have : 0 < 1 / x ^ 2 := by positivity
  nlinarith [le_abs_self N]

/-- (ii) Oblique asymptote `y = x` as `x → ∞`: `f(x) − x → 0`. -/
theorem problem3_ii_oblique_top : ApproachesAtTop (fun x => (x + 3 / x ^ 2) - x) 0 := by
  intro ε hε
  refine ⟨3 / ε + 1, fun x hx => ?_⟩
  have h3 : 0 < 3 / ε := by positivity
  have hx1 : 1 < x := by linarith
  have hxx : x ≤ x ^ 2 := by nlinarith
  have e : 3 / ε = 3 * (1 / ε) := by ring
  have := pE_inv_small hε (u := x ^ 2 / 3) (by linarith)
  show |x + 3 / x ^ 2 - x - 0| < ε
  rwa [show x + 3 / x ^ 2 - x - 0 = 1 / (x ^ 2 / 3) by field_simp; ring]

/-- (ii) Oblique asymptote `y = x` as `x → −∞`. -/
theorem problem3_ii_oblique_bot : ApproachesAtBot (fun x => (x + 3 / x ^ 2) - x) 0 := by
  intro ε hε
  refine ⟨-(3 / ε + 1), fun x hx => ?_⟩
  have h3 : 0 < 3 / ε := by positivity
  have hx1 : x < -1 := by linarith
  have hxx : -x ≤ x ^ 2 := by nlinarith
  have e : 3 / ε = 3 * (1 / ε) := by ring
  have := pE_inv_small hε (u := x ^ 2 / 3) (by linarith)
  show |x + 3 / x ^ 2 - x - 0| < ε
  rwa [show x + 3 / x ^ 2 - x - 0 = 1 / (x ^ 2 / 3) by field_simp; ring]

/-- (ii) `x + 3/x²` is neither even nor odd: `f(−1) = 2`, `f(1) = 4`. -/
theorem problem3_ii_no_symmetry :
    (fun x : ℝ => x + 3 / x ^ 2) (-1) ≠ (fun x : ℝ => x + 3 / x ^ 2) 1 ∧
    (fun x : ℝ => x + 3 / x ^ 2) (-1) ≠ -((fun x : ℝ => x + 3 / x ^ 2) 1) := by
  norm_num

/-- (ii) `x + 3/x²` is convex on `(0, ∞)`. -/
theorem problem3_ii_convex_pos : Appendix.ConvexOnI (fun x => x + 3 / x ^ 2) (Ioi 0) :=
  pE_convex (f' := fun x => 1 - 6 / x ^ 3) (f'' := fun x => 18 / x ^ 4) ordConnected_Ioi
    (fun x hx => problem3_ii_deriv (ne_of_gt hx)) (fun x hx => problem3_ii_deriv2 (ne_of_gt hx))
    (fun x hx => by have : (0:ℝ) < x := hx; positivity)

/-- (ii) `x + 3/x²` is convex on `(−∞, 0)` as well. -/
theorem problem3_ii_convex_neg : Appendix.ConvexOnI (fun x => x + 3 / x ^ 2) (Iio 0) :=
  pE_convex (f' := fun x => 1 - 6 / x ^ 3) (f'' := fun x => 18 / x ^ 4) ordConnected_Iio
    (fun x hx => problem3_ii_deriv (ne_of_lt hx)) (fun x hx => problem3_ii_deriv2 (ne_of_lt hx))
    (fun x hx => by have : x ≠ 0 := ne_of_lt hx; positivity)

/-! ### (iii) `f(x) = x²/(x² − 1)` (domain `x ≠ ±1`, i.e. `x² ≠ 1`) -/

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_open : IsOpen {x : ℝ | x ^ 2 ≠ 1} :=
  isOpen_ne_fun (by fun_prop) (by fun_prop)

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_ne {x : ℝ} (hx : x ^ 2 ≠ 1) : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx

/-- (iii) The derivative: `f'(x) = −2x/(x² − 1)²` for `x ≠ ±1`. -/
theorem problem3_iii_deriv {x : ℝ} (hx : x ^ 2 ≠ 1) :
    HasDerivAtPoint (fun x => x ^ 2 / (x ^ 2 - 1)) x (-(2 * x) / (x ^ 2 - 1) ^ 2) := by
  have hg : HasDerivAtPoint (fun x : ℝ => x ^ 2 - 1) x (2 * x) := by
    simpa using sub_deriv (hasDeriv_sq x) (Chapter10.theorem1 1 x)
  have h := Chapter10.theorem8 (hasDeriv_sq x) hg (pE_iii_ne hx)
  convert h using 1
  have := pE_iii_ne hx
  field_simp
  ring

/-- (iii) The second derivative: `f''(x) = (6x² + 2)/(x² − 1)³` for `x ≠ ±1`. -/
theorem problem3_iii_deriv2 {x : ℝ} (hx : x ^ 2 ≠ 1) :
    HasDerivAtPoint (fun x => -(2 * x) / (x ^ 2 - 1) ^ 2) x ((6 * x ^ 2 + 2) / (x ^ 2 - 1) ^ 3) := by
  have hne := pE_iii_ne hx
  have h1 : HasDerivAt (fun x : ℝ => -(2 * x)) (-2) x :=
    (((hasDerivAt_id' x).const_mul 2).neg).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ 2) (2 * (x ^ 2 - 1) * (2 * x)) x := by
    have := ((hasDerivAt_pow 2 x).sub_const 1).fun_pow 2
    exact this.congr_deriv (by push_cast; ring)
  have h3 := h1.div h2 (pow_ne_zero 2 hne)
  exact Bridge.of_hasDerivAt (h3.congr_deriv (by field_simp; ring))

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_crit {x : ℝ} (hx : x ^ 2 ≠ 1) (h0 : -(2 * x) / (x ^ 2 - 1) ^ 2 = 0) : x = 0 := by
  have hne := pow_ne_zero 2 (pE_iii_ne hx)
  rw [div_eq_zero_iff] at h0
  rcases h0 with h | h
  · linarith
  · exact absurd h hne

/-- `0` is a strict local maximum of `x²/(x² − 1)`. -/
theorem pE_iii_strict_max : ∀ y ∈ Ioo (0 - 1) (0 + 1 : ℝ), y ≠ 0 →
    (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) y < (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) 0 := by
  intro y hy hy0
  show y ^ 2 / (y ^ 2 - 1) < 0 ^ 2 / (0 ^ 2 - 1)
  have h1 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
  have h2 : 0 < y ^ 2 := by positivity
  rw [show (0:ℝ) ^ 2 / (0 ^ 2 - 1) = 0 by norm_num]
  exact div_neg_of_pos_of_neg h2 (by linarith)

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_sub : Ioo (0 - 1) (0 + 1 : ℝ) ⊆ {x : ℝ | x ^ 2 ≠ 1} := fun y hy => by
  have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
  exact ne_of_lt this

/-- (iii) The only local maximum point of `x²/(x² − 1)` (on its domain) is `0`. -/
theorem problem3_iii_max (x : ℝ) :
    IsLocalMaxPoint (fun x => x ^ 2 / (x ^ 2 - 1)) {x | x ^ 2 ≠ 1} x ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨hx, h0⟩ := pE_localMax_crit pE_iii_open (fun x hx => problem3_iii_deriv hx) h
    exact pE_iii_crit hx h0
  · rintro rfl
    exact pE_localMax_of one_pos (by norm_num)
      (fun y _ hy => le_of_lt_or_eq ((eq_or_ne y 0).elim (fun h => Or.inr (by rw [h]))
        (fun h => Or.inl (pE_iii_strict_max y (by simpa using hy) h))))

/-- (iii) `x²/(x² − 1)` has no local minimum points. -/
theorem problem3_iii_no_min (x : ℝ) :
    ¬ IsLocalMinPoint (fun x => x ^ 2 / (x ^ 2 - 1)) {x | x ^ 2 ≠ 1} x := by
  intro h
  obtain ⟨hx, h0⟩ := pE_localMin_crit pE_iii_open (fun x hx => problem3_iii_deriv hx) h
  have hx' : x ^ 2 ≠ 1 := hx
  rw [pE_iii_crit hx' h0] at h
  exact pE_not_localMin one_pos pE_iii_sub pE_iii_strict_max h

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_deriv_pos {x : ℝ} (hx : x ^ 2 ≠ 1) (hneg : x < 0) :
    0 < -(2 * x) / (x ^ 2 - 1) ^ 2 := by
  have := pE_iii_ne hx
  exact div_pos (by linarith) (by positivity)

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_deriv_neg {x : ℝ} (hx : x ^ 2 ≠ 1) (hpos : 0 < x) :
    -(2 * x) / (x ^ 2 - 1) ^ 2 < 0 := by
  have := pE_iii_ne hx
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- (iii) Increasing on `(−∞, −1)`. -/
theorem problem3_iii_mono_1 : StrictMonoOn (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) (Iio (-1)) :=
  pE_mono (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2) (J := Iio (-1)) ordConnected_Iio
    (fun x hx => problem3_iii_deriv (by have : x < -1 := hx; nlinarith))
    (fun a ha b hb t ht => lt_trans ht.2 hb)
    (fun x hx => pE_iii_deriv_pos (by have : x < -1 := hx; nlinarith) (by
      have : x < -1 := hx; linarith))

/-- (iii) Increasing on `(−1, 0]`. -/
theorem problem3_iii_mono_2 : StrictMonoOn (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) (Ioc (-1) 0) :=
  pE_mono (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2) (J := Ioo (-1) 0) ordConnected_Ioc
    (fun x hx => problem3_iii_deriv (by nlinarith [hx.1, hx.2]))
    (fun a ha b hb t ht => ⟨lt_trans ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
    (fun x hx => pE_iii_deriv_pos (by nlinarith [hx.1, hx.2]) hx.2)

/-- (iii) Decreasing on `[0, 1)`. -/
theorem problem3_iii_anti_1 : StrictAntiOn (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) (Ico 0 1) :=
  pE_anti (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2) (J := Ioo 0 1) ordConnected_Ico
    (fun x hx => problem3_iii_deriv (by nlinarith [hx.1, hx.2]))
    (fun a ha b hb t ht => ⟨lt_of_le_of_lt ha.1 ht.1, lt_trans ht.2 hb.2⟩)
    (fun x hx => pE_iii_deriv_neg (by nlinarith [hx.1, hx.2]) hx.1)

/-- (iii) Decreasing on `(1, ∞)`. -/
theorem problem3_iii_anti_2 : StrictAntiOn (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) (Ioi 1) :=
  pE_anti (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2) (J := Ioi 1) ordConnected_Ioi
    (fun x hx => problem3_iii_deriv (by have : 1 < x := hx; nlinarith))
    (fun a ha b hb t ht => lt_trans ha ht.1)
    (fun x hx => pE_iii_deriv_neg (by have : 1 < x := hx; nlinarith) (by
      have : 1 < x := hx; linarith))

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iii_eq {x : ℝ} (hx : x ^ 2 - 1 ≠ 0) : x ^ 2 / (x ^ 2 - 1) = 1 + 1 / (x ^ 2 - 1) := by
  field_simp; ring

/-- `x²/(x²−1)` is large when `x² − 1` is small and positive. -/
theorem pE_iii_big {x N : ℝ} (h0 : 0 < x ^ 2 - 1) (h1 : x ^ 2 - 1 < 1 / (|N| + 1)) :
    N < x ^ 2 / (x ^ 2 - 1) := by
  rw [pE_iii_eq h0.ne']
  have := pE_inv_big (by positivity) h0 h1
  linarith [le_abs_self N]

/-- `x²/(x²−1)` is very negative when `x² − 1` is small and negative. -/
theorem pE_iii_small {x N : ℝ} (h0 : x ^ 2 - 1 < 0) (h1 : -(1 / (|N| + 1)) < x ^ 2 - 1) :
    x ^ 2 / (x ^ 2 - 1) < N := by
  rw [pE_iii_eq h0.ne]
  have := pE_inv_big (M := |N| + 1) (u := -(x ^ 2 - 1)) (by positivity) (by linarith) (by linarith)
  have e : 1 / -(x ^ 2 - 1) = -(1 / (x ^ 2 - 1)) := by rw [div_neg]
  linarith [neg_abs_le N]

/-- (iii) Vertical asymptote: `f(x) → ∞` as `x → 1⁺`. -/
theorem problem3_iii_pole_1_right : ApproachesInfinityAbove (fun x => x ^ 2 / (x ^ 2 - 1)) 1 := by
  intro N
  have hM : 0 < 1 / (|N| + 1) := by positivity
  refine ⟨min 1 (1 / (|N| + 1) / 3), lt_min one_pos (by positivity), fun x hx0 hx => ?_⟩
  have h1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := lt_of_lt_of_le hx (min_le_right _ _)
  exact pE_iii_big (by nlinarith) (by nlinarith)

/-- (iii) Vertical asymptote: `f(x) → −∞` as `x → 1⁻`. -/
theorem problem3_iii_pole_1_left :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < 1 - x → 1 - x < δ → (fun x => x ^ 2 / (x ^ 2 - 1)) x < N := by
  intro N
  have hM : 0 < 1 / (|N| + 1) := by positivity
  refine ⟨min 1 (1 / (|N| + 1) / 2), lt_min one_pos (by positivity), fun x hx0 hx => ?_⟩
  have h1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := lt_of_lt_of_le hx (min_le_right _ _)
  exact pE_iii_small (by nlinarith) (by nlinarith)

/-- (iii) Vertical asymptote: `f(x) → ∞` as `x → −1⁻`. -/
theorem problem3_iii_pole_neg1_left :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < -1 - x → -1 - x < δ → N < (fun x => x ^ 2 / (x ^ 2 - 1)) x := by
  intro N
  have hM : 0 < 1 / (|N| + 1) := by positivity
  refine ⟨min 1 (1 / (|N| + 1) / 3), lt_min one_pos (by positivity), fun x hx0 hx => ?_⟩
  have h1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := lt_of_lt_of_le hx (min_le_right _ _)
  exact pE_iii_big (by nlinarith) (by nlinarith)

/-- (iii) Vertical asymptote: `f(x) → −∞` as `x → −1⁺`. -/
theorem problem3_iii_pole_neg1_right :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < x - -1 → x - -1 < δ → (fun x => x ^ 2 / (x ^ 2 - 1)) x < N := by
  intro N
  have hM : 0 < 1 / (|N| + 1) := by positivity
  refine ⟨min 1 (1 / (|N| + 1) / 2), lt_min one_pos (by positivity), fun x hx0 hx => ?_⟩
  have h1 := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 := lt_of_lt_of_le hx (min_le_right _ _)
  exact pE_iii_small (by nlinarith) (by nlinarith)

/-- (iii) Horizontal asymptote `y = 1` as `x → ∞`. -/
theorem problem3_iii_top : ApproachesAtTop (fun x => x ^ 2 / (x ^ 2 - 1)) 1 := by
  intro ε hε
  refine ⟨1 / ε + 1, fun x hx => ?_⟩
  have h1 : 0 < 1 / ε := by positivity
  have hx1 : 1 < x := by linarith
  have hne : x ^ 2 - 1 ≠ 0 := by nlinarith
  have := pE_inv_small hε (u := x ^ 2 - 1) (by nlinarith)
  show |x ^ 2 / (x ^ 2 - 1) - 1| < ε
  rwa [pE_iii_eq hne, add_sub_cancel_left]

/-- (iii) Horizontal asymptote `y = 1` as `x → −∞`. -/
theorem problem3_iii_bot : ApproachesAtBot (fun x => x ^ 2 / (x ^ 2 - 1)) 1 := by
  intro ε hε
  refine ⟨-(1 / ε + 1), fun x hx => ?_⟩
  have h1 : 0 < 1 / ε := by positivity
  have hx1 : x < -1 := by linarith
  have hne : x ^ 2 - 1 ≠ 0 := by nlinarith
  have := pE_inv_small hε (u := x ^ 2 - 1) (by nlinarith)
  show |x ^ 2 / (x ^ 2 - 1) - 1| < ε
  rwa [pE_iii_eq hne, add_sub_cancel_left]

/-- (iii) `x²/(x² − 1)` is even. -/
theorem problem3_iii_even (x : ℝ) :
    (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) (-x) = (fun x : ℝ => x ^ 2 / (x ^ 2 - 1)) x := by
  show (-x) ^ 2 / ((-x) ^ 2 - 1) = x ^ 2 / (x ^ 2 - 1)
  rw [neg_sq]

/-- (iii) Convex on `(1, ∞)`. -/
theorem problem3_iii_convex_right : Appendix.ConvexOnI (fun x => x ^ 2 / (x ^ 2 - 1)) (Ioi 1) :=
  pE_convex (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2)
    (f'' := fun x => (6 * x ^ 2 + 2) / (x ^ 2 - 1) ^ 3) ordConnected_Ioi
    (fun x hx => problem3_iii_deriv (by have : 1 < x := hx; nlinarith))
    (fun x hx => problem3_iii_deriv2 (by have : 1 < x := hx; nlinarith))
    (fun x hx => by
      have : 1 < x := hx
      have : 0 < x ^ 2 - 1 := by nlinarith
      positivity)

/-- (iii) Convex on `(−∞, −1)`. -/
theorem problem3_iii_convex_left : Appendix.ConvexOnI (fun x => x ^ 2 / (x ^ 2 - 1)) (Iio (-1)) :=
  pE_convex (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2)
    (f'' := fun x => (6 * x ^ 2 + 2) / (x ^ 2 - 1) ^ 3) ordConnected_Iio
    (fun x hx => problem3_iii_deriv (by have : x < -1 := hx; nlinarith))
    (fun x hx => problem3_iii_deriv2 (by have : x < -1 := hx; nlinarith))
    (fun x hx => by
      have : x < -1 := hx
      have : 0 < x ^ 2 - 1 := by nlinarith
      positivity)

/-- (iii) Concave on `(−1, 1)`. -/
theorem problem3_iii_concave : Appendix.ConcaveOnI (fun x => x ^ 2 / (x ^ 2 - 1)) (Ioo (-1) 1) :=
  pE_concave (f' := fun x => -(2 * x) / (x ^ 2 - 1) ^ 2)
    (f'' := fun x => (6 * x ^ 2 + 2) / (x ^ 2 - 1) ^ 3) ordConnected_Ioo
    (fun x hx => problem3_iii_deriv (by nlinarith [hx.1, hx.2]))
    (fun x hx => problem3_iii_deriv2 (by nlinarith [hx.1, hx.2]))
    (fun x hx => by
      have h : x ^ 2 - 1 < 0 := by nlinarith [hx.1, hx.2]
      exact div_neg_of_pos_of_neg (by positivity) (Odd.pow_neg (by decide) h))

/-! ### (iv) `f(x) = 1/(1 + x²)` (convexity: `Appendix.example_convex`,
`Appendix.example_concave`, and `problem3_iv_convex_left` below) -/

/-- (iv) The derivative: `f'(x) = −2x/(1 + x²)²`. -/
theorem problem3_iv_deriv (x : ℝ) :
    HasDerivAtPoint (fun x => 1 / (1 + x ^ 2)) x (-(2 * x) / (1 + x ^ 2) ^ 2) :=
  Appendix.example_deriv x

/-- `1/(1 + y²) < 1` for `y ≠ 0`. -/
theorem pE_iv_lt_one {y : ℝ} (hy : y ≠ 0) : 1 / (1 + y ^ 2) < 1 := by
  have : 0 < y ^ 2 := by positivity
  rw [div_lt_one (by positivity)]; linarith

/-- `0` is a strict (global) maximum of `1/(1 + x²)`. -/
theorem pE_iv_strict_max : ∀ y ∈ Ioo (0 - 1) (0 + 1 : ℝ), y ≠ 0 →
    (fun x : ℝ => 1 / (1 + x ^ 2)) y < (fun x : ℝ => 1 / (1 + x ^ 2)) 0 := by
  intro y _ hy
  show 1 / (1 + y ^ 2) < 1 / (1 + 0 ^ 2)
  rw [show (1:ℝ) / (1 + 0 ^ 2) = 1 by norm_num]
  exact pE_iv_lt_one hy

/-- Auxiliary lemma for Problem 3. -/
theorem pE_iv_crit {x : ℝ} (h0 : -(2 * x) / (1 + x ^ 2) ^ 2 = 0) : x = 0 := by
  have : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff] at h0
  rcases h0 with h | h
  · linarith
  · exact absurd h this

/-- (iv) The only local maximum point of `1/(1 + x²)` is `0`. -/
theorem problem3_iv_max (x : ℝ) : IsLocalMaxPoint (fun x => 1 / (1 + x ^ 2)) univ x ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨_, h0⟩ := pE_localMax_crit isOpen_univ (fun x _ => problem3_iv_deriv x) h
    exact pE_iv_crit h0
  · rintro rfl
    exact pE_localMax_of one_pos trivial
      (fun y _ hy => le_of_lt_or_eq ((eq_or_ne y 0).elim (fun h => Or.inr (by rw [h]))
        (fun h => Or.inl (pE_iv_strict_max y (by simpa using hy) h))))

/-- (iv) `1/(1 + x²)` has no local minimum points. -/
theorem problem3_iv_no_min (x : ℝ) : ¬ IsLocalMinPoint (fun x => 1 / (1 + x ^ 2)) univ x := by
  intro h
  obtain ⟨_, h0⟩ := pE_localMin_crit isOpen_univ (fun x _ => problem3_iv_deriv x) h
  rw [pE_iv_crit h0] at h
  exact pE_not_localMin one_pos (subset_univ _) pE_iv_strict_max h

/-- (iv) The maximum value is `f(0) = 1`, and `f` is positive. -/
theorem problem3_iv_bounds :
    IsMaxPointOn (fun x => 1 / (1 + x ^ 2)) univ 0 ∧ (fun x : ℝ => 1 / (1 + x ^ 2)) 0 = 1 ∧
      ∀ x : ℝ, 0 < (fun x : ℝ => 1 / (1 + x ^ 2)) x := by
  refine ⟨⟨trivial, fun y _ => ?_⟩, by norm_num, fun x => by positivity⟩
  show 1 / (1 + y ^ 2) ≤ 1 / (1 + 0 ^ 2)
  rw [show (1:ℝ) / (1 + 0 ^ 2) = 1 by norm_num]
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]

/-- (iv) Increasing on `(−∞, 0]`. -/
theorem problem3_iv_mono : StrictMonoOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Iic 0) :=
  pE_mono (f' := fun x => -(2 * x) / (1 + x ^ 2) ^ 2) (J := Iio 0) ordConnected_Iic
    (fun x _ => problem3_iv_deriv x) (fun a ha b hb t ht => lt_of_lt_of_le ht.2 hb)
    (fun x hx => by have : x < 0 := hx; exact div_pos (by linarith) (by positivity))

/-- (iv) Decreasing on `[0, ∞)`. -/
theorem problem3_iv_anti : StrictAntiOn (fun x : ℝ => 1 / (1 + x ^ 2)) (Ici 0) :=
  pE_anti (f' := fun x => -(2 * x) / (1 + x ^ 2) ^ 2) (J := Ioi 0) ordConnected_Ici
    (fun x _ => problem3_iv_deriv x) (fun a ha b hb t ht => lt_of_le_of_lt ha ht.1)
    (fun x hx => by
      have : 0 < x := hx; exact div_neg_of_neg_of_pos (by linarith) (by positivity))

/-- (iv) Horizontal asymptote `y = 0` as `x → ∞`. -/
theorem problem3_iv_top : ApproachesAtTop (fun x => 1 / (1 + x ^ 2)) 0 := by
  intro ε hε
  refine ⟨1 / ε, fun x hx => ?_⟩
  have := pE_inv_small hε (u := 1 + x ^ 2) (by nlinarith [sq_nonneg (x - 1)])
  show |1 / (1 + x ^ 2) - 0| < ε
  rwa [sub_zero]

/-- (iv) Horizontal asymptote `y = 0` as `x → −∞`. -/
theorem problem3_iv_bot : ApproachesAtBot (fun x => 1 / (1 + x ^ 2)) 0 := by
  intro ε hε
  refine ⟨-(1 / ε), fun x hx => ?_⟩
  have := pE_inv_small hε (u := 1 + x ^ 2) (by nlinarith [sq_nonneg (x + 1)])
  show |1 / (1 + x ^ 2) - 0| < ε
  rwa [sub_zero]

/-- (iv) `1/(1 + x²)` is even. -/
theorem problem3_iv_even (x : ℝ) :
    (fun x : ℝ => 1 / (1 + x ^ 2)) (-x) = (fun x : ℝ => 1 / (1 + x ^ 2)) x := by
  show 1 / (1 + (-x) ^ 2) = 1 / (1 + x ^ 2)
  rw [neg_sq]

/-- (iv) `1/(1 + x²)` is convex on `(−∞, −1/√3)` (the mirror image of
`Appendix.example_convex`). -/
theorem problem3_iv_convex_left :
    Appendix.ConvexOnI (fun x => 1 / (1 + x ^ 2)) (Iio (-(1 / √3))) :=
  pE_convex (f' := fun x => -(2 * x) / (1 + x ^ 2) ^ 2)
    (f'' := fun x => 2 * (3 * x ^ 2 - 1) / (1 + x ^ 2) ^ 3) ordConnected_Iio
    (fun x _ => problem3_iv_deriv x) (fun x _ => Appendix.example_deriv2 x) (fun x hx => by
      have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs : 0 < √3 := by positivity
      have hx' : x < -(1 / √3) := hx
      have : 1 < -x * √3 := (div_lt_iff₀ hs).mp (show 1 / √3 < -x by linarith)
      have : 1 < 3 * x ^ 2 := by nlinarith
      have : 0 < 3 * x ^ 2 - 1 := by linarith
      positivity)

/-! ## Problem 19 -/

/-- The Mean Value Theorem on `[u, v]` near `a`, using only continuity at `a`
and differentiability at the other points. -/
theorem pE_mvt_near {f f' : ℝ → ℝ} {a δ u v : ℝ} (huv : u < v) (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hsub : Icc u v ⊆ Ioo (a - δ) (a + δ)) (hint : a ∉ Ioo u v) :
    ∃ ξ ∈ Ioo u v, f v - f u = f' ξ * (v - u) := by
  obtain ⟨ξ, hξ, h⟩ := Chapter11.theorem4 huv (contOn_of_near hc hd hsub)
    (derivOn_of_near hd hsub hint)
  exact ⟨ξ, hξ, by rw [h, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt huv))]⟩

/-- Near `a`, on the right: the sign of `f(y) − f(a)` is that of `f'` on `(a, a + δ)`. -/
theorem pE_right {f f' : ℝ → ℝ} {a δ y : ℝ} (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hy : y ∈ Ioo a (a + δ)) : ∃ ξ ∈ Ioo a (a + δ), f y - f a = f' ξ * (y - a) := by
  obtain ⟨ξ, hξ, h⟩ := pE_mvt_near (f' := f') hy.1 hc hd
    (fun t ht => ⟨by linarith [ht.1, hy.1, hy.2], by linarith [ht.2, hy.2]⟩) (fun h => lt_irrefl _ h.1)
  exact ⟨ξ, ⟨hξ.1, by linarith [hξ.2, hy.2]⟩, h⟩

/-- Near `a`, on the left. -/
theorem pE_left {f f' : ℝ → ℝ} {a δ y : ℝ} (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hy : y ∈ Ioo (a - δ) a) : ∃ ξ ∈ Ioo (a - δ) a, f a - f y = f' ξ * (a - y) := by
  obtain ⟨ξ, hξ, h⟩ := pE_mvt_near (f' := f') hy.2 hc hd
    (fun t ht => ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hy.2, hy.1]⟩) (fun h => lt_irrefl _ h.2)
  exact ⟨ξ, ⟨by linarith [hξ.1, hy.1], hξ.2⟩, h⟩

/-- Auxiliary lemma for Problem 19. -/
theorem pE_split {a δ y : ℝ} (hy0 : 0 < |y - a|) (hy : |y - a| < δ) :
    y ∈ Ioo (a - δ) a ∨ y ∈ Ioo a (a + δ) := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hy0)) with h | h
  · left; rw [abs_of_neg (by linarith)] at hy; exact ⟨by linarith, h⟩
  · right; rw [abs_of_pos (by linarith)] at hy; exact ⟨h, by linarith⟩

/-- Auxiliary lemma for Problem 19. -/
theorem pE_localMax_of_strict {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y, 0 < |y - a| → |y - a| < δ → f y < f a) : IsLocalMaxPoint f univ a :=
  ⟨δ, hδ, ⟨trivial, by linarith, by linarith⟩, fun y hy => by
    by_cases hya : y = a
    · rw [hya]
    · exact (h y (abs_pos.mpr (sub_ne_zero.mpr hya)) (abs_sub_lt_of_mem_Ioo hy.2)).le⟩

/-- Auxiliary lemma for Problem 19. -/
theorem pE_localMin_of_strict {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y, 0 < |y - a| → |y - a| < δ → f a < f y) : IsLocalMinPoint f univ a :=
  ⟨δ, hδ, ⟨trivial, by linarith, by linarith⟩, fun y hy => by
    by_cases hya : y = a
    · rw [hya]
    · exact (h y (abs_pos.mpr (sub_ne_zero.mpr hya)) (abs_sub_lt_of_mem_Ioo hy.2)).le⟩

/-- **Problem 19** (Figure 30, the graph of `f'`, is not reproduced here; we
formalize the principle the problem exercises — the *first-derivative test*).  This and
`problem19_min`, `problem19_not`, `problem19_not'` are general lemmas; Problem 19 itself,
read off Figure 30, is `Chapter11.problem19_fig` in `ChapterFiguresB`, which supersedes
them.
If `f` is continuous at `a`, differentiable near `a` (except possibly at `a`),
`f' > 0` on `(a − δ, a)` and `f' < 0` on `(a, a + δ)`, then `a` is a strict local
maximum point of `f`. -/
theorem problem19_max {f f' : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hl : ∀ x ∈ Ioo (a - δ) a, 0 < f' x) (hr : ∀ x ∈ Ioo a (a + δ), f' x < 0) :
    (∀ y, 0 < |y - a| → |y - a| < δ → f y < f a) ∧ IsLocalMaxPoint f univ a := by
  have key : ∀ y, 0 < |y - a| → |y - a| < δ → f y < f a := by
    intro y hy0 hy
    rcases pE_split hy0 hy with h | h
    · obtain ⟨ξ, hξ, e⟩ := pE_left hc hd h
      have := mul_pos (hl ξ hξ) (sub_pos.mpr h.2)
      linarith
    · obtain ⟨ξ, hξ, e⟩ := pE_right hc hd h
      have := mul_neg_of_neg_of_pos (hr ξ hξ) (sub_pos.mpr h.1)
      linarith
  exact ⟨key, pE_localMax_of_strict hδ key⟩

/-- **Problem 19**, the minimum case: `f' < 0` on the left and `f' > 0` on the
right of `a` make `a` a strict local minimum point. -/
theorem problem19_min {f f' : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hl : ∀ x ∈ Ioo (a - δ) a, f' x < 0) (hr : ∀ x ∈ Ioo a (a + δ), 0 < f' x) :
    (∀ y, 0 < |y - a| → |y - a| < δ → f a < f y) ∧ IsLocalMinPoint f univ a := by
  have key : ∀ y, 0 < |y - a| → |y - a| < δ → f a < f y := by
    intro y hy0 hy
    rcases pE_split hy0 hy with h | h
    · obtain ⟨ξ, hξ, e⟩ := pE_left hc hd h
      have := mul_neg_of_neg_of_pos (hl ξ hξ) (sub_pos.mpr h.2)
      linarith
    · obtain ⟨ξ, hξ, e⟩ := pE_right hc hd h
      have := mul_pos (hr ξ hξ) (sub_pos.mpr h.1)
      linarith
  exact ⟨key, pE_localMin_of_strict hδ key⟩

/-- Values strictly below `f(a)` on the left and strictly above on the right rule
out a local extremum at `a`. -/
theorem pE_no_extremum {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ y ∈ Ioo (a - δ) a, f y < f a) (hr : ∀ y ∈ Ioo a (a + δ), f a < f y) :
    ¬ IsLocalMaxPoint f univ a ∧ ¬ IsLocalMinPoint f univ a := by
  constructor
  · rintro ⟨ε, hε, _, hmax⟩
    have he : 0 < min ε δ := lt_min hε hδ
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have := hmax (a + min ε δ / 2) ⟨trivial, by linarith, by linarith⟩
    have := hr (a + min ε δ / 2) ⟨by linarith, by linarith⟩
    linarith
  · rintro ⟨ε, hε, _, hmin⟩
    have he : 0 < min ε δ := lt_min hε hδ
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have := hmin (a - min ε δ / 2) ⟨trivial, by linarith, by linarith⟩
    have := hl (a - min ε δ / 2) ⟨by linarith, by linarith⟩
    linarith

/-- **Problem 19**, the remaining case: if `f'` has the same sign (here positive)
on both sides of `a`, then `a` is neither a local maximum nor a local minimum
point. -/
theorem problem19_not {f f' : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hl : ∀ x ∈ Ioo (a - δ) a, 0 < f' x) (hr : ∀ x ∈ Ioo a (a + δ), 0 < f' x) :
    ¬ IsLocalMaxPoint f univ a ∧ ¬ IsLocalMinPoint f univ a := by
  refine pE_no_extremum hδ (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨ξ, hξ, e⟩ := pE_left hc hd hy
    have := mul_pos (hl ξ hξ) (sub_pos.mpr hy.2)
    linarith
  · obtain ⟨ξ, hξ, e⟩ := pE_right hc hd hy
    have := mul_pos (hr ξ hξ) (sub_pos.mpr hy.1)
    linarith

/-- Values strictly above `f(a)` on the left and strictly below on the right rule
out a local extremum at `a`. -/
theorem pE_no_extremum' {f : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ y ∈ Ioo (a - δ) a, f a < f y) (hr : ∀ y ∈ Ioo a (a + δ), f y < f a) :
    ¬ IsLocalMaxPoint f univ a ∧ ¬ IsLocalMinPoint f univ a := by
  constructor
  · rintro ⟨ε, hε, _, hmax⟩
    have he : 0 < min ε δ := lt_min hε hδ
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have := hmax (a - min ε δ / 2) ⟨trivial, by linarith, by linarith⟩
    have := hl (a - min ε δ / 2) ⟨by linarith, by linarith⟩
    linarith
  · rintro ⟨ε, hε, _, hmin⟩
    have he : 0 < min ε δ := lt_min hε hδ
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have := hmin (a + min ε δ / 2) ⟨trivial, by linarith, by linarith⟩
    have := hr (a + min ε δ / 2) ⟨by linarith, by linarith⟩
    linarith

/-- **Problem 19**, the same with `f'` negative on both sides of `a`. -/
theorem problem19_not' {f f' : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ) (hc : ContinuousAtPoint f a)
    (hd : ∀ x, 0 < |x - a| → |x - a| < δ → HasDerivAtPoint f x (f' x))
    (hl : ∀ x ∈ Ioo (a - δ) a, f' x < 0) (hr : ∀ x ∈ Ioo a (a + δ), f' x < 0) :
    ¬ IsLocalMaxPoint f univ a ∧ ¬ IsLocalMinPoint f univ a := by
  refine pE_no_extremum' hδ (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨ξ, hξ, e⟩ := pE_left hc hd hy
    have := mul_neg_of_neg_of_pos (hl ξ hξ) (sub_pos.mpr hy.2)
    linarith
  · obtain ⟨ξ, hξ, e⟩ := pE_right hc hd hy
    have := mul_neg_of_neg_of_pos (hr ξ hξ) (sub_pos.mpr hy.1)
    linarith

end Problem3

section MiscProblems

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 4(b): the minimum of `∑ |x − aᵢ|` -/

/-- Problem 4(b): if `a₀ ≤ a₁ ≤ ⋯ ≤ a_{n−1}` (Spivak's `a₁ < ⋯ < aₙ`, indexed from `0`),
the minimum value of `f(x) = ∑ |x − aᵢ|` is attained at the median `a_{⌊n/2⌋}` (for
`n` odd this is the middle point; for `n` even it is the upper of the two middle
points, and any point between the two middle points gives the same value).  The
proof is Spivak's hint: moving `x` away from the median changes at least as many
terms upward as downward. -/
theorem problem4_b {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (hmono : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (x : ℝ) :
    ∑ i ∈ Finset.range n, |a (n / 2) - a i| ≤ ∑ i ∈ Finset.range n, |x - a i| := by
  set m := a (n / 2) with hm
  have hk : n / 2 + 1 ≤ n := by omega
  have hsplit : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n, F i =
      ∑ i ∈ Finset.range (n / 2 + 1), F i + ∑ i ∈ Finset.Ico (n / 2 + 1) n, F i :=
    fun F => (Finset.sum_range_add_sum_Ico F hk).symm
  suffices h : 0 ≤ ∑ i ∈ Finset.range n, (|x - a i| - |m - a i|) by
    rw [Finset.sum_sub_distrib] at h; linarith
  rw [hsplit]
  have hcardIco : ((Finset.Ico (n / 2 + 1) n).card : ℝ) = (n : ℝ) - (n / 2 + 1 : ℕ) := by
    rw [Nat.card_Ico, Nat.cast_sub hk]
  rcases le_total m x with hx | hx
  · -- for `i ≤ n/2` the term grows by exactly `x − m`; the others drop by at most that
    have h1 : ∀ i ∈ Finset.range (n / 2 + 1), x - m ≤ |x - a i| - |m - a i| := by
      intro i hi
      have hai : a i ≤ m := hmono i (n / 2) (by simp at hi; omega) (by omega)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have h2 : ∀ i ∈ Finset.Ico (n / 2 + 1) n, -(x - m) ≤ |x - a i| - |m - a i| := by
      intro i _
      have := abs_sub_abs_le_abs_sub (m - a i) (x - a i)
      rw [show m - a i - (x - a i) = -(x - m) by ring, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ x - m by linarith)] at this
      linarith
    have s1 := Finset.sum_le_sum h1
    have s2 := Finset.sum_le_sum h2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
    rw [hcardIco] at s2
    have hn2 : ((n / 2 + 1 : ℕ) : ℝ) * 2 ≥ n := by
      have : n ≤ (n / 2 + 1) * 2 := by omega
      exact_mod_cast this
    nlinarith
  · -- symmetric: for `i ≥ n/2` the term grows by exactly `m − x`
    have hk' : n / 2 ≤ n := by omega
    have hsplit' : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n, F i =
        ∑ i ∈ Finset.range (n / 2), F i + ∑ i ∈ Finset.Ico (n / 2) n, F i :=
      fun F => (Finset.sum_range_add_sum_Ico F hk').symm
    rw [← hsplit, hsplit']
    have h1 : ∀ i ∈ Finset.range (n / 2), -(m - x) ≤ |x - a i| - |m - a i| := by
      intro i _
      have := abs_sub_abs_le_abs_sub (m - a i) (x - a i)
      rw [show m - a i - (x - a i) = m - x by ring, abs_of_nonneg (show (0:ℝ) ≤ m - x by linarith)] at this
      linarith
    have h2 : ∀ i ∈ Finset.Ico (n / 2) n, m - x ≤ |x - a i| - |m - a i| := by
      intro i hi
      have hai : m ≤ a i := hmono (n / 2) i (by simp at hi; omega) (by simp at hi; omega)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have s1 := Finset.sum_le_sum h1
    have s2 := Finset.sum_le_sum h2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.card_Ico] at s1 s2
    rw [Nat.cast_sub hk'] at s2
    have hn2 : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by
      have : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      exact_mod_cast this
    nlinarith

/-! ## Problem 12: carrying a ladder around a corner -/

/-- The key inequality for Problem 12: for `u, v ≥ 0` and `c, s > 0` with
`c² + s² = 1`, `u³/c + v³/s ≥ (u² + v²)^{3/2}`. -/
theorem pM_ladder_ineq {u v c s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) : √(u ^ 2 + v ^ 2) ^ 3 ≤ u ^ 3 / c + v ^ 3 / s := by
  set R := √(u ^ 2 + v ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  -- `u³/c + (R³/2)c² ≥ (3/2)u²R`, since `2u³ − 3u²q + q³ = (u − q)²(2u + q)` with `q = Rc`
  have k1 : 3 / 2 * u ^ 2 * R * c ≤ u ^ 3 + R ^ 3 / 2 * c ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (u - R * c)) (show 0 ≤ 2 * u + R * c by positivity)]
  have k2 : 3 / 2 * v ^ 2 * R * s ≤ v ^ 3 + R ^ 3 / 2 * s ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (v - R * s)) (show 0 ≤ 2 * v + R * s by positivity)]
  have e1 : u ^ 3 / c = u ^ 3 / c := rfl
  have d1 : 3 / 2 * u ^ 2 * R - R ^ 3 / 2 * c ^ 2 ≤ u ^ 3 / c := by
    rw [le_div_iff₀ hc]; nlinarith
  have d2 : 3 / 2 * v ^ 2 * R - R ^ 3 / 2 * s ^ 2 ≤ v ^ 3 / s := by
    rw [le_div_iff₀ hs]; nlinarith
  have : R ^ 3 = 3 / 2 * (u ^ 2 + v ^ 2) * R - R ^ 3 / 2 * (c ^ 2 + s ^ 2) := by
    rw [hcs, ← hR2]; ring
  linarith

/-- Problem 12: two hallways of widths `a` and `b` meet at right angles.  A ladder
carried horizontally around the corner, making angle `θ ∈ (0, π/2)` with the walls,
must fit in the segment through the inner corner touching both outer walls; that
segment has length `a/cos θ + b/sin θ`.  The greatest ladder that can be carried
around is the minimum of these lengths, which is `(a^{2/3} + b^{2/3})^{3/2}`: every
such segment is at least this long, and one of them has exactly this length. -/
theorem problem12 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ θ ∈ Ioo 0 (Real.pi / 2),
      (a ^ ((2:ℝ) / 3) + b ^ ((2:ℝ) / 3)) ^ ((3:ℝ) / 2) ≤ a / Real.cos θ + b / Real.sin θ) ∧
    ∃ θ ∈ Ioo 0 (Real.pi / 2),
      a / Real.cos θ + b / Real.sin θ = (a ^ ((2:ℝ) / 3) + b ^ ((2:ℝ) / 3)) ^ ((3:ℝ) / 2) := by
  set u := a ^ ((1:ℝ) / 3) with hu
  set v := b ^ ((1:ℝ) / 3) with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos ha _
  have hv0 : 0 < v := Real.rpow_pos_of_pos hb _
  have hu3 : u ^ 3 = a := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have hv3 : v ^ 3 = b := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hu2 : a ^ ((2:ℝ) / 3) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have hv2 : b ^ ((2:ℝ) / 3) = v ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hval : (a ^ ((2:ℝ) / 3) + b ^ ((2:ℝ) / 3)) ^ ((3:ℝ) / 2) = √(u ^ 2 + v ^ 2) ^ 3 := by
    have gen : ∀ t : ℝ, 0 ≤ t → t ^ ((3:ℝ) / 2) = √t ^ 3 := fun t ht => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
    rw [hu2, hv2, gen _ (by positivity)]
  rw [hval]
  constructor
  · intro θ hθ
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    rw [← hu3, ← hv3]
    exact pM_ladder_ineq hu0.le hv0.le hc hs (by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ)
  · -- the angle with `tan θ = v/u`
    refine ⟨Real.arctan (v / u), ⟨Real.arctan_pos.mpr (div_pos hv0 hu0), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    rw [Real.cos_arctan, Real.sin_arctan]
    set R := √(u ^ 2 + v ^ 2) with hR
    have hR0 : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hS : √(1 + (v / u) ^ 2) = R / u := by
      rw [show 1 + (v / u) ^ 2 = (R / u) ^ 2 by rw [div_pow, div_pow, hR2]; field_simp]
      exact Real.sqrt_sq (by positivity)
    rw [hS, ← hu3, ← hv3]
    field_simp
    exact hR2.symm

/-! ## Problem 15: the largest trapezoid in a semicircle -/

/-- Problem 15: a trapezoid inscribed in a semicircle of radius `a`, with the
diameter as one base, has its other base from `(−x, h)` to `(x, h)` with
`x² + h² = a²`; its area is `(a + x)h`.  The largest area is `3√3 a²/4`, attained
when `x = a/2` (the upper base is half the diameter). -/
theorem problem15 {a : ℝ} (ha : 0 < a) :
    (∀ x h : ℝ, 0 ≤ x → 0 ≤ h → x ^ 2 + h ^ 2 = a ^ 2 → (a + x) * h ≤ 3 * √3 * a ^ 2 / 4) ∧
    (a + a / 2) * (√3 * a / 2) = 3 * √3 * a ^ 2 / 4 ∧ (a / 2) ^ 2 + (√3 * a / 2) ^ 2 = a ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun x h hx hh hxh => ?_, by ring, by nlinarith⟩
  have hxa : x ≤ a := by nlinarith
  -- `27a⁴/16 − (a + x)³(a − x) = (x − a/2)²(3x² + ...)`-type bound, via nlinarith
  have key : ((a + x) * h) ^ 2 ≤ (3 * √3 * a ^ 2 / 4) ^ 2 := by
    have hh2 : h ^ 2 = a ^ 2 - x ^ 2 := by linarith
    have : ((a + x) * h) ^ 2 = (a + x) ^ 3 * (a - x) := by rw [mul_pow, hh2]; ring
    rw [this, show (3 * √3 * a ^ 2 / 4) ^ 2 = 27 * a ^ 4 / 16 by
      rw [div_pow, mul_pow, mul_pow, h3]; ring]
    nlinarith [mul_nonneg (sq_nonneg (x - a / 2))
      (show 0 ≤ x ^ 2 + 3 * a * x + 11 * a ^ 2 / 4 by positivity)]
  exact (pow_le_pow_iff_left₀ (by nlinarith) (by positivity) two_ne_zero).mp key

/-! ## Problem 16: a right angle moved along a diameter -/

/-- Problem 16 (Figure 27 is not reproduced here, so both natural readings are
treated).  **Superseded** by `Chapter11.problem16_fig` in `ChapterFiguresB`, which follows
Figure 27 (one side of the right angle vertical, the other along the diameter).  This
first, 45° reading does *not* match the figure; it is kept only as a general lemma.
First reading: the right angle has its vertex at `(x, 0)` on the diameter
of the circle `X² + Y² = a²` and its sides go up at `45°` on either side.  The
intercepted lengths `A`, `B` are the distances along the two sides to the circle,
i.e. the positive solutions of the displayed equations.  Then always `A² + B² = 2a²`,
so `A + B ≤ 2a`, with equality when the vertex is at the centre. -/
theorem problem16 {a x A B : ℝ} (ha : 0 < a) (hA : 0 < A) (hB : 0 < B)
    (hAeq : (x + A / √2) ^ 2 + (A / √2) ^ 2 = a ^ 2)
    (hBeq : (x - B / √2) ^ 2 + (B / √2) ^ 2 = a ^ 2) :
    A ^ 2 + B ^ 2 = 2 * a ^ 2 ∧ A + B ≤ 2 * a ∧ (x = 0 → A + B = 2 * a) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  -- expand: `A² + √2 x A + x² = a²` and `B² − √2 x B + x² = a²`
  have k : ∀ C : ℝ, C / √2 = C * √2 / 2 := fun C => by
    rw [div_eq_iff hs.ne']; linear_combination (-C / 2) * h2
  rw [k] at hAeq hBeq
  have e1 : A ^ 2 + √2 * x * A + x ^ 2 = a ^ 2 := by
    linear_combination hAeq + (-(A ^ 2) / 2) * h2
  have e2 : B ^ 2 - √2 * x * B + x ^ 2 = a ^ 2 := by
    linear_combination hBeq + (-(B ^ 2) / 2) * h2
  -- subtracting: `(A + B)(A − B + √2 x) = 0`, so `A − B = −√2 x`
  have hdiff : A - B = -(√2 * x) := by
    have : (A + B) * (A - B + √2 * x) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hsum : A ^ 2 + B ^ 2 = 2 * a ^ 2 := by
    have : √2 * x * (A - B) = -(√2 ^ 2 * x ^ 2) := by rw [hdiff]; ring
    rw [h2] at this
    linear_combination e1 + e2 - this
  refine ⟨hsum, ?_, fun hx => ?_⟩
  · nlinarith [sq_nonneg (A - B), sq_nonneg (A + B - 2 * a)]
  · rw [hx, mul_zero, neg_zero, sub_eq_zero] at hdiff
    rw [hdiff] at hsum ⊢
    have : B = a := by nlinarith
    rw [this]; ring

/-- Problem 16, second reading (the one matching Figure 27; see also the authoritative
`Chapter11.problem16_fig` in `ChapterFiguresB`): one side of the right angle lies along the
diameter (towards `(a, 0)`) and the other is perpendicular to it.  With the vertex at
`(x, 0)`, `−a ≤ x ≤ a`, the intercepts are `A = a − x` and `B = √(a² − x²)`, and the
greatest value of `A + B` is `(1 + √2)a`, attained at `x = −a/√2`. -/
theorem problem16' {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Icc (-a) a, (a - x) + √(a ^ 2 - x ^ 2) ≤ (1 + √2) * a) ∧
      (a - -(a / √2)) + √(a ^ 2 - (-(a / √2)) ^ 2) = (1 + √2) * a := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  constructor
  · intro x hx
    -- `√(a² − x²) ≤ √2 a + x`, because `(√2 a + x)² − (a² − x²) = (a + √2 x)²`
    have hr : 0 ≤ √2 * a + x := by nlinarith [hx.1, Real.one_lt_sqrt_two]
    have : √(a ^ 2 - x ^ 2) ≤ √2 * a + x := by
      rw [Real.sqrt_le_left hr]
      nlinarith [sq_nonneg (a + √2 * x)]
    nlinarith
  · have hx2 : (-(a / √2)) ^ 2 = a ^ 2 / 2 := by rw [neg_sq, div_pow, h2]
    rw [hx2, show a ^ 2 - a ^ 2 / 2 = (a / √2) ^ 2 by rw [div_pow, h2]; ring,
      Real.sqrt_sq (by positivity)]
    field_simp
    linear_combination -h2

/-! ## Problem 17: Ecological Ed crosses the lake -/

/-- Problem 17, the model: Ed starts at one end of a diameter of the unit circle and
rows along a chord making angle `θ ∈ [0, π/2]` with the diameter (length `2 cos θ`, at
`2` mph), then walks the remaining arc to the other end (central angle `2θ`, at `4` mph).
The total distance is `2 cos θ + 2θ` and the time is `cos θ + θ/2`.

(i) To see as much scenery as possible — the longest route — he should walk all the
way (`θ = π/2`, distance `π`). -/
theorem problem17_i :
    IsMaxValueOn (fun θ => 2 * Real.cos θ + 2 * θ) (Icc 0 (Real.pi / 2)) Real.pi := by
  refine ⟨⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, by simp; ring⟩, fun θ hθ => ?_⟩
  -- `cos θ = sin (π/2 − θ) ≤ π/2 − θ`
  have := Real.sin_le (show 0 ≤ Real.pi / 2 - θ by linarith [hθ.2])
  rw [Real.sin_pi_div_two_sub] at this
  show 2 * Real.cos θ + 2 * θ ≤ Real.pi
  linarith

/-- Problem 17(ii): the quickest crossing is also to walk all the way (`θ = π/2`,
time `π/4` hours, against `1` hour for rowing straight across).  Here
`cos θ = sin(π/2 − θ) ≥ (2/π)(π/2 − θ) ≥ (π/2 − θ)/2`. -/
theorem problem17_ii :
    IsMinValueOn (fun θ => Real.cos θ + θ / 2) (Icc 0 (Real.pi / 2)) (Real.pi / 4) := by
  refine ⟨⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], le_rfl⟩, by simp; ring⟩, fun θ hθ => ?_⟩
  have hpi := Real.pi_pos
  have h1 := Real.mul_le_sin (show 0 ≤ Real.pi / 2 - θ by linarith [hθ.2])
    (show Real.pi / 2 - θ ≤ Real.pi / 2 by linarith [hθ.1])
  rw [Real.sin_pi_div_two_sub] at h1
  have h2 : (Real.pi / 2 - θ) / 2 ≤ 2 / Real.pi * (Real.pi / 2 - θ) := by
    have hk : 1 / 2 ≤ 2 / Real.pi := by rw [le_div_iff₀ hpi]; linarith [Real.pi_le_four]
    have := mul_le_mul_of_nonneg_right hk (show 0 ≤ Real.pi / 2 - θ by linarith [hθ.2])
    linarith
  show Real.pi / 4 ≤ Real.cos θ + θ / 2
  linarith

/-- Problem 17, a complement: the *slowest* route rows along the chord at `θ = π/6`,
taking `√3/2 + π/12` hours (by the Mean Value Theorem, `cos θ ≤ cos(π/6) − (θ − π/6)/2`). -/
theorem problem17_slowest :
    IsMaxValueOn (fun θ => Real.cos θ + θ / 2) (Icc 0 (Real.pi / 2)) (√3 / 2 + Real.pi / 12) := by
  have hpi := Real.pi_pos
  refine ⟨⟨Real.pi / 6, ⟨by linarith, by linarith⟩, by simp [Real.cos_pi_div_six]; ring⟩,
    fun θ hθ => ?_⟩
  show Real.cos θ + θ / 2 ≤ √3 / 2 + Real.pi / 12
  rw [← Real.cos_pi_div_six]
  rcases lt_trichotomy θ (Real.pi / 6) with h | h | h
  · obtain ⟨ξ, hξ, e⟩ := mvt_global Bridge.hasDeriv_cos h
    have : Real.sin ξ < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hξ.1, hθ.1]) (by linarith) hξ.2
    nlinarith [hξ.1, hξ.2]
  · rw [h]; linarith
  · obtain ⟨ξ, hξ, e⟩ := mvt_global Bridge.hasDeriv_cos h
    have : 1 / 2 < Real.sin ξ := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [hξ.2, hθ.2]) hξ.1
    nlinarith [hξ.1, hξ.2]

/-! ## Problem 18: the shortest crease -/

/-- Problem 18: the page occupies `0 ≤ X ≤ α`, `Y ≥ 0`, and the corner `(α, 0)` is folded
along the crease from `(α − x, 0)` to `(α, y)` so that it lands on the left edge at
`(0, t)`.  Folding preserves distances from the ends of the crease, which gives the two
displayed equations.  Then the crease has length `√(x² + y²) = √(2x³/(2x − α))`, which is
at least `3√3 α/4`; this length is attained (at `x = 3α/4`). -/
theorem problem18 {α : ℝ} (hα : 0 < α) :
    (∀ x y t : ℝ, 0 < x → 0 < y → 0 < t → (α - x) ^ 2 + t ^ 2 = x ^ 2 →
      α ^ 2 + (y - t) ^ 2 = y ^ 2 → 3 * √3 * α / 4 ≤ √(x ^ 2 + y ^ 2)) ∧
    ∃ x y t : ℝ, 0 < x ∧ x ≤ α ∧ 0 < y ∧ 0 < t ∧ (α - x) ^ 2 + t ^ 2 = x ^ 2 ∧
      α ^ 2 + (y - t) ^ 2 = y ^ 2 ∧ √(x ^ 2 + y ^ 2) = 3 * √3 * α / 4 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro x y t hx hy ht e1 e2
    -- `t² = α(2x − α)` and `y = αx/t`
    have ht2 : t ^ 2 = α * (2 * x - α) := by linarith
    have hpos : 0 < 2 * x - α := by
      by_contra h; push_neg at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hα.le h, sq_pos_of_pos ht]
    have hyt : y * t = α * x := by
      have : α ^ 2 + t ^ 2 = 2 * y * t := by linarith
      rw [ht2] at this; linarith
    -- `(x² + y²)(2x − α) = 2x³`
    have hL : (x ^ 2 + y ^ 2) * (2 * x - α) = 2 * x ^ 3 := by
      have : y ^ 2 * (α * (2 * x - α)) = α ^ 2 * x ^ 2 := by rw [← ht2, ← mul_pow, hyt]; ring
      nlinarith
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [show (3 * √3 * α / 4) ^ 2 = 27 * α ^ 2 / 16 by rw [div_pow, mul_pow, mul_pow, h3]; ring]
    -- `32x³ − 54α²x + 27α³ = (4x − 3α)²(2x + 3α)`
    have key : 27 * α ^ 2 / 16 * (2 * x - α) ≤ 2 * x ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (4 * x - 3 * α)) (show 0 ≤ 2 * x + 3 * α by positivity)]
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hpos]
  · refine ⟨3 * α / 4, 3 * √2 * α / 4, α / √2, by positivity, by linarith, by positivity,
      by positivity, ?_, ?_, ?_⟩
    · rw [div_pow, h2]; ring
    · have k : α / √2 = α * √2 / 2 := by
        rw [div_eq_iff (by positivity)]; linear_combination (-α / 2) * h2
      rw [k]; linear_combination (-(α ^ 2) / 2) * h2
    · rw [show (3 * α / 4) ^ 2 + (3 * √2 * α / 4) ^ 2 = (3 * √3 * α / 4) ^ 2 by
        linear_combination (9 * α ^ 2 / 16) * h2 - (9 * α ^ 2 / 16) * h3]
      exact Real.sqrt_sq (by positivity)

/-! ## Problem 26 -/

/-- Problem 26: if `f' ≥ M > 0` on `[0, 1]`, there is an interval of length `1/4` in
`[0, 1]` on which `|f| ≥ M/4`.  (If `f(1/2) ≥ 0` take `[3/4, 1]`, otherwise `[0, 1/4]`.) -/
theorem problem26 {f f' : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAtPoint f x (f' x)) (hf' : ∀ x ∈ Icc (0:ℝ) 1, M ≤ f' x) :
    ∃ a, Icc a (a + 1 / 4) ⊆ Icc 0 1 ∧ ∀ x ∈ Icc a (a + 1 / 4), M / 4 ≤ |f x| := by
  rcases le_or_gt 0 (f (1 / 2)) with h | h
  · refine ⟨3 / 4, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx => ?_⟩
    have := problem25_a (f := f) (a := 1 / 2) (b := x) (by linarith [hx.1])
      (fun y hy => hd y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩)
      (fun y hy => hf' y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩)
    rw [abs_of_nonneg (by nlinarith [hx.1])]
    nlinarith [hx.1]
  · refine ⟨0, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun x hx => ?_⟩
    have := problem25_a (f := f) (a := x) (b := 1 / 2) (by linarith [hx.2])
      (fun y hy => hd y ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩)
      (fun y hy => hf' y ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩)
    rw [abs_of_neg (by nlinarith [hx.2])]
    nlinarith [hx.2]

/-! ## Problem 31(c): if `f` and `f''` have limits at `∞`, then `f'' → 0` -/

/-- The heart of Problem 31(c): the limit of `f''` cannot be positive. -/
theorem pM_31c_pos {f f' f'' : ℝ → ℝ} {L M : ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hd' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hf : ApproachesAtTop f L)
    (hf'' : ApproachesAtTop f'' M) : ¬ 0 < M := by
  intro hM
  obtain ⟨N₁, hN₁⟩ := hf'' (M / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hf 1 one_pos
  set u := max N₁ N₂ + 1 with hu
  have hu1 : N₁ < u := by rw [hu]; linarith [le_max_left N₁ N₂]
  have hu2 : N₂ < u := by rw [hu]; linarith [le_max_right N₁ N₂]
  -- `f'' ≥ M/2` from `u` on, so `f'` grows at least linearly ...
  have hge : ∀ y, u ≤ y → M / 2 ≤ f'' y := fun y hy => by
    have := abs_lt.mp (hN₁ y (by linarith)); linarith [this.1]
  have hK : 0 ≤ 2 / M * (|f' u| + 1) := by positivity
  set x₀ := u + 2 / M * (|f' u| + 1) with hx₀
  have hf'big : ∀ y, x₀ ≤ y → 1 ≤ f' y := by
    intro y hy
    have h25 := problem25_a (f := f') (a := u) (b := y) (by linarith) (fun t _ => hd' t)
      (fun t ht => hge t ht.1)
    have h1 : |f' u| + 1 ≤ M / 2 * (y - u) := by
      have : 2 / M * (|f' u| + 1) ≤ y - u := by linarith
      calc |f' u| + 1 = M / 2 * (2 / M * (|f' u| + 1)) := by field_simp
        _ ≤ M / 2 * (y - u) := mul_le_mul_of_nonneg_left this (by positivity)
    linarith [neg_abs_le (f' u)]
  -- ... and then `f` grows by at least `3` on `[x₀, x₀ + 3]`, against `|f − L| < 1`
  have h3 := problem25_a (f := f) (a := x₀) (b := x₀ + 3) (by linarith) (fun t _ => hd t)
    (fun t ht => hf'big t ht.1)
  have a1 := abs_lt.mp (hN₂ x₀ (by linarith))
  have a2 := abs_lt.mp (hN₂ (x₀ + 3) (by linarith))
  linarith

/-- Problem 31(c): if `lim_{x→∞} f(x)` and `lim_{x→∞} f''(x)` both exist, then
`lim_{x→∞} f''(x) = 0`. -/
theorem problem31_c {f f' f'' : ℝ → ℝ} {L M : ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x))
    (hd' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hf : ApproachesAtTop f L)
    (hf'' : ApproachesAtTop f'' M) : M = 0 := by
  rcases lt_trichotomy M 0 with h | h | h
  · -- apply the positive case to `−f`
    exfalso
    refine pM_31c_pos (f := fun x => -f x) (f' := fun x => -f' x) (f'' := fun x => -f'' x)
      (L := -L) (M := -M) (fun x => neg_deriv (hd x)) (fun x => neg_deriv (hd' x)) ?_ ?_ (by linarith)
    · intro ε hε
      obtain ⟨N, hN⟩ := hf ε hε
      exact ⟨N, fun x hx => by rw [show -f x - -L = -(f x - L) by ring, abs_neg]; exact hN x hx⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := hf'' ε hε
      exact ⟨N, fun x hx => by rw [show -f'' x - -M = -(f'' x - M) by ring, abs_neg]; exact hN x hx⟩
  · exact h
  · exact absurd h (pM_31c_pos hd hd' hf hf'')

/-! ## Problem 38(b): `2x² − x sin x − cos² x = 0` for exactly two numbers -/

/-- Problem 38(b): `f(x) = 2x² − x sin x − cos² x` vanishes for precisely two numbers,
`±c`.  (`f` is even, `f(0) = −1 < 0 < f(1)`, and for `x > 0`,
`f'(x) = 4x − sin x − x cos x + 2 sin x cos x > 4x − x − x − 2x = 0`.) -/
theorem problem38_b :
    ∃ c > 0, ∀ x : ℝ, 2 * x ^ 2 - x * Real.sin x - Real.cos x ^ 2 = 0 ↔ x = c ∨ x = -c := by
  set g : ℝ → ℝ := fun x => 2 * x ^ 2 - x * Real.sin x - Real.cos x ^ 2 with hg
  have hd : ∀ x, HasDerivAtPoint g x
      (4 * x - (Real.sin x + x * Real.cos x) + 2 * Real.cos x * Real.sin x) := fun x =>
    Bridge.of_hasDerivAt (((((hasDerivAt_pow 2 x).const_mul 2).sub
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x))).sub
      ((Real.hasDerivAt_cos x).pow 2)).congr_deriv (by simp; ring))
  have hpos : ∀ x, 0 < x →
      0 < 4 * x - (Real.sin x + x * Real.cos x) + 2 * Real.cos x * Real.sin x := by
    intro x hx
    have hs1 := Real.sin_lt hx
    have hs2 : -x ≤ Real.sin x := by
      rcases lt_or_ge x 1 with h | h
      · have := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three]); linarith
      · linarith [Real.neg_one_le_sin x]
    have hc1 := Real.cos_le_one x
    have hc2 := Real.neg_one_le_cos x
    nlinarith [mul_nonneg (show 0 ≤ x + Real.sin x by linarith) (show 0 ≤ 1 + Real.cos x by linarith),
      mul_nonneg (show 0 ≤ x - Real.sin x by linarith) (show 0 ≤ 1 - Real.cos x by linarith),
      mul_le_mul_of_nonneg_left hc1 hx.le]
  have hmono : ∀ u v, 0 ≤ u → u < v → g u < g v := by
    intro u v hu huv
    obtain ⟨ξ, hξ, hgξ⟩ := mvt_global hd huv
    have := mul_pos (hpos ξ (by linarith [hξ.1])) (sub_pos.mpr huv)
    linarith
  have hg0 : g 0 < 0 := by simp [hg]
  have hg1 : 0 < g 1 := by
    have h1 : Real.sin 1 < 1 := by simpa using Real.sin_lt (show (0:ℝ) < 1 by norm_num)
    have h2 : Real.cos 1 ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one 1
    simp only [hg]; linarith
  obtain ⟨c, hc, hgc⟩ := Chapter07.theorem4 (by norm_num : (0:ℝ) < 1)
    (fun y _ => Chapter09.theorem1 ⟨_, hd y⟩) ⟨hg0, hg1⟩
  have heven : ∀ x, g (-x) = g x := fun x => by simp [hg]
  refine ⟨c, hc.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hgx : g x = 0 := hx
    have habs : g |x| = 0 := by
      rcases abs_choice x with h | h <;> rw [h]
      · exact hgx
      · rw [heven]; exact hgx
    have : |x| = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmono _ _ (abs_nonneg x) h
        have hgc' : g c = 0 := hgc
        linarith
      · have := hmono _ _ hc.1.le h
        have hgc' : g c = 0 := hgc
        linarith
    rcases abs_choice x with h | h
    · left; linarith
    · right; linarith
  · rcases hx with rfl | rfl
    · exact hgc
    · show g (-c) = 0
      rw [heven]; exact hgc

/-! ## Problem 39(b): the acceleration must somewhere exceed `4` -/

/-- Functions agreeing near `x` have the same derivative there. -/
theorem pM_deriv_eq_of_agree {f g : ℝ → ℝ} {x δ d e : ℝ} (hδ : 0 < δ)
    (heq : ∀ t, |t - x| < δ → f t = g t) (hf : HasDerivAtPoint f x d)
    (hg : HasDerivAtPoint g x e) : d = e := by
  refine Chapter09.deriv_unique (Chapter05.problem11 hδ (fun h _ hh => ?_) hf) hg
  rw [sub_zero] at hh
  show (f (x + h) - f x) / h = (g (x + h) - g x) / h
  rw [heq (x + h) (by rwa [add_sub_cancel_left]), heq x (by rw [sub_self, abs_zero]; exact hδ)]

/-- Problem 39(b): under the hypotheses of 39(a), in fact `|f''(x)| > 4` for some `x` in
`[0, 1]`.  If `|f''| ≤ 4` on `[0, 1]`, the argument of (a) forces `f(x) = 2x²` on
`[0, 1/2]` and `f(x) = 1 − 2(1 − x)²` on `[1/2, 1]`, so `f'(x) = 2 − 4|x − 1/2|` near
`1/2`, which is not differentiable at `1/2`. -/
theorem problem39_b {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h0' : f' 0 = 0) (h1' : f' 1 = 0) : ∃ x ∈ Icc (0:ℝ) 1, 4 < |f'' x| := by
  by_contra hno
  push_neg at hno
  have hb : ∀ x ∈ Icc (0:ℝ) 1, -4 ≤ f'' x ∧ f'' x ≤ 4 := fun x hx => abs_le.mp (hno x hx)
  have hA : ∀ x ∈ Icc (0:ℝ) 1, f' x ≤ 4 * x := fun x hx => by
    have := problem25_b (f := f') (a := 0) (b := x) hx.1 (fun t _ => hf' t)
      (fun t ht => (hb t ⟨ht.1, ht.2.trans hx.2⟩).2)
    rw [h0'] at this; linarith
  have hB : ∀ x ∈ Icc (0:ℝ) 1, f' x ≤ 4 * (1 - x) := fun x hx => by
    have := problem25_a (f := f') (a := x) (b := 1) hx.2 (fun t _ => hf' t)
      (fun t ht => (hb t ⟨hx.1.trans ht.1, ht.2⟩).1)
    rw [h1'] at this; linarith
  have hq : ∀ x, HasDerivAtPoint (fun t => 2 * t ^ 2 - f t) x (4 * x - f' x) := fun x =>
    sub_deriv (Bridge.of_hasDerivAt (((hasDerivAt_pow 2 x).const_mul 2).congr_deriv
      (by norm_num; ring))) (hf x)
  have hk : ∀ x, HasDerivAtPoint (fun t => f t + 2 * (1 - t) ^ 2) x (f' x + -4 * (1 - x)) :=
    fun x => Chapter10.theorem3 (hf x) (Bridge.of_hasDerivAt
      ((((hasDerivAt_id' x).const_sub 1).pow 2).const_mul 2 |>.congr_deriv (by norm_num; ring)))
  -- `2x² − f` increases and `f + 2(1 − x)²` decreases on `[0, 1]`
  have hqmono : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → 2 * u ^ 2 - f u ≤ 2 * v ^ 2 - f v := by
    intro u v hu huv hv
    have := problem25_a (f := fun t => 2 * t ^ 2 - f t) (a := u) (b := v) (M := 0) huv
      (fun t _ => hq t) (fun t ht => by linarith [hA t ⟨hu.trans ht.1, ht.2.trans hv⟩])
    simpa using this
  have hkmono : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      f v + 2 * (1 - v) ^ 2 ≤ f u + 2 * (1 - u) ^ 2 := by
    intro u v hu huv hv
    have := problem25_b (f := fun t => f t + 2 * (1 - t) ^ 2) (a := u) (b := v) (M := 0) huv
      (fun t _ => hk t) (fun t ht => by linarith [hB t ⟨hu.trans ht.1, ht.2.trans hv⟩])
    simpa using this
  have hhalf1 := hqmono 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  have hhalf2 := hkmono (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  rw [h0] at hhalf1
  rw [h1] at hhalf2
  -- so `f = 2x²` on `[0, 1/2]` and `f = 1 − 2(1 − x)²` on `[1/2, 1]`
  have hL : ∀ x ∈ Icc (0:ℝ) (1 / 2), f x = 2 * x ^ 2 := fun x hx => by
    have a1 := hqmono 0 x le_rfl hx.1 (by linarith [hx.2])
    have a2 := hqmono x (1 / 2) hx.1 hx.2 (by norm_num)
    rw [h0] at a1
    nlinarith
  have hR : ∀ x ∈ Icc (1 / 2 : ℝ) 1, f x = 1 - 2 * (1 - x) ^ 2 := fun x hx => by
    have a1 := hkmono (1 / 2) x (by norm_num) hx.1 hx.2
    have a2 := hkmono x 1 (by linarith [hx.1]) hx.2 le_rfl
    rw [h1] at a2
    nlinarith
  -- hence `f'(x) = 2 − 4h` at `x = 1/2 ± h` for `0 < h < 1/2`
  have hfL : ∀ h, 0 < h → h < 1 / 2 → f' (1 / 2 - h) = 2 - 4 * h := by
    intro h hh0 hh1
    have e := pM_deriv_eq_of_agree (x := 1 / 2 - h) (δ := min (1 / 2 - h) h) (lt_min (by linarith) hh0)
      (f := f) (g := fun t => 2 * t ^ 2) (fun t ht => hL t ⟨by
        have := (abs_lt.mp ht).1; linarith [min_le_left (1 / 2 - h) h], by
        have := (abs_lt.mp ht).2; linarith [min_le_right (1 / 2 - h) h]⟩)
      (hf _) (Bridge.of_hasDerivAt ((hasDerivAt_pow 2 (1 / 2 - h)).const_mul 2))
    rw [e]; norm_num; ring
  have hfR : ∀ h, 0 < h → h < 1 / 2 → f' (1 / 2 + h) = 2 - 4 * h := by
    intro h hh0 hh1
    have e := pM_deriv_eq_of_agree (x := 1 / 2 + h) (δ := min (1 / 2 - h) h) (lt_min (by linarith) hh0)
      (f := f) (g := fun t => 1 - 2 * (1 - t) ^ 2) (fun t ht => hR t ⟨by
        have := (abs_lt.mp ht).1; linarith [min_le_right (1 / 2 - h) h], by
        have := (abs_lt.mp ht).2; linarith [min_le_left (1 / 2 - h) h]⟩)
      (hf _) (Bridge.of_hasDerivAt ((((hasDerivAt_id' (1 / 2 + h)).const_sub 1).pow 2).const_mul 2
        |>.const_sub 1))
    rw [e]; norm_num; ring
  -- the difference quotients of `f'` at `1/2` are `D/h − 4` and `4 − D/h` with `D = 2 − f'(1/2)`
  obtain ⟨δ, hδ, hQ⟩ := hf' (1 / 2) 1 one_pos
  set h := min δ (1 / 4) / 2 with hh
  have hh0 : 0 < h := by positivity
  have hhδ : h < δ := by have := min_le_left δ (1 / 4); linarith
  have hh4 : h ≤ 1 / 8 := by have := min_le_right δ (1 / 4); linarith
  set D := 2 - f' (1 / 2)
  have q : ∀ k, 0 < k → k ≤ h → |D / k - 4 - f'' (1 / 2)| < 1 ∧ |4 - D / k - f'' (1 / 2)| < 1 := by
    intro k hk0 hkh
    have p1 : |(f' (1 / 2 + k) - f' (1 / 2)) / k - f'' (1 / 2)| < 1 :=
      hQ k (by rw [sub_zero, abs_of_pos hk0]; exact hk0) (by rw [sub_zero, abs_of_pos hk0]; linarith)
    have p2 : |(f' (1 / 2 + -k) - f' (1 / 2)) / -k - f'' (1 / 2)| < 1 :=
      hQ (-k) (by rw [sub_zero, abs_neg, abs_of_pos hk0]; exact hk0)
        (by rw [sub_zero, abs_neg, abs_of_pos hk0]; linarith)
    rw [hfR k hk0 (by linarith)] at p1
    rw [show (1:ℝ) / 2 + -k = 1 / 2 - k by ring, hfL k hk0 (by linarith)] at p2
    constructor
    · convert p1 using 2; field_simp; ring
    · convert p2 using 2; field_simp; ring
  obtain ⟨q1, q2⟩ := q h hh0 le_rfl
  obtain ⟨q3, q4⟩ := q (h / 2) (by positivity) (by linarith)
  have r1 := abs_lt.mp q1
  have r2 := abs_lt.mp q2
  have r3 := abs_lt.mp q3
  have r4 := abs_lt.mp q4
  rw [show D / (h / 2) = 2 * (D / h) by field_simp] at r3 r4
  linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2]

/-! ## Problem 55(b): `f'` cannot tend to `±∞` at a point -/

/-- Darboux's Theorem in the decreasing direction. -/
theorem pM_darboux_dec {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hc : f' b < c ∧ c < f' a) :
    ∃ x ∈ Ioo a b, f' x = c := by
  obtain ⟨x, hx, h⟩ := problem54_c (f := fun t => -f t) (f' := fun t => -f' t) (c := -c) hab
    (fun x hx => neg_deriv (hd x hx)) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  exact ⟨x, hx, by linarith [show -f' x = -c from h]⟩

/-- Problem 55(b): if `f` is differentiable on an interval around `a`, then `f'(x)`
cannot tend to `∞` as `x → a⁺` (Spivak's hypothesis that `f'` is discontinuous at `a`
is not even needed).  The proof uses Darboux's Theorem (`problem54_c`). -/
theorem problem55_b_above_top {f f' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ x, |x - a| < δ₀ → HasDerivAtPoint f x (f' x)) :
    ¬ ApproachesInfinityAbove f' a := by
  intro hinf
  obtain ⟨δ, hδ, hN⟩ := hinf (f' a + 1)
  set x₁ := a + min δ δ₀ / 2 with hx₁def
  have hm : 0 < min δ δ₀ := lt_min hδ hδ₀
  have hmδ := min_le_left δ δ₀
  have hmδ₀ := min_le_right δ δ₀
  have hdI : ∀ x ∈ Icc a x₁, HasDerivAtPoint f x (f' x) := fun x hx =>
    hd x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hx₁ := hN x₁ (by linarith) (by linarith)
  obtain ⟨ξ, hξ, hξc⟩ := problem54_c (c := f' a + 1 / 2) (by linarith) hdI ⟨by linarith, by linarith⟩
  have := hN ξ (by linarith [hξ.1]) (by linarith [hξ.2])
  linarith

/-- Problem 55(b): ... nor to `−∞` as `x → a⁺` ... -/
theorem problem55_b_above_bot {f f' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ x, |x - a| < δ₀ → HasDerivAtPoint f x (f' x)) :
    ¬ ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < x - a → x - a < δ → f' x < N := by
  intro hinf
  obtain ⟨δ, hδ, hN⟩ := hinf (f' a - 1)
  set x₁ := a + min δ δ₀ / 2 with hx₁def
  have hm : 0 < min δ δ₀ := lt_min hδ hδ₀
  have hmδ := min_le_left δ δ₀
  have hmδ₀ := min_le_right δ δ₀
  have hdI : ∀ x ∈ Icc a x₁, HasDerivAtPoint f x (f' x) := fun x hx =>
    hd x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hx₁ := hN x₁ (by linarith) (by linarith)
  obtain ⟨ξ, hξ, hξc⟩ := pM_darboux_dec (c := f' a - 1 / 2) (by linarith) hdI ⟨by linarith, by linarith⟩
  have := hN ξ (by linarith [hξ.1]) (by linarith [hξ.2])
  linarith

/-- Problem 55(b): ... nor to `∞` as `x → a⁻` ... -/
theorem problem55_b_below_top {f f' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ x, |x - a| < δ₀ → HasDerivAtPoint f x (f' x)) :
    ¬ ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < a - x → a - x < δ → N < f' x := by
  intro hinf
  obtain ⟨δ, hδ, hN⟩ := hinf (f' a + 1)
  set x₁ := a - min δ δ₀ / 2 with hx₁def
  have hm : 0 < min δ δ₀ := lt_min hδ hδ₀
  have hmδ := min_le_left δ δ₀
  have hmδ₀ := min_le_right δ δ₀
  have hdI : ∀ x ∈ Icc x₁ a, HasDerivAtPoint f x (f' x) := fun x hx =>
    hd x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hx₁ := hN x₁ (by linarith) (by linarith)
  obtain ⟨ξ, hξ, hξc⟩ := pM_darboux_dec (c := f' a + 1 / 2) (by linarith) hdI ⟨by linarith, by linarith⟩
  have := hN ξ (by linarith [hξ.2]) (by linarith [hξ.1])
  linarith

/-- Problem 55(b): ... nor to `−∞` as `x → a⁻`. -/
theorem problem55_b_below_bot {f f' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hd : ∀ x, |x - a| < δ₀ → HasDerivAtPoint f x (f' x)) :
    ¬ ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < a - x → a - x < δ → f' x < N := by
  intro hinf
  obtain ⟨δ, hδ, hN⟩ := hinf (f' a - 1)
  set x₁ := a - min δ δ₀ / 2 with hx₁def
  have hm : 0 < min δ δ₀ := lt_min hδ hδ₀
  have hmδ := min_le_left δ δ₀
  have hmδ₀ := min_le_right δ δ₀
  have hdI : ∀ x ∈ Icc x₁ a, HasDerivAtPoint f x (f' x) := fun x hx =>
    hd x (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hx₁ := hN x₁ (by linarith) (by linarith)
  obtain ⟨ξ, hξ, hξc⟩ := problem54_c (c := f' a - 1 / 2) (by linarith) hdI ⟨by linarith, by linarith⟩
  have := hN ξ (by linarith [hξ.2]) (by linarith [hξ.1])
  linarith

/-! ## Problem 57(b): `xⁿ + yⁿ = (x + y)ⁿ` for odd `n` -/

/-- Problem 57(b): if `y ≠ 0` and `n` is odd, then `xⁿ + yⁿ = (x + y)ⁿ` only if `x = 0`
or `x = −y`.

**Correction to Spivak:** for `n = 1` the equation holds for every `x`, so `n ≥ 3` is
needed (`problem57_b_n_eq_one`). -/
theorem problem57_b {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {x y : ℝ} (hy : y ≠ 0)
    (h : x ^ n + y ^ n = (x + y) ^ n) : x = 0 ∨ x = -y := by
  set F : ℝ → ℝ := fun t => t ^ n + y ^ n - (t + y) ^ n with hF
  have hd : ∀ t, HasDerivAtPoint F t (n * t ^ (n - 1) - n * (t + y) ^ (n - 1)) := fun t =>
    Bridge.of_hasDerivAt ((((hasDerivAt_pow n t).add_const (y ^ n)).sub
      (((hasDerivAt_id' t).add_const y).pow n)).congr_deriv (by simp))
  have heven : Even (n - 1) := by rcases hn with ⟨k, hk⟩; exact ⟨k, by omega⟩
  -- the only critical point of `F` is `−y/2`
  have hcrit : ∀ t, n * t ^ (n - 1) - n * (t + y) ^ (n - 1) = 0 → t = -y / 2 := by
    intro t ht
    have hn0 : (n:ℝ) ≠ 0 := by norm_cast; omega
    have e : t ^ (n - 1) = (t + y) ^ (n - 1) := by
      have : (n:ℝ) * (t ^ (n - 1) - (t + y) ^ (n - 1)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hn0
      · linarith
    rw [← heven.pow_abs t, ← heven.pow_abs (t + y)] at e
    have e' : |t| = |t + y| := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by omega)).mp e
    rcases abs_eq_abs.mp e' with h | h
    · exact absurd (by linarith : y = 0) hy
    · linarith
  -- so `F` has no three zeros (Rolle twice)
  have hthree : ∀ u v w, u < v → v < w → F u = 0 → F v = 0 → F w = 0 → False := by
    intro u v w huv hvw hu hv hw
    obtain ⟨ξ₁, hξ₁, e₁⟩ := Chapter11.theorem3 huv (fun t _ => Chapter09.theorem1 ⟨_, hd t⟩)
      (fun t _ => hd t) (by rw [hu, hv])
    obtain ⟨ξ₂, hξ₂, e₂⟩ := Chapter11.theorem3 hvw (fun t _ => Chapter09.theorem1 ⟨_, hd t⟩)
      (fun t _ => hd t) (by rw [hv, hw])
    have := hcrit ξ₁ e₁
    have := hcrit ξ₂ e₂
    linarith [hξ₁.2, hξ₂.1]
  have hF0 : F 0 = 0 := by
    simp only [hF]; rw [zero_pow (by omega), zero_add, zero_add, sub_self]
  have hFy : F (-y) = 0 := by
    simp only [hF]; rw [Odd.neg_pow hn, neg_add_cancel, neg_add_cancel, zero_pow (by omega : n ≠ 0)]; ring
  have hFx : F x = 0 := by simp only [hF]; linarith
  by_contra hne
  push_neg at hne
  obtain ⟨hx0, hxy⟩ := hne
  have hy0 : -y ≠ 0 := neg_ne_zero.mpr hy
  rcases lt_or_gt_of_ne hx0 with h1 | h1 <;> rcases lt_or_gt_of_ne hxy with h2 | h2 <;>
    rcases lt_or_gt_of_ne hy0 with h3 | h3
  all_goals first
    | exact hthree _ _ _ h1 h3 hFx hF0 hFy
    | exact hthree _ _ _ h2 (by linarith) hFx hFy hF0
    | exact hthree _ _ _ h3 h1 hFy hF0 hFx
    | exact hthree _ _ _ (by linarith) h2 hF0 hFy hFx
    | exact hthree _ _ _ h2 h1 hFy hFx hF0
    | exact hthree _ _ _ h1 h2 hF0 hFx hFy
    | exact hthree _ _ _ h3 (by linarith) hFy hF0 hFx
    | exact hthree _ _ _ (by linarith) h1 hF0 hFy hFx
    | (exfalso; linarith)

/-- Problem 57(b) at `n = 1`: the equation `x + y = x + y` holds for every `x`. -/
theorem problem57_b_n_eq_one (x y : ℝ) : x ^ 1 + y ^ 1 = (x + y) ^ 1 := by ring

/-! ## Problem 51(b)–(d): more forms of l'Hôpital's Rule -/

/-- The Cauchy Mean Value step behind l'Hôpital's Rule from above (the argument of
`problem51_a`): if `f, g → 0` as `x → a⁺`, then for `x` just above `a`,
`g(x) ≠ 0` and `f(x)/g(x) = f'(ξ)/g'(ξ)` for some `ξ ∈ (a, x)`. -/
theorem pM_cauchy_above {f g f' g' : ℝ → ℝ} {a δ₀ : ℝ}
    (hf0 : ApproachesAbove f a 0) (hg0 : ApproachesAbove g a 0)
    (hfd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < x - a → x - a < δ₀ → g' x ≠ 0) {x : ℝ} (hx0 : 0 < x - a) (hx : x - a < δ₀) :
    g x ≠ 0 ∧ ∃ ξ ∈ Ioo a x, f x / g x = f' ξ / g' ξ := by
  have hcont : ∀ h H : ℝ → ℝ, ApproachesAbove h a 0 → (∀ x, x ≤ a → H x = 0) →
      (∀ x, a < x → H x = h x) → ContinuousAtPoint H a := by
    intro h H hh hle hgt ε hε
    obtain ⟨δ, hδ, hd⟩ := hh ε hε
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [hle a le_rfl]
    rcases le_or_gt x a with hxa | hxa
    · rw [hle x hxa, sub_zero, abs_zero]; exact hε
    · rw [hgt x hxa]
      exact hd x (by linarith) (by linarith [(abs_lt.mp hx).2])
  have hloc : ∀ h H h' : ℝ → ℝ, (∀ x, a < x → H x = h x) → ∀ x, a < x →
      HasDerivAtPoint h x (h' x) → HasDerivAtPoint H x (h' x) := by
    intro h H h' hgt x hx hd
    refine Chapter05.problem11 (show 0 < x - a by linarith) (fun t _ ht => ?_) hd
    rw [sub_zero] at ht
    have : a < x + t := by linarith [(abs_lt.mp ht).1]
    show (h (x + t) - h x) / t = (H (x + t) - H x) / t
    rw [hgt _ this, hgt x hx]
  set F : ℝ → ℝ := fun x => if x ≤ a then 0 else f x with hF
  set G : ℝ → ℝ := fun x => if x ≤ a then 0 else g x with hG
  have hFle : ∀ x, x ≤ a → F x = 0 := fun x hx => by simp [hF, hx]
  have hGle : ∀ x, x ≤ a → G x = 0 := fun x hx => by simp [hG, hx]
  have hFgt : ∀ x, a < x → F x = f x := fun x hx => by simp [hF, not_le.mpr hx]
  have hGgt : ∀ x, a < x → G x = g x := fun x hx => by simp [hG, not_le.mpr hx]
  have hax : a < x := by linarith
  have hin : ∀ y ∈ Ioo a x, 0 < y - a ∧ y - a < δ₀ := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hFd : ∀ y ∈ Ioo a x, HasDerivAtPoint F y (f' y) := fun y hy =>
    hloc f F f' hFgt y hy.1 (hfd y (hin y hy).1 (hin y hy).2)
  have hGd : ∀ y ∈ Ioo a x, HasDerivAtPoint G y (g' y) := fun y hy =>
    hloc g G g' hGgt y hy.1 (hgd y (hin y hy).1 (hin y hy).2)
  have hcontIcc : ∀ (h H h' : ℝ → ℝ), ApproachesAbove h a 0 → (∀ x, x ≤ a → H x = 0) →
      (∀ x, a < x → H x = h x) → (∀ y, 0 < y - a → y - a < δ₀ → HasDerivAtPoint h y (h' y)) →
      ContinuousOnIcc H a x := by
    intro h H h' hh hle hgt hhd y hy
    rcases eq_or_lt_of_le hy.1 with hya | hya
    · rw [← hya]; exact hcont h H hh hle hgt
    · exact Chapter09.theorem1 ⟨_, hloc h H h' hgt y hya
        (hhd y (by linarith) (by linarith [hy.2]))⟩
  have hFc := hcontIcc f F f' hf0 hFle hFgt hfd
  have hGc := hcontIcc g G g' hg0 hGle hGgt hgd
  have hgx : g x ≠ 0 := by
    intro hgx0
    obtain ⟨η, hη, hη0⟩ := Chapter11.theorem3 hax hGc hGd
      (by rw [hGle a le_rfl, hGgt x hax, hgx0])
    exact hg' η (hin η hη).1 (hin η hη).2 hη0
  obtain ⟨ξ, hξ, hC⟩ := Chapter11.theorem8 hax hFc hGc hFd hGd
  rw [hFle a le_rfl, hGle a le_rfl, hFgt x hax, hGgt x hax] at hC
  refine ⟨hgx, ξ, hξ, ?_⟩
  rw [div_eq_div_iff hgx (hg' ξ (hin ξ hξ).1 (hin ξ hξ).2)]
  linear_combination hC

/-- The same step from below, by reflecting in `a`. -/
theorem pM_cauchy_below {f g f' g' : ℝ → ℝ} {a δ₀ : ℝ}
    (hf0 : ApproachesBelow f a 0) (hg0 : ApproachesBelow g a 0)
    (hfd : ∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < a - x → a - x < δ₀ → g' x ≠ 0) {x : ℝ} (hx0 : 0 < a - x) (hx : a - x < δ₀) :
    g x ≠ 0 ∧ ∃ ξ ∈ Ioo x a, f x / g x = f' ξ / g' ξ := by
  -- `F(t) = f(2a − t)` has `F'(t) = −f'(2a − t)`
  have hrefl : ∀ (h h' : ℝ → ℝ), (∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint h x (h' x)) →
      ∀ t, 0 < t - a → t - a < δ₀ →
        HasDerivAtPoint (fun t => h (2 * a - t)) t ((fun t => -h' (2 * a - t)) t) := by
    intro h h' hd t ht1 ht2
    have := Chapter10.theorem9 (hasDeriv_linear (-1) (2 * a) t)
      (hd (-1 * t + 2 * a) (by linarith) (by linarith))
    simp only [Function.comp_def] at this
    convert this using 1
    · funext s; ring_nf
    · ring_nf
  have hlimrefl : ∀ h : ℝ → ℝ, ApproachesBelow h a 0 → ApproachesAbove (fun t => h (2 * a - t)) a 0 := by
    intro h hh ε hε
    obtain ⟨δ, hδ, hd⟩ := hh ε hε
    exact ⟨δ, hδ, fun t ht1 ht2 => hd (2 * a - t) (by linarith) (by linarith)⟩
  obtain ⟨hgx, ξ, hξ, e⟩ := pM_cauchy_above (a := a) (δ₀ := δ₀) (x := 2 * a - x)
    (hlimrefl f hf0) (hlimrefl g hg0) (hrefl f f' hfd) (hrefl g g' hgd)
    (fun t ht1 ht2 => neg_ne_zero.mpr (hg' _ (by linarith) (by linarith))) (by linarith) (by linarith)
  simp only [show 2 * a - (2 * a - x) = x by ring] at hgx e
  refine ⟨hgx, 2 * a - ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ?_⟩
  rw [e, neg_div_neg_eq]

/-- Problem 51(b), from above: if `f, g → 0` as `x → a⁺` and `f'/g' → ∞`, then
`f/g → ∞`. -/
theorem problem51_b_above {f g f' g' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesAbove f a 0) (hg0 : ApproachesAbove g a 0)
    (hfd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < x - a → x - a < δ₀ → g' x ≠ 0)
    (hlim : ApproachesInfinityAbove (fun x => f' x / g' x) a) :
    ApproachesInfinityAbove (fun x => f x / g x) a := by
  intro N
  obtain ⟨δ₁, hδ₁, hl⟩ := hlim N
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx0 hx => ?_⟩
  obtain ⟨-, ξ, hξ, hq⟩ := pM_cauchy_above hf0 hg0 hfd hgd hg' hx0
    (lt_of_lt_of_le hx (min_le_left _ _))
  show N < f x / g x
  rw [hq]
  exact hl ξ (by linarith [hξ.1]) (by linarith [hξ.2, min_le_right δ₀ δ₁])

/-- Problem 51(b), from below. -/
theorem problem51_b_below {f g f' g' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesBelow f a 0) (hg0 : ApproachesBelow g a 0)
    (hfd : ∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < a - x → a - x < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < a - x → a - x < δ₀ → g' x ≠ 0)
    (hlim : ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < a - x → a - x < δ → N < f' x / g' x) :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < a - x → a - x < δ → N < f x / g x := by
  intro N
  obtain ⟨δ₁, hδ₁, hl⟩ := hlim N
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx0 hx => ?_⟩
  obtain ⟨-, ξ, hξ, hq⟩ := pM_cauchy_below hf0 hg0 hfd hgd hg' hx0
    (lt_of_lt_of_le hx (min_le_left _ _))
  rw [hq]
  exact hl ξ (by linarith [hξ.2]) (by linarith [hξ.1, min_le_right δ₀ δ₁])

/-- Problem 51(b): if `lim_{x→a} f = lim_{x→a} g = 0` and `lim_{x→a} f'/g' = ∞`, then
`lim_{x→a} f/g = ∞` (two-sided, `ApproachesInfinity`). -/
theorem problem51_b {f g f' g' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesLimit f a 0) (hg0 : ApproachesLimit g a 0)
    (hfd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < |x - a| → |x - a| < δ₀ → g' x ≠ 0)
    (hlim : ApproachesInfinity (fun x => f' x / g' x) a) :
    ApproachesInfinity (fun x => f x / g x) a := by
  have above : ∀ {h : ℝ → ℝ} {l : ℝ}, ApproachesLimit h a l → ApproachesAbove h a l :=
    fun {h l} hh ε hε => by
      obtain ⟨δ, hδ, hd⟩ := hh ε hε
      exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_pos h1]; exact h1) (by rw [abs_of_pos h1]; exact h2)⟩
  have below : ∀ {h : ℝ → ℝ} {l : ℝ}, ApproachesLimit h a l → ApproachesBelow h a l :=
    fun {h l} hh ε hε => by
      obtain ⟨δ, hδ, hd⟩ := hh ε hε
      exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)⟩
  have ab : ∀ x, 0 < x - a → x - a < δ₀ → 0 < |x - a| ∧ |x - a| < δ₀ := fun x h1 h2 =>
    ⟨by rw [abs_of_pos h1]; exact h1, by rw [abs_of_pos h1]; exact h2⟩
  have bl : ∀ x, 0 < a - x → a - x < δ₀ → 0 < |x - a| ∧ |x - a| < δ₀ := fun x h1 h2 =>
    ⟨by rw [abs_of_neg (by linarith)]; linarith, by rw [abs_of_neg (by linarith)]; linarith⟩
  intro N
  obtain ⟨δ₁, hδ₁, h₁⟩ := problem51_b_above hδ₀ (above hf0) (above hg0)
    (fun x h1 h2 => hfd x (ab x h1 h2).1 (ab x h1 h2).2)
    (fun x h1 h2 => hgd x (ab x h1 h2).1 (ab x h1 h2).2)
    (fun x h1 h2 => hg' x (ab x h1 h2).1 (ab x h1 h2).2)
    (fun M => by
      obtain ⟨δ, hδ, hd⟩ := hlim M
      exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_pos h1]; exact h1) (by rw [abs_of_pos h1]; exact h2)⟩) N
  obtain ⟨δ₂, hδ₂, h₂⟩ := problem51_b_below hδ₀ (below hf0) (below hg0)
    (fun x h1 h2 => hfd x (bl x h1 h2).1 (bl x h1 h2).2)
    (fun x h1 h2 => hgd x (bl x h1 h2).1 (bl x h1 h2).2)
    (fun x h1 h2 => hg' x (bl x h1 h2).1 (bl x h1 h2).2)
    (fun M => by
      obtain ⟨δ, hδ, hd⟩ := hlim M
      exact ⟨δ, hδ, fun x h1 h2 => hd x (by rw [abs_of_neg (by linarith)]; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)⟩) N
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx0 hx => ?_⟩
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hx0)) with h | h
  · rw [abs_of_neg (by linarith)] at hx
    exact h₂ x (by linarith) (by linarith [min_le_right δ₁ δ₂])
  · rw [abs_of_pos (by linarith)] at hx
    exact h₁ x (by linarith) (by linarith [min_le_left δ₁ δ₂])

/-- Problem 51(b), the `−∞` case: if `f'/g' → −∞` then `f/g → −∞` (apply the `∞` case
to `−f`). -/
theorem problem51_b_neg {f g f' g' : ℝ → ℝ} {a δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf0 : ApproachesLimit f a 0) (hg0 : ApproachesLimit g a 0)
    (hfd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < |x - a| → |x - a| < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < |x - a| → |x - a| < δ₀ → g' x ≠ 0)
    (hlim : ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f' x / g' x < N) :
    ∀ N : ℝ, ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f x / g x < N := by
  have h := problem51_b (f := fun x => -f x) (f' := fun x => -f' x) hδ₀
    (fun ε hε => by
      obtain ⟨δ, hδ, hd⟩ := hf0 ε hε
      exact ⟨δ, hδ, fun x h1 h2 => by
        rw [show -f x - 0 = -(f x - 0) by ring, abs_neg]; exact hd x h1 h2⟩)
    hg0 (fun x h1 h2 => neg_deriv (hfd x h1 h2)) hgd hg'
    (fun N => by
      obtain ⟨δ, hδ, hd⟩ := hlim (-N)
      exact ⟨δ, hδ, fun x h1 h2 => by
        have := hd x h1 h2; show N < -f' x / g' x; rw [neg_div]; linarith⟩)
  intro N
  obtain ⟨δ, hδ, hd⟩ := h (-N)
  exact ⟨δ, hδ, fun x h1 h2 => by
    have : -N < -f x / g x := hd x h1 h2; rw [neg_div] at this; linarith⟩

/-- `x ↦ 1/x` turns `x → 0⁺` into `x → ∞`: the chain rule for `t ↦ f(1/t)`. -/
theorem pM_deriv_inv_comp {f f' : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hd : HasDerivAtPoint f (1 / t) (f' (1 / t))) :
    HasDerivAtPoint (fun s => f (1 / s)) t (f' (1 / t) * (-1 / t ^ 2)) := by
  have hinv : HasDerivAtPoint (fun s => 1 / s) t (-1 / t ^ 2) := by
    have := Chapter10.theorem7 (Chapter10.theorem2 t) ht
    simpa using this
  have := Chapter10.theorem9 hinv hd
  simpa [Function.comp_def] using this

/-- Problem 51(c): if `f, g → 0` as `x → ∞` and `f'/g' → l`, then `f/g → l`, via
Spivak's hint: apply 51(a) to `f(1/x)/g(1/x)` as `x → 0⁺`. -/
theorem problem51_c {f g f' g' : ℝ → ℝ} {l N₀ : ℝ}
    (hf0 : ApproachesAtTop f 0) (hg0 : ApproachesAtTop g 0)
    (hfd : ∀ x, N₀ < x → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, N₀ < x → HasDerivAtPoint g x (g' x)) (hg' : ∀ x, N₀ < x → g' x ≠ 0)
    (hlim : ApproachesAtTop (fun x => f' x / g' x) l) :
    ApproachesAtTop (fun x => f x / g x) l := by
  set N := max N₀ 1 with hN
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNpos : 0 < N := by linarith
  have hbig : ∀ t, 0 < t - 0 → t - 0 < 1 / N → N < 1 / t := by
    intro t h1 h2
    rw [sub_zero] at h1 h2
    rw [lt_div_iff₀ h1]
    rw [lt_div_iff₀ hNpos] at h2
    linarith
  have hN0 : ∀ t, 0 < t - 0 → t - 0 < 1 / N → N₀ < 1 / t := fun t h1 h2 =>
    lt_of_le_of_lt (le_max_left _ _) (hbig t h1 h2)
  have top_to_zero : ∀ {h : ℝ → ℝ} {L : ℝ}, ApproachesAtTop h L → ApproachesAbove (fun t => h (1 / t)) 0 L :=
    fun {h L} hh ε hε => by
      obtain ⟨M, hM⟩ := hh ε hε
      refine ⟨1 / (max M 1), by positivity, fun t h1 h2 => ?_⟩
      rw [sub_zero] at h1 h2
      apply hM
      have : max M 1 < 1 / t := by
        rw [lt_div_iff₀ h1]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
      linarith [le_max_left M 1]
  have h := problem51_a (f := fun t => f (1 / t)) (g := fun t => g (1 / t))
    (f' := fun t => f' (1 / t) * (-1 / t ^ 2)) (g' := fun t => g' (1 / t) * (-1 / t ^ 2))
    (a := 0) (L := l) (δ₀ := 1 / N) (by positivity) (top_to_zero hf0) (top_to_zero hg0)
    (fun t h1 h2 => pM_deriv_inv_comp (by rw [sub_zero] at h1; exact h1.ne') (hfd _ (hN0 t h1 h2)))
    (fun t h1 h2 => pM_deriv_inv_comp (by rw [sub_zero] at h1; exact h1.ne') (hgd _ (hN0 t h1 h2)))
    (fun t h1 h2 => mul_ne_zero (hg' _ (hN0 t h1 h2))
      (div_ne_zero (by norm_num) (pow_ne_zero 2 (by rw [sub_zero] at h1; exact h1.ne'))))
    (by
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := top_to_zero hlim ε hε
      refine ⟨δ, hδ, fun t h1 h2 => ?_⟩
      have hk : (-1 / t ^ 2) ≠ 0 :=
        div_ne_zero (by norm_num) (pow_ne_zero 2 (by rw [sub_zero] at h1; exact h1.ne'))
      show |f' (1 / t) * (-1 / t ^ 2) / (g' (1 / t) * (-1 / t ^ 2)) - l| < ε
      rw [mul_div_mul_right _ _ hk]
      exact hd t h1 h2)
  -- back from `t → 0⁺` to `x → ∞`
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨1 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have := hd (1 / x) (by rw [sub_zero]; positivity)
    (by rw [sub_zero, div_lt_iff₀ hx0]; rw [div_lt_iff₀ hδ] at hx; linarith)
  simpa [one_div_one_div] using this

/-- Problem 51(c) at `−∞` (the "similarly" case), from the `∞` case applied to
`x ↦ f(−x)`. -/
theorem problem51_c_bot {f g f' g' : ℝ → ℝ} {l N₀ : ℝ}
    (hf0 : ApproachesAtBot f 0) (hg0 : ApproachesAtBot g 0)
    (hfd : ∀ x, x < N₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, x < N₀ → HasDerivAtPoint g x (g' x)) (hg' : ∀ x, x < N₀ → g' x ≠ 0)
    (hlim : ApproachesAtBot (fun x => f' x / g' x) l) :
    ApproachesAtBot (fun x => f x / g x) l := by
  have hrefl : ∀ (h h' : ℝ → ℝ), (∀ x, x < N₀ → HasDerivAtPoint h x (h' x)) →
      ∀ t, -N₀ < t → HasDerivAtPoint (fun t => h (-t)) t ((fun t => -h' (-t)) t) := by
    intro h h' hd t ht
    have := Chapter10.theorem9 (hasDeriv_linear (-1) 0 t) (hd (-1 * t + 0) (by linarith))
    simp only [Function.comp_def] at this
    convert this using 1
    · funext s; ring_nf
    · ring_nf
  have flip : ∀ {h : ℝ → ℝ} {L : ℝ}, ApproachesAtBot h L → ApproachesAtTop (fun t => h (-t)) L :=
    fun {h L} hh ε hε => by
      obtain ⟨M, hM⟩ := hh ε hε
      exact ⟨-M, fun t ht => hM (-t) (by linarith)⟩
  have h := problem51_c (f := fun t => f (-t)) (g := fun t => g (-t)) (N₀ := -N₀) (l := l)
    (flip hf0) (flip hg0) (hrefl f f' hfd) (hrefl g g' hgd)
    (fun t ht => neg_ne_zero.mpr (hg' _ (by linarith)))
    (by
      intro ε hε
      obtain ⟨M, hM⟩ := flip hlim ε hε
      exact ⟨M, fun t ht => by
        show |-f' (-t) / -g' (-t) - l| < ε
        rw [neg_div_neg_eq]; exact hM t ht⟩)
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  exact ⟨-M, fun x hx => by
    have := hM (-x) (by linarith)
    simpa using this⟩

/-- Problem 51(d): if `f, g → 0` as `x → ∞` and `f'/g' → ∞`, then `f/g → ∞`. -/
theorem problem51_d {f g f' g' : ℝ → ℝ} {N₀ : ℝ}
    (hf0 : ApproachesAtTop f 0) (hg0 : ApproachesAtTop g 0)
    (hfd : ∀ x, N₀ < x → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, N₀ < x → HasDerivAtPoint g x (g' x)) (hg' : ∀ x, N₀ < x → g' x ≠ 0)
    (hlim : ∀ M : ℝ, ∃ N, ∀ x, N < x → M < f' x / g' x) :
    ∀ M : ℝ, ∃ N, ∀ x, N < x → M < f x / g x := by
  set N := max N₀ 1 with hN
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNpos : 0 < N := by linarith
  have hN0 : ∀ t, 0 < t - 0 → t - 0 < 1 / N → N₀ < 1 / t := by
    intro t h1 h2
    rw [sub_zero] at h1 h2
    have : N < 1 / t := by
      rw [lt_div_iff₀ h1]; rw [lt_div_iff₀ hNpos] at h2; linarith
    exact lt_of_le_of_lt (le_max_left _ _) this
  have top_to_zero : ∀ {h : ℝ → ℝ} {L : ℝ}, ApproachesAtTop h L → ApproachesAbove (fun t => h (1 / t)) 0 L :=
    fun {h L} hh ε hε => by
      obtain ⟨M, hM⟩ := hh ε hε
      refine ⟨1 / (max M 1), by positivity, fun t h1 h2 => ?_⟩
      rw [sub_zero] at h1 h2
      apply hM
      have : max M 1 < 1 / t := by
        rw [lt_div_iff₀ h1]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
      linarith [le_max_left M 1]
  have h := problem51_b_above (f := fun t => f (1 / t)) (g := fun t => g (1 / t))
    (f' := fun t => f' (1 / t) * (-1 / t ^ 2)) (g' := fun t => g' (1 / t) * (-1 / t ^ 2))
    (a := 0) (δ₀ := 1 / N) (by positivity) (top_to_zero hf0) (top_to_zero hg0)
    (fun t h1 h2 => pM_deriv_inv_comp (by rw [sub_zero] at h1; exact h1.ne') (hfd _ (hN0 t h1 h2)))
    (fun t h1 h2 => pM_deriv_inv_comp (by rw [sub_zero] at h1; exact h1.ne') (hgd _ (hN0 t h1 h2)))
    (fun t h1 h2 => mul_ne_zero (hg' _ (hN0 t h1 h2))
      (div_ne_zero (by norm_num) (pow_ne_zero 2 (by rw [sub_zero] at h1; exact h1.ne'))))
    (by
      intro M
      obtain ⟨K, hK⟩ := hlim M
      refine ⟨1 / (max K 1), by positivity, fun t h1 h2 => ?_⟩
      rw [sub_zero] at h1 h2
      have hk : (-1 / t ^ 2) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 h1.ne')
      show M < f' (1 / t) * (-1 / t ^ 2) / (g' (1 / t) * (-1 / t ^ 2))
      rw [mul_div_mul_right _ _ hk]
      apply hK
      have : max K 1 < 1 / t := by
        rw [lt_div_iff₀ h1]; rw [lt_div_iff₀ (by positivity)] at h2; linarith
      linarith [le_max_left K 1])
  intro M
  obtain ⟨δ, hδ, hd⟩ := h M
  refine ⟨1 / δ, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have := hd (1 / x) (by rw [sub_zero]; positivity)
    (by rw [sub_zero, div_lt_iff₀ hx0]; rw [div_lt_iff₀ hδ] at hx; linarith)
  simpa [one_div_one_div] using this

/-! ## Problem 53: a few more cases of l'Hôpital's Rule, from Problem 52 -/

/-- Problem 53, case `[∞], {∞}, (∞)`: if `f, g → ∞` as `x → ∞` and `f'/g' → ∞`, then
`f/g → ∞`.  (Problem 52 applied to `g/f` gives `g/f → 0`, and `f/g > 0` eventually.) -/
theorem problem53_top_top {f g f' g' : ℝ → ℝ} {N₀ : ℝ}
    (hf : ∀ M, ∃ N, ∀ x, N < x → M < f x) (hg : ∀ M, ∃ N, ∀ x, N < x → M < g x)
    (hfd : ∀ x, N₀ < x → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, N₀ < x → HasDerivAtPoint g x (g' x))
    (hlim : ∀ M : ℝ, ∃ N, ∀ x, N < x → M < f' x / g' x) :
    ∀ M : ℝ, ∃ N, ∀ x, N < x → M < f x / g x := by
  obtain ⟨N₁, hN₁⟩ := hlim 1
  set N₂ := max N₀ N₁ with hN₂
  have hf'0 : ∀ x, N₂ < x → f' x ≠ 0 := fun x hx h0 => by
    have := hN₁ x (lt_of_le_of_lt (le_max_right _ _) hx); rw [h0, zero_div] at this; linarith
  have h52 := problem52 (f := g) (g := f) (f' := g') (g' := f') (l := 0) (N₀ := N₂) hg hf
    (fun x hx => hgd x (lt_of_le_of_lt (le_max_left _ _) hx))
    (fun x hx => hfd x (lt_of_le_of_lt (le_max_left _ _) hx)) hf'0
    (by
      intro ε hε
      obtain ⟨N, hN⟩ := hlim (1 / ε)
      refine ⟨max N 0, fun x hx => ?_⟩
      have h1 := hN x (lt_of_le_of_lt (le_max_left _ _) hx)
      have hpos : 0 < f' x / g' x := lt_trans (by positivity) h1
      show |g' x / f' x - 0| < ε
      rw [sub_zero, show g' x / f' x = 1 / (f' x / g' x) by rw [one_div_div],
        abs_of_pos (by positivity), div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hε] at h1
      linarith)
  intro M
  set K := max M 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  obtain ⟨N₃, hN₃⟩ := h52 (1 / K) (by positivity)
  obtain ⟨N₄, hN₄⟩ := hf 0
  obtain ⟨N₅, hN₅⟩ := hg 0
  refine ⟨max N₃ (max N₄ N₅), fun x hx => ?_⟩
  have hx3 : N₃ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx4 : N₄ < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx5 : N₅ < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfx := hN₄ x hx4
  have hgx := hN₅ x hx5
  have h := hN₃ x hx3
  rw [sub_zero, abs_of_pos (div_pos hgx hfx), div_lt_div_iff₀ hfx (by positivity)] at h
  show M < f x / g x
  rw [lt_div_iff₀ hgx]
  nlinarith [le_max_left M 1]

/-- The chain rule for `t ↦ f(a + 1/t)`. -/
theorem pM_deriv_shift_inv_comp {f f' : ℝ → ℝ} {a t : ℝ} (ht : t ≠ 0)
    (hd : HasDerivAtPoint f (a + 1 / t) (f' (a + 1 / t))) :
    HasDerivAtPoint (fun s => f (a + 1 / s)) t (f' (a + 1 / t) * (-1 / t ^ 2)) := by
  have hinv : HasDerivAtPoint (fun s => a + 1 / s) t (-1 / t ^ 2) := by
    have := Chapter10.theorem3 (Chapter09.hasDeriv_const a t)
      (Chapter10.theorem7 (Chapter10.theorem2 t) ht)
    simpa using this
  have := Chapter10.theorem9 hinv hd
  simpa [Function.comp_def] using this

/-- Problem 53, case `[a⁺], {∞}, (l)`: if `f, g → ∞` as `x → a⁺` and `f'/g' → l`, then
`f/g → l` (substitute `x = a + 1/t` in Problem 52). -/
theorem problem53_above {f g f' g' : ℝ → ℝ} {a l δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hf : ApproachesInfinityAbove f a) (hg : ApproachesInfinityAbove g a)
    (hfd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, 0 < x - a → x - a < δ₀ → HasDerivAtPoint g x (g' x))
    (hg' : ∀ x, 0 < x - a → x - a < δ₀ → g' x ≠ 0)
    (hlim : ApproachesAbove (fun x => f' x / g' x) a l) :
    ApproachesAbove (fun x => f x / g x) a l := by
  have hin : ∀ t, 1 / δ₀ < t → 0 < a + 1 / t - a ∧ a + 1 / t - a < δ₀ := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    rw [add_sub_cancel_left]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ ht0]; rw [div_lt_iff₀ hδ₀] at ht; linarith
  have toTop : ∀ {h : ℝ → ℝ}, ApproachesInfinityAbove h a →
      ∀ M, ∃ N, ∀ t, N < t → M < h (a + 1 / t) := by
    intro h hh M
    obtain ⟨δ, hδ, hd⟩ := hh M
    refine ⟨1 / δ, fun t ht => ?_⟩
    have ht0 : 0 < t := lt_trans (by positivity) ht
    exact hd _ (by rw [add_sub_cancel_left]; positivity)
      (by rw [add_sub_cancel_left, div_lt_iff₀ ht0]; rw [div_lt_iff₀ hδ] at ht; linarith)
  have h := problem52 (f := fun t => f (a + 1 / t)) (g := fun t => g (a + 1 / t))
    (f' := fun t => f' (a + 1 / t) * (-1 / t ^ 2)) (g' := fun t => g' (a + 1 / t) * (-1 / t ^ 2))
    (l := l) (N₀ := 1 / δ₀) (toTop hf) (toTop hg)
    (fun t ht => pM_deriv_shift_inv_comp (lt_trans (by positivity) ht).ne'
      (hfd _ (hin t ht).1 (hin t ht).2))
    (fun t ht => pM_deriv_shift_inv_comp (lt_trans (by positivity) ht).ne'
      (hgd _ (hin t ht).1 (hin t ht).2))
    (fun t ht => mul_ne_zero (hg' _ (hin t ht).1 (hin t ht).2)
      (div_ne_zero (by norm_num) (pow_ne_zero 2 (lt_trans (by positivity) ht).ne')))
    (by
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := hlim ε hε
      refine ⟨1 / δ, fun t ht => ?_⟩
      have ht0 : 0 < t := lt_trans (by positivity) ht
      have hk : (-1 / t ^ 2) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 ht0.ne')
      show |f' (a + 1 / t) * (-1 / t ^ 2) / (g' (a + 1 / t) * (-1 / t ^ 2)) - l| < ε
      rw [mul_div_mul_right _ _ hk]
      exact hd _ (by rw [add_sub_cancel_left]; positivity)
        (by rw [add_sub_cancel_left, div_lt_iff₀ ht0]; rw [div_lt_iff₀ hδ] at ht; linarith))
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨1 / (max N 1), by positivity, fun x hx0 hx => ?_⟩
  have hN' : N < 1 / (x - a) := by
    have : max N 1 < 1 / (x - a) := by
      rw [lt_div_iff₀ hx0]; rw [lt_div_iff₀ (by positivity)] at hx; linarith
    linarith [le_max_left N 1]
  have : |f (a + 1 / (1 / (x - a))) / g (a + 1 / (1 / (x - a))) - l| < ε := hN (1 / (x - a)) hN'
  rwa [one_div_one_div, add_sub_cancel] at this

/-- Problem 53, case `[∞], {f → −∞, g → ∞}, (l)`: then `f/g → l` (Problem 52 applied
to `−f`). -/
theorem problem53_bot_top {f g f' g' : ℝ → ℝ} {l N₀ : ℝ}
    (hf : ∀ M, ∃ N, ∀ x, N < x → f x < M) (hg : ∀ M, ∃ N, ∀ x, N < x → M < g x)
    (hfd : ∀ x, N₀ < x → HasDerivAtPoint f x (f' x))
    (hgd : ∀ x, N₀ < x → HasDerivAtPoint g x (g' x)) (hg' : ∀ x, N₀ < x → g' x ≠ 0)
    (hlim : ApproachesAtTop (fun x => f' x / g' x) l) :
    ApproachesAtTop (fun x => f x / g x) l := by
  have h := problem52 (f := fun x => -f x) (f' := fun x => -f' x) (l := -l) (N₀ := N₀)
    (fun M => by obtain ⟨N, hN⟩ := hf (-M); exact ⟨N, fun x hx => by linarith [hN x hx]⟩) hg
    (fun x hx => neg_deriv (hfd x hx)) hgd hg'
    (fun ε hε => by
      obtain ⟨N, hN⟩ := hlim ε hε
      exact ⟨N, fun x hx => by
        show |-f' x / g' x - -l| < ε
        rw [neg_div, show -(f' x / g' x) - -l = -(f' x / g' x - l) by ring, abs_neg]
        exact hN x hx⟩)
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun x hx => by
    have := hN x hx
    show |f x / g x - l| < ε
    rw [show f x / g x - l = -(-f x / g x - -l) by ring, abs_neg]
    exact this⟩

end MiscProblems

section Pathological

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Tools: local extrema on all of `ℝ` -/

/-- A local maximum point on `ℝ`, unfolded. -/
theorem pB_isLocalMax_iff {f : ℝ → ℝ} {x : ℝ} :
    IsLocalMaxPoint f univ x ↔ ∃ δ > 0, ∀ y, x - δ < y → y < x + δ → f y ≤ f x := by
  constructor
  · rintro ⟨δ, hδ, -, h⟩
    exact ⟨δ, hδ, fun y h1 h2 => h y ⟨trivial, h1, h2⟩⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, ⟨trivial, by linarith, by linarith⟩, fun y hy => h y hy.2.1 hy.2.2⟩

/-- A local minimum point on `ℝ`, unfolded. -/
theorem pB_isLocalMin_iff {f : ℝ → ℝ} {x : ℝ} :
    IsLocalMinPoint f univ x ↔ ∃ δ > 0, ∀ y, x - δ < y → y < x + δ → f x ≤ f y := by
  constructor
  · rintro ⟨δ, hδ, -, h⟩
    exact ⟨δ, hδ, fun y h1 h2 => h y ⟨trivial, h1, h2⟩⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, ⟨trivial, by linarith, by linarith⟩, fun y hy => h y hy.2.1 hy.2.2⟩

/-! ## Problem 5 -/

/-- The function of Problem 5(i): `f(x) = x` except `f(3) = 5`, `f(5) = -3`, `f(7) = 9`,
`f(9) = 7`. -/
noncomputable def pB_f5i (x : ℝ) : ℝ :=
  if x = 3 then 5 else if x = 5 then -3 else if x = 7 then 9 else if x = 9 then 7 else x

theorem pB_f5i_gen {y : ℝ} (h : y ∉ ({3, 5, 7, 9} : Set ℝ)) : pB_f5i y = y := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  simp [pB_f5i, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem pB_f5i_le {x : ℝ} (h3 : x ≠ 3) (h7 : x ≠ 7) : pB_f5i x ≤ x := by
  unfold pB_f5i
  split_ifs <;> subst_vars <;> norm_num at *

theorem pB_f5i_ge {x : ℝ} (h5 : x ≠ 5) (h9 : x ≠ 9) : x ≤ pB_f5i x := by
  unfold pB_f5i
  split_ifs <;> subst_vars <;> norm_num at *

theorem pB_avoid (a b : ℝ) (hab : a < b) : ∃ y, a < y ∧ y < b ∧ y ∉ ({3, 5, 7, 9} : Set ℝ) := by
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ :=
    ((Ioo_infinite hab).diff (toFinite ({3, 5, 7, 9} : Set ℝ))).nonempty
  exact ⟨y, h1, h2, h3⟩

/-- Problem 5(i), maxima: the local maximum points are exactly `3` and `7`. -/
theorem problem5_i_max (x : ℝ) : IsLocalMaxPoint pB_f5i univ x ↔ x = 3 ∨ x = 7 := by
  rw [pB_isLocalMax_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    by_contra hx
    push_neg at hx
    obtain ⟨y, hy1, hy2, hyS⟩ := pB_avoid x (x + δ) (by linarith)
    have := h y (by linarith) hy2
    rw [pB_f5i_gen hyS] at this
    linarith [pB_f5i_le hx.1 hx.2]
  · rintro (rfl | rfl)
    · refine ⟨1, one_pos, fun y h1 h2 => ?_⟩
      rw [show pB_f5i 3 = 5 by norm_num [pB_f5i]]
      unfold pB_f5i
      split_ifs <;> linarith
    · refine ⟨1, one_pos, fun y h1 h2 => ?_⟩
      rw [show pB_f5i 7 = 9 by norm_num [pB_f5i]]
      unfold pB_f5i
      split_ifs <;> linarith

/-- Problem 5(i), minima: the local minimum points are exactly `5` and `9`. -/
theorem problem5_i_min (x : ℝ) : IsLocalMinPoint pB_f5i univ x ↔ x = 5 ∨ x = 9 := by
  rw [pB_isLocalMin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    by_contra hx
    push_neg at hx
    obtain ⟨y, hy1, hy2, hyS⟩ := pB_avoid (x - δ) x (by linarith)
    have := h y hy1 (by linarith)
    rw [pB_f5i_gen hyS] at this
    linarith [pB_f5i_ge hx.1 hx.2]
  · rintro (rfl | rfl)
    · refine ⟨1, one_pos, fun y h1 h2 => ?_⟩
      rw [show pB_f5i 5 = -3 by norm_num [pB_f5i]]
      unfold pB_f5i
      split_ifs <;> linarith
    · refine ⟨1, one_pos, fun y h1 h2 => ?_⟩
      rw [show pB_f5i 9 = 7 by norm_num [pB_f5i]]
      unfold pB_f5i
      split_ifs <;> linarith

theorem pB_thomae_nonneg (x : ℝ) : 0 ≤ thomae x := by
  by_cases hx : Irrational x
  · rw [thomae_irrat hx]
  · simp only [Irrational, not_not, mem_range] at hx
    obtain ⟨q, rfl⟩ := hx
    rw [thomae_rat]; positivity

theorem pB_thomae_pos {x : ℝ} (hx : ¬ Irrational x) : 0 < thomae x := by
  simp only [Irrational, not_not, mem_range] at hx
  obtain ⟨q, rfl⟩ := hx
  rw [thomae_rat]
  have : (0:ℝ) < q.den := by exact_mod_cast q.pos
  positivity

/-! ## Problem 67(a) (used for Problem 5(ii)) -/

/-- Spivak's **strict maximum point** of `f` on `A`: `f x > f y` for all other `y ∈ A`. -/
def IsStrictMaxPointOn (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ≠ x → f y < f x

/-- A **local strict maximum point**: a strict maximum point on some neighbourhood. -/
def IsLocalStrictMaxPoint (f : ℝ → ℝ) (A : Set ℝ) (x : ℝ) : Prop :=
  ∃ δ > 0, IsStrictMaxPointOn f (A ∩ Ioo (x - δ) (x + δ)) x

/-- Problem 67(a): the local strict maximum points of Thomae's function are exactly the
rational numbers. -/
theorem problem67_a (x : ℝ) : IsLocalStrictMaxPoint thomae univ x ↔ ¬ Irrational x := by
  constructor
  · rintro ⟨δ, hδ, -, h⟩ hx
    obtain ⟨y, hy, h1, h2⟩ := exists_irrational_btwn (show x < x + δ by linarith)
    have := h y ⟨trivial, by linarith, h2⟩ (ne_of_gt h1)
    rw [thomae_irrat hx, thomae_irrat hy] at this
    exact lt_irrefl _ this
  · intro hx
    have hpos := pB_thomae_pos hx
    obtain ⟨δ, hδ, h⟩ := problem16_c x (thomae x) hpos
    refine ⟨δ, hδ, ⟨trivial, by linarith, by linarith⟩, fun y hy hne => ?_⟩
    have hy' : |y - x| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hy.2.2], by linarith [hy.2.1]⟩
    have : |thomae y - 0| < thomae x := h y (abs_pos.mpr (sub_ne_zero.mpr hne)) hy'
    rw [sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this

/-- Problem 5(ii), maxima: the local maximum points of Thomae's function are exactly the
rationals. -/
theorem problem5_ii_max (x : ℝ) : IsLocalMaxPoint thomae univ x ↔ ¬ Irrational x := by
  constructor
  · rintro ⟨δ, hδ, -, h⟩ hx
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have := h q ⟨trivial, by linarith, h2⟩
    rw [thomae_irrat hx] at this
    have := pB_thomae_pos (Rat.not_irrational q)
    linarith
  · intro hx
    obtain ⟨δ, hδ, hx', h⟩ := (problem67_a x).mpr hx
    refine ⟨δ, hδ, hx', fun y hy => ?_⟩
    by_cases hyx : y = x
    · rw [hyx]
    · exact (h y hy hyx).le

/-- Problem 5(ii), minima: the local minimum points of Thomae's function are exactly the
irrationals. -/
theorem problem5_ii_min (x : ℝ) : IsLocalMinPoint thomae univ x ↔ Irrational x := by
  constructor
  · rintro ⟨δ, hδ, -, h⟩
    by_contra hx
    obtain ⟨y, hy, h1, h2⟩ := exists_irrational_btwn (show x < x + δ by linarith)
    have := h y ⟨trivial, by linarith, h2⟩
    rw [thomae_irrat hy] at this
    linarith [pB_thomae_pos hx]
  · intro hx
    refine ⟨1, one_pos, ⟨trivial, by linarith, by linarith⟩, fun y _ => ?_⟩
    rw [thomae_irrat hx]
    exact pB_thomae_nonneg y

/-- The function of Problem 5(iii): `x` at rationals, `0` at irrationals. -/
noncomputable def pB_f5iii (x : ℝ) : ℝ := by
  classical exact if Irrational x then 0 else x

theorem pB_f5iii_irr {x : ℝ} (hx : Irrational x) : pB_f5iii x = 0 := by
  simp [pB_f5iii, hx]

theorem pB_f5iii_rat (q : ℚ) : pB_f5iii q = q := by
  simp [pB_f5iii, Rat.not_irrational q]

theorem pB_f5iii_rat' {x : ℝ} (hx : ¬ Irrational x) : pB_f5iii x = x := by
  simp [pB_f5iii, hx]

/-- Problem 5(iii), minima: the local minimum points are exactly the positive irrationals. -/
theorem problem5_iii_min (x : ℝ) :
    IsLocalMinPoint pB_f5iii univ x ↔ Irrational x ∧ 0 < x := by
  rw [pB_isLocalMin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    have hq := h q h1 (by linarith)
    rw [pB_f5iii_rat] at hq
    by_cases hx : Irrational x
    · rw [pB_f5iii_irr hx] at hq
      refine ⟨hx, ?_⟩
      rcases lt_or_gt_of_ne hx.ne_zero with hneg | hpos
      · linarith
      · exact hpos
    · rw [pB_f5iii_rat' hx] at hq
      linarith
  · rintro ⟨hx, hpos⟩
    refine ⟨x, hpos, fun y h1 h2 => ?_⟩
    rw [pB_f5iii_irr hx]
    by_cases hy : Irrational y
    · rw [pB_f5iii_irr hy]
    · rw [pB_f5iii_rat' hy]; linarith

/-- Problem 5(iii), maxima: the local maximum points are exactly the negative irrationals. -/
theorem problem5_iii_max (x : ℝ) :
    IsLocalMaxPoint pB_f5iii univ x ↔ Irrational x ∧ x < 0 := by
  rw [pB_isLocalMax_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have hq := h q (by linarith) h2
    rw [pB_f5iii_rat] at hq
    by_cases hx : Irrational x
    · rw [pB_f5iii_irr hx] at hq
      refine ⟨hx, ?_⟩
      rcases lt_or_gt_of_ne hx.ne_zero with hneg | hpos
      · exact hneg
      · linarith
    · rw [pB_f5iii_rat' hx] at hq
      linarith
  · rintro ⟨hx, hneg⟩
    refine ⟨-x, by linarith, fun y h1 h2 => ?_⟩
    rw [pB_f5iii_irr hx]
    by_cases hy : Irrational y
    · rw [pB_f5iii_irr hy]
    · rw [pB_f5iii_rat' hy]; linarith

/-- `x` is of the form `1/n` for a natural number `n ≥ 1`. -/
def pB_IsRecip (x : ℝ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n

/-- The function of Problem 5(iv): `1` at the points `1/n`, `0` elsewhere. -/
noncomputable def pB_f5iv (x : ℝ) : ℝ := by
  classical exact if pB_IsRecip x then 1 else 0

theorem pB_f5iv_one {x : ℝ} (hx : pB_IsRecip x) : pB_f5iv x = 1 := by
  simp [pB_f5iv, hx]

theorem pB_f5iv_zero {x : ℝ} (hx : ¬ pB_IsRecip x) : pB_f5iv x = 0 := by
  simp [pB_f5iv, hx]

theorem pB_f5iv_le (x : ℝ) : pB_f5iv x ≤ 1 := by
  unfold pB_f5iv; split_ifs <;> norm_num

theorem pB_f5iv_nonneg (x : ℝ) : 0 ≤ pB_f5iv x := by
  unfold pB_f5iv; split_ifs <;> norm_num

theorem pB_recip_pos {x : ℝ} (hx : pB_IsRecip x) : 0 < x := by
  obtain ⟨n, hn, rfl⟩ := hx
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem pB_recip_rat {x : ℝ} (hx : pB_IsRecip x) : ¬ Irrational x := by
  obtain ⟨n, hn, rfl⟩ := hx
  have : ((1 / (n:ℚ) : ℚ) : ℝ) = 1 / (n:ℝ) := by push_cast; ring
  rw [← this]
  exact Rat.not_irrational _

/-- The points `1/n` are isolated away from `0`. -/
theorem pB_recip_isolated {x : ℝ} (hx0 : x ≠ 0) (hx : ¬ pB_IsRecip x) :
    ∃ δ > 0, ∀ y, x - δ < y → y < x + δ → ¬ pB_IsRecip y := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine ⟨-x, by linarith, fun y h1 h2 hy => ?_⟩
    linarith [pB_recip_pos hy]
  · set m := ⌊1 / x⌋₊ with hm
    have hinv : 0 < 1 / x := by positivity
    by_cases hm0 : m = 0
    · have hlt : 1 / x < 1 := Nat.floor_eq_zero.mp hm0
      have hx1 : 1 < x := by
        rw [div_lt_iff₀ hpos] at hlt; linarith
      refine ⟨x - 1, by linarith, fun y h1 h2 hy => ?_⟩
      obtain ⟨n, hn, rfl⟩ := hy
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
      linarith
    · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hle : (m:ℝ) ≤ 1 / x := Nat.floor_le hinv.le
      have hlt : 1 / x < m + 1 := Nat.lt_floor_add_one _
      have hne : (m:ℝ) ≠ 1 / x := by
        intro h
        apply hx
        refine ⟨m, Nat.one_le_iff_ne_zero.mpr hm0, ?_⟩
        rw [h]; field_simp
      have hlt' : (m:ℝ) < 1 / x := lt_of_le_of_ne hle hne
      have hA : 1 / ((m:ℝ) + 1) < x := by
        rw [div_lt_iff₀ (by linarith)]
        rw [div_lt_iff₀ hpos] at hlt; linarith
      have hB : x < 1 / (m:ℝ) := by
        rw [lt_div_iff₀ (by linarith)]
        rw [lt_div_iff₀ hpos] at hlt'; linarith
      refine ⟨min (x - 1 / ((m:ℝ) + 1)) (1 / (m:ℝ) - x), lt_min (by linarith) (by linarith),
        fun y h1 h2 hy => ?_⟩
      obtain ⟨n, hn, rfl⟩ := hy
      have hn' : (0:ℝ) < n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
      have e1 : 1 / ((m:ℝ) + 1) < 1 / (n:ℝ) := by
        have := min_le_left (x - 1 / ((m:ℝ) + 1)) (1 / (m:ℝ) - x); linarith
      have e2 : 1 / (n:ℝ) < 1 / (m:ℝ) := by
        have := min_le_right (x - 1 / ((m:ℝ) + 1)) (1 / (m:ℝ) - x); linarith
      rw [one_div_lt_one_div (by linarith) hn'] at e1
      rw [one_div_lt_one_div hn' (by linarith)] at e2
      have c1 : n < m + 1 := by exact_mod_cast e1
      have c2 : m < n := by exact_mod_cast e2
      omega

/-- Problem 5(iv), maxima: every point except `0` is a local maximum point. -/
theorem problem5_iv_max (x : ℝ) : IsLocalMaxPoint pB_f5iv univ x ↔ x ≠ 0 := by
  rw [pB_isLocalMax_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩ rfl
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
    have hrec : pB_IsRecip (1 / (n:ℝ)) := ⟨n, by exact_mod_cast hn0, rfl⟩
    have hsmall : 1 / (n:ℝ) < δ := by
      rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith
    have := h (1 / n) (by linarith [one_div_pos.mpr hn0]) (by linarith)
    rw [pB_f5iv_one hrec, pB_f5iv_zero (fun h0 => by linarith [pB_recip_pos h0])] at this
    linarith
  · intro hx0
    by_cases hx : pB_IsRecip x
    · exact ⟨1, one_pos, fun y _ _ => by rw [pB_f5iv_one hx]; exact pB_f5iv_le y⟩
    · obtain ⟨δ, hδ, h⟩ := pB_recip_isolated hx0 hx
      exact ⟨δ, hδ, fun y h1 h2 => by rw [pB_f5iv_zero hx, pB_f5iv_zero (h y h1 h2)]⟩

/-- Problem 5(iv), minima: the local minimum points are exactly the points not of the form
`1/n` (including `0`). -/
theorem problem5_iv_min (x : ℝ) : IsLocalMinPoint pB_f5iv univ x ↔ ¬ pB_IsRecip x := by
  rw [pB_isLocalMin_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩ hx
    obtain ⟨y, hy, h1, h2⟩ := exists_irrational_btwn (show x < x + δ by linarith)
    have := h y (by linarith) h2
    rw [pB_f5iv_one hx, pB_f5iv_zero (fun hr => pB_recip_rat hr hy)] at this
    linarith
  · intro hx
    exact ⟨1, one_pos, fun y _ _ => by rw [pB_f5iv_zero hx]; exact pB_f5iv_nonneg y⟩

/-- "The decimal expansion of `x` contains a `5`", defined analytically: for some `k : ℤ`
the digit of `|x|` in the `10^(-k)` place, `⌊|x| · 10^k⌋ mod 10`, is `5`.  **Convention:**
numbers with two decimal expansions use the terminating one (so `1/2 = 0.5000…` contains a
`5`, and is not read as `0.4999…`); the sign is ignored. -/
def pB_HasFive (x : ℝ) : Prop := ∃ k : ℤ, ⌊|x| * (10:ℝ) ^ k⌋ % 10 = 5

/-- The function of Problem 5(v): `1` if the decimal expansion of `x` contains a `5`,
`0` otherwise. -/
noncomputable def pB_f5v (x : ℝ) : ℝ := by
  classical exact if pB_HasFive x then 1 else 0

theorem pB_f5v_one {x : ℝ} (hx : pB_HasFive x) : pB_f5v x = 1 := by
  simp [pB_f5v, hx]

theorem pB_f5v_zero {x : ℝ} (hx : ¬ pB_HasFive x) : pB_f5v x = 0 := by
  simp [pB_f5v, hx]

theorem pB_f5v_le (x : ℝ) : pB_f5v x ≤ 1 := by
  unfold pB_f5v; split_ifs <;> norm_num

theorem pB_f5v_nonneg (x : ℝ) : 0 ≤ pB_f5v x := by
  unfold pB_f5v; split_ifs <;> norm_num

theorem pB_f5v_eq_one_iff (x : ℝ) : pB_f5v x = 1 ↔ pB_HasFive x := by
  unfold pB_f5v; split_ifs with h <;> simp [h]

theorem pB_hasFive_neg {x : ℝ} : pB_HasFive (-x) ↔ pB_HasFive x := by
  simp [pB_HasFive, abs_neg]

/-- Numbers containing a `5` are dense. -/
theorem pB_five_dense (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, x - δ < y ∧ y < x + δ ∧ pB_HasFive y := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1:ℝ) < 10 by norm_num)
  have h10k : (0:ℝ) < 10 ^ k := by positivity
  have hdk : 1 < δ * 10 ^ k := by rw [div_lt_iff₀ hδ] at hk; linarith
  set N := ⌊|x| * 10 ^ k⌋ with hN
  have hN1 : (N:ℝ) ≤ |x| * 10 ^ k := Int.floor_le _
  have hN2 : |x| * 10 ^ k < N + 1 := Int.lt_floor_add_one _
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have hN0' : (0:ℝ) ≤ N := by exact_mod_cast hN0
  set r : ℝ := (N + 1 / 2) / 10 ^ k with hr
  have hr0 : 0 ≤ r := by positivity
  have hfive : pB_HasFive r := by
    refine ⟨((k + 1 : ℕ) : ℤ), ?_⟩
    rw [abs_of_nonneg hr0, zpow_natCast]
    have : r * 10 ^ (k + 1) = ((10 * N + 5 : ℤ) : ℝ) := by
      rw [hr]; push_cast; field_simp; ring
    rw [this, Int.floor_intCast]; omega
  have hmul : (r - |x|) * 10 ^ k = N + 1 / 2 - |x| * 10 ^ k := by
    rw [hr]; field_simp
  have hclose1 : r - |x| < δ := by
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_right hc h10k.le
    linarith
  have hclose2 : -δ < r - |x| := by
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_right hc h10k.le
    linarith
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hclose1 hclose2
    exact ⟨r, by linarith, by linarith, hfive⟩
  · push_neg at hx
    rw [abs_of_neg hx] at hclose1 hclose2
    exact ⟨-r, by linarith, by linarith, pB_hasFive_neg.mpr hfive⟩

/-- Problem 5(v), maxima: `x` is a local maximum point exactly when `f(x) = 1`, i.e. when
the decimal expansion of `x` contains a `5` (such numbers being dense). -/
theorem problem5_v_max (x : ℝ) : IsLocalMaxPoint pB_f5v univ x ↔ pB_f5v x = 1 := by
  rw [pB_isLocalMax_iff, pB_f5v_eq_one_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    by_contra hx
    obtain ⟨y, h1, h2, hy⟩ := pB_five_dense x hδ
    have := h y h1 h2
    rw [pB_f5v_one hy, pB_f5v_zero hx] at this
    norm_num at this
  · intro hx
    exact ⟨1, one_pos, fun y _ _ => by rw [pB_f5v_one hx]; exact pB_f5v_le y⟩

/-- Problem 5(v): every point where `f = 0` is a local (indeed global) minimum point. -/
theorem problem5_v_min_of_zero {x : ℝ} (hx : pB_f5v x = 0) : IsLocalMinPoint pB_f5v univ x :=
  pB_isLocalMin_iff.mpr ⟨1, one_pos, fun y _ _ => by rw [hx]; exact pB_f5v_nonneg y⟩

/-- Digit bookkeeping for `|x| - 10^(-m)` when `|x| = N · 10^(-k₀)` with last digit
`N ≡ 5 (mod 10)` and `m > k₀`: a digit `5` of `|x| - 10^(-m)` can only occur at a place
`j < k₀`, where it is the digit of `|x|` itself, and `|x| · 10^j` is not an integer. -/
theorem pB_digit_shift (N : ℤ) (hN : N % 10 = 5) {k0 m j : ℤ} (hkm : k0 < m)
    (h5 : ⌊(N:ℝ) * 10 ^ (j - k0) - 10 ^ (j - m)⌋ % 10 = 5) :
    ⌊(N:ℝ) * 10 ^ (j - k0)⌋ % 10 = 5 ∧ ¬ ∃ n : ℤ, (N:ℝ) * 10 ^ (j - k0) = n := by
  have hw0 : (0:ℝ) < 10 ^ (j - m) := zpow_pos (by norm_num) _
  rcases lt_trichotomy j k0 with hj | hj | hj
  · obtain ⟨e, he⟩ : ∃ e : ℕ, k0 - j = (e:ℤ) + 1 := ⟨(k0 - j - 1).toNat, by omega⟩
    set D : ℤ := 10 ^ (e + 1) with hD
    have hDpos : (0:ℤ) < D := by positivity
    have hDpos' : (0:ℝ) < D := by exact_mod_cast hDpos
    have hDr : (10:ℝ) ^ (j - k0) = 1 / (D:ℝ) := by
      rw [show j - k0 = -((e + 1 : ℕ) : ℤ) by push_cast; omega, zpow_neg, zpow_natCast]
      simp [D]
    have hw : (10:ℝ) ^ (j - m) < 1 / (D:ℝ) := by
      rw [← hDr]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    obtain ⟨q, r, hNqr, hr0, hrD⟩ : ∃ q r : ℤ, N = D * q + r ∧ 0 ≤ r ∧ r < D :=
      ⟨N / D, N % D, (Int.mul_ediv_add_emod N D).symm, Int.emod_nonneg _ hDpos.ne',
        Int.emod_lt_of_pos _ hDpos⟩
    have hr1 : 1 ≤ r := by
      by_contra h0
      have h0 : r = 0 := by omega
      obtain ⟨X, hX⟩ : ∃ X : ℤ, N = 10 * X := ⟨10 ^ e * q, by rw [hNqr, h0, hD]; ring⟩
      omega
    have hv : (N:ℝ) * 10 ^ (j - k0) = q + r / D := by
      rw [hDr]
      have : (N:ℝ) = D * q + r := by exact_mod_cast hNqr
      rw [this]; field_simp
    have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
    have hrD' : (r:ℝ) < D := by exact_mod_cast hrD
    have hrlo : 1 / (D:ℝ) ≤ r / D := div_le_div_of_nonneg_right hr1' hDpos'.le
    have hrhi : (r:ℝ) / D < 1 := (div_lt_one hDpos').mpr hrD'
    have hfl1 : ⌊(N:ℝ) * 10 ^ (j - k0)⌋ = q := by
      rw [Int.floor_eq_iff, hv]; constructor <;> linarith [div_nonneg (show (0:ℝ) ≤ r by linarith) hDpos'.le]
    have hfl2 : ⌊(N:ℝ) * 10 ^ (j - k0) - 10 ^ (j - m)⌋ = q := by
      rw [Int.floor_eq_iff, hv]; constructor <;> linarith
    refine ⟨by rw [hfl1]; rw [hfl2] at h5; exact h5, ?_⟩
    rintro ⟨n, hn⟩
    rw [hv] at hn
    have h1 : (0:ℝ) < n - q := by
      have : (0:ℝ) < r / D := lt_of_lt_of_le (by positivity) hrlo
      linarith
    have h2 : (n:ℝ) - q < 1 := by linarith
    have h1' : (0:ℤ) < n - q := by exact_mod_cast h1
    have h2' : n - q < (1:ℤ) := by exact_mod_cast h2
    omega
  · exfalso
    subst hj
    have hw1 : (10:ℝ) ^ (j - m) < 1 := by
      rw [← zpow_zero (10:ℝ)]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have : ⌊(N:ℝ) * 10 ^ (j - j) - 10 ^ (j - m)⌋ = N - 1 := by
      rw [Int.floor_eq_iff, sub_self, zpow_zero]; push_cast; constructor <;> linarith
    rw [this] at h5
    omega
  · exfalso
    obtain ⟨a, ha⟩ : ∃ a : ℕ, j - k0 = ((a + 1 : ℕ) : ℤ) := ⟨(j - k0 - 1).toNat, by omega⟩
    have hv : (N:ℝ) * 10 ^ (j - k0) = ((10 * (N * 10 ^ a) : ℤ) : ℝ) := by
      rw [ha, zpow_natCast]; push_cast; ring
    rw [hv] at h5
    rcases lt_or_ge j m with hjm | hjm
    · have hw1 : (10:ℝ) ^ (j - m) < 1 := by
        rw [← zpow_zero (10:ℝ)]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have : ⌊((10 * (N * 10 ^ a) : ℤ) : ℝ) - 10 ^ (j - m)⌋ = 10 * (N * 10 ^ a) - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [this] at h5
      generalize N * 10 ^ a = P at h5
      omega
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, j - m = (b : ℤ) := ⟨(j - m).toNat, by omega⟩
      rw [hb, zpow_natCast] at h5
      have : ((10 * (N * 10 ^ a) : ℤ) : ℝ) - (10:ℝ) ^ b = ((10 * (N * 10 ^ a) - 10 ^ b : ℤ) : ℝ) := by
        push_cast; ring
      rw [this, Int.floor_intCast] at h5
      generalize N * 10 ^ a = P at h5
      rcases b with _ | b
      · (simp at h5) <;> omega
      · rw [pow_succ] at h5
        generalize (10:ℤ) ^ b = B at h5
        omega

/-- Problem 5(v), minima: `x` is a local minimum point exactly when either `f(x) = 0`, or the
decimal expansion of `x` has a digit `5` that is *not* its last nonzero digit (i.e. a place
`k` with digit `5` where `|x| · 10^k` is not an integer).  For example `0.51` and `0.55` are
local minimum points, but `0.5`, `5`, `0.15` are not (just below them lie numbers
`0.4999…9`, `4.99…9`, `0.14999…9` with no `5`). -/
theorem problem5_v_min (x : ℝ) : IsLocalMinPoint pB_f5v univ x ↔
    pB_f5v x = 0 ∨ ∃ k : ℤ, ⌊|x| * (10:ℝ) ^ k⌋ % 10 = 5 ∧ ¬ ∃ n : ℤ, |x| * (10:ℝ) ^ k = n := by
  constructor
  · intro hmin
    obtain ⟨δ, hδ, h⟩ := pB_isLocalMin_iff.mp hmin
    by_cases hx : pB_HasFive x
    · right
      by_contra H
      push_neg at H
      obtain ⟨k0, hk0⟩ := hx
      obtain ⟨n, hn⟩ := H k0 hk0
      have hn5 : n % 10 = 5 := by rw [hn, Int.floor_intCast] at hk0; exact hk0
      have hn0 : 0 ≤ n := by
        have : (0:ℝ) ≤ n := by rw [← hn]; exact mul_nonneg (abs_nonneg _) (zpow_pos (by norm_num) _).le
        exact_mod_cast this
      have hn5' : (5:ℝ) ≤ n := by
        have : (5:ℤ) ≤ n := by omega
        exact_mod_cast this
      have hxN : |x| = n * 10 ^ (-k0) := by
        rw [← hn, mul_assoc, ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0), add_neg_cancel, zpow_zero,
          mul_one]
      obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1:ℝ) < 10 by norm_num)
      set m : ℤ := max (k0 + 1) p with hm
      set w : ℝ := (10:ℝ) ^ (-m) with hw
      have hw0 : 0 < w := zpow_pos (by norm_num) _
      have hwδ : w < δ := by
        have h1 : w ≤ (10:ℝ) ^ (-(p:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_neg, zpow_natCast] at h1
        have h2 : ((10:ℝ) ^ p)⁻¹ < δ := by
          rw [inv_lt_comm₀ (by positivity) hδ, ← one_div]; exact hp
        linarith
      have hwx : w < |x| := by
        have h1 : w < (10:ℝ) ^ (-k0) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
        have h2 : (10:ℝ) ^ (-k0) ≤ n * 10 ^ (-k0) :=
          le_mul_of_one_le_left (zpow_pos (by norm_num) _).le (by linarith)
        linarith
      set t := |x| - w with ht
      have ht0 : 0 < t := by linarith
      have hno : ¬ pB_HasFive t := by
        rintro ⟨j, hj⟩
        rw [abs_of_pos ht0] at hj
        have e1 : t * (10:ℝ) ^ j = (n:ℝ) * 10 ^ (j - k0) - 10 ^ (j - m) := by
          rw [ht, hxN, hw, sub_mul, mul_assoc, ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0),
            ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)]
          ring_nf
        rw [e1] at hj
        obtain ⟨hj5, hjn⟩ := pB_digit_shift n hn5 (by omega : k0 < m) hj
        have e2 : |x| * (10:ℝ) ^ j = (n:ℝ) * 10 ^ (j - k0) := by
          rw [hxN, mul_assoc, ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)]; ring_nf
        rw [← e2] at hj5 hjn
        exact hjn (H j hj5)
      by_cases hxs : 0 ≤ x
      · rw [abs_of_nonneg hxs] at ht hwx
        have := h t (by linarith) (by linarith)
        rw [pB_f5v_zero hno, pB_f5v_one ⟨k0, hk0⟩] at this
        norm_num at this
      · push_neg at hxs
        rw [abs_of_neg hxs] at ht hwx
        have := h (-t) (by linarith) (by linarith)
        rw [pB_f5v_zero (fun h' => hno (pB_hasFive_neg.mp h')), pB_f5v_one ⟨k0, hk0⟩] at this
        norm_num at this
    · exact Or.inl (pB_f5v_zero hx)
  · rintro (h0 | ⟨k, hk5, hkn⟩)
    · exact problem5_v_min_of_zero h0
    · set u := |x| * (10:ℝ) ^ k with hu
      set n0 := ⌊u⌋ with hn0
      have h1 : (n0:ℝ) < u := lt_of_le_of_ne (Int.floor_le u) (fun h => hkn ⟨n0, h.symm⟩)
      have h2 : u < n0 + 1 := Int.lt_floor_add_one u
      have hpk : (0:ℝ) < 10 ^ k := zpow_pos (by norm_num) _
      set η := min (u - n0) (n0 + 1 - u) with hη
      have hη0 : 0 < η := lt_min (by linarith) (by linarith)
      refine pB_isLocalMin_iff.mpr ⟨η / 10 ^ k, by positivity, fun y hy1 hy2 => ?_⟩
      have hyx : |y - x| < η / 10 ^ k := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have habs : |(|y| - |x|) * 10 ^ k| < η := by
        rw [abs_mul, abs_of_pos hpk, ← lt_div_iff₀ hpk]
        exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub y x) hyx
      have hfl : ⌊|y| * (10:ℝ) ^ k⌋ = n0 := by
        rw [Int.floor_eq_iff]
        have := abs_lt.mp habs
        have := min_le_left (u - n0) (n0 + 1 - u)
        have := min_le_right (u - n0) (n0 + 1 - u)
        constructor <;> nlinarith
      have hy : pB_HasFive y := ⟨k, by rw [hfl, hn0, hu]; exact hk5⟩
      rw [pB_f5v_one hy]
      exact pB_f5v_le x

/-- Problem 5(v), example: `0.51` is a local minimum point. -/
theorem problem5_v_min_example : IsLocalMinPoint pB_f5v univ (51 / 100) := by
  refine (problem5_v_min _).mpr (Or.inr ⟨1, ?_, ?_⟩)
  · rw [abs_of_pos (by norm_num), zpow_one,
      show (51 / 100 : ℝ) * 10 = ((5 : ℤ) : ℝ) + 1 / 10 by norm_num]
    rw [Int.floor_intCast_add]; norm_num
  · rintro ⟨n, hn⟩
    rw [abs_of_pos (by norm_num), zpow_one] at hn
    have h1 : (5:ℝ) < n := by linarith
    have h2 : (n:ℝ) < 6 := by linarith
    have h1' : (5:ℤ) < n := by exact_mod_cast h1
    have h2' : n < (6:ℤ) := by exact_mod_cast h2
    omega

/-- Problem 5(v), example: `0.5` (which contains a `5`) is *not* a local minimum point. -/
theorem problem5_v_not_min_example : ¬ IsLocalMinPoint pB_f5v univ (1 / 2) := by
  rw [problem5_v_min]
  rintro (h0 | ⟨k, hk5, hkn⟩)
  · rw [pB_f5v_one ⟨1, by norm_num⟩] at h0; norm_num at h0
  · rw [abs_of_pos (by norm_num)] at hk5 hkn
    rcases le_or_gt k 0 with hk | hk
    · have hlt : (1 / 2 : ℝ) * 10 ^ k < 1 := by
        have : (10:ℝ) ^ k ≤ 1 := by
          rw [← zpow_zero (10:ℝ)]; exact zpow_le_zpow_right₀ (by norm_num) hk
        linarith
      have hfl : ⌊(1 / 2 : ℝ) * 10 ^ k⌋ = 0 := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by positivity, by linarith⟩
      rw [hfl] at hk5; norm_num at hk5
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, k = ((a + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
      apply hkn
      refine ⟨5 * 10 ^ a, ?_⟩
      rw [ha, zpow_natCast]; push_cast; ring

/-! ## Problem 65 -/

/-- Problem 65(b): increasing at every point of `[0, 1]` implies increasing on `[0, 1]`,
*without* assuming continuity.  Following the hint, for each `b` the set
`S_b = {x ∈ [b, 1] : f(y) ≥ f(b) for all y ∈ [b, x]}` has supremum `1`, attained. -/
theorem problem65_b {f : ℝ → ℝ} (hinc : ∀ a ∈ Icc (0:ℝ) 1, IncreasingAt f a) :
    ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b < c → f b < f c := by
  have hweak : ∀ b ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc b 1, f b ≤ f y := by
    intro b hb
    set S : Set ℝ := {x | x ∈ Icc b 1 ∧ ∀ y ∈ Icc b x, f b ≤ f y} with hS
    have hbS : b ∈ S := ⟨⟨le_rfl, hb.2⟩, fun y hy => by rw [le_antisymm hy.2 hy.1]⟩
    have hbdd : BddAbove S := ⟨1, fun x hx => hx.1.2⟩
    set s := sSup S with hs
    have hbs : b ≤ s := le_csSup hbdd hbS
    have hs1 : s ≤ 1 := csSup_le ⟨b, hbS⟩ (fun x hx => hx.1.2)
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨le_trans hb.1 hbs, hs1⟩
    obtain ⟨δ, hδ, hright, hleft⟩ := hinc s hsI
    have hbelow : ∀ y, b ≤ y → y < s → f b ≤ f y := by
      intro y hy1 hy2
      obtain ⟨x, hxS, hyx⟩ := exists_lt_of_lt_csSup ⟨b, hbS⟩ hy2
      exact hxS.2 y ⟨hy1, hyx.le⟩
    have hfs : f b ≤ f s := by
      rcases eq_or_lt_of_le hbs with h | h
      · rw [← h]
      · set z := max (s - δ / 2) ((b + s) / 2) with hz
        have hz1 : s - δ < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hz2 : z < s := max_lt (by linarith) (by linarith)
        have hz3 : b ≤ z := le_trans (by linarith) (le_max_right _ _)
        linarith [hbelow z hz3 hz2, hleft z hz1 hz2]
    have hsS : s ∈ S := ⟨⟨hbs, hs1⟩, fun y hy => by
      rcases eq_or_lt_of_le hy.2 with h | h
      · rw [h]; exact hfs
      · exact hbelow y hy.1 h⟩
    have hs_eq : s = 1 := by
      by_contra hne
      have hlt : s < 1 := lt_of_le_of_ne hs1 hne
      set t := min (s + δ / 2) 1 with ht
      have ht1 : s < t := lt_min (by linarith) hlt
      have ht2 : t < s + δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have htS : t ∈ S := ⟨⟨by linarith, min_le_right _ _⟩, fun y hy => by
        rcases le_or_gt y s with h | h
        · exact hsS.2 y ⟨hy.1, h⟩
        · linarith [hright y h (by linarith [hy.2])]⟩
      linarith [le_csSup hbdd htS]
    intro y hy
    exact hsS.2 y ⟨hy.1, by rw [hs_eq]; exact hy.2⟩
  intro b hb c hc hbc
  obtain ⟨δ, hδ, hright, -⟩ := hinc b hb
  set x := min (b + δ / 2) ((b + c) / 2) with hx
  have hx1 : b < x := lt_min (by linarith) (by linarith)
  have hx2 : x < b + δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hxc : x ≤ c := le_trans (min_le_right _ _) (by linarith)
  have h1 := hright x hx1 hx2
  have h2 := hweak x ⟨by linarith [hb.1], by linarith [hc.2]⟩ c ⟨hxc, hc.2⟩
  linarith

/-- The rescaling step of Problem 65(f): for `0 < δ < 1/2`, applying 65(e) to
`t ↦ ±f(δ + (1 - 2δ)t) + εt` on `[0, 1]` shows `|f(1 - δ) - f(δ)| < ε`. -/
theorem pB_65f_step {f : ℝ → ℝ} (hd : ∀ a ∈ Ioo (0:ℝ) 1, HasDerivAtPoint f a 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    f δ < f (1 - δ) + ε ∧ f (1 - δ) < f δ + ε := by
  have hφ : ∀ t ∈ Icc (0:ℝ) 1, δ + (1 - 2 * δ) * t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => f (δ + (1 - 2 * δ) * t)) 0 t := by
    intro t ht
    have h1 : HasDerivAt f 0 (δ + (1 - 2 * δ) * t) := Bridge.to_hasDerivAt (hd _ (hφ t ht))
    have h2 : HasDerivAt (fun t => δ + (1 - 2 * δ) * t) (1 - 2 * δ) t := by
      have := ((hasDerivAt_id' t).const_mul (1 - 2 * δ)).const_add δ
      rwa [mul_one] at this
    have := h1.comp t h2
    rw [zero_mul] at this
    exact this
  have e1 : δ + (1 - 2 * δ) = 1 - δ := by ring
  constructor
  · have hD : ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivAt (fun t => f (δ + (1 - 2 * δ) * t) + ε * t) ε t := by
      intro t ht
      have := (hderiv t ht).add ((hasDerivAt_id' t).const_mul ε)
      rw [zero_add, mul_one] at this
      exact this
    have := problem65_e (f := fun t => f (δ + (1 - 2 * δ) * t) + ε * t) (f' := fun _ => ε)
      (fun t ht => Bridge.of_continuousAt (hD t ht).continuousAt)
      (fun t ht => Bridge.of_hasDerivAt (hD t ht)) (fun _ _ => hε)
      0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ one_pos
    simp only [mul_zero, add_zero, mul_one] at this; rw [e1] at this
    linarith
  · have hD : ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivAt (fun t => ε * t - f (δ + (1 - 2 * δ) * t)) ε t := by
      intro t ht
      have := ((hasDerivAt_id' t).const_mul ε).sub (hderiv t ht)
      rw [sub_zero, mul_one] at this
      exact this
    have := problem65_e (f := fun t => ε * t - f (δ + (1 - 2 * δ) * t)) (f' := fun _ => ε)
      (fun t ht => Bridge.of_continuousAt (hD t ht).continuousAt)
      (fun t ht => Bridge.of_hasDerivAt (hD t ht)) (fun _ _ => hε)
      0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ one_pos
    simp only [mul_zero, add_zero, mul_one, zero_sub] at this; rw [e1] at this
    linarith

/-- Problem 65(f): if `f` is continuous on `[0, 1]` and `f'(a) = 0` for all `a ∈ (0, 1)`, then
`f(0) = f(1)`.  Proved from part (e) (no Mean Value Theorem): since the derivative is only
known on the open interval, (e) is applied to `f(x) + εx` and `εx - f(x)` on each
`[δ, 1 - δ]` (rescaled to `[0, 1]`), and then `δ → 0` by continuity. -/
theorem problem65_f {f : ℝ → ℝ} (hcont : ContinuousOnIcc f 0 1)
    (hd : ∀ a ∈ Ioo (0:ℝ) 1, HasDerivAtPoint f a 0) : f 0 = f 1 := by
  have heq : ∀ δ, 0 < δ → δ < 1 / 2 → f δ = f (1 - δ) := by
    intro δ hδ hδ2
    apply le_antisymm
    · exact le_of_forall_pos_lt_add fun ε hε => (pB_65f_step hd hδ hδ2 hε).1
    · exact le_of_forall_pos_lt_add fun ε hε => (pB_65f_step hd hδ hδ2 hε).2
  by_contra hne
  have hε : 0 < |f 0 - f 1| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr hne); linarith
  obtain ⟨d0, hd0, h0⟩ := hcont 0 ⟨le_rfl, zero_le_one⟩ _ hε
  obtain ⟨d1, hd1, h1⟩ := hcont 1 ⟨zero_le_one, le_rfl⟩ _ hε
  set d := min (min d0 d1 / 2) (1 / 4) with hd
  have hdpos : 0 < d := lt_min (by positivity) (by norm_num)
  have hdd0 : d < d0 := lt_of_le_of_lt (min_le_left _ _)
    (by have := min_le_left d0 d1; linarith)
  have hdd1 : d < d1 := lt_of_le_of_lt (min_le_left _ _)
    (by have := min_le_right d0 d1; linarith)
  have hd4 : d ≤ 1 / 4 := min_le_right _ _
  have a0 := h0 d (by rw [sub_zero, abs_of_pos hdpos]; exact hdd0)
  have a1 := h1 (1 - d) (by rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hdpos]; exact hdd1)
  rw [heq d hdpos (by linarith)] at a0
  have := abs_sub_le (f 0) (f (1 - d)) (f 1)
  rw [abs_sub_comm] at a0
  linarith

/-! ## Problem 66 -/

/-- The values of `f` at its local extreme points (relative to `A`) form a countable set:
each such value is determined by a pair of rational endpoints. -/
theorem pB_countable_values {f : ℝ → ℝ} {A : Set ℝ}
    (hext : ∀ x ∈ A, IsLocalMaxPoint f A x ∨ IsLocalMinPoint f A x) : (f '' A).Countable := by
  classical
  let P : ℚ × ℚ → ℝ → Prop := fun pq x =>
    x ∈ A ∧ (pq.1 : ℝ) < x ∧ x < pq.2 ∧ ∀ y ∈ A, (pq.1 : ℝ) < y → y < pq.2 → f y ≤ f x
  let Q : ℚ × ℚ → ℝ → Prop := fun pq x =>
    x ∈ A ∧ (pq.1 : ℝ) < x ∧ x < pq.2 ∧ ∀ y ∈ A, (pq.1 : ℝ) < y → y < pq.2 → f x ≤ f y
  let g : (ℚ × ℚ) ⊕ (ℚ × ℚ) → ℝ := Sum.elim
    (fun pq => if hh : ∃ x, P pq x then f hh.choose else 0)
    (fun pq => if hh : ∃ x, Q pq x then f hh.choose else 0)
  refine (countable_range g).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases hext x hx with ⟨δ, hδ, -, hm⟩ | ⟨δ, hδ, -, hm⟩
  · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have hPx : P (p, q) x :=
      ⟨hx, hp2, hq1, fun y hy h1 h2 => hm y ⟨hy, by simp at h1; linarith, by simp at h2; linarith⟩⟩
    have hex : ∃ x, P (p, q) x := ⟨x, hPx⟩
    refine ⟨Sum.inl (p, q), ?_⟩
    show (if hh : ∃ x, P (p, q) x then f hh.choose else 0) = f x
    rw [dif_pos hex]
    have hc := hex.choose_spec
    exact le_antisymm (hPx.2.2.2 _ hc.1 hc.2.1 hc.2.2.1) (hc.2.2.2 _ hx hp2 hq1)
  · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have hQx : Q (p, q) x :=
      ⟨hx, hp2, hq1, fun y hy h1 h2 => hm y ⟨hy, by simp at h1; linarith, by simp at h2; linarith⟩⟩
    have hex : ∃ x, Q (p, q) x := ⟨x, hQx⟩
    refine ⟨Sum.inr (p, q), ?_⟩
    show (if hh : ∃ x, Q (p, q) x then f hh.choose else 0) = f x
    rw [dif_pos hex]
    have hc := hex.choose_spec
    exact le_antisymm (hc.2.2.2 _ hx hp2 hq1) (hQx.2.2.2 _ hc.1 hc.2.1 hc.2.2.1)

/-- A continuous function on `[a, b]` taking only countably many values is constant
(by the Intermediate Value Theorem, since intervals are uncountable). -/
theorem pB_const_of_countable {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOnIcc f a b)
    (hc : (f '' Icc a b).Countable) : ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  by_contra hne
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hne rfl
  have hcont' : ContinuousOnIcc f a x := fun y hy => hcont y ⟨hy.1, le_trans hy.2 hx.2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Ioo (f x) (f a) ⊆ f '' Icc a b := fun c hc => by
      obtain ⟨y, hy, hfy⟩ := Chapter07.theorem5 hax hcont' ⟨hc.1, hc.2⟩
      exact ⟨y, ⟨hy.1.le, le_trans hy.2.le hx.2⟩, hfy⟩
    have := (hc.mono hsub).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at this
    simp at this; linarith
  · have hsub : Ioo (f a) (f x) ⊆ f '' Icc a b := fun c hc => by
      obtain ⟨y, hy, hfy⟩ := Chapter07.theorem4 hax hcont' ⟨hc.1, hc.2⟩
      exact ⟨y, ⟨hy.1.le, le_trans hy.2.le hx.2⟩, hfy⟩
    have := (hc.mono hsub).measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo] at this
    simp at this; linarith

/-- Problem 66(a), the example: `f = 0` on `(-∞, 0)`, `1` on `[0, ∞)` has every point a
local maximum point without being constant. -/
theorem problem66_a_example :
    let f : ℝ → ℝ := fun x => if x < 0 then 0 else 1
    (∀ x, IsLocalMaxPoint f univ x) ∧ f (-1) ≠ f 0 := by
  intro f
  refine ⟨fun x => ?_, by simp [f]⟩
  rw [pB_isLocalMax_iff]
  by_cases hx : x < 0
  · refine ⟨-x, by linarith, fun y h1 h2 => ?_⟩
    simp only [f, if_pos hx, if_pos (show y < 0 by linarith), le_refl]
  · refine ⟨1, one_pos, fun y _ _ => ?_⟩
    simp only [f, if_neg hx]
    split_ifs <;> norm_num

/-- Problem 66(a): if `f` is continuous on `[a, b]` and every point of `[a, b]` is a local
maximum point (for `f` on `[a, b]`), then `f` is constant on `[a, b]`. -/
theorem problem66_a {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOnIcc f a b)
    (hmax : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  pB_const_of_countable hcont (pB_countable_values fun x hx => Or.inl (hmax x hx))

/-- Problem 66(a), the same for local minimum points. -/
theorem problem66_a_min {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOnIcc f a b)
    (hmin : ∀ x ∈ Icc a b, IsLocalMinPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  pB_const_of_countable hcont (pB_countable_values fun x hx => Or.inr (hmin x hx))

/-- Problem 66(b): if `f` is continuous on `[a, b]` and every point of `[a, b]` is a local
maximum or a local minimum point, then `f` is constant on `[a, b]`.  (Proof: the local
extreme values form a countable set, while a nonconstant continuous function takes
uncountably many values.) -/
theorem problem66_b {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOnIcc f a b)
    (hext : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x ∨ IsLocalMinPoint f (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a :=
  pB_const_of_countable hcont (pB_countable_values hext)

/-! ## Problem 67(b) -/

/-- Problem 67(b): no function `f : ℝ → ℝ` has a local strict maximum at every point.
(Each point `x` would determine rationals `p < x < q` with `x` the strict maximum of `f`
on `(p, q)`; this assignment is injective, so `ℝ` would be countable.) -/
theorem problem67_b : ¬ ∃ f : ℝ → ℝ, ∀ x, IsLocalStrictMaxPoint f univ x := by
  rintro ⟨f, hf⟩
  have key : ∀ x, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < x ∧ x < pq.2 ∧
      ∀ y, (pq.1 : ℝ) < y → y < pq.2 → y ≠ x → f y < f x := by
    intro x
    obtain ⟨δ, hδ, -, h⟩ := hf x
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    exact ⟨(p, q), hp2, hq1, fun y hy1 hy2 hne =>
      h y ⟨trivial, by simp at hy1; linarith, by simp at hy2; linarith⟩ hne⟩
  choose g hg1 hg2 hg3 using key
  have hinj : Function.Injective g := by
    intro x x' hxx
    by_contra hne
    have h1 := hg3 x x' (by rw [hxx]; exact hg1 x') (by rw [hxx]; exact hg2 x') (Ne.symm hne)
    have h2 := hg3 x' x (by rw [← hxx]; exact hg1 x) (by rw [← hxx]; exact hg2 x) hne
    linarith
  have : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real Set.countable_univ

end Pathological

section Polynomials

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

section pC_section

open Polynomial

/-! ## Tools for polynomial (and rational) functions (Problems 20–24) -/

/-- A polynomial function has (Spivak's) derivative given by the formal derivative. -/
theorem pC_hasDeriv (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAtPoint (fun t => p.eval t) x (p.derivative.eval x) :=
  Bridge.of_hasDerivAt (p.hasDerivAt x)

/-- `x` is a critical point of the polynomial function `p` iff `p'(x) = 0`. -/
theorem pC_crit_iff (p : Polynomial ℝ) (x : ℝ) :
    IsCriticalPoint (fun t => p.eval t) x ↔ p.derivative.eval x = 0 := by
  constructor
  · intro h
    exact (Bridge.to_hasDerivAt (pC_hasDeriv p x)).unique (Bridge.to_hasDerivAt h)
  · intro h
    have := pC_hasDeriv p x
    rw [h] at this
    exact this

/-- Intermediate value theorem for a polynomial. -/
theorem pC_ivt (g : Polynomial ℝ) {u v : ℝ} (huv : u ≤ v) (h : g.eval u * g.eval v ≤ 0) :
    ∃ z ∈ Icc u v, g.eval z = 0 := by
  have hc : ContinuousOn (fun t => g.eval t) (Icc u v) := g.continuous.continuousOn
  by_cases hu : g.eval u = 0
  · exact ⟨u, ⟨le_rfl, huv⟩, hu⟩
  by_cases hv : g.eval v = 0
  · exact ⟨v, ⟨huv, le_rfl⟩, hv⟩
  rcases lt_or_gt_of_ne hu with hu' | hu'
  · have hv' : 0 < g.eval v := by
      rcases lt_or_gt_of_ne hv with hv' | hv'
      · nlinarith [mul_pos_of_neg_of_neg hu' hv']
      · exact hv'
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc huv hc ⟨hu'.le, hv'.le⟩
    exact ⟨z, hz, hz0⟩
  · have hv' : g.eval v < 0 := by
      rcases lt_or_gt_of_ne hv with hv' | hv'
      · exact hv'
      · nlinarith [mul_pos hu' hv']
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' huv hc ⟨hv'.le, hu'.le⟩
    exact ⟨z, hz, hz0⟩

/-- A polynomial without zeros on `[u, v]` has the same sign at both ends. -/
theorem pC_pos_iff_of_no_root (g : Polynomial ℝ) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ z ∈ Icc u v, g.eval z ≠ 0) : (0 < g.eval u ↔ 0 < g.eval v) := by
  have hu := h u ⟨le_rfl, huv⟩
  have hv := h v ⟨huv, le_rfl⟩
  constructor
  · intro hpos
    by_contra hneg
    have : g.eval v < 0 := lt_of_le_of_ne (not_lt.mp hneg) hv
    obtain ⟨z, hz, hz0⟩ := pC_ivt g huv (mul_neg_of_pos_of_neg hpos this).le
    exact h z hz hz0
  · intro hpos
    by_contra hneg
    have : g.eval u < 0 := lt_of_le_of_ne (not_lt.mp hneg) hu
    obtain ⟨z, hz, hz0⟩ := pC_ivt g huv (mul_neg_of_neg_of_pos this hpos).le
    exact h z hz hz0

/-- A polynomial without zeros on an interval has constant sign there. -/
theorem pC_pos_iff_on (g : Polynomial ℝ) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ z ∈ I, g.eval z ≠ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (0 < g.eval x ↔ 0 < g.eval y) := by
  rcases le_total x y with hxy | hxy
  · exact pC_pos_iff_of_no_root g hxy (fun z hz => h z (hI.out hx hy hz))
  · exact (pC_pos_iff_of_no_root g hxy (fun z hz => h z (hI.out hy hx hz))).symm

/-- `p' > 0` on the interior of a convex set ⇒ `p` strictly increasing on it. -/
theorem pC_mono (p : Polynomial ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (h : ∀ x ∈ interior D, 0 < p.derivative.eval x) : StrictMonoOn (fun t => p.eval t) D :=
  strictMonoOn_of_deriv_pos hD p.continuous.continuousOn
    (fun x hx => by rw [Polynomial.deriv]; exact h x hx)

/-- `p' < 0` on the interior of a convex set ⇒ `p` strictly decreasing on it. -/
theorem pC_anti (p : Polynomial ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (h : ∀ x ∈ interior D, p.derivative.eval x < 0) : StrictAntiOn (fun t => p.eval t) D :=
  strictAntiOn_of_deriv_neg hD p.continuous.continuousOn
    (fun x hx => by rw [Polynomial.deriv]; exact h x hx)

/-- If `p'` has no zero in the interior of a convex set and is positive at one
interior point, then `p` is strictly increasing on the set. -/
theorem pC_mono_of (p : Polynomial ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (h0 : ∀ x ∈ interior D, p.derivative.eval x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ interior D)
    (hpos : 0 < p.derivative.eval x₀) : StrictMonoOn (fun t => p.eval t) D :=
  pC_mono p hD (fun x hx =>
    (pC_pos_iff_on _ (hD.interior.ordConnected) h0 hx₀ hx).1 hpos)

/-- The decreasing counterpart of `pC_mono_of`. -/
theorem pC_anti_of (p : Polynomial ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (h0 : ∀ x ∈ interior D, p.derivative.eval x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ interior D)
    (hneg : p.derivative.eval x₀ < 0) : StrictAntiOn (fun t => p.eval t) D :=
  pC_anti p hD (fun x hx => by
    rcases lt_or_gt_of_ne (h0 x hx) with h | h
    · exact h
    · have := (pC_pos_iff_on _ (hD.interior.ordConnected) h0 hx hx₀).1 h
      linarith)

/-- If `p'` has no zero in the interior of a convex set, `p` is strictly monotone there. -/
theorem pC_dich (p : Polynomial ℝ) {D : Set ℝ} (hD : Convex ℝ D)
    (h0 : ∀ x ∈ interior D, p.derivative.eval x ≠ 0) :
    StrictMonoOn (fun t => p.eval t) D ∨ StrictAntiOn (fun t => p.eval t) D := by
  by_cases h : ∃ x ∈ interior D, 0 < p.derivative.eval x
  · obtain ⟨x, hx, hp⟩ := h
    exact Or.inl (pC_mono_of p hD h0 hx hp)
  · push_neg at h
    exact Or.inr (pC_anti p hD (fun x hx => lt_of_le_of_ne (h x hx) (h0 x hx)))

/-! ### Local extrema from monotonicity on either side -/

/-- Decreasing just left and increasing just right of `x` ⇒ local minimum. -/
theorem pC_locmin {f : ℝ → ℝ} {a x b : ℝ} (hax : a < x) (hxb : x < b)
    (h1 : StrictAntiOn f (Icc a x)) (h2 : StrictMonoOn f (Icc x b)) :
    IsLocalMinPoint f univ x := by
  have hm := lt_min (sub_pos.2 hax) (sub_pos.2 hxb)
  have m1 := min_le_left (x - a) (b - x)
  have m2 := min_le_right (x - a) (b - x)
  refine ⟨min (x - a) (b - x), hm, ⟨trivial, by constructor <;> linarith⟩, fun y hy => ?_⟩
  have hy1 := hy.2.1
  have hy2 := hy.2.2
  rcases le_total y x with hyx | hyx
  · exact h1.antitoneOn ⟨by linarith, hyx⟩ ⟨hax.le, le_rfl⟩ hyx
  · exact h2.monotoneOn ⟨le_rfl, hxb.le⟩ ⟨hyx, by linarith⟩ hyx

/-- Increasing just left and decreasing just right of `x` ⇒ local maximum. -/
theorem pC_locmax {f : ℝ → ℝ} {a x b : ℝ} (hax : a < x) (hxb : x < b)
    (h1 : StrictMonoOn f (Icc a x)) (h2 : StrictAntiOn f (Icc x b)) :
    IsLocalMaxPoint f univ x := by
  have hm := lt_min (sub_pos.2 hax) (sub_pos.2 hxb)
  have m1 := min_le_left (x - a) (b - x)
  have m2 := min_le_right (x - a) (b - x)
  refine ⟨min (x - a) (b - x), hm, ⟨trivial, by constructor <;> linarith⟩, fun y hy => ?_⟩
  have hy1 := hy.2.1
  have hy2 := hy.2.2
  rcases le_total y x with hyx | hyx
  · exact h1.monotoneOn ⟨by linarith, hyx⟩ ⟨hax.le, le_rfl⟩ hyx
  · exact h2.antitoneOn ⟨le_rfl, hxb.le⟩ ⟨hyx, by linarith⟩ hyx

/-- Strictly increasing just right of `x` ⇒ not a local maximum. -/
theorem pC_not_max_right {f : ℝ → ℝ} {x b : ℝ} (hxb : x < b) (h : StrictMonoOn f (Icc x b)) :
    ¬ IsLocalMaxPoint f univ x := by
  rintro ⟨δ, hδ, -, hmax⟩
  have hm := lt_min hδ (sub_pos.2 hxb)
  have m1 := min_le_left δ (b - x)
  have m2 := min_le_right δ (b - x)
  have h1 := hmax (x + min δ (b - x) / 2) ⟨trivial, by constructor <;> linarith⟩
  have h2 := h ⟨le_rfl, hxb.le⟩ ⟨by linarith, by linarith⟩
    (show x < x + min δ (b - x) / 2 by linarith)
  linarith

/-- Strictly decreasing just right of `x` ⇒ not a local minimum. -/
theorem pC_not_min_right {f : ℝ → ℝ} {x b : ℝ} (hxb : x < b) (h : StrictAntiOn f (Icc x b)) :
    ¬ IsLocalMinPoint f univ x := by
  rintro ⟨δ, hδ, -, hmin⟩
  have hm := lt_min hδ (sub_pos.2 hxb)
  have m1 := min_le_left δ (b - x)
  have m2 := min_le_right δ (b - x)
  have h1 := hmin (x + min δ (b - x) / 2) ⟨trivial, by constructor <;> linarith⟩
  have h2 := h ⟨le_rfl, hxb.le⟩ ⟨by linarith, by linarith⟩
    (show x < x + min δ (b - x) / 2 by linarith)
  linarith

/-- Strictly decreasing just left of `x` ⇒ not a local maximum. -/
theorem pC_not_max_left {f : ℝ → ℝ} {a x : ℝ} (hax : a < x) (h : StrictAntiOn f (Icc a x)) :
    ¬ IsLocalMaxPoint f univ x := by
  rintro ⟨δ, hδ, -, hmax⟩
  have hm := lt_min hδ (sub_pos.2 hax)
  have m1 := min_le_left δ (x - a)
  have m2 := min_le_right δ (x - a)
  have h1 := hmax (x - min δ (x - a) / 2) ⟨trivial, by constructor <;> linarith⟩
  have h2 := h ⟨by linarith, by linarith⟩ ⟨hax.le, le_rfl⟩
    (show x - min δ (x - a) / 2 < x by linarith)
  linarith

/-- Strictly increasing just left of `x` ⇒ not a local minimum. -/
theorem pC_not_min_left {f : ℝ → ℝ} {a x : ℝ} (hax : a < x) (h : StrictMonoOn f (Icc a x)) :
    ¬ IsLocalMinPoint f univ x := by
  rintro ⟨δ, hδ, -, hmin⟩
  have hm := lt_min hδ (sub_pos.2 hax)
  have m1 := min_le_left δ (x - a)
  have m2 := min_le_right δ (x - a)
  have h1 := hmin (x - min δ (x - a) / 2) ⟨trivial, by constructor <;> linarith⟩
  have h2 := h ⟨by linarith, by linarith⟩ ⟨hax.le, le_rfl⟩
    (show x - min δ (x - a) / 2 < x by linarith)
  linarith

/-! ### Behaviour at `±∞` -/

/-- A polynomial of positive degree with positive leading coefficient tends to `∞`. -/
theorem pC_tendsto_top (p : Polynomial ℝ) (hd : 0 < p.natDegree) (hc : 0 < p.leadingCoeff) :
    ApproachesInfinityAtTop (fun x => p.eval x) := by
  intro M
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p
    (by rw [Polynomial.degree_eq_natDegree hp]; exact_mod_cast hd) hc.le
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 ht (M + 1)
  exact ⟨N, fun x hx => by linarith [hN x hx.le]⟩

/-- `x ↦ p(−x)` as a polynomial. -/
theorem pC_negcomp_eval (p : Polynomial ℝ) (x : ℝ) : (p.comp (-X)).eval x = p.eval (-x) := by
  simp

/-- `p(−x)` has the same degree as `p`. -/
theorem pC_negcomp_natDegree (p : Polynomial ℝ) : (p.comp (-X)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp]; simp

/-- The leading coefficient of `p(−x)` is `(−1)ⁿ` times that of `p`. -/
theorem pC_negcomp_leadingCoeff (p : Polynomial ℝ) :
    (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1) ^ p.natDegree := by
  rw [Polynomial.leadingCoeff_comp (by simp)]; simp

/-- `p(−x)` is nonzero when `p` is. -/
theorem pC_negcomp_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) : p.comp (-X) ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.funext
  intro x
  have := congrArg (fun q => q.eval (-x)) h
  simp only [pC_negcomp_eval, neg_neg, Polynomial.eval_zero] at this
  simpa using this

/-- At `−∞`, `(−1)ⁿ p(x) → ∞` when `p` has degree `n > 0` and positive leading coefficient. -/
theorem pC_tendsto_bot (p : Polynomial ℝ) (hd : 0 < p.natDegree) (hc : 0 < p.leadingCoeff) :
    ∀ M : ℝ, ∃ N : ℝ, ∀ x, x < N → M < (-1) ^ p.natDegree * p.eval x := by
  set q := Polynomial.C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X) with hqdef
  have hs : ((-1 : ℝ) ^ p.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq : ∀ y, q.eval y = (-1) ^ p.natDegree * p.eval (-y) := by
    intro y; simp [q]
  have hqd : q.natDegree = p.natDegree := by
    rw [hqdef, Polynomial.natDegree_C_mul hs, pC_negcomp_natDegree]
  have hqc : q.leadingCoeff = p.leadingCoeff := by
    rw [hqdef, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, pC_negcomp_leadingCoeff]
    rw [mul_left_comm, ← mul_pow]; simp
  intro M
  obtain ⟨N, hN⟩ := pC_tendsto_top q (hqd ▸ hd) (hqc ▸ hc) M
  refine ⟨-N, fun x hx => ?_⟩
  have : M < q.eval (-x) := hN (-x) (by linarith)
  rw [hq, neg_neg] at this
  exact this

/-- Monic `p` of positive degree: if `p'` has no zero beyond `b`, then `p' > 0` there. -/
theorem pC_deriv_pos_right (p : Polynomial ℝ) (hm : p.Monic) (hd : 0 < p.natDegree) {b : ℝ}
    (h : ∀ x, b < x → p.derivative.eval x ≠ 0) : ∀ x, b < x → 0 < p.derivative.eval x := by
  intro x hx
  by_contra hneg
  have hlt : p.derivative.eval x < 0 := lt_of_le_of_ne (not_lt.mp hneg) (h x hx)
  have hanti : StrictAntiOn (fun t => p.eval t) (Ioi b) :=
    pC_anti_of p (convex_Ioi b) (by rw [interior_Ioi]; exact fun y hy => h y hy)
      (by rw [interior_Ioi]; exact hx) hlt
  obtain ⟨N, hN⟩ := pC_tendsto_top p hd (by rw [hm.leadingCoeff]; norm_num) (p.eval x)
  have h1 := hN (max N x + 1) (by linarith [le_max_left N x])
  have h2 := hanti (show b < x from hx) (show b < max N x + 1 by linarith [le_max_right N x])
    (by linarith [le_max_right N x])
  simp only at h1 h2
  linarith

/-- Monic `p` of degree `n > 0`: if `p'` has no zero before `a`, then `p'` has the sign
of `(−1)^(n+1)` there. -/
theorem pC_deriv_sign_left (p : Polynomial ℝ) (hm : p.Monic) (hd : 0 < p.natDegree) {a : ℝ}
    (h : ∀ x, x < a → p.derivative.eval x ≠ 0) :
    ∀ x, x < a → 0 < (-1) ^ (p.natDegree + 1) * p.derivative.eval x := by
  intro x hx
  have hx0 := h x hx
  have hint : ∀ y ∈ interior (Iio a), p.derivative.eval y ≠ 0 := by
    rw [interior_Iio]; exact fun y hy => h y hy
  have hxi : x ∈ interior (Iio a) := by rw [interior_Iio]; exact hx
  obtain ⟨N, hN⟩ := pC_tendsto_bot p hd (by rw [hm.leadingCoeff]; norm_num)
    ((-1) ^ p.natDegree * p.eval x)
  have hyN : min N x - 1 < N := by linarith [min_le_left N x]
  have hyx : min N x - 1 < x := by linarith [min_le_right N x]
  have hy := hN _ hyN
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hanti := pC_anti_of p (convex_Iio a) hint hxi hneg
    have hfy : p.eval x < p.eval (min N x - 1) :=
      hanti (show min N x - 1 < a by linarith) hx hyx
    rcases Nat.even_or_odd p.natDegree with he | ho
    · rw [pow_succ, he.neg_one_pow]; linarith
    · rw [ho.neg_one_pow] at hy; linarith
  · have hmono := pC_mono_of p (convex_Iio a) hint hxi hpos
    have hfy : p.eval (min N x - 1) < p.eval x :=
      hmono (show min N x - 1 < a by linarith) hx hyx
    rcases Nat.even_or_odd p.natDegree with he | ho
    · rw [he.neg_one_pow] at hy; linarith
    · rw [pow_succ, ho.neg_one_pow]; linarith

/-- A monic polynomial with some non-critical point has positive degree. -/
theorem pC_natDegree_pos (p : Polynomial ℝ) {x : ℝ} (hx : p.derivative.eval x ≠ 0) :
    0 < p.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · exact absurd (by rw [Polynomial.derivative_eq_zero.mpr h]; simp) hx
  · exact h

/-! ### Sign changes of `f'` at critical points -/

/-- `g` changes sign from `−` to `+` at `r` (so a function with derivative `g` has a
strict local minimum at `r`). -/
def pC_Up (g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ δ > 0, (∀ x ∈ Ioo (r - δ) r, g x < 0) ∧ ∀ x ∈ Ioo r (r + δ), 0 < g x

/-- `g` changes sign from `+` to `−` at `r`. -/
def pC_Down (g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ δ > 0, (∀ x ∈ Ioo (r - δ) r, 0 < g x) ∧ ∀ x ∈ Ioo r (r + δ), g x < 0

/-- A function cannot change sign both ways at the same point. -/
theorem pC_not_up_down (g : ℝ → ℝ) (r : ℝ) : ¬ (pC_Up g r ∧ pC_Down g r) := by
  rintro ⟨⟨δ₁, h₁, -, hu⟩, ⟨δ₂, h₂, -, hd⟩⟩
  have hm := lt_min h₁ h₂
  have m1 := min_le_left δ₁ δ₂
  have m2 := min_le_right δ₁ δ₂
  have a1 := hu (r + min δ₁ δ₂ / 2) ⟨by linarith, by linarith⟩
  have a2 := hd (r + min δ₁ δ₂ / 2) ⟨by linarith, by linarith⟩
  linarith

/-- If `p'(r) = 0 < p''(r)` then `p'` changes sign from `−` to `+` at `r`
(the argument of Spivak's Theorem 5). -/
theorem pC_up_of_second (p : Polynomial ℝ) {r : ℝ} (h1 : p.derivative.eval r = 0)
    (h2 : 0 < p.derivative.derivative.eval r) : pC_Up (fun t => p.derivative.eval t) r := by
  obtain ⟨δ, hδ, hq⟩ := pC_hasDeriv p.derivative r _ h2
  have hsign : ∀ t, 0 < |t - r| → |t - r| < δ → 0 < p.derivative.eval t / (t - r) := by
    intro t ht0 ht
    have h : |(p.derivative.eval (r + (t - r)) - p.derivative.eval r) / (t - r) -
        p.derivative.derivative.eval r| < p.derivative.derivative.eval r :=
      hq (t - r) (by rwa [sub_zero]) (by rwa [sub_zero])
    rw [show r + (t - r) = t by ring, h1, sub_zero] at h
    linarith [(abs_lt.mp h).1]
  refine ⟨δ, hδ, fun x hx => ?_, fun x hx => ?_⟩
  · have hxr : x - r < 0 := by linarith [hx.2]
    have hs := hsign x (by rw [abs_of_neg hxr]; linarith) (by rw [abs_of_neg hxr]; linarith [hx.1])
    rcases div_pos_iff.mp hs with h | h
    · linarith [h.2]
    · exact h.1
  · have hxr : 0 < x - r := by linarith [hx.1]
    have hs := hsign x (by rw [abs_of_pos hxr]; linarith) (by rw [abs_of_pos hxr]; linarith [hx.2])
    rcases div_pos_iff.mp hs with h | h
    · exact h.1
    · linarith [h.2]

/-- If `p'(r) = 0 > p''(r)` then `p'` changes sign from `+` to `−` at `r`. -/
theorem pC_down_of_second (p : Polynomial ℝ) {r : ℝ} (h1 : p.derivative.eval r = 0)
    (h2 : p.derivative.derivative.eval r < 0) : pC_Down (fun t => p.derivative.eval t) r := by
  have := pC_up_of_second (-p) (r := r) (by simp [h1]) (by simp; linarith)
  obtain ⟨δ, hδ, hl, hr⟩ := this
  refine ⟨δ, hδ, fun x hx => ?_, fun x hx => ?_⟩
  · have := hl x hx; simp at this; linarith
  · have := hr x hx; simp at this; linarith

/-- The zeros of a nonzero polynomial are isolated. -/
theorem pC_isolated (g : Polynomial ℝ) (hg : g ≠ 0) (r : ℝ) :
    ∃ δ > 0, ∀ x, x ≠ r → |x - r| < δ → g.eval x ≠ 0 := by
  have hfin : ({x | g.IsRoot x} \ {r}).Finite := (Polynomial.finite_setOf_isRoot hg).diff
  have hmem : ({x | g.IsRoot x} \ {r})ᶜ ∈ nhds r := hfin.isClosed.compl_mem_nhds (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ, fun x hxr hx h0 => ?_⟩
  have : x ∈ ({x | g.IsRoot x} \ {r})ᶜ := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hx)
  exact this ⟨h0, hxr⟩

/-- A local minimum of a polynomial function is a critical point. -/
theorem pC_locmin_crit (p : Polynomial ℝ) {r : ℝ} (h : IsLocalMinPoint (fun t => p.eval t) univ r) :
    p.derivative.eval r = 0 := by
  obtain ⟨δ, hδ, -, hm⟩ := h
  exact theorem1_min (a := r - δ) (b := r + δ) ⟨by linarith, by linarith⟩
    (fun y hy => hm y ⟨trivial, hy⟩) (pC_hasDeriv p r)

/-- A local maximum of a polynomial function is a critical point. -/
theorem pC_locmax_crit (p : Polynomial ℝ) {r : ℝ} (h : IsLocalMaxPoint (fun t => p.eval t) univ r) :
    p.derivative.eval r = 0 := by
  obtain ⟨δ, hδ, -, hm⟩ := h
  exact theorem1_max (a := r - δ) (b := r + δ) ⟨by linarith, by linarith⟩
    (fun y hy => hm y ⟨trivial, hy⟩) (pC_hasDeriv p r)

/-- Punctured-neighbourhood facts used below. -/
theorem pC_iso_sides (g : Polynomial ℝ) (hg : g ≠ 0) (r : ℝ) :
    ∃ δ > 0, (∀ z ∈ Ioo (r - δ) r, g.eval z ≠ 0) ∧ ∀ z ∈ Ioo r (r + δ), g.eval z ≠ 0 := by
  obtain ⟨δ, hδ, hiso⟩ := pC_isolated g hg r
  refine ⟨δ, hδ, fun z hz => hiso z (ne_of_lt hz.2) ?_, fun z hz => hiso z (ne_of_gt hz.1) ?_⟩
  · rw [abs_of_neg (by linarith [hz.2])]; linarith [hz.1]
  · rw [abs_of_pos (by linarith [hz.1])]; linarith [hz.2]

/-- For a polynomial with `p' ≠ 0`: `r` is a local minimum point iff `p'` changes sign
from `−` to `+` at `r`. -/
theorem pC_locmin_iff (p : Polynomial ℝ) (hp : p.derivative ≠ 0) (r : ℝ) :
    IsLocalMinPoint (fun t => p.eval t) univ r ↔ pC_Up (fun t => p.derivative.eval t) r := by
  constructor
  · intro hmin
    obtain ⟨δ, hδ, hL, hR⟩ := pC_iso_sides _ hp r
    refine ⟨δ, hδ, fun x hx => ?_, fun x hx => ?_⟩
    · rcases lt_or_gt_of_ne (hL x hx) with h | h
      · exact h
      · exfalso
        refine pC_not_min_left hx.2 (pC_mono p (convex_Icc x r) ?_) hmin
        rw [interior_Icc]
        intro y hy
        have hy' : y ∈ Ioo (r - δ) r := ⟨by linarith [hx.1, hy.1], hy.2⟩
        exact (pC_pos_iff_on _ ordConnected_Ioo hL hx hy').1 h
    · rcases lt_or_gt_of_ne (hR x hx) with h | h
      · exfalso
        refine pC_not_min_right hx.1 (pC_anti p (convex_Icc r x) ?_) hmin
        rw [interior_Icc]
        intro y hy
        have hy' : y ∈ Ioo r (r + δ) := ⟨hy.1, by linarith [hx.2, hy.2]⟩
        rcases lt_or_gt_of_ne (hR y hy') with h' | h'
        · exact h'
        · have := (pC_pos_iff_on _ ordConnected_Ioo hR hy' hx).1 h'; linarith
      · exact h
  · rintro ⟨δ, hδ, hl, hr⟩
    refine pC_locmin (a := r - δ / 2) (b := r + δ / 2) (by linarith) (by linarith)
      (pC_anti p (convex_Icc _ _) ?_) (pC_mono p (convex_Icc _ _) ?_)
    · rw [interior_Icc]; intro y hy; exact hl y ⟨by linarith [hy.1], hy.2⟩
    · rw [interior_Icc]; intro y hy; exact hr y ⟨hy.1, by linarith [hy.2]⟩

/-- For a polynomial with `p' ≠ 0`: `r` is a local maximum point iff `p'` changes sign
from `+` to `−` at `r`. -/
theorem pC_locmax_iff (p : Polynomial ℝ) (hp : p.derivative ≠ 0) (r : ℝ) :
    IsLocalMaxPoint (fun t => p.eval t) univ r ↔ pC_Down (fun t => p.derivative.eval t) r := by
  constructor
  · intro hmax
    obtain ⟨δ, hδ, hL, hR⟩ := pC_iso_sides _ hp r
    refine ⟨δ, hδ, fun x hx => ?_, fun x hx => ?_⟩
    · rcases lt_or_gt_of_ne (hL x hx) with h | h
      · exfalso
        refine pC_not_max_left hx.2 (pC_anti p (convex_Icc x r) ?_) hmax
        rw [interior_Icc]
        intro y hy
        have hy' : y ∈ Ioo (r - δ) r := ⟨by linarith [hx.1, hy.1], hy.2⟩
        rcases lt_or_gt_of_ne (hL y hy') with h' | h'
        · exact h'
        · have := (pC_pos_iff_on _ ordConnected_Ioo hL hy' hx).1 h'; linarith
      · exact h
    · rcases lt_or_gt_of_ne (hR x hx) with h | h
      · exact h
      · exfalso
        refine pC_not_max_right hx.1 (pC_mono p (convex_Icc r x) ?_) hmax
        rw [interior_Icc]
        intro y hy
        have hy' : y ∈ Ioo r (r + δ) := ⟨hy.1, by linarith [hx.2, hy.2]⟩
        exact (pC_pos_iff_on _ ordConnected_Ioo hR hx hy').1 h
  · rintro ⟨δ, hδ, hl, hr⟩
    refine pC_locmax (a := r - δ / 2) (b := r + δ / 2) (by linarith) (by linarith)
      (pC_mono p (convex_Icc _ _) ?_) (pC_anti p (convex_Icc _ _) ?_)
    · rw [interior_Icc]; intro y hy; exact hl y ⟨by linarith [hy.1], hy.2⟩
    · rw [interior_Icc]; intro y hy; exact hr y ⟨hy.1, by linarith [hy.2]⟩

/-! ## Problem 20 -/

/-- **Problem 20** (sketch the graph).  Let `f(x) = xⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀` have critical
points exactly `−1, 1, 2, 3, 4`, with critical values `6, 1, 2, 4, 3`.  The analytic content
of the sketch: necessarily `n ≥ 6`; `f` decreases on `[−1, 1]`, increases on `[1, 2]` and
`[2, 3]`, decreases on `[3, 4]` and increases on `[4, ∞)` with `f → ∞`; so `1` and `4` are
local minimum points, `3` is a local maximum point and `2` is not a local extremum.
* `n` even: `f` decreases on `(−∞, −1]`, `f → ∞` as `x → −∞`, and `−1` is not an extremum;
* `n` odd: `f` increases on `(−∞, −1]`, `f → −∞` as `x → −∞`, and `−1` is a local maximum. -/
theorem problem20 (p : Polynomial ℝ) (hm : p.Monic)
    (hcrit : ∀ x, IsCriticalPoint (fun t => p.eval t) x ↔
      x = -1 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4)
    (hv : p.eval (-1) = 6 ∧ p.eval 1 = 1 ∧ p.eval 2 = 2 ∧ p.eval 3 = 4 ∧ p.eval 4 = 3) :
    6 ≤ p.natDegree ∧
    StrictAntiOn (fun t => p.eval t) (Icc (-1) 1) ∧
    StrictMonoOn (fun t => p.eval t) (Icc 1 2) ∧
    StrictMonoOn (fun t => p.eval t) (Icc 2 3) ∧
    StrictAntiOn (fun t => p.eval t) (Icc 3 4) ∧
    StrictMonoOn (fun t => p.eval t) (Ici 4) ∧
    IsLocalMinPoint (fun t => p.eval t) univ 1 ∧
    IsLocalMaxPoint (fun t => p.eval t) univ 3 ∧
    IsLocalMinPoint (fun t => p.eval t) univ 4 ∧
    ¬ IsLocalMaxPoint (fun t => p.eval t) univ 2 ∧
    ¬ IsLocalMinPoint (fun t => p.eval t) univ 2 ∧
    ApproachesInfinityAtTop (fun t => p.eval t) ∧
    (Even p.natDegree →
      StrictAntiOn (fun t => p.eval t) (Iic (-1)) ∧
      ¬ IsLocalMaxPoint (fun t => p.eval t) univ (-1) ∧
      ¬ IsLocalMinPoint (fun t => p.eval t) univ (-1) ∧
      ∀ M : ℝ, ∃ N : ℝ, ∀ x, x < N → M < p.eval x) ∧
    (Odd p.natDegree →
      StrictMonoOn (fun t => p.eval t) (Iic (-1)) ∧
      IsLocalMaxPoint (fun t => p.eval t) univ (-1) ∧
      ∀ M : ℝ, ∃ N : ℝ, ∀ x, x < N → p.eval x < M) := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := hv
  have hz : ∀ x, p.derivative.eval x = 0 ↔ x = -1 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 :=
    fun x => (pC_crit_iff p x).symm.trans (hcrit x)
  have hne : ∀ x, x ≠ -1 → x ≠ 1 → x ≠ 2 → x ≠ 3 → x ≠ 4 → p.derivative.eval x ≠ 0 := by
    intro x h1 h2 h3 h4 h5 h
    rcases (hz x).1 h with h | h | h | h | h <;> contradiction
  have hd : 0 < p.natDegree := pC_natDegree_pos p (x := 0) (hne 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  have hIcc : ∀ u v : ℝ, (∀ x, u < x → x < v →
      x ≠ -1 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 4) →
      ∀ x ∈ interior (Icc u v), p.derivative.eval x ≠ 0 := by
    intro u v h x hx
    rw [interior_Icc] at hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := h x hx.1 hx.2
    exact hne x a1 a2 a3 a4 a5
  have i1 : StrictAntiOn (fun t => p.eval t) (Icc (-1) 1) := by
    rcases pC_dich p (convex_Icc (-1) 1) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith)) with h | h
    · have := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (-1 : ℝ) < 1)
      simp only at this; linarith
    · exact h
  have i2 : StrictMonoOn (fun t => p.eval t) (Icc 1 2) := by
    rcases pC_dich p (convex_Icc 1 2) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith)) with h | h
    · exact h
    · have := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) < 2)
      simp only at this; linarith
  have i3 : StrictMonoOn (fun t => p.eval t) (Icc 2 3) := by
    rcases pC_dich p (convex_Icc 2 3) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith)) with h | h
    · exact h
    · have := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (2 : ℝ) < 3)
      simp only at this; linarith
  have i4 : StrictAntiOn (fun t => p.eval t) (Icc 3 4) := by
    rcases pC_dich p (convex_Icc 3 4) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith)) with h | h
    · have := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (3 : ℝ) < 4)
      simp only at this; linarith
    · exact h
  have hright : ∀ x, 4 < x → p.derivative.eval x ≠ 0 := fun x hx =>
    hne x (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
      (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
      (by intro h; subst h; norm_num at hx)
  have i5 : StrictMonoOn (fun t => p.eval t) (Ici 4) :=
    pC_mono p (convex_Ici 4) (by
      rw [interior_Ici]; exact fun x hx => pC_deriv_pos_right p hm hd hright x hx)
  have hleft : ∀ x, x < -1 → p.derivative.eval x ≠ 0 := fun x hx =>
    hne x (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
      (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
      (by intro h; subst h; norm_num at hx)
  have hsl := pC_deriv_sign_left p hm hd hleft
  have hbot := pC_tendsto_bot p hd (by rw [hm.leadingCoeff]; norm_num)
  have hderiv0 : p.derivative ≠ 0 := fun h => by
    have := Polynomial.derivative_eq_zero.mp h; omega
  refine ⟨?_, i1, i2, i3, i4, i5, pC_locmin (a := -1) (b := 2) (by norm_num) (by norm_num) i1 i2,
    pC_locmax (a := 2) (b := 4) (by norm_num) (by norm_num) i3 i4,
    pC_locmin (a := 3) (b := 5) (by norm_num) (by norm_num) i4 (i5.mono Icc_subset_Ici_self),
    pC_not_max_right (b := 3) (by norm_num) i3, pC_not_min_left (a := 1) (by norm_num) i2,
    pC_tendsto_top p hd (by rw [hm.leadingCoeff]; norm_num), ?_, ?_⟩
  · -- the derivative has the five distinct roots `−1, 1, 2, 3, 4`
    have hcard : ({-1, 1, 2, 3, 4} : Finset ℝ).card ≤ p.derivative.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx
      rw [Polynomial.mem_roots hderiv0, Polynomial.IsRoot, hz]
      simpa using hx
    have h5 : ({-1, 1, 2, 3, 4} : Finset ℝ).card = 5 := by norm_num
    have := Polynomial.natDegree_derivative_le p
    omega
  · intro he
    have hanti : StrictAntiOn (fun t => p.eval t) (Iic (-1)) :=
      pC_anti p (convex_Iic (-1)) (by
        rw [interior_Iic]; intro x hx
        have := hsl x hx
        rw [pow_succ, he.neg_one_pow] at this; linarith)
    refine ⟨hanti, pC_not_max_left (a := -2) (by norm_num) (hanti.mono Icc_subset_Iic_self),
      pC_not_min_right (b := 1) (by norm_num) i1, fun M => ?_⟩
    obtain ⟨N, hN⟩ := hbot M
    refine ⟨N, fun x hx => ?_⟩
    have := hN x hx; rw [he.neg_one_pow] at this; linarith
  · intro ho
    have hmono : StrictMonoOn (fun t => p.eval t) (Iic (-1)) :=
      pC_mono p (convex_Iic (-1)) (by
        rw [interior_Iic]; intro x hx
        have := hsl x hx
        rw [pow_succ, ho.neg_one_pow] at this; linarith)
    refine ⟨hmono, pC_locmax (a := -2) (b := 1) (by norm_num) (by norm_num)
      (hmono.mono Icc_subset_Iic_self) i1, fun M => ?_⟩
    obtain ⟨N, hN⟩ := hbot (-M)
    refine ⟨N, fun x hx => ?_⟩
    have := hN x hx; rw [ho.neg_one_pow] at this; linarith

/-! ## Problem 21 -/

/-- **Problem 21(a)** (sketch the graph).  The critical points of
`f(x) = xⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀` are exactly `−1, 1, 2, 3`, and
`f''(−1) = 0`, `f''(1) > 0`, `f''(2) < 0`, `f''(3) = 0`.  Then `f` decreases on `[−1, 1]`,
increases on `[1, 2]`, decreases on `[2, 3]`, increases on `[3, ∞)` with `f → ∞`;
`1` and `3` are local minimum points and `2` is a local maximum point.  If `n` is even, `f`
decreases on `(−∞, −1]`, `f → ∞` as `x → −∞` and `−1` is not a local extremum; if `n` is odd,
`f` increases on `(−∞, −1]`, `f → −∞` as `x → −∞` and `−1` is a local maximum point.
(The data `f''(−1) = f''(3) = 0` is consistent with this but not needed.) -/
theorem problem21_a (p : Polynomial ℝ) (hm : p.Monic)
    (hcrit : ∀ x, IsCriticalPoint (fun t => p.eval t) x ↔ x = -1 ∨ x = 1 ∨ x = 2 ∨ x = 3)
    (h₁ : p.derivative.derivative.eval (-1) = 0) (h₂ : 0 < p.derivative.derivative.eval 1)
    (h₃ : p.derivative.derivative.eval 2 < 0) (h₄ : p.derivative.derivative.eval 3 = 0) :
    StrictAntiOn (fun t => p.eval t) (Icc (-1) 1) ∧
    StrictMonoOn (fun t => p.eval t) (Icc 1 2) ∧
    StrictAntiOn (fun t => p.eval t) (Icc 2 3) ∧
    StrictMonoOn (fun t => p.eval t) (Ici 3) ∧
    IsLocalMinPoint (fun t => p.eval t) univ 1 ∧
    IsLocalMaxPoint (fun t => p.eval t) univ 2 ∧
    IsLocalMinPoint (fun t => p.eval t) univ 3 ∧
    ApproachesInfinityAtTop (fun t => p.eval t) ∧
    (Even p.natDegree →
      StrictAntiOn (fun t => p.eval t) (Iic (-1)) ∧
      ¬ IsLocalMaxPoint (fun t => p.eval t) univ (-1) ∧
      ¬ IsLocalMinPoint (fun t => p.eval t) univ (-1) ∧
      ∀ M : ℝ, ∃ N : ℝ, ∀ x, x < N → M < p.eval x) ∧
    (Odd p.natDegree →
      StrictMonoOn (fun t => p.eval t) (Iic (-1)) ∧
      IsLocalMaxPoint (fun t => p.eval t) univ (-1) ∧
      ∀ M : ℝ, ∃ N : ℝ, ∀ x, x < N → p.eval x < M) := by
  have hz : ∀ x, p.derivative.eval x = 0 ↔ x = -1 ∨ x = 1 ∨ x = 2 ∨ x = 3 :=
    fun x => (pC_crit_iff p x).symm.trans (hcrit x)
  have hne : ∀ x, x ≠ -1 → x ≠ 1 → x ≠ 2 → x ≠ 3 → p.derivative.eval x ≠ 0 := by
    intro x h1 h2 h3 h4 h
    rcases (hz x).1 h with h | h | h | h <;> contradiction
  have hd : 0 < p.natDegree := pC_natDegree_pos p (x := 0) (hne 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have hIcc : ∀ u v : ℝ, (∀ x, u < x → x < v → x ≠ -1 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3) →
      ∀ x ∈ interior (Icc u v), p.derivative.eval x ≠ 0 := by
    intro u v h x hx
    rw [interior_Icc] at hx
    obtain ⟨a1, a2, a3, a4⟩ := h x hx.1 hx.2
    exact hne x a1 a2 a3 a4
  obtain ⟨δ, hδ, hl, hr⟩ := pC_up_of_second p ((hz 1).2 (by norm_num)) h₂
  obtain ⟨δ', hδ', hl', hr'⟩ := pC_down_of_second p ((hz 2).2 (by norm_num)) h₃
  have i1 : StrictAntiOn (fun t => p.eval t) (Icc (-1) 1) := by
    refine pC_anti_of p (convex_Icc (-1) 1) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith))
      (x₀ := max (1 - δ / 2) 0) ?_ (hl _ ⟨by linarith [le_max_left (1 - δ / 2) 0],
        max_lt (by linarith) (by norm_num)⟩)
    rw [interior_Icc]
    exact ⟨by linarith [le_max_right (1 - δ / 2) 0], max_lt (by linarith) (by norm_num)⟩
  have i2 : StrictMonoOn (fun t => p.eval t) (Icc 1 2) := by
    refine pC_mono_of p (convex_Icc 1 2) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith))
      (x₀ := min (1 + δ / 2) (3 / 2)) ?_ (hr _ ⟨lt_min (by linarith) (by norm_num),
        by linarith [min_le_left (1 + δ / 2) (3 / 2)]⟩)
    rw [interior_Icc]
    exact ⟨lt_min (by linarith) (by norm_num), by linarith [min_le_right (1 + δ / 2) (3 / 2)]⟩
  have i3 : StrictAntiOn (fun t => p.eval t) (Icc 2 3) := by
    refine pC_anti_of p (convex_Icc 2 3) (hIcc _ _ (fun x h1 h2 => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> linarith))
      (x₀ := min (2 + δ' / 2) (5 / 2)) ?_ (hr' _ ⟨lt_min (by linarith) (by norm_num),
        by linarith [min_le_left (2 + δ' / 2) (5 / 2)]⟩)
    rw [interior_Icc]
    exact ⟨lt_min (by linarith) (by norm_num), by linarith [min_le_right (2 + δ' / 2) (5 / 2)]⟩
  have hright : ∀ x, 3 < x → p.derivative.eval x ≠ 0 := fun x hx =>
    hne x (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
      (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
  have i4 : StrictMonoOn (fun t => p.eval t) (Ici 3) :=
    pC_mono p (convex_Ici 3) (by
      rw [interior_Ici]; exact fun x hx => pC_deriv_pos_right p hm hd hright x hx)
  have hleft : ∀ x, x < -1 → p.derivative.eval x ≠ 0 := fun x hx =>
    hne x (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
      (by intro h; subst h; norm_num at hx) (by intro h; subst h; norm_num at hx)
  have hsl := pC_deriv_sign_left p hm hd hleft
  have hbot := pC_tendsto_bot p hd (by rw [hm.leadingCoeff]; norm_num)
  refine ⟨i1, i2, i3, i4, pC_locmin (a := -1) (b := 2) (by norm_num) (by norm_num) i1 i2,
    pC_locmax (a := 1) (b := 3) (by norm_num) (by norm_num) i2 i3,
    pC_locmin (a := 2) (b := 4) (by norm_num) (by norm_num) i3 (i4.mono Icc_subset_Ici_self),
    pC_tendsto_top p hd (by rw [hm.leadingCoeff]; norm_num), ?_, ?_⟩
  · intro he
    have hanti : StrictAntiOn (fun t => p.eval t) (Iic (-1)) :=
      pC_anti p (convex_Iic (-1)) (by
        rw [interior_Iic]; intro x hx
        have := hsl x hx
        rw [pow_succ, he.neg_one_pow] at this; linarith)
    refine ⟨hanti, pC_not_max_left (a := -2) (by norm_num) (hanti.mono Icc_subset_Iic_self),
      pC_not_min_right (b := 1) (by norm_num) i1, fun M => ?_⟩
    obtain ⟨N, hN⟩ := hbot M
    refine ⟨N, fun x hx => ?_⟩
    have := hN x hx; rw [he.neg_one_pow] at this; linarith
  · intro ho
    have hmono : StrictMonoOn (fun t => p.eval t) (Iic (-1)) :=
      pC_mono p (convex_Iic (-1)) (by
        rw [interior_Iic]; intro x hx
        have := hsl x hx
        rw [pow_succ, ho.neg_one_pow] at this; linarith)
    refine ⟨hmono, pC_locmax (a := -2) (b := 1) (by norm_num) (by norm_num)
      (hmono.mono Icc_subset_Iic_self) i1, fun M => ?_⟩
    obtain ⟨N, hN⟩ := hbot (-M)
    refine ⟨N, fun x hx => ?_⟩
    have := hN x hx; rw [ho.neg_one_pow] at this; linarith

/-- The key obstruction for Problem 21(b): a monic polynomial cannot have a strict local
maximum (`f'(a) = 0 > f''(a)`) at its largest critical point. -/
theorem pC_no_last_max (p : Polynomial ℝ) (hm : p.Monic) {a : ℝ}
    (hright : ∀ x, a < x → p.derivative.eval x ≠ 0) (h1 : p.derivative.eval a = 0)
    (h2 : p.derivative.derivative.eval a < 0) : False := by
  have hd : 0 < p.natDegree := pC_natDegree_pos p (hright (a + 1) (by linarith))
  obtain ⟨δ, hδ, -, hr⟩ := pC_down_of_second p h1 h2
  have hneg := hr (a + δ / 2) ⟨by linarith, by linarith⟩
  have hpos := pC_deriv_pos_right p hm hd hright (a + δ / 2) (by linarith)
  simp only at hneg
  linarith

/-- **Problem 21(b).** No: there is no polynomial `xⁿ + ⋯ + a₀` with critical points exactly
`−1, 1, 2` and `f''(−1) = 0`, `f''(1) > 0`, `f''(2) < 0`, `f''(3) = 0`.  (Past its last critical
point `2`, a local maximum, `f` would decrease forever, but `f(x) → ∞`.) -/
theorem problem21_b : ¬ ∃ p : Polynomial ℝ, p.Monic ∧
    (∀ x, IsCriticalPoint (fun t => p.eval t) x ↔ x = -1 ∨ x = 1 ∨ x = 2) ∧
    p.derivative.derivative.eval (-1) = 0 ∧ 0 < p.derivative.derivative.eval 1 ∧
    p.derivative.derivative.eval 2 < 0 ∧ p.derivative.derivative.eval 3 = 0 := by
  rintro ⟨p, hm, hcrit, -, -, h₃, -⟩
  have hz : ∀ x, p.derivative.eval x = 0 ↔ x = -1 ∨ x = 1 ∨ x = 2 :=
    fun x => (pC_crit_iff p x).symm.trans (hcrit x)
  refine pC_no_last_max p hm (a := 2) (fun x hx h => ?_) ((hz 2).2 (by norm_num)) h₃
  rcases (hz x).1 h with h | h | h <;> subst h <;> norm_num at hx

/-! ## Problem 24 -/

open Classical in
/-- Counting sign changes of a polynomial `g` on `[a, b]` (no zeros at the ends):
(number of `−→+` changes) + [g(a) > 0] = (number of `+→−` changes) + [g(b) > 0]. -/
theorem pC_count (g : Polynomial ℝ) (a : ℝ) (S : Finset ℝ) :
    ∀ b, a ≤ b → g.eval a ≠ 0 → g.eval b ≠ 0 →
    (∀ x, x ∈ S ↔ x ∈ Icc a b ∧ g.eval x = 0) →
    (S.filter (fun r => pC_Up (fun t => g.eval t) r)).card + (if 0 < g.eval a then 1 else 0) =
    (S.filter (fun r => pC_Down (fun t => g.eval t) r)).card + (if 0 < g.eval b then 1 else 0) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro b hab ha hb hS
    have hsame : (0 < g.eval a ↔ 0 < g.eval b) :=
      pC_pos_iff_of_no_root g hab (fun z hz h0 => by simpa using (hS z).2 ⟨hz, h0⟩)
    simp only [Finset.filter_empty, Finset.card_empty, zero_add]
    by_cases h : 0 < g.eval a
    · rw [if_pos h, if_pos (hsame.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hsame.2 h'))]
  | insert m S' hlt ih =>
    intro b hab ha hb hS
    have hm := (hS m).1 (Finset.mem_insert_self m S')
    have hmS' : m ∉ S' := fun h => lt_irrefl m (hlt m h)
    have ham : a < m := lt_of_le_of_ne hm.1.1 (fun h => ha (h ▸ hm.2))
    have hmb : m < b := lt_of_le_of_ne hm.1.2 (fun h => hb (h ▸ hm.2))
    obtain ⟨c, hac, hcm, hcS⟩ : ∃ c, a < c ∧ c < m ∧ ∀ x ∈ S', x < c := by
      rcases S'.eq_empty_or_nonempty with h | h
      · exact ⟨(a + m) / 2, by linarith, by linarith, by simp [h]⟩
      · have hM := hlt _ (S'.max'_mem h)
        have := max_lt ham hM
        refine ⟨(max a (S'.max' h) + m) / 2, ?_, ?_, fun x hx => ?_⟩
        · linarith [le_max_left a (S'.max' h)]
        · linarith
        · linarith [S'.le_max' x hx, le_max_right a (S'.max' h)]
    have hzero : ∀ z ∈ Icc a b, g.eval z = 0 → z = m ∨ z < c := by
      intro z hz h0
      rcases Finset.mem_insert.1 ((hS z).2 ⟨hz, h0⟩) with h | h
      · exact Or.inl h
      · exact Or.inr (hcS z h)
    have hc0 : g.eval c ≠ 0 := fun h0 => by
      rcases hzero c ⟨hac.le, by linarith⟩ h0 with h | h <;> linarith
    have ih' := ih c hac.le ha hc0 (fun x => by
      constructor
      · intro hx
        have := (hS x).1 (Finset.mem_insert_of_mem hx)
        exact ⟨⟨this.1.1, (hcS x hx).le⟩, this.2⟩
      · rintro ⟨hx, h0⟩
        rcases Finset.mem_insert.1 ((hS x).2 ⟨⟨hx.1, by linarith [hx.2]⟩, h0⟩) with h | h
        · exfalso; linarith [hx.2]
        · exact h)
    have hL : ∀ x, c ≤ x → x < m → (0 < g.eval c ↔ 0 < g.eval x) := fun x h1 h2 =>
      pC_pos_iff_of_no_root g h1 (fun z hz h0 => by
        rcases hzero z ⟨by linarith [hz.1], by linarith [hz.2]⟩ h0 with h | h <;>
          linarith [hz.1, hz.2])
    have hR : ∀ x, m < x → x ≤ b → (0 < g.eval x ↔ 0 < g.eval b) := fun x h1 h2 =>
      pC_pos_iff_of_no_root g h2 (fun z hz h0 => by
        rcases hzero z ⟨by linarith [hz.1], hz.2⟩ h0 with h | h <;> linarith [hz.1])
    have hLne : ∀ x, c ≤ x → x < m → g.eval x ≠ 0 := fun x h1 h2 h0 => by
      rcases hzero x ⟨by linarith, by linarith⟩ h0 with h | h <;> linarith
    have hRne : ∀ x, m < x → x ≤ b → g.eval x ≠ 0 := fun x h1 h2 h0 => by
      rcases hzero x ⟨by linarith, h2⟩ h0 with h | h <;> linarith
    have hUp : pC_Up (fun t => g.eval t) m → (g.eval c < 0 ∧ 0 < g.eval b) := by
      rintro ⟨δ, hδ, hl, hr⟩
      have t1 := hl (max c (m - δ / 2))
        ⟨by linarith [le_max_right c (m - δ / 2)], max_lt hcm (by linarith)⟩
      have t2 := hr (min b (m + δ / 2))
        ⟨lt_min hmb (by linarith), by linarith [min_le_right b (m + δ / 2)]⟩
      simp only at t1 t2
      have e1 := hL (max c (m - δ / 2)) (le_max_left _ _) (max_lt hcm (by linarith))
      have e2 := hR (min b (m + δ / 2)) (lt_min hmb (by linarith)) (min_le_left _ _)
      refine ⟨?_, e2.1 t2⟩
      rcases lt_or_gt_of_ne hc0 with h | h
      · exact h
      · linarith [e1.1 h]
    have hDown : pC_Down (fun t => g.eval t) m → (0 < g.eval c ∧ g.eval b < 0) := by
      rintro ⟨δ, hδ, hl, hr⟩
      have t1 := hl (max c (m - δ / 2))
        ⟨by linarith [le_max_right c (m - δ / 2)], max_lt hcm (by linarith)⟩
      have t2 := hr (min b (m + δ / 2))
        ⟨lt_min hmb (by linarith), by linarith [min_le_right b (m + δ / 2)]⟩
      simp only at t1 t2
      have e1 := hL (max c (m - δ / 2)) (le_max_left _ _) (max_lt hcm (by linarith))
      have e2 := hR (min b (m + δ / 2)) (lt_min hmb (by linarith)) (min_le_left _ _)
      refine ⟨e1.2 t1, ?_⟩
      rcases lt_or_gt_of_ne hb with h | h
      · exact h
      · linarith [e2.2 h]
    have hUp' : g.eval c < 0 → 0 < g.eval b → pC_Up (fun t => g.eval t) m := by
      intro h1 h2
      refine ⟨min (m - c) (b - m), lt_min (by linarith) (by linarith), fun x hx => ?_,
        fun x hx => ?_⟩
      · have hx1 : c < x := by linarith [hx.1, min_le_left (m - c) (b - m)]
        rcases lt_or_gt_of_ne (hLne x hx1.le hx.2) with h | h
        · exact h
        · linarith [(hL x hx1.le hx.2).2 h]
      · have hx2 : x < b := by linarith [hx.2, min_le_right (m - c) (b - m)]
        exact (hR x hx.1 hx2.le).2 h2
    have hDown' : 0 < g.eval c → g.eval b < 0 → pC_Down (fun t => g.eval t) m := by
      intro h1 h2
      refine ⟨min (m - c) (b - m), lt_min (by linarith) (by linarith), fun x hx => ?_,
        fun x hx => ?_⟩
      · have hx1 : c < x := by linarith [hx.1, min_le_left (m - c) (b - m)]
        exact (hL x hx1.le hx.2).1 h1
      · have hx2 : x < b := by linarith [hx.2, min_le_right (m - c) (b - m)]
        rcases lt_or_gt_of_ne (hRne x hx.1 hx2.le) with h | h
        · exact h
        · linarith [(hR x hx.1 hx2.le).1 h]
    have hn1 : m ∉ S'.filter (fun r => pC_Up (fun t => g.eval t) r) :=
      fun h => hmS' (Finset.mem_filter.1 h).1
    have hn2 : m ∉ S'.filter (fun r => pC_Down (fun t => g.eval t) r) :=
      fun h => hmS' (Finset.mem_filter.1 h).1
    rw [Finset.filter_insert, Finset.filter_insert]
    rcases lt_or_gt_of_ne hc0 with hc | hc <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · have u : ¬ pC_Up (fun t => g.eval t) m := fun h => by linarith [(hUp h).2]
      have d : ¬ pC_Down (fun t => g.eval t) m := fun h => by linarith [(hDown h).1]
      rw [if_neg u, if_neg d, if_neg (not_lt.2 hb'.le)]
      rw [if_neg (not_lt.2 hc.le)] at ih'
      exact ih'
    · have u := hUp' hc hb'
      have d : ¬ pC_Down (fun t => g.eval t) m := fun h => by linarith [(hDown h).1]
      rw [if_pos u, if_neg d, if_pos hb', Finset.card_insert_of_notMem hn1]
      rw [if_neg (not_lt.2 hc.le)] at ih'
      omega
    · have u : ¬ pC_Up (fun t => g.eval t) m := fun h => by linarith [(hUp h).1]
      have d := hDown' hc hb'
      rw [if_neg u, if_pos d, if_neg (not_lt.2 hb'.le), Finset.card_insert_of_notMem hn2]
      rw [if_pos hc] at ih'
      omega
    · have u : ¬ pC_Up (fun t => g.eval t) m := fun h => by linarith [(hUp h).1]
      have d : ¬ pC_Down (fun t => g.eval t) m := fun h => by linarith [(hDown h).2]
      rw [if_neg u, if_neg d, if_pos hb']
      rw [if_pos hc] at ih'
      exact ih'

open Classical in
/-- For a monic polynomial of positive degree `n`, the local minimum / maximum points are
exactly the `−→+` / `+→−` sign changes of `f'`, and these numbers satisfy
`#min + [n odd] = #max + 1`. -/
theorem pC_count_poly (p : Polynomial ℝ) (hm : p.Monic) (hd : 0 < p.natDegree) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ p.derivative.eval x = 0) ∧
      {x | IsLocalMinPoint (fun t => p.eval t) univ x} =
        ↑(S.filter (fun r => pC_Up (fun t => p.derivative.eval t) r)) ∧
      {x | IsLocalMaxPoint (fun t => p.eval t) univ x} =
        ↑(S.filter (fun r => pC_Down (fun t => p.derivative.eval t) r)) ∧
      (S.filter (fun r => pC_Up (fun t => p.derivative.eval t) r)).card +
          (if Even p.natDegree then 0 else 1) =
        (S.filter (fun r => pC_Down (fun t => p.derivative.eval t) r)).card + 1 := by
  have hg : p.derivative ≠ 0 := fun h => by
    have := Polynomial.derivative_eq_zero.mp h; omega
  set S := p.derivative.roots.toFinset with hSdef
  have hS : ∀ x, x ∈ S ↔ p.derivative.eval x = 0 := by
    intro x; rw [hSdef, Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def]
  obtain ⟨B, hB⟩ := S.bddAbove
  obtain ⟨A, hA⟩ := S.bddBelow
  have hright : ∀ x, B < x → p.derivative.eval x ≠ 0 := fun x hx h0 => by
    have := hB ((hS x).2 h0); linarith
  have hleft : ∀ x, x < A → p.derivative.eval x ≠ 0 := fun x hx h0 => by
    have := hA ((hS x).2 h0); linarith
  set a := A - 1
  set b := max (B + 1) a
  have hbpos : 0 < p.derivative.eval b :=
    pC_deriv_pos_right p hm hd hright b (by linarith [le_max_left (B + 1) a])
  have hasign := pC_deriv_sign_left p hm hd hleft a (by simp only [a]; linarith)
  have ha0 : p.derivative.eval a ≠ 0 := fun h => by rw [h, mul_zero] at hasign; linarith
  have hcount := pC_count p.derivative a S b (le_max_right _ _) ha0 hbpos.ne' (fun x => by
    constructor
    · intro hx
      refine ⟨⟨?_, ?_⟩, (hS x).1 hx⟩
      · have := hA hx; simp only [a]; linarith
      · have := hB hx; linarith [le_max_left (B + 1) a]
    · exact fun h => (hS x).2 h.2)
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_setOf_eq, Finset.coe_filter]
    constructor
    · intro h
      exact ⟨(hS x).2 (pC_locmin_crit p h), (pC_locmin_iff p hg x).1 h⟩
    · intro h
      exact (pC_locmin_iff p hg x).2 h.2
  · ext x
    simp only [Set.mem_setOf_eq, Finset.coe_filter]
    constructor
    · intro h
      exact ⟨(hS x).2 (pC_locmax_crit p h), (pC_locmax_iff p hg x).1 h⟩
    · intro h
      exact (pC_locmax_iff p hg x).2 h.2
  · rw [if_pos hbpos] at hcount
    rcases Nat.even_or_odd p.natDegree with he | ho
    · rw [pow_succ, he.neg_one_pow] at hasign
      have hneg : ¬ 0 < p.derivative.eval a := by linarith
      rw [if_neg hneg] at hcount
      rw [if_pos he]
      exact hcount
    · rw [pow_succ, ho.neg_one_pow] at hasign
      have hpos : 0 < p.derivative.eval a := by linarith
      rw [if_pos hpos] at hcount
      rw [if_neg (Nat.not_even_iff_odd.2 ho)]
      exact hcount

/-- **Problem 24(c).** If `f(x) = xⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀` (`n ≥ 1`) has `k₁` local maximum
points and `k₂` local minimum points, then `k₂ = k₁ + 1` if `n` is even and `k₂ = k₁` if
`n` is odd.  (Both sets are finite.) -/
theorem problem24_c (p : Polynomial ℝ) (hm : p.Monic) (hd : 0 < p.natDegree) :
    {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.Finite ∧
    {x | IsLocalMinPoint (fun t => p.eval t) univ x}.Finite ∧
    (Even p.natDegree → {x | IsLocalMinPoint (fun t => p.eval t) univ x}.ncard =
      {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.ncard + 1) ∧
    (Odd p.natDegree → {x | IsLocalMinPoint (fun t => p.eval t) univ x}.ncard =
      {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.ncard) := by
  classical
  obtain ⟨S, hS, hmin, hmax, hc⟩ := pC_count_poly p hm hd
  rw [hmin, hmax, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine ⟨Finset.finite_toSet _, Finset.finite_toSet _, fun he => ?_, fun ho => ?_⟩
  · rw [if_pos he] at hc; omega
  · rw [if_neg (Nat.not_even_iff_odd.2 ho)] at hc; omega

/-- When every critical point is nondegenerate (`f'' ≠ 0`), each is a local maximum or a
local minimum: `#critical = #min + #max`, and `#critical < n`. -/
theorem pC_crit_split (p : Polynomial ℝ) (hm : p.Monic) (hd : 0 < p.natDegree)
    (h2 : ∀ x, p.derivative.eval x = 0 → p.derivative.derivative.eval x ≠ 0) :
    {x | IsCriticalPoint (fun t => p.eval t) x}.ncard =
      {x | IsLocalMinPoint (fun t => p.eval t) univ x}.ncard +
        {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.ncard ∧
    {x | IsCriticalPoint (fun t => p.eval t) x}.ncard < p.natDegree := by
  classical
  obtain ⟨S, hS, hmin, hmax, -⟩ := pC_count_poly p hm hd
  have hg : p.derivative ≠ 0 := fun h => by
    have := Polynomial.derivative_eq_zero.mp h; omega
  have hcrit : {x | IsCriticalPoint (fun t => p.eval t) x} = ↑S := by
    ext x; simp only [Set.mem_setOf_eq, Finset.mem_coe, pC_crit_iff, hS]
  have hunion : S.filter (fun r => pC_Up (fun t => p.derivative.eval t) r) ∪
      S.filter (fun r => pC_Down (fun t => p.derivative.eval t) r) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      have h0 := (hS x).1 hx
      rcases lt_or_gt_of_ne (h2 x h0) with h | h
      · exact Or.inr ⟨hx, pC_down_of_second p h0 h⟩
      · exact Or.inl ⟨hx, pC_up_of_second p h0 h⟩
  have hdisj : Disjoint (S.filter (fun r => pC_Up (fun t => p.derivative.eval t) r))
      (S.filter (fun r => pC_Down (fun t => p.derivative.eval t) r)) :=
    Finset.disjoint_filter.2 (fun x _ hu hdn => pC_not_up_down _ _ ⟨hu, hdn⟩)
  rw [hcrit, hmin, hmax, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← hunion]
    exact Finset.card_union_of_disjoint hdisj
  · have h1 : S.card ≤ p.derivative.roots.card := by
      have : S = p.derivative.roots.toFinset := by
        ext x; rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def]
      rw [this]; exact Multiset.toFinset_card_le _
    have h2 := Polynomial.card_roots' p.derivative
    have h3 := Polynomial.natDegree_derivative_le p
    omega

/-- **Problem 24(a).** If `f(x) = xⁿ + aₙ₋₁xⁿ⁻¹ + ⋯ + a₀` has exactly `k` critical points and
`f''(x) ≠ 0` at each of them, then `n − k` is odd. -/
theorem problem24_a (p : Polynomial ℝ) (hm : p.Monic) {k : ℕ}
    (hk : {x | IsCriticalPoint (fun t => p.eval t) x}.ncard = k)
    (h2 : ∀ x, IsCriticalPoint (fun t => p.eval t) x → p.derivative.derivative.eval x ≠ 0) :
    Odd (p.natDegree - k) := by
  have h2' : ∀ x, p.derivative.eval x = 0 → p.derivative.derivative.eval x ≠ 0 :=
    fun x hx => h2 x ((pC_crit_iff p x).2 hx)
  have hd : 0 < p.natDegree := by
    rcases Nat.eq_zero_or_pos p.natDegree with h | h
    · exfalso
      have h0 : p.derivative = 0 := Polynomial.derivative_eq_zero.mpr h
      exact h2' 0 (by rw [h0]; simp) (by rw [h0]; simp)
    · exact h
  obtain ⟨hsplit, hlt⟩ := pC_crit_split p hm hd h2'
  obtain ⟨-, -, he, ho⟩ := problem24_c p hm hd
  rcases Nat.even_or_odd p.natDegree with ⟨j, hj⟩ | ⟨j, hj⟩
  · have := he ⟨j, hj⟩
    exact ⟨j - {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.ncard - 1, by omega⟩
  · have := ho ⟨j, hj⟩
    exact ⟨j - {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.ncard, by omega⟩

/-- Every polynomial has an antiderivative polynomial (coefficients `a_m/(m+1)`). -/
theorem pC_antideriv (g : Polynomial ℝ) :
    ∃ F : Polynomial ℝ, F.derivative = g ∧ ∀ m : ℕ, F.coeff (m + 1) = g.coeff m / (m + 1) := by
  set F : Polynomial ℝ :=
    ∑ i ∈ Finset.range (g.natDegree + 1), C (g.coeff i / (i + 1)) * X ^ (i + 1) with hFdef
  have hF : ∀ m : ℕ, F.coeff (m + 1) = g.coeff m / (m + 1) := by
    intro m
    simp only [hFdef, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, add_left_inj,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  refine ⟨F, ?_, hF⟩
  ext m
  rw [Polynomial.coeff_derivative, hF]
  field_simp

/-- The construction behind Problems 24(b), (d) (Spivak's hint):
`f' = n · ∏_{i<K} (x − i) · (1 + x²)^l` with `K + 2l = n − 1`. -/
theorem pC_construct (n K : ℕ) (hK : Odd (n - K)) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = n ∧
      (∀ x, p.derivative.eval x = 0 ↔ x ∈ (Finset.range K).image (fun i : ℕ => (i : ℝ))) ∧
      ∀ x, p.derivative.eval x = 0 → p.derivative.derivative.eval x ≠ 0 := by
  obtain ⟨l, hl⟩ := hK
  have hn : n = K + 2 * l + 1 := by omega
  set R : Polynomial ℝ := ∏ i ∈ Finset.range K, (X - C (i : ℝ)) with hR
  set Q : Polynomial ℝ := (X ^ 2 + C 1) ^ l with hQ
  have hRm : R.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hQm : Q.Monic := (Polynomial.monic_X_pow_add_C 1 (by norm_num)).pow l
  have hRd : R.natDegree = K := by
    rw [hR, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hQd : Q.natDegree = 2 * l := by
    rw [hQ, (Polynomial.monic_X_pow_add_C 1 (by norm_num)).natDegree_pow,
      Polynomial.natDegree_X_pow_add_C]; ring
  have hMm : (R * Q).Monic := hRm.mul hQm
  have hMd : (R * Q).natDegree = K + 2 * l := by rw [hRm.natDegree_mul hQm, hRd, hQd]
  set g : Polynomial ℝ := C (n : ℝ) * (R * Q) with hg
  obtain ⟨F, hFd, hFc⟩ := pC_antideriv g
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hgc : ∀ j, g.coeff j = n * (R * Q).coeff j := fun j => Polynomial.coeff_C_mul _
  have hFn : F.coeff n = 1 := by
    rw [hn, hFc, hgc, ← hMd, hMm.coeff_natDegree, hMd]; push_cast; field_simp; exact_mod_cast hn
  have hFhi : ∀ m, n < m → F.coeff m = 0 := by
    intro m hm'
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hFc, hgc, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (R * Q).natDegree < j)]
    simp
  have hFdeg : F.natDegree = n := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun m hm' => hFhi m (by exact_mod_cast hm')))
    (by rw [hFn]; norm_num)
  have hev : ∀ x, g.eval x = n * (∏ i ∈ Finset.range K, (x - i)) * (x ^ 2 + 1) ^ l := by
    intro x; simp [hg, hR, hQ, Polynomial.eval_prod]; ring
  refine ⟨F, ?_, hFdeg, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hFdeg, hFn]
  · intro x
    rw [hFd, hev, Finset.mem_image]
    have hq : (x ^ 2 + 1) ^ l ≠ 0 := by positivity
    rw [mul_eq_zero, mul_eq_zero, or_iff_right hn0, or_iff_left hq, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, (sub_eq_zero.1 h).symm⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hi, sub_eq_zero.2 h.symm⟩
  · intro x hx
    rw [hFd]
    rw [hFd, hev, mul_eq_zero, mul_eq_zero, or_iff_right hn0,
      or_iff_left (by positivity : (x ^ 2 + 1) ^ l ≠ 0), Finset.prod_eq_zero_iff] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    rw [sub_eq_zero] at hxj
    subst hxj
    have hfac : g = (X - C (j : ℝ)) *
        (C (n : ℝ) * (∏ i ∈ (Finset.range K).erase j, (X - C (i : ℝ))) * Q) := by
      rw [hg, hR, ← Finset.mul_prod_erase _ _ hj]; ring
    rw [hfac, Polynomial.derivative_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_prod, hQ, Polynomial.eval_pow]
    refine mul_ne_zero (mul_ne_zero hn0 ?_) (by positivity)
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [sub_ne_zero]
    exact_mod_cast (Finset.ne_of_mem_erase hi).symm

/-- **Problem 24(b).** If `n − k` is odd there is a polynomial `xⁿ + ⋯ + a₀` of degree `n`
with exactly `k` critical points (all of them nondegenerate). -/
theorem problem24_b (n k : ℕ) (h : Odd (n - k)) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = n ∧
      {x | IsCriticalPoint (fun t => p.eval t) x}.ncard = k ∧
      ∀ x, IsCriticalPoint (fun t => p.eval t) x → p.derivative.derivative.eval x ≠ 0 := by
  obtain ⟨p, hm, hdeg, hz, h2⟩ := pC_construct n k h
  refine ⟨p, hm, hdeg, ?_, fun x hx => h2 x ((pC_crit_iff p x).1 hx)⟩
  have : {x | IsCriticalPoint (fun t => p.eval t) x} =
      ↑((Finset.range k).image (fun i : ℕ => (i : ℝ))) := by
    ext x; simp only [Set.mem_setOf_eq, Finset.mem_coe, pC_crit_iff, hz]
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range]

/-- **Problem 24(d).** If `k₂ = k₁ + 1` (`n` even) or `k₂ = k₁` (`n` odd) and `k₁ + k₂ < n`,
there is a polynomial `xⁿ + ⋯ + a₀` of degree `n` with exactly `k₁` local maximum points and
`k₂` local minimum points. -/
theorem problem24_d (n k₁ k₂ : ℕ) (hpar : (Even n → k₂ = k₁ + 1) ∧ (Odd n → k₂ = k₁))
    (hlt : k₁ + k₂ < n) :
    ∃ p : Polynomial ℝ, p.Monic ∧ p.natDegree = n ∧
      {x | IsLocalMaxPoint (fun t => p.eval t) univ x}.ncard = k₁ ∧
      {x | IsLocalMinPoint (fun t => p.eval t) univ x}.ncard = k₂ := by
  have hodd : Odd (n - (k₁ + k₂)) := by
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have := hpar.1 ⟨j, hj⟩; exact ⟨j - k₁ - 1, by omega⟩
    · have := hpar.2 ⟨j, hj⟩; exact ⟨j - k₁, by omega⟩
  obtain ⟨p, hm, hdeg, hcard, h2⟩ := problem24_b n (k₁ + k₂) hodd
  have hd : 0 < p.natDegree := by omega
  obtain ⟨hsplit, -⟩ := pC_crit_split p hm hd (fun x hx => h2 x ((pC_crit_iff p x).2 hx))
  obtain ⟨-, -, he, ho⟩ := problem24_c p hm hd
  refine ⟨p, hm, hdeg, ?_⟩
  rw [hdeg] at he ho
  rcases Nat.even_or_odd n with hn | hn
  · have h1 := he hn; have h3 := hpar.1 hn; omega
  · have h1 := ho hn; have h3 := hpar.2 hn; omega

/-! ## Problem 22: the graph of a rational function -/

/-- Mathlib's `Tendsto f atTop (𝓝 l)` gives Spivak's `lim_{x→∞} f(x) = l`. -/
theorem pC_atTop_of_tendsto {f : ℝ → ℝ} {l : ℝ} (h : Filter.Tendsto f Filter.atTop (nhds l)) :
    ApproachesAtTop f l := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
  exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

/-- Mathlib's `Tendsto f atTop atTop` gives `lim_{x→∞} f(x) = ∞`. -/
theorem pC_infTop_of_tendsto {f : ℝ → ℝ} (h : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ApproachesInfinityAtTop f := by
  intro M
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 h (M + 1)
  exact ⟨N, fun x hx => by linarith [hN x hx.le]⟩

/-- The behaviour of `p/q` at `+∞`, by comparing degrees. -/
theorem pC_rat_top (p q : Polynomial ℝ) (hq : q ≠ 0) :
    (p.natDegree < q.natDegree → ApproachesAtTop (fun x => p.eval x / q.eval x) 0) ∧
    (p ≠ 0 → p.natDegree = q.natDegree →
      ApproachesAtTop (fun x => p.eval x / q.eval x) (p.leadingCoeff / q.leadingCoeff)) ∧
    (q.natDegree < p.natDegree → ApproachesInfinityAtTop (fun x => |p.eval x / q.eval x|)) :=
  ⟨fun h => pC_atTop_of_tendsto
      (Polynomial.div_tendsto_atTop_zero_of_degree_lt p q (Polynomial.degree_lt_degree h)),
    fun hp h => pC_atTop_of_tendsto
      (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq p q
        (by rw [Polynomial.degree_eq_natDegree hp, Polynomial.degree_eq_natDegree hq, h])),
    fun h => pC_infTop_of_tendsto
      (Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt p q (Polynomial.degree_lt_degree h) hq)⟩

/-- **Problem 22 (i): behaviour at `±∞`.**  For a rational function `f = p/q` (`q ≠ 0`):
if `deg p < deg q` then `f → 0` at `±∞`; if `deg p = deg q` then `f → aₙ/bₙ` (ratio of leading
coefficients) at `±∞`; if `deg p > deg q` then `|f| → ∞` at `±∞`. -/
theorem problem22_infinity (p q : Polynomial ℝ) (hq : q ≠ 0) :
    (p.natDegree < q.natDegree →
      ApproachesAtTop (fun x => p.eval x / q.eval x) 0 ∧
      ApproachesAtBot (fun x => p.eval x / q.eval x) 0) ∧
    (p ≠ 0 → p.natDegree = q.natDegree →
      ApproachesAtTop (fun x => p.eval x / q.eval x) (p.leadingCoeff / q.leadingCoeff) ∧
      ApproachesAtBot (fun x => p.eval x / q.eval x) (p.leadingCoeff / q.leadingCoeff)) ∧
    (q.natDegree < p.natDegree →
      ApproachesInfinityAtTop (fun x => |p.eval x / q.eval x|) ∧
      ∀ M : ℝ, ∃ N : ℝ, ∀ x, x < N → M < |p.eval x / q.eval x|) := by
  obtain ⟨t1, t2, t3⟩ := pC_rat_top p q hq
  obtain ⟨b1, b2, b3⟩ := pC_rat_top (p.comp (-X)) (q.comp (-X)) (pC_negcomp_ne_zero hq)
  simp only [pC_negcomp_eval, pC_negcomp_natDegree] at b1 b2 b3
  refine ⟨fun h => ⟨t1 h, fun ε hε => ?_⟩, fun hp h => ⟨t2 hp h, fun ε hε => ?_⟩,
    fun h => ⟨t3 h, fun M => ?_⟩⟩
  · obtain ⟨N, hN⟩ := b1 h ε hε
    exact ⟨-N, fun x hx => by have := hN (-x) (by linarith); simp only [neg_neg] at this ⊢; exact this⟩
  · have hl : (p.comp (-X)).leadingCoeff / (q.comp (-X)).leadingCoeff =
        p.leadingCoeff / q.leadingCoeff := by
      rw [pC_negcomp_leadingCoeff, pC_negcomp_leadingCoeff, h]
      exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))
    obtain ⟨N, hN⟩ := b2 (pC_negcomp_ne_zero hp) h ε hε
    refine ⟨-N, fun x hx => ?_⟩
    have := hN (-x) (by linarith)
    simp only [neg_neg, hl] at this ⊢; exact this
  · obtain ⟨N, hN⟩ := b3 h M
    exact ⟨-N, fun x hx => by have := hN (-x) (by linarith); simp only [neg_neg] at this ⊢; exact this⟩

/-- **Problem 22 (ii): vertical asymptotes.**  At a zero `a` of `q` which is not a zero of `p`,
`|f(x)| → ∞` as `x → a`. -/
theorem problem22_pole (p q : Polynomial ℝ) (hq : q ≠ 0) {a : ℝ} (hqa : q.eval a = 0)
    (hpa : p.eval a ≠ 0) : ApproachesInfinity (fun x => |p.eval x / q.eval x|) a := by
  intro N
  have hpa' : 0 < |p.eval a| := abs_pos.2 hpa
  set c := |p.eval a| / 2 with hc
  have hc0 : 0 < c := by positivity
  set e := c / (|N| + 1) with he
  have he0 : 0 < e := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1 p.continuous a c hc0
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.1 q.continuous a e he0
  obtain ⟨δ₃, hδ₃, h₃⟩ := pC_isolated q hq a
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun x hx0 hx => ?_⟩
  have hx1 : |x - a| < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - a| < δ₂ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hx3 : |x - a| < δ₃ := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hp1 := h₁ x (by rwa [Real.dist_eq])
  have hq1 := h₂ x (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hp1 hq1
  rw [hqa, sub_zero] at hq1
  have hq0 : q.eval x ≠ 0 := h₃ x (fun h => by rw [h, sub_self, abs_zero] at hx0; exact lt_irrefl 0 hx0) hx3
  have hqpos : 0 < |q.eval x| := abs_pos.2 hq0
  have hpbig : c < |p.eval x| := by
    have := abs_sub_abs_le_abs_sub (p.eval a) (p.eval x)
    rw [abs_sub_comm] at this
    linarith
  show N < |p.eval x / q.eval x|
  rw [abs_div, lt_div_iff₀ hqpos]
  have hce : (|N| + 1) * e = c := by rw [he]; field_simp
  have k1 : N * |q.eval x| ≤ |N| * |q.eval x| :=
    mul_le_mul_of_nonneg_right (le_abs_self N) (abs_nonneg _)
  have k2 : (|N| + 1) * |q.eval x| < (|N| + 1) * e :=
    mul_lt_mul_of_pos_left hq1 (by positivity)
  nlinarith

/-- **Problem 22 (iii): differentiability.**  Where `q(x) ≠ 0`, `f = p/q` is differentiable
with `f' = (p'q − pq')/q²`. -/
theorem problem22_deriv (p q : Polynomial ℝ) {x : ℝ} (hx : q.eval x ≠ 0) :
    HasDerivAtPoint (fun t => p.eval t / q.eval t) x
      ((p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / q.eval x ^ 2) :=
  Bridge.of_hasDerivAt ((p.hasDerivAt x).div (q.hasDerivAt x) hx)

/-- A set of zeros of a nonzero polynomial `g` is finite with at most `deg g` elements. -/
theorem pC_roots_bound (g : Polynomial ℝ) (hg : g ≠ 0) {T : Set ℝ}
    (hT : ∀ x ∈ T, g.eval x = 0) : T.Finite ∧ T.ncard ≤ g.natDegree := by
  have hsub : T ⊆ ↑g.roots.toFinset := fun x hx => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot.def]
    exact hT x hx
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc T.ncard ≤ (↑g.roots.toFinset : Set ℝ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = g.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' g

/-- **Problem 22 (iv): finiteness.**  A rational function `f = p/q` (`p, q ≠ 0`) has at most
`deg q` vertical asymptotes (zeros of `q`), at most `deg p` zeros, and — unless
`p'q − pq' = 0` identically (i.e. `f` is locally constant) — at most `deg (p'q − pq')`
critical points.  Hence the line splits into finitely many intervals on each of which `f` is
monotone. -/
theorem problem22_finite (p q : Polynomial ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    ({x | q.eval x = 0}.Finite ∧ {x | q.eval x = 0}.ncard ≤ q.natDegree) ∧
    ({x | q.eval x ≠ 0 ∧ p.eval x / q.eval x = 0}.Finite ∧
      {x | q.eval x ≠ 0 ∧ p.eval x / q.eval x = 0}.ncard ≤ p.natDegree) ∧
    (p.derivative * q - p * q.derivative ≠ 0 →
      {x | q.eval x ≠ 0 ∧ IsCriticalPoint (fun t => p.eval t / q.eval t) x}.Finite ∧
      {x | q.eval x ≠ 0 ∧ IsCriticalPoint (fun t => p.eval t / q.eval t) x}.ncard ≤
        (p.derivative * q - p * q.derivative).natDegree) := by
  refine ⟨pC_roots_bound q hq (fun x hx => hx), pC_roots_bound p hp (fun x hx => ?_),
    fun hW => pC_roots_bound _ hW (fun x hx => ?_)⟩
  · rcases div_eq_zero_iff.1 hx.2 with h | h
    · exact h
    · exact absurd h hx.1
  · have h1 := Bridge.to_hasDerivAt (problem22_deriv p q hx.1)
    have h2 := Bridge.to_hasDerivAt hx.2
    have h3 := h1.unique h2
    rw [div_eq_zero_iff] at h3
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    rcases h3 with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hx.1

/-! ## Problem 23(b) -/

/-- Problem 23(b) when `n ≤ m`: `p = ∏_{i<m}(x − i) + xⁿ` and `q = xⁿ`. -/
theorem pC_23 (m n : ℕ) (h : n ≤ m) : ∃ p q : Polynomial ℝ, p.natDegree = m ∧ q.natDegree = n ∧
    ∀ x, p.eval x = q.eval x ↔ x ∈ (Finset.range m).image (fun i : ℕ => (i : ℝ)) := by
  set R : Polynomial ℝ := ∏ i ∈ Finset.range m, (X - C (i : ℝ)) with hR
  have hRm : R.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hRd : R.natDegree = m := by
    rw [hR, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hRe : ∀ x, R.eval x = ∏ i ∈ Finset.range m, (x - i) := by
    intro x; simp [hR, Polynomial.eval_prod]
  refine ⟨R + X ^ n, X ^ n, ?_, Polynomial.natDegree_X_pow n, fun x => ?_⟩
  · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact (Polynomial.natDegree_add_le _ _).trans
        (by rw [hRd, Polynomial.natDegree_X_pow]; exact max_le le_rfl h)
    · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
        show R.coeff m = 1 by rw [← hRd]; exact hRm.coeff_natDegree]
      split_ifs <;> norm_num
  · rw [Polynomial.eval_add]
    constructor
    · intro h0
      have h1 : R.eval x = 0 := by linarith
      rw [hRe, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, hi, h⟩ := h1
      exact Finset.mem_image.2 ⟨i, hi, (sub_eq_zero.1 h).symm⟩
    · intro h0
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h0
      have : R.eval (i : ℝ) = 0 := by rw [hRe]; exact Finset.prod_eq_zero hi (sub_self _)
      linarith

/-- **Problem 23(b).** For all `m, n` there are polynomial functions of degrees `m` and `n`
whose graphs meet in exactly `max(m, n)` points (namely `0, 1, …, max(m,n) − 1`).
(Part (a), "at most `max(m, n)`", is `problem23_a`.) -/
theorem problem23_b (m n : ℕ) : ∃ p q : Polynomial ℝ, p.natDegree = m ∧ q.natDegree = n ∧
    {x | p.eval x = q.eval x} = ↑((Finset.range (max m n)).image (fun i : ℕ => (i : ℝ))) ∧
    {x | p.eval x = q.eval x}.ncard = max m n := by
  have key : ∀ p q : Polynomial ℝ, (∀ x, p.eval x = q.eval x ↔
      x ∈ (Finset.range (max m n)).image (fun i : ℕ => (i : ℝ))) →
      {x | p.eval x = q.eval x} = ↑((Finset.range (max m n)).image (fun i : ℕ => (i : ℝ))) ∧
      {x | p.eval x = q.eval x}.ncard = max m n := by
    intro p q hpq
    have hset : {x | p.eval x = q.eval x} =
        ↑((Finset.range (max m n)).image (fun i : ℕ => (i : ℝ))) := by
      ext x; simp only [Set.mem_setOf_eq, Finset.mem_coe]; exact hpq x
    refine ⟨hset, ?_⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Nat.cast_injective,
      Finset.card_range]
  rcases le_total n m with h | h
  · obtain ⟨p, q, hp, hq, hpq⟩ := pC_23 m n h
    exact ⟨p, q, hp, hq, key p q (by rw [max_eq_left h]; exact hpq)⟩
  · obtain ⟨q, p, hq, hp, hpq⟩ := pC_23 n m h
    exact ⟨p, q, hp, hq, key p q (fun x => by rw [eq_comm, max_eq_right h]; exact hpq x)⟩

/-! ## Problem 43: the error in polynomial interpolation -/

/-- A strictly increasing finite sequence lies between its first and last terms. -/
theorem pC_chain {N : ℕ} {y : ℕ → ℝ} (hmono : ∀ i < N, y i < y (i + 1)) :
    ∀ i ≤ N, y 0 ≤ y i ∧ y i ≤ y N := by
  have h1 : ∀ i ≤ N, y 0 ≤ y i := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (hmono i (by omega)).le
  have h2 : ∀ d ≤ N, y (N - d) ≤ y N := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have := hmono (N - (d + 1)) (by omega)
      rw [show N - (d + 1) + 1 = N - d by omega] at this
      exact this.le.trans (ih (by omega))
  intro i hi
  refine ⟨h1 i hi, ?_⟩
  have := h2 (N - i) (by omega)
  rwa [show N - (N - i) = i by omega] at this

/-- Problem 42 with the location of the zero: if `f = D 0` vanishes at `y 0 < ⋯ < y N`
(`N ≥ 1`), then `f⁽ᴺ⁾` vanishes somewhere in the open interval `(y 0, y N)`. -/
theorem pC_rolle_iter {N : ℕ} {D : ℕ → ℝ → ℝ}
    (hD : ∀ k < N, ∀ x, HasDerivAtPoint (D k) x (D (k + 1) x))
    {y : ℕ → ℝ} (hmono : ∀ i < N, y i < y (i + 1)) (hzero : ∀ i ≤ N, D 0 (y i) = 0)
    (hN : 0 < N) : ∃ c ∈ Ioo (y 0) (y N), D N c = 0 := by
  have hb := pC_chain hmono
  have key : ∀ k ≤ N, ∃ z : ℕ → ℝ, (∀ i < N - k, z i < z (i + 1)) ∧
      (∀ i ≤ N - k, D k (z i) = 0) ∧ (∀ i ≤ N - k, y 0 ≤ z i ∧ z i ≤ y N) ∧
      (0 < k → ∀ i ≤ N - k, y 0 < z i ∧ z i < y N) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨y, by simpa using hmono, by simpa using hzero, by simpa using hb,
        fun h => absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz, hz0, hzb, -⟩ := ih (by omega)
      have hk' : k < N := by omega
      have hrolle : ∀ i < N - k, ∃ w ∈ Ioo (z i) (z (i + 1)), D (k + 1) w = 0 := by
        intro i hi
        exact Chapter11.theorem3 (hz i hi) (fun t _ => Chapter09.theorem1 ⟨_, hD k hk' t⟩)
          (fun t _ => hD k hk' t) (by rw [hz0 i (by omega), hz0 (i + 1) (by omega)])
      choose! w hw hw0 using hrolle
      have hwb : ∀ i ≤ N - (k + 1), y 0 < w i ∧ w i < y N := by
        intro i hi
        have h1 := hw i (by omega)
        have h2 := hzb i (by omega)
        have h3 := hzb (i + 1) (by omega)
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      refine ⟨w, fun i hi => ?_, fun i hi => hw0 i (by omega),
        fun i hi => ⟨(hwb i hi).1.le, (hwb i hi).2.le⟩, fun _ => hwb⟩
      have h1 := (hw i (by omega)).2
      have h2 := (hw (i + 1) (by omega)).1
      linarith
  obtain ⟨z, -, hz0, -, hzs⟩ := key N le_rfl
  exact ⟨z 0, hzs hN 0 (by omega), hz0 0 (by omega)⟩

/-- **Problem 43.** Let `x₁, …, xₙ₊₁` be *distinct* points of `[a, b]` (`a < b`),
`Q(x) = ∏ (x − xᵢ)`, `f` `(n+1)`-times differentiable (`D k = f⁽ᵏ⁾`), and `P` a polynomial of
degree `≤ n` with `P(xᵢ) = f(xᵢ)`.  Then for each `x ∈ [a, b]` there is `c ∈ (a, b)` with
`f(x) − P(x) = Q(x) · f⁽ⁿ⁺¹⁾(c)/(n+1)!`.

**Correction to Spivak:** the points `xᵢ` must be distinct (Spivak says "arbitrary"; with a
repeated node the interpolation conditions are too weak and the formula fails, e.g. `n = 1`,
`x₁ = x₂ = 0`, `f(x) = 0`, `P(x) = x`), and `a < b` is needed for `(a, b)` to be nonempty.
When `x` is a node both sides vanish and any `c` works; otherwise `c` comes from the
generalized Rolle theorem (Problem 42) applied to
`F(t) = Q(x)[f(t) − P(t)] − Q(t)[f(x) − P(x)]`, and lies strictly between the smallest and
largest of the `n + 2` zeros of `F`. -/
theorem problem43 {n : ℕ} {D : ℕ → ℝ → ℝ}
    (hD : ∀ k ≤ n, ∀ x, HasDerivAtPoint (D k) x (D (k + 1) x))
    {a b : ℝ} (hab : a < b) {xs : Fin (n + 1) → ℝ} (hinj : Function.Injective xs)
    (hxs : ∀ i, xs i ∈ Icc a b) {P : Polynomial ℝ} (hP : P.natDegree ≤ n)
    (hPf : ∀ i, P.eval (xs i) = D 0 (xs i)) :
    ∀ x ∈ Icc a b, ∃ c ∈ Ioo a b,
      D 0 x - P.eval x = (∏ i, (x - xs i)) * (D (n + 1) c / (n + 1).factorial) := by
  classical
  intro x hx
  set Qp : Polynomial ℝ := ∏ i, (X - C (xs i)) with hQp
  have hQe : ∀ t, Qp.eval t = ∏ i, (t - xs i) := by intro t; simp [hQp, Polynomial.eval_prod]
  by_cases hnode : ∃ j, xs j = x
  · obtain ⟨j, rfl⟩ := hnode
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hPf j, sub_self, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), zero_mul]
  push_neg at hnode
  set Qx := ∏ i, (x - xs i) with hQx
  set E := D 0 x - P.eval x with hE
  set DF : ℕ → ℝ → ℝ := fun k t => Qx * (D k t - ((Polynomial.derivative)^[k] P).eval t) -
    ((Polynomial.derivative)^[k] Qp).eval t * E with hDF
  have hDFd : ∀ k < n + 1, ∀ t, HasDerivAtPoint (DF k) t (DF (k + 1) t) := by
    intro k hk t
    apply Bridge.of_hasDerivAt
    have h1 := Bridge.to_hasDerivAt (hD k (by omega) t)
    have h2 := ((Polynomial.derivative)^[k] P).hasDerivAt t
    have h3 := ((Polynomial.derivative)^[k] Qp).hasDerivAt t
    have := ((h1.sub h2).const_mul Qx).sub (h3.mul_const E)
    simp only [hDF, Function.iterate_succ_apply']
    exact this
  set Z : Finset ℝ := insert x (Finset.univ.image xs) with hZ
  have hxZ : x ∉ Finset.univ.image xs := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hnode
  have hcard : Z.card = n + 2 := by
    rw [hZ, Finset.card_insert_of_notMem hxZ, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  set e := Z.orderEmbOfFin hcard with he
  set y : ℕ → ℝ := fun i => e ⟨min i (n + 1), by omega⟩ with hy
  have hmono : ∀ i < n + 1, y i < y (i + 1) := by
    intro i hi
    simp only [hy]
    apply e.strictMono
    rw [Fin.mk_lt_mk]; omega
  have hyZ : ∀ i, y i ∈ Z := fun i => Finset.orderEmbOfFin_mem Z hcard _
  have hZab : ∀ z ∈ Z, z ∈ Icc a b := by
    intro z hz
    rcases Finset.mem_insert.1 hz with h | h
    · rw [h]; exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hxs i
  have hzero : ∀ i ≤ n + 1, DF 0 (y i) = 0 := by
    intro i _
    rcases Finset.mem_insert.1 (hyZ i) with h | h
    · rw [h]
      simp only [hDF, Function.iterate_zero, id_eq, hQe]
      simp only [hQx, hE]; ring
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      rw [← hj]
      simp only [hDF, Function.iterate_zero, id_eq, hQe, hPf j, sub_self, mul_zero, zero_sub]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)]; ring
  obtain ⟨c, hc, hc0⟩ := pC_rolle_iter hDFd hmono hzero (by omega)
  refine ⟨c, ⟨lt_of_le_of_lt (hZab _ (hyZ 0)).1 hc.1,
    lt_of_lt_of_le hc.2 (hZab _ (hyZ (n + 1))).2⟩, ?_⟩
  have hPz : (Polynomial.derivative)^[n + 1] P = 0 :=
    Polynomial.iterate_derivative_eq_zero (by omega)
  have hQm : Qp.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hQd : Qp.natDegree = n + 1 := by
    rw [hQp, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hQc : Qp.coeff (n + 1) = 1 := by rw [← hQd]; exact hQm.coeff_natDegree
  have hQz : ∀ t, ((Polynomial.derivative)^[n + 1] Qp).eval t = ((n + 1).factorial : ℝ) := by
    intro t
    have hle : ((Polynomial.derivative)^[n + 1] Qp).natDegree = 0 := by
      have := Polynomial.natDegree_iterate_derivative Qp (n + 1); omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hle, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hQc, nsmul_eq_mul,
      mul_one]
  simp only [hDF, hPz, hQz, Polynomial.eval_zero, sub_zero] at hc0
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc', eq_div_iff hf]
  linarith

end pC_section

end Polynomials

section Problem64

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Problem 64: `αx + x² sin(1/x)` for `α ≥ 1` -/

/-- Spivak's `f(x) = αx + x² sin(1/x)`, `f(0) = 0` (in Lean `1/0 = 0`, so the formula
already gives `f(0) = 0`). -/
noncomputable def p64_f (α : ℝ) (x : ℝ) : ℝ := α * x + x ^ 2 * Real.sin (1 / x)

/-- Spivak's `g(y) = 2 (sin y)/y − cos y`. -/
noncomputable def p64_g (y : ℝ) : ℝ := 2 * Real.sin y / y - Real.cos y

/-- `f(0) = 0`. -/
theorem p64_f_zero (α : ℝ) : p64_f α 0 = 0 := by simp [p64_f]

/-- `g'(y) = 2 cos y / y − 2 sin y / y² + sin y` for `y ≠ 0`. -/
theorem p64_g_deriv {y : ℝ} (hy : y ≠ 0) :
    HasDerivAtPoint p64_g y (2 * Real.cos y / y - 2 * Real.sin y / y ^ 2 + Real.sin y) := by
  have h := (((Real.hasDerivAt_sin y).const_mul 2).div (hasDerivAt_id y) hy).sub
    (Real.hasDerivAt_cos y)
  refine Bridge.of_hasDerivAt (h.congr_deriv ?_)
  simp only [id]
  field_simp
  ring

/-- For `x ≠ 0`, `f'(x) = α + 2x sin(1/x) − cos(1/x) = α + g(1/x)`. -/
theorem p64_f_deriv (α : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAtPoint (p64_f α) x (α + p64_g (1 / x)) := by
  have h : HasDerivAtPoint (fun t => α * t + t ^ 2 * Real.sin (1 / t)) x
      (α + (2 * x * Real.sin (1 / x) - Real.cos (1 / x))) :=
    Chapter10.theorem3 (by simpa using hasDeriv_linear α 0 x)
      (xsqsin_deriv_ne_zero hx Bridge.hasDeriv_sin)
  have e : p64_g (1 / x) = 2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
    unfold p64_g
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact h

/-- `f'(0) = α`. -/
theorem p64_f_deriv_zero (α : ℝ) : HasDerivAtPoint (p64_f α) 0 α := by
  have h0 : HasDerivAtPoint (fun t : ℝ => t ^ 2 * Real.sin (1 / t)) 0 0 := by
    refine hasDeriv_zero_of_sq_bound (C := 1) zero_le_one (fun t ht => ?_)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      one_mul]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_sin_le_one _)
  have h := Chapter10.theorem3 (by simpa using hasDeriv_linear α 0 0) h0
  rw [add_zero] at h
  exact h

/-- (a) If `g'(y) = 0` then `cos y = (sin y)(2 − y²)/(2y)`, and hence
`g(y) = (sin y)(2 + y²)/(2y)`. -/
theorem problem64_a {y : ℝ} (hy : y ≠ 0) (h : HasDerivAtPoint p64_g y 0) :
    Real.cos y = Real.sin y * ((2 - y ^ 2) / (2 * y)) ∧
      p64_g y = Real.sin y * ((2 + y ^ 2) / (2 * y)) := by
  have h0 := deriv_unique (p64_g_deriv hy) h
  have hc : Real.cos y = Real.sin y * ((2 - y ^ 2) / (2 * y)) := by
    field_simp at h0 ⊢
    linear_combination h0
  refine ⟨hc, ?_⟩
  unfold p64_g
  rw [hc]
  field_simp
  ring

/-- (b) If `g'(y) = 0` then `sin² y = 4y²/(4 + y⁴)`, and hence
`|g(y)| = (2 + y²)/√(4 + y⁴)`. -/
theorem problem64_b {y : ℝ} (hy : y ≠ 0) (h : HasDerivAtPoint p64_g y 0) :
    Real.sin y ^ 2 = 4 * y ^ 2 / (4 + y ^ 4) ∧
      |p64_g y| = (2 + y ^ 2) / √(4 + y ^ 4) := by
  obtain ⟨hc, hg⟩ := problem64_a hy h
  have h4 : (0:ℝ) < 4 + y ^ 4 := by positivity
  have hs : Real.sin y ^ 2 = 4 * y ^ 2 / (4 + y ^ 4) := by
    have hp := Real.sin_sq_add_cos_sq y
    rw [hc] at hp
    rw [eq_div_iff h4.ne']
    field_simp at hp
    linear_combination hp
  refine ⟨hs, ?_⟩
  rw [← Real.sqrt_sq_eq_abs, show (2 + y ^ 2) / √(4 + y ^ 4) = √((2 + y ^ 2) ^ 2 / (4 + y ^ 4)) by
    rw [Real.sqrt_div' _ h4.le, Real.sqrt_sq (by positivity)]]
  congr 1
  rw [hg, mul_pow, hs]
  field_simp
  ring

/-- The fact used in (c): `(2 + y²)/√(4 + y⁴) > 1` for `y ≠ 0`. -/
theorem problem64_c_fact {y : ℝ} (hy : y ≠ 0) : 1 < (2 + y ^ 2) / √(4 + y ^ 4) := by
  have hr : 0 < √(4 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  rw [one_lt_div hr, Real.sqrt_lt' (by positivity)]
  have : 0 < y ^ 2 := by positivity
  nlinarith

/-- The fact used in (d): `lim_{y→∞} (2 + y²)/√(4 + y⁴) = 1`. -/
theorem problem64_d_fact : ApproachesAtTop (fun y => (2 + y ^ 2) / √(4 + y ^ 4)) 1 := by
  intro ε hε
  refine ⟨max 1 (2 / ε), fun y hy => ?_⟩
  have hy1 : 1 < y := lt_of_le_of_lt (le_max_left _ _) hy
  have hyε : 2 / ε < y := lt_of_le_of_lt (le_max_right _ _) hy
  have hy0 : y ≠ 0 := by linarith
  have hr : 0 < √(4 + y ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hry : y ^ 2 ≤ √(4 + y ^ 4) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (y ^ 2)])
  have hgt := problem64_c_fact hy0
  show |(2 + y ^ 2) / √(4 + y ^ 4) - 1| < ε
  rw [abs_of_pos (by linarith), sub_lt_iff_lt_add, div_lt_iff₀ hr]
  -- `2 + y² < (ε + 1) r` since `r ≥ y²` and `ε r ≥ ε y² > 2`
  have h2 : 2 < ε * y := by rwa [div_lt_iff₀ hε, mul_comm] at hyε
  have h3 : ε * y ≤ ε * y ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hry hε.le]

/-- The key estimate: `g(y) < −1` for arbitrarily large `y`.  Take `y = 2kπ − s` with
`s = 1/(2kπ)`: then `g(y) = −2 sin s / y − cos s`, and
`1 − cos s ≤ s²/2 < 2 s sin s < 2 sin s / y`. -/
theorem p64_g_lt : ∀ M : ℝ, ∃ y, M < y ∧ p64_g y < -1 := by
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 1)
  have hkM : M < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk1 : (1:ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hπ := Real.pi_gt_three
  set N : ℝ := (k:ℝ) * (2 * Real.pi) with hN
  have hN6 : 6 * k < N := by rw [hN]; nlinarith
  have hN0 : 0 < N := by linarith
  set s : ℝ := 1 / N with hs
  have hs0 : 0 < s := by positivity
  have hsN : s * N = 1 := by rw [hs]; field_simp
  have hs1 : s < 1 / 6 := by
    rw [hs, div_lt_div_iff₀ hN0 (by norm_num)]; linarith
  set y := N - s with hy
  have hy0 : 0 < y := by linarith
  have hsin : Real.sin y = -Real.sin s := by rw [hy, hN]; exact Real.sin_nat_mul_two_pi_sub s k
  have hcos : Real.cos y = Real.cos s := by rw [hy, hN]; exact Real.cos_nat_mul_two_pi_sub s k
  refine ⟨y, by linarith, ?_⟩
  unfold p64_g
  rw [hsin, hcos]
  have hc := Real.one_sub_sq_div_two_le_cos (x := s)
  have hsn := Real.sin_gt_sub_cube hs0
  have hsn2 : s / 2 < Real.sin s := by nlinarith
  have hys : y * s < 1 := by nlinarith
  -- `s² y < s < 2 sin s`, so `2 sin s / y > s² ≥ 2(1 − cos s)`
  have hq : s ^ 2 < 2 * Real.sin s / y := by
    rw [lt_div_iff₀ hy0]; nlinarith
  have : 2 * -Real.sin s / y = -(2 * Real.sin s / y) := by ring
  rw [this]
  nlinarith

/-- A negative derivative at `x` gives points just to the right of `x` with smaller values. -/
theorem p64_dec {f : ℝ → ℝ} {x d ε : ℝ} (hd : HasDerivAtPoint f x d) (hneg : d < 0)
    (hε : 0 < ε) : ∃ h, 0 < h ∧ h < ε ∧ f (x + h) < f x := by
  obtain ⟨δ₁, hδ₁, hq⟩ := hd (-d) (by linarith)
  have hh0 : 0 < min δ₁ ε / 2 := by positivity
  set h := min δ₁ ε / 2 with hh
  have hh1 : h < δ₁ := by have := min_le_left δ₁ ε; linarith
  have hh2 : h < ε := by have := min_le_right δ₁ ε; linarith
  have q : |(f (x + h) - f x) / h - d| < -d :=
    hq h (by rw [sub_zero, abs_of_pos hh0]; exact hh0) (by rw [sub_zero, abs_of_pos hh0]; exact hh1)
  have hlt : (f (x + h) - f x) / h < 0 := by linarith [(abs_lt.mp q).2]
  refine ⟨h, hh0, hh2, ?_⟩
  by_contra hc
  push_neg at hc
  have := div_nonneg (sub_nonneg.mpr hc) hh0.le
  linarith

/-- (c) For `α = 1`, `f` is not increasing on any interval around `0`: every interval
`(−δ, δ)` contains points `x > 0` with `f'(x) < 0` (there `g(1/x) < −1`), so `f` is not even
weakly increasing there. -/
theorem problem64_c : ∀ δ > (0:ℝ),
    (∃ x, 0 < x ∧ x < δ ∧ ∃ d < 0, HasDerivAtPoint (p64_f 1) x d) ∧
      ¬ MonotoneOn (p64_f 1) (Ioo (-δ) δ) ∧ ¬ StrictMonoOn (p64_f 1) (Ioo (-δ) δ) := by
  intro δ hδ
  obtain ⟨y, hyM, hy⟩ := p64_g_lt (max (1 / δ) 0)
  have hy0 : 0 < y := lt_of_le_of_lt (le_max_right _ _) hyM
  have hyδ : 1 / δ < y := lt_of_le_of_lt (le_max_left _ _) hyM
  have hx0 : 0 < 1 / y := by positivity
  have hxδ : 1 / y < δ := by
    rw [div_lt_iff₀ hy0]; rwa [div_lt_iff₀ hδ, mul_comm] at hyδ
  have hd : HasDerivAtPoint (p64_f 1) (1 / y) (1 + p64_g y) := by
    have := p64_f_deriv 1 hx0.ne'
    rwa [one_div_one_div] at this
  have hneg : 1 + p64_g y < 0 := by linarith
  have hnm : ¬ MonotoneOn (p64_f 1) (Ioo (-δ) δ) := by
    intro hm
    obtain ⟨h, hh0, hhε, hlt⟩ := p64_dec hd hneg (show 0 < δ - 1 / y by linarith)
    have := hm ⟨by linarith, hxδ⟩ ⟨by linarith, by linarith⟩ (show 1 / y ≤ 1 / y + h by linarith)
    linarith
  exact ⟨⟨1 / y, hx0, hxδ, _, hneg, hd⟩, hnm, fun hs => hnm hs.monotoneOn⟩

/-- (d) For `α > 1`, `f` is increasing on an interval around `0`: on `(−δ, δ)` with
`δ = (α − 1)/2` we have `f'(x) = α + 2x sin(1/x) − cos(1/x) ≥ α − 2|x| − 1 > 0` for `x ≠ 0`,
and `f'(0) = α > 0`. -/
theorem problem64_d {α : ℝ} (hα : 1 < α) :
    ∃ δ > (0:ℝ), (∀ x ∈ Ioo (-δ) δ, ∃ d > 0, HasDerivAtPoint (p64_f α) x d) ∧
      StrictMonoOn (p64_f α) (Ioo (-δ) δ) := by
  set δ := (α - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set f' : ℝ → ℝ := fun x => if x = 0 then α else α + p64_g (1 / x) with hf'
  have hd : ∀ x, HasDerivAtPoint (p64_f α) x (f' x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simpa [hf'] using p64_f_deriv_zero α
    · simpa [hf', hx] using p64_f_deriv α hx
  have hpos : ∀ x ∈ Ioo (-δ) δ, 0 < f' x := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hf', hx0]; linarith
    · simp only [hf', hx0, if_false]
      have e : p64_g (1 / x) = 2 * x * Real.sin (1 / x) - Real.cos (1 / x) := by
        unfold p64_g; rw [div_div_eq_mul_div, div_one]; ring
      rw [e]
      have hxa : |x| < δ := abs_lt.mpr ⟨hx.1, hx.2⟩
      have h1 : |x * Real.sin (1 / x)| ≤ |x| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
      have h2 := (abs_le.mp h1).1
      have h3 := Real.cos_le_one (1 / x)
      linarith
  exact ⟨δ, hδ0, fun x hx => ⟨f' x, hpos x hx, hd x⟩,
    Appendix.strictMonoOn_of_deriv_pos Set.ordConnected_Ioo (fun x _ => hd x) hpos⟩

end Problem64

end Chapter11
end Spivak
