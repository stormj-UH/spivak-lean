/-
# Spivak, *Calculus*, Chapter 9: Problems

Derivatives are Spivak's `HasDerivAtPoint` (the `ε`–`δ` limit of the difference
quotient).  The general facts — shifting, scaling, the local property, the
squeeze, symmetric derivatives, even and odd functions — are proved from the
definition; a few concrete derivatives (`1/x`, `√x`) come through the Bridge.
Problem 30 (reading Leibniz notation) is in `Chapter09ProblemsB`; the odd case of Problem 25 is in `Chapter09Audit`.
-/
import SpivakCalculus.Chapter10
import SpivakCalculus.Bridge
import SpivakCalculus.Chapter06Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter09

open Chapter05 Chapter06 Chapter10 Real

/-- A nonzero `h` from the hypothesis `0 < |h - 0|`. -/
theorem ne_of_abs_sub_zero {h : ℝ} (hh : 0 < |h - 0|) : h ≠ 0 := by
  intro hc; rw [hc, sub_zero, abs_zero] at hh; exact lt_irrefl 0 hh

/-! ## Problem 21: the derivative as `lim_{x→a}`, and the local property

These come first, since the later problems use them. -/

theorem problem21_a {f : ℝ → ℝ} {a d : ℝ} :
    HasDerivAtPoint f a d ↔ ApproachesLimit (fun x => (f x - f a) / (x - a)) a d := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hd⟩ := hf ε hε
    refine ⟨δ, hδ, fun x h0 h1 => ?_⟩
    have := hd (x - a) (by rwa [sub_zero]) (by rwa [sub_zero])
    simpa using this
  · intro hf ε hε
    obtain ⟨δ, hδ, hd⟩ := hf ε hε
    refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
    have := hd (a + h) (by simpa using h0) (by simpa using h1)
    simpa using this

/-- Problem 21(b): derivatives are a local property. -/
theorem problem21_b {f g : ℝ → ℝ} {a d δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ x, |x - a| < δ → f x = g x) (hf : HasDerivAtPoint f a d) :
    HasDerivAtPoint g a d := by
  intro ε hε
  obtain ⟨δ', hδ', hd⟩ := hf ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun h h0 h1 => ?_⟩
  have e1 : f (a + h) = g (a + h) := heq _ (by
    rw [add_sub_cancel_left]; rw [sub_zero] at h1; exact lt_of_lt_of_le h1 (min_le_left _ _))
  have e2 : f a = g a := heq _ (by simpa using hδ)
  have := hd h h0 (lt_of_lt_of_le h1 (min_le_right _ _))
  show |(g (a + h) - g a) / h - d| < ε
  rwa [← e1, ← e2]

/-! ## Problem 1: `1/x` -/

theorem problem1_a {a : ℝ} (ha : a ≠ 0) : HasDerivAtPoint (fun x => 1 / x) a (-1 / a ^ 2) := by
  have h := Bridge.of_hasDerivAt (hasDerivAt_inv ha)
  have he : (fun x : ℝ => 1 / x) = fun x => x⁻¹ := by funext x; simp
  rw [he]
  convert h using 1
  field_simp

/-- Problem 1(b): the tangent line to `1/x` at `(a, 1/a)` meets the graph only there. -/
theorem problem1_b {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0)
    (h : tangentLine (fun x => 1 / x) a (-1 / a ^ 2) x = 1 / x) : x = a := by
  simp only [tangentLine] at h
  field_simp at h
  have : (x - a) ^ 2 = 0 := by linear_combination -h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  linarith

/-! ## Problem 2: `1/x²` -/

theorem problem2_a {a : ℝ} (ha : a ≠ 0) :
    HasDerivAtPoint (fun x => 1 / x ^ 2) a (-2 / a ^ 3) := by
  have h := Bridge.of_hasDerivAt ((hasDerivAt_pow 2 a).inv (pow_ne_zero 2 ha))
  convert h using 1
  · funext x; simp
  · field_simp; ring

/-- Problem 2(b): the tangent line at `(a, 1/a²)` meets the graph at exactly one
other point, `x = -a/2`, on the other side of the vertical axis. -/
theorem problem2_b {a : ℝ} (ha : a ≠ 0) :
    (∀ x, x ≠ 0 → (tangentLine (fun x => 1 / x ^ 2) a (-2 / a ^ 3) x = 1 / x ^ 2 ↔
      x = a ∨ x = -a / 2)) ∧ (-a / 2) * a < 0 := by
  refine ⟨fun x hx => ?_, by nlinarith [sq_pos_of_ne_zero ha]⟩
  simp only [tangentLine]
  constructor
  · intro h
    field_simp at h
    have : (x - a) ^ 2 * (2 * x + a) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · field_simp; ring
    · field_simp; ring

/-! ## Problem 3: `√x` -/

theorem problem3 {a : ℝ} (ha : 0 < a) : HasDerivAtPoint Real.sqrt a (1 / (2 * Real.sqrt a)) :=
  Bridge.of_hasDerivAt (Real.hasDerivAt_sqrt (ne_of_gt ha))

/-! ## Problem 4: `Sₙ(x) = xⁿ` -/

theorem problem4 (n : ℕ) (x : ℝ) : HasDerivAtPoint (fun x => x ^ n) x (n * x ^ (n - 1)) :=
  hasDeriv_pow x n

/-! ## Problem 5: the derivative of `[x]` -/

theorem problem5 (a : ℝ) :
    ((¬ ∃ n : ℤ, a = n) → HasDerivAtPoint (fun x => (⌊x⌋ : ℝ)) a 0) ∧
      ((∃ n : ℤ, a = n) → ¬ DifferentiableAtPoint (fun x => (⌊x⌋ : ℝ)) a) := by
  constructor
  · intro hn
    have hlt : (⌊a⌋ : ℝ) < a := by
      rcases (Int.floor_le a).lt_or_eq with h | h
      · exact h
      · exact absurd ⟨_, h.symm⟩ hn
    have hlt2 : a < ⌊a⌋ + 1 := Int.lt_floor_add_one a
    refine problem21_b (f := fun _ => (⌊a⌋ : ℝ)) (δ := min (a - ⌊a⌋) (⌊a⌋ + 1 - a))
      (lt_min (by linarith) (by linarith)) (fun x hx => ?_) (hasDeriv_const _ a)
    have h1 := lt_of_lt_of_le hx (min_le_left _ _)
    have h2 := lt_of_lt_of_le hx (min_le_right _ _)
    rw [abs_lt] at h1 h2
    show (⌊a⌋ : ℝ) = ⌊x⌋
    congr 1
    symm
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  · intro hn hd
    exact (Chapter06.problem2_floor a).mp (Chapter09.theorem1 hd) |>.elim hn

/-! ## Problem 6: `f + c` and `c·f` (from the definition) -/

theorem problem6_a {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAtPoint f x d) :
    HasDerivAtPoint (fun y => f y + c) x d := by
  show ApproachesLimit (fun h => (f (x + h) + c - (f x + c)) / h) 0 d
  simp only [add_sub_add_right_eq_sub]
  exact hf

theorem problem6_b {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAtPoint f x d) :
    HasDerivAtPoint (fun y => c * f y) x (c * d) := by
  show ApproachesLimit (fun h => (c * f (x + h) - c * f x) / h) 0 (c * d)
  have h := Chapter05.theorem2_mul (const_approaches c 0) hf
  refine Chapter05.problem11 (δ₀ := 1) one_pos (fun h _ _ => ?_) h
  show c * ((f (x + h) - f x) / h) = (c * f (x + h) - c * f x) / h
  ring

/-! ## Problem 7: `f'(x²)` is not `(f(x²))'` -/

theorem problem7 (x : ℝ) :
    HasDerivAtPoint (fun y => y ^ 3) 9 243 ∧ HasDerivAtPoint (fun y => y ^ 3) 25 1875 ∧
      HasDerivAtPoint (fun y => y ^ 3) 36 3888 ∧
      HasDerivAtPoint (fun y => y ^ 3) (x ^ 2) (3 * x ^ 4) ∧
      HasDerivAtPoint (fun y => (y ^ 2) ^ 3) x (6 * x ^ 5) ∧
      (3 * x ^ 4 = 6 * x ^ 5 ↔ x = 0 ∨ x = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hasDeriv_cube 9 using 1; norm_num
  · convert hasDeriv_cube 25 using 1; norm_num
  · convert hasDeriv_cube 36 using 1; norm_num
  · convert hasDeriv_cube (x ^ 2) using 1; ring
  · have he : (fun y : ℝ => (y ^ 2) ^ 3) = fun y => y ^ 6 := by funext y; ring
    rw [he]; convert hasDeriv_pow x 6 using 1; norm_num
  · constructor
    · intro h
      have : x ^ 4 * (3 - 6 * x) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · left; exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h1
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num

/-! ## Problem 8: shifting, scaling, periodicity -/

theorem problem8_a {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAtPoint f (x + c) d) :
    HasDerivAtPoint (fun y => f (y + c)) x d := by
  show ApproachesLimit (fun h => (f (x + h + c) - f (x + c)) / h) 0 d
  simp only [add_right_comm x _ c]
  exact hf

theorem problem8_b {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAtPoint f (c * x) d) :
    HasDerivAtPoint (fun y => f (c * y)) x (c * d) := by
  have hl : HasDerivAtPoint (fun y => c * y) x c := by simpa using hasDeriv_linear c 0 x
  have := theorem9 hl hf
  rw [mul_comm] at this
  exact this

theorem problem8_c {f f' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hper : ∀ x, f (x + a) = f x) (x : ℝ) : f' (x + a) = f' x := by
  have h := problem8_a a (hf (x + a))
  have he : (fun y => f (y + a)) = f := funext hper
  rw [he] at h
  exact deriv_unique h (hf x)

/-! ## Problem 9: `f'(x)` and `f'(x + 3)` -/

theorem hasDeriv_shift_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAtPoint (fun y => (y + c) ^ n) x (n * (x + c) ^ (n - 1)) :=
  problem8_a c (hasDeriv_pow (x + c) n)

theorem problem9_i (x : ℝ) :
    HasDerivAtPoint (fun y => (y + 3) ^ 5) x (5 * (x + 3) ^ 4) ∧
      HasDerivAtPoint (fun y => (y + 3) ^ 5) (x + 3) (5 * (x + 6) ^ 4) := by
  constructor
  · convert hasDeriv_shift_pow 3 5 x using 1; norm_num
  · convert hasDeriv_shift_pow 3 5 (x + 3) using 1; norm_num; ring

/-- Problem 9(ii): if `f(x + 3) = x⁵`, i.e. `f(y) = (y − 3)⁵`, then
`f'(x) = 5(x − 3)⁴` and `f'(x + 3) = 5x⁴`.

**Correction to Spivak (answer section):** the answer section (p. 622) gives
`f'(x + 3) = 5 · 0⁴ = 0`.  That is wrong: `f'(x + 3) = 5((x + 3) − 3)⁴ = 5x⁴`
(compare part (iii) of the same answer, where `f'(x + 3) = 7(x + 5)⁶` is
computed correctly). -/
theorem problem9_ii {f : ℝ → ℝ} (hf : ∀ x, f (x + 3) = x ^ 5) (x : ℝ) :
    HasDerivAtPoint f x (5 * (x - 3) ^ 4) ∧ HasDerivAtPoint f (x + 3) (5 * x ^ 4) := by
  have he : f = fun y => (y + -3) ^ 5 := by
    funext y; rw [← hf (y + -3)]; congr 1; ring
  subst he
  constructor
  · convert hasDeriv_shift_pow (-3) 5 x using 1; norm_num; ring
  · convert hasDeriv_shift_pow (-3) 5 (x + 3) using 1; norm_num

theorem problem9_iii {f : ℝ → ℝ} (hf : ∀ x, f (x + 3) = (x + 5) ^ 7) (x : ℝ) :
    HasDerivAtPoint f x (7 * (x + 2) ^ 6) ∧ HasDerivAtPoint f (x + 3) (7 * (x + 5) ^ 6) := by
  have he : f = fun y => (y + 2) ^ 7 := by
    funext y; rw [show y = y - 3 + 3 by ring, hf]; ring
  subst he
  constructor
  · convert hasDeriv_shift_pow 2 7 x using 1; norm_num
  · convert hasDeriv_shift_pow 2 7 (x + 3) using 1; norm_num; ring

/-! ## Problem 10: `g(t + x)` as a function of `x`, and as a function of `t` -/

theorem problem10 {g : ℝ → ℝ} {t x : ℝ} :
    (∀ d, HasDerivAtPoint g (t + x) d → HasDerivAtPoint (fun y => g (t + y)) x d) ∧
      (∀ d, HasDerivAtPoint g (x + x) d → HasDerivAtPoint (fun s => g (s + x)) x d) := by
  refine ⟨fun d hd => ?_, fun d hd => problem8_a x hd⟩
  have he : (fun y => g (t + y)) = fun y => g (y + t) := by funext y; rw [add_comm]
  rw [he]
  exact problem8_a t (by rwa [add_comm])

/-! ## Problem 11: Galileo, and the falling chandelier -/

theorem hasDeriv_csq (c t : ℝ) : HasDerivAtPoint (fun t => c * t ^ 2) t (2 * c * t) := by
  convert theorem5 c (hasDeriv_sq t) using 1; ring

/-- Problem 11(a): if `s' ∝ s`, then `s` is not `ct²` (for `c ≠ 0`). -/
theorem problem11_a {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ k : ℝ, ∀ t, HasDerivAtPoint (fun t => c * t ^ 2) t (k * (c * t ^ 2)) := by
  rintro ⟨k, hk⟩
  have e : ∀ t, 2 * c * t = k * (c * t ^ 2) := fun t => deriv_unique (hasDeriv_csq c t) (hk t)
  have e1 := e 1
  have e2 := e 2
  have : c * (2 - k) = 0 := by linear_combination e1
  have : c * (4 - 4 * k) = 0 := by linear_combination e2
  rcases mul_eq_zero.mp ‹c * (2 - k) = 0› with h | h
  · exact hc h
  rcases mul_eq_zero.mp this with h' | h'
  · exact hc h'
  · linarith

theorem problem11_b (a t : ℝ) :
    HasSecondDerivAtPoint (fun t => a / 2 * t ^ 2) (fun t => a * t) t a ∧
      (a * t) ^ 2 = 2 * a * (a / 2 * t ^ 2) := by
  refine ⟨⟨fun t => ?_, ?_⟩, by ring⟩
  · convert hasDeriv_csq (a / 2) t using 1; ring
  · simpa using hasDeriv_linear a 0 t

/-- Problem 11(c): from 400 feet, with `a = 32`: the fall takes 5 seconds, ends at
160 ft/s, and the chandelier had half that speed after 2.5 seconds, 300 feet up. -/
theorem problem11_c :
    (32 / 2 * (5:ℝ) ^ 2 = 400) ∧ (32 * (5:ℝ) = 160) ∧ (32 * (5 / 2 : ℝ) = 160 / 2) ∧
      (400 - 32 / 2 * (5 / 2 : ℝ) ^ 2 = 300) := by norm_num

/-! ## Problem 12: speed limits -/

/-- (a) Car `A` travels at the speed limit: `a'(t) = L(a(t))`.  (b) If `b(t) = a(t-1)`,
so does `B`. -/
theorem problem12_b {L a' : ℝ → ℝ} {a : ℝ → ℝ}
    (hA : ∀ t, HasDerivAtPoint a t (a' t)) (hlim : ∀ t, a' t = L (a t)) (t : ℝ) :
    HasDerivAtPoint (fun t => a (t - 1)) t (L (a (t - 1))) := by
  rw [← hlim]
  simpa [sub_eq_add_neg] using problem8_a (-1) (hA (t + -1))

/-- (c) If `b(t) = a(t) - c`, then `B` travels at the speed limit exactly when the
limit at `a(t)` equals the limit at `a(t) - c`. -/
theorem problem12_c {L a' : ℝ → ℝ} {a : ℝ → ℝ} (c : ℝ)
    (hA : ∀ t, HasDerivAtPoint a t (a' t)) (hlim : ∀ t, a' t = L (a t)) :
    (∀ t, HasDerivAtPoint (fun t => a t - c) t (L (a t - c))) ↔
      ∀ t, L (a t) = L (a t - c) := by
  have hB : ∀ t, HasDerivAtPoint (fun t => a t - c) t (L (a t)) := fun t => by
    rw [← hlim]; simpa [sub_eq_add_neg] using problem6_a (-c) (hA t)
  constructor
  · intro h t; exact deriv_unique (hB t) (h t)
  · intro h t; rw [← h]; exact hB t

/-! ## Problem 13: pasting one-sided derivatives -/

theorem problem13 {f g : ℝ → ℝ} {a d : ℝ} (hfg : f a = g a)
    (hf : ApproachesBelow (fun h => (f (a + h) - f a) / h) 0 d)
    (hg : ApproachesAbove (fun h => (g (a + h) - g a) / h) 0 d) :
    HasDerivAtPoint (fun x => if x ≤ a then f x else g x) a d := by
  apply Chapter05.problem29.mpr
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hg ε hε
    refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
    have hn : ¬ a + h ≤ a := by linarith
    have := hd h h0 h1
    simp only [hn, ite_false, le_refl, ite_true]
    rwa [hfg]
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hf ε hε
    refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
    have hn : a + h ≤ a := by linarith
    have := hd h h0 h1
    simp only [hn, ite_true, le_refl]
    exact this

/-! ## Problems 14–17: bounds near `0` -/

/-- Problem 15(b): if `|f| ≤ |g|` with `g(0) = g'(0) = 0`, then `f'(0) = 0`. -/
theorem problem15_b {f g : ℝ → ℝ} (hle : ∀ x, |f x| ≤ |g x|) (hg0 : g 0 = 0)
    (hg : HasDerivAtPoint g 0 0) : HasDerivAtPoint f 0 0 := by
  have hf0 : f 0 = 0 := by simpa [hg0] using hle 0
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hg ε hε
  refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
  have := hd h h0 h1
  simp only [zero_add, hg0, hf0, sub_zero] at this ⊢
  rw [abs_div] at this ⊢
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hle h) (abs_nonneg h)) this

/-- A local form of Problem 15(a): `|f(x)| ≤ x²` near `0` suffices. -/
theorem deriv_zero_of_local_sq {f : ℝ → ℝ} (hle : ∀ x, |x| < 1 → |f x| ≤ x ^ 2) :
    HasDerivAtPoint f 0 0 := by
  have hf0 : f 0 = 0 := by simpa using hle 0 (by norm_num)
  intro ε hε
  refine ⟨min 1 ε, lt_min one_pos hε, fun h h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  simp only [zero_add, hf0, sub_zero]
  rw [abs_div, div_lt_iff₀ h0]
  calc |f h| ≤ h ^ 2 := hle h (lt_of_lt_of_le h1 (min_le_left _ _))
    _ = |h| * |h| := by rw [← sq, sq_abs]
    _ < ε * |h| := by gcongr; exact lt_of_lt_of_le h1 (min_le_right _ _)

/-- Problem 15(a). -/
theorem problem15_a {f : ℝ → ℝ} (hle : ∀ x, |f x| ≤ x ^ 2) : HasDerivAtPoint f 0 0 := by
  refine problem15_b (g := fun x => x ^ 2) (fun x => by simpa [abs_of_nonneg (sq_nonneg x)] using hle x)
    (by norm_num) ?_
  simpa using hasDeriv_sq 0

open Classical in
/-- Problem 14. -/
theorem problem14 :
    HasDerivAtPoint (fun x => if (∃ q : ℚ, (q : ℝ) = x) then x ^ 2 else 0) 0 0 := by
  apply problem15_a
  intro x
  split_ifs
  · rw [abs_of_nonneg (sq_nonneg x)]
  · simp [sq_nonneg]

/-- `|x|^α` (`α > 1`) has derivative `0` at `0`. -/
theorem hasDeriv_abs_rpow {α : ℝ} (hα : 1 < α) :
    HasDerivAtPoint (fun x => |x| ^ α) 0 0 := by
  intro ε hε
  refine ⟨ε ^ (α - 1)⁻¹, by positivity, fun h h0 h1 => ?_⟩
  rw [sub_zero] at h0 h1
  simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : α ≠ 0), sub_zero]
  rw [abs_div, abs_of_nonneg (by positivity), ← Real.rpow_sub_one (ne_of_gt h0)]
  calc |h| ^ (α - 1) < (ε ^ (α - 1)⁻¹) ^ (α - 1) :=
        Real.rpow_lt_rpow (abs_nonneg h) h1 (by linarith)
    _ = ε := Real.rpow_inv_rpow hε.le (by linarith)

/-- Problem 16. -/
theorem problem16 {f : ℝ → ℝ} {α : ℝ} (hα : 1 < α) (hle : ∀ x, |f x| ≤ |x| ^ α) :
    HasDerivAtPoint f 0 0 :=
  problem15_b (g := fun x => |x| ^ α)
    (fun x => by rw [abs_of_nonneg (show (0:ℝ) ≤ |x| ^ α by positivity)]; exact hle x)
    (by simp [Real.zero_rpow (by linarith : α ≠ 0)]) (hasDeriv_abs_rpow hα)

/-- Problem 17. -/
theorem problem17 {f : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hge : ∀ x, |x| ^ β ≤ |f x|) (hf0 : f 0 = 0) : ¬ DifferentiableAtPoint f 0 := by
  rintro ⟨d, hd⟩
  obtain ⟨δ, hδ, hδd⟩ := hd 1 one_pos
  set K := |d| + 1 with hK
  have hKpos : 0 < K := by positivity
  set h := min (δ / 2) ((1 / (2 * K)) ^ (1 - β)⁻¹) with hh
  have hpos : 0 < h := lt_min (by linarith) (by positivity)
  have hlt : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsmall : h ^ (1 - β) ≤ 1 / (2 * K) := by
    calc h ^ (1 - β) ≤ ((1 / (2 * K)) ^ (1 - β)⁻¹) ^ (1 - β) :=
          Real.rpow_le_rpow hpos.le (min_le_right _ _) (by linarith)
      _ = 1 / (2 * K) := Real.rpow_inv_rpow (by positivity) (by linarith)
  have hsplit : h = h ^ β * h ^ (1 - β) := by
    rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  have hq := hδd h (by rw [sub_zero, abs_of_pos hpos]; exact hpos)
    (by rw [sub_zero, abs_of_pos hpos]; exact hlt)
  have hq' : |f h / h - d| < 1 := by simpa [hf0] using hq
  have hbound : |f h / h| < K := by
    calc |f h / h| = |(f h / h - d) + d| := by ring_nf
      _ ≤ |f h / h - d| + |d| := abs_add_le _ _
      _ < K := by linarith
  rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hbound
  have hb := hge h
  rw [abs_of_pos hpos] at hb
  have hβpos : 0 < h ^ β := by positivity
  have : K * h ≤ h ^ β / 2 := by
    conv_lhs => rw [hsplit]
    calc K * (h ^ β * h ^ (1 - β)) ≤ K * (h ^ β * (1 / (2 * K))) := by gcongr
      _ = h ^ β / 2 := by field_simp
  linarith

/-! ## Problem 18: Thomae's function is nowhere differentiable -/

theorem thomae_nonneg (x : ℝ) : 0 ≤ thomae x := by
  unfold thomae; split_ifs <;> positivity

theorem thomae_ge_of_div (j k : ℤ) (hk : 0 < k) :
    1 / (k : ℝ) ≤ thomae ((j : ℝ) / k) := by
  have hq : ((j : ℝ) / k) = (((j : ℚ) / k : ℚ) : ℝ) := by push_cast; rfl
  rw [hq, thomae_rat]
  have hden : (((j : ℚ) / k).den : ℤ) ≤ k := by
    have := Rat.den_dvd j k
    rw [Rat.divInt_eq_div] at this
    exact Int.le_of_dvd hk this
  have hden' : ((((j : ℚ) / k).den : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hden
  push_cast at hden'
  exact one_div_le_one_div_of_le (by exact_mod_cast Rat.den_pos _) hden'

theorem problem18 (a : ℝ) : ¬ DifferentiableAtPoint thomae a := by
  rintro ⟨d, hd⟩
  by_cases ha : Irrational a
  · -- along rational `h`, `a + h` is irrational, so the quotient is `0`: `d = 0`
    have hd0 : d = 0 := by
      by_contra hne
      obtain ⟨δ, hδ, hδd⟩ := hd |d| (abs_pos.mpr hne)
      obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
      have hq : |(thomae (a + q) - thomae a) / q - d| < |d| :=
        hδd q (by rw [sub_zero, abs_of_pos hq0]; exact hq0)
          (by rw [sub_zero, abs_of_pos hq0]; exact hqδ)
      rw [thomae_irrat (Irrational.add_ratCast q ha), thomae_irrat ha] at hq
      simp at hq
    subst hd0
    obtain ⟨δ, hδ, hδd⟩ := hd 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hnpos : (0:ℝ) < n := lt_trans (by positivity) hn
    have hn0 : 0 < n := by exact_mod_cast hnpos
    obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le a hn0
    have hk0' : (0:ℝ) < k := by exact_mod_cast hk0
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
    set h := (j : ℝ) / k - a with hh
    have hne : h ≠ 0 := by
      intro h0
      apply ha
      exact ⟨(j : ℚ) / k, by push_cast; linarith⟩
    have hdist : |h| ≤ 1 / (k * (n + 1)) := by
      rw [hh, show (j : ℝ) / k - a = -((k * a - j) / k) by field_simp; ring, abs_neg, abs_div,
        abs_of_pos hk0', div_le_iff₀ hk0']
      calc |(k:ℝ) * a - j| ≤ 1 / (n + 1) := hjk
        _ = 1 / (k * (n + 1)) * k := by field_simp
    have hsmall : |h| < δ := by
      calc |h| ≤ 1 / (k * (n + 1)) := hdist
        _ ≤ 1 / (n + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        _ < 1 / n := one_div_lt_one_div_of_lt hnpos (by linarith)
        _ < δ := by rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at hn; linarith
    have hq : |(thomae (a + h) - thomae a) / h - 0| < 1 :=
      hδd h (by rw [sub_zero]; exact abs_pos.mpr hne) (by rwa [sub_zero])
    rw [show a + h = (j : ℝ) / k by rw [hh]; ring, thomae_irrat ha, sub_zero, sub_zero,
      abs_div, abs_of_nonneg (thomae_nonneg _)] at hq
    have hge := thomae_ge_of_div j k hk0
    have hhpos : 0 < |h| := abs_pos.mpr hne
    rw [div_lt_iff₀ hhpos, one_mul] at hq
    have h3 : 1 / (k : ℝ) < 1 / (k * (n + 1)) := by linarith
    rw [one_div_lt_one_div (by positivity) (by positivity)] at h3
    nlinarith
  · -- at a rational point Thomae's function is discontinuous
    have hc := Chapter09.theorem1 ⟨d, hd⟩
    have hc' : ApproachesLimit thomae a (thomae a) := by
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hc ε hε
      exact ⟨δ, hδ, fun x _ hx => h x hx⟩
    have h0 : thomae a = 0 := Chapter05.theorem1 hc' (problem16_c a)
    obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = a := by
      by_contra hq; push_neg at hq; exact ha (fun ⟨q, h⟩ => hq q h)
    rw [thomae_rat] at h0
    have := Rat.den_pos q
    have : (0:ℝ) < 1 / q.den := by positivity
    linarith

/-! ## Problem 19: the squeeze for derivatives -/

theorem problem19_a {f g h : ℝ → ℝ} {a d : ℝ} (hfg : ∀ x, f x ≤ g x) (hgh : ∀ x, g x ≤ h x)
    (hf0 : f a = g a) (hh0 : h a = g a) (hf : HasDerivAtPoint f a d)
    (hh : HasDerivAtPoint h a d) : HasDerivAtPoint g a d := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hh ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht0 ht1 => ?_⟩
  have a1 : |(f (a + t) - f a) / t - d| < ε := h₁ t ht0 (lt_of_lt_of_le ht1 (min_le_left _ _))
  have a2 : |(h (a + t) - h a) / t - d| < ε := h₂ t ht0 (lt_of_lt_of_le ht1 (min_le_right _ _))
  rw [hf0] at a1
  rw [hh0] at a2
  show |(g (a + t) - g a) / t - d| < ε
  have hne := ne_of_abs_sub_zero ht0
  rw [abs_lt] at a1 a2 ⊢
  have e1 := hfg (a + t)
  have e2 := hgh (a + t)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have b1 : (g (a + t) - g a) / t ≤ (f (a + t) - g a) / t :=
      div_le_div_of_nonpos_of_le hneg.le (by linarith)
    have b2 : (h (a + t) - g a) / t ≤ (g (a + t) - g a) / t :=
      div_le_div_of_nonpos_of_le hneg.le (by linarith)
    constructor <;> linarith
  · have b1 : (f (a + t) - g a) / t ≤ (g (a + t) - g a) / t :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    have b2 : (g (a + t) - g a) / t ≤ (h (a + t) - g a) / t :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    constructor <;> linarith

/-- Problem 19(b): without `f(a) = g(a) = h(a)` the conclusion fails:
`-1 ≤ |x| ≤ x² + 1`, both bounds have derivative `0` at `0`, but `|x|` does not. -/
theorem problem19_b :
    (∀ x : ℝ, (-1:ℝ) ≤ |x| ∧ |x| ≤ x ^ 2 + 1) ∧ HasDerivAtPoint (fun _ => (-1:ℝ)) 0 0 ∧
      HasDerivAtPoint (fun x => x ^ 2 + 1) 0 0 ∧ ¬ DifferentiableAtPoint (fun x => |x|) 0 := by
  refine ⟨fun x => ⟨by linarith [abs_nonneg x], ?_⟩, hasDeriv_const _ 0, ?_,
    abs_not_differentiable⟩
  · rcases le_or_gt |x| 1 with h | h
    · nlinarith [abs_nonneg x, sq_abs x]
    · nlinarith [sq_abs x]
  · have := theorem3 (hasDeriv_sq 0) (hasDeriv_const 1 0)
    simpa using this

/-! ## Problem 20: the tangent line meets a polynomial doubly -/

theorem problem20_a (a x : ℝ) :
    x ^ 4 - 4 * a ^ 3 * (x - a) - a ^ 4 = (x - a) ^ 2 * (x ^ 2 + 2 * a * x + 3 * a ^ 2) := by
  ring

open Polynomial in
/-- Problem 20(b), by Spivak's argument: `f(x) - f(a) = (x - a)·q(x)` with
`q(a) = f'(a)`, and then `q(x) - q(a)` is again divisible by `x - a`. -/
theorem problem20_b (p : ℝ[X]) (a : ℝ) :
    (X - C a) ^ 2 ∣ p - C (p.derivative.eval a) * (X - C a) - C (p.eval a) := by
  set p₁ := p - C (p.eval a)
  have hr : p₁.IsRoot a := by simp [p₁]
  set q := p₁ /ₘ (X - C a)
  have hq : (X - C a) * q = p₁ := mul_divByMonic_eq_iff_isRoot.mpr hr
  have hder : p.derivative = q + (X - C a) * q.derivative := by
    have : p.derivative = p₁.derivative := by simp [p₁]
    rw [this, ← hq, derivative_mul]
    simp
  have hqa : p.derivative.eval a = q.eval a := by rw [hder]; simp
  set q₁ := q - C (q.eval a)
  have hr₁ : q₁.IsRoot a := by simp [q₁]
  have hq₁ : (X - C a) * (q₁ /ₘ (X - C a)) = q₁ := mul_divByMonic_eq_iff_isRoot.mpr hr₁
  refine ⟨q₁ /ₘ (X - C a), ?_⟩
  have hp : p = (X - C a) * q + C (p.eval a) := by rw [hq]; simp [p₁]
  rw [pow_two, mul_assoc, hq₁, hqa]
  nth_rewrite 1 [hp]
  simp only [q₁]
  ring

/-- The polynomial derivative is Spivak's derivative. -/
theorem polynomial_hasDeriv (p : Polynomial ℝ) (a : ℝ) :
    HasDerivAtPoint (fun x => p.eval x) a (p.derivative.eval a) :=
  Bridge.of_hasDerivAt (p.hasDerivAt a)

/-! ## Problem 22: symmetric difference quotients -/

theorem problem22_a {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAtPoint f x d) :
    ApproachesLimit (fun h => (f (x + h) - f (x - h)) / (2 * h)) 0 d := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨δ, hδ, fun h h0 h1 => ?_⟩
  have hne := ne_of_abs_sub_zero h0
  have a1 : |(f (x + h) - f x) / h - d| < ε := hd h h0 h1
  have a2 : |(f (x + -h) - f x) / -h - d| < ε :=
    hd (-h) (by simpa using h0) (by simpa using h1)
  have key : (f (x + h) - f (x - h)) / (2 * h) - d =
      (((f (x + h) - f x) / h - d) + ((f (x + -h) - f x) / -h - d)) / 2 := by
    rw [← sub_eq_add_neg]; field_simp; ring
  show |(f (x + h) - f (x - h)) / (2 * h) - d| < ε
  rw [key, abs_div, abs_two]
  have := abs_add_le ((f (x + h) - f x) / h - d) ((f (x + -h) - f x) / -h - d)
  rw [div_lt_iff₀ two_pos]
  linarith

/-- Problem 22(b): `(f(x+h) - f(x-k))/(h+k) → f'(x)` as `h, k → 0⁺`. -/
theorem problem22_b {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAtPoint f x d) :
    ∀ ε > 0, ∃ δ > 0, ∀ h k, 0 < h → h < δ → 0 < k → k < δ →
      |(f (x + h) - f (x - k)) / (h + k) - d| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf ε hε
  refine ⟨δ, hδ, fun h k h0 hδh k0 hδk => ?_⟩
  have a1 : |(f (x + h) - f x) / h - d| < ε :=
    hd h (by rw [sub_zero, abs_of_pos h0]; exact h0) (by rw [sub_zero, abs_of_pos h0]; exact hδh)
  have a2 : |(f (x + -k) - f x) / -k - d| < ε :=
    hd (-k) (by rw [sub_zero, abs_neg, abs_of_pos k0]; exact k0)
      (by rw [sub_zero, abs_neg, abs_of_pos k0]; exact hδk)
  have hhk : 0 < h + k := by linarith
  have key : (f (x + h) - f (x - k)) / (h + k) - d =
      (h * ((f (x + h) - f x) / h - d) + k * ((f (x + -k) - f x) / -k - d)) / (h + k) := by
    rw [← sub_eq_add_neg]; field_simp; ring
  rw [key, abs_div, abs_of_pos hhk, div_lt_iff₀ hhk]
  calc |h * ((f (x + h) - f x) / h - d) + k * ((f (x + -k) - f x) / -k - d)|
      ≤ |h * ((f (x + h) - f x) / h - d)| + |k * ((f (x + -k) - f x) / -k - d)| := abs_add_le _ _
    _ = h * |(f (x + h) - f x) / h - d| + k * |(f (x + -k) - f x) / -k - d| := by
        rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos k0]
    _ < h * ε + k * ε := by gcongr
    _ = ε * (h + k) := by ring

/-! ## Problems 23–25: even and odd functions -/

/-- Problem 23: if `f` is even, `f'(x) = -f'(-x)`. -/
theorem problem23 {f : ℝ → ℝ} {x d : ℝ} (heven : ∀ y, f (-y) = f y)
    (hd : HasDerivAtPoint f (-x) d) : HasDerivAtPoint f x (-d) := by
  have h := problem8_b (-1) (by simpa using hd)
  have he : (fun y => f (-1 * y)) = f := by funext y; simp [heven]
  rw [he] at h
  simpa using h

/-- Problem 24: if `f` is odd, `f'(x) = f'(-x)`. -/
theorem problem24 {f : ℝ → ℝ} {x d : ℝ} (hodd : ∀ y, f (-y) = -f y)
    (hd : HasDerivAtPoint f (-x) d) : HasDerivAtPoint f x d := by
  have h := problem8_b (-1) (by simpa using hd)
  have he : (fun y => f (-1 * y)) = fun y => -f y := by funext y; simp [hodd]
  rw [he] at h
  have := neg_deriv h
  simpa using this

/-- Problem 25: the `k`-th derivative of an even function is even for even `k` and
odd for odd `k`: `f⁽ᵏ⁾(-x) = (-1)ᵏ f⁽ᵏ⁾(x)`. -/
theorem problem25 {F : ℕ → ℝ → ℝ} (hF : ∀ k x, HasDerivAtPoint (F k) x (F (k + 1) x))
    (heven : ∀ y, F 0 (-y) = F 0 y) : ∀ k x, F k (-x) = (-1) ^ k * F k x := by
  intro k
  induction k with
  | zero => simpa using heven
  | succ k ih =>
    intro x
    rcases neg_one_pow_eq_or ℝ k with hk | hk
    · have h := problem23 (fun y => by rw [ih, hk, one_mul]) (hF k (-x))
      have := deriv_unique h (hF k x)
      rw [pow_succ, hk]; linarith
    · have h := problem24 (fun y => by rw [ih, hk, neg_one_mul]) (hF k (-x))
      have := deriv_unique h (hF k x)
      rw [pow_succ, hk]; linarith

/-! ## Problem 26: second derivatives -/

theorem problem26 (x : ℝ) :
    HasSecondDerivAtPoint (fun x => x ^ 3) (fun x => 3 * x ^ 2) x (6 * x) ∧
      HasSecondDerivAtPoint (fun x => x ^ 5) (fun x => 5 * x ^ 4) x (20 * x ^ 3) ∧
      HasDerivAtPoint (fun x => x ^ 4) x (4 * x ^ 3) ∧
      ∀ f : ℝ → ℝ, (∀ x, f (x + 3) = x ^ 5) →
        HasSecondDerivAtPoint f (fun x => 5 * (x - 3) ^ 4) x (20 * (x - 3) ^ 3) := by
  refine ⟨⟨fun y => ?_, ?_⟩, ⟨fun y => ?_, ?_⟩, ?_, fun f hf => ⟨fun y => (problem9_ii hf y).1, ?_⟩⟩
  · convert hasDeriv_pow y 3 using 1; norm_num
  · convert theorem5 3 (hasDeriv_pow x 2) using 1; norm_num; ring
  · convert hasDeriv_pow y 5 using 1; norm_num
  · convert theorem5 5 (hasDeriv_pow x 4) using 1; norm_num; ring
  · convert hasDeriv_pow x 4 using 1; norm_num
  · have := theorem5 5 (hasDeriv_shift_pow (-3) 4 x)
    simp only [← sub_eq_add_neg] at this
    convert this using 1; norm_num; ring

/-! ## Problem 27: higher derivatives of `xⁿ` -/

/-- `Sₙ⁽ᵏ⁾(x) = n!/(n-k)! · xⁿ⁻ᵏ`, where `n!/(n-k)!` is `n.descFactorial k`. -/
theorem problem27 (n : ℕ) :
    (∀ x, (n.descFactorial 0 : ℝ) * x ^ (n - 0) = x ^ n) ∧
      ∀ k x, HasDerivAtPoint (fun x => (n.descFactorial k : ℝ) * x ^ (n - k)) x
        ((n.descFactorial (k + 1) : ℝ) * x ^ (n - (k + 1))) := by
  refine ⟨fun x => by simp, fun k x => ?_⟩
  have h := theorem5 (n.descFactorial k : ℝ) (hasDeriv_pow x (n - k))
  convert h using 1
  rw [Nat.descFactorial_succ, Nat.sub_sub]
  push_cast
  rcases Nat.lt_or_ge k n with hk | hk
  · rw [Nat.cast_sub hk.le]; ring
  · rw [Nat.sub_eq_zero_of_le hk]; simp

theorem problem27_formula {n k : ℕ} (hk : k ≤ n) :
    (n.descFactorial k : ℝ) = n.factorial / (n - k).factorial ∧
      n.descFactorial k = k.factorial * n.choose k := by
  refine ⟨?_, Nat.descFactorial_eq_factorial_mul_choose n k⟩
  rw [eq_div_iff (by positivity)]
  exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial hk)

/-! ## Problems 28 and 29: `xⁿ` for `x ≥ 0`, `0` for `x ≤ 0` -/

/-- Spivak's function of Problem 29. -/
noncomputable def pp (n : ℕ) (x : ℝ) : ℝ := if 0 ≤ x then x ^ n else 0

theorem pp_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAtPoint (pp (n + 2)) x ((n + 2 : ℕ) * pp (n + 1) x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hloc : ∀ y, |y - x| < -x → (fun _ => (0:ℝ)) y = pp (n + 2) y := by
      intro y hy; rw [abs_lt] at hy
      simp [pp, show ¬ 0 ≤ y by intro; linarith]
    have := problem21_b (by linarith) hloc (hasDeriv_const 0 x)
    simpa [pp, show ¬ 0 ≤ x by linarith] using this
  · have hle : ∀ y, |y| < 1 → |pp (n + 2) y| ≤ y ^ 2 := by
      intro y hy
      simp only [pp]
      split_ifs with h0
      · rw [abs_pow, pow_add, abs_of_nonneg h0]
        rw [abs_of_nonneg h0] at hy
        calc y ^ n * y ^ 2 ≤ 1 * y ^ 2 := by gcongr; exact pow_le_one₀ h0 hy.le
          _ = y ^ 2 := one_mul _
      · simp [sq_nonneg]
    have := deriv_zero_of_local_sq hle
    simpa [pp] using this
  · have hloc : ∀ y, |y - x| < x → (fun y => y ^ (n + 2)) y = pp (n + 2) y := by
      intro y hy; rw [abs_lt] at hy
      simp [pp, show 0 ≤ y by linarith]
    have := problem21_b hx hloc (hasDeriv_pow x (n + 2))
    simpa [pp, hx.le] using this

theorem hasDeriv_pp_neg (n : ℕ) (x : ℝ) :
    HasDerivAtPoint (fun y => pp (n + 2) (-y)) x (-((n + 2 : ℕ) * pp (n + 1) (-x))) := by
  have h := problem8_b (-1) (pp_hasDeriv n (-1 * x))
  simp only [neg_one_mul] at h
  simpa using h

/-- `pp 1` (that is, `max x 0`) is not differentiable at `0`. -/
theorem pp_one_not_differentiable : ¬ DifferentiableAtPoint (pp 1) 0 := by
  rintro ⟨d, hd⟩
  obtain ⟨δ, hδ, h⟩ := hd (1 / 2) (by norm_num)
  have h1 : |(pp 1 (0 + δ / 2) - pp 1 0) / (δ / 2) - d| < 1 / 2 :=
    h (δ / 2) (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
      (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
  have h2 : |(pp 1 (0 + -(δ / 2)) - pp 1 0) / -(δ / 2) - d| < 1 / 2 :=
    h (-(δ / 2)) (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
      (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  simp only [pp, zero_add, le_refl, ite_true, pow_one, show 0 ≤ δ / 2 by linarith,
    show ¬ 0 ≤ -(δ / 2) by intro; linarith, ite_false] at h1 h2
  rw [sub_zero, div_self (by linarith)] at h1
  simp at h2
  rw [abs_lt] at h1 h2
  linarith

/-- A nonzero multiple of a function not differentiable at `a` is not differentiable. -/
theorem not_diff_const_mul {g : ℝ → ℝ} {a c : ℝ} (hc : c ≠ 0)
    (hg : ¬ DifferentiableAtPoint g a) : ¬ DifferentiableAtPoint (fun x => c * g x) a := by
  rintro ⟨d, hd⟩
  apply hg
  refine ⟨c⁻¹ * d, ?_⟩
  have := theorem5 c⁻¹ hd
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using this

/-- Problem 29: for `f = pp n` (`n ≥ 1`), `f⁽ᵏ⁾ = n!/(n-k)! · pp (n-k)` for
`k ≤ n - 1`, so `f⁽ⁿ⁻¹⁾ = n! · pp 1`, and `f⁽ⁿ⁾(0)` does not exist. -/
theorem problem29 {n : ℕ} (hn : 1 ≤ n) :
    (∀ k, k + 1 < n → ∀ x, HasDerivAtPoint (fun x => (n.descFactorial k : ℝ) * pp (n - k) x) x
      ((n.descFactorial (k + 1) : ℝ) * pp (n - (k + 1)) x)) ∧
      n.descFactorial (n - 1) = n.factorial ∧
      ¬ DifferentiableAtPoint (fun x => (n.descFactorial (n - 1) : ℝ) * pp (n - (n - 1)) x) 0 := by
  have hfact : n.descFactorial (n - 1) = n.factorial := by
    have := Nat.factorial_mul_descFactorial (show n - 1 ≤ n by omega)
    rw [show n - (n - 1) = 1 by omega, Nat.factorial_one, one_mul] at this
    exact this
  refine ⟨fun k hk x => ?_, hfact, ?_⟩
  · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 2 := ⟨n - k - 2, by omega⟩
    have hm' : n - (k + 1) = m + 1 := by omega
    rw [hm, hm', Nat.descFactorial_succ, hm]
    have := theorem5 (n.descFactorial k : ℝ) (pp_hasDeriv m x)
    convert this using 1
    push_cast; ring
  · rw [show n - (n - 1) = 1 by omega, hfact]
    exact not_diff_const_mul (by positivity) pp_one_not_differentiable

theorem abs_cube_eq (y : ℝ) : pp 3 y + pp 3 (-y) = |y| ^ 3 := by
  rcases le_or_gt 0 y with hy | hy
  · rcases hy.lt_or_eq with hy | rfl
    · simp [pp, hy.le, show ¬ 0 ≤ -y by linarith, abs_of_pos hy]
    · simp [pp]
  · simp [pp, show ¬ 0 ≤ y by linarith, show 0 ≤ -y by linarith, abs_of_neg hy]

theorem x_abs_eq (y : ℝ) : pp 2 y - pp 2 (-y) = y * |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rcases hy.lt_or_eq with hy | rfl
    · simp [pp, hy.le, show ¬ 0 ≤ -y by linarith, abs_of_pos hy]; ring
    · simp [pp]
  · simp [pp, show ¬ 0 ≤ y by linarith, show 0 ≤ -y by linarith, abs_of_neg hy]; ring

theorem abs_eq_pp (y : ℝ) : pp 1 y + pp 1 (-y) = |y| := by
  rcases le_or_gt 0 y with hy | hy
  · rcases hy.lt_or_eq with hy | rfl
    · simp [pp, hy.le, show ¬ 0 ≤ -y by linarith, abs_of_pos hy]
    · simp [pp]
  · simp [pp, show ¬ 0 ≤ y by linarith, show 0 ≤ -y by linarith, abs_of_neg hy]

/-- Problem 28(a): `f(x) = |x|³` has `f'(x) = 3x|x|`, `f''(x) = 6|x|`, and
`f'''(0)` does not exist. -/
theorem problem28_a :
    (∀ x, HasDerivAtPoint (fun x => |x| ^ 3) x (3 * (x * |x|))) ∧
      (∀ x, HasDerivAtPoint (fun x => 3 * (x * |x|)) x (6 * |x|)) ∧
      ¬ DifferentiableAtPoint (fun x => 6 * |x|) 0 := by
  refine ⟨fun x => ?_, fun x => ?_, not_diff_const_mul (by norm_num) abs_not_differentiable⟩
  · have h := theorem3 (pp_hasDeriv 1 x) (hasDeriv_pp_neg 1 x)
    convert h using 1
    · funext y; exact (abs_cube_eq y).symm
    · rw [← x_abs_eq]; push_cast; ring
  · have h := theorem5 3 (sub_deriv (pp_hasDeriv 0 x) (hasDeriv_pp_neg 0 x))
    convert h using 1
    · funext y; rw [x_abs_eq]
    · rw [← abs_eq_pp]; push_cast; ring

/-- Problem 28(b): `f(x) = x⁴` for `x ≥ 0`, `-x⁴` for `x ≤ 0`: `f' = 4|x|³`,
`f'' = 12x|x|`, `f''' = 24|x|`, and `f⁽⁴⁾(0)` does not exist. -/
theorem problem28_b :
    (∀ x, HasDerivAtPoint (fun x => if 0 ≤ x then x ^ 4 else -x ^ 4) x (4 * |x| ^ 3)) ∧
      (∀ x, HasDerivAtPoint (fun x => 4 * |x| ^ 3) x (12 * (x * |x|))) ∧
      (∀ x, HasDerivAtPoint (fun x => 12 * (x * |x|)) x (24 * |x|)) ∧
      ¬ DifferentiableAtPoint (fun x => 24 * |x|) 0 := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_,
    not_diff_const_mul (by norm_num) abs_not_differentiable⟩
  · have h := sub_deriv (pp_hasDeriv 2 x) (hasDeriv_pp_neg 2 x)
    convert h using 1
    · funext y
      rcases le_or_gt 0 y with hy | hy
      · rcases hy.lt_or_eq with hy | rfl
        · simp [pp, hy.le, show ¬ 0 ≤ -y by linarith]
        · simp [pp]
      · simp [pp, show ¬ 0 ≤ y by linarith, show 0 ≤ -y by linarith]; ring
    · rw [← abs_cube_eq]; push_cast; ring
  · have := theorem5 4 (problem28_a.1 x)
    convert this using 1; ring
  · have := theorem5 4 (problem28_a.2.1 x)
    convert this using 1
    · funext y; ring
    · ring

end Chapter09
end Spivak
