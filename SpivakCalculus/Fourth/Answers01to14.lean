/-
# Spivak, *Calculus*, 4th edition: audit of the answer section, Chapters 1–14

An audit of "Answers to Selected Problems" (4th ed., pp. 619–643) for Chapters 1–14
(every answered part was compared with the Lean theorem that formalizes it; see the
concordances `docs/fourth/chapterNN.md` for the 4th → 3rd edition numbering).

Of the four answer-section errors found in the 3rd edition in these chapters, three are
fixed in the 4th edition (4-1(v) now `[−2, 2]`; 7-1(v) now `(−1 + √5)/2`; 9-9(ii) now
`f'(x + 3) = 5x⁴`; the 3rd edition's mislabelling of the parts of 4-1 is also fixed),
and one survives: 4-1(vii) still prints `(−∞, 1] ∪ [1, ∞)` (`ans04_problem1_vii`).

Errors in the 4th edition's answers that the 3rd-edition audit had not recorded (all
three are already present, word for word, in the 3rd edition's answer section):

* **4-7(a)**: for `B ≠ 0` the set `Ax + By + C = 0` is printed as the graph of
  `(−A/B)x + (−C/A)`; the constant term is `−C/B` (`ans04_problem7_a`,
  `ans04_problem7_a_printed_false`).
* **11-28(c)** (3rd ed. 11-25(c)): "If `|f'(x)| ≤ M` … then `−M ≤ f(x) ≤ M`" should read
  `−M ≤ f'(x) ≤ M` (`ans11_problem28_c`, `ans11_problem28_c_printed_false`).
* **11-31(c)** (3rd ed. 11-28(c)): the intermediate step `f''(x) = x² + x³/3 + a` should be
  `x²/2 + x³/3 + a` (the final answer printed is right) (`ans11_problem31_c`).

One answer is not pinned down by the existing formalization:

* **11-5(v)** (`f(x) = 1` if the decimal expansion of `x` contains a `5`, else `0`).  The
  existing `Chapter11.problem5_v_min` reads numbers with two expansions via the
  *terminating* one, and under that reading Spivak's answer is wrong (e.g. `1/2 = 0.5` is
  not a local minimum point, though its expansion has one `5`, not followed by `9`s).
  Spivak's answer ("a local minimum point if the expansion has no `5`; a local maximum
  point [only] if it contains exactly one `5` followed by an infinite string of `9`s;
  otherwise both") is exactly right for the *non-terminating* reading, which his mention
  of "an infinite string of 9's" presupposes.  This is proved here
  (`digit9`, `HasFive9`, `f5v9`, `ans11_problem5_v_min`, `ans11_problem5_v_max`,
  `ans11_problem5_v`).

Two harmless slips (no false mathematical statement about the answer): 11-10 says "the
minimum point `x` satisfies `0 = A'(x)`" for the *maximum* point (`Chapter11.problem9`
gives the maximum at `P/4`); 11-47 says "for some `x` in `[64, 66]`" for `(64, 66)`.
-/
import SpivakCalculus.Chapter04ProblemsB
import SpivakCalculus.Chapter11ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth

open Set Chapter09 Chapter11

/-! ## Chapter 4 -/

/-- Problem 4-1(vii): `x² + 1 ≥ 2` exactly on `(−∞, −1] ∪ [1, ∞)`, and **not** on the
printed `(−∞, 1] ∪ [1, ∞)` (which is all of `ℝ`).

**Correction to Spivak (4th ed., answer section):** p. 624 still prints
`(−∞, 1] ∪ [1, ∞)` for 4-1(vii), the 3rd edition's error surviving; the answer is
`(−∞, −1] ∪ [1, ∞)`.  (The other 3rd-edition slip in this answer, the open interval
`(−2, 2)` for 4-1(v), is fixed: p. 624 prints `[−2, 2]`.) -/
theorem ans04_problem1_vii :
    {x : ℝ | 2 ≤ x ^ 2 + 1} = Iic (-1) ∪ Ici 1 ∧ {x : ℝ | 2 ≤ x ^ 2 + 1} ≠ Iic 1 ∪ Ici 1 := by
  refine ⟨Chapter04.problem1_vii, fun h => ?_⟩
  have h0 : (0:ℝ) ∈ Iic (1:ℝ) ∪ Ici 1 := Or.inl (by norm_num)
  rw [← h] at h0
  norm_num at h0

/-- Problem 4-7(a): for `B ≠ 0`, the points with `Ax + By + C = 0` form the graph of
`f(x) = (−A/B)x + (−C/B)`.

**Correction to Spivak (4th ed., answer section):** p. 624 prints the graph of
`f(x) = (−A/B)x + (−C/A)`; the constant term must be `−C/B` (solve `By = −Ax − C`).  The
printed formula even divides by `A`, which may be `0` (a horizontal line).  The same
misprint is in the 3rd edition (p. 614); see `ans04_problem7_a_printed_false`. -/
theorem ans04_problem7_a {A B C : ℝ} (hB : B ≠ 0) :
    {p : ℝ × ℝ | A * p.1 + B * p.2 + C = 0} = {p | p.2 = (-A / B) * p.1 + (-C / B)} := by
  rw [(Chapter04.problem7_a (Or.inr hB)).2 hB]
  ext p; simp only [mem_ofPred_eq]; constructor <;> intro h <;> rw [h] <;> ring

/-- The printed answer to 4-7(a) is false: for `2x + y + 2 = 0` it would give the line
`y = −2x − 1`, but `(0, −2)` lies on `2x + y + 2 = 0` and not on `y = −2x − 1`. -/
theorem ans04_problem7_a_printed_false :
    ¬ ∀ A B C : ℝ, B ≠ 0 →
      {p : ℝ × ℝ | A * p.1 + B * p.2 + C = 0} = {p | p.2 = (-A / B) * p.1 + (-C / A)} := by
  intro h
  have e := h 2 1 2 one_ne_zero
  have hm : ((0:ℝ), (-2:ℝ)) ∈ {p : ℝ × ℝ | 2 * p.1 + 1 * p.2 + 2 = 0} := by
    simp only [mem_ofPred_eq]; norm_num
  rw [e] at hm
  simp only [mem_ofPred_eq] at hm
  norm_num at hm

/-! ## Chapter 11 -/

/-- Problem 11-28(c) (3rd ed. 11-25(c)): if `|f'(x)| ≤ M` on `[a, b]` then
`−M ≤ f'(x) ≤ M` there, and hence `|f(b) − f(a)| ≤ M(b − a)`.

**Correction to Spivak (4th ed., answer section):** p. 637 writes "then `−M ≤ f(x) ≤ M`";
the hypothesis bounds `f'`, not `f` (see `ans11_problem28_c_printed_false`), and the
argument needs `−M ≤ f'(x) ≤ M` (then parts (a) and (b) give the conclusion, which is
printed correctly).  The same slip is in the 3rd edition (p. 627). -/
theorem ans11_problem28_c {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) (hM : ∀ x ∈ Icc a b, |f' x| ≤ M) :
    (∀ x ∈ Icc a b, -M ≤ f' x ∧ f' x ≤ M) ∧ |f b - f a| ≤ M * (b - a) :=
  ⟨fun x hx => abs_le.mp (hM x hx), Chapter11.problem25_c hab hd hM⟩

/-- The printed step of 11-28(c) is false: `f = 2` has `|f'| = 0 ≤ 1`, but `f ≤ 1` fails. -/
theorem ans11_problem28_c_printed_false :
    ¬ ∀ (f f' : ℝ → ℝ) (a b M : ℝ), a ≤ b → (∀ x ∈ Icc a b, HasDerivAtPoint f x (f' x)) →
      (∀ x ∈ Icc a b, |f' x| ≤ M) → ∀ x ∈ Icc a b, -M ≤ f x ∧ f x ≤ M := by
  intro h
  have := h (fun _ => 2) (fun _ => 0) 0 0 1 le_rfl (fun x _ => Chapter10.theorem1 2 x)
    (fun x _ => by norm_num) 0 ⟨le_rfl, le_rfl⟩
  norm_num at this

/-- Problem 11-31(c) (3rd ed. 11-28(c)): if `f'''(x) = x + x²` for all `x`, then
`f''(x) = x²/2 + x³/3 + a` for some `a` — and `f''` is **never** of the printed form
`x² + x³/3 + a`.  (The final answer `f(x) = x⁴/24 + x⁵/60 + ax² + bx + c` is right:
`Chapter11.problem28_c`.)

**Correction to Spivak (4th ed., answer section):** p. 637 prints
"`f''(x) = x² + x³/3 + a` for some `a`"; the antiderivative of `x + x²` is
`x²/2 + x³/3 + a` (as the next step, `f'(x) = x³/6 + x⁴/12 + ax + b`, presupposes).  The
same misprint is in the 3rd edition (p. 627). -/
theorem ans11_problem31_c {f'' : ℝ → ℝ} (hf'' : ∀ x, HasDerivAtPoint f'' x (x + x ^ 2)) :
    (∃ a, ∀ x, f'' x = x ^ 2 / 2 + x ^ 3 / 3 + a) ∧ ¬ ∃ a, ∀ x, f'' x = x ^ 2 + x ^ 3 / 3 + a := by
  have hg2 : ∀ x : ℝ, HasDerivAtPoint (fun x => x ^ 2 / 2 + x ^ 3 / 3) x (x + x ^ 2) :=
    fun x => Bridge.of_hasDerivAt ((((hasDerivAt_pow 2 x).div_const 2).add
      ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by norm_num))
  have e2 : ∀ x, f'' x = x ^ 2 / 2 + x ^ 3 / 3 + f'' 0 := fun x => by
    have := corollary2_global hf'' hg2 x; norm_num at this; linarith
  refine ⟨⟨f'' 0, e2⟩, fun ⟨a, ha⟩ => ?_⟩
  have h0 := ha 0
  have h1 := ha 1
  rw [e2] at h0 h1
  norm_num at h0 h1
  linarith

/-! ## Problem 11-5(v) with the non-terminating reading of decimal expansions -/

/-- The digit of `|x|` in the `10^(-k)` place of its **non-terminating** decimal expansion
(the one never ending in `0`s, so that e.g. `1/2 = 0.4999…`): `(⌈|x| · 10^k⌉ − 1) mod 10`.
(`digit9_succ` shows these are the digits of that expansion.) -/
noncomputable def digit9 (x : ℝ) (k : ℤ) : ℤ := (⌈|x| * (10:ℝ) ^ k⌉ - 1) % 10

/-- "The (non-terminating) decimal expansion of `x` contains a `5`." -/
def HasFive9 (x : ℝ) : Prop := ∃ k : ℤ, digit9 x k = 5

/-- The function of Problem 11-5(v), read with non-terminating expansions. -/
noncomputable def f5v9 (x : ℝ) : ℝ := by
  classical exact if HasFive9 x then 1 else 0

theorem f5v9_one {x : ℝ} (hx : HasFive9 x) : f5v9 x = 1 := by simp [f5v9, hx]

theorem f5v9_zero {x : ℝ} (hx : ¬ HasFive9 x) : f5v9 x = 0 := by simp [f5v9, hx]

theorem f5v9_le (x : ℝ) : f5v9 x ≤ 1 := by unfold f5v9; split_ifs <;> norm_num

theorem f5v9_nonneg (x : ℝ) : 0 ≤ f5v9 x := by unfold f5v9; split_ifs <;> norm_num

theorem hasFive9_neg {x : ℝ} : HasFive9 (-x) ↔ HasFive9 x := by
  simp [HasFive9, digit9, abs_neg]

theorem pow10_add_nat (k : ℤ) (a : ℕ) : (10:ℝ) ^ (k + (a:ℤ)) = 10 ^ k * 10 ^ a := by
  rw [zpow_add₀ (by norm_num), zpow_natCast]

/-- The truncations `(⌈|x| 10^k⌉ − 1)/10^k` lie strictly below `|x|` (this is what makes the
expansion non-terminating), and consecutive truncations differ by the digit `digit9 x (k+1)`:
`⌈|x|10^(k+1)⌉ − 1 = 10(⌈|x|10^k⌉ − 1) + digit9 x (k + 1)` with `0 ≤ digit9 x (k+1) ≤ 9`. -/
theorem digit9_succ (x : ℝ) (k : ℤ) :
    ((⌈|x| * (10:ℝ) ^ k⌉ - 1 : ℤ) : ℝ) < |x| * 10 ^ k ∧
      ⌈|x| * (10:ℝ) ^ (k + 1)⌉ - 1 = 10 * (⌈|x| * (10:ℝ) ^ k⌉ - 1) + digit9 x (k + 1) ∧
      0 ≤ digit9 x (k + 1) ∧ digit9 x (k + 1) ≤ 9 := by
  set u := |x| * (10:ℝ) ^ k with hu
  have e : |x| * (10:ℝ) ^ (k + 1) = 10 * u := by
    rw [zpow_add_one₀ (by norm_num), hu]; ring
  have hc := Int.ceil_eq_iff.mp (rfl : ⌈u⌉ = ⌈u⌉)
  set c := ⌈u⌉
  set c' := ⌈|x| * (10:ℝ) ^ (k + 1)⌉ with hc'
  have hc2 := Int.ceil_eq_iff.mp hc'.symm
  rw [e] at hc2
  have h1 : (10 * c - 10 : ℝ) < c' := by linarith [hc.1, hc2.2]
  have h2 : (c' : ℝ) - 1 < 10 * c := by linarith [hc.2, hc2.1]
  have h1' : 10 * c - 10 < c' := by exact_mod_cast h1
  have h2' : c' - 1 < 10 * c := by exact_mod_cast h2
  refine ⟨by push_cast; linarith [hc.1], ?_, ?_, ?_⟩ <;> simp only [digit9, ← hc'] <;> omega

/-- If `|x| 10^k` is an integer, every later digit (of the non-terminating expansion) is `9`. -/
theorem digit9_nines {x : ℝ} {k : ℤ} {n : ℤ} (hn : |x| * (10:ℝ) ^ k = n) {j : ℤ} (hj : k < j) :
    digit9 x j = 9 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, j = k + ((a + 1 : ℕ) : ℤ) := ⟨(j - k - 1).toNat, by omega⟩
  have e : |x| * (10:ℝ) ^ (k + ((a + 1 : ℕ) : ℤ)) = ((n * 10 ^ a * 10 : ℤ) : ℝ) := by
    rw [pow10_add_nat, ← mul_assoc, hn]; push_cast; ring
  simp only [digit9, e, Int.ceil_intCast]
  generalize n * 10 ^ a = P
  omega

/-- Conversely, if every digit after the `10^(-k)` place is `9`, then `|x| 10^k` is an
integer. -/
theorem digit9_nines_converse {x : ℝ} {k : ℤ} (h : ∀ j, k < j → digit9 x j = 9) :
    ∃ n : ℤ, |x| * (10:ℝ) ^ k = n := by
  set u := |x| * (10:ℝ) ^ k with hu
  set c := ⌈u⌉ with hc
  have key : ∀ m : ℕ, ⌈u * 10 ^ m⌉ = c * 10 ^ m := by
    intro m
    induction m with
    | zero => simp [hc]
    | succ m ih =>
      have hcm := Int.ceil_eq_iff.mp ih
      set c' := ⌈u * (10:ℝ) ^ (m + 1)⌉ with hc'
      have hc2 := Int.ceil_eq_iff.mp hc'.symm
      have e : u * (10:ℝ) ^ (m + 1) = 10 * (u * 10 ^ m) := by ring
      rw [e] at hc2
      have hd := h (k + ((m + 1 : ℕ) : ℤ)) (by omega)
      have e2 : |x| * (10:ℝ) ^ (k + ((m + 1 : ℕ) : ℤ)) = u * 10 ^ (m + 1) := by
        rw [pow10_add_nat, hu]; ring
      simp only [digit9, e2, ← hc'] at hd
      push_cast at hcm hc2
      have h1 : ((10 * (c * 10 ^ m) - 10 : ℤ) : ℝ) < c' := by push_cast; linarith
      have h2 : ((c' - 1 : ℤ) : ℝ) < ((10 * (c * 10 ^ m) : ℤ) : ℝ) := by push_cast; linarith
      have h1' := Int.cast_lt.mp h1
      have h2' := Int.cast_lt.mp h2
      rw [show c * 10 ^ (m + 1) = 10 * (c * 10 ^ m) by ring]
      generalize c * 10 ^ m = Q at h1' h2' ⊢
      omega
  refine ⟨c, le_antisymm (Int.le_ceil u) ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (c - u)) (show (1:ℝ) < 10 by norm_num)
  have hcu : 0 < (c:ℝ) - u := by linarith
  have := (Int.ceil_eq_iff.mp (key m)).1
  push_cast at this
  rw [div_lt_iff₀ hcu] at hm
  nlinarith

/-- Near a point where `|x| 10^k` is not an integer, the digit in the `10^(-k)` place does not
change. -/
theorem digit9_stable {x : ℝ} {k : ℤ} (hkn : ¬ ∃ n : ℤ, |x| * (10:ℝ) ^ k = n) :
    ∃ ε > 0, ∀ y, |y - x| < ε → digit9 y k = digit9 x k := by
  set u := |x| * (10:ℝ) ^ k with hu
  set c := ⌈u⌉ with hc
  have h1 : (c:ℝ) - 1 < u := (Int.ceil_eq_iff.mp hc.symm).1
  have h2 : u < c := lt_of_le_of_ne (Int.le_ceil u) (fun h => hkn ⟨c, h⟩)
  have hpk : (0:ℝ) < 10 ^ k := zpow_pos (by norm_num) _
  set η := min (u - (c - 1)) (c - u) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  refine ⟨η / 10 ^ k, by positivity, fun y hy => ?_⟩
  have habs : |(|y| - |x|) * 10 ^ k| < η := by
    rw [abs_mul, abs_of_pos hpk, ← lt_div_iff₀ hpk]
    exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub y x) hy
  have hcl : ⌈|y| * (10:ℝ) ^ k⌉ = c := by
    rw [Int.ceil_eq_iff]
    have := abs_lt.mp habs
    have := min_le_left (u - (c - 1)) (c - u)
    have := min_le_right (u - (c - 1)) (c - u)
    constructor <;> nlinarith
  simp only [digit9, hcl, ← hu, ← hc]

/-- The digit bookkeeping behind the failure of the minimum: if `|x| 10^{k₀} = n` with
`n ≡ 6 (mod 10)` (a `5` followed by `9`s in the `10^(-k₀)` place) and every `5` of `x` sits at a
place `j` with `|x| 10^j` an integer, then `|x| + 10^(-m)` (`m > k₀`) has no `5` at all. -/
theorem no_five_above {x : ℝ} {k0 n : ℤ} (hn : |x| * (10:ℝ) ^ k0 = n) (h6 : n % 10 = 6)
    (H : ∀ j, digit9 x j = 5 → ∃ n : ℤ, |x| * (10:ℝ) ^ j = n) {m : ℤ} (hm : k0 < m) :
    ¬ HasFive9 (|x| + 10 ^ (-m)) := by
  rintro ⟨j, hj⟩
  have hw0 : (0:ℝ) < 10 ^ (-m) := zpow_pos (by norm_num) _
  have ht : |(|x| + (10:ℝ) ^ (-m))| = |x| + 10 ^ (-m) := abs_of_pos (by positivity)
  have e : (|x| + (10:ℝ) ^ (-m)) * 10 ^ j = |x| * 10 ^ j + 10 ^ (j - m) := by
    rw [add_mul, ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)]; congr 2; ring
  simp only [digit9, ht, e] at hj
  have hs0 : (0:ℝ) < 10 ^ (j - m) := zpow_pos (by norm_num) _
  rcases lt_or_ge j k0 with hjk | hjk
  · -- a place before `k₀`: the digit is that of `x`, where `|x| 10^j` is not an integer
    obtain ⟨a, ha⟩ : ∃ a : ℕ, k0 = j + ((a + 1 : ℕ) : ℤ) := ⟨(k0 - j - 1).toNat, by omega⟩
    set v := |x| * (10:ℝ) ^ j with hv
    have hvn : v * 10 ^ (a + 1) = n := by rw [hv, mul_assoc, ← pow10_add_nat, ← ha, hn]
    have hvni : ¬ ∃ z : ℤ, v = z := by
      rintro ⟨z, hz⟩
      rw [hz] at hvn
      have : n = z * 10 ^ a * 10 := by
        have : ((z * 10 ^ a * 10 : ℤ) : ℝ) = n := by push_cast; rw [← hvn]; ring
        exact_mod_cast this.symm
      rw [this] at h6
      generalize z * 10 ^ a = P at h6
      omega
    set c := ⌈v⌉ with hc
    have h1 : (c:ℝ) - 1 < v := (Int.ceil_eq_iff.mp hc.symm).1
    have h2 : v < c := lt_of_le_of_ne (Int.le_ceil v) (fun h => hvni ⟨c, h⟩)
    have hD : (0:ℝ) < 10 ^ (a + 1) := by positivity
    have hgap : (1:ℝ) ≤ (c - v) * 10 ^ (a + 1) := by
      have e3 : (c - v) * (10:ℝ) ^ (a + 1) = ((c * 10 ^ (a + 1) - n : ℤ) : ℝ) := by
        push_cast; rw [← hvn]; ring
      have hpos : (0:ℝ) < ((c * 10 ^ (a + 1) - n : ℤ) : ℝ) := by
        rw [← e3]; exact mul_pos (by linarith) hD
      have : (0:ℤ) < c * 10 ^ (a + 1) - n := by exact_mod_cast hpos
      rw [e3]; exact_mod_cast this
    have hsmall : (10:ℝ) ^ (j - m) * 10 ^ (a + 1) < 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (10:ℝ) ≠ 0)]
      have : j - m + ((a + 1 : ℕ) : ℤ) < 0 := by omega
      calc (10:ℝ) ^ (j - m + ((a + 1 : ℕ) : ℤ)) < 10 ^ (0:ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num) this
        _ = 1 := zpow_zero _
    have hlt : (10:ℝ) ^ (j - m) < c - v := by
      by_contra hc'; push_neg at hc'
      nlinarith
    have hcl : ⌈v + (10:ℝ) ^ (j - m)⌉ = c := by
      rw [Int.ceil_eq_iff]; constructor <;> linarith
    rw [hcl] at hj
    obtain ⟨z, hz⟩ := H j (by simp only [digit9, ← hv, ← hc]; exact hj)
    exact hvni ⟨z, hz⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, j = k0 + (a : ℤ) := ⟨(j - k0).toNat, by omega⟩
    have hM : |x| * (10:ℝ) ^ j = ((n * 10 ^ a : ℤ) : ℝ) := by
      rw [ha, pow10_add_nat, ← mul_assoc, hn]; push_cast; ring
    rw [hM] at hj
    rcases lt_or_ge j m with hjm | hjm
    · -- `0 < 10^(j-m) < 1`
      have hs1 : (10:ℝ) ^ (j - m) < 1 := by
        calc (10:ℝ) ^ (j - m) < 10 ^ (0:ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
          _ = 1 := zpow_zero _
      have hcl : ⌈((n * 10 ^ a : ℤ) : ℝ) + 10 ^ (j - m)⌉ = n * 10 ^ a + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [hcl] at hj
      rcases a with _ | a
      · rw [show n * 10 ^ 0 + 1 - 1 = n by ring] at hj; omega
      · rw [show n * 10 ^ (a + 1) + 1 - 1 = n * 10 ^ a * 10 by ring] at hj
        generalize n * 10 ^ a = P at hj
        omega
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, j - m = (b : ℤ) := ⟨(j - m).toNat, by omega⟩
      rw [hb, zpow_natCast] at hj
      have e4 : ((n * 10 ^ a : ℤ) : ℝ) + (10:ℝ) ^ b = ((n * 10 ^ a + 10 ^ b : ℤ) : ℝ) := by
        push_cast; ring
      rw [e4, Int.ceil_intCast] at hj
      obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = a' + 1 := ⟨a - 1, by omega⟩
      rcases b with _ | b
      · rw [show n * 10 ^ (a' + 1) + 10 ^ 0 - 1 = n * 10 ^ a' * 10 by ring] at hj
        generalize n * 10 ^ a' = P at hj
        omega
      · rw [show n * 10 ^ (a' + 1) + 10 ^ (b + 1) - 1 = n * 10 ^ a' * 10 + 10 ^ b * 10 - 1 by
          ring] at hj
        generalize n * 10 ^ a' = P at hj
        generalize (10:ℤ) ^ b = B at hj
        omega

/-- Problem 11-5(v), minima (non-terminating reading): `x` is a local minimum point exactly
when its expansion has no `5`, or has a `5` at a place `k` where `|x| 10^k` is not an integer
(i.e. a `5` **not** followed by an infinite string of `9`s). -/
theorem ans11_problem5_v_min (x : ℝ) : IsLocalMinPoint f5v9 univ x ↔
    ¬ HasFive9 x ∨ ∃ k : ℤ, digit9 x k = 5 ∧ ¬ ∃ n : ℤ, |x| * (10:ℝ) ^ k = n := by
  constructor
  · intro hmin
    obtain ⟨δ, hδ, h⟩ := pB_isLocalMin_iff.mp hmin
    by_cases hx : HasFive9 x
    · right
      by_contra H
      push_neg at H
      obtain ⟨k0, hk0⟩ := hx
      obtain ⟨n, hn⟩ := H k0 hk0
      have h6 : n % 10 = 6 := by
        simp only [digit9, hn, Int.ceil_intCast] at hk0; omega
      obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1:ℝ) < 10 by norm_num)
      set m : ℤ := max (k0 + 1) p with hm
      have hw0 : (0:ℝ) < 10 ^ (-m) := zpow_pos (by norm_num) _
      have hwδ : (10:ℝ) ^ (-m) < δ := by
        have h1 : (10:ℝ) ^ (-m) ≤ (10:ℝ) ^ (-(p:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [zpow_neg (10:ℝ) (p:ℤ), zpow_natCast] at h1
        have h2 : ((10:ℝ) ^ p)⁻¹ < δ := by
          rw [inv_lt_comm₀ (by positivity) hδ, ← one_div]; exact hp
        linarith
      have hno := no_five_above hn h6 H (show k0 < m by omega)
      have hx1 : f5v9 x = 1 := f5v9_one ⟨k0, hk0⟩
      by_cases hxs : 0 ≤ x
      · have := h (|x| + 10 ^ (-m)) (by rw [abs_of_nonneg hxs]; linarith)
          (by rw [abs_of_nonneg hxs]; linarith)
        rw [f5v9_zero hno, hx1] at this; norm_num at this
      · push_neg at hxs
        have := h (-(|x| + 10 ^ (-m))) (by rw [abs_of_neg hxs]; linarith)
          (by rw [abs_of_neg hxs]; linarith)
        rw [f5v9_zero (fun h' => hno (hasFive9_neg.mp h')), hx1] at this; norm_num at this
    · exact Or.inl hx
  · rintro (h0 | ⟨k, hk5, hkn⟩)
    · exact pB_isLocalMin_iff.mpr ⟨1, one_pos, fun y _ _ => by
        rw [f5v9_zero h0]; exact f5v9_nonneg y⟩
    · obtain ⟨ε, hε, hst⟩ := digit9_stable hkn
      refine pB_isLocalMin_iff.mpr ⟨ε, hε, fun y hy1 hy2 => ?_⟩
      have hy : HasFive9 y := ⟨k, by rw [hst y (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)]; exact hk5⟩
      rw [f5v9_one hy]; exact f5v9_le x

/-- Numbers whose (non-terminating) expansion contains a `5` are dense. -/
theorem five9_dense (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, x - δ < y ∧ y < x + δ ∧ HasFive9 y := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1:ℝ) < 10 by norm_num)
  have h10k : (0:ℝ) < 10 ^ k := by positivity
  have hdk : 1 < δ * 10 ^ k := by rw [div_lt_iff₀ hδ] at hk; linarith
  set N := ⌊|x| * 10 ^ k⌋ with hN
  have hN1 : (N:ℝ) ≤ |x| * 10 ^ k := Int.floor_le _
  have hN2 : |x| * 10 ^ k < N + 1 := Int.lt_floor_add_one _
  have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have hN0' : (0:ℝ) ≤ N := by exact_mod_cast hN0
  set r : ℝ := (N + 6 / 10) / 10 ^ k with hr
  have hr0 : 0 ≤ r := by positivity
  have hfive : HasFive9 r := by
    refine ⟨((k + 1 : ℕ) : ℤ), ?_⟩
    simp only [digit9]
    rw [abs_of_nonneg hr0, zpow_natCast]
    have : r * 10 ^ (k + 1) = ((10 * N + 6 : ℤ) : ℝ) := by
      rw [hr]; push_cast; field_simp; ring
    rw [this, Int.ceil_intCast]; omega
  have hmul : (r - |x|) * 10 ^ k = N + 6 / 10 - |x| * 10 ^ k := by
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
    exact ⟨-r, by linarith, by linarith, hasFive9_neg.mpr hfive⟩

/-- Problem 11-5(v), maxima (non-terminating reading): `x` is a local maximum point exactly
when its expansion contains a `5`. -/
theorem ans11_problem5_v_max (x : ℝ) : IsLocalMaxPoint f5v9 univ x ↔ HasFive9 x := by
  rw [pB_isLocalMax_iff]
  constructor
  · rintro ⟨δ, hδ, h⟩
    by_contra hx
    obtain ⟨y, h1, h2, hy⟩ := five9_dense x hδ
    have := h y h1 h2
    rw [f5v9_one hy, f5v9_zero hx] at this
    norm_num at this
  · intro hx
    exact ⟨1, one_pos, fun y _ _ => by rw [f5v9_one hx]; exact f5v9_le y⟩

/-- **Problem 11-5(v): Spivak's answer is correct for non-terminating expansions.**
"`x` is a local minimum point if its decimal expansion does not contain a `5`.  It is a
local maximum point if its decimal expansion contains exactly one `5` that is followed by an
infinite string of `9`'s.  In all other cases, `x` is both a local maximum point and a local
minimum point."  Here "a local maximum point" in the second sentence means "only a local
maximum point", and a number without a `5` is not a local maximum point.

(With the terminating reading used in `Chapter11.problem5_v_min` the answer would be wrong:
`1/2 = 0.5000…` contains exactly one `5`, not followed by `9`s, yet is not a local minimum
point — `Chapter11.problem5_v_not_min_example`.) -/
theorem ans11_problem5_v (x : ℝ) :
    (¬ HasFive9 x → IsLocalMinPoint f5v9 univ x ∧ ¬ IsLocalMaxPoint f5v9 univ x) ∧
    ((IsLocalMaxPoint f5v9 univ x ∧ ¬ IsLocalMinPoint f5v9 univ x) ↔
      ∃ k : ℤ, (∀ j, digit9 x j = 5 ↔ j = k) ∧ ∀ j, k < j → digit9 x j = 9) ∧
    ((HasFive9 x ∧ ¬ ∃ k : ℤ, (∀ j, digit9 x j = 5 ↔ j = k) ∧ ∀ j, k < j → digit9 x j = 9) →
      IsLocalMaxPoint f5v9 univ x ∧ IsLocalMinPoint f5v9 univ x) := by
  have key : (IsLocalMaxPoint f5v9 univ x ∧ ¬ IsLocalMinPoint f5v9 univ x) ↔
      ∃ k : ℤ, (∀ j, digit9 x j = 5 ↔ j = k) ∧ ∀ j, k < j → digit9 x j = 9 := by
    rw [ans11_problem5_v_max, ans11_problem5_v_min]
    constructor
    · rintro ⟨hx, hmin⟩
      push_neg at hmin
      obtain ⟨-, H⟩ := hmin
      obtain ⟨k0, hk0⟩ := hx
      obtain ⟨n, hn⟩ := H k0 hk0
      have h6 : n % 10 = 6 := by
        simp only [digit9, hn, Int.ceil_intCast] at hk0; omega
      refine ⟨k0, fun j => ⟨fun hj => ?_, fun hj => hj ▸ hk0⟩, fun j hj => digit9_nines hn hj⟩
      rcases lt_trichotomy j k0 with hlt | heq | hgt
      · exfalso
        obtain ⟨z, hz⟩ := H j hj
        obtain ⟨a, ha⟩ : ∃ a : ℕ, k0 = j + ((a + 1 : ℕ) : ℤ) := ⟨(k0 - j - 1).toNat, by omega⟩
        have : ((z * 10 ^ a * 10 : ℤ) : ℝ) = n := by
          rw [← hn, ha, pow10_add_nat, ← mul_assoc, hz]; push_cast; ring
        have hnz : n = z * 10 ^ a * 10 := by exact_mod_cast this.symm
        rw [hnz] at h6
        generalize z * 10 ^ a = P at h6
        omega
      · exact heq
      · rw [digit9_nines hn hgt] at hj; norm_num at hj
    · rintro ⟨k, hk, h9⟩
      refine ⟨⟨k, (hk k).mpr rfl⟩, ?_⟩
      push_neg
      refine ⟨⟨k, (hk k).mpr rfl⟩, fun j hj => ?_⟩
      rw [(hk j).mp hj]
      exact digit9_nines_converse h9
  refine ⟨fun hx => ⟨(ans11_problem5_v_min x).mpr (Or.inl hx),
    fun h => hx ((ans11_problem5_v_max x).mp h)⟩, key, fun ⟨hx, hnot⟩ => ?_⟩
  have hmax := (ans11_problem5_v_max x).mpr hx
  refine ⟨hmax, ?_⟩
  by_contra hmin
  exact hnot (key.mp ⟨hmax, hmin⟩)

end Fourth
end Spivak
