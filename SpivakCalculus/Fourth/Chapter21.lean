/-
# Spivak, *Calculus*, 4th edition, Chapter 21: `e` is transcendental

The chapter is essentially unchanged (see `docs/fourth/chapter21.md`); only two things
need new Lean content.

* **Text, p. 442.**  The 4th edition changes the definition of an *algebraic number*:
  the coefficients of `aₙxⁿ + ⋯ + a₀ = 0` are now required to be "integers not all `0`"
  instead of the 3rd edition's "integers with `a₀ ≠ 0`".  The existing
  `Chapter21.Algebraic` is already the 4th-edition definition; here we compare it with the
  3rd-edition one (`Algebraic₃`): they agree except at `0`, which is algebraic in the
  4th-edition sense but not in the 3rd-edition sense (`algebraic₃_iff`,
  `algebraic_zero`, `not_algebraic₃_zero`).  In particular the two readings of
  "`e` is transcendental" agree, since `e ≠ 0`.
* **Problem 3(c).**  The 3rd edition's `c = max(1, 1/M)` is **corrected to `c = min(1, 1/M)`**
  in the 4th edition, exactly as recorded in the 3rd-edition audit.  `problem3_c_min`
  proves the corrected inequality.
-/
import SpivakCalculus.Chapter21Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter21

open Spivak.Chapter21 Polynomial

/-! ## The 3rd-edition definition of "algebraic" -/

/-- The **3rd edition's** definition: `x` satisfies `aₙxⁿ + ⋯ + a₀ = 0` with integers `aᵢ`
and `a₀ ≠ 0`.  (The 4th edition replaces `a₀ ≠ 0` by "not all `aᵢ` are `0`", which is
`Chapter21.Algebraic`.) -/
def Algebraic₃ (x : ℝ) : Prop :=
  ∃ (n : ℕ) (a : ℕ → ℤ), a 0 ≠ 0 ∧ ∑ i ∈ Finset.range (n + 1), (a i : ℝ) * x ^ i = 0

/-- `0` is algebraic in the 4th edition's sense (it satisfies `x = 0`). -/
theorem algebraic_zero : Spivak.Chapter21.Algebraic 0 :=
  ⟨1, fun i => if i = 1 then 1 else 0, ⟨1, le_rfl, by norm_num⟩, by
    simp [Finset.sum_range_succ]⟩

/-- `0` is *not* algebraic in the 3rd edition's sense: the value of the polynomial at `0`
is `a₀ ≠ 0`. -/
theorem not_algebraic₃_zero : ¬ Algebraic₃ (0:ℝ) := by
  rintro ⟨n, a, ha0, hsum⟩
  rw [Finset.sum_eq_single 0] at hsum
  · simp at hsum; exact ha0 (by exact_mod_cast hsum)
  · intro i _ hi; rw [zero_pow hi]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

/-- For `x ≠ 0` the two definitions agree: divide out the largest power of `x`. -/
theorem algebraic₃_iff {x : ℝ} (hx : x ≠ 0) :
    Algebraic₃ x ↔ Spivak.Chapter21.Algebraic x := by
  constructor
  · rintro ⟨n, a, ha0, hsum⟩
    exact ⟨n, a, ⟨0, Nat.zero_le _, ha0⟩, hsum⟩
  · rintro ⟨n, a, ⟨i₀, hi₀, hai₀⟩, hsum⟩
    classical
    have hex : ∃ k, a k ≠ 0 := ⟨i₀, hai₀⟩
    set k := Nat.find hex with hk
    have hak : a k ≠ 0 := Nat.find_spec hex
    have hkle : k ≤ i₀ := Nat.find_le hai₀
    have hlt : ∀ j, j < k → a j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
    have hkn : k ≤ n := le_trans hkle hi₀
    refine ⟨n - k, fun j => a (j + k), by simpa using hak, ?_⟩
    have hsplit : ∑ i ∈ Finset.range (n + 1), (a i : ℝ) * x ^ i =
        x ^ k * ∑ j ∈ Finset.range (n - k + 1), (a (j + k) : ℝ) * x ^ j := by
      rw [Finset.mul_sum]
      rw [show n + 1 = k + (n - k + 1) by omega, Finset.sum_range_add]
      rw [Finset.sum_eq_zero (fun j hj => by
        rw [hlt j (Finset.mem_range.mp hj)]; simp), zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + j = j + k by omega, pow_add]
      ring
    rw [hsplit] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ hx)

/-! ## Problem 3(c), with the 4th edition's constant -/

/-- **Problem 3(c)** (4th ed.).  For an irrational algebraic `α` of degree `n`, with
`M = sup{|f'(x)| : |x - α| < 1}`, the constant `c = min(1, 1/M)` satisfies
`|α - p/q| ≥ c/qⁿ` for all rational `p/q` with `q > 0`.

The 4th edition **corrects** the 3rd edition's `c = max(1, 1/M)` to `c = min(1, 1/M)`
(see `Chapter20Audit`-style note in `Chapter21Problems.problem3_c_const`).

**Correction to Spivak (4th ed.):** the printed inequality is `>`; the argument gives
`≥`, because `problem3_c` gives `≥` (the supremum `M` may be attained).  Strict inequality
holds for any strictly smaller constant (`Chapter21.problem3_c_const`). -/
theorem problem3_c_min {α : ℝ} (hirr : Irrational α) {f : ℤ[X]} (hf0 : f ≠ 0)
    (hfα : aeval α f = 0)
    (hmin : ∀ g : ℤ[X], g ≠ 0 → aeval α g = 0 → f.natDegree ≤ g.natDegree) :
    ∀ p q : ℤ, 0 < q →
      min 1 (1 / derivSup f α) / (q : ℝ) ^ f.natDegree ≤ |α - p / q| := by
  intro p q hq
  have hM := derivSup_nonneg f α
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqn : (1:ℝ) ≤ (q : ℝ) ^ f.natDegree := one_le_pow₀ hq1
  have hqpos : (0:ℝ) < (q : ℝ) ^ f.natDegree := by positivity
  have hne : aeval ((p : ℝ) / q) f ≠ 0 := by
    have := problem3_a hirr hf0 hfα hmin ((p : ℚ) / q)
    push_cast at this; exact this
  have hmin1 : min 1 (1 / derivSup f α) ≤ 1 := min_le_left _ _
  have hminpos : (0:ℝ) ≤ min 1 (1 / derivSup f α) := le_min zero_le_one (by positivity)
  rcases lt_or_ge |α - p / q| 1 with h1 | h1
  · have h := problem3_c hfα p q hq hne h1
    rcases hM.eq_or_lt with h0 | h0
    · calc min 1 (1 / derivSup f α) / (q : ℝ) ^ f.natDegree ≤ 0 := by
            rw [← h0]; simp
        _ ≤ |α - p / q| := abs_nonneg _
    · refine le_trans ?_ h
      have h2 : min 1 (1 / derivSup f α) ≤ 1 / derivSup f α := min_le_right _ _
      have hmm : min 1 (1 / derivSup f α) * derivSup f α ≤ 1 := by
        have : (1 / derivSup f α) * derivSup f α = 1 := by field_simp
        nlinarith
      rw [div_le_div_iff₀ hqpos (by positivity)]
      nlinarith [hqpos.le]
  · calc min 1 (1 / derivSup f α) / (q : ℝ) ^ f.natDegree
        ≤ min 1 (1 / derivSup f α) := div_le_self hminpos hqn
      _ ≤ 1 := hmin1
      _ ≤ |α - p / q| := h1

end Chapter21
end Fourth
end Spivak
