/-
# Spivak, *Calculus*, 4th edition, Chapter 14: the new and changed problems

The 4th edition keeps all thirty of the 3rd edition's Chapter 14 problems but reorders
them (see `docs/fourth/chapter14.md` for the full concordance).  The substantive changes
are all in three problems:

* **Problem 6** (= 3rd-ed 7, changed and enlarged).  (a) now asks for the continuous `f`
  with `∫₀ˣ f = f(x)² + C` for a constant `C ≠ 0`, *assuming `f` has at most one zero*;
  the answer is `f(x) = (x − a)/2` with `a ≠ 0` (`problem6_a`).  (b) asks for a solution
  vanishing exactly on `(−∞, b]` with `b > 0` (`problem6_b`), and (c), for `C = 0` and any
  `a < 0 < b`, a solution vanishing exactly on `[a, b]` (`problem6_c`).  All three come out
  of the classification `Chapter14.problem7` of the 3rd-edition problem.
* **Problem 12(d)** (new part of 3rd-ed 15): conversely, if `f'` is periodic with period
  `a` and `f` is periodic with *some* period, then `f(a) = f(0)` (`problem12_d`).  The
  proof: `f(x + a) − f(x)` is the constant `c = f(a) − f(0)`, so `f(na) = f(0) + nc`,
  while a continuous periodic function is bounded; hence `c = 0`.
* **Problem 29(b)** (= 3rd-ed 29(b), changed): the hypothesis "`lim_{x→0} f(x)` exists" is
  replaced by "`f` is continuous at `0`" (`problem29_b`), a special case of the
  3rd-edition `Chapter14.problem29_b`.

Problem 3(ii) (= 3rd-ed 4(ii)) now restricts `x` to the *open* interval `(0, π/2)` — which
is exactly the correction recorded at `Chapter14.problem4_ii`.
-/
import SpivakCalculus.Chapter14ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter14

open Set Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter13 Spivak.Chapter14

/-! ## Problem 6 (changed, with two new parts) -/

/-- `max u 0 + min u 0 = u`. -/
private theorem max_add_min (u : ℝ) : max u 0 + min u 0 = u := by
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

/-- **Problem 6(a)** (4th edition): the continuous `f` with `∫₀ˣ f = f(x)² + C` for some
constant `C ≠ 0`, and with at most one zero, are exactly the functions
`f(x) = (x − a)/2` with `a ≠ 0`. -/
theorem problem6_a {f : ℝ → ℝ} (hf : Cont f) :
    ((∃ C, C ≠ 0 ∧ ∀ x, integral f 0 x = f x ^ 2 + C) ∧
        ∀ x y, f x = 0 → f y = 0 → x = y) ↔ ∃ a, a ≠ 0 ∧ ∀ x, f x = (x - a) / 2 := by
  constructor
  · rintro ⟨⟨C, hC0, hC⟩, hz⟩
    have hsol : P7sol f := (problem7 hf).mp ⟨C, hC⟩
    have hCval : C = -(f 0) ^ 2 := by
      have := hC 0
      rw [integral_self] at this
      linarith
    -- rule out the three families with a whole interval of zeros
    have hshape : ∃ a, ∀ x, f x = (x - a) / 2 := by
      rcases hsol with h0 | ⟨a, ha⟩ | ⟨b, hb⟩ | ⟨a, b, hba, hab⟩
      · exact absurd (hz 0 1 (h0 0) (h0 1)) (by norm_num)
      · have e1 : f a = 0 := by rw [ha a]; simp
        have e2 : f (a - 1) = 0 := by
          rw [ha (a - 1), show a - 1 - a = (-1 : ℝ) by ring, max_eq_right (by norm_num)]
          norm_num
        exact absurd (hz a (a - 1) e1 e2) (by intro h; linarith)
      · have e1 : f b = 0 := by rw [hb b]; simp
        have e2 : f (b + 1) = 0 := by
          rw [hb (b + 1), show b + 1 - b = (1 : ℝ) by ring, min_eq_right (by norm_num)]
          norm_num
        exact absurd (hz b (b + 1) e1 e2) (by intro h; linarith)
      · have e1 : f a = 0 := by
          rw [hab a, sub_self, max_self, min_eq_right (by linarith : a - b ≥ 0)]
          norm_num
        have e2 : f b = 0 := by
          rw [hab b, sub_self, min_self, max_eq_right (by linarith : b - a ≤ 0)]
          norm_num
        have hab' : a = b := hz a b e1 e2
        subst hab'
        exact ⟨a, fun x => by rw [hab x, max_add_min]⟩
    obtain ⟨a, ha⟩ := hshape
    refine ⟨a, ?_, ha⟩
    intro h0
    apply hC0
    rw [hCval, ha 0, h0]
    norm_num
  · rintro ⟨a, ha0, ha⟩
    have hsol : P7sol f :=
      Or.inr (Or.inr (Or.inr ⟨a, a, le_rfl, fun x => by rw [ha x, max_add_min]⟩))
    obtain ⟨C, hC⟩ := (problem7 hf).mpr hsol
    have hf0 : f 0 = -a / 2 := by rw [ha 0]; ring
    have hCval : C = -(a / 2) ^ 2 := by
      have := hC 0
      rw [integral_self, hf0] at this
      nlinarith
    refine ⟨⟨C, ?_, hC⟩, ?_⟩
    · rw [hCval]
      intro h
      apply ha0
      have : (a / 2) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · intro x y hx hy
      rw [ha x] at hx; rw [ha y] at hy
      linarith

/-- **Problem 6(b)** (new in the 4th edition): `f(x) = max(x − b, 0)/2` is a continuous
solution of `∫₀ˣ f = f(x)² + C` (with `C = 0`) which vanishes exactly on `(−∞, b]`. -/
theorem problem6_b {b : ℝ} (hb : 0 < b) :
    Cont (fun x => max (x - b) 0 / 2) ∧
      (∀ x, integral (fun x => max (x - b) 0 / 2) 0 x = (max (x - b) 0 / 2) ^ 2 + 0) ∧
      (∀ x, x ≤ b → max (x - b) 0 / 2 = 0) ∧
      (∀ x, b < x → max (x - b) 0 / 2 ≠ 0) := by
  set f : ℝ → ℝ := fun x => max (x - b) 0 / 2 with hfdef
  have hcont : Cont f := fun x => Bridge.of_continuousAt (by fun_prop)
  have hzero : ∀ x, x ≤ b → f x = 0 := fun x hx => by
    simp only [hfdef, max_eq_right (by linarith : x - b ≤ 0)]; norm_num
  obtain ⟨C, hC⟩ := (problem7 hcont).mpr (Or.inr (Or.inl ⟨b, fun x => rfl⟩))
  have hC0 : C = 0 := by
    have := hC 0
    rw [integral_self, hzero 0 hb.le] at this
    nlinarith
  refine ⟨hcont, fun x => by have h := hC x; rw [hC0] at h; exact h, hzero, fun x hx h => ?_⟩
  simp only [hfdef, max_eq_left (by linarith : (0:ℝ) ≤ x - b)] at h
  linarith

/-- **Problem 6(c)** (new in the 4th edition): for `a < 0 < b`, the continuous function
`f(x) = (max(x − b, 0) + min(x − a, 0))/2` solves `∫₀ˣ f = f(x)²` (so `C = 0`) and
vanishes exactly on `[a, b]`. -/
theorem problem6_c {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Cont (fun x => (max (x - b) 0 + min (x - a) 0) / 2) ∧
      (∀ x, integral (fun x => (max (x - b) 0 + min (x - a) 0) / 2) 0 x =
        ((max (x - b) 0 + min (x - a) 0) / 2) ^ 2 + 0) ∧
      (∀ x, (max (x - b) 0 + min (x - a) 0) / 2 = 0 ↔ x ∈ Icc a b) := by
  set f : ℝ → ℝ := fun x => (max (x - b) 0 + min (x - a) 0) / 2 with hfdef
  have hcont : Cont f := fun x => Bridge.of_continuousAt (by fun_prop)
  obtain ⟨C, hC⟩ := (problem7 hcont).mpr
    (Or.inr (Or.inr (Or.inr ⟨b, a, ha.le.trans hb.le, fun x => rfl⟩)))
  have hf0 : f 0 = 0 := by
    simp only [hfdef, max_eq_right (by linarith : (0:ℝ) - b ≤ 0),
      min_eq_right (by linarith : (0:ℝ) - a ≥ 0)]
    norm_num
  have hC0 : C = 0 := by
    have := hC 0
    rw [integral_self, hf0] at this
    nlinarith
  refine ⟨hcont, fun x => by have h := hC x; rw [hC0] at h; exact h,
    fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · constructor
    · by_contra hlt
      push_neg at hlt
      simp only [hfdef, max_eq_right (by linarith : x - b ≤ 0),
        min_eq_left (by linarith : x - a ≤ 0)] at h
      linarith
    · by_contra hgt
      push_neg at hgt
      simp only [hfdef, max_eq_left (by linarith : (0:ℝ) ≤ x - b),
        min_eq_right (by linarith : (0:ℝ) ≤ x - a)] at h
      linarith
  · simp only [hfdef, max_eq_right (by linarith [h.2] : x - b ≤ 0),
      min_eq_right (by linarith [h.1] : (0:ℝ) ≤ x - a)]
    norm_num

/-! ## Problem 12(d) (new): the converse for periodic derivatives -/

/-- A continuous periodic function is bounded. -/
theorem bounded_of_periodic {f : ℝ → ℝ} (hf : Cont f) {p : ℝ} (hp : p ≠ 0)
    (hper : ∀ x, f (x + p) = f x) : ∃ M, ∀ x, |f x| ≤ M := by
  have hq : ∀ x, f (x + |p|) = f x := by
    rcases abs_cases p with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; exact hper
    · intro x
      rw [he, ← hper (x + -p)]
      ring_nf
  have hqpos : 0 < |p| := abs_pos.mpr hp
  obtain ⟨M, hM⟩ := Chapter13.bddOn_of_cont hqpos.le (fun x _ => hf x)
  refine ⟨M, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Function.Periodic.exists_mem_Ico₀ (f := f) hq hqpos x
  rw [hxy]
  exact hM y ⟨hy.1, hy.2.le⟩

/-- **Problem 12(d)** (new in the 4th edition): if `f'` is periodic with period `a` and
`f` itself is periodic with *some* (nonzero) period, then `f(a) = f(0)`. -/
theorem problem12_d {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAtPoint f x (f' x)) {a : ℝ}
    (hper : ∀ x, f' (x + a) = f' x) {p : ℝ} (hp : p ≠ 0) (hfp : ∀ x, f (x + p) = f x) :
    f a = f 0 := by
  set c := f a - f 0 with hcdef
  have hD : ∀ y, HasDerivAtPoint (fun y => f (y + a) - f y) y 0 := fun y => by
    have := Chapter10.sub_deriv (Chapter09.problem8_a a (hd (y + a))) (hd y)
    rwa [hper, sub_self] at this
  have hstep : ∀ x, f (x + a) = f x + c := by
    intro x
    have h := Chapter11.const_of_deriv_zero hD x 0
    simp only [zero_add] at h
    simp only [hcdef]
    linarith
  have hiter : ∀ n : ℕ, f (n * a) = f 0 + n * c := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hstep (k * a)
      push_cast
      rw [show ((k : ℝ) + 1) * a = (k : ℝ) * a + a by ring, this, ih]
      ring
  obtain ⟨M, hM⟩ := bounded_of_periodic (fun x => Chapter09.theorem1 ⟨_, hd x⟩) hp hfp
  by_contra hne
  have hc0 : c ≠ 0 := fun h => hne (by simp only [hcdef] at h; linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + |f 0|) / |c|)
  have hcpos : 0 < |c| := abs_pos.mpr hc0
  rw [div_lt_iff₀ hcpos] at hn
  have hb := hM ((n : ℝ) * a)
  rw [hiter n] at hb
  have h1 : |f 0 + (n : ℝ) * c| ≥ (n : ℝ) * |c| - |f 0| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * c) (-(f 0))
    rw [abs_neg, sub_neg_eq_add, abs_mul, Nat.abs_cast] at this
    rw [add_comm]
    linarith
  linarith

/-! ## Problem 29(b) (changed) -/

/-- **Problem 29(b)** (4th edition): if `f` is integrable on `[0, 1]` and continuous at
`0`, then `lim_{x→0⁺} x ∫ₓ¹ f(t)/t² dt = f(0)`. -/
theorem problem29_b {f : ℝ → ℝ} (hf : Integrable f 0 1) (hc : ContinuousAtPoint f 0) :
    ApproachesAbove (fun x => x * integral (fun t => f t / t ^ 2) x 1) 0 (f 0) := by
  refine _root_.Spivak.Chapter14.problem29_b hf ?_
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨δ, hδ, fun x hx0 hxδ => h x ?_⟩
  rw [sub_zero] at hx0 hxδ ⊢
  rw [abs_of_pos hx0]
  exact hxδ

end Chapter14
end Fourth
end Spivak
