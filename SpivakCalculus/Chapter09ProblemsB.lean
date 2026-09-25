/-
# Spivak, *Calculus*, Chapter 9: Problem 30 (Leibniz notation)

Problem 30 asks for readings of ten specimens of Leibnizian notation, each a
restatement of a fact from an earlier problem.  Each reading is stated here with
Spivak's `HasDerivAtPoint` and proved (mostly by appeal to that earlier problem):

* (i)   `dxⁿ/dx = n xⁿ⁻¹`                                  (Problem 4)
* (ii)  `dz/dy = −1/y²` if `z = 1/y`                      (Problem 1)
* (iii) `d[f(x) + c]/dx = df(x)/dx`                        (Problem 6(a))
* (iv)  `d[c f(x)]/dx = c · df(x)/dx`                      (Problem 6(b))
* (v)   `dz/dx = dy/dx` if `z = y + c`                     (Problem 6(a))
* (vi)  `dx³/dx |_{x = a²} = 3a⁴`                          (Problem 7)
* (vii) `df(x + a)/dx |_{x = b} = df(x)/dx |_{x = b + a}`  (Problem 8(a))
* (viii) `df(cx)/dx |_{x = b} = c · df(x)/dx |_{x = cb}`   (Problem 8(b))
* (ix)  `df(cx)/dx = c · df(y)/dy |_{y = cx}`              (Problem 8(b))
* (x)   `dᵏxⁿ/dxᵏ = k! C(n,k) xⁿ⁻ᵏ`                        (Problem 27)
-/
import SpivakCalculus.Chapter09Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter09

open Chapter05 Chapter06 Chapter10 Real

/-- Problem 30(i): `dxⁿ/dx = n xⁿ⁻¹`. -/
theorem problem30_i (n : ℕ) (x : ℝ) :
    HasDerivAtPoint (fun x => x ^ n) x (n * x ^ (n - 1)) :=
  problem4 n x

/-- Problem 30(ii): if `z = 1/y` then `dz/dy = −1/y²` (for `y ≠ 0`). -/
theorem problem30_ii {y : ℝ} (hy : y ≠ 0) :
    HasDerivAtPoint (fun y => 1 / y) y (-1 / y ^ 2) :=
  problem1_a hy

/-- Problem 30(iii): `d[f(x) + c]/dx = df(x)/dx`. -/
theorem problem30_iii {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAtPoint f x d) :
    HasDerivAtPoint (fun x => f x + c) x d :=
  problem6_a c hf

/-- Problem 30(iv): `d[c f(x)]/dx = c · df(x)/dx`. -/
theorem problem30_iv {f : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hf : HasDerivAtPoint f x d) :
    HasDerivAtPoint (fun x => c * f x) x (c * d) :=
  problem6_b c hf

/-- Problem 30(v): if `z = y + c` (as functions of `x`), then `dz/dx = dy/dx`. -/
theorem problem30_v {y z : ℝ → ℝ} {x d : ℝ} (c : ℝ) (hz : ∀ x, z x = y x + c)
    (hy : HasDerivAtPoint y x d) : HasDerivAtPoint z x d := by
  have he : z = fun x => y x + c := funext hz
  rw [he]
  exact problem6_a c hy

/-- Problem 30(vi): the derivative of `x ↦ x³` at the point `a²` is `3a⁴`
(`dx³/dx |_{x = a²} = 3a⁴`). -/
theorem problem30_vi (a : ℝ) : HasDerivAtPoint (fun x => x ^ 3) (a ^ 2) (3 * a ^ 4) :=
  (problem7 a).2.2.2.1

/-- Problem 30(vii): `df(x + a)/dx |_{x = b} = df(x)/dx |_{x = b + a}`. -/
theorem problem30_vii {f : ℝ → ℝ} {a b d : ℝ} (hf : HasDerivAtPoint f (b + a) d) :
    HasDerivAtPoint (fun x => f (x + a)) b d :=
  problem8_a a hf

/-- Problem 30(viii): `df(cx)/dx |_{x = b} = c · df(x)/dx |_{x = cb}`. -/
theorem problem30_viii {f : ℝ → ℝ} {b c d : ℝ} (hf : HasDerivAtPoint f (c * b) d) :
    HasDerivAtPoint (fun x => f (c * x)) b (c * d) :=
  problem8_b c hf

/-- Problem 30(ix): `df(cx)/dx = c · df(y)/dy |_{y = cx}`, at every `x` where `f'`
exists at `cx`. -/
theorem problem30_ix {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ y, HasDerivAtPoint f y (f' y)) (x : ℝ) :
    HasDerivAtPoint (fun x => f (c * x)) x (c * f' (c * x)) :=
  problem8_b c (hf (c * x))

/-- Problem 30(x): `dᵏxⁿ/dxᵏ = k! C(n,k) xⁿ⁻ᵏ`.  The functions
`Sₖ(x) = k! C(n,k) xⁿ⁻ᵏ` start with `S₀(x) = xⁿ` and each is the derivative of the
previous one, so `Sₖ` is the `k`-th derivative of `xⁿ`. -/
theorem problem30_x (n : ℕ) :
    (∀ x : ℝ, ((Nat.factorial 0 * n.choose 0 : ℕ) : ℝ) * x ^ (n - 0) = x ^ n) ∧
      ∀ (k : ℕ) (x : ℝ),
        HasDerivAtPoint (fun x => ((k.factorial * n.choose k : ℕ) : ℝ) * x ^ (n - k)) x
          (((k + 1).factorial * n.choose (k + 1) : ℕ) * x ^ (n - (k + 1))) := by
  refine ⟨fun x => by simp, fun k x => ?_⟩
  have h := (problem27 n).2 k x
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  exact h

end Chapter09
end Spivak
