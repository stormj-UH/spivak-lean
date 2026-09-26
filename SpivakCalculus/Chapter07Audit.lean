/-
# Spivak, *Calculus*, Chapter 7: audit against the printed book

Additions found necessary when the Chapter 7 formalization (`Chapter07.lean`,
`Chapter07Problems.lean`, `Chapter07ProblemsB.lean`) was checked problem by
problem against the page images of the book (pp. 120–130):

* **Theorems 1–7 with Spivak's hypothesis.**  The book's "continuous on `[a, b]`"
  (p. 116) only asks for one-sided continuity at `a` and `b`
  (`Chapter06.ContinuousOnIccS`); `Chapter07.ContinuousOnIcc` asks for two-sided
  continuity there, so `theorem1`–`theorem7` as formalized assumed more than the
  book.  Using the extension `Chapter06.continuousOnIcc_of_S` (Problem 6-13(a)),
  each theorem is re-proved here under Spivak's hypothesis (`theorem1_S`, …,
  `theorem7_S`), and likewise the problems whose hypothesis is "continuous on
  `[a, b]`" (5, 10, 11, 12, 14, 18(a), 18(e), 19(a)).
* 1(xi): the function is `sin²(cos x + √(a + a²))` — the radical had been lost;
  fixed in place in `Chapter07Problems.problem1_xi`.
* 18(d): "in cases (a) and (c)" — the case (a) of a graph over `[a, b]`
  (`problem18_d_Icc`); `problem18_d` treats case (c).
-/
import SpivakCalculus.Chapter06Audit
import SpivakCalculus.Chapter07ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter07

open Chapter05 Chapter06 Set Real

/-! ## Theorems 1–7 under Spivak's definition of continuity on `[a, b]` -/

/-- **Theorem 1** (p. 120): if `f` is continuous on `[a, b]` (Spivak's sense) and
`f(a) < 0 < f(b)`, then `f(x) = 0` for some `x` in `[a, b]` (in fact in `(a, b)`). -/
theorem theorem1_S {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOnIccS f a b)
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab.le hf
  have ea := hgf a ⟨le_rfl, hab.le⟩
  have eb := hgf b ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, hx0⟩ := Chapter07.theorem1 hab hg (by rwa [ea]) (by rwa [eb])
  exact ⟨x, hx, by rw [← hgf x ⟨hx.1.le, hx.2.le⟩]; exact hx0⟩

/-- **Theorem 2** (p. 120): a function continuous on `[a, b]` is bounded above there. -/
theorem theorem2_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ N, ∀ x ∈ Icc a b, f x ≤ N := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨N, hN⟩ := Chapter07.theorem2 hab hg
  exact ⟨N, fun x hx => by rw [← hgf x hx]; exact hN x hx⟩

/-- **Theorem 3** (p. 120): a function continuous on `[a, b]` takes a maximum there. -/
theorem theorem3_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ y ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f y := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨y, hy, h⟩ := Chapter07.theorem3 hab hg
  exact ⟨y, hy, fun x hx => by rw [← hgf x hx, ← hgf y hy]; exact h x hx⟩

/-- **Theorem 4** (p. 121): if `f(a) < c < f(b)`, then `f(x) = c` for some `x`. -/
theorem theorem4_S {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hf : ContinuousOnIccS f a b)
    (h : f a < c ∧ c < f b) : ∃ x ∈ Ioo a b, f x = c := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab.le hf
  have ea := hgf a ⟨le_rfl, hab.le⟩
  have eb := hgf b ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, hx0⟩ := Chapter07.theorem4 hab hg (by rw [ea, eb]; exact h)
  exact ⟨x, hx, by rw [← hgf x ⟨hx.1.le, hx.2.le⟩]; exact hx0⟩

/-- **Theorem 5** (p. 122): if `f(a) > c > f(b)`, then `f(x) = c` for some `x`. -/
theorem theorem5_S {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hf : ContinuousOnIccS f a b)
    (h : f b < c ∧ c < f a) : ∃ x ∈ Ioo a b, f x = c := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab.le hf
  have ea := hgf a ⟨le_rfl, hab.le⟩
  have eb := hgf b ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, hx0⟩ := Chapter07.theorem5 hab hg (by rw [ea, eb]; exact h)
  exact ⟨x, hx, by rw [← hgf x ⟨hx.1.le, hx.2.le⟩]; exact hx0⟩

/-- **Theorem 6** (p. 122): a function continuous on `[a, b]` is bounded below there. -/
theorem theorem6_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ N, ∀ x ∈ Icc a b, N ≤ f x := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨N, hN⟩ := Chapter07.theorem6 hab hg
  exact ⟨N, fun x hx => by rw [← hgf x hx]; exact hN x hx⟩

/-- **Theorem 7** (p. 122): a function continuous on `[a, b]` takes a minimum there. -/
theorem theorem7_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ y ∈ Icc a b, ∀ x ∈ Icc a b, f y ≤ f x := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨y, hy, h⟩ := Chapter07.theorem7 hab hg
  exact ⟨y, hy, fun x hx => by rw [← hgf x hx, ← hgf y hy]; exact h x hx⟩

/-! ## Problems with the hypothesis "continuous on `[a, b]`", in Spivak's sense -/

/-- Problem 5: a function continuous on `[a, b]` with only rational values is
constant. -/
theorem problem5_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b)
    (hrat : ∀ x ∈ Icc a b, ∃ q : ℚ, f x = (q : ℝ)) : ∀ x ∈ Icc a b, f x = f a := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  have h := Chapter07.problem5 hg (fun x hx => by rw [hgf x hx]; exact hrat x hx)
  intro x hx
  rw [← hgf x hx, ← hgf a ⟨le_rfl, hab⟩]; exact h x hx

/-- Problem 10: if `f(a) < g(a)` and `f(b) > g(b)`, then `f(x) = g(x)` for some `x`. -/
theorem problem10_S {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOnIccS f a b)
    (hg : ContinuousOnIccS g a b) (h1 : f a < g a) (h2 : g b < f b) :
    ∃ x ∈ Icc a b, f x = g x := by
  obtain ⟨F, hF, hFf⟩ := continuousOnIcc_of_S hab.le hf
  obtain ⟨G, hG, hGg⟩ := continuousOnIcc_of_S hab.le hg
  have ma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have mb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, hxe⟩ := Chapter07.problem10 hab hF hG (by rw [hFf a ma, hGg a ma]; exact h1)
    (by rw [hFf b mb, hGg b mb]; exact h2)
  exact ⟨x, hx, by rw [← hFf x hx, ← hGg x hx]; exact hxe⟩

/-- Problem 11: a function continuous on `[0, 1]` with values in `[0, 1]` has a
fixed point. -/
theorem problem11_S {f : ℝ → ℝ} (hf : ContinuousOnIccS f 0 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (0:ℝ) 1, f x = x := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S zero_le_one hf
  obtain ⟨x, hx, hxe⟩ := Chapter07.problem11 hg (fun x hx => by rw [hgf x hx]; exact hmaps x hx)
  exact ⟨x, hx, by rw [← hgf x hx]; exact hxe⟩

/-- Problem 12(b): if moreover `g` is continuous on `[0, 1]` with `g(0) = 0,
g(1) = 1` or `g(0) = 1, g(1) = 0`, then `f(x) = g(x)` for some `x`. -/
theorem problem12_b_S {f g : ℝ → ℝ} (hf : ContinuousOnIccS f 0 1) (hg : ContinuousOnIccS g 0 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1)
    (hends : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0)) : ∃ x ∈ Icc (0:ℝ) 1, f x = g x := by
  obtain ⟨F, hF, hFf⟩ := continuousOnIcc_of_S zero_le_one hf
  obtain ⟨G, hG, hGg⟩ := continuousOnIcc_of_S zero_le_one hg
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨x, hx, hxe⟩ := Chapter07.problem12_b hF hG
    (fun x hx => by rw [hFf x hx]; exact hmaps x hx) (by rw [hGg 0 m0, hGg 1 m1]; exact hends)
  exact ⟨x, hx, by rw [← hFf x hx, ← hGg x hx]; exact hxe⟩

/-- Problem 12(a): `f` also meets the other diagonal `y = 1 − x`. -/
theorem problem12_a_S {f : ℝ → ℝ} (hf : ContinuousOnIccS f 0 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1) : ∃ x ∈ Icc (0:ℝ) 1, f x = 1 - x :=
  problem12_b_S (g := fun x => 1 - x) hf
    (continuousOnIccS_of zero_le_one (contOn_of_cont (by fun_prop) 0 1)) hmaps
    (Or.inr ⟨by norm_num, by norm_num⟩)

/-- Problem 14: `‖f‖`, the maximum of `|f|` on `[0, 1]`, exists for `f` continuous
on `[0, 1]`. -/
theorem maxNorm_exists_S {f : ℝ → ℝ} (hf : ContinuousOnIccS f 0 1) : ∃ M, IsMaxNorm f M := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S zero_le_one hf
  obtain ⟨M, ⟨x, hx, hxM⟩, hM⟩ := maxNorm_exists hg
  exact ⟨M, ⟨x, hx, by rw [← hgf x hx]; exact hxM⟩, fun y hy => by rw [← hgf y hy]; exact hM y hy⟩

/-- Problem 18(a): for `f` continuous on `[a, b]`, some point of the graph is
closest to `(x, 0)`. -/
theorem problem18_a_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) (x : ℝ) :
    ∃ y ∈ Icc a b, ∀ z ∈ Icc a b, (y - x) ^ 2 + f y ^ 2 ≤ (z - x) ^ 2 + f z ^ 2 := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨y, hy, h⟩ := problem18_a hab hg x
  exact ⟨y, hy, fun z hz => by rw [← hgf y hy, ← hgf z hz]; exact h z hz⟩

/-- Problem 18(d), case (a): if `g(x)` is the minimum distance from `(x, 0)` to the
graph of `f` over `[a, b]`, then `g(y) ≤ g(x) + |x − y|`, so `g` is continuous. -/
theorem problem18_d_Icc {f g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x, (∃ z ∈ Icc a b, g x = √((z - x) ^ 2 + f z ^ 2)) ∧
      ∀ z ∈ Icc a b, g x ≤ √((z - x) ^ 2 + f z ^ 2))
    (x y : ℝ) : g y ≤ g x + |x - y| ∧ ContinuousAtPoint g x := by
  have key : ∀ x y, g y ≤ g x + |x - y| := by
    intro x y
    obtain ⟨z, hzm, hz⟩ := (hg x).1
    refine le_trans ((hg y).2 z hzm) ?_
    rw [hz]
    rw [Real.sqrt_le_left (by positivity)]
    have hs := Real.sq_sqrt (show 0 ≤ (z - x) ^ 2 + f z ^ 2 by positivity)
    have hs0 := Real.sqrt_nonneg ((z - x) ^ 2 + f z ^ 2)
    have hzx : |z - x| ≤ √((z - x) ^ 2 + f z ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (f z)])
    have h2 : (z - y) = (z - x) + (x - y) := by ring
    rw [h2, add_sq, add_sq]
    nlinarith [abs_mul_abs_self (x - y), abs_nonneg (x - y), le_abs_self (z - x), neg_abs_le (z - x),
      mul_le_mul_of_nonneg_left hzx (abs_nonneg (x - y)), abs_mul (z - x) (x - y),
      le_abs_self ((z - x) * (x - y)), sq_abs (x - y)]
  refine ⟨key x y, fun ε hε => ⟨ε, hε, fun z hz => ?_⟩⟩
  have h1 := key x z
  have h2 := key z x
  rw [abs_sub_comm] at h1
  rw [abs_lt]; constructor <;> linarith [abs_sub_comm z x]

/-- Problem 18(e): there are `x₀, x₁ ∈ [a, b]` with `(x₀, 0)` and `(x₁, f(x₁))`
closest among all such pairs. -/
theorem problem18_e_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b) :
    ∃ x₀ ∈ Icc a b, ∃ x₁ ∈ Icc a b, ∀ y₀ ∈ Icc a b, ∀ y₁ ∈ Icc a b,
      (x₁ - x₀) ^ 2 + f x₁ ^ 2 ≤ (y₁ - y₀) ^ 2 + f y₁ ^ 2 := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S hab hf
  obtain ⟨x₀, h₀, x₁, h₁, h⟩ := problem18_e hab hg
  exact ⟨x₀, h₀, x₁, h₁, fun y₀ hy₀ y₁ hy₁ => by
    rw [← hgf x₁ h₁, ← hgf y₁ hy₁]; exact h y₀ hy₀ y₁ hy₁⟩

/-- Problem 19(a): if `f` is continuous on `[0, 1]` and `f(0) = f(1)`, then
`f(x) = f(x + 1/n)` for some `x`. -/
theorem problem19_a_S {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (hf : ContinuousOnIccS f 0 1)
    (hends : f 0 = f 1) : ∃ x ∈ Icc (0:ℝ) (1 - 1 / n), f x = f (x + 1 / n) := by
  obtain ⟨g, hg, hgf⟩ := continuousOnIcc_of_S zero_le_one hf
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨x, hx, hxe⟩ := problem19_a hn hg (by rw [hgf 0 m0, hgf 1 m1]; exact hends)
  have hn' : (0:ℝ) < 1 / n := one_div_pos.mpr (by exact_mod_cast hn)
  refine ⟨x, hx, ?_⟩
  rw [← hgf x ⟨hx.1, by linarith [hx.2]⟩, ← hgf (x + 1 / n) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  exact hxe

end Chapter07
end Spivak
