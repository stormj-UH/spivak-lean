/-
# Spivak, *Calculus*, 4th edition, Chapter 24: the new and changed problems

The 4th edition's Chapter 24 (Uniform Convergence and Power Series, pp. 499–525) has the same
text as the 3rd edition; the problem set gains one new problem (**8**) and one new part
(**30(g)**), moves the 3rd edition's Problem 18 to **22**, and changes the hypotheses of
**3(ii)**, **18(b)** and the conclusion of **11(b)**.  See `docs/fourth/chapter24.md` for the
full concordance.  This file covers what is new or changed:

* **Problem 8** (new): the converse of the Weierstrass `M`-test is false — a uniformly
  convergent series of nonnegative bounded functions whose suprema are not summable
  (`problem8`).
* **Problem 18(b)** (changed): the 4th edition asks for `M/(M² - 1) ≤ 1` instead of the
  3rd edition's (incorrect) `M ≥ √2`; this is exactly what the induction needs
  (`p18_geom`, `problem18_b`), and `Chapter24.problem17_b_counterexample` shows `M = √2`
  really fails.
* **Problem 30(g)** (new): every step function, and hence every regulated function, has
  one-sided limits everywhere (`step_right_limit`, `step_left_limit`,
  `regulated_right_limit`, `regulated_left_limit`); `sin(1/x)` on `[0, 1]` is integrable but
  not regulated (`problem30_g_example`).
-/
import SpivakCalculus.Chapter24Audit

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter24

open Set Filter Topology
open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Spivak.Chapter22 Spivak.Chapter23
open Spivak.Chapter24

/-! ## Problem 8 (new): the converse of the Weierstrass `M`-test -/

/-- The set `{1, 2, 3, …}` of positive integers, viewed inside `ℝ`. -/
def p8A : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = (m : ℝ)}

open Classical in
/-- `fₙ` is `1/n` at the point `n` and `0` elsewhere. -/
noncomputable def p8f (n : ℕ) (x : ℝ) : ℝ := if x = (n : ℝ) then 1 / (n : ℝ) else 0

theorem p8f_nonneg (n : ℕ) (x : ℝ) : 0 ≤ p8f n x := by
  unfold p8f; split_ifs
  · positivity
  · exact le_rfl

/-- `sup fₙ = 1/n` on `A` (the supremum is attained at `x = n`). -/
theorem p8_sup {n : ℕ} (hn : 1 ≤ n) : IsLUB (p8f n '' p8A) (1 / (n : ℝ)) := by
  have hmem : (1 : ℝ) / (n : ℝ) ∈ p8f n '' p8A :=
    ⟨(n : ℝ), ⟨n, hn, rfl⟩, by unfold p8f; rw [if_pos rfl]⟩
  refine IsGreatest.isLUB ⟨hmem, ?_⟩
  rintro y ⟨x, -, rfl⟩
  unfold p8f
  split_ifs
  · exact le_rfl
  · positivity

/-- The partial sums of `∑ fₙ` at a point `m` of `A`. -/
theorem p8_psum {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    psum (fun i => p8f i (m : ℝ)) N = if m ≤ N then 1 / (m : ℝ) else 0 := by
  induction N with
  | zero => rw [psum_zero, if_neg (by omega)]
  | succ N ih =>
      rw [psum_succ, ih]
      have key : p8f (N + 1) (m : ℝ) = if m = N + 1 then 1 / ((N : ℝ) + 1) else 0 := by
        unfold p8f
        by_cases h : m = N + 1
        · rw [if_pos (by push_cast [h]; ring), if_pos h]; push_cast; ring
        · rw [if_neg (fun hc => h (by exact_mod_cast hc)), if_neg h]
      rw [key]
      by_cases h : m = N + 1
      · rw [if_pos h, if_neg (by omega), if_pos (by omega), h]; push_cast; ring
      · rw [if_neg h]
        by_cases h2 : m ≤ N
        · rw [if_pos h2, if_pos (by omega)]; ring
        · rw [if_neg h2, if_neg (by omega)]; ring

/-- **Problem 8** (new in the 4th edition).  The converse of the Weierstrass `M`-test fails:
the nonnegative bounded functions `fₙ` on `A = {1, 2, 3, …}` given by `fₙ(n) = 1/n` and
`fₙ(x) = 0` otherwise have `∑ fₙ` uniformly convergent on `A`, with `Mₙ = sup fₙ = 1/n`, yet
`∑ Mₙ` diverges. -/
theorem problem8 :
    (∀ n x, 0 ≤ p8f n x) ∧ (∀ n ≥ 1, IsLUB (p8f n '' p8A) (1 / (n : ℝ))) ∧
      UnifSumsTo p8f (fun x => 1 / x) p8A ∧ ¬ IsSummable (fun n : ℕ => 1 / (n : ℝ)) := by
  refine ⟨p8f_nonneg, fun n hn => p8_sup hn, ?_, harmonic_not_summable⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  rintro x ⟨m, hm, rfl⟩ n hn
  show |1 / (m : ℝ) - psum (fun i => p8f i (m : ℝ)) n| < ε
  rw [p8_psum hm n]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : m ≤ n
  · rw [if_pos h, sub_self, abs_zero]; exact hε
  · rw [if_neg h, sub_zero, abs_of_pos (by positivity)]
    have hNm : (N : ℝ) < (m : ℝ) := by exact_mod_cast (show N < m by omega)
    have h1 : 1 / ε < (m : ℝ) := lt_trans hN hNm
    rw [div_lt_iff₀ hε] at h1
    rw [div_lt_iff₀ hm0]
    linarith

/-! ## Problem 18(b) (changed): the hypothesis on `M` -/

theorem p18_geom {M : ℝ} (hM1 : 1 < M) (hMs : 1 + M ≤ M ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    M * ∑ k ∈ Finset.range n, M ^ (2 * k) ≤ M ^ (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => simp; nlinarith
  | succ n hn ih =>
      rw [Finset.sum_range_succ, mul_add, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      have h1 : 0 ≤ M ^ (2 * n) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hMs h1]

/-- **Problem 18(b)** (4th ed.).  Under the 4th edition's hypothesis `M/(M² - 1) ≤ 1`
(with `M > 1`) — in place of the 3rd edition's `M ≥ √2` — the bound `|bₙx₀ⁿ| ≤ M²ⁿ` holds. -/
theorem problem18_b {a : ℕ → ℝ} (ha0 : a 0 = 1) {x₀ M : ℝ} (hM1 : 1 < M)
    (hMratio : M / (M ^ 2 - 1) ≤ 1) (hM : ∀ n, |a n * x₀ ^ n| ≤ M) :
    ∀ n, |recipC a n * x₀ ^ n| ≤ M ^ (2 * n) := by
  have hden : (0 : ℝ) < M ^ 2 - 1 := by nlinarith
  have hMs : 1 + M ≤ M ^ 2 := by
    rw [div_le_one hden] at hMratio; linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [recipC, ha0]
      · refine (problem17_a ha0 hM n hn).trans ((mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k hk => ih k (Finset.mem_range.mp hk)) (by linarith)).trans ?_)
        exact p18_geom hM1 hMs n hn

/-! ## Problem 30(g) (new): regulated functions have one-sided limits -/

open Chapter13 in
/-- A step function is constant immediately to the right of any point of `[a, b)`. -/
theorem step_const_right {s : ℝ → ℝ} {a b c : ℝ} (hs : Chapter13.IsStep s a b)
    (hca : a ≤ c) (hcb : c < b) : ∃ y > c, ∃ k : ℝ, ∀ z ∈ Ioo c y, s z = k := by
  classical
  obtain ⟨P, hP, hstep⟩ := hs
  set S : Finset ℝ := P.filter (fun z => c < z) with hS
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hP.right, hcb⟩
  have hSne : S.Nonempty := ⟨b, hbS⟩
  set y : ℝ := S.min' hSne with hy
  have hyS : y ∈ S := S.min'_mem hSne
  have hyP : y ∈ P := (Finset.mem_filter.mp hyS).1
  have hcy : c < y := (Finset.mem_filter.mp hyS).2
  have hmin : ∀ z ∈ P, c < z → y ≤ z := fun z hz hcz =>
    S.min'_le z (Finset.mem_filter.mpr ⟨hz, hcz⟩)
  by_cases hcP : c ∈ P
  · have hcons : Chapter13.Consec P c y := ⟨hcP, hyP, hcy, fun z hz => by
      rcases le_or_gt z c with h | h
      · exact Or.inl h
      · exact Or.inr (hmin z hz h)⟩
    obtain ⟨k, hk⟩ := hstep c y hcons
    exact ⟨y, hcy, k, hk⟩
  · set T : Finset ℝ := P.filter (fun z => z ≤ c) with hT
    have haT : a ∈ T := Finset.mem_filter.mpr ⟨hP.left, hca⟩
    have hTne : T.Nonempty := ⟨a, haT⟩
    set x : ℝ := T.max' hTne with hx
    have hxT : x ∈ T := T.max'_mem hTne
    have hxP : x ∈ P := (Finset.mem_filter.mp hxT).1
    have hxc : x ≤ c := (Finset.mem_filter.mp hxT).2
    have hxc' : x < c := lt_of_le_of_ne hxc (fun h => hcP (h ▸ hxP))
    have hmax : ∀ z ∈ P, z ≤ c → z ≤ x := fun z hz hzc =>
      T.le_max' z (Finset.mem_filter.mpr ⟨hz, hzc⟩)
    have hcons : Chapter13.Consec P x y := ⟨hxP, hyP, lt_trans hxc' hcy, fun z hz => by
      rcases le_or_gt z c with h | h
      · exact Or.inl (hmax z hz h)
      · exact Or.inr (hmin z hz h)⟩
    obtain ⟨k, hk⟩ := hstep x y hcons
    exact ⟨y, hcy, k, fun z hz => hk z ⟨lt_trans hxc' hz.1, hz.2⟩⟩

open Chapter13 in
/-- A step function is constant immediately to the left of any point of `(a, b]`. -/
theorem step_const_left {s : ℝ → ℝ} {a b c : ℝ} (hs : Chapter13.IsStep s a b)
    (hca : a < c) (hcb : c ≤ b) : ∃ x < c, ∃ k : ℝ, ∀ z ∈ Ioo x c, s z = k := by
  classical
  obtain ⟨P, hP, hstep⟩ := hs
  set T : Finset ℝ := P.filter (fun z => z < c) with hT
  have haT : a ∈ T := Finset.mem_filter.mpr ⟨hP.left, hca⟩
  have hTne : T.Nonempty := ⟨a, haT⟩
  set x : ℝ := T.max' hTne with hx
  have hxT : x ∈ T := T.max'_mem hTne
  have hxP : x ∈ P := (Finset.mem_filter.mp hxT).1
  have hxc : x < c := (Finset.mem_filter.mp hxT).2
  have hmax : ∀ z ∈ P, z < c → z ≤ x := fun z hz hzc =>
    T.le_max' z (Finset.mem_filter.mpr ⟨hz, hzc⟩)
  by_cases hcP : c ∈ P
  · have hcons : Chapter13.Consec P x c := ⟨hxP, hcP, hxc, fun z hz => by
      rcases lt_or_ge z c with h | h
      · exact Or.inl (hmax z hz h)
      · exact Or.inr h⟩
    obtain ⟨k, hk⟩ := hstep x c hcons
    exact ⟨x, hxc, k, hk⟩
  · set S : Finset ℝ := P.filter (fun z => c ≤ z) with hS
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hP.right, hcb⟩
    have hSne : S.Nonempty := ⟨b, hbS⟩
    set y : ℝ := S.min' hSne with hy
    have hyS : y ∈ S := S.min'_mem hSne
    have hyP : y ∈ P := (Finset.mem_filter.mp hyS).1
    have hcy : c ≤ y := (Finset.mem_filter.mp hyS).2
    have hcy' : c < y := lt_of_le_of_ne hcy (fun h => hcP (h ▸ hyP))
    have hmin : ∀ z ∈ P, c ≤ z → y ≤ z := fun z hz hcz =>
      S.min'_le z (Finset.mem_filter.mpr ⟨hz, hcz⟩)
    have hcons : Chapter13.Consec P x y := ⟨hxP, hyP, lt_trans hxc hcy', fun z hz => by
      rcases lt_or_ge z c with h | h
      · exact Or.inl (hmax z hz h)
      · exact Or.inr (hmin z hz h)⟩
    obtain ⟨k, hk⟩ := hstep x y hcons
    exact ⟨x, hxc, k, fun z hz => hk z ⟨hz.1, lt_trans hz.2 hcy'⟩⟩

/-- **Problem 30(g)**, first half: a step function has a right-hand limit at every
point of `[a, b)`. -/
theorem step_right_limit {s : ℝ → ℝ} {a b c : ℝ} (hs : Chapter13.IsStep s a b)
    (hca : a ≤ c) (hcb : c < b) : ∃ L, ApproachesAbove s c L := by
  obtain ⟨y, hy, k, hk⟩ := step_const_right hs hca hcb
  refine ⟨k, fun ε hε => ⟨y - c, by linarith, fun z h1 h2 => ?_⟩⟩
  rw [hk z ⟨by linarith, by linarith⟩, sub_self, abs_zero]
  exact hε

/-- **Problem 30(g)**, first half: a step function has a left-hand limit at every
point of `(a, b]`. -/
theorem step_left_limit {s : ℝ → ℝ} {a b c : ℝ} (hs : Chapter13.IsStep s a b)
    (hca : a < c) (hcb : c ≤ b) : ∃ L, ApproachesBelow s c L := by
  obtain ⟨x, hx, k, hk⟩ := step_const_left hs hca hcb
  refine ⟨k, fun ε hε => ⟨c - x, by linarith, fun z h1 h2 => ?_⟩⟩
  rw [hk z ⟨by linarith, by linarith⟩, sub_self, abs_zero]
  exact hε

/-- **Problem 30(g)**, second half: a regulated function has a right-hand limit at every
point of `[a, b)`. -/
theorem regulated_right_limit {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : Chapter24.IsRegulated f a b) (hca : a ≤ c) (hcb : c < b) :
    ∃ L, ApproachesAbove f c L := by
  classical
  obtain ⟨s, hstep, hunif⟩ := hf
  choose y hy k hk using fun n => step_const_right (hstep n) hca hcb
  -- `k n` is the right-hand limit of `s n` at `c`
  have hcauchy : IsCauchy k := by
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 4) (by linarith)
    refine ⟨N, fun m n hm hn => ?_⟩
    set z : ℝ := c + min (min (y m - c) (y n - c)) (b - c) / 2 with hz
    have hz1 : c < z := by
      have h1 : 0 < min (min (y m - c) (y n - c)) (b - c) :=
        lt_min (lt_min (by linarith [hy m]) (by linarith [hy n])) (by linarith)
      rw [hz]; linarith
    have hzm : z < y m := by
      have := min_le_left (min (y m - c) (y n - c)) (b - c)
      have h2 := min_le_left (y m - c) (y n - c)
      rw [hz]; linarith
    have hzn : z < y n := by
      have := min_le_left (min (y m - c) (y n - c)) (b - c)
      have h2 := min_le_right (y m - c) (y n - c)
      rw [hz]; linarith
    have hzb : z < b := by
      have := min_le_right (min (y m - c) (y n - c)) (b - c)
      rw [hz]; linarith
    have hzmem : z ∈ Icc a b := ⟨by linarith, by linarith⟩
    have e1 : s m z = k m := hk m z ⟨hz1, hzm⟩
    have e2 : s n z = k n := hk n z ⟨hz1, hzn⟩
    have h1 := hN z hzmem m hm
    have h2 := hN z hzmem n hn
    rw [e1] at h1
    rw [e2] at h2
    calc |k n - k m| = |(f z - k m) - (f z - k n)| := by ring_nf
      _ ≤ |f z - k m| + |f z - k n| := abs_sub _ _
      _ < ε := by linarith
  obtain ⟨L, hL⟩ := (Chapter22.theorem3 k).mpr hcauchy
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hunif (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hL (ε / 3) (by linarith)
  set n := max N₁ N₂ + 1 with hn
  have hn1 : N₁ < n := by omega
  have hn2 : N₂ < n := by omega
  refine ⟨min (y n - c) (b - c), lt_min (by linarith [hy n]) (by linarith), fun z h1 h2 => ?_⟩
  have hzy : z < y n := by have := min_le_left (y n - c) (b - c); linarith
  have hzb : z < b := by have := min_le_right (y n - c) (b - c); linarith
  have hzmem : z ∈ Icc a b := ⟨by linarith, by linarith⟩
  have e1 : s n z = k n := hk n z ⟨by linarith, hzy⟩
  have h3 := hN₁ z hzmem n hn1
  rw [e1] at h3
  have h4 := hN₂ n hn2
  calc |f z - L| = |(f z - k n) + (k n - L)| := by ring_nf
    _ ≤ |f z - k n| + |k n - L| := abs_add_le _ _
    _ < ε := by linarith

/-- **Problem 30(g)**, second half: a regulated function has a left-hand limit at every
point of `(a, b]`. -/
theorem regulated_left_limit {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : Chapter24.IsRegulated f a b) (hca : a < c) (hcb : c ≤ b) :
    ∃ L, ApproachesBelow f c L := by
  classical
  obtain ⟨s, hstep, hunif⟩ := hf
  choose x hx k hk using fun n => step_const_left (hstep n) hca hcb
  have hcauchy : IsCauchy k := by
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 4) (by linarith)
    refine ⟨N, fun m n hm hn => ?_⟩
    set z : ℝ := c - min (min (c - x m) (c - x n)) (c - a) / 2 with hz
    have hz1 : z < c := by
      have h1 : 0 < min (min (c - x m) (c - x n)) (c - a) :=
        lt_min (lt_min (by linarith [hx m]) (by linarith [hx n])) (by linarith)
      rw [hz]; linarith
    have hzm : x m < z := by
      have := min_le_left (min (c - x m) (c - x n)) (c - a)
      have h2 := min_le_left (c - x m) (c - x n)
      rw [hz]; linarith
    have hzn : x n < z := by
      have := min_le_left (min (c - x m) (c - x n)) (c - a)
      have h2 := min_le_right (c - x m) (c - x n)
      rw [hz]; linarith
    have hza : a < z := by
      have := min_le_right (min (c - x m) (c - x n)) (c - a)
      rw [hz]; linarith
    have hzmem : z ∈ Icc a b := ⟨by linarith, by linarith⟩
    have e1 : s m z = k m := hk m z ⟨hzm, hz1⟩
    have e2 : s n z = k n := hk n z ⟨hzn, hz1⟩
    have h1 := hN z hzmem m hm
    have h2 := hN z hzmem n hn
    rw [e1] at h1
    rw [e2] at h2
    calc |k n - k m| = |(f z - k m) - (f z - k n)| := by ring_nf
      _ ≤ |f z - k m| + |f z - k n| := abs_sub _ _
      _ < ε := by linarith
  obtain ⟨L, hL⟩ := (Chapter22.theorem3 k).mpr hcauchy
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hunif (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hL (ε / 3) (by linarith)
  set n := max N₁ N₂ + 1 with hn
  have hn1 : N₁ < n := by omega
  have hn2 : N₂ < n := by omega
  refine ⟨min (c - x n) (c - a), lt_min (by linarith [hx n]) (by linarith), fun z h1 h2 => ?_⟩
  have hzx : x n < z := by have := min_le_left (c - x n) (c - a); linarith
  have hza : a < z := by have := min_le_right (c - x n) (c - a); linarith
  have hzmem : z ∈ Icc a b := ⟨by linarith, by linarith⟩
  have e1 : s n z = k n := hk n z ⟨hzx, by linarith⟩
  have h3 := hN₁ z hzmem n hn1
  rw [e1] at h3
  have h4 := hN₂ n hn2
  calc |f z - L| = |(f z - k n) + (k n - L)| := by ring_nf
    _ ≤ |f z - k n| + |k n - L| := abs_add_le _ _
    _ < ε := by linarith

/-! ### An integrable function that is not regulated -/

/-- `f(x) = sin(1/x)` (with `f(0) = 0`, Lean's convention for `1/0`). -/
noncomputable def sinInv (x : ℝ) : ℝ := Real.sin (1 / x)

theorem sinInv_bdd (a b : ℝ) : Chapter13.BddOn sinInv a b :=
  ⟨1, fun x _ => by simpa [sinInv] using Real.abs_sin_le_one _⟩

theorem sinInv_cont {x : ℝ} (hx : x ≠ 0) : ContinuousAtPoint sinInv x :=
  Bridge.of_continuousAt
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx))

theorem sinInv_contOn {δ : ℝ} (hδ : 0 < δ) (b : ℝ) : Chapter07.ContinuousOnIcc sinInv δ b :=
  fun x hx => sinInv_cont (by intro h; rw [h] at hx; linarith [hx.1])

open Chapter13 in
theorem sinInv_gap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sInf (upperSums sinInv 0 1) - sSup (lowerSums sinInv 0 1) ≤ 2 * δ := by
  classical
  set s₁ : ℝ → ℝ := fun x => if x < δ then (-1 : ℝ) else sinInv x with hs1
  set s₂ : ℝ → ℝ := fun x => if x < δ then (1 : ℝ) else sinInv x with hs2
  have hbdd1 : ∀ a b : ℝ, BddOn s₁ a b := fun a b =>
    ⟨1, fun x _ => by
      simp only [hs1]; split_ifs
      · norm_num
      · simpa [sinInv] using Real.abs_sin_le_one _⟩
  have hbdd2 : ∀ a b : ℝ, BddOn s₂ a b := fun a b =>
    ⟨1, fun x _ => by
      simp only [hs2]; split_ifs
      · norm_num
      · simpa [sinInv] using Real.abs_sin_le_one _⟩
  have hf1 : Integrable sinInv δ 1 := theorem3 hδ1 (sinInv_contOn hδ0 1)
  -- the two comparison functions are integrable on `[0, 1]`
  have hA2 := integral_congr_Ioo hδ0 (integral_const hδ0 (1 : ℝ)).1 (hbdd2 0 δ)
    (fun z hz => by simp only [hs2]; rw [if_pos hz.2])
  have hA1 := integral_congr_Ioo hδ0 (integral_const hδ0 (-1 : ℝ)).1 (hbdd1 0 δ)
    (fun z hz => by simp only [hs1]; rw [if_pos hz.2])
  have hB2 := integral_congr_Ioo hδ1 hf1 (hbdd2 δ 1)
    (fun z hz => by simp only [hs2]; rw [if_neg (by linarith [hz.1])])
  have hB1 := integral_congr_Ioo hδ1 hf1 (hbdd1 δ 1)
    (fun z hz => by simp only [hs1]; rw [if_neg (by linarith [hz.1])])
  obtain ⟨hI2, hv2⟩ := split_at hδ0 hδ1 hA2.1 hB2.1
  obtain ⟨hI1, hv1⟩ := split_at hδ0 hδ1 hA1.1 hB1.1
  have he2 : integral s₂ 0 1 = δ + integral sinInv δ 1 := by
    rw [hv2, hA2.2, hB2.2, (integral_const hδ0 (1 : ℝ)).2]; ring
  have he1 : integral s₁ 0 1 = -δ + integral sinInv δ 1 := by
    rw [hv1, hA1.2, hB1.2, (integral_const hδ0 (-1 : ℝ)).2]; ring
  obtain ⟨hlow, -, hhigh⟩ := sandwich (a := (0 : ℝ)) (b := (1 : ℝ))
    (by norm_num) hI1 hI2 (sinInv_bdd 0 1)
    (fun x _ => by
      simp only [hs1]; split_ifs
      · simpa [sinInv] using Real.neg_one_le_sin (1 / x)
      · exact le_rfl)
    (fun x _ => by
      simp only [hs2]; split_ifs
      · simpa [sinInv] using Real.sin_le_one (1 / x)
      · exact le_rfl)
  rw [he1] at hlow
  rw [he2] at hhigh
  linarith

open Chapter13 in
/-- `sin(1/x)` is integrable on `[0, 1]`. -/
theorem sinInv_integrable : Integrable sinInv 0 1 := by
  refine ⟨sinInv_bdd 0 1, le_antisymm (sSup_le_sInf (sinInv_bdd 0 1) (by norm_num)) ?_⟩
  by_contra hcon
  push_neg at hcon
  set ε : ℝ := sInf (upperSums sinInv 0 1) - sSup (lowerSums sinInv 0 1) with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hgap := sinInv_gap (δ := min (1 / 2) (ε / 8))
    (lt_min (by norm_num) (by linarith)) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have h1 : min (1 / 2 : ℝ) (ε / 8) ≤ ε / 8 := min_le_right _ _
  rw [← hε] at hgap
  linarith

/-- `sin(1/x)` has no right-hand limit at `0`. -/
theorem sinInv_no_right_limit : ¬ ∃ L, ApproachesAbove sinInv 0 L := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hd⟩ := hL (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsmall : ∀ t : ℝ, Real.pi / 2 ≤ t → 1 / (t + (n : ℝ) * (2 * Real.pi)) < δ := by
    intro t ht
    have hd0 : (0 : ℝ) < t + (n : ℝ) * (2 * Real.pi) := by nlinarith
    rw [div_lt_iff₀ hd0]
    have h1 : 1 / δ < (n : ℝ) := hn
    rw [div_lt_iff₀ hδ] at h1
    nlinarith [Real.pi_gt_three]
  -- a point where `sin(1/x) = 1`
  have hz1 : Real.sin (1 / (1 / (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)))) = 1 := by
    rw [one_div_one_div, (Real.sin_periodic.nat_mul n) (Real.pi / 2), Real.sin_pi_div_two]
  -- a point where `sin(1/x) = -1`
  have hz2 : Real.sin (1 / (1 / (Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi)))) = -1 := by
    rw [one_div_one_div, (Real.sin_periodic.nat_mul n) (Real.pi / 2 + Real.pi),
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hp1 : (0 : ℝ) < 1 / (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) := by positivity
  have hp2 : (0 : ℝ) < 1 / (Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi)) := by positivity
  have h1 := hd (1 / (Real.pi / 2 + (n : ℝ) * (2 * Real.pi))) (by linarith)
    (by have := hsmall (Real.pi / 2) le_rfl; linarith)
  have h2 := hd (1 / (Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi))) (by linarith)
    (by have := hsmall (Real.pi / 2 + Real.pi) (by linarith); linarith)
  rw [show sinInv (1 / (Real.pi / 2 + (n : ℝ) * (2 * Real.pi))) = 1 from hz1] at h1
  rw [show sinInv (1 / (Real.pi / 2 + Real.pi + (n : ℝ) * (2 * Real.pi))) = -1 from hz2] at h2
  rw [abs_lt] at h1 h2
  linarith [h1.2, h2.1]

/-- **Problem 30(g)** (new in the 4th edition): `sin(1/x)` is integrable on `[0, 1]` but is not
regulated, since it has no right-hand limit at `0`. -/
theorem problem30_g_example :
    Chapter13.Integrable sinInv 0 1 ∧ ¬ Chapter24.IsRegulated sinInv 0 1 :=
  ⟨sinInv_integrable, fun hreg =>
    sinInv_no_right_limit (regulated_right_limit (by norm_num) hreg le_rfl (by norm_num))⟩

end Chapter24
end Fourth
end Spivak
