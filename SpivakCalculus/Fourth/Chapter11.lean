/-
# Spivak, *Calculus*, 4th edition, Chapter 11: the new and changed problems

The 4th edition reorders and enlarges the Chapter 11 problem set (see
`docs/fourth/chapter11.md` for the full concordance).  This file covers everything that
is new or changed:

* **Problem 6** (new): `f` increasing on `(a, b)` and continuous at `a` and `b` is
  increasing on `[a, b]` (`problem6`).
* **Problem 19** (new): (a) of the two triangles `AOB`, `BOC` cut off by a radius `OB`
  inside the angle `∠AOC = α`, the total area is largest when `OB` bisects the angle
  (`problem19_a`); (b) among all `n`-gons inscribed in a circle the regular one has the
  largest area (`problem19_b`).
* **Problem 26** (new): if a polynomial `f` of degree `n` satisfies `f ≥ 0`, then
  `f + f' + ⋯ + f⁽ⁿ⁾ ≥ 0` (`problem26`, with `sumDerivs` and `problem26_deriv`).
* **Problem 30(c)** (new): `f(a) = g(a)`, `f' ≥ g'`, and `f'(x₀) > g'(x₀)` for one
  `x₀ > a` force `f > g` on `[x₀, ∞)` (`problem30_c`).
* **Problem 35** (changed): the 3rd edition asked that the zeros of `f` and `g` separate
  each other; the 4th asks instead that `f` vanish on a whole interval around a zero `a`
  of `f` at which `g(a) ≠ 0` (`problem35`).
* **Problem 41(b)** (new part): `x² − x sin x − cos x = 0` for precisely two `x`
  (`problem41_b`).
* **Problem 45** (changed): the hypotheses are now local — `f` continuous on `[a, b]`,
  `n`-times differentiable on `(a, b)`, with `n + 1` zeros in `[a, b]` — and the
  conclusion places the zero of `f⁽ⁿ⁾` in `(a, b)` (`problem45`).
* **Problem 57** (new): the converse of l'Hôpital's rule fails (`problem57`).
* **Problem 59** (new): Problem 10-18(c) redone for `(f')² = f − 1/f²`
  (`problem59`, `problem59_counterexample`).

**Corrections to Spivak (4th ed.):** Problem 45 needs `n ≥ 1` (for `n = 0` a single zero
of `f` in `[a, b]` may be an endpoint).  In Problem 59 the answer `f'' = 1/2 + 1/f³`
cannot hold unconditionally: `f = 1` satisfies `(f')² = f − 1/f²` and has `f'' = 0`
(`problem59_counterexample`); at a zero of `f'` all that follows is `f = 1` and
`f'' ∈ {0, 3/2}` — and that is exactly where l'Hôpital's rule (Theorem 9 of this
chapter) is needed, which answers Spivak's "Why is this problem in this chapter?".
-/
import SpivakCalculus.Chapter11ProblemsB
import SpivakCalculus.Chapter10Problems

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Fourth
namespace Chapter11

open Spivak.Chapter05 Spivak.Chapter06 Spivak.Chapter09 Real Set Polynomial

/-! ## Problem 6 (new): increasing on the closed interval -/

/-- **Problem 6** (new in the 4th edition): if `f` is increasing on `(a, b)` and
continuous at `a` and at `b`, then `f` is increasing on `[a, b]`. -/
theorem problem6 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hinc : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u < v → f u < f v)
    (hca : ContinuousAtPoint f a) (hcb : ContinuousAtPoint f b) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v → f u < f v := by
  -- the value at the left end point is below every value inside
  have hleft : ∀ x ∈ Ioo a b, f a < f x := by
    intro x hx
    have hy1 : a < (a + x) / 2 := by linarith [hx.1]
    have hy2 : (a + x) / 2 < x := by linarith [hx.1]
    have hyI : (a + x) / 2 ∈ Ioo a b := ⟨hy1, by linarith [hx.2]⟩
    have hfy : f ((a + x) / 2) < f x := hinc _ hyI x hx hy2
    by_contra hcon
    push_neg at hcon
    have hlt : f ((a + x) / 2) < f a := lt_of_lt_of_le hfy hcon
    obtain ⟨δ, hδ, hd⟩ := hca (f a - f ((a + x) / 2)) (by linarith)
    have ht0 : 0 < min (((a + x) / 2 - a) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have htl : min (((a + x) / 2 - a) / 2) (δ / 2) ≤ ((a + x) / 2 - a) / 2 := min_le_left _ _
    have htr : min (((a + x) / 2 - a) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    set t := min (((a + x) / 2 - a) / 2) (δ / 2) with ht
    have hz2 : a + t < (a + x) / 2 := by linarith
    have hzI : a + t ∈ Ioo a b := ⟨by linarith, by linarith [hyI.2]⟩
    have h1 : f (a + t) < f ((a + x) / 2) := hinc _ hzI _ hyI hz2
    have h2 : |f (a + t) - f a| < f a - f ((a + x) / 2) :=
      hd (a + t) (by rw [show a + t - a = t by ring, abs_of_pos ht0]; linarith)
    linarith [(abs_lt.mp h2).1]
  -- and the value at the right end point is above every value inside
  have hright : ∀ x ∈ Ioo a b, f x < f b := by
    intro x hx
    have hy1 : x < (x + b) / 2 := by linarith [hx.2]
    have hy2 : (x + b) / 2 < b := by linarith [hx.2]
    have hyI : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], hy2⟩
    have hfy : f x < f ((x + b) / 2) := hinc x hx _ hyI hy1
    by_contra hcon
    push_neg at hcon
    have hlt : f b < f ((x + b) / 2) := lt_of_le_of_lt hcon hfy
    obtain ⟨δ, hδ, hd⟩ := hcb (f ((x + b) / 2) - f b) (by linarith)
    have ht0 : 0 < min ((b - (x + b) / 2) / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    have htl : min ((b - (x + b) / 2) / 2) (δ / 2) ≤ (b - (x + b) / 2) / 2 := min_le_left _ _
    have htr : min ((b - (x + b) / 2) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    set t := min ((b - (x + b) / 2) / 2) (δ / 2) with ht
    have hz2 : (x + b) / 2 < b - t := by linarith
    have hzI : b - t ∈ Ioo a b := ⟨by linarith [hyI.1], by linarith⟩
    have h1 : f ((x + b) / 2) < f (b - t) := hinc _ hyI _ hzI hz2
    have h2 : |f (b - t) - f b| < f ((x + b) / 2) - f b :=
      hd (b - t) (by rw [show b - t - b = -t by ring, abs_neg, abs_of_pos ht0]; linarith)
    linarith [(abs_lt.mp h2).2]
  have hends : f a < f b := by
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    exact lt_trans (hleft _ hm) (hright _ hm)
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu.1 with hua | hua
  · have hu' : u = a := hua.symm
    subst hu'
    rcases eq_or_lt_of_le hv.2 with hvb | hvb
    · subst hvb; exact hends
    · exact hleft v ⟨huv, hvb⟩
  · rcases eq_or_lt_of_le hv.2 with hvb | hvb
    · subst hvb; exact hright u ⟨hua, huv⟩
    · exact hinc u ⟨hua, by linarith⟩ v ⟨by linarith, hvb⟩ huv

/-! ## Problem 19 (new): triangles and inscribed polygons -/

/-- **Problem 19(a)** (new in the 4th edition): with `A` and `C` on a circle of radius `r`
about `O` subtending the angle `α`, and `B` on the circle with `∠AOB = θ`, the sum of the
areas of `△AOB` and `△BOC`, namely `(r²/2)(sin θ + sin(α − θ))`, is largest exactly when
`θ = α/2`, i.e. when `OB` bisects the angle. -/
theorem problem19_a {r α : ℝ} (hr : 0 < r) (hα0 : 0 < α) (hα : α < 2 * π) :
    (∀ θ : ℝ, r ^ 2 / 2 * (sin θ + sin (α - θ)) ≤ r ^ 2 / 2 * (sin (α / 2) + sin (α - α / 2))) ∧
      ∀ θ ∈ Ioo 0 α, r ^ 2 / 2 * (sin θ + sin (α - θ)) =
        r ^ 2 / 2 * (sin (α / 2) + sin (α - α / 2)) → θ = α / 2 := by
  have hs : 0 < sin (α / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have key : ∀ θ : ℝ, sin θ + sin (α - θ) = 2 * sin (α / 2) * cos (θ - α / 2) := by
    intro θ
    rw [sin_add_sin, show (θ + (α - θ)) / 2 = α / 2 by ring,
      show (θ - (α - θ)) / 2 = θ - α / 2 by ring]
  have hhalf : sin (α / 2) + sin (α - α / 2) = 2 * sin (α / 2) := by
    rw [show α - α / 2 = α / 2 by ring]; ring
  have hr2 : 0 < r ^ 2 / 2 := by positivity
  constructor
  · intro θ
    rw [key θ, hhalf]
    have h1 : 2 * sin (α / 2) * cos (θ - α / 2) ≤ 2 * sin (α / 2) := by
      nlinarith [cos_le_one (θ - α / 2)]
    exact mul_le_mul_of_nonneg_left h1 hr2.le
  · intro θ hθ heq
    rw [key θ, hhalf] at heq
    have hcos : cos (θ - α / 2) = 1 := by
      have h2 : 2 * sin (α / 2) * cos (θ - α / 2) = 2 * sin (α / 2) := by
        have := mul_left_cancel₀ (ne_of_gt hr2) heq
        linarith
      have : sin (α / 2) * (cos (θ - α / 2) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ne_of_gt hs)
      · linarith
    have hb1 : -(2 * π) < θ - α / 2 := by linarith [hθ.1]
    have hb2 : θ - α / 2 < 2 * π := by linarith [hθ.2]
    have := (cos_eq_one_iff_of_lt_of_lt hb1 hb2).mp hcos
    linarith

/-- **Problem 19(b)** (new in the 4th edition): of all `n`-gons inscribed in a circle
(`n ≥ 3`), the regular one has the largest area.  With central angles `θ₀, …, θₙ₋₁ ≥ 0`
summing to `2π`, the area is `(r²/2) ∑ sin θᵢ`, and `∑ sin θᵢ ≤ n sin(2π/n)`, the value
for the regular `n`-gon. -/
theorem problem19_b {n : ℕ} (hn : 3 ≤ n) (θ : Fin n → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∑ i, θ i = 2 * π) : ∑ i, sin (θ i) ≤ n * sin (2 * π / n) := by
  have hn0 : (0:ℝ) < n := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases hall : ∀ i, θ i ≤ π
  · -- every central angle is at most `π`: Jensen's inequality for the concave `sin`
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), θ i ∈ Icc 0 π := fun i _ => ⟨hθ i, hall i⟩
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0:ℝ) ≤ 1 / n := fun i _ => by positivity
    have hw1 : ∑ _i : Fin n, (1 / n : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h := strictConcaveOn_sin_Icc.concaveOn.le_map_sum hw hw1 hmem
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    rw [hsum] at h
    rw [show (1 / (n:ℝ)) * (2 * π) = 2 * π / n by ring] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hn0)
    rw [← mul_assoc, mul_one_div, div_self (ne_of_gt hn0), one_mul] at hmul
    exact hmul
  · -- one angle exceeds `π`; then the others sum to less than `π`
    push_neg at hall
    obtain ⟨j, hj⟩ := hall
    have hsplit : ∑ i, sin (θ i) = sin (θ j) + ∑ i ∈ Finset.univ.erase j, sin (θ i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hsplit' : ∑ i, θ i = θ j + ∑ i ∈ Finset.univ.erase j, θ i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hrest : ∑ i ∈ Finset.univ.erase j, θ i = 2 * π - θ j := by
      rw [hsum] at hsplit'; linarith
    have hrest0 : 0 ≤ ∑ i ∈ Finset.univ.erase j, θ i :=
      Finset.sum_nonneg fun i _ => hθ i
    have hθj : θ j ≤ 2 * π := by linarith [hrest ▸ hrest0]
    have hsinj : sin (θ j) ≤ 0 := by
      have h := sin_nonneg_of_nonneg_of_le_pi (x := θ j - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at h; linarith
    rcases eq_or_lt_of_le hn with h3 | h4
    · -- `n = 3`: the two remaining sines are at most `1` each, and `3 sin(2π/3) > 2`
      have hcard : (Finset.univ.erase j).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hbound : ∑ i ∈ Finset.univ.erase j, sin (θ i) ≤ 2 := by
        calc ∑ i ∈ Finset.univ.erase j, sin (θ i)
            ≤ ∑ _i ∈ Finset.univ.erase j, (1:ℝ) :=
              Finset.sum_le_sum fun i _ => sin_le_one _
          _ = ((n - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          _ = 2 := by rw [← h3]; norm_num
      have hval : (n:ℝ) * sin (2 * π / n) = 3 * (√3 / 2) := by
        rw [← h3]
        norm_num
        rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
      have h3le : (2:ℝ) ≤ 3 * (√3 / 2) := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
          Real.sqrt_nonneg 3]
      rw [hsplit, hval]
      linarith
    · -- `n ≥ 4`: the remaining sines sum to less than `π`, while `n sin(2π/n) ≥ 4`
      have hn4 : (4:ℝ) ≤ n := by exact_mod_cast h4
      have hbound : ∑ i ∈ Finset.univ.erase j, sin (θ i) ≤ 2 * π - θ j := by
        calc ∑ i ∈ Finset.univ.erase j, sin (θ i)
            ≤ ∑ i ∈ Finset.univ.erase j, θ i :=
              Finset.sum_le_sum fun i _ => sin_le (hθ i)
          _ = 2 * π - θ j := hrest
      have hx0 : 0 ≤ 2 * π / n := by positivity
      have hxle : 2 * π / n ≤ π / 2 := by
        rw [div_le_div_iff₀ hn0 (by norm_num)]
        nlinarith [pi_pos]
      have hjordan : 2 / π * (2 * π / n) ≤ sin (2 * π / n) := mul_le_sin hx0 hxle
      have hne : (n:ℝ) ≠ 0 := ne_of_gt hn0
      have h4le : (4:ℝ) ≤ n * sin (2 * π / n) := by
        have h := mul_le_mul_of_nonneg_left hjordan (le_of_lt hn0)
        have e : (n:ℝ) * (2 / π * (2 * π / n)) = 4 := by
          field_simp
          try ring
        rw [e] at h
        exact h
      have hπ4 : π ≤ 4 := Real.pi_le_four
      linarith

/-! ## Problem 26 (new): `f + f' + ⋯ + f⁽ⁿ⁾ ≥ 0` for a nonnegative polynomial -/

/-- The sum `f + f' + f'' + ⋯ + f⁽ⁿ⁾` of all the derivatives of a polynomial. -/
noncomputable def sumDerivs (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (⇑derivative)^[k] p

/-- Each summand of `sumDerivs` is the derivative of the previous one, in Spivak's
sense. -/
theorem problem26_deriv (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    HasDerivAtPoint (fun t => ((⇑derivative)^[k] p).eval t) x
      (((⇑derivative)^[k + 1] p).eval x) := by
  rw [Function.iterate_succ_apply']
  exact Bridge.of_hasDerivAt (((⇑derivative)^[k] p).hasDerivAt x)

/-- `(f + f' + ⋯ + f⁽ⁿ⁾)' = (f + f' + ⋯ + f⁽ⁿ⁾) − f`, since `f⁽ⁿ⁺¹⁾ = 0`. -/
theorem sumDerivs_derivative (p : ℝ[X]) :
    derivative (sumDerivs p) = sumDerivs p - p := by
  have htop : (⇑derivative)^[p.natDegree + 1] p = 0 :=
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
  have h1 : derivative (sumDerivs p) =
      ∑ k ∈ Finset.range (p.natDegree + 1), (⇑derivative)^[k + 1] p := by
    rw [sumDerivs, map_sum]
    exact Finset.sum_congr rfl fun k _ => (Function.iterate_succ_apply' _ _ _).symm
  have h2 : ∑ k ∈ Finset.range (p.natDegree + 1), (⇑derivative)^[k + 1] p =
      ∑ k ∈ Finset.range p.natDegree, (⇑derivative)^[k + 1] p := by
    rw [Finset.sum_range_succ, htop, add_zero]
  have h3 : sumDerivs p - p = ∑ k ∈ Finset.range p.natDegree, (⇑derivative)^[k + 1] p := by
    rw [sumDerivs, Finset.sum_range_succ']
    simp
  rw [h1, h2, h3]

/-- **Problem 26** (new in the 4th edition): if a polynomial function `f` satisfies
`f ≥ 0`, then `f + f' + f'' + ⋯ + f⁽ⁿ⁾ ≥ 0`.  (Spivak's hint is to use the minimum of
the sum; the proof here notes instead that `(e⁻ˣ · ∑ f⁽ᵏ⁾)' = −e⁻ˣ f(x) ≤ 0`, so that
`e⁻ˣ ∑ f⁽ᵏ⁾(x)` decreases to its limit `0` at `+∞`.) -/
theorem problem26 (p : ℝ[X]) (hp : ∀ x, 0 ≤ p.eval x) (x : ℝ) :
    0 ≤ (sumDerivs p).eval x := by
  set Q := sumDerivs p with hQ
  set φ : ℝ → ℝ := fun t => Q.eval t * Real.exp (-t) with hφ
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    intro t
    simpa using (hasDerivAt_neg t).exp
  have hφd : ∀ t, HasDerivAt φ (-(p.eval t * Real.exp (-t))) t := by
    intro t
    have h := (Q.hasDerivAt t).mul (hexp t)
    have e : (derivative Q).eval t * Real.exp (-t) + Q.eval t * -Real.exp (-t)
        = -(p.eval t * Real.exp (-t)) := by
      rw [hQ, sumDerivs_derivative p, Polynomial.eval_sub]
      ring
    rw [e] at h
    exact h
  have hanti : Antitone φ := by
    refine antitone_of_deriv_nonpos (fun t => (hφd t).differentiableAt) fun t => ?_
    rw [(hφd t).deriv]
    have h1 := hp t
    have h2 := Real.exp_pos (-t)
    nlinarith
  have hlim : Filter.Tendsto φ Filter.atTop (nhds 0) := by
    have h := Polynomial.tendsto_div_exp_atTop Q
    simpa [hφ, div_eq_mul_inv, Real.exp_neg] using h
  have h0 : (0:ℝ) ≤ φ x :=
    le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨x, fun t ht => hanti ht⟩)
  have hex : 0 < Real.exp (-x) := Real.exp_pos _
  nlinarith [h0]

/-! ## Problem 30(c) (new) -/

/-- **Problem 30(c)** (new in the 4th edition): if `f(a) = g(a)`, `f' ≥ g'` everywhere,
and `f'(x₀) > g'(x₀)` for some `x₀ > a`, then `f(x) > g(x)` for all `x ≥ x₀`. -/
theorem problem30_c {f g f' g' : ℝ → ℝ} {a x₀ : ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : ∀ x, HasDerivAtPoint g x (g' x)) (heq : f a = g a) (hle : ∀ x, g' x ≤ f' x)
    (hax : a < x₀) (hlt : g' x₀ < f' x₀) : ∀ x, x₀ ≤ x → g x < f x := by
  set h : ℝ → ℝ := fun t => f t - g t with hh
  have hd : ∀ x, HasDerivAtPoint h x (f' x - g' x) := fun x =>
    Spivak.Chapter10.sub_deriv (hf x) (hg x)
  have hmono : ∀ u v : ℝ, u ≤ v → h u ≤ h v := by
    intro u v huv
    rcases eq_or_lt_of_le huv with rfl | hlt'
    · exact le_rfl
    · obtain ⟨ξ, hξ, hval⟩ := Spivak.Chapter11.mvt_global hd hlt'
      have := mul_nonneg (sub_nonneg.mpr (hle ξ)) (sub_nonneg.mpr huv)
      linarith
  -- `h'(x₀) > 0` gives a point to the left of `x₀` where `h` is smaller
  have hpos : 0 < h x₀ := by
    set d := f' x₀ - g' x₀ with hdd
    have hd0 : 0 < d := by rw [hdd]; linarith
    obtain ⟨δ, hδ, hq⟩ := hd x₀ (d / 2) (by linarith)
    have ht0 : 0 < min (δ / 2) ((x₀ - a) / 2) := lt_min (by linarith) (by linarith)
    have htl : min (δ / 2) ((x₀ - a) / 2) ≤ δ / 2 := min_le_left _ _
    have htr : min (δ / 2) ((x₀ - a) / 2) ≤ (x₀ - a) / 2 := min_le_right _ _
    set t := min (δ / 2) ((x₀ - a) / 2) with ht
    have hq' : |(h (x₀ + -t) - h x₀) / -t - d| < d / 2 :=
      hq (-t) (by rw [sub_zero, abs_neg, abs_of_pos ht0]; exact ht0)
        (by rw [sub_zero, abs_neg, abs_of_pos ht0]; linarith)
    have hquot : 0 < (h (x₀ + -t) - h x₀) / -t := by
      have := (abs_lt.mp hq').1; linarith
    have hneg : h (x₀ + -t) - h x₀ < 0 := by
      by_contra hc
      push_neg at hc
      have : (h (x₀ + -t) - h x₀) / -t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc (by linarith)
      linarith
    have hstart : h a ≤ h (x₀ + -t) := hmono _ _ (by linarith)
    have : h a = 0 := by rw [hh]; simp [heq]
    linarith
  intro x hx
  have := hmono x₀ x hx
  have : 0 < h x := by linarith
  rw [hh] at this
  simpa using this

/-! ## Problem 35 (changed): `f` vanishes on an interval -/

/-- **Problem 35** (changed in the 4th edition; the 3rd edition asked that the zeros of
`f` and `g` separate each other): if `f g' − f' g = 0`, `f(a) = 0` and `g(a) ≠ 0`, then
`f` vanishes on a whole interval around `a`, because `f/g` is constant there. -/
theorem problem35 {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hg : ∀ x, HasDerivAtPoint g x (g' x)) (hw : ∀ x, f x * g' x - f' x * g x = 0)
    {a : ℝ} (hfa : f a = 0) (hga : g a ≠ 0) :
    ∃ δ > 0, ∀ x, |x - a| < δ → f x = 0 := by
  obtain ⟨δ, hδ, hd⟩ := (Spivak.Chapter09.theorem1 ⟨_, hg a⟩) |g a| (abs_pos.mpr hga)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hgne : ∀ y, |y - a| < δ → g y ≠ 0 := by
    intro y hy hy0
    have h := hd y hy
    rw [hy0, zero_sub, abs_neg] at h
    exact lt_irrefl _ h
  have hq : ∀ y, |y - a| < δ → HasDerivAtPoint (fun t => f t / g t) y 0 := by
    intro y hy
    have h := Spivak.Chapter10.theorem8 (hf y) (hg y) (hgne y hy)
    have e : (g y * f' y - f y * g' y) / (g y) ^ 2 = 0 := by
      rw [div_eq_zero_iff]
      left
      linarith [hw y]
    rwa [e] at h
  have hsub : ∀ y, |y - a| ≤ |x - a| → |y - a| < δ := fun y hy => lt_of_le_of_lt hy hx
  have hbetween : ∀ y, (x ≤ y ∧ y ≤ a) ∨ (a ≤ y ∧ y ≤ x) → |y - a| < δ := by
    rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine hsub y ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · refine hsub y ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hconst : f x / g x = f a / g a := by
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · have hcont : Spivak.Chapter07.ContinuousOnIcc (fun t => f t / g t) x a := fun y hy =>
        Spivak.Chapter09.theorem1 ⟨_, hq y (hbetween y (Or.inl ⟨hy.1, hy.2⟩))⟩
      exact (Spivak.Chapter11.corollary1 (f' := fun _ => 0) hlt.le hcont
        (fun y hy => hq y (hbetween y (Or.inl ⟨hy.1.le, hy.2.le⟩))) (fun _ _ => rfl)).symm
    · rfl
    · have hcont : Spivak.Chapter07.ContinuousOnIcc (fun t => f t / g t) a x := fun y hy =>
        Spivak.Chapter09.theorem1 ⟨_, hq y (hbetween y (Or.inr ⟨hy.1, hy.2⟩))⟩
      exact Spivak.Chapter11.corollary1 (f' := fun _ => 0) hgt.le hcont
        (fun y hy => hq y (hbetween y (Or.inr ⟨hy.1.le, hy.2.le⟩))) (fun _ _ => rfl)
  rw [hfa, zero_div] at hconst
  rcases div_eq_zero_iff.mp hconst with h | h
  · exact h
  · exact absurd h (hgne x hx)

/-! ## Problem 41(b) (new part) -/

/-- **Problem 41(b)** (new in the 4th edition): `f(x) = x² − x sin x − cos x` vanishes for
precisely two numbers `x`, namely `±c` for a single `c > 0`. -/
theorem problem41_b : ∃ c > 0, ∀ x : ℝ, x ^ 2 - x * sin x - cos x = 0 ↔ x = c ∨ x = -c := by
  set g : ℝ → ℝ := fun x => x ^ 2 - x * sin x - cos x with hg
  have hd : ∀ x, HasDerivAtPoint g x (x * (2 - cos x)) := by
    intro x
    refine Bridge.of_hasDerivAt ?_
    have h := (((hasDerivAt_pow 2 x).sub
      ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x))).sub (Real.hasDerivAt_cos x))
    refine h.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have hpos : ∀ x, 0 < x → 0 < x * (2 - cos x) := by
    intro x hx
    have := cos_le_one x
    nlinarith
  have hmono : ∀ u v, 0 ≤ u → u < v → g u < g v := by
    intro u v hu huv
    obtain ⟨ξ, hξ, hgξ⟩ := Spivak.Chapter11.mvt_global hd huv
    have := mul_pos (hpos ξ (by linarith [hξ.1])) (sub_pos.mpr huv)
    linarith
  have hg0 : g 0 < 0 := by simp [hg]
  have hg2 : 0 < g 2 := by
    have h1 := sin_le_one (2:ℝ)
    have h2 := cos_le_one (2:ℝ)
    simp only [hg]
    nlinarith
  obtain ⟨c, hc, hgc⟩ := Spivak.Chapter07.theorem4 (by norm_num : (0:ℝ) < 2)
    (fun y _ => Spivak.Chapter09.theorem1 ⟨_, hd y⟩) ⟨hg0, hg2⟩
  have heven : ∀ x, g (-x) = g x := fun x => by simp [hg]
  refine ⟨c, hc.1, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hgx : g x = 0 := hx
    have habs : g |x| = 0 := by
      rcases abs_choice x with h | h <;> rw [h]
      · exact hgx
      · rw [heven]; exact hgx
    have hxc : |x| = c := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmono _ _ (abs_nonneg x) h; linarith
      · have := hmono _ _ hc.1.le h; linarith
    rcases abs_choice x with h | h
    · left; linarith
    · right; linarith
  · rcases hx with rfl | rfl
    · exact hgc
    · show g (-c) = 0
      rw [heven]; exact hgc

/-! ## Problem 45 (changed): `n + 1` zeros in `[a, b]` -/

/-- **Problem 45** (changed in the 4th edition: the hypotheses are local).  If `f` is
continuous on `[a, b]`, `n`-times differentiable on `(a, b)`, and vanishes at `n + 1`
different points of `[a, b]`, then `f⁽ⁿ⁾(c) = 0` for some `c` in `(a, b)`.

**Correction to Spivak (4th ed.):** `n ≥ 1` is needed; for `n = 0` a single zero of `f`
in `[a, b]` may be an end point. -/
theorem problem45 {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {D : ℕ → ℝ → ℝ}
    (hcont : Spivak.Chapter07.ContinuousOnIcc (D 0) a b)
    (hD : ∀ k < n, ∀ x ∈ Ioo a b, HasDerivAtPoint (D k) x (D (k + 1) x))
    {x : ℕ → ℝ} (hxmem : ∀ i ≤ n, x i ∈ Icc a b) (hmono : ∀ i < n, x i < x (i + 1))
    (hzero : ∀ i ≤ n, D 0 (x i) = 0) :
    ∃ c ∈ Ioo a b, D n c = 0 := by
  have key : ∀ k, 1 ≤ k → k ≤ n → ∃ y : ℕ → ℝ, (∀ i < n - k, y i < y (i + 1)) ∧
      (∀ i ≤ n - k, y i ∈ Ioo a b) ∧ (∀ i ≤ n - k, D k (y i) = 0) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h1n
      have hrolle : ∀ i, i < n → ∃ z ∈ Ioo (x i) (x (i + 1)), D 1 z = 0 := by
        intro i hi
        have hm1 := hxmem i (le_of_lt hi)
        have hm2 := hxmem (i + 1) hi
        refine Spivak.Chapter11.theorem3 (f := D 0) (f' := D 1) (hmono i hi)
          (fun t ht => ?_) (fun t ht => ?_) ?_
        · exact hcont t ⟨le_trans hm1.1 ht.1, le_trans ht.2 hm2.2⟩
        · exact hD 0 (by omega) t ⟨lt_of_le_of_lt hm1.1 ht.1, lt_of_lt_of_le ht.2 hm2.2⟩
        · rw [hzero i (le_of_lt hi), hzero (i + 1) hi]
      choose! z hz hz0 using hrolle
      refine ⟨z, fun i hi => ?_, fun i hi => ?_, fun i hi => hz0 i (by omega)⟩
      · have h1 := (hz i (by omega)).2
        have h2 := (hz (i + 1) (by omega)).1
        linarith
      · have h := hz i (by omega)
        exact ⟨lt_of_le_of_lt (hxmem i (by omega)).1 h.1,
          lt_of_lt_of_le h.2 (hxmem (i + 1) (by omega)).2⟩
    | succ k hk ih =>
      intro hkn
      obtain ⟨y, hy, hyI, hy0⟩ := ih (by omega)
      have hrolle : ∀ i, i < n - k → ∃ z ∈ Ioo (y i) (y (i + 1)), D (k + 1) z = 0 := by
        intro i hi
        have h1 := hyI i (by omega)
        have h2 := hyI (i + 1) (by omega)
        refine Spivak.Chapter11.theorem3 (f := D k) (f' := D (k + 1)) (hy i (by omega))
          (fun t ht => ?_) (fun t ht => ?_) ?_
        · exact Spivak.Chapter09.theorem1 ⟨_, hD k (by omega) t
            ⟨lt_of_lt_of_le h1.1 ht.1, lt_of_le_of_lt ht.2 h2.2⟩⟩
        · exact hD k (by omega) t ⟨lt_trans h1.1 ht.1, lt_trans ht.2 h2.2⟩
        · rw [hy0 i (by omega), hy0 (i + 1) (by omega)]
      choose! z hz hz0 using hrolle
      refine ⟨z, fun i hi => ?_, fun i hi => ?_, fun i hi => hz0 i (by omega)⟩
      · have h1 := (hz i (by omega)).2
        have h2 := (hz (i + 1) (by omega)).1
        linarith
      · have h := hz i (by omega)
        exact ⟨lt_trans (hyI i (by omega)).1 h.1, lt_trans h.2 (hyI (i + 1) (by omega)).2⟩
  obtain ⟨y, -, hyI, hy0⟩ := key n hn le_rfl
  exact ⟨y 0, hyI 0 (by omega), hy0 0 (by omega)⟩

/-! ## Problem 57 (new): the converse of l'Hôpital's Rule fails -/

/-- **Problem 57** (new in the 4th edition): the converse of l'Hôpital's Rule is false.
With `f(x) = x² sin(1/x)` and `g(x) = x`, the quotient `f/g` has the limit `0` at `0`,
but `f'/g' = 2x sin(1/x) − cos(1/x)` has no limit there. -/
theorem problem57 :
    ∃ f g f' g' : ℝ → ℝ,
      (∀ x, HasDerivAtPoint f x (f' x)) ∧ (∀ x, HasDerivAtPoint g x (g' x)) ∧
        (∀ x, g' x ≠ 0) ∧ ApproachesLimit (fun x => f x / g x) 0 0 ∧
        ¬ ∃ L, ApproachesLimit (fun x => f' x / g' x) 0 L := by
  refine ⟨fun t => t ^ 2 * sin (1 / t), fun t => t,
    fun t => if t = 0 then 0 else 2 * t * sin (1 / t) - cos (1 / t), fun _ => 1,
    ?_, fun x => Spivak.Chapter10.theorem2 x, fun _ => one_ne_zero, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx
      have h : HasDerivAtPoint (fun t : ℝ => t ^ 2 * sin (1 / t)) 0 0 := by
        refine Spivak.Chapter09.problem15_a (fun t => ?_)
        rw [abs_mul, abs_pow]
        calc |t| ^ 2 * |sin (1 / t)| ≤ |t| ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
          _ = t ^ 2 := by rw [mul_one, sq_abs]
      simpa using h
    · have h := Spivak.Chapter10.xsqsin_deriv_ne_zero hx Bridge.hasDeriv_sin
      simpa [hx] using h
  · intro ε hε
    refine ⟨ε, hε, fun x hx0 hx => ?_⟩
    have hxne : x ≠ 0 := by
      intro h
      rw [h] at hx0
      simp at hx0
    have hx0' : 0 < |x| := abs_pos.mpr hxne
    have hxε : |x| < ε := by simpa using hx
    show |x ^ 2 * sin (1 / x) / x - 0| < ε
    rw [sub_zero, abs_div, abs_mul, div_lt_iff₀ hx0']
    calc |x ^ 2| * |sin (1 / x)| ≤ |x ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
      _ = |x| * |x| := by rw [mul_one, sq, abs_mul]
      _ < ε * |x| := mul_lt_mul_of_pos_right hxε hx0'
  · rintro ⟨L, hL⟩
    obtain ⟨δ, hδ, hd⟩ := hL 1 one_pos
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ + 1)
    have hm1 : (1:ℝ) < m := by linarith [one_div_pos.mpr hδ]
    have hm0 : (0:ℝ) < m := by linarith
    have hπ : (0:ℝ) < π := pi_pos
    have hπ3 : (3:ℝ) < π := pi_gt_three
    have hmδ : 1 / (m:ℝ) < δ := by
      have h1 : 1 / δ < m := by linarith
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hδ] at h1
      linarith
    -- at `u = 1/(2mπ)` the quotient is `−1`
    set u : ℝ := 1 / (2 * (m:ℝ) * π) with hu
    have hu0 : 0 < u := by rw [hu]; positivity
    have huinv : 1 / u = 2 * (m:ℝ) * π := by rw [hu, one_div_one_div]
    have huδ : u < δ := by
      have hle : u ≤ 1 / (m:ℝ) := by
        rw [hu]
        apply one_div_le_one_div_of_le hm0
        nlinarith
      linarith
    have hval_u : (if u = 0 then (0:ℝ) else 2 * u * sin (1 / u) - cos (1 / u)) = -1 := by
      rw [if_neg (ne_of_gt hu0), huinv,
        show 2 * (m:ℝ) * π = ((2 * m : ℕ) : ℝ) * π by push_cast; ring,
        sin_nat_mul_pi, cos_nat_mul_pi, (even_two_mul m).neg_one_pow]
      ring
    have h1 : |(-1 : ℝ) - L| < 1 := by
      have h := hd u (by rw [sub_zero, abs_of_pos hu0]; exact hu0)
        (by rw [sub_zero, abs_of_pos hu0]; exact huδ)
      simp only [div_one] at h
      rwa [hval_u] at h
    -- and at `v = 1/((2m+1)π)` it is `+1`
    set v : ℝ := 1 / ((2 * (m:ℝ) + 1) * π) with hv
    have hv0 : 0 < v := by rw [hv]; positivity
    have hvinv : 1 / v = (2 * (m:ℝ) + 1) * π := by rw [hv, one_div_one_div]
    have hvδ : v < δ := by
      have hle : v ≤ 1 / (m:ℝ) := by
        rw [hv]
        apply one_div_le_one_div_of_le hm0
        nlinarith
      linarith
    have hval_v : (if v = 0 then (0:ℝ) else 2 * v * sin (1 / v) - cos (1 / v)) = 1 := by
      have hodd : Odd (2 * m + 1) := ⟨m, by ring⟩
      rw [if_neg (ne_of_gt hv0), hvinv,
        show (2 * (m:ℝ) + 1) * π = ((2 * m + 1 : ℕ) : ℝ) * π by push_cast; ring,
        sin_nat_mul_pi, cos_nat_mul_pi, hodd.neg_one_pow]
      ring
    have h2 : |(1 : ℝ) - L| < 1 := by
      have h := hd v (by rw [sub_zero, abs_of_pos hv0]; exact hv0)
        (by rw [sub_zero, abs_of_pos hv0]; exact hvδ)
      simp only [div_one] at h
      rwa [hval_v] at h
    have e1 := abs_lt.mp h1
    have e2 := abs_lt.mp h2
    linarith [e1.1, e1.2, e2.1, e2.2]

/-! ## Problem 59 (new): Problem 10-18(c) for `(f')² = f − 1/f²` -/

/-- The constant function `1` satisfies `f > 0` and `(f')² = f − 1/f²`, but has `f'' = 0`,
not `1/2 + 1/f³ = 3/2`.

**Correction to Spivak (4th ed.):** the answer to Problem 59 is therefore not
`f'' = 1/2 + 1/f³` without qualification; see `problem59`. -/
theorem problem59_counterexample :
    (∀ x : ℝ, HasDerivAtPoint (fun _ : ℝ => (1:ℝ)) x ((fun _ : ℝ => (0:ℝ)) x)) ∧
      (∀ x : ℝ, HasDerivAtPoint (fun _ : ℝ => (0:ℝ)) x ((fun _ : ℝ => (0:ℝ)) x)) ∧
      (∀ x : ℝ, 0 < (fun _ : ℝ => (1:ℝ)) x) ∧
      (∀ x : ℝ, ((fun _ : ℝ => (0:ℝ)) x) ^ 2
        = (fun _ : ℝ => (1:ℝ)) x - 1 / ((fun _ : ℝ => (1:ℝ)) x) ^ 2) ∧
      (fun _ : ℝ => (0:ℝ)) 0 ≠ 1 / 2 + 1 / ((fun _ : ℝ => (1:ℝ)) 0) ^ 3 := by
  refine ⟨fun x => hasDeriv_const 1 x, fun x => hasDeriv_const 0 x, fun x => one_pos,
    fun x => by norm_num, by norm_num⟩

/-- **Problem 59** (new in the 4th edition): redo Problem 10-18(c) for
`(f')² = f − 1/f²`.  Wherever `f' ≠ 0` the same computation as in 10-18(c) gives
`f'' = 1/2 + 1/f³`.  Unlike 10-18(c), `f'` *can* vanish here, namely exactly where
`f = 1`; at such a point l'Hôpital's Rule (Theorem 9 of this chapter — which is why the
problem appears here) gives `lim_{x→x₀} (f(x) − 1)/(x − x₀)² = f''(x₀)/2`, whence
`f''(x₀)² = 3f''(x₀)/2`, so `f''(x₀)` is `0` or `3/2`.  Both cases occur:
`problem59_counterexample` is the case `f''= 0`. -/
theorem problem59 {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAtPoint f x (f' x))
    (hf' : ∀ x, HasDerivAtPoint f' x (f'' x)) (hpos : ∀ x, 0 < f x)
    (heq : ∀ x, f' x ^ 2 = f x - 1 / f x ^ 2) :
    (∀ x, f' x ≠ 0 → f'' x = 1 / 2 + 1 / f x ^ 3) ∧
      ∀ x, f' x = 0 → f x = 1 ∧ (f'' x = 0 ∨ f'' x = 3 / 2) := by
  -- differentiating the relation
  have hderiv : ∀ x, 2 * f' x * f'' x = f' x + 2 * f' x / f x ^ 3 := by
    intro x
    have hfx := hpos x
    have hL : HasDerivAt (fun t => f' t ^ 2) (2 * f' x * f'' x) x := by
      have h := (Bridge.to_hasDerivAt (hf' x)).pow 2
      have e : (f' ^ 2) = fun t => f' t ^ 2 := by funext t; simp
      rw [e] at h
      refine h.congr_deriv ?_
      rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
      push_cast
      ring
    have hF := Bridge.to_hasDerivAt (hf x)
    have hR : HasDerivAt (fun t => f t - 1 / f t ^ 2) (f' x + 2 * f' x / f x ^ 3) x := by
      have h2 := (hF.pow 2).inv (by simp only [Pi.pow_apply]; exact (pow_pos hfx 2).ne')
      have hR0 := hF.sub h2
      have e1 : (f - (f ^ 2)⁻¹) = fun t => f t - 1 / f t ^ 2 := by
        funext t; simp [one_div]
      rw [e1] at hR0
      refine hR0.congr_deriv ?_
      simp only [Pi.pow_apply]
      rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
      have h0 : f x ≠ 0 := hfx.ne'
      field_simp
      try ring
    have hfun : (fun t => f' t ^ 2) = fun t => f t - 1 / f t ^ 2 := funext heq
    rw [hfun] at hL
    exact hL.unique hR
  constructor
  · intro x hx
    have hfx := hpos x
    have hC : f x ^ 3 ≠ 0 := by positivity
    have e1 : f' x * (2 * f'' x) = f' x * (1 + 2 / f x ^ 3) := by
      linear_combination hderiv x
    have e2 := mul_left_cancel₀ hx e1
    linear_combination e2 / 2
  · intro x₀ hx₀
    have hfx := hpos x₀
    have hne : f x₀ ≠ 0 := ne_of_gt hfx
    -- `f(x₀) = 1`
    have hcube : f x₀ ^ 3 = 1 := by
      have h := heq x₀
      rw [hx₀] at h
      have h3 : f x₀ ^ 2 * (f x₀ - 1 / f x₀ ^ 2) = f x₀ ^ 3 - 1 := by
        field_simp
        try ring
      rw [← h] at h3
      norm_num at h3
      linarith
    have hone : f x₀ = 1 := by
      have hfac : (f x₀ - 1) * (f x₀ ^ 2 + f x₀ + 1) = 0 := by linear_combination hcube
      have hposq : 0 < f x₀ ^ 2 + f x₀ + 1 := by positivity
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · linarith
    refine ⟨hone, ?_⟩
    set c := f'' x₀ with hc
    -- the difference quotient of `f'`
    have hq : ApproachesLimit (fun x => f' x / (x - x₀)) x₀ c := by
      have h := (Spivak.Chapter09.problem21_a).mp (hf' x₀)
      simpa [hx₀] using h
    have hsq : ApproachesLimit (fun x => f' x / (x - x₀) * (f' x / (x - x₀))) x₀ (c * c) :=
      Spivak.Chapter05.theorem2_mul hq hq
    -- l'Hôpital for `(f(x) − 1)/(x − x₀)²`
    have hfcont : ApproachesLimit f x₀ 1 := by
      have h := (Spivak.Chapter06.continuousAtPoint_iff f x₀).mp
        (Spivak.Chapter09.theorem1 ⟨_, hf x₀⟩)
      rwa [hone] at h
    have hnum0 : ApproachesLimit (fun t => f t - 1) x₀ 0 := by
      have h := Spivak.Chapter05.theorem2_add hfcont
        (Spivak.Chapter05.const_approaches (-1) x₀)
      simpa [sub_eq_add_neg] using h
    have hden0 : ApproachesLimit (fun t => (t - x₀) ^ 2) x₀ 0 := by
      intro ε hε
      refine ⟨min 1 ε, lt_min one_pos hε, fun t ht0 ht => ?_⟩
      have h1 : |t - x₀| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
      have h2 : |t - x₀| < ε := lt_of_lt_of_le ht (min_le_right _ _)
      have h3 : |(t - x₀) ^ 2 - 0| = |t - x₀| * |t - x₀| := by
        rw [sub_zero, sq, abs_mul]
      rw [h3]
      nlinarith [abs_nonneg (t - x₀)]
    have hnumd : ∀ x : ℝ, 0 < |x - x₀| → |x - x₀| < 1 →
        HasDerivAtPoint (fun t => f t - 1) x (f' x) := by
      intro x _ _
      have h := Spivak.Chapter10.sub_deriv (hf x) (hasDeriv_const 1 x)
      simpa using h
    have hdend : ∀ x : ℝ, 0 < |x - x₀| → |x - x₀| < 1 →
        HasDerivAtPoint (fun t => (t - x₀) ^ 2) x (2 * (x - x₀)) := by
      intro x _ _
      refine Bridge.of_hasDerivAt ?_
      have h := ((hasDerivAt_id x).sub_const x₀).pow 2
      refine h.congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    have hdenne : ∀ x : ℝ, 0 < |x - x₀| → |x - x₀| < 1 → 2 * (x - x₀) ≠ 0 := by
      intro x hx _
      have : x - x₀ ≠ 0 := by
        intro h
        rw [h] at hx
        simp at hx
      simpa using this
    have hquot : ApproachesLimit (fun x => f' x / (2 * (x - x₀))) x₀ (c / 2) := by
      have h := Spivak.Chapter05.theorem2_mul (Spivak.Chapter05.const_approaches (1/2) x₀) hq
      have e : (fun x => (1:ℝ) / 2 * (f' x / (x - x₀))) = fun x => f' x / (2 * (x - x₀)) := by
        funext x
        rcases eq_or_ne x x₀ with rfl | hx
        · simp
        · have hxx : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
          field_simp
          try ring
      rw [e] at h
      have e2 : (1:ℝ) / 2 * c = c / 2 := by ring
      rwa [e2] at h
    have hlh : ApproachesLimit (fun x => (f x - 1) / (x - x₀) ^ 2) x₀ (c / 2) :=
      Spivak.Chapter11.theorem9 one_pos hnum0 hden0 hnumd hdend hdenne hquot
    -- the other factor tends to `3`
    have hfac : ApproachesLimit (fun x => (f x ^ 2 + f x + 1) / f x ^ 2) x₀ 3 := by
      have hf2 : ApproachesLimit (fun x => f x * f x) x₀ 1 := by
        have h := Spivak.Chapter05.theorem2_mul hfcont hfcont
        simpa using h
      have hsum : ApproachesLimit (fun x => f x * f x + f x + 1) x₀ 3 := by
        have h := Spivak.Chapter05.theorem2_add
          (Spivak.Chapter05.theorem2_add hf2 hfcont) (Spivak.Chapter05.const_approaches 1 x₀)
        norm_num at h
        exact h
      have hdiv := Spivak.Chapter05.theorem2_div hsum hf2 one_ne_zero
      have e : (fun x => (f x * f x + f x + 1) / (f x * f x))
          = fun x => (f x ^ 2 + f x + 1) / f x ^ 2 := by
        funext x; rw [sq]
      rw [e] at hdiv
      simpa using hdiv
    have hprod : ApproachesLimit
        (fun x => (f x - 1) / (x - x₀) ^ 2 * ((f x ^ 2 + f x + 1) / f x ^ 2)) x₀ (c / 2 * 3) :=
      Spivak.Chapter05.theorem2_mul hlh hfac
    -- the two functions agree
    have hsame : (fun x => f' x / (x - x₀) * (f' x / (x - x₀)))
        = fun x => (f x - 1) / (x - x₀) ^ 2 * ((f x ^ 2 + f x + 1) / f x ^ 2) := by
      funext x
      have hfx' := hpos x
      have hfne : f x ≠ 0 := ne_of_gt hfx'
      rcases eq_or_ne x x₀ with rfl | hx
      · rw [hone]
        simp [hx₀]
      · have hdx : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
        have key : f' x * f' x = (f x - 1) * ((f x ^ 2 + f x + 1) / f x ^ 2) := by
          have h : f' x * f' x = f x - 1 / f x ^ 2 := by rw [← sq]; exact heq x
          rw [h]
          field_simp
          try ring
        have hLs : f' x / (x - x₀) * (f' x / (x - x₀)) = f' x * f' x / (x - x₀) ^ 2 := by
          rw [div_mul_div_comm, sq]
        have hRs : (f x - 1) / (x - x₀) ^ 2 * ((f x ^ 2 + f x + 1) / f x ^ 2)
            = (f x - 1) * ((f x ^ 2 + f x + 1) / f x ^ 2) / (x - x₀) ^ 2 := by
          rw [div_mul_eq_mul_div]
        rw [hLs, hRs, key]
    rw [hsame] at hsq
    have huniq := Spivak.Chapter05.theorem1 hsq hprod
    have : c * (c - 3 / 2) = 0 := by linear_combination huniq
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · right; linarith

end Chapter11
end Fourth
end Spivak
