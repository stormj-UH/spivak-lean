/-
# Spivak, *Calculus*, Chapter 11 under Spivak's definition of continuity on `[a, b]`

Spivak defines (p. 116) "`f` is continuous on `[a, b]`" as: continuous at every
`x ∈ (a, b)`, together with `lim_{x→a⁺} f = f(a)` and `lim_{x→b⁻} f = f(b)`.  The
formalization's `Chapter07.ContinuousOnIcc f a b` instead asks for *two-sided*
continuity at every point of `[a, b]`, which constrains `f` outside `[a, b]` and
is therefore strictly stronger.  Every Chapter 11 theorem stated with
`ContinuousOnIcc` is thus weaker than the corresponding statement in the book.

This file restates the Chapter 11 results whose hypothesis is "continuous on
`[a, b]`" using `Chapter06.ContinuousOnIccS`, Spivak's notion.  The transfer is
mechanical: by Problem 6-13(a) (`Chapter06.continuousOnIcc_of_S`) a function
continuous on `[a, b]` in Spivak's sense agrees on `[a, b]` with a function
continuous everywhere, and a derivative is a local property
(`Chapter09.problem21_b`), so a hypothesis `f' = f'` on the *open* interval
transfers to the extension as well (`deriv_transfer_S`).  Since the conclusions of
Rolle's Theorem, the Mean Value Theorem, its corollaries and the Cauchy Mean Value
Theorem only mention values of `f` on `[a, b]` and of `f'` on `(a, b)`, they carry
over verbatim.

Restated here:

* `theorem3_S` (Rolle), `theorem4_S` (Mean Value Theorem), `corollary1_S`,
  `corollary2_S`, `corollary3_increasing_S`, `corollary3_decreasing_S`,
  `theorem8_S` (Cauchy Mean Value Theorem), `theorem8_gives_mvt_S`;
* Problems 37, 46, 47, 65(a), 65(e), 65(f), 66(a), 66(b), and the auxiliary
  `pB_const_of_countable_S`.

Two auxiliary facts of independent use: `contS_restrict` (Spivak-continuity passes
to nondegenerate subintervals) and `deriv_transfer_S`.

**Where the two notions genuinely differ.** Problem 65(a) assumes, besides
continuity on `[0, 1]`, that `f` is *increasing at `a`* for every `a ∈ [0, 1]`;
`Chapter11.IncreasingAt` is a two-sided condition, so at `a = 0` and `a = 1` it
already talks about `f` outside `[0, 1]` and cannot be transported to the
extension.  `problem65_a_S` is therefore reproved from scratch (via
`Chapter07.theorem7_S` on subintervals) rather than by the extension trick.
-/
import SpivakCalculus.Chapter07Audit
import SpivakCalculus.Chapter09Problems
import SpivakCalculus.Chapter11ProblemsB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter11

open Chapter05 Chapter06 Chapter07 Chapter09 Chapter10 Set

/-! ## Transfer tools -/

/-- Spivak-continuity on `[a, b]` restricts to any nondegenerate subinterval
`[u, v] ⊆ [a, b]`. -/
theorem contS_restrict {f : ℝ → ℝ} {a b u v : ℝ} (hf : ContinuousOnIccS f a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) : ContinuousOnIccS f u v := by
  refine ⟨fun x hx => hf.1 x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩, ?_, ?_⟩
  · rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; exact hf.2.1
    · exact above_of_cont (hf.1 u ⟨h, lt_of_lt_of_le huv hv.2⟩)
  · rcases eq_or_lt_of_le hv.2 with h | h
    · rw [h]; exact hf.2.2
    · exact below_of_cont (hf.1 v ⟨lt_of_le_of_lt hu.1 huv, h⟩)

/-- If `g` agrees with `f` on `[a, b]`, then any derivative of `f` at a point of the
*open* interval `(a, b)` is also a derivative of `g` there (derivatives are a local
property, Problem 9-21(b)). -/
theorem deriv_transfer_S {f g f' : ℝ → ℝ} {a b : ℝ} (hgf : ∀ x ∈ Icc a b, g x = f x)
    (hd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) :
    ∀ x ∈ Ioo a b, HasDerivAtPoint g x (f' x) := by
  intro x hx
  refine Spivak.Chapter09.problem21_b (δ := min (x - a) (b - x))
    (lt_min (by linarith [hx.1]) (by linarith [hx.2])) (fun y hy => ?_) (hd x hx)
  have h1 := abs_lt.mp hy
  have h2 := min_le_left (x - a) (b - x)
  have h3 := min_le_right (x - a) (b - x)
  exact (hgf y ⟨by linarith [h1.1], by linarith [h1.2]⟩).symm

/-- The package used throughout: from Spivak's continuity on `[a, b]` plus a
derivative on `(a, b)`, an everywhere-continuous `g` agreeing with `f` on `[a, b]`
and having the same derivative on `(a, b)`. -/
theorem extend_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOnIccS f a b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) :
    ∃ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b ∧ (∀ x ∈ Icc a b, g x = f x) ∧
      ∀ x ∈ Ioo a b, HasDerivAtPoint g x (f' x) := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hf
  exact ⟨g, hg, hgf, deriv_transfer_S hgf hd⟩

/-! ## Rolle's Theorem and the Mean Value Theorem -/

/-- **Theorem 3** (Rolle's Theorem, p. 201) with Spivak's hypothesis: if `f` is
continuous on `[a, b]` in Spivak's sense, differentiable on `(a, b)` and
`f(a) = f(b)`, then `f'(x) = 0` for some `x ∈ (a, b)`. -/
theorem theorem3_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOnIccS f a b)
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) (hends : f a = f b) :
    ∃ x ∈ Ioo a b, f' x = 0 := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S hab.le hcont hderiv
  exact Chapter11.theorem3 hab hg hgd
    (by rw [hgf a ⟨le_rfl, hab.le⟩, hgf b ⟨hab.le, le_rfl⟩]; exact hends)

/-- **Theorem 4** (the Mean Value Theorem, p. 202) with Spivak's hypothesis. -/
theorem theorem4_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOnIccS f a b)
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S hab.le hcont hderiv
  obtain ⟨x, hx, hfx⟩ := Chapter11.theorem4 hab hg hgd
  exact ⟨x, hx, by rwa [hgf a ⟨le_rfl, hab.le⟩, hgf b ⟨hab.le, le_rfl⟩] at hfx⟩

/-- **Corollary 1** (p. 204) with Spivak's hypothesis: a vanishing derivative on
`(a, b)` makes `f` constant on `[a, b]`. -/
theorem corollary1_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIccS f a b)
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) (hzero : ∀ x ∈ Ioo a b, f' x = 0) :
    f b = f a := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S hab hcont hderiv
  have := Chapter11.corollary1 hab hg hgd hzero
  rwa [hgf a ⟨le_rfl, hab⟩, hgf b ⟨hab, le_rfl⟩] at this

/-- **Corollary 2** (p. 204) with Spivak's hypothesis: two functions with the same
derivative on `(a, b)` differ by a constant on `[a, b]`. -/
theorem corollary2_S {f g f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOnIccS f a b) (hgc : ContinuousOnIccS g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (f' x)) : f b - g b = f a - g a := by
  obtain ⟨F, hF, hFf, hFd⟩ := extend_S hab hfc hfd
  obtain ⟨G, hG, hGg, hGd⟩ := extend_S hab hgc hgd
  have := Chapter11.corollary2 hab hF hG hFd hGd
  rwa [hFf a ⟨le_rfl, hab⟩, hFf b ⟨hab, le_rfl⟩, hGg a ⟨le_rfl, hab⟩, hGg b ⟨hab, le_rfl⟩] at this

/-- **Corollary 3** (p. 204) with Spivak's hypothesis: a positive derivative on
`(a, b)` makes `f` increasing on `[a, b]`. -/
theorem corollary3_increasing_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOnIccS f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : u < v) : f u < f v := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S hab hcont hderiv
  have := Chapter11.corollary3_increasing hg hgd hpos hu hv huv
  rwa [hgf u hu, hgf v hv] at this

/-- **Corollary 3** (p. 204), decreasing case, with Spivak's hypothesis. -/
theorem corollary3_decreasing_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOnIccS f a b) (hderiv : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hneg : ∀ x ∈ Ioo a b, f' x < 0) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : u < v) : f v < f u := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S hab hcont hderiv
  have := Chapter11.corollary3_decreasing hg hgd hneg hu hv huv
  rwa [hgf u hu, hgf v hv] at this

/-! ## The Cauchy Mean Value Theorem -/

/-- **Theorem 8** (the Cauchy Mean Value Theorem, p. 207) with Spivak's hypothesis. -/
theorem theorem8_S {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIccS f a b) (hgc : ContinuousOnIccS g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (g' x)) :
    ∃ x ∈ Ioo a b, (f b - f a) * g' x = (g b - g a) * f' x := by
  obtain ⟨F, hF, hFf, hFd⟩ := extend_S hab.le hfc hfd
  obtain ⟨G, hG, hGg, hGd⟩ := extend_S hab.le hgc hgd
  obtain ⟨x, hx, h⟩ := Chapter11.theorem8 hab hF hG hFd hGd
  refine ⟨x, hx, ?_⟩
  rwa [hFf a ⟨le_rfl, hab.le⟩, hFf b ⟨hab.le, le_rfl⟩, hGg a ⟨le_rfl, hab.le⟩,
    hGg b ⟨hab.le, le_rfl⟩] at h

/-- Taking `g(x) = x` in Theorem 8 recovers the Mean Value Theorem, still with
Spivak's hypothesis. -/
theorem theorem8_gives_mvt_S {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIccS f a b) (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x)) :
    ∃ x ∈ Ioo a b, f' x = (f b - f a) / (b - a) := by
  obtain ⟨x, hx, h⟩ := theorem8_S (g := fun x => x) (g' := fun _ => 1) hab hfc
    (continuousOnIccS_of hab.le (fun y _ => id_continuous y)) hfd
    (fun y _ => Chapter10.theorem2 y)
  have h' : (f b - f a) * 1 = (b - a) * f' x := h
  refine ⟨x, hx, ?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))]
  linear_combination -h'

/-! ## Problems -/

/-- Problem 37 with Spivak's hypothesis: if `f` maps `[0, 1]` to itself, is
continuous on `[0, 1]` (Spivak's sense) and `f' ≠ 1` on `(0, 1)`, then `f` has
exactly one fixed point. -/
theorem problem37_S {f f' : ℝ → ℝ} (hcont : ContinuousOnIccS f 0 1)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAtPoint f x (f' x)) (hne : ∀ x ∈ Ioo (0:ℝ) 1, f' x ≠ 1)
    (hmaps : ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, f x = x ∧ ∀ y ∈ Icc (0:ℝ) 1, f y = y → y = x := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S zero_le_one hcont hd
  obtain ⟨x, hx, hfx, huniq⟩ :=
    Chapter11.problem37 hg hgd hne (fun y hy => by rw [hgf y hy]; exact hmaps y hy)
  refine ⟨x, hx, by rw [← hgf x hx]; exact hfx, fun y hy hfy => ?_⟩
  exact huniq y hy (by rw [hgf y hy]; exact hfy)

/-- Problem 46 with Spivak's hypothesis. -/
theorem problem46_S {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIccS f a b) (hgc : ContinuousOnIccS g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (g' x))
    (hgab : g b ≠ g a) (hne : ∀ x ∈ Ioo a b, ¬ (f' x = 0 ∧ g' x = 0)) :
    ∃ x ∈ Ioo a b, (f b - f a) / (g b - g a) = f' x / g' x := by
  obtain ⟨F, hF, hFf, hFd⟩ := extend_S hab.le hfc hfd
  obtain ⟨G, hG, hGg, hGd⟩ := extend_S hab.le hgc hgd
  have ea : F a = f a := hFf a ⟨le_rfl, hab.le⟩
  have eb : F b = f b := hFf b ⟨hab.le, le_rfl⟩
  have ga : G a = g a := hGg a ⟨le_rfl, hab.le⟩
  have gb : G b = g b := hGg b ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, h⟩ := Chapter11.problem46 hab hF hG hFd hGd (by rw [ga, gb]; exact hgab) hne
  exact ⟨x, hx, by rwa [ea, eb, ga, gb] at h⟩

/-- Problem 47 with Spivak's hypothesis. -/
theorem problem47_S {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOnIccS f a b) (hgc : ContinuousOnIccS g a b)
    (hfd : ∀ x ∈ Ioo a b, HasDerivAtPoint f x (f' x))
    (hgd : ∀ x ∈ Ioo a b, HasDerivAtPoint g x (g' x)) (hg' : ∀ x ∈ Ioo a b, g' x ≠ 0) :
    ∃ x ∈ Ioo a b, f' x / g' x = (f x - f a) / (g b - g x) := by
  obtain ⟨F, hF, hFf, hFd⟩ := extend_S hab.le hfc hfd
  obtain ⟨G, hG, hGg, hGd⟩ := extend_S hab.le hgc hgd
  obtain ⟨x, hx, h⟩ := Chapter11.problem47 hab hF hG hFd hGd hg'
  refine ⟨x, hx, ?_⟩
  rwa [hFf a ⟨le_rfl, hab.le⟩, hGg b ⟨hab.le, le_rfl⟩, hFf x ⟨hx.1.le, hx.2.le⟩,
    hGg x ⟨hx.1.le, hx.2.le⟩] at h

/-- Problem 65(a) with Spivak's hypothesis: continuous on `[0, 1]` (Spivak's sense)
and increasing at every point of `[0, 1]` implies increasing on `[0, 1]`.  Since
`IncreasingAt` is a two-sided condition it cannot be transported to an extension,
so Spivak's proof (the minimum of `f` on `[b, c]` must be at `b`) is redone here
using the Spivak-form of Theorem 7-7 (`Chapter07.theorem7_S`). -/
theorem problem65_a_S {f : ℝ → ℝ} (hcont : ContinuousOnIccS f 0 1)
    (hinc : ∀ a ∈ Icc (0:ℝ) 1, IncreasingAt f a) :
    ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b < c → f b < f c := by
  have hle : ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b ≤ c → f b ≤ f c := by
    intro b hb c hc hbc
    rcases eq_or_lt_of_le hbc with rfl | hbc'
    · exact le_rfl
    obtain ⟨m, hm, hmin⟩ := Chapter07.theorem7_S hbc (contS_restrict hcont hb hc hbc')
    rcases eq_or_lt_of_le hm.1 with hmb | hmb
    · rw [hmb]; exact hmin c ⟨hbc, le_rfl⟩
    · exfalso
      obtain ⟨δ, hδ, -, hleft⟩ := hinc m ⟨le_trans hb.1 hmb.le, le_trans hm.2 hc.2⟩
      set x := max (m - δ / 2) ((b + m) / 2) with hx
      have hx1 : m - δ < x := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hx2 : x < m := max_lt (by linarith) (by linarith)
      have hxb : b ≤ x := le_trans (by linarith) (le_max_right _ _)
      have := hleft x hx1 hx2
      have := hmin x ⟨hxb, by linarith [hm.2]⟩
      linarith
  intro b hb c hc hbc
  obtain ⟨δ, hδ, hright, -⟩ := hinc b hb
  set x := min (b + δ / 2) ((b + c) / 2) with hx
  have hx1 : b < x := lt_min (by linarith) (by linarith)
  have hx2 : x < b + δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hxc : x ≤ c := le_trans (min_le_right _ _) (by linarith)
  have h1 := hright x hx1 hx2
  have h2 := hle x ⟨by linarith [hb.1], by linarith [hc.2]⟩ c hc hxc
  linarith

/-- Problem 65(e) with Spivak's hypothesis: continuous on `[0, 1]` with `f' > 0`
throughout `[0, 1]` gives increasing on `[0, 1]`, without the Mean Value Theorem. -/
theorem problem65_e_S {f f' : ℝ → ℝ} (hcont : ContinuousOnIccS f 0 1)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, HasDerivAtPoint f a (f' a)) (hpos : ∀ a ∈ Icc (0:ℝ) 1, 0 < f' a) :
    ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1, b < c → f b < f c :=
  problem65_a_S hcont (fun a ha => problem65_d (hd a ha) (hpos a ha))

/-- Problem 65(f) with Spivak's hypothesis: continuous on `[0, 1]` with `f' = 0` on
`(0, 1)` gives `f(0) = f(1)`. -/
theorem problem65_f_S {f : ℝ → ℝ} (hcont : ContinuousOnIccS f 0 1)
    (hd : ∀ a ∈ Ioo (0:ℝ) 1, HasDerivAtPoint f a 0) : f 0 = f 1 := by
  obtain ⟨g, hg, hgf, hgd⟩ := extend_S (f' := fun _ => 0) zero_le_one hcont hd
  have := Chapter11.problem65_f hg hgd
  rwa [hgf 0 ⟨le_rfl, zero_le_one⟩, hgf 1 ⟨zero_le_one, le_rfl⟩] at this

/-- A function continuous on `[a, b]` in Spivak's sense and taking only countably
many values there is constant. -/
theorem pB_const_of_countable_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOnIccS f a b) (hc : (f '' Icc a b).Countable) :
    ∀ x ∈ Icc a b, f x = f a := by
  obtain ⟨g, hg, hgf⟩ := Chapter06.continuousOnIcc_of_S hab hcont
  have himg : g '' Icc a b = f '' Icc a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hgf x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hgf x hx⟩
  have := pB_const_of_countable hg (by rw [himg]; exact hc)
  intro x hx
  rw [← hgf x hx, ← hgf a ⟨le_rfl, hab⟩]
  exact this x hx

/-- Problem 66(a) with Spivak's hypothesis: if every point of `[a, b]` is a local
maximum point for `f` on `[a, b]`, then `f` is constant there. -/
theorem problem66_a_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIccS f a b)
    (hmax : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  pB_const_of_countable_S hab hcont (pB_countable_values fun x hx => Or.inl (hmax x hx))

/-- Problem 66(a) with Spivak's hypothesis, the local-minimum version. -/
theorem problem66_a_min_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIccS f a b)
    (hmin : ∀ x ∈ Icc a b, IsLocalMinPoint f (Icc a b) x) : ∀ x ∈ Icc a b, f x = f a :=
  pB_const_of_countable_S hab hcont (pB_countable_values fun x hx => Or.inr (hmin x hx))

/-- Problem 66(b) with Spivak's hypothesis: if every point of `[a, b]` is a local
maximum or a local minimum point, then `f` is constant there. -/
theorem problem66_b_S {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOnIccS f a b)
    (hext : ∀ x ∈ Icc a b, IsLocalMaxPoint f (Icc a b) x ∨ IsLocalMinPoint f (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a :=
  pB_const_of_countable_S hab hcont (pB_countable_values hext)

end Chapter11
end Spivak
