/-
# Spivak, *Calculus*, Chapter 13: Problems

All integrals are the Darboux integral of `Chapter13`, built from lower and upper
sums; nothing here uses Mathlib's integral.
-/
import SpivakCalculus.Chapter13

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter13

open Set
open scoped Pointwise

/-! ## Problems 1–4: `∫ xᵖ dx` -/

/-- For `0 ≤ x < y`: `xᵖ(y - x) ≤ (yᵖ⁺¹ - xᵖ⁺¹)/(p+1) ≤ yᵖ(y - x)`. -/
theorem pow_bounds (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x ^ p * (y - x) ≤ y ^ (p + 1) / (p + 1) - x ^ (p + 1) / (p + 1) ∧
      y ^ (p + 1) / (p + 1) - x ^ (p + 1) / (p + 1) ≤ y ^ p * (y - x) := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have hsum := geom_sum₂_mul y x (p + 1)
  have hterm : ∀ i ∈ Finset.range (p + 1),
      x ^ p ≤ y ^ i * x ^ (p + 1 - 1 - i) ∧ y ^ i * x ^ (p + 1 - 1 - i) ≤ y ^ p := by
    intro i hi
    have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : p + 1 - 1 - i = p - i := by omega
    rw [e]
    constructor
    · calc x ^ p = x ^ i * x ^ (p - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ y ^ i * x ^ (p - i) := by gcongr
    · calc y ^ i * x ^ (p - i) ≤ y ^ i * y ^ (p - i) := by gcongr
        _ = y ^ p := by rw [← pow_add]; congr 1; omega
  have hlo : (p + 1 : ℝ) * x ^ p ≤ ∑ i ∈ Finset.range (p + 1), y ^ i * x ^ (p + 1 - 1 - i) := by
    have := Finset.sum_le_sum fun i hi => (hterm i hi).1
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  have hhi : ∑ i ∈ Finset.range (p + 1), y ^ i * x ^ (p + 1 - 1 - i) ≤ (p + 1 : ℝ) * y ^ p := by
    have := Finset.sum_le_sum fun i hi => (hterm i hi).2
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  have hyx : 0 ≤ y - x := by linarith
  have hp : (0:ℝ) < p + 1 := by positivity
  rw [← sub_div, ← hsum]
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

/-- Problems 1, 2, 3(b) and 4(c): `∫ₐᵇ xᵖ dx = (bᵖ⁺¹ - aᵖ⁺¹)/(p + 1)` for `0 ≤ a < b`. -/
theorem integral_pow (p : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Integrable (fun x => x ^ p) a b ∧
      integral (fun x => x ^ p) a b = b ^ (p + 1) / (p + 1) - a ^ (p + 1) / (p + 1) := by
  have hint := theorem3 hab (Chapter07.contOn_of_cont (continuous_pow p) a b)
  exact ⟨hint, integral_eq_of_bounds (G := fun x => x ^ (p + 1) / (p + 1)) hab hint
    fun x y hx hxy _ => pow_bounds p (ha.trans hx) hxy⟩

theorem problem1 {b : ℝ} (hb : 0 < b) : integral (fun x => x ^ 3) 0 b = b ^ 4 / 4 := by
  rw [(integral_pow 3 le_rfl hb).2]; norm_num

theorem problem2 {b : ℝ} (hb : 0 < b) : integral (fun x => x ^ 4) 0 b = b ^ 5 / 5 := by
  rw [(integral_pow 4 le_rfl hb).2]; norm_num

/-! ## Problems 9, 10, 12, 13 -/

/-- Problem 9: `∫ₐᵇ (∫_c^d f(x) g(y) dy) dx = (∫ₐᵇ f)(∫_c^d g)`. -/
theorem problem9 {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : Integrable f a b) (hg : Integrable g c d) :
    integral (fun x => integral (fun y => f x * g y) c d) a b =
      integral f a b * integral g c d := by
  have inner : (fun x => integral (fun y => f x * g y) c d) =
      fun x => integral g c d * f x := by
    funext x; rw [(theorem6 hcd hg (f x)).2, mul_comm]
  rw [inner, (theorem6 hab hf _).2, mul_comm]

/-- Problem 10: `m'ᵢ + m''ᵢ ≤ mᵢ`. -/
theorem problem10 {f g : ℝ → ℝ} {a b x y : ℝ} (hf : BddOn f a b) (hg : BddOn g a b)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    infOn f x y + infOn g x y ≤ infOn (fun z => f z + g z) x y :=
  le_infOn hxy fun z hz => add_le_add (infOn_le hf hx hy hz) (infOn_le hg hx hy hz)

/-- Problem 12. -/
theorem problem12 {f : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hf : Integrable f a d) : Integrable f b c :=
  integrable_sub hf hab.le hbc hcd.le

/-- Problem 13(a). -/
theorem problem13_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) : 0 ≤ integral f a b := by
  obtain ⟨M, hM⟩ := hf.1
  have := (theorem7 hab hf h0 (fun x hx => (le_abs_self _).trans (hM x hx))).1
  simpa using this

/-- Problem 13(b). -/
theorem problem13_b {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hg : Integrable g a b) (hle : ∀ x ∈ Icc a b, g x ≤ f x) : integral g a b ≤ integral f a b := by
  obtain ⟨hint', hval'⟩ := theorem6 hab hg (-1)
  obtain ⟨hint, hval⟩ := theorem5 hab hf hint'
  have := problem13_a hab hint (fun x hx => by
    have := hle x hx; show 0 ≤ f x + -1 * g x; linarith)
  rw [hval, hval'] at this
  linarith

/-! ## Problem 11(a) -/

theorem infOn_of_const {f : ℝ → ℝ} {x y c : ℝ} (hxy : x ≤ y) (h : ∀ z ∈ Icc x y, f z = c) :
    infOn f x y = c ∧ supOn f x y = c := by
  have : f '' Icc x y = {c} := by
    ext w
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact h z hz
    · rintro rfl; exact ⟨x, ⟨le_rfl, hxy⟩, h x ⟨le_rfl, hxy⟩⟩
  simp [infOn, supOn, this]

/-- Problem 11(a): every lower sum equals every upper sum exactly for the functions
that are constant on `[a, b]`. -/
theorem problem11_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : BddOn f a b) :
    (∀ P Q, IsPartition P a b → IsPartition Q a b → lowerSum f P = upperSum f Q) ↔
      ∃ c, ∀ x ∈ Icc a b, f x = c := by
  constructor
  · intro h
    have hP := isPartition_pair hab.le
    have e := h _ _ hP hP
    have hne : a ≠ b := hab.ne
    have hl : lowerSum f {a, b} = infOn f a b * (b - a) := by
      unfold lowerSum
      rw [show pts {a, b} = [a, b] from pts_eq_of (by simp [hab]) (by simp [hne]; rfl)]
      simp
    have hu : upperSum f {a, b} = supOn f a b * (b - a) := by
      unfold upperSum
      rw [show pts {a, b} = [a, b] from pts_eq_of (by simp [hab]) (by simp [hne]; rfl)]
      simp
    rw [hl, hu] at e
    have heq : infOn f a b = supOn f a b := mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) e
    refine ⟨infOn f a b, fun x hx => le_antisymm ?_ (infOn_le hf le_rfl le_rfl hx)⟩
    rw [heq]; exact le_supOn hf le_rfl le_rfl hx
  · rintro ⟨c, hc⟩ P Q hP hQ
    have hsum : ∀ R, IsPartition R a b →
        lowerSum f R = c * (b - a) ∧ upperSum f R = c * (b - a) := fun R hR => by
      constructor
      · unfold lowerSum
        rw [chainSum_congr_on (ψ := fun x y => c * (y - x)) (fun x y hx hxy hy => by
          rw [(infOn_of_const hxy.le fun z hz => hc z ⟨hx.trans hz.1, hz.2.trans hy⟩).1])
          _ (pts_pairwise R) (pts_sub hR), chainSum_width hR]
      · unfold upperSum
        rw [chainSum_congr_on (ψ := fun x y => c * (y - x)) (fun x y hx hxy hy => by
          rw [(infOn_of_const hxy.le fun z hz => hc z ⟨hx.trans hz.1, hz.2.trans hy⟩).2])
          _ (pts_pairwise R) (pts_sub hR), chainSum_width hR]
    rw [(hsum P hP).1, (hsum Q hQ).2]

/-! ## Problems 14–16: changes of variable -/

section Affine
variable {α β : ℝ}

theorem image_affine_Icc (hα : 0 < α) (x y : ℝ) :
    (fun t => α * t + β) '' Icc x y = Icc (α * x + β) (α * y + β) := by
  ext z
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨(z - β) / α, ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ hα]; linarith
    · rw [div_le_iff₀ hα]; linarith

theorem chainSum_map (φ : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (l : List ℝ) :
    chainSum φ (l.map T) = chainSum (fun x y => φ (T x) (T y)) l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y r => simp only [List.map_cons, chainSum_cons_cons] at ih ⊢; rw [ih]

theorem affine_strictMono (hα : 0 < α) : StrictMono (fun t => α * t + β) := fun x y h => by
  simp only; nlinarith

theorem pts_image_affine (hα : 0 < α) (P : Finset ℝ) :
    pts (P.image (fun t => α * t + β)) = (pts P).map (fun t => α * t + β) := by
  apply pts_eq_of
  · exact List.pairwise_map.mpr ((pts_pairwise P).imp fun h => affine_strictMono hα h)
  · rw [Finset.image_val, Multiset.dedup_eq_self.mpr, ← Multiset.map_coe]
    · unfold pts; rw [Finset.sort_eq]
    · exact Multiset.Nodup.map (affine_strictMono hα).injective P.nodup

theorem isPartition_image_affine (hα : 0 < α) {P : Finset ℝ} {a b : ℝ} (hP : IsPartition P a b) :
    IsPartition (P.image (fun t => α * t + β)) (α * a + β) (α * b + β) :=
  ⟨Finset.mem_image_of_mem _ hP.left, Finset.mem_image_of_mem _ hP.right, fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := hP.sub x hx
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩⟩

theorem sums_image_affine (hα : 0 < α) (f : ℝ → ℝ) (P : Finset ℝ) :
    lowerSum f (P.image (fun t => α * t + β)) = α * lowerSum (fun t => f (α * t + β)) P ∧
      upperSum f (P.image (fun t => α * t + β)) = α * upperSum (fun t => f (α * t + β)) P := by
  have hinf : ∀ x y, infOn f (α * x + β) (α * y + β) = infOn (fun t => f (α * t + β)) x y :=
    fun x y => by unfold infOn; rw [← image_affine_Icc hα, image_image]
  have hsup : ∀ x y, supOn f (α * x + β) (α * y + β) = supOn (fun t => f (α * t + β)) x y :=
    fun x y => by unfold supOn; rw [← image_affine_Icc hα, image_image]
  unfold lowerSum upperSum
  rw [pts_image_affine hα, chainSum_map, chainSum_map, ← chainSum_mul, ← chainSum_mul]
  constructor <;> refine chainSum_congr (fun x y => ?_) _
  · rw [hinf]; ring
  · rw [hsup]; ring

/-- The change of variables `x = αt + β` (`α > 0`):
`∫_{αa+β}^{αb+β} f = α ∫ₐᵇ f(αt + β) dt`. -/
theorem integral_affine (hα : 0 < α) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Integrable (fun t => f (α * t + β)) a b) :
    Integrable f (α * a + β) (α * b + β) ∧
      integral f (α * a + β) (α * b + β) = α * integral (fun t => f (α * t + β)) a b := by
  set T := fun t => α * t + β with hT
  set S := fun z => α⁻¹ * z + (-β / α) with hS
  have hTS : ∀ z, T (S z) = z := fun z => by simp only [hT, hS]; field_simp; ring
  have hab' : α * a + β < α * b + β := by nlinarith
  -- every partition of `[Ta, Tb]` is the image of one of `[a, b]`
  have hpre : ∀ Q, IsPartition Q (α * a + β) (α * b + β) →
      ∃ P, IsPartition P a b ∧ Q = P.image T := by
    intro Q hQ
    have hSp : IsPartition (Q.image S) a b := by
      have := isPartition_image_affine (β := -β / α) (inv_pos.mpr hα) hQ
      convert this using 1 <;> field_simp <;> ring
    refine ⟨Q.image S, hSp, ?_⟩
    rw [Finset.image_image]
    ext z
    simp only [Finset.mem_image, Function.comp]
    constructor
    · intro hz; exact ⟨z, hz, hTS z⟩
    · rintro ⟨w, hw, rfl⟩; rw [hTS]; exact hw
  have hbdd : BddOn f (α * a + β) (α * b + β) := by
    obtain ⟨M, hM⟩ := hf.1
    refine ⟨M, fun z hz => ?_⟩
    have := hM (S z) ⟨?_, ?_⟩
    · have e := hTS z
      simp only [hT] at e
      have h2 : |f (α * S z + β)| ≤ M := this
      rw [e] at h2; exact h2
    · simp only [hS]; rw [← sub_nonneg]
      have : α⁻¹ * z + -β / α - a = (z - (α * a + β)) / α := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith [hz.1]) hα.le
    · simp only [hS]; rw [← sub_nonneg]
      have : b - (α⁻¹ * z + -β / α) = ((α * b + β) - z) / α := by field_simp; ring
      rw [this]; exact div_nonneg (by linarith [hz.2]) hα.le
  have hint : Integrable f (α * a + β) (α * b + β) := (theorem2 hbdd hab'.le).mpr fun ε hε => by
    obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf (ε / α) (by positivity)
    refine ⟨P.image T, isPartition_image_affine hα hP, ?_⟩
    rw [(sums_image_affine hα f P).1, (sums_image_affine hα f P).2, ← mul_sub]
    calc α * (upperSum (fun t => f (α * t + β)) P - lowerSum (fun t => f (α * t + β)) P)
        < α * (ε / α) := by gcongr
      _ = ε := by field_simp
  refine ⟨hint, (integral_unique hint hab' fun Q hQ => ?_).symm⟩
  obtain ⟨P, hP, rfl⟩ := hpre Q hQ
  rw [(sums_image_affine hα f P).1, (sums_image_affine hα f P).2]
  exact ⟨mul_le_mul_of_nonneg_left (lower_le_integral hf hab hP) hα.le,
    mul_le_mul_of_nonneg_left (integral_le_upper hf hab hP) hα.le⟩

end Affine

/-- Problem 14: `∫ₐᵇ f(x) dx = ∫_{a+c}^{b+c} f(x - c) dx`. -/
theorem problem14 {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hf : Integrable f a b) :
    integral f a b = integral (fun x => f (x - c)) (a + c) (b + c) := by
  have h := integral_affine (α := 1) (β := c) one_pos (f := fun x => f (x - c)) hab
    (by simpa using hf)
  simp only [one_mul, add_sub_cancel_right] at h
  rw [h.2]

/-- Problem 16: `∫_{ca}^{cb} f(t) dt = c ∫ₐᵇ f(ct) dt` for `c > 0`. -/
theorem problem16 {f : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c) (hab : a < b)
    (hf : Integrable (fun t => f (c * t)) a b) :
    integral f (c * a) (c * b) = c * integral (fun t => f (c * t)) a b := by
  have h := integral_affine (β := 0) hc (f := f) hab (by simpa using hf)
  simp only [add_zero] at h
  exact h.2

theorem contOn_inv {a b : ℝ} (ha : 0 < a) : Chapter07.ContinuousOnIcc (fun t => 1 / t) a b :=
  fun x hx => Bridge.of_continuousAt
    (continuousAt_const.div continuousAt_id (ne_of_gt (ha.trans_le hx.1)))

/-- Problem 15: `∫₁ᵃ 1/t + ∫₁ᵇ 1/t = ∫₁ᵃᵇ 1/t` (for `a, b > 1`). -/
theorem problem15 {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    integral (fun t => 1 / t) 1 a + integral (fun t => 1 / t) 1 b =
      integral (fun t => 1 / t) 1 (a * b) := by
  have hab : b < a * b := by nlinarith
  have hsplit := (theorem4_restrict hb hab (theorem3 (hb.trans hab) (contOn_inv one_pos))).2.2
  have hscale := problem16 (f := fun t => 1 / t) (c := b) (by linarith) ha
    (theorem3 ha (fun x hx => by
      have := contOn_inv (a := b * 1) (b := b * a) (by linarith) (b * x)
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      exact Chapter06.theorem2 (Bridge.of_continuousAt (continuousAt_const.mul continuousAt_id))
        this))
  have hmul : (fun t => 1 / (b * t)) = fun t => b⁻¹ * (1 / t) := by
    funext t; field_simp
  rw [mul_one, show b * a = a * b by ring] at hscale
  rw [hmul, (theorem6 ha (theorem3 ha (contOn_inv one_pos)) b⁻¹).2] at hscale
  rw [hsplit, hscale]
  field_simp
  ring

/-! ## Problem 20: monotone functions are integrable -/

section Monotone
variable {f : ℝ → ℝ} {a b : ℝ}

theorem infOn_monotone (hf : MonotoneOn f (Icc a b)) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b) : infOn f x y = f x ∧ supOn f x y = f y := by
  have hI : ∀ z ∈ Icc x y, z ∈ Icc a b := fun z hz => ⟨hx.trans hz.1, hz.2.trans hy⟩
  constructor
  · apply IsLeast.csInf_eq
    refine ⟨⟨x, ⟨le_rfl, hxy⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hf (hI x ⟨le_rfl, hxy⟩) (hI z hz) hz.1
  · apply IsGreatest.csSup_eq
    refine ⟨⟨y, ⟨hxy, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hf (hI z hz) (hI y ⟨hxy, le_rfl⟩) hz.2

theorem bddOn_monotone (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) : BddOn f a b :=
  ⟨max |f a| |f b|, fun x hx => by
    have h1 := hf ⟨le_rfl, hab⟩ hx hx.1
    have h2 := hf hx ⟨hab, le_rfl⟩ hx.2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (f a), le_max_left |f a| |f b|]
    · linarith [le_abs_self (f b), le_max_right |f a| |f b|]⟩

/-- Problem 20(a): `L(f, P) = ∑ f(tᵢ₋₁)(tᵢ - tᵢ₋₁)` and `U(f, P) = ∑ f(tᵢ)(tᵢ - tᵢ₋₁)`. -/
theorem problem20_a (hf : MonotoneOn f (Icc a b)) {P : Finset ℝ} (hP : IsPartition P a b) :
    lowerSum f P = chainSum (fun x y => f x * (y - x)) (pts P) ∧
      upperSum f P = chainSum (fun x y => f y * (y - x)) (pts P) := by
  constructor
  · unfold lowerSum
    exact chainSum_congr_on (fun x y hx hxy hy => by rw [(infOn_monotone hf hx hxy.le hy).1])
      _ (pts_pairwise P) (pts_sub hP)
  · unfold upperSum
    exact chainSum_congr_on (fun x y hx hxy hy => by rw [(infOn_monotone hf hx hxy.le hy).2])
      _ (pts_pairwise P) (pts_sub hP)

/-- Problem 20(b): for the partition into `n` equal pieces of length `δ`,
`U(f, P) - L(f, P) = δ (f(b) - f(a))`. -/
theorem problem20_b (hf : MonotoneOn f (Icc a b)) (hab : a < b) {n : ℕ} (hn : 0 < n) :
    upperSum f (unifPart a b n) - lowerSum f (unifPart a b n) = (b - a) / n * (f b - f a) := by
  have hP := isPartition_unif hab hn
  obtain ⟨hl, hu⟩ := problem20_a hf hP
  rw [hl, hu, chainSum_unif _ hab hn, chainSum_unif _ hab hn, ← Finset.sum_sub_distrib]
  set t := fun i : ℕ => a + i * ((b - a) / n)
  have e : ∀ i ∈ Finset.range n,
      f (a + (i + 1 : ℕ) * ((b - a) / n)) * (a + (i + 1 : ℕ) * ((b - a) / n) - (a + i * ((b - a) / n))) -
        f (a + i * ((b - a) / n)) * (a + (i + 1 : ℕ) * ((b - a) / n) - (a + i * ((b - a) / n))) =
      (b - a) / n * (f (t (i + 1)) - f (t i)) := fun i _ => by
    simp only [t]; push_cast; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_range_sub (fun i => f (t i))]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [t, Nat.cast_zero, zero_mul, add_zero]
  congr 3
  field_simp; ring

/-- Problem 20(c): a nondecreasing function is integrable. -/
theorem problem20_c (hf : MonotoneOn f (Icc a b)) (hab : a < b) : Integrable f a b := by
  have hbdd := bddOn_monotone hf hab.le
  refine (theorem2 hbdd hab.le).mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) * (f b - f a) / ε)
  have hfab : f a ≤ f b := hf ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hnpos
  refine ⟨_, isPartition_unif hab hn0, ?_⟩
  rw [problem20_b hf hab hn0, div_mul_eq_mul_div, div_lt_iff₀ hnpos]
  rw [div_lt_iff₀ hε] at hn
  linarith

end Monotone

/-! ## Linear combinations, `|f|`, `max`, `min`, products (Problems 36–38) -/

section Algebra
variable {f g : ℝ → ℝ} {a b : ℝ}

/-- `U(f, P) - L(f, P) = ∑ (Mᵢ - mᵢ)(tᵢ - tᵢ₋₁)`. -/
theorem gap_eq (f : ℝ → ℝ) (P : Finset ℝ) :
    upperSum f P - lowerSum f P =
      chainSum (fun x y => (supOn f x y - infOn f x y) * (y - x)) (pts P) := by
  unfold upperSum lowerSum
  rw [sub_eq_add_neg, ← chainSum_neg, ← chainSum_add]
  exact chainSum_congr (fun x y => by ring) _

theorem supOn_sub_infOn_le' {x y η : ℝ} (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, ∀ w ∈ Icc x y, f z - f w ≤ η) : supOn f x y - infOn f x y ≤ η := by
  have : supOn f x y ≤ infOn f x y + η := by
    apply supOn_le hxy
    intro z hz
    have : f z - η ≤ infOn f x y := le_infOn hxy fun w hw => by linarith [h z hz w hw]
    linarith
  linarith

theorem integrable_add (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    Integrable (fun x => f x + g x) a b := (theorem5 hab hf hg).1

theorem integrable_smul (hab : a < b) (hf : Integrable f a b) (c : ℝ) :
    Integrable (fun x => c * f x) a b := (theorem6 hab hf c).1

theorem integrable_congr {f g : ℝ → ℝ} (h : f = g) (hf : Integrable f a b) : Integrable g a b :=
  h ▸ hf

theorem integrable_sub_fun (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    Integrable (fun x => f x - g x) a b :=
  integrable_congr (by funext x; ring) (integrable_add hab hf (integrable_smul hab hg (-1)))

theorem integral_sub_fun (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    integral (fun x => f x - g x) a b = integral f a b - integral g a b := by
  have e : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  rw [e, (theorem5 hab hf (integrable_smul hab hg (-1))).2, (theorem6 hab hg (-1)).2]; ring

/-- Problem 36(a): `M'ᵢ - m'ᵢ ≤ Mᵢ - mᵢ` for `|f|`. -/
theorem problem36_a (hf : BddOn f a b) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    supOn (fun z => |f z|) x y - infOn (fun z => |f z|) x y ≤ supOn f x y - infOn f x y := by
  apply supOn_sub_infOn_le' hxy
  intro z hz w hw
  have h1 := le_supOn hf hx hy hz
  have h2 := infOn_le hf hx hy hw
  have h3 := le_supOn hf hx hy hw
  have h4 := infOn_le hf hx hy hz
  calc |f z| - |f w| ≤ |f z - f w| := abs_sub_abs_le_abs_sub _ _
    _ ≤ supOn f x y - infOn f x y := abs_le.mpr ⟨by linarith, by linarith⟩

/-- Problem 36(b): if `f` is integrable, so is `|f|`. -/
theorem problem36_b (hab : a < b) (hf : Integrable f a b) : Integrable (fun x => |f x|) a b := by
  have hbdd : BddOn (fun x => |f x|) a b := by
    obtain ⟨M, hM⟩ := hf.1; exact ⟨M, fun x hx => by rw [abs_abs]; exact hM x hx⟩
  refine (theorem2 hbdd hab.le).mpr fun ε hε => ?_
  obtain ⟨P, hP, hPε⟩ := (theorem2 hf.1 hab.le).mp hf ε hε
  refine ⟨P, hP, lt_of_le_of_lt ?_ hPε⟩
  rw [gap_eq, gap_eq]
  exact chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
    (problem36_a hf.1 hx hxy.le hy) (by linarith)) _ (pts_pairwise P) (pts_sub hP)

/-- Problem 36(c). -/
theorem problem36_c (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    Integrable (fun x => max (f x) (g x)) a b ∧ Integrable (fun x => min (f x) (g x)) a b := by
  have hd := problem36_b hab (integrable_sub_fun hab hf hg)
  have hs := integrable_add hab hf hg
  constructor
  · refine integrable_congr ?_ (integrable_smul hab (integrable_add hab hs hd) (1 / 2))
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  · refine integrable_congr ?_ (integrable_smul hab (integrable_sub_fun hab hs hd) (1 / 2))
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- Problem 36(d): `f` is integrable iff its positive and negative parts are. -/
theorem problem36_d (hab : a < b) :
    Integrable f a b ↔ Integrable (fun x => max (f x) 0) a b ∧ Integrable (fun x => min (f x) 0) a b := by
  have h0 : Integrable (fun _ => (0:ℝ)) a b := (integral_const hab 0).1
  constructor
  · intro hf
    exact ⟨(problem36_c hab hf h0).1, (problem36_c hab hf h0).2⟩
  · rintro ⟨h1, h2⟩
    refine integrable_congr ?_ (integrable_add hab h1 h2)
    funext x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring

/-- Problem 37: `|∫ₐᵇ f| ≤ ∫ₐᵇ |f|`. -/
theorem problem37 (hab : a < b) (hf : Integrable f a b) :
    |integral f a b| ≤ integral (fun x => |f x|) a b := by
  have habs := problem36_b hab hf
  have h1 := problem13_b hab habs hf (fun x _ => le_abs_self (f x))
  have hneg := theorem6 hab habs (-1)
  have h2 := problem13_b hab hf hneg.1 (fun x _ => by show -1 * |f x| ≤ f x; linarith [neg_abs_le (f x)])
  rw [hneg.2] at h2
  rw [abs_le]; constructor <;> linarith

/-- Problem 38: the product of integrable functions is integrable. -/
theorem problem38 (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    Integrable (fun x => f x * g x) a b := by
  obtain ⟨M₁, hM₁⟩ := hf.1
  obtain ⟨M₂, hM₂⟩ := hg.1
  set K := max M₁ M₂
  have hK0 : 0 ≤ K := ((abs_nonneg _).trans (hM₁ a ⟨le_rfl, hab.le⟩)).trans (le_max_left _ _)
  have hfK : ∀ x ∈ Icc a b, |f x| ≤ K := fun x hx => (hM₁ x hx).trans (le_max_left _ _)
  have hgK : ∀ x ∈ Icc a b, |g x| ≤ K := fun x hx => (hM₂ x hx).trans (le_max_right _ _)
  have hbdd : BddOn (fun x => f x * g x) a b := ⟨K * K, fun x hx => by
    rw [abs_mul]; exact mul_le_mul (hfK x hx) (hgK x hx) (abs_nonneg _) hK0⟩
  -- (b), (c): `Mᵢ - mᵢ ≤ K (M''ᵢ - m''ᵢ) + K (M'ᵢ - m'ᵢ)`
  have hloc : ∀ x y, a ≤ x → x < y → y ≤ b →
      (supOn (fun x => f x * g x) x y - infOn (fun x => f x * g x) x y) * (y - x) ≤
        K * ((supOn g x y - infOn g x y) * (y - x)) + K * ((supOn f x y - infOn f x y) * (y - x)) := by
    intro x y hx hxy hy
    have hI : ∀ z ∈ Icc x y, z ∈ Icc a b := fun z hz => ⟨hx.trans hz.1, hz.2.trans hy⟩
    have : supOn (fun x => f x * g x) x y - infOn (fun x => f x * g x) x y ≤
        K * (supOn g x y - infOn g x y) + K * (supOn f x y - infOn f x y) := by
      apply supOn_sub_infOn_le' hxy.le
      intro z hz w hw
      have dg : |g z - g w| ≤ supOn g x y - infOn g x y := abs_le.mpr
        ⟨by linarith [le_supOn hg.1 hx hy hw, infOn_le hg.1 hx hy hz],
         by linarith [le_supOn hg.1 hx hy hz, infOn_le hg.1 hx hy hw]⟩
      have df : |f z - f w| ≤ supOn f x y - infOn f x y := abs_le.mpr
        ⟨by linarith [le_supOn hf.1 hx hy hw, infOn_le hf.1 hx hy hz],
         by linarith [le_supOn hf.1 hx hy hz, infOn_le hf.1 hx hy hw]⟩
      calc f z * g z - f w * g w = f z * (g z - g w) + g w * (f z - f w) := by ring
        _ ≤ |f z * (g z - g w)| + |g w * (f z - f w)| :=
          (le_abs_self _).trans (abs_add_le _ _)
        _ = |f z| * |g z - g w| + |g w| * |f z - f w| := by rw [abs_mul, abs_mul]
        _ ≤ K * (supOn g x y - infOn g x y) + K * (supOn f x y - infOn f x y) := by
          gcongr
          · exact hfK z (hI z hz)
          · exact hgK w (hI w hw)
    have hyx : 0 ≤ y - x := by linarith
    nlinarith
  have hgap : ∀ P, IsPartition P a b → upperSum (fun x => f x * g x) P - lowerSum (fun x => f x * g x) P
      ≤ K * (upperSum g P - lowerSum g P) + K * (upperSum f P - lowerSum f P) := by
    intro P hP
    rw [gap_eq, gap_eq, gap_eq, ← chainSum_mul, ← chainSum_mul, ← chainSum_add]
    exact chainSum_le hloc _ (pts_pairwise P) (pts_sub hP)
  refine (theorem2 hbdd hab.le).mpr fun ε hε => ?_
  have hε' : 0 < ε / (2 * (K + 1)) := by positivity
  obtain ⟨P₁, hP₁, h₁⟩ := (theorem2 hf.1 hab.le).mp hf _ hε'
  obtain ⟨P₂, hP₂, h₂⟩ := (theorem2 hg.1 hab.le).mp hg _ hε'
  have hP := isPartition_union hP₁ hP₂
  have r1 := lemma_refine hf.1 hP₁ hP Finset.subset_union_left
  have r2 := lemma_refine hg.1 hP₂ hP Finset.subset_union_right
  refine ⟨_, hP, lt_of_le_of_lt (hgap _ hP) ?_⟩
  have gf : upperSum f (P₁ ∪ P₂) - lowerSum f (P₁ ∪ P₂) < ε / (2 * (K + 1)) := by linarith
  have gg : upperSum g (P₁ ∪ P₂) - lowerSum g (P₁ ∪ P₂) < ε / (2 * (K + 1)) := by linarith
  have e : K * (ε / (2 * (K + 1))) + K * (ε / (2 * (K + 1))) < ε := by
    rw [← two_mul, ← mul_assoc, mul_comm 2 K, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  calc K * (upperSum g (P₁ ∪ P₂) - lowerSum g (P₁ ∪ P₂)) +
        K * (upperSum f (P₁ ∪ P₂) - lowerSum f (P₁ ∪ P₂))
      ≤ K * (ε / (2 * (K + 1))) + K * (ε / (2 * (K + 1))) := by gcongr
    _ < ε := e

/-- Problem 39: the Cauchy–Schwarz inequality `(∫fg)² ≤ ∫f² ∫g²`. -/
theorem problem39 (hab : a < b) (hf : Integrable f a b) (hg : Integrable g a b) :
    integral (fun x => f x * g x) a b ^ 2 ≤
      integral (fun x => f x * f x) a b * integral (fun x => g x * g x) a b := by
  have hff := problem38 hab hf hf
  have hfg := problem38 hab hf hg
  have hgg := problem38 hab hg hg
  set A := integral (fun x => f x * f x) a b
  set B := integral (fun x => f x * g x) a b
  set C := integral (fun x => g x * g x) a b
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * B) * t + C := by
    intro t
    have hu := integrable_sub_fun hab (integrable_smul hab hf t) hg
    have huu := problem38 hab hu hu
    have hpos := problem13_a hab huu (fun x _ => mul_self_nonneg _)
    have e : (fun x => (t * f x - g x) * (t * f x - g x)) =
        fun x => (t * t) * (f x * f x) + ((-2 * t) * (f x * g x) + g x * g x) := by
      funext x; ring
    rw [e] at hpos
    have h1 := theorem6 hab hff (t * t)
    have h2 := theorem6 hab hfg (-2 * t)
    have h3 := theorem5 hab h2.1 hgg
    have h4 := theorem5 hab h1.1 h3.1
    rw [h4.2, h1.2, h3.2, h2.2] at hpos
    linarith
  have := discrim_le_zero hquad
  unfold discrim at this
  nlinarith

/-- Problem 39(d), in the form valid on any interval: `(∫ₐᵇ f)² ≤ (b - a) ∫ₐᵇ f²`. -/
theorem problem39_d (hab : a < b) (hf : Integrable f a b) :
    integral f a b ^ 2 ≤ (b - a) * integral (fun x => f x * f x) a b := by
  have h1 := integral_const hab 1
  have := problem39 hab hf h1.1
  simp only [mul_one] at this
  rw [h1.2, one_mul] at this
  linarith

end Algebra

/-! ## Problem 23: the mean value theorem for integrals -/

/-- Problem 23(a). -/
theorem problem23_a {f : ℝ → ℝ} {a b m M : ℝ} (hab : a < b) (hf : Integrable f a b)
    (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    ∃ μ, m ≤ μ ∧ μ ≤ M ∧ integral f a b = (b - a) * μ := by
  obtain ⟨h1, h2⟩ := theorem7 hab hf hm hM
  have hba : 0 < b - a := by linarith
  refine ⟨integral f a b / (b - a), ?_, ?_, by field_simp⟩
  · rw [le_div_iff₀ hba]; linarith
  · rw [div_le_iff₀ hba]; linarith

/-- A continuous function on `[a, b]` takes every value between its minimum and maximum. -/
theorem between_extremes {f : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hc : Chapter07.ContinuousOnIcc f a b) (hlo : ∃ y ∈ Icc a b, f y ≤ μ)
    (hhi : ∃ y ∈ Icc a b, μ ≤ f y) : ∃ ξ ∈ Icc a b, f ξ = μ := by
  obtain ⟨y₁, hy₁, h₁⟩ := hlo
  obtain ⟨y₂, hy₂, h₂⟩ := hhi
  rcases h₁.lt_or_eq with h₁ | h₁
  swap; · exact ⟨y₁, hy₁, h₁⟩
  rcases h₂.lt_or_eq with h₂ | h₂
  swap; · exact ⟨y₂, hy₂, h₂.symm⟩
  have hne : y₁ ≠ y₂ := fun h => by subst h; linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hc' : Chapter07.ContinuousOnIcc f y₁ y₂ :=
      fun x hx => hc x ⟨hy₁.1.trans hx.1, hx.2.trans hy₂.2⟩
    obtain ⟨ξ, hξ, h⟩ := Chapter07.theorem4 hlt hc' ⟨h₁, h₂⟩
    exact ⟨ξ, ⟨hy₁.1.trans hξ.1.le, hξ.2.le.trans hy₂.2⟩, h⟩
  · have hc' : Chapter07.ContinuousOnIcc f y₂ y₁ :=
      fun x hx => hc x ⟨hy₂.1.trans hx.1, hx.2.trans hy₁.2⟩
    obtain ⟨ξ, hξ, h⟩ := Chapter07.theorem5 hlt hc' ⟨h₁, h₂⟩
    exact ⟨ξ, ⟨hy₂.1.trans hξ.1.le, hξ.2.le.trans hy₁.2⟩, h⟩

/-- Problem 23(b): `∫ₐᵇ f = (b - a) f(ξ)` for continuous `f`. -/
theorem problem23_b {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b) :
    ∃ ξ ∈ Icc a b, integral f a b = (b - a) * f ξ := by
  obtain ⟨yM, hyM, hM⟩ := Chapter07.theorem3 hab.le hc
  obtain ⟨ym, hym, hm⟩ := Chapter07.theorem7 hab.le hc
  obtain ⟨μ, h1, h2, hμ⟩ := problem23_a hab (theorem3 hab hc) hm hM
  obtain ⟨ξ, hξ, h⟩ := between_extremes hab.le hc ⟨ym, hym, h1⟩ ⟨yM, hyM, h2⟩
  exact ⟨ξ, hξ, by rw [h, hμ]⟩

/-- Problem 23(c): the mean value theorem for integrals, `g ≥ 0`. -/
theorem problem23_c {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hg : Integrable g a b) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ ξ ∈ Icc a b, integral (fun x => f x * g x) a b = f ξ * integral g a b := by
  have hf := theorem3 hab hc
  have hfg := problem38 hab hf hg
  obtain ⟨yM, hyM, hM⟩ := Chapter07.theorem3 hab.le hc
  obtain ⟨ym, hym, hm⟩ := Chapter07.theorem7 hab.le hc
  have lo := problem13_b hab hfg (theorem6 hab hg (f ym)).1
    (fun x hx => mul_le_mul_of_nonneg_right (hm x hx) (hg0 x hx))
  have hi := problem13_b hab (theorem6 hab hg (f yM)).1 hfg
    (fun x hx => mul_le_mul_of_nonneg_right (hM x hx) (hg0 x hx))
  rw [(theorem6 hab hg _).2] at lo hi
  have hG := problem13_a hab hg hg0
  rcases hG.lt_or_eq with hG | hG
  · obtain ⟨ξ, hξ, h⟩ := between_extremes (μ := integral (fun x => f x * g x) a b / integral g a b)
      hab.le hc ⟨ym, hym, by rw [le_div_iff₀ hG]; linarith⟩ ⟨yM, hyM, by rw [div_le_iff₀ hG]; linarith⟩
    exact ⟨ξ, hξ, by rw [h]; field_simp⟩
  · refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    rw [← hG] at lo hi ⊢
    simp only [mul_zero] at lo hi ⊢
    linarith

/-- Problem 23(d): the same for `g ≤ 0`. -/
theorem problem23_d {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (hg : Integrable g a b) (hg0 : ∀ x ∈ Icc a b, g x ≤ 0) :
    ∃ ξ ∈ Icc a b, integral (fun x => f x * g x) a b = f ξ * integral g a b := by
  have hng := theorem6 hab hg (-1)
  obtain ⟨ξ, hξ, h⟩ := problem23_c hab hc hng.1 (fun x hx => by linarith [hg0 x hx])
  refine ⟨ξ, hξ, ?_⟩
  have e : (fun x => f x * (-1 * g x)) = fun x => -1 * (f x * g x) := by funext x; ring
  rw [e, (theorem6 hab (problem38 hab (theorem3 hab hc) hg) (-1)).2, hng.2] at h
  linarith

/-! ## Problems 29, 31, 32 -/

/-- `∫_c^d f ≤ ∫ₐᵇ f` for nonnegative `f` and `[c, d] ⊆ [a, b]`. -/
theorem integral_le_of_sub {f : ℝ → ℝ} {a b c d : ℝ} (hf : Integrable f a b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    integral f c d ≤ integral f a b := by
  have hcb : c < b := hcd.trans_le hdb
  have step1 : integral f c b ≤ integral f a b := by
    rcases hac.lt_or_eq with hac | rfl
    · obtain ⟨h1, _, h3⟩ := theorem4_restrict hac hcb hf
      have := problem13_a hac h1 (fun x hx => h0 x ⟨hx.1, hx.2.trans hcb.le⟩)
      linarith
    · exact le_rfl
  have hcbI := integrable_sub hf hac hcb le_rfl
  have step2 : integral f c d ≤ integral f c b := by
    rcases hdb.lt_or_eq with hdb | rfl
    · obtain ⟨_, h2, h3⟩ := theorem4_restrict hcd hdb hcbI
      have := problem13_a hdb h2 (fun x hx => h0 x ⟨hac.trans (hcd.le.trans hx.1), hx.2⟩)
      linarith
    · exact le_rfl
  linarith

/-- Problem 31(b): if `f ≥ 0` is continuous at a point where it is positive, `∫ₐᵇ f > 0`. -/
theorem problem31_b {f : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b) (hf : Integrable f a b)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hx₀ : x₀ ∈ Icc a b) (hc : Chapter06.ContinuousAtPoint f x₀)
    (hpos : 0 < f x₀) : 0 < integral f a b := by
  obtain ⟨δ, hδ, h⟩ := hc (f x₀ / 2) (by linarith)
  set c := max a (x₀ - δ / 2)
  set d := min b (x₀ + δ / 2)
  have hcd : c < d := by
    rcases lt_or_eq_of_le hx₀.1 with h1 | h1
    · have : c < x₀ := max_lt h1 (by linarith)
      exact lt_of_lt_of_le this (le_min hx₀.2 (by linarith))
    · have : x₀ < d := lt_min (h1 ▸ hab) (by linarith)
      exact lt_of_le_of_lt (max_le h1.le (by linarith)) this
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hbig : ∀ x ∈ Icc c d, f x₀ / 2 ≤ f x := by
    intro x hx
    have h1 : x₀ - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
    have h2 : x ≤ x₀ + δ / 2 := hx.2.trans (min_le_right _ _)
    have := h x (by rw [abs_lt]; constructor <;> linarith)
    rw [abs_lt] at this; linarith
  have hsub := integrable_sub hf hac hcd hdb
  obtain ⟨M, hM⟩ := hsub.1
  have := (theorem7 hcd hsub hbig (fun x hx => (le_abs_self _).trans (hM x hx))).1
  have := integral_le_of_sub hf h0 hac hcd hdb
  nlinarith

/-- Problem 32(a): if `∫ₐᵇ fg = 0` for every continuous `g`, then `f = 0` on `[a, b]`. -/
theorem problem32_a {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b)
    (h : ∀ g : ℝ → ℝ, Chapter07.ContinuousOnIcc g a b → integral (fun x => f x * g x) a b = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hff : Chapter07.ContinuousOnIcc (fun x => f x * f x) a b :=
    fun x hx => Chapter06.theorem1_mul (hc x hx) (hc x hx)
  have := problem31_b hab (theorem3 hab hff) (fun x _ => mul_self_nonneg (f x)) hx₀ (hff x₀ hx₀)
    (mul_self_pos.mpr hne)
  rw [h f hc] at this
  exact lt_irrefl 0 this

/-- A function continuous on `[a, b]` in the one-sided sense, extended to be constant
outside `[a, b]`, is continuous in Spivak's two-sided sense at every point of `[a, b]`. -/
theorem clamp_continuous {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ c ∈ Icc a b, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, |x - c| < δ → |F x - F c| < ε) :
    Chapter07.ContinuousOnIcc (fun x => F (max a (min x b))) a b := by
  intro c hc ε hε
  obtain ⟨δ, hδ, h⟩ := hF c hc ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hcc : max a (min c b) = c := by rw [min_eq_left hc.2, max_eq_right hc.1]
  simp only [hcc]
  apply h _ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  refine lt_of_le_of_lt ?_ hx
  calc |max a (min x b) - c| = |max a (min x b) - max a (min c b)| := by rw [hcc]
    _ ≤ max |a - a| |min x b - min c b| := abs_max_sub_max_le_max _ _ _ _
    _ ≤ |x - c| := by
      rw [sub_self, abs_zero]
      refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero]; exact max_le le_rfl (abs_nonneg _)

/-- Problem 29: some `x ∈ [a, b]` has `∫ₐˣ f = ∫ₓᵇ f`. -/
theorem problem29 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Integrable f a b) :
    ∃ x ∈ Icc a b, integral f a x = integral f x b := by
  set I := integral f a b
  have hsplit : ∀ x ∈ Icc a b, integral f x b = I - integral f a x := by
    intro x hx
    rcases hx.2.lt_or_eq with hxb | rfl
    · rcases hx.1.lt_or_eq with hax | rfl
      · have := (theorem4_restrict hax hxb hf).2.2; linarith
      · simp [I, integral]
    · simp [I, integral]
  have hc := clamp_continuous hab.le (theorem8 hf)
  have hFa : integral f a (max a (min a b)) = 0 := by
    simp [min_eq_left hab.le, integral]
  have hFb : integral f a (max a (min b b)) = I := by
    rw [min_self, max_eq_right hab.le]
  obtain ⟨ξ, hξ, h⟩ := between_extremes (μ := I / 2) hab.le hc
    (by rcases le_total 0 I with h | h
        · exact ⟨a, ⟨le_rfl, hab.le⟩, by rw [hFa]; linarith⟩
        · exact ⟨b, ⟨hab.le, le_rfl⟩, by rw [hFb]; linarith⟩)
    (by rcases le_total 0 I with h | h
        · exact ⟨b, ⟨hab.le, le_rfl⟩, by rw [hFb]; linarith⟩
        · exact ⟨a, ⟨le_rfl, hab.le⟩, by rw [hFa]; linarith⟩)
  refine ⟨ξ, hξ, ?_⟩
  simp only [min_eq_left hξ.2, max_eq_right hξ.1] at h
  rw [hsplit ξ hξ, h]; ring

/-! ## Problem 33 -/

open Classical in
/-- `f(x) = x` for rational `x`, `0` otherwise. -/
noncomputable def ratOrZero (x : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = x then x else 0

/-- Problem 33: on `[0, 1]` every lower sum of `f` is `0`, but `inf U(f, P) = 1/2`. -/
theorem problem33 :
    (∀ P, IsPartition P 0 1 → lowerSum ratOrZero P = 0) ∧ sInf (upperSums ratOrZero 0 1) = 1 / 2 := by
  have hval : ∀ x, ratOrZero x = x ∨ ratOrZero x = 0 := fun x => by
    unfold ratOrZero; split_ifs <;> simp
  have hinf : ∀ x y, 0 ≤ x → x < y → infOn ratOrZero x y = 0 := fun x y hx hxy => by
    obtain ⟨r, hr, h1, h2⟩ := exists_irrational_btwn hxy
    apply IsLeast.csInf_eq
    refine ⟨⟨r, ⟨h1.le, h2.le⟩, ?_⟩, ?_⟩
    · unfold ratOrZero; rw [if_neg]; rintro ⟨q, rfl⟩; exact hr ⟨q, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩; rcases hval z with h | h <;> rw [h]; linarith [hz.1]
  have hsup : ∀ x y, 0 ≤ x → x < y → supOn ratOrZero x y = y := fun x y hx hxy => by
    apply IsLUB.csSup_eq _ (img_nonempty hxy.le)
    refine ⟨?_, fun w hw => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; rcases hval z with h | h <;> rw [h] <;> linarith [hz.2, hx, hxy]
    · by_contra hlt
      push_neg at hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hlt hxy)
      have hq : ratOrZero q = q := by unfold ratOrZero; rw [if_pos ⟨q, rfl⟩]
      have := hw ⟨q, ⟨(le_max_right _ _).trans h1.le, h2.le⟩, hq⟩
      linarith [le_max_left w x]
  have hsupid : ∀ x y, 0 ≤ x → x < y → supOn (fun x => x) x y = y := fun x y hx hxy =>
    (infOn_monotone (a := x) (b := y) (fun _ _ _ _ h => h) le_rfl hxy.le le_rfl).2
  constructor
  · intro P hP
    unfold lowerSum
    rw [chainSum_congr_on (ψ := fun x y => 0 * (y - x)) (fun x y hx hxy _ => by rw [hinf x y hx hxy])
      _ (pts_pairwise P) (pts_sub hP), chainSum_width hP]
    ring
  · have hU : upperSums ratOrZero 0 1 = upperSums (fun x => x) 0 1 := by
      ext s
      simp only [upperSums, mem_setOf_eq]
      constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, ?_⟩ <;> unfold upperSum <;>
        exact chainSum_congr_on (fun x y hx hxy _ => by rw [hsup x y hx hxy, hsupid x y hx hxy])
          _ (pts_pairwise P) (pts_sub hP) |>.symm.trans rfl |>.symm
    obtain ⟨hint, hval'⟩ := integral_id (a := 0) (b := 1) one_pos
    rw [hU, ← hint.2, ← integral_of_lt one_pos, hval']
    norm_num

/-! ## Appendix: Riemann sums -/

/-- All consecutive gaps of a list of points are `< δ`. -/
def MeshLT (δ : ℝ) : List ℝ → Prop
  | x :: y :: r => y - x < δ ∧ MeshLT δ (y :: r)
  | _ => True

theorem chainSum_le_mesh {φ ψ : ℝ → ℝ → ℝ} {a b δ : ℝ}
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → y - x < δ → φ x y ≤ ψ x y) :
    ∀ l : List ℝ, l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ Icc a b) → MeshLT δ l →
      chainSum φ l ≤ chainSum ψ l := by
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    intro hl hS hm
    cases t with
    | nil => simp
    | cons y r =>
      simp only [chainSum_cons_cons]
      have hxy : x < y := List.rel_of_pairwise_cons hl (by simp)
      have hx := hS x (by simp)
      have hy := hS y (by simp)
      have := ih hl.of_cons (fun z hz => hS z (List.mem_cons_of_mem _ hz)) hm.2
      linarith [h x y hx.1 hxy hy.2 hm.1]

/-- **Theorem 1 of the Appendix** (for continuous `f`): Riemann sums over partitions
with small enough mesh are within `ε` of the integral, however the points
`xᵢ ∈ [tᵢ₋₁, tᵢ]` are chosen (`τ` picks them). -/
theorem riemann_sums {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Chapter07.ContinuousOnIcc f a b) :
    ∀ ε > 0, ∃ δ > 0, ∀ P, IsPartition P a b → MeshLT δ (pts P) →
      ∀ τ : ℝ → ℝ → ℝ, (∀ x y, x ≤ y → τ x y ∈ Icc x y) →
        |chainSum (fun x y => f (τ x y) * (y - x)) (pts P) - integral f a b| < ε := by
  intro ε hε
  have hbdd := bddOn_of_cont hab.le hc
  have hint := theorem3 hab hc
  obtain ⟨δ, hδ, hu⟩ := Chapter08.appendix_theorem1 hab.le hc (ε / (2 * (b - a))) (by
    have : 0 < b - a := by linarith
    positivity)
  refine ⟨δ, hδ, fun P hP hmesh τ hτ => ?_⟩
  have hL : lowerSum f P ≤ chainSum (fun x y => f (τ x y) * (y - x)) (pts P) :=
    chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (infOn_le hbdd hx hy (hτ x y hxy.le)) (by linarith)) _ (pts_pairwise P) (pts_sub hP)
  have hU : chainSum (fun x y => f (τ x y) * (y - x)) (pts P) ≤ upperSum f P :=
    chainSum_le (fun x y hx hxy hy => mul_le_mul_of_nonneg_right
      (le_supOn hbdd hx hy (hτ x y hxy.le)) (by linarith)) _ (pts_pairwise P) (pts_sub hP)
  have hgap : upperSum f P - lowerSum f P ≤ ε / 2 := by
    rw [gap_eq]
    have := chainSum_le_mesh (ψ := fun x y => ε / (2 * (b - a)) * (y - x))
      (fun x y hx hxy hy hδxy => mul_le_mul_of_nonneg_right
        (supOn_sub_infOn_le hxy.le fun z hz w hw => hu z ⟨hx.trans hz.1, hz.2.trans hy⟩ w
          ⟨hx.trans hw.1, hw.2.trans hy⟩ (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2, hw.1, hw.2]))
        (by linarith)) _ (pts_pairwise P) (pts_sub hP) hmesh
    rw [chainSum_width hP] at this
    have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have e : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
    linarith
  have h1 := lower_le_integral hint hab hP
  have h2 := integral_le_upper hint hab hP
  rw [abs_lt]; constructor <;> linarith

end Chapter13
end Spivak
