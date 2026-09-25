/-
# Spivak, *Calculus*, Chapter 21: `e` is Transcendental

This file follows Spivak's (Hilbert's) proof literally.

* **Improper integrals.**  `ImpInt f a l` says `∫ₐ^∞ f = l`, i.e. Spivak's limit
  `lim_{N→∞} ∫ₐᴺ f = l` (Chapter 5 `ApproachesAtTop`) of Chapter 13 integrals;
  `impIntegral f a` is the value `∫ₐ^∞ f` (when it exists).
* **The gamma function facts.**  `gamma_nat`: `∫₀^∞ xᵏ e^{-x} dx = k!`, proved by
  integration by parts (Chapter 19 `theorem1`) and the Fundamental Theorem (Chapter 14),
  and its consequence `impInt_poly`: `∫₀^∞ xᵐ Q(x) e^{-x} dx = Σ_β Q_β (m + β)!` for an
  integer polynomial `Q = Σ Q_β x^β`.
* **Spivak's numbers.**  For a prime `p` and the degree `n` of the assumed equation,
  `F n p x = x^{p-1}[(x-1)⋯(x-n)]^p e^{-x}/(p-1)!`,
  `M = ∫₀^∞ F`, `M_k = e^k ∫ₖ^∞ F`, `ε_k = e^k ∫₀^k F`.
  We prove: `M` is an integer (`M_eq`) not divisible by `p` once `p > n`
  (`not_dvd_Mint`); each `M_k` (`1 ≤ k ≤ n`) is an integer (`Mk_eq`) divisible by `p`
  (`dvd_Mkint`); `e^k = (M_k + ε_k)/M` (`exp_eq`); and
  `|ε_k| ≤ eⁿ (nA)ᵖ/(p-1)!` (`abs_ε_le`), which is small for large `p`.
* **Theorem 1.**  No equation `aₙeⁿ + ⋯ + a₁e + a₀ = 0` with integers `aᵢ`, `a₀ ≠ 0`
  (`theorem1`); equivalently `Transcendental ℤ (Real.exp 1)` and
  `Transcendental ℚ (Real.exp 1)` (`theorem1_transcendental`, `theorem1_transcendental_rat`),
  and the same for Spivak's own `e` of Chapter 18 (`theorem1_eS`).

The facts about primes used, as Spivak says, are that a prime dividing a product divides
one of the factors (`Prime.dvd_mul`, `Prime.dvd_finsetProd_iff`) and that there are
infinitely many primes (`Nat.exists_infinite_primes`).  The infinitude of primes is used
exactly once: to choose `p` larger than `n`, than `|a₀|`, and so large that
`(nA)ᵖ/(p-1)!` is small (`theorem1`).  No transcendence result of Mathlib is used.
-/
import SpivakCalculus.Chapter20

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter21

open Set Chapter05 Chapter06 Chapter09 Chapter13 Chapter14 Real Polynomial Filter Topology
open scoped Nat

/-! ## Improper integrals -/

/-- Spivak's limit at `∞` is Mathlib's `Tendsto … atTop`. -/
theorem atTop_iff {f : ℝ → ℝ} {l : ℝ} : ApproachesAtTop f l ↔ Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun x hx => by rw [Real.dist_eq]; exact hN x (by linarith)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun x hx => by have := hN x hx.le; rwa [Real.dist_eq] at this⟩

/-- `∫ₐ^∞ f = l`: the improper integral, defined as `lim_{N→∞} ∫ₐᴺ f`. -/
def ImpInt (f : ℝ → ℝ) (a l : ℝ) : Prop := ApproachesAtTop (fun N => integral f a N) l

theorem impInt_iff {f : ℝ → ℝ} {a l : ℝ} :
    ImpInt f a l ↔ Tendsto (fun N => integral f a N) atTop (𝓝 l) := atTop_iff

theorem impInt_unique {f : ℝ → ℝ} {a l m : ℝ} (hl : ImpInt f a l) (hm : ImpInt f a m) : l = m :=
  tendsto_nhds_unique (impInt_iff.mp hl) (impInt_iff.mp hm)

open Classical in
/-- The value `∫ₐ^∞ f` of an improper integral (`0` if the limit does not exist). -/
noncomputable def impIntegral (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  if h : ∃ l, ImpInt f a l then h.choose else 0

theorem impIntegral_eq {f : ℝ → ℝ} {a l : ℝ} (h : ImpInt f a l) : impIntegral f a = l := by
  have hex : ∃ l, ImpInt f a l := ⟨l, h⟩
  rw [impIntegral, dif_pos hex]
  exact impInt_unique hex.choose_spec h

theorem cont_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : Cont f :=
  fun x => Bridge.of_continuousAt hf.continuousAt

theorem impInt_congr {f g : ℝ → ℝ} {a l : ℝ} (h : ∀ x, f x = g x) (hf : ImpInt f a l) :
    ImpInt g a l := by
  have : f = g := funext h
  rwa [← this]

theorem impInt_zero (a : ℝ) : ImpInt (fun _ => 0) a 0 := by
  intro ε hε
  refine ⟨a, fun N hN => ?_⟩
  show |integral (fun _ => (0:ℝ)) a N - 0| < ε
  rw [(integral_const hN 0).2]; simpa using hε

theorem impInt_add {f g : ℝ → ℝ} {a l m : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h1 : ImpInt f a l) (h2 : ImpInt g a m) : ImpInt (fun x => f x + g x) a (l + m) := by
  rw [impInt_iff] at *
  have := h1.add h2
  refine this.congr (fun N => ?_)
  exact (integral_add_all (cont_of_continuous hf) (cont_of_continuous hg) a N).symm

theorem impInt_const_mul {f : ℝ → ℝ} {a l : ℝ} (hf : Continuous f) (c : ℝ)
    (h : ImpInt f a l) : ImpInt (fun x => c * f x) a (c * l) := by
  rw [impInt_iff] at *
  refine (h.const_mul c).congr (fun N => ?_)
  exact (integral_mul_all (cont_of_continuous hf) c a N).symm

theorem impInt_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ} {a : ℝ}
    (hc : ∀ i, Continuous (f i)) (h : ∀ i ∈ s, ImpInt (f i) a (l i)) :
    ImpInt (fun x => ∑ i ∈ s, f i x) a (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using impInt_zero a
  | insert j s hj ih =>
    have hs : ImpInt (fun x => ∑ i ∈ s, f i x) a (∑ i ∈ s, l i) :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hj' := h j (Finset.mem_insert_self j s)
    have := impInt_add (hc j) (continuous_finset_sum s (fun i _ => hc i)) hj' hs
    simp only [Finset.sum_insert hj]
    exact this

/-- Improper integrals are additive in the lower limit: `∫₀^∞ f = ∫₀ᵏ f + ∫ₖ^∞ f`. -/
theorem impInt_split {f : ℝ → ℝ} (hf : Continuous f) {a b l : ℝ} (h : ImpInt f b l) :
    ImpInt f a (integral f a b + l) := by
  rw [impInt_iff] at *
  refine (h.const_add (integral f a b)).congr' ?_
  filter_upwards [eventually_gt_atTop (max a b)] with N hN
  have hI := integrable_of_cont (cont_of_continuous hf)
    (show min a b - 1 < N + 1 by linarith [min_le_left a b, le_max_left a b])
  exact integral_add_general hI ⟨by linarith [min_le_left a b], by linarith [le_max_left a b]⟩
    ⟨by linarith [min_le_left a b, le_max_left a b], by linarith⟩
    ⟨by linarith [min_le_right a b], by linarith [le_max_right a b]⟩

/-- Translation: `∫_k^{k+N} f = ∫_0^N f(u + k) du` (the substitution `u = x - k`,
Chapter 19 `theorem2`). -/
theorem integral_translate {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) {N : ℝ} (hN : 0 < N) :
    integral f k (N + k) = integral (fun u => f (u + k)) 0 N := by
  have h := Chapter19.theorem2 (f := f) (g := fun u => u + k) (g' := fun _ => 1)
    (p := k - 1) (q := N + k + 1) hN (fun u _ => Bridge.of_continuousAt hf.continuousAt)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun x _ => by simpa using Chapter10.theorem3 (Chapter10.theorem2 x) (Chapter10.theorem1 k x))
    (fun x _ => Bridge.of_continuousAt continuousAt_const)
  simpa using h

/-- The substitution `u = x - k` in an improper integral:
if `∫₀^∞ f(u + k) du = l` then `∫ₖ^∞ f = l`. -/
theorem impInt_translate {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) {l : ℝ}
    (h : ImpInt (fun u => f (u + k)) 0 l) : ImpInt f k l := by
  rw [impInt_iff] at *
  have ht : Tendsto (fun N : ℝ => N - k) atTop atTop := tendsto_atTop_add_const_right _ (-k) tendsto_id
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  have := integral_translate hf k (show 0 < N - k by linarith)
  simp only [Function.comp, sub_add_cancel] at this ⊢
  exact this.symm

/-! ## The gamma function at the integers: `∫₀^∞ xᵏ e^{-x} dx = k!` -/

theorem hasDeriv_neg_exp_neg (x : ℝ) :
    HasDerivAtPoint (fun x => -Real.exp (-x)) x (Real.exp (-x)) := by
  apply Bridge.of_hasDerivAt
  have h : HasDerivAt (fun x => -Real.exp (-x)) (-(Real.exp (-x) * -1)) x :=
    ((hasDerivAt_neg x).exp).neg
  convert h using 1; ring

/-- `∫₀ᴺ e^{-x} dx = 1 - e^{-N}` (the Fundamental Theorem). -/
theorem integral_exp_neg {N : ℝ} (hN : 0 < N) :
    integral (fun x => x ^ 0 * Real.exp (-x)) 0 N = 1 - Real.exp (-N) := by
  have := Chapter14.corollary (f := fun x => x ^ 0 * Real.exp (-x)) (g := fun x => -Real.exp (-x))
    hN (fun x _ => Bridge.of_continuousAt (by fun_prop))
    (fun x _ => by simpa using hasDeriv_neg_exp_neg x)
  rw [this]; simp only [neg_zero, Real.exp_zero]; ring

/-- Integration by parts: `∫₀ᴺ x^{k+1} e^{-x} = -N^{k+1} e^{-N} + (k+1) ∫₀ᴺ xᵏ e^{-x}`. -/
theorem integral_parts (k : ℕ) {N : ℝ} (hN : 0 < N) :
    integral (fun x => x ^ (k + 1) * Real.exp (-x)) 0 N =
      -(N ^ (k + 1) * Real.exp (-N)) + (k + 1) * integral (fun x => x ^ k * Real.exp (-x)) 0 N := by
  have h := Chapter19.theorem1 (f := fun x => x ^ (k + 1)) (f' := fun x => ((k : ℝ) + 1) * x ^ k)
    (g := fun x => -Real.exp (-x)) (g' := fun x => Real.exp (-x)) hN
    (fun x _ => Bridge.of_hasDerivAt (by simpa using hasDerivAt_pow (k + 1) x))
    (fun x _ => hasDeriv_neg_exp_neg x)
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
    (fun x _ => Bridge.of_continuousAt (by fun_prop))
  have h2 : integral (fun x => ((k : ℝ) + 1) * x ^ k * -Real.exp (-x)) 0 N =
      (-((k : ℝ) + 1)) * integral (fun x => x ^ k * Real.exp (-x)) 0 N := by
    rw [← integral_mul_all (cont_of_continuous (by fun_prop))]
    congr 1; funext x; ring
  rw [h, h2]
  simp; ring

/-- **The gamma function facts**: `∫₀^∞ xᵏ e^{-x} dx = k!`. -/
theorem gamma_nat (k : ℕ) : ImpInt (fun x => x ^ k * Real.exp (-x)) 0 (k ! : ℝ) := by
  rw [impInt_iff]
  induction k with
  | zero =>
    have h : Tendsto (fun N : ℝ => 1 - Real.exp (-N)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
    simp only [Nat.factorial_zero, Nat.cast_one]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (integral_exp_neg hN).symm
  | succ k ih =>
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).neg.add (ih.const_mul ((k : ℝ) + 1))
    have e : -(0 : ℝ) + ((k : ℝ) + 1) * (k ! : ℝ) = ((k + 1) ! : ℝ) := by
      push_cast [Nat.factorial_succ]; ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (integral_parts k hN).symm

/-- `∫₀^∞ xᵐ Q(x) e^{-x} dx = Σ_β Q_β (m + β)!` for an integer polynomial `Q`. -/
theorem impInt_poly (m : ℕ) (Q : ℤ[X]) :
    ImpInt (fun x => x ^ m * aeval x Q * Real.exp (-x)) 0
      (∑ β ∈ Finset.range (Q.natDegree + 1), (Q.coeff β : ℝ) * ((m + β) ! : ℝ)) := by
  have h := impInt_sum (Finset.range (Q.natDegree + 1))
    (f := fun β x => (Q.coeff β : ℝ) * (x ^ (m + β) * Real.exp (-x)))
    (l := fun β => (Q.coeff β : ℝ) * ((m + β) ! : ℝ)) (a := 0) (fun β => by fun_prop)
    (fun β _ => impInt_const_mul (by fun_prop) _ (gamma_nat (m + β)))
  refine impInt_congr (fun x => ?_) h
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [zsmul_eq_mul, pow_add]; ring

/-! ## Spivak's `M`, `M_k`, `ε_k` -/

/-- `(x - 1)(x - 2)⋯(x - n)`. -/
noncomputable def P (n : ℕ) (x : ℝ) : ℝ := ∏ j ∈ Finset.range n, (x - ((j : ℝ) + 1))

/-- The integrand `x^{p-1}[(x-1)⋯(x-n)]^p e^{-x}/(p-1)!`. -/
noncomputable def F (n p : ℕ) (x : ℝ) : ℝ :=
  x ^ (p - 1) * P n x ^ p * Real.exp (-x) / ((p - 1) ! : ℝ)

/-- `M = ∫₀^∞ x^{p-1}[(x-1)⋯(x-n)]^p e^{-x}/(p-1)! dx`. -/
noncomputable def M (n p : ℕ) : ℝ := impIntegral (F n p) 0

/-- `M_k = e^k ∫ₖ^∞ x^{p-1}[(x-1)⋯(x-n)]^p e^{-x}/(p-1)! dx`. -/
noncomputable def Mk (n p k : ℕ) : ℝ := Real.exp 1 ^ k * impIntegral (F n p) k

/-- `ε_k = e^k ∫₀^k x^{p-1}[(x-1)⋯(x-n)]^p e^{-x}/(p-1)! dx`. -/
noncomputable def ε (n p k : ℕ) : ℝ := Real.exp 1 ^ k * integral (F n p) 0 k

theorem continuous_P (n : ℕ) : Continuous (P n) := by
  unfold P; fun_prop

theorem continuous_F (n p : ℕ) : Continuous (F n p) := by
  have := continuous_P n
  unfold F; fun_prop

/-- The integer polynomial `(x - 1)⋯(x - n)`. -/
noncomputable def Rpoly (n : ℕ) : ℤ[X] := ∏ j ∈ Finset.range n, (X - C ((j : ℤ) + 1))

theorem aeval_Rpoly (n : ℕ) (x : ℝ) : aeval x (Rpoly n) = P n x := by
  simp [Rpoly, P, map_prod]

/-- `M` as an integer: `Σ_α C_α (p-1+α)!/(p-1)!`, where `C_α` are the coefficients of
`[(x-1)⋯(x-n)]^p`, and `(p-1+α)!/(p-1)! = p(p+1)⋯(p+α-1)`. -/
noncomputable def Mint (n p : ℕ) : ℤ :=
  ∑ α ∈ Finset.range ((Rpoly n ^ p).natDegree + 1), (Rpoly n ^ p).coeff α * (p.ascFactorial α : ℤ)

theorem fact_split {p : ℕ} (hp : 1 ≤ p) (α : ℕ) :
    (((p - 1 + α) ! : ℕ) : ℝ) = ((p - 1) ! : ℝ) * (p.ascFactorial α : ℝ) := by
  have := Nat.factorial_mul_ascFactorial (p - 1) α
  rw [Nat.sub_add_cancel hp] at this
  exact_mod_cast this.symm

/-- `M` is the integer `Mint`: `M = Σ_α C_α (p-1+α)!/(p-1)!`. -/
theorem impInt_F (n : ℕ) {p : ℕ} (hp : 1 ≤ p) : ImpInt (F n p) 0 (Mint n p) := by
  have h := impInt_const_mul (by fun_prop) (1 / ((p - 1) ! : ℝ)) (impInt_poly (p - 1) (Rpoly n ^ p))
  have hf : ((p - 1) ! : ℝ) ≠ 0 := by positivity
  have e1 : (Mint n p : ℝ) = 1 / ((p - 1) ! : ℝ) * ∑ β ∈ Finset.range ((Rpoly n ^ p).natDegree + 1),
      ((Rpoly n ^ p).coeff β : ℝ) * (((p - 1 + β) ! : ℕ) : ℝ) := by
    rw [Mint, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [fact_split hp]; field_simp
  rw [e1]
  refine impInt_congr (fun x => ?_) h
  rw [F, map_pow, aeval_Rpoly]; ring

theorem M_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p) : M n p = Mint n p := impIntegral_eq (impInt_F n hp)

theorem dvd_ascFactorial (p α : ℕ) : p ∣ p.ascFactorial (α + 1) := by
  induction α with
  | zero => simp [Nat.ascFactorial_succ]
  | succ α ih => rw [Nat.ascFactorial_succ]; exact Dvd.dvd.mul_left ih _

/-- For a prime `p > n`, `M` is not divisible by `p`. -/
theorem not_dvd_Mint {n p : ℕ} (hp : p.Prime) (hn : n < p) : ¬ (p : ℤ) ∣ Mint n p := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hdvd
  rw [Mint, Finset.sum_range_succ'] at hdvd
  have hrest : (p : ℤ) ∣ ∑ α ∈ Finset.range (Rpoly n ^ p).natDegree,
      (Rpoly n ^ p).coeff (α + 1) * ((p.ascFactorial (α + 1) : ℕ) : ℤ) :=
    Finset.dvd_sum fun α _ => Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (dvd_ascFactorial p α)) _
  have h0 : (p : ℤ) ∣ (Rpoly n ^ p).coeff 0 := by
    have := (Int.dvd_add_right hrest).mp hdvd
    simpa using this
  rw [coeff_zero_eq_eval_zero, eval_pow] at h0
  have h1 := hpZ.dvd_of_dvd_pow h0
  rw [Rpoly, eval_prod] at h1
  obtain ⟨j, hj, hjd⟩ := (hpZ.dvd_finsetProd_iff _).mp h1
  simp only [eval_sub, eval_X, eval_C, zero_sub, dvd_neg] at hjd
  have := Int.le_of_dvd (by positivity) hjd
  have hj' := Finset.mem_range.mp hj
  omega

/-- The integer polynomial `(u + k)^{p-1}[(u+k-1)⋯(u+k-n) / u]^p` (the factor `u` omitted). -/
noncomputable def Tpoly (n p k : ℕ) : ℤ[X] :=
  (X + C (k : ℤ)) ^ (p - 1) *
    (∏ j ∈ (Finset.range n).erase (k - 1), (X + C (k : ℤ) - C ((j : ℤ) + 1))) ^ p

theorem aeval_Tpoly (n p k : ℕ) (u : ℝ) : aeval u (Tpoly n p k) =
    (u + k) ^ (p - 1) * (∏ j ∈ (Finset.range n).erase (k - 1), (u + k - ((j : ℝ) + 1))) ^ p := by
  simp only [Tpoly, map_mul, map_pow, map_add, map_prod, map_sub, aeval_X, aeval_C,
    algebraMap_int_eq, eq_intCast, Int.cast_natCast, Int.cast_add, Int.cast_one, map_natCast, map_one]

/-- `M_k` as an integer: `Σ_α D_α (p-1+α)!/(p-1)!`, where only `α ≥ 1` occur. -/
noncomputable def Mkint (n p k : ℕ) : ℤ :=
  ∑ β ∈ Finset.range ((Tpoly n p k).natDegree + 1),
    (Tpoly n p k).coeff β * (p.ascFactorial (β + 1) : ℤ)

/-- The factor `u` in the `k`-th place: `(u+k-1)⋯(u+k-n) = u · aeval u (∏_{j ≠ k-1} …)`. -/
theorem P_shift {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (u : ℝ) :
    P n (u + k) = u * ∏ j ∈ (Finset.range n).erase (k - 1), (u + k - ((j : ℝ) + 1)) := by
  rw [P, ← Finset.mul_prod_erase (Finset.range n) _ (Finset.mem_range.mpr (by omega : k - 1 < n))]
  congr 1
  push_cast [Nat.cast_sub hk1]; ring

theorem exp_one_pow (k : ℕ) : Real.exp 1 ^ k = Real.exp k := by
  rw [← Real.exp_nat_mul]; norm_num

/-- After the substitution `u = x - k`: `∫ₖ^∞ F = e^{-k} Σ_α D_α (p-1+α)!/(p-1)!`. -/
theorem impInt_F_shift {n p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ImpInt (fun u => Real.exp 1 ^ k * F n p (u + k)) 0 (Mkint n p k) := by
  have h := impInt_const_mul (by fun_prop) (1 / ((p - 1) ! : ℝ)) (impInt_poly p (Tpoly n p k))
  have hf : ((p - 1) ! : ℝ) ≠ 0 := by positivity
  have e1 : (Mkint n p k : ℝ) = 1 / ((p - 1) ! : ℝ) *
      ∑ β ∈ Finset.range ((Tpoly n p k).natDegree + 1),
        ((Tpoly n p k).coeff β : ℝ) * (((p + β) ! : ℕ) : ℝ) := by
    rw [Mkint, Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl (fun β _ => ?_)
    have := fact_split hp (β + 1)
    rw [show p - 1 + (β + 1) = p + β by omega] at this
    rw [this]; field_simp
  rw [e1]
  refine impInt_congr (fun u => ?_) h
  have hex : Real.exp k * Real.exp (-(u + k)) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  rw [F, P_shift hk1 hkn, aeval_Tpoly, exp_one_pow, mul_pow, ← hex]
  ring

/-- `∫ₖ^∞ F = M_k / e^k`. -/
theorem impInt_F_from {n p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ImpInt (F n p) k (Mkint n p k / Real.exp 1 ^ k) := by
  have hc : Real.exp 1 ^ k ≠ 0 := by positivity
  have h := impInt_const_mul (continuous_const.mul ((continuous_F n p).comp
    (continuous_id.add continuous_const))) (1 / Real.exp 1 ^ k) (impInt_F_shift (n := n) hp hk1 hkn)
  have h2 : ImpInt (fun u => F n p (u + k)) 0 (Mkint n p k / Real.exp 1 ^ k) := by
    have e : (Mkint n p k : ℝ) / Real.exp 1 ^ k = 1 / Real.exp 1 ^ k * Mkint n p k := by ring
    rw [e]
    refine impInt_congr (fun u => ?_) h
    show 1 / Real.exp 1 ^ k * (Real.exp 1 ^ k * F n p (u + k)) = F n p (u + k)
    field_simp
  exact impInt_translate (continuous_F n p) k h2

/-- `M_k` is the integer `Mkint`. -/
theorem Mk_eq {n p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Mk n p k = Mkint n p k := by
  have hc : Real.exp 1 ^ k ≠ 0 := by positivity
  rw [Mk, impIntegral_eq (impInt_F_from hp hk1 hkn)]; field_simp

/-- For `1 ≤ k ≤ n`, `M_k` is divisible by `p`. -/
theorem dvd_Mkint (n p k : ℕ) : (p : ℤ) ∣ Mkint n p k :=
  Finset.dvd_sum fun β _ => Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (dvd_ascFactorial p β)) _

/-- `e^k M = M_k + ε_k`, i.e. `e^k = (M_k + ε_k)/M`. -/
theorem exp_mul_M {n p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Real.exp 1 ^ k * M n p = Mk n p k + ε n p k := by
  have hsplit := impInt_split (continuous_F n p) (a := 0) (impInt_F_from (n := n) hp hk1 hkn)
  have huniq := impInt_unique (impInt_F n hp) hsplit
  have hc : Real.exp 1 ^ k ≠ 0 := by positivity
  rw [M_eq n hp, Mk_eq hp hk1 hkn, ε, huniq]
  field_simp; ring

/-- `e^k = (M_k + ε_k)/M` (when `M ≠ 0`). -/
theorem exp_eq {n p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : M n p ≠ 0) :
    Real.exp 1 ^ k = (Mk n p k + ε n p k) / M n p := by
  rw [← exp_mul_M hp hk1 hkn]; field_simp

/-! ## The estimate for `ε_k` -/

/-- `A = nⁿ` bounds `|(x-1)⋯(x-n)|` on `[0, n]` (Spivak takes `A` to be the maximum; any
bound will do). -/
theorem P_bound (n : ℕ) : ∀ x ∈ Icc (0:ℝ) n, |P n x| ≤ (n : ℝ) ^ n := by
  intro x hx
  rw [P, Finset.abs_prod]
  calc ∏ j ∈ Finset.range n, |x - ((j : ℝ) + 1)| ≤ ∏ j ∈ Finset.range n, (n : ℝ) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj => by
          have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    _ = (n : ℝ) ^ n := by simp

theorem abs_F_le {n p : ℕ} {A : ℝ} (hA : ∀ x ∈ Icc (0:ℝ) n, |P n x| ≤ A) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) n) : |F n p x| ≤ (n : ℝ) ^ (p - 1) * A ^ p / ((p - 1) ! : ℝ) := by
  have hf : (0:ℝ) < ((p - 1) ! : ℝ) := by positivity
  rw [F, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _), abs_of_pos hf]
  have h1 : |x| ^ (p - 1) ≤ (n : ℝ) ^ (p - 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg hx.1]; exact hx.2) _
  have h2 : |P n x| ^ p ≤ A ^ p := pow_le_pow_left₀ (abs_nonneg _) (hA x hx) p
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x hx)
  apply div_le_div_of_nonneg_right _ hf.le
  calc |x| ^ (p - 1) * |P n x| ^ p * Real.exp (-x) ≤ (n : ℝ) ^ (p - 1) * A ^ p * 1 := by
        gcongr
    _ = _ := by ring

/-- **The estimate**: `|ε_k| ≤ eⁿ (nA)ᵖ/(p-1)!` for `1 ≤ k ≤ n`. -/
theorem abs_ε_le {n p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n) {A : ℝ}
    (hA : ∀ x ∈ Icc (0:ℝ) n, |P n x| ≤ A) :
    |ε n p k| ≤ Real.exp 1 ^ n * ((n : ℝ) * A) ^ p / ((p - 1) ! : ℝ) := by
  have hk : (0:ℝ) < k := by exact_mod_cast hk1
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 ⟨le_rfl, by positivity⟩)
  have hf : (0:ℝ) < ((p - 1) ! : ℝ) := by positivity
  have hI := integral_abs_le (integrable_of_cont (cont_of_continuous (continuous_F n p)) hk)
    (fun x hx => abs_F_le (p := p) hA ⟨hx.1, hx.2.trans hkn'⟩) le_rfl hk le_rfl
  have he : Real.exp 1 ^ k ≤ Real.exp 1 ^ n :=
    pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hkn
  rw [ε, abs_mul, abs_of_pos (by positivity)]
  have hnp : (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) * n := by
    rw [← pow_succ]; congr 1; omega
  calc Real.exp 1 ^ k * |integral (F n p) 0 k|
      ≤ Real.exp 1 ^ n * ((n : ℝ) ^ (p - 1) * A ^ p / ((p - 1) ! : ℝ) * (k - 0)) := by
        gcongr
    _ ≤ Real.exp 1 ^ n * ((n : ℝ) ^ (p - 1) * A ^ p / ((p - 1) ! : ℝ) * n) := by
        gcongr; linarith
    _ = Real.exp 1 ^ n * ((n : ℝ) * A) ^ p / ((p - 1) ! : ℝ) := by
        rw [mul_pow, hnp]; ring

/-! ## Theorem 1 -/

/-- **Theorem 1** (`e` is transcendental), in Spivak's form: there are no integers
`a₀, …, aₙ` with `a₀ ≠ 0` and `aₙeⁿ + ⋯ + a₁e + a₀ = 0`. -/
theorem theorem1 (n : ℕ) (a : ℕ → ℤ) (ha0 : a 0 ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (a k : ℝ) * Real.exp 1 ^ k ≠ 0 := by
  intro hsum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hsum; exact ha0 hsum
  set A : ℝ := (n : ℝ) ^ n
  set c : ℝ := n * A
  set B : ℝ := ∑ k ∈ Finset.range n, |(a (k + 1) : ℝ)|
  -- `(nA)ᵖ/(p-1)!` can be made as small as desired
  have hlim : Tendsto (fun m : ℕ => B * Real.exp 1 ^ n * c * (c ^ m / (m ! : ℝ))) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop c).const_mul (B * Real.exp 1 ^ n * c)
  obtain ⟨P0, hP0⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  -- choose a prime `p > n`, `p > |a₀|`, `p - 1 ≥ P0` (infinitely many primes)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (P0 + n + (a 0).natAbs + 2)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hnp : n < p := by omega
  have hsmall : B * (Real.exp 1 ^ n * c ^ p / ((p - 1) ! : ℝ)) < 1 / 2 := by
    have := hP0 (p - 1) (by omega)
    have hcp : c ^ p = c * c ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hcp]
    calc B * (Real.exp 1 ^ n * (c * c ^ (p - 1)) / ((p - 1) ! : ℝ))
        = B * Real.exp 1 ^ n * c * (c ^ (p - 1) / ((p - 1) ! : ℝ)) := by ring
      _ < 1 / 2 := this
  -- the integer `a₀M + a₁M₁ + ⋯ + aₙMₙ`, not divisible by `p`
  set I : ℤ := a 0 * Mint n p + ∑ k ∈ Finset.range n, a (k + 1) * Mkint n p (k + 1) with hIdef
  have hI : ¬ (p : ℤ) ∣ I := by
    intro h
    have hs : (p : ℤ) ∣ ∑ k ∈ Finset.range n, a (k + 1) * Mkint n p (k + 1) :=
      Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (dvd_Mkint _ _ _) _
    have h0 : (p : ℤ) ∣ a 0 * Mint n p := (Int.dvd_add_left hs).mp h
    rcases hpZ.dvd_mul.mp h0 with h | h
    · have := Int.le_of_dvd (abs_pos.mpr ha0) ((dvd_abs _ _).mpr h)
      rw [Int.abs_eq_natAbs] at this
      omega
    · exact not_dvd_Mint hp hnp h
  have hI0 : I ≠ 0 := fun h => hI (h ▸ dvd_zero _)
  have hIge : (1 : ℝ) ≤ |(I : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hI0
  -- substituting `eᵏ = (M_k + ε_k)/M` and multiplying by `M`
  have hid : (I : ℝ) + ∑ k ∈ Finset.range n, (a (k + 1) : ℝ) * ε n p (k + 1) = 0 := by
    rw [Finset.sum_range_succ'] at hsum
    have e1 : ∀ k ∈ Finset.range n, M n p * ((a (k + 1) : ℝ) * Real.exp 1 ^ (k + 1)) =
        (a (k + 1) : ℝ) * (Mkint n p (k + 1) : ℝ) + (a (k + 1) : ℝ) * ε n p (k + 1) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have := exp_mul_M (n := n) hp1 (Nat.succ_pos k) hk'
      rw [Mk_eq hp1 (Nat.succ_pos k) hk'] at this
      calc M n p * ((a (k + 1) : ℝ) * Real.exp 1 ^ (k + 1))
          = (a (k + 1) : ℝ) * (Real.exp 1 ^ (k + 1) * M n p) := by ring
        _ = _ := by rw [this]; ring
    have key : (I : ℝ) + ∑ k ∈ Finset.range n, (a (k + 1) : ℝ) * ε n p (k + 1) =
        M n p * (∑ k ∈ Finset.range n, (a (k + 1) : ℝ) * Real.exp 1 ^ (k + 1) +
          (a 0 : ℝ) * Real.exp 1 ^ 0) := by
      rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl e1, Finset.sum_add_distrib, hIdef,
        M_eq n hp1]
      push_cast; ring
    rw [key, hsum, mul_zero]
  -- `|a₁ε₁ + ⋯ + aₙεₙ| < 1/2`
  have hbound : |∑ k ∈ Finset.range n, (a (k + 1) : ℝ) * ε n p (k + 1)| ≤
      B * (Real.exp 1 ^ n * c ^ p / ((p - 1) ! : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_ε_le hp1 (Nat.succ_pos k) (Finset.mem_range.mp hk) (P_bound n)) (abs_nonneg _)
  have : (I : ℝ) = -∑ k ∈ Finset.range n, (a (k + 1) : ℝ) * ε n p (k + 1) := by linarith
  rw [this, abs_neg] at hIge
  linarith

/-- Every nonzero integer polynomial is `Xᵐ` times one with nonzero constant term
(dividing the assumed equation by a power of `e`). -/
theorem exists_eval_zero_ne (q : ℤ[X]) (hq : q ≠ 0) :
    ∃ (m : ℕ) (q' : ℤ[X]), q'.eval 0 ≠ 0 ∧ q = X ^ m * q' := by
  have key := pow_mul_divByMonic_rootMultiplicity_eq q (0 : ℤ)
  have hne := eval_divByMonic_pow_rootMultiplicity_ne_zero (0 : ℤ) hq
  rw [C_0, sub_zero] at key hne
  exact ⟨q.rootMultiplicity 0, q /ₘ X ^ q.rootMultiplicity 0, hne, key.symm⟩

/-- **Theorem 1**: `e` is transcendental (over `ℤ`). -/
theorem theorem1_transcendental : Transcendental ℤ (Real.exp 1) := by
  rintro ⟨q₀, hq₀, hq₀e⟩
  obtain ⟨m, q, hq0, rfl⟩ := exists_eval_zero_ne q₀ hq₀
  have hqe : aeval (Real.exp 1) q = 0 := by
    rw [map_mul, map_pow, aeval_X] at hq₀e
    rcases mul_eq_zero.mp hq₀e with h | h
    · exact absurd h (by positivity)
    · exact h
  apply theorem1 q.natDegree q.coeff (by rwa [coeff_zero_eq_eval_zero])
  rw [← hqe, aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul]

/-- A real number algebraic over `ℚ` is a root of a nonzero integer polynomial. -/
theorem exists_int_poly_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ q : ℤ[X], q ≠ 0 ∧ aeval x q = 0 := by
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, ?_, ?_⟩
  · simpa [IsLocalization.integerNormalization_eq_zero_iff] using hp0
  · obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) p
    have hmap : aeval x (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p) =
        aeval x ((IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).map
          (algebraMap ℤ ℚ)) := by
      simp [aeval_def, eval₂_map, IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
    rw [hmap, hb]
    simp [hp]

/-- **Theorem 1**: `e` is transcendental (over `ℚ`). -/
theorem theorem1_transcendental_rat : Transcendental ℚ (Real.exp 1) := fun h =>
  theorem1_transcendental (exists_int_poly_of_isAlgebraic h)

/-- **Theorem 1** for Spivak's own `e = exp 1` of Chapter 18. -/
theorem theorem1_eS : Transcendental ℤ Chapter18.eS := by
  rw [Chapter18.eS_eq]; exact theorem1_transcendental

end Chapter21
end Spivak
