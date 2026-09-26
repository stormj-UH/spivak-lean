/-
# Spivak, *Calculus*, Chapter 29, Problem 2 — verified directly (without Mathlib's reals)

`Chapter29Problems.lean` treats the infinite decimals `Dec` through their values in
Mathlib's real numbers: not only the verification, but even the definitions of `r′`
(`prime`) and of the least upper bound (`sup`) go through Mathlib's reals.  Here everything is redone
without Mathlib's reals.  The decimal `(a, {bₙ})` is compared with Spivak's Dedekind cuts of this chapter
(`Cut`, constructed from `ℚ`, with its field structure, order and least upper bounds proved
directly in `Chapter29.lean`) via the cut of its truncations,
`toCut α = {x ∈ Q : x < αₖ for some k}`.

* `toCut` is an order isomorphism: `lt_iff_toCut` (the lexicographic order of part (a) is
  the order of the cuts), `toCut_injective`, and the explicit inverse `ofCut` built from the
  digits `⌊10ⁿ γ⌋` of a cut (`toCut_ofCut`); `eqvCut : Dec ≃ Cut`.
* **(a)** `problem2_a_trans_direct`, `problem2_a_trichotomy` (already direct in
  `Chapter29Problems`), and the least upper bound property `problem2_a_direct` for the
  lexicographic order, with the least upper bound `supD`.
* **(b)** `primeD r` is `r′` (`primeD_finite`: for `r = a + ∑_{n ≤ k} bₙ10⁻ⁿ` it is the
  decimal with the digits after the `k`-th replaced by `0`); `spivakAddD α β =
  sup{(αₖ + βₖ)′}`, `spivakNegD`, `spivakMulNND α β = sup{(αₖ βₖ)′}` (for `α, β ≥ 0`),
  `spivakMulD` (the rule of signs, see the correction in `Chapter29Problems`), and
  `spivakInvPosD α = sup{(1/(αₖ + 10⁻ᵏ))′}`.  Each is computed on cuts (`toCut_spivakAddD`,
  …), and the decimals `DecD` (a type synonym for `Dec`) form a field **whose operations
  are these** (`Direct.field`; `problem2_b_add_direct`, `problem2_b_mul_direct`, …), an
  ordered field for `P = {α : 0 < α}` in the order of (a) (`problem2_b_ordered_direct`,
  `problem2_b_order_direct`), and it is complete (`problem2_b_complete_direct`).
* The correction to Spivak (the naive product `sup{(αₖβₖ)′}` is wrong for `α = β = -1/3`)
  is re-proved without Mathlib's reals: `problem2_b_naive_mul_fails_direct`.
-/
import SpivakCalculus.Chapter29Problems

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option warn.classDefReducibility false

noncomputable section

namespace Spivak
namespace Chapter29
namespace Problem2
namespace Direct

/-! ## Facts about truncations -/

theorem exists_pow_lt {d : ℚ} (hd : 0 < d) : ∃ k : ℕ, 1 / (10 : ℚ) ^ k < d := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / d) (by norm_num : (1 : ℚ) < 10)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hd] at hk; linarith

theorem pow_anti {k l : ℕ} (h : k ≤ l) : 1 / (10 : ℚ) ^ l ≤ 1 / 10 ^ k :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem trunc_mono_add (α : Dec) (k d : ℕ) : trunc α k ≤ trunc α (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k + (d + 1) = k + d + 1 by omega, trunc_succ]
    have : (0 : ℚ) ≤ (α.b (k + d) : ℚ) / 10 ^ (k + d + 1) := by positivity
    linarith

theorem trunc_mono (α : Dec) {k l : ℕ} (h : k ≤ l) : trunc α k ≤ trunc α l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact trunc_mono_add α k d

theorem a_le_trunc (α : Dec) (k : ℕ) : (α.a : ℚ) ≤ trunc α k := by
  have := trunc_mono α (Nat.zero_le k); rwa [trunc_zero] at this

theorem trunc_add_le (α : Dec) (k d : ℕ) :
    trunc α (k + d) ≤ trunc α k + 1 / 10 ^ k - 1 / 10 ^ (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k + (d + 1) = k + d + 1 by omega, trunc_succ, pow_succ]
    have hb : (α.b (k + d) : ℚ) ≤ 9 := by exact_mod_cast α.le_nine _
    have hp : (0 : ℚ) < 10 ^ (k + d) := by positivity
    have h1 : (α.b (k + d) : ℚ) / (10 ^ (k + d) * 10) ≤ 9 / (10 ^ (k + d) * 10) :=
      div_le_div_of_nonneg_right hb (by positivity)
    have e : (9 : ℚ) / (10 ^ (k + d) * 10) = 1 / 10 ^ (k + d) - 1 / (10 ^ (k + d) * 10) := by
      field_simp; ring
    linarith

/-- `αⱼ < αₖ + 10⁻ᵏ` for all `j, k`. -/
theorem trunc_lt (α : Dec) (j k : ℕ) : trunc α j < trunc α k + 1 / 10 ^ k := by
  rcases le_total j k with h | h
  · have := trunc_mono α h
    have : (0 : ℚ) < 1 / 10 ^ k := by positivity
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := trunc_add_le α k d
    have : (0 : ℚ) < 1 / 10 ^ (k + d) := by positivity
    linarith

/-- Since the digits are not eventually `9`, the bound can be improved by `10^{-(m+1)}`. -/
theorem trunc_lt_strict (α : Dec) {k m : ℕ} (hm : k ≤ m) (h9 : α.b m ≠ 9) (j : ℕ) :
    trunc α j < trunc α k + 1 / 10 ^ k - 1 / 10 ^ (m + 1) := by
  have h1 := trunc_lt α j (m + 1)
  have h2 := trunc_succ α m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h3 := trunc_add_le α k d
  have hb : (α.b (k + d) : ℚ) ≤ 8 := by
    have := α.le_nine (k + d)
    have : α.b (k + d) ≤ 8 := by omega
    exact_mod_cast this
  have hp : (0 : ℚ) < 10 ^ (k + d) := by positivity
  have e1 : (1 : ℚ) / 10 ^ (k + d) = 10 * (1 / 10 ^ (k + d + 1)) := by
    rw [pow_succ]; field_simp
  have e2 : (α.b (k + d) : ℚ) / 10 ^ (k + d + 1) ≤ 8 * (1 / 10 ^ (k + d + 1)) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hb (by positivity)
  linarith

/-! ## The cut of a decimal -/

/-- The Dedekind cut `{x ∈ Q : x < αₖ for some k}` of the decimal `α`. -/
def toCut (α : Dec) : Cut :=
  Cut.mk' {x | ∃ k, x < trunc α k}
    (by rintro x ⟨k, hk⟩ y hy; exact ⟨k, lt_trans hy hk⟩)
    (α.a - 1) ⟨0, by rw [trunc_zero]; linarith⟩
    (α.a + 1) (by
      rintro ⟨k, hk⟩
      have := trunc_lt α k 0
      rw [trunc_zero] at this; simp at this; linarith)
    (by rintro x ⟨k, hk⟩; exact ⟨(x + trunc α k) / 2, ⟨k, by linarith⟩, by linarith⟩)

theorem mem_toCut {α : Dec} {x : ℚ} : x ∈ toCut α ↔ ∃ k, x < trunc α k := Iff.rfl

theorem not_mem_toCut {α : Dec} {x : ℚ} : x ∉ toCut α ↔ ∀ k, trunc α k ≤ x := by
  rw [mem_toCut]; push_neg; rfl

/-- The key comparison: if `αₖ + 10⁻ᵏ ≤ βₖ` then `α < β` as cuts. -/
theorem toCut_lt_of {α β : Dec} (k : ℕ) (h : trunc α k + 1 / 10 ^ k ≤ trunc β k) :
    toCut α < toCut β := by
  obtain ⟨m, hm, h9⟩ := α.not_nine k
  rw [Cut.lt_iff_exists]
  have hq : (0 : ℚ) < 1 / 10 ^ (m + 1) := by positivity
  refine ⟨trunc β k - 1 / 10 ^ (m + 1), ⟨k, by linarith⟩, ?_⟩
  rintro ⟨j, hj⟩
  have := trunc_lt_strict α hm h9 j
  linarith

/-- The lexicographic order of part (a) goes over to the order of the cuts. -/
theorem toCut_lt_toCut {α β : Dec} (h : lt α β) : toCut α < toCut β := by
  rcases h with h | ⟨ha, n, hn, hj⟩
  · apply toCut_lt_of 0
    rw [trunc_zero, trunc_zero]
    have : α.a + 1 ≤ β.a := h
    have : (α.a : ℚ) + 1 ≤ β.a := by exact_mod_cast this
    simpa using this
  · apply toCut_lt_of (n + 1)
    have htr : trunc α n = trunc β n := by
      unfold trunc; rw [ha]
      congr 1
      exact Finset.sum_congr rfl fun j hj' => by rw [hj j (Finset.mem_range.mp hj')]
    rw [trunc_succ, trunc_succ, htr]
    have hb : (α.b n : ℚ) + 1 ≤ β.b n := by exact_mod_cast hn
    have : (α.b n : ℚ) / 10 ^ (n + 1) + 1 / 10 ^ (n + 1) ≤ (β.b n : ℚ) / 10 ^ (n + 1) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hb (by positivity)
    linarith

theorem toCut_injective : Function.Injective toCut := by
  intro α β h
  by_contra hne
  rcases lt_total hne with h' | h'
  · exact (toCut_lt_toCut h').ne h
  · exact (toCut_lt_toCut h').ne h.symm

theorem lt_iff_toCut {α β : Dec} : lt α β ↔ toCut α < toCut β := by
  refine ⟨toCut_lt_toCut, fun h => ?_⟩
  rcases lt_total (fun e : α = β => h.ne (congrArg toCut e)) with h' | h'
  · exact h'
  · exact absurd (toCut_lt_toCut h') (not_lt.mpr h.le)

theorem le_iff_toCut {α β : Dec} : le α β ↔ toCut α ≤ toCut β := by
  unfold le; rw [lt_iff_toCut]
  constructor
  · rintro (h | rfl)
    · exact h.le
    · exact le_rfl
  · intro h; rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (toCut_injective h)

/-- **Problem 2 (a)**, directly: `lt` is transitive. -/
theorem problem2_a_trans_direct {α β γ : Dec} (h1 : lt α β) (h2 : lt β γ) : lt α γ :=
  lt_iff_toCut.mpr (lt_trans (lt_iff_toCut.mp h1) (lt_iff_toCut.mp h2))

/-! ## Every cut is the cut of a decimal -/

/-- `q ≤ γ` for a rational `q` and a cut `γ`: every rational `x < q` lies in `γ`. -/
def LeC (q : ℚ) (γ : Cut) : Prop := ∀ x : ℚ, x < q → x ∈ γ

theorem exists_floor (γ : Cut) (n : ℕ) :
    ∃ F : ℤ, LeC (F / 10 ^ n) γ ∧ ∀ z : ℤ, LeC (z / 10 ^ n) γ → z ≤ F := by
  apply Int.exists_greatest_of_bdd
  · obtain ⟨b, hb⟩ := γ.exists_not_mem
    refine ⟨⌈b * 10 ^ n⌉, fun z hz => ?_⟩
    have h1 : (z : ℚ) / 10 ^ n ≤ b := by
      by_contra hc; push_neg at hc; exact hb (hz b hc)
    have h2 : (z : ℚ) ≤ b * 10 ^ n := by rwa [div_le_iff₀ (by positivity)] at h1
    have h3 := Int.le_ceil (b * 10 ^ n)
    exact_mod_cast h2.trans h3
  · obtain ⟨y, hy⟩ := γ.exists_mem
    refine ⟨⌊y * 10 ^ n⌋, fun x hx => Cut.down hy (lt_of_lt_of_le hx ?_)⟩
    rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

/-- `F γ n = ⌊10ⁿ γ⌋`. -/
def F (γ : Cut) (n : ℕ) : ℤ := (exists_floor γ n).choose

theorem F_le (γ : Cut) (n : ℕ) : LeC (F γ n / 10 ^ n) γ := (exists_floor γ n).choose_spec.1

theorem le_F (γ : Cut) (n : ℕ) {z : ℤ} (h : LeC (z / 10 ^ n) γ) : z ≤ F γ n :=
  (exists_floor γ n).choose_spec.2 z h

theorem not_F_succ (γ : Cut) (n : ℕ) : ¬ LeC (((F γ n : ℚ) + 1) / 10 ^ n) γ := by
  intro h
  have := le_F γ n (z := F γ n + 1) (by push_cast; exact h)
  omega

theorem F_digit (γ : Cut) (n : ℕ) :
    10 * F γ n ≤ F γ (n + 1) ∧ F γ (n + 1) < 10 * F γ n + 10 := by
  constructor
  · apply le_F
    have e : (((10 * F γ n : ℤ) : ℚ)) / 10 ^ (n + 1) = (F γ n : ℚ) / 10 ^ n := by
      push_cast; rw [pow_succ]; field_simp
    rw [e]; exact F_le γ n
  · by_contra hc; push_neg at hc
    apply not_F_succ γ n
    intro x hx
    apply F_le γ (n + 1) x
    have : (10 : ℚ) * F γ n + 10 ≤ F γ (n + 1) := by exact_mod_cast hc
    have e : ((F γ n : ℚ) + 1) / 10 ^ n = (10 * F γ n + 10) / 10 ^ (n + 1) := by
      rw [pow_succ]; field_simp
    rw [e] at hx
    exact lt_of_lt_of_le hx (div_le_div_of_nonneg_right this (by positivity))

/-- The decimal expansion of a cut. -/
def ofCut (γ : Cut) : Dec where
  a := F γ 0
  b n := (F γ (n + 1) - 10 * F γ n).toNat
  le_nine n := by have := F_digit γ n; omega
  not_nine := by
    by_contra hc
    push_neg at hc
    obtain ⟨N, hN⟩ := hc
    have h9 : ∀ n, N ≤ n → F γ (n + 1) - 10 * F γ n = 9 := fun n hn => by
      have := hN n hn; have := F_digit γ n; omega
    have key : ∀ j : ℕ, F γ (N + j) = 10 ^ j * (F γ N + 1) - 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := h9 (N + j) (by omega)
        rw [show N + (j + 1) = N + j + 1 by ring]
        rw [ih] at this
        have hp : (10 : ℤ) ^ (j + 1) = 10 ^ j * 10 := pow_succ _ _
        rw [hp]; linarith
    apply not_F_succ γ N
    intro x hx
    obtain ⟨j, hj⟩ := exists_pow_lt (show 0 < ((F γ N : ℚ) + 1) / 10 ^ N - x by linarith)
    apply F_le γ (N + j) x
    have e : (F γ (N + j) : ℚ) / 10 ^ (N + j) =
        ((F γ N : ℚ) + 1) / 10 ^ N - 1 / 10 ^ (N + j) := by
      rw [key j]; push_cast; rw [pow_add]; field_simp
    rw [e]
    have := pow_anti (show j ≤ N + j by omega)
    linarith

theorem ofCut_b_cast (γ : Cut) (n : ℕ) :
    ((ofCut γ).b n : ℚ) = ((F γ (n + 1) - 10 * F γ n : ℤ) : ℚ) := by
  show (((F γ (n + 1) - 10 * F γ n).toNat : ℕ) : ℚ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := F_digit γ n; omega)]

theorem trunc_ofCut (γ : Cut) (k : ℕ) : trunc (ofCut γ) k = (F γ k : ℚ) / 10 ^ k := by
  induction k with
  | zero => rw [trunc_zero]; simp [ofCut]
  | succ k ih =>
    rw [trunc_succ, ih, ofCut_b_cast]
    push_cast; rw [pow_succ]; field_simp; ring

theorem toCut_ofCut (γ : Cut) : toCut (ofCut γ) = γ := by
  ext x
  rw [mem_toCut]
  constructor
  · rintro ⟨k, hk⟩
    rw [trunc_ofCut] at hk
    exact F_le γ k x hk
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Cut.no_max hx
    obtain ⟨k, hk⟩ := exists_pow_lt (show 0 < y - x by linarith)
    have hn := not_F_succ γ k
    unfold LeC at hn; push_neg at hn
    obtain ⟨w, hw, hwγ⟩ := hn
    have hyw := Cut.lt_of_mem_of_not_mem hy hwγ
    refine ⟨k, ?_⟩
    rw [trunc_ofCut]
    have e : ((F γ k : ℚ) + 1) / 10 ^ k = F γ k / 10 ^ k + 1 / 10 ^ k := by rw [add_div]
    linarith

theorem ofCut_toCut (α : Dec) : ofCut (toCut α) = α := toCut_injective (toCut_ofCut _)

/-- The decimals and the Dedekind cuts are in bijection (an order isomorphism, by
`lt_iff_toCut`). -/
def eqvCut : Dec ≃ Cut where
  toFun := toCut
  invFun := ofCut
  left_inv := ofCut_toCut
  right_inv := toCut_ofCut

/-! ## (a) The least upper bound property -/

open Classical in
/-- The least upper bound of a set of decimals (the decimal of the least upper bound of the
corresponding cuts; an arbitrary value if `A` is empty or unbounded). -/
def supD (A : Set Dec) : Dec :=
  if h : A.Nonempty ∧ BddAbove (toCut '' A) then
    ofCut (Cut.exists_lub (toCut '' A) (h.1.image _) h.2).choose
  else ofCut 0

theorem isLUB_supD {A : Set Dec} (hne : A.Nonempty) (hb : BddAbove (toCut '' A)) :
    IsLUB (toCut '' A) (toCut (supD A)) := by
  unfold supD; rw [dif_pos ⟨hne, hb⟩, toCut_ofCut]
  exact (Cut.exists_lub (toCut '' A) (hne.image _) hb).choose_spec

/-- **Problem 2 (a)**, directly: with the lexicographic order, every nonempty set of decimals
which is bounded above has a least upper bound. -/
theorem problem2_a_direct (A : Set Dec) (hne : A.Nonempty) (hb : ∃ x, IsUpperBound A x) :
    IsLeastUpperBound A (supD A) := by
  obtain ⟨M, hM⟩ := hb
  have hbdd : BddAbove (toCut '' A) := ⟨toCut M, by
    rintro _ ⟨α, hα, rfl⟩; exact le_iff_toCut.mp (hM α hα)⟩
  obtain ⟨h1, h2⟩ := isLUB_supD hne hbdd
  refine ⟨fun α hα => le_iff_toCut.mpr (h1 ⟨α, hα, rfl⟩), fun y hy => ?_⟩
  rw [le_iff_toCut]
  exact h2 (by rintro _ ⟨α, hα, rfl⟩; exact le_iff_toCut.mp (hy α hα))

/-! ## (b) The operations -/

/-- Spivak's `r′`: the decimal whose value is the rational `r`. -/
def primeD (r : ℚ) : Dec := ofCut (Cut.ofRat r)

theorem toCut_primeD (r : ℚ) : toCut (primeD r) = Cut.ofRat r := toCut_ofCut _

/-- The least upper bound of `{(cₖ)′}` is the cut `{x : x < cₖ for some k}`. -/
theorem toCut_sup_range (c : ℕ → ℚ) (γ : Cut) (h : ∀ x, x ∈ γ ↔ ∃ k, x < c k) :
    toCut (supD (Set.range fun k => primeD (c k))) = γ := by
  have hγ : IsLUB (toCut '' Set.range fun k => primeD (c k)) γ := by
    constructor
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [toCut_primeD, Cut.le_def']
      intro x hx; exact (h x).mpr ⟨k, hx⟩
    · intro δ hδ
      rw [Cut.le_def']
      intro x hx
      obtain ⟨k, hk⟩ := (h x).mp hx
      have := hδ ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [toCut_primeD, Cut.le_def'] at this
      exact this x hk
  exact (isLUB_supD (A := Set.range fun k => primeD (c k)) ⟨primeD (c 0), 0, rfl⟩ ⟨γ, hγ.1⟩).unique hγ

/-- For `r = a + ∑_{n ≤ k} bₙ 10⁻ⁿ`, `r′` is `(a, {b'ₙ})` with `b'ₙ = bₙ` for `n ≤ k` and
`b'ₙ = 0` for `n > k`. -/
theorem primeD_finite (a : ℤ) (b : ℕ → ℕ) (hb : ∀ n, b n ≤ 9) (k : ℕ) :
    primeD (a + ∑ n ∈ Finset.range k, (b n : ℚ) / 10 ^ (n + 1)) = finDec a b hb k := by
  set v : ℚ := a + ∑ n ∈ Finset.range k, (b n : ℚ) / 10 ^ (n + 1)
  have hk : trunc (finDec a b hb k) k = v := by
    unfold trunc; simp only [v, finDec]
    congr 1
    exact Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_range.mp hn)]
  have hd : ∀ d, trunc (finDec a b hb k) (k + d) = v := by
    intro d
    induction d with
    | zero => exact hk
    | succ d ih =>
      rw [show k + (d + 1) = k + d + 1 by omega, trunc_succ, ih]
      simp [finDec]
  apply toCut_injective
  rw [toCut_primeD]
  ext x
  rw [mem_toCut, Cut.mem_ofRat]
  constructor
  · intro hx; exact ⟨k, by rw [hk]; exact hx⟩
  · rintro ⟨j, hj⟩
    have := trunc_mono (finDec a b hb k) (le_max_left j k)
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le (le_max_right j k)
    rw [hd', hd] at this
    linarith

/-- **Problem 2 (b).** `α + β = sup{(αₖ + βₖ)′ : k a natural number}`. -/
def spivakAddD (α β : Dec) : Dec := supD (Set.range fun k => primeD (trunc α k + trunc β k))

theorem toCut_spivakAddD (α β : Dec) : toCut (spivakAddD α β) = toCut α + toCut β := by
  apply toCut_sup_range
  intro x
  rw [Cut.add_def]
  constructor
  · rintro ⟨y, ⟨k1, hk1⟩, z, ⟨k2, hk2⟩, rfl⟩
    refine ⟨max k1 k2, ?_⟩
    have := trunc_mono α (le_max_left k1 k2)
    have := trunc_mono β (le_max_right k1 k2)
    linarith
  · rintro ⟨k, hk⟩
    set d := trunc α k + trunc β k - x
    refine ⟨trunc α k - d / 2, ⟨k, by linarith⟩, x - (trunc α k - d / 2), ⟨k, by linarith⟩, by ring⟩

/-- The negative: `-α = sup{(-(αₖ + 10⁻ᵏ))′}`. -/
def spivakNegD (α : Dec) : Dec := supD (Set.range fun k => primeD (-(trunc α k + 1 / 10 ^ k)))

theorem toCut_spivakNegD (α : Dec) : toCut (spivakNegD α) = -toCut α := by
  apply toCut_sup_range
  intro x
  rw [Cut.mem_neg_iff]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [not_mem_toCut] at hy
    obtain ⟨k, hk⟩ := exists_pow_lt (show 0 < -x - y by linarith)
    exact ⟨k, by linarith [hy k]⟩
  · rintro ⟨k, hk⟩
    refine ⟨trunc α k + 1 / 10 ^ k, ?_, by linarith⟩
    rw [not_mem_toCut]; intro j; exact (trunc_lt α j k).le

/-- The decimal `(z, 000…)`. -/
def constDec (z : ℤ) : Dec where
  a := z
  b _ := 0
  le_nine _ := by norm_num
  not_nine N := ⟨N, le_rfl, by norm_num⟩

theorem trunc_constDec (z : ℤ) (k : ℕ) : trunc (constDec z) k = z := by
  simp [trunc, constDec]

theorem toCut_constDec (z : ℤ) : toCut (constDec z) = Cut.ofRat z := by
  ext x; rw [mem_toCut, Cut.mem_ofRat]; simp only [trunc_constDec]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem toCut_nonneg {α : Dec} (h : 0 ≤ α.a) : 0 ≤ toCut α := by
  rw [Cut.zero_le_iff]
  intro x hx
  exact ⟨0, by rw [trunc_zero]; have : (0 : ℚ) ≤ α.a := by exact_mod_cast h
               linarith⟩

theorem toCut_neg_of {α : Dec} (h : α.a < 0) : toCut α < 0 := by
  have : lt α (constDec 0) := Or.inl h
  rw [lt_iff_toCut, toCut_constDec, Int.cast_zero] at this
  exact this

/-- For `α, β ≥ 0`: `α · β = sup{(αₖ · βₖ)′}`. -/
def spivakMulNND (α β : Dec) : Dec := supD (Set.range fun k => primeD (trunc α k * trunc β k))

theorem toCut_spivakMulNND {α β : Dec} (hα : 0 ≤ α.a) (hβ : 0 ≤ β.a) :
    toCut (spivakMulNND α β) = toCut α * toCut β := by
  rw [Cut.mul_nn (toCut_nonneg hα) (toCut_nonneg hβ)]
  have tα : ∀ k, (0 : ℚ) ≤ trunc α k := fun k =>
    le_trans (by exact_mod_cast hα) (a_le_trunc α k)
  have tβ : ∀ k, (0 : ℚ) ≤ trunc β k := fun k =>
    le_trans (by exact_mod_cast hβ) (a_le_trunc β k)
  apply toCut_sup_range
  intro z
  rw [Cut.mem_mulNN]
  constructor
  · rintro ⟨x, ⟨k1, hk1⟩, y, ⟨k2, hk2⟩, h⟩
    refine ⟨max k1 k2, lt_of_lt_of_le h ?_⟩
    have e1 := trunc_mono α (le_max_left k1 k2)
    have e2 := trunc_mono β (le_max_right k1 k2)
    have f1 : max x 0 ≤ trunc α (max k1 k2) := max_le (by linarith) (tα _)
    have f2 : max y 0 ≤ trunc β (max k1 k2) := max_le (by linarith) (tβ _)
    exact mul_le_mul f1 f2 (le_max_right _ _) (tα _)
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv, hzv⟩ := Cut.approx (tα k) hk
    rw [mul_comm] at hzv
    obtain ⟨u, hu, hzu⟩ := Cut.approx (le_max_right v 0) hzv
    exact ⟨u, ⟨k, hu⟩, v, ⟨k, hv⟩, by rw [mul_comm]; exact hzu⟩

/-- **Problem 2 (b)**, multiplication (with the rule of signs; see the **Correction to
Spivak** in `Chapter29Problems`, re-proved below as `problem2_b_naive_mul_fails_direct`):
`α ≥ 0` means `a ≥ 0`. -/
def spivakMulD (α β : Dec) : Dec :=
  if 0 ≤ α.a then
    (if 0 ≤ β.a then spivakMulNND α β else spivakNegD (spivakMulNND α (spivakNegD β)))
  else
    (if 0 ≤ β.a then spivakNegD (spivakMulNND (spivakNegD α) β)
      else spivakMulNND (spivakNegD α) (spivakNegD β))

theorem negD_a_nonneg {α : Dec} (h : ¬ 0 ≤ α.a) : 0 ≤ (spivakNegD α).a := by
  by_contra hc
  have h1 := toCut_neg_of (lt_of_not_ge hc)
  have h2 := toCut_neg_of (lt_of_not_ge h)
  rw [toCut_spivakNegD] at h1
  linarith

theorem toCut_spivakMulD (α β : Dec) : toCut (spivakMulD α β) = toCut α * toCut β := by
  unfold spivakMulD
  split_ifs with h1 h2 h2
  · exact toCut_spivakMulNND h1 h2
  · rw [toCut_spivakNegD, toCut_spivakMulNND h1 (negD_a_nonneg h2), toCut_spivakNegD]; ring
  · rw [toCut_spivakNegD, toCut_spivakMulNND (negD_a_nonneg h1) h2, toCut_spivakNegD]; ring
  · rw [toCut_spivakMulNND (negD_a_nonneg h1) (negD_a_nonneg h2), toCut_spivakNegD,
      toCut_spivakNegD]; ring

/-- **Problem 2 (b)**, inverses (the hardest point): for `α > 0`,
`α⁻¹ = sup{(1/(αₖ + 10⁻ᵏ))′}`. -/
def spivakInvPosD (α : Dec) : Dec :=
  supD (Set.range fun k => primeD (1 / (trunc α k + 1 / 10 ^ k)))

theorem toCut_spivakInvPosD {α : Dec} (h : 0 < toCut α) :
    toCut (spivakInvPosD α) = (toCut α)⁻¹ := by
  rw [Cut.inv_of_pos h]
  obtain ⟨j, hj⟩ := Cut.zero_lt_iff.mp h
  have hpos : ∀ k, 0 < trunc α k + 1 / 10 ^ k := fun k => by linarith [trunc_lt α j k]
  apply toCut_sup_range
  intro x
  rw [Cut.mem_invPos']
  constructor
  · rintro (hx | ⟨hx0, t, ht, htx⟩)
    · exact ⟨0, lt_of_le_of_lt hx (by have := hpos 0; positivity)⟩
    · rw [not_mem_toCut] at ht
      have h1x : 0 < 1 / x := by positivity
      obtain ⟨k, hk⟩ := exists_pow_lt (show 0 < 1 / x - t by linarith)
      refine ⟨k, ?_⟩
      rw [lt_one_div hx0 (hpos k)]
      linarith [ht k]
  · rintro ⟨k, hk⟩
    rcases le_or_gt x 0 with hx | hx
    · exact Or.inl hx
    · refine Or.inr ⟨hx, trunc α k + 1 / 10 ^ k, ?_, ?_⟩
      · rw [not_mem_toCut]; intro i; exact (trunc_lt α i k).le
      · rwa [lt_one_div (hpos k) hx]

/-- The zero decimal `(0, 000…)`. -/
def zeroD : Dec := constDec 0

open Classical in
/-- The inverse: `sup{(1/(αₖ + 10⁻ᵏ))′}` for `α > 0`, `-(-α)⁻¹` for `α < 0`, and `0⁻¹ = 0`. -/
def spivakInvD (α : Dec) : Dec :=
  if lt zeroD α then spivakInvPosD α
  else if lt α zeroD then spivakNegD (spivakInvPosD (spivakNegD α)) else zeroD

theorem toCut_zeroD : toCut zeroD = 0 := toCut_constDec 0

theorem toCut_spivakInvD (α : Dec) : toCut (spivakInvD α) = (toCut α)⁻¹ := by
  unfold spivakInvD
  split_ifs with h1 h2
  · rw [lt_iff_toCut, toCut_zeroD] at h1
    exact toCut_spivakInvPosD h1
  · rw [lt_iff_toCut, toCut_zeroD] at h2
    have h3 : 0 < toCut (spivakNegD α) := by rw [toCut_spivakNegD]; exact neg_pos.mpr h2
    rw [toCut_spivakNegD, toCut_spivakInvPosD h3, toCut_spivakNegD, inv_neg, neg_neg]
  · have : α = zeroD := by
      by_contra hne
      rcases lt_total hne with h | h
      · exact h2 h
      · exact h1 h
    rw [this, toCut_zeroD, inv_zero]

/-! ## The field of decimals, with Spivak's operations -/

/-- The decimals, on which the field structure with Spivak's operations is built (a type
synonym, to avoid a clash with the structure of `Chapter29Problems`, which is transported
from Mathlib's reals). -/
def DecD : Type := Dec

/-- The cut of a decimal. -/
def cutD (α : DecD) : Cut := toCut α

theorem cutD_injective : Function.Injective cutD := toCut_injective

instance : Zero DecD := ⟨zeroD⟩
instance : One DecD := ⟨constDec 1⟩
instance : Add DecD := ⟨spivakAddD⟩
instance : Neg DecD := ⟨spivakNegD⟩
instance : Mul DecD := ⟨spivakMulD⟩
instance : Inv DecD := ⟨spivakInvD⟩

theorem cutD_zero : cutD 0 = 0 := toCut_zeroD
theorem cutD_one : cutD 1 = 1 := toCut_constDec 1
theorem cutD_add (α β : DecD) : cutD (α + β) = cutD α + cutD β := toCut_spivakAddD α β
theorem cutD_neg (α : DecD) : cutD (-α) = -cutD α := toCut_spivakNegD α
theorem cutD_mul (α β : DecD) : cutD (α * β) = cutD α * cutD β := toCut_spivakMulD α β
theorem cutD_inv (α : DecD) : cutD α⁻¹ = (cutD α)⁻¹ := toCut_spivakInvD α

instance addCommGroup : AddCommGroup DecD where
  add_assoc a b c := cutD_injective (by simp only [cutD_add]; exact add_assoc _ _ _)
  zero_add a := cutD_injective (by rw [cutD_add, cutD_zero, zero_add])
  add_zero a := cutD_injective (by rw [cutD_add, cutD_zero, add_zero])
  add_comm a b := cutD_injective (by rw [cutD_add, cutD_add, add_comm])
  neg_add_cancel a := cutD_injective (by rw [cutD_add, cutD_neg, cutD_zero, neg_add_cancel])
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem cutD_sub (α β : DecD) : cutD (α - β) = cutD α - cutD β := by
  rw [sub_eq_add_neg, cutD_add, cutD_neg, ← sub_eq_add_neg]

/-- **Problem 2 (b), directly.** The decimals form a field, whose operations are Spivak's
`sup{(αₖ + βₖ)′}`, … -/
instance field : Field DecD where
  __ := addCommGroup
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc a b c := cutD_injective (by simp only [cutD_mul]; exact mul_assoc _ _ _)
  one_mul a := cutD_injective (by rw [cutD_mul, cutD_one, one_mul])
  mul_one a := cutD_injective (by rw [cutD_mul, cutD_one, mul_one])
  zero_mul a := cutD_injective (by rw [cutD_mul, cutD_zero, zero_mul])
  mul_zero a := cutD_injective (by rw [cutD_mul, cutD_zero, mul_zero])
  left_distrib a b c := cutD_injective (by simp only [cutD_mul, cutD_add]; exact mul_add _ _ _)
  right_distrib a b c := cutD_injective (by simp only [cutD_mul, cutD_add]; exact add_mul _ _ _)
  mul_comm a b := cutD_injective (by rw [cutD_mul, cutD_mul, mul_comm])
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg cutD h
    rw [cutD_zero, cutD_one] at this
    exact zero_ne_one this⟩
  mul_inv_cancel a ha := cutD_injective (by
    have : cutD a ≠ 0 := fun h => ha (cutD_injective (h.trans cutD_zero.symm))
    rw [cutD_mul, cutD_inv, cutD_one, mul_inv_cancel₀ this])
  inv_zero := cutD_injective (by rw [cutD_inv, cutD_zero, inv_zero])
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- **Problem 2 (b).** The field addition is `α + β = sup{(αₖ + βₖ)′}`. -/
theorem problem2_b_add_direct (α β : DecD) : α + β = spivakAddD α β := rfl

/-- **Problem 2 (b).** The field multiplication is the "similarly defined" product (with the
sign correction). -/
theorem problem2_b_mul_direct (α β : DecD) : α * β = spivakMulD α β := rfl

/-- For `α, β ≥ 0` the product is `sup{(αₖ βₖ)′}`. -/
theorem problem2_b_mulNN_direct {α β : DecD} (hα : 0 ≤ (α : Dec).a) (hβ : 0 ≤ (β : Dec).a) :
    α * β = spivakMulNND α β := by
  show spivakMulD α β = _; unfold spivakMulD; rw [if_pos hα, if_pos hβ]

theorem problem2_b_neg_direct (α : DecD) : -α = spivakNegD α := rfl

/-- `0` and `1` are the decimals `(0, 000…)` and `(1, 000…)`. -/
theorem problem2_b_zero_direct :
    (0 : DecD) = finDec 0 (fun _ => 0) (fun _ => by norm_num) 0 :=
  Dec.ext' rfl (funext fun n => by simp only [finDec]; split_ifs <;> rfl)

theorem problem2_b_one_direct :
    (1 : DecD) = finDec 1 (fun _ => 0) (fun _ => by norm_num) 0 :=
  Dec.ext' rfl (funext fun n => by simp only [finDec]; split_ifs <;> rfl)

/-- **Problem 2 (b)**, inverses: for `α > 0`, `α⁻¹ = sup{(1/(αₖ + 10⁻ᵏ))′}`. -/
theorem problem2_b_inv_direct {α : DecD} (h : lt zeroD α) : α⁻¹ = spivakInvPosD α := by
  show spivakInvD α = _; unfold spivakInvD; rw [if_pos h]

theorem problem2_b_mul_inv_direct {α : DecD} (h : α ≠ 0) : α * α⁻¹ = 1 := mul_inv_cancel₀ h

/-- The positive decimals `P = {α : 0 < α}` (in the order of part (a)). -/
def PD (α : DecD) : Prop := lt zeroD α

theorem PD_iff (α : DecD) : PD α ↔ 0 < cutD α := by
  unfold PD; exact lt_iff_toCut.trans (by rw [toCut_zeroD]; rfl)

/-- **Problem 2 (b), directly.** The decimals form an ordered field ... -/
theorem problem2_b_ordered_direct : Chapter28.OrderedFieldP DecD PD where
  trichotomy α := by
    have h0 : α = 0 ↔ cutD α = 0 :=
      ⟨fun h => h ▸ cutD_zero, fun h => cutD_injective (h.trans cutD_zero.symm)⟩
    rw [h0, PD_iff, PD_iff, cutD_neg]
    exact Cut.trichotomy (cutD α)
  add_mem α β ha hb := by
    rw [PD_iff] at *; rw [cutD_add]; exact add_pos ha hb
  mul_mem α β ha hb := by
    rw [PD_iff] at *; rw [cutD_mul]; exact Cut.mul_pos' ha hb

/-- ... whose order is the lexicographic order of part (a) ... -/
theorem problem2_b_order_direct (α β : DecD) : Chapter28.PLt PD α β ↔ lt α β := by
  unfold Chapter28.PLt Chapter28.PGt
  rw [PD_iff, cutD_sub, sub_pos]; exact lt_iff_toCut.symm

/-- ... and which is complete. -/
theorem problem2_b_complete_direct : Chapter28.IsCompleteP PD := by
  have hge : ∀ x y : DecD, Chapter28.PGe PD x y ↔ le y x := by
    intro x y
    unfold Chapter28.PGe
    rw [show Chapter28.PGt PD x y ↔ lt y x from problem2_b_order_direct y x]
    unfold le; constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr h.symm
    · exact Or.inl h
    · exact Or.inr h.symm
  have hle : ∀ x y : DecD, Chapter28.PLe PD x y ↔ le x y := by
    intro x y
    unfold Chapter28.PLe; rw [problem2_b_order_direct]; rfl
  rintro A hne ⟨M, hM⟩
  obtain ⟨h1, h2⟩ := problem2_a_direct A hne ⟨M, fun α hα => (hge _ _).mp (hM α hα)⟩
  exact ⟨supD A, fun α hα => (hge _ _).mpr (h1 α hα),
    fun y hy => (hle _ _).mpr (h2 y fun α hα => (hge _ _).mp (hy α hα))⟩

/-- Summary: the decimals, with Spivak's operations, form a complete ordered field. -/
theorem problem2_direct_summary :
    Chapter28.OrderedFieldP DecD PD ∧ Chapter28.IsCompleteP PD :=
  ⟨problem2_b_ordered_direct, problem2_b_complete_direct⟩

/-! ## The correction, without Mathlib's reals -/

theorem trunc_minusThird (k : ℕ) : trunc minusThird k = -1 / 3 - 2 / 3 * (1 / 10 ^ k) := by
  induction k with
  | zero => rw [trunc_zero]; simp [minusThird]; norm_num
  | succ k ih =>
    rw [trunc_succ, ih]
    simp only [minusThird]
    rw [pow_succ]; push_cast; field_simp; ring

theorem toCut_minusThird : toCut minusThird = Cut.ofRat (-1 / 3) := by
  ext x
  rw [mem_toCut, Cut.mem_ofRat]
  simp only [trunc_minusThird]
  constructor
  · rintro ⟨k, hk⟩
    have : (0 : ℚ) < 1 / 10 ^ k := by positivity
    linarith
  · intro hx
    obtain ⟨k, hk⟩ := exists_pow_lt (show 0 < (-1 / 3 - x) * (3 / 2) by nlinarith)
    exact ⟨k, by linarith⟩

/-- **Correction to Spivak**, without Mathlib's reals: for `α = β = -1/3 = (-1, 666…)`, the "similar"
definition `sup{(αₖ βₖ)′}` is not the product `α · β = 1/9` of the field: already
`α₁ β₁ = (-0.4)² = 0.16 > 1/9`. -/
theorem problem2_b_naive_mul_fails_direct :
    supD (Set.range fun k => primeD (trunc minusThird k * trunc minusThird k)) ≠
      spivakMulD minusThird minusThird := by
  intro h
  have hc := congrArg toCut h
  have hprod : toCut (spivakMulD minusThird minusThird) = Cut.ofRat (1 / 9) := by
    rw [toCut_spivakMulD, toCut_minusThird, ← Cut.ofRat_mul]; norm_num
  rw [hprod] at hc
  -- `(α₁ β₁)′ = 0.16` is below the least upper bound
  have hbdd : BddAbove (toCut '' Set.range fun k => primeD (trunc minusThird k * trunc minusThird k)) := by
    refine ⟨Cut.ofRat 1, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [toCut_primeD, Cut.ofRat_le_ofRat, trunc_minusThird]
    have : (0 : ℚ) < 1 / 10 ^ k := by positivity
    have : (1 : ℚ) / 10 ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    nlinarith
  have hmem : toCut (primeD (trunc minusThird 1 * trunc minusThird 1)) ∈
      toCut '' Set.range fun k => primeD (trunc minusThird k * trunc minusThird k) :=
    ⟨_, ⟨1, rfl⟩, rfl⟩
  have hl := (isLUB_supD
    (A := Set.range fun k => primeD (trunc minusThird k * trunc minusThird k))
    ⟨primeD (trunc minusThird 0 * trunc minusThird 0), 0, rfl⟩ hbdd).1 hmem
  rw [hc, toCut_primeD, Cut.ofRat_le_ofRat, trunc_minusThird] at hl
  norm_num at hl

end Direct
end Problem2
end Chapter29
end Spivak

end
