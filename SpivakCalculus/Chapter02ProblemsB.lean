/-
# Spivak, *Calculus*, Chapter 2: the remaining problems

Problems of Chapter 2 not already in `Chapter02.lean`:

* 13(b): `∛2` and `∛3` are irrational;
* 18(c): `√2 + ∛2` is irrational (via the monic integer polynomial it satisfies
  and Problem 18(a));
* 27 and 28: the puzzle of the seventeen professors.  We formalize the
  epistemic content in the standard "possible worlds" model: a world is the set
  of professors whose work contains an error; professor `i` can distinguish two
  worlds exactly when they differ at someone other than `i`.  With Prof. X's
  public announcement, the `k` professors with errors all resign at the `k`-th
  luncheon (so all 17 resign at the 17th luncheon of the next year) and nobody
  resigns before; without it nobody ever resigns (Problem 28), although every
  professor already knew what X said.  What the announcement changes is the
  depth of mutual knowledge: "everyone knows that everyone knows … (`k` times)
  that there is an error" holds exactly when more than `k` professors have
  errors, so with 17 erroneous professors it holds 16 levels deep but not 17.
-/
import SpivakCalculus.Chapter02

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Spivak
namespace Chapter02

/-! ## Problem 13(b) -/

/-- Problem 13(b): `∛2` is irrational. -/
theorem problem13_b_two : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have := problem17_c (n := 2) (k := 3) (by norm_num) (by
    rintro ⟨m, hm⟩
    have hb : m ≤ 2 := by
      by_contra h
      push_neg at h
      have : 3 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h 3
      omega
    interval_cases m <;> omega)
  simpa using this

/-- Problem 13(b): `∛3` is irrational. -/
theorem problem13_b_three : Irrational ((3 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have := problem17_c (n := 3) (k := 3) (by norm_num) (by
    rintro ⟨m, hm⟩
    have hb : m ≤ 2 := by
      by_contra h
      push_neg at h
      have : 3 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left h 3
      omega
    interval_cases m <;> omega)
  simpa using this

/-! ## Problem 18(c) -/

/-- The polynomial `x⁶ − 6x⁴ − 4x³ + 12x² − 24x − 4` satisfied by `√2 + ∛2`. -/
theorem problem18_c_poly :
    let x := Real.sqrt 2 + (2 : ℝ) ^ ((1 : ℝ) / 3)
    x ^ 6 - 6 * x ^ 4 - 4 * x ^ 3 + 12 * x ^ 2 - 24 * x - 4 = 0 := by
  intro x
  set s := Real.sqrt 2 with hs_def
  set c := (2 : ℝ) ^ ((1 : ℝ) / 3) with hc_def
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : c ^ 3 = 2 := by
    rw [hc_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hx : x = s + c := rfl
  have hA : (x ^ 3 + 6 * x - 2) - s * (3 * x ^ 2 + 2) = 0 := by
    rw [hx]; linear_combination hc + (s - 3 * (s + c)) * hs
  linear_combination ((x ^ 3 + 6 * x - 2) + s * (3 * x ^ 2 + 2)) * hA +
    (3 * x ^ 2 + 2) ^ 2 * hs

/-- Problem 18(c): `√2 + ∛2` is irrational.  It is a root of the monic integer
polynomial `x⁶ − 6x⁴ − 4x³ + 12x² − 24x − 4`, so by Problem 18(a) it would be an
integer if it were rational; but it lies strictly between `2` and `3`. -/
theorem problem18_c : Irrational (Real.sqrt 2 + (2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  set s := Real.sqrt 2 with hs_def
  set c := (2 : ℝ) ^ ((1 : ℝ) / 3) with hc_def
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hc : c ^ 3 = 2 := by
    rw [hc_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc0 : 0 ≤ c := by positivity
  have hpoly := problem18_c_poly
  simp only at hpoly
  rw [← hs_def, ← hc_def] at hpoly
  rintro ⟨q, hq⟩
  open Polynomial in
  have key : ∃ m : ℤ, q = (m : ℚ) := by
    refine problem18_a (f := X ^ 6 - 6 * X ^ 4 - 4 * X ^ 3 + 12 * X ^ 2 - 24 * X - 4) ?_ ?_
    · monicity!
    · have : ((Polynomial.aeval q (X ^ 6 - 6 * X ^ 4 - 4 * X ^ 3 + 12 * X ^ 2 - 24 * X - 4 :
          Polynomial ℤ) : ℚ) : ℝ) = 0 := by
        simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
          map_ofNat (Polynomial.aeval q)]
        push_cast
        rw [hq]; linear_combination hpoly
      exact_mod_cast this
  obtain ⟨m, rfl⟩ := key
  push_cast at hq
  have hs1 : 1.4 < s := by nlinarith
  have hs2 : s < 1.5 := by nlinarith
  have hc1 : 1.25 < c := by nlinarith [sq_nonneg (c - 1.25), sq_nonneg c]
  have hc2 : c < 1.3 := by nlinarith [sq_nonneg (c - 1.3), sq_nonneg c]
  have h2 : (2 : ℝ) < m := by linarith
  have h3 : (m : ℝ) < 3 := by linarith
  have h2' : (2 : ℤ) < m := by exact_mod_cast h2
  have h3' : m < 3 := by exact_mod_cast h3
  omega

/-! ## Problems 27 and 28: the seventeen professors -/

section Professors

variable {n : ℕ}

/-- A *world*: the set of professors whose published work contains an error. -/
abbrev World (n : ℕ) := Finset (Fin n)

/-- Professor `i` cannot distinguish `w` from `w'`: they agree about everyone
except (possibly) `i` — each professor knows about everybody's errors but his
or her own. -/
def Indist (i : Fin n) (w w' : World n) : Prop := ∀ j, j ≠ i → (j ∈ w' ↔ j ∈ w)

instance (i : Fin n) (w w' : World n) : Decidable (Indist i w w') := by
  unfold Indist; infer_instance

/-- Given the set `S` of worlds consistent with the public information, professor
`i` in world `w` *knows* that his or her own work contains an error. -/
def Knows (S : Finset (World n)) (w : World n) (i : Fin n) : Prop :=
  ∀ w' ∈ S, Indist i w w' → i ∈ w'

instance (S : Finset (World n)) (w : World n) (i : Fin n) : Decidable (Knows S w i) := by
  unfold Knows; infer_instance

/-- Nobody announces an error at a luncheon with public information `S`. -/
def Silent (S : Finset (World n)) (w : World n) : Prop := ∀ i, ¬ Knows S w i

instance (S : Finset (World n)) (w : World n) : Decidable (Silent S w) := by
  unfold Silent; infer_instance

/-- The public information after `t` silent luncheons, starting from `S₀`: each
silent luncheon eliminates the worlds in which somebody would have resigned. -/
def info (S₀ : Finset (World n)) : ℕ → Finset (World n)
  | 0 => S₀
  | t + 1 => (info S₀ t).filter (fun w => Silent (info S₀ t) w)

theorem indist_erase {i : Fin n} {w : World n} : Indist i w (w.erase i) := by
  intro j hj; simp [Finset.mem_erase, hj]

theorem card_le_of_indist {i : Fin n} {w w' : World n} (h : Indist i w w') :
    w.card ≤ w'.card + 1 := by
  have : w.erase i ⊆ w' := by
    intro j hj
    rw [Finset.mem_erase] at hj
    exact (h j hj.1).mpr hj.2
  have h1 := Finset.card_le_card this
  have h2 := Finset.pred_card_le_card_erase (s := w) (a := i)
  omega

/-- With the public information "exactly the worlds with more than `t` erroneous
professors", professor `i` in world `w` (with `w` possible) knows of an error
exactly when `i ∈ w` and there are exactly `t + 1` erroneous professors. -/
theorem knows_iff {t : ℕ} {w : World n} (hw : t < w.card) (i : Fin n) :
    Knows (Finset.univ.filter fun w' : World n => t < w'.card) w i ↔ i ∈ w ∧ w.card = t + 1 := by
  constructor
  · intro h
    have hi : i ∈ w := h w (by simp [hw]) (fun j _ => Iff.rfl)
    refine ⟨hi, ?_⟩
    by_contra hne
    have hlt : t < (w.erase i).card := by
      rw [Finset.card_erase_of_mem hi]; omega
    have := h (w.erase i) (by simp [hlt]) indist_erase
    simp at this
  · rintro ⟨hi, hc⟩ w' hw' hind
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    by_contra hni
    have hsub : w' ⊆ w.erase i := by
      intro j hj
      rw [Finset.mem_erase]
      have hji : j ≠ i := fun h => hni (h ▸ hj)
      exact ⟨hji, (hind j hji).mp hj⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at this
    omega

/-- With Prof. X's announcement ("at least one of you has an error"), after `t`
silent luncheons the worlds still possible are exactly those with more than `t`
erroneous professors. -/
theorem info_announced (t : ℕ) :
    info (Finset.univ.filter fun w : World n => w.Nonempty) t =
      Finset.univ.filter fun w : World n => t < w.card := by
  induction t with
  | zero => ext w; simp [info, Finset.card_pos]
  | succ t ih =>
    ext w
    simp only [info, ih, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hs⟩
      by_contra hle
      have hc : w.card = t + 1 := by omega
      obtain ⟨i, hi⟩ : w.Nonempty := Finset.card_pos.mp (by omega)
      exact hs i ((knows_iff hw i).mpr ⟨hi, hc⟩)
    · intro hw
      refine ⟨by omega, fun i hk => ?_⟩
      have := ((knows_iff (by omega : t < w.card) i).mp hk).2
      omega

/-- Problem 27.  Suppose that `k ≥ 1` of the professors have errors (in the
story, all `k = 17`).  After Prof. X's announcement, at each of the first `k − 1`
luncheons (`t = 0, …, k − 2` silent luncheons before it) nobody can deduce that
he or she has erred, while at the `k`-th luncheon every professor with an error
knows it — so all 17 professors resign at the 17th luncheon of the next year. -/
theorem problem27 {w : World n} (hw : w.Nonempty) :
    let S₀ := Finset.univ.filter fun w : World n => w.Nonempty
    (∀ t, t + 1 < w.card → w ∈ info S₀ (t + 1) ∧ Silent (info S₀ t) w) ∧
      w ∈ info S₀ (w.card - 1) ∧ ∀ i, Knows (info S₀ (w.card - 1)) w i ↔ i ∈ w := by
  intro S₀
  have hpos : 0 < w.card := Finset.card_pos.mpr hw
  refine ⟨fun t ht => ?_, ?_, fun i => ?_⟩
  · refine ⟨?_, fun i hk => ?_⟩
    · rw [info_announced]; simp [ht]
    · rw [info_announced] at hk
      have := ((knows_iff (by omega : t < w.card) i).mp hk).2
      omega
  · rw [info_announced]; simp; omega
  · rw [info_announced, knows_iff (by omega)]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩

/-- Problem 27, for the department of the story: with all 17 professors in
error, nobody resigns at the first 16 luncheons and everybody resigns at the
17th. -/
theorem problem27_seventeen :
    let S₀ := Finset.univ.filter fun w : World 17 => w.Nonempty
    (∀ t < 16, Silent (info S₀ t) Finset.univ) ∧ ∀ i, Knows (info S₀ 16) Finset.univ i := by
  intro S₀
  have h := problem27 (w := (Finset.univ : World 17)) Finset.univ_nonempty
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact ⟨fun t ht => (h.1 t (by omega)).2, fun i => (h.2.2 i).mpr (Finset.mem_univ i)⟩

/-- Without an announcement (all worlds possible), nobody ever learns anything:
the public information never changes and nobody ever resigns. -/
theorem info_unannounced (t : ℕ) : info (Finset.univ : Finset (World n)) t = Finset.univ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    ext w
    simp only [info, ih, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hk
    have := hk (w.erase i) (Finset.mem_univ _) indist_erase
    simp at this

/-- "Everyone knows `φ`": `φ` holds in every world any professor considers
possible. -/
def EveryoneKnows (φ : World n → Prop) (w : World n) : Prop :=
  ∀ i w', Indist i w w' → φ w'

/-- `k`-fold mutual knowledge that somebody has erred holds exactly when more
than `k` professors have erred. -/
theorem everyoneKnows_iter (hn : 0 < n) (k : ℕ) (w : World n) :
    (EveryoneKnows^[k] (fun w : World n => w.Nonempty)) w ↔ k < w.card := by
  induction k generalizing w with
  | zero => simp [Finset.card_pos]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [EveryoneKnows, ih]
    constructor
    · intro h
      by_cases hw : w.Nonempty
      · obtain ⟨i, hi⟩ := hw
        have := h i (w.erase i) indist_erase
        rw [Finset.card_erase_of_mem hi] at this
        omega
      · have := h ⟨0, hn⟩ w (fun _ _ => Iff.rfl)
        rw [Finset.not_nonempty_iff_eq_empty.mp hw] at this
        simp at this
    · intro h i w' hind
      have := card_le_of_indist hind
      omega

/-- Problem 28.  Each professor already knew what Prof. X asserted (indeed,
with 17 erroneous professors, "everyone knows that everyone knows … that there
is an error" holds 16 levels deep), and without the announcement nobody would
ever resign.  What X's public statement changed is that it became *common*
knowledge: the 17th level of mutual knowledge was missing before. -/
theorem problem28 :
    (∀ i w', Indist i (Finset.univ : World 17) w' → w'.Nonempty) ∧
      (EveryoneKnows^[16] (fun w : World 17 => w.Nonempty)) Finset.univ ∧
      ¬ (EveryoneKnows^[17] (fun w : World 17 => w.Nonempty)) Finset.univ ∧
      ∀ t, Silent (info (Finset.univ : Finset (World 17)) t) Finset.univ := by
  refine ⟨fun i w' h => ?_, ?_, ?_, fun t i hk => ?_⟩
  · have := (everyoneKnows_iter (n := 17) (by norm_num) 1 Finset.univ).mpr (by simp)
    exact this i w' h
  · rw [everyoneKnows_iter (by norm_num)]; simp
  · rw [everyoneKnows_iter (by norm_num)]; simp
  · rw [info_unannounced] at hk
    have := hk (Finset.univ.erase i) (Finset.mem_univ _) indist_erase
    simp at this

end Professors

end Chapter02
end Spivak
