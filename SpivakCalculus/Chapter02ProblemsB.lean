/-
# Spivak, *Calculus*, Chapter 2: the remaining problems

Problems of Chapter 2 not already in `Chapter02.lean`:

* 13(b): `∛2` and `∛3` are irrational;
* 18(c): `√2 + ∛2` is irrational (via the monic integer polynomial it satisfies
  and Problem 18(a));
* 26: the Towers of Hanoi — a model of legal moves, and the proof that `2ⁿ - 1`
  moves suffice and are necessary;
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
      push Not at h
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
      push Not at h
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

/-! ## Problem 26: the Towers of Hanoi, with an actual model of legal moves

A configuration records the spindle of each ring; a move is legal when the moved
ring is on top of its spindle and is not placed on a smaller ring.  We prove the
stack can be moved in `2ⁿ - 1` moves and that no sequence of legal moves does it
in fewer (the largest ring must move at least once; before its first move and
after its last move all smaller rings form a complete tower on a single spindle).
-/

namespace Hanoi

/-- A configuration of `n` rings (ring `0` is the smallest) on the three spindles. -/
abbrev Config (n : ℕ) := Fin n → Fin 3

/-- A legal move: exactly one ring `r` changes spindle; it must be on top of its
spindle (no smaller ring on the same spindle) and may not be placed on a smaller
ring (no smaller ring on the target spindle). -/
def Move {n : ℕ} (c c' : Config n) : Prop :=
  ∃ r : Fin n, c' r ≠ c r ∧ (∀ j, j ≠ r → c' j = c j) ∧ ∀ j, j < r → c j ≠ c r ∧ c j ≠ c' r

/-- `w 0, w 1, …, w k` is a sequence of `k` legal moves. -/
def IsWalk {n : ℕ} (w : ℕ → Config n) (k : ℕ) : Prop := ∀ i < k, Move (w i) (w (i + 1))

/-- Forget the largest ring. -/
def init {n : ℕ} (c : Config (n + 1)) : Config n := fun j => c j.castSucc

theorem move_snoc {n : ℕ} {c c' : Config n} (h : Move c c') (p : Fin 3) :
    Move (Fin.snoc c p : Config (n + 1)) (Fin.snoc c' p) := by
  obtain ⟨r, h1, h2, h3⟩ := h
  refine ⟨r.castSucc, by simpa using h1, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact h2 j' (fun h => hj (by rw [h]))
    · simp
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact h3 j' (Fin.castSucc_lt_castSucc_iff.mp hj)
    · exact absurd hj (not_lt.mpr (Fin.le_last _))

theorem move_init {n : ℕ} {c c' : Config (n + 1)} (h : Move c c')
    (hb : c (Fin.last n) = c' (Fin.last n)) : Move (init c) (init c') := by
  obtain ⟨r, h1, h2, h3⟩ := h
  rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
  · refine ⟨r', h1, fun j hj => h2 _ (fun h => hj (Fin.castSucc_injective _ h)),
      fun j hj => h3 _ (Fin.castSucc_lt_castSucc_iff.mpr hj)⟩
  · exact absurd hb.symm h1

theorem big_move {n : ℕ} {c c' : Config (n + 1)} (h : Move c c')
    (hb : c (Fin.last n) ≠ c' (Fin.last n)) :
    (∀ j : Fin n, c' j.castSucc = c j.castSucc) ∧
      ∀ j : Fin n, c j.castSucc ≠ c (Fin.last n) ∧ c j.castSucc ≠ c' (Fin.last n) := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have hr : r = Fin.last n := by
    by_contra hr; exact hb (h2 _ (Ne.symm hr)).symm
  subst hr
  exact ⟨fun j => h2 _ (Fin.castSucc_lt_last j).ne, fun j => h3 _ (Fin.castSucc_lt_last j)⟩

theorem fin3_third : ∀ a p : Fin 3, a ≠ p →
    ∃ t : Fin 3, t ≠ a ∧ t ≠ p ∧ ∀ x : Fin 3, x ≠ a → x ≠ p → x = t := by
  decide

/-- **Problem 26, lower bound.** Moving a stack of `n` rings from one spindle to
another takes at least `2ⁿ - 1` moves. -/
theorem lower (n : ℕ) : ∀ (w : ℕ → Config n) (k : ℕ) (a b : Fin 3), a ≠ b →
    w 0 = (fun _ => a) → w k = (fun _ => b) → IsWalk w k → 2 ^ n - 1 ≤ k := by
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro w k a b hab h0 hk hw
    classical
    set big := Fin.last n with hbig
    let P : ℕ → Prop := fun i => i < k ∧ w i big ≠ w (i + 1) big
    have hex : ∃ i, P i := by
      by_contra hne
      have hne' : ∀ i < k, w i big = w (i + 1) big := fun i hi => by
        by_contra hc; exact hne ⟨i, hi, hc⟩
      have : ∀ i ≤ k, w i big = a := by
        intro i hi
        induction i with
        | zero => rw [h0]
        | succ i ihi => rw [← hne' i (by omega), ihi (by omega)]
      have := this k le_rfl
      rw [hk] at this
      exact hab this.symm
    -- the first move of the largest ring
    set i1 := Nat.find hex with hi1_def
    have hi1 : P i1 := Nat.find_spec hex
    have before : ∀ i ≤ i1, w i big = a := by
      intro i hi
      induction i with
      | zero => rw [h0]
      | succ i ihi =>
        have hnot : ¬ P i := Nat.find_min hex (by omega)
        have : w i big = w (i + 1) big := by
          by_contra hc; exact hnot ⟨by omega, hc⟩
        rw [← this, ihi (by omega)]
    obtain ⟨small1, side1⟩ := big_move (hw i1 hi1.1) hi1.2
    obtain ⟨t, hta, htp, ht⟩ := fin3_third _ _ hi1.2
    rw [before i1 le_rfl] at hta
    have seg1 := ih (fun i => init (w i)) i1 a t (Ne.symm hta)
      (by funext j; simp only [init]; rw [h0])
      (by funext j; exact ht _ (side1 j).1 (side1 j).2)
      (fun i hi => move_init (hw i (by omega)) (by
        rw [before i hi.le, before (i + 1) hi]))
    -- the last move of the largest ring
    set i2 := Nat.findGreatest P k with hi2_def
    have hi2 : P i2 := Nat.findGreatest_spec (m := i1) hi1.1.le hi1
    have h12 : i1 ≤ i2 := Nat.le_findGreatest hi1.1.le hi1
    have after : ∀ d, i2 < k - d → w (k - d) big = b := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.sub_zero, hk]
      | succ d ihd =>
        intro hd
        have hnot : ¬ P (k - (d + 1)) := Nat.findGreatest_is_greatest (by omega) (by omega)
        have : w (k - (d + 1)) big = w (k - (d + 1) + 1) big := by
          by_contra hc; exact hnot ⟨by omega, hc⟩
        rw [this, show k - (d + 1) + 1 = k - d by omega, ihd (by omega)]
    have after' : ∀ i, i2 < i → i ≤ k → w i big = b := by
      intro i hi hik
      have := after (k - i) (by omega)
      rwa [show k - (k - i) = i by omega] at this
    obtain ⟨small2, side2⟩ := big_move (hw i2 hi2.1) hi2.2
    obtain ⟨t', hta', htp', ht'⟩ := fin3_third _ _ hi2.2
    rw [after' (i2 + 1) (by omega) hi2.1] at htp'
    have seg2 := ih (fun i => init (w (i2 + 1 + i))) (k - (i2 + 1)) t' b htp'
      (by funext j; simp only [init, Nat.add_zero]; rw [small2 j]
          exact ht' _ (side2 j).1 (side2 j).2)
      (by funext j; simp only [init]; rw [show i2 + 1 + (k - (i2 + 1)) = k by omega, hk])
      (fun i hi => move_init (hw (i2 + 1 + i) (by omega))
        ((after' (i2 + 1 + i) (by omega) (by omega)).trans
          (after' (i2 + 1 + (i + 1)) (by omega) (by omega)).symm))
    have hk2 : i2 < k := hi2.1
    rw [pow_succ]
    generalize 2 ^ n = M at *
    omega

/-- **Problem 26, upper bound.** A stack of `n` rings can be moved from any
spindle to any other in `2ⁿ - 1` moves. -/
theorem upper (n : ℕ) : ∀ a b : Fin 3, a ≠ b → ∃ w : ℕ → Config n,
    w 0 = (fun _ => a) ∧ w (2 ^ n - 1) = (fun _ => b) ∧ IsWalk w (2 ^ n - 1) := by
  induction n with
  | zero =>
    intro a b _
    exact ⟨fun _ _ => a, rfl, funext fun i => i.elim0, fun i hi => by simp at hi⟩
  | succ n ih =>
    intro a b hab
    obtain ⟨t, hta, htb, -⟩ := fin3_third a b hab
    obtain ⟨w1, h10, h1e, hw1⟩ := ih a t (Ne.symm hta)
    obtain ⟨w2, h20, h2e, hw2⟩ := ih t b htb
    set N := 2 ^ n - 1 with hN
    have hpow : 2 ^ (n + 1) - 1 = N + 1 + N := by
      rw [pow_succ, hN]; have := Nat.one_le_two_pow (n := n); omega
    refine ⟨fun i => if i ≤ N then (Fin.snoc (w1 i) a : Config (n + 1))
      else Fin.snoc (w2 (i - (N + 1))) b, ?_, ?_, ?_⟩
    · simp only [Nat.zero_le, if_true, h10]
      funext j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl <;> simp
    · rw [hpow]
      simp only [show ¬ (N + 1 + N ≤ N) by omega, if_false, show N + 1 + N - (N + 1) = N by omega,
        h2e]
      funext j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl <;> simp
    · rw [hpow]
      intro i hi
      rcases lt_trichotomy i N with h | h | h
      · simp only [show i ≤ N by omega, show i + 1 ≤ N by omega, if_true]
        exact move_snoc (hw1 i h) a
      · rw [h]
        simp only [le_refl, if_true, show ¬ (N + 1 ≤ N) by omega, if_false,
          show N + 1 - (N + 1) = 0 by omega, h1e, h20]
        refine ⟨Fin.last n, by simpa using Ne.symm hab, fun j hj => ?_, fun j hj => ?_⟩
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · simp
          · exact absurd rfl hj
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · simp [hta, htb]
          · exact absurd hj (lt_irrefl _)
      · simp only [show ¬ (i ≤ N) by omega, show ¬ (i + 1 ≤ N) by omega, if_false,
          show i + 1 - (N + 1) = i - (N + 1) + 1 by omega]
        exact move_snoc (hw2 _ (by omega)) b


/-- **Problem 26.** The stack of `n` rings can be moved from spindle 1 to spindle 3
in `2ⁿ - 1` legal moves (spindles are numbered `0, 1, 2` here), … -/
theorem problem26_upper (n : ℕ) : ∃ w : ℕ → Config n,
    w 0 = (fun _ => 0) ∧ w (2 ^ n - 1) = (fun _ => 2) ∧ IsWalk w (2 ^ n - 1) :=
  upper n 0 2 (by decide)

/-- **Problem 26.** … and it cannot be done in fewer than `2ⁿ - 1` moves. -/
theorem problem26_lower (n : ℕ) (w : ℕ → Config n) (k : ℕ)
    (h0 : w 0 = fun _ => 0) (hk : w k = fun _ => 2) (hw : IsWalk w k) : 2 ^ n - 1 ≤ k :=
  lower n w k 0 2 (by decide) h0 hk hw

end Hanoi

end Chapter02
end Spivak
