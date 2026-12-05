module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard J. Nowakowski, Ethan J. Saunders,
   "Mis\`ere Cricket Pitch", arXiv:2411.17518, https://arxiv.org/abs/2411.17518. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17518.Defs
public import PaperLib.SetTheory.Game.Blocking
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card

import Mathlib.Data.List.FinRange

/-!
# Blocking Universe Reductions and Disjunctive Sums of One-Bump Positions

This module establishes the blocking-game structure of Cricket Pitch and analyzes disjunctive
sums of one-bump boards under misère play, proved under standard Lean axioms:

1. **Blocking property of Cricket Pitch**: every `CricketPitch` position embeds into
   `SetTheory.PGame.blockingUniverse` (`CricketPitch.isBlocking_toPGame`).
2. **Natural-number one-bump positions and blocking-universe reductions**: `leftBumpNat` and
   `rightBumpNat`, equivalence of even one-bump boards with `0`, equivalence of odd one-bump
   boards with `1 ⊙` or `⊙ 1`, and inverse cancellation `(⊙ 1) + (1 ⊙) ≡ 0` inside
   `SetTheory.PGame.blockingUniverse`.
3. **Disjunctive sums of one-bump positions**: complete outcome classification
   (`disjunctive_sum_one_bump_outcome` and `disjunctive_sum_one_bump_outcome_iff`) in terms of
   Left-win and Right-win component counts, repairing the typographical error `ℓ = s` to `ℓ = r`
   in the source theorem statement.
4. **Computable multi-board solver and introduction examples**: `multiWinsLeftFirst`,
   `multiWinsRightFirst`, `multiOutcome`, equivalence with `SetTheory.PGame` misère outcomes,
   and formalizations of the Section 1 and Subsection 1.1 examples.
-/

public section

namespace Papers.arxiv_2411_17518

open SetTheory

/-! ### 1. Cricket Pitch is a blocking game -/

private theorem isEmpty_leftMoves_toPGame_iff (G : CricketPitch) :
    IsEmpty G.toPGame.LeftMoves ↔ G.left = [] := by
  have h := (Equiv.cast (CricketPitch.leftMoves_toPGame G)).isEmpty_congr
  rw [h, List.eq_nil_iff_length_eq_zero]
  exact ⟨fun hem ↦ by
    by_contra hne
    exact hem.false ⟨0, Nat.pos_of_ne_zero hne⟩,
    fun hlen ↦ ⟨fun i ↦ Nat.not_lt_zero i.1 (hlen ▸ i.isLt)⟩⟩

private theorem isEmpty_rightMoves_toPGame_iff (G : CricketPitch) :
    IsEmpty G.toPGame.RightMoves ↔ G.right = [] := by
  have h := (Equiv.cast (CricketPitch.rightMoves_toPGame G)).isEmpty_congr
  rw [h, List.eq_nil_iff_length_eq_zero]
  exact ⟨fun hem ↦ by
    by_contra hne
    exact hem.false ⟨0, Nat.pos_of_ne_zero hne⟩,
    fun hlen ↦ ⟨fun j ↦ Nat.not_lt_zero j.1 (hlen ▸ j.isLt)⟩⟩

private theorem toPGame_rollLeft_all_isEmpty (G : CricketPitch) (hle : 0 < G.left.length) :
    ∃ i : G.toPGame.LeftMoves, IsEmpty (G.toPGame.moveLeft i).LeftMoves := by
  let i' : Fin G.left.length := ⟨G.left.length - 1, Nat.sub_lt hle Nat.one_pos⟩
  refine ⟨(Equiv.cast (CricketPitch.leftMoves_toPGame G)).symm i', ?_⟩
  rw [CricketPitch.moveLeft_toPGame, Equiv.apply_symm_apply]
  have hlen : i'.1 + 1 = G.left.length := Nat.sub_add_cancel hle
  rw [hlen, isEmpty_leftMoves_toPGame_iff, CricketPitch.rollLeft_left,
    List.drop_length]

private theorem toPGame_rollRight_all_isEmpty (G : CricketPitch) (hle : 0 < G.right.length) :
    ∃ j : G.toPGame.RightMoves, IsEmpty (G.toPGame.moveRight j).RightMoves := by
  let j' : Fin G.right.length := ⟨G.right.length - 1, Nat.sub_lt hle Nat.one_pos⟩
  refine ⟨(Equiv.cast (CricketPitch.rightMoves_toPGame G)).symm j', ?_⟩
  rw [CricketPitch.moveRight_toPGame, Equiv.apply_symm_apply]
  have hlen : j'.1 + 1 = G.right.length := Nat.sub_add_cancel hle
  rw [hlen, isEmpty_rightMoves_toPGame_iff, CricketPitch.rollRight_right,
    List.drop_length]

/-- Every Cricket Pitch board embeds as a hereditarily blocking pre-game. -/
theorem CricketPitch.isBlocking_toPGame (G : CricketPitch) : G.toPGame.IsBlocking := by
  induction hn : G.bumpSum using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rw [CricketPitch.toPGame_eq_mk, PGame.isBlocking_mk_iff]
    refine ⟨fun _ j ↦ ?_, fun _ i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · let G' := G.rollRight (j.1 + 1)
      by_cases hlen : G'.left.length = 0
      · exact Or.inl ((isEmpty_leftMoves_toPGame_iff G').mpr (List.eq_nil_of_length_eq_zero hlen))
      · exact Or.inr (toPGame_rollLeft_all_isEmpty G' (Nat.pos_of_ne_zero hlen))
    · let G' := G.rollLeft (i.1 + 1)
      by_cases hlen : G'.right.length = 0
      · exact Or.inl
          ((isEmpty_rightMoves_toPGame_iff G').mpr (List.eq_nil_of_length_eq_zero hlen))
      · exact Or.inr (toPGame_rollRight_all_isEmpty G' (Nat.pos_of_ne_zero hlen))
    · exact ih _ (hn ▸ CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos i.1) i.isLt) _ rfl
    · exact ih _ (hn ▸ CricketPitch.bumpSum_rollRight_lt (Nat.succ_pos j.1) j.isLt) _ rfl

/-- Every Cricket Pitch pre-game belongs to `SetTheory.PGame.blockingUniverse`. -/
theorem CricketPitch.toPGame_mem_blockingUniverse (G : CricketPitch) :
    G.toPGame ∈ PGame.blockingUniverse :=
  PGame.mem_blockingUniverse_iff.mpr G.isBlocking_toPGame

/-! ### 2. `Nat`-indexed one-bump positions and blocking-universe reductions -/

/-- One-bump position `n ⊙` indexed by `n : ℕ`, returning `0` when `n = 0`. -/
def leftBumpNat (n : ℕ) : CricketPitch :=
  if h : 0 < n then leftBump ⟨n, h⟩ else 0

/-- One-bump position `⊙ n` indexed by `n : ℕ`, returning `0` when `n = 0`. -/
def rightBumpNat (n : ℕ) : CricketPitch :=
  if h : 0 < n then rightBump ⟨n, h⟩ else 0

/-- Definitional unfolding of `leftBumpNat`. -/
theorem leftBumpNat_def (n : ℕ) :
    leftBumpNat n = if h : 0 < n then leftBump ⟨n, h⟩ else 0 := by rfl

/-- Definitional unfolding of `rightBumpNat`. -/
theorem rightBumpNat_def (n : ℕ) :
    rightBumpNat n = if h : 0 < n then rightBump ⟨n, h⟩ else 0 := by rfl

@[simp] theorem leftBumpNat_zero : leftBumpNat 0 = 0 := by
  rw [leftBumpNat_def]; split_ifs with h
  · exact (Nat.lt_irrefl 0 h).elim
  · rfl

@[simp] theorem leftBumpNat_succ (n : ℕ) :
    leftBumpNat (n + 1) = leftBump (Nat.succPNat n) := by
  rw [leftBumpNat_def]; split_ifs with h
  · rfl
  · exact (h (Nat.succ_pos n)).elim

@[simp] theorem rightBumpNat_zero : rightBumpNat 0 = 0 := by
  rw [rightBumpNat_def]; split_ifs with h
  · exact (Nat.lt_irrefl 0 h).elim
  · rfl

@[simp] theorem rightBumpNat_succ (n : ℕ) :
    rightBumpNat (n + 1) = rightBump (Nat.succPNat n) := by
  rw [rightBumpNat_def]; split_ifs with h
  · rfl
  · exact (h (Nat.succ_pos n)).elim

@[simp] theorem swap_leftBumpNat (n : ℕ) : (leftBumpNat n).swap = rightBumpNat n := by
  cases n with
  | zero => simp
  | succ m => simp

@[simp] theorem swap_rightBumpNat (n : ℕ) : (rightBumpNat n).swap = leftBumpNat n := by
  cases n with
  | zero => simp
  | succ m => simp

@[simp] theorem leftBumpNat_right (n : ℕ) : (leftBumpNat n).right = [] := by
  cases n <;> simp

@[simp] theorem rightBumpNat_left (n : ℕ) : (rightBumpNat n).left = [] := by
  cases n <;> simp

/-- Coercing a positive integer `n : ℕ+` into `leftBumpNat` recovers `leftBump n`. -/
theorem leftBumpNat_pnat (n : ℕ+) : leftBumpNat n.val = leftBump n := by
  rw [leftBumpNat_def]; split_ifs with h
  · congr 1
  · exact (h n.pos).elim

/-- Coercing a positive integer `n : ℕ+` into `rightBumpNat` recovers `rightBump n`. -/
theorem rightBumpNat_pnat (n : ℕ+) : rightBumpNat n.val = rightBump n := by
  rw [rightBumpNat_def]; split_ifs with h
  · congr 1
  · exact (h n.pos).elim

private theorem rollLeft_leftBumpNat_succ (n : ℕ) :
    (leftBumpNat (n + 1)).rollLeft 1 = rightBumpNat n := by
  apply CricketPitch.ext
  · simp [leftBumpNat_succ, leftBump_left]
  · cases n with
    | zero => simp [leftBumpNat_succ, leftBump_left, leftBump_right]
    | succ m =>
      simp only [leftBumpNat_succ, CricketPitch.rollLeft_right, leftBump_left, leftBump_right,
        List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.map_cons, List.map_nil, List.append_nil, rightBumpNat_succ, rightBump_right]
      have hv : (Nat.succPNat (m + 1)).val - 1 = m + 1 := rfl
      rw [hv, cleanList_succ_cons, cleanList_nil]

private theorem rollRight_rightBumpNat_succ (n : ℕ) :
    (rightBumpNat (n + 1)).rollRight 1 = leftBumpNat n := by
  rw [← swap_leftBumpNat, ← CricketPitch.swap_rollLeft, rollLeft_leftBumpNat_succ,
    swap_rightBumpNat]

private theorem isEmpty_rightMoves_leftBumpNat (n : ℕ) :
    IsEmpty (leftBumpNat n).toPGame.RightMoves := by
  rw [isEmpty_rightMoves_toPGame_iff]
  exact leftBumpNat_right n

private theorem isEmpty_leftMoves_rightBumpNat (n : ℕ) :
    IsEmpty (rightBumpNat n).toPGame.LeftMoves := by
  rw [isEmpty_leftMoves_toPGame_iff]
  exact rightBumpNat_left n

private theorem nonempty_leftMoves_leftBumpNat_succ (n : ℕ) :
    Nonempty (leftBumpNat (n + 1)).toPGame.LeftMoves := by
  refine ⟨(Equiv.cast (CricketPitch.leftMoves_toPGame _)).symm ⟨0, by simp⟩⟩

private theorem nonempty_rightMoves_rightBumpNat_succ (n : ℕ) :
    Nonempty (rightBumpNat (n + 1)).toPGame.RightMoves := by
  refine ⟨(Equiv.cast (CricketPitch.rightMoves_toPGame _)).symm ⟨0, by simp⟩⟩

private theorem moveLeft_leftBumpNat_succ (n : ℕ)
    (i : (leftBumpNat (n + 1)).toPGame.LeftMoves) :
    (leftBumpNat (n + 1)).toPGame.moveLeft i = (rightBumpNat n).toPGame := by
  rw [CricketPitch.moveLeft_toPGame]
  have hlen : (leftBumpNat (n + 1)).left.length = 1 := by simp
  have hlt := (Equiv.cast (CricketPitch.leftMoves_toPGame (leftBumpNat (n + 1))) i).isLt
  have hi : (Equiv.cast (CricketPitch.leftMoves_toPGame (leftBumpNat (n + 1))) i).1 = 0 :=
    Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq hlt hlen)
  rw [hi, Nat.zero_add, rollLeft_leftBumpNat_succ]

private theorem moveRight_rightBumpNat_succ (n : ℕ)
    (j : (rightBumpNat (n + 1)).toPGame.RightMoves) :
    (rightBumpNat (n + 1)).toPGame.moveRight j = (leftBumpNat n).toPGame := by
  rw [CricketPitch.moveRight_toPGame]
  have hlen : (rightBumpNat (n + 1)).right.length = 1 := by simp
  have hlt := (Equiv.cast (CricketPitch.rightMoves_toPGame (rightBumpNat (n + 1))) j).isLt
  have hj : (Equiv.cast (CricketPitch.rightMoves_toPGame (rightBumpNat (n + 1))) j).1 = 0 :=
    Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq hlt hlen)
  rw [hj, Nat.zero_add, rollRight_rightBumpNat_succ]

private theorem rightBumpNat_succ_add_not_misereWinsRightFirst {m : ℕ}
    (hm : ∀ Y : PGame.{0}, Y.IsBlocking →
      (((leftBumpNat m).toPGame + Y).MisereWinsLeftFirst ↔ Y.MisereWinsLeftFirst))
    {X : PGame.{0}} (hX : X.IsBlocking) (hem : IsEmpty X.LeftMoves) :
    ¬ ((rightBumpNat (m + 1)).toPGame + X).MisereWinsRightFirst := by
  revert hX hem
  refine PGame.Subsequent.induction X fun X ih hX hem hR ↦ ?_
  let R₁ := (rightBumpNat (m + 1)).toPGame
  have hne : ¬ IsEmpty (R₁ + X).RightMoves := by
    obtain ⟨j⟩ := nonempty_rightMoves_rightBumpNat_succ m
    exact not_isEmpty_iff.mpr ⟨PGame.toRightMovesAdd.symm (Sum.inl j)⟩
  rw [PGame.misereWinsRightFirst_iff] at hR
  rcases hR with h_em | h_mv
  · exact hne h_em
  · rw [PGame.exists_rightMoves_add] at h_mv
    rcases h_mv with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [PGame.add_moveRight_inl, moveRight_rightBumpNat_succ] at hj
      exact hj ((hm X hX).mpr (PGame.misereWinsLeftFirst_of_isEmpty X))
    · rw [PGame.add_moveRight_inr] at hj
      have hemL : IsEmpty R₁.LeftMoves := isEmpty_leftMoves_rightBumpNat (m + 1)
      rcases hX.leftCondition hem j with hemR | ⟨i, hi⟩
      · have hem_sum : IsEmpty (R₁ + X.moveRight j).LeftMoves := by
          have : IsEmpty (R₁.LeftMoves ⊕ (X.moveRight j).LeftMoves) := instIsEmptySum
          exact PGame.toLeftMovesAdd.isEmpty
        exact hj (PGame.misereWinsLeftFirst_of_isEmpty (R₁ + X.moveRight j))
      · have hsub : PGame.Subsequent ((X.moveRight j).moveLeft i) X :=
          (PGame.Subsequent.moveLeft _ i).trans (PGame.Subsequent.moveRight _ j)
        have hblk : ((X.moveRight j).moveLeft i).IsBlocking := (hX.moveRight j).moveLeft i
        have hnr := ih _ hsub hblk hi
        have hwin : (R₁ + X.moveRight j).MisereWinsLeftFirst := by
          rw [PGame.misereWinsLeftFirst_iff]
          refine Or.inr ⟨PGame.toLeftMovesAdd.symm (Sum.inr i), ?_⟩
          rw [PGame.add_moveLeft_inr]
          exact hnr
        exact hj hwin

/-- Adding an even left bump `leftBumpNat e` preserves both misère first-player win predicates
on any hereditarily blocking pre-game `X`. -/
theorem even_leftBump_misereWins {e : ℕ} (he : Even e) {X : PGame.{0}} (hX : X.IsBlocking) :
    (((leftBumpNat e).toPGame + X).MisereWinsLeftFirst ↔ X.MisereWinsLeftFirst) ∧
    (((leftBumpNat e).toPGame + X).MisereWinsRightFirst ↔ X.MisereWinsRightFirst) := by
  induction e using Nat.strong_induction_on generalizing X with
  | _ e ihE =>
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · have rel : PGame.Relabelling ((leftBumpNat 0).toPGame + X) X := by
        rw [leftBumpNat_zero]
        exact (CricketPitch.toPGame_zero_relabelling.addCongr (PGame.Relabelling.refl X)).trans
          (PGame.Relabelling.zeroAdd X)
      exact ⟨rel.misereWinsLeftFirst_iff, rel.misereWinsRightFirst_iff⟩
    · obtain ⟨k, hk⟩ := he
      have hk_pos : 0 < k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      have he_eq : e = (2 * m + 1) + 1 := by omega
      rw [he_eq]
      have he2 : Even (2 * m) := even_two_mul m
      have ih_prev : ∀ Y : PGame.{0}, Y.IsBlocking →
          (((leftBumpNat (2 * m)).toPGame + Y).MisereWinsLeftFirst ↔ Y.MisereWinsLeftFirst) ∧
          (((leftBumpNat (2 * m)).toPGame + Y).MisereWinsRightFirst ↔
            Y.MisereWinsRightFirst) :=
        fun Y hY ↦ ihE (2 * m) (by omega) he2 hY
      let E := (leftBumpNat ((2 * m + 1) + 1)).toPGame
      let R₁ := (rightBumpNat (2 * m + 1)).toPGame
      revert hX
      refine PGame.Subsequent.induction X fun X ihX hX ↦ ?_
      have hA : X.MisereWinsLeftFirst → (E + X).MisereWinsLeftFirst := by
        intro hXL
        rw [PGame.misereWinsLeftFirst_iff] at hXL ⊢
        rcases hXL with hem | ⟨i, hi⟩
        · refine Or.inr ⟨PGame.toLeftMovesAdd.symm
            (Sum.inl (nonempty_leftMoves_leftBumpNat_succ (2 * m + 1)).some), ?_⟩
          rw [PGame.add_moveLeft_inl, moveLeft_leftBumpNat_succ]
          exact rightBumpNat_succ_add_not_misereWinsRightFirst
            (fun Y hY ↦ (ih_prev Y hY).1) hX hem
        · refine Or.inr ⟨PGame.toLeftMovesAdd.symm (Sum.inr i), ?_⟩
          rw [PGame.add_moveLeft_inr]
          have hsub := ihX _ (PGame.Subsequent.moveLeft X i) (hX.moveLeft i)
          exact mt hsub.2.mp hi
      have hB : X.MisereWinsRightFirst → (E + X).MisereWinsRightFirst := by
        intro hXR
        rw [PGame.misereWinsRightFirst_iff] at hXR ⊢
        rcases hXR with hem | ⟨j, hj⟩
        · refine Or.inl ?_
          have hemE : IsEmpty E.RightMoves := isEmpty_rightMoves_leftBumpNat ((2 * m + 1) + 1)
          have : IsEmpty (E.RightMoves ⊕ X.RightMoves) := instIsEmptySum
          exact PGame.toRightMovesAdd.isEmpty
        · refine Or.inr ⟨PGame.toRightMovesAdd.symm (Sum.inr j), ?_⟩
          rw [PGame.add_moveRight_inr]
          have hsub := ihX _ (PGame.Subsequent.moveRight X j) (hX.moveRight j)
          exact mt hsub.1.mp hj
      have hC : (E + X).MisereWinsLeftFirst → X.MisereWinsLeftFirst := by
        intro hEX
        by_contra hXL
        have hne : ¬ IsEmpty (E + X).LeftMoves := by
          obtain ⟨i⟩ := nonempty_leftMoves_leftBumpNat_succ (2 * m + 1)
          exact not_isEmpty_iff.mpr ⟨PGame.toLeftMovesAdd.symm (Sum.inl i)⟩
        rw [PGame.misereWinsLeftFirst_iff] at hEX
        rcases hEX with hem | hmv
        · exact hne hem
        · rw [PGame.exists_leftMoves_add] at hmv
          rcases hmv with ⟨i, hi⟩ | ⟨i, hi⟩
          · rw [PGame.add_moveLeft_inl, moveLeft_leftBumpNat_succ] at hi
            apply hi
            rw [PGame.misereWinsRightFirst_iff]
            refine Or.inr ⟨PGame.toRightMovesAdd.symm
              (Sum.inl (nonempty_rightMoves_rightBumpNat_succ (2 * m)).some), ?_⟩
            rw [PGame.add_moveRight_inl, moveRight_rightBumpNat_succ]
            exact mt (ih_prev X hX).1.mp hXL
          · rw [PGame.add_moveLeft_inr] at hi
            have hXR : (X.moveLeft i).MisereWinsRightFirst := by
              by_contra hcon
              exact hXL (PGame.misereWinsLeftFirst_iff.mpr (Or.inr ⟨i, hcon⟩))
            have hsub := ihX _ (PGame.Subsequent.moveLeft X i) (hX.moveLeft i)
            exact hi (hsub.2.mpr hXR)
      have hD : (E + X).MisereWinsRightFirst → X.MisereWinsRightFirst := by
        intro hEX
        rw [PGame.misereWinsRightFirst_iff] at hEX ⊢
        rcases hEX with hem | hmv
        · refine Or.inl ⟨fun j ↦ hem.false (PGame.toRightMovesAdd.symm (Sum.inr j))⟩
        · rw [PGame.exists_rightMoves_add] at hmv
          rcases hmv with ⟨j, _⟩ | ⟨j, hj⟩
          · exact ((isEmpty_rightMoves_leftBumpNat ((2 * m + 1) + 1)).false j).elim
          · rw [PGame.add_moveRight_inr] at hj
            have hsub := ihX _ (PGame.Subsequent.moveRight X j) (hX.moveRight j)
            exact Or.inr ⟨j, mt hsub.1.mpr hj⟩
      exact ⟨⟨hC, hA⟩, ⟨hD, hB⟩⟩

/-- In `blockingUniverse`, any even left one-bump board `e ⊙` is misère-equivalent to `0`. -/
theorem even_leftBump_misereEquiv_zero {e : ℕ} (he : Even e) :
    PGame.MisereEquivOn PGame.blockingUniverse (leftBumpNat e).toPGame 0 := by
  rw [PGame.misereEquivOn_iff]
  intro X hX
  rw [PGame.mem_blockingUniverse_iff] at hX
  have h := even_leftBump_misereWins he hX
  rw [PGame.misereOutcome_eq_iff.mpr h, (PGame.Relabelling.zeroAdd X).misereOutcome_eq]

/-- In `blockingUniverse`, any even right one-bump board `⊙ e` is misère-equivalent to `0`. -/
theorem even_rightBump_misereEquiv_zero {e : ℕ} (he : Even e) :
    PGame.MisereEquivOn PGame.blockingUniverse (rightBumpNat e).toPGame 0 := by
  have hneg := PGame.MisereEquivOn.blockingUniverse_neg_iff.mpr
    (even_leftBump_misereEquiv_zero he)
  have relL : PGame.Relabelling (rightBumpNat e).toPGame (-(leftBumpNat e).toPGame) := by
    have r := (CricketPitch.neg_toPGame_relabelling (leftBumpNat e)).symm
    rwa [swap_leftBumpNat] at r
  have relR : PGame.Relabelling (-0 : PGame.{0}) 0 := by
    rw [PGame.neg_zero]
    exact PGame.Relabelling.refl 0
  exact (relL.misereEquivOn.trans hneg).trans relR.misereEquivOn

/-- In `blockingUniverse`, any odd left one-bump board `d ⊙` is misère-equivalent to `1 ⊙`. -/
theorem odd_leftBump_misereEquiv_one {d : ℕ} (hd : Odd d) :
    PGame.MisereEquivOn PGame.blockingUniverse (leftBumpNat d).toPGame (leftBump 1).toPGame := by
  obtain ⟨k, rfl⟩ := hd
  have hlen1 : (leftBumpNat (2 * k + 1)).left.length = (leftBump 1).left.length := by simp
  have hlen2 : (leftBumpNat (2 * k + 1)).right.length = (leftBump 1).right.length := by simp
  rw [CricketPitch.toPGame_eq_mk (leftBumpNat (2 * k + 1)),
    CricketPitch.toPGame_eq_mk (leftBump 1)]
  let eL : Fin (leftBumpNat (2 * k + 1)).left.length ≃ Fin (leftBump 1).left.length :=
    ⟨Fin.cast hlen1, Fin.cast hlen1.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR : Fin (leftBumpNat (2 * k + 1)).right.length ≃ Fin (leftBump 1).right.length :=
    ⟨Fin.cast hlen2, Fin.cast hlen2.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine PGame.MisereEquivOn.blockingUniverse_mk_congr eL eR (fun i ↦ ?_) (fun j ↦ ?_)
  · have hl : (leftBumpNat (2 * k + 1)).left.length = 1 := by simp
    have hi : i.1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt hl)
    have hfi : (eL i).1 = 0 := hi
    have hroll1 : (leftBumpNat (2 * k + 1)).rollLeft 1 = rightBumpNat (2 * k) :=
      rollLeft_leftBumpNat_succ (2 * k)
    have hroll2 : (leftBump 1).rollLeft 1 = 0 := by
      rw [← leftBumpNat_pnat 1]
      exact rollLeft_leftBumpNat_succ 0
    rw [hi, hfi, Nat.zero_add, hroll1, hroll2]
    exact (even_rightBump_misereEquiv_zero (even_two_mul k)).trans
      CricketPitch.toPGame_zero_relabelling.symm.misereEquivOn
  · have hr : (leftBumpNat (2 * k + 1)).right.length = 0 := by simp
    exact (Nat.not_lt_zero j.1 (Nat.lt_of_lt_of_eq j.isLt hr)).elim

/-- In `blockingUniverse`, any odd right one-bump board `⊙ d` is misère-equivalent to `⊙ 1`. -/
theorem odd_rightBump_misereEquiv_one {d : ℕ} (hd : Odd d) :
    PGame.MisereEquivOn PGame.blockingUniverse
      (rightBumpNat d).toPGame (rightBump 1).toPGame := by
  have hneg := PGame.MisereEquivOn.blockingUniverse_neg_iff.mpr
    (odd_leftBump_misereEquiv_one hd)
  have relL : PGame.Relabelling (rightBumpNat d).toPGame (-(leftBumpNat d).toPGame) := by
    have r := (CricketPitch.neg_toPGame_relabelling (leftBumpNat d)).symm
    rwa [swap_leftBumpNat] at r
  have relR : PGame.Relabelling (-(leftBump 1).toPGame) (rightBump 1).toPGame := by
    have r := CricketPitch.neg_toPGame_relabelling (leftBump 1)
    rwa [swap_leftBump] at r
  exact (relL.misereEquivOn.trans hneg).trans relR.misereEquivOn

private theorem neg_one_add_one_misereLEOn :
    PGame.MisereLEOn PGame.blockingUniverse (0 : PGame.{0}) (-1 + 1) := by
  rw [PGame.misereLEOn_iff]
  intro X hX
  rw [PGame.mem_blockingUniverse_iff] at hX
  rw [(PGame.Relabelling.zeroAdd X).misereOutcome_eq, PGame.misereOutcome_le_iff]
  revert hX
  refine PGame.Subsequent.induction X fun X ih hX ↦ ?_
  have hL_not : IsEmpty (-1 : PGame.{0}).LeftMoves := PGame.toLeftMovesNeg.isEmpty
  have hR_not : IsEmpty (1 : PGame.{0}).RightMoves := inferInstance
  have h1 : X.MisereWinsLeftFirst → ((-1 + 1 : PGame.{0}) + X).MisereWinsLeftFirst := by
    intro hXL
    rw [PGame.misereWinsLeftFirst_iff] at hXL ⊢
    rcases hXL with hem | ⟨i, hi⟩
    · refine Or.inr ⟨PGame.toLeftMovesAdd.symm
        (Sum.inl (PGame.toLeftMovesAdd.symm (Sum.inr (default : (1 : PGame.{0}).LeftMoves)))), ?_⟩
      rw [PGame.add_moveLeft_inl, PGame.add_moveLeft_inr, PGame.one_moveLeft]
      have rel : PGame.Relabelling ((-1 + 0 : PGame.{0}) + X)
          ((rightBumpNat 1).toPGame + X) := by
        have r1 : PGame.Relabelling (-1 : PGame.{0}) (rightBumpNat 1).toPGame := by
          rw [rightBumpNat_succ, rightBump_def]
          exact CricketPitch.toPGame_rightBump_one_relabelling.symm
        exact ((PGame.Relabelling.addZero (-1)).trans r1).addCongr (PGame.Relabelling.refl X)
      rw [rel.misereWinsRightFirst_iff]
      refine rightBumpNat_succ_add_not_misereWinsRightFirst (fun Y _ ↦ ?_) hX hem
      have r0 : PGame.Relabelling ((leftBumpNat 0).toPGame + Y) Y := by
        rw [leftBumpNat_zero]
        exact (CricketPitch.toPGame_zero_relabelling.addCongr (PGame.Relabelling.refl Y)).trans
          (PGame.Relabelling.zeroAdd Y)
      exact r0.misereWinsLeftFirst_iff
    · refine Or.inr ⟨PGame.toLeftMovesAdd.symm (Sum.inr i), ?_⟩
      rw [PGame.add_moveLeft_inr]
      exact mt (ih _ (PGame.Subsequent.moveLeft X i) (hX.moveLeft i)).2 hi
  have h2 : ((-1 + 1 : PGame.{0}) + X).MisereWinsRightFirst → X.MisereWinsRightFirst := by
    intro hMX
    rw [PGame.misereWinsRightFirst_iff] at hMX ⊢
    rcases hMX with hem | hmv
    · exact Or.inl ⟨fun j ↦ hem.false (PGame.toRightMovesAdd.symm (Sum.inr j))⟩
    · rw [PGame.exists_rightMoves_add] at hmv
      rcases hmv with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [PGame.add_moveRight_inl] at hj
        have hj' : ∃ k : (-1 + 1 : PGame.{0}).RightMoves,
            ¬ ((-1 + 1 : PGame.{0}).moveRight k + X).MisereWinsLeftFirst := ⟨j, hj⟩
        rw [PGame.exists_rightMoves_add] at hj'
        rcases hj' with ⟨j0, hj0⟩ | ⟨j0, _⟩
        · rw [PGame.add_moveRight_inl, PGame.moveRight_neg', PGame.one_moveLeft,
            PGame.neg_zero] at hj0
          have rel : PGame.Relabelling ((0 + 1 : PGame.{0}) + X) (1 + X) :=
            (PGame.Relabelling.zeroAdd 1).addCongr (PGame.Relabelling.refl X)
          rw [rel.misereWinsLeftFirst_iff] at hj0
          by_contra hXR
          apply hj0
          rw [PGame.misereWinsLeftFirst_iff]
          refine Or.inr ⟨PGame.toLeftMovesAdd.symm
            (Sum.inl (default : (1 : PGame.{0}).LeftMoves)), ?_⟩
          rw [PGame.add_moveLeft_inl, PGame.one_moveLeft,
            (PGame.Relabelling.zeroAdd X).misereWinsRightFirst_iff,
            PGame.misereWinsRightFirst_iff]
          exact hXR
        · exact (hR_not.false j0).elim
      · rw [PGame.add_moveRight_inr] at hj
        exact Or.inr ⟨j, mt (ih _ (PGame.Subsequent.moveRight X j) (hX.moveRight j)).1 hj⟩
  exact ⟨h1, h2⟩

/-- In `blockingUniverse`, the disjunctive sum `⊙ 1 + 1 ⊙` is misère-equivalent to `0`. -/
theorem one_rightBump_add_one_leftBump_misereEquiv_zero :
    PGame.MisereEquivOn PGame.blockingUniverse
      ((rightBump 1).toPGame + (leftBump 1).toPGame) 0 := by
  have hle0 : PGame.MisereLEOn PGame.blockingUniverse (0 : PGame.{0}) (-1 + 1) :=
    neg_one_add_one_misereLEOn
  have hneg := hle0.neg PGame.isMisereUniverse_blockingUniverse.neg_mem
  have rel_neg : PGame.Relabelling (-(-1 + 1 : PGame.{0})) (-1 + 1) := by
    rw [PGame.neg_add, neg_neg]
    exact PGame.Relabelling.addComm 1 (-1)
  have hle1 : PGame.MisereLEOn PGame.blockingUniverse (-1 + 1 : PGame.{0}) 0 := by
    have h0 : (-0 : PGame.{0}) = 0 := PGame.neg_zero
    rw [h0] at hneg
    exact rel_neg.symm.misereLEOn.trans hneg
  have heq : PGame.MisereEquivOn PGame.blockingUniverse (-1 + 1 : PGame.{0}) 0 :=
    PGame.misereEquivOn_iff_le_and_ge.mpr ⟨hle1, hle0⟩
  have rel_cp : PGame.Relabelling ((rightBump 1).toPGame + (leftBump 1).toPGame) (-1 + 1) := by
    rw [rightBump_def, leftBump_def]
    exact CricketPitch.toPGame_rightBump_one_relabelling.addCongr
      CricketPitch.toPGame_leftBump_one_relabelling
  exact rel_cp.misereEquivOn.trans heq

/-! ### 3. Disjunctive sums of one-bump positions -/

private noncomputable def negOneSum (a : ℕ) : PGame.{0} :=
  (List.replicate a (-1 : PGame.{0})).sum

private noncomputable def oneSum (b : ℕ) : PGame.{0} :=
  (List.replicate b (1 : PGame.{0})).sum

private theorem negOneSum_zero : negOneSum 0 = 0 := by
  simp [negOneSum]

private theorem negOneSum_succ (a : ℕ) : negOneSum (a + 1) = -1 + negOneSum a := by
  simp [negOneSum, List.replicate_succ, List.sum_cons]

private theorem oneSum_zero : oneSum 0 = 0 := by
  simp [oneSum]

private theorem oneSum_succ (b : ℕ) : oneSum (b + 1) = 1 + oneSum b := by
  simp [oneSum, List.replicate_succ, List.sum_cons]

private theorem isBlocking_negOneSum (a : ℕ) : (negOneSum a).IsBlocking := by
  induction a with
  | zero => rw [negOneSum_zero]; exact PGame.isBlocking_zero
  | succ k ih => rw [negOneSum_succ]; exact PGame.isBlocking_neg_one.add ih

private theorem isBlocking_oneSum (b : ℕ) : (oneSum b).IsBlocking := by
  induction b with
  | zero => rw [oneSum_zero]; exact PGame.isBlocking_zero
  | succ k ih => rw [oneSum_succ]; exact PGame.isBlocking_one.add ih

private theorem neg_oneSum (m : ℕ) : -(oneSum m) = negOneSum m := by
  induction m with
  | zero => simp [oneSum_zero, negOneSum_zero]
  | succ k ih => simp [oneSum_succ, negOneSum_succ, PGame.neg_add, ih]

private theorem isEmpty_rightMoves_oneSum (m : ℕ) : IsEmpty (oneSum m).RightMoves := by
  induction m with
  | zero => rw [oneSum_zero]; infer_instance
  | succ k ih =>
    rw [oneSum_succ]
    have : IsEmpty ((1 : PGame.{0}).RightMoves ⊕ (oneSum k).RightMoves) := instIsEmptySum
    exact PGame.toRightMovesAdd.isEmpty

private theorem isEmpty_rightMoves_moveLeft_oneSum (m : ℕ) (i : (oneSum m).LeftMoves) :
    IsEmpty ((oneSum m).moveLeft i).RightMoves := by
  induction m with
  | zero =>
    rw [oneSum_zero] at i
    exact (IsEmpty.false i).elim
  | succ k ih =>
    have hsub : ∀ x : PGame.{0}, x = 1 + oneSum k →
        ∀ i' : x.LeftMoves, IsEmpty (x.moveLeft i').RightMoves := by
      rintro _ rfl i'
      obtain ⟨s, rfl⟩ := PGame.toLeftMovesAdd.symm.surjective i'
      cases s with
      | inl i1 =>
        rw [PGame.add_moveLeft_inl, PGame.one_moveLeft]
        have : IsEmpty ((0 : PGame.{0}).RightMoves ⊕ (oneSum k).RightMoves) :=
          @instIsEmptySum _ _ inferInstance (isEmpty_rightMoves_oneSum k)
        exact PGame.toRightMovesAdd.isEmpty
      | inr ik =>
        rw [PGame.add_moveLeft_inr]
        have : IsEmpty ((1 : PGame.{0}).RightMoves ⊕ ((oneSum k).moveLeft ik).RightMoves) :=
          @instIsEmptySum _ _ inferInstance (ih ik)
        exact PGame.toRightMovesAdd.isEmpty
    exact hsub (oneSum (k + 1)) (oneSum_succ k) i

private theorem misereOutcome_oneSum_pos {m : ℕ} (hm : 0 < m) :
    (oneSum m).misereOutcome = .R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hR : (oneSum (k + 1)).MisereWinsRightFirst := by
    have : IsEmpty (oneSum (k + 1)).RightMoves := isEmpty_rightMoves_oneSum (k + 1)
    exact PGame.misereWinsRightFirst_of_isEmpty (oneSum (k + 1))
  have hL : ¬ (oneSum (k + 1)).MisereWinsLeftFirst := by
    rw [PGame.misereWinsLeftFirst_iff]
    rintro (hem | ⟨i, hi⟩)
    · have : Nonempty (oneSum (k + 1)).LeftMoves := by
        rw [oneSum_succ]
        exact ⟨PGame.toLeftMovesAdd.symm (Sum.inl (default : (1 : PGame.{0}).LeftMoves))⟩
      exact hem.false this.some
    · have hemR : IsEmpty ((oneSum (k + 1)).moveLeft i).RightMoves :=
        isEmpty_rightMoves_moveLeft_oneSum (k + 1) i
      exact hi (PGame.misereWinsRightFirst_of_isEmpty _)
  exact PGame.misereOutcome_eq_R_iff.mpr ⟨hL, hR⟩

private theorem misereOutcome_negOneSum_pos {m : ℕ} (hm : 0 < m) :
    (negOneSum m).misereOutcome = .L := by
  rw [← neg_oneSum, PGame.misereOutcome_neg, misereOutcome_oneSum_pos hm,
    PGame.MisereOutcome.swap_R]

private theorem negOne_add_one_misereEquiv_zero :
    PGame.MisereEquivOn PGame.blockingUniverse (-1 + 1 : PGame.{0}) 0 := by
  have rel : PGame.Relabelling (-1 + 1 : PGame.{0})
      ((rightBump 1).toPGame + (leftBump 1).toPGame) := by
    rw [rightBump_def, leftBump_def]
    exact CricketPitch.toPGame_rightBump_one_relabelling.symm.addCongr
      CricketPitch.toPGame_leftBump_one_relabelling.symm
  exact rel.misereEquivOn.trans one_rightBump_add_one_leftBump_misereEquiv_zero

private theorem negOneSum_add_oneSum_cancel (a b : ℕ) :
    PGame.MisereEquivOn PGame.blockingUniverse (negOneSum (a + 1) + oneSum (b + 1))
      (negOneSum a + oneSum b) := by
  rw [negOneSum_succ, oneSum_succ]
  let S := negOneSum a + oneSum b
  have rel1 : PGame.Relabelling ((-1 + negOneSum a) + (1 + oneSum b)) ((-1 + 1) + S) := by
    have r1 := PGame.Relabelling.addAssoc (-1) (negOneSum a) (1 + oneSum b)
    have r2 := (PGame.Relabelling.addAssoc (negOneSum a) 1 (oneSum b)).symm
    have r3 := (PGame.Relabelling.addComm (negOneSum a) 1).addCongr
      (PGame.Relabelling.refl (oneSum b))
    have r4 := PGame.Relabelling.addAssoc (1 : PGame.{0}) (negOneSum a) (oneSum b)
    have r5 := ((PGame.Relabelling.refl (-1)).addCongr (r2.trans (r3.trans r4)))
    have r6 := (PGame.Relabelling.addAssoc (-1 : PGame.{0}) 1 S).symm
    exact (r1.trans r5).trans r6
  have hS : S.IsBlocking := (isBlocking_negOneSum a).add (isBlocking_oneSum b)
  have hcancel : PGame.MisereEquivOn PGame.blockingUniverse ((-1 + 1) + S) (0 + S) :=
    negOne_add_one_misereEquiv_zero.blockingUniverse_add
      (PGame.MisereEquivOn.refl _ S) hS PGame.isBlocking_zero
  exact (rel1.misereEquivOn.trans hcancel).trans (PGame.Relabelling.zeroAdd S).misereEquivOn

private theorem negOneSum_add_oneSum_reduce (a b : ℕ) :
    (a > b → PGame.MisereEquivOn PGame.blockingUniverse (negOneSum a + oneSum b)
      (negOneSum (a - b))) ∧
    (a = b → PGame.MisereEquivOn PGame.blockingUniverse (negOneSum a + oneSum b) 0) ∧
    (a < b → PGame.MisereEquivOn PGame.blockingUniverse (negOneSum a + oneSum b)
      (oneSum (b - a))) := by
  induction a generalizing b with
  | zero =>
    refine ⟨fun h ↦ (Nat.not_lt_zero b h).elim, fun h ↦ ?_, fun _ ↦ ?_⟩
    · subst h; rw [negOneSum_zero, oneSum_zero]
      exact (PGame.Relabelling.addZero 0).misereEquivOn
    · rw [negOneSum_zero, Nat.sub_zero]
      exact (PGame.Relabelling.zeroAdd (oneSum b)).misereEquivOn
  | succ k ih =>
    cases b with
    | zero =>
      refine ⟨fun _ ↦ ?_, fun h ↦ by omega, fun h ↦ (Nat.not_lt_zero _ h).elim⟩
      rw [oneSum_zero, Nat.sub_zero]
      exact (PGame.Relabelling.addZero (negOneSum (k + 1))).misereEquivOn
    | succ m =>
      have hstep := negOneSum_add_oneSum_cancel k m
      have ih' := ih m
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · have hkm : k > m := by omega
        simpa [Nat.succ_sub_succ] using hstep.trans (ih'.1 hkm)
      · have hkm : k = m := by omega
        exact hstep.trans (ih'.2.1 hkm)
      · have hkm : k < m := by omega
        simpa [Nat.succ_sub_succ] using hstep.trans (ih'.2.2 hkm)

private theorem oneBump_misereEquivOn {g : CricketPitch} (hg : g.IsOneBump) :
    (g.outcome = .L → PGame.MisereEquivOn PGame.blockingUniverse g.toPGame (-1)) ∧
    (g.outcome = .R → PGame.MisereEquivOn PGame.blockingUniverse g.toPGame 1) ∧
    (g.outcome = .N → PGame.MisereEquivOn PGame.blockingUniverse g.toPGame 0) ∧
    g.outcome ≠ .P := by
  rcases CricketPitch.isOneBump_iff.mp hg with ⟨n, rfl | rfl⟩
  · by_cases he : Even n.val
    · have h0 : PGame.MisereEquivOn PGame.blockingUniverse (leftBump n).toPGame 0 := by
        rw [← leftBumpNat_pnat n]; exact even_leftBump_misereEquiv_zero he
      have ho : (leftBump n).outcome = .N := by
        rw [CricketPitch.outcome_eq_pgame, h0.blockingUniverse_misereOutcome_eq,
          PGame.misereOutcome_zero]
      exact ⟨fun h ↦ by simp [ho] at h, fun h ↦ by simp [ho] at h, fun _ ↦ h0, by simp [ho]⟩
    · have ho_odd : Odd n.val := Nat.not_even_iff_odd.mp he
      have h1 : PGame.MisereEquivOn PGame.blockingUniverse (leftBump n).toPGame 1 := by
        have hm := odd_leftBump_misereEquiv_one ho_odd
        rw [leftBumpNat_pnat n] at hm
        have rel := CricketPitch.toPGame_leftBump_one_relabelling
        rw [← leftBump_def 1] at rel
        exact hm.trans rel.misereEquivOn
      have ho : (leftBump n).outcome = .R := by
        rw [CricketPitch.outcome_eq_pgame, h1.blockingUniverse_misereOutcome_eq,
          PGame.misereOutcome_one]
      exact ⟨fun h ↦ by simp [ho] at h, fun _ ↦ h1, fun h ↦ by simp [ho] at h, by simp [ho]⟩
  · by_cases he : Even n.val
    · have h0 : PGame.MisereEquivOn PGame.blockingUniverse (rightBump n).toPGame 0 := by
        rw [← rightBumpNat_pnat n]; exact even_rightBump_misereEquiv_zero he
      have ho : (rightBump n).outcome = .N := by
        rw [CricketPitch.outcome_eq_pgame, h0.blockingUniverse_misereOutcome_eq,
          PGame.misereOutcome_zero]
      exact ⟨fun h ↦ by simp [ho] at h, fun h ↦ by simp [ho] at h, fun _ ↦ h0, by simp [ho]⟩
    · have ho_odd : Odd n.val := Nat.not_even_iff_odd.mp he
      have hm1 : PGame.MisereEquivOn PGame.blockingUniverse (rightBump n).toPGame (-1) := by
        have hm := odd_rightBump_misereEquiv_one ho_odd
        rw [rightBumpNat_pnat n] at hm
        have rel := CricketPitch.toPGame_rightBump_one_relabelling
        rw [← rightBump_def 1] at rel
        exact hm.trans rel.misereEquivOn
      have ho : (rightBump n).outcome = .L := by
        rw [CricketPitch.outcome_eq_pgame, hm1.blockingUniverse_misereOutcome_eq,
          PGame.misereOutcome_neg_one]
      exact ⟨fun _ ↦ hm1, fun h ↦ by simp [ho] at h, fun h ↦ by simp [ho] at h, by simp [ho]⟩

private theorem isBlocking_sumPGame (ts : List CricketPitch) :
    ((ts.map CricketPitch.toPGame).sum).IsBlocking := by
  induction ts with
  | nil => simp [PGame.isBlocking_zero]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact a.isBlocking_toPGame.add ih

private theorem sumPGame_oneBump_misereEquivOn (gs : List CricketPitch)
    (hgs : ∀ g ∈ gs, g.IsOneBump) :
    let l := (gs.filter fun g ↦ decide (g.outcome = .L)).length
    let r := (gs.filter fun g ↦ decide (g.outcome = .R)).length
    PGame.MisereEquivOn PGame.blockingUniverse (gs.map CricketPitch.toPGame).sum
      (negOneSum l + oneSum r) := by
  induction gs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    rw [negOneSum_zero, oneSum_zero]
    exact (PGame.Relabelling.addZero 0).symm.misereEquivOn
  | cons g t ih =>
    have hg : g.IsOneBump := hgs g List.mem_cons_self
    have ht : ∀ h ∈ t, h.IsOneBump := fun h hh ↦ hgs h (List.mem_cons_of_mem g hh)
    have iht := ih ht
    let lt := (t.filter fun x ↦ decide (x.outcome = .L)).length
    let rt := (t.filter fun x ↦ decide (x.outcome = .R)).length
    have hsum_eq : ((g :: t).map CricketPitch.toPGame).sum =
        g.toPGame + (t.map CricketPitch.toPGame).sum := by
      simp [List.sum_cons]
    have hsum_blk : ((t.map CricketPitch.toPGame).sum).IsBlocking := isBlocking_sumPGame t
    have hclass := oneBump_misereEquivOn hg
    cases ho : g.outcome with
    | L =>
      have hfilL : ((g :: t).filter fun x ↦ decide (x.outcome = .L)).length = lt + 1 := by
        dsimp only [lt]; rw [List.filter_cons, ho]; simp
      have hfilR : ((g :: t).filter fun x ↦ decide (x.outcome = .R)).length = rt := by
        dsimp only [rt]; rw [List.filter_cons, ho]; simp
      dsimp only
      rw [hfilL, hfilR, hsum_eq, negOneSum_succ]
      have hadd := (hclass.1 ho).blockingUniverse_add iht hsum_blk PGame.isBlocking_neg_one
      have rel := (PGame.Relabelling.addAssoc (-1 : PGame.{0}) (negOneSum lt) (oneSum rt)).symm
      exact hadd.trans rel.misereEquivOn
    | R =>
      have hfilL : ((g :: t).filter fun x ↦ decide (x.outcome = .L)).length = lt := by
        dsimp only [lt]; rw [List.filter_cons, ho]; simp
      have hfilR : ((g :: t).filter fun x ↦ decide (x.outcome = .R)).length = rt + 1 := by
        dsimp only [rt]; rw [List.filter_cons, ho]; simp
      dsimp only
      rw [hfilL, hfilR, hsum_eq, oneSum_succ]
      have hadd := (hclass.2.1 ho).blockingUniverse_add iht hsum_blk PGame.isBlocking_one
      have rel : PGame.Relabelling (1 + (negOneSum lt + oneSum rt))
          (negOneSum lt + (1 + oneSum rt)) := by
        have r1 := PGame.Relabelling.addComm (1 : PGame.{0}) (negOneSum lt + oneSum rt)
        have r2 := PGame.Relabelling.addAssoc (negOneSum lt) (oneSum rt) (1 : PGame.{0})
        have r3 := (PGame.Relabelling.refl (negOneSum lt)).addCongr
          (PGame.Relabelling.addComm (oneSum rt) (1 : PGame.{0}))
        exact (r1.trans r2).trans r3
      exact hadd.trans rel.misereEquivOn
    | N =>
      have hfilL : ((g :: t).filter fun x ↦ decide (x.outcome = .L)).length = lt := by
        dsimp only [lt]; rw [List.filter_cons, ho]; simp
      have hfilR : ((g :: t).filter fun x ↦ decide (x.outcome = .R)).length = rt := by
        dsimp only [rt]; rw [List.filter_cons, ho]; simp
      dsimp only
      rw [hfilL, hfilR, hsum_eq]
      have hadd := (hclass.2.2.1 ho).blockingUniverse_add iht hsum_blk PGame.isBlocking_zero
      exact hadd.trans (PGame.Relabelling.zeroAdd _).misereEquivOn
    | P => exact (hclass.2.2.2 ho).elim

private theorem length_filter_ofFn {n : ℕ} (G : Fin n → CricketPitch) (p : CricketPitch → Bool) :
    ((List.ofFn G).filter p).length =
      (Finset.univ.filter fun i : Fin n ↦ p (G i) = true).card := by
  have hmap : List.ofFn G = (List.finRange n).map G := List.ofFn_eq_map
  rw [hmap, List.filter_map, List.length_map]
  have hnodup : ((List.finRange n).filter (p ∘ G)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-- Misère outcome of a disjunctive sum of one-bump Cricket Pitch positions in terms of the counts
`l` of Left-win components and `r` of Right-win components (repairing `ℓ = s` to `ℓ = r`). -/
theorem disjunctive_sum_one_bump_outcome {n : ℕ} (G : Fin n → CricketPitch)
    (hG : ∀ i, (G i).IsOneBump) :
    let l := (Finset.univ.filter fun i ↦ (G i).outcome = .L).card
    let r := (Finset.univ.filter fun i ↦ (G i).outcome = .R).card
    let sumG := ((List.ofFn G).map CricketPitch.toPGame).sum
    (l > r → sumG.misereOutcome = .L) ∧
    (l = r → sumG.misereOutcome = .N) ∧
    (l < r → sumG.misereOutcome = .R) := by
  dsimp only
  have hmem : ∀ g ∈ List.ofFn G, g.IsOneBump := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact hG i
  have heq := sumPGame_oneBump_misereEquivOn (List.ofFn G) hmem
  have hl : ((List.ofFn G).filter fun g ↦ decide (g.outcome = .L)).length =
      (Finset.univ.filter fun i ↦ (G i).outcome = .L).card := by
    simpa using length_filter_ofFn G (fun g ↦ decide (g.outcome = .L))
  have hr : ((List.ofFn G).filter fun g ↦ decide (g.outcome = .R)).length =
      (Finset.univ.filter fun i ↦ (G i).outcome = .R).card := by
    simpa using length_filter_ofFn G (fun g ↦ decide (g.outcome = .R))
  rw [hl, hr] at heq
  let l := (Finset.univ.filter fun i ↦ (G i).outcome = .L).card
  let r := (Finset.univ.filter fun i ↦ (G i).outcome = .R).card
  have hred := negOneSum_add_oneSum_reduce l r
  refine ⟨fun hgt ↦ ?_, fun heqlr ↦ ?_, fun hlt ↦ ?_⟩
  · rw [(heq.trans (hred.1 hgt)).blockingUniverse_misereOutcome_eq]
    exact misereOutcome_negOneSum_pos (Nat.sub_pos_of_lt hgt)
  · rw [(heq.trans (hred.2.1 heqlr)).blockingUniverse_misereOutcome_eq]
    exact PGame.misereOutcome_zero
  · rw [(heq.trans (hred.2.2 hlt)).blockingUniverse_misereOutcome_eq]
    exact misereOutcome_oneSum_pos (Nat.sub_pos_of_lt hlt)

/-- Exact bidirectional equivalence characterizing the misère outcome of a disjunctive sum of
one-bump Cricket Pitch positions. -/
theorem disjunctive_sum_one_bump_outcome_iff {n : ℕ} (G : Fin n → CricketPitch)
    (hG : ∀ i, (G i).IsOneBump) :
    let l := (Finset.univ.filter fun i ↦ (G i).outcome = .L).card
    let r := (Finset.univ.filter fun i ↦ (G i).outcome = .R).card
    let sumG := ((List.ofFn G).map CricketPitch.toPGame).sum
    (sumG.misereOutcome = .L ↔ l > r) ∧
    (sumG.misereOutcome = .N ↔ l = r) ∧
    (sumG.misereOutcome = .R ↔ l < r) ∧
    sumG.misereOutcome ≠ .P := by
  have h := disjunctive_sum_one_bump_outcome G hG
  dsimp only at h ⊢
  rcases lt_trichotomy
    (Finset.univ.filter fun i ↦ (G i).outcome = .L).card
    (Finset.univ.filter fun i ↦ (G i).outcome = .R).card with hlt | heq | hgt
  · have ho := h.2.2 hlt
    refine ⟨⟨(fun c ↦ by rw [ho] at c; cases c), fun c ↦ by omega⟩,
      ⟨(fun c ↦ by rw [ho] at c; cases c), fun c ↦ by omega⟩,
      ⟨fun _ ↦ hlt, fun _ ↦ ho⟩, (by rw [ho]; decide)⟩
  · have ho := h.2.1 heq
    refine ⟨⟨(fun c ↦ by rw [ho] at c; cases c), fun c ↦ by omega⟩,
      ⟨fun _ ↦ heq, fun _ ↦ ho⟩,
      ⟨(fun c ↦ by rw [ho] at c; cases c), fun c ↦ by omega⟩, (by rw [ho]; decide)⟩
  · have ho := h.1 hgt
    refine ⟨⟨fun _ ↦ hgt, fun _ ↦ ho⟩,
      ⟨(fun c ↦ by rw [ho] at c; cases c), fun c ↦ by omega⟩,
      ⟨(fun c ↦ by rw [ho] at c; cases c), fun c ↦ by omega⟩, (by rw [ho]; decide)⟩

/-! ### 4. Computable multi-board solver and Section 1 / 1.1 examples -/

private theorem sum_map_set_lt {α : Type*} (f : α → ℕ) (l : List α)
    (i : Fin l.length) (y : α) (hy : f y < f l[i]) :
    ((l.set i.1 y).map f).sum < (l.map f).sum := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_right hy _
    · simp only [Fin.val_succ, List.set_cons_succ, List.map_cons, List.sum_cons]
      exact Nat.add_lt_add_left (ih j (by simpa using hy)) _

/-- Computable misère Left-first winning predicate for a disjunctive sum of Cricket Pitch boards,
defined by well-founded recursion on total bump sum. -/
def multiWinsLeftFirst (gs : List CricketPitch) : Bool :=
  gs.all (fun g ↦ g.left.isEmpty) ||
    (List.finRange gs.length).any fun idx ↦
      let g := gs[idx]
      (List.finRange g.left.length).any fun k ↦
        !(multiWinsLeftFirst ((gs.set idx.1 (g.rollLeft (k.1 + 1))).map CricketPitch.swap))
termination_by (gs.map CricketPitch.bumpSum).sum
decreasing_by
  rw [List.map_map]
  have hfun : (CricketPitch.bumpSum ∘ CricketPitch.swap) = CricketPitch.bumpSum := by
    funext x; exact CricketPitch.bumpSum_swap x
  rw [hfun]
  exact sum_map_set_lt CricketPitch.bumpSum gs idx _
    (CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos k.1) k.isLt)

/-- Computable misère Right-first winning predicate for a disjunctive sum of Cricket Pitch boards.
-/
def multiWinsRightFirst (gs : List CricketPitch) : Bool :=
  multiWinsLeftFirst (gs.map CricketPitch.swap)

/-- Computable misère outcome classifier for a disjunctive sum of Cricket Pitch boards. -/
def multiOutcome (gs : List CricketPitch) : PGame.MisereOutcome :=
  if multiWinsLeftFirst gs then
    if multiWinsRightFirst gs then .N else .L
  else
    if multiWinsRightFirst gs then .R else .P

/-- Recursive unfolding equality for `multiWinsLeftFirst`. -/
theorem multiWinsLeftFirst_def (gs : List CricketPitch) :
    multiWinsLeftFirst gs =
      (gs.all (fun g ↦ g.left.isEmpty) ||
        (List.finRange gs.length).any fun idx ↦
          let g := gs[idx]
          (List.finRange g.left.length).any fun k ↦
            !(multiWinsRightFirst (gs.set idx.1 (g.rollLeft (k.1 + 1))))) := by
  conv_lhs => rw [multiWinsLeftFirst]
  rfl

/-- Definitional unfolding of `multiWinsRightFirst`. -/
theorem multiWinsRightFirst_def (gs : List CricketPitch) :
    multiWinsRightFirst gs = multiWinsLeftFirst (gs.map CricketPitch.swap) := by rfl

/-- Definitional unfolding of `multiOutcome`. -/
theorem multiOutcome_def (gs : List CricketPitch) :
    multiOutcome gs =
      if multiWinsLeftFirst gs then
        if multiWinsRightFirst gs then .N else .L
      else
        if multiWinsRightFirst gs then .R else .P := by rfl

@[simp] theorem multiOutcome_eq_L_iff {gs : List CricketPitch} :
    multiOutcome gs = .L ↔ multiWinsLeftFirst gs = true ∧ multiWinsRightFirst gs = false := by
  rw [multiOutcome_def]; cases multiWinsLeftFirst gs <;> cases multiWinsRightFirst gs <;> simp

@[simp] theorem multiOutcome_eq_R_iff {gs : List CricketPitch} :
    multiOutcome gs = .R ↔ multiWinsLeftFirst gs = false ∧ multiWinsRightFirst gs = true := by
  rw [multiOutcome_def]; cases multiWinsLeftFirst gs <;> cases multiWinsRightFirst gs <;> simp

@[simp] theorem multiOutcome_eq_N_iff {gs : List CricketPitch} :
    multiOutcome gs = .N ↔ multiWinsLeftFirst gs = true ∧ multiWinsRightFirst gs = true := by
  rw [multiOutcome_def]; cases multiWinsLeftFirst gs <;> cases multiWinsRightFirst gs <;> simp

@[simp] theorem multiOutcome_eq_P_iff {gs : List CricketPitch} :
    multiOutcome gs = .P ↔ multiWinsLeftFirst gs = false ∧ multiWinsRightFirst gs = false := by
  rw [multiOutcome_def]; cases multiWinsLeftFirst gs <;> cases multiWinsRightFirst gs <;> simp

private theorem multiWinsLeftFirst_eq_true_iff (gs : List CricketPitch) :
    multiWinsLeftFirst gs = true ↔
      (∀ g ∈ gs, g.left = []) ∨
        ∃ idx : Fin gs.length, ∃ k : Fin gs[idx].left.length,
          multiWinsRightFirst (gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))) = false := by
  rw [multiWinsLeftFirst_def, Bool.or_eq_true, List.all_eq_true, List.any_eq_true]
  refine or_congr ?_ ?_
  · simp [List.isEmpty_iff]
  · constructor
    · rintro ⟨idx, _, hk⟩
      rw [List.any_eq_true] at hk
      rcases hk with ⟨k, _, hval⟩
      exact ⟨idx, k, by simpa using hval⟩
    · rintro ⟨idx, k, hval⟩
      refine ⟨idx, List.mem_finRange idx, ?_⟩
      rw [List.any_eq_true]
      exact ⟨k, List.mem_finRange k, by simpa using hval⟩

private theorem isEmpty_leftMoves_sumPGame_iff (gs : List CricketPitch) :
    IsEmpty ((gs.map CricketPitch.toPGame).sum).LeftMoves ↔ ∀ g ∈ gs, g.left = [] := by
  induction gs with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    infer_instance
  | cons g t ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hsum : IsEmpty (g.toPGame + (t.map CricketPitch.toPGame).sum).LeftMoves ↔
        IsEmpty g.toPGame.LeftMoves ∧
          IsEmpty ((t.map CricketPitch.toPGame).sum).LeftMoves := by
      constructor
      · intro hem
        exact ⟨⟨fun i ↦ hem.false (PGame.toLeftMovesAdd.symm (Sum.inl i))⟩,
          ⟨fun j ↦ hem.false (PGame.toLeftMovesAdd.symm (Sum.inr j))⟩⟩
      · rintro ⟨h1, h2⟩
        have : IsEmpty (g.toPGame.LeftMoves ⊕ ((t.map CricketPitch.toPGame).sum).LeftMoves) :=
          @instIsEmptySum _ _ h1 h2
        exact PGame.toLeftMovesAdd.isEmpty
    rw [hsum, isEmpty_leftMoves_toPGame_iff, ih]

private theorem exists_leftMoves_sumPGame_iff (gs : List CricketPitch) :
    ∀ P : PGame.{0} → Prop,
      (∃ i : ((gs.map CricketPitch.toPGame).sum).LeftMoves,
        P (((gs.map CricketPitch.toPGame).sum).moveLeft i)) ↔
      ∃ idx : Fin gs.length, ∃ k : Fin gs[idx].left.length,
        P (((gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))).map CricketPitch.toPGame).sum) := by
  induction gs with
  | nil =>
    intro P
    rw [List.map_nil, List.sum_nil]
    simp only [List.length_nil]
    constructor
    · rintro ⟨i, _⟩; exact (IsEmpty.false i).elim
    · rintro ⟨idx, _⟩; exact Fin.elim0 idx
  | cons g t ih =>
    intro P
    rw [List.map_cons, List.sum_cons]
    rw [PGame.exists_leftMoves_add]
    simp only [PGame.add_moveLeft_inl, PGame.add_moveLeft_inr]
    have hhead : (∃ i : g.toPGame.LeftMoves,
        P (g.toPGame.moveLeft i + (t.map CricketPitch.toPGame).sum)) ↔
        ∃ k : Fin g.left.length,
          P ((((g :: t).set 0 (g.rollLeft (k.1 + 1))).map CricketPitch.toPGame).sum) := by
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      constructor
      · rintro ⟨i, hi⟩
        rw [CricketPitch.moveLeft_toPGame] at hi
        exact ⟨_, hi⟩
      · rintro ⟨k, hk⟩
        refine ⟨(Equiv.cast (CricketPitch.leftMoves_toPGame g)).symm k, ?_⟩
        rw [CricketPitch.moveLeft_toPGame, Equiv.apply_symm_apply]
        exact hk
    have htail := ih (fun x ↦ P (g.toPGame + x))
    rw [hhead, htail]
    constructor
    · rintro (⟨k, hk⟩ | ⟨idx, k, hk⟩)
      · exact ⟨0, k, hk⟩
      · exact ⟨idx.succ, k, by simpa using hk⟩
    · rintro ⟨idx, k, hk⟩
      rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
      · exact Or.inl ⟨k, hk⟩
      · exact Or.inr ⟨j, k, by simpa using hk⟩

private noncomputable def neg_sumPGame_relabelling (gs : List CricketPitch) :
    PGame.Relabelling (-((gs.map CricketPitch.toPGame).sum))
      ((gs.map CricketPitch.swap).map CricketPitch.toPGame).sum := by
  induction gs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, PGame.neg_zero]
    exact PGame.Relabelling.refl 0
  | cons g t ih =>
    simp only [List.map_cons, List.sum_cons, PGame.neg_add]
    exact (CricketPitch.neg_toPGame_relabelling g).addCongr ih

/-- Computable `multiWinsLeftFirst` coincides with `SetTheory.PGame.MisereWinsLeftFirst` on
the disjunctive sum of `gs`. -/
theorem multiWinsLeftFirst_iff_pgame (gs : List CricketPitch) :
    multiWinsLeftFirst gs = true ↔ ((gs.map CricketPitch.toPGame).sum).MisereWinsLeftFirst := by
  induction hn : (gs.map CricketPitch.bumpSum).sum using Nat.strong_induction_on
      generalizing gs with
  | _ n ih =>
    rw [multiWinsLeftFirst_eq_true_iff, PGame.misereWinsLeftFirst_iff,
      isEmpty_leftMoves_sumPGame_iff,
      exists_leftMoves_sumPGame_iff gs (fun x ↦ ¬ x.MisereWinsRightFirst)]
    refine or_congr Iff.rfl (exists_congr fun idx ↦ exists_congr fun k ↦ ?_)
    let gs' := gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))
    have hlt : ((gs'.map CricketPitch.swap).map CricketPitch.bumpSum).sum < n := by
      rw [← hn, List.map_map]
      have hfun : (CricketPitch.bumpSum ∘ CricketPitch.swap) = CricketPitch.bumpSum := by
        funext x; exact CricketPitch.bumpSum_swap x
      rw [hfun]
      exact sum_map_set_lt CricketPitch.bumpSum gs idx _
        (CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos k.1) k.isLt)
    have ih1 := ih _ hlt (gs'.map CricketPitch.swap) rfl
    have hrel := (neg_sumPGame_relabelling gs').symm.misereWinsLeftFirst_iff
    rw [PGame.misereWinsLeftFirst_neg_iff] at hrel
    rw [multiWinsRightFirst_def, ← Bool.not_eq_true, ih1, hrel]

/-- Computable `multiWinsRightFirst` coincides with `SetTheory.PGame.MisereWinsRightFirst` on
the disjunctive sum of `gs`. -/
theorem multiWinsRightFirst_iff_pgame (gs : List CricketPitch) :
    multiWinsRightFirst gs = true ↔
      ((gs.map CricketPitch.toPGame).sum).MisereWinsRightFirst := by
  rw [multiWinsRightFirst_def, multiWinsLeftFirst_iff_pgame,
    (neg_sumPGame_relabelling gs).symm.misereWinsLeftFirst_iff,
    PGame.misereWinsLeftFirst_neg_iff]

/-- `multiOutcome gs` equals the misère outcome of `(gs.map CricketPitch.toPGame).sum`. -/
theorem multiOutcome_eq_pgame (gs : List CricketPitch) :
    multiOutcome gs = ((gs.map CricketPitch.toPGame).sum).misereOutcome := by
  have hL := multiWinsLeftFirst_iff_pgame gs
  have hR := multiWinsRightFirst_iff_pgame gs
  cases h1 : multiWinsLeftFirst gs <;> cases h2 : multiWinsRightFirst gs <;>
    simp only [multiOutcome_def, h1, h2, Bool.false_eq_true, ↓reduceIte] <;> symm
  · exact PGame.misereOutcome_eq_P_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩
  · exact PGame.misereOutcome_eq_R_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩
  · exact PGame.misereOutcome_eq_L_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩
  · exact PGame.misereOutcome_eq_N_iff.mpr ⟨by simp [← hL, h1], by simp [← hR, h2]⟩

private theorem mem_le_sum_nat {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · simp
    · exact (ih ht).trans (by simp)

private theorem list_any_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private def cleanListEval : List ℕ → List ℕ+
  | [] => []
  | 0 :: _ => []
  | (n + 1) :: t => Nat.succPNat n :: cleanListEval t

private theorem cleanListEval_eq (l : List ℕ) : cleanListEval l = cleanList l := by
  induction l with
  | nil => rw [cleanListEval, cleanList_nil]
  | cons x t ih =>
    cases x with
    | zero => rw [cleanListEval, cleanList_zero_cons]
    | succ n => rw [cleanListEval, cleanList_succ_cons, ih]

private def rollLeftEval (G : CricketPitch) (k : ℕ) : CricketPitch :=
  ⟨G.left.drop k,
    cleanListEval (((G.left.take k).reverse.map fun x ↦ x.val - 1) ++ G.right.map (·.val))⟩

private theorem rollLeftEval_eq (G : CricketPitch) (k : ℕ) :
    rollLeftEval G k = G.rollLeft k := by
  rw [rollLeftEval, CricketPitch.rollLeft_def, cleanListEval_eq]

private def swapEval (G : CricketPitch) : CricketPitch := ⟨G.right, G.left⟩

private theorem swapEval_eq (G : CricketPitch) : swapEval G = G.swap := by
  rw [swapEval, CricketPitch.swap_def]

private def bumpSumEval (G : CricketPitch) : ℕ :=
  (G.left.map (·.val)).sum + (G.right.map (·.val)).sum

private theorem bumpSumEval_eq (G : CricketPitch) : bumpSumEval G = G.bumpSum := by
  rw [bumpSumEval, CricketPitch.bumpSum_def]

private def multiWinsLeftFirstEval : ℕ → List CricketPitch → Bool
  | 0, gs => gs.all (fun g ↦ g.left.isEmpty)
  | fuel + 1, gs =>
    gs.all (fun g ↦ g.left.isEmpty) ||
      (List.finRange gs.length).any fun idx ↦
        let g := gs[idx]
        (List.finRange g.left.length).any fun k ↦
          !(multiWinsLeftFirstEval fuel
            ((gs.set idx.1 (rollLeftEval g (k.1 + 1))).map swapEval))

private theorem multiWinsLeftFirstEval_eq :
    ∀ fuel gs, (gs.map bumpSumEval).sum ≤ fuel →
      multiWinsLeftFirstEval fuel gs = multiWinsLeftFirst gs
  | 0, gs, hle => by
    rw [multiWinsLeftFirstEval, multiWinsLeftFirst_def]
    have hsum_eq : (gs.map CricketPitch.bumpSum).sum = (gs.map bumpSumEval).sum := by
      congr 1; exact List.map_congr_left fun g _ ↦ (bumpSumEval_eq g).symm
    have hem : ∀ g ∈ gs, g.left = [] := by
      intro g hg
      have hsum0 : (gs.map CricketPitch.bumpSum).sum = 0 :=
        Nat.eq_zero_of_le_zero (hsum_eq.symm ▸ hle)
      have hgb : g.bumpSum = 0 := by
        have hmem := List.mem_map_of_mem (f := CricketPitch.bumpSum) hg
        exact Nat.eq_zero_of_le_zero ((mem_le_sum_nat hmem).trans_eq hsum0)
      by_contra hne
      rcases List.exists_cons_of_ne_nil hne with ⟨x, t, hx⟩
      rw [CricketPitch.bumpSum_def, hx, List.map_cons, List.sum_cons] at hgb
      have := x.pos
      omega
    have hall : gs.all (fun g ↦ g.left.isEmpty) = true :=
      List.all_eq_true.mpr fun g hg ↦ List.isEmpty_iff.mpr (hem g hg)
    simp [hall]
  | fuel + 1, gs, hle => by
    rw [multiWinsLeftFirstEval, multiWinsLeftFirst_def]
    congr 1
    refine list_any_congr fun idx _ ↦ list_any_congr fun k _ ↦ ?_
    congr 1
    rw [multiWinsRightFirst_def, rollLeftEval_eq]
    have hswap : ((gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))).map swapEval) =
        ((gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))).map CricketPitch.swap) :=
      List.map_congr_left fun x _ ↦ swapEval_eq x
    rw [hswap]
    refine multiWinsLeftFirstEval_eq fuel _ ?_
    have hsum_eq :
        (((gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))).map CricketPitch.swap).map
          bumpSumEval).sum =
          ((gs.set idx.1 (gs[idx].rollLeft (k.1 + 1))).map CricketPitch.bumpSum).sum := by
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun x _ ↦ ?_
      change bumpSumEval x.swap = x.bumpSum
      rw [bumpSumEval_eq, CricketPitch.bumpSum_swap]
    have hsum_gs : (gs.map CricketPitch.bumpSum).sum = (gs.map bumpSumEval).sum := by
      congr 1; exact List.map_congr_left fun g _ ↦ (bumpSumEval_eq g).symm
    rw [hsum_eq]
    have hlt := sum_map_set_lt CricketPitch.bumpSum gs idx _
      (CricketPitch.bumpSum_rollLeft_lt (Nat.succ_pos k.1) k.isLt)
    rw [Nat.succ_eq_add_one] at hlt
    omega

/-- Subtracting `2` from every bump does not preserve misère outcomes in disjunctive sums: Left
wins moving first in `2,1⊙1,2 + 2⊙2,1` (outcome `N`) but loses moving first in
`4,3⊙3,4 + 2⊙2,1` (outcome `R`). -/
theorem intro_subtraction_failure_example :
    let g1 : CricketPitch := ⟨[1, 2], [1, 2]⟩
    let g2 : CricketPitch := ⟨[3, 4], [3, 4]⟩
    let h : CricketPitch := ⟨[2], [2, 1]⟩
    (g1.toPGame + h.toPGame).misereOutcome = .N ∧
    (g1.toPGame + h.toPGame).MisereWinsLeftFirst ∧
    (g2.toPGame + h.toPGame).misereOutcome = .R ∧
    ¬ (g2.toPGame + h.toPGame).MisereWinsLeftFirst := by
  dsimp only
  let g1 : CricketPitch := ⟨[1, 2], [1, 2]⟩
  let g2 : CricketPitch := ⟨[3, 4], [3, 4]⟩
  let h : CricketPitch := ⟨[2], [2, 1]⟩
  have rel1 : PGame.Relabelling (g1.toPGame + h.toPGame)
      (([g1, h].map CricketPitch.toPGame).sum) :=
    ((PGame.Relabelling.refl g1.toPGame).addCongr (PGame.Relabelling.addZero h.toPGame).symm)
  have rel2 : PGame.Relabelling (g2.toPGame + h.toPGame)
      (([g2, h].map CricketPitch.toPGame).sum) :=
    ((PGame.Relabelling.refl g2.toPGame).addCongr (PGame.Relabelling.addZero h.toPGame).symm)
  have h1L : multiWinsLeftFirst [g1, h] = true := by
    rw [← multiWinsLeftFirstEval_eq 11 [g1, h] (by decide)]
    decide
  have h1R : multiWinsRightFirst [g1, h] = true := by
    have hsw : ([g1, h].map CricketPitch.swap) = ([g1, h].map swapEval) :=
      List.map_congr_left fun x _ ↦ (swapEval_eq x).symm
    rw [multiWinsRightFirst_def, hsw, ← multiWinsLeftFirstEval_eq 11 _ (by decide)]
    decide
  have h2L : multiWinsLeftFirst [g2, h] = false := by
    rw [← multiWinsLeftFirstEval_eq 19 [g2, h] (by decide)]
    decide
  have h2R : multiWinsRightFirst [g2, h] = true := by
    have hsw : ([g2, h].map CricketPitch.swap) = ([g2, h].map swapEval) :=
      List.map_congr_left fun x _ ↦ (swapEval_eq x).symm
    rw [multiWinsRightFirst_def, hsw, ← multiWinsLeftFirstEval_eq 19 _ (by decide)]
    decide
  have ho1 : (g1.toPGame + h.toPGame).misereOutcome = .N := by
    rw [rel1.misereOutcome_eq, ← multiOutcome_eq_pgame, multiOutcome_eq_N_iff]
    exact ⟨h1L, h1R⟩
  have ho2 : (g2.toPGame + h.toPGame).misereOutcome = .R := by
    rw [rel2.misereOutcome_eq, ← multiOutcome_eq_pgame, multiOutcome_eq_R_iff]
    exact ⟨h2L, h2R⟩
  refine ⟨ho1, (PGame.misereOutcome_eq_N_iff.mp ho1).1, ho2,
    (PGame.misereOutcome_eq_R_iff.mp ho2).1⟩

/-- In `blockingUniverse`, `1 ⊙ + ⊙ 1 ≡ 0`. -/
theorem one_left_add_one_right_equiv_zero :
    PGame.MisereEquivOn PGame.blockingUniverse
      ((leftBump 1).toPGame + (rightBump 1).toPGame) 0 :=
  (PGame.Relabelling.addComm _ _).misereEquivOn.trans
    one_rightBump_add_one_leftBump_misereEquiv_zero

/-- In `blockingUniverse`, `2n ⊙ ≡ 0` for every `n : ℕ+`. -/
theorem even_left_equiv_zero (n : ℕ+) :
    PGame.MisereEquivOn PGame.blockingUniverse
      (leftBump ⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩).toPGame 0 := by
  rw [← leftBumpNat_pnat ⟨2 * n.val, Nat.mul_pos (by decide) n.pos⟩]
  exact even_leftBump_misereEquiv_zero (even_two_mul n.val)

private noncomputable def one_one_relabelling_star :
    PGame.Relabelling (⟨[1], [1]⟩ : CricketPitch).toPGame PGame.star := by
  let g : CricketPitch := ⟨[1], [1]⟩
  have eL : g.toPGame.LeftMoves ≃ PGame.star.LeftMoves :=
    (Equiv.cast (CricketPitch.leftMoves_toPGame g)).trans
      ⟨fun _ ↦ default, fun _ ↦ 0, fun i ↦ (Fin.eq_zero i).symm, fun _ ↦ rfl⟩
  have eR : g.toPGame.RightMoves ≃ PGame.star.RightMoves :=
    (Equiv.cast (CricketPitch.rightMoves_toPGame g)).trans
      ⟨fun _ ↦ default, fun _ ↦ 0, fun j ↦ (Fin.eq_zero j).symm, fun _ ↦ rfl⟩
  refine PGame.Relabelling.mk eL eR (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [CricketPitch.moveLeft_toPGame, PGame.star_moveLeft]
    have hi : (Equiv.cast (CricketPitch.leftMoves_toPGame g) i).1 = 0 :=
      Nat.lt_one_iff.mp (Equiv.cast (CricketPitch.leftMoves_toPGame g) i).isLt
    have hroll : g.rollLeft (0 + 1) = 0 := by
      apply CricketPitch.ext
      · simp [g, CricketPitch.rollLeft_left]
      · have h0 : (1 : ℕ+).val - 1 = 0 := rfl
        simp only [g, CricketPitch.rollLeft_right, List.take_succ_cons, List.take_zero,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
          List.cons_append, CricketPitch.zero_right]
        rw [h0, cleanList_zero_cons]
    rw [hi, hroll]
    exact CricketPitch.toPGame_zero_relabelling
  · rw [CricketPitch.moveRight_toPGame, PGame.star_moveRight]
    have hj : (Equiv.cast (CricketPitch.rightMoves_toPGame g) (eR.symm j)).1 = 0 :=
      Nat.lt_one_iff.mp (Equiv.cast (CricketPitch.rightMoves_toPGame g) (eR.symm j)).isLt
    have hroll : g.rollRight (0 + 1) = 0 := by
      apply CricketPitch.ext
      · have h0 : (1 : ℕ+).val - 1 = 0 := rfl
        simp only [g, CricketPitch.rollRight_left, List.take_succ_cons, List.take_zero,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
          List.cons_append, CricketPitch.zero_left]
        rw [h0, cleanList_zero_cons]
      · simp [g, CricketPitch.rollRight_right]
    rw [hj, hroll]
    exact CricketPitch.toPGame_zero_relabelling

/-- In `blockingUniverse`, `1 ⊙ 1 ≢ 0`. -/
theorem one_one_not_equiv_zero :
    ¬ PGame.MisereEquivOn PGame.blockingUniverse (⟨[1], [1]⟩ : CricketPitch).toPGame 0 := by
  intro heq
  have ho := heq.blockingUniverse_misereOutcome_eq
  rw [one_one_relabelling_star.misereOutcome_eq, PGame.misereOutcome_star,
    PGame.misereOutcome_zero] at ho
  simp at ho

/-- In `blockingUniverse`, `1 ⊙ 1 + 1 ⊙ 1 ≢ 0`, witnessed by `1 ⊙`. -/
theorem one_one_double_not_equiv_zero :
    ¬ PGame.MisereEquivOn PGame.blockingUniverse
      ((⟨[1], [1]⟩ : CricketPitch).toPGame + (⟨[1], [1]⟩ : CricketPitch).toPGame) 0 := by
  intro heq
  have ho := PGame.misereEquivOn_iff.mp heq (leftBump 1).toPGame
    (leftBump 1).toPGame_mem_blockingUniverse
  have r1 : PGame.Relabelling
      (((⟨[1], [1]⟩ : CricketPitch).toPGame + (⟨[1], [1]⟩ : CricketPitch).toPGame) +
        (leftBump 1).toPGame) (PGame.star + PGame.star + 1) := by
    have rl : PGame.Relabelling (leftBump 1).toPGame (1 : PGame.{0}) := by
      rw [leftBump_def]
      exact CricketPitch.toPGame_leftBump_one_relabelling
    exact (one_one_relabelling_star.addCongr one_one_relabelling_star).addCongr rl
  have r2 : PGame.Relabelling (0 + (leftBump 1).toPGame) (1 : PGame.{0}) := by
    have rl : PGame.Relabelling (leftBump 1).toPGame (1 : PGame.{0}) := by
      rw [leftBump_def]
      exact CricketPitch.toPGame_leftBump_one_relabelling
    exact (PGame.Relabelling.zeroAdd _).trans rl
  rw [r1.misereOutcome_eq, r2.misereOutcome_eq, PGame.misereOutcome_star_add_star_add_one,
    PGame.misereOutcome_one] at ho
  simp at ho

end Papers.arxiv_2411_17518
