module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Boehmer, Lukas Lee George, Fanny
   Hauser, Jesse Palarus, "Arcee: An OCM-Solver", arXiv:2411.17596,
   https://arxiv.org/abs/2411.17596. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17596.PenaltyGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of OCM Data Reduction Rules (`RR1`, `RR2`, `RRlarge`, and `RRLO1`)

This module formalizes Section 3.2 (`main.tex:459-480`) of Boehmer, George, Hauser, and Palarus,
*"Arcee: An OCM-Solver"* (`arXiv:2411.17596`).

## Main definitions

* `Papers.arxiv_2411_17596.moveBefore`, `Papers.arxiv_2411_17596.moveAfter`,
  `Papers.arxiv_2411_17596.swapOrder`: local order-modification operations on `Order B`.
* `Papers.arxiv_2411_17596.OCMInstance.RR1Strict`,
  `Papers.arxiv_2411_17596.OCMInstance.combinedReductionRel`: strict `RR1` relation
  ($c_{ab} = 0 < c_{ba}$) and combined reduction relation merging `RR1`, consistent `RR2`
  tie-breaking, and modified `RRlarge`.
* `Papers.arxiv_2411_17596.IsDeterminedBy`, `Papers.arxiv_2411_17596.reinsertDetermined`:
  vertices whose position is fully determined by a partial order `p` (`RRLO1`, `main.tex:468`).

## Main results

* `Papers.arxiv_2411_17596.OCMInstance.rr1_strict_of_isOptimalOrder`,
  `Papers.arxiv_2411_17596.OCMInstance.rr1_single_pair_safe`,
  `Papers.arxiv_2411_17596.OCMInstance.rr1Strict_isStrictOrder`: soundness of `RR1`
  (`main.tex:465`), proving both single-pair safety when $c_{ab} = 0$ and universal optimality +
  strict partial-order structure when $c_{ab} = 0 < c_{ba}$.
* `Papers.arxiv_2411_17596.counterexample_rr1_without_pos_not_asymmetric`,
  `Papers.arxiv_2411_17596.counterexample_rr1_isolated_three_cycle`: compiling counterexamples
  showing simultaneous unconstrained `RR1` ($c_{ab} = 0$ without $c_{ba} > 0$) breaks
  antisymmetry/acyclicity (`## Formalization Notes`).
* `Papers.arxiv_2411_17596.OCMInstance.crossingCount_swapOrder_of_twins`,
  `Papers.arxiv_2411_17596.OCMInstance.exists_isOptimalOrder_respecting_rr2`: soundness of `RR2`
  (`main.tex:466`).
* `Papers.arxiv_2411_17596.OCMInstance.rrLarge_original_of_isOptimalOrder`,
  `Papers.arxiv_2411_17596.OCMInstance.crossingNum_lt_of_modifiedRRLarge`,
  `Papers.arxiv_2411_17596.OCMInstance.modifiedRRLarge_of_isOptimalOrder`,
  `Papers.arxiv_2411_17596.OCMInstance.modifiedRRLarge_of_rrLarge_original`: soundness and
  strict dominance of the paper's modified `RRlarge` rule (`main.tex:467, 470-476`).
* `Papers.arxiv_2411_17596.OCMInstance.combinedReduction_sound`: simultaneous acyclicity and
  optimality preservation of exhaustive `RR1` + `RR2` + modified `RRlarge` + transitive closure
  (`main.tex:479`).
* `Papers.arxiv_2411_17596.position_eq_of_isDeterminedBy`,
  `Papers.arxiv_2411_17596.OCMInstance.crossingCount_eq_remove_determined`,
  `Papers.arxiv_2411_17596.OCMInstance.rrlo1_sound`: soundness of `RRLO1` vertex removal and
  reinsertion (`main.tex:468, 479`).
-/

public section

namespace Papers.arxiv_2411_17596

/-! ### Part 1: Elementary Order Modifications (`moveBefore`, `moveAfter`, `swapOrder`) -/

section OrderMoves

variable {B : Type*} [Fintype B]

private theorem moveBeforeKey_injective [DecidableEq B] (π : Order B) (a b : B) :
    Function.Injective (fun x : B =>
      toLex (if x = a then (π b).val else (π x).val, if x = a then (0 : ℕ) else 1)) := by
  intro u v huv
  have h2 : (if u = a then (0 : ℕ) else 1) = (if v = a then 0 else 1) :=
    congrArg (fun p => (ofLex p).2) huv
  by_cases hu : u = a
  · by_cases hv : v = a
    · exact hu.trans hv.symm
    · simp [hu, hv] at h2
  · by_cases hv : v = a
    · simp [hu, hv] at h2
    · have h1 : (π u).val = (π v).val := by
        simpa [hu, hv] using congrArg (fun p => (ofLex p).1) huv
      exact π.injective (Fin.ext h1)

/-- Linear ordering obtained from `π` by moving `a` immediately before `b` while preserving the
relative order of all other vertices. -/
noncomputable def moveBefore [DecidableEq B] (π : Order B) (a b : B) : Order B :=
  orderOfInjective
    (fun x : B =>
      toLex (if x = a then (π b).val else (π x).val, if x = a then (0 : ℕ) else 1))
    (moveBeforeKey_injective π a b)

theorem moveBefore_lt_iff_of_ne [DecidableEq B] (π : Order B) {a b u v : B}
    (hu : u ≠ a) (hv : v ≠ a) :
    moveBefore π a b u < moveBefore π a b v ↔ π u < π v := by
  rw [moveBefore, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  simp [hu, hv]

theorem moveBefore_lt_left_iff [DecidableEq B] (π : Order B) {a b v : B} (hv : v ≠ a) :
    moveBefore π a b a < moveBefore π a b v ↔ π b ≤ π v := by
  rw [moveBefore, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  simp only [↓reduceIte, hv, Nat.zero_lt_one, and_true]
  constructor
  · rintro (h | h)
    · exact le_of_lt h
    · exact le_of_eq (Fin.ext h)
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (congrArg Fin.val heq)

theorem moveBefore_lt_right_iff [DecidableEq B] (π : Order B) {a b u : B} (hu : u ≠ a) :
    moveBefore π a b u < moveBefore π a b a ↔ π u < π b := by
  rw [moveBefore, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  simp [hu]

private theorem moveAfterKey_injective [DecidableEq B] (π : Order B) (a b : B) :
    Function.Injective (fun x : B =>
      toLex (if x = b then (π a).val else (π x).val, if x = b then (1 : ℕ) else 0)) := by
  intro u v huv
  have h2 : (if u = b then (1 : ℕ) else 0) = (if v = b then 1 else 0) :=
    congrArg (fun p => (ofLex p).2) huv
  by_cases hu : u = b
  · by_cases hv : v = b
    · exact hu.trans hv.symm
    · simp [hu, hv] at h2
  · by_cases hv : v = b
    · simp [hu, hv] at h2
    · have h1 : (π u).val = (π v).val := by
        simpa [hu, hv] using congrArg (fun p => (ofLex p).1) huv
      exact π.injective (Fin.ext h1)

/-- Linear ordering obtained from `π` by moving `b` immediately after `a` while preserving the
relative order of all other vertices. -/
noncomputable def moveAfter [DecidableEq B] (π : Order B) (a b : B) : Order B :=
  orderOfInjective
    (fun x : B =>
      toLex (if x = b then (π a).val else (π x).val, if x = b then (1 : ℕ) else 0))
    (moveAfterKey_injective π a b)

theorem moveAfter_lt_iff_of_ne [DecidableEq B] (π : Order B) {a b u v : B}
    (hu : u ≠ b) (hv : v ≠ b) :
    moveAfter π a b u < moveAfter π a b v ↔ π u < π v := by
  rw [moveAfter, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  simp [hu, hv]

theorem moveAfter_lt_left_iff [DecidableEq B] (π : Order B) {a b v : B} (hv : v ≠ b) :
    moveAfter π a b b < moveAfter π a b v ↔ π a < π v := by
  rw [moveAfter, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  simp [hv]

theorem moveAfter_lt_right_iff [DecidableEq B] (π : Order B) {a b u : B} (hu : u ≠ b) :
    moveAfter π a b u < moveAfter π a b b ↔ π u ≤ π a := by
  rw [moveAfter, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
  simp only [hu, ↓reduceIte, Nat.zero_lt_one, and_true]
  constructor
  · rintro (h | h)
    · exact le_of_lt h
    · exact le_of_eq (Fin.ext h)
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (congrArg Fin.val heq)

/-- Linear ordering obtained from `π` by swapping the positions of vertices `a` and `b`. -/
def swapOrder [DecidableEq B] (π : Order B) (a b : B) : Order B :=
  (Equiv.swap a b).trans π

theorem swapOrder_apply [DecidableEq B] (π : Order B) (a b x : B) :
    swapOrder π a b x = π (Equiv.swap a b x) := by
  rfl

theorem swapOrder_apply_left [DecidableEq B] (π : Order B) (a b : B) :
    swapOrder π a b a = π b := by
  simp [swapOrder]

theorem swapOrder_apply_right [DecidableEq B] (π : Order B) (a b : B) :
    swapOrder π a b b = π a := by
  simp [swapOrder]

theorem swapOrder_apply_of_ne [DecidableEq B] (π : Order B) {a b x : B}
    (ha : x ≠ a) (hb : x ≠ b) : swapOrder π a b x = π x := by
  simp [swapOrder, Equiv.swap_apply_of_ne_of_ne ha hb]

end OrderMoves

/-! ### Part 2: Crossing-Delta Formulas for `moveBefore` and `moveAfter`, and Rule `RR1` -/

namespace OCMInstance

variable {A B : Type*} [Fintype A] [LinearOrder A] [Fintype B]

/-- Exact integer crossing change when moving `a` immediately before `b` (assuming `π b < π a`). -/
theorem crossingCount_moveBefore_sub [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) {a b : B} (hba : π b < π a) :
    (G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ) =
      ((G.crossingNum a b : ℤ) - (G.crossingNum b a : ℤ)) +
        ∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
          ((G.crossingNum a x : ℤ) - (G.crossingNum x a : ℤ)) := by
  have hne : b ≠ a := fun h => by subst h; exact lt_irrefl _ hba
  let S : Finset B := Finset.univ.filter fun x : B => π b ≤ π x ∧ π x < π a
  have hS_split : S = insert b (Finset.univ.filter fun x : B => π b < π x ∧ π x < π a) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hlt⟩
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl (π.injective heq.symm)
      · exact Or.inr ⟨hlt', hlt⟩
    · rintro (rfl | ⟨hlt', hlt⟩)
      · exact ⟨le_rfl, hba⟩
      · exact ⟨le_of_lt hlt', hlt⟩
  have hb_notMem : b ∉ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a) := by
    simp
  have hS_sum :
      (∑ x ∈ S, ((G.crossingNum a x : ℤ) - (G.crossingNum x a : ℤ))) =
        ((G.crossingNum a b : ℤ) - (G.crossingNum b a : ℤ)) +
          ∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
            ((G.crossingNum a x : ℤ) - (G.crossingNum x a : ℤ)) := by
    rw [hS_split, Finset.sum_insert hb_notMem]
  rw [← hS_sum]
  rw [crossingCount_eq_sum, crossingCount_eq_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hpair :
      (∑ u : B,
          ((∑ v : B,
              if moveBefore π a b u < moveBefore π a b v then (G.crossingNum u v : ℤ) else 0) -
            (∑ v : B, if π u < π v then (G.crossingNum u v : ℤ) else 0))) =
        (∑ v : B,
          ((if moveBefore π a b a < moveBefore π a b v then (G.crossingNum a v : ℤ) else 0) -
            (if π a < π v then (G.crossingNum a v : ℤ) else 0))) +
        ∑ u ∈ Finset.univ.erase a,
          ((if moveBefore π a b u < moveBefore π a b a then (G.crossingNum u a : ℤ) else 0) -
            (if π u < π a then (G.crossingNum u a : ℤ) else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    · rw [← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hua : u ≠ a := (Finset.mem_erase.mp hu).1
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hzero :
          (∑ v ∈ Finset.univ.erase a,
            ((if moveBefore π a b u < moveBefore π a b v then (G.crossingNum u v : ℤ) else 0) -
              (if π u < π v then (G.crossingNum u v : ℤ) else 0))) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hva : v ≠ a := (Finset.mem_erase.mp hv).1
        simp only [moveBefore_lt_iff_of_ne π hua hva, sub_self]
      rw [hzero, add_zero]
  rw [hpair]
  have h1 :
      (∑ v : B,
          ((if moveBefore π a b a < moveBefore π a b v then (G.crossingNum a v : ℤ) else 0) -
            (if π a < π v then (G.crossingNum a v : ℤ) else 0))) =
        ∑ x ∈ S, (G.crossingNum a x : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hva : v = a
    · subst hva; simp
    · simp only [moveBefore_lt_left_iff π hva]
      rcases lt_trichotomy (π v) (π a) with hlt | heq | hgt
      · have hnot : ¬ π a < π v := not_lt_of_gt hlt
        by_cases hbv : π b ≤ π v
        · simp [hbv, hlt, hnot]
        · simp [hbv, hlt, hnot]
      · exact absurd (π.injective heq) hva
      · have hbv : π b ≤ π v := le_of_lt (lt_trans hba hgt)
        have hnot : ¬ π v < π a := not_lt_of_gt hgt
        simp [hbv, hgt, hnot]
  have h2 :
      (∑ u ∈ Finset.univ.erase a,
          ((if moveBefore π a b u < moveBefore π a b a then (G.crossingNum u a : ℤ) else 0) -
            (if π u < π a then (G.crossingNum u a : ℤ) else 0))) =
        - ∑ x ∈ S, (G.crossingNum x a : ℤ) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    have ha_zero :
        (if π b ≤ π a ∧ π a < π a then -(G.crossingNum a a : ℤ) else 0) = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ha_zero, zero_add]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hua : u ≠ a := (Finset.mem_erase.mp hu).1
    simp only [moveBefore_lt_right_iff π hua]
    by_cases hlt : π u < π a
    · by_cases hub : π u < π b
      · have hnot : ¬ π b ≤ π u := not_le_of_gt hub
        simp [hub, hlt, hnot]
      · have hle : π b ≤ π u := not_lt.mp hub
        simp [hub, hlt, hle]
    · have hnot : ¬ π u < π b := fun h => hlt (lt_trans h hba)
      simp [hlt, hnot]
  rw [h1, h2, ← sub_eq_add_neg, Finset.sum_sub_distrib]

/-- Exact integer crossing change when moving `b` immediately after `a` (assuming `π b < π a`). -/
theorem crossingCount_moveAfter_sub [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) {a b : B} (hba : π b < π a) :
    (G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ) =
      ((G.crossingNum a b : ℤ) - (G.crossingNum b a : ℤ)) +
        ∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
          ((G.crossingNum x b : ℤ) - (G.crossingNum b x : ℤ)) := by
  let S : Finset B := Finset.univ.filter fun x : B => π b < π x ∧ π x ≤ π a
  have hS_split : S = insert a (Finset.univ.filter fun x : B => π b < π x ∧ π x < π a) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hle⟩
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact Or.inl (π.injective heq)
      · exact Or.inr ⟨hlt, hlt'⟩
    · rintro (rfl | ⟨hlt, hlt'⟩)
      · exact ⟨hba, le_rfl⟩
      · exact ⟨hlt, le_of_lt hlt'⟩
  have ha_notMem : a ∉ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a) := by
    simp
  have hS_sum :
      (∑ x ∈ S, ((G.crossingNum x b : ℤ) - (G.crossingNum b x : ℤ))) =
        ((G.crossingNum a b : ℤ) - (G.crossingNum b a : ℤ)) +
          ∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
            ((G.crossingNum x b : ℤ) - (G.crossingNum b x : ℤ)) := by
    rw [hS_split, Finset.sum_insert ha_notMem]
  rw [← hS_sum]
  rw [crossingCount_eq_sum, crossingCount_eq_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hpair :
      (∑ u : B,
          ((∑ v : B, if moveAfter π a b u < moveAfter π a b v then (G.crossingNum u v : ℤ) else 0) -
            (∑ v : B, if π u < π v then (G.crossingNum u v : ℤ) else 0))) =
        (∑ v : B,
          ((if moveAfter π a b b < moveAfter π a b v then (G.crossingNum b v : ℤ) else 0) -
            (if π b < π v then (G.crossingNum b v : ℤ) else 0))) +
        ∑ u ∈ Finset.univ.erase b,
          ((if moveAfter π a b u < moveAfter π a b b then (G.crossingNum u b : ℤ) else 0) -
            (if π u < π b then (G.crossingNum u b : ℤ) else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    congr 1
    · rw [← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hub : u ≠ b := (Finset.mem_erase.mp hu).1
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      have hzero :
          (∑ v ∈ Finset.univ.erase b,
            ((if moveAfter π a b u < moveAfter π a b v then (G.crossingNum u v : ℤ) else 0) -
              (if π u < π v then (G.crossingNum u v : ℤ) else 0))) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        simp only [moveAfter_lt_iff_of_ne π hub hvb, sub_self]
      rw [hzero, add_zero]
  rw [hpair]
  have h1 :
      (∑ v : B,
          ((if moveAfter π a b b < moveAfter π a b v then (G.crossingNum b v : ℤ) else 0) -
            (if π b < π v then (G.crossingNum b v : ℤ) else 0))) =
        - ∑ x ∈ S, (G.crossingNum b x : ℤ) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hvb : v = b
    · subst hvb; simp
    · simp only [moveAfter_lt_left_iff π hvb]
      by_cases hbv : π b < π v
      · by_cases hav : π a < π v
        · have hnot : ¬ π v ≤ π a := not_le_of_gt hav
          simp [hbv, hav, hnot]
        · have hle : π v ≤ π a := not_lt.mp hav
          simp [hbv, hav, hle]
      · have hnot : ¬ π a < π v := fun h => hbv (lt_trans hba h)
        simp [hbv, hnot]
  have h2 :
      (∑ u ∈ Finset.univ.erase b,
          ((if moveAfter π a b u < moveAfter π a b b then (G.crossingNum u b : ℤ) else 0) -
            (if π u < π b then (G.crossingNum u b : ℤ) else 0))) =
        ∑ x ∈ S, (G.crossingNum x b : ℤ) := by
    rw [Finset.sum_filter]
    have hb_zero : (if π b < π b ∧ π b ≤ π a then (G.crossingNum b b : ℤ) else 0) = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb_zero, zero_add]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    simp only [moveAfter_lt_right_iff π hub]
    rcases lt_trichotomy (π u) (π b) with hlt | heq | hgt
    · have hua : π u ≤ π a := le_of_lt (lt_trans hlt hba)
      have hnot : ¬ π b < π u := not_lt_of_gt hlt
      simp [hlt, hua, hnot]
    · exact absurd (π.injective heq) hub
    · have hnot : ¬ π u < π b := not_lt_of_gt hgt
      by_cases hua : π u ≤ π a
      · simp [hgt, hua, hnot]
      · simp [hgt, hua, hnot]
  rw [h1, h2, add_comm, ← sub_eq_add_neg, Finset.sum_sub_distrib]

omit [Fintype B] in
/-- Key degree-weighted crossing inequality underlying Rule `RR1` (`main.tex:465`): when
$c_{ab} = 0$, every third vertex `x` satisfies
$|N(b)|(c_{ax} - c_{xa}) + |N(a)|(c_{xb} - c_{bx}) \le 0$. -/
theorem rr1_weighted_vertex_ineq (G : OCMInstance A B) [DecidableRel G.adj]
    {a b : B} (hab : G.crossingNum a b = 0) (x : B) :
    ((G.freeNeighbors b).card : ℤ) * ((G.crossingNum a x : ℤ) - (G.crossingNum x a : ℤ)) +
      ((G.freeNeighbors a).card : ℤ) * ((G.crossingNum x b : ℤ) - (G.crossingNum b x : ℤ)) ≤ 0 := by
  have hle : ∀ a₁ a₂ : A, G.adj a₁ b → G.adj a₂ a → a₂ ≤ a₁ :=
    (G.crossingNum_eq_zero_iff a b).mp hab
  have hdiff : ∀ u v : B,
      ((G.crossingNum u v : ℤ) - (G.crossingNum v u : ℤ)) =
        ∑ t ∈ G.freeNeighbors v, ∑ w ∈ G.freeNeighbors u,
          ((if t < w then (1 : ℤ) else 0) - (if w < t then (1 : ℤ) else 0)) := by
    intro u v
    have hc1 : (G.crossingNum u v : ℤ) =
        ∑ t ∈ G.freeNeighbors v, ∑ w ∈ G.freeNeighbors u, if t < w then (1 : ℤ) else 0 := by
      rw [G.crossingNum_eq_card_product u v, Finset.card_filter, Finset.sum_product]
      push_cast
      rfl
    have hc2 : (G.crossingNum v u : ℤ) =
        ∑ t ∈ G.freeNeighbors v, ∑ w ∈ G.freeNeighbors u, if w < t then (1 : ℤ) else 0 := by
      rw [G.crossingNum_eq_card_product v u, Finset.card_filter, Finset.sum_product,
        Finset.sum_comm]
      push_cast
      rfl
    rw [hc1, hc2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hdiff a x, hdiff x b]
  have hterm1 :
      ((G.freeNeighbors b).card : ℤ) *
          (∑ t ∈ G.freeNeighbors x, ∑ v' ∈ G.freeNeighbors a,
            ((if t < v' then (1 : ℤ) else 0) - (if v' < t then (1 : ℤ) else 0))) =
        ∑ t ∈ G.freeNeighbors x, ∑ v' ∈ G.freeNeighbors a, ∑ _ ∈ G.freeNeighbors b,
          ((if t < v' then (1 : ℤ) else 0) - (if v' < t then (1 : ℤ) else 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hterm2 :
      ((G.freeNeighbors a).card : ℤ) *
          (∑ u' ∈ G.freeNeighbors b, ∑ t ∈ G.freeNeighbors x,
            ((if u' < t then (1 : ℤ) else 0) - (if t < u' then (1 : ℤ) else 0))) =
        ∑ t ∈ G.freeNeighbors x, ∑ _ ∈ G.freeNeighbors a, ∑ u' ∈ G.freeNeighbors b,
          ((if u' < t then (1 : ℤ) else 0) - (if t < u' then (1 : ℤ) else 0)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun t _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun v' hv' => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun u' hu' => ?_
  have hvu : v' ≤ u' := hle u' v' ((G.mem_freeNeighbors).mp hu') ((G.mem_freeNeighbors).mp hv')
  rcases lt_trichotomy t v' with h1 | rfl | h1
  · have h2 : t < u' := lt_of_lt_of_le h1 hvu
    simp [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
  · rcases eq_or_lt_of_le hvu with rfl | h2
    · simp
    · simp [h2, not_lt_of_gt h2]
  · rcases lt_trichotomy t u' with h2 | rfl | h2
    · simp [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
    · simp [h1, not_lt_of_gt h1]
    · simp [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]

/-- Weighted sum of the crossing changes for `moveBefore π a b` and `moveAfter π a b` when
$c_{ab} = 0$ and $\pi(b) < \pi(a)$. -/
theorem rr1_weighted_move_sum_le [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (π : Order B) {a b : B} (hab : G.crossingNum a b = 0) (hba : π b < π a) :
    ((G.freeNeighbors b).card : ℤ) *
        ((G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ)) +
      ((G.freeNeighbors a).card : ℤ) *
        ((G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ)) ≤
      -(((G.freeNeighbors b).card : ℤ) + ((G.freeNeighbors a).card : ℤ)) *
        (G.crossingNum b a : ℤ) := by
  rw [G.crossingCount_moveBefore_sub π hba, G.crossingCount_moveAfter_sub π hba, hab]
  simp only [Nat.cast_zero, zero_sub]
  have hsum :
      ((G.freeNeighbors b).card : ℤ) *
          (∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
            ((G.crossingNum a x : ℤ) - (G.crossingNum x a : ℤ))) +
        ((G.freeNeighbors a).card : ℤ) *
          (∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
            ((G.crossingNum x b : ℤ) - (G.crossingNum b x : ℤ))) ≤ 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun x _ => G.rr1_weighted_vertex_ineq hab x
  linarith

/-- **Strict Rule `RR1` (`main.tex:465`)**: if $c_{ab} = 0$ and $c_{ba} > 0$, then **every**
optimal OCM ordering places `a` strictly before `b`. -/
theorem rr1_strict_of_isOptimalOrder (G : OCMInstance A B) [DecidableRel G.adj]
    {a b : B} (hab : G.crossingNum a b = 0) (hba_pos : 0 < G.crossingNum b a)
    {π : Order B} (hopt : G.IsOptimalOrder π) :
    π a < π b := by
  classical
  have hne : a ≠ b := by
    rintro rfl
    omega
  obtain ⟨a₁, a₂, _, h1, h2⟩ := (G.crossingNum_pos_iff b a).mp hba_pos
  have hda : 0 < (G.freeNeighbors a).card :=
    Finset.card_pos.mpr ⟨a₁, (G.mem_freeNeighbors).mpr h1⟩
  have hdb : 0 < (G.freeNeighbors b).card :=
    Finset.card_pos.mpr ⟨a₂, (G.mem_freeNeighbors).mpr h2⟩
  by_contra hnot
  have hba : π b < π a := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hne (π.injective h).symm)
  have hle := G.rr1_weighted_move_sum_le π hab hba
  have hΔa : 0 ≤ (G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr ((isOptimalOrder_iff _ _).mp hopt (moveBefore π a b)))
  have hΔb : 0 ≤ (G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr ((isOptimalOrder_iff _ _).mp hopt (moveAfter π a b)))
  have hnonneg :
      0 ≤ ((G.freeNeighbors b).card : ℤ) *
          ((G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ)) +
        ((G.freeNeighbors a).card : ℤ) *
          ((G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ)) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔa) (mul_nonneg (Nat.cast_nonneg _) hΔb)
  have hneg :
      -(((G.freeNeighbors b).card : ℤ) + ((G.freeNeighbors a).card : ℤ)) *
        (G.crossingNum b a : ℤ) < 0 := by
    have hsum_pos : (0 : ℤ) < ((G.freeNeighbors b).card : ℤ) + ((G.freeNeighbors a).card : ℤ) := by
      positivity
    have hc_pos : (0 : ℤ) < (G.crossingNum b a : ℤ) := by positivity
    nlinarith [hsum_pos, hc_pos]
  linarith

/-- **Single-Pair `RR1` Safety (`main.tex:465`)**: even without assuming $c_{ba} > 0$, for any
single pair `a ≠ b` with $c_{ab} = 0$ there exists an optimal OCM ordering with `a` before `b`. -/
theorem rr1_single_pair_safe (G : OCMInstance A B) [DecidableRel G.adj]
    {a b : B} (hne : a ≠ b) (hab : G.crossingNum a b = 0) :
    ∃ π : Order B, G.IsOptimalOrder π ∧ π a < π b := by
  classical
  obtain ⟨π, hopt⟩ := G.exists_isOptimalOrder
  by_cases hlt : π a < π b
  · exact ⟨π, hopt, hlt⟩
  · have hba : π b < π a := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (π.injective h).symm)
    by_cases hda : (G.freeNeighbors a).card = 0
    · have hiso : ∀ t : A, ¬ G.adj t a := by
        intro t ht
        have hpos : 0 < (G.freeNeighbors a).card :=
          Finset.card_pos.mpr ⟨t, (G.mem_freeNeighbors).mpr ht⟩
        omega
      refine ⟨moveBefore π a b, ?_, (moveBefore_lt_left_iff π hne.symm).mpr le_rfl⟩
      rw [isOptimalOrder_iff]
      intro σ
      have hdelta := G.crossingCount_moveBefore_sub π hba
      have hzero : (G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ) = 0 := by
        rw [hdelta, G.crossingNum_eq_zero_of_isolated_left hiso b,
          G.crossingNum_eq_zero_of_isolated_right b hiso]
        have hs :
            (∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
              ((G.crossingNum a x : ℤ) - (G.crossingNum x a : ℤ))) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [G.crossingNum_eq_zero_of_isolated_left hiso x,
            G.crossingNum_eq_zero_of_isolated_right x hiso]
          simp
        rw [hs]; simp
      have heq : G.crossingCount (moveBefore π a b) = G.crossingCount π := by omega
      rw [heq]
      exact (isOptimalOrder_iff _ _).mp hopt σ
    · by_cases hdb : (G.freeNeighbors b).card = 0
      · have hiso : ∀ t : A, ¬ G.adj t b := by
          intro t ht
          have hpos : 0 < (G.freeNeighbors b).card :=
            Finset.card_pos.mpr ⟨t, (G.mem_freeNeighbors).mpr ht⟩
          omega
        refine ⟨moveAfter π a b, ?_, (moveAfter_lt_right_iff π hne).mpr le_rfl⟩
        rw [isOptimalOrder_iff]
        intro σ
        have hdelta := G.crossingCount_moveAfter_sub π hba
        have hzero : (G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ) = 0 := by
          rw [hdelta, G.crossingNum_eq_zero_of_isolated_right a hiso,
            G.crossingNum_eq_zero_of_isolated_left hiso a]
          have hs :
              (∑ x ∈ Finset.univ.filter (fun x : B => π b < π x ∧ π x < π a),
                ((G.crossingNum x b : ℤ) - (G.crossingNum b x : ℤ))) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [G.crossingNum_eq_zero_of_isolated_right x hiso,
              G.crossingNum_eq_zero_of_isolated_left hiso x]
            simp
          rw [hs]; simp
        have heq : G.crossingCount (moveAfter π a b) = G.crossingCount π := by omega
        rw [heq]
        exact (isOptimalOrder_iff _ _).mp hopt σ
      · have hda_pos : (0 : ℤ) < (G.freeNeighbors a).card := by omega
        have hdb_pos : (0 : ℤ) < (G.freeNeighbors b).card := by omega
        have hle := G.rr1_weighted_move_sum_le π hab hba
        have hnonpos :
            ((G.freeNeighbors b).card : ℤ) *
                ((G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ)) +
              ((G.freeNeighbors a).card : ℤ) *
                ((G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ)) ≤ 0 := by
          have hrhs : -(((G.freeNeighbors b).card : ℤ) + ((G.freeNeighbors a).card : ℤ)) *
              (G.crossingNum b a : ℤ) ≤ 0 := by nlinarith
          exact le_trans hle hrhs
        by_cases h1 : (G.crossingCount (moveBefore π a b) : ℤ) - (G.crossingCount π : ℤ) ≤ 0
        · refine ⟨moveBefore π a b, ?_, (moveBefore_lt_left_iff π hne.symm).mpr le_rfl⟩
          rw [isOptimalOrder_iff]
          intro σ
          have hle1 : G.crossingCount (moveBefore π a b) ≤ G.crossingCount π := by omega
          exact le_trans hle1 ((isOptimalOrder_iff _ _).mp hopt σ)
        · have h2 : (G.crossingCount (moveAfter π a b) : ℤ) - (G.crossingCount π : ℤ) ≤ 0 := by
            nlinarith
          refine ⟨moveAfter π a b, ?_, (moveAfter_lt_right_iff π hne).mpr le_rfl⟩
          rw [isOptimalOrder_iff]
          intro σ
          have hle2 : G.crossingCount (moveAfter π a b) ≤ G.crossingCount π := by omega
          exact le_trans hle2 ((isOptimalOrder_iff _ _).mp hopt σ)

/-- The strict `RR1` relation (`c_{ab} = 0 ∧ 0 < c_{ba}`, Dujmović et al. / `main.tex:465`). -/
def RR1Strict (G : OCMInstance A B) [DecidableRel G.adj] (a b : B) : Prop :=
  G.crossingNum a b = 0 ∧ 0 < G.crossingNum b a

omit [Fintype B] in
theorem rr1Strict_iff (G : OCMInstance A B) [DecidableRel G.adj] (a b : B) :
    G.RR1Strict a b ↔ G.crossingNum a b = 0 ∧ 0 < G.crossingNum b a := by
  rfl

omit [Fintype B] in
/-- The strict `RR1` relation is automatically a strict partial order (irreflexive, asymmetric,
and transitive). -/
theorem rr1Strict_isStrictOrder (G : OCMInstance A B) [DecidableRel G.adj] :
    IsStrictOrder B G.RR1Strict :=
  { irrefl := fun v hv => by unfold RR1Strict at hv; omega
    trans := fun a b c hab hbc => by
      unfold RR1Strict at hab hbc ⊢
      have h1 : ∀ u' v' : A, G.adj u' b → G.adj v' a → v' ≤ u' :=
        (G.crossingNum_eq_zero_iff a b).mp hab.1
      have h2 : ∀ u' v' : A, G.adj u' c → G.adj v' b → v' ≤ u' :=
        (G.crossingNum_eq_zero_iff b c).mp hbc.1
      obtain ⟨a₁, b₁, _, ha1, hb1⟩ := (G.crossingNum_pos_iff b a).mp hab.2
      obtain ⟨b₂, c₂, hbc2, hb2, hc2⟩ := (G.crossingNum_pos_iff c b).mp hbc.2
      refine ⟨(G.crossingNum_eq_zero_iff a c).mpr fun u' v' hu' hv' => ?_,
        (G.crossingNum_pos_iff c a).mpr ⟨a₁, c₂, ?_, ha1, hc2⟩⟩
      · exact le_trans (h1 b₁ v' hb1 hv') (h2 u' b₁ hu' hb1)
      · exact lt_of_le_of_lt (h1 b₂ a₁ hb2 ha1) hbc2 }

/-! ### Part 3: Rule `RR2` (Twin Vertices) -/

/-- **Twin Swap Invariance (`main.tex:466`)**: swapping two free vertices with identical open
neighborhoods $N(a) = N(b)$ leaves the total crossing count unchanged. -/
theorem crossingCount_swapOrder_of_twins [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {a b : B} (htwin : ∀ x : A, G.adj x a ↔ G.adj x b) (π : Order B) :
    G.crossingCount (swapOrder π a b) = G.crossingCount π := by
  have hswap_nb : ∀ u : B, ∀ x : A, G.adj x (Equiv.swap a b u) ↔ G.adj x u := by
    intro u x
    by_cases hua : u = a
    · subst hua; simp [htwin]
    · by_cases hub : u = b
      · subst hub; simp [htwin]
      · simp [Equiv.swap_apply_of_ne_of_ne hua hub]
  rw [crossingCount_eq_sum, crossingCount_eq_sum]
  calc
    (∑ u : B, ∑ v : B, if swapOrder π a b u < swapOrder π a b v then G.crossingNum u v else 0)
      = ∑ u : B, ∑ v : B,
          if π (Equiv.swap a b u) < π (Equiv.swap a b v) then
            G.crossingNum (Equiv.swap a b u) (Equiv.swap a b v)
          else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [swapOrder_apply, swapOrder_apply]
          have hc : G.crossingNum (Equiv.swap a b u) (Equiv.swap a b v) = G.crossingNum u v := by
            rw [G.crossingNum_eq_of_neighbors_eq_left (hswap_nb u),
              G.crossingNum_eq_of_neighbors_eq_right u (hswap_nb v)]
          rw [hc]
    _ = ∑ u : B, ∑ v : B, if π u < π v then G.crossingNum u v else 0 := by
          have hinner : ∀ u : B,
              (∑ v : B,
                if π u < π (Equiv.swap a b v) then G.crossingNum u (Equiv.swap a b v) else 0) =
                ∑ v : B, if π u < π v then G.crossingNum u v else 0 := fun u =>
            Equiv.sum_comp (Equiv.swap a b)
              (fun v => if π u < π v then G.crossingNum u v else 0)
          calc
            (∑ u : B, ∑ v : B,
                if π (Equiv.swap a b u) < π (Equiv.swap a b v) then
                  G.crossingNum (Equiv.swap a b u) (Equiv.swap a b v)
                else 0)
              = ∑ u : B, ∑ v : B,
                  if π (Equiv.swap a b u) < π v then
                    G.crossingNum (Equiv.swap a b u) v
                  else 0 :=
                Finset.sum_congr rfl fun u _ => hinner (Equiv.swap a b u)
            _ = ∑ u : B, ∑ v : B, if π u < π v then G.crossingNum u v else 0 :=
                Equiv.sum_comp (Equiv.swap a b)
                  (fun u => ∑ v : B, if π u < π v then G.crossingNum u v else 0)

/-- **Consistent Simultaneous `RR2` Soundness (`main.tex:466, 479`)**: for any tie-breaking linear
ordering `tie : Order B`, there exists an optimal OCM ordering `π` that respects `tie` within
every twin class (`N(a) = N(b)`). -/
theorem exists_isOptimalOrder_respecting_rr2 (G : OCMInstance A B) [DecidableRel G.adj]
    (tie : Order B) :
    ∃ π : Order B, G.IsOptimalOrder π ∧
      ∀ a b : B, (∀ x : A, G.adj x a ↔ G.adj x b) → tie a < tie b → π a < π b := by
  classical
  let invSet (π : Order B) : Finset (B × B) :=
    Finset.univ.filter fun p : B × B =>
      (∀ x : A, G.adj x p.1 ↔ G.adj x p.2) ∧ tie p.1 < tie p.2 ∧ π p.2 < π p.1
  have hstep : ∀ k : ℕ, ∀ π : Order B,
      G.IsOptimalOrder π → (invSet π).card = k →
      ∃ σ : Order B, G.IsOptimalOrder σ ∧ (invSet σ).card = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro π hopt hcard
      by_cases hk : k = 0
      · exact ⟨π, hopt, by omega⟩
      · have hne : (invSet π).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
          Finset.exists_min_image (invSet π) (fun p => (π p.1).val - (π p.2).val) hne
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab_mem
        rcases hab_mem with ⟨htwin, htie, hba⟩
        have hne_ab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hba
        have hno_mid : ∀ c : B, (∀ x : A, G.adj x c ↔ G.adj x a) → ¬ (π b < π c ∧ π c < π a) := by
          intro c hc ⟨hbc, hca⟩
          by_cases hcb : tie c < tie b
          · have hmem : (c, b) ∈ invSet π := by
              simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun x => (hc x).trans (htwin x), hcb, hbc⟩
            have hle := hab_min (c, b) hmem
            dsimp only at hle
            omega
          · have hac_tie : tie a < tie c := lt_of_lt_of_le htie (not_lt.mp hcb)
            have hmem : (a, c) ∈ invSet π := by
              simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun x => (hc x).symm, hac_tie, hca⟩
            have hle := hab_min (a, c) hmem
            dsimp only at hle
            omega
        let π' := swapOrder π a b
        have hopt' : G.IsOptimalOrder π' := by
          rw [isOptimalOrder_iff]
          intro σ
          rw [G.crossingCount_swapOrder_of_twins htwin π]
          exact (isOptimalOrder_iff _ _).mp hopt σ
        have hsub : invSet π' ⊂ invSet π := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun ⟨u, v⟩ huv => ?_, fun heq => ?_⟩
          · simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
            rcases huv with ⟨huv_tw, huv_tie, hvu'⟩
            refine ⟨huv_tw, huv_tie, ?_⟩
            by_cases hu_ab : u = a ∨ u = b
            · by_cases hv_ab : v = a ∨ v = b
              · rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
                · exact absurd huv_tie (lt_irrefl _)
                · exfalso
                  simp only [π', swapOrder_apply_left, swapOrder_apply_right] at hvu'
                  exact lt_asymm hba hvu'
                · exfalso
                  exact lt_asymm htie huv_tie
                · exact absurd huv_tie (lt_irrefl _)
              · push Not at hv_ab
                have hv_tw : ∀ x, G.adj x v ↔ G.adj x a := by
                  rcases hu_ab with rfl | rfl
                  · exact fun x => (huv_tw x).symm
                  · exact fun x => (huv_tw x).symm.trans (htwin x).symm
                have hnot_mid := hno_mid v hv_tw
                have hπ'v : π' v = π v := swapOrder_apply_of_ne π hv_ab.1 hv_ab.2
                rw [hπ'v] at hvu'
                rcases hu_ab with rfl | rfl
                · rw [swapOrder_apply_left] at hvu'
                  exact lt_trans hvu' hba
                · rw [swapOrder_apply_right] at hvu'
                  by_contra hnot
                  have hle : π u ≤ π v := not_lt.mp hnot
                  have hlt_bv : π u < π v :=
                    lt_of_le_of_ne hle (fun h => hv_ab.2 (π.injective h.symm))
                  exact hnot_mid ⟨hlt_bv, hvu'⟩
            · push Not at hu_ab
              by_cases hv_ab : v = a ∨ v = b
              · have hu_tw : ∀ x, G.adj x u ↔ G.adj x a := by
                  rcases hv_ab with rfl | rfl
                  · exact huv_tw
                  · exact fun x => (huv_tw x).trans (htwin x).symm
                have hnot_mid := hno_mid u hu_tw
                have hπ'u : π' u = π u := swapOrder_apply_of_ne π hu_ab.1 hu_ab.2
                rw [hπ'u] at hvu'
                rcases hv_ab with rfl | rfl
                · rw [swapOrder_apply_left] at hvu'
                  by_contra hnot
                  have hle : π u ≤ π v := not_lt.mp hnot
                  have hlt_ua : π u < π v :=
                    lt_of_le_of_ne hle (fun h => hu_ab.1 (π.injective h))
                  exact hnot_mid ⟨hvu', hlt_ua⟩
                · rw [swapOrder_apply_right] at hvu'
                  exact lt_trans hba hvu'
              · push Not at hv_ab
                rwa [swapOrder_apply_of_ne π hu_ab.1 hu_ab.2,
                  swapOrder_apply_of_ne π hv_ab.1 hv_ab.2] at hvu'
          · have hab_in : (a, b) ∈ invSet π := by
              simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨htwin, htie, hba⟩
            rw [← heq] at hab_in
            simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, π',
              swapOrder_apply_left, swapOrder_apply_right] at hab_in
            exact lt_asymm hba hab_in.2.2
        have hlt_card : (invSet π').card < k := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        exact ih (invSet π').card hlt_card π' hopt' rfl
  obtain ⟨π₀, hopt₀⟩ := G.exists_isOptimalOrder
  obtain ⟨σ, hopt, hzero⟩ := hstep (invSet π₀).card π₀ hopt₀ rfl
  refine ⟨σ, hopt, fun a b htwin htie => ?_⟩
  have hempty : invSet σ = ∅ := Finset.card_eq_zero.mp hzero
  have hnot_in : (a, b) ∉ invSet σ := by rw [hempty]; simp
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_in
  have hle : σ a ≤ σ b := not_lt.mp fun hgt => hnot_in ⟨htwin, htie, hgt⟩
  exact lt_of_le_of_ne hle (fun h => ne_of_lt htie (congrArg tie (σ.injective h)))

/-! ### Part 4: Original and Modified Rule `RRlarge` -/

/-- **Original Rule `RRlarge` (`main.tex:467`)**: if $c_{ba} > U$ for a valid upper bound
$U \ge \mathrm{OPT}$, then every optimal ordering places `a` before `b`. -/
theorem rrLarge_original_of_isOptimalOrder (G : OCMInstance A B) [DecidableRel G.adj]
    {U : ℕ} (hU : G.optCrossings ≤ U) {a b : B} (hne : a ≠ b) (hbig : U < G.crossingNum b a)
    {π : Order B} (hopt : G.IsOptimalOrder π) :
    π a < π b := by
  by_contra hnot
  have hba : π b < π a := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hne (π.injective h).symm)
  have hge : G.crossingNum b a ≤ G.crossingCount π := by
    rw [crossingCount_eq_sum]
    calc G.crossingNum b a
        = if π b < π a then G.crossingNum b a else 0 := by simp [hba]
      _ ≤ ∑ v : B, if π b < π v then G.crossingNum b v else 0 :=
          Finset.single_le_sum
            (f := fun v : B => if π b < π v then G.crossingNum b v else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      _ ≤ ∑ u : B, ∑ v : B, if π u < π v then G.crossingNum u v else 0 :=
          Finset.single_le_sum
            (f := fun u : B => ∑ v : B, if π u < π v then G.crossingNum u v else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have heq : G.crossingCount π = G.optCrossings := (G.isOptimalOrder_iff_eq_optCrossings π).mp hopt
  omega

/-- Auxiliary lemma (`main.tex:475`): if $L \le U$ and $c_{ba} + L - c_{ab} > U$, then
necessarily $c_{ab} < c_{ba}$. -/
theorem crossingNum_lt_of_modifiedRRLarge [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {U : ℕ} (hLU : G.trivialLowerBound ≤ U) {a b : B}
    (hmod : U < G.crossingNum b a + G.trivialLowerBound - G.crossingNum a b) :
    G.crossingNum a b < G.crossingNum b a := by
  omega

/-- **Modified Rule `RRlarge` (`main.tex:471-476`)**: if $U \ge \mathrm{OPT}$ and
$c_{ba} + L - c_{ab} > U$, then **every** optimal OCM ordering places `a` strictly before `b`. -/
theorem modifiedRRLarge_of_isOptimalOrder [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {U : ℕ} (hU : G.optCrossings ≤ U) {a b : B} (hne : a ≠ b)
    (hmod : U < G.crossingNum b a + G.trivialLowerBound - G.crossingNum a b)
    {π : Order B} (hopt : G.IsOptimalOrder π) :
    π a < π b := by
  have hLU : G.trivialLowerBound ≤ U := le_trans G.trivialLowerBound_le_optCrossings hU
  have hlt : G.crossingNum a b < G.crossingNum b a := G.crossingNum_lt_of_modifiedRRLarge hLU hmod
  by_contra hnot
  have hba : π b < π a := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hne (π.injective h).symm)
  have hcr : G.crossingCount π =
      G.trivialLowerBound + fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) :=
    G.crossingCount_eq_trivialLowerBound_add_fasWeight π
  have hmem : (a, b) ∈ reversedArcs G.penaltyGraph π :=
    (mem_reversedArcs G.penaltyGraph π).mpr ⟨(G.penaltyGraph_adj a b).mpr hlt, hba⟩
  have hw : G.crossingNum b a - G.crossingNum a b ≤
      fasWeight G.penaltyWeightedDigraph (reversedArcs G.penaltyGraph π) := by
    rw [fasWeight_eq_sum]
    simpa only [penaltyWeightedDigraph_weight] using
      Finset.single_le_sum
        (f := fun e : B × B => G.penaltyWeightedDigraph.weight e.1 e.2)
        (fun _ _ => Nat.zero_le _) hmem
  have heq : G.crossingCount π = G.optCrossings := (G.isOptimalOrder_iff_eq_optCrossings π).mp hopt
  omega

/-- **Dominance of Modified `RRlarge` (`main.tex:471`)**: whenever $L \le U$, every pair committed
by original `RRlarge` ($c_{ba} > U$) is also committed by modified `RRlarge`
($c_{ba} + L - c_{ab} > U$). -/
theorem modifiedRRLarge_of_rrLarge_original [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] {U : ℕ} (hLU : G.trivialLowerBound ≤ U) {a b : B} (hne : a ≠ b)
    (hbig : U < G.crossingNum b a) :
    U < G.crossingNum b a + G.trivialLowerBound - G.crossingNum a b := by
  obtain ⟨π⟩ := nonempty_order B
  have hmin_le : min (G.crossingNum a b) (G.crossingNum b a) ≤ G.trivialLowerBound := by
    rw [G.trivialLowerBound_eq_sum_lt π]
    rcases lt_or_gt_of_ne (fun h => hne (π.injective h)) with hab | hba
    · calc min (G.crossingNum a b) (G.crossingNum b a)
          = if π a < π b then min (G.crossingNum a b) (G.crossingNum b a) else 0 := by simp [hab]
        _ ≤ ∑ v : B, if π a < π v then min (G.crossingNum a v) (G.crossingNum v a) else 0 :=
            Finset.single_le_sum
              (f := fun v : B =>
                if π a < π v then min (G.crossingNum a v) (G.crossingNum v a) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        _ ≤ ∑ u : B, ∑ v : B,
              if π u < π v then min (G.crossingNum u v) (G.crossingNum v u) else 0 :=
            Finset.single_le_sum
              (f := fun u : B => ∑ v : B,
                if π u < π v then min (G.crossingNum u v) (G.crossingNum v u) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    · calc min (G.crossingNum a b) (G.crossingNum b a)
          = if π b < π a then min (G.crossingNum b a) (G.crossingNum a b) else 0 := by
              simp [hba, min_comm]
        _ ≤ ∑ v : B, if π b < π v then min (G.crossingNum b v) (G.crossingNum v b) else 0 :=
            Finset.single_le_sum
              (f := fun v : B =>
                if π b < π v then min (G.crossingNum b v) (G.crossingNum v b) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        _ ≤ ∑ u : B, ∑ v : B,
              if π u < π v then min (G.crossingNum u v) (G.crossingNum v u) else 0 :=
            Finset.single_le_sum
              (f := fun u : B => ∑ v : B,
                if π u < π v then min (G.crossingNum u v) (G.crossingNum v u) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  omega

/-! ### Part 5: Exhaustive Combined Reduction (`RR1` + `RR2` + Modified `RRlarge` + Transitivity) -/

/-- Combined reduction relation merging strict `RR1`, consistent `RR2` tie-breaking, and modified
`RRlarge` (`main.tex:479`). -/
def combinedReductionRel [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    (U : ℕ) (tie : Order B) (a b : B) : Prop :=
  G.RR1Strict a b ∨
    ((∀ x : A, G.adj x a ↔ G.adj x b) ∧ tie a < tie b) ∨
    (a ≠ b ∧ U < G.crossingNum b a + G.trivialLowerBound - G.crossingNum a b)

theorem combinedReductionRel_of_rr1Strict [DecidableEq B] (G : OCMInstance A B)
    [DecidableRel G.adj] (U : ℕ) (tie : Order B) {a b : B} (h : G.RR1Strict a b) :
    G.combinedReductionRel U tie a b :=
  Or.inl h

/-- **Combined Exhaustive Reduction Soundness (`main.tex:479`)**: whenever $U \ge \mathrm{OPT}$,
the transitive closure of the combined `RR1` + `RR2` + modified `RRlarge` reduction relation is a
strict partial order (acyclic), and there exists an optimal OCM ordering extending it. -/
theorem combinedReduction_sound [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    {U : ℕ} (hU : G.optCrossings ≤ U) (tie : Order B) :
    Relation.Acyclic (G.combinedReductionRel U tie) ∧
      ∃ π : Order B, G.IsOptimalOrder π ∧
        ∀ a b : B, Relation.TransGen (G.combinedReductionRel U tie) a b → π a < π b := by
  obtain ⟨π, hopt, hrr2⟩ := G.exists_isOptimalOrder_respecting_rr2 tie
  have hstep : ∀ a b : B, G.combinedReductionRel U tie a b → π a < π b := by
    intro a b h
    rcases h with h1 | h2 | h3
    · exact G.rr1_strict_of_isOptimalOrder h1.1 h1.2 hopt
    · exact hrr2 a b h2.1 h2.2
    · exact G.modifiedRRLarge_of_isOptimalOrder hU h3.1 h3.2 hopt
  have htrans : ∀ a b : B, Relation.TransGen (G.combinedReductionRel U tie) a b → π a < π b := by
    intro a b h
    induction h with
    | single hab => exact hstep _ _ hab
    | tail _ hbc ih => exact lt_trans ih (hstep _ _ hbc)
  exact ⟨⟨fun v hv => lt_irrefl _ (htrans v v hv)⟩, π, hopt, htrans⟩

end OCMInstance

/-! ### Part 6: Rule `RRLO1` (Removing and Reinserting Fully-Determined Vertices) -/

section RRLO1

variable {A B : Type*} [Fintype A] [LinearOrder A] [Fintype B]

/-- A vertex `v` has its position fully determined by a strict partial order `p` when `v` is
comparable under `p` with every other vertex (`main.tex:468`). -/
def IsDeterminedBy (p : B → B → Prop) (v : B) : Prop :=
  ∀ w : B, w ≠ v → p v w ∨ p w v

omit [Fintype B] in
theorem isDeterminedBy_iff (p : B → B → Prop) (v : B) :
    IsDeterminedBy p v ↔ ∀ w : B, w ≠ v → p v w ∨ p w v := by
  rfl

/-- An ordering `π : Order B` extends a relation `p`. -/
def OrderExtends (p : B → B → Prop) (π : Order B) : Prop :=
  ∀ u v : B, p u v → π u < π v

/-- **Unique Position Under `RRLO1` (`main.tex:468`)**: if `v` is comparable to every other vertex
in an irreflexive relation `p`, then every linear extension `π` of `p` places `v` at the exact
position $|\{w \in B \mid p(w, v)\}|$. -/
theorem position_eq_of_isDeterminedBy {p : B → B → Prop} [DecidableRel p]
    {v : B} (hdet : IsDeterminedBy p v)
    {π : Order B} (hext : OrderExtends p π) :
    (π v).val = (Finset.univ.filter fun w : B => p w v).card := by
  classical
  have hset : (Finset.univ.filter fun w : B => p w v) =
      Finset.univ.filter fun w : B => π w < π v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact hext w v
    · intro hlt
      have hne : w ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
      rcases hdet w hne with hvw | hwv
      · exact absurd (lt_trans hlt (hext v w hvw)) (lt_irrefl _)
      · exact hwv
  rw [hset]
  have hbij : (Finset.univ.filter fun w : B => π w < π v).card =
      (Finset.univ.filter fun i : Fin (Fintype.card B) => i < π v).card := by
    refine Finset.card_bij (fun w _ => π w) ?_ ?_ ?_
    · intro w hw
      simpa using hw
    · intro w₁ _ w₂ _ h
      exact π.injective h
    · intro i hi
      refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
      simpa using hi
  rw [hbij]
  have hfin : (Finset.univ.filter fun i : Fin (Fintype.card B) => i < π v).card = (π v).val := by
    have hbij2 : (Finset.univ.filter fun i : Fin (Fintype.card B) => i < π v).card =
        (Finset.range (π v).val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro m hm
        have hmlt : m < (π v).val := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_trans hmlt (π v).isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmlt
    rw [hbij2, Finset.card_range]
  exact hfin.symm

/-- **Crossing Invariance Under `RRLO1` (`main.tex:468`)**: for any linear extension `π` of an
irreflexive relation `p` in which `v` is comparable to every other vertex, the crossings involving
`v` depend only on `p` (not on `π`), so `G.crossingCount π` decomposes as the crossings on
`B \ {v}` plus a `π`-independent constant. -/
theorem OCMInstance.crossingCount_eq_remove_determined [DecidableEq B]
    (G : OCMInstance A B) [DecidableRel G.adj] {p : B → B → Prop} [DecidableRel p]
    (hirr : ∀ x : B, ¬ p x x) {v : B} (hdet : IsDeterminedBy p v)
    {π : Order B} (hext : OrderExtends p π) :
    G.crossingCount π =
      (G.induceFree {b : B | b ≠ v}).crossingCount (restrictOrder π {b : B | b ≠ v}) +
        (∑ w ∈ Finset.univ.filter (fun w : B => p w v), G.crossingNum w v) +
        (∑ w ∈ Finset.univ.filter (fun w : B => p v w), G.crossingNum v w) := by
  have hbefore : ∀ w : B, π w < π v ↔ p w v := by
    intro w
    constructor
    · intro hlt
      have hne : w ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
      rcases hdet w hne with hvw | hwv
      · exact absurd (lt_trans hlt (hext v w hvw)) (lt_irrefl _)
      · exact hwv
    · exact hext w v
  have hafter : ∀ w : B, π v < π w ↔ p v w := by
    intro w
    constructor
    · intro hlt
      have hne : w ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
      rcases hdet w hne with hvw | hwv
      · exact hvw
      · exact absurd (lt_trans hlt (hext w v hwv)) (lt_irrefl _)
    · exact hext v w
  have hsub : ∀ f : B → ℕ,
      (∑ u : {b : B | b ≠ v}, f u.1) =
        ∑ u ∈ Finset.univ.filter (fun b : B => b ≠ v), f u := fun f =>
    (Finset.sum_subtype (Finset.univ.filter fun b : B => b ≠ v)
      (p := fun b : B => b ∈ {b : B | b ≠ v}) (by intro x; simp) f).symm
  rw [crossingCount_eq_sum, crossingCount_eq_sum]
  simp_rw [restrictOrder_lt_iff, crossingNum_induceFree]
  rw [hsub (fun u => ∑ w : {b : B | b ≠ v}, if π u < π w.1 then G.crossingNum u w.1 else 0)]
  have hinner :
      (∑ u ∈ Finset.univ.filter (fun b : B => b ≠ v),
          ∑ w : {b : B | b ≠ v}, if π u < π w.1 then G.crossingNum u w.1 else 0) =
        ∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v,
          if π u < π w then G.crossingNum u w else 0 := by
    have herase : Finset.univ.filter (fun b : B => b ≠ v) = Finset.univ.erase v := by
      ext x; simp
    rw [herase]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hsub (fun w => if π u < π w then G.crossingNum u w else 0), herase]
  rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hrow_v :
      (∑ w : B, if π v < π w then G.crossingNum v w else 0) =
        ∑ w ∈ Finset.univ.filter (fun w : B => p v w), G.crossingNum v w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => if_congr (hafter w) rfl rfl
  have hrest :
      (∑ u ∈ Finset.univ.erase v, ∑ w : B, if π u < π w then G.crossingNum u w else 0) =
        (∑ u ∈ Finset.univ.erase v, ∑ w ∈ Finset.univ.erase v,
            if π u < π w then G.crossingNum u w else 0) +
          ∑ w ∈ Finset.univ.filter (fun w : B => p w v), G.crossingNum w v := by
    have hsplit : ∀ u ∈ Finset.univ.erase v,
        (∑ w : B, if π u < π w then G.crossingNum u w else 0) =
          (∑ w ∈ Finset.univ.erase v, if π u < π w then G.crossingNum u w else 0) +
            (if π u < π v then G.crossingNum u v else 0) := fun u _ => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_comm]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_filter]
    have hv_zero : (if p v v then G.crossingNum v v else 0) = 0 := by simp [hirr v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv_zero, zero_add]
    refine Finset.sum_congr rfl fun u _ => if_congr (hbefore u) rfl rfl
  rw [hrow_v, hrest]
  omega

private theorem reinsertDeterminedKey_injective [DecidableEq B] (p : B → B → Prop)
    [DecidableRel p] (v : B) (π' : Order {b : B | b ≠ v}) :
    Function.Injective (fun x : B =>
      toLex (if x = v then (1 : ℕ) else if p x v then 0 else 2,
        if hx : x = v then (0 : ℕ) else (π' ⟨x, hx⟩).val)) := by
  intro x y hxy
  have h1 : (if x = v then (1 : ℕ) else if p x v then 0 else 2) =
      (if y = v then (1 : ℕ) else if p y v then 0 else 2) :=
    congrArg (fun q => (ofLex q).1) hxy
  have h2 : (if hx : x = v then (0 : ℕ) else (π' ⟨x, hx⟩).val) =
      (if hy : y = v then (0 : ℕ) else (π' ⟨y, hy⟩).val) :=
    congrArg (fun q => (ofLex q).2) hxy
  by_cases hx : x = v
  · by_cases hy : y = v
    · exact hx.trans hy.symm
    · simp only [hx, hy, ↓reduceIte] at h1
      split_ifs at h1; omega
  · by_cases hy : y = v
    · simp only [hx, hy, ↓reduceIte] at h1
      split_ifs at h1; omega
    · simp only [hx, hy, ↓reduceDIte] at h2
      have hfin : π' ⟨x, hx⟩ = π' ⟨y, hy⟩ := Fin.ext h2
      exact congrArg Subtype.val (π'.injective hfin)

/-- Reinsertion of a fully-determined vertex `v` into an ordering `π'` of `B \ {v}` at its
uniquely determined cut between `{w | p w v}` and `{w | p v w}` (`main.tex:468`). -/
noncomputable def reinsertDetermined [DecidableEq B] (p : B → B → Prop) [DecidableRel p]
    (v : B) (π' : Order {b : B | b ≠ v}) : Order B :=
  orderOfInjective
    (fun x : B =>
      toLex (if x = v then (1 : ℕ) else if p x v then 0 else 2,
        if hx : x = v then (0 : ℕ) else (π' ⟨x, hx⟩).val))
    (reinsertDeterminedKey_injective p v π')

/-- **Soundness of Rule `RRLO1` (`main.tex:468, 479`)**: if `p` is an irreflexive transitive
partial order extended by some optimal ordering of `G`, `v` is comparable to every other vertex
in `p`, and `π'` minimizes crossings among orderings of `G \ {v}` extending `p`, then reinserting
`v` via `reinsertDetermined` yields a globally optimal OCM ordering of `G` extending `p`. -/
theorem OCMInstance.rrlo1_sound [DecidableEq B] (G : OCMInstance A B) [DecidableRel G.adj]
    {p : B → B → Prop} [DecidableRel p]
    (hirr : ∀ x : B, ¬ p x x) (htrans : ∀ x y z : B, p x y → p y z → p x z)
    {v : B} (hdet : IsDeterminedBy p v)
    (hopt_ext : ∃ σ : Order B, G.IsOptimalOrder σ ∧ OrderExtends p σ)
    {π' : Order {b : B | b ≠ v}}
    (hπ'_ext : ∀ x y : {b : B | b ≠ v}, p x.1 y.1 → π' x < π' y)
    (hπ'_opt : ∀ τ : Order {b : B | b ≠ v},
      (∀ x y : {b : B | b ≠ v}, p x.1 y.1 → τ x < τ y) →
      (G.induceFree {b : B | b ≠ v}).crossingCount π' ≤
        (G.induceFree {b : B | b ≠ v}).crossingCount τ) :
    OrderExtends p (reinsertDetermined p v π') ∧
      G.IsOptimalOrder (reinsertDetermined p v π') := by
  have hext : OrderExtends p (reinsertDetermined p v π') := by
    intro x y hxy
    rw [reinsertDetermined, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
    by_cases hx : x = v
    · subst hx
      have hy : y ≠ x := fun h => by subst h; exact hirr y hxy
      have hnot : ¬ p y x := fun hyx => hirr x (htrans x y x hxy hyx)
      simp [hy, hnot]
    · by_cases hy : y = v
      · subst hy
        simp [hx, hxy]
      · by_cases hxv : p x v
        · by_cases hyv : p y v
          · right
            simp only [hx, hy, hxv, hyv, ↓reduceDIte, ↓reduceIte, true_and]
            exact hπ'_ext ⟨x, hx⟩ ⟨y, hy⟩ hxy
          · left
            simp [hx, hy, hxv, hyv]
        · have hvy : ¬ p y v := fun hyv => hxv (htrans x y v hxy hyv)
          right
          simp only [hx, hy, hxv, hvy, ↓reduceDIte, ↓reduceIte, true_and]
          exact hπ'_ext ⟨x, hx⟩ ⟨y, hy⟩ hxy
  refine ⟨hext, ?_⟩
  obtain ⟨σ, hσ_opt, hσ_ext⟩ := hopt_ext
  have hrestrict_eq : ∀ x y : {b : B | b ≠ v},
      restrictOrder (reinsertDetermined p v π') {b : B | b ≠ v} x <
        restrictOrder (reinsertDetermined p v π') {b : B | b ≠ v} y ↔ π' x < π' y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x ≠ v := hx
    have hy' : y ≠ v := hy
    rw [restrictOrder_lt_iff, reinsertDetermined, orderOfInjective_lt_iff, Prod.Lex.toLex_lt_toLex]
    simp only [hx', hy', ↓reduceDIte, ↓reduceIte]
    by_cases hxv : p x v
    · by_cases hyv : p y v
      · simp [hxv, hyv]
      · have hvy : p v y := (hdet y hy').resolve_right hyv
        have hxy : p x y := htrans x v y hxv hvy
        have hlt' : π' ⟨x, hx⟩ < π' ⟨y, hy⟩ := hπ'_ext ⟨x, hx⟩ ⟨y, hy⟩ hxy
        simp [hxv, hyv, hlt']
    · by_cases hyv : p y v
      · have hvx : p v x := (hdet x hx').resolve_right hxv
        have hyx : p y x := htrans y v x hyv hvx
        have hgt' : π' ⟨y, hy⟩ < π' ⟨x, hx⟩ := hπ'_ext ⟨y, hy⟩ ⟨x, hx⟩ hyx
        simp [hxv, hyv, not_lt_of_gt hgt']
      · simp [hxv, hyv]
  have hcr_sub : (G.induceFree {b : B | b ≠ v}).crossingCount
      (restrictOrder (reinsertDetermined p v π') {b : B | b ≠ v}) =
      (G.induceFree {b : B | b ≠ v}).crossingCount π' := by
    simp only [OCMInstance.crossingCount_eq_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact if_congr (hrestrict_eq x y) rfl rfl
  rw [OCMInstance.isOptimalOrder_iff]
  intro τ
  have hle_σ : G.crossingCount (reinsertDetermined p v π') ≤ G.crossingCount σ := by
    rw [G.crossingCount_eq_remove_determined hirr hdet hext,
      G.crossingCount_eq_remove_determined hirr hdet hσ_ext, hcr_sub]
    have hσ_sub : (G.induceFree {b : B | b ≠ v}).crossingCount π' ≤
        (G.induceFree {b : B | b ≠ v}).crossingCount (restrictOrder σ {b : B | b ≠ v}) :=
      hπ'_opt (restrictOrder σ {b : B | b ≠ v}) fun x y hxy => by
        rw [restrictOrder_lt_iff]
        exact hσ_ext x.1 y.1 hxy
    omega
  exact le_trans hle_σ ((OCMInstance.isOptimalOrder_iff _ _).mp hσ_opt τ)

end RRLO1

/-! ### Part 7: Formalization Note Counterexamples for Unconstrained `RR1` & Strict `RRlarge` -/

/-- Two degree-1 twin vertices `0, 1 : Fin 2` sharing fixed neighbor `0 : Fin 1`. -/
def rr1CycleCounterexample : OCMInstance (Fin 1) (Fin 2) where
  adj _ _ := True

instance instDecidableRelRR1CycleCounterexample :
    DecidableRel rr1CycleCounterexample.adj :=
  fun _ _ => isTrue (by unfold rr1CycleCounterexample; trivial)

/-- **Formalization Note Counterexample 1 (`main.tex:465, 479`)**: if Rule `RR1` commits `a`
before `b` for every distinct pair `a ≠ b` with $c_{ab} = 0$ without requiring $c_{ba} > 0$, then
on `rr1CycleCounterexample` both `c_{0,1} = 0` and `c_{1,0} = 0`, creating a 2-cycle `(0, 1)` and
`(1, 0)` that violates antisymmetry/acyclicity of the partial order `p`. -/
theorem counterexample_rr1_without_pos_not_asymmetric :
    (0 : Fin 2) ≠ 1 ∧
      rr1CycleCounterexample.crossingNum 0 1 = 0 ∧
      rr1CycleCounterexample.crossingNum 1 0 = 0 ∧
      ¬ Relation.Acyclic
        (fun a b : Fin 2 => a ≠ b ∧ rr1CycleCounterexample.crossingNum a b = 0) := by
  have hc01 : rr1CycleCounterexample.crossingNum 0 1 = 0 := by
    rw [OCMInstance.crossingNum_eq_card]; decide
  have hc10 : rr1CycleCounterexample.crossingNum 1 0 = 0 := by
    rw [OCMInstance.crossingNum_eq_card]; decide
  refine ⟨by decide, hc01, hc10, fun hacyc => ?_⟩
  have h01 : (0 : Fin 2) ≠ 1 ∧ rr1CycleCounterexample.crossingNum 0 1 = 0 := ⟨by decide, hc01⟩
  have h10 : (1 : Fin 2) ≠ 0 ∧ rr1CycleCounterexample.crossingNum 1 0 = 0 := ⟨by decide, hc10⟩
  have hcyc : Relation.TransGen
      (fun a b : Fin 2 => a ≠ b ∧ rr1CycleCounterexample.crossingNum a b = 0) 0 0 :=
    Relation.TransGen.tail (Relation.TransGen.single h01) h10
  exact hacyc.irrefl 0 hcyc

/-- Instance on `A = Fin 2`, `B = Fin 3` with $N(0) = \{0\}$, $N(1) = \{0, 1\}$, and isolated
vertex $N(2) = \emptyset$. -/
def rr1IsolatedCounterexample : OCMInstance (Fin 2) (Fin 3) where
  adj a b := (b = 0 ∧ a = 0) ∨ b = 1

instance instDecidableRelRR1IsolatedCounterexample :
    DecidableRel rr1IsolatedCounterexample.adj :=
  fun a b => inferInstanceAs (Decidable ((b = 0 ∧ a = 0) ∨ b = 1))

/-- **Formalization Note Counterexample 2 (`main.tex:465`)**: even with asymmetric tie-breaking on
$c_{ab} = c_{ba} = 0$, an isolated vertex `2` has $c_{1,2} = c_{2,0} = 0$ while $c_{0,1} = 0 < 1 =
c_{1,0}$, so committing `0 ≺ 1`, `1 ≺ 2`, `2 ≺ 0` forms a directed 3-cycle. -/
theorem counterexample_rr1_isolated_three_cycle :
    rr1IsolatedCounterexample.crossingNum 0 1 = 0 ∧
      0 < rr1IsolatedCounterexample.crossingNum 1 0 ∧
      rr1IsolatedCounterexample.crossingNum 1 2 = 0 ∧
      rr1IsolatedCounterexample.crossingNum 2 0 = 0 ∧
      ¬ Relation.Acyclic
        (fun u v : Fin 3 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) := by
  have hc01 : rr1IsolatedCounterexample.crossingNum 0 1 = 0 := by
    rw [OCMInstance.crossingNum_eq_card]; decide
  have hc10 : rr1IsolatedCounterexample.crossingNum 1 0 = 1 := by
    rw [OCMInstance.crossingNum_eq_card]; decide
  have hc12 : rr1IsolatedCounterexample.crossingNum 1 2 = 0 := by
    rw [OCMInstance.crossingNum_eq_card]; decide
  have hc20 : rr1IsolatedCounterexample.crossingNum 2 0 = 0 := by
    rw [OCMInstance.crossingNum_eq_card]; decide
  refine ⟨hc01, by omega, hc12, hc20, fun hacyc => ?_⟩
  let r : Fin 3 → Fin 3 → Prop := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  have h00 : Relation.TransGen r 0 0 :=
    Relation.TransGen.tail
      (Relation.TransGen.tail (Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩))
        (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))
  exact hacyc.irrefl 0 h00

end Papers.arxiv_2411_17596

end
