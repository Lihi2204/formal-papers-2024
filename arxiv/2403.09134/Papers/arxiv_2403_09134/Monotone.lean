module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Ramamohan Paturi, Pavel
   Pudlák, Michael Saks, Navid Talebanfard, "Local Enumeration and Majority Lower Bounds",
   arXiv:2403.09134, https://arxiv.org/abs/2403.09134. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09134.Recurrence
public import Papers.arxiv_2403_09134.TreeSearch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone 3-CNF Transversal Trees and Exact `M'(w, d)` Analysis

This module formalizes Subsection 4.2 of `arXiv:2403.09134` (`sections/monotone.tex`):

## Main definitions

* `Papers.arxiv_2403_09134.MarkedTernaryTree`, `markedSurvivalVal`, `HasMinShootWeight`,
  `MPrime`: abstract edge-marked ternary trees and the exact supremum `M'(w, d)`.
* `Papers.arxiv_2403_09134.normalMarkedTree`: the extremal normal marked tree achieving
  `M'(w, d)`.
* `Papers.arxiv_2403_09134.singleMarkedValFrom`: recursive single-marking survival value
  `σ'(T; seen)` of a `(3, X)`-tree given ancestor labels `seen`.
* `Papers.arxiv_2403_09134.greedyDisjointWidth3`: greedy maximal pairwise disjoint collection of
  width-3 monotone clauses with distinct variables (`C_1, ..., C_m`).

## Main results

* `Papers.arxiv_2403_09134.MPrime_eq_mPrimeFormula`: Lemma `thm:Mwd` (`sections/monotone.tex`),
  proving `M'(w, d) = mPrimeFormula w d` for all `0 ≤ w ≤ 3d`.
* `Papers.arxiv_2403_09134.singleMarkedValFrom_le_FMin`: general upper bound
  `σ'(T; seen) ≤ FMin(w, d)` for any `(3, X)`-tree (including early leaves and degree `< 3`),
  reused for both monotone and bounded-positive-literal 3-CNFs.
* `Papers.arxiv_2403_09134.monotone_pess_ntran`, `monotone_pess_ntran_div3`: Lemma `pess-ntran`
  (`sections/monotone.tex:175-206`).
* `Papers.arxiv_2403_09134.monotone_theorem1`: Theorem 1 (`thm:main-result`) for monotone
  3-CNFs (`sections/monotone.tex:289-326`).
-/

public section

namespace Papers.arxiv_2403_09134

open Cslib.Logic.PL Finset

/-! ### Abstract edge-marked ternary trees and Lemma `thm:Mwd` -/

section MarkedTrees

/-- A full ternary tree of depth `d` whose edges carry Boolean marking flags (`true` = marked). -/
inductive MarkedTernaryTree : ℕ → Type where
  | leaf : MarkedTernaryTree 0
  | node {d : ℕ} (marks : Fin 3 → Bool) (children : Fin 3 → MarkedTernaryTree d) :
      MarkedTernaryTree (d + 1)

/-- Pessimistic `λ`-marking survival value `σ'(T')` of an abstract marked ternary tree
(`sections/monotone.tex:213-221`). -/
noncomputable def markedSurvivalVal : {d : ℕ} → MarkedTernaryTree d → ℝ
  | 0, .leaf => 1
  | _ + 1, .node marks ch =>
    ∑ i : Fin 3, (if marks i then lam else 1) * markedSurvivalVal (ch i)

theorem markedSurvivalVal_nonneg : ∀ {d : ℕ} (T : MarkedTernaryTree d),
    0 ≤ markedSurvivalVal T
  | 0, .leaf => by norm_num [markedSurvivalVal]
  | _ + 1, .node marks ch => by
    unfold markedSurvivalVal
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (markedSurvivalVal_nonneg (ch i))
    split_ifs <;> linarith [lam_pos]

/-- Every root-to-leaf shoot in `T` has total marked-edge weight at least `w`
(`sections/monotone.tex:222-223`). -/
def HasMinShootWeight : {d : ℕ} → ℕ → MarkedTernaryTree d → Prop
  | 0, w, .leaf => w = 0
  | _ + 1, w, .node marks ch =>
    ∀ i : Fin 3,
      HasMinShootWeight (w - (Finset.univ.filter fun j : Fin 3 ↦ marks j = true).card) (ch i)

theorem markedSurvivalVal_le_FMin : ∀ {d w : ℕ} {T : MarkedTernaryTree d},
    HasMinShootWeight w T → markedSurvivalVal T ≤ FMin (w : ℤ) (d : ℤ)
  | 0, w, .leaf, hw => by
    have hw0 : w = 0 := hw
    subst hw0
    simp [markedSurvivalVal, FMin_zero_zero]
  | d + 1, w, .node marks ch, hw => by
    unfold markedSurvivalVal
    let j : ℕ := (Finset.univ.filter fun i : Fin 3 ↦ marks i = true).card
    have hj_le : j ≤ 3 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin 3)) (fun i : Fin 3 ↦ marks i = true)
      simpa using this
    have hch_le : ∀ i : Fin 3, markedSurvivalVal (ch i) ≤ FMin ((w : ℤ) - j) (d : ℤ) := fun i ↦
      (markedSurvivalVal_le_FMin (hw i)).trans (FMin_antitone_w (by omega))
    have hsum_coeff : ∑ i : Fin 3, (if marks i = true then lam else (1 : ℝ)) =
        (3 - (j : ℝ)) + (j : ℝ) * lam := by
      have hcard : ∑ i : Fin 3, (if marks i = true then (1 : ℝ) else 0) = (j : ℝ) := by
        simp [j]
      have hcardc : ∑ i : Fin 3, (if marks i = true then (0 : ℝ) else 1) = 3 - (j : ℝ) := by
        have htot : ∑ i : Fin 3, ((if marks i = true then (1 : ℝ) else 0) +
            (if marks i = true then (0 : ℝ) else 1)) = 3 := by
          trans ∑ _i : Fin 3, (1 : ℝ)
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> norm_num
          · simp
        rw [Finset.sum_add_distrib, hcard] at htot
        linarith
      calc
        ∑ i : Fin 3, (if marks i = true then lam else (1 : ℝ))
          = ∑ i : Fin 3, ((if marks i = true then (0 : ℝ) else 1) +
              (if marks i = true then (1 : ℝ) else 0) * lam) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
        _ = (∑ i : Fin 3, if marks i = true then (0 : ℝ) else 1) +
            (∑ i : Fin 3, if marks i = true then (1 : ℝ) else 0) * lam := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (3 - (j : ℝ)) + (j : ℝ) * lam := by rw [hcardc, hcard]
    calc
      ∑ i : Fin 3, (if marks i then lam else 1) * markedSurvivalVal (ch i)
        ≤ ∑ i : Fin 3, (if marks i then lam else 1) * FMin ((w : ℤ) - j) (d : ℤ) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hch_le i) ?_
          split_ifs <;> linarith [lam_pos]
      _ = ((3 - (j : ℝ)) + (j : ℝ) * lam) * FMin ((w : ℤ) - j) (d : ℤ) := by
          rw [← Finset.sum_mul, hsum_coeff]
      _ ≤ FMin (w : ℤ) ((d + 1 : ℕ) : ℤ) := by
          have hstep := FMin_step_le (w : ℤ) ((d : ℤ) + 1) ⟨j, by omega⟩
          simpa [Nat.cast_succ] using hstep

/-- Extremal *normal* marked ternary tree of depth `d` and shoot weight `w ≤ 3d`
(`sections/monotone.tex:333-337`). -/
def normalMarkedTree : (w d : ℕ) → MarkedTernaryTree d
  | _, 0 => .leaf
  | w, d + 1 =>
    let k : ℕ :=
      if w ≤ d + 1 then (if w = 0 then 0 else 1)
      else if w ≤ 2 * (d + 1) then 2
      else 3
    .node (fun i : Fin 3 ↦ decide (i.val < k)) (fun _ ↦ normalMarkedTree (w - k) d)

private lemma card_filter_fin3_lt (k : ℕ) (hk : k ≤ 3) :
    (Finset.univ.filter fun j : Fin 3 ↦ decide (j.val < k) = true).card = k := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem hasMinShootWeight_normalMarkedTree : ∀ {w d : ℕ}, w ≤ 3 * d →
    HasMinShootWeight w (normalMarkedTree w d)
  | w, 0, hw => by
    unfold normalMarkedTree HasMinShootWeight
    omega
  | w, d + 1, hw => by
    unfold normalMarkedTree HasMinShootWeight
    intro i
    dsimp only
    by_cases h1 : w ≤ d + 1
    · by_cases hw0 : w = 0
      · subst hw0
        simp only [Nat.zero_le, ↓reduceIte, card_filter_fin3_lt 0 (by omega), Nat.sub_zero]
        exact hasMinShootWeight_normalMarkedTree (by omega)
      · simp only [h1, hw0, ↓reduceIte, card_filter_fin3_lt 1 (by omega)]
        exact hasMinShootWeight_normalMarkedTree (by omega)
    · by_cases h2 : w ≤ 2 * (d + 1)
      · simp only [h1, h2, ↓reduceIte, card_filter_fin3_lt 2 (by omega)]
        exact hasMinShootWeight_normalMarkedTree (by omega)
      · simp only [h1, h2, ↓reduceIte, card_filter_fin3_lt 3 (by omega)]
        exact hasMinShootWeight_normalMarkedTree (by omega)

private lemma sum_fin3_lt_lam (k : ℕ) (hk : k ≤ 3) :
    ∑ i : Fin 3, (if decide (i.val < k) = true then lam else (1 : ℝ)) =
      (3 - (k : ℝ)) + (k : ℝ) * lam := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp [Fin.sum_univ_three]; ring
  · simp [Fin.sum_univ_three]; ring
  · simp

private lemma mPrimeFormula_le {w d : ℕ} (h1 : w ≤ d) :
    mPrimeFormula w d = (2 + lam) ^ w * (3 : ℝ) ^ (d - w) := by
  rw [mPrimeFormula_eq_mPrimeReal (by omega), mPrimeReal_of_le (by exact_mod_cast h1),
    ← Nat.cast_sub h1, Real.rpow_natCast, Real.rpow_natCast]

private lemma mPrimeFormula_gt_le {w d : ℕ} (h1 : d < w) (h2 : w ≤ 2 * d) :
    mPrimeFormula w d = (1 + 2 * lam) ^ (w - d) * (2 + lam) ^ (2 * d - w) := by
  rw [mPrimeFormula_eq_mPrimeReal (by omega),
    mPrimeReal_of_gt_le (not_le.mpr (by exact_mod_cast h1)) (by exact_mod_cast h2),
    ← Nat.cast_sub (by omega : d ≤ w), ← show ((2 * d - w : ℕ) : ℝ) = 2 * (d : ℝ) - (w : ℝ) by
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat],
    Real.rpow_natCast, Real.rpow_natCast]

private lemma mPrimeFormula_gt {w d : ℕ} (h1 : 2 * d < w) (h2 : w ≤ 3 * d) :
    mPrimeFormula w d = (3 * lam) ^ (w - 2 * d) * (1 + 2 * lam) ^ (3 * d - w) := by
  rw [mPrimeFormula_eq_mPrimeReal h2,
    mPrimeReal_of_gt (not_le.mpr (by exact_mod_cast (by omega : d < w)))
      (not_le.mpr (by exact_mod_cast h1)),
    ← show ((w - 2 * d : ℕ) : ℝ) = (w : ℝ) - 2 * (d : ℝ) by
      rw [Nat.cast_sub (by omega : 2 * d ≤ w), Nat.cast_mul, Nat.cast_ofNat],
    ← show ((3 * d - w : ℕ) : ℝ) = 3 * (d : ℝ) - (w : ℝ) by
      rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat],
    Real.rpow_natCast, Real.rpow_natCast]

theorem markedSurvivalVal_normalMarkedTree : ∀ {w d : ℕ}, w ≤ 3 * d →
    markedSurvivalVal (normalMarkedTree w d) = mPrimeFormula w d
  | w, 0, hw => by
    have hw0 : w = 0 := by omega
    subst hw0
    rw [normalMarkedTree, markedSurvivalVal, mPrimeFormula_le (le_refl 0)]
    norm_num
  | w, d + 1, hw => by
    rw [normalMarkedTree, markedSurvivalVal]
    rw [← Finset.sum_mul]
    by_cases h1 : w ≤ d + 1
    · by_cases hw0 : w = 0
      · subst hw0
        simp only [Nat.zero_le, ↓reduceIte, sum_fin3_lt_lam 0 (by omega), Nat.cast_zero,
          sub_zero, zero_mul, add_zero, Nat.sub_zero]
        rw [markedSurvivalVal_normalMarkedTree (by omega), mPrimeFormula_le (Nat.zero_le _),
          mPrimeFormula_le (Nat.zero_le _)]
        simp [pow_succ, mul_comm]
      · simp only [h1, hw0, ↓reduceIte, sum_fin3_lt_lam 1 (by omega), Nat.cast_one, one_mul]
        rw [markedSurvivalVal_normalMarkedTree (by omega),
          mPrimeFormula_le (by omega : w - 1 ≤ d), mPrimeFormula_le h1]
        have he1 : d - (w - 1) = d + 1 - w := by omega
        have hpow : (2 + lam) ^ w = (2 + lam) ^ (w - 1) * (2 + lam) := by
          rw [← pow_succ, show w - 1 + 1 = w by omega]
        rw [he1, hpow]
        ring
    · by_cases h2 : w ≤ 2 * (d + 1)
      · simp only [h1, h2, ↓reduceIte, sum_fin3_lt_lam 2 (by omega), Nat.cast_ofNat]
        rw [markedSurvivalVal_normalMarkedTree (by omega), mPrimeFormula_gt_le (by omega) h2]
        by_cases heq : w - 2 ≤ d
        · have hw_eq : w = d + 2 := by omega
          subst hw_eq
          rw [mPrimeFormula_le heq]
          simp only [show d + 2 - 2 = d by omega, Nat.sub_self, pow_zero, mul_one,
            show d + 2 - (d + 1) = 1 by omega, pow_one,
            show 2 * (d + 1) - (d + 2) = d by omega]
          ring
        · rw [mPrimeFormula_gt_le (by omega) (by omega)]
          have e1 : w - (d + 1) = (w - 2 - d) + 1 := by omega
          have e2 : 2 * (d + 1) - w = 2 * d - (w - 2) := by omega
          rw [e1, e2, pow_succ]
          ring
      · simp only [h1, h2, ↓reduceIte, sum_fin3_lt_lam 3 (by omega), Nat.cast_ofNat]
        rw [markedSurvivalVal_normalMarkedTree (by omega), mPrimeFormula_gt (by omega) hw]
        by_cases heq : w - 3 ≤ 2 * d
        · have hw_eq : w = 2 * d + 3 := by omega
          subst hw_eq
          by_cases hd0 : d = 0
          · subst hd0
            rw [mPrimeFormula_le (le_refl 0)]
            norm_num
          · rw [mPrimeFormula_gt_le (by omega) heq]
            simp only [show 2 * d + 3 - 3 - d = d by omega,
              show 2 * d - (2 * d + 3 - 3) = 0 by omega, pow_zero, mul_one,
              show 2 * d + 3 - 2 * (d + 1) = 1 by omega, pow_one,
              show 3 * (d + 1) - (2 * d + 3) = d by omega]
            ring
        · rw [mPrimeFormula_gt (by omega) (by omega)]
          have e1 : w - 2 * (d + 1) = (w - 3 - 2 * d) + 1 := by omega
          have e2 : 3 * (d + 1) - w = 3 * d - (w - 3) := by omega
          rw [e1, e2, pow_succ]
          ring

/-- `M'(w, d)`: maximum pessimistic single-marking survival value `σ'(T')` over all depth-`d`
marked ternary trees whose root-to-leaf shoots have weight at least `w`
(`sections/monotone.tex:222-223`). -/
noncomputable def MPrime (w d : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ T : MarkedTernaryTree d, HasMinShootWeight w T ∧ markedSurvivalVal T = v }

/-- **Lemma `thm:Mwd` (`sections/monotone.tex:269-280`)**:
For all `0 ≤ w ≤ 3d`, `M'(w, d) = mPrimeFormula w d`. -/
theorem MPrime_eq_mPrimeFormula {w d : ℕ} (hw : w ≤ 3 * d) :
    MPrime w d = mPrimeFormula w d := by
  unfold MPrime
  have hne : { v : ℝ | ∃ T : MarkedTernaryTree d,
      HasMinShootWeight w T ∧ markedSurvivalVal T = v }.Nonempty :=
    ⟨mPrimeFormula w d, normalMarkedTree w d, hasMinShootWeight_normalMarkedTree hw,
      markedSurvivalVal_normalMarkedTree hw⟩
  have hbdd : BddAbove { v : ℝ | ∃ T : MarkedTernaryTree d,
      HasMinShootWeight w T ∧ markedSurvivalVal T = v } := by
    refine ⟨mPrimeFormula w d, ?_⟩
    rintro v ⟨T, hT, rfl⟩
    exact (markedSurvivalVal_le_FMin hT).trans_eq (FMin_eq_mPrimeFormula hw)
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro v ⟨T, hT, rfl⟩
    exact (markedSurvivalVal_le_FMin hT).trans_eq (FMin_eq_mPrimeFormula hw)
  · exact le_csSup hbdd ⟨normalMarkedTree w d, hasMinShootWeight_normalMarkedTree hw,
      markedSurvivalVal_normalMarkedTree hw⟩

end MarkedTrees

/-! ### Recursive single-marking survival value on `(3, X)`-trees -/

section SingleMarkedFrom

variable {X : Type*}

/-- Number of marked edges along path `p` in `T`, given the set `seen` of labels already appearing
in strict-ancestor shoot levels above `T`. -/
def markedEdgesFrom [DecidableEq X] : LTree X → List ℕ → Finset X → ℕ
  | _, [], _ => 0
  | .leaf _, _ :: _, _ => 0
  | .node cs, i :: rest, seen =>
    if hi : i < cs.length then
      (if (cs.get ⟨i, hi⟩).1 ∈ seen then 1 else 0) +
        markedEdgesFrom (cs.get ⟨i, hi⟩).2 rest (seen ∪ (cs.map Prod.fst).toFinset)
    else 0

/-- Recursive single-marking survival value `σ'(T; seen)` of a labeled tree `T` given the set
`seen` of ancestor shoot labels above `T`. -/
noncomputable def singleMarkedValFrom [DecidableEq X] : LTree X → Finset X → ℝ
  | .leaf _, _ => 1
  | .node cs, seen =>
    ∑ i : Fin cs.length,
      (if (cs.get i).1 ∈ seen then lam else 1) *
        singleMarkedValFrom (cs.get i).2 (seen ∪ (cs.map Prod.fst).toFinset)
termination_by T _ => sizeOf T
decreasing_by exact sizeOf_child_lt (List.get_mem cs i)

theorem singleMarkedValFrom_leaf [DecidableEq X] (b : Bool) (seen : Finset X) :
    singleMarkedValFrom (.leaf b) seen = 1 := by
  rw [singleMarkedValFrom]

theorem singleMarkedValFrom_node [DecidableEq X] (cs : List (X × LTree X)) (seen : Finset X) :
    singleMarkedValFrom (.node cs) seen =
      ∑ i : Fin cs.length,
        (if (cs.get i).1 ∈ seen then lam else 1) *
          singleMarkedValFrom (cs.get i).2 (seen ∪ (cs.map Prod.fst).toFinset) := by
  rw [singleMarkedValFrom]

theorem singleMarkedValFrom_nonneg [DecidableEq X] (T : LTree X) (seen : Finset X) :
    0 ≤ singleMarkedValFrom T seen := by
  induction T using LTree.ind generalizing seen with
  | hleaf b => rw [singleMarkedValFrom_leaf]; norm_num
  | hnode cs ih =>
    rw [singleMarkedValFrom_node]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (ih (cs.get i) (List.get_mem cs i) _)
    split_ifs <;> linarith [lam_pos]

theorem singleMarkedValFrom_eq_sum_leaves [DecidableEq X] (T : LTree X) (seen : Finset X) :
    singleMarkedValFrom T seen =
      ∑ p ∈ (allLeafPaths T).toFinset, lam ^ markedEdgesFrom T p seen := by
  induction T using LTree.ind generalizing seen with
  | hleaf b =>
    have h1 : (allLeafPaths (X := X) (.leaf b)).toFinset = {[]} := by
      ext x; simp [allLeafPaths_leaf]
    rw [singleMarkedValFrom_leaf, h1, Finset.sum_singleton]
    simp [markedEdgesFrom]
  | hnode cs ih =>
    rw [singleMarkedValFrom_node]
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length))
        (fun i : Fin cs.length ↦ ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_toFinset, List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hij (Fin.ext (List.cons.inj heq).1.symm)
    have hunion : (allLeafPaths (.node cs)).toFinset =
        Finset.univ.biUnion fun i : Fin cs.length ↦
          ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset := by
      ext p; simp [allLeafPaths_node]
    rw [hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : ((allLeafPaths (cs.get i).2).map (i.val :: ·)).toFinset =
        (allLeafPaths (cs.get i).2).toFinset.image (i.val :: ·) := by
      ext p; simp
    rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
      ih (cs.get i) (List.get_mem cs i) (seen ∪ (cs.map Prod.fst).toFinset), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [markedEdgesFrom, i.isLt, ↓reduceDIte, pow_add]
    split_ifs <;> simp

private lemma markedEdgesFrom_eq_filter_card [DecidableEq X] (T : LTree X) (p : List ℕ)
    (hp : ValidPath T p) (seen : Finset X) :
    markedEdgesFrom T p seen =
      (Finset.univ.filter fun k : Fin p.length ↦
        (pathLabels T p).get (k.cast (length_pathLabels hp).symm) ∈ seen ∨
          1 ≤ edgeMarkCountAlongPath T p hp k).card := by
  classical
  induction T using LTree.ind generalizing p seen with
  | hleaf _ =>
    cases p with
    | nil => simp [markedEdgesFrom]
    | cons _ _ => exact hp.elim
  | hnode cs ih =>
    cases p with
    | nil => simp [markedEdgesFrom]
    | cons i rest =>
      have hi : i < cs.length := hp.1
      have hrest : ValidPath (cs.get ⟨i, hi⟩).2 rest := hp.2
      simp only [markedEdgesFrom, hi, ↓reduceDIte]
      rw [ih (cs.get ⟨i, hi⟩) (List.get_mem cs ⟨i, hi⟩) rest hrest
        (seen ∪ (cs.map Prod.fst).toFinset)]
      rw [Finset.card_filter, Finset.card_filter]
      let f : Fin (rest.length + 1) → ℕ := fun k ↦
        if (pathLabels (.node cs) (i :: rest)).get (k.cast (length_pathLabels hp).symm) ∈ seen ∨
          1 ≤ edgeMarkCountAlongPath (.node cs) (i :: rest) hp k then 1 else 0
      change _ = ∑ k : Fin (rest.length + 1), f k
      rw [Fin.sum_univ_succ]
      dsimp only [f]
      congr 1
      · -- Position `k = 0`: `edgeMarkCountAlongPath = 0`, and label at 0 is `(cs.get ⟨i, hi⟩).1`.
        have hzero_cnt : edgeMarkCountAlongPath (.node cs) (i :: rest) hp 0 = 0 := by
          rw [edgeMarkCountAlongPath_eq_card]
          have hemp : (Finset.univ.filter fun j : Fin (i :: rest).length ↦
              j < 0 ∧ (pathLabels (.node cs) (i :: rest)).get
                ((0 : Fin (i :: rest).length).cast (length_pathLabels hp).symm) ∈
                (shootLevels (.node cs) (i :: rest)).get (j.cast (length_shootLevels hp).symm)) =
              ∅ := by
            ext j; simp
          rw [hemp, Finset.card_empty]
        have hlab0 :
            (pathLabels (.node cs) (i :: rest)).get
              ((0 : Fin (i :: rest).length).cast (length_pathLabels hp).symm) =
              (cs.get ⟨i, hi⟩).1 := by
          have hl : pathLabels (.node cs) (i :: rest) =
              (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest := by
            simp [pathLabels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List X) (hl' : l₁ = l₂) (h1 : (i :: rest).length = l₁.length)
              (h2 : (i :: rest).length = l₂.length),
              l₁.get ((0 : Fin (i :: rest).length).cast h1) =
                l₂.get ((0 : Fin (i :: rest).length).cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by rw [List.length_cons, List.length_cons, length_pathLabels hrest])
        rw [hzero_cnt, hlab0]
        simp
      · -- Positions `k'.succ`: `edgeMarkCountAlongPath` splits into `j = 0` (`∈ cs.map Prod.fst`)
        -- plus `j = j'.succ` (the recursive `edgeMarkCountAlongPath` on the child subtree).
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        have hlab_s : (pathLabels (.node cs) (i :: rest)).get
            (k'.succ.cast (length_pathLabels hp).symm) =
            (pathLabels (cs.get ⟨i, hi⟩).2 rest).get (k'.cast (length_pathLabels hrest).symm) := by
          have hl : pathLabels (.node cs) (i :: rest) =
              (cs.get ⟨i, hi⟩).1 :: pathLabels (cs.get ⟨i, hi⟩).2 rest := by
            simp [pathLabels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List X) (hl' : l₁ = l₂) (h1 : (i :: rest).length = l₁.length)
              (h2 : (i :: rest).length = l₂.length),
              l₁.get (k'.succ.cast h1) = l₂.get (k'.succ.cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_pathLabels hrest])
        have hsh0 : (shootLevels (.node cs) (i :: rest)).get
            ((0 : Fin (i :: rest).length).cast (length_shootLevels hp).symm) =
            cs.map Prod.fst := by
          have hl : shootLevels (.node cs) (i :: rest) =
              cs.map Prod.fst :: shootLevels (cs.get ⟨i, hi⟩).2 rest := by
            simp [shootLevels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List (List X)) (hl' : l₁ = l₂)
              (h1 : (i :: rest).length = l₁.length) (h2 : (i :: rest).length = l₂.length),
              l₁.get ((0 : Fin (i :: rest).length).cast h1) =
                l₂.get ((0 : Fin (i :: rest).length).cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_shootLevels hrest])
        have hsh_s : ∀ j' : Fin rest.length,
            (shootLevels (.node cs) (i :: rest)).get
              (j'.succ.cast (length_shootLevels hp).symm) =
            (shootLevels (cs.get ⟨i, hi⟩).2 rest).get
              (j'.cast (length_shootLevels hrest).symm) := by
          intro j'
          have hl : shootLevels (.node cs) (i :: rest) =
              cs.map Prod.fst :: shootLevels (cs.get ⟨i, hi⟩).2 rest := by
            simp [shootLevels_node_cons, hi, ↓reduceDIte]
          have hget : ∀ (l₁ l₂ : List (List X)) (hl' : l₁ = l₂)
              (h1 : (i :: rest).length = l₁.length) (h2 : (i :: rest).length = l₂.length),
              l₁.get (j'.succ.cast h1) = l₂.get (j'.succ.cast h2) := by
            intro l₁ l₂ hl' _ _; subst hl'; rfl
          exact hget _ _ hl _ (by simp only [List.length_cons, length_shootLevels hrest])
        have hiff :
            ((pathLabels (cs.get ⟨i, hi⟩).2 rest).get (k'.cast (length_pathLabels hrest).symm) ∈
              seen ∪ (cs.map Prod.fst).toFinset ∨
              1 ≤ edgeMarkCountAlongPath (cs.get ⟨i, hi⟩).2 rest hrest k') ↔
            ((pathLabels (.node cs) (i :: rest)).get (k'.succ.cast (length_pathLabels hp).symm) ∈
              seen ∨ 1 ≤ edgeMarkCountAlongPath (.node cs) (i :: rest) hp k'.succ) := by
          rw [hlab_s, Finset.mem_union, List.mem_toFinset]
          have hpos_iff :
              1 ≤ edgeMarkCountAlongPath (.node cs) (i :: rest) hp k'.succ ↔
                (pathLabels (cs.get ⟨i, hi⟩).2 rest).get (k'.cast (length_pathLabels hrest).symm) ∈
                  cs.map Prod.fst ∨
                1 ≤ edgeMarkCountAlongPath (cs.get ⟨i, hi⟩).2 rest hrest k' := by
            simp only [edgeMarkCountAlongPath_eq_card, Nat.one_le_iff_ne_zero, ne_eq,
              Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left,
              not_forall, not_not]
            constructor
            · rintro ⟨j, hjlt, hjmem⟩
              refine Fin.cases ?_ ?_ j hjlt hjmem
              · intro _ hmem
                rw [hlab_s, hsh0] at hmem
                exact Or.inl hmem
              · intro j' hj'lt hmem
                rw [hlab_s, hsh_s j'] at hmem
                exact Or.inr ⟨j', Fin.succ_lt_succ_iff.mp hj'lt, hmem⟩
            · rintro (hmem | ⟨j', hj'lt, hmem⟩)
              · exact ⟨0, Fin.succ_pos k', by rw [hlab_s, hsh0]; exact hmem⟩
              · exact ⟨j'.succ, Fin.succ_lt_succ_iff.mpr hj'lt,
                  by rw [hlab_s, hsh_s j']; exact hmem⟩
          rw [hpos_iff]
          tauto
        simp only [hiff]

/-- `singleMarkedSurvivalVal T hT` equals the recursive `singleMarkedValFrom T ∅`. -/
theorem singleMarkedSurvivalVal_eq_singleMarkedValFrom [DecidableEq X] {k d : ℕ}
    (T : LTree X) (hT : IsKXTree k d T) :
    singleMarkedSurvivalVal T hT = singleMarkedValFrom T ∅ := by
  classical
  rw [singleMarkedSurvivalVal_eq, singleMarkedValFrom_eq_sum_leaves]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hleaf : IsLeafPath T p := mem_allLeafPaths_iff.mp (List.mem_toFinset.mp hp)
  simp only [hleaf, ↓reduceDIte]
  congr 1
  have hme := markedEdgesFrom_eq_filter_card T p (ValidPath.of_isLeafPath hleaf) ∅
  simp only [Finset.notMem_empty, false_or] at hme
  exact hme.symm

/-- Shoot-weight lower bound expressed with an initial `seen` set of ancestor labels. -/
private lemma shootWeightOfLevels_eq_of_toFinset [DecidableEq X] (levels : List (List X))
    {s₁ s₂ : List X} (h : s₁.toFinset = s₂.toFinset) :
    shootWeightOfLevels levels s₁ = shootWeightOfLevels levels s₂ := by
  induction levels generalizing s₁ s₂ with
  | nil => rfl
  | cons L rest ih =>
    rw [shootWeightOfLevels_cons, shootWeightOfLevels_cons]
    have hc : (L.countP fun a ↦ decide (a ∈ s₁)) = (L.countP fun a ↦ decide (a ∈ s₂)) := by
      refine List.countP_congr fun a _ ↦ ?_
      have hmem : a ∈ s₁ ↔ a ∈ s₂ := by
        rw [← List.mem_toFinset, ← List.mem_toFinset, h]
      simp [hmem]
    have hnext : (L ++ s₁).toFinset = (L ++ s₂).toFinset := by
      ext x; simp only [List.mem_toFinset, List.mem_append]
      have hx : x ∈ s₁ ↔ x ∈ s₂ := by rw [← List.mem_toFinset, ← List.mem_toFinset, h]
      tauto
    rw [hc, ih hnext]

/-- Uniform single-marking upper bound on ANY `(3, X)`-tree (including early leaves and nodes of
degree `< 3`): if every leaf path `p` of `T` has uniform shoot weight (relative to `seen`) at least
`w`, then `singleMarkedValFrom T seen ≤ FMin w d`. -/
theorem singleMarkedValFrom_le_FMin [DecidableEq X] :
    ∀ {T : LTree X} {pathVars seen : Finset X} {d w : ℕ},
      IsKXTreeAux 3 T pathVars d →
      (∀ p, IsLeafPath T p →
        w ≤ shootWeightOfLevels (shootLevels T p) seen.toList + (3 * d - shootEdgeCount T p)) →
      singleMarkedValFrom T seen ≤ FMin (w : ℤ) (d : ℤ) := by
  intro T
  induction T using LTree.ind with
  | hleaf b =>
    intro pathVars seen d w hKX hw
    rw [singleMarkedValFrom_leaf]
    have hw_le : w ≤ 3 * d := by
      have h0 := hw [] trivial
      simpa [shootLevels_nil, shootWeightOfLevels_nil, shootEdgeCount_eq] using h0
    exact (one_le_L hw_le (y := 0)).trans (L_le_FMin w d 0)
  | hnode cs ih =>
    intro pathVars seen d w hKX hw
    rw [isKXTreeAux_node] at hKX
    obtain ⟨hpos, hle3, hnd, hdpos, hch⟩ := hKX
    rw [singleMarkedValFrom_node]
    let r : ℕ := cs.length
    let s : ℕ := (Finset.univ.filter fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen).card
    have hs_le_r : s ≤ r := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin cs.length))
        (fun i : Fin cs.length ↦ (cs.get i).1 ∈ seen)
      simpa [s, r] using this
    let j : ℕ := s + (3 - r)
    have hj_le : j ≤ 3 := by omega
    have hcountP_eq : ((cs.map Prod.fst).countP fun a ↦ decide (a ∈ seen.toList)) = s := by
      rw [List.countP_map]
      have hcard : s = (List.finRange cs.length).countP
          (fun i : Fin cs.length ↦ decide ((cs.get i).1 ∈ seen)) := by
        simp only [s, Finset.card_filter]
        rw [Fin.sum_univ_def, List.countP_eq_length_filter]
        clear hch hnd hw
        have hgen : ∀ l : List (Fin cs.length),
            (l.map fun i ↦ if (cs.get i).1 ∈ seen then 1 else 0).sum =
            (l.filter fun i ↦ decide ((cs.get i).1 ∈ seen)).length := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ihxs =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            rw [ihxs]
            by_cases hx : (cs.get x).1 ∈ seen
            · simp only [hx, decide_true, ↓reduceIte, List.length_cons]; omega
            · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact hgen (List.finRange cs.length)
      rw [hcard]
      have hmap_get : cs = (List.finRange cs.length).map cs.get := by
        apply List.ext_getElem <;> simp
      conv_lhs => rw [hmap_get]
      rw [List.countP_map]
      refine List.countP_congr fun i _ ↦ ?_
      simp [Function.comp_def]
    have hch_bound : ∀ i : Fin cs.length,
        singleMarkedValFrom (cs.get i).2 (seen ∪ (cs.map Prod.fst).toFinset) ≤
          FMin ((w : ℤ) - j) ((d - 1 : ℕ) : ℤ) := by
      intro i
      refine (ih (cs.get i) (List.get_mem cs i) (hch _ (List.get_mem cs i)).2
        (w := w - j) ?_).trans (FMin_antitone_w (by omega))
      intro q hq
      have hleaf_full : IsLeafPath (.node cs) (i.val :: q) := ⟨i.isLt, hq⟩
      have hwq := hw (i.val :: q) hleaf_full
      have hsh_eq : shootLevels (.node cs) (i.val :: q) =
          cs.map Prod.fst :: shootLevels (cs.get i).2 q := by
        simp [shootLevels_node_cons, i.isLt, ↓reduceDIte]
      have hedge_eq : shootEdgeCount (.node cs) (i.val :: q) =
          r + shootEdgeCount (cs.get i).2 q := by
        rw [shootEdgeCount_eq, shootEdgeCount_eq, hsh_eq, List.map_cons, List.sum_cons,
          List.length_map]
      have hwt_eq : shootWeightOfLevels (shootLevels (.node cs) (i.val :: q)) seen.toList =
          s + shootWeightOfLevels (shootLevels (cs.get i).2 q)
            (seen ∪ (cs.map Prod.fst).toFinset).toList := by
        rw [hsh_eq, shootWeightOfLevels_cons, hcountP_eq]
        congr 1
        refine shootWeightOfLevels_eq_of_toFinset _ ?_
        ext x; simp [or_comm]
      have hcnt_le_sub : shootEdgeCount (cs.get i).2 q ≤ 3 * (d - 1) := by
        have hprops := shootLevels_nodup_and_le (hch _ (List.get_mem cs i)).2
          (ValidPath.of_isLeafPath hq)
        have hlen_le : ∀ {T' : LTree X} {pv' : Finset X} {d' : ℕ} {q' : List ℕ},
            IsKXTreeAux 3 T' pv' d' → ValidPath T' q' → q'.length ≤ d' := by
          intro T'
          induction T' using LTree.ind with
          | hleaf _ =>
            intro _ _ q' _ hq'
            cases q' with
            | nil => simp
            | cons _ _ => exact hq'.elim
          | hnode cs' ih' =>
            intro pv' d' q' hK' hq'
            cases q' with
            | nil => simp
            | cons a rest' =>
              obtain ⟨ha, hrest'⟩ := hq'
              rw [isKXTreeAux_node] at hK'
              have := ih' _ (List.get_mem cs' ⟨a, ha⟩) (hK'.2.2.2.2 _ (List.get_mem cs' ⟨a, ha⟩)).2
                hrest'
              simp only [List.length_cons]; omega
        have hql := hlen_le (hch _ (List.get_mem cs i)).2 (ValidPath.of_isLeafPath hq)
        have hsum_le : ∀ ls : List (List X), (∀ L ∈ ls, L.length ≤ 3) →
            (ls.map List.length).sum ≤ 3 * ls.length := by
          intro ls hls
          induction ls with
          | nil => simp
          | cons L ls ihls =>
            have h1 := hls L List.mem_cons_self
            have h2 := ihls fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')
            simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        have hs1 := hsum_le (shootLevels (cs.get i).2 q) fun L hL ↦ (hprops L hL).2
        rw [length_shootLevels (ValidPath.of_isLeafPath hq)] at hs1
        rw [shootEdgeCount_eq]
        omega
      rw [hwt_eq, hedge_eq] at hwq
      omega
    have hsum_coeff : ∑ i : Fin cs.length, (if (cs.get i).1 ∈ seen then lam else (1 : ℝ)) =
        ((r : ℝ) - (s : ℝ)) + (s : ℝ) * lam := by
      have hcard : ∑ i : Fin cs.length, (if (cs.get i).1 ∈ seen then (1 : ℝ) else 0) = (s : ℝ) := by
        simp [s]
      have hcardc :
          ∑ i : Fin cs.length, (if (cs.get i).1 ∈ seen then (0 : ℝ) else 1) =
            (r : ℝ) - (s : ℝ) := by
        have htot : ∑ i : Fin cs.length, ((if (cs.get i).1 ∈ seen then (1 : ℝ) else 0) +
            (if (cs.get i).1 ∈ seen then (0 : ℝ) else 1)) = (r : ℝ) := by
          trans ∑ _i : Fin cs.length, (1 : ℝ)
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> norm_num
          · simp [r]
        rw [Finset.sum_add_distrib, hcard] at htot
        linarith
      calc
        ∑ i : Fin cs.length, (if (cs.get i).1 ∈ seen then lam else (1 : ℝ))
          = ∑ i : Fin cs.length, ((if (cs.get i).1 ∈ seen then (0 : ℝ) else 1) +
              (if (cs.get i).1 ∈ seen then (1 : ℝ) else 0) * lam) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
        _ = (∑ i : Fin cs.length, if (cs.get i).1 ∈ seen then (0 : ℝ) else 1) +
            (∑ i : Fin cs.length, if (cs.get i).1 ∈ seen then (1 : ℝ) else 0) * lam := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ((r : ℝ) - (s : ℝ)) + (s : ℝ) * lam := by rw [hcardc, hcard]
    have hcoeff_le : ((r : ℝ) - (s : ℝ)) + (s : ℝ) * lam ≤ (3 - (j : ℝ)) + (j : ℝ) * lam := by
      have hjr : (j : ℝ) = (s : ℝ) + (3 - (r : ℝ)) := by
        have hr3 : r ≤ 3 := hle3
        simp only [j, Nat.cast_add, Nat.cast_sub hr3, Nat.cast_ofNat]
      have hrle : (r : ℝ) ≤ 3 := by exact_mod_cast hle3
      rw [hjr]
      nlinarith [lam_pos]
    have hd_sub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    calc
      ∑ i : Fin cs.length, (if (cs.get i).1 ∈ seen then lam else 1) *
          singleMarkedValFrom (cs.get i).2 (seen ∪ (cs.map Prod.fst).toFinset)
        ≤ ∑ i : Fin cs.length, (if (cs.get i).1 ∈ seen then lam else 1) *
            FMin ((w : ℤ) - j) ((d - 1 : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hch_bound i) ?_
          split_ifs <;> linarith [lam_pos]
      _ = (((r : ℝ) - (s : ℝ)) + (s : ℝ) * lam) * FMin ((w : ℤ) - j) ((d - 1 : ℕ) : ℤ) := by
          rw [← Finset.sum_mul, hsum_coeff]
      _ ≤ ((3 - (j : ℝ)) + (j : ℝ) * lam) * FMin ((w : ℤ) - j) ((d - 1 : ℕ) : ℤ) := by
          exact mul_le_mul_of_nonneg_right hcoeff_le (FMin_pos _ _).le
      _ ≤ FMin (w : ℤ) (d : ℤ) := by
          rw [hd_sub]
          exact FMin_step_le (w : ℤ) (d : ℤ) ⟨j, by omega⟩

end SingleMarkedFrom

/-! ### Greedy maximal disjoint width-3 clauses & Lemma `pess-ntran` -/

section MonotoneMain

variable {X : Type*}

/-- Set of variables occurring in a clause `c`. -/
@[expose] def clauseVars [DecidableEq X] (c : Clause X) : Finset X :=
  (c.map Prod.fst).toFinset

theorem mem_clauseVars [DecidableEq X] {c : Clause X} {v : X} :
    v ∈ clauseVars c ↔ v ∈ c.map Prod.fst :=
  List.mem_toFinset

/-- Greedily extract a maximal pairwise variable-disjoint sublist of width-3 monotone clauses with
distinct variables from `F` (`sections/monotone.tex:167-170`, `sections/non-monotone.tex:12-16`). -/
def greedyDisjointWidth3Aux [DecidableEq X] : CNF X → Finset X → List (Clause X)
  | [], _ => []
  | c :: rest, used =>
    if c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ (c.all fun l ↦ l.2) ∧
        Disjoint (clauseVars c) used then
      c :: greedyDisjointWidth3Aux rest (used ∪ clauseVars c)
    else
      greedyDisjointWidth3Aux rest used

/-- Maximal pairwise disjoint collection of width-3 monotone clauses in `F`. -/
def greedyDisjointWidth3 [DecidableEq X] (F : CNF X) : List (Clause X) :=
  greedyDisjointWidth3Aux F ∅

/-- Union of all variables occurring in a list of clauses `D`. -/
@[expose] def clausesVars [DecidableEq X] (D : List (Clause X)) : Finset X :=
  (D.flatMap fun c ↦ c.map Prod.fst).toFinset

theorem clausesVars_nil [DecidableEq X] : clausesVars ([] : List (Clause X)) = ∅ := by
  simp [clausesVars]

theorem mem_clausesVars_iff [DecidableEq X] {D : List (Clause X)} {v : X} :
    v ∈ clausesVars D ↔ ∃ c ∈ D, v ∈ clauseVars c := by
  simp [clausesVars, clauseVars]

private lemma greedyDisjointWidth3Aux_props [DecidableEq X] (F : CNF X) (used : Finset X) :
    (∀ c ∈ greedyDisjointWidth3Aux F used,
      c ∈ F ∧ c.length = 3 ∧ ClauseDistinctVars c ∧ IsMonotoneClause c ∧
        Disjoint (clauseVars c) used) ∧
    (greedyDisjointWidth3Aux F used).Pairwise
      (fun c₁ c₂ ↦ Disjoint (clauseVars c₁) (clauseVars c₂)) ∧
    (∀ c ∈ F, c.length = 3 → ClauseDistinctVars c → IsMonotoneClause c →
      ¬ Disjoint (clauseVars c) (used ∪ clausesVars (greedyDisjointWidth3Aux F used))) := by
  induction F generalizing used with
  | nil =>
    simp [greedyDisjointWidth3Aux]
  | cons c rest ih =>
    by_cases hcond : c.length = 3 ∧ (c.map Prod.fst).Nodup ∧ (c.all fun l ↦ l.2) = true ∧
        Disjoint (clauseVars c) used
    · have hif : greedyDisjointWidth3Aux (c :: rest) used =
          c :: greedyDisjointWidth3Aux rest (used ∪ clauseVars c) := by
        rw [greedyDisjointWidth3Aux]
        simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, ↓reduceIte]
      rw [hif]
      obtain ⟨hsub, hpw, hmax⟩ := ih (used ∪ clauseVars c)
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨List.mem_cons_self, hcond.1, hcond.2.1, List.all_eq_true.mp hcond.2.2.1,
            hcond.2.2.2⟩
        · have h := hsub d hd
          exact ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            h.2.2.2.2.mono_right Finset.subset_union_left⟩
      · rw [List.pairwise_cons]
        refine ⟨fun d hd ↦ (hsub d hd).2.2.2.2.mono_right Finset.subset_union_right |>.symm, hpw⟩
      · intro d hd hlen hnd hM hdisj
        have hcv : used ∪ clausesVars (c :: greedyDisjointWidth3Aux rest (used ∪ clauseVars c)) =
            (used ∪ clauseVars c) ∪
              clausesVars (greedyDisjointWidth3Aux rest (used ∪ clauseVars c)) := by
          ext x
          simp only [Finset.mem_union, mem_clausesVars_iff, List.mem_cons]
          constructor
          · rintro (hx | ⟨e, rfl | he, hxe⟩)
            · exact Or.inl (Or.inl hx)
            · exact Or.inl (Or.inr hxe)
            · exact Or.inr ⟨e, he, hxe⟩
          · rintro ((hx | hx) | ⟨e, he, hxe⟩)
            · exact Or.inl hx
            · exact Or.inr ⟨c, Or.inl rfl, hx⟩
            · exact Or.inr ⟨e, Or.inr he, hxe⟩
        rw [hcv] at hdisj
        rcases List.mem_cons.mp hd with rfl | hd'
        · have hne : (clauseVars d).Nonempty := by
            obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil d (by intro h; simp [h] at hlen)
            exact ⟨l.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩
          obtain ⟨v, hv⟩ := hne
          exact Finset.disjoint_left.mp hdisj hv
            (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
        · exact hmax d hd' hlen hnd hM hdisj
    · have hif : greedyDisjointWidth3Aux (c :: rest) used = greedyDisjointWidth3Aux rest used := by
        rw [greedyDisjointWidth3Aux]
        simp only [hcond, ↓reduceIte]
      rw [hif]
      obtain ⟨hsub, hpw, hmax⟩ := ih used
      refine ⟨fun d hd ↦ ?_, hpw, fun d hd hlen hnd hM hdisj ↦ ?_⟩
      · have h := hsub d hd
        exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · rcases List.mem_cons.mp hd with rfl | hd'
        · apply hcond
          exact ⟨hlen, hnd, List.all_eq_true.mpr hM, hdisj.mono_right Finset.subset_union_left⟩
        · exact hmax d hd' hlen hnd hM hdisj

theorem greedyDisjointWidth3_props [DecidableEq X] (F : CNF X) :
    (∀ c ∈ greedyDisjointWidth3 F,
      c ∈ F ∧ c.length = 3 ∧ ClauseDistinctVars c ∧ IsMonotoneClause c) ∧
    (greedyDisjointWidth3 F).Pairwise (fun c₁ c₂ ↦ Disjoint (clauseVars c₁) (clauseVars c₂)) ∧
    (∀ c ∈ F, c.length = 3 → ClauseDistinctVars c → IsMonotoneClause c →
      ¬ Disjoint (clauseVars c) (clausesVars (greedyDisjointWidth3 F))) := by
  unfold greedyDisjointWidth3
  obtain ⟨h1, h2, h3⟩ := greedyDisjointWidth3Aux_props F ∅
  refine ⟨fun c hc ↦ let h := h1 c hc; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h2, ?_⟩
  intro c hc hlen hnd hM
  simpa using h3 c hc hlen hnd hM

/-- Cardinality of the union of variables in `D = greedyDisjointWidth3 F` is `3 * D.length`. -/
theorem card_clausesVars_of_pairwise_disjoint [DecidableEq X] {D : List (Clause X)}
    (hlen : ∀ c ∈ D, c.length = 3 ∧ ClauseDistinctVars c)
    (hpw : D.Pairwise fun c₁ c₂ ↦ Disjoint (clauseVars c₁) (clauseVars c₂)) :
    (clausesVars D).card = 3 * D.length := by
  induction D with
  | nil => simp [clausesVars]
  | cons c rest ih =>
    rw [List.pairwise_cons] at hpw
    have hc := hlen c List.mem_cons_self
    have hrest := fun d hd ↦ hlen d (List.mem_cons_of_mem _ hd)
    have hcv : clausesVars (c :: rest) = clauseVars c ∪ clausesVars rest := by
      ext x; simp [clausesVars, clauseVars]
    have hdisj : Disjoint (clauseVars c) (clausesVars rest) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [mem_clausesVars_iff] at hv2
      obtain ⟨d, hd, hvd⟩ := hv2
      exact Finset.disjoint_left.mp (hpw.1 d hd) hv1 hvd
    have hcard_c : (clauseVars c).card = 3 := by
      rw [clauseVars, List.toFinset_card_of_nodup hc.2, List.length_map, hc.1]
    rw [hcv, Finset.card_union_of_disjoint hdisj, hcard_c, ih hrest hpw.2, List.length_cons]
    omega

/-- Any transversal of `F` must contain at least `|D|` variables when `D` is a pairwise disjoint
collection of monotone clauses in `F` (`m ≤ τ(F)`). -/
theorem length_disjoint_le_transversalNumber [Fintype X] [DecidableEq X] {F : CNF X}
    (hSat : F.Satisfiable) {D : List (Clause X)}
    (hsub : ∀ c ∈ D, c ∈ F ∧ IsMonotoneClause c)
    (hpw : D.Pairwise fun c₁ c₂ ↦ Disjoint (clauseVars c₁) (clauseVars c₂)) :
    D.length ≤ transversalNumber F := by
  obtain ⟨S, hSTr, hScard⟩ := exists_transversal_card_eq_transversalNumber hSat
  rw [← hScard]
  have haux : ∀ L : List (Clause X),
      (∀ c ∈ L, c ∈ F ∧ IsMonotoneClause c) →
      L.Pairwise (fun c₁ c₂ ↦ Disjoint (clauseVars c₁) (clauseVars c₂)) →
      L.length ≤ (S ∩ clausesVars L).card := by
    intro L
    induction L with
    | nil => intros; simp
    | cons c rest ih =>
      intro hL hpwL
      rw [List.pairwise_cons] at hpwL
      have hc := hL c List.mem_cons_self
      have hsat_c := (CNF.eval_eq_true_iff _ _).mp hSTr c hc.1
      rw [Clause.eval_eq_true_iff] at hsat_c
      obtain ⟨l, hl, hlval⟩ := hsat_c
      have hpol : l.2 = true := hc.2 l hl
      rw [hpol, assignmentOfFinset_apply, decide_eq_true_eq] at hlval
      have hl_cv : l.1 ∈ clauseVars c := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
      have hcv : clausesVars (c :: rest) = clauseVars c ∪ clausesVars rest := by
        ext x; simp [clausesVars, clauseVars]
      have hdisj : Disjoint (S ∩ clauseVars c) (S ∩ clausesVars rest) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_inter] at hv1 hv2
        rw [mem_clausesVars_iff] at hv2
        obtain ⟨d, hd, hvd⟩ := hv2.2
        exact Finset.disjoint_left.mp (hpwL.1 d hd) hv1.2 hvd
      have h1 : 1 ≤ (S ∩ clauseVars c).card :=
        Finset.card_pos.mpr ⟨l.1, Finset.mem_inter.mpr ⟨hlval, hl_cv⟩⟩
      have hih := ih (fun d hd ↦ hL d (List.mem_cons_of_mem _ hd)) hpwL.2
      rw [hcv, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj,
        List.length_cons]
      omega
  exact (haux D hsub hpw).trans (Finset.card_le_card Finset.inter_subset_left)

/-- For a uniform monotone 3-CNF `F`, `clausesVars (greedyDisjointWidth3 F)` is a transversal of
`F`, hence `τ(F) ≤ 3 * m` (`sections/monotone.tex:170-173`). -/
theorem transversalNumber_le_three_mul_greedyDisjoint [Fintype X] [DecidableEq X] {F : CNF X}
    (hUnif : IsUniformKCNF 3 F) (hMono : IsMonotoneCNF F) :
    transversalNumber F ≤ 3 * (greedyDisjointWidth3 F).length := by
  obtain ⟨hsub, hpw, hmax⟩ := greedyDisjointWidth3_props F
  have hTr : IsTransversal F (clausesVars (greedyDisjointWidth3 F)) := by
    rw [isTransversal_monotone_iff hMono]
    intro c hcF
    have hnot_disj := hmax c hcF (hUnif c hcF).1 (hUnif c hcF).2 (hMono c hcF)
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨v, hv_c, hv_D⟩ := hnot_disj
    rw [clauseVars, List.mem_toFinset, List.mem_map] at hv_c
    obtain ⟨l, hl, rfl⟩ := hv_c
    have hpol : l.2 = true := hMono c hcF l hl
    exact ⟨l.1, by cases l; simp only at hpol; subst hpol; exact hl, hv_D⟩
  have hcard := card_clausesVars_of_pairwise_disjoint
    (fun c hc ↦ ⟨(hsub c hc).2.1, (hsub c hc).2.2.1⟩) hpw
  exact (transversalNumber_le_card hTr).trans_eq hcard

/-- Adding a sublist `D` of clauses of `F` at the front (`D ++ F`) preserves evaluation. -/
theorem eval_append_sublist_left {V : Type*} {D F : CNF V} (hD : ∀ c ∈ D, c ∈ F) (α : V → Bool) :
    CNF.eval α (D ++ F) = CNF.eval α F := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc; exact h c (List.mem_append_right D hc)
  · intro h c hc
    rcases List.mem_append.mp hc with hcD | hcF
    · exact h c (hD c hcD)
    · exact h c hcF

/-- For `F_can = D ++ F` where `D = greedyDisjointWidth3 F`,
`firstMonotoneSelector` selects `D[r]` at every node of depth `r < D.length`. -/
theorem firstMonotoneSelector_canonical_prefix {n : ℕ} {F : CNF (Fin n)}
    {D : List (Clause (Fin n))}
    (hD : ∀ c ∈ D, c ∈ F ∧ c.length = 3 ∧ ClauseDistinctVars c ∧ IsMonotoneClause c)
    (hDpw : D.Pairwise fun c₁ c₂ ↦ Disjoint (clauseVars c₁) (clauseVars c₂))
    {r : ℕ} (hr : r < D.length) (shoot : List (List (Fin n))) (pathVars : Finset (Fin n))
    (hpv_hit : ∀ j : Fin r, ∃ v ∈ pathVars, v ∈ clauseVars (D.get ⟨j.val, by omega⟩))
    (hpv_sub : ∀ v ∈ pathVars, v ∈ clausesVars (D.take r)) :
    firstMonotoneSelector shoot pathVars (simplifyCNF pathVars (D ++ F)) =
      some (D.get ⟨r, hr⟩) := by
  set c := D.get ⟨r, hr⟩
  have hsplit : D = D.take r ++ c :: D.drop (r + 1) := by
    simp [c, List.get_eq_getElem]
  have htake_none : ∀ d ∈ D.take r, simplifyClause pathVars d = none := by
    intro d hd
    obtain ⟨j, hj⟩ := List.get_of_mem hd
    have hj_lt : j.val < r := lt_of_lt_of_le j.isLt (List.length_take_le r D)
    have hd_eq : D.get ⟨j.val, by omega⟩ = d := by
      rw [← hj, List.get_eq_getElem, List.get_eq_getElem, List.getElem_take]
    obtain ⟨v, hv_pv, hv_c⟩ := hpv_hit ⟨j.val, hj_lt⟩
    rw [hd_eq] at hv_c
    rw [clauseVars, List.mem_toFinset, List.mem_map] at hv_c
    obtain ⟨l, hl, rfl⟩ := hv_c
    have hM : IsMonotoneClause d := (hD d (hd_eq ▸ List.get_mem D ⟨j.val, by omega⟩)).2.2.2
    exact simplifyClause_eq_none_of_pos_mem hl (hM l hl) hv_pv
  have hc_self : simplifyClause pathVars c = some c := by
    have hc_mem : c ∈ D := List.get_mem D ⟨r, hr⟩
    refine simplifyClause_eq_self_of_monotone (hD c hc_mem).2.2.2 ?_
    intro l hl hmem
    have hprev := hpv_sub l.1 hmem
    rw [mem_clausesVars_iff] at hprev
    obtain ⟨d, hd_take, hld⟩ := hprev
    obtain ⟨j, hj⟩ := List.get_of_mem hd_take
    have hj_lt : j.val < r := lt_of_lt_of_le j.isLt (List.length_take_le r D)
    have hd_eq : D.get ⟨j.val, by omega⟩ = d := by
      rw [← hj, List.get_eq_getElem, List.get_eq_getElem, List.getElem_take]
    have hpw_jr := List.pairwise_iff_get.mp hDpw ⟨j.val, by omega⟩ ⟨r, hr⟩
      (by simp [Fin.lt_def, hj_lt])
    rw [hd_eq] at hpw_jr
    exact Finset.disjoint_left.mp hpw_jr hld
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))
  have hsimp_eq : simplifyCNF pathVars (D ++ F) =
      c :: simplifyCNF pathVars (D.drop (r + 1) ++ F) := by
    conv_lhs => rw [hsplit, List.append_assoc, simplifyCNF_append, List.cons_append,
      simplifyCNF_cons, hc_self]
    have hnil : simplifyCNF pathVars (D.take r) = [] :=
      simplifyCNF_eq_nil_iff.mpr htake_none
    rw [hnil, List.nil_append]
  rw [hsimp_eq, firstMonotoneSelector_eq]
  have hc_props := hD c (List.get_mem D ⟨r, hr⟩)
  have hclen : c.length = 3 := hc_props.2.1
  have hpred : (!c.isEmpty && c.all fun l ↦ l.2) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    exact ⟨fun h ↦ by simp [h] at hclen, hc_props.2.2.2⟩
  simp [hpred]

/-- Canonical monotone selector: at depth `r < D.length`, directly selects `D[r]` when `D[r]` is
still in `F'`, and otherwise falls back to `firstMonotoneSelector`. -/
def canonicalDisjointSelector [DecidableEq X] (D : List (Clause X)) :
    List (List X) → Finset X → CNF X → Option (Clause X) :=
  fun shoot _ F' ↦
    if h : shoot.length < D.length then
      let c := D.get ⟨shoot.length, h⟩
      if c ∈ F' then some c else firstMonotoneSelector shoot ∅ F'
    else firstMonotoneSelector shoot ∅ F'

theorem validSelector_canonicalDisjoint [DecidableEq X] {F : CNF X} {D : List (Clause X)}
    (hD : ∀ c ∈ D, c.length = 3 ∧ IsMonotoneClause c) :
    ValidSelector F (canonicalDisjointSelector D) := by
  intro shoot pathVars hnil hex
  unfold canonicalDisjointSelector
  by_cases h : shoot.length < D.length
  · simp only [h, ↓reduceDIte]
    set c := D.get ⟨shoot.length, h⟩
    by_cases hmem : c ∈ simplifyCNF pathVars F
    · simp only [hmem, ↓reduceIte]
      have hc := hD c (List.get_mem D ⟨shoot.length, h⟩)
      have hclen : c.length = 3 := hc.1
      exact ⟨c, rfl, hmem, fun heq ↦ by simp [heq] at hclen, hc.2⟩
    · simp only [hmem, ↓reduceIte]
      exact validSelector_firstMonotone F shoot pathVars hnil hex
  · simp only [h, ↓reduceDIte]
    exact validSelector_firstMonotone F shoot pathVars hnil hex

/-- **Lemma `pess-ntran` (`sections/monotone.tex:175-206`)**:
For every satisfiable uniform monotone 3-CNF `F` over `Fin n` with `t = τ(F) ≤ n / 2`, the
canonical transversal tree `T` built with `canonicalDisjointSelector (greedyDisjointWidth3 F)`
satisfies:
- `σ(T) ≤ 3 ^ t` when `t ≤ n / 3`, and
- `σ(T) ≤ 3 ^ (t / 3) * mPrimeReal (3t - n) (2t / 3)` when `n / 3 < t` (and when `3 ∣ t`,
  `σ(T) ≤ 3 ^ (t / 3) * M'(3t - n, 2t / 3)`). -/
theorem monotone_pess_ntran {n : ℕ} {F : CNF (Fin n)} (hUnif : IsUniformKCNF 3 F)
    (hMono : IsMonotoneCNF F) (hSat : F.Satisfiable) :
    let D := greedyDisjointWidth3 F
    let T := buildTransversalTree F (canonicalDisjointSelector D)
    IsTransversalTree 3 F T ∧
    IsRegularKXTree 3 (transversalNumber F) T ∧
    (transversalNumber F ≤ n / 3 → treeSurvivalVal T ≤ (3 : ℝ) ^ transversalNumber F) ∧
    (n ≤ 3 * transversalNumber F →
      treeSurvivalVal T ≤
        (3 : ℝ) ^ ((transversalNumber F : ℝ) / 3) *
          mPrimeReal ((3 * transversalNumber F - n : ℕ) : ℝ)
            (2 * (transversalNumber F : ℝ) / 3)) ∧
    (n ≤ 3 * transversalNumber F → 3 ∣ transversalNumber F →
      treeSurvivalVal T ≤
        (3 : ℝ) ^ (transversalNumber F / 3) *
          MPrime (3 * transversalNumber F - n) (2 * (transversalNumber F / 3))) := by
  set t := transversalNumber F
  set D := greedyDisjointWidth3 F
  set sel := canonicalDisjointSelector D
  set T := buildTransversalTree F sel
  obtain ⟨hDsub, hDpw, hDmax⟩ := greedyDisjointWidth3_props F
  have hK : IsKCNF 3 F := fun c hc ↦ (hUnif c hc).1.le
  have hSel : ValidSelector F sel :=
    validSelector_canonicalDisjoint (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.2⟩)
  have hTrTree : IsTransversalTree 3 F T := buildTransversalTree_isTransversalTree hK hSel
  have hReg : IsRegularKXTree 3 t T :=
    buildTransversalTree_isRegular_of_monotone (by omega) hUnif hMono hSel
  have hm_ge : t ≤ 3 * D.length := transversalNumber_le_three_mul_greedyDisjoint hUnif hMono
  have hm_le_t : D.length ≤ t :=
    length_disjoint_le_transversalNumber hSat (fun c hc ↦ ⟨(hDsub c hc).1, (hDsub c hc).2.2.2⟩) hDpw
  have h3m_le_n : 3 * D.length ≤ n := by
    have hc := card_clausesVars_of_pairwise_disjoint
      (fun c hc ↦ ⟨(hDsub c hc).2.1, (hDsub c hc).2.2.1⟩) hDpw
    have hle : (clausesVars D).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [hc, Fintype.card_fin] at hle; exact hle
  have hTriv : treeSurvivalVal T ≤ (3 : ℝ) ^ t := by
    have hle := treeSurvivalVal_le_singleMarkedSurvivalVal T hTrTree.1
    rw [singleMarkedSurvivalVal_eq_singleMarkedValFrom] at hle
    have hbound : singleMarkedValFrom T ∅ ≤ FMin (0 : ℤ) (t : ℤ) :=
      singleMarkedValFrom_le_FMin hTrTree.1 (fun _ _ ↦ Nat.zero_le _)
    have hF0 : FMin (0 : ℤ) (t : ℤ) = (3 : ℝ) ^ t := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, FMin_eq_mPrimeFormula (Nat.zero_le _),
        mPrimeFormula_le (Nat.zero_le _)]
      simp
    exact hle.trans (hbound.trans_eq hF0)
  have hPrefixBound : ∀ (k : ℕ), k ≤ D.length → k ≤ t →
      singleMarkedValFrom T ∅ ≤
        (3 : ℝ) ^ k * FMin ((3 * t - n : ℕ) : ℤ) ((t - k : ℕ) : ℤ) := by
    intro k hkD hkt
    -- Strong induction on `rem = k - r` tracking `shoot.length = r` AND `pathVars.card = r`!
    have hstep : ∀ (rem r : ℕ), r + rem = k → ∀ (shoot : List (List (Fin n)))
        (pathVars : Finset (Fin n)),
        shoot.length = r →
        pathVars.card = r →
        (∀ v ∈ pathVars, v ∈ clausesVars (D.take r)) →
        IsKXTreeAux 3 (buildTransversalTreeAux F sel false (t - r) shoot pathVars)
          pathVars (t - r) →
        (∀ p, IsLeafPath (buildTransversalTreeAux F sel false (t - r) shoot pathVars) p →
          3 * t - n ≤
            shootWeightOfLevels
              (shootLevels (buildTransversalTreeAux F sel false (t - r) shoot pathVars) p)
              (clausesVars (D.take r)).toList +
              (3 * (t - r) -
                shootEdgeCount (buildTransversalTreeAux F sel false (t - r) shoot pathVars) p)) →
        singleMarkedValFrom (buildTransversalTreeAux F sel false (t - r) shoot pathVars)
            (clausesVars (D.take r)) ≤
          (3 : ℝ) ^ rem * FMin ((3 * t - n : ℕ) : ℤ) ((t - k : ℕ) : ℤ) := by
      intro rem
      induction rem with
      | zero =>
        intro r hr shoot pathVars _ _ _ hKX hwt
        have hrk : r = k := by omega
        subst hrk
        simp only [pow_zero, one_mul]
        exact singleMarkedValFrom_le_FMin hKX hwt
      | succ rem ih =>
        intro r hr shoot pathVars hsh_len hcard hpv hKX hwt
        have hr_lt : r < k := by omega
        have hrD : r < D.length := lt_of_lt_of_le hr_lt hkD
        have htd : t - r = (t - (r + 1)) + 1 := by omega
        set c := D.get ⟨r, hrD⟩
        have hc_props := hDsub c (List.get_mem D ⟨r, hrD⟩)
        have hc_disj_prev : Disjoint (clauseVars c) (clausesVars (D.take r)) := by
          rw [Finset.disjoint_left]
          intro v hvc hvprev
          rw [mem_clausesVars_iff] at hvprev
          obtain ⟨c₀, hc₀_take, hvc₀⟩ := hvprev
          obtain ⟨j, hj⟩ := List.get_of_mem hc₀_take
          have hj_lt : j.val < r := lt_of_lt_of_le j.isLt (List.length_take_le r D)
          have hjD : j.val < D.length := lt_trans hj_lt hrD
          have hc₀_eq : D.get ⟨j.val, hjD⟩ = c₀ := by
            rw [← hj, List.get_eq_getElem, List.get_eq_getElem, List.getElem_take]
          have hpw_jr := List.pairwise_iff_get.mp hDpw ⟨j.val, hjD⟩ ⟨r, hrD⟩
            (by simp [Fin.lt_def, hj_lt])
          rw [hc₀_eq] at hpw_jr
          exact Finset.disjoint_left.mp hpw_jr hvc₀ hvc
        have hc_mem_simp : c ∈ simplifyCNF pathVars F := by
          rw [mem_simplifyCNF]
          refine ⟨c, hc_props.1, simplifyClause_eq_self_of_monotone hc_props.2.2.2 ?_⟩
          intro l hl hpvm
          exact Finset.disjoint_left.mp hc_disj_prev
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)) (hpv l.1 hpvm)
        have hsel_eq : sel shoot pathVars (simplifyCNF pathVars F) = some c := by
          unfold sel canonicalDisjointSelector
          have hlt' : shoot.length < D.length := by omega
          simp only [hlt', ↓reduceDIte]
          have hget : D.get ⟨shoot.length, hlt'⟩ = c := by
            simp only [c]; congr 1; exact Fin.ext hsh_len
          rw [hget]
          simp [hc_mem_simp]
        by_cases hnil : [] ∈ simplifyCNF pathVars F
        · have hTleaf :
              buildTransversalTreeAux F sel false (t - r) shoot pathVars = .leaf true := by
            rw [htd, buildTransversalTreeAux_succ]; simp [hnil]
          rw [hTleaf, singleMarkedValFrom_leaf]
          have h1_le : (1 : ℝ) ≤ FMin ((3 * t - n : ℕ) : ℤ) ((t - k : ℕ) : ℤ) :=
            (one_le_L (by omega) (y := 0)).trans (L_le_FMin _ _ 0)
          have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ (rem + 1) := one_le_pow₀ (by norm_num)
          nlinarith
        · set vars := (c.map Prod.fst).dedup
          have hvars_eq : vars = c.map Prod.fst := List.Nodup.dedup hc_props.2.2.1
          have hvars_len : vars.length = 3 := by rw [hvars_eq, List.length_map, hc_props.2.1]
          have hvars_ne : vars ≠ [] := by intro h; rw [h] at hvars_len; simp at hvars_len
          have hnot_empty : vars.isEmpty = false := List.isEmpty_eq_false_iff.mpr hvars_ne
          have hTnode : buildTransversalTreeAux F sel false (t - r) shoot pathVars =
              .node (vars.map fun a ↦
                (a, buildTransversalTreeAux F sel false (t - (r + 1)) (shoot ++ [vars])
                  (insert a pathVars))) := by
            conv_lhs => rw [htd, buildTransversalTreeAux_succ]
            simp only [hnil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsel_eq]
            change (if vars.isEmpty = true then _ else _) = _
            simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte]
            rfl
          set cs := vars.map fun a ↦
            (a, buildTransversalTreeAux F sel false (t - (r + 1)) (shoot ++ [vars])
              (insert a pathVars))
          have hcs_len : cs.length = 3 := by simp [cs, hvars_len]
          have hcs_map : cs.map Prod.fst = vars := by simp [cs, List.map_map, Function.comp_def]
          have htake_succ : clausesVars (D.take (r + 1)) =
              clausesVars (D.take r) ∪ (cs.map Prod.fst).toFinset := by
            rw [List.take_succ_eq_append_getElem hrD, hcs_map, hvars_eq]
            ext x
            simp only [mem_clausesVars_iff, List.mem_append, List.mem_singleton, Finset.mem_union,
              List.mem_toFinset, clauseVars]
            constructor
            · rintro ⟨d, hd | rfl, hxd⟩
              · exact Or.inl ⟨d, hd, hxd⟩
              · exact Or.inr hxd
            · rintro (⟨d, hd, hxd⟩ | hx)
              · exact ⟨d, Or.inl hd, hxd⟩
              · exact ⟨c, Or.inr rfl, hx⟩
          rw [hTnode, singleMarkedValFrom_node]
          have hterm_le : ∀ i : Fin cs.length,
              (if (cs.get i).1 ∈ clausesVars (D.take r) then lam else 1) *
                singleMarkedValFrom (cs.get i).2
                  (clausesVars (D.take r) ∪ (cs.map Prod.fst).toFinset) ≤
                (3 : ℝ) ^ rem * FMin ((3 * t - n : ℕ) : ℤ) ((t - k : ℕ) : ℤ) := by
            intro i
            have ha_vars : (cs.get i).1 ∈ vars := by
              rw [← hcs_map]; exact List.mem_map.mpr ⟨cs.get i, List.get_mem cs i, rfl⟩
            have ha_cv : (cs.get i).1 ∈ clauseVars c := by
              rw [hvars_eq] at ha_vars; exact List.mem_toFinset.mpr ha_vars
            have ha_not_seen : (cs.get i).1 ∉ clausesVars (D.take r) :=
              Finset.disjoint_left.mp hc_disj_prev ha_cv
            simp only [ha_not_seen, ↓reduceIte, one_mul, ← htake_succ]
            have hget_eq : cs.get i = (vars.get (i.cast (by simp [cs])),
                buildTransversalTreeAux F sel false (t - (r + 1)) (shoot ++ [vars])
                  (insert (vars.get (i.cast (by simp [cs]))) pathVars)) := by
              simp [cs]
            have ha_not_pv : (cs.get i).1 ∉ pathVars := fun hpvm ↦ ha_not_seen (hpv _ hpvm)
            have hKX' :
                IsKXTreeAux 3 (cs.get i).2 (insert (cs.get i).1 pathVars) (t - (r + 1)) := by
              rw [hTnode, isKXTreeAux_node] at hKX
              have hsub := (hKX.2.2.2.2 _ (List.get_mem cs i)).2
              rwa [show t - r - 1 = t - (r + 1) by omega] at hsub
            have hwt' : ∀ q, IsLeafPath (cs.get i).2 q →
                3 * t - n ≤
                  shootWeightOfLevels (shootLevels (cs.get i).2 q)
                    (clausesVars (D.take (r + 1))).toList +
                    (3 * (t - (r + 1)) - shootEdgeCount (cs.get i).2 q) := by
              intro q hq
              have hleaf_full : IsLeafPath (.node cs) (i.val :: q) := ⟨i.isLt, hq⟩
              have hwq := hwt (i.val :: q) (hTnode ▸ hleaf_full)
              rw [hTnode] at hwq
              have hsh_eq : shootLevels (.node cs) (i.val :: q) =
                  vars :: shootLevels (cs.get i).2 q := by
                simp [shootLevels_node_cons, i.isLt, ↓reduceDIte, hcs_map]
              have hcnt0 :
                  (vars.countP fun a ↦ decide (a ∈ (clausesVars (D.take r)).toList)) = 0 := by
                rw [List.countP_eq_zero]
                intro a ha
                simp only [Finset.mem_toList, decide_eq_true_eq]
                exact Finset.disjoint_left.mp hc_disj_prev
                  (List.mem_toFinset.mpr (hvars_eq ▸ ha))
              have hwt_eq : shootWeightOfLevels (shootLevels (.node cs) (i.val :: q))
                  (clausesVars (D.take r)).toList =
                  shootWeightOfLevels (shootLevels (cs.get i).2 q)
                    (clausesVars (D.take (r + 1))).toList := by
                rw [hsh_eq, shootWeightOfLevels_cons, hcnt0, zero_add]
                refine shootWeightOfLevels_eq_of_toFinset _ ?_
                rw [htake_succ, hcs_map]
                ext x; simp [or_comm]
              have hedge_eq : shootEdgeCount (.node cs) (i.val :: q) =
                  3 + shootEdgeCount (cs.get i).2 q := by
                rw [shootEdgeCount_eq, shootEdgeCount_eq, hsh_eq, List.map_cons, List.sum_cons,
                  hvars_len]
              rw [hwt_eq, hedge_eq] at hwq
              omega
            have hih := ih (r + 1) (by omega) (shoot ++ [vars]) (insert (cs.get i).1 pathVars)
              (by simp [hsh_len])
              (by rw [Finset.card_insert_of_notMem ha_not_pv, hcard])
              (fun v hv ↦ by
                rw [htake_succ, hcs_map]
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha_vars)
                · exact Finset.mem_union_left _ (hpv v hv'))
            have hsub_eq : (cs.get i).2 = buildTransversalTreeAux F sel false (t - (r + 1))
                (shoot ++ [vars]) (insert (cs.get i).1 pathVars) := by
              rw [hget_eq]
            rw [hsub_eq] at hKX' hwt' ⊢
            exact hih hKX' hwt'
          calc
            ∑ i : Fin cs.length,
                (if (cs.get i).1 ∈ clausesVars (D.take r) then lam else 1) *
                  singleMarkedValFrom (cs.get i).2
                    (clausesVars (D.take r) ∪ (cs.map Prod.fst).toFinset)
              ≤ ∑ _i : Fin cs.length,
                  (3 : ℝ) ^ rem * FMin ((3 * t - n : ℕ) : ℤ) ((t - k : ℕ) : ℤ) :=
                Finset.sum_le_sum fun i _ ↦ hterm_le i
            _ = (3 : ℝ) ^ (rem + 1) * FMin ((3 * t - n : ℕ) : ℤ) ((t - k : ℕ) : ℤ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcs_len, nsmul_eq_mul,
                  Nat.cast_ofNat, pow_succ]
                ring
    have hD0 : clausesVars ([] : List (Clause (Fin n))) = ∅ := by simp [clausesVars]
    have hbase := hstep k 0 (by omega) [] ∅ rfl rfl (by simp) hTrTree.1 (by
      intro p hp
      rw [List.take_zero, hD0]
      have hbound := shootEdgeCount_le_shootWeight_add hTrTree.1 (ValidPath.of_isLeafPath hp)
      rw [Fintype.card_fin] at hbound
      change shootEdgeCount (buildTransversalTreeAux F sel false t [] ∅) p ≤
        shootWeight (buildTransversalTreeAux F sel false t [] ∅) p + n at hbound
      rw [shootWeight_eq] at hbound
      simp only [Finset.toList_empty, Nat.sub_zero]
      omega)
    simpa [List.take_zero, hD0, T, buildTransversalTree_eq, t] using hbase
  refine ⟨hTrTree, hReg, fun _ ↦ hTriv, ?_, ?_⟩
  · intro ht_lo
    have h1 := treeSurvivalVal_le_singleMarkedSurvivalVal T hTrTree.1
    rw [singleMarkedSurvivalVal_eq_singleMarkedValFrom] at h1
    have h2 := hPrefixBound D.length le_rfl hm_le_t
    have hw3d : 3 * t - n ≤ 3 * (t - D.length) := by omega
    rw [FMin_eq_mPrimeFormula hw3d, mPrimeFormula_eq_mPrimeReal hw3d] at h2
    have h3 : (3 : ℝ) ^ D.length * mPrimeReal ((3 * t - n : ℕ) : ℝ) ((t - D.length : ℕ) : ℝ) ≤
        (3 : ℝ) ^ ((t : ℝ) / 3) * mPrimeReal ((3 * t - n : ℕ) : ℝ) (2 * (t : ℝ) / 3) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hm_le_t]
      refine pow_three_mul_mPrimeReal_le (Nat.cast_nonneg _) ?_ ?_
      · have : (t : ℝ) ≤ 3 * (D.length : ℝ) := by exact_mod_cast hm_ge
        linarith
      · rw [← Nat.cast_sub hm_le_t]; exact_mod_cast hw3d
    exact h1.trans (h2.trans h3)
  · intro ht_lo hdiv3
    have h1 := treeSurvivalVal_le_singleMarkedSurvivalVal T hTrTree.1
    rw [singleMarkedSurvivalVal_eq_singleMarkedValFrom] at h1
    have hkD : t / 3 ≤ D.length := by omega
    have hkt : t / 3 ≤ t := by omega
    have h2 := hPrefixBound (t / 3) hkD hkt
    have h2t3 : t - t / 3 = 2 * (t / 3) := by omega
    have hw3d : 3 * t - n ≤ 3 * (2 * (t / 3)) := by omega
    rw [h2t3, FMin_eq_mPrimeFormula hw3d, ← MPrime_eq_mPrimeFormula hw3d] at h2
    exact h1.trans h2

/-- **Monotone case of Theorem 1 (`sections/monotone.tex:289-326`)**:
For every satisfiable uniform monotone 3-CNF `F` over `Fin n` with `t = τ(F) ≤ n / 2`, the
canonical transversal tree `T` achieves the explicit exponential bounds of Theorem 1 (and exact
`(8 + 5 * √3)^(n/6) < 1.5982^n` at `t = n / 2`). -/
theorem monotone_theorem1 {n : ℕ} {F : CNF (Fin n)} (hUnif : IsUniformKCNF 3 F)
    (hMono : IsMonotoneCNF F) (hSat : F.Satisfiable)
    (ht_hi : 2 * transversalNumber F ≤ n) :
    let T := buildTransversalTree F (canonicalDisjointSelector (greedyDisjointWidth3 F))
    IsTransversalTree 3 F T ∧
    (transversalNumber F ≤ n / 3 →
      (numMinTransversals F : ℝ) ≤ expectedLeavesVisited T ∧
      expectedLeavesVisited T ≤ (3 : ℝ) ^ transversalNumber F) ∧
    (n ≤ 3 * transversalNumber F → 7 * transversalNumber F ≤ 3 * n →
      (numMinTransversals F : ℝ) ≤ expectedLeavesVisited T ∧
      expectedLeavesVisited T ≤ (1.164 : ℝ) ^ n * (1.9023 : ℝ) ^ transversalNumber F) ∧
    (3 * n ≤ 7 * transversalNumber F →
      (numMinTransversals F : ℝ) ≤ expectedLeavesVisited T ∧
      expectedLeavesVisited T ≤ (1.1962 : ℝ) ^ n * (1.7851 : ℝ) ^ transversalNumber F) ∧
    (2 * transversalNumber F = n →
      (numMinTransversals F : ℝ) ≤ expectedLeavesVisited T ∧
      expectedLeavesVisited T ≤ ((8 + 5 * Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ n ∧
      expectedLeavesVisited T ≤ (1.5982 : ℝ) ^ n) := by
  obtain ⟨hTrTree, _, hCase1, hPess, _⟩ := monotone_pess_ntran hUnif hMono hSat
  set T := buildTransversalTree F (canonicalDisjointSelector (greedyDisjointWidth3 F))
  have hExp : expectedLeavesVisited T = treeSurvivalVal T :=
    expectedLeavesVisited_eq_treeSurvivalVal T
  have hNum : (numMinTransversals F : ℝ) ≤ expectedLeavesVisited T := by
    rw [hExp]; exact numMinTransversals_le_treeSurvivalVal hTrTree
  refine ⟨hTrTree, fun h1 ↦ ⟨hNum, by rw [hExp]; exact hCase1 h1⟩, ?_, ?_, ?_⟩
  · intro hlo hhi
    exact ⟨hNum, by rw [hExp]; exact (hPess hlo).trans (monotone_bound_case2_numeric hlo hhi)⟩
  · intro hlo
    have hge : n ≤ 3 * transversalNumber F := by omega
    exact ⟨hNum, by rw [hExp]; exact (hPess hge).trans (monotone_bound_case3_numeric hlo ht_hi)⟩
  · intro heq
    have hge : n ≤ 3 * transversalNumber F := by omega
    have hm_sub : 3 * transversalNumber F - n = transversalNumber F := by omega
    have hbound := hPess hge
    rw [hm_sub, monotone_bound_at_half_exact, heq] at hbound
    refine ⟨hNum, by rw [hExp]; exact hbound, ?_⟩
    rw [hExp]
    refine hbound.trans (pow_le_pow_left₀ ?_ enum3_half_base_bounds.2.le n)
    positivity

end MonotoneMain

end Papers.arxiv_2403_09134
