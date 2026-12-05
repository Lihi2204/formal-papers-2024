module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives
public import Papers.arxiv_2401_02897.StripRed
public import Papers.arxiv_2401_02897.StripTree
public import Papers.arxiv_2401_02897.StripSweepOps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strip Separation with Blue Outliers (Theorem 5.2) and Both Outliers (Theorem 5.3)

This module proves **Theorem 5.2 (`main.tex:606-608`)** and **Theorem 5.3 (`thm:opt_strip`,
`main.tex:690-693`)** via a unified `O(n^2 log n)` vertical sweep (`stripSweepM`) over the dual
arrangement `A(B^* ∪ R^*)`, backed by `SweepTree` (`StripTree.lean`) and `StripSweepOps.lean`.

## Main definitions

- `stripSweepM`: unified `O(n^2 log n)` weighted strip-outlier optimization algorithm in `TimeM ℕ`.
- `stripBlueOutliersM`, `stripBothOutliersM`: specializations for Theorems 5.2 and 5.3.

## Main results

- `stripSweepM_spec`: exact optimality and `O(n^2 log n)` tick bound for any red weight `wR`.
- `thm_strip_blue_outliers`: **Theorem 5.2 (`main.tex:606-608`)**.
- `thm_opt_strip`: **Theorem 5.3 (`thm:opt_strip`, `main.tex:690-693`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Tree-Cost Exactness on a Merged Sweep State -/

/-- Exactness of `treePairCost` on a merged `SweepTree` at sweep coordinate `x`: for any active
slots `i ≤ j`, `treePairCost wR t 0 N i j = kB B S.region + wR * kR R S.region` where
`S` is the non-vertical strip at slope `x` bounded by dual `y`-values `slotY i ≤ slotY j`. -/
private lemma treePairCost_eq_weighted_outliers {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup) (hgp : GeneralPosition B.toFinset R.toFinset)
    (wR : ℕ) {order posOf : Array ℕ} {x : ℝ} {t : SweepTree}
    (hperm : IsPermPair (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.size
      order posOf)
    (hord : OrderedBy (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
      order (BeforeAt x))
    (hleaves : ∀ p, p < (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.size →
      t.getLeaf p =
        if decProp (MergedAt (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
            order x p) then
          mergedLeaf (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray order p
        else if decProp (0 < p ∧ MergedAt
            (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray order x (p - 1)) then
          SweepLeaf.inactive
        else
          singleLeaf (isBlueOf (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
            (atIdx order p)))
    {i j : ℕ} (hij : i ≤ j)
    (hjN : j < (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray.size)
    (hactI : (t.getLeaf i).active = true) (hactJ : (t.getLeaf j).active = true) :
    let tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
    let yLo := slotY tagged order x i
    let yHi := slotY tagged order x j
    ∃ (hle : yLo ≤ yHi),
      let S : Strip := ⟨primalLine (x, yHi), primalLine (x, yLo), ⟨rfl, by linarith⟩⟩
      treePairCost wR t 0 tagged.size i j =
        kB B.toFinset S.region + wR * kR R.toFinset S.region := by
  set tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
  set M := MergedAt tagged order x
  set yLo := slotY tagged order x i
  set yHi := slotY tagged order x j
  have hiN : i < tagged.size := by omega
  have hdisjM : ∀ k, M k → ¬ M (k + 1) :=
    (crossing_pair_adjacent hBnd hRnd hgp hperm hord).1
  have hmonoY : ∀ a b, a ≤ b → b < tagged.size →
      slotY tagged order x a ≤ slotY tagged order x b := by
    intro a b hab hb
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact beforeAt_le_dualEval (hord a b hlt hb)
    · exact le_rfl
  have hle : yLo ≤ yHi := hmonoY i j hij hjN
  refine ⟨hle, ?_⟩
  let S : Strip := ⟨primalLine (x, yHi), primalLine (x, yLo), ⟨rfl, by linarith⟩⟩
  have hnotPrev : ∀ s, s < tagged.size → (t.getLeaf s).active = true → ¬ (0 < s ∧ M (s - 1)) := by
    intro s hs hact hprev
    have hMs : ¬ M s := fun hms ↦ by
      have heq : s - 1 + 1 = s := by omega
      exact hdisjM (s - 1) hprev.2 (heq ▸ hms)
    rw [hleaves s hs] at hact
    simp [M, hMs, hprev] at hact
  have hnotPrevI := hnotPrev i hiN hactI
  have hnotPrevJ := hnotPrev j hjN hactJ
  have hlt_iff_left_gen : ∀ s, s < tagged.size → ¬ (0 < s ∧ M (s - 1)) →
      ∀ k, k < tagged.size → (k < s ↔ slotY tagged order x k < slotY tagged order x s) := by
    intro s hs hnpS k hk
    constructor
    · intro hks
      have hle_ks := hmonoY k s (le_of_lt hks) hs
      refine lt_of_le_of_ne hle_ks (fun heq ↦ hnpS ⟨by omega, by omega, ?_⟩)
      have hs1 : s - 1 + 1 = s := by omega
      rw [hs1]
      have hle1 := hmonoY k (s - 1) (by omega) (by omega)
      have hle2 := hmonoY (s - 1) s (by omega) hs
      linarith
    · intro hlt
      by_contra hge
      have := hmonoY s k (by omega) hk
      linarith
  have hlt_iff_right : ∀ s, s < tagged.size →
      ∀ k, k < tagged.size → ¬ (0 < k ∧ M (k - 1)) →
        (s < k ↔ slotY tagged order x s < slotY tagged order x k) := by
    intro s hs k hk hnk
    exact hlt_iff_left_gen k hk hnk s hs
  have hsumB_transfer : ∀ (a b : ℕ) (P : ℝ → Prop), a ≤ b → b ≤ tagged.size →
      (∀ k, k < tagged.size → ¬ (0 < k ∧ M (k - 1)) →
        ((a ≤ k ∧ k < b) ↔ P (slotY tagged order x k))) →
      treeSumB t a b = (Finset.range tagged.size).sum (fun k ↦
        if decProp (P (slotY tagged order x k)) then
          (if isBlueOf tagged (atIdx order k) then 1 else 0)
        else 0) := by
    intro a b P hab hb hiff
    have hIco : treeSumB t a b = (Finset.range tagged.size).sum (fun k ↦
        if a ≤ k ∧ k < b then (t.getLeaf k).nB else 0) := by
      simp only [treeSumB_eq_sum, ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hIco]
    refine sum_range_paired_eq tagged.size M _ _ hdisjM (fun k hk ↦ hk.1) (fun k hk ↦ ?_)
      (fun k hk hnk hnp ↦ ?_)
    · have hk1 := hk.1
      have hkN : k < tagged.size := by omega
      have hnpk : ¬ (0 < k ∧ M (k - 1)) := by
        rintro ⟨hk0, hMm⟩
        have heq : k - 1 + 1 = k := by omega
        exact hdisjM (k - 1) hMm (heq ▸ hk)
      have h1 : (t.getLeaf k).nB = (if isBlueOf tagged (atIdx order k) then 1 else 0) +
          (if isBlueOf tagged (atIdx order (k + 1)) then 1 else 0) := by
        rw [hleaves k hkN]; simp [M, hk, mergedLeaf_nB]
      have h2 : (t.getLeaf (k + 1)).nB = 0 := by
        have hnk1 : ¬ M (k + 1) := hdisjM k hk
        rw [hleaves (k + 1) hk.1]
        simp [M, hnk1, hk]
      have hPk : (a ≤ k ∧ k < b) ↔ P (slotY tagged order x k) := hiff k hkN hnpk
      have hPk1 : P (slotY tagged order x (k + 1)) ↔ P (slotY tagged order x k) := by rw [hk.2]
      by_cases hP : P (slotY tagged order x k)
      · simp [hPk.mpr hP, hPk1.mpr hP, h1, h2, hP]
      · simp [mt hPk.mp hP, mt hPk1.mp hP, h2, hP]
    · have h1 : (t.getLeaf k).nB = if isBlueOf tagged (atIdx order k) then 1 else 0 := by
        rw [hleaves k hk]; simp [M, hnk, hnp, singleLeaf_eq_ite]; split_ifs <;> rfl
      have hPk : (a ≤ k ∧ k < b) ↔ P (slotY tagged order x k) := hiff k hk hnp
      by_cases hP : P (slotY tagged order x k)
      · simp [hPk.mpr hP, h1, hP]
      · simp [mt hPk.mp hP, hP]
  have hsumR_transfer : ∀ (a b : ℕ) (P : ℝ → Prop), a ≤ b → b ≤ tagged.size →
      (∀ k, k < tagged.size → ¬ (0 < k ∧ M (k - 1)) →
        ((a ≤ k ∧ k < b) ↔ P (slotY tagged order x k))) →
      treeSumR t a b = (Finset.range tagged.size).sum (fun k ↦
        if decProp (P (slotY tagged order x k)) then
          (if isBlueOf tagged (atIdx order k) then 0 else 1)
        else 0) := by
    intro a b P hab hb hiff
    have hIco : treeSumR t a b = (Finset.range tagged.size).sum (fun k ↦
        if a ≤ k ∧ k < b then (t.getLeaf k).nR else 0) := by
      simp only [treeSumR_eq_sum, ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hIco]
    refine sum_range_paired_eq tagged.size M _ _ hdisjM (fun k hk ↦ hk.1) (fun k hk ↦ ?_)
      (fun k hk hnk hnp ↦ ?_)
    · have hk1 := hk.1
      have hkN : k < tagged.size := by omega
      have hnpk : ¬ (0 < k ∧ M (k - 1)) := by
        rintro ⟨hk0, hMm⟩
        have heq : k - 1 + 1 = k := by omega
        exact hdisjM (k - 1) hMm (heq ▸ hk)
      have h1 : (t.getLeaf k).nR = (if isBlueOf tagged (atIdx order k) then 0 else 1) +
          (if isBlueOf tagged (atIdx order (k + 1)) then 0 else 1) := by
        rw [hleaves k hkN]; simp [M, hk, mergedLeaf_nR]
      have h2 : (t.getLeaf (k + 1)).nR = 0 := by
        have hnk1 : ¬ M (k + 1) := hdisjM k hk
        rw [hleaves (k + 1) hk.1]
        simp [M, hnk1, hk]
      have hPk : (a ≤ k ∧ k < b) ↔ P (slotY tagged order x k) := hiff k hkN hnpk
      have hPk1 : P (slotY tagged order x (k + 1)) ↔ P (slotY tagged order x k) := by rw [hk.2]
      by_cases hP : P (slotY tagged order x k)
      · simp [hPk.mpr hP, hPk1.mpr hP, h1, h2, hP]
      · simp [mt hPk.mp hP, mt hPk1.mp hP, h2, hP]
    · have h1 : (t.getLeaf k).nR = if isBlueOf tagged (atIdx order k) then 0 else 1 := by
        rw [hleaves k hk]; simp [M, hnk, hnp, singleLeaf_eq_ite]; split_ifs <;> rfl
      have hPk : (a ≤ k ∧ k < b) ↔ P (slotY tagged order x k) := hiff k hk hnp
      by_cases hP : P (slotY tagged order x k)
      · simp [hPk.mpr hP, h1, hP]
      · simp [mt hPk.mp hP, hP]
  have hB1 : treeSumB t 0 i = (Finset.range tagged.size).sum (fun k ↦
      if decProp (slotY tagged order x k < yLo) then
        (if isBlueOf tagged (atIdx order k) then 1 else 0)
      else 0) :=
    hsumB_transfer 0 i (· < yLo) (Nat.zero_le _) (le_of_lt hiN)
      (fun k hk _ ↦ by simpa [yLo] using hlt_iff_left_gen i hiN hnotPrevI k hk)
  have hB2 : treeSumB t (j + 1) tagged.size = (Finset.range tagged.size).sum (fun k ↦
      if decProp (yHi < slotY tagged order x k) then
        (if isBlueOf tagged (atIdx order k) then 1 else 0)
      else 0) :=
    hsumB_transfer (j + 1) tagged.size (yHi < ·) (by omega) le_rfl
      (fun k hk hnp ↦ by
        have h := hlt_iff_right j hjN k hk hnp
        constructor
        · intro ⟨h1, _⟩; exact h.mp (by omega)
        · intro hlt; exact ⟨by have := h.mpr hlt; omega, hk⟩)
  have hRmid : treeSumR t (i + 1) j = (Finset.range tagged.size).sum (fun k ↦
      if decProp (yLo < slotY tagged order x k ∧ slotY tagged order x k < yHi) then
        (if isBlueOf tagged (atIdx order k) then 0 else 1)
      else 0) := by
    by_cases heq : i = j
    · subst heq
      have hL : treeSumR t (i + 1) i = 0 := by simp [treeSumR_eq_sum]
      rw [hL]
      symm
      apply Finset.sum_eq_zero
      intro k _
      have hnot : ¬ (yLo < slotY tagged order x k ∧ slotY tagged order x k < yHi) := by
        intro h; dsimp only [yLo, yHi] at h; linarith
      simp [hnot]
    · have hij' : i + 1 ≤ j := by omega
      refine hsumR_transfer (i + 1) j (fun y ↦ yLo < y ∧ y < yHi) hij' (le_of_lt hjN)
        (fun k hk hnp ↦ ?_)
      have h1 := hlt_iff_right i hiN k hk hnp
      have h2 := hlt_iff_left_gen j hjN hnotPrevJ k hk
      constructor
      · intro ⟨ha, hb⟩; exact ⟨h1.mp (by omega), h2.mp hb⟩
      · intro ⟨ha, hb⟩; exact ⟨by have := h1.mpr ha; omega, h2.mpr hb⟩
  have hreindex : ∀ (f : ℕ → ℕ),
      (Finset.range tagged.size).sum (fun k ↦ f (atIdx order k)) =
      (Finset.range tagged.size).sum f := by
    intro f
    refine Finset.sum_nbij' (fun k ↦ atIdx order k) (fun id ↦ atIdx posOf id) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; exact (hperm.2.2.1 k hk).1
    · intro id hid; rw [Finset.mem_range] at hid ⊢; exact (hperm.2.2.2 id hid).1
    · intro k hk; rw [Finset.mem_range] at hk; exact (hperm.2.2.1 k hk).2
    · intro id hid; rw [Finset.mem_range] at hid; exact (hperm.2.2.2 id hid).2
    · intro _ _; rfl
  have hBtot : treeSumB t 0 i + treeSumB t (j + 1) tagged.size = kB B.toFinset S.region := by
    rw [hB1, hB2, ← Finset.sum_add_distrib]
    have hcomb : (Finset.range tagged.size).sum (fun k ↦
        (if decProp (slotY tagged order x k < yLo) then
          (if isBlueOf tagged (atIdx order k) then 1 else 0) else 0) +
        (if decProp (yHi < slotY tagged order x k) then
          (if isBlueOf tagged (atIdx order k) then 1 else 0) else 0)) =
        (Finset.range tagged.size).sum (fun k ↦
          if decProp (ptOf tagged (atIdx order k) ∉ S.region) then
            (if isBlueOf tagged (atIdx order k) then 1 else 0)
          else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      have hmem : ptOf tagged (atIdx order k) ∉ S.region ↔
          slotY tagged order x k < yLo ∨ yHi < slotY tagged order x k := by
        simp only [S, Strip.region_eq_inter, Set.mem_inter_iff, mem_primal_upperHalf_iff_dual,
          mem_primal_lowerHalf_iff_dual, slotY_eq_dualEval, not_and_or, not_le, or_comm]
      by_cases h1 : slotY tagged order x k < yLo
      · have h2 : ¬ (yHi < slotY tagged order x k) := by linarith
        simp [h1, h2, hmem.mpr (Or.inl h1)]
      · by_cases h2 : yHi < slotY tagged order x k
        · simp [h1, h2, hmem.mpr (Or.inr h2)]
        · have hn : ¬ (ptOf tagged (atIdx order k) ∉ S.region) := fun hm ↦ by
            rcases hmem.mp hm with ha | hb
            · exact h1 ha
            · exact h2 hb
          simp [h1, h2, hn]
    rw [hcomb]
    have hre := hreindex (fun id ↦ if decProp (ptOf tagged id ∉ S.region) then
      (if isBlueOf tagged id then 1 else 0) else 0)
    rw [hre, tagged_sum_blue_eq_card hBnd (fun p ↦ p ∉ S.region)]
    rw [kB_eq_card]
    congr 1; ext p; simp [mem_blueOutliers_of_isClosed S.isClosed_region]
  have hRtot : treeSumR t (i + 1) j = kR R.toFinset S.region := by
    rw [hRmid]
    have hcomb : (Finset.range tagged.size).sum (fun k ↦
        if decProp (yLo < slotY tagged order x k ∧ slotY tagged order x k < yHi) then
          (if isBlueOf tagged (atIdx order k) then 0 else 1) else 0) =
        (Finset.range tagged.size).sum (fun k ↦
          if decProp (ptOf tagged (atIdx order k) ∈ interior S.region) then
            (if isBlueOf tagged (atIdx order k) then 0 else 1) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      have hmem : ptOf tagged (atIdx order k) ∈ interior S.region ↔
          yLo < slotY tagged order x k ∧ slotY tagged order x k < yHi := by
        rw [S.interior_region]
        simp only [S, Set.mem_inter_iff, mem_primal_openUpperHalf_iff_dual,
          mem_primal_openLowerHalf_iff_dual, slotY_eq_dualEval, and_comm]
      by_cases h : yLo < slotY tagged order x k ∧ slotY tagged order x k < yHi
      · simp [h, hmem.mpr h]
      · simp [h, mt hmem.mp h]
    rw [hcomb]
    have hre := hreindex (fun id ↦ if decProp (ptOf tagged id ∈ interior S.region) then
      (if isBlueOf tagged id then 0 else 1) else 0)
    rw [hre, tagged_sum_red_eq_card hRnd (fun p ↦ p ∈ interior S.region), kR_eq_card]
    congr 1; ext p; simp [mem_redOutliers]
  dsimp only
  simp only [treePairCost_eq_add]
  have hS_goal :
      ({ lower := primalLine (x, slotY tagged order x j),
         upper := primalLine (x, slotY tagged order x i),
         belowParallel := ⟨rfl, by linarith⟩ } : Strip) = S := rfl
  rw [hS_goal, hRtot]
  omega

/-! ### Section 2: Batch Sweep Loop and Unified Algorithm -/

/-- Helper constructing the non-vertical strip at slope `x` with dual endpoints `yLo ≤ yHi`. -/
private def dualStrip (x yLo yHi : ℝ) (hle : yLo ≤ yHi) : Strip :=
  ⟨primalLine (x, yHi), primalLine (x, yLo), ⟨rfl, by linarith⟩⟩

/-- Updates the running best `(cost, strip)` with a candidate `(c, S)`. -/
private def updateBest (best : Option (ℕ × Strip)) (c : ℕ) (S : Strip) : Option (ℕ × Strip) :=
  match best with
  | none => some (c, S)
  | some (c0, S0) => if c < c0 then some (c, S) else some (c0, S0)

/-- Constructs the strip corresponding to slot indices `(i, j)` at slope `x`. -/
private noncomputable def stripFromSlots (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ)
    (x : ℝ) (i j : ℕ) : Strip :=
  let yLo := slotY tagged order x i
  let yHi := slotY tagged order x j
  if h : yLo ≤ yHi then dualStrip x yLo yHi h else defaultStrip

/-- Main sweep loop over strictly increasing crossing batches `(x_t, pairs_t)`. -/
private noncomputable def stripSweepLoopM (wR : ℕ) (tagged : Array (Bool × ℝ × ℝ)) :
    List (ℝ × List (ℕ × ℕ)) → Array ℕ → Array ℕ → SweepTree → Option (ℕ × Strip) →
      TimeM ℕ (Option (ℕ × Strip))
  | [], _, _, _, best => pure best
  | (x, pairs) :: rest, order, posOf, tree, best => do
    tick1
    let treeMerged ← mergePairsM wR tagged order posOf pairs tree
    let best' :=
      match treeMerged.summary.bestPair with
      | some (c, i, j) => updateBest best c (stripFromSlots tagged order x i j)
      | none => best
    let resSwap ← swapRestorePairsM wR tagged pairs order posOf treeMerged
    stripSweepLoopM wR tagged rest resSwap.1 resSwap.2.1 resSwap.2.2 best'

/-- Master loop invariant for `stripSweepLoopM`. -/
private lemma stripSweepLoopM_spec {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup) (hgp : GeneralPosition B.toFinset R.toFinset)
    (wR : ℕ) (batches : List (ℝ × List (ℕ × ℕ)))
    (order posOf : Array ℕ) (tree : SweepTree) (best : Option (ℕ × Strip)) :
    let tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
    IsPermPair tagged.size order posOf →
    tree.Valid wR 0 tagged.size →
    LeavesBase tagged order tree →
    batches.Pairwise (fun a b ↦ a.1 < b.1) →
    (∀ b ∈ batches, b.2.Nodup) →
    (∀ b ∈ batches, ∀ pr ∈ b.2,
      pr.1 < pr.2 ∧ pr.2 < tagged.size ∧ crossX (ptOf tagged pr.1) (ptOf tagged pr.2) = b.1) →
    (∀ b ∈ batches, ∀ id1 id2, id1 < id2 → id2 < tagged.size →
      crossX (ptOf tagged id1) (ptOf tagged id2) = b.1 → (id1, id2) ∈ b.2) →
    (∀ b1 b2, b1 ∈ batches → b2 ∈ batches →
      ∀ id1 id2, id1 < id2 → id2 < tagged.size →
      b1.1 < crossX (ptOf tagged id1) (ptOf tagged id2) →
      crossX (ptOf tagged id1) (ptOf tagged id2) < b2.1 →
      ∃ bm ∈ batches, bm.1 = crossX (ptOf tagged id1) (ptOf tagged id2)) →
    (∀ hd tl, batches = hd :: tl → OrderedBy tagged order (BeforeAt hd.1)) →
    (∀ c S, best = some (c, S) →
      c = kB B.toFinset S.region + wR * kR R.toFinset S.region) →
    let res := (stripSweepLoopM wR tagged batches order posOf tree best).ret
    (∀ c S, res = some (c, S) →
      c = kB B.toFinset S.region + wR * kR R.toFinset S.region) ∧
    (∀ c0 S0, best = some (c0, S0) → ∃ c S, res = some (c, S) ∧ c ≤ c0) ∧
    (∀ b ∈ batches, ∀ id_u id_v, id_u < tagged.size → id_v < tagged.size →
      ∀ (huv : dualEval (ptOf tagged id_u) b.1 ≤ dualEval (ptOf tagged id_v) b.1),
      ∃ c S, res = some (c, S) ∧
        let S_uv : Strip := dualStrip b.1 (dualEval (ptOf tagged id_u) b.1)
          (dualEval (ptOf tagged id_v) b.1) huv
        c ≤ kB B.toFinset S_uv.region + wR * kR R.toFinset S_uv.region) ∧
    (stripSweepLoopM wR tagged batches order posOf tree best).time ≤
      (batches.map (fun b ↦ b.2.length)).sum * (4 * tree.height + 10) + batches.length := by
  dsimp only
  set tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
  induction batches generalizing order posOf tree best with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ hbest
    simp only [stripSweepLoopM, TimeM.ret_pure, TimeM.time_pure, List.map_nil, List.sum_nil,
      List.length_nil, zero_mul, add_zero]
    exact ⟨hbest, fun c0 S0 h ↦ ⟨c0, S0, h, le_rfl⟩, fun _ hb ↦ by simp at hb, le_rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨x, pairs⟩
    intro hperm hv hbase hpw hnd_b hmem_b hcomp_b hbetween hord_hd hbest
    have hord : OrderedBy tagged order (BeforeAt x) := hord_hd (x, pairs) tl rfl
    have hpw' := List.pairwise_cons.mp hpw
    have hnd_p : pairs.Nodup := hnd_b (x, pairs) (by simp)
    have hadj_all := crossing_pair_adjacent hBnd hRnd hgp hperm hord
    have hdisjM : ∀ k, MergedAt tagged order x k → ¬ MergedAt tagged order x (k + 1) := hadj_all.1
    have hpair_props : ∀ pr ∈ pairs,
        pr.1 < tagged.size ∧ pr.2 < tagged.size ∧
        min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 < tagged.size ∧
        max (atIdx posOf pr.1) (atIdx posOf pr.2) =
          min (atIdx posOf pr.1) (atIdx posOf pr.2) + 1 ∧
        MergedAt tagged order x (min (atIdx posOf pr.1) (atIdx posOf pr.2)) := by
      intro pr hpr
      have hm := hmem_b (x, pairs) (by simp) pr hpr
      have ha := hadj_all.2 pr.1 pr.2 hm.1 hm.2.1 hm.2.2
      exact ⟨by omega, hm.2.1, ha.2.1, ha.1, ha.2.2.1⟩
    have hsep_p : ∀ pr1 ∈ pairs, ∀ pr2 ∈ pairs, pr1 ≠ pr2 →
        let a := min (atIdx posOf pr1.1) (atIdx posOf pr1.2)
        let b := min (atIdx posOf pr2.1) (atIdx posOf pr2.2)
        a + 1 < b ∨ b + 1 < a := by
      intro pr1 h1 pr2 h2 hne
      have hm1 := hmem_b (x, pairs) (by simp) pr1 h1
      have hm2 := hmem_b (x, pairs) (by simp) pr2 h2
      have ha1 := hadj_all.2 pr1.1 pr1.2 hm1.1 hm1.2.1 hm1.2.2
      have ha2 := hadj_all.2 pr2.1 pr2.2 hm2.1 hm2.2.1 hm2.2.2
      set a := min (atIdx posOf pr1.1) (atIdx posOf pr1.2)
      set b := min (atIdx posOf pr2.1) (atIdx posOf pr2.2)
      have hne_ab : a ≠ b := by
        intro heq
        have hor1 : (atIdx order a = pr1.1 ∧ atIdx order (a + 1) = pr1.2) ∨
            (atIdx order a = pr1.2 ∧ atIdx order (a + 1) = pr1.1) := ha1.2.2.2
        have hor2 : (atIdx order b = pr2.1 ∧ atIdx order (b + 1) = pr2.2) ∨
            (atIdx order b = pr2.2 ∧ atIdx order (b + 1) = pr2.1) := ha2.2.2.2
        rw [← heq] at hor2
        rcases hor1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hor2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
        · exact hne (Prod.ext (hu1.symm.trans hu2) (hv1.symm.trans hv2))
        · have h1e : pr1.1 = pr2.2 := hu1.symm.trans hu2
          have h2e : pr1.2 = pr2.1 := hv1.symm.trans hv2
          omega
        · have h1e : pr1.2 = pr2.1 := hu1.symm.trans hu2
          have h2e : pr1.1 = pr2.2 := hv1.symm.trans hv2
          omega
        · exact hne (Prod.ext (hv1.symm.trans hv2) (hu1.symm.trans hu2))
      have hne_a1 : a + 1 ≠ b := fun heq ↦ hdisjM a ha1.2.2.1 (heq ▸ ha2.2.2.1)
      have hne_b1 : b + 1 ≠ a := fun heq ↦ hdisjM b ha2.2.2.1 (heq ▸ ha1.2.2.1)
      omega
    have hinPair_iff : ∀ p, InPairSlots posOf pairs p ↔ MergedAt tagged order x p := by
      intro p
      constructor
      · rintro ⟨pr, hpr, rfl⟩; exact (hpair_props pr hpr).2.2.2.2
      · intro hm
        have hm1 : p + 1 < tagged.size := hm.1
        set id_a := atIdx order p
        set id_b := atIdx order (p + 1)
        have haN : id_a < tagged.size := (hperm.2.2.1 p (by omega)).1
        have hbN : id_b < tagged.size := (hperm.2.2.1 (p + 1) hm1).1
        have hpos_a : atIdx posOf id_a = p := (hperm.2.2.1 p (by omega)).2
        have hpos_b : atIdx posOf id_b = p + 1 := (hperm.2.2.1 (p + 1) hm1).2
        have hne_id : id_a ≠ id_b := fun h ↦ by
          have heq : p = p + 1 := hpos_a.symm.trans ((congrArg (atIdx posOf) h).trans hpos_b)
          omega
        have hinj := tagged_ptOf_inj hBnd hRnd hgp.disjoint
        have hdx : (ptOf tagged id_a).1 ≠ (ptOf tagged id_b).1 :=
          hgp.distinctX _ (tagged_ptOf_mem_union haN) _ (tagged_ptOf_mem_union hbN)
            (fun h ↦ hne_id (hinj id_a id_b haN hbN h))
        have hcx : crossX (ptOf tagged id_a) (ptOf tagged id_b) = x :=
          ((dualEval_eq_iff_crossX hdx x).mp hm.2).symm
        rcases lt_or_gt_of_ne hne_id with hlt | hgt
        · refine ⟨(id_a, id_b), hcomp_b (x, pairs) (by simp) id_a id_b hlt hbN hcx, ?_⟩
          simp [hpos_a, hpos_b]
        · have hcx' : crossX (ptOf tagged id_b) (ptOf tagged id_a) = x :=
            (crossX_comm (Ne.symm hdx)).trans hcx
          refine ⟨(id_b, id_a), hcomp_b (x, pairs) (by simp) id_b id_a hgt haN hcx', ?_⟩
          simp [hpos_a, hpos_b]
    -- Phase A
    obtain ⟨hvM, hhM, hgM, htM⟩ := mergePairsM_spec wR tagged order posOf pairs tree hv
      (fun pr hpr ↦ (hpair_props pr hpr).2.2.1) hsep_p hnd_p
    set treeM := (mergePairsM wR tagged order posOf pairs tree).ret
    have hleavesM : ∀ p, p < tagged.size →
        treeM.getLeaf p =
          if decProp (MergedAt tagged order x p) then mergedLeaf tagged order p
          else if decProp (0 < p ∧ MergedAt tagged order x (p - 1)) then SweepLeaf.inactive
          else singleLeaf (isBlueOf tagged (atIdx order p)) := by
      intro p hp
      rw [hgM p hp, hbase p hp]
      by_cases h1 : MergedAt tagged order x p
      · simp [h1, (hinPair_iff p).mpr h1]
      · by_cases h2 : 0 < p ∧ MergedAt tagged order x (p - 1)
        · simp [h1, h2, mt (hinPair_iff p).mp h1, (hinPair_iff (p - 1)).mpr h2.2]
        · have hn2 : ¬ (0 < p ∧ InPairSlots posOf pairs (p - 1)) := fun h ↦
            h2 ⟨h.1, (hinPair_iff (p - 1)).mp h.2⟩
          simp [h1, h2, mt (hinPair_iff p).mp h1, hn2]
    -- Phase B
    set best' :=
      match treeM.summary.bestPair with
      | some (c, i, j) => updateBest best c (stripFromSlots tagged order x i j)
      | none => best
    have hbp_spec := treeM.valid_bestPair_spec hvM
    have hbest'_sound : ∀ c S, best' = some (c, S) →
        c = kB B.toFinset S.region + wR * kR R.toFinset S.region := by
      intro c S hS
      dsimp only [best'] at hS
      cases hbp : treeM.summary.bestPair with
      | none => rw [hbp] at hS; exact hbest c S hS
      | some v =>
        rcases v with ⟨c1, i1, j1⟩
        rw [hbp] at hS
        obtain ⟨_, hij, hjN, hactI, hactJ, hc1⟩ := hbp_spec.1 c1 i1 j1 hbp
        obtain ⟨hle, hcost⟩ :=
          treePairCost_eq_weighted_outliers hBnd hRnd hgp wR hperm hord hleavesM hij hjN hactI hactJ
        have hS1_eq : stripFromSlots tagged order x i1 j1 =
            dualStrip x (slotY tagged order x i1) (slotY tagged order x j1) hle := by
          unfold stripFromSlots
          dsimp only
          split_ifs
          · rfl
          · contradiction
        cases hprev_b : best with
        | none =>
          rw [hprev_b] at hS
          simp only [updateBest, Option.some.injEq, Prod.mk.injEq] at hS
          rcases hS with ⟨rfl, rfl⟩
          rw [hc1, hS1_eq]; exact hcost
        | some prev =>
          rcases prev with ⟨c0, S0⟩
          rw [hprev_b] at hS
          simp only [updateBest] at hS
          split_ifs at hS with hlt
          · simp only [Option.some.injEq, Prod.mk.injEq] at hS
            rcases hS with ⟨rfl, rfl⟩
            rw [hc1, hS1_eq]; exact hcost
          · simp only [Option.some.injEq, Prod.mk.injEq] at hS
            rcases hS with ⟨rfl, rfl⟩
            exact hbest c0 S0 hprev_b
    have hbest'_mono : ∀ c0 S0, best = some (c0, S0) → ∃ c S, best' = some (c, S) ∧ c ≤ c0 := by
      intro c0 S0 hb0
      dsimp only [best']
      cases hbp : treeM.summary.bestPair with
      | none => exact ⟨c0, S0, hb0, le_rfl⟩
      | some v =>
        rcases v with ⟨c1, i1, j1⟩
        rw [hb0]
        simp only [updateBest]
        split_ifs with hlt
        · exact ⟨c1, _, rfl, le_of_lt hlt⟩
        · exact ⟨c0, S0, rfl, le_rfl⟩
    have hbest'_at_x : ∀ id_u id_v, id_u < tagged.size → id_v < tagged.size →
        ∀ (huv_le : dualEval (ptOf tagged id_u) x ≤ dualEval (ptOf tagged id_v) x),
        ∃ c S, best' = some (c, S) ∧
          let S_uv : Strip := dualStrip x (dualEval (ptOf tagged id_u) x)
            (dualEval (ptOf tagged id_v) x) huv_le
          c ≤ kB B.toFinset S_uv.region + wR * kR R.toFinset S_uv.region := by
      intro id_u id_v huN hvN huv_le
      have toAct : ∀ id, id < tagged.size →
          ∃ s, s < tagged.size ∧ (treeM.getLeaf s).active = true ∧
            slotY tagged order x s = dualEval (ptOf tagged id) x := by
        intro id hid
        set p := atIdx posOf id
        have hp := hperm.2.2.2 id hid
        by_cases hprev : 0 < p ∧ MergedAt tagged order x (p - 1)
        · refine ⟨p - 1, by omega, ?_, ?_⟩
          · rw [hleavesM (p - 1) (by omega)]; simp [hprev.2, mergedLeaf_active]
          · have h1 := hprev.2.2
            have heq : p - 1 + 1 = p := by omega
            rw [heq] at h1
            rw [h1]; simp [slotY_eq_dualEval, p, hp.2]
        · refine ⟨p, hp.1, ?_, by simp [slotY_eq_dualEval, p, hp.2]⟩
          rw [hleavesM p hp.1]
          by_cases hM : MergedAt tagged order x p
          · simp [hM, mergedLeaf_active]
          · simp [hM, hprev, singleLeaf_eq_ite]; split_ifs <;> rfl
      obtain ⟨i, hiN, hactI, hyI⟩ := toAct id_u huN
      obtain ⟨j, hjN, hactJ, hyJ⟩ := toAct id_v hvN
      have hij : i ≤ j := by
        by_contra hgt
        have hji : j < i := by omega
        have hle_ji : slotY tagged order x j ≤ slotY tagged order x i :=
          beforeAt_le_dualEval (hord j i hji hiN)
        have heq_y : slotY tagged order x j = slotY tagged order x i := by linarith
        have hprevI : 0 < i ∧ MergedAt tagged order x (i - 1) := by
          refine ⟨by omega, by omega, ?_⟩
          have hi1 : i - 1 + 1 = i := by omega
          rw [hi1]
          have h1 : slotY tagged order x j ≤ slotY tagged order x (i - 1) := by
            rcases lt_or_eq_of_le (show j ≤ i - 1 by omega) with h | h
            · exact beforeAt_le_dualEval (hord j (i - 1) h (by omega))
            · rw [h]
          have h2 : slotY tagged order x (i - 1) ≤ slotY tagged order x i :=
            beforeAt_le_dualEval (hord (i - 1) i (by omega) hiN)
          linarith
        have hMs : ¬ MergedAt tagged order x i := fun hmi ↦ by
          have heq : i - 1 + 1 = i := by omega
          exact hdisjM (i - 1) hprevI.2 (heq ▸ hmi)
        rw [hleavesM i hiN] at hactI
        simp [hMs, hprevI] at hactI
      obtain ⟨c1, i1, j1, hbp, hc1_le⟩ := hbp_spec.2 i j (Nat.zero_le _) hij hjN hactI hactJ
      obtain ⟨hle_ij, hcost_ij⟩ :=
        treePairCost_eq_weighted_outliers hBnd hRnd hgp wR hperm hord hleavesM hij hjN hactI hactJ
      have hS_eq : dualStrip x (slotY tagged order x i) (slotY tagged order x j) hle_ij =
          dualStrip x (dualEval (ptOf tagged id_u) x) (dualEval (ptOf tagged id_v) x) huv_le := by
        simp [dualStrip, hyI, hyJ]
      change treePairCost wR treeM 0 tagged.size i j =
        kB B.toFinset
          (dualStrip x (slotY tagged order x i) (slotY tagged order x j) hle_ij).region +
        wR * kR R.toFinset
          (dualStrip x (slotY tagged order x i) (slotY tagged order x j) hle_ij).region at hcost_ij
      rw [hS_eq] at hcost_ij
      dsimp only [best']
      rw [hbp]
      cases hprev_b : best with
      | none => exact ⟨c1, stripFromSlots tagged order x i1 j1, rfl, by omega⟩
      | some prev =>
        rcases prev with ⟨c0, S0⟩
        simp only [updateBest]
        split_ifs with hlt
        · exact ⟨c1, stripFromSlots tagged order x i1 j1, rfl, by omega⟩
        · exact ⟨c0, S0, rfl, by omega⟩
    -- Phase C
    obtain ⟨hperm', hv', hh', ho', hg', htS⟩ :=
      swapRestorePairsM_spec wR tagged pairs order posOf treeM hperm hvM
        (fun pr hpr ↦ let h := hpair_props pr hpr; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hsep_p hnd_p
    set resSwap := (swapRestorePairsM wR tagged pairs order posOf treeM).ret
    set order' := resSwap.1
    set posOf' := resSwap.2.1
    set tree' := resSwap.2.2
    have hbase' : LeavesBase tagged order' tree' := by
      intro p hp
      rw [hg' p hp]
      by_cases hc : InPairSlots posOf pairs p ∨ (0 < p ∧ InPairSlots posOf pairs (p - 1))
      · simp [hc]
      · simp only [decProp_eq_true, hc, ↓reduceIte]
        have hn1 : ¬ MergedAt tagged order x p := fun h ↦ hc (Or.inl ((hinPair_iff p).mpr h))
        have hn2 : ¬ (0 < p ∧ MergedAt tagged order x (p - 1)) := fun h ↦
          hc (Or.inr ⟨h.1, (hinPair_iff (p - 1)).mpr h.2⟩)
        have ho_p : atIdx order' p = atIdx order p := by
          rw [ho' p hp]
          have h1 : ¬ InPairSlots posOf pairs p := fun h ↦ hc (Or.inl h)
          have h2 : ¬ (0 < p ∧ InPairSlots posOf pairs (p - 1)) := fun h ↦ hc (Or.inr h)
          simp [h1, h2]
        rw [hleavesM p hp, ho_p]
        simp [hn1, hn2]
    have hord_after : OrderedBy tagged order' (AfterAt x) := by
      intro p q hpq hqN
      have hpN : p < tagged.size := by omega
      have hold : ∀ r, r < tagged.size →
          (atIdx order' r = atIdx order (r + 1) ∧ MergedAt tagged order x r) ∨
          (0 < r ∧ atIdx order' r = atIdx order (r - 1) ∧ MergedAt tagged order x (r - 1)) ∨
          (atIdx order' r = atIdx order r ∧ ¬ MergedAt tagged order x r ∧
            ¬ (0 < r ∧ MergedAt tagged order x (r - 1))) := by
        intro r hr
        rw [ho' r hr]
        by_cases h1 : InPairSlots posOf pairs r
        · exact Or.inl ⟨by simp [h1], (hinPair_iff r).mp h1⟩
        · by_cases h2 : 0 < r ∧ InPairSlots posOf pairs (r - 1)
          · exact Or.inr (Or.inl ⟨h2.1, by simp [h1, h2], (hinPair_iff (r - 1)).mp h2.2⟩)
          · exact Or.inr (Or.inr ⟨by simp [h1, h2], mt (hinPair_iff r).mpr h1,
              fun h ↦ h2 ⟨h.1, (hinPair_iff (r - 1)).mpr h.2⟩⟩)
      have hsameY : ∀ r, r < tagged.size →
          slotY tagged order' x r = slotY tagged order x r := by
        intro r hr
        rcases hold r hr with ⟨heq, hm⟩ | ⟨hr0, heq, hm⟩ | ⟨heq, _, _⟩
        · simp only [slotY_eq_dualEval, heq]; exact hm.2.symm
        · simp only [slotY_eq_dualEval, heq]
          have h1 := hm.2
          have : r - 1 + 1 = r := by omega
          rwa [this] at h1
        · simp only [slotY_eq_dualEval, heq]
      by_cases hsamePair : q = p + 1 ∧ MergedAt tagged order x p
      · rcases hsamePair with ⟨rfl, hmp⟩
        have hnm_q : ¬ MergedAt tagged order x (p + 1) := hdisjM p hmp
        have hop : atIdx order' p = atIdx order (p + 1) := by
          rw [ho' p hpN]; simp [(hinPair_iff p).mpr hmp]
        have hoq : atIdx order' (p + 1) = atIdx order p := by
          rw [ho' (p + 1) hqN]
          have h1 : ¬ InPairSlots posOf pairs (p + 1) := mt (hinPair_iff (p + 1)).mp hnm_q
          have h2 : InPairSlots posOf pairs p := (hinPair_iff p).mpr hmp
          simp [h1, h2]
        have hbef := hord p (p + 1) (by omega) hqN
        have heq_y : dualEval (ptOf tagged (atIdx order p)) x =
            dualEval (ptOf tagged (atIdx order (p + 1))) x := hmp.2
        have hslope : (ptOf tagged (atIdx order (p + 1))).1 < (ptOf tagged (atIdx order p)).1 := by
          rcases hbef with hlt | ⟨_, hs⟩
          · linarith
          · exact hs
        exact Or.inr ⟨by rw [hop, hoq]; exact heq_y.symm, by rw [hop, hoq]; exact hslope⟩
      · have hle_pq : slotY tagged order x p ≤ slotY tagged order x q :=
          beforeAt_le_dualEval (hord p q hpq hqN)
        have hne_pq : slotY tagged order x p ≠ slotY tagged order x q := by
          intro heq
          have hmp : MergedAt tagged order x p := by
            refine ⟨by omega, ?_⟩
            have h1 : slotY tagged order x p ≤ slotY tagged order x (p + 1) :=
              beforeAt_le_dualEval (hord p (p + 1) (by omega) (by omega))
            have h2 : slotY tagged order x (p + 1) ≤ slotY tagged order x q := by
              rcases lt_or_eq_of_le (show p + 1 ≤ q by omega) with h | h
              · exact beforeAt_le_dualEval (hord (p + 1) q h hqN)
              · rw [h]
            linarith
          have hqne : q ≠ p + 1 := fun h ↦ hsamePair ⟨h, hmp⟩
          have hmp1 : MergedAt tagged order x (p + 1) := by
            refine ⟨by omega, ?_⟩
            have h1 : slotY tagged order x (p + 1) ≤ slotY tagged order x (p + 2) :=
              beforeAt_le_dualEval (hord (p + 1) (p + 2) (by omega) (by omega))
            have h2 : slotY tagged order x (p + 2) ≤ slotY tagged order x q := by
              rcases lt_or_eq_of_le (show p + 2 ≤ q by omega) with h | h
              · exact beforeAt_le_dualEval (hord (p + 2) q h hqN)
              · rw [h]
            have hmp2 := hmp.2
            linarith
          exact hdisjM p hmp hmp1
        have hlt_y : slotY tagged order x p < slotY tagged order x q :=
          lt_of_le_of_ne hle_pq hne_pq
        rw [← hsameY p hpN, ← hsameY q hqN] at hlt_y
        exact Or.inl hlt_y
    have hord_next : ∀ hd2 tl2, tl = hd2 :: tl2 → OrderedBy tagged order' (BeforeAt hd2.1) := by
      intro hd2 tl2 htl
      subst htl
      have hxlt : x < hd2.1 := hpw'.1 hd2 (by simp)
      intro p q hpq hqN
      have hpN : p < tagged.size := by omega
      have hida := (hperm'.2.2.1 p hpN).1
      have hidb := (hperm'.2.2.1 q hqN).1
      have hinj := tagged_ptOf_inj hBnd hRnd hgp.disjoint
      have hne_id : atIdx order' p ≠ atIdx order' q := fun h ↦ by
        have := isPermPair_order_inj hperm' hpN hqN h; omega
      have hdx : (ptOf tagged (atIdx order' p)).1 ≠ (ptOf tagged (atIdx order' q)).1 :=
        hgp.distinctX _ (tagged_ptOf_mem_union hida) _ (tagged_ptOf_mem_union hidb)
          (fun h ↦ hne_id (hinj _ _ hida hidb h))
      refine afterAt_to_beforeAt hdx hxlt (fun hbet ↦ ?_) (hord_after p q hpq hqN)
      rcases lt_or_gt_of_ne hne_id with hlt_id | hgt_id
      · obtain ⟨bm, hbm, hbm_x⟩ := hbetween (x, pairs) hd2 (by simp) (by simp)
          (atIdx order' p) (atIdx order' q) hlt_id hidb hbet.1 hbet.2
        rw [List.mem_cons] at hbm
        rcases hbm with rfl | hbm_tl
        · linarith
        · rw [List.mem_cons] at hbm_tl
          rcases hbm_tl with rfl | hbm_tl2
          · linarith
          · have hlt2 := (List.pairwise_cons.mp hpw'.2).1 bm hbm_tl2
            linarith
      · have hcx_sym : crossX (ptOf tagged (atIdx order' q)) (ptOf tagged (atIdx order' p)) =
            crossX (ptOf tagged (atIdx order' p)) (ptOf tagged (atIdx order' q)) :=
          crossX_comm (Ne.symm hdx)
        rw [← hcx_sym] at hbet
        obtain ⟨bm, hbm, hbm_x⟩ := hbetween (x, pairs) hd2 (by simp) (by simp)
          (atIdx order' q) (atIdx order' p) hgt_id hida hbet.1 hbet.2
        rw [List.mem_cons] at hbm
        rcases hbm with rfl | hbm_tl
        · linarith
        · rw [List.mem_cons] at hbm_tl
          rcases hbm_tl with rfl | hbm_tl2
          · linarith
          · have hlt2 := (List.pairwise_cons.mp hpw'.2).1 bm hbm_tl2
            linarith
    have hbetween_tl : ∀ b1 b2, b1 ∈ tl → b2 ∈ tl →
        ∀ id1 id2, id1 < id2 → id2 < tagged.size →
        b1.1 < crossX (ptOf tagged id1) (ptOf tagged id2) →
        crossX (ptOf tagged id1) (ptOf tagged id2) < b2.1 →
        ∃ bm ∈ tl, bm.1 = crossX (ptOf tagged id1) (ptOf tagged id2) := by
      intro b1 b2 hb1 hb2 id1 id2 h12 h2N hlt1 hlt2
      obtain ⟨bm, hbm, hbm_x⟩ := hbetween b1 b2 (List.mem_cons_of_mem _ hb1)
        (List.mem_cons_of_mem _ hb2) id1 id2 h12 h2N hlt1 hlt2
      rw [List.mem_cons] at hbm
      rcases hbm with rfl | hbm_tl
      · have := hpw'.1 b1 hb1; linarith
      · exact ⟨bm, hbm_tl, hbm_x⟩
    obtain ⟨hres_sound, hres_mono, hres_tl, hres_time⟩ := ih order' posOf' tree' best'
      hperm' hv' hbase' hpw'.2
      (fun b hb ↦ hnd_b b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hmem_b b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hcomp_b b (List.mem_cons_of_mem _ hb))
      hbetween_tl hord_next hbest'_sound
    simp only [stripSweepLoopM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
    refine ⟨hres_sound, fun c0 S0 hb0 ↦ ?_, fun b hb id_u id_v huN hvN huv ↦ ?_, ?_⟩
    · obtain ⟨c1, S1, hb1, hc1⟩ := hbest'_mono c0 S0 hb0
      obtain ⟨c2, S2, hb2, hc2⟩ := hres_mono c1 S1 hb1
      exact ⟨c2, S2, hb2, le_trans hc2 hc1⟩
    · rw [List.mem_cons] at hb
      rcases hb with rfl | hb_tl
      · obtain ⟨c1, S1, hb1, hc1⟩ := hbest'_at_x id_u id_v huN hvN huv
        obtain ⟨c2, S2, hb2, hc2⟩ := hres_mono c1 S1 hb1
        exact ⟨c2, S2, hb2, le_trans hc2 hc1⟩
      · exact hres_tl b hb_tl id_u id_v huN hvN huv
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hh_eq : tree'.height = tree.height := by rw [hh', hhM]
      rw [hh_eq] at hres_time
      rw [hhM] at htS
      dsimp only [resSwap, treeM, order', posOf', tree', best'] at hres_time htS
      have hmul : (pairs.length + (tl.map (fun b ↦ b.2.length)).sum) * (4 * tree.height + 10) =
          pairs.length * (4 * tree.height + 10) +
          (tl.map (fun b ↦ b.2.length)).sum * (4 * tree.height + 10) := by ring
      have hp_bound : pairs.length * (2 * tree.height + 3) +
          pairs.length * (2 * tree.height + 7) = pairs.length * (4 * tree.height + 10) := by ring
      omega

/-- Builds `posOf` (inverse of `order`) in linear time (`2 * N` ticks). -/
private def buildPosOfAuxM (order : Array ℕ) (p : ℕ) (posOf : Array ℕ) : TimeM ℕ (Array ℕ) :=
  if h : p < order.size then
    do
      TimeM.tick 2
      buildPosOfAuxM order (p + 1) (posOf.setIfInBounds order[p] p)
  else
    pure posOf
termination_by order.size - p
decreasing_by omega

private lemma buildPosOfAuxM_spec (order : Array ℕ) (p : ℕ) (posOf : Array ℕ)
    (hsz : posOf.size = order.size)
    (hperm_list : order.toList.Perm (List.range order.size))
    (hinv : ∀ q, q < p → atIdx posOf (atIdx order q) = q) :
    let res := (buildPosOfAuxM order p posOf).ret
    res.size = order.size ∧
    (∀ q, q < order.size → atIdx res (atIdx order q) = q) ∧
    (buildPosOfAuxM order p posOf).time = 2 * (order.size - p) := by
  fun_induction buildPosOfAuxM order p posOf with
  | case1 p posOf h ih =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hnd : order.toList.Nodup := hperm_list.nodup_iff.mpr List.nodup_range
    have hlt_id : order[p] < order.size := by
      have hm : order[p] ∈ List.range order.size :=
        hperm_list.subset (by simp)
      exact List.mem_range.mp hm
    have hsz' : (posOf.setIfInBounds order[p] p).size = order.size := by simp [hsz]
    have hinv' : ∀ q, q < p + 1 →
        atIdx (posOf.setIfInBounds order[p] p) (atIdx order q) = q := by
      intro q hq
      have hqN : q < order.size := by omega
      have hlt_q : atIdx order q < order.size := by
        rw [atIdx_eq_getElem hqN]
        have hm : order[q] ∈ List.range order.size :=
          hperm_list.subset (by simp)
        exact List.mem_range.mp hm
      rw [atIdx_setIfInBounds (by rw [hsz]; exact hlt_q)]
      by_cases hqp : q = p
      · subst hqp; simp [atIdx_eq_getElem h]
      · have hne : atIdx order q ≠ order[p] := by
          rw [atIdx_eq_getElem hqN]
          intro heq
          have heq' : order.toList[q]'(by simpa using hqN) =
              order.toList[p]'(by simpa using h) := by simpa using heq
          exact hqp ((List.Nodup.getElem_inj_iff hnd).mp heq')
        simp only [hne, ↓reduceIte]
        exact hinv q (by omega)
    obtain ⟨hsz2, hinv2, ht2⟩ := ih hsz' hinv'
    exact ⟨hsz2, hinv2, by omega⟩
  | case2 p posOf h =>
    dsimp only
    simp only [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hsz, fun q hq ↦ hinv q (by omega), by omega⟩

/-- Builds initial `SweepLeaf` array in linear time (`2 * N` ticks). -/
private def buildInitLeavesM (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ)
    (p : ℕ) (acc : Array SweepLeaf) : TimeM ℕ (Array SweepLeaf) :=
  if h : p < order.size then
    do
      TimeM.tick 2
      buildInitLeavesM tagged order (p + 1) (acc.push (singleLeaf (isBlueOf tagged order[p])))
  else
    pure acc
termination_by order.size - p
decreasing_by omega

private lemma buildInitLeavesM_spec (tagged : Array (Bool × ℝ × ℝ)) (order : Array ℕ)
    (p : ℕ) (acc : Array SweepLeaf)
    (hacc_sz : acc.size = p)
    (hacc_eq : ∀ q, q < p → acc.getD q SweepLeaf.inactive =
      singleLeaf (isBlueOf tagged (atIdx order q))) :
    let res := (buildInitLeavesM tagged order p acc).ret
    res.size = max order.size p ∧
    (∀ q, q < order.size → res.getD q SweepLeaf.inactive =
      singleLeaf (isBlueOf tagged (atIdx order q))) ∧
    (buildInitLeavesM tagged order p acc).time = 2 * (order.size - p) := by
  fun_induction buildInitLeavesM tagged order p acc with
  | case1 p acc h ih =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hsz' : (acc.push (singleLeaf (isBlueOf tagged order[p]))).size = p + 1 := by
      simp [hacc_sz]
    have heq' : ∀ q, q < p + 1 →
        (acc.push (singleLeaf (isBlueOf tagged order[p]))).getD q SweepLeaf.inactive =
          singleLeaf (isBlueOf tagged (atIdx order q)) := by
      intro q hq
      have hqlt : q < (acc.push (singleLeaf (isBlueOf tagged order[p]))).size := by omega
      rw [arr_getD_eq _ _ _ hqlt]
      by_cases hqp : q = p
      · subst hqp
        simp [Array.getElem_push, hacc_sz, atIdx_eq_getElem h]
      · have hqlt' : q < acc.size := by omega
        rw [Array.getElem_push_lt hqlt']
        simpa [arr_getD_eq _ _ _ hqlt'] using hacc_eq q (by omega)
    obtain ⟨hsz2, heq2, ht2⟩ := ih hsz' heq'
    exact ⟨by omega, heq2, by omega⟩
  | case2 p acc h =>
    dsimp only
    simp only [TimeM.ret_pure, TimeM.time_pure]
    exact ⟨by omega, fun q hq ↦ hacc_eq q (by omega), by omega⟩

/-- Unified `O(n^2 log n)` strip-outlier optimization algorithm with red weight `wR`. -/
noncomputable def stripSweepM (wR : ℕ) (B R : List (ℝ × ℝ)) : TimeM ℕ Strip := do
  let tagged ← buildTaggedM B R
  let N := tagged.size
  if N = 0 then
    tick1
    pure defaultStrip
  else
    let rawEvents ← genCrossOuterM tagged 0 []
    let sortedEvents ← sortByKeyM (fun e ↦ e.1) rawEvents
    let batches ← groupBatchesM sortedEvents
    TimeM.tick (N + 1)
    let initOrderList ← sortByKeyM (fun id ↦ -(ptOf tagged id).1) (List.range N)
    TimeM.tick (N + 1)
    let initOrder := initOrderList.toArray
    TimeM.tick (N + 1)
    let posOf ← buildPosOfAuxM initOrder 0 (Array.replicate N 0)
    let initLeaves ← buildInitLeavesM tagged initOrder 0 #[]
    let tree ← buildSweepTreeM wR initLeaves 0 N
    let bestOpt ← stripSweepLoopM wR tagged batches initOrder posOf tree none
    tick1
    pure (match bestOpt with | some (_, S) => S | none => defaultStrip)

/-- Master correctness and `O(n^2 log n)` time-bound theorem for `stripSweepM`. -/
theorem stripSweepM_spec (wR : ℕ) {n : ℕ} {B R : List (ℝ × ℝ)}
    (hBnd : B.Nodup) (hRnd : R.Nodup)
    (hgp : GeneralPosition B.toFinset R.toFinset)
    (hBn : B.length ≤ n) (hRn : R.length ≤ n) :
    (∀ S' : Strip,
      kB B.toFinset (stripSweepM wR B R).ret.region +
        wR * kR R.toFinset (stripSweepM wR B R).ret.region ≤
      kB B.toFinset S'.region + wR * kR R.toFinset S'.region) ∧
    (stripSweepM wR B R).time ≤ 180 * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  set tagged := (B.map (fun p ↦ (true, p)) ++ R.map (fun p ↦ (false, p))).toArray
  set N := tagged.size
  have hN_eq : N = B.length + R.length := by simp [N, tagged]
  have hN_ge3 : 3 ≤ N := by
    have hcard := hgp.three_le_card
    have hU : (B.toFinset ∪ R.toFinset).card = B.toFinset.card + R.toFinset.card :=
      Finset.card_union_of_disjoint hgp.disjoint
    rw [List.toFinset_card_of_nodup hBnd, List.toFinset_card_of_nodup hRnd] at hU
    omega
  have hN_ne0 : N ≠ 0 := by omega
  have hN_le : N ≤ 2 * n := by omega
  have hinj := tagged_ptOf_inj hBnd hRnd hgp.disjoint
  set rawEvents := (genCrossOuterM tagged 0 []).ret
  set sortedEvents := (sortByKeyM (fun e : ℝ × ℕ × ℕ ↦ e.1) rawEvents).ret
  set batches := (groupBatchesM sortedEvents).ret
  set initOrderList := (sortByKeyM (fun id ↦ -(ptOf tagged id).1) (List.range N)).ret
  set initOrder := initOrderList.toArray
  set posOf := (buildPosOfAuxM initOrder 0 (Array.replicate N 0)).ret
  set initLeaves := (buildInitLeavesM tagged initOrder 0 #[]).ret
  set tree := (buildSweepTreeM wR initLeaves 0 N).ret
  set bestOpt := (stripSweepLoopM wR tagged batches initOrder posOf tree none).ret
  obtain ⟨hraw_mem, hraw_len, hraw_nd_fn, hraw_time⟩ := genCrossOuterM_spec tagged 0 []
  have hraw_nd : rawEvents.Nodup := hraw_nd_fn List.nodup_nil (fun _ _ _ _ _ h ↦ by simp at h)
  have hsort_perm : sortedEvents.Perm rawEvents := sortByKeyM_perm _ rawEvents
  have hsort_pw : sortedEvents.Pairwise (fun a b ↦ a.1 ≤ b.1) := sortByKeyM_sorted _ rawEvents
  have hsort_nd : sortedEvents.Nodup := hsort_perm.nodup_iff.mpr hraw_nd
  have hsort_len : sortedEvents.length = rawEvents.length := hsort_perm.length_eq
  obtain ⟨hbat_pw, hbat_mem, hbat_nd, hbat_sum, hbat_len, hbat_time⟩ :=
    groupBatchesM_spec sortedEvents hsort_pw hsort_nd
  have hmem_bat_iff : ∀ x pr, (∃ b ∈ batches, b.1 = x ∧ pr ∈ b.2) ↔
      (pr.1 < pr.2 ∧ pr.2 < N ∧ x = crossX (ptOf tagged pr.1) (ptOf tagged pr.2)) := by
    intro x pr
    rw [hbat_mem, hsort_perm.mem_iff, hraw_mem]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨a, b, _, hab, hb, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hab, hb, rfl⟩
    · rintro ⟨h1, h2, rfl⟩
      exact ⟨pr.1, pr.2, Nat.zero_le _, h1, h2, rfl⟩
  have hord_perm_l : initOrderList.Perm (List.range N) := sortByKeyM_perm _ (List.range N)
  have hord_pw : initOrderList.Pairwise (fun a b ↦ -(ptOf tagged a).1 ≤ -(ptOf tagged b).1) :=
    sortByKeyM_sorted _ (List.range N)
  have hlen_ol : initOrderList.length = N := by simpa using hord_perm_l.length_eq
  have hord_sz : initOrder.size = N := by simp [initOrder, hlen_ol]
  have hord_perm_arr : initOrder.toList.Perm (List.range initOrder.size) := by
    simpa [initOrder, hord_sz] using hord_perm_l
  obtain ⟨hpos_sz, hpos_inv, hpos_time⟩ :=
    buildPosOfAuxM_spec initOrder 0 (Array.replicate N 0) (by simp [hord_sz])
      hord_perm_arr (fun q hq ↦ by omega)
  have hperm_init : IsPermPair N initOrder posOf := by
    refine ⟨hord_sz, by rw [hpos_sz, hord_sz], fun p hp ↦ ?_, fun id hid ↦ ?_⟩
    · have hp' : p < initOrder.size := by omega
      have hm : initOrder[p] ∈ List.range N :=
        hord_perm_l.subset (by simp [initOrder])
      exact ⟨by rw [atIdx_eq_getElem hp']; exact List.mem_range.mp hm, hpos_inv p hp'⟩
    · have hm : id ∈ initOrderList := hord_perm_l.symm.subset (List.mem_range.mpr hid)
      obtain ⟨p, hp, hpeq⟩ := List.getElem_of_mem hm
      have hpN : p < initOrder.size := by simpa [initOrder] using hp
      have hat : atIdx initOrder p = id := by
        rw [atIdx_eq_getElem hpN]; simpa [initOrder] using hpeq
      have hpid : atIdx posOf id = p := by rw [← hat]; exact hpos_inv p hpN
      exact ⟨by omega, by rw [hpid, hat]⟩
  obtain ⟨hlv_sz, hlv_eq, hlv_time⟩ :=
    buildInitLeavesM_spec tagged initOrder 0 #[] rfl (fun q hq ↦ by omega)
  obtain ⟨htree_v, htree_g, htree_h, htree_time⟩ :=
    buildSweepTreeM_spec wR initLeaves 0 N (by omega)
  have hbase_init : LeavesBase tagged initOrder tree := fun p hp ↦ by
    rw [htree_g p (Nat.zero_le _) hp, hlv_eq p (by omega)]
  change batches.Pairwise (fun a b ↦ a.1 < b.1) at hbat_pw
  have hord_init : ∀ hd tl, batches = hd :: tl → OrderedBy tagged initOrder (BeforeAt hd.1) := by
    intro hd tl hbeq p q hpq hqN
    have hpN : p < N := by omega
    have hida := (hperm_init.2.2.1 p hpN).1
    have hidb := (hperm_init.2.2.1 q hqN).1
    have hne_id : atIdx initOrder p ≠ atIdx initOrder q := fun h ↦ by
      have := isPermPair_order_inj hperm_init hpN hqN h; omega
    have hdx : (ptOf tagged (atIdx initOrder p)).1 ≠ (ptOf tagged (atIdx initOrder q)).1 :=
      hgp.distinctX _ (tagged_ptOf_mem_union hida) _ (tagged_ptOf_mem_union hidb)
        (fun h ↦ hne_id (hinj _ _ hida hidb h))
    have hle_neg : -(ptOf tagged (atIdx initOrder p)).1 ≤ -(ptOf tagged (atIdx initOrder q)).1 := by
      have hp' : p < initOrderList.length := by omega
      have hq' : q < initOrderList.length := by omega
      have h := (List.pairwise_iff_getElem.mp hord_pw) p q hp' hq' hpq
      simpa [atIdx_eq_getElem (by omega : p < initOrder.size),
        atIdx_eq_getElem (by omega : q < initOrder.size), initOrder] using h
    have hgt_x : (ptOf tagged (atIdx initOrder q)).1 < (ptOf tagged (atIdx initOrder p)).1 := by
      rcases lt_or_eq_of_le hle_neg with h | h
      · linarith
      · exact absurd (by linarith) hdx
    have hle_cx :
        hd.1 ≤ crossX (ptOf tagged (atIdx initOrder p)) (ptOf tagged (atIdx initOrder q)) := by
      rcases lt_or_gt_of_ne hne_id with hlt | hgt
      · obtain ⟨b, hb, hbx, _⟩ := (hmem_bat_iff _ (atIdx initOrder p, atIdx initOrder q)).mpr
          ⟨hlt, hidb, rfl⟩
        rw [hbeq, List.mem_cons] at hb
        rcases hb with rfl | hb_tl
        · exact le_of_eq hbx
        · rw [hbeq, List.pairwise_cons] at hbat_pw
          exact le_of_lt (hbx ▸ hbat_pw.1 b hb_tl)
      · have hcx_sym := crossX_comm hdx
        obtain ⟨b, hb, hbx, _⟩ := (hmem_bat_iff _ (atIdx initOrder q, atIdx initOrder p)).mpr
          ⟨hgt, hida, rfl⟩
        rw [hbeq, List.mem_cons] at hb
        rcases hb with rfl | hb_tl
        · rw [hcx_sym]; exact le_of_eq hbx
        · rw [hbeq, List.pairwise_cons] at hbat_pw
          rw [hcx_sym]; exact le_of_lt (hbx ▸ hbat_pw.1 b hb_tl)
    exact beforeAt_init hgt_x hle_cx
  obtain ⟨hloop_sound, _, hloop_opt, hloop_time⟩ :=
    stripSweepLoopM_spec hBnd hRnd hgp wR batches initOrder posOf tree none
      hperm_init htree_v hbase_init hbat_pw hbat_nd
      (fun b hb pr hpr ↦ by
        have h := (hmem_bat_iff b.1 pr).mp ⟨b, hb, rfl, hpr⟩
        exact ⟨h.1, h.2.1, h.2.2.symm⟩)
      (fun b hb id1 id2 h12 h2N hcx ↦ by
        obtain ⟨b', hb', hb'x, hpr'⟩ := (hmem_bat_iff b.1 (id1, id2)).mpr ⟨h12, h2N, hcx.symm⟩
        have hbe : b' = b := by
          by_contra hne
          obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hb'
          obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hb
          rcases lt_trichotomy iu iv with hlt | heq | hgt
          · exact ne_of_lt ((List.pairwise_iff_getElem.mp hbat_pw) iu iv hiu hiv hlt) hb'x
          · subst heq; exact absurd rfl hne
          · exact ne_of_gt ((List.pairwise_iff_getElem.mp hbat_pw) iv iu hiv hiu hgt) hb'x
        rwa [← hbe])
      (fun _ _ _ _ id1 id2 h12 h2N _ _ ↦ by
        obtain ⟨bm, hbm, hbmx, _⟩ := (hmem_bat_iff _ (id1, id2)).mpr ⟨h12, h2N, rfl⟩
        exact ⟨bm, hbm, hbmx⟩)
      hord_init (fun _ _ h ↦ by simp at h)
  have hret_eq : (stripSweepM wR B R).ret =
      match bestOpt with | some (_, S) => S | none => defaultStrip := by
    simp only [stripSweepM, ret_buildTaggedM, TimeM.ret_bind, TimeM.ret_pure, hN_ne0, ↓reduceIte,
      tagged, N, rawEvents, sortedEvents, batches, initOrderList, initOrder, posOf, initLeaves,
      tree, bestOpt]
  have hpt_idx : ∀ p ∈ B.toFinset ∪ R.toFinset, ∃ id, id < N ∧ ptOf tagged id = p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpB | hpR
    · have hpBl : p ∈ B := List.mem_toFinset.mp hpB
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hpBl
      refine ⟨k, by omega, ?_⟩
      have hkN : k < N := by omega
      have h1 : k < (B.map (fun q ↦ (true, q))).length := by simpa using hk
      have hto : tagged.getD k (false, 0, 0) = (true, B[k]'hk) := by
        rw [arr_getD_eq tagged k _ hkN]
        have hltL : k < (B.map (fun q ↦ (true, q)) ++ R.map (fun q ↦ (false, q))).length := by
          simp only [List.length_append, List.length_map]; omega
        have hta : tagged[k]'hkN =
            (B.map (fun q ↦ (true, q)) ++ R.map (fun q ↦ (false, q)))[k]'hltL :=
          List.getElem_toArray hkN
        rw [hta, List.getElem_append_left h1, List.getElem_map]
      simp [ptOf_eq_getD, hto, hkeq]
    · have hpRl : p ∈ R := List.mem_toFinset.mp hpR
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hpRl
      refine ⟨B.length + k, by omega, ?_⟩
      have hkN : B.length + k < N := by omega
      have h1 : (B.map (fun q ↦ (true, q))).length ≤ B.length + k := by simp
      have hto : tagged.getD (B.length + k) (false, 0, 0) = (false, R[k]'hk) := by
        rw [arr_getD_eq tagged (B.length + k) _ hkN]
        have hltL : B.length + k <
            (B.map (fun q ↦ (true, q)) ++ R.map (fun q ↦ (false, q))).length := by
          simp only [List.length_append, List.length_map]; omega
        have hta : tagged[B.length + k]'hkN =
            (B.map (fun q ↦ (true, q)) ++ R.map (fun q ↦ (false, q)))[B.length + k]'hltL :=
          List.getElem_toArray hkN
        rw [hta, List.getElem_append_right h1]
        simp
      simp [ptOf_eq_getD, hto, hkeq]
  refine ⟨fun S' ↦ ?_, ?_⟩
  · obtain ⟨Sstar, hnv1, hnv2, hkB_s, hkR_s, htouch⟩ := lem_opt_strip hgp S'
    cases hl1 : Sstar.lower with
    | vert _ => simp [hl1] at hnv1
    | nonVert a₁ c₁ =>
      cases hl2 : Sstar.upper with
      | vert _ => simp [hl2] at hnv2
      | nonVert a₂ c₂ =>
        have hbp := Sstar.belowParallel
        rw [hl1, hl2] at hbp
        rcases hbp with ⟨ha_eq, hc12⟩
        subst ha_eq
        have hex : ∃ p q u v, p ∈ B.toFinset ∪ R.toFinset ∧ q ∈ B.toFinset ∪ R.toFinset ∧
            u ∈ B.toFinset ∪ R.toFinset ∧ v ∈ B.toFinset ∪ R.toFinset ∧
            p ≠ q ∧ a₁ = crossX p q ∧
            dualEval u a₁ = -c₂ ∧ dualEval v a₁ = -c₁ := by
          rcases htouch with
            ⟨p, hp, q, hq, hpq, hp_on, hq_on, u, hu, hu_on⟩ |
            ⟨p, hp, q, hq, hpq, hp_on, hq_on, v, hv, hv_on⟩
          · rw [hl1] at hp_on hq_on; rw [hl2] at hu_on
            simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hp_on hq_on hu_on
            have hdx := hgp.distinctX p hp q hq hpq
            have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hdx
            refine ⟨p, q, u, p, hp, hq, hu, hp, hpq, ?_,
              by simp only [dualEval_eq_mul_sub]; linarith,
                by simp only [dualEval_eq_mul_sub]; linarith⟩
            simp only [crossX_eq_div]; field_simp [hne]; linarith
          · rw [hl2] at hp_on hq_on; rw [hl1] at hv_on
            simp only [Line.locus_nonVert, Set.mem_ofPred_eq] at hp_on hq_on hv_on
            have hdx := hgp.distinctX p hp q hq hpq
            have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hdx
            refine ⟨p, q, p, v, hp, hq, hp, hv, hpq, ?_,
              by simp only [dualEval_eq_mul_sub]; linarith,
                by simp only [dualEval_eq_mul_sub]; linarith⟩
            simp only [crossX_eq_div]; field_simp [hne]; linarith
        rcases hex with ⟨p, q, u, v, hp, hq, hu, hv, hpq, ha_cx, hy_u, hy_v⟩
        obtain ⟨id_p, hid_p, hpt_p⟩ := hpt_idx p hp
        obtain ⟨id_q, hid_q, hpt_q⟩ := hpt_idx q hq
        obtain ⟨id_u, hid_u, hpt_u⟩ := hpt_idx u hu
        obtain ⟨id_v, hid_v, hpt_v⟩ := hpt_idx v hv
        have hne_pq : id_p ≠ id_q := fun h ↦ hpq (hpt_p.symm.trans (h ▸ hpt_q))
        have hbat_a : ∃ b ∈ batches, b.1 = a₁ := by
          rcases lt_or_gt_of_ne hne_pq with hlt | hgt
          · obtain ⟨b, hb, hbx, _⟩ := (hmem_bat_iff a₁ (id_p, id_q)).mpr
              ⟨hlt, hid_q, by rw [hpt_p, hpt_q]; exact ha_cx⟩
            exact ⟨b, hb, hbx⟩
          · have hdx := hgp.distinctX p hp q hq hpq
            obtain ⟨b, hb, hbx, _⟩ := (hmem_bat_iff a₁ (id_q, id_p)).mpr
              ⟨hgt, hid_p, by rw [hpt_p, hpt_q, crossX_comm hdx.symm]; exact ha_cx⟩
            exact ⟨b, hb, hbx⟩
        obtain ⟨b, hb, hbx⟩ := hbat_a
        have huv_le : dualEval (ptOf tagged id_u) b.1 ≤ dualEval (ptOf tagged id_v) b.1 := by
          rw [hbx, hpt_u, hpt_v, hy_u, hy_v]; linarith
        obtain ⟨c, S_alg, hbest_eq, hc_le⟩ := hloop_opt b hb id_u id_v hid_u hid_v huv_le
        have hc_eq := hloop_sound c S_alg hbest_eq
        change bestOpt = some (c, S_alg) at hbest_eq
        have hS_alg_eq : (stripSweepM wR B R).ret = S_alg := by rw [hret_eq, hbest_eq]
        have hSstar_eq : dualStrip b.1 (dualEval (ptOf tagged id_u) b.1)
            (dualEval (ptOf tagged id_v) b.1) huv_le = Sstar := by
          cases Sstar with
          | mk l1 l2 hbpS =>
            simp only at hl1 hl2
            subst hl1; subst hl2
            simp [dualStrip, primalLine_eq_nonVert, hbx, hpt_u, hpt_v, hy_u, hy_v]
        rw [hSstar_eq] at hc_le
        rw [hS_alg_eq, ← hc_eq]
        have hwR : wR * kR R.toFinset Sstar.region ≤ wR * kR R.toFinset S'.region :=
          Nat.mul_le_mul_left wR hkR_s
        omega
  · have htime_eq : (stripSweepM wR B R).time =
        (buildTaggedM B R).time + (genCrossOuterM tagged 0 []).time +
        (sortByKeyM (fun e : ℝ × ℕ × ℕ ↦ e.1) rawEvents).time +
        (groupBatchesM sortedEvents).time + (N + 1) +
        (sortByKeyM (fun id ↦ -(ptOf tagged id).1) (List.range N)).time +
        (N + 1) + (N + 1) +
        (buildPosOfAuxM initOrder 0 (Array.replicate N 0)).time +
        (buildInitLeavesM tagged initOrder 0 #[]).time +
        (buildSweepTreeM wR initLeaves 0 N).time +
        (stripSweepLoopM wR tagged batches initOrder posOf tree none).time + 1 := by
      simp only [stripSweepM, TimeM.time_bind, TimeM.time_pure, TimeM.time_tick, time_tick1,
        ret_buildTaggedM, hN_ne0, ↓reduceIte, tagged, N, rawEvents, sortedEvents, batches,
        initOrderList, initOrder, posOf, initLeaves, tree]
      ring
    rw [htime_eq]
    have ht_tag : (buildTaggedM B R).time = N + 1 := by rw [time_buildTaggedM]; omega
    have ht_raw : (genCrossOuterM tagged 0 []).time ≤ N * (N + 1) := by simpa using hraw_time
    have hM_le : rawEvents.length ≤ N * N := by simpa using hraw_len
    have ht_sortE := sortByKeyM_time_le (fun e : ℝ × ℕ × ℕ ↦ e.1) rawEvents
    have ht_sortO := sortByKeyM_time_le (fun id ↦ -(ptOf tagged id).1) (List.range N)
    simp only [List.length_range] at ht_sortO
    set L := Nat.clog 2 (2 * n + 1)
    have hlogN : Nat.clog 2 N ≤ L := Nat.clog_mono_right 2 (by omega)
    have hlogM : Nat.clog 2 rawEvents.length ≤ 2 * L := by
      have h1 : rawEvents.length ≤ (2 * n + 1) * (2 * n + 1) := by
        calc rawEvents.length ≤ N * N := hM_le
          _ ≤ (2 * n + 1) * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (2 * n + 1) * (2 * n + 1) ≤ 2 ^ (2 * L) := by
        have hpow : 2 * n + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (2 * n + 1)
        calc (2 * n + 1) * (2 * n + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hpow hpow
          _ = 2 ^ (L + L) := (Nat.pow_add 2 L L).symm
          _ = 2 ^ (2 * L) := by ring_nf
      exact Nat.clog_le_of_le_pow (le_trans h1 h2)
    have hN2 : N * N ≤ 4 * (n + 1) ^ 2 := by nlinarith only [hN_le]
    have hM_le4 : rawEvents.length ≤ 4 * (n + 1) ^ 2 := le_trans hM_le hN2
    have hML : rawEvents.length * Nat.clog 2 rawEvents.length ≤ 8 * ((n + 1) ^ 2 * L) := by
      calc rawEvents.length * Nat.clog 2 rawEvents.length
          ≤ (4 * (n + 1) ^ 2) * (2 * L) := Nat.mul_le_mul hM_le4 hlogM
        _ = 8 * ((n + 1) ^ 2 * L) := by ring
    have hNL : N * Nat.clog 2 N ≤ 2 * ((n + 1) ^ 2 * L) := by
      have hN_sq : N ≤ 2 * (n + 1) ^ 2 := by nlinarith only [hN_le]
      calc N * Nat.clog 2 N ≤ (2 * (n + 1) ^ 2) * L := Nat.mul_le_mul hN_sq hlogN
        _ = 2 * ((n + 1) ^ 2 * L) := by ring
    have hth_le : tree.height ≤ L := le_trans (by simpa using htree_h) hlogN
    have hloop_bound : (batches.map (fun b ↦ b.2.length)).sum * (4 * tree.height + 10) ≤
        16 * ((n + 1) ^ 2 * L) + 40 * (n + 1) ^ 2 := by
      rw [hbat_sum, hsort_len]
      calc rawEvents.length * (4 * tree.height + 10)
          ≤ (4 * (n + 1) ^ 2) * (4 * L + 10) := Nat.mul_le_mul hM_le4 (by omega)
        _ = 16 * ((n + 1) ^ 2 * L) + 40 * (n + 1) ^ 2 := by ring
    change (stripSweepLoopM wR tagged batches initOrder posOf tree none).time ≤
      (batches.map (fun b ↦ b.2.length)).sum * (4 * tree.height + 10) + batches.length at hloop_time
    have hpos_t : (buildPosOfAuxM initOrder 0 (Array.replicate N 0)).time ≤ 2 * N := by
      rw [hpos_time, hord_sz]; omega
    have hlv_t : (buildInitLeavesM tagged initOrder 0 #[]).time ≤ 2 * N := by
      rw [hlv_time, hord_sz]; omega
    have htr_t : (buildSweepTreeM wR initLeaves 0 N).time ≤ 2 * N := by omega
    have hbat_t : (groupBatchesM sortedEvents).time ≤ 4 * (n + 1) ^ 2 := by omega
    change batches.length ≤ sortedEvents.length at hbat_len
    have hbat_l : batches.length ≤ 4 * (n + 1) ^ 2 := by omega
    have hN_lin : N ≤ 2 * (n + 1) ^ 2 := by nlinarith only [hN_le]
    have hN_N1 : N * (N + 1) ≤ 6 * (n + 1) ^ 2 := by nlinarith only [hN_le]
    have h1_le : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    have hexp : 180 * (n + 1) ^ 2 * (L + 1) =
        180 * ((n + 1) ^ 2 * L) + 180 * (n + 1) ^ 2 := by ring
    rw [hexp]
    omega

/-! ### Section 3: Theorem 5.2 and Theorem 5.3 -/

/-- Algorithm for Theorem 5.2 (`main.tex:606-608`): computes a strip containing no red points
(`k_R = 0`) and minimizing blue outliers `k_B` in `O(n^2 log n)` time. -/
noncomputable def stripBlueOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ Strip :=
  stripSweepM (B.length + 1) B R

/-- Algorithm for Theorem 5.3 (`thm:opt_strip`, `main.tex:690-693`): computes a strip minimizing
the total number of outliers `k_B + k_R` in `O(n^2 log n)` time. -/
noncomputable def stripBothOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ Strip :=
  stripSweepM 1 B R

/-- **Theorem 5.2 (`main.tex:606-608`)**: Given two sets `B, R ⊂ ℝ²` of at most `n` points in
general position, we can construct a strip containing no points of `R` (`k_R = 0`) and maximizing
the number of points of `B` (minimizing `k_B`) in `O(n^2 log n)` time. -/
theorem thm_strip_blue_outliers :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup →
      GeneralPosition B.toFinset R.toFinset →
      B.length ≤ n → R.length ≤ n →
      let S := (stripBlueOutliersM B R).ret
      kR R.toFinset S.region = 0 ∧
      (∀ S' : Strip, kR R.toFinset S'.region = 0 →
        kB B.toFinset S.region ≤ kB B.toFinset S'.region) ∧
      (stripBlueOutliersM B R).time ≤ C * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  refine ⟨180, fun n B R hBnd hRnd hgp hBn hRn ↦ ?_⟩
  obtain ⟨hopt, htime⟩ := stripSweepM_spec (B.length + 1) hBnd hRnd hgp hBn hRn
  have hkB_le_len : ∀ S' : Strip, kB B.toFinset S'.region ≤ B.length := fun S' ↦ by
    rw [kB_eq_card]
    calc (blueOutliers B.toFinset S'.region).card ≤ B.toFinset.card :=
          Finset.card_le_card (fun p hp ↦ (mem_blueOutliers.mp hp).1)
      _ = B.length := List.toFinset_card_of_nodup hBnd
  have htriv_kR : kR R.toFinset defaultStrip.region = 0 :=
    kR_zero_width_strip R.toFinset (S := defaultStrip) rfl
  have hS_kR : kR R.toFinset (stripBlueOutliersM B R).ret.region = 0 := by
    have h := hopt defaultStrip
    rw [htriv_kR, mul_zero, add_zero] at h
    have hle := hkB_le_len defaultStrip
    have hmul : (B.length + 1) * kR R.toFinset (stripBlueOutliersM B R).ret.region ≤ B.length := by
      simpa [stripBlueOutliersM] using le_trans (Nat.le_add_left _ _) (le_trans h hle)
    by_contra hne
    have hge1 : 1 ≤ kR R.toFinset (stripBlueOutliersM B R).ret.region := Nat.pos_of_ne_zero hne
    have : B.length + 1 ≤ (B.length + 1) * kR R.toFinset (stripBlueOutliersM B R).ret.region :=
      Nat.le_mul_of_pos_right _ hge1
    omega
  refine ⟨hS_kR, fun S' hR' ↦ ?_, htime⟩
  have h := hopt S'
  simp only [stripBlueOutliersM] at hS_kR ⊢
  rw [hS_kR, hR', mul_zero, add_zero, add_zero] at h
  exact h

/-- **Theorem 5.3 (`thm:opt_strip`, `main.tex:690-693`)**: Given two sets `B, R ⊂ ℝ²` of at most
`n` points in general position, we can compute a strip minimizing the total number of outliers
`k_B + k_R` in `O(n^2 log n)` time. -/
theorem thm_opt_strip :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup →
      GeneralPosition B.toFinset R.toFinset →
      B.length ≤ n → R.length ≤ n →
      let S := (stripBothOutliersM B R).ret
      (∀ S' : Strip, kTotal B.toFinset R.toFinset S.region ≤
        kTotal B.toFinset R.toFinset S'.region) ∧
      (stripBothOutliersM B R).time ≤ C * (n + 1) ^ 2 * (Nat.clog 2 (2 * n + 1) + 1) := by
  refine ⟨180, fun n B R hBnd hRnd hgp hBn hRn ↦ ?_⟩
  obtain ⟨hopt, htime⟩ := stripSweepM_spec 1 hBnd hRnd hgp hBn hRn
  refine ⟨fun S' ↦ ?_, htime⟩
  have h := hopt S'
  simp only [stripBothOutliersM, kTotal_eq]
  omega

end Papers.arxiv_2401_02897
