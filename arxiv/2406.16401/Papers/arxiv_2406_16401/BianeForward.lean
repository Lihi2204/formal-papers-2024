module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Papers.arxiv_2406_16401.PermutationDepth
public import Papers.arxiv_2406_16401.WeightedMotzkin

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Forward Map of Biane's Weight-Preserving Bijection

This module constructs the forward map
`toWeightedMotzkinPath : Perm (Fin n) → WeightedMotzkinPath n` of Biane's bijection between
permutations of `Fin n` and 3-colored weighted Motzkin paths of length `n` (*Bijective Enumeration
and Sign-Imbalance for Permutation Depth and Excedances* by Sen-Peng Eu, Tung-Shan Fu, and
Yuan-Hsun Lo, `arXiv:2406.16401v1`), proves exact preservation of the four permutation statistics
`(inv, fix, exc, depth)` and their multivariate weight, and establishes the symmetry between
reverse-conjugation `revConj` and `WeightedMotzkinPath.reflect`.

## Main declarations

* `bianeStep`, `bianeHeight`, `bianeLabel`, `toWeightedMotzkinPath`: forward map assigning to
  `σ : Perm (Fin n)` a 3-colored weighted Motzkin path of length `n`.
* `qWeight_toWeightedMotzkinPath`, `pWeight_toWeightedMotzkinPath`,
  `sWeight_toWeightedMotzkinPath`, `tWeight_toWeightedMotzkinPath`,
  `weight_toWeightedMotzkinPath`: exact preservation of `(inv, fix, exc, depth)` and the
  multivariate weight $q^{\mathrm{inv}(\sigma)} p^{\mathrm{fix}(\sigma)} s^{\mathrm{exc}(\sigma)}
  t^{\mathrm{depth}(\sigma)}$.
* `revConj`, `revConj_revConj`, `toWeightedMotzkinPath_revConj`: conjugation by order-reversal
  `Fin.revPerm` and its commutation with `WeightedMotzkinPath.reflect`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex`
  (`arXiv:2406.16401v1`, Section 1):
  - Equations (1.5)–(1.6), lines 155–182: forward step/label assignment and weight preservation
    for $\Psi : \mathfrak{S}_n \to \mathcal{W}_n$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16401

open Combinatorics
open Equiv (Perm)

/-! ### Forward map of Biane's bijection -/

section BianeForward

/-- Colored Motzkin step assigned to index `i` of `σ : Perm (Fin n)`. -/
def bianeStep {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ColoredMotzkinStep :=
  if i < σ i then (if i < σ⁻¹ i then .up else .horiz1)
  else if σ i < i then (if σ⁻¹ i < i then .down else .horiz2)
  else .horiz3

/-- Definitional expansion of `bianeStep`. -/
theorem bianeStep_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeStep σ i =
      if i < σ i then (if i < σ⁻¹ i then .up else .horiz1)
      else if σ i < i then (if σ⁻¹ i < i then .down else .horiz2)
      else .horiz3 := rfl

theorem apply_eq_self_iff_inv_eq_self {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    σ x = x ↔ σ⁻¹ x = x :=
  ⟨fun h ↦ by calc σ⁻¹ x = σ⁻¹ (σ x) := by rw [h]
      _ = x := σ.symm_apply_apply x,
   fun h ↦ by calc σ x = σ (σ⁻¹ x) := by rw [h]
      _ = x := σ.apply_symm_apply x⟩

/-- `bianeStep σ i = .up` iff `i < σ i` and `i < σ⁻¹ i`. -/
theorem bianeStep_eq_up_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeStep σ i = .up ↔ i < σ i ∧ i < σ⁻¹ i := by
  rw [bianeStep_def]; split_ifs with h1 h2 h3 <;> simp_all [lt_asymm]

/-- `bianeStep σ i = .horiz1` iff `i < σ i` and `σ⁻¹ i < i`. -/
theorem bianeStep_eq_horiz1_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeStep σ i = .horiz1 ↔ i < σ i ∧ σ⁻¹ i < i := by
  rw [bianeStep_def]
  rcases lt_trichotomy i (σ i) with h1 | h1 | h1 <;>
    rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
  · rw [ite_eq_left h1, ite_eq_left h2]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h2 (lt_asymm h.2)⟩
  · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
  · rw [ite_eq_left h1, ite_eq_right (lt_asymm h2)]; exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · exfalso; exact h2.ne' ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
  · rw [ite_eq_right (fun h ↦ h.ne h1), ite_eq_right (fun h ↦ h.ne' h1)]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h.1 (h1 ▸ lt_irrefl i)⟩
  · exfalso; exact h2.ne ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
  · rw [ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (lt_asymm h2)]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h1 (lt_asymm h.1)⟩
  · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
  · rw [ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_left h2]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h1 (lt_asymm h.1)⟩

/-- `bianeStep σ i = .down` iff `σ i < i` and `σ⁻¹ i < i`. -/
theorem bianeStep_eq_down_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeStep σ i = .down ↔ σ i < i ∧ σ⁻¹ i < i := by
  rw [bianeStep_def]; split_ifs <;> simp_all [lt_asymm]

/-- `bianeStep σ i = .horiz2` iff `σ i < i` and `i < σ⁻¹ i`. -/
theorem bianeStep_eq_horiz2_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeStep σ i = .horiz2 ↔ σ i < i ∧ i < σ⁻¹ i := by
  rw [bianeStep_def]
  rcases lt_trichotomy i (σ i) with h1 | h1 | h1 <;>
    rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
  · rw [ite_eq_left h1, ite_eq_left h2]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h1 (lt_asymm h.1)⟩
  · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
  · rw [ite_eq_left h1, ite_eq_right (lt_asymm h2)]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h1 (lt_asymm h.1)⟩
  · exfalso; exact h2.ne' ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
  · rw [ite_eq_right (fun h ↦ h.ne h1), ite_eq_right (fun h ↦ h.ne' h1)]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h.1 (h1 ▸ lt_irrefl i)⟩
  · exfalso; exact h2.ne ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
  · rw [ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_right (lt_asymm h2)]
    exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
  · rw [ite_eq_right (lt_asymm h1), ite_eq_left h1, ite_eq_left h2]
    exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h2 (lt_asymm h.2)⟩

/-- `bianeStep σ i = .horiz3` iff `σ i = i`. -/
theorem bianeStep_eq_horiz3_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeStep σ i = .horiz3 ↔ σ i = i := by
  rw [bianeStep_def]
  rcases lt_trichotomy i (σ i) with h1 | h1 | h1
  · rw [ite_eq_left h1]
    by_cases h2 : i < σ⁻¹ i
    · rw [ite_eq_left h2]; exact ⟨fun h ↦ (by cases h), fun heq ↦ absurd heq h1.ne'⟩
    · rw [ite_eq_right h2]; exact ⟨fun h ↦ (by cases h), fun heq ↦ absurd heq h1.ne'⟩
  · rw [ite_eq_right (fun h ↦ h.ne h1), ite_eq_right (fun h ↦ h.ne' h1)]
    exact ⟨fun _ ↦ h1.symm, fun _ ↦ rfl⟩
  · rw [ite_eq_right (lt_asymm h1), ite_eq_left h1]
    by_cases h2 : σ⁻¹ i < i
    · rw [ite_eq_left h2]; exact ⟨fun h ↦ (by cases h), fun heq ↦ absurd heq h1.ne⟩
    · rw [ite_eq_right h2]; exact ⟨fun h ↦ (by cases h), fun heq ↦ absurd heq h1.ne⟩

/-- Height profile `0, c_0, c_1, ..., c_{n-1}, 0` with
`bianeHeight σ i.castSucc = crossingCount σ i`. -/
def bianeHeight {n : ℕ} (σ : Perm (Fin n)) (t : Fin (n + 1)) : ℕ :=
  if ht : t.val < n then crossingCount σ ⟨t.val, ht⟩ else 0

/-- `bianeHeight σ 0 = 0`. -/
theorem bianeHeight_zero {n : ℕ} (σ : Perm (Fin n)) : bianeHeight σ 0 = 0 := by
  rw [bianeHeight]
  split_ifs with h
  · exact crossingCount_zero_idx h σ
  · rfl

/-- `bianeHeight σ (Fin.last n) = 0`. -/
theorem bianeHeight_last {n : ℕ} (σ : Perm (Fin n)) : bianeHeight σ (Fin.last n) = 0 := by
  simp [bianeHeight]

/-- `bianeHeight σ i.castSucc = crossingCount σ i`. -/
theorem bianeHeight_castSucc {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeHeight σ i.castSucc = crossingCount σ i := by simp [bianeHeight, i.isLt]

/-- Consecutive heights of `bianeHeight σ` match `bianeStep σ`. -/
theorem bianeHeight_step {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (bianeStep σ i).nextHeight? (bianeHeight σ i.castSucc) = some (bianeHeight σ i.succ) := by
  rw [bianeHeight_castSucc]
  by_cases hi : i.val + 1 < n
  · have hsucc : bianeHeight σ i.succ = crossingCount σ ⟨i.val + 1, hi⟩ := by simp [bianeHeight, hi]
    rw [hsucc, crossingCount_succ σ hi]
    rcases lt_trichotomy i (σ i) with h1 | h1 | h1 <;>
      rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
    · rw [(bianeStep_eq_up_iff σ i).mpr ⟨h1, h2⟩, ColoredMotzkinStep.nextHeight?_up,
        ite_eq_left ⟨h1, h2⟩]
    · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
    · have hpos := one_le_crossingCount_of_inv_lt h2
      rcases hc : crossingCount σ i with _ | c
      · omega
      · rw [(bianeStep_eq_horiz1_iff σ i).mpr ⟨h1, h2⟩, ColoredMotzkinStep.nextHeight?_horiz1_succ,
          ← hc, ite_eq_right (fun h ↦ lt_asymm h2 h.2), ite_eq_right (fun h ↦ lt_asymm h1 h.1)]
    · exfalso; exact h2.ne' ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
    · rw [(bianeStep_eq_horiz3_iff σ i).mpr h1.symm, ColoredMotzkinStep.nextHeight?_horiz3,
        ite_eq_right (fun h ↦ h.1.ne h1), ite_eq_right (fun h ↦ h.1.ne' h1)]
    · exfalso; exact h2.ne ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
    · have hpos := one_le_crossingCount_of_lt h1
      rcases hc : crossingCount σ i with _ | c
      · omega
      · rw [(bianeStep_eq_horiz2_iff σ i).mpr ⟨h1, h2⟩, ColoredMotzkinStep.nextHeight?_horiz2_succ,
          ← hc, ite_eq_right (fun h ↦ lt_asymm h1 h.1), ite_eq_right (fun h ↦ lt_asymm h2 h.2)]
    · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
    · have hpos := one_le_crossingCount_of_down h1 h2
      rcases hc : crossingCount σ i with _ | c
      · omega
      · rw [(bianeStep_eq_down_iff σ i).mpr ⟨h1, h2⟩, ColoredMotzkinStep.nextHeight?_down_succ,
          ← hc, ite_eq_right (fun h ↦ lt_asymm h1 h.1), ite_eq_left ⟨h1, h2⟩]
        simp [hc]
  · have hlast_val : i.val + 1 = n := by omega
    rcases n with _ | m
    · exact i.elim0
    · have hi_m : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
      have hsucc_last : i.succ = Fin.last (m + 1) :=
        Fin.ext (by simp [Fin.val_last, hlast_val])
      rw [hsucc_last, bianeHeight_last, hi_m]
      by_cases hfix : σ (Fin.last m) = Fin.last m
      · rw [(bianeStep_eq_horiz3_iff σ (Fin.last m)).mpr hfix,
          ColoredMotzkinStep.nextHeight?_horiz3, crossingCount_last_eq_zero hfix]
      · have hlt : σ (Fin.last m) < Fin.last m := lt_of_le_of_ne (Fin.le_last _) hfix
        rw [(bianeStep_eq_down_iff σ (Fin.last m)).mpr ⟨hlt, (inv_last_lt_last_iff σ).mpr hlt⟩,
          crossingCount_last_eq_one hlt, ColoredMotzkinStep.nextHeight?_down_succ]

/-- Rank label assigned to step `i` of `toWeightedMotzkinPath σ`. -/
def bianeLabel {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Fin ((bianeStep σ i).labelBound (bianeHeight σ i.castSucc)) :=
  if h1 : i < σ i then
    if h2 : i < σ⁻¹ i then
      ⟨leftInv σ i, by
        have hs : bianeStep σ i = .up := (bianeStep_eq_up_iff σ i).mpr ⟨h1, h2⟩
        rw [hs, bianeHeight_castSucc, ColoredMotzkinStep.labelBound_up]
        exact Nat.lt_succ_of_le (leftInv_le_crossingCount h1)⟩
    else
      have h2' : σ⁻¹ i < i := lt_of_le_of_ne (not_lt.mp h2) fun heq ↦
        h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr heq)
      ⟨leftInv σ i, by
        have hs : bianeStep σ i = .horiz1 := (bianeStep_eq_horiz1_iff σ i).mpr ⟨h1, h2'⟩
        rw [hs, bianeHeight_castSucc, ColoredMotzkinStep.labelBound_horiz1]
        exact leftInv_lt_crossingCount h1 h2'⟩
  else if h3 : σ i < i then
    if h4 : σ⁻¹ i < i then
      ⟨rightInv σ i, by
        have hs : bianeStep σ i = .down := (bianeStep_eq_down_iff σ i).mpr ⟨h3, h4⟩
        rw [hs, bianeHeight_castSucc, ColoredMotzkinStep.labelBound_down]
        exact rightInv_lt_crossingCount h3⟩
    else
      have h4' : i < σ⁻¹ i := lt_of_le_of_ne (not_lt.mp h4) fun heq ↦
        h3.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr heq.symm)
      ⟨rightInv σ i, by
        have hs : bianeStep σ i = .horiz2 := (bianeStep_eq_horiz2_iff σ i).mpr ⟨h3, h4'⟩
        rw [hs, bianeHeight_castSucc, ColoredMotzkinStep.labelBound_horiz2]
        exact rightInv_lt_crossingCount h3⟩
  else
    ⟨0, by
      have hfix : σ i = i := le_antisymm (not_lt.mp h1) (not_lt.mp h3)
      have hs : bianeStep σ i = .horiz3 := (bianeStep_eq_horiz3_iff σ i).mpr hfix
      rw [hs, ColoredMotzkinStep.labelBound_horiz3]
      exact Nat.one_pos⟩

/-- Forward map of Biane's bijection sending `σ : Perm (Fin n)` to `WeightedMotzkinPath n`. -/
def toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) : WeightedMotzkinPath n where
  step := bianeStep σ
  height := bianeHeight σ
  height_zero := bianeHeight_zero σ
  height_last := bianeHeight_last σ
  height_step := bianeHeight_step σ
  label := bianeLabel σ

@[simp, grind =] theorem step_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (toWeightedMotzkinPath σ).step i = bianeStep σ i := rfl

@[simp, grind =] theorem height_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n))
    (t : Fin (n + 1)) : (toWeightedMotzkinPath σ).height t = bianeHeight σ t := rfl

@[simp, grind =] theorem val_label_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n))
    (i : Fin n) :
    ((toWeightedMotzkinPath σ).label i).val = match bianeStep σ i with
      | .up => leftInv σ i | .down => rightInv σ i
      | .horiz1 => leftInv σ i | .horiz2 => rightInv σ i | .horiz3 => 0 := by
  change (bianeLabel σ i).val = _
  have hval : (bianeLabel σ i).val =
      if i < σ i then if i < σ⁻¹ i then leftInv σ i else leftInv σ i
      else if σ i < i then if σ⁻¹ i < i then rightInv σ i else rightInv σ i
      else 0 := by
    dsimp only [bianeLabel]
    split_ifs <;> rfl
  rw [hval, bianeStep_def]
  split_ifs <;> rfl

/-- `toWeightedMotzkinPath` sends `qWeight` to `inversionCount σ`. -/
@[simp, grind =]
theorem qWeight_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) :
    (toWeightedMotzkinPath σ).qWeight = inversionCount σ := by
  rw [WeightedMotzkinPath.qWeight_def, inversionCount_eq_sum_bianeInversion]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstepQ : ∀ (s : ColoredMotzkinStep) (y r : ℕ)
      (hs : (toWeightedMotzkinPath σ).step i = s)
      (hy : (toWeightedMotzkinPath σ).height i.castSucc = y)
      (hr : ((toWeightedMotzkinPath σ).label i).val = r),
      (toWeightedMotzkinPath σ).stepQWeight i =
        match s with
        | .up => r | .down => 2 * y - 1 + r | .horiz1 => y + r | .horiz2 => y + r
        | .horiz3 => 2 * y := by
    intro s y r hs hy hr
    rw [WeightedMotzkinPath.stepQWeight_def]
    dsimp only
    rw [← hr, ← hy]
    clear hr hy
    generalize ((toWeightedMotzkinPath σ).label i).val = v
    rw [step_toWeightedMotzkinPath] at hs
    cases s <;> simp [hs]
  have hval := val_label_toWeightedMotzkinPath σ i
  rcases lt_trichotomy i (σ i) with h1 | h1 | h1 <;>
    rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
  · have hs : bianeStep σ i = .up := (bianeStep_eq_up_iff σ i).mpr ⟨h1, h2⟩
    rw [hstepQ .up (crossingCount σ i) (leftInv σ i) hs (bianeHeight_castSucc σ i)
      (by rw [hval, hs]), bianeInversion_of_up h1 h2]
  · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
  · have hs : bianeStep σ i = .horiz1 := (bianeStep_eq_horiz1_iff σ i).mpr ⟨h1, h2⟩
    rw [hstepQ .horiz1 (crossingCount σ i) (leftInv σ i) hs (bianeHeight_castSucc σ i)
      (by rw [hval, hs]), bianeInversion_of_horiz_excedance h1 h2]
  · exfalso; exact h2.ne' ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
  · have hs : bianeStep σ i = .horiz3 := (bianeStep_eq_horiz3_iff σ i).mpr h1.symm
    rw [hstepQ .horiz3 (crossingCount σ i) 0 hs (bianeHeight_castSucc σ i)
      (by rw [hval, hs]), bianeInversion_of_fixed h1.symm]
  · exfalso; exact h2.ne ((apply_eq_self_iff_inv_eq_self σ i).mp h1.symm)
  · have hs : bianeStep σ i = .horiz2 := (bianeStep_eq_horiz2_iff σ i).mpr ⟨h1, h2⟩
    rw [hstepQ .horiz2 (crossingCount σ i) (rightInv σ i) hs (bianeHeight_castSucc σ i)
      (by rw [hval, hs]), bianeInversion_of_horiz_deficiency h1 h2]
  · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
  · have hs : bianeStep σ i = .down := (bianeStep_eq_down_iff σ i).mpr ⟨h1, h2⟩
    rw [hstepQ .down (crossingCount σ i) (rightInv σ i) hs (bianeHeight_castSucc σ i)
      (by rw [hval, hs]), bianeInversion_of_down h1 h2]

/-- `toWeightedMotzkinPath` sends `pWeight` to `σ.fixedPointCount`. -/
@[simp, grind =]
theorem pWeight_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) :
    (toWeightedMotzkinPath σ).pWeight = σ.fixedPointCount := by
  rw [WeightedMotzkinPath.pWeight_def, Equiv.Perm.fixedPointCount_eq_card_filter,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WeightedMotzkinPath.stepPWeight_def, step_toWeightedMotzkinPath]
  by_cases h : σ i = i
  · rw [(bianeStep_eq_horiz3_iff σ i).mpr h, ite_eq_left h]
  · have hne : bianeStep σ i ≠ .horiz3 := mt (bianeStep_eq_horiz3_iff σ i).mp h
    rw [ite_eq_right h]; cases hs : bianeStep σ i <;> first | rfl | exact absurd hs hne

/-- `toWeightedMotzkinPath` sends `sWeight` to `σ.excedanceCount`. -/
@[simp, grind =]
theorem sWeight_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) :
    (toWeightedMotzkinPath σ).sWeight = σ.excedanceCount := by
  rw [WeightedMotzkinPath.sWeight_def, Equiv.Perm.excedanceCount_eq_card_filter,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WeightedMotzkinPath.stepSWeight_def, step_toWeightedMotzkinPath]
  rcases lt_trichotomy i (σ i) with h1 | h1 | h1
  · rw [ite_eq_left h1]
    rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
    · rw [(bianeStep_eq_up_iff σ i).mpr ⟨h1, h2⟩]
    · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
    · rw [(bianeStep_eq_horiz1_iff σ i).mpr ⟨h1, h2⟩]
  · rw [ite_eq_right (fun h ↦ h.ne h1), (bianeStep_eq_horiz3_iff σ i).mpr h1.symm]
  · rw [ite_eq_right (lt_asymm h1)]
    rcases lt_trichotomy i (σ⁻¹ i) with h2 | h2 | h2
    · rw [(bianeStep_eq_horiz2_iff σ i).mpr ⟨h1, h2⟩]
    · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr h2.symm)
    · rw [(bianeStep_eq_down_iff σ i).mpr ⟨h1, h2⟩]

/-- `toWeightedMotzkinPath` sends `tWeight` to `depth σ`. -/
@[simp, grind =]
theorem tWeight_toWeightedMotzkinPath {n : ℕ} (σ : Perm (Fin n)) :
    (toWeightedMotzkinPath σ).tWeight = depth σ := by
  rw [WeightedMotzkinPath.tWeight_eq_area, WeightedMotzkinPath.area_def,
    ← sum_crossingCount_eq_depth]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [height_toWeightedMotzkinPath, bianeHeight_castSucc]

/-- Multivariate weight preservation under `toWeightedMotzkinPath`. -/
theorem weight_toWeightedMotzkinPath {R : Type*} [CommSemiring R] (q p s t : R)
    {n : ℕ} (σ : Perm (Fin n)) :
    (toWeightedMotzkinPath σ).weight q p s t =
      q ^ inversionCount σ * p ^ σ.fixedPointCount * s ^ σ.excedanceCount * t ^ depth σ := by
  rw [WeightedMotzkinPath.weight_eq_pow, qWeight_toWeightedMotzkinPath,
    pWeight_toWeightedMotzkinPath, sWeight_toWeightedMotzkinPath, tWeight_toWeightedMotzkinPath]

/-- Conjugation by order-reversal `Fin.revPerm`. -/
def revConj {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin n) :=
  Fin.revPerm * σ * Fin.revPerm

/-- Evaluation of `revConj σ` at `i`. -/
@[simp, grind =]
theorem revConj_apply {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    revConj σ i = (σ i.rev).rev := rfl

/-- `revConj` is an involution on `Perm (Fin n)`. -/
@[simp, grind =]
theorem revConj_revConj {n : ℕ} (σ : Perm (Fin n)) : revConj (revConj σ) = σ := by
  ext i; simp [revConj_apply]

/-- `toWeightedMotzkinPath` intertwines `revConj` with `WeightedMotzkinPath.reflect`. -/
theorem toWeightedMotzkinPath_revConj {n : ℕ} (σ : Perm (Fin n)) :
    toWeightedMotzkinPath (revConj σ) = (toWeightedMotzkinPath σ).reflect := by
  have hinv : (revConj σ)⁻¹ = revConj σ⁻¹ := by ext i; simp [revConj, mul_assoc]
  have hstep :
      (toWeightedMotzkinPath (revConj σ)).step = (toWeightedMotzkinPath σ).reflect.step := by
    funext i
    rw [step_toWeightedMotzkinPath, WeightedMotzkinPath.step_reflect, step_toWeightedMotzkinPath]
    rcases lt_trichotomy i.rev (σ i.rev) with h1 | h1 | h1 <;>
      rcases lt_trichotomy i.rev (σ⁻¹ i.rev) with h2 | h2 | h2
    · have hr1 : (revConj σ) i < i := by
        rw [revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h1
      have hr2 : (revConj σ)⁻¹ i < i := by
        rw [hinv, revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h2
      rw [(bianeStep_eq_up_iff σ i.rev).mpr ⟨h1, h2⟩, ColoredMotzkinStep.reflect_up,
        (bianeStep_eq_down_iff (revConj σ) i).mpr ⟨hr1, hr2⟩]
    · exfalso; exact h1.ne' ((apply_eq_self_iff_inv_eq_self σ i.rev).mpr h2.symm)
    · have hr1 : (revConj σ) i < i := by
        rw [revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h1
      have hr2 : i < (revConj σ)⁻¹ i := by
        rw [hinv, revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h2
      rw [(bianeStep_eq_horiz1_iff σ i.rev).mpr ⟨h1, h2⟩, ColoredMotzkinStep.reflect_horiz1,
        (bianeStep_eq_horiz2_iff (revConj σ) i).mpr ⟨hr1, hr2⟩]
    · exfalso; exact h2.ne' ((apply_eq_self_iff_inv_eq_self σ i.rev).mp h1.symm)
    · have hr : (revConj σ) i = i := by rw [revConj_apply, h1.symm, Fin.rev_rev]
      rw [(bianeStep_eq_horiz3_iff σ i.rev).mpr h1.symm, ColoredMotzkinStep.reflect_horiz3,
        (bianeStep_eq_horiz3_iff (revConj σ) i).mpr hr]
    · exfalso; exact h2.ne ((apply_eq_self_iff_inv_eq_self σ i.rev).mp h1.symm)
    · have hr1 : i < (revConj σ) i := by
        rw [revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h1
      have hr2 : (revConj σ)⁻¹ i < i := by
        rw [hinv, revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h2
      rw [(bianeStep_eq_horiz2_iff σ i.rev).mpr ⟨h1, h2⟩, ColoredMotzkinStep.reflect_horiz2,
        (bianeStep_eq_horiz1_iff (revConj σ) i).mpr ⟨hr1, hr2⟩]
    · exfalso; exact h1.ne ((apply_eq_self_iff_inv_eq_self σ i.rev).mpr h2.symm)
    · have hr1 : i < (revConj σ) i := by
        rw [revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h1
      have hr2 : i < (revConj σ)⁻¹ i := by
        rw [hinv, revConj_apply]; simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr h2
      rw [(bianeStep_eq_down_iff σ i.rev).mpr ⟨h1, h2⟩, ColoredMotzkinStep.reflect_down,
        (bianeStep_eq_up_iff (revConj σ) i).mpr ⟨hr1, hr2⟩]
  refine WeightedMotzkinPath.ext hstep fun i ↦ ?_
  rw [val_label_toWeightedMotzkinPath, WeightedMotzkinPath.val_label_reflect,
    val_label_toWeightedMotzkinPath]
  have hli : leftInv (revConj σ) i = rightInv σ i.rev := by
    rw [leftInv_def, rightInv_def]
    refine Finset.card_bij (fun j _ ↦ j.rev) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (by simpa using hj.2.1), ?_⟩
      simpa [revConj_apply, Fin.rev_lt_rev] using hj.2.2
    · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨k.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.rev_rev k⟩
      · simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hk.2.1
      · simpa [revConj_apply, Fin.rev_rev] using Fin.rev_lt_rev.mpr hk.2.2
  have hri : rightInv (revConj σ) i = leftInv σ i.rev := by
    rw [rightInv_def, leftInv_def]
    refine Finset.card_bij (fun k _ ↦ k.rev) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (by simpa using hk.2.1), ?_⟩
      simpa [revConj_apply, Fin.rev_lt_rev] using hk.2.2
    · intro k₁ _ k₂ _ h; exact Fin.rev_injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.rev_rev j⟩
      · simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hj.2.1
      · simpa [revConj_apply, Fin.rev_rev] using Fin.rev_lt_rev.mpr hj.2.2
  have hsi := congrFun hstep i
  rw [step_toWeightedMotzkinPath, WeightedMotzkinPath.step_reflect, step_toWeightedMotzkinPath]
    at hsi
  rw [hsi]
  cases bianeStep σ i.rev <;> simp [hli, hri]

end BianeForward

end Papers.arxiv_2406_16401
