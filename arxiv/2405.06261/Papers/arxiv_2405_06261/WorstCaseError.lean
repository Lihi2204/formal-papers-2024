module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, "On
   Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error",
   arXiv:2405.06261 (v1), https://arxiv.org/abs/2405.06261. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06261.VarianceSensitivity

import Mathlib.Tactic

/-!
# Worst-Case Clipping Errors (`arXiv:2405.06261v1`, §4 & App. E)

This module formalizes Section 4 (`var.tex`) and Appendix E (`varworst.tex`) of V. Arvind
Rameshwar and Anshoo Tandon, *On Improving the Composition Privacy Loss in Differential Privacy for
Fixed Estimation Error* (`arXiv:2405.06261v1`):

- **Worst-case clipping error definitions (`var.tex:5-19`)**: `meanClipError`,
  `worstMeanClipError`, `varClipError`, `worstVarClipError`, continuity, boundedness, and
  zero-error specialization when `∀ ℓ, m ℓ ≤ Γ ℓ`.
- **Worst-case mean clipping error (`thm:meanworst`, `var.tex:21-27`)**: `thm_meanworst` and
  `thm_meanworst_of_le`.
- **Appendix E decomposition (`varworst.tex:18-85`)**: `keptMean`, `droppedMean`, `droppedVar`,
  `eq_app4`, `eq_app5`, `eq_app6`, `lem_app3`, and `lem_app4`.
- **Case-1 disproof & sharp repair for `thm:varworst` (`var.tex:29-40`, `varworst.tex:8-89`)**:
  `disproof_varworst_literal_gt` and `disproof_varworst_literal_le` refuting the reversed
  inequalities in `var.tex:35-37`, followed by the sharp repaired `thm_varworst` and
  `thm_varworst_of_le` matching Appendix E, and `nonvacuity_worstCaseError`.
-/

namespace Papers.arxiv_2405_06261

open MeasureTheory InformationTheory

public section

/-! ## Worst-case clipping error definitions (`var.tex:5-19`) -/

/-- Clipping error (bias) for the sample mean on dataset `D`:
`E_μ(D) := |μ(D) - μ_clip(D)|` (`var.tex:6`). -/
noncomputable def meanClipError {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  |singleMean D - singleClippedMean Γ D|

lemma meanClipError_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    meanClipError Γ D = |singleMean D - singleClippedMean Γ D| := by
  unfold meanClipError
  rfl

lemma meanClipError_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : 0 ≤ meanClipError Γ D := by
  rw [meanClipError_def]
  exact abs_nonneg _

lemma continuous_meanClipError {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    Continuous (meanClipError (m := m) (U := U) Γ) := by
  rw [show meanClipError (m := m) (U := U) Γ =
      fun D ↦ |singleMean D - singleClippedMean Γ D| from funext (meanClipError_def Γ)]
  exact ((continuous_singleMean m U).sub (continuous_singleClippedMean m U Γ)).abs

/-- Worst-case clipping error for the sample mean (`var.tex:10`):
`E_μ := sup_{D ∈ GridDataset m U} E_μ(D)`. -/
noncomputable def worstMeanClipError {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) : ℝ :=
  sSup { r : ℝ | ∃ D : GridDataset m U, r = meanClipError Γ D }

lemma worstMeanClipError_def {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    worstMeanClipError m U Γ = sSup { r : ℝ | ∃ D : GridDataset m U, r = meanClipError Γ D } := by
  unfold worstMeanClipError
  rfl

lemma worstMeanClipError_nonneg {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    0 ≤ worstMeanClipError m U Γ := by
  rw [worstMeanClipError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨D, rfl⟩
  exact meanClipError_nonneg Γ D

lemma bddAbove_meanClipError {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    BddAbove { r : ℝ | ∃ D : GridDataset m U, r = meanClipError Γ D } := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_meanClipError m U Γ)).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact hC ⟨D, Set.mem_univ D, rfl⟩

lemma meanClipError_le_worstMeanClipError {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    meanClipError Γ D ≤ worstMeanClipError m U Γ := by
  rw [worstMeanClipError_def]
  exact le_csSup (bddAbove_meanClipError m U Γ) ⟨D, rfl⟩

/-- Clipping error (bias) for the sample variance on dataset `D`:
`E_Var(D) := |Var(D) - Var_clip(D)|` (`var.tex:14`). -/
noncomputable def varClipError {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  |singleVar D - singleClippedVar Γ D|

lemma varClipError_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    varClipError Γ D = |singleVar D - singleClippedVar Γ D| := by
  unfold varClipError
  rfl

lemma varClipError_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : 0 ≤ varClipError Γ D := by
  rw [varClipError_def]
  exact abs_nonneg _

lemma continuous_varClipError {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    Continuous (varClipError (m := m) (U := U) Γ) := by
  rw [show varClipError (m := m) (U := U) Γ =
      fun D ↦ |singleVar D - singleClippedVar Γ D| from funext (varClipError_def Γ)]
  exact ((continuous_singleVar m U).sub (continuous_singleClippedVar m U Γ)).abs

/-- Worst-case clipping error for the sample variance (`var.tex:18`):
`E_Var := sup_{D ∈ GridDataset m U} E_Var(D)`. -/
noncomputable def worstVarClipError {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) : ℝ :=
  sSup { r : ℝ | ∃ D : GridDataset m U, r = varClipError Γ D }

lemma worstVarClipError_def {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    worstVarClipError m U Γ = sSup { r : ℝ | ∃ D : GridDataset m U, r = varClipError Γ D } := by
  unfold worstVarClipError
  rfl

lemma worstVarClipError_nonneg {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    0 ≤ worstVarClipError m U Γ := by
  rw [worstVarClipError_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨D, rfl⟩
  exact varClipError_nonneg Γ D

lemma bddAbove_varClipError {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (Γ : Fin L → ℕ) :
    BddAbove { r : ℝ | ∃ D : GridDataset m U, r = varClipError Γ D } := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_varClipError m U Γ)).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact hC ⟨D, Set.mem_univ D, rfl⟩

lemma varClipError_le_worstVarClipError {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    varClipError Γ D ≤ worstVarClipError m U Γ := by
  rw [worstVarClipError_def]
  exact le_csSup (bddAbove_varClipError m U Γ) ⟨D, rfl⟩

/-! ## Kept/dropped partitions and Appendix E variance identities (`varworst.tex:18-54`) -/

private def keptFinset {L : ℕ} (m Γ : Fin L → ℕ) : Finset ((ℓ : Fin L) × Fin (m ℓ)) :=
  Finset.univ.filter fun p ↦ (p.2 : ℕ) < clipCount m Γ p.1

private def droppedFinset {L : ℕ} (m Γ : Fin L → ℕ) : Finset ((ℓ : Fin L) × Fin (m ℓ)) :=
  Finset.univ.filter fun p ↦ clipCount m Γ p.1 ≤ (p.2 : ℕ)

private lemma sum_fin_ite_lt_nat (n h : ℕ) (hn : h ≤ n) :
    ∑ j : Fin n, (if (j : ℕ) < h then 1 else 0) = h := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < h then 1 else 0)]
  conv_lhs => rw [(Nat.add_sub_cancel' hn).symm, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi),
    Finset.sum_congr rfl fun _ _ ↦ ite_eq_right (by omega), Finset.sum_const,
    Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

private lemma keptFinset_card {L : ℕ} (m Γ : Fin L → ℕ) :
    (keptFinset m Γ).card = singleTotalSamples (clipCount m Γ) := by
  rw [keptFinset, Finset.card_filter, Fintype.sum_sigma, singleTotalSamples_def]
  exact Finset.sum_congr rfl fun ℓ _ ↦
    sum_fin_ite_lt_nat (m ℓ) (clipCount m Γ ℓ) (clipCount_le_right m Γ ℓ)

private lemma droppedFinset_eq_sdiff {L : ℕ} (m Γ : Fin L → ℕ) :
    droppedFinset m Γ = Finset.univ \ keptFinset m Γ := by
  ext p
  simp only [droppedFinset, keptFinset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and, not_lt]

private lemma droppedFinset_card {L : ℕ} (m Γ : Fin L → ℕ) :
    (droppedFinset m Γ).card = singleTotalSamples m - singleTotalSamples (clipCount m Γ) := by
  rw [droppedFinset_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [← singleTotalSamples_def, keptFinset_card]

private lemma lt_clipCount_iff {L : ℕ} {m Γ : Fin L → ℕ} {ℓ : Fin L} (j : Fin (m ℓ)) :
    (j : ℕ) < clipCount m Γ ℓ ↔ (j : ℕ) < Γ ℓ := by
  rw [clipCount_def, lt_min_iff]
  exact and_iff_left j.2

private lemma sum_keptFinset {L : ℕ} (m Γ : Fin L → ℕ) (f : (ℓ : Fin L) → Fin (m ℓ) → ℝ) :
    ∑ p ∈ keptFinset m Γ, f p.1 p.2 =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if (j : ℕ) < Γ ℓ then f ℓ j else 0 := by
  rw [keptFinset, Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < Γ ℓ
  · rw [ite_eq_left ((lt_clipCount_iff j).mpr hj), ite_eq_left hj]
  · rw [ite_eq_right fun h ↦ hj ((lt_clipCount_iff j).mp h), ite_eq_right hj]

private lemma sum_droppedFinset {L : ℕ} (m Γ : Fin L → ℕ) (f : (ℓ : Fin L) → Fin (m ℓ) → ℝ) :
    ∑ p ∈ droppedFinset m Γ, f p.1 p.2 =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if clipCount m Γ ℓ ≤ (j : ℕ) then f ℓ j else 0 := by
  rw [droppedFinset, Finset.sum_filter, Fintype.sum_sigma]

private lemma sum_kept_add_sum_dropped {L : ℕ} (m Γ : Fin L → ℕ)
    (f : (ℓ : Fin L) → Fin (m ℓ) → ℝ) :
    ∑ p ∈ keptFinset m Γ, f p.1 p.2 + ∑ p ∈ droppedFinset m Γ, f p.1 p.2 =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), f ℓ j := by
  rw [droppedFinset_eq_sdiff, add_comm,
    Finset.sum_sdiff (Finset.subset_univ (keptFinset m Γ)), Fintype.sum_sigma]

private lemma finset_mean_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc 0 U) : (∑ i ∈ s, f i) / (s.card : ℝ) ∈ Set.Icc 0 U := by
  by_cases h0 : s.card = 0
  · simp [h0, hU]
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : ∑ i ∈ s, f i ≤ (s.card : ℝ) * U := calc
      ∑ i ∈ s, f i ≤ ∑ _i ∈ s, U := Finset.sum_le_sum fun i hi ↦ (hf i hi).2
      _ = (s.card : ℝ) * U := by simp
    exact ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ (hf i hi).1) hpos.le,
      (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hle)⟩

private lemma sum_sq_sub_eq_mean {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    let μ := (∑ i ∈ s, f i) / (s.card : ℝ)
    ∑ i ∈ s, (f i - c) ^ 2 = ∑ i ∈ s, (f i - μ) ^ 2 + (s.card : ℝ) * (μ - c) ^ 2 := by
  intro μ
  by_cases h0 : s.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · have hz : ∑ i ∈ s, (f i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0), sub_self]
    have hc : ∀ i, (f i - c) ^ 2 = (f i - μ) ^ 2 + 2 * (μ - c) * (f i - μ) + (μ - c) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]

/-- Sample mean of the retained samples `A` (`μ(A)`, `varworst.tex:20`), equal to
`singleClippedMean Γ D`. -/
noncomputable def keptMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  singleClippedMean Γ D

lemma keptMean_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    keptMean Γ D = singleClippedMean Γ D := by
  unfold keptMean
  rfl

lemma keptMean_eq_singleMean_clipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    keptMean Γ D = singleMean (clipGridDataset Γ D) := by
  rw [keptMean_def, singleClippedMean_eq_singleMean_clipGridDataset]

private lemma keptMean_eq_finset_div {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    keptMean Γ D = (∑ p ∈ keptFinset m Γ, D.samples p.1 p.2) / ((keptFinset m Γ).card : ℝ) := by
  rw [keptMean_def, singleClippedMean_def, sum_keptFinset, keptFinset_card,
    singleTotalSamples_def]
  simp_rw [← clipCount_def]

lemma keptMean_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (D : GridDataset m U) : keptMean Γ D ∈ Set.Icc 0 U := by
  rw [keptMean_eq_finset_div]
  exact finset_mean_mem_Icc (keptFinset m Γ) (fun p ↦ D.samples p.1 p.2) hU
    fun p _ ↦ D.mem_Icc p.1 p.2

/-- Sample mean of the dropped samples `A^c` (`μ(A^c)`, `varworst.tex:24`), equal to `0` when no
samples are dropped. -/
noncomputable def droppedMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if clipCount m Γ ℓ ≤ (j : ℕ) then D.samples ℓ j else 0) /
    ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ)

lemma droppedMean_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    droppedMean Γ D =
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if clipCount m Γ ℓ ≤ (j : ℕ) then D.samples ℓ j else 0) /
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) := by
  unfold droppedMean
  rfl

private lemma droppedMean_eq_finset_div {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    droppedMean Γ D =
      (∑ p ∈ droppedFinset m Γ, D.samples p.1 p.2) / ((droppedFinset m Γ).card : ℝ) := by
  rw [droppedMean_def, sum_droppedFinset, droppedFinset_card]

lemma droppedMean_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (D : GridDataset m U) : droppedMean Γ D ∈ Set.Icc 0 U := by
  rw [droppedMean_eq_finset_div]
  exact finset_mean_mem_Icc (droppedFinset m Γ) (fun p ↦ D.samples p.1 p.2) hU
    fun p _ ↦ D.mem_Icc p.1 p.2

/-- Conditional sample variance of the dropped samples `A^c` (`E[(X - μ(A^c))² | X ∈ A^c]`),
equal to `0` when no samples are dropped. -/
noncomputable def droppedVar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
    if clipCount m Γ ℓ ≤ (j : ℕ) then (D.samples ℓ j - droppedMean Γ D) ^ 2 else 0) /
    ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ)

lemma droppedVar_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    droppedVar Γ D =
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
        if clipCount m Γ ℓ ≤ (j : ℕ) then (D.samples ℓ j - droppedMean Γ D) ^ 2 else 0) /
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) := by
  unfold droppedVar
  rfl

lemma droppedVar_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : 0 ≤ droppedVar Γ D := by
  rw [droppedVar_def]
  refine div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Nat.cast_nonneg _)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma mul_keptMean_eq_sum {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    (singleTotalSamples (clipCount m Γ) : ℝ) * keptMean Γ D =
      ∑ p ∈ keptFinset m Γ, D.samples p.1 p.2 := by
  rw [keptMean_eq_finset_div, keptFinset_card]
  by_cases hK : singleTotalSamples (clipCount m Γ) = 0
  · have hemp : keptFinset m Γ = ∅ :=
      Finset.card_eq_zero.mp (by rw [keptFinset_card, hK])
    rw [hK, hemp, Nat.cast_zero, zero_mul, Finset.sum_empty]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK)

private lemma mul_droppedMean_eq_sum {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) * droppedMean Γ D =
      ∑ p ∈ droppedFinset m Γ, D.samples p.1 p.2 := by
  rw [droppedMean_eq_finset_div, droppedFinset_card]
  by_cases hR : singleTotalSamples m - singleTotalSamples (clipCount m Γ) = 0
  · have hemp : droppedFinset m Γ = ∅ :=
      Finset.card_eq_zero.mp (by rw [droppedFinset_card, hR])
    rw [hR, hemp, Nat.cast_zero, zero_mul, Finset.sum_empty]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hR)

private lemma mul_singleClippedVar_eq_sum {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    (singleTotalSamples (clipCount m Γ) : ℝ) * singleClippedVar Γ D =
      ∑ p ∈ keptFinset m Γ, (D.samples p.1 p.2 - keptMean Γ D) ^ 2 := by
  rw [singleClippedVar_def, ← keptMean_def, ← sum_keptFinset, singleTotalSamples_def]
  simp_rw [← clipCount_def]
  by_cases hK : ∑ ℓ : Fin L, clipCount m Γ ℓ = 0
  · have hemp : keptFinset m Γ = ∅ :=
      Finset.card_eq_zero.mp (by rw [keptFinset_card, singleTotalSamples_def, hK])
    rw [hK, hemp, Nat.cast_zero, zero_mul, Finset.sum_empty]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK)

private lemma mul_droppedVar_eq_sum {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) * droppedVar Γ D =
      ∑ p ∈ droppedFinset m Γ, (D.samples p.1 p.2 - droppedMean Γ D) ^ 2 := by
  rw [droppedVar_def, ← sum_droppedFinset]
  by_cases hR : singleTotalSamples m - singleTotalSamples (clipCount m Γ) = 0
  · have hemp : droppedFinset m Γ = ∅ :=
      Finset.card_eq_zero.mp (by rw [droppedFinset_card, hR])
    rw [hR, hemp, Nat.cast_zero, zero_mul, Finset.sum_empty]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hR)

lemma singleMean_eq_weighted_kept_dropped {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    (singleTotalSamples m : ℝ) * singleMean D =
      (singleTotalSamples (clipCount m Γ) : ℝ) * keptMean Γ D +
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) *
          droppedMean Γ D := by
  rw [mul_keptMean_eq_sum, mul_droppedMean_eq_sum, sum_kept_add_sum_dropped]
  by_cases hm : singleTotalSamples m = 0
  · have hm0 : ∀ ℓ : Fin L, m ℓ = 0 := by
      rw [singleTotalSamples_def, Finset.sum_eq_zero_iff] at hm
      exact fun ℓ ↦ hm ℓ (Finset.mem_univ ℓ)
    rw [hm, Nat.cast_zero, zero_mul]
    exact (Finset.sum_eq_zero fun ℓ _ ↦ by simp [hm0 ℓ]).symm
  · rw [singleMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]

/-- Variance decomposition along retained (`A`) and dropped (`A^c`) samples (`eq:app4`,
`varworst.tex:38-39`). -/
theorem eq_app4 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleVar D =
      (singleMean D - keptMean Γ D) ^ 2 *
        ((singleTotalSamples (clipCount m Γ) : ℝ) / (singleTotalSamples m : ℝ)) +
      singleClippedVar Γ D *
        ((singleTotalSamples (clipCount m Γ) : ℝ) / (singleTotalSamples m : ℝ)) +
      (singleMean D - droppedMean Γ D) ^ 2 *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) +
      droppedVar Γ D *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) := by
  by_cases hm : singleTotalSamples m = 0
  · simp [singleVar_def, hm]
  · have hNne : (singleTotalSamples m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hkept := sum_sq_sub_eq_mean (keptFinset m Γ) (fun p ↦ D.samples p.1 p.2) (singleMean D)
    dsimp only at hkept
    rw [← keptMean_eq_finset_div, keptFinset_card, ← mul_singleClippedVar_eq_sum] at hkept
    have hdrop := sum_sq_sub_eq_mean (droppedFinset m Γ) (fun p ↦ D.samples p.1 p.2)
      (singleMean D)
    dsimp only at hdrop
    rw [← droppedMean_eq_finset_div, droppedFinset_card, ← mul_droppedVar_eq_sum] at hdrop
    rw [singleVar_def, ← sum_kept_add_sum_dropped m Γ
        (fun ℓ j ↦ (D.samples ℓ j - singleMean D) ^ 2), hkept, hdrop]
    field_simp [hNne]
    ring

/-- Clipped variance split along `P(A) + P(A^c) = 1` (`eq:app5`, `varworst.tex:46`). -/
theorem eq_app5 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleClippedVar Γ D =
      singleClippedVar Γ D *
        ((singleTotalSamples (clipCount m Γ) : ℝ) / (singleTotalSamples m : ℝ)) +
      singleClippedVar Γ D *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) := by
  by_cases hm : singleTotalSamples m = 0
  · have hK : singleTotalSamples (clipCount m Γ) = 0 :=
      Nat.eq_zero_of_le_zero (hm ▸ singleTotalSamples_clipCount_le m Γ)
    have hK' : ∑ ℓ : Fin L, min (Γ ℓ) (m ℓ) = 0 := by
      simpa [singleTotalSamples_def, clipCount_def] using hK
    rw [singleClippedVar_def, hK']
    simp
  · have hNne : (singleTotalSamples m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hsum : (singleTotalSamples (clipCount m Γ) : ℝ) +
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) =
        (singleTotalSamples m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (singleTotalSamples_clipCount_le m Γ)
    rw [← mul_add, ← add_div, hsum, div_self hNne, mul_one]

/-- Exact variance difference identity (`eq:app6`, `varworst.tex:50-54`). -/
theorem eq_app6 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleVar D - singleClippedVar Γ D =
      (singleMean D - keptMean Γ D) ^ 2 *
        ((singleTotalSamples (clipCount m Γ) : ℝ) / (singleTotalSamples m : ℝ)) +
      (singleMean D - droppedMean Γ D) ^ 2 *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) +
      droppedVar Γ D *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) -
      singleClippedVar Γ D *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) := by
  rw [eq_app4 Γ D]
  nth_rw 2 [eq_app5 Γ D]
  ring

private lemma singleClippedVar_sub_singleVar_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleClippedVar Γ D - singleVar D ≤
      U ^ 2 / 4 *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) := by
  have h1 : 0 ≤ (singleMean D - keptMean Γ D) ^ 2 *
      ((singleTotalSamples (clipCount m Γ) : ℝ) / (singleTotalSamples m : ℝ)) := by positivity
  have h2 : 0 ≤ (singleMean D - droppedMean Γ D) ^ 2 *
      (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
        (singleTotalSamples m : ℝ)) := by positivity
  have h3 : 0 ≤ droppedVar Γ D *
      (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
        (singleTotalSamples m : ℝ)) :=
    mul_nonneg (droppedVar_nonneg Γ D) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hdiff : singleClippedVar Γ D - singleVar D ≤
      singleClippedVar Γ D *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) := by
    linarith [eq_app6 Γ D]
  have hcv : singleClippedVar Γ D ≤ U ^ 2 / 4 := by
    rw [singleClippedVar_eq_singleVar_clipGridDataset]
    exact singleVar_le_sq_div_four (clipGridDataset Γ D)
  exact hdiff.trans (mul_le_mul_of_nonneg_right hcv
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-! ## Zero-error cases and `thm:meanworst` (`var.tex:21-31`) -/

private noncomputable def twoValuedClipDataset {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (t : ℕ) : GridDataset m U :=
  let S := droppedFinset m Γ
  let e : S ≃ Fin (singleTotalSamples m - singleTotalSamples (clipCount m Γ)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, droppedFinset_card])
  { samples := fun ℓ j ↦
      if h : (⟨ℓ, j⟩ : (ℓ' : Fin L) × Fin (m ℓ')) ∈ S then
        if (e ⟨⟨ℓ, j⟩, h⟩ : ℕ) < t then 0 else U
      else 0
    mem_Icc := fun ℓ j ↦ by
      split_ifs <;> [exact ⟨le_rfl, hU⟩; exact ⟨hU, le_rfl⟩; exact ⟨le_rfl, hU⟩] }

private lemma twoValuedClipDataset_samples_kept {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (t : ℕ) {ℓ : Fin L} {j : Fin (m ℓ)}
    (hj : (j : ℕ) < clipCount m Γ ℓ) :
    (twoValuedClipDataset m Γ hU t).samples ℓ j = 0 := by
  unfold twoValuedClipDataset
  dsimp only
  have hnot : (⟨ℓ, j⟩ : (ℓ' : Fin L) × Fin (m ℓ')) ∉ droppedFinset m Γ := by
    simp only [droppedFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact hj
  exact dite_eq_right hnot

private lemma twoValuedClipDataset_sum {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) {t : ℕ} (ht : t ≤ singleTotalSamples m - singleTotalSamples (clipCount m Γ))
    (f : ℝ → ℝ) :
    ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), f ((twoValuedClipDataset m Γ hU t).samples ℓ j) =
      ((singleTotalSamples (clipCount m Γ) + t : ℕ) : ℝ) * f 0 +
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) - t : ℕ) : ℝ) * f U := by
  let D := twoValuedClipDataset m Γ hU t
  let S := droppedFinset m Γ
  let R := singleTotalSamples m - singleTotalSamples (clipCount m Γ)
  let e : S ≃ Fin R := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, droppedFinset_card])
  have hkept : ∑ p ∈ keptFinset m Γ, f (D.samples p.1 p.2) =
      (singleTotalSamples (clipCount m Γ) : ℝ) * f 0 := by
    have hcongr : ∑ p ∈ keptFinset m Γ, f (D.samples p.1 p.2) = ∑ _p ∈ keptFinset m Γ, f 0 :=
      Finset.sum_congr rfl fun p hp ↦ by
        simp only [keptFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [twoValuedClipDataset_samples_kept m Γ hU t hp]
    rw [hcongr, Finset.sum_const, keptFinset_card, nsmul_eq_mul]
  have hdrop : ∑ p ∈ S, f (D.samples p.1 p.2) =
      (t : ℝ) * f 0 + ((R - t : ℕ) : ℝ) * f U := by
    have hcongr : ∑ p : S, f (D.samples p.1.1 p.1.2) =
        ∑ q : Fin R, (if (q : ℕ) < t then f 0 else f U) := by
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      unfold D twoValuedClipDataset
      dsimp only
      rw [dite_eq_left p.2]
      by_cases hq : (e p : ℕ) < t
      · rw [ite_eq_left hq, ite_eq_left hq]
      · rw [ite_eq_right hq, ite_eq_right hq]
    have hfin : ∑ q : Fin R, (if (q : ℕ) < t then f 0 else f U) =
        (t : ℝ) * f 0 + ((R - t : ℕ) : ℝ) * f U := by
      rw [Fin.sum_univ_eq_sum_range (fun q ↦ if q < t then f 0 else f U)]
      have ht' : t ≤ R := ht
      conv_lhs => rw [(Nat.add_sub_cancel' ht').symm, Finset.sum_range_add]
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi),
        Finset.sum_congr rfl fun _ _ ↦ ite_eq_right (by omega), Finset.sum_const,
        Finset.sum_const, Finset.card_range, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    rw [← Finset.sum_coe_sort S (fun p ↦ f (D.samples p.1 p.2)), hcongr, hfin]
  rw [← sum_kept_add_sum_dropped m Γ (fun ℓ j ↦ f (D.samples ℓ j)), hkept, hdrop, Nat.cast_add]
  ring

private lemma singleClippedMean_twoValuedClipDataset {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (t : ℕ) :
    singleClippedMean Γ (twoValuedClipDataset m Γ hU t) = 0 := by
  rw [singleClippedMean_def, Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_,
    zero_div]
  by_cases hj : (j : ℕ) < Γ ℓ
  · rw [ite_eq_left hj,
      twoValuedClipDataset_samples_kept m Γ hU t ((lt_clipCount_iff j).mpr hj)]
  · exact ite_eq_right hj

private lemma twoValuedClipDataset_kept_const {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (t : ℕ) (ℓ : Fin L) (j : Fin (m ℓ)) (hj : (j : ℕ) < clipCount m Γ ℓ) :
    (twoValuedClipDataset m Γ hU t).samples ℓ j =
      keptMean Γ (twoValuedClipDataset m Γ hU t) := by
  rw [keptMean_def, singleClippedMean_twoValuedClipDataset,
    twoValuedClipDataset_samples_kept m Γ hU t hj]

private lemma singleClippedVar_twoValuedClipDataset {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (t : ℕ) :
    singleClippedVar Γ (twoValuedClipDataset m Γ hU t) = 0 := by
  rw [singleClippedVar_def, singleClippedMean_twoValuedClipDataset,
    Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_, zero_div]
  by_cases hj : (j : ℕ) < Γ ℓ
  · rw [ite_eq_left hj,
      twoValuedClipDataset_samples_kept m Γ hU t ((lt_clipCount_iff j).mpr hj)]
    simp
  · exact ite_eq_right hj

private lemma singleMean_twoValuedClipDataset {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) {t : ℕ} (ht : t ≤ singleTotalSamples m - singleTotalSamples (clipCount m Γ)) :
    singleMean (twoValuedClipDataset m Γ hU t) =
      ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) - t : ℕ) : ℝ) * U /
        (singleTotalSamples m : ℝ) := by
  rw [singleMean_def, twoValuedClipDataset_sum m Γ hU ht (fun x ↦ x)]
  simp

private lemma singleVar_twoValuedClipDataset {L : ℕ} (m Γ : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) {t : ℕ}
    (ht : t ≤ singleTotalSamples m - singleTotalSamples (clipCount m Γ)) :
    singleVar (twoValuedClipDataset m Γ hU t) =
      U ^ 2 * ((singleTotalSamples (clipCount m Γ) + t : ℕ) : ℝ) *
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) - t : ℕ) : ℝ) /
        (singleTotalSamples m : ℝ) ^ 2 := by
  set K := singleTotalSamples (clipCount m Γ)
  set N := singleTotalSamples m
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hsum_add : ((K + t : ℕ) : ℝ) + ((N - K - t : ℕ) : ℝ) = (N : ℝ) := by
    have hK : K ≤ N := singleTotalSamples_clipCount_le m Γ
    exact_mod_cast (by omega : K + t + (N - K - t) = N)
  set μ := singleMean (twoValuedClipDataset m Γ hU t)
  have hμ : μ = ((N - K - t : ℕ) : ℝ) * U / (N : ℝ) :=
    singleMean_twoValuedClipDataset m Γ hU ht
  rw [singleVar_def]
  change (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
      ((twoValuedClipDataset m Γ hU t).samples ℓ j - μ) ^ 2) / (N : ℝ) = _
  rw [twoValuedClipDataset_sum m Γ hU ht (fun x ↦ (x - μ) ^ 2), hμ]
  field_simp [hNne]
  rw [← hsum_add]
  ring

private lemma singleClippedMean_eq_singleMean_of_le {L : ℕ} {m Γ : Fin L → ℕ} {U : ℝ}
    (h : ∀ ℓ, m ℓ ≤ Γ ℓ) (D : GridDataset m U) :
    singleClippedMean Γ D = singleMean D := by
  rw [singleClippedMean_def, singleMean_def, singleTotalSamples_def]
  have hnum : (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), if (j : ℕ) < Γ ℓ then D.samples ℓ j else 0) =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j :=
    Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦
      ite_eq_left (lt_of_lt_of_le j.2 (h ℓ))
  have hden : (∑ ℓ : Fin L, min (Γ ℓ) (m ℓ)) = ∑ ℓ : Fin L, m ℓ :=
    Finset.sum_congr rfl fun ℓ _ ↦ min_eq_right (h ℓ)
  rw [hnum, hden]

private lemma singleClippedVar_eq_singleVar_of_le {L : ℕ} {m Γ : Fin L → ℕ} {U : ℝ}
    (h : ∀ ℓ, m ℓ ≤ Γ ℓ) (D : GridDataset m U) :
    singleClippedVar Γ D = singleVar D := by
  rw [singleClippedVar_def, singleVar_def, singleTotalSamples_def,
    singleClippedMean_eq_singleMean_of_le h]
  have hnum : (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
      if (j : ℕ) < Γ ℓ then (D.samples ℓ j - singleMean D) ^ 2 else 0) =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), (D.samples ℓ j - singleMean D) ^ 2 :=
    Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦
      ite_eq_left (lt_of_lt_of_le j.2 (h ℓ))
  have hden : (∑ ℓ : Fin L, min (Γ ℓ) (m ℓ)) = ∑ ℓ : Fin L, m ℓ :=
    Finset.sum_congr rfl fun ℓ _ ↦ min_eq_right (h ℓ)
  rw [hnum, hden]

/-- Zero-error specialization for `worstMeanClipError`: when `∀ ℓ, m ℓ ≤ Γ ℓ`, clipping keeps all
records and `worstMeanClipError m U Γ = 0`. -/
theorem worstMeanClipError_eq_zero_of_le {L : ℕ} {m Γ : Fin L → ℕ} {U : ℝ}
    (h : ∀ ℓ, m ℓ ≤ Γ ℓ) : worstMeanClipError m U Γ = 0 := by
  refine le_antisymm ?_ (worstMeanClipError_nonneg m U Γ)
  rw [worstMeanClipError_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨D, rfl⟩
  rw [meanClipError_def, singleClippedMean_eq_singleMean_of_le h D, sub_self, abs_zero]

/-- Zero-error specialization for `worstVarClipError` (`var.tex:31`): when `∀ ℓ, m ℓ ≤ Γ ℓ`,
clipping keeps all records and `worstVarClipError m U Γ = 0`. -/
theorem worstVarClipError_eq_zero_of_le {L : ℕ} {m Γ : Fin L → ℕ} {U : ℝ}
    (h : ∀ ℓ, m ℓ ≤ Γ ℓ) : worstVarClipError m U Γ = 0 := by
  refine le_antisymm ?_ (worstVarClipError_nonneg m U Γ)
  rw [worstVarClipError_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨D, rfl⟩
  rw [varClipError_def, singleClippedVar_eq_singleVar_of_le h D, sub_self, abs_zero]

private lemma clipCount_totalSamples_pos {L : ℕ} {m Γ : Fin L → ℕ}
    (hΓ : 0 < singleTotalSamples (clipCount m Γ)) :
    singleTotalSamples (clipCount m Γ) ≤ singleTotalSamples m ∧
      0 < singleTotalSamples m ∧ (0 : ℝ) < (singleTotalSamples m : ℝ) := by
  have hle : singleTotalSamples (clipCount m Γ) ≤ singleTotalSamples m :=
    singleTotalSamples_clipCount_le m Γ
  have hm : 0 < singleTotalSamples m := lt_of_lt_of_le hΓ hle
  exact ⟨hle, hm, Nat.cast_pos.mpr hm⟩

/-- **Theorem (`thm:meanworst`, `var.tex:21-27`)**: For `0 ≤ U` and `0 < ∑ clipCount m Γ`,
the worst-case mean clipping error equals `U * (1 - ∑ clipCount m Γ / ∑ m)`. -/
theorem thm_meanworst {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (Γ : Fin L → ℕ) (hΓ : 0 < singleTotalSamples (clipCount m Γ)) :
    worstMeanClipError m U Γ =
      U * (1 - (singleTotalSamples (clipCount m Γ) : ℝ) / (singleTotalSamples m : ℝ)) := by
  obtain ⟨hK_le, _, hNpos⟩ := clipCount_totalSamples_pos hΓ
  set K := singleTotalSamples (clipCount m Γ)
  set N := singleTotalSamples m
  have hfrac_nonneg : 0 ≤ 1 - (K : ℝ) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hNpos]
    exact Nat.cast_le.mpr hK_le
  have hR_eq : ((N - K : ℕ) : ℝ) / (N : ℝ) = 1 - (K : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hK_le, sub_div, div_self hNpos.ne']
  refine le_antisymm ?_ ?_
  · rw [worstMeanClipError_def]
    refine Real.sSup_le ?_ (mul_nonneg hU hfrac_nonneg)
    rintro _ ⟨D, rfl⟩
    have hdiff : singleMean D - singleClippedMean Γ D =
        (1 - (K : ℝ) / (N : ℝ)) * (droppedMean Γ D - keptMean Γ D) := by
      have hw := singleMean_eq_weighted_kept_dropped Γ D
      have hsum : (K : ℝ) + ((N - K : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.add_sub_of_le hK_le
      rw [← keptMean_def]
      apply mul_left_cancel₀ hNpos.ne'
      calc (N : ℝ) * (singleMean D - keptMean Γ D)
          = (K : ℝ) * keptMean Γ D + ((N - K : ℕ) : ℝ) * droppedMean Γ D -
              (N : ℝ) * keptMean Γ D := by rw [mul_sub, hw]
        _ = ((N - K : ℕ) : ℝ) * (droppedMean Γ D - keptMean Γ D) := by rw [← hsum]; ring
        _ = (N : ℝ) * ((1 - (K : ℝ) / (N : ℝ)) * (droppedMean Γ D - keptMean Γ D)) := by
            rw [← hR_eq]; field_simp [hNpos.ne']
    have hd_mem := droppedMean_mem_Icc hU Γ D
    have hk_mem := keptMean_mem_Icc hU Γ D
    rw [meanClipError_def, hdiff, abs_mul, abs_of_nonneg hfrac_nonneg]
    calc (1 - (K : ℝ) / (N : ℝ)) * |droppedMean Γ D - keptMean Γ D|
        ≤ (1 - (K : ℝ) / (N : ℝ)) * U :=
          mul_le_mul_of_nonneg_left
            (abs_sub_le_of_nonneg_of_le hd_mem.1 hd_mem.2 hk_mem.1 hk_mem.2) hfrac_nonneg
      _ = U * (1 - (K : ℝ) / (N : ℝ)) := mul_comm _ _
  · let Dstar := twoValuedClipDataset m Γ hU 0
    have hval : meanClipError Γ Dstar = U * (1 - (K : ℝ) / (N : ℝ)) := by
      rw [meanClipError_def, singleClippedMean_twoValuedClipDataset, sub_zero,
        singleMean_twoValuedClipDataset m Γ hU (Nat.zero_le _), Nat.sub_zero,
        mul_comm _ U, mul_div_assoc, hR_eq, abs_of_nonneg (mul_nonneg hU hfrac_nonneg)]
    rw [← hval]
    exact meanClipError_le_worstMeanClipError Γ Dstar

/-- Specialization of `thm_meanworst` when `∀ ℓ, Γ ℓ ≤ m ℓ` (`var.tex:25`). -/
theorem thm_meanworst_of_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) {Γ : Fin L → ℕ} (hΓ_le : ∀ ℓ, Γ ℓ ≤ m ℓ) (hΓ_pos : 0 < singleTotalSamples Γ) :
    worstMeanClipError m U Γ =
      U * (1 - (singleTotalSamples Γ : ℝ) / (singleTotalSamples m : ℝ)) := by
  have hclip : clipCount m Γ = Γ := clipCount_eq_self hΓ_le
  have hres := thm_meanworst hU Γ (by rwa [hclip])
  rwa [hclip] at hres

/-! ## Appendix E lemmas and repaired `thm:varworst` (`varworst.tex:8-89`) -/

/-- **Lemma (`lem:app3`, `varworst.tex:27-33`)**: When `0 ≤ U`, `0 < |A|`, and `|A| > |A^c|`
(`singleTotalSamples m < 2 * singleTotalSamples (clipCount m Γ)`), the worst-case variance
clipping error is attained without taking absolute values on `Var(D) - Var_clip(D)`. -/
theorem lem_app3 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (Γ : Fin L → ℕ) (hΓ : 0 < singleTotalSamples (clipCount m Γ))
    (hdom : singleTotalSamples m < 2 * singleTotalSamples (clipCount m Γ)) :
    worstVarClipError m U Γ =
      sSup { r : ℝ | ∃ D : GridDataset m U, r = singleVar D - singleClippedVar Γ D } := by
  obtain ⟨hK_le, hm, hNpos⟩ := clipCount_totalSamples_pos hΓ
  set K := singleTotalSamples (clipCount m Γ)
  set N := singleTotalSamples m
  let Dbar := twoValuedClipDataset m Γ hU 0
  let T : Set ℝ := { r : ℝ | ∃ D : GridDataset m U, r = singleVar D - singleClippedVar Γ D }
  have hT_ne : T.Nonempty := ⟨singleVar Dbar - singleClippedVar Γ Dbar, Dbar, rfl⟩
  have hT_bdd : BddAbove T := by
    refine ⟨U ^ 2 / 4, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact sub_le_self _ (singleClippedVar_eq_singleVar_clipGridDataset Γ D ▸
      singleVar_nonneg (clipGridDataset Γ D)) |>.trans (singleVar_le_sq_div_four D)
  have hbar_nonneg : 0 ≤ singleVar Dbar - singleClippedVar Γ Dbar := by
    rw [singleVar_twoValuedClipDataset m Γ hU hm (Nat.zero_le _),
      singleClippedVar_twoValuedClipDataset, sub_zero]
    positivity
  have hsSup_nonneg : 0 ≤ sSup T := le_csSup_of_le hT_bdd ⟨Dbar, rfl⟩ hbar_nonneg
  refine le_antisymm ?_ ?_
  · rw [worstVarClipError_def]
    refine Real.sSup_le ?_ hsSup_nonneg
    rintro _ ⟨D, rfl⟩
    rw [varClipError_def, abs_le]
    refine ⟨?_, le_csSup hT_bdd ⟨D, rfl⟩⟩
    have hneg := singleClippedVar_sub_singleVar_le Γ D
    have hbar_val : singleVar Dbar - singleClippedVar Γ Dbar =
        U ^ 2 * (K : ℝ) * ((N - K : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
      rw [singleVar_twoValuedClipDataset m Γ hU hm (Nat.zero_le _),
        singleClippedVar_twoValuedClipDataset, sub_zero, Nat.add_zero, Nat.sub_zero]
    have hcomp : U ^ 2 / 4 * (((N - K : ℕ) : ℝ) / (N : ℝ)) ≤
        U ^ 2 * (K : ℝ) * ((N - K : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
      have h4K : (N : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * K)
      have hR0 : (0 : ℝ) ≤ ((N - K : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdiff : U ^ 2 * (K : ℝ) * ((N - K : ℕ) : ℝ) / (N : ℝ) ^ 2 -
          U ^ 2 / 4 * (((N - K : ℕ) : ℝ) / (N : ℝ)) =
          U ^ 2 * ((N - K : ℕ) : ℝ) * (4 * (K : ℝ) - (N : ℝ)) / (4 * (N : ℝ) ^ 2) := by
        field_simp [hNpos.ne']
      have hpos_num : 0 ≤ U ^ 2 * ((N - K : ℕ) : ℝ) * (4 * (K : ℝ) - (N : ℝ)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hR0) (sub_nonneg.mpr h4K)
      have hpos_rhs :
          0 ≤ U ^ 2 * ((N - K : ℕ) : ℝ) * (4 * (K : ℝ) - (N : ℝ)) / (4 * (N : ℝ) ^ 2) :=
        div_nonneg hpos_num (by positivity)
      linarith
    have hbar_le : singleVar Dbar - singleClippedVar Γ Dbar ≤ sSup T := le_csSup hT_bdd ⟨Dbar, rfl⟩
    linarith
  · refine csSup_le hT_ne ?_
    rintro _ ⟨D, rfl⟩
    exact (le_abs_self _).trans (varClipError_le_worstVarClipError Γ D)

private def replaceKeptConstDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (Γ : Fin L → ℕ) (c : ℝ) (hc : c ∈ Set.Icc 0 U) :
    GridDataset m U where
  samples ℓ j := if (j : ℕ) < clipCount m Γ ℓ then c else D.samples ℓ j
  mem_Icc ℓ j := by split_ifs <;> [exact hc; exact D.mem_Icc ℓ j]

private lemma replaceKeptConstDataset_samples_kept {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (Γ : Fin L → ℕ) (c : ℝ) (hc : c ∈ Set.Icc 0 U)
    {ℓ : Fin L} {j : Fin (m ℓ)} (hj : (j : ℕ) < clipCount m Γ ℓ) :
    (replaceKeptConstDataset D Γ c hc).samples ℓ j = c := by
  unfold replaceKeptConstDataset
  dsimp only
  exact ite_eq_left hj

private lemma replaceKeptConstDataset_samples_dropped {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (Γ : Fin L → ℕ) (c : ℝ) (hc : c ∈ Set.Icc 0 U)
    {ℓ : Fin L} {j : Fin (m ℓ)} (hj : clipCount m Γ ℓ ≤ (j : ℕ)) :
    (replaceKeptConstDataset D Γ c hc).samples ℓ j = D.samples ℓ j := by
  unfold replaceKeptConstDataset
  dsimp only
  exact ite_eq_right (not_lt.mpr hj)

private lemma keptMean_replaceKeptConstDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (Γ : Fin L → ℕ) (c : ℝ) (hc : c ∈ Set.Icc 0 U)
    (hΓ : 0 < singleTotalSamples (clipCount m Γ)) :
    keptMean Γ (replaceKeptConstDataset D Γ c hc) = c := by
  rw [keptMean_eq_finset_div, keptFinset_card]
  have hcongr : ∑ p ∈ keptFinset m Γ, (replaceKeptConstDataset D Γ c hc).samples p.1 p.2 =
      ∑ _p ∈ keptFinset m Γ, c := Finset.sum_congr rfl fun p hp ↦ by
    simp only [keptFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact replaceKeptConstDataset_samples_kept D Γ c hc hp
  rw [hcongr, Finset.sum_const, keptFinset_card, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hΓ).ne']

private lemma droppedMean_replaceKeptConstDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (Γ : Fin L → ℕ) (c : ℝ) (hc : c ∈ Set.Icc 0 U) :
    droppedMean Γ (replaceKeptConstDataset D Γ c hc) = droppedMean Γ D := by
  rw [droppedMean_def, droppedMean_def]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : clipCount m Γ ℓ ≤ (j : ℕ)
  · rw [ite_eq_left hj, ite_eq_left hj, replaceKeptConstDataset_samples_dropped D Γ c hc hj]
  · rw [ite_eq_right hj, ite_eq_right hj]

private lemma droppedVar_replaceKeptConstDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (Γ : Fin L → ℕ) (c : ℝ) (hc : c ∈ Set.Icc 0 U) :
    droppedVar Γ (replaceKeptConstDataset D Γ c hc) = droppedVar Γ D := by
  rw [droppedVar_def, droppedVar_def, droppedMean_replaceKeptConstDataset]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : clipCount m Γ ℓ ≤ (j : ℕ)
  · rw [ite_eq_left hj, ite_eq_left hj, replaceKeptConstDataset_samples_dropped D Γ c hc hj]
  · rw [ite_eq_right hj, ite_eq_right hj]

private lemma singleClippedVar_eq_zero_of_kept_const {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U)
    (h : ∀ (ℓ : Fin L) (j : Fin (m ℓ)),
      (j : ℕ) < clipCount m Γ ℓ → D.samples ℓ j = keptMean Γ D) :
    singleClippedVar Γ D = 0 := by
  rw [singleClippedVar_def, ← keptMean_def,
    Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_, zero_div]
  by_cases hj : (j : ℕ) < Γ ℓ
  · rw [ite_eq_left hj, h ℓ j ((lt_clipCount_iff j).mpr hj), sub_self, sq, mul_zero]
  · exact ite_eq_right hj

/-- **Lemma (`lem:app4`, `varworst.tex:79-85`)**: When `0 ≤ U`, `0 < |A|`, and `|A| > |A^c|`,
`worstVarClipError` equals the supremum of `singleVar D` over datasets constant on `A`. -/
theorem lem_app4 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (Γ : Fin L → ℕ) (hΓ : 0 < singleTotalSamples (clipCount m Γ))
    (hdom : singleTotalSamples m < 2 * singleTotalSamples (clipCount m Γ)) :
    worstVarClipError m U Γ =
      sSup { r : ℝ | ∃ D : GridDataset m U,
        (∀ (ℓ : Fin L) (j : Fin (m ℓ)),
          (j : ℕ) < clipCount m Γ ℓ → D.samples ℓ j = keptMean Γ D) ∧
        r = singleVar D } := by
  have hm : 0 < singleTotalSamples m := lt_of_lt_of_le hΓ (singleTotalSamples_clipCount_le m Γ)
  have hNne : (singleTotalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  let S : Set ℝ := { r : ℝ | ∃ D : GridDataset m U,
    (∀ (ℓ : Fin L) (j : Fin (m ℓ)),
      (j : ℕ) < clipCount m Γ ℓ → D.samples ℓ j = keptMean Γ D) ∧ r = singleVar D }
  let Dbar := twoValuedClipDataset m Γ hU 0
  have hS_ne : S.Nonempty := ⟨singleVar Dbar, Dbar, twoValuedClipDataset_kept_const m Γ hU 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨U ^ 2 / 4, by
    rintro _ ⟨D, _, rfl⟩
    exact singleVar_le_sq_div_four D⟩
  refine le_antisymm ?_ ?_
  · rw [lem_app3 hU Γ hΓ hdom]
    let T : Set ℝ := { r : ℝ | ∃ D : GridDataset m U, r = singleVar D - singleClippedVar Γ D }
    have hT_ne : T.Nonempty := ⟨singleVar Dbar - singleClippedVar Γ Dbar, Dbar, rfl⟩
    refine csSup_le hT_ne ?_
    rintro _ ⟨D, rfl⟩
    let D' := replaceKeptConstDataset D Γ (keptMean Γ D) (keptMean_mem_Icc hU Γ D)
    have hk' : keptMean Γ D' = keptMean Γ D :=
      keptMean_replaceKeptConstDataset D Γ _ (keptMean_mem_Icc hU Γ D) hΓ
    have hD'_kept : ∀ ℓ (j : Fin (m ℓ)), (j : ℕ) < clipCount m Γ ℓ →
        D'.samples ℓ j = keptMean Γ D' := fun ℓ j hj ↦ by
      rw [hk']
      exact replaceKeptConstDataset_samples_kept D Γ _ _ hj
    have hd' : droppedMean Γ D' = droppedMean Γ D :=
      droppedMean_replaceKeptConstDataset D Γ _ _
    have hdv' : droppedVar Γ D' = droppedVar Γ D :=
      droppedVar_replaceKeptConstDataset D Γ _ _
    have hμ' : singleMean D' = singleMean D := by
      apply mul_left_cancel₀ hNne
      rw [singleMean_eq_weighted_kept_dropped Γ D', singleMean_eq_weighted_kept_dropped Γ D,
        hk', hd']
    have hcv' : singleClippedVar Γ D' = 0 := singleClippedVar_eq_zero_of_kept_const Γ D' hD'_kept
    have hsub : singleVar D - singleClippedVar Γ D ≤ singleVar D' := by
      have h1 := eq_app6 Γ D
      have h2 := eq_app6 Γ D'
      rw [hμ', hk', hd', hdv', hcv', sub_zero, zero_mul, sub_zero] at h2
      have hnn : 0 ≤ singleClippedVar Γ D *
          (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
            (singleTotalSamples m : ℝ)) :=
        mul_nonneg (singleClippedVar_eq_singleVar_clipGridDataset Γ D ▸
          singleVar_nonneg (clipGridDataset Γ D))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      linarith
    exact hsub.trans (le_csSup hS_bdd ⟨D', hD'_kept, rfl⟩)
  · refine csSup_le hS_ne ?_
    rintro _ ⟨D, hA, rfl⟩
    have hcv : singleClippedVar Γ D = 0 := singleClippedVar_eq_zero_of_kept_const Γ D hA
    have heq : singleVar D = varClipError Γ D := by
      rw [varClipError_def, hcv, sub_zero, abs_of_nonneg (singleVar_nonneg D)]
    rw [heq]
    exact varClipError_le_worstVarClipError Γ D

private lemma sq_sub_le_max_endpoints {x U : ℝ} (hx0 : 0 ≤ x) (hxU : x ≤ U) (c : ℝ) :
    (x - c) ^ 2 ≤ max ((0 - c) ^ 2) ((U - c) ^ 2) := by
  rcases le_total x c with hxc | hcx
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

private lemma singleVar_of_kept_const {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) (Γ : Fin L → ℕ) (D : GridDataset m U)
    (hA : ∀ (ℓ : Fin L) (j : Fin (m ℓ)),
      (j : ℕ) < clipCount m Γ ℓ → D.samples ℓ j = keptMean Γ D) :
    singleVar D =
      droppedVar Γ D *
        (((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ)) +
      (singleTotalSamples (clipCount m Γ) : ℝ) *
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) /
        (singleTotalSamples m : ℝ) ^ 2 * (keptMean Γ D - droppedMean Γ D) ^ 2 := by
  have hK_le : singleTotalSamples (clipCount m Γ) ≤ singleTotalSamples m :=
    singleTotalSamples_clipCount_le m Γ
  have hNne : (singleTotalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have htot : (singleTotalSamples (clipCount m Γ) : ℝ) +
      ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) =
      (singleTotalSamples m : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hK_le
  have hμ : singleMean D =
      ((singleTotalSamples (clipCount m Γ) : ℝ) * keptMean Γ D +
        ((singleTotalSamples m - singleTotalSamples (clipCount m Γ) : ℕ) : ℝ) *
          droppedMean Γ D) /
        (singleTotalSamples m : ℝ) := by
    rw [← singleMean_eq_weighted_kept_dropped Γ D, mul_div_cancel_left₀ _ hNne]
  have hcv : singleClippedVar Γ D = 0 := singleClippedVar_eq_zero_of_kept_const Γ D hA
  rw [eq_app4 Γ D, hcv, zero_mul, add_zero, hμ]
  field_simp [hNne]
  rw [← htot]
  ring

/-- **Repaired Theorem (`thm:varworst`, `var.tex:29-40`, `varworst.tex:8-89`)**:
For `0 ≤ U` and `0 < ∑ clipCount m Γ < ∑ m`, `worstVarClipError` is governed by the sign of
`∑ m - 2 * ∑ clipCount m Γ` (reversed in `var.tex:35-37`, proved in `varworst.tex:8-89`). -/
theorem thm_varworst {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (Γ : Fin L → ℕ) (hΓ : 0 < singleTotalSamples (clipCount m Γ))
    (hlt : singleTotalSamples (clipCount m Γ) < singleTotalSamples m) :
    worstVarClipError m U Γ =
      if singleTotalSamples m < 2 * singleTotalSamples (clipCount m Γ) then
        U ^ 2 * (singleTotalSamples (clipCount m Γ) : ℝ) *
          ((singleTotalSamples m : ℝ) - (singleTotalSamples (clipCount m Γ) : ℝ)) /
          (singleTotalSamples m : ℝ) ^ 2
      else if Even (singleTotalSamples m) then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
  obtain ⟨hK_le, hm, hNpos⟩ := clipCount_totalSamples_pos hΓ
  set K := singleTotalSamples (clipCount m Γ)
  set N := singleTotalSamples m
  by_cases hdom : N < 2 * K
  · rw [ite_eq_left hdom]
    refine le_antisymm ?_ ?_
    · rw [lem_app4 hU Γ hΓ hdom]
      let Dbar := twoValuedClipDataset m Γ hU 0
      refine csSup_le ⟨singleVar Dbar, Dbar, twoValuedClipDataset_kept_const m Γ hU 0, rfl⟩ ?_
      rintro _ ⟨D, hA, rfl⟩
      set μk := keptMean Γ D
      set μd := droppedMean Γ D
      have hμk_mem := keptMean_mem_Icc hU Γ D
      have hbd_end : ∀ b : ℝ, (b = 0 ∨ b = U) → (hb_mem : b ∈ Set.Icc 0 U) →
          (μk - μd) ^ 2 ≤ (b - μd) ^ 2 →
          singleVar D ≤ U ^ 2 * (K : ℝ) * ((N : ℝ) - (K : ℝ)) / (N : ℝ) ^ 2 := by
        intro b hb_or hb_mem hsq_le
        let D' := replaceKeptConstDataset D Γ b hb_mem
        have hk' : keptMean Γ D' = b := keptMean_replaceKeptConstDataset D Γ b hb_mem hΓ
        have hD'_kept : ∀ ℓ (j : Fin (m ℓ)), (j : ℕ) < clipCount m Γ ℓ →
            D'.samples ℓ j = keptMean Γ D' := fun ℓ j hj ↦ by
          rw [hk']
          exact replaceKeptConstDataset_samples_kept D Γ b hb_mem hj
        have hd' : droppedMean Γ D' = μd := droppedMean_replaceKeptConstDataset D Γ b hb_mem
        have hdv' : droppedVar Γ D' = droppedVar Γ D :=
          droppedVar_replaceKeptConstDataset D Γ b hb_mem
        have hD_le_D' : singleVar D ≤ singleVar D' := by
          rw [singleVar_of_kept_const hm Γ D hA, singleVar_of_kept_const hm Γ D' hD'_kept,
            hdv', hk', hd']
          have hc0 : 0 ≤ (K : ℝ) * ((N - K : ℕ) : ℝ) / (N : ℝ) ^ 2 := by positivity
          linarith [mul_le_mul_of_nonneg_left hsq_le hc0]
        set a : ℝ := ((N - K : ℕ) : ℝ) * U / (N : ℝ)
        have ha_le : a ≤ U / 2 := by
          have h2R : (2 : ℝ) * ((N - K : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by omega : 2 * (N - K) ≤ N)
          rw [div_le_div_iff₀ hNpos zero_lt_two]
          nlinarith
        have htarget : U ^ 2 * (K : ℝ) * ((N : ℝ) - (K : ℝ)) / (N : ℝ) ^ 2 = (U - a) * a := by
          simp only [a, Nat.cast_sub hK_le]
          field_simp [hNpos.ne']
          ring
        have htot : (K : ℝ) + ((N - K : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hK_le
        have hμ' : singleMean D' = ((K : ℝ) * b + ((N - K : ℕ) : ℝ) * μd) / (N : ℝ) := by
          rw [← hd', ← hk', ← singleMean_eq_weighted_kept_dropped Γ D',
            mul_div_cancel_left₀ _ hNpos.ne']
        have hμd_mem := droppedMean_mem_Icc hU Γ D
        have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ a → (U - t) * t ≤ (U - a) * a := fun t _ hta ↦ by
          have hdiff : (U - a) * a - (U - t) * t = (a - t) * (U - a - t) := by ring
          nlinarith [mul_nonneg (sub_nonneg.mpr hta) (by linarith : 0 ≤ U - a - t)]
        have hprod : (U - singleMean D') * singleMean D' ≤ (U - a) * a := by
          rcases hb_or with hb0 | hbU
          · refine hquad (singleMean D') (singleMean_mem_Icc hm D').1 ?_
            rw [hμ', hb0, mul_zero, zero_add]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hμd_mem.2 (Nat.cast_nonneg _)) hNpos.le
          · set s : ℝ := U - singleMean D'
            have hsa : s ≤ a := by
              rw [show s = ((N - K : ℕ) : ℝ) * (U - μd) / (N : ℝ) by
                simp only [s, hμ', hbU]
                field_simp [hNpos.ne']
                rw [← htot]
                ring]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sub_le_self U hμd_mem.1) (Nat.cast_nonneg _))
                hNpos.le
            rw [show (U - singleMean D') * singleMean D' = (U - s) * s by simp only [s]; ring]
            exact hquad s (sub_nonneg.mpr (singleMean_mem_Icc hm D').2) hsa
        rw [htarget]
        exact (hD_le_D'.trans (singleVar_le_sub_mul_sub hm D')).trans hprod
      have hmax_c := sq_sub_le_max_endpoints hμk_mem.1 hμk_mem.2 μd
      rcases le_total ((0 - μd) ^ 2) ((U - μd) ^ 2) with h0U | h0U
      · exact hbd_end U (Or.inr rfl) ⟨hU, le_rfl⟩ (hmax_c.trans (max_eq_right h0U).le)
      · exact hbd_end 0 (Or.inl rfl) ⟨le_rfl, hU⟩ (hmax_c.trans (max_eq_left h0U).le)
    · let Dbar := twoValuedClipDataset m Γ hU 0
      have hval : varClipError Γ Dbar = U ^ 2 * (K : ℝ) * ((N : ℝ) - (K : ℝ)) / (N : ℝ) ^ 2 := by
        rw [varClipError_def, singleClippedVar_twoValuedClipDataset, sub_zero,
          singleVar_twoValuedClipDataset m Γ hU hm (Nat.zero_le _), Nat.add_zero, Nat.sub_zero,
          Nat.cast_sub hK_le, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg U)
            (Nat.cast_nonneg _)) (sub_nonneg.mpr (Nat.cast_le.mpr hK_le))) (sq_nonneg _))]
      rw [← hval]
      exact varClipError_le_worstVarClipError Γ Dbar
  · rw [ite_eq_right hdom]
    have ht_le : N / 2 - K ≤ N - K := by omega
    have hK_add : K + (N / 2 - K) = N / 2 := by omega
    have hR_sub : N - K - (N / 2 - K) = N - N / 2 := by omega
    let Dopt := twoValuedClipDataset m Γ hU (N / 2 - K)
    have hopt_var := singleVar_twoValuedClipDataset m Γ hU hm ht_le
    rw [hK_add, hR_sub] at hopt_var
    have hopt_err : varClipError Γ Dopt = singleVar Dopt := by
      rw [varClipError_def, singleClippedVar_twoValuedClipDataset, sub_zero,
        abs_of_nonneg (singleVar_nonneg Dopt)]
    by_cases hev : Even N
    · rw [ite_eq_left hev]
      refine le_antisymm ?_ ?_
      · rw [worstVarClipError_def]
        refine Real.sSup_le ?_ (by positivity)
        rintro _ ⟨D, rfl⟩
        rw [varClipError_def]
        exact abs_sub_le_of_nonneg_of_le (singleVar_nonneg D) (singleVar_le_sq_div_four D)
          (singleClippedVar_eq_singleVar_clipGridDataset Γ D ▸
            singleVar_nonneg (clipGridDataset Γ D))
          (singleClippedVar_eq_singleVar_clipGridDataset Γ D ▸
            singleVar_le_sq_div_four (clipGridDataset Γ D))
      · obtain ⟨t, ht⟩ := hev
        have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
        have hopt_eq : singleVar Dopt = U ^ 2 / 4 := by
          rw [hopt_var, show N / 2 = t by omega, show N - t = t by omega,
            show (singleTotalSamples m : ℝ) = 2 * (t : ℝ) by
              exact_mod_cast (by omega : N = 2 * t)]
          field_simp [ht0]
          ring
        rw [← hopt_eq, ← hopt_err]
        exact varClipError_le_worstVarClipError Γ Dopt
    · rw [ite_eq_right hev]
      have hodd : Odd N := Nat.not_even_iff_odd.mp hev
      refine le_antisymm ?_ ?_
      · rw [worstVarClipError_def]
        have hbd_nn : 0 ≤ U ^ 2 / 4 * (1 - 1 / (N : ℝ) ^ 2) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
            nlinarith
          have : 1 / (N : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hN1
          exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
        refine Real.sSup_le ?_ hbd_nn
        rintro _ ⟨D, rfl⟩
        rw [varClipError_def, abs_le]
        have hup := singleVar_le_of_odd hodd D
        have hcv_nn : 0 ≤ singleClippedVar Γ D :=
          singleClippedVar_eq_singleVar_clipGridDataset Γ D ▸
            singleVar_nonneg (clipGridDataset Γ D)
        have hneg := singleClippedVar_sub_singleVar_le Γ D
        have hR_le : ((N - K : ℕ) : ℝ) / (N : ℝ) ≤ 1 - 1 / (N : ℝ) ^ 2 := by
          have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hΓ
          have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
          have hNsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have hinv : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
            one_div_le_one_div_of_le hNpos hNsq
          have hKN : 1 / (N : ℝ) ≤ (K : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right h1K hNpos.le
          rw [Nat.cast_sub hK_le, sub_div, div_self hNpos.ne']
          linarith
        have hneg' : singleClippedVar Γ D - singleVar D ≤
            U ^ 2 / 4 * (1 - 1 / (N : ℝ) ^ 2) :=
          hneg.trans (mul_le_mul_of_nonneg_left hR_le (by positivity))
        refine ⟨by linarith, by linarith⟩
      · obtain ⟨t, ht⟩ := hodd
        have hopt_eq : singleVar Dopt = U ^ 2 / 4 * (1 - 1 / (N : ℝ) ^ 2) := by
          rw [hopt_var, show N / 2 = t by omega, show N - t = t + 1 by omega, Nat.cast_add,
            Nat.cast_one, show (singleTotalSamples m : ℝ) = 2 * (t : ℝ) + 1 by exact_mod_cast ht]
          have h2t : (2 : ℝ) * (t : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h2t]
          ring
        rw [← hopt_eq, ← hopt_err]
        exact varClipError_le_worstVarClipError Γ Dopt

/-- Specialization of `thm_varworst` when `∀ ℓ, Γ ℓ ≤ m ℓ` (`var.tex:31-38`,
`varworst.tex:8-89`). -/
theorem thm_varworst_of_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) {Γ : Fin L → ℕ} (hΓ_le : ∀ ℓ, Γ ℓ ≤ m ℓ) (hΓ_pos : 0 < singleTotalSamples Γ)
    (hlt : singleTotalSamples Γ < singleTotalSamples m) :
    worstVarClipError m U Γ =
      if singleTotalSamples m < 2 * singleTotalSamples Γ then
        U ^ 2 * (singleTotalSamples Γ : ℝ) *
          ((singleTotalSamples m : ℝ) - (singleTotalSamples Γ : ℝ)) /
          (singleTotalSamples m : ℝ) ^ 2
      else if Even (singleTotalSamples m) then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
  have hclip : clipCount m Γ = Γ := clipCount_eq_self hΓ_le
  have hres := thm_varworst hU Γ (by rwa [hclip]) (by rwa [hclip])
  rwa [hclip] at hres

/-! ## Case-1 disproofs of literal `var.tex:35-37` and non-vacuity witness -/

/-- **Case-1 Disproof of literal `var.tex:35`**: On `L = 1`, `m = ![4]`, `Γ = ![1]`, `U = 1`, we
have `∑ Γ = 1 < 4 = ∑ m` and `2 * ∑ Γ = 2 < 4 = ∑ m` (the literal `var.tex:35` guard
`∑ m > 2 ∑ Γ`), yet `worstVarClipError m 1 Γ = 1 / 4 > 3 / 16` (the value claimed by
`var.tex:35`), because `|A| = 1 ≤ 3 = |A^c|` puts this instance in the Popoviciu branch. -/
theorem disproof_varworst_literal_gt :
    let m : Fin 1 → ℕ := ![4]
    let Γ : Fin 1 → ℕ := ![1]
    (∀ ℓ, Γ ℓ ≤ m ℓ) ∧
      0 < singleTotalSamples Γ ∧
      singleTotalSamples Γ < singleTotalSamples m ∧
      2 * singleTotalSamples Γ < singleTotalSamples m ∧
      worstVarClipError m 1 Γ = 1 / 4 ∧
      (1 : ℝ) ^ 2 * (singleTotalSamples Γ : ℝ) *
        (∑ ℓ : Fin 1, ((m ℓ : ℝ) - (Γ ℓ : ℝ))) / (singleTotalSamples m : ℝ) ^ 2 = 3 / 16 ∧
      (1 : ℝ) ^ 2 * (singleTotalSamples Γ : ℝ) *
        (∑ ℓ : Fin 1, ((m ℓ : ℝ) - (Γ ℓ : ℝ))) / (singleTotalSamples m : ℝ) ^ 2 <
        worstVarClipError m 1 Γ := by
  intro m Γ
  have hle : ∀ ℓ, Γ ℓ ≤ m ℓ := fun ℓ ↦ by fin_cases ℓ; decide
  have hm_tot : singleTotalSamples m = 4 := by rw [singleTotalSamples_def]; decide
  have hΓ_tot : singleTotalSamples Γ = 1 := by rw [singleTotalSamples_def]; decide
  have hval : worstVarClipError m 1 Γ = 1 / 4 := by
    rw [thm_varworst_of_le zero_le_one hle (by omega) (by omega), hm_tot, hΓ_tot]
    norm_num
  have hlit : (1 : ℝ) ^ 2 * (singleTotalSamples Γ : ℝ) *
      (∑ ℓ : Fin 1, ((m ℓ : ℝ) - (Γ ℓ : ℝ))) / (singleTotalSamples m : ℝ) ^ 2 = 3 / 16 := by
    rw [hΓ_tot, hm_tot, Fin.sum_univ_one]
    simp only [m, Γ, Matrix.cons_val_zero]
    norm_num
  refine ⟨hle, by omega, by omega, by omega, hval, hlit, by linarith⟩

/-- **Case-1 Disproof of literal `var.tex:36`**: On `L = 1`, `m = ![4]`, `Γ = ![3]`, `U = 1`, we
have `∑ Γ = 3 < 4 = ∑ m`, `∑ m ≤ 2 * ∑ Γ`, and `Even (∑ m)` (the literal `var.tex:36` guard),
yet `worstVarClipError m 1 Γ = 3 / 16 < 1 / 4` (the value claimed by `var.tex:36`), because
`|A| = 3 > 1 = |A^c|` puts this instance in the `|A| > |A^c|` branch. -/
theorem disproof_varworst_literal_le :
    let m : Fin 1 → ℕ := ![4]
    let Γ : Fin 1 → ℕ := ![3]
    (∀ ℓ, Γ ℓ ≤ m ℓ) ∧
      0 < singleTotalSamples Γ ∧
      singleTotalSamples Γ < singleTotalSamples m ∧
      singleTotalSamples m ≤ 2 * singleTotalSamples Γ ∧
      Even (singleTotalSamples m) ∧
      worstVarClipError m 1 Γ = 3 / 16 ∧
      worstVarClipError m 1 Γ < (1 : ℝ) ^ 2 / 4 := by
  intro m Γ
  have hle : ∀ ℓ, Γ ℓ ≤ m ℓ := fun ℓ ↦ by fin_cases ℓ; decide
  have hm_tot : singleTotalSamples m = 4 := by rw [singleTotalSamples_def]; decide
  have hΓ_tot : singleTotalSamples Γ = 3 := by rw [singleTotalSamples_def]; decide
  have hev : Even (singleTotalSamples m) := by rw [hm_tot]; exact ⟨2, rfl⟩
  have hval : worstVarClipError m 1 Γ = 3 / 16 := by
    rw [thm_varworst_of_le zero_le_one hle (by omega) (by omega), hm_tot, hΓ_tot]
    norm_num
  refine ⟨hle, by omega, by omega, by omega, hev, hval, by linarith⟩

/-- Non-vacuity witness instantiating `thm_meanworst_of_le`, `worstMeanClipError_eq_zero_of_le`,
`worstVarClipError_eq_zero_of_le`, and all three branches of `thm_varworst_of_le` on multi-user
grids with `U = 2`. -/
theorem nonvacuity_worstCaseError :
    let m₁ : Fin 3 → ℕ := ![3, 2, 2]
    let Γ₁ : Fin 3 → ℕ := ![2, 2, 1]
    let Γ₂ : Fin 3 → ℕ := ![1, 1, 1]
    let m₂ : Fin 2 → ℕ := ![2, 2]
    let Γ₃ : Fin 2 → ℕ := ![1, 1]
    ∃ D : GridDataset m₁ 2,
      meanClipError Γ₁ D ≤ worstMeanClipError m₁ 2 Γ₁ ∧
      varClipError Γ₁ D ≤ worstVarClipError m₁ 2 Γ₁ ∧
      worstMeanClipError m₁ 2 m₁ = 0 ∧
      worstVarClipError m₁ 2 m₁ = 0 ∧
      worstMeanClipError m₁ 2 Γ₁ = 4 / 7 ∧
      worstVarClipError m₁ 2 Γ₁ = 40 / 49 ∧
      worstVarClipError m₁ 2 Γ₂ = 48 / 49 ∧
      worstVarClipError m₂ 2 Γ₃ = 1 := by
  intro m₁ Γ₁ Γ₂ m₂ Γ₃
  let D : GridDataset m₁ 2 :=
    { samples := fun ℓ j ↦ if (j : ℕ) < Γ₁ ℓ then 0 else 2
      mem_Icc := fun ℓ j ↦ by split_ifs <;> norm_num }
  have hm₁_tot : singleTotalSamples m₁ = 7 := by rw [singleTotalSamples_def]; decide
  have hΓ₁_tot : singleTotalSamples Γ₁ = 5 := by rw [singleTotalSamples_def]; decide
  have hΓ₂_tot : singleTotalSamples Γ₂ = 3 := by rw [singleTotalSamples_def]; decide
  have hm₂_tot : singleTotalSamples m₂ = 4 := by rw [singleTotalSamples_def]; decide
  have hΓ₃_tot : singleTotalSamples Γ₃ = 2 := by rw [singleTotalSamples_def]; decide
  have hΓ₁_le : ∀ ℓ, Γ₁ ℓ ≤ m₁ ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hΓ₂_le : ∀ ℓ, Γ₂ ℓ ≤ m₁ ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hΓ₃_le : ∀ ℓ, Γ₃ ℓ ≤ m₂ ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  refine ⟨D, meanClipError_le_worstMeanClipError Γ₁ D, varClipError_le_worstVarClipError Γ₁ D,
    worstMeanClipError_eq_zero_of_le (fun _ ↦ le_rfl),
    worstVarClipError_eq_zero_of_le (fun _ ↦ le_rfl), ?_, ?_, ?_, ?_⟩
  · rw [thm_meanworst_of_le zero_le_two hΓ₁_le (by omega), hm₁_tot, hΓ₁_tot]; norm_num
  · rw [thm_varworst_of_le zero_le_two hΓ₁_le (by omega) (by omega), hm₁_tot, hΓ₁_tot]; norm_num
  · rw [thm_varworst_of_le zero_le_two hΓ₂_le (by omega) (by omega), hm₁_tot, hΓ₂_tot]; norm_num
  · rw [thm_varworst_of_le zero_le_two hΓ₃_le (by omega) (by omega), hm₂_tot, hΓ₃_tot]; norm_num

end

end Papers.arxiv_2405_06261
