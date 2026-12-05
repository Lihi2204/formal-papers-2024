module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.Corollaries

import Mathlib.Tactic.FinCases

/-!
# Machine-Checked Counterexamples for Source Discrepancies (`arXiv:2411.18426`)

This module records concrete, machine-checked counterexamples on `Fin n` carriers demonstrating
the three specification repairs documented in `README.md#formalization-notes` for Zhen Jia, Qing
Xiang, Jimeng Xiao,
and Huajun Zhang, *"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. **Erratum 1 (`paperMainBound` vs `mainBound`, and `GeneralizedNonUniformCrossTProblemPaper 1`)**:
   - On `m = 2`, `n = 6`, `R 0 = {3}`, `R 1 = {1, 2}` (`k₁ + k₂ = 3 + 2 = 5 < 6`), the
     non-empty cross-intersecting sequence `(M1Init 6 2 {3}, M2Init 6 2 {1, 2})` has total size
     `17 = mainBound`, strictly exceeding `paperMainBound = 16`, and also refutes the literal
     `t = 1` specialization `GeneralizedNonUniformCrossTProblemPaper 1`.
   - On `m = 3`, `n = 6`, `erratum1R3 = ({2}, {1, 2}, {2, 3})` (`k₁ + k₂ = 3 + 2 = 5 < 6`),
     `(M2Init 6 2 {2}, M2Init 6 2 {1, 2}, M1Init 6 2 {2, 3})` has total size `27 = mainBound >
     26 = paperMainBound`.
2. **Erratum 2 (condition `(ii)` requires `mConfigSum = mainBound`, not merely
   `starSumBound ≤ mConfigSum`)**:
   - On `m = 2`, `n = 8`, `R 0 = {3}`, `R 1 = {1, 3}` (`k₁ + k₂ = 3 + 3 = 6 < 8`), `starSumBound`
     is `43`. At `γ = 0`, both the repaired threshold `otherMaxMin = 3` (`mConfigSum = 47`) and
     the literal threshold `paperKMin = 1` (`mConfigSum = 43`) satisfy `starSumBound ≤ mConfigSum`
     while remaining strictly below `mainBound = paperMainBound = 50` (attained at `γ = 1`).
3. **Erratum 3 (condition `(iii)` requires symmetric index ordering)**:
   - On `m = 2`, `n = 5`, `R 0 = {2}`, `R 1 = {3}` (`k₁ = 3, k₂ = 2`, `n = 5 = k₁ + k₂`, with
     `R 0 = {k₂} ≠ {k₁}`), taking `ℱ 0 = {{0, 1}, {2, 3}}` (non-star, size `2`) and
     `ℱ 1 = powersetCard 3 univ \ (ℱ 0).image compl` (size `8`) yields a non-empty
     cross-intersecting pair attaining `mainBound = 10` that satisfies `IsExtremalMainConfig` via
     symmetric `(iii)` (`i₁ = 1, i₂ = 0`) while violating `(i)`, `(ii)`, `(iv)`, and the
     fixed-index `R 0 = {k₁}` condition.

## Source correspondence

Companion machine-checked verification for `README.md#formalization-notes`.

## Formalization Notes

Documents and verifies Errata 1–3 of `arXiv:2411.18426`.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Erratum 1: `paperKMin` vs `otherMaxMin` (`m = 2` and `m = 3`, `n > k₁ + k₂`) -/

section Erratum1

/-- Size-set family `R 0 = {3}`, `R 1 = {1, 2}` on `Fin 6` (`m = 2`, `k₁ + k₂ = 5 < 6`). -/
@[expose] def erratum1R : Fin 2 → Finset ℕ
  | ⟨0, _⟩ => {3}
  | ⟨1, _⟩ => {1, 2}

/-- Non-empty cross-intersecting family `(M1Init 6 2 {3}, M2Init 6 2 {1, 2})` on `Fin 6`. -/
@[expose] def erratum1Seq : Fin 2 → Finset (Finset (Fin 6))
  | ⟨0, _⟩ => M1Init 6 2 {3}
  | ⟨1, _⟩ => M2Init 6 2 {1, 2}

/-- **Machine-checked counterexample for Erratum 1 (`m = 2`, `n = 6 > 3 + 2`)**:
`erratum1Seq` is a valid non-empty cross-intersecting sequence for `erratum1R` with
`k₁ + k₂ = 5 < 6` whose sum `17 = mainBound 2 6 erratum1R` strictly exceeds the un-repaired bound
`paperMainBound 2 6 erratum1R = 16`, and refutes `GeneralizedNonUniformCrossTProblemPaper 1`. -/
theorem erratum1_counterexample_m2 :
    (∀ j : Fin 2, (erratum1R j).Nonempty) ∧
      (∀ j : Fin 2, erratum1R j ⊆ Icc 1 6) ∧
      (twoLargestMax 2 erratum1R).1 + (twoLargestMax 2 erratum1R).2 < 6 ∧
      IsNonemptyCrossIntersecting erratum1R erratum1Seq ∧
      paperMainBound 2 6 erratum1R = 16 ∧
      mainBound 2 6 erratum1R = 17 ∧
      ∑ j : Fin 2, #(erratum1Seq j) = 17 ∧
      paperMainBound 2 6 erratum1R < ∑ j : Fin 2, #(erratum1Seq j) ∧
      ¬ GeneralizedNonUniformCrossTProblemPaper 1 := by
  have hRne : ∀ j : Fin 2, (erratum1R j).Nonempty := fun j ↦ by fin_cases j <;> decide
  have hR : ∀ j : Fin 2, erratum1R j ⊆ Icc 1 6 := fun j ↦ by fin_cases j <;> decide
  have hk_lt : (twoLargestMax 2 erratum1R).1 + (twoLargestMax 2 erratum1R).2 < 6 := by decide
  have hvalid : IsNonemptyCrossIntersecting erratum1R erratum1Seq := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
    · fin_cases j
      · exact M1Init_subset_uniformFamily 6 2 {3}
      · exact M2Init_subset_uniformFamily 6 2 {1, 2}
    · fin_cases j
      · exact ⟨{(0 : Fin 6), 1, 2}, mem_M1Init.mpr ⟨by decide, ⟨0, by decide⟩⟩⟩
      · exact ⟨{(0 : Fin 6), 1}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
          have hxlt := mem_finInitialSegment.mp hx
          rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1 <;> simp [Fin.ext_iff, *]⟩⟩
    · rw [mem_coe] at hA hB
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact crossIntersecting_M1Init_M2Init 6 2 {3} {1, 2} hA hB
      · exact fun hd ↦ crossIntersecting_M1Init_M2Init 6 2 {3} {1, 2} hB hA hd.symm
      · exact absurd rfl hij
  have hp0 : mConfigSum 2 6 (paperKMin 2 erratum1R 0) erratum1R 0 = 16 := by
    rw [show paperKMin 2 erratum1R 0 = 1 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hp1 : mConfigSum 2 6 (paperKMin 2 erratum1R 1) erratum1R 1 = 16 := by
    rw [show paperKMin 2 erratum1R 1 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hstar : starSumBound 2 6 erratum1R = 16 := by rw [starSumBound_def]; decide
  have hpaper : paperMainBound 2 6 erratum1R = 16 := by
    have hsup : (univ.sup fun γ : Fin 2 ↦
        mConfigSum 2 6 (paperKMin 2 erratum1R γ) erratum1R γ) ≤ 16 := by
      refine Finset.sup_le fun γ _ ↦ ?_
      fin_cases γ
      · exact hp0.le
      · exact hp1.le
    rw [paperMainBound_def, max_eq_left (hstar ▸ hsup), hstar]
  have hm0 : mConfigSum 2 6 (otherMaxMin 2 erratum1R 0) erratum1R 0 = 17 := by
    rw [show otherMaxMin 2 erratum1R 0 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm1 : mConfigSum 2 6 (otherMaxMin 2 erratum1R 1) erratum1R 1 = 16 := by
    rw [show otherMaxMin 2 erratum1R 1 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hmain : mainBound 2 6 erratum1R = 17 := by
    have hsup : (univ.sup fun γ : Fin 2 ↦
        mConfigSum 2 6 (otherMaxMin 2 erratum1R γ) erratum1R γ) = 17 := by
      refine _root_.le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
      · fin_cases γ
        · exact hm0.le
        · change mConfigSum 2 6 (otherMaxMin 2 erratum1R 1) erratum1R 1 ≤ 17; omega
      · rw [← hm0]
        exact le_sup (f := fun δ : Fin 2 ↦
          mConfigSum 2 6 (otherMaxMin 2 erratum1R δ) erratum1R δ) (mem_univ 0)
    rw [mainBound_def, hstar, hsup]; decide
  have hsum : ∑ j : Fin 2, #(erratum1Seq j) = 17 := by
    have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
    have hc0 : #(erratum1Seq 0) = 16 := by
      change #(M1Init 6 2 {3}) = 16
      rw [card_M1Init (by omega)]; decide
    have hc1 : #(erratum1Seq 1) = 1 := by
      change #(M2Init 6 2 {1, 2}) = 1
      rw [card_M2Init (by omega)]; decide
    rw [huniv, sum_pair (by decide), hc0, hc1]
  refine ⟨hRne, hR, hk_lt, hvalid, hpaper, hmain, hsum, by omega, fun hprob ↦ ?_⟩
  have h1 := generalizedNonUniformCrossTProblemPaper_iff.mp hprob le_rfl 2 6
    (by omega) (by omega) erratum1R hRne hR (by omega) erratum1Seq
    (isNonemptyCrossTIntersecting_one_iff.mpr hvalid)
  have hak : akCrossTBound 2 6 1 erratum1R = 16 := by
    rw [akCrossTBound_def, show globalMinSize 2 erratum1R = 1 from by
      rw [globalMinSize_def]; decide]
    decide
  have hcsup : ((univ : Finset (Fin 2)).sup fun γ ↦
      crossTMConfigSum 2 6 1 (paperKMin 2 erratum1R γ) erratum1R γ) = 16 := by
    have hc0 : crossTMConfigSum 2 6 1 (paperKMin 2 erratum1R 0) erratum1R 0 = 16 := by
      rw [crossTMConfigSum_def]; decide
    have hc1 : crossTMConfigSum 2 6 1 (paperKMin 2 erratum1R 1) erratum1R 1 = 16 := by
      rw [crossTMConfigSum_def]; decide
    refine _root_.le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
    · fin_cases γ
      · exact hc0.le
      · exact hc1.le
    · rw [← hc0]
      exact le_sup (f := fun δ : Fin 2 ↦
        crossTMConfigSum 2 6 1 (paperKMin 2 erratum1R δ) erratum1R δ) (mem_univ 0)
  rw [hsum, hak, hcsup] at h1
  omega

/-- Size-set family `({2}, {1, 2}, {2, 3})` on `Fin 6` (`m = 3`, `k₁ + k₂ = 3 + 2 = 5 < 6`). -/
@[expose] def erratum1R3 : Fin 3 → Finset ℕ
  | ⟨0, _⟩ => {2}
  | ⟨1, _⟩ => {1, 2}
  | ⟨2, _⟩ => {2, 3}

/-- Non-empty cross-intersecting family `(M2Init 6 2 {2}, M2Init 6 2 {1, 2}, M1Init 6 2 {2, 3})`. -/
@[expose] def erratum1Seq3 : Fin 3 → Finset (Finset (Fin 6))
  | ⟨0, _⟩ => M2Init 6 2 {2}
  | ⟨1, _⟩ => M2Init 6 2 {1, 2}
  | ⟨2, _⟩ => M1Init 6 2 {2, 3}

/-- **Machine-checked counterexample for Erratum 1 (`m = 3`, `n = 6 > 3 + 2`)**:
`erratum1Seq3` has sum `27 = mainBound 3 6 erratum1R3 > 26 = paperMainBound 3 6 erratum1R3`. -/
theorem erratum1_counterexample_m3 :
    (twoLargestMax 3 erratum1R3).1 + (twoLargestMax 3 erratum1R3).2 < 6 ∧
      IsNonemptyCrossIntersecting erratum1R3 erratum1Seq3 ∧
      paperMainBound 3 6 erratum1R3 = 26 ∧
      mainBound 3 6 erratum1R3 = 27 ∧
      ∑ j : Fin 3, #(erratum1Seq3 j) = 27 := by
  have hk_lt : (twoLargestMax 3 erratum1R3).1 + (twoLargestMax 3 erratum1R3).2 < 6 := by decide
  have hvalid : IsNonemptyCrossIntersecting erratum1R3 erratum1Seq3 := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
    · fin_cases j
      · exact M2Init_subset_uniformFamily 6 2 {2}
      · exact M2Init_subset_uniformFamily 6 2 {1, 2}
      · exact M1Init_subset_uniformFamily 6 2 {2, 3}
    · fin_cases j
      · exact ⟨{(0 : Fin 6), 1}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
          have hxlt := mem_finInitialSegment.mp hx
          rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1 <;> simp [Fin.ext_iff, *]⟩⟩
      · exact ⟨{(0 : Fin 6), 1}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
          have hxlt := mem_finInitialSegment.mp hx
          rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1 <;> simp [Fin.ext_iff, *]⟩⟩
      · exact ⟨{(0 : Fin 6), 1}, mem_M1Init.mpr ⟨by decide, ⟨0, by decide⟩⟩⟩
    · rw [mem_coe] at hA hB
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact not_disjoint_iff.mpr ⟨0, (mem_M2Init.mp hA).2 (by decide),
          (mem_M2Init.mp hB).2 (by decide)⟩
      · exact fun hd ↦ crossIntersecting_M1Init_M2Init 6 2 {2, 3} {2} hB hA hd.symm
      · exact not_disjoint_iff.mpr ⟨0, (mem_M2Init.mp hA).2 (by decide),
          (mem_M2Init.mp hB).2 (by decide)⟩
      · exact absurd rfl hij
      · exact fun hd ↦ crossIntersecting_M1Init_M2Init 6 2 {2, 3} {1, 2} hB hA hd.symm
      · exact crossIntersecting_M1Init_M2Init 6 2 {2, 3} {2} hA hB
      · exact crossIntersecting_M1Init_M2Init 6 2 {2, 3} {1, 2} hA hB
      · exact absurd rfl hij
  have hstar : starSumBound 3 6 erratum1R3 = 26 := by rw [starSumBound_def]; decide
  have hp0 : mConfigSum 3 6 (paperKMin 3 erratum1R3 0) erratum1R3 0 = 26 := by
    rw [show paperKMin 3 erratum1R3 0 = 1 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hp1 : mConfigSum 3 6 (paperKMin 3 erratum1R3 1) erratum1R3 1 = 17 := by
    rw [show paperKMin 3 erratum1R3 1 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hp2 : mConfigSum 3 6 (paperKMin 3 erratum1R3 2) erratum1R3 2 = 26 := by
    rw [show paperKMin 3 erratum1R3 2 = 1 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hpaper : paperMainBound 3 6 erratum1R3 = 26 := by
    have hsup : (univ.sup fun γ : Fin 3 ↦
        mConfigSum 3 6 (paperKMin 3 erratum1R3 γ) erratum1R3 γ) ≤ 26 := by
      refine Finset.sup_le fun γ _ ↦ ?_
      fin_cases γ
      · exact hp0.le
      · change mConfigSum 3 6 (paperKMin 3 erratum1R3 1) erratum1R3 1 ≤ 26; omega
      · exact hp2.le
    rw [paperMainBound_def, max_eq_left (hstar ▸ hsup), hstar]
  have hm0 : mConfigSum 3 6 (otherMaxMin 3 erratum1R3 0) erratum1R3 0 = 15 := by
    rw [show otherMaxMin 3 erratum1R3 0 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm1 : mConfigSum 3 6 (otherMaxMin 3 erratum1R3 1) erratum1R3 1 = 17 := by
    rw [show otherMaxMin 3 erratum1R3 1 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm2 : mConfigSum 3 6 (otherMaxMin 3 erratum1R3 2) erratum1R3 2 = 27 := by
    rw [show otherMaxMin 3 erratum1R3 2 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hmain : mainBound 3 6 erratum1R3 = 27 := by
    have hsup : (univ.sup fun γ : Fin 3 ↦
        mConfigSum 3 6 (otherMaxMin 3 erratum1R3 γ) erratum1R3 γ) = 27 := by
      refine _root_.le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
      · fin_cases γ
        · change mConfigSum 3 6 (otherMaxMin 3 erratum1R3 0) erratum1R3 0 ≤ 27; omega
        · change mConfigSum 3 6 (otherMaxMin 3 erratum1R3 1) erratum1R3 1 ≤ 27; omega
        · exact hm2.le
      · rw [← hm2]
        exact le_sup (f := fun δ : Fin 3 ↦
          mConfigSum 3 6 (otherMaxMin 3 erratum1R3 δ) erratum1R3 δ) (mem_univ 2)
    rw [mainBound_def, hstar, hsup]; decide
  have hsum : ∑ j : Fin 3, #(erratum1Seq3 j) = 27 := by
    have huniv : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hc0 : #(erratum1Seq3 0) = 1 := by
      change #(M2Init 6 2 {2}) = 1; rw [card_M2Init (by omega)]; decide
    have hc1 : #(erratum1Seq3 1) = 1 := by
      change #(M2Init 6 2 {1, 2}) = 1; rw [card_M2Init (by omega)]; decide
    have hc2 : #(erratum1Seq3 2) = 25 := by
      change #(M1Init 6 2 {2, 3}) = 25; rw [card_M1Init (by omega)]; decide
    rw [huniv, sum_insert (by decide), sum_pair (by decide), hc0, hc1, hc2]
    rfl
  exact ⟨hk_lt, hvalid, hpaper, hmain, hsum⟩

end Erratum1

/-! ### 2. Erratum 2: Sub-optimal `γ` in condition `(ii)` (`m = 2`, `n = 8 > 3 + 3`) -/

section Erratum2

/-- Size-set family `R 0 = {3}`, `R 1 = {1, 3}` on `Fin 8` (`m = 2`, `k₁ + k₂ = 6 < 8`). -/
@[expose] def erratum2R : Fin 2 → Finset ℕ
  | ⟨0, _⟩ => {3}
  | ⟨1, _⟩ => {1, 3}

/-- Sub-optimal `(ii)` candidate `(M1Init 8 3 {3}, M2Init 8 3 {1, 3})` at `γ = 0` on `Fin 8`
(using `otherMaxMin 2 erratum2R 0 = 3`). -/
@[expose] def erratum2SuboptSeq : Fin 2 → Finset (Finset (Fin 8))
  | ⟨0, _⟩ => M1Init 8 3 {3}
  | ⟨1, _⟩ => M2Init 8 3 {1, 3}

/-- Sub-optimal `(ii)` candidate `(M1Init 8 1 {3}, M2Init 8 1 {1, 3})` at `γ = 0` on `Fin 8`
(using `paperKMin 2 erratum2R 0 = 1`). -/
@[expose] def erratum2PaperSuboptSeq : Fin 2 → Finset (Finset (Fin 8))
  | ⟨0, _⟩ => M1Init 8 1 {3}
  | ⟨1, _⟩ => M2Init 8 1 {1, 3}

/-- **Machine-checked counterexample for Erratum 2 (`m = 2`, `n = 8 > 3 + 3`)**:
For `erratum2R`, `starSumBound 2 8 erratum2R = 43` and `mainBound = paperMainBound = 50`
(attained at `γ = 1`). At `γ = 0`, both the `otherMaxMin = 3` candidate (`erratum2SuboptSeq`,
sum `47`) and the `paperKMin = 1` candidate (`erratum2PaperSuboptSeq`, sum `43`) are valid
non-empty cross-intersecting sequences satisfying `starSumBound ≤ mConfigSum` at `γ = 0` while
having total size strictly below `50`. -/
theorem erratum2_counterexample :
    (twoLargestMax 2 erratum2R).1 + (twoLargestMax 2 erratum2R).2 < 8 ∧
      starSumBound 2 8 erratum2R = 43 ∧
      mainBound 2 8 erratum2R = 50 ∧
      paperMainBound 2 8 erratum2R = 50 ∧
      IsNonemptyCrossIntersecting erratum2R erratum2SuboptSeq ∧
      starSumBound 2 8 erratum2R ≤ mConfigSum 2 8 (otherMaxMin 2 erratum2R 0) erratum2R 0 ∧
      ∑ j : Fin 2, #(erratum2SuboptSeq j) = 47 ∧
      ∑ j : Fin 2, #(erratum2SuboptSeq j) < mainBound 2 8 erratum2R ∧
      IsNonemptyCrossIntersecting erratum2R erratum2PaperSuboptSeq ∧
      starSumBound 2 8 erratum2R ≤ mConfigSum 2 8 (paperKMin 2 erratum2R 0) erratum2R 0 ∧
      ∑ j : Fin 2, #(erratum2PaperSuboptSeq j) = 43 ∧
      ∑ j : Fin 2, #(erratum2PaperSuboptSeq j) < paperMainBound 2 8 erratum2R := by
  have hk_lt : (twoLargestMax 2 erratum2R).1 + (twoLargestMax 2 erratum2R).2 < 8 := by decide
  have hstar : starSumBound 2 8 erratum2R = 43 := by rw [starSumBound_def]; decide
  have hm0 : mConfigSum 2 8 (otherMaxMin 2 erratum2R 0) erratum2R 0 = 47 := by
    rw [show otherMaxMin 2 erratum2R 0 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm1 : mConfigSum 2 8 (otherMaxMin 2 erratum2R 1) erratum2R 1 = 50 := by
    rw [show otherMaxMin 2 erratum2R 1 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hp0 : mConfigSum 2 8 (paperKMin 2 erratum2R 0) erratum2R 0 = 43 := by
    rw [show paperKMin 2 erratum2R 0 = 1 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hp1 : mConfigSum 2 8 (paperKMin 2 erratum2R 1) erratum2R 1 = 50 := by
    rw [show paperKMin 2 erratum2R 1 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hmain : mainBound 2 8 erratum2R = 50 := by
    have hsup : (univ.sup fun γ : Fin 2 ↦
        mConfigSum 2 8 (otherMaxMin 2 erratum2R γ) erratum2R γ) = 50 := by
      refine _root_.le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
      · fin_cases γ
        · change mConfigSum 2 8 (otherMaxMin 2 erratum2R 0) erratum2R 0 ≤ 50; omega
        · exact hm1.le
      · rw [← hm1]
        exact le_sup (f := fun δ : Fin 2 ↦
          mConfigSum 2 8 (otherMaxMin 2 erratum2R δ) erratum2R δ) (mem_univ 1)
    rw [mainBound_def, hstar, hsup]; decide
  have hpaper : paperMainBound 2 8 erratum2R = 50 := by
    have hsup : (univ.sup fun γ : Fin 2 ↦
        mConfigSum 2 8 (paperKMin 2 erratum2R γ) erratum2R γ) = 50 := by
      refine _root_.le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
      · fin_cases γ
        · change mConfigSum 2 8 (paperKMin 2 erratum2R 0) erratum2R 0 ≤ 50; omega
        · exact hp1.le
      · rw [← hp1]
        exact le_sup (f := fun δ : Fin 2 ↦
          mConfigSum 2 8 (paperKMin 2 erratum2R δ) erratum2R δ) (mem_univ 1)
    rw [paperMainBound_def, hstar, hsup]; decide
  have hvalid1 : IsNonemptyCrossIntersecting erratum2R erratum2SuboptSeq := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
    · fin_cases j
      · exact M1Init_subset_uniformFamily 8 3 {3}
      · exact M2Init_subset_uniformFamily 8 3 {1, 3}
    · fin_cases j
      · exact ⟨{(0 : Fin 8), 1, 2}, mem_M1Init.mpr ⟨by decide, ⟨0, by decide⟩⟩⟩
      · exact ⟨{(0 : Fin 8), 1, 2}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
          have hxlt := mem_finInitialSegment.mp hx
          rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h0 | h1 | h2 <;>
            simp [Fin.ext_iff, *]⟩⟩
    · rw [mem_coe] at hA hB
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact crossIntersecting_M1Init_M2Init 8 3 {3} {1, 3} hA hB
      · exact fun hd ↦ crossIntersecting_M1Init_M2Init 8 3 {3} {1, 3} hB hA hd.symm
      · exact absurd rfl hij
  have hvalid2 : IsNonemptyCrossIntersecting erratum2R erratum2PaperSuboptSeq := by
    rw [isNonemptyCrossIntersecting_iff, isCrossIntersectingSeq_iff_ne]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j hij A hA B hB ↦ ?_⟩
    · fin_cases j
      · exact M1Init_subset_uniformFamily 8 1 {3}
      · exact M2Init_subset_uniformFamily 8 1 {1, 3}
    · fin_cases j
      · exact ⟨{(0 : Fin 8), 1, 2}, mem_M1Init.mpr ⟨by decide, ⟨0, by decide⟩⟩⟩
      · exact ⟨{(0 : Fin 8)}, mem_M2Init.mpr ⟨by decide, fun x hx ↦ by
          have hxlt := mem_finInitialSegment.mp hx
          have hx0 : x.val = 0 := by omega
          simp [Fin.ext_iff, hx0]⟩⟩
    · rw [mem_coe] at hA hB
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact crossIntersecting_M1Init_M2Init 8 1 {3} {1, 3} hA hB
      · exact fun hd ↦ crossIntersecting_M1Init_M2Init 8 1 {3} {1, 3} hB hA hd.symm
      · exact absurd rfl hij
  have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsum1 : ∑ j : Fin 2, #(erratum2SuboptSeq j) = 47 := by
    have hc0 : #(erratum2SuboptSeq 0) = 46 := by
      change #(M1Init 8 3 {3}) = 46; rw [card_M1Init (by omega)]; decide
    have hc1 : #(erratum2SuboptSeq 1) = 1 := by
      change #(M2Init 8 3 {1, 3}) = 1; rw [card_M2Init (by omega)]; decide
    rw [huniv, sum_pair (by decide), hc0, hc1]
  have hsum2 : ∑ j : Fin 2, #(erratum2PaperSuboptSeq j) = 43 := by
    have hc0 : #(erratum2PaperSuboptSeq 0) = 21 := by
      change #(M1Init 8 1 {3}) = 21; rw [card_M1Init (by omega)]; decide
    have hc1 : #(erratum2PaperSuboptSeq 1) = 22 := by
      change #(M2Init 8 1 {1, 3}) = 22; rw [card_M2Init (by omega)]; decide
    rw [huniv, sum_pair (by decide), hc0, hc1]
  exact ⟨hk_lt, hstar, hmain, hpaper, hvalid1, by omega, hsum1, by omega,
    hvalid2, by omega, hsum2, by omega⟩

end Erratum2

/-! ### 3. Erratum 3: Symmetric index ordering in condition `(iii)` (`m = 2`, `n = 5 = 3 + 2`) -/

section Erratum3

/-- Size-set family `R 0 = {2}`, `R 1 = {3}` on `Fin 5` (`m = 2`, `k₁ = 3, k₂ = 2`, `n = 5`). -/
@[expose] def erratum3R : Fin 2 → Finset ℕ
  | ⟨0, _⟩ => {2}
  | ⟨1, _⟩ => {3}

/-- Non-star `2`-uniform family `{{0, 1}, {2, 3}}` on `Fin 5`. -/
@[expose] def erratum3F0 : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3}}

/-- Non-star `2`-uniform family `{{0, 1}, {2, 3}}` on `Fin 5` paired with its complement-avoiding
`3`-uniform partner `powersetCard 3 univ \ erratum3F0.image compl`. -/
@[expose] def erratum3Seq : Fin 2 → Finset (Finset (Fin 5))
  | ⟨0, _⟩ => erratum3F0
  | ⟨1, _⟩ => (univ : Finset (Fin 5)).powersetCard 3 \ erratum3F0.image compl

/-- **Machine-checked counterexample for Erratum 3 (`m = 2`, `n = 5 = 3 + 2`)**:
For `erratum3R`, `(twoLargestMax 2 erratum3R) = (3, 2)` while `erratum3R 0 = {2} ≠ {3}`.
`erratum3Seq` is a valid non-empty cross-intersecting sequence attaining `mainBound 2 5 erratum3R =
10` (satisfying `IsExtremalMainConfig` via the symmetrized `(iii)` clause at `i₁ = 1, i₂ = 0`),
while `erratum3Seq 0` has card `2` (`≠ 4` for stars, `≠ 9` for `ℳ₁`, `≠ 0` for `ℳ₂`), so
`erratum3Seq` violates `(i)`, `(ii)`, `(iv)`, and the un-symmetrized `R 0 = {k₁}` version of
`(iii)`. -/
theorem erratum3_counterexample :
    twoLargestMax 2 erratum3R = (3, 2) ∧
      erratum3R 0 ≠ {(twoLargestMax 2 erratum3R).1} ∧
      IsNonemptyCrossIntersecting erratum3R erratum3Seq ∧
      mainBound 2 5 erratum3R = 10 ∧
      ∑ j : Fin 2, #(erratum3Seq j) = 10 ∧
      IsExtremalMainConfig (by omega) erratum3R erratum3Seq ∧
      ¬ (∃ π : Equiv.Perm (Fin 5), ∀ j : Fin 2,
          erratum3Seq j = permFamily π (starFamily 5 (by omega) (erratum3R j))) ∧
      ¬ (∃ γ : Fin 2, ∃ π : Equiv.Perm (Fin 5),
          erratum3Seq γ = permFamily π (M1Init 5 (otherMaxMin 2 erratum3R γ) (erratum3R γ)) ∧
          ∀ α : Fin 2, α ≠ γ →
            erratum3Seq α = permFamily π (M2Init 5 (otherMaxMin 2 erratum3R γ) (erratum3R α))) := by
  have htlm : twoLargestMax 2 erratum3R = (3, 2) := by decide
  have hR0_ne : erratum3R 0 ≠ {(twoLargestMax 2 erratum3R).1} := by decide
  have hstar : starSumBound 2 5 erratum3R = 10 := by rw [starSumBound_def]; decide
  have hm0 : mConfigSum 2 5 (otherMaxMin 2 erratum3R 0) erratum3R 0 = 10 := by
    rw [show otherMaxMin 2 erratum3R 0 = 3 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hm1 : mConfigSum 2 5 (otherMaxMin 2 erratum3R 1) erratum3R 1 = 10 := by
    rw [show otherMaxMin 2 erratum3R 1 = 2 by decide, mConfigSum_eq_sum_choose (by omega)]; decide
  have hmain : mainBound 2 5 erratum3R = 10 := by
    have hsup : (univ.sup fun γ : Fin 2 ↦
        mConfigSum 2 5 (otherMaxMin 2 erratum3R γ) erratum3R γ) = 10 := by
      refine _root_.le_antisymm (Finset.sup_le fun γ _ ↦ ?_) ?_
      · fin_cases γ
        · exact hm0.le
        · exact hm1.le
      · rw [← hm0]
        exact le_sup (f := fun δ : Fin 2 ↦
          mConfigSum 2 5 (otherMaxMin 2 erratum3R δ) erratum3R δ) (mem_univ 0)
    rw [mainBound_def, hstar, hsup]; decide
  have hcard0 : #(erratum3Seq 0) = 2 := by decide
  have hext : IsExtremalMainConfig (by omega) erratum3R erratum3Seq := by
    rw [isExtremalMainConfig_iff]
    refine Or.inr (Or.inr (Or.inl ⟨by decide, rfl, 1, 0, by decide, ?_, ?_, ?_, ?_, ?_, rfl⟩))
    · rw [htlm]; rfl
    · rw [htlm]; rfl
    · rw [htlm]; decide
    · rw [hcard0]; omega
    · rw [hcard0, htlm]; decide
  have hRne : ∀ j : Fin 2, (erratum3R j).Nonempty := fun j ↦ by fin_cases j <;> decide
  have hR : ∀ j : Fin 2, erratum3R j ⊆ Icc 1 5 := fun j ↦ by fin_cases j <;> decide
  obtain ⟨hvalid, hsum⟩ :=
    ((maintheorem (by omega) (by omega) hRne hR (by decide) erratum3Seq).2).mpr hext
  have hno_star : ¬ (∃ π : Equiv.Perm (Fin 5), ∀ j : Fin 2,
      erratum3Seq j = permFamily π (starFamily 5 (by omega) (erratum3R j))) := by
    rintro ⟨π, hπ⟩
    have hc := congrArg Finset.card (hπ 0)
    rw [hcard0, card_permFamily, card_starFamily (by omega) (hR 0)] at hc
    exact absurd hc (by decide)
  have hno_m : ¬ (∃ γ : Fin 2, ∃ π : Equiv.Perm (Fin 5),
      erratum3Seq γ = permFamily π (M1Init 5 (otherMaxMin 2 erratum3R γ) (erratum3R γ)) ∧
      ∀ α : Fin 2, α ≠ γ →
        erratum3Seq α = permFamily π (M2Init 5 (otherMaxMin 2 erratum3R γ) (erratum3R α))) := by
    rintro ⟨γ, π, hγ, hα⟩
    fin_cases γ
    · change erratum3Seq 0 =
        permFamily π (M1Init 5 (otherMaxMin 2 erratum3R 0) (erratum3R 0)) at hγ
      have hc := congrArg Finset.card hγ
      rw [hcard0, card_permFamily, show otherMaxMin 2 erratum3R 0 = 3 by decide,
        card_M1Init (by omega)] at hc
      exact absurd hc (by decide)
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h0_eq : erratum3Seq 0 =
          permFamily π (M2Init 5 (otherMaxMin 2 erratum3R 1) (erratum3R 0)) := hα 0 h01
      have hc := congrArg Finset.card h0_eq
      rw [hcard0, card_permFamily, show otherMaxMin 2 erratum3R 1 = 2 by decide,
        card_M2Init (by omega)] at hc
      exact absurd hc (by decide)
  exact ⟨htlm, hR0_ne, hvalid, hmain, hsum.trans hmain, hext, hno_star, hno_m⟩

end Erratum3

end Papers.arxiv_2411_18426
end
