module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.BivaluedUpper
public import Papers.arxiv_2411_04391.OrdinalMMS

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Swap Examples & Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2411.04391`)

This module formalizes the two remaining concrete swap examples from Sections 4.1 and 5 of
Garg–Huang–Segal-Halevi (`arXiv:2411.04391`), and provides unconditional non-degenerate
(`n ≥ 3`, `m ≥ 5`, heterogeneous agents, both IDO and non-IDO) joint-hypothesis witnesses for
all headline theorems of the paper.

## Main results

* `Papers.arxiv_2411_04391.example_factored_swap`: Factored swapping Example
  (`main.tex:496-509`).
* `Papers.arxiv_2411_04391.example_bivalued_swap`: Bivalued swapping Example
  (`main.tex:597-608`).
* `Papers.arxiv_2411_04391.witness_factored_mms`: non-degenerate `n = 3, m = 6` heterogeneous
  factored witness for `factored_ffd_mms`, `factored_reduction_lemma`, `factored_hffd_mms`, and
  `exists_mms_allocation_factored`.
* `Papers.arxiv_2411_04391.witness_bivalued_mms`: non-degenerate `n = 3, m = 6` personalized
  bivalued witness for `bivalued_ffd_fifteen_thirteenths`, `bivalued_hffd_fifteen_thirteenths`,
  `exists_fifteen_thirteenths_mms_bivalued`, `reduction_lemma`, `hffd_reduction_cor`, and
  `ffd_monotone_cor`.
* `Papers.arxiv_2411_04391.witness_ordinal_mms`: non-degenerate `n = 3, m = 5` heterogeneous
  additive witness for `ffd_le_of_opt_le_nine_elevenths`, `ffv_allocates_all_chores`,
  `hffd_ordinal_mms_nine_elevenths`, and `exists_ordinal_mms_nine_elevenths`.
-/

public section

namespace Papers.arxiv_2411_04391

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Factored Swap Example (`main.tex:496-509`) -/

private noncomputable def exFacCost : Fin 8 → ℝ := ![4, 4, 4, 2, 2, 1, 1, 1]

private def exFacP : BundleAllocation 2 8 where
  bundle := ![{0, 3, 4, 5, 6}, {1, 2, 7}]
  pairwiseDisjoint := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private def exFacQ : BundleAllocation 2 8 where
  bundle := ![{0, 1, 2, 5}, {3, 4, 6, 7}]
  pairwiseDisjoint := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private theorem isFactored_of_pow {m : ℕ} {v : Fin m → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hpow : ∀ c : Fin m, ∃ k : ℕ, v c = (b : ℝ) ^ k) : IsFactored v := by
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb_pos : (0 : ℝ) < b := by linarith
  rw [isFactored_iff]
  refine ⟨isPositiveCost_iff.mpr fun c ↦ ?_, fun c₁ c₂ hle ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hpow c; rw [hk]; positivity
  · obtain ⟨k₁, h₁⟩ := hpow c₁; obtain ⟨k₂, h₂⟩ := hpow c₂
    rw [h₁, h₂] at hle ⊢
    have hk : k₁ ≤ k₂ := (pow_le_pow_iff_right₀ hb_gt).mp hle
    refine ⟨b ^ (k₂ - k₁), Nat.pow_pos (by omega), ?_⟩
    push_cast; rw [← pow_add, Nat.sub_add_cancel hk]

private theorem exFacCost_factored : IsFactored exFacCost :=
  isFactored_of_pow (b := 2) (by omega) fun c ↦ by
    fin_cases c
    · exact ⟨2, by simp [exFacCost]; norm_num⟩
    · exact ⟨2, by simp [exFacCost]; norm_num⟩
    · exact ⟨2, by simp [exFacCost]; norm_num⟩
    · exact ⟨1, by simp [exFacCost]⟩
    · exact ⟨1, by simp [exFacCost]⟩
    · exact ⟨0, by simp [exFacCost]⟩
    · exact ⟨0, by simp [exFacCost]⟩
    · exact ⟨0, by simp [exFacCost]⟩

/-- **Factored Swapping Example (`main.tex:496-509`)**: on `τ = 10` with factored costs
`4, 4, 4, 2, 2, 1, 1, 1`, `P₁ = {4, 2, 2, 1, 1}` (cost `10`) and `Q₁ = {4, 4, 4, 1}` satisfy
`Q₁ >_lex P₁`, and the three Algorithm 1 swaps (`{2, 2} ↔ {4}`, `{1, 1} ↔ {4}`, `∅ ↔ {1}`)
transform `P₁` into a bundle lex-equivalent to `Q₁` while never increasing `v(P₂)`. -/
theorem example_factored_swap :
    ∃ (v : Fin 8 → ℝ) (P Q : BundleAllocation 2 8),
      IsFactored v ∧ P.IsComplete ∧ Q.IsComplete ∧
      bundleCost v (P.bundle 0) = 10 ∧ lexLt v (P.bundle 0) (Q.bundle 0) ∧
      ∃ (P₁ P₂ P₃ : BundleAllocation 2 8),
        P₁.IsComplete ∧ P₂.IsComplete ∧ P₃.IsComplete ∧
        bundleCost v (P₁.bundle 1) = bundleCost v (P.bundle 1) ∧
        bundleCost v (P₂.bundle 1) < bundleCost v (P₁.bundle 1) ∧
        bundleCost v (P₃.bundle 1) < bundleCost v (P₂.bundle 1) ∧
        lexEq v (P₃.bundle 0) (Q.bundle 0) := by
  have hP_comp : exFacP.IsComplete := fun c ↦ by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hQ_comp : exFacQ.IsComplete := fun c ↦ by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  have hanti : Antitone exFacCost := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [exFacCost] <;> norm_num
  have hsorted : ∀ (B : Finset (Fin 8)) (L : List (Fin 8)),
      L.Nodup → L.Pairwise (· ≤ ·) → (∀ c, c ∈ B ↔ c ∈ L) →
      sortedBundle exFacCost B = L := by
    intro B L hnd hpw hmem
    have hp : (sortedBundle exFacCost B).Perm L :=
      (List.perm_ext_iff_of_nodup (nodup_sortedBundle _ _) hnd).mpr fun c ↦ by
        rw [mem_sortedBundle, hmem c]
    exact hp.eq_of_pairwise (fun _ _ _ _ ↦ choreOrd_antisymm _) (pairwise_sortedBundle _ _)
      (hpw.imp fun h ↦ (choreOrd_iff_le_of_antitone hanti).mpr h)
  have hcostP0 : bundleCost exFacCost (exFacP.bundle 0) = 10 := by
    rw [← sum_map_sortedBundle, hsorted _ [0, 3, 4, 5, 6] (by decide) (by decide)
      (fun c ↦ by simp [exFacP])]
    simp [exFacCost]; norm_num
  have hlt : lexLt exFacCost (exFacP.bundle 0) (exFacQ.bundle 0) := by
    have hsP := hsorted (exFacP.bundle 0) [0, 3, 4, 5, 6] (by decide) (by decide)
      (fun c ↦ by simp [exFacP])
    have hsQ := hsorted (exFacQ.bundle 0) [0, 1, 2, 5] (by decide) (by decide)
      (fun c ↦ by simp [exFacQ])
    refine lexLt_iff.mpr ⟨1, fun p hp ↦ ?_, ?_⟩
    · have hp0 : p = 0 := by omega
      subst hp0
      rw [nthCost_eq_getElem _ _ (by rw [hsP]; decide),
        nthCost_eq_getElem _ _ (by rw [hsQ]; decide)]
      simp only [hsP, hsQ]; simp [exFacCost]
    · rw [nthCost_eq_getElem _ _ (by rw [hsP]; decide),
        nthCost_eq_getElem _ _ (by rw [hsQ]; decide)]
      simp only [hsP, hsQ]; simp [exFacCost]; norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let P₁ := swap exFacP h01 {3, 4} {1} (by decide) (by decide)
  have hP₁_0 : P₁.bundle 0 = {0, 1, 5, 6} := by rw [swap_bundle_left]; decide
  have hP₁_1 : P₁.bundle 1 = {2, 3, 4, 7} := by rw [swap_bundle_right]; decide
  let P₂ := swap P₁ h01 {5, 6} {2} (by rw [hP₁_0]; decide) (by rw [hP₁_1]; decide)
  have hP₂_0 : P₂.bundle 0 = {0, 1, 2} := by rw [swap_bundle_left, hP₁_0]; decide
  have hP₂_1 : P₂.bundle 1 = {3, 4, 5, 6, 7} := by rw [swap_bundle_right, hP₁_1]; decide
  let P₃ := swap P₂ h01 ∅ {7} (Finset.empty_subset _) (by rw [hP₂_1]; decide)
  have hP₃_0 : P₃.bundle 0 = {0, 1, 2, 7} := by rw [swap_bundle_left, hP₂_0]; decide
  have hP₁_comp : P₁.IsComplete := swap_isComplete h01 _ _ _ _ hP_comp
  have hP₂_comp : P₂.IsComplete := swap_isComplete h01 _ _ _ _ hP₁_comp
  have hP₃_comp : P₃.IsComplete := swap_isComplete h01 _ _ _ _ hP₂_comp
  have hc1 : bundleCost exFacCost (P₁.bundle 1) = bundleCost exFacCost (exFacP.bundle 1) := by
    rw [bundleCost_swap_right, bundleCost_insert _ (by decide), bundleCost_singleton,
      bundleCost_singleton]
    simp [exFacCost]; norm_num
  have hc2 : bundleCost exFacCost (P₂.bundle 1) < bundleCost exFacCost (P₁.bundle 1) := by
    rw [bundleCost_swap_right, bundleCost_insert _ (by decide), bundleCost_singleton,
      bundleCost_singleton]
    simp [exFacCost]; linarith
  have hc3 : bundleCost exFacCost (P₃.bundle 1) < bundleCost exFacCost (P₂.bundle 1) := by
    rw [bundleCost_swap_right, bundleCost_empty, bundleCost_singleton]
    simp [exFacCost]
  have hlex : lexEq exFacCost (P₃.bundle 0) (exFacQ.bundle 0) := by
    rw [lexEq_iff_count_cost exFacCost_factored.isPositiveCost]
    intro w
    rw [hP₃_0]
    refine Finset.card_bij (fun c _ ↦ if c = 7 then 5 else c) ?_ ?_ ?_
    · intro c hc; obtain ⟨hcM, hvc⟩ := Finset.mem_filter.mp hc
      fin_cases c <;> simp_all [exFacQ, exFacCost]
    · intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp ha).1; have hb' := (Finset.mem_filter.mp hb).1
      fin_cases a <;> fin_cases b <;> simp_all
    · intro u hu; obtain ⟨huM, hvu⟩ := Finset.mem_filter.mp hu
      simp only [exFacQ, Matrix.cons_val_zero, Finset.mem_insert, Finset.mem_singleton] at huM
      rcases huM with rfl | rfl | rfl | rfl
      · exact ⟨0, Finset.mem_filter.mpr ⟨by decide, hvu⟩, rfl⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨by decide, hvu⟩, rfl⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨by decide, hvu⟩, rfl⟩
      · refine ⟨7, Finset.mem_filter.mpr ⟨by decide, ?_⟩, rfl⟩
        simpa [exFacCost] using hvu
  exact ⟨exFacCost, exFacP, exFacQ, exFacCost_factored, hP_comp, hQ_comp, hcostP0, hlt,
    P₁, P₂, P₃, hP₁_comp, hP₂_comp, hP₃_comp, hc1, hc2, hc3, hlex⟩

/-! ### Bivalued Swap Example (`main.tex:597-608`) -/

private noncomputable def exBvCost : Fin 10 → ℝ := ![7, 7, 7, 7, 2, 2, 2, 2, 2, 2]

private def exBvP : BundleAllocation 2 10 where
  bundle := ![{0, 1, 4, 5, 6}, {2, 3, 7, 8, 9}]
  pairwiseDisjoint := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private def exBvQ : BundleAllocation 2 10 where
  bundle := ![{0, 1, 2, 3, 4, 5}, {6, 7, 8, 9}]
  pairwiseDisjoint := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private theorem exBvCost_bivalued : IsBivaluedWith exBvCost 2 7 :=
  isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num, fun c ↦ by
    fin_cases c <;> simp [exBvCost]⟩

/-- **Bivalued Swapping Example (`main.tex:597-608`)**: on `τ = 20` with bivalued costs
`(s = 2, l = 7)`, `P₁ = {7, 7, 2, 2, 2}` (cost `20`) and `Q₁ = {7, 7, 7, 7, 2, 2}` satisfy
`|L(Q₁)| = 4 > 2 = |L(P₁)|`, and Algorithm 2 swaps `S(P₁) = {2, 2, 2}` with a large chore from
`P₂` (yielding `{7, 7, 7}` while lowering `v(P₂)`) and then moves the missing `{7, 2, 2}` from
`P₂` into `P₁`, producing `P₁' =_lex Q₁` with `v(P₂') ≤ v(P₂)`. -/
theorem example_bivalued_swap :
    ∃ (v : Fin 10 → ℝ) (P Q : BundleAllocation 2 10),
      IsBivaluedWith v 2 7 ∧ P.IsComplete ∧ Q.IsComplete ∧
      bundleCost v (P.bundle 0) = 20 ∧
      (largeChores v 7 (P.bundle 0)).card = 2 ∧ (largeChores v 7 (Q.bundle 0)).card = 4 ∧
      ∃ (P₁ P₂ : BundleAllocation 2 10),
        P₁.IsComplete ∧ P₂.IsComplete ∧
        bundleCost v (P₁.bundle 1) < bundleCost v (P.bundle 1) ∧
        bundleCost v (P₂.bundle 1) < bundleCost v (P₁.bundle 1) ∧
        lexEq v (P₂.bundle 0) (Q.bundle 0) := by
  have hP_comp : exBvP.IsComplete := fun c ↦ by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  have hQ_comp : exBvQ.IsComplete := fun c ↦ by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  have hLP : largeChores exBvCost 7 (exBvP.bundle 0) = {0, 1} := by
    ext c; rw [mem_largeChores]; fin_cases c <;> simp [exBvP, exBvCost]
  have hLQ : largeChores exBvCost 7 (exBvQ.bundle 0) = {0, 1, 2, 3} := by
    ext c; rw [mem_largeChores]; fin_cases c <;> simp [exBvQ, exBvCost]
  have hSP : smallChores exBvCost 2 (exBvP.bundle 0) = {4, 5, 6} := by
    ext c; rw [mem_smallChores]; fin_cases c <;> simp [exBvP, exBvCost]
  have hcostP0 : bundleCost exBvCost (exBvP.bundle 0) = 20 := by
    rw [bundleCost_bivalued exBvCost_bivalued (by norm_num), hLP, hSP]; norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let P₁ := swap exBvP h01 {4, 5, 6} {3} (by decide) (by decide)
  have hP₁_0 : P₁.bundle 0 = {0, 1, 3} := by rw [swap_bundle_left]; decide
  have hP₁_1 : P₁.bundle 1 = {2, 4, 5, 6, 7, 8, 9} := by rw [swap_bundle_right]; decide
  let P₂ := swap P₁ h01 ∅ {2, 4, 5} (Finset.empty_subset _) (by rw [hP₁_1]; decide)
  have hP₂_0 : P₂.bundle 0 = {0, 1, 2, 3, 4, 5} := by rw [swap_bundle_left, hP₁_0]; decide
  have hP₁_comp : P₁.IsComplete := swap_isComplete h01 _ _ _ _ hP_comp
  have hP₂_comp : P₂.IsComplete := swap_isComplete h01 _ _ _ _ hP₁_comp
  have hc1 : bundleCost exBvCost (P₁.bundle 1) < bundleCost exBvCost (exBvP.bundle 1) := by
    rw [bundleCost_swap_right, bundleCost_insert _ (by decide), bundleCost_insert _ (by decide),
      bundleCost_singleton, bundleCost_singleton]
    simp [exBvCost]; linarith
  have hc2 : bundleCost exBvCost (P₂.bundle 1) < bundleCost exBvCost (P₁.bundle 1) := by
    rw [bundleCost_swap_right, bundleCost_empty, bundleCost_insert _ (by decide),
      bundleCost_insert _ (by decide), bundleCost_singleton]
    simp [exBvCost]; linarith
  have hlex : lexEq exBvCost (P₂.bundle 0) (exBvQ.bundle 0) := by
    have hEq : P₂.bundle 0 = exBvQ.bundle 0 := by rw [hP₂_0]; rfl
    rw [hEq]; exact lexEq_refl _ _
  exact ⟨exBvCost, exBvP, exBvQ, exBvCost_bivalued, hP_comp, hQ_comp, hcostP0,
    by rw [hLP]; decide, by rw [hLQ]; decide, P₁, P₂, hP₁_comp, hP₂_comp, hc1, hc2, hlex⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (`n = 3`, `m ≥ 5`) -/

private noncomputable def witFacW : AdditiveValuation 3 6 ℝ where
  weight := ![![8, 4, 4, 2, 2, 1], ![9, 3, 3, 3, 1, 1], ![4, 4, 2, 2, 2, 1]]
  weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> simp

private noncomputable def witFacNonIDOW : AdditiveValuation 3 6 ℝ where
  weight := ![![8, 4, 4, 2, 2, 1], ![3, 9, 1, 3, 1, 3], ![4, 4, 2, 2, 2, 1]]
  weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> simp

/-- Non-degenerate heterogeneous `n = 3, m = 6` witness inhabiting ALL hypotheses of
`factored_ffd_mms`, `factored_reduction_lemma`, `factored_hffd_mms` (IDO), and
`exists_mms_allocation_factored` (genuinely non-IDO). -/
theorem witness_factored_mms :
    ∃ (W_ido W_nonido : AdditiveValuation 3 6 ℝ),
      IsFactoredProfile W_ido ∧ IsIDO W_ido ∧
      IsFactoredProfile W_nonido ∧ ¬ IsIDO W_nonido ∧
      (∀ (i : Fin 3), W_ido.weight i ≠ W_ido.weight (i + 1)) ∧
      (∃ A : BundleAllocation 3 6, A.IsComplete ∧
        ∀ i : Fin 3, bundleCost (W_nonido.weight i) (A.bundle i) ≤
          mms 3 (by decide) (W_nonido.weight i)) := by
  have hfac_ido : IsFactoredProfile witFacW := isFactoredProfile_iff.mpr fun i ↦ by
    fin_cases i
    · exact isFactored_of_pow (b := 2) (by omega) fun c ↦ by
        fin_cases c
        · exact ⟨3, by simp [witFacW]; norm_num⟩
        · exact ⟨2, by simp [witFacW]; norm_num⟩
        · exact ⟨2, by simp [witFacW]; norm_num⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨0, by simp [witFacW]⟩
    · exact isFactored_of_pow (b := 3) (by omega) fun c ↦ by
        fin_cases c
        · exact ⟨2, by simp [witFacW]; norm_num⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨0, by simp [witFacW]⟩
        · exact ⟨0, by simp [witFacW]⟩
    · exact isFactored_of_pow (b := 2) (by omega) fun c ↦ by
        fin_cases c
        · exact ⟨2, by simp [witFacW]; norm_num⟩
        · exact ⟨2, by simp [witFacW]; norm_num⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨1, by simp [witFacW]⟩
        · exact ⟨0, by simp [witFacW]⟩
  have hIDO : IsIDO witFacW := isIDO_iff.mpr fun i a b hab ↦ by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [witFacW] <;> norm_num
  have hfac_non : IsFactoredProfile witFacNonIDOW := isFactoredProfile_iff.mpr fun i ↦ by
    fin_cases i
    · exact isFactored_of_pow (b := 2) (by omega) fun c ↦ by
        fin_cases c
        · exact ⟨3, by simp [witFacNonIDOW]; norm_num⟩
        · exact ⟨2, by simp [witFacNonIDOW]; norm_num⟩
        · exact ⟨2, by simp [witFacNonIDOW]; norm_num⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨0, by simp [witFacNonIDOW]⟩
    · exact isFactored_of_pow (b := 3) (by omega) fun c ↦ by
        fin_cases c
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨2, by simp [witFacNonIDOW]; norm_num⟩
        · exact ⟨0, by simp [witFacNonIDOW]⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨0, by simp [witFacNonIDOW]⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
    · exact isFactored_of_pow (b := 2) (by omega) fun c ↦ by
        fin_cases c
        · exact ⟨2, by simp [witFacNonIDOW]; norm_num⟩
        · exact ⟨2, by simp [witFacNonIDOW]; norm_num⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨1, by simp [witFacNonIDOW]⟩
        · exact ⟨0, by simp [witFacNonIDOW]⟩
  have hnotIDO : ¬ IsIDO witFacNonIDOW := fun h ↦ by
    have h1 := (isIDO_iff.mp h) 1 (show (0 : Fin 6) ≤ 1 by decide)
    simp [witFacNonIDOW] at h1; linarith
  have hhet : ∀ i : Fin 3, witFacW.weight i ≠ witFacW.weight (i + 1) := fun i h ↦ by
    have h0 := congrFun h 0
    fin_cases i <;> simp [witFacW] at h0
  have _hffd := factored_ffd_mms (by decide : 0 < 3) (hfac_ido.agent 0)
  have _hhffd := factored_hffd_mms (by decide : 0 < 3) witFacW hfac_ido hIDO
  exact ⟨witFacW, witFacNonIDOW, hfac_ido, hIDO, hfac_non, hnotIDO, hhet,
    exists_mms_allocation_factored (by decide : 0 < 3) witFacNonIDOW hfac_non⟩

private noncomputable def witBvW : AdditiveValuation 3 6 ℝ where
  weight := ![![5, 5, 5, 2, 2, 2], ![7, 7, 3, 3, 3, 3], ![4, 4, 4, 4, 1, 1]]
  weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> simp

private noncomputable def witBvNonIDOW : AdditiveValuation 3 6 ℝ where
  weight := ![![5, 5, 5, 2, 2, 2], ![3, 7, 3, 7, 3, 3], ![4, 4, 4, 4, 1, 1]]
  weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> simp

/-- Non-degenerate genuinely personalized bivalued `n = 3, m = 6` witness inhabiting ALL
hypotheses of `bivalued_ffd_fifteen_thirteenths`, `bivalued_hffd_fifteen_thirteenths`,
`exists_fifteen_thirteenths_mms_bivalued`, `reduction_lemma`, `hffd_reduction_cor`, and
`ffd_monotone_cor`. -/
theorem witness_bivalued_mms :
    ∃ (W_ido W_nonido : AdditiveValuation 3 6 ℝ),
      IsPersonalizedBivalued W_ido ∧ IsIDO W_ido ∧
      IsPersonalizedBivalued W_nonido ∧ ¬ IsIDO W_nonido ∧
      (∀ (i : Fin 3), W_ido.weight i ≠ W_ido.weight (i + 1)) ∧
      (∃ A : BundleAllocation 3 6, A.IsComplete ∧
        ∀ i : Fin 3, bundleCost (W_nonido.weight i) (A.bundle i) ≤
          (15 / 13 : ℝ) * mms 3 (by decide) (W_nonido.weight i)) := by
  have hbv_ido : IsPersonalizedBivalued witBvW := isPersonalizedBivalued_iff.mpr fun i ↦ by
    rw [isBivalued_iff]
    fin_cases i
    · exact ⟨2, 5, isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num,
        fun c ↦ by fin_cases c <;> simp [witBvW]⟩⟩
    · exact ⟨3, 7, isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num,
        fun c ↦ by fin_cases c <;> simp [witBvW]⟩⟩
    · exact ⟨1, 4, isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num,
        fun c ↦ by fin_cases c <;> simp [witBvW]⟩⟩
  have hIDO : IsIDO witBvW := isIDO_iff.mpr fun i a b hab ↦ by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [witBvW] <;> norm_num
  have hbv_non : IsPersonalizedBivalued witBvNonIDOW := isPersonalizedBivalued_iff.mpr fun i ↦ by
    rw [isBivalued_iff]
    fin_cases i
    · exact ⟨2, 5, isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num,
        fun c ↦ by fin_cases c <;> simp [witBvNonIDOW]⟩⟩
    · exact ⟨3, 7, isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num,
        fun c ↦ by fin_cases c <;> simp [witBvNonIDOW]⟩⟩
    · exact ⟨1, 4, isBivaluedWith_iff.mpr ⟨by norm_num, by norm_num,
        fun c ↦ by fin_cases c <;> simp [witBvNonIDOW]⟩⟩
  have hnotIDO : ¬ IsIDO witBvNonIDOW := fun h ↦ by
    have h1 := (isIDO_iff.mp h) 1 (show (0 : Fin 6) ≤ 1 by decide)
    simp [witBvNonIDOW] at h1; linarith
  have hhet : ∀ i : Fin 3, witBvW.weight i ≠ witBvW.weight (i + 1) := fun i h ↦ by
    have h0 := congrFun h 0
    fin_cases i <;> simp [witBvW] at h0
  have hffd0 := bivalued_ffd_fifteen_thirteenths (by decide : 0 < 3) (hbv_ido.agent 0)
  have _hmon := ffd_monotone_cor (Or.inr (hbv_ido.agent 0))
    (show (0 : ℝ) < (15 / 13 : ℝ) * mms 3 (by decide) (witBvW.weight 0) by
      have hpos : (0 : ℝ) < witBvW.weight 0 0 := by simp [witBvW]
      have hmms := cost_le_mms (by decide : 0 < 3) (witBvW.weight_nonneg 0) 0
      linarith)
    (le_add_of_nonneg_right zero_le_one) (witBvW.weight_nonneg 0) hffd0
  have _hhffd := bivalued_hffd_fifteen_thirteenths (by decide : 0 < 3) witBvW hbv_ido hIDO
  exact ⟨witBvW, witBvNonIDOW, hbv_ido, hIDO, hbv_non, hnotIDO, hhet,
    exists_fifteen_thirteenths_mms_bivalued (by decide : 0 < 3) witBvNonIDOW hbv_non⟩

private noncomputable def witOrdW : AdditiveValuation 3 5 ℝ where
  weight := ![
    ![5 / 10, 4 / 10, 3 / 10, 2 / 10, 2 / 10],
    ![6 / 10, 5 / 10, 3 / 10, 2 / 10, 1 / 10],
    ![7 / 10, 4 / 10, 3 / 10, 2 / 10, 1 / 10]]
  weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> simp <;> norm_num

private noncomputable def witOrdNonIDOW : AdditiveValuation 3 5 ℝ where
  weight := ![
    ![5, 4, 3, 2, 2],
    ![3, 6, 1, 5, 2],
    ![7, 4, 3, 2, 1]]
  weight_nonneg := fun i c ↦ by fin_cases i <;> fin_cases c <;> simp

private def witOrdPart : BundleAllocation 2 5 where
  bundle := ![{0, 2}, {1, 3, 4}]
  pairwiseDisjoint := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Non-degenerate heterogeneous `n = 3, m = 5` non-factored, non-bivalued additive witness
inhabiting ALL hypotheses of `ffd_le_of_opt_le_nine_elevenths`, `ffv_allocates_all_chores`,
`hffd_ordinal_mms_nine_elevenths` (IDO, `mms 2 ≤ 1`), and `exists_ordinal_mms_nine_elevenths`
(non-IDO, unnormalized). -/
theorem witness_ordinal_mms :
    ∃ (W_ido W_nonido : AdditiveValuation 3 5 ℝ),
      IsPositiveProfile W_ido ∧ IsIDO W_ido ∧
      (∀ i : Fin 3, mms (9 * 3 / 11) (by decide) (W_ido.weight i) ≤ 1) ∧
      IsPositiveProfile W_nonido ∧ ¬ IsIDO W_nonido ∧
      (∀ (i : Fin 3), W_ido.weight i ≠ W_ido.weight (i + 1)) ∧
      (∃ A : BundleAllocation 3 5, A.IsComplete ∧
        ∀ i : Fin 3, bundleCost (W_nonido.weight i) (A.bundle i) ≤
          mms (9 * 3 / 11) (by decide) (W_nonido.weight i)) := by
  have hpos_ido : IsPositiveProfile witOrdW := isPositiveProfile_iff.mpr fun i ↦
    isPositiveCost_iff.mpr fun c ↦ by fin_cases i <;> fin_cases c <;> simp [witOrdW]
  have hIDO : IsIDO witOrdW := isIDO_iff.mpr fun i a b hab ↦ by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [witOrdW] <;> norm_num
  have hpart_comp : witOrdPart.IsComplete := fun c ↦ by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
  have hmms : ∀ i : Fin 3, mms (9 * 3 / 11) (by decide) (witOrdW.weight i) ≤ 1 := fun i ↦ by
    rw [mms_le_iff]
    refine ⟨witOrdPart, hpart_comp, fun j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [witOrdPart, bundleCost_eq_sum, witOrdW] <;> norm_num
  have hpos_non : IsPositiveProfile witOrdNonIDOW := isPositiveProfile_iff.mpr fun i ↦
    isPositiveCost_iff.mpr fun c ↦ by fin_cases i <;> fin_cases c <;> simp [witOrdNonIDOW]
  have hnotIDO : ¬ IsIDO witOrdNonIDOW := fun h ↦ by
    have h1 := (isIDO_iff.mp h) 1 (show (0 : Fin 5) ≤ 1 by decide)
    simp [witOrdNonIDOW] at h1; linarith
  have hhet : ∀ i : Fin 3, witOrdW.weight i ≠ witOrdW.weight (i + 1) := fun i h ↦ by
    have h0 := congrFun h 0
    fin_cases i <;> simp [witOrdW] at h0
  have _hffd := ffd_le_of_opt_le_nine_elevenths (by decide : 0 < 2) (by decide : 11 * 2 ≤ 9 * 3)
    (hpos_ido.agent 0) (hmms 0)
  have _hhffd := hffd_ordinal_mms_nine_elevenths (by decide : 2 ≤ 3) witOrdW (fun _ ↦ 1)
    hpos_ido hIDO hmms (fun _ ↦ le_rfl)
  exact ⟨witOrdW, witOrdNonIDOW, hpos_ido, hIDO, hmms, hpos_non, hnotIDO, hhet,
    exists_ordinal_mms_nine_elevenths (by decide : 2 ≤ 3) witOrdNonIDOW hpos_non⟩

end Papers.arxiv_2411_04391
