module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v5),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07979.BiasAndHT
public import Papers.arxiv_2405_07979.LiteratureModels
public import Papers.arxiv_2405_07979.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Summary Theorem for Bernoulli Graph Cluster Randomization

Main summary theorem (`thm:onesummary`, `1_intro.tex:19-27`) combining unbiasedness
(`cor:gcr_unbiased`), the higher-order bias bound (`cor:gcr_bias_bound`), and the simplified
variance upper bound (`thm:pi_gcr`) under Bernoulli graph cluster randomization `GCR(C, p)`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07979.gcr_summary_maxOutDegree` — summary theorem for general directed
  interference graphs `G` (`0 < p ≤ 1 / 2`) using `maxOutDegree G`.
* `Papers.arxiv_2405_07979.gcr_summary_of_isSymmetric` — symmetric-graph summary theorem
  (`thm:onesummary`, `1_intro.tex:19-27`) using `maxInDegree G`.
* `Papers.arxiv_2405_07979.gcr_summary_joint_witness` — non-trivial intended-domain witness
  on a symmetric `Fin 6` graph with `3` clusters and a `β* = 2` pairwise interaction model,
  simultaneously witnessing well-specified unbiasedness (`β = 2`), misspecified bias (`β = 1`),
  and the simplified variance bound.

## Source correspondence & errata

* `1_intro.tex` (`arXiv:2405.07979v5`): `thm:onesummary`
  (L19–27), summarizing `cor:gcr_unbiased`, `cor:gcr_bias_bound`, and `thm:pi_gcr`.
* As recorded in `README.md#formalization-notes`, the bias and variance bounds require
  `0 < p ≤ 1 / 2`, unit averaging `(Fintype.card V)⁻¹ ∑ i, ‖c_i^{>β}‖₁` in the bias bound, and
  either `maxOutDegree G` on general digraphs or `G.IsSymmetric` for `maxInDegree G`.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory

section Summary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Summary Theorem (`thm:onesummary`, `1_intro.tex:19-27`) for general directed interference
graphs `G` under `GCR(C, p)` with `0 < p ≤ 1 / 2`: unbiasedness for `βStar ≤ β`, the
unit-averaged `ℓ¹` bias bound chain for arbitrary `β, βStar`, and the simplified `maxOutDegree G`
variance bound. -/
theorem gcr_summary_maxOutDegree (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (β βStar : ℕ) {cBound N : ℕ}
    (hc : ∀ i, #(clusterNbhd G C i) ≤ cBound) (hN : ∀ K ∈ C.parts, #K ≤ N)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hB : HasBoundedOutcomes Y B) :
    (βStar ≤ β →
      ∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p = totalTreatmentEffect Y) ∧
      |(∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p) - totalTreatmentEffect Y| ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ∧
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (cVecGt G Y β βStar i)‖ ∧
      variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
        2 * B ^ 2 * (cBound : ℝ) * (N : ℝ) * (maxOutDegree G : ℝ) / (Fintype.card V : ℝ) *
          min (p⁻¹ ^ cBound) ((cBound : ℝ) ^ β * p⁻¹ ^ β) := by
  have hp_lt : p < 1 := lt_of_le_of_lt hp1 (by norm_num)
  have hbias := abs_bias_tteHat_gcrMeasure_le C hp0 hp1 β βStar hNI hLow
  exact ⟨fun hβ ↦ unbiased_tteHat_gcrMeasure hp0 hp_lt hNI hLow hβ,
    hbias.1.trans hbias.2.1, hbias.2.2,
    variance_tteHat_gcrMeasure_simplified_le_maxOutDegree G C hp0 hp1 β hc hN hNI hB⟩

/-- Symmetric-graph Summary Theorem (`thm:onesummary`, `1_intro.tex:19-27`) under `GCR(C, p)`
with `0 < p ≤ 1 / 2`: unbiasedness for `βStar ≤ β`, the unit-averaged `ℓ¹` bias bound chain,
and the `maxInDegree G` (`d_max`) variance bound. -/
theorem gcr_summary_of_isSymmetric (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsSymmetric)
    (C : Finpartition (Finset.univ : Finset V)) {Y : V → (V → Bool) → ℝ} {B p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (β βStar : ℕ) {cBound N : ℕ}
    (hc : ∀ i, #(clusterNbhd G C i) ≤ cBound) (hN : ∀ K ∈ C.parts, #K ≤ N)
    (hNI : HasNeighborhoodInterference G Y) (hLow : HasLowOrderInteractions G Y βStar)
    (hB : HasBoundedOutcomes Y B) :
    (βStar ≤ β →
      ∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p = totalTreatmentEffect Y) ∧
      |(∫ z, tteHat G Y (gcrMeasure C p) β z ∂gcrMeasure C p) - totalTreatmentEffect Y| ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ∧
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (xVecGt G C Y β βStar i)‖ ≤
        (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖WithLp.toLp 1 (cVecGt G Y β βStar i)‖ ∧
      variance (tteHat G Y (gcrMeasure C p) β) (gcrMeasure C p) ≤
        2 * B ^ 2 * (cBound : ℝ) * (N : ℝ) * (maxInDegree G : ℝ) / (Fintype.card V : ℝ) *
          min (p⁻¹ ^ cBound) ((cBound : ℝ) ^ β * p⁻¹ ^ β) := by
  rw [← maxOutDegree_eq_maxInDegree_of_isSymmetric hG]
  exact gcr_summary_maxOutDegree G C hp0 hp1 β βStar hc hN hNI hLow hB

/-- Non-degenerate intended-domain witness for `gcr_summary_of_isSymmetric` on a symmetric
3-cluster `Fin 6` interference graph with `p = 1 / 4` (`0 < p ≤ 1 / 2`) and a `β* = 2` pairwise
edge-interaction outcome model (`totalTreatmentEffect Y = 2`, non-zero order-2 coefficients),
jointly witnessing unbiasedness at `β = 2`, the `ℓ¹` misspecification bias bound at `β = 1`,
and the simplified variance bound at both `β = 1` and `β = 2`. -/
theorem gcr_summary_joint_witness :
    let G : Digraph (Fin 6) :=
      { Adj := fun a b ↦ (a.val / 2 = b.val / 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
          (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) }
    let C : Finpartition (Finset.univ : Finset (Fin 6)) :=
      { parts := {{0, 1}, {2, 3}, {4, 5}}, supIndep := by decide,
        sup_parts := by decide, bot_notMem := by decide }
    let Y : Fin 6 → (Fin 6 → Bool) → ℝ := fun i z ↦
      ∑ j ∈ inNbhd G i, ((if j = i then (1 : ℝ) else 0) + (1 / 2 : ℝ) * treatInd (z j) +
        (if j = i then (0 : ℝ) else (1 / 4 : ℝ)) * (treatInd (z i) * treatInd (z j)))
    G.IsSymmetric ∧ (∀ K ∈ C.parts, #K ≤ 2) ∧ (∀ i : Fin 6, #(clusterNbhd G C i) = 2) ∧
      maxInDegree G = 3 ∧ HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 2 ∧
      HasBoundedOutcomes Y 3 ∧ totalTreatmentEffect Y = 2 ∧
      ∫ z, tteHat G Y (gcrMeasure C (1 / 4)) 2 z ∂gcrMeasure C (1 / 4) = 2 ∧
      |(∫ z, tteHat G Y (gcrMeasure C (1 / 4)) 1 z ∂gcrMeasure C (1 / 4)) -
          totalTreatmentEffect Y| ≤
        (Fintype.card (Fin 6) : ℝ)⁻¹ * ∑ i : Fin 6, ‖WithLp.toLp 1 (cVecGt G Y 1 2 i)‖ ∧
      0 < (Fintype.card (Fin 6) : ℝ)⁻¹ * ∑ i : Fin 6, ‖WithLp.toLp 1 (cVecGt G Y 1 2 i)‖ ∧
      variance (tteHat G Y (gcrMeasure C (1 / 4)) 1) (gcrMeasure C (1 / 4)) ≤
        2 * (3 : ℝ) ^ 2 * 2 * 2 * (maxInDegree G : ℝ) / (Fintype.card (Fin 6) : ℝ) *
          min ((1 / 4 : ℝ)⁻¹ ^ 2) ((2 : ℝ) ^ 1 * (1 / 4 : ℝ)⁻¹ ^ 1) ∧
      variance (tteHat G Y (gcrMeasure C (1 / 4)) 2) (gcrMeasure C (1 / 4)) ≤
        2 * (3 : ℝ) ^ 2 * 2 * 2 * (maxInDegree G : ℝ) / (Fintype.card (Fin 6) : ℝ) *
          min ((1 / 4 : ℝ)⁻¹ ^ 2) ((2 : ℝ) ^ 2 * (1 / 4 : ℝ)⁻¹ ^ 2) := by
  intro G C Y
  have hSymm : G.IsSymmetric := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [G]
  have hloop : ∀ i : Fin 6, G.Adj i i := fun _ ↦ Or.inl rfl
  have hN : ∀ K ∈ C.parts, #K ≤ 2 := by decide
  have hin : ∀ i : Fin 6, inNbhd G i =
      ![{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {2, 3, 4}, {3, 4, 5}, {1, 4, 5}] i := fun i ↦ by
    fin_cases i <;> (dsimp; ext j; fin_cases j <;> simp [mem_inNbhd_iff, G])
  have hin_card : ∀ i : Fin 6, #(inNbhd G i) = 3 := fun i ↦ by
    rw [hin i]; fin_cases i <;> decide
  have hmaxIn : maxInDegree G = 3 := by
    refine le_antisymm ?_ ?_
    · rw [maxInDegree_def]
      exact Finset.sup_le fun i _ ↦ by rw [← card_inNbhd G i, hin_card i]
    · rw [← hin_card 0, card_inNbhd G 0]; exact inDegree_le_maxInDegree G 0
  have hpart : ∀ j : Fin 6,
      C.part j = ![{0, 1}, {0, 1}, {2, 3}, {2, 3}, {4, 5}, {4, 5}] j := fun j ↦ by
    fin_cases j <;> exact C.part_eq_of_mem (by decide) (by decide)
  have hcnbhd : ∀ i : Fin 6, #(clusterNbhd G C i) = 2 := fun i ↦ by
    have heq : clusterNbhd G C i =
        ![{{0, 1}, {2, 3}}, {{0, 1}, {4, 5}}, {{0, 1}, {2, 3}},
          {{2, 3}, {4, 5}}, {{2, 3}, {4, 5}}, {{0, 1}, {4, 5}}] i := by
      fin_cases i <;> (dsimp; rw [clusterNbhd_def, clusterImage_def, hin]; ext K; simp [hpart])
    rw [heq]; fin_cases i <;> decide
  have hEdge := hasLowOrderInteractions_two_edgeInteractionModel G hloop
    (fun j i ↦ if j = i then (1 : ℝ) else 0) (fun _ _ ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ (0 : ℝ)) (fun j i ↦ if j = i then (0 : ℝ) else (1 / 4 : ℝ))
  have hNI : HasNeighborhoodInterference G Y := by
    simpa [Y] using hEdge.1
  have hLow : HasLowOrderInteractions G Y 2 := by
    simpa [Y] using hEdge.2.1
  have hB : HasBoundedOutcomes Y 3 := hasBoundedOutcomes_iff.mpr fun i z ↦ by
    have hterm : ∀ j ∈ inNbhd G i,
        0 ≤ (if j = i then (1 : ℝ) else 0) + (1 / 2 : ℝ) * treatInd (z j) +
          (if j = i then (0 : ℝ) else (1 / 4 : ℝ)) * (treatInd (z i) * treatInd (z j)) := by
      intro j _
      have hi0 := treatInd_nonneg (z i); have hj0 := treatInd_nonneg (z j)
      split_ifs <;> positivity
    have hnn : 0 ≤ Y i z := Finset.sum_nonneg hterm
    have hle : Y i z ≤ 3 := by
      have hi_mem : i ∈ inNbhd G i := mem_inNbhd_iff.mpr (hloop i)
      have hterm_le : ∀ j ∈ inNbhd G i, j ≠ i →
          (if j = i then (1 : ℝ) else 0) + (1 / 2 : ℝ) * treatInd (z j) +
            (if j = i then (0 : ℝ) else (1 / 4 : ℝ)) * (treatInd (z i) * treatInd (z j)) ≤
            3 / 4 := fun j _ hne ↦ by
        simp only [hne, ↓reduceIte, zero_add]
        have hi0 := treatInd_nonneg (z i); have hi1 := treatInd_le_one (z i)
        have hj0 := treatInd_nonneg (z j); have hj1 := treatInd_le_one (z j)
        nlinarith
      have hsplit : Y i z =
          ((1 : ℝ) + (1 / 2 : ℝ) * treatInd (z i) + 0 * (treatInd (z i) * treatInd (z i))) +
          ∑ j ∈ inNbhd G i \ {i}, ((if j = i then (1 : ℝ) else 0) + (1 / 2 : ℝ) * treatInd (z j) +
            (if j = i then (0 : ℝ) else (1 / 4 : ℝ)) * (treatInd (z i) * treatInd (z j))) := by
        dsimp only [Y]
        rw [Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ hi_mem]
        simp
      have hcard_er : #(inNbhd G i \ {i}) = 2 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hi_mem, hin_card i]
      have hrest : ∑ j ∈ inNbhd G i \ {i},
          ((if j = i then (1 : ℝ) else 0) + (1 / 2 : ℝ) * treatInd (z j) +
            (if j = i then (0 : ℝ) else (1 / 4 : ℝ)) * (treatInd (z i) * treatInd (z j))) ≤
          3 / 2 := by
        calc _ ≤ ∑ _j ∈ inNbhd G i \ {i}, (3 / 4 : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_sdiff.mp hj).1
                (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2)
          _ = 3 / 2 := by rw [Finset.sum_const, hcard_er, nsmul_eq_mul]; norm_num
      have hi1 := treatInd_le_one (z i)
      linarith
    rw [abs_of_nonneg hnn]; exact hle
  have htte : totalTreatmentEffect Y = 2 := by
    rw [totalTreatmentEffect_def]
    have hdiff : ∀ i : Fin 6, Y i allTreat - Y i allControl = 2 := fun i ↦ by
      have hi_mem : i ∈ inNbhd G i := mem_inNbhd_iff.mpr (hloop i)
      have hcard_er : #((inNbhd G i).erase i) = 2 := by
        rw [Finset.card_erase_of_mem hi_mem, hin_card i]
      have h0 : Y i allControl = 1 := by
        dsimp only [Y]
        simp only [allControl_apply, treatInd_false, mul_zero, add_zero, Finset.sum_ite_eq',
          hi_mem, ↓reduceIte]
      have h1 : Y i allTreat = 3 := by
        dsimp only [Y]
        simp only [allTreat_apply, treatInd_true, mul_one]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_const, hin_card i, nsmul_eq_mul, Finset.sum_ite]
        simp only [Finset.filter_eq', hi_mem, ↓reduceIte, Finset.sum_singleton, Finset.filter_ne']
        have hsum_er : (∑ _x ∈ (inNbhd G i).erase i, (1 / 4 : ℝ)) = 1 / 2 := by
          rw [Finset.sum_const, hcard_er, nsmul_eq_mul]; norm_num
        rw [hsum_er]; norm_num
      linarith
    simp_rw [hdiff]; norm_num
  have hsum2 := gcr_summary_of_isSymmetric G hSymm C (Y := Y) (B := 3) (p := 1 / 4)
    (by norm_num) (by norm_num) 2 2 (fun i ↦ (hcnbhd i).le) hN hNI hLow hB
  have hsum1 := gcr_summary_of_isSymmetric G hSymm C (Y := Y) (B := 3) (p := 1 / 4)
    (by norm_num) (by norm_num) 1 2 (fun i ↦ (hcnbhd i).le) hN hNI hLow hB
  have hc_pos : 0 < (Fintype.card (Fin 6) : ℝ)⁻¹ * ∑ i : Fin 6,
      ‖WithLp.toLp 1 (cVecGt G Y 1 2 i)‖ := by
    have hcoeff0 : ∃ j ∈ inNbhd G 0, j ≠ 0 := ⟨1, by rw [hin 0]; decide, by decide⟩
    obtain ⟨j, hjN, hj0⟩ := hcoeff0
    have hmc_j : monomialCoeff G Y 0 {0, j} = 1 / 4 := by
      have h2 := (hEdge.2.2 0).2.2 j hjN hj0
      simpa [Y, hj0] using h2.2
    have hmemS : ({0, j} : Finset (Fin 6)) ∈ nbhdSubsetsGt G 1 2 0 :=
      mem_nbhdSubsetsGt_iff.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨mem_inNbhd_iff.mpr (hloop 0), Finset.singleton_subset_iff.mpr hjN⟩,
        by rw [Finset.card_pair hj0.symm]; norm_num,
        by rw [Finset.card_pair hj0.symm]⟩
    have hnorm0 : 0 < ‖WithLp.toLp 1 (cVecGt G Y 1 2 0)‖ := by
      rw [PiLp.norm_eq_of_L1]
      have hle : |cVecGt G Y 1 2 0 ⟨{0, j}, hmemS⟩| ≤
          ∑ S : nbhdSubsetsGt G 1 2 0, ‖cVecGt G Y 1 2 0 S‖ := by
        simpa only [Real.norm_eq_abs] using Finset.single_le_sum
          (f := fun S : nbhdSubsetsGt G 1 2 0 ↦ |cVecGt G Y 1 2 0 S|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨{0, j}, hmemS⟩)
      have hval : |cVecGt G Y 1 2 0 ⟨{0, j}, hmemS⟩| = 1 / 4 := by
        rw [cVecGt_apply, hmc_j]; norm_num
      linarith
    have hsum_pos : 0 < ∑ i : Fin 6, ‖WithLp.toLp 1 (cVecGt G Y 1 2 i)‖ :=
      lt_of_lt_of_le hnorm0 (Finset.single_le_sum
        (f := fun i : Fin 6 ↦ ‖WithLp.toLp 1 (cVecGt G Y 1 2 i)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (0 : Fin 6)))
    positivity
  exact ⟨hSymm, hN, hcnbhd, hmaxIn, hNI, hLow, hB, htte,
    (hsum2.1 le_rfl).trans htte, hsum1.2.1.trans hsum1.2.2.1, hc_pos,
    hsum1.2.2.2, hsum2.2.2.2⟩

end Summary

end Papers.arxiv_2405_07979
