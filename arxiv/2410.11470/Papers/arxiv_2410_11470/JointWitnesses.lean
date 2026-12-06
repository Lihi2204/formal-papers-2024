module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.Defs
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2410_11470.AmbientAndWitnesses
import Papers.arxiv_2410_11470.BufferedSparsifier
import Papers.arxiv_2410_11470.DynKCenter
import Papers.arxiv_2410_11470.Sparsifier

/-!
# Joint Non-Vacuity Witnesses for Headline Theorems (`arXiv:2410.11470`)

This module constructs concrete non-degenerate joint non-vacuity witnesses on `ℝ` simultaneously
instantiating all headline theorems of `arXiv:2410.11470` (`theorem_result1`,
`corollary_guarantee_of_sparsifier`, `theorem_result2`, `bufferedSparsifier_dynKCenter_guarantee`,
and `ambientBufferedSparsifier_dynKCenter_guarantee`).

## Main results

* `headline_theorems_nonvacuous_witness`: explicit 6-point `ℝ` dynamic sequence witnessing all
  standing hypotheses without degeneracy or vacuity.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped NNReal

section JointNonVacuityWitness

/-- Concrete non-degenerate joint non-vacuity witness on `ℝ`: `W₀ = {0, 2, 5, 9}` (size `4`)
undergoing `4` mixed insert/delete updates (`σ = [.insert 14, .delete 2, .insert 1, .delete 9]`,
universe size `6`, max active size `n = 5`, `k = 2`, `M = 1`, `ε = 1`, `dMin = 1`, `dMax = 14`),
simultaneously satisfying all hypotheses of `theorem_result1`, `corollary_guarantee_of_sparsifier`,
`theorem_result2`, `bufferedSparsifier_dynKCenter_guarantee`, and
`ambientBufferedSparsifier_dynKCenter_guarantee`. -/
theorem headline_theorems_nonvacuous_witness :
    ValidUpdateSeq ({0, 2, 5, 9} : Finset ℝ) [.insert 14, .delete 2, .insert 1, .delete 9] ∧
    HasBoundedDistances
      (updateUniverse ({0, 2, 5, 9} : Finset ℝ) [.insert 14, .delete 2, .insert 1, .delete 9])
      1 14 ∧
    (∀ t ≤ ([.insert 14, .delete 2, .insert 1, .delete 9] : List (DynamicUpdate ℝ)).length,
      (spaceAt ({0, 2, 5, 9} : Finset ℝ) [.insert 14, .delete 2, .insert 1, .delete 9] t).card ≤
        5) ∧
    ({0, 2, 5, 9} : Finset ℝ).card = 4 ∧
    ([.insert 14, .delete 2, .insert 1, .delete 9] : List (DynamicUpdate ℝ)).length = 4 := by
  let W₀ : Finset ℝ := {0, 2, 5, 9}
  let σ : List (DynamicUpdate ℝ) := [.insert 14, .delete 2, .insert 1, .delete 9]
  have hs0 : spaceAt W₀ σ 0 = {0, 2, 5, 9} := by simp [W₀]
  have hs1 : spaceAt W₀ σ 1 = {14, 0, 2, 5, 9} := by
    rw [spaceAt_succ W₀ σ (by simp [σ] : 0 < σ.length)]
    simp [hs0, σ, applyUpdate_insert]
  have hs2 : spaceAt W₀ σ 2 = {14, 0, 5, 9} := by
    have hstep : spaceAt W₀ σ 2 = (spaceAt W₀ σ 1).erase 2 := by
      rw [spaceAt_succ W₀ σ (by simp [σ] : 1 < σ.length)]; simp [σ, applyUpdate_delete]
    rw [hstep, hs1]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  have hs3 : spaceAt W₀ σ 3 = {1, 14, 0, 5, 9} := by
    have hstep : spaceAt W₀ σ 3 = insert 1 (spaceAt W₀ σ 2) := by
      rw [spaceAt_succ W₀ σ (by simp [σ] : 2 < σ.length)]; simp [σ, applyUpdate_insert]
    rw [hstep, hs2]
  have hs4 : spaceAt W₀ σ 4 = {1, 14, 0, 5} := by
    have hstep : spaceAt W₀ σ 4 = (spaceAt W₀ σ 3).erase 9 := by
      rw [spaceAt_succ W₀ σ (by simp [σ] : 3 < σ.length)]; simp [σ, applyUpdate_delete]
    rw [hstep, hs3]
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl | rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
  have hvalid : ValidUpdateSeq W₀ σ := by
    rw [validUpdateSeq_iff]
    intro t ht
    have ht4 : t < 4 := by simpa [σ] using ht
    interval_cases t
    · simp only [σ, List.getElem_cons_zero, validUpdate_insert_iff, hs0]
      norm_num
    · simp only [σ, List.getElem_cons_succ, List.getElem_cons_zero, validUpdate_delete_iff, hs1]
      norm_num
    · simp only [σ, List.getElem_cons_succ, List.getElem_cons_zero, validUpdate_insert_iff, hs2]
      norm_num
    · simp only [σ, List.getElem_cons_succ, List.getElem_cons_zero, validUpdate_delete_iff, hs3]
      norm_num
  have huniv_sub : updateUniverse W₀ σ ⊆ ({0, 1, 2, 5, 9, 14} : Finset ℝ) := by
    refine updateUniverse_subset_of_forall ?_ ?_
    · intro x hx; simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro u hu
      simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hb : HasBoundedDistances (updateUniverse W₀ σ) 1 14 := by
    refine ⟨by norm_num, by norm_num, fun x hx y hy hne => ?_, fun x hx y hy => ?_⟩
    · have hx' := huniv_sub hx; have hy' := huniv_sub hy
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq, NNReal.coe_one]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    · have hx' := huniv_sub hx; have hy' := huniv_sub hy
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hn : ∀ t ≤ σ.length, (spaceAt W₀ σ t).card ≤ 5 := by
    intro t ht
    have ht4 : t ≤ 4 := by simpa [σ] using ht
    interval_cases t
    · rw [hs0]
      exact (Finset.card_insert_le _ _).trans (by
        have hc1 := Finset.card_insert_le (2 : ℝ) {5, 9}
        have hc2 := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at hc2; omega)
    · rw [hs1]
      exact (Finset.card_insert_le _ _).trans (by
        have hc1 := Finset.card_insert_le (0 : ℝ) {2, 5, 9}
        have hc2 := Finset.card_insert_le (2 : ℝ) {5, 9}
        have hc3 := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at hc3; omega)
    · rw [hs2]
      exact (Finset.card_insert_le _ _).trans (by
        have hc1 := Finset.card_insert_le (0 : ℝ) {5, 9}
        have hc2 := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at hc2; omega)
    · rw [hs3]
      exact (Finset.card_insert_le _ _).trans (by
        have hc1 := Finset.card_insert_le (14 : ℝ) {0, 5, 9}
        have hc2 := Finset.card_insert_le (0 : ℝ) {5, 9}
        have hc3 := Finset.card_insert_le (5 : ℝ) {9}
        simp only [Finset.card_singleton] at hc3; omega)
    · rw [hs4]
      exact (Finset.card_insert_le _ _).trans (by
        have hc1 := Finset.card_insert_le (14 : ℝ) {0, 5}
        have hc2 := Finset.card_insert_le (0 : ℝ) {5}
        simp only [Finset.card_singleton] at hc2; omega)
  have hW0_card : W₀.card = 4 := by
    simp only [W₀]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  exact ⟨hvalid, hb, hn, hW0_card, rfl⟩

/-- Explicit joint instantiation of `theorem_result1`, `corollary_guarantee_of_sparsifier`,
`theorem_result2`, `bufferedSparsifier_dynKCenter_guarantee`, and
`ambientBufferedSparsifier_dynKCenter_guarantee` on the non-degenerate 6-point `ℝ` witness. -/
example : True := by
  have _h1 := theorem_result1 headline_theorems_nonvacuous_witness.1
    headline_theorems_nonvacuous_witness.2.1 (k := 2) (by omega)
    (n := 5) headline_theorems_nonvacuous_witness.2.2.1
  have _h2 := corollary_guarantee_of_sparsifier (k := 2) (M := 1) (n := 5)
    (by omega) (by omega) headline_theorems_nonvacuous_witness.1
    headline_theorems_nonvacuous_witness.2.2.1
  have _h3 := theorem_result2 headline_theorems_nonvacuous_witness.1
    headline_theorems_nonvacuous_witness.2.1 (k := 2) (M := 1) (n := 5)
    (by omega) (by omega) headline_theorems_nonvacuous_witness.2.2.1
  have _h4 := bufferedSparsifier_dynKCenter_guarantee headline_theorems_nonvacuous_witness.1
    headline_theorems_nonvacuous_witness.2.1 (k := 2) (M := 1) (n := 5)
    (by omega) (by omega) headline_theorems_nonvacuous_witness.2.2.1
    (ε := 1) (by norm_num) (by norm_num)
  have _h5 := ambientBufferedSparsifier_dynKCenter_guarantee headline_theorems_nonvacuous_witness.1
    headline_theorems_nonvacuous_witness.2.1 (k := 2) (M := 1) (n := 5)
    (by omega) (by omega) headline_theorems_nonvacuous_witness.2.2.1
    (ε := 1) (by norm_num) (by norm_num)
  trivial

end JointNonVacuityWitness

end Papers.arxiv_2410_11470
