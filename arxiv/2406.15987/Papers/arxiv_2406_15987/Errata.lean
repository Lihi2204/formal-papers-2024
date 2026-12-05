module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_15987.Defs
public import Papers.arxiv_2406_15987.Dynamics
public import Papers.arxiv_2406_15987.EmpiricalCircle
public import Papers.arxiv_2406_15987.Examples

/-!
# Generalized Measures of Population Synchrony: Verified Source Discrepancies

Formal counterexamples on canonical carriers satisfying every standing assumption of
`arXiv:2406.15987v1`, paired with the sharp repaired statements, for the three discrepancies in
`manuscript_asynchrony.tex` (`README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2406_15987.erratum_uniformIcc_synchrony_ne` and
  `Papers.arxiv_2406_15987.repaired_uniformIcc_synchrony`: counterexample and sharp formula
  $1 - 1 / \sqrt{3}$ for Example 1 (`\label{exp:compact_interval}`, line 378), where the source
  writes $(\sqrt{3} - 1) / 3$.
- `Papers.arxiv_2406_15987.erratum_arcUniform_synchrony_ne` and
  `Papers.arxiv_2406_15987.repaired_arcUniform_synchrony`: counterexample and sharp constant
  $7 / 8$ for Section 6.2.3 (`\label{ssec:boundary}`, line 816), where the source writes
  $95 / 96$.
- `Papers.arxiv_2406_15987.erratum_algorithmH1_loop_cutoff`,
  `Papers.arxiv_2406_15987.erratum_algorithmH1_missing_abs`, and
  `Papers.arxiv_2406_15987.repaired_algorithmH1_barycenter`: independent counterexamples for the
  two pseudocode discrepancies in Algorithm H.1
  (`\label{alg:empirical_circle_candidate_barycenters}`, lines 1993 and 1998–1999) together with
  correctness of the repaired candidate set `empiricalCircleCandidates`.

## Source correspondence

- Example 1 (`\label{exp:compact_interval}`, line 378):
  `erratum_uniformIcc_synchrony_ne`, `repaired_uniformIcc_synchrony`.
- Section 6.2.3 (`\label{ssec:boundary}`, line 816):
  `erratum_arcUniform_synchrony_ne`, `repaired_arcUniform_synchrony`.
- Algorithm H.1 (`\label{alg:empirical_circle_candidate_barycenters}`, lines 1993, 1998–1999):
  `paperAlgH1Cand`, `paperAlgorithmH1Candidates_loopCutoff`, `paperAlgorithmH1Candidates_noAbs`,
  `erratum_algorithmH1_loop_cutoff`, `erratum_algorithmH1_missing_abs`,
  `repaired_algorithmH1_barycenter`.

## Formalization Notes

All three items documented in `README.md#formalization-notes` are formally disproved and
repaired below.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2406_15987

section Example1AndSection623

/-- **Erratum 1 (`\label{exp:compact_interval}`, line 378)**: on `[a, b]` with `a < b`,
the uniform distribution has `populationSynchrony` strictly different from `(√3 - 1) / 3`. -/
theorem erratum_uniformIcc_synchrony_ne {a b : ℝ} (hab : a < b) :
    populationSynchrony (uniformIccMeasure a b hab : Measure (Set.Icc a b)) ≠
      (Real.sqrt 3 - 1) / 3 := by
  rw [populationSynchrony_uniformIcc hab]
  intro heq
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 3 * Real.sqrt 3 - 3 = 3 - Real.sqrt 3 := by
    field_simp [hsqrt3] at heq
    linarith
  have h2 : Real.sqrt 3 = 3 / 2 := by linarith
  have h3 : (Real.sqrt 3) ^ 2 = (3 / 2 : ℝ) ^ 2 := by rw [h2]
  linarith

/-- Concrete instance on `[0, 1]` for Erratum 1 (`\label{exp:compact_interval}`, line 378). -/
theorem erratum_uniformIcc_zero_one_ne :
    populationSynchrony (uniformIccMeasure 0 1 zero_lt_one : Measure (Set.Icc (0 : ℝ) 1)) ≠
      (Real.sqrt 3 - 1) / 3 :=
  erratum_uniformIcc_synchrony_ne zero_lt_one

/-- **Repaired Example 1 (`\label{exp:compact_interval}`, line 378)**: the uniform distribution on
`[a, b]` (`a < b`) has `populationSynchrony = 1 - 1 / Real.sqrt 3 = (Real.sqrt 3 - 1) / √3`. -/
theorem repaired_uniformIcc_synchrony {a b : ℝ} (hab : a < b) :
    populationSynchrony (uniformIccMeasure a b hab : Measure (Set.Icc a b)) =
      1 - 1 / Real.sqrt 3 ∧
      (1 - 1 / Real.sqrt 3 : ℝ) = (Real.sqrt 3 - 1) / Real.sqrt 3 := by
  have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  refine ⟨populationSynchrony_uniformIcc hab, ?_⟩
  field_simp [hsqrt3]

/-- **Erratum 2 (`\label{ssec:boundary}`, line 816)**: on `UnitAddCircle`, the uniform
distribution `arcUniformMeasure t` over `[t, t + 1 / 8]` has synchrony `≠ 95 / 96` for all `t`. -/
theorem erratum_arcUniform_synchrony_ne (t : ℝ) :
    populationSynchrony (arcUniformMeasure t : Measure UnitAddCircle) ≠ 95 / 96 := by
  rw [populationSynchrony_arcUniformMeasure t]
  norm_num

/-- **Repaired Section 6.2.3 (`\label{ssec:boundary}`, line 816)**: for every `t : ℝ`,
`arcUniformMeasure t` has constant `populationSynchrony = 7 / 8`. -/
theorem repaired_arcUniform_synchrony (t : ℝ) :
    populationSynchrony (arcUniformMeasure t : Measure UnitAddCircle) = 7 / 8 :=
  populationSynchrony_arcUniformMeasure t

end Example1AndSection623

section AlgorithmH1Errata

/-- Candidate critical value computed on interval `[s, e]` without absolute value in the wrap test
`x_i - (s + e) / 2 ≥ 1 / 2` (literal lines 1998–2000 of Algorithm H.1). -/
def paperAlgH1Cand {n : ℕ} (s e : ℝ) (x : Fin n → ℝ) : ℝ := by
  classical
  exact Int.fract
    (((∑ i : Fin n, x i) +
      ((Finset.univ.filter fun i : Fin n ↦
        1 / 2 ≤ x i - (s + e) / 2 ∧ x i ≤ s).card : ℝ) -
      ((Finset.univ.filter fun i : Fin n ↦
        1 / 2 ≤ x i - (s + e) / 2 ∧ s < x i).card : ℝ)) / (n : ℝ))

/-- Definitional unfolding of `paperAlgH1Cand`. -/
theorem paperAlgH1Cand_def {n : ℕ} (s e : ℝ) (x : Fin n → ℝ) :
    paperAlgH1Cand s e x = by
      classical
      exact Int.fract
        (((∑ i : Fin n, x i) +
          ((Finset.univ.filter fun i : Fin n ↦
            1 / 2 ≤ x i - (s + e) / 2 ∧ x i ≤ s).card : ℝ) -
          ((Finset.univ.filter fun i : Fin n ↦
            1 / 2 ≤ x i - (s + e) / 2 ∧ s < x i).card : ℝ)) / (n : ℝ)) := by
  rfl

/-- Candidate set isolating the `j ← 1 to M - 2` loop-cutoff defect of Algorithm H.1 (line 1993):
even with the repaired `|x_i - (s + e) / 2| > 1 / 2` condition, dropping the final partition
interval `(adjacentPairs (antipodalPartition x)).dropLast` omits minima in `[max a(x_i), 1]`. -/
def paperAlgorithmH1Candidates_loopCutoff {n : ℕ} (x : Fin n → ℝ) : Finset UnitAddCircle := by
  classical
  exact empiricalCircleBoundary x ∪
    (((adjacentPairs (antipodalPartition x)).dropLast.filter fun p ↦
        p.1 ≤ intervalCritical p.1 p.2 x ∧ intervalCritical p.1 p.2 x ≤ p.2).map
      fun p ↦ (intervalCritical p.1 p.2 x : UnitAddCircle)).toFinset

/-- Candidate set isolating the missing absolute value in lines 1998–1999 of Algorithm H.1:
even if all `M - 1` intervals in `adjacentPairs (antipodalPartition x)` are processed, testing
`x_i - (s + e) / 2 ≥ 1 / 2` instead of `|x_i - (s + e) / 2| > 1 / 2` produces invalid candidates
when `x_i ≤ s` and `(s + e) / 2 - x_i ≥ 1 / 2`. -/
def paperAlgorithmH1Candidates_noAbs {n : ℕ} (x : Fin n → ℝ) : Finset UnitAddCircle := by
  classical
  exact empiricalCircleBoundary x ∪
    (((adjacentPairs (antipodalPartition x)).filter fun p ↦
        p.1 ≤ paperAlgH1Cand p.1 p.2 x ∧ paperAlgH1Cand p.1 p.2 x ≤ p.2).map
      fun p ↦ (paperAlgH1Cand p.1 p.2 x : UnitAddCircle)).toFinset

private lemma mem_dropLast_adjacentPairs_lt_last {l : List ℝ} (hl : l.Pairwise (· < ·))
    {hi : ℝ} (hhi : l.getLast? = some hi) {p : ℝ × ℝ}
    (hp : p ∈ (adjacentPairs l).dropLast) : p.2 < hi := by
  match l with
  | [] => simp at hp
  | [_] => simp at hp
  | [a, b] => simp at hp
  | a :: b :: c :: t =>
    have hne : adjacentPairs (b :: c :: t) ≠ [] := by simp
    have hl' := (List.pairwise_cons.1 hl).2
    have hdrop : (adjacentPairs (a :: b :: c :: t)).dropLast =
        (a, b) :: (adjacentPairs (b :: c :: t)).dropLast := by
      rw [adjacentPairs_cons_cons, List.dropLast_cons_of_ne_nil hne]
    rw [hdrop, List.mem_cons] at hp
    rcases hp with rfl | htail
    · have hhi_mem : hi ∈ c :: t :=
        List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hhi)
      exact (List.pairwise_cons.1 hl').1 hi hhi_mem
    · have hhi' : (b :: c :: t).getLast? = some hi := by
        simpa [List.getLast?_cons_cons] using hhi
      exact mem_dropLast_adjacentPairs_lt_last hl' hhi' htail

private lemma mem_adjacentPairs_lt_and_mem {l : List ℝ} (hl : l.Pairwise (· < ·))
    {p : ℝ × ℝ} (hp : p ∈ adjacentPairs l) : p.1 < p.2 ∧ p.1 ∈ l ∧ p.2 ∈ l := by
  match l with
  | [] => simp at hp
  | [_] => simp at hp
  | a :: b :: t =>
    have hl' := List.pairwise_cons.1 hl
    simp only [adjacentPairs_cons_cons, List.mem_cons] at hp
    rcases hp with ⟨rfl, rfl⟩ | htail
    · exact ⟨hl'.1 b (by simp), by simp, by simp⟩
    · obtain ⟨hlt, h1, h2⟩ := mem_adjacentPairs_lt_and_mem hl'.2 htail
      exact ⟨hlt, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private lemma antipodalPartition_sampleThree_mem {y : ℝ}
    (hy : y ∈ antipodalPartition sampleThreePoints) :
    y = 0 ∨ y = 1 / 4 ∨ y = 3 / 8 ∨ y = 5 / 8 ∨ y = 1 := by
  classical
  rw [antipodalPartition_def, Finset.mem_sort] at hy
  simp only [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff] at hy
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · left; rfl
  · right; right; right; right; rfl
  · fin_cases i <;> simp [sampleThreePoints_def, antipodalPoint_def] <;> norm_num

private lemma antipodalPartition_pairwise {n : ℕ} (x : Fin n → ℝ) :
    (antipodalPartition x).Pairwise (· < ·) := by
  rw [antipodalPartition_def]
  exact (Finset.sortedLT_sort _).pairwise

private lemma mem_le_getLast_of_pairwise {l : List ℝ} (hl : l.Pairwise (· < ·)) (hne : l ≠ [])
    {y : ℝ} (hy : y ∈ l) : y ≤ l.getLast hne := by
  match l with
  | [] => contradiction
  | [a] =>
    simp only [List.mem_singleton] at hy
    subst hy
    simp
  | a :: b :: t =>
    have hl' := List.pairwise_cons.1 hl
    have hne' : b :: t ≠ [] := List.cons_ne_nil _ _
    rw [List.getLast_cons hne']
    rcases List.mem_cons.1 hy with rfl | ht
    · exact (hl'.1 _ (List.getLast_mem hne')).le
    · exact mem_le_getLast_of_pairwise hl'.2 hne' ht

private lemma antipodalPartition_getLast {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) :
    (antipodalPartition x).getLast? = some 1 := by
  classical
  have h1_memSet : (1 : ℝ) ∈ antipodalPartitionSet x := by simp
  have hne : antipodalPartition x ≠ [] := by
    intro hemp
    have h1' : (1 : ℝ) ∈ antipodalPartition x := by
      rw [antipodalPartition_def, Finset.mem_sort]
      exact h1_memSet
    rw [hemp] at h1'
    simp at h1'
  have hlast_mem : (antipodalPartition x).getLast hne ∈ antipodalPartitionSet x := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), ← antipodalPartition_def]
    exact List.getLast_mem hne
  have hle1 : (antipodalPartition x).getLast hne ≤ 1 := by
    simp only [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff] at hlast_mem
    rcases hlast_mem with h0 | h1 | ⟨i, hi⟩
    · rw [h0]; norm_num
    · exact h1.le
    · rw [← hi]; exact (antipodalPoint_mem_Ico (hx i)).2.le
  have h1_mem : (1 : ℝ) ∈ antipodalPartition x := by
    rw [antipodalPartition_def, Finset.mem_sort]
    exact h1_memSet
  have h1le : (1 : ℝ) ≤ (antipodalPartition x).getLast hne :=
    mem_le_getLast_of_pairwise (antipodalPartition_pairwise x) hne h1_mem
  rw [List.getLast?_eq_some_getLast hne, le_antisymm hle1 h1le]

private lemma intervalCritical_sampleThree_bound {s e : ℝ}
    (hs : s = 0 ∨ s = 1 / 4 ∨ s = 3 / 8 ∨ s = 5 / 8 ∨ s = 1)
    (he : e = 0 ∨ e = 1 / 4 ∨ e = 3 / 8 ∨ e = 5 / 8 ∨ e = 1)
    (hse : s < e) (he1 : e < 1)
    (hc1 : s ≤ intervalCritical s e sampleThreePoints)
    (_hc2 : intervalCritical s e sampleThreePoints ≤ e) :
    intervalCritical s e sampleThreePoints = 1 / 4 ∨
      intervalCritical s e sampleThreePoints = 7 / 12 := by
  classical
  have hc_eval :
      intervalCritical s e sampleThreePoints =
        (7 / 4 + ((Finset.univ.filter fun i : Fin 3 ↦
            1 / 2 < |sampleThreePoints i - (s + e) / 2| ∧
              sampleThreePoints i ≤ s).card : ℝ) -
          ((Finset.univ.filter fun i : Fin 3 ↦
            1 / 2 < |sampleThreePoints i - (s + e) / 2| ∧
              s < sampleThreePoints i).card : ℝ)) / 3 := by
    rw [intervalCritical_def, Fin.sum_univ_three]
    simp only [sampleThreePoints_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
    try (exfalso; linarith)
  · have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (0 + 1 / 4 : ℝ) / 2| ∧
          sampleThreePoints i ≤ 0) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (0 + 1 / 4 : ℝ) / 2| ∧ 0 < sampleThreePoints i) =
        {1, 2} := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    rw [hc_eval, h1, h2] at hc1
    norm_num at hc1
  · have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (0 + 3 / 8 : ℝ) / 2| ∧
          sampleThreePoints i ≤ 0) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (0 + 3 / 8 : ℝ) / 2| ∧ 0 < sampleThreePoints i) =
        {1, 2} := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    rw [hc_eval, h1, h2] at hc1
    norm_num at hc1
  · have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (0 + 5 / 8 : ℝ) / 2| ∧
          sampleThreePoints i ≤ 0) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (0 + 5 / 8 : ℝ) / 2| ∧ 0 < sampleThreePoints i) =
        {2} := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    left
    rw [hc_eval, h1, h2]
    norm_num
  · have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (1 / 4 + 3 / 8 : ℝ) / 2| ∧
          sampleThreePoints i ≤ 1 / 4) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (1 / 4 + 3 / 8 : ℝ) / 2| ∧
          1 / 4 < sampleThreePoints i) = {2} := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    left
    rw [hc_eval, h1, h2]
    norm_num
  · have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (1 / 4 + 5 / 8 : ℝ) / 2| ∧
          sampleThreePoints i ≤ 1 / 4) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (1 / 4 + 5 / 8 : ℝ) / 2| ∧
          1 / 4 < sampleThreePoints i) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    right
    rw [hc_eval, h1, h2]
    norm_num
  · have h1 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (3 / 8 + 5 / 8 : ℝ) / 2| ∧
          sampleThreePoints i ≤ 3 / 8) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    have h2 : (Finset.univ.filter fun i : Fin 3 ↦
        1 / 2 < |sampleThreePoints i - (3 / 8 + 5 / 8 : ℝ) / 2| ∧
          3 / 8 < sampleThreePoints i) = ∅ := by
      ext i; fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num [abs_of_neg, abs_of_pos]
    right
    rw [hc_eval, h1, h2]
    norm_num

private lemma integral_sampleThree_gt_of_mem {α : UnitAddCircle}
    (hα : α = 0 ∨ α = (1 / 4 : ℝ) ∨ α = (3 / 8 : ℝ) ∨ α = (5 / 8 : ℝ) ∨ α = (7 / 12 : ℝ)) :
    7 / 288 < ∫ z, dist z α ^ 2
      ∂(empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) := by
  have hmem : ∀ i : Fin 3, sampleThreePoints i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num
  have hform (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ∫ z, dist z (t : UnitAddCircle) ^ 2
          ∂(empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
        (min |(1 / 8 : ℝ) - t| (1 - |(1 / 8 : ℝ) - t|) ^ 2 +
          min |(3 / 4 : ℝ) - t| (1 - |(3 / 4 : ℝ) - t|) ^ 2 +
          min |(7 / 8 : ℝ) - t| (1 - |(7 / 8 : ℝ) - t|) ^ 2) / 3 := by
    rw [integral_dist_sq_empiricalCircle, Fin.sum_univ_three]
    rw [dist_unitAddCircle_coe (hmem 0) ht, dist_unitAddCircle_coe (hmem 1) ht,
      dist_unitAddCircle_coe (hmem 2) ht]
    simp only [sampleThreePoints_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rcases hα with rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by simp]
    rw [hform 0 ⟨le_rfl, zero_lt_one⟩]
    norm_num
  · rw [hform (1 / 4) (by norm_num)]; norm_num
  · rw [hform (3 / 8) (by norm_num)]; norm_num
  · rw [hform (5 / 8) (by norm_num)]; norm_num
  · rw [hform (7 / 12) (by norm_num)]; norm_num

/-- **Erratum 3a (Algorithm H.1 loop cutoff `j ← 1 to M - 2`, line 1993)**: on the valid empirical
sample `sampleThreePoints = ![1 / 8, 3 / 4, 7 / 8]` (`x_i ∈ [0, 1)`), the true Fréchet variance is
`7 / 288` (attained uniquely at `11 / 12` in `[5 / 8, 1]`), whereas every candidate returned by
`paperAlgorithmH1Candidates_loopCutoff` has strictly larger squared Wasserstein-2 distance. -/
theorem erratum_algorithmH1_loop_cutoff :
    (∀ i : Fin 3, sampleThreePoints i ∈ Set.Ico (0 : ℝ) 1) ∧
      frechetVariance (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
        7 / 288 ∧
      ∀ α ∈ paperAlgorithmH1Candidates_loopCutoff sampleThreePoints,
        7 / 288 < ∫ z, dist z α ^ 2
          ∂(empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) := by
  classical
  have hmem : ∀ i : Fin 3, sampleThreePoints i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [sampleThreePoints_def] <;> norm_num
  have hvar := sampleThreePoints_barycenter_witness.2.2.2.1
  refine ⟨hmem, hvar, fun α hα ↦ ?_⟩
  apply integral_sampleThree_gt_of_mem
  rw [paperAlgorithmH1Candidates_loopCutoff, Finset.mem_union] at hα
  rcases hα with hbd | hint
  · rw [mem_empiricalCircleBoundary_iff] at hbd
    rcases hbd with rfl | ⟨i, hi⟩
    · left; rfl
    · fin_cases i <;> simp [sampleThreePoints_def, antipodalPoint_def] at hi <;> norm_num at hi
      · right; right; right; left; exact hi.symm
      · right; left; exact hi.symm
      · right; right; left; exact hi.symm
  · rw [List.mem_toFinset, List.mem_map] at hint
    rcases hint with ⟨⟨s, e⟩, hfilt, rfl⟩
    rw [List.mem_filter] at hfilt
    rcases hfilt with ⟨hdrop, hc_bool⟩
    have hc_le : s ≤ intervalCritical s e sampleThreePoints ∧
        intervalCritical s e sampleThreePoints ≤ e := by
      simpa using hc_bool
    have hadj : (s, e) ∈ adjacentPairs (antipodalPartition sampleThreePoints) :=
      List.dropLast_subset _ hdrop
    have hpw := antipodalPartition_pairwise sampleThreePoints
    obtain ⟨hlt, hs_mem, he_mem⟩ := mem_adjacentPairs_lt_and_mem hpw hadj
    have he1 : e < 1 :=
      mem_dropLast_adjacentPairs_lt_last hpw (antipodalPartition_getLast hmem) hdrop
    rcases intervalCritical_sampleThree_bound (antipodalPartition_sampleThree_mem hs_mem)
        (antipodalPartition_sampleThree_mem he_mem) hlt he1 hc_le.1 hc_le.2 with h14 | h712
    · right; left; rw [h14]
    · right; right; right; right; rw [h712]

/-- Valid 6-point sample `[1 / 20, 1 / 4, 13 / 20, 13 / 20, 13 / 20, 13 / 20] ⊂ [0, 1)` isolating
the missing absolute value in lines 1998–1999 of Algorithm H.1: the global barycenter `13 / 20`
lies in `[11 / 20, 3 / 4]` (`j = 3 ≤ M - 2`), which is skipped because
`1 / 20 - 13 / 20 = -3 / 5 < 1 / 2`. -/
def signErratumSample : Fin 6 → ℝ :=
  ![1 / 20, 1 / 4, 13 / 20, 13 / 20, 13 / 20, 13 / 20]

private lemma signErratumSample_mem_Ico (i : Fin 6) :
    signErratumSample i ∈ Set.Ico (0 : ℝ) 1 := by
  fin_cases i <;> simp [signErratumSample] <;> norm_num

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
  ring

private lemma antipodalPartition_signErratum_mem {y : ℝ}
    (hy : y ∈ antipodalPartition signErratumSample) :
    y = 0 ∨ y = 3 / 20 ∨ y = 11 / 20 ∨ y = 3 / 4 ∨ y = 1 := by
  classical
  rw [antipodalPartition_def, Finset.mem_sort] at hy
  simp only [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff] at hy
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · left; rfl
  · right; right; right; right; rfl
  · fin_cases i <;> simp [signErratumSample, antipodalPoint_def] <;> norm_num

private lemma paperAlgH1Cand_signErratum_mem {s e : ℝ}
    (hs : s = 0 ∨ s = 3 / 20 ∨ s = 11 / 20 ∨ s = 3 / 4 ∨ s = 1)
    (he : e = 0 ∨ e = 3 / 20 ∨ e = 11 / 20 ∨ e = 3 / 4 ∨ e = 1)
    (hse : s < e)
    (_hc1 : s ≤ paperAlgH1Cand s e signErratumSample)
    (hc2 : paperAlgH1Cand s e signErratumSample ≤ e) :
    paperAlgH1Cand s e signErratumSample = 29 / 60 := by
  classical
  have hsum : (∑ i : Fin 6, signErratumSample i) = 29 / 10 := by
    rw [sum_fin6]
    simp only [signErratumSample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hc_eval :
      paperAlgH1Cand s e signErratumSample =
        Int.fract ((29 / 10 +
          ((Finset.univ.filter fun i : Fin 6 ↦
            1 / 2 ≤ signErratumSample i - (s + e) / 2 ∧
              signErratumSample i ≤ s).card : ℝ) -
          ((Finset.univ.filter fun i : Fin 6 ↦
            1 / 2 ≤ signErratumSample i - (s + e) / 2 ∧
              s < signErratumSample i).card : ℝ)) / 6) := by
    rw [paperAlgH1Cand_def, hsum]
    norm_num
  by_cases hs0 : s = 0 ∧ e = 3 / 20
  · rcases hs0 with ⟨rfl, rfl⟩
    have h1 : (Finset.univ.filter fun i : Fin 6 ↦
        1 / 2 ≤ signErratumSample i - (0 + 3 / 20 : ℝ) / 2 ∧
          signErratumSample i ≤ 0) = ∅ := by
      ext i; fin_cases i <;> simp [signErratumSample]
    have h2 : (Finset.univ.filter fun i : Fin 6 ↦
        1 / 2 ≤ signErratumSample i - (0 + 3 / 20 : ℝ) / 2 ∧
          0 < signErratumSample i) = {2, 3, 4, 5} := by
      ext i; fin_cases i <;> simp [signErratumSample] <;> norm_num
    rw [hc_eval, h1, h2] at hc2
    simp only [Finset.card_empty, CharP.cast_eq_zero, add_zero] at hc2
    have hcard2 : (({2, 3, 4, 5} : Finset (Fin 6)).card : ℝ) = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_singleton]
      norm_num
    rw [hcard2] at hc2
    have hfract : Int.fract ((29 / 10 - (4 : ℝ)) / 6) = 49 / 60 := by
      rw [show (29 / 10 - (4 : ℝ)) / 6 = ((-1 : ℤ) : ℝ) + 49 / 60 by norm_num,
        Int.fract_intCast_add]
      exact Int.fract_eq_self.2 (by norm_num)
    rw [hfract] at hc2
    exfalso; linarith
  · have hm_gt : 3 / 20 < (s + e) / 2 := by
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        rcases he with rfl | rfl | rfl | rfl | rfl <;>
        norm_num at *
    have h1 : (Finset.univ.filter fun i : Fin 6 ↦
        1 / 2 ≤ signErratumSample i - (s + e) / 2 ∧ signErratumSample i ≤ s) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hle _
      fin_cases i <;> simp [signErratumSample] at hle <;> linarith
    have h2 : (Finset.univ.filter fun i : Fin 6 ↦
        1 / 2 ≤ signErratumSample i - (s + e) / 2 ∧ s < signErratumSample i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hle _
      fin_cases i <;> simp [signErratumSample] at hle <;> linarith
    rw [hc_eval, h1, h2]
    simp only [Finset.card_empty, CharP.cast_eq_zero, add_zero, sub_zero]
    rw [show (29 / 10 : ℝ) / 6 = 29 / 60 by norm_num]
    exact Int.fract_eq_self.2 (by norm_num)

private lemma integral_signErratum_at_13_20 :
    ∫ z, dist z ((13 / 20 : ℝ) : UnitAddCircle) ^ 2
        ∂(empiricalCircleMeasure signErratumSample : Measure UnitAddCircle) =
      4 / 75 := by
  rw [integral_dist_sq_empiricalCircle, sum_fin6]
  have h0 := dist_unitAddCircle_coe (signErratumSample_mem_Ico 0)
    (by norm_num : (13 / 20 : ℝ) ∈ Set.Ico 0 1)
  have h1 := dist_unitAddCircle_coe (signErratumSample_mem_Ico 1)
    (by norm_num : (13 / 20 : ℝ) ∈ Set.Ico 0 1)
  have h2 := dist_unitAddCircle_coe (signErratumSample_mem_Ico 2)
    (by norm_num : (13 / 20 : ℝ) ∈ Set.Ico 0 1)
  simp only [signErratumSample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  norm_num

private lemma integral_signErratum_gt_of_mem {α : UnitAddCircle}
    (hα : α = 0 ∨ α = (3 / 20 : ℝ) ∨ α = (11 / 20 : ℝ) ∨ α = (3 / 4 : ℝ) ∨ α = (29 / 60 : ℝ)) :
    4 / 75 < ∫ z, dist z α ^ 2
      ∂(empiricalCircleMeasure signErratumSample : Measure UnitAddCircle) := by
  have hform (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
      ∫ z, dist z (t : UnitAddCircle) ^ 2
          ∂(empiricalCircleMeasure signErratumSample : Measure UnitAddCircle) =
        (min |(1 / 20 : ℝ) - t| (1 - |(1 / 20 : ℝ) - t|) ^ 2 +
          min |(1 / 4 : ℝ) - t| (1 - |(1 / 4 : ℝ) - t|) ^ 2 +
          4 * min |(13 / 20 : ℝ) - t| (1 - |(13 / 20 : ℝ) - t|) ^ 2) / 6 := by
    rw [integral_dist_sq_empiricalCircle, sum_fin6]
    have h0 := dist_unitAddCircle_coe (signErratumSample_mem_Ico 0) ht
    have h1 := dist_unitAddCircle_coe (signErratumSample_mem_Ico 1) ht
    have h2 := dist_unitAddCircle_coe (signErratumSample_mem_Ico 2) ht
    simp only [signErratumSample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2 ⊢
    rw [h0, h1, h2]
    ring
  rcases hα with rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by simp]
    rw [hform 0 ⟨le_rfl, zero_lt_one⟩]
    norm_num
  · rw [hform (3 / 20) (by norm_num)]; norm_num
  · rw [hform (11 / 20) (by norm_num)]; norm_num
  · rw [hform (3 / 4) (by norm_num)]; norm_num
  · rw [hform (29 / 60) (by norm_num)]; norm_num

/-- **Erratum 3b (Algorithm H.1 missing absolute value, lines 1998–1999)**: on the valid empirical
sample `signErratumSample = ![1 / 20, 1 / 4, 13 / 20, 13 / 20, 13 / 20, 13 / 20]`, the true
Fréchet variance is at most `4 / 75` (achieved at `13 / 20` inside the non-terminal interval
`[11 / 20, 3 / 4]`), whereas every candidate returned by `paperAlgorithmH1Candidates_noAbs`
(even without the loop-cutoff defect) gives a strictly larger squared Wasserstein-2 distance. -/
theorem erratum_algorithmH1_missing_abs :
    (∀ i : Fin 6, signErratumSample i ∈ Set.Ico (0 : ℝ) 1) ∧
      frechetVariance (empiricalCircleMeasure signErratumSample : Measure UnitAddCircle) ≤
        4 / 75 ∧
      ∀ α ∈ paperAlgorithmH1Candidates_noAbs signErratumSample,
        4 / 75 < ∫ z, dist z α ^ 2
          ∂(empiricalCircleMeasure signErratumSample : Measure UnitAddCircle) := by
  classical
  refine ⟨signErratumSample_mem_Ico, ?_, fun α hα ↦ ?_⟩
  · exact (frechetVariance_le_integral _ ((13 / 20 : ℝ) : UnitAddCircle)).trans_eq
      integral_signErratum_at_13_20
  · apply integral_signErratum_gt_of_mem
    rw [paperAlgorithmH1Candidates_noAbs, Finset.mem_union] at hα
    rcases hα with hbd | hint
    · rw [mem_empiricalCircleBoundary_iff] at hbd
      rcases hbd with rfl | ⟨i, hi⟩
      · left; rfl
      · fin_cases i <;> simp [signErratumSample, antipodalPoint_def] at hi <;> norm_num at hi
        · right; right; left; exact hi.symm
        · right; right; right; left; exact hi.symm
        all_goals (right; left; exact hi.symm)
    · rw [List.mem_toFinset, List.mem_map] at hint
      rcases hint with ⟨⟨s, e⟩, hfilt, rfl⟩
      rw [List.mem_filter] at hfilt
      rcases hfilt with ⟨hadj, hc_bool⟩
      have hc_le : s ≤ paperAlgH1Cand s e signErratumSample ∧
          paperAlgH1Cand s e signErratumSample ≤ e := by
        simpa using hc_bool
      obtain ⟨hlt, hs_mem, he_mem⟩ :=
        mem_adjacentPairs_lt_and_mem (antipodalPartition_pairwise signErratumSample) hadj
      have h29 := paperAlgH1Cand_signErratum_mem (antipodalPartition_signErratum_mem hs_mem)
        (antipodalPartition_signErratum_mem he_mem) hlt hc_le.1 hc_le.2
      right; right; right; right
      rw [h29]

/-- **Repaired Algorithm H.1**: for any valid
empirical sample `x : Fin n → ℝ` in `[0, 1)`, the repaired finite candidate set
`empiricalCircleCandidates x` has cardinality `≤ 2 * n + 1` and contains a Fréchet barycenter
achieving `frechetVariance`. -/
theorem repaired_algorithmH1_barycenter {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) :
    (empiricalCircleCandidates x).card ≤ 2 * n + 1 ∧
      ∃ α ∈ empiricalCircleCandidates x,
        TauCeti.IsFrechetBarycenter 2
          (empiricalCircleMeasure x : Measure UnitAddCircle) α :=
  ⟨empiricalCircleCandidates_card_le x hx,
    exists_mem_empiricalCircleCandidates_isFrechetBarycenter x hx⟩

end AlgorithmH1Errata

end Papers.arxiv_2406_15987

end
